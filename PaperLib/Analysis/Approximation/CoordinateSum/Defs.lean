module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Coordinate-Sum Uniform Approximation, Projection Cycles, and Weak Duality

This module develops the foundational analytic and combinatorial definitions for best uniform
approximation of continuous functions $f \in C(\prod_{i=1}^n X_i, \mathbb{R})$ by sums of
univariate continuous coordinate functions $\sum_{i=1}^n g_i(x_i)$, together with projection
cycles, Golomb duality ratios, weak duality, and the unconditional two-dimensional Rivlin–Sibner
formula under standard Lean axioms.

## Main declarations

* `ContinuousMap.coordSum`, `ContinuousMap.coordSumLinearMap`, `ContinuousMap.coordSumSubspace`:
  the continuous coordinate-sum map $x \mapsto \sum_{i=1}^n g_i(x_i)$, its $\mathbb{R}$-linear
  bundling, and the subspace $M_X \subseteq C(\prod_i X_i, \mathbb{R})$ of coordinate sums.
* `ContinuousMap.bestCoordSumError`: the best uniform coordinate-sum approximation error
  $E(f, X) = \inf_{h \in M_X} \|f - h\|_\infty$, together with complete seminorm, translation,
  homogeneity, Lipschitz continuity, and low-dimensional ($n = 0, 1$) identities.
* `Finsupp.IsMarginalZero`, `Finsupp.IsProjCycleVec`, `Finsupp.IsProjectionCycle`,
  `Finsupp.IsWeakProjectionCycle`, `Finsupp.IsMinimalProjectionCycle`,
  `Finsupp.IsMinimalProjCycleVec`, `Finsupp.IsOrthonormalProjCycleVec`: signed finitely supported
  weights with vanishing coordinate marginals, projection cycles, weak projection cycles, minimal
  projection cycles, and $\ell^1$-normalized projection cycle-vectors.
* `Finsupp.projCycleL1Norm`, `Finsupp.projCyclePairing`, `Finsupp.golombRatio`: the $\ell^1$ norm,
  duality pairing, and normalized Golomb functional $\langle w, f \rangle / \|w\|_1$, together with
  weak duality (`ContinuousMap.golombRatio_le_bestCoordSumError`) and the five-point planar
  benchmark separating weak projection cycles from strict projection cycles.
* `ContinuousMap.IsRectSupermodular`, `ContinuousMap.bestCoordSumError_eq_of_isRectSupermodular`:
  the unconditional Rivlin–Sibner formula
  $E(f, [0, 1]^2) = \tfrac{1}{4}(f(1, 1) - f(1, 0) - f(0, 1) + f(0, 0))$ for rectangularly
  supermodular continuous functions on $[0, 1]^2$, together with positive and negative benchmark
  witnesses establishing hypothesis sharpness.
-/

public section

/-! ### 1. Coordinate-sum subspace and best uniform approximation error -/

namespace ContinuousMap

section Topological

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]

private theorem continuous_coordSum_aux (g : ∀ i, C(X i, ℝ)) :
    Continuous (fun x : ∀ i, X i ↦ ∑ i, g i (x i)) := by
  classical
  have h : ∀ s : Finset (Fin n), Continuous (fun x : ∀ i, X i ↦ ∑ i ∈ s, g i (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((g a).continuous.comp (continuous_apply a)).add ih
  exact h Finset.univ

/-- The continuous function $x \mapsto \sum_{i=1}^n g_i(x_i)$ formed from an $n$-tuple of
univariate continuous coordinate functions $g_i \in C(X_i, \mathbb{R})$. -/
def coordSum (g : ∀ i, C(X i, ℝ)) : C(∀ i, X i, ℝ) where
  toFun x := ∑ i, g i (x i)
  continuous_toFun := continuous_coordSum_aux g

@[simp, grind =]
theorem coordSum_apply (g : ∀ i, C(X i, ℝ)) (x : ∀ i, X i) :
    coordSum g x = ∑ i, g i (x i) := by
  rfl

theorem coordSum_def (g : ∀ i, C(X i, ℝ)) :
    ⇑(coordSum g) = fun x ↦ ∑ i, g i (x i) := by
  rfl

@[simp]
theorem coordSum_zero : coordSum (0 : ∀ i, C(X i, ℝ)) = 0 := by
  ext x
  simp

@[simp]
theorem coordSum_add (g₁ g₂ : ∀ i, C(X i, ℝ)) :
    coordSum (g₁ + g₂) = coordSum g₁ + coordSum g₂ := by
  ext x
  simp [Finset.sum_add_distrib]

@[simp]
theorem coordSum_neg (g : ∀ i, C(X i, ℝ)) :
    coordSum (-g) = -coordSum g := by
  ext x
  simp [Finset.sum_neg_distrib]

@[simp]
theorem coordSum_sub (g₁ g₂ : ∀ i, C(X i, ℝ)) :
    coordSum (g₁ - g₂) = coordSum g₁ - coordSum g₂ := by
  ext x
  simp [sub_eq_add_neg]

@[simp]
theorem coordSum_smul (c : ℝ) (g : ∀ i, C(X i, ℝ)) :
    coordSum (c • g) = c • coordSum g := by
  ext x
  simp [Finset.mul_sum]

/-- The $\mathbb{R}$-linear map assembling univariate continuous functions into their coordinate
sum on $\prod_i X_i$. -/
def coordSumLinearMap (X : Fin n → Type*) [∀ i, TopologicalSpace (X i)] :
    (∀ i, C(X i, ℝ)) →ₗ[ℝ] C(∀ i, X i, ℝ) where
  toFun := coordSum
  map_add' := coordSum_add
  map_smul' := coordSum_smul

@[simp, grind =]
theorem coordSumLinearMap_apply (g : ∀ i, C(X i, ℝ)) :
    coordSumLinearMap X g = coordSum g := by
  rfl

/-- The $\mathbb{R}$-linear subspace of $C(\prod_{i=1}^n X_i, \mathbb{R})$ consisting of functions
representable as sums $\sum_{i=1}^n g_i(x_i)$ of continuous univariate coordinate functions. -/
def coordSumSubspace (X : Fin n → Type*) [∀ i, TopologicalSpace (X i)] :
    Submodule ℝ C(∀ i, X i, ℝ) :=
  LinearMap.range (coordSumLinearMap X)

theorem coordSumSubspace_def (X : Fin n → Type*) [∀ i, TopologicalSpace (X i)] :
    coordSumSubspace X = LinearMap.range (coordSumLinearMap X) := by
  rfl

theorem mem_coordSumSubspace_iff {h : C(∀ i, X i, ℝ)} :
    h ∈ coordSumSubspace X ↔ ∃ g : ∀ i, C(X i, ℝ), coordSum g = h := by
  exact LinearMap.mem_range

@[simp, grind ←]
theorem coordSum_mem_coordSumSubspace (g : ∀ i, C(X i, ℝ)) :
    coordSum g ∈ coordSumSubspace X :=
  mem_coordSumSubspace_iff.mpr ⟨g, rfl⟩

/-- When $n = 1$, every continuous function on $\prod_{i : \mathrm{Fin}\,1} X_i$ belongs to the
coordinate-sum subspace. -/
theorem mem_coordSumSubspace_of_eq_one (hn : n = 1) (f : C(∀ i, X i, ℝ)) :
    f ∈ coordSumSubspace X := by
  subst hn
  let e : (∀ i : Fin 1, X i) ≃ₜ X 0 := Homeomorph.piUnique X
  refine mem_coordSumSubspace_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact f.comp ⟨e.symm, e.symm.continuous⟩
  · ext x
    rw [coordSum_apply, Fin.sum_univ_one]
    change f (e.symm (x 0)) = f x
    have hx : e.symm (x 0) = x := e.symm_apply_apply x
    rw [hx]

/-- When $n = 1$, `coordSumSubspace X` equals the entire space
$C(\prod_{i : \mathrm{Fin}\,1} X_i, \mathbb{R})$. -/
theorem coordSumSubspace_eq_top_of_eq_one (hn : n = 1) :
    coordSumSubspace X = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ mem_coordSumSubspace_of_eq_one hn f

theorem coordSum_apply_fin_two {X : Fin 2 → Type*} [∀ i, TopologicalSpace (X i)]
    (g : ∀ i, C(X i, ℝ)) (x : ∀ i, X i) :
    coordSum g x = g 0 (x 0) + g 1 (x 1) := by
  rw [coordSum_apply, Fin.sum_univ_two]

theorem coordSum_apply_fin_three {X : Fin 3 → Type*} [∀ i, TopologicalSpace (X i)]
    (g : ∀ i, C(X i, ℝ)) (x : ∀ i, X i) :
    coordSum g x = g 0 (x 0) + g 1 (x 1) + g 2 (x 2) := by
  rw [coordSum_apply, Fin.sum_univ_three]

theorem coordSum_cons_two {Y : Type*} [TopologicalSpace Y]
    (φ ψ : C(Y, ℝ)) (x : Fin 2 → Y) :
    coordSum ![φ, ψ] x = φ (x 0) + ψ (x 1) := by
  rw [coordSum_apply_fin_two]
  rfl

theorem coordSum_cons_three {Y : Type*} [TopologicalSpace Y]
    (φ ψ ω : C(Y, ℝ)) (x : Fin 3 → Y) :
    coordSum ![φ, ψ, ω] x = φ (x 0) + ψ (x 1) + ω (x 2) := by
  rw [coordSum_apply_fin_three]
  rfl

end Topological

section Compact

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]

private theorem bddBelow_norm_sub_coordSum (f : C(∀ i, X i, ℝ)) :
    BddBelow (Set.range fun g : ∀ i, C(X i, ℝ) ↦ ‖f - coordSum g‖) :=
  ⟨0, Set.forall_mem_range.mpr fun g ↦ norm_nonneg (f - coordSum g)⟩

/-- The best uniform approximation error
$E(f, X) = \inf_{g_i \in C(X_i, \mathbb{R})} \|f - \sum_{i=1}^n g_i\|_\infty$ of a continuous
function $f \in C(\prod_{i=1}^n X_i, \mathbb{R})$ by coordinate sums. -/
noncomputable def bestCoordSumError (f : C(∀ i, X i, ℝ)) : ℝ :=
  Metric.infDist f (coordSumSubspace X : Set C(∀ i, X i, ℝ))

theorem bestCoordSumError_def (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = Metric.infDist f (coordSumSubspace X : Set C(∀ i, X i, ℝ)) := by
  rfl

/-- The best coordinate-sum uniform approximation error is always nonnegative. -/
theorem bestCoordSumError_nonneg (f : C(∀ i, X i, ℝ)) :
    0 ≤ bestCoordSumError f :=
  Metric.infDist_nonneg

/-- The best coordinate-sum approximation error is bounded above by the uniform norm of
$f - S_{\mathrm{coord}}(g)$ for every tuple of univariate approximants $g$. -/
theorem bestCoordSumError_le_norm_sub (f : C(∀ i, X i, ℝ)) (g : ∀ i, C(X i, ℝ)) :
    bestCoordSumError f ≤ ‖f - coordSum g‖ := by
  rw [bestCoordSumError_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (coordSum_mem_coordSumSubspace g)

theorem bestCoordSumError_le_norm_sub_three {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Fin 3 → Y, ℝ)) (φ ψ ω : C(Y, ℝ)) :
    bestCoordSumError f ≤ ‖f - coordSum ![φ, ψ, ω]‖ :=
  bestCoordSumError_le_norm_sub f ![φ, ψ, ω]

/-- The best coordinate-sum approximation error equals the infimum of
$\|f - S_{\mathrm{coord}}(g)\|$ over all $g \in \prod_i C(X_i, \mathbb{R})$. -/
theorem bestCoordSumError_eq_ciInf (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = ⨅ g : ∀ i, C(X i, ℝ), ‖f - coordSum g‖ := by
  rw [bestCoordSumError_def, Metric.infDist_eq_iInf]
  apply le_antisymm
  · refine le_ciInf fun g ↦ ?_
    have hbdd : BddBelow (Set.range fun h : (coordSumSubspace X : Set C(∀ i, X i, ℝ)) ↦
        dist f h.1) := ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
    calc
      (⨅ h : (coordSumSubspace X : Set C(∀ i, X i, ℝ)), dist f h)
          ≤ dist f (⟨coordSum g, coordSum_mem_coordSumSubspace g⟩ :
              (coordSumSubspace X : Set C(∀ i, X i, ℝ))) :=
        ciInf_le hbdd _
      _ = ‖f - coordSum g‖ := dist_eq_norm f (coordSum g)
  · refine le_ciInf fun ⟨h, hh⟩ ↦ ?_
    rcases mem_coordSumSubspace_iff.mp hh with ⟨g, rfl⟩
    rw [dist_eq_norm]
    exact ciInf_le (bddBelow_norm_sub_coordSum f) g

/-- Every function in the coordinate-sum subspace has zero best approximation error. -/
theorem bestCoordSumError_eq_zero_of_mem {f : C(∀ i, X i, ℝ)} (hf : f ∈ coordSumSubspace X) :
    bestCoordSumError f = 0 := by
  apply le_antisymm _ (bestCoordSumError_nonneg f)
  rw [bestCoordSumError_def]
  simpa using Metric.infDist_le_dist_of_mem (x := f) hf

@[simp]
theorem bestCoordSumError_zero : bestCoordSumError (0 : C(∀ i, X i, ℝ)) = 0 :=
  bestCoordSumError_eq_zero_of_mem (coordSumSubspace X).zero_mem

@[simp]
theorem bestCoordSumError_coordSum (g : ∀ i, C(X i, ℝ)) :
    bestCoordSumError (coordSum g) = 0 :=
  bestCoordSumError_eq_zero_of_mem (coordSum_mem_coordSumSubspace g)

/-- The best coordinate-sum approximation error is $1$-Lipschitz with respect to the uniform
norm on $C(\prod_i X_i, \mathbb{R})$. -/
theorem abs_bestCoordSumError_sub_le (f₁ f₂ : C(∀ i, X i, ℝ)) :
    |bestCoordSumError f₁ - bestCoordSumError f₂| ≤ ‖f₁ - f₂‖ := by
  rw [bestCoordSumError_def, bestCoordSumError_def, ← dist_eq_norm, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist,
    sub_le_iff_le_add'.mpr (by
      simpa [dist_comm] using
        Metric.infDist_le_infDist_add_dist (x := f₂) (y := f₁)
          (s := (coordSumSubspace X : Set C(∀ i, X i, ℝ))))⟩

/-- Adding a coordinate-sum function leaves the best coordinate-sum approximation error unchanged.
-/
theorem bestCoordSumError_add_coordSum (f : C(∀ i, X i, ℝ)) (g : ∀ i, C(X i, ℝ)) :
    bestCoordSumError (f + coordSum g) = bestCoordSumError f := by
  rw [bestCoordSumError_eq_ciInf, bestCoordSumError_eq_ciInf]
  apply le_antisymm
  · refine le_ciInf fun g' ↦ ?_
    have heq : f + coordSum g - coordSum (g' + g) = f - coordSum g' := by
      rw [coordSum_add]
      abel
    rw [← heq]
    exact ciInf_le (bddBelow_norm_sub_coordSum (f + coordSum g)) (g' + g)
  · refine le_ciInf fun g' ↦ ?_
    have heq : f - coordSum (g' - g) = f + coordSum g - coordSum g' := by
      rw [coordSum_sub]
      abel
    rw [← heq]
    exact ciInf_le (bddBelow_norm_sub_coordSum f) (g' - g)

theorem bestCoordSumError_sub_coordSum (f : C(∀ i, X i, ℝ)) (g : ∀ i, C(X i, ℝ)) :
    bestCoordSumError (f - coordSum g) = bestCoordSumError f := by
  simpa [sub_eq_add_neg] using bestCoordSumError_add_coordSum f (-g)

@[simp]
theorem bestCoordSumError_neg (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError (-f) = bestCoordSumError f := by
  rw [bestCoordSumError_eq_ciInf, bestCoordSumError_eq_ciInf]
  apply le_antisymm
  · refine le_ciInf fun g ↦ ?_
    have heq : ‖-f - coordSum (-g)‖ = ‖f - coordSum g‖ := by
      have h : -f - coordSum (-g) = -(f - coordSum g) := by
        rw [coordSum_neg]
        abel
      rw [h, norm_neg]
    rw [← heq]
    exact ciInf_le (bddBelow_norm_sub_coordSum (-f)) (-g)
  · refine le_ciInf fun g ↦ ?_
    have heq : ‖f - coordSum (-g)‖ = ‖-f - coordSum g‖ := by
      have h : f - coordSum (-g) = -(-f - coordSum g) := by
        rw [coordSum_neg]
        abel
      rw [h, norm_neg]
    rw [← heq]
    exact ciInf_le (bddBelow_norm_sub_coordSum f) (-g)

/-- Absolute homogeneity of the best coordinate-sum approximation error:
$E(c f, X) = |c| \, E(f, X)$. -/
theorem bestCoordSumError_smul (c : ℝ) (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError (c • f) = |c| * bestCoordSumError f := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [bestCoordSumError_eq_ciInf, bestCoordSumError_eq_ciInf]
    apply le_antisymm
    · rw [Real.mul_iInf_of_nonneg (abs_nonneg c)]
      refine le_ciInf fun g ↦ ?_
      have heq : ‖c • f - coordSum (c • g)‖ = |c| * ‖f - coordSum g‖ := by
        rw [coordSum_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
      rw [← heq]
      exact ciInf_le (bddBelow_norm_sub_coordSum (c • f)) (c • g)
    · rw [Real.mul_iInf_of_nonneg (abs_nonneg c)]
      refine le_ciInf fun g ↦ ?_
      have heq : |c| * ‖f - coordSum (c⁻¹ • g)‖ = ‖c • f - coordSum g‖ := by
        have h : c • (f - coordSum (c⁻¹ • g)) = c • f - coordSum g := by
          rw [smul_sub, ← coordSum_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
        rw [← Real.norm_eq_abs, ← norm_smul, h]
      rw [← heq]
      have hbdd : BddBelow (Set.range fun g' : ∀ i, C(X i, ℝ) ↦ |c| * ‖f - coordSum g'‖) :=
        ⟨0, Set.forall_mem_range.mpr fun g' ↦
          mul_nonneg (abs_nonneg c) (norm_nonneg (f - coordSum g'))⟩
      exact ciInf_le hbdd (c⁻¹ • g)

/-- Subadditivity of the best coordinate-sum approximation error:
$E(f_1 + f_2, X) \le E(f_1, X) + E(f_2, X)$. -/
theorem bestCoordSumError_add_le (f₁ f₂ : C(∀ i, X i, ℝ)) :
    bestCoordSumError (f₁ + f₂) ≤ bestCoordSumError f₁ + bestCoordSumError f₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : ⨅ g : ∀ i, C(X i, ℝ), ‖f₁ - coordSum g‖ < bestCoordSumError f₁ + ε / 2 := by
    rw [← bestCoordSumError_eq_ciInf]
    linarith
  have hlt₂ : ⨅ g : ∀ i, C(X i, ℝ), ‖f₂ - coordSum g‖ < bestCoordSumError f₂ + ε / 2 := by
    rw [← bestCoordSumError_eq_ciInf]
    linarith
  obtain ⟨g₁, hg₁⟩ := exists_lt_of_ciInf_lt hlt₁
  obtain ⟨g₂, hg₂⟩ := exists_lt_of_ciInf_lt hlt₂
  calc
    bestCoordSumError (f₁ + f₂) ≤ ‖(f₁ + f₂) - coordSum (g₁ + g₂)‖ :=
      bestCoordSumError_le_norm_sub (f₁ + f₂) (g₁ + g₂)
    _ = ‖(f₁ - coordSum g₁) + (f₂ - coordSum g₂)‖ := by
      congr 1
      rw [coordSum_add]
      abel
    _ ≤ ‖f₁ - coordSum g₁‖ + ‖f₂ - coordSum g₂‖ := norm_add_le _ _
    _ ≤ bestCoordSumError f₁ + bestCoordSumError f₂ + ε := by linarith

/-- When $n = 1$, every continuous function on the single-factor product is a univariate coordinate
function, so its best coordinate-sum approximation error vanishes. -/
theorem bestCoordSumError_eq_zero_of_eq_one (hn : n = 1) (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = 0 :=
  bestCoordSumError_eq_zero_of_mem (mem_coordSumSubspace_of_eq_one hn f)

/-- When $n = 0$, the empty-sum coordinate subspace reduces to `{0}` and
$E(f, \prod_{i : \mathrm{Fin}\,0} X_i) = \|f\|$. -/
theorem bestCoordSumError_of_eq_zero (hn : n = 0) (f : C(∀ i, X i, ℝ)) :
    bestCoordSumError f = ‖f‖ := by
  subst hn
  rw [bestCoordSumError_eq_ciInf]
  have hzero : ∀ g : ∀ i : Fin 0, C(X i, ℝ), coordSum g = 0 := fun g ↦ by
    ext x
    simp [coordSum_apply]
  simp [hzero]

end Compact

end ContinuousMap

/-! ### 2. Projection cycles, cycle-vectors, Golomb ratios, and weak duality -/

namespace Finsupp

section ProjectionCycles

variable {n : ℕ} {X : Fin n → Type*}

/-- A finitely supported real weight vector $w$ on $\prod_{i=1}^n X_i$ has vanishing coordinate
marginals if pushing $w$ forward along each coordinate projection $\pi_i(x) = x_i$ yields zero. -/
def IsMarginalZero (w : (∀ i, X i) →₀ ℝ) : Prop :=
  ∀ i : Fin n, w.mapDomain (fun x ↦ x i) = 0

theorem isMarginalZero_def (w : (∀ i, X i) →₀ ℝ) :
    IsMarginalZero w ↔ ∀ i : Fin n, w.mapDomain (fun x ↦ x i) = 0 := by
  rfl

@[simp]
theorem isMarginalZero_zero : IsMarginalZero (0 : (∀ i, X i) →₀ ℝ) := fun i ↦ by
  simp

theorem IsMarginalZero.add {w₁ w₂ : (∀ i, X i) →₀ ℝ}
    (h₁ : IsMarginalZero w₁) (h₂ : IsMarginalZero w₂) :
    IsMarginalZero (w₁ + w₂) := fun i ↦ by
  rw [mapDomain_add, h₁ i, h₂ i, add_zero]

theorem IsMarginalZero.smul (c : ℝ) {w : (∀ i, X i) →₀ ℝ} (hw : IsMarginalZero w) :
    IsMarginalZero (c • w) := fun i ↦ by
  rw [← lmapDomain_apply ℝ ℝ (fun x : ∀ j, X j ↦ x i), map_smul, lmapDomain_apply, hw i,
    smul_zero]

theorem IsMarginalZero.neg {w : (∀ i, X i) →₀ ℝ} (hw : IsMarginalZero w) :
    IsMarginalZero (-w) := by
  simpa using hw.smul (-1 : ℝ)

@[simp]
theorem isMarginalZero_neg_iff {w : (∀ i, X i) →₀ ℝ} :
    IsMarginalZero (-w) ↔ IsMarginalZero w :=
  ⟨fun h ↦ neg_neg w ▸ h.neg, IsMarginalZero.neg⟩

theorem IsMarginalZero.sub {w₁ w₂ : (∀ i, X i) →₀ ℝ}
    (h₁ : IsMarginalZero w₁) (h₂ : IsMarginalZero w₂) :
    IsMarginalZero (w₁ - w₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem isMarginalZero_smul_iff {c : ℝ} (hc : c ≠ 0) {w : (∀ i, X i) →₀ ℝ} :
    IsMarginalZero (c • w) ↔ IsMarginalZero w :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹, IsMarginalZero.smul c⟩

/-- The $\mathbb{R}$-submodule of finitely supported real weight vectors on $\prod_i X_i$ whose
coordinate marginals all vanish. -/
noncomputable def marginalZeroSubmodule (X : Fin n → Type*) :
    Submodule ℝ ((∀ i, X i) →₀ ℝ) where
  carrier := {w | IsMarginalZero w}
  zero_mem' := isMarginalZero_zero
  add_mem' := IsMarginalZero.add
  smul_mem' c _ hw := hw.smul c

@[simp, grind =]
theorem mem_marginalZeroSubmodule_iff {w : (∀ i, X i) →₀ ℝ} :
    w ∈ marginalZeroSubmodule X ↔ IsMarginalZero w := by
  rfl

theorem IsMarginalZero.sum {ι : Type*} {s : Finset ι} {f : ι → ((∀ i, X i) →₀ ℝ)}
    (hf : ∀ r ∈ s, IsMarginalZero (f r)) :
    IsMarginalZero (∑ r ∈ s, f r) :=
  (marginalZeroSubmodule X).sum_mem hf

private theorem mapDomain_eval_apply {w : (∀ i, X i) →₀ ℝ} (i : Fin n) [DecidableEq (X i)]
    (ξ : X i) :
    (w.mapDomain (fun x ↦ x i)) ξ = ∑ x ∈ w.support with x i = ξ, w x := by
  simp [mapDomain, Finsupp.sum, single_apply, Finset.sum_ite]

theorem isMarginalZero_iff_sum_support [∀ i, DecidableEq (X i)] {w : (∀ i, X i) →₀ ℝ} :
    IsMarginalZero w ↔ ∀ (i : Fin n) (ξ : X i), (∑ x ∈ w.support with x i = ξ, w x) = 0 := by
  simp [IsMarginalZero, Finsupp.ext_iff, mapDomain_eval_apply]

theorem IsMarginalZero.sum_filter_eq_zero {w : (∀ i, X i) →₀ ℝ} (hw : IsMarginalZero w)
    (i : Fin n) [DecidableEq (X i)] (s : Finset (∀ j, X j))
    (hs : (w.support : Set (∀ j, X j)) ⊆ (s : Set (∀ j, X j))) (ξ : X i) :
    (∑ x ∈ s with x i = ξ, w x) = 0 := by
  classical
  have hsub : w.support.filter (fun x ↦ x i = ξ) ⊆ s.filter (fun x ↦ x i = ξ) :=
    Finset.filter_subset_filter _ (Finset.coe_subset.mp hs)
  rw [← Finset.sum_subset hsub]
  · rw [← mapDomain_eval_apply, hw i, zero_apply]
  · intro x hx hnot
    rw [Finset.mem_filter] at hx hnot
    by_contra hwx
    exact hnot ⟨mem_support_iff.mpr hwx, hx.2⟩

theorem isMarginalZero_iff_sum_filter [∀ i, DecidableEq (X i)] {w : (∀ i, X i) →₀ ℝ}
    (s : Finset (∀ j, X j)) (hs : (w.support : Set (∀ j, X j)) ⊆ (s : Set (∀ j, X j))) :
    IsMarginalZero w ↔ ∀ (i : Fin n) (ξ : X i), (∑ x ∈ s with x i = ξ, w x) = 0 := by
  refine ⟨fun hw i ξ ↦ hw.sum_filter_eq_zero i s hs ξ, fun h ↦ ?_⟩
  rw [isMarginalZero_iff_sum_support]
  intro i ξ
  classical
  have hsub : w.support.filter (fun x ↦ x i = ξ) ⊆ s.filter (fun x ↦ x i = ξ) :=
    Finset.filter_subset_filter _ (Finset.coe_subset.mp hs)
  rw [Finset.sum_subset hsub]
  · exact h i ξ
  · intro x hx hnot
    rw [Finset.mem_filter] at hx hnot
    by_contra hwx
    exact hnot ⟨mem_support_iff.mpr hwx, hx.2⟩

/-- If $w$ has vanishing coordinate marginals and $x_0$ is the only point in the support of $w$
with $i$-th coordinate equal to $(x_0)_i$, then $w(x_0) = 0$. -/
theorem IsMarginalZero.apply_eq_zero_of_unique_coord {w : (∀ i, X i) →₀ ℝ}
    (hw : IsMarginalZero w) {x₀ : ∀ i, X i} {i : Fin n}
    (huniq : ∀ y ∈ w.support, y i = x₀ i → y = x₀) :
    w x₀ = 0 := by
  classical
  by_contra hx₀
  have hmem : x₀ ∈ w.support := mem_support_iff.mpr hx₀
  have hfilt : w.support.filter (fun y ↦ y i = x₀ i) = {x₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hyi⟩ ↦ huniq y hy hyi, fun hy ↦ by subst hy; exact ⟨hmem, rfl⟩⟩
  have hsum := hw.sum_filter_eq_zero i w.support Set.Subset.rfl (x₀ i)
  rw [hfilt, Finset.sum_singleton] at hsum
  exact hx₀ hsum

/-- Every point $x$ in the support of a marginal-zero weight vector $w$ shares each coordinate
hyperplane $y_i = x_i$ with another support point $y \neq x$ of strictly opposite weight sign. -/
theorem IsMarginalZero.exists_mem_support_mul_neg {w : (∀ i, X i) →₀ ℝ}
    (hw : IsMarginalZero w) {x : ∀ i, X i} (hx : x ∈ w.support) (i : Fin n) :
    ∃ y ∈ w.support, y ≠ x ∧ y i = x i ∧ w y * w x < 0 := by
  classical
  have hwx : w x ≠ 0 := mem_support_iff.mp hx
  have hsum := hw.sum_filter_eq_zero i w.support Set.Subset.rfl (x i)
  have hmem : x ∈ w.support.filter (fun y ↦ y i = x i) :=
    Finset.mem_filter.mpr ⟨hx, rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  by_contra! hall
  have hnonneg : 0 ≤ ∑ y ∈ (w.support.filter (fun y ↦ y i = x i)).erase x, w y * w x := by
    refine Finset.sum_nonneg fun y hy ↦ ?_
    obtain ⟨hne, hyf⟩ := Finset.mem_erase.mp hy
    obtain ⟨hys, hyi⟩ := Finset.mem_filter.mp hyf
    exact hall y hys hne hyi
  rw [← Finset.sum_mul] at hnonneg
  have hzero : (w x + ∑ y ∈ (w.support.filter (fun y ↦ y i = x i)).erase x, w y) * w x = 0 := by
    rw [hsum, zero_mul]
  rw [add_mul] at hzero
  have hpos : 0 < w x * w x := mul_self_pos.mpr hwx
  linarith

/-- A projection cycle-vector on $\prod_{i=1}^n X_i$ is a nonzero finitely supported real weight
vector with vanishing coordinate marginals. -/
def IsProjCycleVec (w : (∀ i, X i) →₀ ℝ) : Prop :=
  w ≠ 0 ∧ IsMarginalZero w

theorem isProjCycleVec_def (w : (∀ i, X i) →₀ ℝ) :
    IsProjCycleVec w ↔ w ≠ 0 ∧ IsMarginalZero w := by
  rfl

@[simp]
theorem not_isProjCycleVec_zero : ¬ IsProjCycleVec (0 : (∀ i, X i) →₀ ℝ) :=
  fun ⟨h, _⟩ ↦ h rfl

theorem IsProjCycleVec.ne_zero {w : (∀ i, X i) →₀ ℝ} (hw : IsProjCycleVec w) : w ≠ 0 :=
  hw.1

theorem IsProjCycleVec.isMarginalZero {w : (∀ i, X i) →₀ ℝ} (hw : IsProjCycleVec w) :
    IsMarginalZero w :=
  hw.2

theorem IsProjCycleVec.neg {w : (∀ i, X i) →₀ ℝ} (hw : IsProjCycleVec w) :
    IsProjCycleVec (-w) :=
  ⟨neg_ne_zero.mpr hw.1, hw.2.neg⟩

@[simp]
theorem isProjCycleVec_neg_iff {w : (∀ i, X i) →₀ ℝ} :
    IsProjCycleVec (-w) ↔ IsProjCycleVec w :=
  ⟨fun h ↦ neg_neg w ▸ h.neg, IsProjCycleVec.neg⟩

theorem IsProjCycleVec.smul {c : ℝ} (hc : c ≠ 0) {w : (∀ i, X i) →₀ ℝ} (hw : IsProjCycleVec w) :
    IsProjCycleVec (c • w) :=
  ⟨smul_ne_zero hc hw.1, hw.2.smul c⟩

/-- When $n = 1$, no projection cycle-vector exists on $\prod_{i : \mathrm{Fin}\,1} X_i$. -/
theorem not_isProjCycleVec_of_eq_one (hn : n = 1) (w : (∀ i, X i) →₀ ℝ) :
    ¬ IsProjCycleVec w := by
  subst hn
  rintro ⟨hw0, hmarg⟩
  apply hw0
  ext x
  have hinj : Function.Injective (fun y : ∀ i : Fin 1, X i ↦ y 0) := fun y₁ y₂ h ↦ by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h
  have h := congr_arg (fun v : X 0 →₀ ℝ ↦ v (x 0)) (hmarg 0)
  rwa [mapDomain_apply_of_injective hinj w x, zero_apply] at h

/-- A finite set $p \subseteq \prod_{i=1}^n X_i$ is a projection cycle if $p$ is the exact support
of a projection cycle-vector. -/
def IsProjectionCycle (p : Finset (∀ i, X i)) : Prop :=
  ∃ w : (∀ i, X i) →₀ ℝ, IsProjCycleVec w ∧ w.support = p

theorem isProjectionCycle_def (p : Finset (∀ i, X i)) :
    IsProjectionCycle p ↔ ∃ w : (∀ i, X i) →₀ ℝ, IsProjCycleVec w ∧ w.support = p := by
  rfl

@[simp]
theorem not_isProjectionCycle_empty : ¬ IsProjectionCycle (∅ : Finset (∀ i, X i)) := by
  rintro ⟨w, ⟨hw, _⟩, hsupp⟩
  exact hw (support_eq_empty.mp hsupp)

theorem IsProjCycleVec.isProjectionCycle_support {w : (∀ i, X i) →₀ ℝ} (hw : IsProjCycleVec w) :
    IsProjectionCycle w.support :=
  ⟨w, hw, rfl⟩

/-- A finite set $p \subseteq \prod_{i=1}^n X_i$ is a weak projection cycle if $p$ contains the
support of some projection cycle-vector (allowing zero-weight points in $p$). -/
def IsWeakProjectionCycle (p : Finset (∀ i, X i)) : Prop :=
  ∃ w : (∀ i, X i) →₀ ℝ, IsProjCycleVec w ∧ (w.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i))

theorem isWeakProjectionCycle_def (p : Finset (∀ i, X i)) :
    IsWeakProjectionCycle p ↔
      ∃ w : (∀ i, X i) →₀ ℝ,
        IsProjCycleVec w ∧ (w.support : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) := by
  rfl

/-- Every projection cycle is a weak projection cycle. -/
theorem IsProjectionCycle.isWeakProjectionCycle {p : Finset (∀ i, X i)}
    (hp : IsProjectionCycle p) : IsWeakProjectionCycle p := by
  rcases hp with ⟨w, hw, rfl⟩
  exact ⟨w, hw, Set.Subset.rfl⟩

theorem IsWeakProjectionCycle.mono {p q : Finset (∀ i, X i)}
    (hp : IsWeakProjectionCycle p) (hpq : (p : Set (∀ i, X i)) ⊆ (q : Set (∀ i, X i))) :
    IsWeakProjectionCycle q := by
  rcases hp with ⟨w, hw, hsub⟩
  exact ⟨w, hw, hsub.trans hpq⟩

/-- A finite set is a weak projection cycle if and only if it contains a projection cycle. -/
theorem isWeakProjectionCycle_iff_exists_isProjectionCycle {p : Finset (∀ i, X i)} :
    IsWeakProjectionCycle p ↔
      ∃ q : Finset (∀ i, X i),
        IsProjectionCycle q ∧ (q : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hsub⟩
    exact ⟨w.support, ⟨w, hw, rfl⟩, hsub⟩
  · rintro ⟨q, ⟨w, hw, rfl⟩, hsub⟩
    exact ⟨w, hw, hsub⟩

/-- A projection cycle $p$ is minimal if no proper subset of $p$ is a projection cycle. -/
def IsMinimalProjectionCycle (p : Finset (∀ i, X i)) : Prop :=
  IsProjectionCycle p ∧
    ∀ q : Finset (∀ i, X i), IsProjectionCycle q →
      (q : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) → q = p

theorem isMinimalProjectionCycle_def (p : Finset (∀ i, X i)) :
    IsMinimalProjectionCycle p ↔
      IsProjectionCycle p ∧
        ∀ q : Finset (∀ i, X i), IsProjectionCycle q →
          (q : Set (∀ i, X i)) ⊆ (p : Set (∀ i, X i)) → q = p := by
  rfl

theorem IsMinimalProjectionCycle.isProjectionCycle {p : Finset (∀ i, X i)}
    (hp : IsMinimalProjectionCycle p) : IsProjectionCycle p :=
  hp.1

/-- A projection cycle-vector $w$ is minimal if its support is a minimal projection cycle. -/
def IsMinimalProjCycleVec (w : (∀ i, X i) →₀ ℝ) : Prop :=
  IsProjCycleVec w ∧ IsMinimalProjectionCycle w.support

theorem isMinimalProjCycleVec_def (w : (∀ i, X i) →₀ ℝ) :
    IsMinimalProjCycleVec w ↔ IsProjCycleVec w ∧ IsMinimalProjectionCycle w.support := by
  rfl

theorem IsMinimalProjCycleVec.isProjCycleVec {w : (∀ i, X i) →₀ ℝ}
    (hw : IsMinimalProjCycleVec w) : IsProjCycleVec w :=
  hw.1

theorem IsMinimalProjCycleVec.isMinimalProjectionCycle_support {w : (∀ i, X i) →₀ ℝ}
    (hw : IsMinimalProjCycleVec w) : IsMinimalProjectionCycle w.support :=
  hw.2

theorem IsMinimalProjCycleVec.neg {w : (∀ i, X i) →₀ ℝ} (hw : IsMinimalProjCycleVec w) :
    IsMinimalProjCycleVec (-w) :=
  ⟨hw.1.neg, by simpa using hw.2⟩

theorem IsMinimalProjCycleVec.smul {c : ℝ} (hc : c ≠ 0) {w : (∀ i, X i) →₀ ℝ}
    (hw : IsMinimalProjCycleVec w) : IsMinimalProjCycleVec (c • w) :=
  ⟨hw.1.smul hc, by simpa [support_smul_eq hc] using hw.2⟩

/-- In positive dimension $n \ge 1$, every projection cycle has at least $4$ points. -/
theorem IsProjectionCycle.four_le_card (hn : 0 < n) {p : Finset (∀ i, X i)}
    (hp : IsProjectionCycle p) : 4 ≤ p.card := by
  classical
  rcases hp with ⟨w, ⟨hw0, hmarg⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := support_nonempty_iff.mpr hw0
  obtain ⟨x₁, hx₁, hne₁₀, _, _⟩ := hmarg.exists_mem_support_mul_neg hx₀ ⟨0, hn⟩
  have h2 : 2 ≤ w.support.card := Finset.one_lt_card.mpr ⟨x₁, hx₁, x₀, hx₀, hne₁₀⟩
  by_contra hlt
  push Not at hlt
  interval_cases hcard : w.support.card
  · obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨i, hai⟩ := Function.ne_iff.mp hab
    have hwa : w a = 0 := hmarg.apply_eq_zero_of_unique_coord (i := i) fun y hy hyi ↦ by
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rfl
      · exact False.elim (hai hyi.symm)
    exact (mem_support_iff.mp (hsupp ▸ Finset.mem_insert_self a {b})) hwa
  · obtain ⟨a, b, c, hab, _, _, hsupp⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨i, hai⟩ := Function.ne_iff.mp hab
    by_cases hci : c i = a i
    · have hcb : c i ≠ b i := fun h ↦ hai (hci.symm.trans h)
      have hwb : w b = 0 := hmarg.apply_eq_zero_of_unique_coord (i := i) fun y hy hyi ↦ by
        rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact False.elim (hai hyi)
        · rfl
        · exact False.elim (hcb hyi)
      have hbmem : b ∈ w.support := hsupp ▸ by simp
      exact (mem_support_iff.mp hbmem) hwb
    · have hwa : w a = 0 := hmarg.apply_eq_zero_of_unique_coord (i := i) fun y hy hyi ↦ by
        rw [hsupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · rfl
        · exact False.elim (hai hyi.symm)
        · exact False.elim (hci hyi)
      have hamem : a ∈ w.support := hsupp ▸ by simp
      exact (mem_support_iff.mp hamem) hwa

/-- In positive dimension $n \ge 1$, any projection cycle of cardinality at most $4$ is minimal. -/
theorem IsProjectionCycle.isMinimalProjectionCycle_of_card_le_four (hn : 0 < n)
    {p : Finset (∀ i, X i)} (hp : IsProjectionCycle p) (hcard : p.card ≤ 4) :
    IsMinimalProjectionCycle p := by
  classical
  refine ⟨hp, fun q hq hqp ↦ ?_⟩
  have h4 : 4 ≤ q.card := hq.four_le_card hn
  exact Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hqp) (le_trans hcard h4)

/-- The $\ell^1$ norm $\sum_{x \in \mathrm{supp}(w)} |w(x)|$ of a finitely supported weight
vector. -/
noncomputable def projCycleL1Norm (w : (∀ i, X i) →₀ ℝ) : ℝ :=
  w.sum fun _ a ↦ |a|

theorem projCycleL1Norm_def (w : (∀ i, X i) →₀ ℝ) :
    projCycleL1Norm w = w.sum fun _ a ↦ |a| := by
  rfl

theorem projCycleL1Norm_eq_sum_support (w : (∀ i, X i) →₀ ℝ) :
    projCycleL1Norm w = ∑ x ∈ w.support, |w x| := by
  rfl

@[simp]
theorem projCycleL1Norm_zero : projCycleL1Norm (0 : (∀ i, X i) →₀ ℝ) = 0 := by
  simp [projCycleL1Norm]

theorem projCycleL1Norm_nonneg (w : (∀ i, X i) →₀ ℝ) : 0 ≤ projCycleL1Norm w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem projCycleL1Norm_eq_zero_iff {w : (∀ i, X i) →₀ ℝ} :
    projCycleL1Norm w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ projCycleL1Norm_zero⟩
  ext x
  by_contra hx
  have hpos : 0 < |w x| := abs_pos.mpr hx
  have hle : |w x| ≤ ∑ y ∈ w.support, |w y| :=
    Finset.single_le_sum (f := fun y ↦ |w y|) (fun _ _ ↦ abs_nonneg _) (mem_support_iff.mpr hx)
  rw [← projCycleL1Norm_eq_sum_support] at hle
  linarith

theorem projCycleL1Norm_pos_iff {w : (∀ i, X i) →₀ ℝ} :
    0 < projCycleL1Norm w ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (projCycleL1Norm_nonneg w), ne_comm, ne_eq,
    projCycleL1Norm_eq_zero_iff]

@[simp]
theorem projCycleL1Norm_neg (w : (∀ i, X i) →₀ ℝ) :
    projCycleL1Norm (-w) = projCycleL1Norm w := by
  simp [projCycleL1Norm_eq_sum_support]

theorem projCycleL1Norm_smul (c : ℝ) (w : (∀ i, X i) →₀ ℝ) :
    projCycleL1Norm (c • w) = |c| * projCycleL1Norm w := by
  by_cases hc : c = 0
  · subst hc
    simp
  · simp [projCycleL1Norm_eq_sum_support, support_smul_eq hc, abs_mul, Finset.mul_sum]

theorem projCycleL1Norm_add_le (w₁ w₂ : (∀ i, X i) →₀ ℝ) :
    projCycleL1Norm (w₁ + w₂) ≤ projCycleL1Norm w₁ + projCycleL1Norm w₂ := by
  classical
  let s := w₁.support ∪ w₂.support
  have hs₁ : w₁.support ⊆ s := Finset.subset_union_left
  have hs₂ : w₂.support ⊆ s := Finset.subset_union_right
  have hs₁₂ : (w₁ + w₂).support ⊆ s := support_add.trans Finset.Subset.rfl
  have hsum (u : (∀ i, X i) →₀ ℝ) (hu : u.support ⊆ s) :
      projCycleL1Norm u = ∑ x ∈ s, |u x| := by
    rw [projCycleL1Norm_eq_sum_support]
    exact Finset.sum_subset hu fun x _ hnot ↦ by simp [notMem_support_iff.mp hnot]
  rw [hsum (w₁ + w₂) hs₁₂, hsum w₁ hs₁, hsum w₂ hs₂, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_add_le (w₁ x) (w₂ x)

theorem projCycleL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ((∀ i, X i) →₀ ℝ)) :
    projCycleL1Norm (∑ r ∈ s, f r) ≤ ∑ r ∈ s, projCycleL1Norm (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [projCycleL1Norm_add_le (f a) (∑ r ∈ s, f r)]

/-- A projection cycle-vector is orthonormal if its $\ell^1$ norm equals $1$. -/
def IsOrthonormalProjCycleVec (w : (∀ i, X i) →₀ ℝ) : Prop :=
  IsProjCycleVec w ∧ projCycleL1Norm w = 1

theorem isOrthonormalProjCycleVec_def (w : (∀ i, X i) →₀ ℝ) :
    IsOrthonormalProjCycleVec w ↔ IsProjCycleVec w ∧ projCycleL1Norm w = 1 := by
  rfl

theorem IsOrthonormalProjCycleVec.isProjCycleVec {w : (∀ i, X i) →₀ ℝ}
    (hw : IsOrthonormalProjCycleVec w) : IsProjCycleVec w :=
  hw.1

theorem IsOrthonormalProjCycleVec.projCycleL1Norm_eq_one {w : (∀ i, X i) →₀ ℝ}
    (hw : IsOrthonormalProjCycleVec w) : projCycleL1Norm w = 1 :=
  hw.2

theorem IsOrthonormalProjCycleVec.neg {w : (∀ i, X i) →₀ ℝ}
    (hw : IsOrthonormalProjCycleVec w) : IsOrthonormalProjCycleVec (-w) :=
  ⟨hw.1.neg, by rw [projCycleL1Norm_neg, hw.2]⟩

theorem IsProjCycleVec.isOrthonormalProjCycleVec_normalize {w : (∀ i, X i) →₀ ℝ}
    (hw : IsProjCycleVec w) :
    IsOrthonormalProjCycleVec ((projCycleL1Norm w)⁻¹ • w) := by
  have hpos : 0 < projCycleL1Norm w := projCycleL1Norm_pos_iff.mpr hw.1
  refine ⟨hw.smul (inv_ne_zero hpos.ne'), ?_⟩
  rw [projCycleL1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- The canonical bilinear pairing $\langle w, f \rangle = \sum_{x \in \mathrm{supp}(w)} w(x) f(x)$
between a finitely supported weight vector $w$ and a real-valued function $f$. -/
noncomputable def projCyclePairing (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) : ℝ :=
  w.sum fun x a ↦ a * f x

theorem projCyclePairing_def (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing w f = w.sum fun x a ↦ a * f x := by
  rfl

theorem projCyclePairing_eq_sum_support (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing w f = ∑ x ∈ w.support, w x * f x := by
  rfl

@[simp]
theorem projCyclePairing_zero_left (f : (∀ i, X i) → ℝ) :
    projCyclePairing (0 : (∀ i, X i) →₀ ℝ) f = 0 := by
  simp [projCyclePairing]

@[simp]
theorem projCyclePairing_zero_right (w : (∀ i, X i) →₀ ℝ) :
    projCyclePairing w 0 = 0 := by
  simp [projCyclePairing]

@[simp]
theorem projCyclePairing_single (x : ∀ i, X i) (a : ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing (single x a) f = a * f x := by
  simp [projCyclePairing]

theorem projCyclePairing_add_left (w₁ w₂ : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing (w₁ + w₂) f = projCyclePairing w₁ f + projCyclePairing w₂ f :=
  sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem projCyclePairing_sum_left {ι : Type*} (s : Finset ι)
    (u : ι → ((∀ i, X i) →₀ ℝ)) (f : (∀ i, X i) → ℝ) :
    projCyclePairing (∑ r ∈ s, u r) f = ∑ r ∈ s, projCyclePairing (u r) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, projCyclePairing_add_left, ih]

@[simp]
theorem projCyclePairing_neg_left (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing (-w) f = -projCyclePairing w f := by
  have h := projCyclePairing_add_left w (-w) f
  rw [add_neg_cancel, projCyclePairing_zero_left] at h
  linarith

theorem projCyclePairing_sub_left (w₁ w₂ : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing (w₁ - w₂) f = projCyclePairing w₁ f - projCyclePairing w₂ f := by
  rw [sub_eq_add_neg, projCyclePairing_add_left, projCyclePairing_neg_left, sub_eq_add_neg]

theorem projCyclePairing_smul_left (c : ℝ) (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing (c • w) f = c * projCyclePairing w f := by
  rw [projCyclePairing, sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.sum,
    projCyclePairing_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

theorem projCyclePairing_add_right (w : (∀ i, X i) →₀ ℝ) (f₁ f₂ : (∀ i, X i) → ℝ) :
    projCyclePairing w (f₁ + f₂) = projCyclePairing w f₁ + projCyclePairing w f₂ := by
  simp [projCyclePairing_eq_sum_support, mul_add, Finset.sum_add_distrib]

@[simp]
theorem projCyclePairing_neg_right (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing w (-f) = -projCyclePairing w f := by
  simp [projCyclePairing_eq_sum_support, Finset.sum_neg_distrib]

theorem projCyclePairing_sub_right (w : (∀ i, X i) →₀ ℝ) (f₁ f₂ : (∀ i, X i) → ℝ) :
    projCyclePairing w (f₁ - f₂) = projCyclePairing w f₁ - projCyclePairing w f₂ := by
  simp [projCyclePairing_eq_sum_support, mul_sub, Finset.sum_sub_distrib]

theorem projCyclePairing_smul_right (c : ℝ) (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    projCyclePairing w (c • f) = c * projCyclePairing w f := by
  simp only [projCyclePairing_eq_sum_support, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

theorem abs_projCyclePairing_le_of_bound (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ)
    {M : ℝ} (hf : ∀ x ∈ w.support, |f x| ≤ M) :
    |projCyclePairing w f| ≤ projCycleL1Norm w * M := by
  calc
    |projCyclePairing w f| = |∑ x ∈ w.support, w x * f x| := rfl
    _ ≤ ∑ x ∈ w.support, |w x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ w.support, |w x| * |f x| := by simp [abs_mul]
    _ ≤ ∑ x ∈ w.support, |w x| * M :=
      Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _)
    _ = projCycleL1Norm w * M := by rw [← Finset.sum_mul, projCycleL1Norm_eq_sum_support]

/-- Any weight vector with vanishing coordinate marginals annihilates every coordinate sum
$x \mapsto \sum_{i=1}^n g_i(x_i)$. -/
theorem IsMarginalZero.projCyclePairing_coordSum_eq_zero {w : (∀ i, X i) →₀ ℝ}
    (hw : IsMarginalZero w) (g : ∀ i, X i → ℝ) :
    projCyclePairing w (fun x ↦ ∑ i, g i (x i)) = 0 := by
  rw [projCyclePairing_eq_sum_support]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmap :
      (w.mapDomain (fun x ↦ x i)).sum (fun ξ c ↦ c * g i ξ) =
        w.sum (fun x a ↦ a * g i (x i)) :=
    sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  change w.sum (fun x a ↦ a * g i (x i)) = 0
  rw [← hmap, hw i, sum_zero_index]

/-- The normalized Golomb ratio $\langle w, f \rangle / \|w\|_1$ associated to a finitely supported
weight vector $w$ and a function $f$. -/
noncomputable def golombRatio (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) : ℝ :=
  projCyclePairing w f / projCycleL1Norm w

theorem golombRatio_def (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    golombRatio w f = projCyclePairing w f / projCycleL1Norm w := by
  rfl

@[simp]
theorem golombRatio_zero_left (f : (∀ i, X i) → ℝ) :
    golombRatio (0 : (∀ i, X i) →₀ ℝ) f = 0 := by
  simp [golombRatio]

@[simp]
theorem golombRatio_zero_right (w : (∀ i, X i) →₀ ℝ) :
    golombRatio w 0 = 0 := by
  simp [golombRatio]

@[simp]
theorem golombRatio_neg_left (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    golombRatio (-w) f = -golombRatio w f := by
  simp [golombRatio, neg_div]

@[simp]
theorem golombRatio_neg_right (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ) :
    golombRatio w (-f) = -golombRatio w f := by
  simp [golombRatio, neg_div]

theorem golombRatio_smul_pos {c : ℝ} (hc : 0 < c) (w : (∀ i, X i) →₀ ℝ)
    (f : (∀ i, X i) → ℝ) :
    golombRatio (c • w) f = golombRatio w f := by
  rw [golombRatio, projCyclePairing_smul_left, projCycleL1Norm_smul, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne', golombRatio]

/-- For an orthonormal projection cycle-vector, the normalized Golomb ratio reduces directly to
the duality pairing $\langle w, f \rangle$. -/
theorem IsOrthonormalProjCycleVec.golombRatio_eq_pairing {w : (∀ i, X i) →₀ ℝ}
    (hw : IsOrthonormalProjCycleVec w) (f : (∀ i, X i) → ℝ) :
    golombRatio w f = projCyclePairing w f := by
  rw [golombRatio, hw.projCycleL1Norm_eq_one, div_one]

/-- If $|f(x)| \le M$ on $\mathrm{supp}(w)$ with $M \ge 0$, then $|\Phi_f(w)| \le M$. -/
theorem abs_golombRatio_le_of_bound (w : (∀ i, X i) →₀ ℝ) (f : (∀ i, X i) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ w.support, |f x| ≤ M) :
    |golombRatio w f| ≤ M := by
  by_cases hw : w = 0
  · subst hw
    simpa using hM
  · have hpos : 0 < projCycleL1Norm w := projCycleL1Norm_pos_iff.mpr hw
    rw [golombRatio, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    simpa [mul_comm] using abs_projCyclePairing_le_of_bound w f hf

/-- If $|f_1(x) - f_2(x)| \le M$ on $\mathrm{supp}(w)$ with $M \ge 0$, then
$|\Phi_{f_1}(w) - \Phi_{f_2}(w)| \le M$. -/
theorem abs_golombRatio_sub_le_of_bound (w : (∀ i, X i) →₀ ℝ) (f₁ f₂ : (∀ i, X i) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ w.support, |f₁ x - f₂ x| ≤ M) :
    |golombRatio w f₁ - golombRatio w f₂| ≤ M := by
  have heq : golombRatio w f₁ - golombRatio w f₂ = golombRatio w (f₁ - f₂) := by
    rw [golombRatio, golombRatio, golombRatio, ← sub_div, projCyclePairing_sub_right]
  rw [heq]
  exact abs_golombRatio_le_of_bound w (f₁ - f₂) hM hf

end ProjectionCycles

/-! #### Planar rectangular cycles and the five-point weak-vs-strict benchmark -/

section PlanarCycles

/-- The four-corner alternating weight vector
$\delta_{(x_1, y_1)} - \delta_{(x_1, y_0)} - \delta_{(x_0, y_1)} + \delta_{(x_0, y_0)}$ on
$Y^2$. -/
noncomputable def rectCycleVec {Y : Type*} (x₀ x₁ y₀ y₁ : Y) : (Fin 2 → Y) →₀ ℝ :=
  single ![x₁, y₁] 1 - single ![x₁, y₀] 1 - single ![x₀, y₁] 1 + single ![x₀, y₀] 1

theorem rectCycleVec_def {Y : Type*} (x₀ x₁ y₀ y₁ : Y) :
    rectCycleVec x₀ x₁ y₀ y₁ =
      single ![x₁, y₁] 1 - single ![x₁, y₀] 1 - single ![x₀, y₁] 1 + single ![x₀, y₀] 1 := by
  rfl

theorem isMarginalZero_rectCycleVec {Y : Type*} (x₀ x₁ y₀ y₁ : Y) :
    IsMarginalZero (rectCycleVec x₀ x₁ y₀ y₁) := by
  intro i
  rw [← lmapDomain_apply ℝ ℝ (fun x : Fin 2 → Y ↦ x i), rectCycleVec_def,
    map_add, map_sub, map_sub]
  simp only [lmapDomain_apply, mapDomain_single]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      abel

theorem projCyclePairing_rectCycleVec {Y : Type*} (x₀ x₁ y₀ y₁ : Y)
    (f : (Fin 2 → Y) → ℝ) :
    projCyclePairing (rectCycleVec x₀ x₁ y₀ y₁) f =
      f ![x₁, y₁] - f ![x₁, y₀] - f ![x₀, y₁] + f ![x₀, y₀] := by
  simp [rectCycleVec, projCyclePairing_add_left, projCyclePairing_sub_left]

private theorem rectCycleVec_corners_eval {Y : Type*} {x₀ x₁ y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    rectCycleVec x₀ x₁ y₀ y₁ ![x₀, y₀] = 1 ∧
    rectCycleVec x₀ x₁ y₀ y₁ ![x₀, y₁] = -1 ∧
    rectCycleVec x₀ x₁ y₀ y₁ ![x₁, y₀] = -1 ∧
    rectCycleVec x₀ x₁ y₀ y₁ ![x₁, y₁] = 1 := by
  classical
  have h10 : (![x₁, y₁] : Fin 2 → Y) ≠ ![x₁, y₀] := fun h ↦ hy (congr_fun h 1).symm
  have h01 : (![x₁, y₁] : Fin 2 → Y) ≠ ![x₀, y₁] := fun h ↦ hx (congr_fun h 0).symm
  have h00 : (![x₁, y₁] : Fin 2 → Y) ≠ ![x₀, y₀] := fun h ↦ hx (congr_fun h 0).symm
  have h10_01 : (![x₁, y₀] : Fin 2 → Y) ≠ ![x₀, y₁] := fun h ↦ hx (congr_fun h 0).symm
  have h10_00 : (![x₁, y₀] : Fin 2 → Y) ≠ ![x₀, y₀] := fun h ↦ hx (congr_fun h 0).symm
  have h01_00 : (![x₀, y₁] : Fin 2 → Y) ≠ ![x₀, y₀] := fun h ↦ hy (congr_fun h 1).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rectCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, single_apply,
      h00, h10_00, h01_00, ↓reduceIte]
    norm_num
  · simp only [rectCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, single_apply,
      h01, h10_01, h01_00.symm, ↓reduceIte]
    norm_num
  · simp only [rectCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, single_apply,
      h10, h10_01.symm, h10_00.symm, ↓reduceIte]
    norm_num
  · simp only [rectCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, single_apply,
      h10.symm, h01.symm, h00.symm, ↓reduceIte]
    norm_num

theorem support_rectCycleVec {Y : Type*} [DecidableEq Y] {x₀ x₁ y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    (rectCycleVec x₀ x₁ y₀ y₁).support = {![x₀, y₀], ![x₀, y₁], ![x₁, y₀], ![x₁, y₁]} := by
  obtain ⟨e00, e01, e10, e11⟩ := rectCycleVec_corners_eval hx hy
  ext p
  simp only [mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hp00 : p = ![x₀, y₀]
  · subst hp00; simp [e00]
  by_cases hp01 : p = ![x₀, y₁]
  · subst hp01; simp [e01]
  by_cases hp10 : p = ![x₁, y₀]
  · subst hp10; simp [e10]
  by_cases hp11 : p = ![x₁, y₁]
  · subst hp11; simp [e11]
  · simp only [rectCycleVec, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, single_apply,
      Ne.symm hp11, Ne.symm hp10, Ne.symm hp01, Ne.symm hp00, ↓reduceIte, hp00, hp01, hp10, hp11,
      or_self]
    norm_num

theorem isProjCycleVec_rectCycleVec {Y : Type*} {x₀ x₁ y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    IsProjCycleVec (rectCycleVec x₀ x₁ y₀ y₁) := by
  classical
  refine ⟨?_, isMarginalZero_rectCycleVec x₀ x₁ y₀ y₁⟩
  rw [← support_nonempty_iff, support_rectCycleVec hx hy]
  simp

theorem projCycleL1Norm_rectCycleVec {Y : Type*} {x₀ x₁ y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    projCycleL1Norm (rectCycleVec x₀ x₁ y₀ y₁) = 4 := by
  classical
  obtain ⟨e00, e01, e10, e11⟩ := rectCycleVec_corners_eval hx hy
  have h10 : (![x₁, y₁] : Fin 2 → Y) ≠ ![x₁, y₀] := fun h ↦ hy (congr_fun h 1).symm
  have h01 : (![x₁, y₁] : Fin 2 → Y) ≠ ![x₀, y₁] := fun h ↦ hx (congr_fun h 0).symm
  have h00 : (![x₁, y₁] : Fin 2 → Y) ≠ ![x₀, y₀] := fun h ↦ hx (congr_fun h 0).symm
  have h10_01 : (![x₁, y₀] : Fin 2 → Y) ≠ ![x₀, y₁] := fun h ↦ hx (congr_fun h 0).symm
  have h10_00 : (![x₁, y₀] : Fin 2 → Y) ≠ ![x₀, y₀] := fun h ↦ hx (congr_fun h 0).symm
  have h01_00 : (![x₀, y₁] : Fin 2 → Y) ≠ ![x₀, y₀] := fun h ↦ hy (congr_fun h 1).symm
  rw [projCycleL1Norm_eq_sum_support, support_rectCycleVec hx hy]
  rw [Finset.sum_insert (by simp [h01_00.symm, h10_00.symm, h00.symm])]
  rw [Finset.sum_insert (by simp [h10_01.symm, h01.symm])]
  rw [Finset.sum_insert (by simp [h10.symm]), Finset.sum_singleton]
  rw [e00, e01, e10, e11]
  norm_num

/-- Normalized Golomb ratio of the four-corner planar cycle `rectCycleVec x₀ x₁ y₀ y₁` when
`x₀ ≠ x₁` and `y₀ ≠ y₁`. -/
theorem golombRatio_rectCycleVec {Y : Type*} {x₀ x₁ y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) (f : (Fin 2 → Y) → ℝ) :
    golombRatio (rectCycleVec x₀ x₁ y₀ y₁) f =
      (f ![x₁, y₁] - f ![x₁, y₀] - f ![x₀, y₁] + f ![x₀, y₀]) / 4 := by
  rw [golombRatio, projCyclePairing_rectCycleVec, projCycleL1Norm_rectCycleVec hx hy]

/-- When `x₀ ≠ x₁` and `y₀ ≠ y₁`, the four-corner cycle `rectCycleVec x₀ x₁ y₀ y₁` is a minimal
projection cycle-vector. -/
theorem isMinimalProjCycleVec_rectCycleVec {Y : Type*} {x₀ x₁ y₀ y₁ : Y}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    IsMinimalProjCycleVec (rectCycleVec x₀ x₁ y₀ y₁) := by
  classical
  have hvec := isProjCycleVec_rectCycleVec hx hy
  refine ⟨hvec, hvec.isProjectionCycle_support.isMinimalProjectionCycle_of_card_le_four
    (by decide) ?_⟩
  rw [support_rectCycleVec hx hy]
  exact (Finset.card_insert_le _ _).trans <|
    Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1) 1

/-- The four corners $\{(0,0), (0,1), (1,0), (1,1)\}$ of the unit square in $\mathbb{R}^2$. -/
noncomputable def unitSquareCorners : Finset (Fin 2 → ℝ) :=
  by classical exact {![0, 0], ![0, 1], ![1, 0], ![1, 1]}

/-- The five-point planar set $\{(0,0), (0,1), (1,0), (1,1), (2,2)\} \subseteq \mathbb{R}^2$,
which is a weak projection cycle but not a projection cycle. -/
noncomputable def fivePointWeakCycle : Finset (Fin 2 → ℝ) :=
  by classical exact {![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 2]}

/-- The four-corner set `unitSquareCorners` in $\mathbb{R}^2$ is a minimal projection cycle. -/
theorem isMinimalProjectionCycle_unitSquareCorners :
    IsMinimalProjectionCycle unitSquareCorners := by
  classical
  have hmin := isMinimalProjCycleVec_rectCycleVec (zero_ne_one' ℝ) (zero_ne_one' ℝ)
  have hsupp := support_rectCycleVec (zero_ne_one' ℝ) (zero_ne_one' ℝ)
  convert hmin.2 using 1
  simp [unitSquareCorners, hsupp]

/-- The five-point set `fivePointWeakCycle` in $\mathbb{R}^2$ is a weak projection cycle. -/
theorem isWeakProjectionCycle_fivePointWeakCycle :
    IsWeakProjectionCycle fivePointWeakCycle := by
  classical
  refine isMinimalProjectionCycle_unitSquareCorners.isProjectionCycle.isWeakProjectionCycle.mono ?_
  intro p hp
  simp only [unitSquareCorners, fivePointWeakCycle, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- The five-point set `fivePointWeakCycle` in $\mathbb{R}^2$ is not a projection cycle. -/
theorem not_isProjectionCycle_fivePointWeakCycle :
    ¬ IsProjectionCycle fivePointWeakCycle := by
  classical
  rintro ⟨w, ⟨_, hmarg⟩, hsupp⟩
  have hmem : (![2, 2] : Fin 2 → ℝ) ∈ w.support := by
    rw [hsupp]
    simp [fivePointWeakCycle]
  have hw22 : w ![2, 2] = 0 := hmarg.apply_eq_zero_of_unique_coord (i := 0) fun y hy hy0 ↦ by
    rw [hsupp] at hy
    simp only [fivePointWeakCycle, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · norm_num at hy0
    · norm_num at hy0
    · norm_num at hy0
    · norm_num at hy0
    · rfl
  exact (mem_support_iff.mp hmem) hw22

end PlanarCycles

end Finsupp

namespace ContinuousMap

section WeakDuality

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]

/-- Lipschitz bound $|\Phi_{f_1}(w) - \Phi_{f_2}(w)| \le \|f_1 - f_2\|_{C(X)}$ for every finitely
supported weight vector $w$. -/
theorem abs_golombRatio_sub_le_norm (w : (∀ i, X i) →₀ ℝ) (f₁ f₂ : C(∀ i, X i, ℝ)) :
    |Finsupp.golombRatio w f₁ - Finsupp.golombRatio w f₂| ≤ ‖f₁ - f₂‖ :=
  Finsupp.abs_golombRatio_sub_le_of_bound w f₁ f₂ (norm_nonneg _) fun x _ ↦
    norm_coe_le_norm (f₁ - f₂) x

/-- Weak duality with absolute values: for every marginal-zero weight vector $w$ and continuous
function $f$ on a compact product space, $|\langle w, f \rangle / \|w\|_1| \le E(f, X)$. -/
theorem abs_golombRatio_le_bestCoordSumError {w : (∀ i, X i) →₀ ℝ}
    (hw : Finsupp.IsMarginalZero w) (f : C(∀ i, X i, ℝ)) :
    |Finsupp.golombRatio w f| ≤ bestCoordSumError f := by
  rw [bestCoordSumError_eq_ciInf]
  refine le_ciInf fun g ↦ ?_
  have hpair : Finsupp.projCyclePairing w f =
      Finsupp.projCyclePairing w (f - coordSum g : C(∀ i, X i, ℝ)) := by
    have h0 : Finsupp.projCyclePairing w (coordSum g : C(∀ i, X i, ℝ)) = 0 :=
      hw.projCyclePairing_coordSum_eq_zero fun i ↦ g i
    change Finsupp.projCyclePairing w f = Finsupp.projCyclePairing w (⇑f - ⇑(coordSum g))
    rw [Finsupp.projCyclePairing_sub_right, h0, sub_zero]
  have hratio : Finsupp.golombRatio w f =
      Finsupp.golombRatio w (f - coordSum g : C(∀ i, X i, ℝ)) := by
    rw [Finsupp.golombRatio, Finsupp.golombRatio, hpair]
  rw [hratio]
  exact Finsupp.abs_golombRatio_le_of_bound w (f - coordSum g : C(∀ i, X i, ℝ))
    (norm_nonneg _) fun x _ ↦ norm_coe_le_norm (f - coordSum g) x

/-- Weak duality: the Golomb ratio of every marginal-zero weight vector is bounded above by the
best coordinate-sum uniform approximation error $E(f, X)$. -/
theorem golombRatio_le_bestCoordSumError {w : (∀ i, X i) →₀ ℝ}
    (hw : Finsupp.IsMarginalZero w) (f : C(∀ i, X i, ℝ)) :
    Finsupp.golombRatio w f ≤ bestCoordSumError f :=
  (le_abs_self _).trans (abs_golombRatio_le_bestCoordSumError hw f)

/-- For any family $S$ of marginal-zero weights, the set of Golomb ratios $\Phi_f(w)$ over
$w \in S$ is bounded above. -/
theorem bddAbove_golombRatio_of_subset_marginalZero {S : Set ((∀ i, X i) →₀ ℝ)}
    (hS : ∀ w ∈ S, Finsupp.IsMarginalZero w) (f : C(∀ i, X i, ℝ)) :
    BddAbove {r : ℝ | ∃ w ∈ S, r = Finsupp.golombRatio w f} :=
  ⟨bestCoordSumError f, by
    rintro r ⟨w, hw, rfl⟩
    exact golombRatio_le_bestCoordSumError (hS w hw) f⟩

/-- For any family $S$ of marginal-zero weights, the supremum of Golomb ratios over $w \in S$ is
bounded above by the best coordinate-sum approximation error $E(f, X)$. -/
theorem sSup_golombRatio_le_bestCoordSumError {S : Set ((∀ i, X i) →₀ ℝ)}
    (hS : ∀ w ∈ S, Finsupp.IsMarginalZero w) (f : C(∀ i, X i, ℝ)) :
    sSup {r : ℝ | ∃ w ∈ S, r = Finsupp.golombRatio w f} ≤ bestCoordSumError f := by
  by_cases hne : {r : ℝ | ∃ w ∈ S, r = Finsupp.golombRatio w f}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨w, hw, rfl⟩
    exact golombRatio_le_bestCoordSumError (hS w hw) f
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact bestCoordSumError_nonneg f

end WeakDuality

/-! ### 3. Unconditional two-dimensional Rivlin–Sibner theorem and sharpness -/

section RivlinSibner

/-- A bivariate function $f : Y^2 \to \mathbb{R}$ is rectangularly supermodular if its mixed second
difference $f(x_2, y_2) - f(x_2, y_1) - f(x_1, y_2) + f(x_1, y_1)$ is nonnegative whenever
$x_1 \le x_2$ and $y_1 \le y_2$. -/
def IsRectSupermodular {Y : Type*} [Preorder Y] (f : (Fin 2 → Y) → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : Y, x₁ ≤ x₂ → y₁ ≤ y₂ →
    0 ≤ f ![x₂, y₂] - f ![x₂, y₁] - f ![x₁, y₂] + f ![x₁, y₁]

theorem isRectSupermodular_def {Y : Type*} [Preorder Y] (f : (Fin 2 → Y) → ℝ) :
    IsRectSupermodular f ↔
      ∀ x₁ x₂ y₁ y₂ : Y, x₁ ≤ x₂ → y₁ ≤ y₂ →
        0 ≤ f ![x₂, y₂] - f ![x₂, y₁] - f ![x₁, y₂] + f ![x₁, y₁] := by
  rfl

/-- General Rivlin–Sibner formula on any compact bounded preordered space $Y$: if $f \in C(Y^2,
\mathbb{R})$ is rectangularly supermodular, then its best uniform coordinate-sum approximation
error equals $\tfrac{1}{4}(f(\top, \top) - f(\top, \bot) - f(\bot, \top) + f(\bot, \bot))$. -/
theorem bestCoordSumError_eq_of_isRectSupermodular_boundedOrder
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Preorder Y] [BoundedOrder Y]
    (f : C(Fin 2 → Y, ℝ)) (hf : IsRectSupermodular f) :
    bestCoordSumError f = (f ![⊤, ⊤] - f ![⊤, ⊥] - f ![⊥, ⊤] + f ![⊥, ⊥]) / 4 := by
  let E : ℝ := (f ![⊤, ⊤] - f ![⊤, ⊥] - f ![⊥, ⊤] + f ![⊥, ⊥]) / 4
  have hE_nonneg : 0 ≤ E := by
    have h0 := hf ⊥ ⊤ ⊥ ⊤ bot_le le_top
    dsimp [E]
    linarith
  apply le_antisymm
  · let emb₀ (b : Y) : C(Y, Fin 2 → Y) :=
      ⟨fun u ↦ ![u, b], continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_id
        · exact continuous_const⟩
    let emb₁ (a : Y) : C(Y, Fin 2 → Y) :=
      ⟨fun v ↦ ![a, v], continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_id⟩
    let g₀ : C(Y, ℝ) := (2⁻¹ : ℝ) • (f.comp (emb₀ ⊥) + f.comp (emb₀ ⊤))
    let g₁ : C(Y, ℝ) := (2⁻¹ : ℝ) • (f.comp (emb₁ ⊥) + f.comp (emb₁ ⊤)) -
      ContinuousMap.const Y ((f ![⊥, ⊥] + f ![⊥, ⊤] + f ![⊤, ⊥] + f ![⊤, ⊤]) / 4)
    refine (bestCoordSumError_le_norm_sub f ![g₀, g₁]).trans ?_
    rw [norm_le _ hE_nonneg]
    intro p
    have hp : (![p 0, p 1] : Fin 2 → Y) = p := by
      ext i
      fin_cases i <;> rfl
    rw [sub_apply, coordSum_cons_two, Real.norm_eq_abs, abs_le]
    have hg₀ : g₀ (p 0) = (f ![p 0, ⊥] + f ![p 0, ⊤]) / 2 := by
      simp [g₀, emb₀]
      ring
    have hg₁ : g₁ (p 1) = (f ![⊥, p 1] + f ![⊤, p 1]) / 2 -
        (f ![⊥, ⊥] + f ![⊥, ⊤] + f ![⊤, ⊥] + f ![⊤, ⊤]) / 4 := by
      simp [g₁, emb₁]
      ring
    rw [hg₀, hg₁]
    have h1 := hf ⊥ (p 0) ⊥ (p 1) bot_le bot_le
    have h2 := hf (p 0) ⊤ (p 1) ⊤ le_top le_top
    have h3 := hf ⊥ (p 0) (p 1) ⊤ bot_le le_top
    have h4 := hf (p 0) ⊤ ⊥ (p 1) le_top bot_le
    rw [hp] at h1 h2 h3 h4
    constructor
    · dsimp [E]; linarith
    · dsimp [E]; linarith
  · by_cases hbt : (⊥ : Y) = ⊤
    · have hE0 : E = 0 := by
        dsimp [E]
        rw [hbt]
        ring
      change E ≤ bestCoordSumError f
      rw [hE0]
      exact bestCoordSumError_nonneg f
    · have hle := golombRatio_le_bestCoordSumError (Finsupp.isMarginalZero_rectCycleVec ⊥ ⊤ ⊥ ⊤) f
      rwa [Finsupp.golombRatio_rectCycleVec hbt hbt f] at hle

/-- Exact four-corner formula on $[0, 1]^2$: for every continuous function
$f \in C([0, 1]^2, \mathbb{R})$ with nonnegative rectangular mixed differences, the best uniform
coordinate-sum approximation error is
$\tfrac{1}{4}(f(1, 1) - f(1, 0) - f(0, 1) + f(0, 0))$. -/
theorem bestCoordSumError_eq_of_isRectSupermodular
    (f : C(Fin 2 → Set.Icc (0 : ℝ) 1, ℝ))
    (hf : ∀ x₁ x₂ y₁ y₂ : Set.Icc (0 : ℝ) 1, x₁ ≤ x₂ → y₁ ≤ y₂ →
      0 ≤ f ![x₂, y₂] - f ![x₂, y₁] - f ![x₁, y₂] + f ![x₁, y₁]) :
    bestCoordSumError f = (f ![1, 1] - f ![1, 0] - f ![0, 1] + f ![0, 0]) / 4 :=
  bestCoordSumError_eq_of_isRectSupermodular_boundedOrder f hf

/-- Dot-notation variant of the unit-square rectangularly supermodular approximation formula. -/
theorem IsRectSupermodular.bestCoordSumError_eq
    {f : C(Fin 2 → Set.Icc (0 : ℝ) 1, ℝ)} (hf : IsRectSupermodular f) :
    bestCoordSumError f = (f ![1, 1] - f ![1, 0] - f ![0, 1] + f ![0, 0]) / 4 :=
  bestCoordSumError_eq_of_isRectSupermodular f hf

/-- The bilinear product $(x, y) \mapsto x y$ on $[0, 1]^2$ as a continuous map. -/
def mulUnitSquare : C(Fin 2 → Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := (p 0 : ℝ) * (p 1 : ℝ)
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_subtype_val.comp (continuous_apply 1))

@[simp, grind =]
theorem mulUnitSquare_apply (p : Fin 2 → Set.Icc (0 : ℝ) 1) :
    mulUnitSquare p = (p 0 : ℝ) * (p 1 : ℝ) := by
  rfl

/-- Positive benchmark for Rivlin–Sibner: the best coordinate-sum approximation error of
$f(x, y) = x y$ on $[0, 1]^2$ equals $1 / 4$. -/
theorem bestCoordSumError_mul_unitInterval :
    bestCoordSumError mulUnitSquare = 1 / 4 := by
  rw [bestCoordSumError_eq_of_isRectSupermodular mulUnitSquare]
  · simp [mulUnitSquare_apply]
  · intro x₁ x₂ y₁ y₂ hx hy
    have hx' : (x₁ : ℝ) ≤ (x₂ : ℝ) := hx
    have hy' : (y₁ : ℝ) ≤ (y₂ : ℝ) := hy
    have hid : mulUnitSquare ![x₂, y₂] - mulUnitSquare ![x₂, y₁] -
        mulUnitSquare ![x₁, y₂] + mulUnitSquare ![x₁, y₁] =
        ((x₂ : ℝ) - (x₁ : ℝ)) * ((y₂ : ℝ) - (y₁ : ℝ)) := by
      simp only [mulUnitSquare_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hid]
    exact mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')

/-- Hypothesis-sharpness witness for Rivlin–Sibner: for the submodular function
$f(x, y) = -x y$ on $[0, 1]^2$, the corner mixed-difference formula evaluates to $-1/4$, whereas
the best uniform coordinate-sum approximation error is $1/4$. -/
theorem bestCoordSumError_neg_mul_ne_corner_formula :
    bestCoordSumError (-mulUnitSquare) = 1 / 4 ∧
      ((-mulUnitSquare) ![1, 1] - (-mulUnitSquare) ![1, 0] -
        (-mulUnitSquare) ![0, 1] + (-mulUnitSquare) ![0, 0]) / 4 = -1 / 4 ∧
      bestCoordSumError (-mulUnitSquare) ≠
        ((-mulUnitSquare) ![1, 1] - (-mulUnitSquare) ![1, 0] -
          (-mulUnitSquare) ![0, 1] + (-mulUnitSquare) ![0, 0]) / 4 := by
  have herr : bestCoordSumError (-mulUnitSquare) = 1 / 4 := by
    rw [bestCoordSumError_neg, bestCoordSumError_mul_unitInterval]
  have hcorner : ((-mulUnitSquare) ![1, 1] - (-mulUnitSquare) ![1, 0] -
      (-mulUnitSquare) ![0, 1] + (-mulUnitSquare) ![0, 0]) / 4 = -1 / 4 := by
    norm_num [mulUnitSquare_apply]
  exact ⟨herr, hcorner, by rw [herr, hcorner]; norm_num⟩

end RivlinSibner

end ContinuousMap
