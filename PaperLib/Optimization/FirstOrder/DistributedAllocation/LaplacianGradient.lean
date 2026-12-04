/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Distributed Resource Allocation via Laplacian Gradient Dynamics

Separable strongly convex resource allocation over the budget hyperplane
`{p : EuclideanSpace ℝ V | ∑ v, p v = total}` coupled through a finite undirected communication
graph `G : SimpleGraph V`, together with its discrete-time Laplacian gradient protocol:

1. **Separable objectives and budget hyperplane**:
   `PaperLib.Optimization.DistributedAllocation.separableObj` and
   `PaperLib.Optimization.DistributedAllocation.budgetHyperplane`, convexity and closedness of
   the budget hyperplane, and coordinatewise lifting of `mu`-strong convexity
   (`strongConvexOn_separableObj`) and `L`-smoothness (`hasLipschitzGrad_separableObj`) to
   `EuclideanSpace ℝ V`.
2. **KKT consensus characterization, uniqueness, and weight monotonicity**: first-order KKT
   optimality (`isMinOn_budgetHyperplane_iff_exists_const_grad`), existence and uniqueness of the
   constrained minimizer (`existsUnique_isMinOn_budgetHyperplane`), magnitude antitonicity in
   marginal cost weights (`abs_minimizer_antitone_of_weight`), and the closed-form inverse-weight
   quadratic optimum (`quadratic_minimizer_eq`).
3. **Laplacian gradient dynamics and exact budget conservation**: single-step update
   `PaperLib.Optimization.DistributedAllocation.laplacianGradStep`
   (`p - alpha • (G.lapMatrix ℝ *ᵥ gradPhi p)`), trajectory sequence
   `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq`, exact budget invariance
   (`sum_laplacianGradStep_eq`, `sum_laplacianGradSeq_eq`), and connected-graph fixed-point
   identification with KKT consensus equilibria
   (`laplacianGradStep_eq_self_iff_const_of_connected`).
4. **Global geometric convergence on connected graphs**: contraction rate
   `0 ≤ 1 - alpha * G.algebraicConnectivity * mu ^ 2 / L < 1`, quadratic Lyapunov decay, and
   pointwise convergence `Tendsto ... atTop (𝓝 (pStar : V → ℝ))` for step sizes
   `0 < alpha` with `alpha * (L * G.maxLapEigenvalue) ≤ 1`
   (`tendsto_laplacianGradSeq_of_connected`).

## Main definitions

- `PaperLib.Optimization.DistributedAllocation.separableObj`: separable aggregate cost
  `∑ v, phi v (p v)` on `EuclideanSpace ℝ V`.
- `PaperLib.Optimization.DistributedAllocation.budgetHyperplane`: affine budget hyperplane
  `{p : EuclideanSpace ℝ V | ∑ v, p v = total}`.
- `PaperLib.Optimization.DistributedAllocation.laplacianGradStep`: discrete-time Laplacian gradient
  update `p - alpha • (G.lapMatrix ℝ *ᵥ gradPhi p)`.
- `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq`: trajectory sequence induced by
  iterating `laplacianGradStep`.

## Main results

- `PaperLib.Optimization.DistributedAllocation.separableObj_def`,
  `PaperLib.Optimization.DistributedAllocation.separableObj_apply`,
  `PaperLib.Optimization.DistributedAllocation.budgetHyperplane_def`,
  `PaperLib.Optimization.DistributedAllocation.mem_budgetHyperplane_iff`,
  `PaperLib.Optimization.DistributedAllocation.convex_budgetHyperplane`,
  `PaperLib.Optimization.DistributedAllocation.isClosed_budgetHyperplane`,
  `PaperLib.Optimization.DistributedAllocation.strongConvexOn_separableObj`,
  `PaperLib.Optimization.DistributedAllocation.convexOn_separableObj`,
  `PaperLib.Optimization.DistributedAllocation.hasFDerivAt_separableObj`,
  `PaperLib.Optimization.DistributedAllocation.hasLipschitzGrad_separableObj_of_nonneg`,
  `PaperLib.Optimization.DistributedAllocation.hasLipschitzGrad_separableObj`.
- `PaperLib.Optimization.DistributedAllocation.const_grad_of_isMinOn_budgetHyperplane`,
  `PaperLib.Optimization.DistributedAllocation.isMinOn_budgetHyperplane_iff_exists_const_grad`,
`PaperLib.Optimization.DistributedAllocation.isMinOn_budgetHyperplane_iff_exists_const_grad_of_mem`,
  `PaperLib.Optimization.DistributedAllocation.existsUnique_isMinOn_budgetHyperplane`,
  `PaperLib.Optimization.DistributedAllocation.abs_minimizer_antitone_of_weight_mul`,
  `PaperLib.Optimization.DistributedAllocation.abs_minimizer_antitone_of_weight`,
  `PaperLib.Optimization.DistributedAllocation.quadratic_minimizer_eq`.
- `PaperLib.Optimization.DistributedAllocation.laplacianGradStep_def`,
  `PaperLib.Optimization.DistributedAllocation.laplacianGradStep_apply`,
  `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq_def`,
  `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq_zero`,
  `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq_succ`,
  `PaperLib.Optimization.DistributedAllocation.sum_lapMatrix_mulVec_eq_zero`,
  `PaperLib.Optimization.DistributedAllocation.sum_laplacianGradStep_eq`,
  `PaperLib.Optimization.DistributedAllocation.sum_laplacianGradSeq_eq`,
  `PaperLib.Optimization.DistributedAllocation.lapMatrix_mulVec_eq_zero_iff_const_of_connected`,
  `PaperLib.Optimization.DistributedAllocation.laplacianGradStep_eq_self_iff_const_of_connected`,
  `PaperLib.Optimization.DistributedAllocation.laplacianGradStep_eq_self_iff_isMinOn_of_connected`.
- `PaperLib.Optimization.DistributedAllocation.separableObj_laplacianGradStep_sub_le`,
  `PaperLib.Optimization.DistributedAllocation.separableObj_laplacianGradSeq_sub_le`,
  `PaperLib.Optimization.DistributedAllocation.tendsto_laplacianGradSeq_of_connected`.

## References

- L. Xiao and S. Boyd, *Optimal Scaling of a Gradient Method for Distributed Resource Allocation*,
  Journal of Optimization Theory and Applications (2006), `doi:10.1007/s10957-006-9080-1`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511804441`.
- F. R. K. Chung, *Spectral Graph Theory*, Regional Conference Series in Mathematics, AMS (1996),
  `doi:10.1090/cbms/092`.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer (2001),
  `doi:10.1007/978-1-4613-0163-9`.
- A. Nedić, A. Olshevsky, and W. Shi, *Achieving Geometric Convergence for Distributed Optimization
  Over Time-Varying Graphs*, SIAM Journal on Optimization (2017), `doi:10.1137/16m1084316`.
-/

public section

open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace PaperLib.Optimization.DistributedAllocation

/-! ### 1. Separable Objectives and Budget Hyperplane -/

section SeparableObj

/-- Separable aggregate cost `∑ v, phi v (p v)` over a finite agent index type `V`. -/
def separableObj {V : Type*} [Fintype V] (phi : V → ℝ → ℝ) (p : EuclideanSpace ℝ V) : ℝ :=
  ∑ v : V, phi v (p v)

/-- Definitional unfolding of `PaperLib.Optimization.DistributedAllocation.separableObj`. -/
lemma separableObj_def {V : Type*} [Fintype V] (phi : V → ℝ → ℝ) :
    separableObj phi = fun p : EuclideanSpace ℝ V ↦ ∑ v : V, phi v (p v) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.DistributedAllocation.separableObj`. -/
@[simp, grind =]
lemma separableObj_apply {V : Type*} [Fintype V] (phi : V → ℝ → ℝ)
    (p : EuclideanSpace ℝ V) :
    separableObj phi p = ∑ v : V, phi v (p v) := by rfl

/-- Affine budget hyperplane `{p : EuclideanSpace ℝ V | ∑ v, p v = total}` of allocations with
total sum `total`. -/
def budgetHyperplane (V : Type*) [Fintype V] (total : ℝ) : Set (EuclideanSpace ℝ V) :=
  {p | ∑ v : V, p v = total}

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedAllocation.budgetHyperplane`. -/
lemma budgetHyperplane_def (V : Type*) [Fintype V] (total : ℝ) :
    budgetHyperplane V total = {p : EuclideanSpace ℝ V | ∑ v : V, p v = total} := by rfl

/-- Membership characterization for
`PaperLib.Optimization.DistributedAllocation.budgetHyperplane`. -/
@[simp, grind =]
lemma mem_budgetHyperplane_iff (V : Type*) [Fintype V] (total : ℝ)
    (p : EuclideanSpace ℝ V) :
    p ∈ budgetHyperplane V total ↔ ∑ v : V, p v = total := by exact Iff.rfl

/-- The budget hyperplane `budgetHyperplane V total` is convex. -/
theorem convex_budgetHyperplane (V : Type*) [Fintype V] (total : ℝ) :
    Convex ℝ (budgetHyperplane V total) := by
  intro p hp q hq a b _ _ hab
  rw [mem_budgetHyperplane_iff] at hp hq ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, hq]
  linear_combination total * hab

/-- The budget hyperplane `budgetHyperplane V total` is closed in `EuclideanSpace ℝ V`. -/
theorem isClosed_budgetHyperplane (V : Type*) [Fintype V] (total : ℝ) :
    IsClosed (budgetHyperplane V total) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ V ↦ ∑ v : V, p v) := by fun_prop
  exact isClosed_singleton.preimage hcont

/-- Lifting per-vertex `mu`-strong convexity to `separableObj phi` on `EuclideanSpace ℝ V`. -/
theorem strongConvexOn_separableObj {V : Type*} [Fintype V] {mu : ℝ} {phi : V → ℝ → ℝ}
    (hphi : ∀ v : V, StrongConvexOn Set.univ mu (phi v)) :
    StrongConvexOn Set.univ mu (separableObj phi) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [separableObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ v : V,
      phi v (a * p v + b * q v) ≤
        a * phi v (p v) + b * phi v (q v) - mu / 2 * a * b * (p v - q v) ^ 2 := fun v ↦ by
    have hv := (hphi v).2 (mem_univ (p v)) (mem_univ (q v)) ha hb hab
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hv
    linarith
  have hsum :
      ∑ v : V, phi v (a * p v + b * q v) ≤
        ∑ v : V, (a * phi v (p v) + b * phi v (q v) - mu / 2 * a * b * (p v - q v) ^ 2) :=
    Finset.sum_le_sum fun v _ ↦ hterm v
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hnorm : ∑ v : V, (p v - q v) ^ 2 = ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hsum
  linarith

/-- Lifting per-vertex convexity to `separableObj phi` on `EuclideanSpace ℝ V`. -/
theorem convexOn_separableObj {V : Type*} [Fintype V] {phi : V → ℝ → ℝ}
    (hphi : ∀ v : V, ConvexOn ℝ Set.univ (phi v)) :
    ConvexOn ℝ Set.univ (separableObj phi) :=
  strongConvexOn_zero.mp (strongConvexOn_separableObj fun v ↦ strongConvexOn_zero.mpr (hphi v))

/-- Fréchet differentiability of `separableObj phi` on `EuclideanSpace ℝ V` from coordinatewise
derivatives `gradPhi v`. -/
theorem hasFDerivAt_separableObj {V : Type*} [Fintype V] {phi gradPhi : V → ℝ → ℝ}
    (hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x)
    (p : EuclideanSpace ℝ V) :
    HasFDerivAt (separableObj phi)
      (innerSL ℝ (WithLp.toLp 2 (fun v ↦ gradPhi v (p v)))) p := by
  have hsum :
      HasFDerivAt (fun q : EuclideanSpace ℝ V ↦ ∑ v : V, phi v (q v))
        (∑ v : V,
          ((1 : ℝ →L[ℝ] ℝ).smulRight (gradPhi v (p v))).comp (EuclideanSpace.proj (𝕜 := ℝ) v)) p :=
    HasFDerivAt.fun_sum fun v _ ↦
      (hderiv v (p v)).hasFDerivAt.comp p (EuclideanSpace.proj (𝕜 := ℝ) v).hasFDerivAt
  refine hsum.congr_fderiv ?_
  ext
  simp [PiLp.inner_apply, mul_comm]

/-- Lifting per-vertex `L`-smoothness to `separableObj phi` on `EuclideanSpace ℝ V` when
`0 ≤ L`. -/
theorem hasLipschitzGrad_separableObj_of_nonneg {V : Type*} [Fintype V] {L : ℝ}
    {phi gradPhi : V → ℝ → ℝ} (hL : 0 ≤ L)
    (hphi : ∀ v : V, TauCeti.HasLipschitzGrad L (phi v) (gradPhi v)) :
    TauCeti.HasLipschitzGrad L (separableObj phi)
      (fun p : EuclideanSpace ℝ V ↦ WithLp.toLp 2 (fun v ↦ gradPhi v (p v))) := by
  refine ⟨hL, fun p ↦ hasFDerivAt_separableObj (fun v x ↦ ?_) p, fun p q ↦ ?_⟩
  · have hd := ((hphi v).hasFDerivAt x).hasDerivAt
    simpa [RCLike.inner_apply, conj_trivial] using hd
  · have hsq :
        ‖WithLp.toLp 2 (fun v ↦ gradPhi v (p v)) - WithLp.toLp 2 (fun v ↦ gradPhi v (q v))‖ ^ 2 ≤
          (L * ‖p - q‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hlip := (hphi v).lipschitz (p v) (q v)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rw [sq_abs, mul_pow, sq_abs] at hpow
      exact hpow
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hL (norm_nonneg _))).2

/-- Lifting per-vertex `L`-smoothness to `separableObj phi` on `EuclideanSpace ℝ V` for any
nonempty finite vertex set `V`. -/
theorem hasLipschitzGrad_separableObj {V : Type*} [Fintype V] [Nonempty V] {L : ℝ}
    {phi gradPhi : V → ℝ → ℝ}
    (hphi : ∀ v : V, TauCeti.HasLipschitzGrad L (phi v) (gradPhi v)) :
    TauCeti.HasLipschitzGrad L (separableObj phi)
      (fun p : EuclideanSpace ℝ V ↦ WithLp.toLp 2 (fun v ↦ gradPhi v (p v))) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact hasLipschitzGrad_separableObj_of_nonneg (hphi v₀).nonneg hphi

end SeparableObj

/-! ### 2. KKT Consensus Characterization, Uniqueness, and Weight Monotonicity -/

section OptimalityAndMonotonicity

/-- First-order necessary condition on `budgetHyperplane V total`: at any feasible differentiable
constrained minimizer `pStar`, all coordinate gradients agree with a common constant `-lam`. -/
theorem const_grad_of_isMinOn_budgetHyperplane {V : Type*} [Fintype V]
    {phi gradPhi : V → ℝ → ℝ} {total : ℝ} {pStar : EuclideanSpace ℝ V}
    (hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x)
    (hpStar : pStar ∈ budgetHyperplane V total)
    (hmin : IsMinOn (separableObj phi) (budgetHyperplane V total) pStar) :
    ∃ lam : ℝ, ∀ v : V, gradPhi v (pStar v) = -lam := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    refine ⟨-gradPhi v₀ (pStar v₀), fun v ↦ ?_⟩
    rw [neg_neg]
    let d : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun u : V ↦ (if u = v then (1 : ℝ) else 0) - (if u = v₀ then (1 : ℝ) else 0))
    have hd_sum : ∑ u : V, d u = 0 := by
      simp [d]
    have hmem : ∀ t : ℝ, pStar + t • d ∈ budgetHyperplane V total := fun t ↦ by
      rw [mem_budgetHyperplane_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hd_sum, mul_zero, add_zero]
      exact (mem_budgetHyperplane_iff V total pStar).mp hpStar
    have hloc : IsLocalMin (fun t : ℝ ↦ separableObj phi (pStar + t • d)) 0 :=
      Eventually.of_forall fun t ↦ by simpa using hmin (hmem t)
    have hpath : HasDerivAt (fun t : ℝ ↦ pStar + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add pStar
    have hfd0 :
        HasFDerivAt (separableObj phi)
          (innerSL ℝ (WithLp.toLp 2 (fun u ↦ gradPhi u (pStar u)))) (pStar + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hasFDerivAt_separableObj hderiv pStar
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hpath
    have hfermat : ⟪WithLp.toLp 2 (fun u ↦ gradPhi u (pStar u)), d⟫ = 0 :=
      hloc.hasDerivAt_eq_zero hcomp
    have hinner :
        ⟪WithLp.toLp 2 (fun u ↦ gradPhi u (pStar u)), d⟫ =
          gradPhi v (pStar v) - gradPhi v₀ (pStar v₀) := by
      rw [PiLp.inner_apply]
      simp [d, sub_mul, Finset.sum_sub_distrib]
    linarith
  · have hempty : IsEmpty V := not_nonempty_iff.mp hne
    exact ⟨0, fun v ↦ hempty.elim v⟩

/-- First-order KKT characterization of constrained optimality on `budgetHyperplane V total` for
convex differentiable separable objectives: `pStar` is a feasible constrained minimizer of
`separableObj phi` on `budgetHyperplane V total` if and only if `pStar` belongs to
`budgetHyperplane V total` and all coordinate gradients `gradPhi v (pStar v)` equal a common
multiplier `-lam`. -/
theorem isMinOn_budgetHyperplane_iff_exists_const_grad {V : Type*} [Fintype V]
    {phi gradPhi : V → ℝ → ℝ} {total : ℝ} {pStar : EuclideanSpace ℝ V}
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (phi v))
    (hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x) :
    (pStar ∈ budgetHyperplane V total ∧
      IsMinOn (separableObj phi) (budgetHyperplane V total) pStar) ↔
      pStar ∈ budgetHyperplane V total ∧ ∃ lam : ℝ, ∀ v : V, gradPhi v (pStar v) = -lam := by
  refine ⟨fun ⟨hpStar, hmin⟩ ↦ ⟨hpStar, const_grad_of_isMinOn_budgetHyperplane hderiv hpStar hmin⟩,
    ?_⟩
  rintro ⟨hpStar, lam, hlam⟩
  refine ⟨hpStar, fun q hq ↦ ?_⟩
  rw [mem_budgetHyperplane_iff] at hpStar hq
  have hterm : ∀ v : V, phi v (pStar v) + (-lam) * (q v - pStar v) ≤ phi v (q v) := fun v ↦ by
    have hfd : HasFDerivAt (phi v) (innerSL ℝ (gradPhi v (pStar v))) (pStar v) := by
      convert (hderiv v (pStar v)).hasFDerivAt using 1
      ext
      simp [RCLike.inner_apply, conj_trivial]
    have hle := ConvexOn.add_inner_le_of_hasFDerivAt (hconv v) hfd (q v)
    rw [hlam v] at hle
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hle
  have hsum :
      ∑ v : V, (phi v (pStar v) + (-lam) * (q v - pStar v)) ≤ ∑ v : V, phi v (q v) :=
    Finset.sum_le_sum fun v _ ↦ hterm v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hq, hpStar,
    sub_self, mul_zero, add_zero] at hsum
  exact hsum

/-- First-order KKT characterization for a known feasible point `pStar ∈ budgetHyperplane V total`:
`pStar` minimizes `separableObj phi` on `budgetHyperplane V total` if and only if all coordinate
gradients `gradPhi v (pStar v)` equal a common multiplier `-lam`. -/
theorem isMinOn_budgetHyperplane_iff_exists_const_grad_of_mem {V : Type*} [Fintype V]
    {phi gradPhi : V → ℝ → ℝ} {total : ℝ} {pStar : EuclideanSpace ℝ V}
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (phi v))
    (hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x)
    (hpStar : pStar ∈ budgetHyperplane V total) :
    IsMinOn (separableObj phi) (budgetHyperplane V total) pStar ↔
      ∃ lam : ℝ, ∀ v : V, gradPhi v (pStar v) = -lam := by
  have hiff := isMinOn_budgetHyperplane_iff_exists_const_grad (total := total) (pStar := pStar)
    hconv hderiv
  simpa [hpStar] using hiff

/-- Existence and uniqueness of the feasible global minimizer of a differentiable `mu`-strongly
convex (`0 < mu`) separable objective over `budgetHyperplane V total` on any nonempty finite `V`. -/
theorem existsUnique_isMinOn_budgetHyperplane {V : Type*} [Fintype V] [Nonempty V] {mu : ℝ}
    (hmu : 0 < mu) {phi gradPhi : V → ℝ → ℝ}
    (hconv : ∀ v : V, StrongConvexOn Set.univ mu (phi v))
    (hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x) (total : ℝ) :
    ∃! pStar : EuclideanSpace ℝ V,
      pStar ∈ budgetHyperplane V total ∧
        IsMinOn (separableObj phi) (budgetHyperplane V total) pStar := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let F : EuclideanSpace ℝ V → ℝ := separableObj phi
  let g : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun p ↦ WithLp.toLp 2 (fun v ↦ gradPhi v (p v))
  have hF_sc : StrongConvexOn Set.univ mu F := strongConvexOn_separableObj hconv
  have hF_fd : ∀ p : EuclideanSpace ℝ V, HasFDerivAt F (innerSL ℝ (g p)) p :=
    hasFDerivAt_separableObj hderiv
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun p ↦ (hF_fd p).continuousAt
  let p₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v : V ↦ if v = v₀ then total else 0)
  have hp₀_mem : p₀ ∈ budgetHyperplane V total := by
    rw [mem_budgetHyperplane_iff]
    simp [p₀]
  let S : Set (EuclideanSpace ℝ V) := budgetHyperplane V total ∩ {p | F p ≤ F p₀}
  have hp₀_S : p₀ ∈ S := ⟨hp₀_mem, show F p₀ ≤ F p₀ from le_rfl⟩
  have hS_closed : IsClosed S :=
    (isClosed_budgetHyperplane V total).inter (isClosed_le hF_cont continuous_const)
  let R : ℝ := 1 + (4 / mu) * (‖g p₀‖ ^ 2 / mu)
  have hS_sub : S ⊆ closedBall p₀ R := fun p ⟨_, hpF⟩ ↦ by
    rw [Set.mem_ofPred_eq] at hpF
    rw [mem_closedBall_iff_norm]
    have hquad := hF_sc.add_inner_add_half_le_of_hasFDerivAt (hF_fd p₀) p
    have hcs : -⟪g p₀, p - p₀⟫ ≤ ‖g p₀‖ * ‖p - p₀‖ := by
      simpa [inner_neg_left] using real_inner_le_norm (-g p₀) (p - p₀)
    have hcomp : ‖g p₀‖ * ‖p - p₀‖ ≤ (mu / 4) * ‖p - p₀‖ ^ 2 + ‖g p₀‖ ^ 2 / mu := by
      have hnn : 0 ≤ (mu / 4) * (‖p - p₀‖ - 2 * ‖g p₀‖ / mu) ^ 2 := by positivity
      have hsq :
          (mu / 4) * (‖p - p₀‖ - 2 * ‖g p₀‖ / mu) ^ 2 =
            (mu / 4) * ‖p - p₀‖ ^ 2 - ‖g p₀‖ * ‖p - p₀‖ + ‖g p₀‖ ^ 2 / mu := by
        field_simp; ring
      linarith
    have hsq_le : ‖p - p₀‖ ^ 2 ≤ (4 / mu) * (‖g p₀‖ ^ 2 / mu) := by
      have h1 : (mu / 4) * ‖p - p₀‖ ^ 2 ≤ ‖g p₀‖ ^ 2 / mu := by linarith
      have h4 : 0 < 4 / mu := by positivity
      calc ‖p - p₀‖ ^ 2 = (4 / mu) * ((mu / 4) * ‖p - p₀‖ ^ 2) := by field_simp
        _ ≤ (4 / mu) * (‖g p₀‖ ^ 2 / mu) := mul_le_mul_of_nonneg_left h1 h4.le
    have hnorm_le : ‖p - p₀‖ ≤ 1 + ‖p - p₀‖ ^ 2 := by
      rcases le_or_gt ‖p - p₀‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖p - p₀‖]; nlinarith]
    dsimp only [R]
    linarith
  have hS_compact : IsCompact S := (isCompact_closedBall p₀ R).of_isClosed_subset hS_closed hS_sub
  obtain ⟨pStar, hpStar_S, hpStar_minS⟩ :=
    hS_compact.exists_isMinOn ⟨p₀, hp₀_S⟩ hF_cont.continuousOn
  have hpStar_min : IsMinOn F (budgetHyperplane V total) pStar := fun q hq ↦ by
    by_cases hqF : F q ≤ F p₀
    · exact hpStar_minS ⟨hq, hqF⟩
    · exact (hpStar_minS hp₀_S).trans (lt_of_not_ge hqF).le
  refine ⟨pStar, ⟨hpStar_S.1, hpStar_min⟩, fun q ⟨hq_mem, hq_min⟩ ↦ ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • q ∈ budgetHyperplane V total :=
    (convex_budgetHyperplane V total) hpStar_S.1 hq_mem (by positivity) (by positivity)
      (by norm_num)
  have hmid_le : F pStar ≤ F ((1 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • q) := hpStar_min hmid_mem
  have hsc_mid := hF_sc.2 (mem_univ pStar) (mem_univ q) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc_mid
  have hFeq : F pStar = F q := le_antisymm (hpStar_min hq_mem) (hq_min hpStar_S.1)
  have hpos_norm : 0 < ‖pStar - q‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  nlinarith

/-- Weight-monotone allocation magnitude bound: if `phi w x = beta w * f x` where `f'` is
strictly increasing with `f' 0 = 0`, and `0 < beta u ≤ beta v`, then any feasible constrained
minimizer `pStar` on `budgetHyperplane V total` satisfies `|pStar v| ≤ |pStar u|`. -/
theorem abs_minimizer_antitone_of_weight_mul {V : Type*} [Fintype V]
    {f f' : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : StrictMono f') (hf'0 : f' 0 = 0)
    {beta : V → ℝ} {u v : V} (hbu : 0 < beta u) (hbuv : beta u ≤ beta v)
    {total : ℝ} {pStar : EuclideanSpace ℝ V}
    (hpStar : pStar ∈ budgetHyperplane V total)
    (hmin : IsMinOn (separableObj (fun w x ↦ beta w * f x))
      (budgetHyperplane V total) pStar) :
    |pStar v| ≤ |pStar u| := by
  have hderiv : ∀ w : V, ∀ x : ℝ, HasDerivAt (fun y ↦ beta w * f y) (beta w * f' x) x :=
    fun w x ↦ (hf x).const_mul (beta w)
  obtain ⟨lam, hlam⟩ := const_grad_of_isMinOn_budgetHyperplane hderiv hpStar hmin
  have heq : beta v * f' (pStar v) = beta u * f' (pStar u) := (hlam v).trans (hlam u).symm
  have hbv : 0 < beta v := hbu.trans_le hbuv
  rcases lt_trichotomy (pStar u) 0 with hu_neg | hu_zero | hu_pos
  · have hfu : f' (pStar u) < 0 := by simpa [hf'0] using hf' hu_neg
    have hfv : f' (pStar v) < 0 := by
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ beta v * f' (pStar v) := mul_nonneg hbv.le hge
      have h2 : beta u * f' (pStar u) < 0 := mul_neg_of_pos_of_neg hbu hfu
      linarith
    have hv_neg : pStar v < 0 := by
      by_contra hv_ge
      push Not at hv_ge
      have : 0 ≤ f' (pStar v) := by simpa [hf'0] using hf'.monotone hv_ge
      linarith
    have hmul_le : beta v * f' (pStar v) ≤ beta u * f' (pStar v) := by nlinarith
    have hfv_ge : f' (pStar u) ≤ f' (pStar v) := le_of_mul_le_mul_left (heq ▸ hmul_le) hbu
    have huv_le : pStar u ≤ pStar v := hf'.le_iff_le.mp hfv_ge
    rw [abs_of_neg hv_neg, abs_of_neg hu_neg]
    linarith
  · have hfu : f' (pStar u) = 0 := by rw [hu_zero, hf'0]
    have hfv : f' (pStar v) = 0 := by
      have hprod : beta v * f' (pStar v) = 0 := by rw [heq, hfu, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hbv.ne'
    have hv_zero : pStar v = 0 := hf'.injective (hfv.trans hf'0.symm)
    simp [hu_zero, hv_zero]
  · have hfu : 0 < f' (pStar u) := by simpa [hf'0] using hf' hu_pos
    have hfv : 0 < f' (pStar v) := by
      by_contra hle
      push Not at hle
      have h1 : beta v * f' (pStar v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbv.le hle
      have h2 : 0 < beta u * f' (pStar u) := mul_pos hbu hfu
      linarith
    have hv_pos : 0 < pStar v := by
      by_contra hv_le
      push Not at hv_le
      have : f' (pStar v) ≤ 0 := by simpa [hf'0] using hf'.monotone hv_le
      linarith
    have hmul_le : beta u * f' (pStar v) ≤ beta v * f' (pStar v) := by nlinarith
    have hfv_le : f' (pStar v) ≤ f' (pStar u) := le_of_mul_le_mul_left (hmul_le.trans_eq heq) hbu
    have hvu_le : pStar v ≤ pStar u := hf'.le_iff_le.mp hfv_le
    rw [abs_of_pos hv_pos, abs_of_pos hu_pos]
    exact hvu_le

/-- Weight-monotone allocation magnitude bound: if `phi w x = (beta w / 2) * f x` where `f'` is
strictly increasing with `f' 0 = 0`, and `0 < beta u ≤ beta v`, then any feasible constrained
minimizer `pStar` on `budgetHyperplane V total` satisfies `|pStar v| ≤ |pStar u|`. -/
theorem abs_minimizer_antitone_of_weight {V : Type*} [Fintype V]
    {f f' : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : StrictMono f') (hf'0 : f' 0 = 0)
    {beta : V → ℝ} {u v : V} (hbu : 0 < beta u) (hbuv : beta u ≤ beta v)
    {total : ℝ} {pStar : EuclideanSpace ℝ V}
    (hpStar : pStar ∈ budgetHyperplane V total)
    (hmin : IsMinOn (separableObj (fun w x ↦ (beta w / 2) * f x))
      (budgetHyperplane V total) pStar) :
    |pStar v| ≤ |pStar u| :=
  abs_minimizer_antitone_of_weight_mul (beta := fun w ↦ beta w / 2) hf hf' hf'0
    (div_pos hbu zero_lt_two) (div_le_div_of_nonneg_right hbuv zero_le_two) hpStar hmin

/-- Closed-form inverse-weight minimizer for weighted quadratic costs `(beta v / 2) * x ^ 2` on
`budgetHyperplane V total`. -/
theorem quadratic_minimizer_eq {V : Type*} [Fintype V] {beta : V → ℝ} {total : ℝ}
    {pStar : EuclideanSpace ℝ V} (hbeta : ∀ v : V, 0 < beta v)
    (hpStar : pStar ∈ budgetHyperplane V total)
    (hmin : IsMinOn (separableObj (fun v x ↦ (beta v / 2) * x ^ 2))
      (budgetHyperplane V total) pStar) (v : V) :
    pStar v = total / (beta v * ∑ u : V, (beta u)⁻¹) := by
  have hconv : ∀ u : V, ConvexOn ℝ Set.univ (fun x : ℝ ↦ (beta u / 2) * x ^ 2) := fun u ↦ by
    have hsc : StrongConvexOn Set.univ (beta u) (fun x : ℝ ↦ (beta u / 2) * x ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hiden :
          a * ((beta u / 2) * x ^ 2) + b * ((beta u / 2) * y ^ 2) -
            (beta u / 2) * (a * x + b * y) ^ 2 -
            a * b * (beta u / 2 * (x - y) ^ 2) =
            (beta u / 2) * (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
      rw [hab, sub_self, mul_zero, zero_mul] at hiden
      linarith
    exact hsc.convexOn fun r ↦ mul_nonneg (div_nonneg (hbeta u).le zero_le_two) (sq_nonneg r)
  have hderiv : ∀ u : V, ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (beta u / 2) * y ^ 2) (beta u * x) x :=
    fun u x ↦ by
      convert (hasDerivAt_pow 2 x).const_mul (beta u / 2) using 1
      ring
  obtain ⟨hpStar_mem, lam, hlam⟩ :=
    (isMinOn_budgetHyperplane_iff_exists_const_grad hconv hderiv).mp ⟨hpStar, hmin⟩
  rw [mem_budgetHyperplane_iff] at hpStar_mem
  have hp_eq : ∀ u : V, pStar u = -lam * (beta u)⁻¹ := fun u ↦ by
    have hbu : beta u ≠ 0 := (hbeta u).ne'
    have hu := hlam u
    field_simp [hbu]
    linarith
  have htot : total = -lam * ∑ u : V, (beta u)⁻¹ := by
    rw [← hpStar_mem]
    simp_rw [hp_eq, ← Finset.mul_sum]
  have hsum_pos : 0 < ∑ u : V, (beta u)⁻¹ :=
    Finset.sum_pos (fun u _ ↦ inv_pos.mpr (hbeta u)) ⟨v, Finset.mem_univ v⟩
  have hbv : beta v ≠ 0 := (hbeta v).ne'
  have hsum_ne : (∑ u : V, (beta u)⁻¹) ≠ 0 := hsum_pos.ne'
  rw [hp_eq v, htot]
  field_simp [hbv, hsum_ne]

end OptimalityAndMonotonicity

/-! ### 3. Laplacian Gradient Dynamics and Exact Budget Conservation -/

section LaplacianDynamics

/-- Single discrete-time Laplacian gradient allocation step
`p - alpha • (G.lapMatrix ℝ *ᵥ gradPhi p)`. -/
def laplacianGradStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p : V → ℝ) : V → ℝ :=
  p - alpha • (G.lapMatrix ℝ *ᵥ gradPhi p)

/-- Definitional unfolding of `PaperLib.Optimization.DistributedAllocation.laplacianGradStep`. -/
lemma laplacianGradStep_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p : V → ℝ) :
    laplacianGradStep G gradPhi alpha p = p - alpha • (G.lapMatrix ℝ *ᵥ gradPhi p) := by rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.DistributedAllocation.laplacianGradStep`. -/
@[simp, grind =]
lemma laplacianGradStep_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p : V → ℝ) (v : V) :
    laplacianGradStep G gradPhi alpha p v = p v - alpha * (G.lapMatrix ℝ *ᵥ gradPhi p) v := by
  rfl

/-- Discrete-time Laplacian gradient allocation trajectory `p^k` initialized at `p0`. -/
def laplacianGradSeq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p0 : V → ℝ) :
    ℕ → V → ℝ
  | 0 => p0
  | k + 1 => laplacianGradStep G gradPhi alpha (laplacianGradSeq G gradPhi alpha p0 k)

/-- Definitional unfolding of `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq`. -/
lemma laplacianGradSeq_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p0 : V → ℝ) (k : ℕ) :
    laplacianGradSeq G gradPhi alpha p0 k = match k with
      | 0 => p0
      | m + 1 => laplacianGradStep G gradPhi alpha (laplacianGradSeq G gradPhi alpha p0 m) := by
  cases k <;> rfl

/-- Base step `k = 0` of `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq`. -/
@[simp, grind =]
lemma laplacianGradSeq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p0 : V → ℝ) :
    laplacianGradSeq G gradPhi alpha p0 0 = p0 := by rfl

/-- Recursive step `k + 1` of `PaperLib.Optimization.DistributedAllocation.laplacianGradSeq`. -/
@[simp, grind =]
lemma laplacianGradSeq_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p0 : V → ℝ) (k : ℕ) :
    laplacianGradSeq G gradPhi alpha p0 (k + 1) =
      laplacianGradStep G gradPhi alpha (laplacianGradSeq G gradPhi alpha p0 k) := by rfl

/-- Every vector in the column space of `G.lapMatrix ℝ` has zero coordinate sum. -/
theorem sum_lapMatrix_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) :
    ∑ v : V, (G.lapMatrix ℝ *ᵥ y) v = 0 := by
  have h1 : G.lapMatrix ℝ *ᵥ y = Matrix.centeringProj V *ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, SimpleGraph.centeringProj_mul_lapMatrix]
  rw [h1, Matrix.sum_centeringProj_mulVec]

/-- Exact single-step budget conservation for `laplacianGradStep`. -/
theorem sum_laplacianGradStep_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p : V → ℝ) :
    ∑ v : V, laplacianGradStep G gradPhi alpha p v = ∑ v : V, p v := by
  simp only [laplacianGradStep_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_lapMatrix_mulVec_eq_zero, mul_zero, sub_zero]

/-- Exact all-time budget conservation `∑ v, p^k v = ∑ v, p^0 v` for `laplacianGradSeq`. -/
theorem sum_laplacianGradSeq_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (gradPhi : (V → ℝ) → (V → ℝ)) (alpha : ℝ) (p0 : V → ℝ) (k : ℕ) :
    ∑ v : V, laplacianGradSeq G gradPhi alpha p0 k v = ∑ v : V, p0 v := by
  induction k with
  | zero => simp
  | succ k ih => rw [laplacianGradSeq_succ, sum_laplacianGradStep_eq, ih]

/-- On a connected graph, the kernel of `G.lapMatrix ℝ` consists precisely of constant vectors. -/
theorem lapMatrix_mulVec_eq_zero_iff_const_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (y : V → ℝ) :
    G.lapMatrix ℝ *ᵥ y = 0 ↔ ∃ lam : ℝ, ∀ v : V, y v = -lam := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0) / 2 = 0 := by
      rw [← G.lapMatrix_toLinearMap₂' ℝ y, Matrix.toLinearMap₂'_apply', hy, dotProduct_zero]
    have hsum0 : ∑ u : V, ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0) = 0 := by
      linarith
    have hnn : ∀ u ∈ (Finset.univ : Finset V),
        0 ≤ ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0) := fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
    have hadj : ∀ u v : V, G.Adj u v → y u = y v := fun u v huv ↦ by
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 u (Finset.mem_univ u)
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by split_ifs <;> positivity).mp
        hu0 v (Finset.mem_univ v)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h)] at hv0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv0)
    have hconst : ∀ u v : V, y u = y v :=
      (PaperLib.Optimization.connected_consensus_iff_const hG y).mp hadj
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨-y v₀, fun v ↦ by rw [neg_neg]; exact hconst v v₀⟩
  · rintro ⟨lam, hlam⟩
    have hy : y = (-lam) • (1 : V → ℝ) := funext fun v ↦ by simp [hlam v]
    rw [hy, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]

/-- On a connected graph `G` with nonzero step size `alpha ≠ 0`, fixed points of
`laplacianGradStep G gradPhi alpha` are precisely KKT gradient-consensus points. -/
theorem laplacianGradStep_eq_self_iff_const_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (gradPhi : (V → ℝ) → (V → ℝ))
    {alpha : ℝ} (halpha : alpha ≠ 0) (p : V → ℝ) :
    laplacianGradStep G gradPhi alpha p = p ↔ ∃ lam : ℝ, ∀ v : V, gradPhi p v = -lam := by
  rw [← lapMatrix_mulVec_eq_zero_iff_const_of_connected hG (gradPhi p), laplacianGradStep_def,
    sub_eq_self, smul_eq_zero]
  simp [halpha]

/-- On a connected graph with nonzero step size `alpha ≠ 0` and convex differentiable costs
`phi v`, fixed points of `laplacianGradStep` are precisely global constrained minimizers on their
budget hyperplane. -/
theorem laplacianGradStep_eq_self_iff_isMinOn_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {phi gradPhi : V → ℝ → ℝ} (hconv : ∀ v : V, ConvexOn ℝ Set.univ (phi v))
    (hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x)
    {alpha : ℝ} (halpha : alpha ≠ 0) (p : V → ℝ) :
    laplacianGradStep G (fun q v ↦ gradPhi v (q v)) alpha p = p ↔
      IsMinOn (separableObj phi) (budgetHyperplane V (∑ v : V, p v)) (WithLp.toLp 2 p) := by
  rw [laplacianGradStep_eq_self_iff_const_of_connected hG _ halpha p]
  have hmem : WithLp.toLp 2 p ∈ budgetHyperplane V (∑ v : V, p v) := by
    simp [mem_budgetHyperplane_iff]
  have hiff := isMinOn_budgetHyperplane_iff_exists_const_grad (total := ∑ v : V, p v)
    (pStar := WithLp.toLp 2 p) hconv hderiv
  simpa [hmem] using hiff.symm

end LaplacianDynamics

/-! ### 4. Global Geometric Convergence on Connected Graphs -/

section Convergence

private lemma dotProduct_lapMatrix_mulVec_centeringProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℝ) :
    g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) =
      (Matrix.centeringProj V *ᵥ g) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Matrix.centeringProj V *ᵥ g)) := by
  have hright : G.lapMatrix ℝ *ᵥ (Matrix.centeringProj V *ᵥ g) = G.lapMatrix ℝ *ᵥ g := by
    rw [Matrix.mulVec_mulVec, SimpleGraph.lapMatrix_mul_centeringProj]
  rw [hright]
  calc g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g)
        = g ⬝ᵥ ((Matrix.centeringProj V * G.lapMatrix ℝ) *ᵥ g) := by
          rw [SimpleGraph.centeringProj_mul_lapMatrix]
    _ = g ⬝ᵥ ((Matrix.centeringProj V)ᵀ *ᵥ (G.lapMatrix ℝ *ᵥ g)) := by
          rw [(Matrix.isSymm_centeringProj V).eq, Matrix.mulVec_mulVec]
    _ = (g ᵥ* (Matrix.centeringProj V)ᵀ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = (Matrix.centeringProj V *ᵥ g) ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) := by
          rw [Matrix.vecMul_transpose]

private lemma one_sub_rate_bounds_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {mu L alpha : ℝ} (hmu : 0 < mu) (hL : 0 < L)
    {phi gradPhi : V → ℝ → ℝ} (hconv : ∀ v : V, StrongConvexOn Set.univ mu (phi v))
    (hsmooth : ∀ v : V, TauCeti.HasLipschitzGrad L (phi v) (gradPhi v))
    (halpha : 0 < alpha) (hstep : alpha * (L * G.maxLapEigenvalue) ≤ 1) :
    0 ≤ 1 - alpha * G.algebraicConnectivity * mu ^ 2 / L ∧
      1 - alpha * G.algebraicConnectivity * mu ^ 2 / L < 1 := by
  classical
  have ha_pos : 0 < G.algebraicConnectivity :=
    (hG.lapMatrix_rayleigh_sandwich (y := (0 : V → ℝ)) (by simp)).1
  have hrate_pos : 0 < alpha * G.algebraicConnectivity * mu ^ 2 / L := by positivity
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hmu_le_L : mu ≤ L := (hconv v₀).le_of_hasLipschitzGrad (hsmooth v₀)
  have hmu2_div_L : mu ^ 2 / L ≤ L := by
    rw [div_le_iff₀ hL]
    nlinarith
  have ha_le_max : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G
  have hmax_nn : 0 ≤ G.maxLapEigenvalue := SimpleGraph.maxLapEigenvalue_nonneg G
  have hprod_le : alpha * G.algebraicConnectivity * mu ^ 2 / L ≤ 1 := by
    calc alpha * G.algebraicConnectivity * mu ^ 2 / L
          = alpha * ((mu ^ 2 / L) * G.algebraicConnectivity) := by ring
      _ ≤ alpha * ((mu ^ 2 / L) * G.maxLapEigenvalue) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ha_le_max (by positivity)) halpha.le
      _ ≤ alpha * (L * G.maxLapEigenvalue) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmu2_div_L hmax_nn) halpha.le
      _ ≤ 1 := hstep
  exact ⟨by linarith, by linarith⟩

/-- One-step quadratic Lyapunov contraction of `separableObj phi` along `laplacianGradStep`
on a connected graph. -/
theorem separableObj_laplacianGradStep_sub_le {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {mu L alpha : ℝ} (hmu : 0 < mu) (hL : 0 < L) {phi gradPhi : V → ℝ → ℝ}
    (hconv : ∀ v : V, StrongConvexOn Set.univ mu (phi v))
    (hsmooth : ∀ v : V, TauCeti.HasLipschitzGrad L (phi v) (gradPhi v))
    (halpha : 0 < alpha) (hstep : alpha * (L * G.maxLapEigenvalue) ≤ 1)
    {total : ℝ} {pStar : EuclideanSpace ℝ V}
    (hpStar_mem : pStar ∈ budgetHyperplane V total)
    (hpStar_min : IsMinOn (separableObj phi) (budgetHyperplane V total) pStar)
    {p : V → ℝ} (hp : ∑ v : V, p v = total) :
    separableObj phi
        (WithLp.toLp 2 (laplacianGradStep G (fun q v ↦ gradPhi v (q v)) alpha p)) -
      separableObj phi pStar ≤
      (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) *
        (separableObj phi (WithLp.toLp 2 p) - separableObj phi pStar) := by
  let F : EuclideanSpace ℝ V → ℝ := separableObj phi
  let gradF : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun q ↦ WithLp.toLp 2 (fun v ↦ gradPhi v (q v))
  have hF_sc : StrongConvexOn Set.univ mu F := strongConvexOn_separableObj hconv
  have hF_sm : TauCeti.HasLipschitzGrad L F gradF := hasLipschitzGrad_separableObj hsmooth
  have hconv0 : ∀ v : V, ConvexOn ℝ Set.univ (phi v) := fun v ↦
    (hconv v).convexOn fun r ↦ by positivity
  have hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x := fun v x ↦ by
    have hd := ((hsmooth v).hasFDerivAt x).hasDerivAt
    simpa [RCLike.inner_apply, conj_trivial] using hd
  obtain ⟨hpStar_sum, lam, hlam⟩ :=
    (isMinOn_budgetHyperplane_iff_exists_const_grad hconv0 hderiv).mp ⟨hpStar_mem, hpStar_min⟩
  rw [mem_budgetHyperplane_iff] at hpStar_sum
  let P : EuclideanSpace ℝ V := WithLp.toLp 2 p
  let p' : V → ℝ := laplacianGradStep G (fun q v ↦ gradPhi v (q v)) alpha p
  let P' : EuclideanSpace ℝ V := WithLp.toLp 2 p'
  let g : V → ℝ := fun v ↦ gradPhi v (p v)
  let Lg : V → ℝ := G.lapMatrix ℝ *ᵥ g
  have hdiff : P' - P = (-alpha) • WithLp.toLp 2 Lg := by
    ext v
    simp [P', P, p', laplacianGradStep_apply, Lg, g]
  have hinner_step : ⟪gradF P, P' - P⟫ = -alpha * (g ⬝ᵥ Lg) := by
    rw [hdiff, inner_smul_right, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, gradF, P, dotProduct, g]
    congr 2
    ext v
    exact mul_comm _ _
  have hnorm_step : ‖P' - P‖ ^ 2 = alpha ^ 2 * ∑ v : V, Lg v ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hdescent : F P' ≤ F P - (alpha / 2) * (g ⬝ᵥ Lg) := by
    have hupper := hF_sm.apply_le_add_inner_add_div_norm_sq P P'
    rw [hinner_step, hnorm_step] at hupper
    have hspec := SimpleGraph.sum_sq_lapMatrix_mulVec_le_mul_dotProduct G g
    change ∑ v : V, Lg v ^ 2 ≤ G.maxLapEigenvalue * (g ⬝ᵥ Lg) at hspec
    have hcoef_nn : 0 ≤ (L / 2) * alpha ^ 2 := by positivity
    have hquad_nn : 0 ≤ g ⬝ᵥ Lg := by
      simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg g
    have h1 :
        (L / 2) * alpha ^ 2 * ∑ v : V, Lg v ^ 2 ≤
          (L / 2) * alpha ^ 2 * (G.maxLapEigenvalue * (g ⬝ᵥ Lg)) :=
      mul_le_mul_of_nonneg_left hspec hcoef_nn
    have h2 :
        (L / 2) * alpha ^ 2 * (G.maxLapEigenvalue * (g ⬝ᵥ Lg)) =
          (alpha / 2) * (alpha * (L * G.maxLapEigenvalue)) * (g ⬝ᵥ Lg) := by ring
    have h3 :
        (alpha / 2) * (alpha * (L * G.maxLapEigenvalue)) * (g ⬝ᵥ Lg) ≤
          (alpha / 2) * 1 * (g ⬝ᵥ Lg) := by
      have ha2 : 0 ≤ alpha / 2 := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstep ha2) hquad_nn
    linarith [h1, h2, h3]
  let y : V → ℝ := Matrix.centeringProj V *ᵥ g
  have hy_sum : ∑ v : V, y v = 0 := Matrix.sum_centeringProj_mulVec V g
  have hray := hG.lapMatrix_rayleigh_sandwich hy_sum
  have hquad_eq : g ⬝ᵥ Lg = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) :=
    dotProduct_lapMatrix_mulVec_centeringProj G g
  have hinner_star : ⟪gradF pStar, P - pStar⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, gradF, PiLp.sub_apply, P, hlam]
    have hsum : ∑ v : V, (p v - pStar v) * (-lam) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hpStar_sum, sub_self, zero_mul]
    exact hsum
  have hsc1 : F pStar + (mu / 2) * ‖P - pStar‖ ^ 2 ≤ F P := by
    have h := hF_sc.add_inner_add_half_le_of_hasFDerivAt (hF_sm.hasFDerivAt pStar) P
    linarith
  have hsc2 : F P + ⟪gradF P, pStar - P⟫ + (mu / 2) * ‖pStar - P‖ ^ 2 ≤ F pStar :=
    hF_sc.add_inner_add_half_le_of_hasFDerivAt (hF_sm.hasFDerivAt P) pStar
  have hmono_grad : mu * ‖P - pStar‖ ^ 2 ≤ ⟪gradF P - gradF pStar, P - pStar⟫ := by
    have hnorm_symm : ‖pStar - P‖ = ‖P - pStar‖ := norm_sub_rev pStar P
    have hinner_neg : ⟪gradF P, pStar - P⟫ = -⟪gradF P, P - pStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hnorm_symm, hinner_neg] at hsc2
    rw [inner_sub_left, hinner_star, sub_zero]
    linarith
  have hgrad_diff : ⟪gradF P - gradF pStar, P - pStar⟫ = ⟪WithLp.toLp 2 y, P - pStar⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, gradF, P, hlam]
    let gbar : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ u : V, g u
    have hy_app : ∀ v : V, y v = g v - gbar := fun v ↦
      Matrix.centeringProj_mulVec_apply V g v
    have hsplit :
        ∑ v : V, (p v - pStar v) * (g v - -lam) =
          ∑ v : V, (p v - pStar v) * y v + (gbar + lam) * ∑ v : V, (p v - pStar v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hy_app v]
      ring
    rw [hsplit, Finset.sum_sub_distrib, hp, hpStar_sum, sub_self, mul_zero, add_zero]
  have hy_norm_sq : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, dotProduct, sq]
  have hy_lower_norm : mu ^ 2 * ‖P - pStar‖ ^ 2 ≤ y ⬝ᵥ y := by
    have hcs0 : mu * ‖P - pStar‖ ^ 2 ≤ ⟪gradF P - gradF pStar, P - pStar⟫ := hmono_grad
    rw [hgrad_diff] at hcs0
    have hcs : mu * ‖P - pStar‖ ^ 2 ≤ ‖WithLp.toLp 2 y‖ * ‖P - pStar‖ :=
      hcs0.trans (real_inner_le_norm (WithLp.toLp 2 y) (P - pStar))
    have hsq : (mu * ‖P - pStar‖ ^ 2) ^ 2 ≤ (‖WithLp.toLp 2 y‖ * ‖P - pStar‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcs 2
    have hsq' : mu ^ 2 * ‖P - pStar‖ ^ 2 * ‖P - pStar‖ ^ 2 ≤ (y ⬝ᵥ y) * ‖P - pStar‖ ^ 2 := by
      rw [← hy_norm_sq]
      linarith
    rcases eq_or_lt_of_le (sq_nonneg ‖P - pStar‖) with h0 | hpos
    · rw [← h0, mul_zero]
      exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (y v)
    · exact le_of_mul_le_mul_right hsq' hpos
  have hsmooth_upper : F P - F pStar ≤ (L / 2) * ‖P - pStar‖ ^ 2 := by
    have h := hF_sm.apply_le_add_inner_add_div_norm_sq pStar P
    rw [hinner_star, add_zero] at h
    linarith
  have hy_lower_gap : (2 * mu ^ 2 / L) * (F P - F pStar) ≤ y ⬝ᵥ y := by
    have hnorm_gap : (2 / L) * (F P - F pStar) ≤ ‖P - pStar‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      linarith
    have hmul : mu ^ 2 * ((2 / L) * (F P - F pStar)) ≤ mu ^ 2 * ‖P - pStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_gap (sq_nonneg mu)
    have heq_coef : (2 * mu ^ 2 / L) * (F P - F pStar) = mu ^ 2 * ((2 / L) * (F P - F pStar)) := by
      ring
    rw [heq_coef]
    exact hmul.trans hy_lower_norm
  have hgap_step :
      F P' - F P ≤ -(alpha * G.algebraicConnectivity * mu ^ 2 / L) * (F P - F pStar) := by
    have ha_pos : 0 < G.algebraicConnectivity := hray.1
    have hcoef1 : -(alpha / 2) ≤ 0 := by linarith
    have hstep1 : -(alpha / 2) * (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)) ≤
        -(alpha / 2) * (G.algebraicConnectivity * (y ⬝ᵥ y)) :=
      mul_le_mul_of_nonpos_left hray.2.1 hcoef1
    have hcoef2 : -(alpha / 2) * G.algebraicConnectivity ≤ 0 := by nlinarith
    have hstep2 : -(alpha / 2) * G.algebraicConnectivity * (y ⬝ᵥ y) ≤
        -(alpha / 2) * G.algebraicConnectivity * ((2 * mu ^ 2 / L) * (F P - F pStar)) :=
      mul_le_mul_of_nonpos_left hy_lower_gap hcoef2
    have heq_rhs :
        -(alpha / 2) * G.algebraicConnectivity * ((2 * mu ^ 2 / L) * (F P - F pStar)) =
          -(alpha * G.algebraicConnectivity * mu ^ 2 / L) * (F P - F pStar) := by
      field_simp
    rw [← hquad_eq] at hstep1
    linarith
  change F P' - F pStar ≤ (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) * (F P - F pStar)
  linarith

/-- Global geometric objective contraction along `laplacianGradSeq` on a connected graph. -/
theorem separableObj_laplacianGradSeq_sub_le {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {mu L alpha : ℝ} (hmu : 0 < mu) (hL : 0 < L) {phi gradPhi : V → ℝ → ℝ}
    (hconv : ∀ v : V, StrongConvexOn Set.univ mu (phi v))
    (hsmooth : ∀ v : V, TauCeti.HasLipschitzGrad L (phi v) (gradPhi v))
    (halpha : 0 < alpha) (hstep : alpha * (L * G.maxLapEigenvalue) ≤ 1)
    (p0 : V → ℝ) {pStar : EuclideanSpace ℝ V}
    (hpStar_mem : pStar ∈ budgetHyperplane V (∑ v : V, p0 v))
    (hpStar_min : IsMinOn (separableObj phi) (budgetHyperplane V (∑ v : V, p0 v)) pStar)
    (k : ℕ) :
    separableObj phi
        (WithLp.toLp 2 (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k)) -
      separableObj phi pStar ≤
      (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) ^ k *
        (separableObj phi (WithLp.toLp 2 p0) - separableObj phi pStar) := by
  obtain ⟨hr0, _⟩ := one_sub_rate_bounds_of_connected hG hmu hL hconv hsmooth halpha hstep
  induction k with
  | zero => simp
  | succ k ih =>
    rw [laplacianGradSeq_succ]
    have hstep_k := separableObj_laplacianGradStep_sub_le hG hmu hL hconv hsmooth halpha hstep
      hpStar_mem hpStar_min (sum_laplacianGradSeq_eq G (fun q v ↦ gradPhi v (q v)) alpha p0 k)
    have hmul := mul_le_mul_of_nonneg_left ih hr0
    have hpow :
        (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) ^ (k + 1) =
          (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) *
            (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) ^ k := by ring
    rw [hpow, mul_assoc]
    exact hstep_k.trans hmul

/-- Global geometric convergence of discrete-time Laplacian gradient dynamics on any connected
nontrivial finite graph `G`: for `0 < alpha` with `alpha * (L * G.maxLapEigenvalue) ≤ 1`, the
contraction factor `q := 1 - alpha * G.algebraicConnectivity * mu ^ 2 / L` satisfies `0 ≤ q < 1`,
the squared Euclidean allocation error contracts geometrically as
`(2 / mu) * q ^ k * (F p0 - F pStar)`, and the iterates converge to `pStar`. -/
theorem tendsto_laplacianGradSeq_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {mu L : ℝ} (hmu : 0 < mu) (hL : 0 < L) {phi gradPhi : V → ℝ → ℝ}
    (hconv : ∀ v : V, StrongConvexOn Set.univ mu (phi v))
    (hsmooth : ∀ v : V, TauCeti.HasLipschitzGrad L (phi v) (gradPhi v))
    {alpha : ℝ} (halpha : 0 < alpha) (hstep : alpha * (L * G.maxLapEigenvalue) ≤ 1)
    (p0 : V → ℝ) {pStar : EuclideanSpace ℝ V}
    (hpStar_mem : pStar ∈ budgetHyperplane V (∑ v : V, p0 v))
    (hpStar_min : IsMinOn (separableObj phi) (budgetHyperplane V (∑ v : V, p0 v)) pStar) :
    (0 ≤ 1 - alpha * G.algebraicConnectivity * mu ^ 2 / L ∧
      1 - alpha * G.algebraicConnectivity * mu ^ 2 / L < 1) ∧
      (∀ k : ℕ,
        ∑ v : V, (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2 ≤
          (2 / mu) * (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) ^ k *
            (separableObj phi (WithLp.toLp 2 p0) - separableObj phi pStar)) ∧
      Tendsto (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0) atTop
        (𝓝 (pStar : V → ℝ)) := by
  have hrate := one_sub_rate_bounds_of_connected hG hmu hL hconv hsmooth halpha hstep
  have hconv0 : ∀ v : V, ConvexOn ℝ Set.univ (phi v) := fun v ↦
    (hconv v).convexOn fun r ↦ by positivity
  have hderiv : ∀ v : V, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x := fun v x ↦ by
    have hd := ((hsmooth v).hasFDerivAt x).hasDerivAt
    simpa [RCLike.inner_apply, conj_trivial] using hd
  obtain ⟨hpStar_sum, lam, hlam⟩ :=
    (isMinOn_budgetHyperplane_iff_exists_const_grad hconv0 hderiv).mp ⟨hpStar_mem, hpStar_min⟩
  rw [mem_budgetHyperplane_iff] at hpStar_sum
  let F : EuclideanSpace ℝ V → ℝ := separableObj phi
  let gradF : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun q ↦ WithLp.toLp 2 (fun v ↦ gradPhi v (q v))
  have hF_sc : StrongConvexOn Set.univ mu F := strongConvexOn_separableObj hconv
  have hF_fd : HasFDerivAt F (innerSL ℝ (gradF pStar)) pStar :=
    hasFDerivAt_separableObj hderiv pStar
  have hsq_bound : ∀ k : ℕ,
      ∑ v : V, (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2 ≤
        (2 / mu) * (1 - alpha * G.algebraicConnectivity * mu ^ 2 / L) ^ k *
          (separableObj phi (WithLp.toLp 2 p0) - separableObj phi pStar) := fun k ↦ by
    let Pk : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k)
    have hinner_star : ⟪gradF pStar, Pk - pStar⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, gradF, PiLp.sub_apply, Pk, hlam]
      have hsum :
          ∑ v : V, (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) *
            (-lam) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib,
          sum_laplacianGradSeq_eq G (fun q v ↦ gradPhi v (q v)) alpha p0 k, hpStar_sum,
          sub_self, zero_mul]
      exact hsum
    have hsc := hF_sc.add_inner_add_half_le_of_hasFDerivAt hF_fd Pk
    have hnorm_gap : ‖Pk - pStar‖ ^ 2 ≤ (2 / mu) * (F Pk - F pStar) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
      linarith
    have hnorm_eq :
        ‖Pk - pStar‖ ^ 2 =
          ∑ v : V, (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Pk, Real.norm_eq_abs, sq_abs]
    have hobj_decay := separableObj_laplacianGradSeq_sub_le hG hmu hL hconv hsmooth halpha hstep
      p0 hpStar_mem hpStar_min k
    have h2mu : 0 ≤ 2 / mu := by positivity
    rw [← hnorm_eq, mul_assoc]
    exact hnorm_gap.trans (mul_le_mul_of_nonneg_left hobj_decay h2mu)
  refine ⟨hrate, hsq_bound, ?_⟩
  rw [tendsto_pi_nhds]
  intro v
  let q : ℝ := 1 - alpha * G.algebraicConnectivity * mu ^ 2 / L
  let C : ℝ := (2 / mu) * (separableObj phi (WithLp.toLp 2 p0) - separableObj phi pStar)
  have hpow0 : Tendsto (fun k : ℕ ↦ C * q ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrate.1 hrate.2).const_mul C
  rw [mul_zero] at hpow0
  have hsq_zero :
      Tendsto (fun k : ℕ ↦
        (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
    have hterm :
        (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2 ≤
          ∑ u : V,
            (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k u - pStar u) ^ 2 :=
      Finset.single_le_sum
        (f := fun u : V ↦
          (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k u - pStar u) ^ 2)
        (fun u _ ↦ sq_nonneg _) (Finset.mem_univ v)
    have hb := hsq_bound k
    have hring :
        (2 / mu) * q ^ k * (separableObj phi (WithLp.toLp 2 p0) - separableObj phi pStar) =
          C * q ^ k := by
      dsimp only [C, q]
      ring
    linarith [hb, hring]
  have habs_zero :
      Tendsto (fun k : ℕ ↦
        |laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v|)
        atTop (𝓝 0) := by
    have hsqrt :
        Tendsto (fun k : ℕ ↦
          √((laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2))
          atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa [Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hsqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_zero

end Convergence

/-! ### 5. Active `Fin 3` Path-Graph Witness and Disconnected `Fin 2` Sharpness Counterexample -/

section Witnesses

private lemma strongConvexOn_half_mul_sq (c : ℝ) :
    StrongConvexOn Set.univ c (fun x : ℝ ↦ (c / 2) * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hiden :
      a * ((c / 2) * x ^ 2) + b * ((c / 2) * y ^ 2) - (c / 2) * (a * x + b * y) ^ 2 -
        a * b * (c / 2 * (x - y) ^ 2) =
        (c / 2) * (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [hab, sub_self, mul_zero, zero_mul] at hiden
  linarith

private lemma hasLipschitzGrad_half_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun x : ℝ ↦ (c / 2) * x ^ 2) (fun x : ℝ ↦ c * x) := by
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (hasDerivAt_pow 2 x).const_mul (c / 2)
    have hd' : HasDerivAt (fun y : ℝ ↦ (c / 2) * y ^ 2) (c * x) x := by
      convert hd using 1
      ring
    convert hd'.hasFDerivAt using 1
    ext
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc]

/-- Active `Fin 3` path-graph witness (`SimpleGraph.pathGraph 3`) with heterogeneous weights
`beta = ![1, 2, 2]`, budget `total = 4`, non-consensus initial allocation `p0 = ![4, 0, 0]`,
closed-form optimum `pStar = ![2, 1, 1]`, weight-antitone magnitudes `|pStar 1| ≤ |pStar 0|`,
exact algebraic connectivity `1`, and global geometric convergence at rate `15 / 16`. -/
private theorem fin3_pathGraph_distributed_allocation_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let beta : Fin 3 → ℝ := ![1, 2, 2]
    let phi : Fin 3 → ℝ → ℝ := fun v x ↦ (beta v / 2) * x ^ 2
    let gradPhi : Fin 3 → ℝ → ℝ := fun v x ↦ beta v * x
    let p0 : Fin 3 → ℝ := ![4, 0, 0]
    let pStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
    let alpha : ℝ := 1 / 8
    G.Connected ∧
      G.algebraicConnectivity = 1 ∧
      alpha * (2 * G.maxLapEigenvalue) ≤ 1 ∧
      pStar ∈ budgetHyperplane (Fin 3) (∑ v : Fin 3, p0 v) ∧
      IsMinOn (separableObj phi) (budgetHyperplane (Fin 3) (∑ v : Fin 3, p0 v)) pStar ∧
      |pStar 1| ≤ |pStar 0| ∧
      (∀ k : ℕ,
        ∑ v : Fin 3, (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k v - pStar v) ^ 2 ≤
          8 * (15 / 16 : ℝ) ^ k) ∧
      Tendsto (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0) atTop
        (𝓝 (pStar : Fin 3 → ℝ)) := by
  intro G beta phi gradPhi p0 pStar alpha
  have hG : G.Connected := SimpleGraph.connected_pathGraph.mpr (by norm_num)
  have ha : G.algebraicConnectivity = 1 := by
    dsimp only [G]
    rw [SimpleGraph.algebraicConnectivity_pathGraph_eq_two_sub_two_cos (by norm_num)]
    norm_num [Real.cos_pi_div_three]
  have hmax : G.maxLapEigenvalue ≤ 4 := by
    have hdeg : ∀ v : Fin 3, G.degree v ≤ 2 := fun v ↦
      Nat.lt_succ_iff.mp (G.degree_lt_card_verts v)
    have hle := SimpleGraph.maxLapEigenvalue_le_two_mul_of_forall_degree_le G hdeg
    norm_num at hle
    exact hle
  have hstep : alpha * (2 * G.maxLapEigenvalue) ≤ 1 := by
    dsimp only [alpha]
    linarith
  have hconv : ∀ v : Fin 3, StrongConvexOn Set.univ 1 (phi v) := fun v ↦ by
    fin_cases v
    · simpa [phi, beta] using strongConvexOn_half_mul_sq 1
    · have h2 : StrongConvexOn Set.univ (2 : ℝ) (phi 1) := by
        simpa [phi, beta] using strongConvexOn_half_mul_sq 2
      exact h2.mono (by norm_num)
    · have h2 : StrongConvexOn Set.univ (2 : ℝ) (phi 2) := by
        simpa [phi, beta] using strongConvexOn_half_mul_sq 2
      exact h2.mono (by norm_num)
  have hsmooth : ∀ v : Fin 3, TauCeti.HasLipschitzGrad 2 (phi v) (gradPhi v) := fun v ↦ by
    fin_cases v
    · have h1 : TauCeti.HasLipschitzGrad (1 : ℝ) (phi 0) (gradPhi 0) := by
        simpa [phi, gradPhi, beta] using hasLipschitzGrad_half_mul_sq (c := 1) zero_le_one
      exact h1.mono (by norm_num)
    · simpa [phi, gradPhi, beta] using hasLipschitzGrad_half_mul_sq (c := 2) (by norm_num)
    · simpa [phi, gradPhi, beta] using hasLipschitzGrad_half_mul_sq (c := 2) (by norm_num)
  have hsum0 : ∑ v : Fin 3, p0 v = 4 := by
    simp [p0, Fin.sum_univ_three]
  have hpStar_opt :
      pStar ∈ budgetHyperplane (Fin 3) (∑ v : Fin 3, p0 v) ∧
        IsMinOn (separableObj phi) (budgetHyperplane (Fin 3) (∑ v : Fin 3, p0 v)) pStar := by
    have hconv0 : ∀ v : Fin 3, ConvexOn ℝ Set.univ (phi v) := fun v ↦
      (hconv v).convexOn fun r ↦ by positivity
    have hderiv : ∀ v : Fin 3, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x := fun v x ↦ by
      have hd := ((hsmooth v).hasFDerivAt x).hasDerivAt
      simpa [RCLike.inner_apply, conj_trivial] using hd
    rw [isMinOn_budgetHyperplane_iff_exists_const_grad hconv0 hderiv]
    refine ⟨?_, -2, fun v ↦ ?_⟩
    · rw [mem_budgetHyperplane_iff, hsum0]
      simp [pStar, Fin.sum_univ_three]
      norm_num
    · fin_cases v <;> simp [gradPhi, beta, pStar]
  have hanti : |pStar 1| ≤ |pStar 0| :=
    abs_minimizer_antitone_of_weight (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
      (fun x ↦ by simpa using hasDerivAt_pow 2 x)
      (strictMono_mul_left_of_pos zero_lt_two) (by norm_num)
      (beta := beta) (u := 0) (v := 1) (by simp [beta]) (by simp [beta])
      hpStar_opt.1 hpStar_opt.2
  have hconv_seq := tendsto_laplacianGradSeq_of_connected hG zero_lt_one zero_lt_two hconv hsmooth
    (alpha := alpha) (by norm_num) hstep p0 hpStar_opt.1 hpStar_opt.2
  have hgap0 : separableObj phi (WithLp.toLp 2 p0) - separableObj phi pStar = 4 := by
    simp [separableObj_apply, phi, beta, p0, pStar, Fin.sum_univ_three]
    norm_num
  have hrate_eq : 1 - alpha * G.algebraicConnectivity * (1 : ℝ) ^ 2 / 2 = 15 / 16 := by
    rw [ha]
    dsimp only [alpha]
    norm_num
  refine ⟨hG, ha, hstep, hpStar_opt.1, hpStar_opt.2, hanti, fun k ↦ ?_, hconv_seq.2.2⟩
  have hk := hconv_seq.2.1 k
  rw [hrate_eq, hgap0] at hk
  have hcoeff : (2 / (1 : ℝ)) * (15 / 16 : ℝ) ^ k * 4 = 8 * (15 / 16 : ℝ) ^ k := by ring
  linarith [hk, hcoeff]

/-- Sharpness counterexample on the disconnected edgeless graph `⊥ : SimpleGraph (Fin 2)`:
all strong-convexity, `L`-smoothness, and step-size hypotheses hold with `mu = 1`, `L = 1`,
`alpha = 1 / 2`, yet `p0 = ![1, -1]` is a non-KKT-consensus fixed point of `laplacianGradStep` and
`laplacianGradSeq` fails to converge to the unique constrained minimizer `0`. -/
private theorem fin2_disconnected_sharpness_witness :
    let G : SimpleGraph (Fin 2) := ⊥
    let phi : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x ^ 2
    let gradPhi : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let p0 : Fin 2 → ℝ := ![1, -1]
    let pStar : EuclideanSpace ℝ (Fin 2) := 0
    let alpha : ℝ := 1 / 2
    ¬ G.Connected ∧
      (∀ v : Fin 2, StrongConvexOn Set.univ 1 (phi v)) ∧
      (∀ v : Fin 2, TauCeti.HasLipschitzGrad 1 (phi v) (gradPhi v)) ∧
      alpha * (1 * G.maxLapEigenvalue) ≤ 1 ∧
      pStar ∈ budgetHyperplane (Fin 2) (∑ v : Fin 2, p0 v) ∧
      IsMinOn (separableObj phi) (budgetHyperplane (Fin 2) (∑ v : Fin 2, p0 v)) pStar ∧
      laplacianGradStep G (fun q v ↦ gradPhi v (q v)) alpha p0 = p0 ∧
      ¬ (∃ lam : ℝ, ∀ v : Fin 2, gradPhi v (p0 v) = -lam) ∧
      1 - alpha * G.algebraicConnectivity * (1 : ℝ) ^ 2 / 1 = 1 ∧
      ¬ Tendsto (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0) atTop
          (𝓝 (pStar : Fin 2 → ℝ)) := by
  intro G phi gradPhi p0 pStar alpha
  have hnot_conn : ¬ G.Connected := fun h ↦ by
    obtain ⟨w⟩ := h 0 1
    cases w with
    | cons hadj _ => exact hadj
  have hconv : ∀ v : Fin 2, StrongConvexOn Set.univ 1 (phi v) := fun _ ↦
    strongConvexOn_half_mul_sq 1
  have hsmooth : ∀ v : Fin 2, TauCeti.HasLipschitzGrad 1 (phi v) (gradPhi v) := fun _ ↦ by
    simpa [phi, gradPhi] using hasLipschitzGrad_half_mul_sq (c := 1) zero_le_one
  have hmax0 : G.maxLapEigenvalue = 0 := SimpleGraph.maxLapEigenvalue_bot_fin_two
  have hstep : alpha * (1 * G.maxLapEigenvalue) ≤ 1 := by
    rw [hmax0]
    norm_num
  have hsum0 : ∑ v : Fin 2, p0 v = 0 := by
    simp [p0, Fin.sum_univ_two]
  have hpStar_opt :
      pStar ∈ budgetHyperplane (Fin 2) (∑ v : Fin 2, p0 v) ∧
        IsMinOn (separableObj phi) (budgetHyperplane (Fin 2) (∑ v : Fin 2, p0 v)) pStar := by
    have hconv0 : ∀ v : Fin 2, ConvexOn ℝ Set.univ (phi v) := fun v ↦
      (hconv v).convexOn fun r ↦ by positivity
    have hderiv : ∀ v : Fin 2, ∀ x : ℝ, HasDerivAt (phi v) (gradPhi v x) x := fun v x ↦ by
      have hd := ((hsmooth v).hasFDerivAt x).hasDerivAt
      simpa [RCLike.inner_apply, conj_trivial] using hd
    rw [isMinOn_budgetHyperplane_iff_exists_const_grad hconv0 hderiv]
    refine ⟨?_, 0, fun _ ↦ ?_⟩
    · rw [mem_budgetHyperplane_iff, hsum0]
      simp [pStar]
    · simp [gradPhi, pStar]
  have hlap0 : G.lapMatrix ℝ = 0 := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix]
  have hfix : laplacianGradStep G (fun q v ↦ gradPhi v (q v)) alpha p0 = p0 := by
    rw [laplacianGradStep_def, hlap0, Matrix.zero_mulVec, smul_zero, sub_zero]
  have hnot_const : ¬ (∃ lam : ℝ, ∀ v : Fin 2, gradPhi v (p0 v) = -lam) := by
    rintro ⟨lam, hlam⟩
    have h0 := hlam 0
    have h1 := hlam 1
    simp [gradPhi, p0] at h0 h1
    linarith
  have ha0 : G.algebraicConnectivity = 0 := SimpleGraph.algebraicConnectivity_bot_fin_two
  have hrate1 : 1 - alpha * G.algebraicConnectivity * (1 : ℝ) ^ 2 / 1 = 1 := by
    rw [ha0]
    norm_num
  have hseq_const : ∀ k : ℕ, laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0 k = p0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [laplacianGradSeq_succ, ih, hfix]
  have hnot_tendsto :
      ¬ Tendsto (laplacianGradSeq G (fun q v ↦ gradPhi v (q v)) alpha p0) atTop
          (𝓝 (pStar : Fin 2 → ℝ)) := by
    intro ht
    have ht0 := (tendsto_pi_nhds.mp ht) 0
    have hconst_tend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      refine ht0.congr' (Eventually.of_forall fun k ↦ ?_)
      rw [hseq_const k]
      simp [p0]
    have hconst_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hconst_tend hconst_one
    norm_num at h01
  exact ⟨hnot_conn, hconv, hsmooth, hstep, hpStar_opt.1, hpStar_opt.2, hfix, hnot_const, hrate1,
    hnot_tendsto⟩

end Witnesses

end PaperLib.Optimization.DistributedAllocation

end
