/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Separable Product-Space Objectives and Network Gradient Bounds

This module defines finite-sum separable network objectives (`PaperLib.Optimization.networkCost`),
coordinatewise network gradient fields (`PaperLib.Optimization.networkGrad`), and consensus-anchored
shifted network gradient differences (`PaperLib.Optimization.networkGradDiff`) on the `ℓ²` product
space `PiLp 2 (fun _ : ι ↦ H)`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.networkCost`: aggregate cost `∑ i, f i (x i)` over a finite index type.
* `PaperLib.Optimization.networkGrad`: aggregate gradient `WithLp.toLp 2 (fun i ↦ g i (x i))`.
* `PaperLib.Optimization.networkGradDiff`: shifted gradient difference
  `WithLp.toLp 2 (fun i ↦ g i (y i + x₀) - g i x₀)` anchored at a consensus point `x₀`.

## Main results

* `PaperLib.Optimization.lipschitzWith_networkGrad`: global Lipschitz bound for `networkGrad` from
  uniformly bounded coordinatewise Lipschitz constants.
* `PaperLib.Optimization.hasGradientAt_networkCost`: aggregate Hilbert gradient of `networkCost`.
* `PaperLib.Optimization.convexOn_networkCost`, `PaperLib.Optimization.strongConvexOn_networkCost`:
  preservation of convexity and strong convexity on `PiLp 2`.
* `PaperLib.Optimization.mul_norm_sq_le_inner_networkGradDiff`,
  `PaperLib.Optimization.norm_sq_networkGradDiff_le_mul_inner`: global strong-monotonicity and
  Baillon–Haddad cocoercivity bounds for `networkGradDiff`.
* `PaperLib.Optimization.exists_networkGradDiff_cocoercive_on_closedBall`,
  `PaperLib.Optimization.exists_networkGradDiff_lipschitz_on_isCompact`: local closed-ball
  cocoercivity (in finite dimension) and compact-set Lipschitz bounds for `networkGradDiff`.

## References

* Yurii E. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Springer
  (2014), ISBN 978-1-4419-8853-9.
* Amir Beck, *First-Order Methods in Optimization*, SIAM (2017),
  https://doi.org/10.1137/1.9781611974997.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer (2017), https://doi.org/10.1007/978-3-319-48311-5.
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

section NetworkCostDefs

variable {ι H : Type*} [Fintype ι]

/-- Aggregate network cost `∑ i, f i (x i)` over agents `ι` on `PiLp 2 (fun _ : ι ↦ H)`. -/
@[expose]
def networkCost (f : ι → H → ℝ) (x : PiLp 2 fun _ : ι ↦ H) : ℝ :=
  ∑ i, f i (x i)

/-- Definitional formula for `PaperLib.Optimization.networkCost`. -/
theorem networkCost_def (f : ι → H → ℝ) (x : PiLp 2 fun _ : ι ↦ H) :
    networkCost f x = ∑ i, f i (x i) :=
  rfl

/-- The network cost vanishes on identically zero local costs. -/
@[simp]
theorem networkCost_zero (x : PiLp 2 fun _ : ι ↦ H) :
    networkCost (fun _ (_ : H) ↦ (0 : ℝ)) x = 0 := by
  simp [networkCost_def]

/-- The network cost vanishes on the zero family `0 : ι → H → ℝ`. -/
@[simp, grind =]
theorem networkCost_pi_zero (x : PiLp 2 fun _ : ι ↦ H) :
    networkCost (0 : ι → H → ℝ) x = 0 := by
  simp [networkCost_def]

/-- The network cost over an empty agent index set vanishes. -/
@[simp, grind =]
theorem networkCost_of_isEmpty [IsEmpty ι] (f : ι → H → ℝ) (x : PiLp 2 fun _ : ι ↦ H) :
    networkCost f x = 0 := by
  simp [networkCost_def]

/-- Additivity of `PaperLib.Optimization.networkCost` in the local cost family. -/
theorem networkCost_add (f₁ f₂ : ι → H → ℝ) (x : PiLp 2 fun _ : ι ↦ H) :
    networkCost (f₁ + f₂) x = networkCost f₁ x + networkCost f₂ x := by
  simp [networkCost_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.Optimization.networkCost` under constant multiplication. -/
theorem networkCost_const_mul (c : ℝ) (f : ι → H → ℝ) (x : PiLp 2 fun _ : ι ↦ H) :
    networkCost (fun i z ↦ c * f i z) x = c * networkCost f x := by
  simp [networkCost_def, Finset.mul_sum]

end NetworkCostDefs

section NetworkGradDefs

variable {ι H : Type*}

/-- Aggregate network gradient `WithLp.toLp 2 (fun i ↦ g i (x i))` on
`PiLp 2 (fun _ : ι ↦ H)`. -/
@[expose]
def networkGrad (g : ι → H → H) (x : PiLp 2 fun _ : ι ↦ H) : PiLp 2 fun _ : ι ↦ H :=
  WithLp.toLp 2 fun i ↦ g i (x i)

/-- Definitional formula for `PaperLib.Optimization.networkGrad`. -/
theorem networkGrad_def (g : ι → H → H) (x : PiLp 2 fun _ : ι ↦ H) :
    networkGrad g x = WithLp.toLp 2 fun i ↦ g i (x i) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.networkGrad`. -/
@[simp, grind =]
theorem networkGrad_apply (g : ι → H → H) (x : PiLp 2 fun _ : ι ↦ H) (i : ι) :
    networkGrad g x i = g i (x i) :=
  rfl

/-- The network gradient vanishes on the zero family `0 : ι → H → H`. -/
@[simp, grind =]
theorem networkGrad_zero [AddCommGroup H] (x : PiLp 2 fun _ : ι ↦ H) :
    networkGrad (0 : ι → H → H) x = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Additivity of `PaperLib.Optimization.networkGrad` in the local vector-field family. -/
theorem networkGrad_add [AddCommGroup H] (g₁ g₂ : ι → H → H) (x : PiLp 2 fun _ : ι ↦ H) :
    networkGrad (g₁ + g₂) x = networkGrad g₁ x + networkGrad g₂ x :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Scalar homogeneity of `PaperLib.Optimization.networkGrad` in the local vector-field family. -/
theorem networkGrad_smul {R : Type*} [SMul R H] (c : R) (g : ι → H → H)
    (x : PiLp 2 fun _ : ι ↦ H) :
    networkGrad (c • g) x = c • networkGrad g x :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Shifted network gradient difference `i ↦ g i (y i + x₀) - g i x₀` anchored at consensus
`x₀ : H`. -/
@[expose]
def networkGradDiff [Add H] [Sub H] (g : ι → H → H) (x₀ : H) (y : PiLp 2 fun _ : ι ↦ H) :
    PiLp 2 fun _ : ι ↦ H :=
  WithLp.toLp 2 fun i ↦ g i (y i + x₀) - g i x₀

/-- Definitional formula for `PaperLib.Optimization.networkGradDiff`. -/
theorem networkGradDiff_def [Add H] [Sub H] (g : ι → H → H) (x₀ : H)
    (y : PiLp 2 fun _ : ι ↦ H) :
    networkGradDiff g x₀ y = WithLp.toLp 2 fun i ↦ g i (y i + x₀) - g i x₀ :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.networkGradDiff`. -/
@[simp, grind =]
theorem networkGradDiff_apply [Add H] [Sub H] (g : ι → H → H) (x₀ : H)
    (y : PiLp 2 fun _ : ι ↦ H) (i : ι) :
    networkGradDiff g x₀ y i = g i (y i + x₀) - g i x₀ :=
  rfl

/-- `PaperLib.Optimization.networkGradDiff` vanishes at `y = 0`. -/
@[simp, grind =]
theorem networkGradDiff_zero [AddCommGroup H] (g : ι → H → H) (x₀ : H) :
    networkGradDiff g x₀ 0 = 0 :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change g i ((0 : H) + x₀) - g i x₀ = 0
    rw [zero_add, sub_self]

/-- `PaperLib.Optimization.networkGradDiff` vanishes on the zero family `0 : ι → H → H`. -/
@[simp, grind =]
theorem networkGradDiff_zero_fun [AddCommGroup H] (x₀ : H) (y : PiLp 2 fun _ : ι ↦ H) :
    networkGradDiff (0 : ι → H → H) x₀ y = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ by
    change (0 : H) - 0 = 0
    rw [sub_self]

/-- `PaperLib.Optimization.networkGradDiff` vanishes on any constant local gradient field. -/
@[simp]
theorem networkGradDiff_const [AddCommGroup H] (c : H) (x₀ : H) (y : PiLp 2 fun _ : ι ↦ H) :
    networkGradDiff (fun _ _ ↦ c) x₀ y = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ by
    change c - c = 0
    rw [sub_self]

/-- Additivity of `PaperLib.Optimization.networkGradDiff` in the local vector-field family. -/
theorem networkGradDiff_add [AddCommGroup H] (g₁ g₂ : ι → H → H) (x₀ : H)
    (y : PiLp 2 fun _ : ι ↦ H) :
    networkGradDiff (g₁ + g₂) x₀ y = networkGradDiff g₁ x₀ y + networkGradDiff g₂ x₀ y :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change (g₁ i (y i + x₀) + g₂ i (y i + x₀)) - (g₁ i x₀ + g₂ i x₀) =
      (g₁ i (y i + x₀) - g₁ i x₀) + (g₂ i (y i + x₀) - g₂ i x₀)
    abel

/-- Scalar homogeneity of `PaperLib.Optimization.networkGradDiff` in the local vector-field
family. -/
theorem networkGradDiff_smul {R : Type*} [Monoid R] [AddCommGroup H] [DistribMulAction R H]
    (c : R) (g : ι → H → H) (x₀ : H) (y : PiLp 2 fun _ : ι ↦ H) :
    networkGradDiff (c • g) x₀ y = c • networkGradDiff g x₀ y :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change c • g i (y i + x₀) - c • g i x₀ = c • (g i (y i + x₀) - g i x₀)
    rw [smul_sub]

/-- Relation between `PaperLib.Optimization.networkGradDiff` and
`PaperLib.Optimization.networkGrad`. -/
theorem networkGradDiff_eq_sub [AddCommGroup H] (g : ι → H → H) (x₀ : H)
    (y : PiLp 2 fun _ : ι ↦ H) :
    networkGradDiff g x₀ y =
      networkGrad g (y + WithLp.toLp 2 fun _ ↦ x₀) - networkGrad g (WithLp.toLp 2 fun _ ↦ x₀) :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

end NetworkGradDefs

section NetworkNormed

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]

/-- If each local gradient `g i` is `M i`-Lipschitz with `M i ≤ M_max`, then `networkGrad g` is
`M_max`-Lipschitz on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem lipschitzWith_networkGrad {g : ι → H → H} {M : ι → ℝ≥0} {M_max : ℝ≥0}
    (hM : ∀ i, LipschitzWith (M i) (g i)) (hle : ∀ i, M i ≤ M_max) :
    LipschitzWith M_max (networkGrad g) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg M_max.2 (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖g i (x i) - g i (y i)‖ ≤ (M_max : ℝ) * ‖x i - y i‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact ((hM i).dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hle i)) dist_nonneg)
  rw [PiLp.sub_apply, PiLp.sub_apply, networkGrad_apply, networkGrad_apply, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg M_max.2 (norm_nonneg _))).mpr hi

end NetworkNormed

section NetworkProperties

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If each local cost `f i` has gradient `g i`, then `networkCost f` has gradient
`networkGrad g` on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem hasGradientAt_networkCost [CompleteSpace H] {f : ι → H → ℝ} {g : ι → H → H}
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x) (x : PiLp 2 fun _ : ι ↦ H) :
    HasGradientAt (networkCost f) (networkGrad g x) x := by
  have hterm : ∀ i : ι, HasFDerivAt (fun z : PiLp 2 fun _ : ι ↦ H ↦ f i (z i))
      ((innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ H) i)) x := fun i ↦
    (FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i (x i))).comp x
      (PiLp.proj 2 (fun _ : ι ↦ H) i).hasFDerivAt
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦ hterm i
  have hsum : HasFDerivAt (networkCost f)
      (∑ i : ι, (innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ H) i)) x := by
    convert hsum_raw using 1
    ext z; simp [networkCost_def]
  have hclm : (∑ i : ι, (innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ H) i)) =
      innerSL ℝ (networkGrad g x) := by
    ext v; simp [PiLp.inner_apply, PiLp.proj_apply]
  rw [hclm] at hsum
  exact FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- The network aggregate cost `networkCost f` is convex on `Set.univ` whenever each local cost
`f i` is convex on `Set.univ`. -/
theorem convexOn_networkCost {f : ι → H → ℝ} (hf : ∀ i, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (networkCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [networkCost_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using (hf i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

/-- The network aggregate cost `networkCost f` is `m_min`-strongly convex on `Set.univ` whenever
each `f i` is `m i`-strongly convex with `m_min ≤ m i`. -/
theorem strongConvexOn_networkCost {f : ι → H → ℝ} {m : ι → ℝ} {m_min : ℝ}
    (hf : ∀ i, StrongConvexOn univ (m i) (f i)) (hm : ∀ i, m_min ≤ m i) :
    StrongConvexOn univ m_min (networkCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ i : ι, f i (a • x i + b • y i) ≤
      a * f i (x i) + b * f i (y i) - a * b * (m_min / 2 * ‖x i - y i‖ ^ 2) := fun i ↦ by
    have hi := (hf i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
    simp only [smul_eq_mul] at hi
    have hmi : m_min / 2 * ‖x i - y i‖ ^ 2 ≤ m i / 2 * ‖x i - y i‖ ^ 2 := by
      gcongr; exact hm i
    nlinarith [mul_nonneg ha hb]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ ↦ hcoord i
  simp only [networkCost_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  simpa only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply] using hsum

/-- Strong-monotonicity bound for `PaperLib.Optimization.networkGradDiff`:
`m_min * ‖y‖ ^ 2 ≤ ⟪y, networkGradDiff g x₀ y⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_networkGradDiff [CompleteSpace H] {f : ι → H → ℝ} {g : ι → H → H}
    {m : ι → ℝ} {m_min : ℝ} (hf : ∀ i, StrongConvexOn univ (m i) (f i))
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x) (hm : ∀ i, m_min ≤ m i)
    (x₀ : H) (y : PiLp 2 fun _ : ι ↦ H) :
    m_min * ‖y‖ ^ 2 ≤ ⟪y, networkGradDiff g x₀ y⟫_ℝ := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hg i z)).mp (hf i) x₀ (mem_univ _) (y i + x₀) (mem_univ _)
  rw [add_sub_cancel_right, real_inner_comm] at hi
  simpa [networkGradDiff_apply] using (mul_le_mul_of_nonneg_right (hm i) (sq_nonneg ‖y i‖)).trans hi

/-- Global Baillon–Haddad bound for `PaperLib.Optimization.networkGradDiff`:
`‖networkGradDiff g x₀ y‖ ^ 2 ≤ M_max * ⟪y, networkGradDiff g x₀ y⟫_ℝ`. -/
theorem norm_sq_networkGradDiff_le_mul_inner [CompleteSpace H] {f : ι → H → ℝ} {g : ι → H → H}
    {M : ι → ℝ≥0} {M_max : ℝ} (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x) (hM : ∀ i, LipschitzWith (M i) (g i))
    (hle : ∀ i, (M i : ℝ) ≤ M_max) (x₀ : H) (y : PiLp 2 fun _ : ι ↦ H) :
    ‖networkGradDiff g x₀ y‖ ^ 2 ≤ M_max * ⟪y, networkGradDiff g x₀ y⟫_ℝ := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbh := FirstOrder.baillon_haddad_of_hasGradientAt (hf i) (hg i) (hM i) x₀ (y i + x₀)
  have hnn : 0 ≤ ⟪g i (y i + x₀) - g i x₀, (y i + x₀) - x₀⟫_ℝ :=
    (FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ hg i z)).mp (hf i) x₀ (mem_univ _) (y i + x₀) (mem_univ _)
  rw [add_sub_cancel_right] at hbh hnn
  rw [networkGradDiff_apply, real_inner_comm]
  exact hbh.trans (mul_le_mul_of_nonneg_right (hle i) hnn)

/-- Local ball cocoercivity for `PaperLib.Optimization.networkGradDiff` on a finite-dimensional
real inner product space `H`. -/
theorem exists_networkGradDiff_cocoercive_on_closedBall [FiniteDimensional ℝ H]
    {f : ι → H → ℝ} {g : ι → H → H} (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x) (hlip : ∀ i, LocallyLipschitz (g i))
    (x₀ : H) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ Metric.closedBall (0 : PiLp 2 fun _ : ι ↦ H) R,
      ‖networkGradDiff g x₀ y‖ ^ 2 ≤ M * ⟪y, networkGradDiff g x₀ y⟫_ℝ ∧
        ‖networkGradDiff g x₀ y‖ ≤ M * ‖y‖ := by
  choose Mᵢ hMᵢ_pos hMᵢ_bound using fun i : ι ↦
    FirstOrder.exists_ball_cocoercive_of_locallyLipschitz (hf i) (hg i) (hlip i) x₀ R
  let M : ℝ := 1 + ∑ i : ι, Mᵢ i
  have hMpos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ (hMᵢ_pos i).le)
  have hM_le : ∀ i : ι, Mᵢ i ≤ M := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (hMᵢ_pos j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨M, hMpos, fun y hy ↦ ?_⟩
  have hR0 : 0 ≤ R := dist_nonneg.trans hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hc1 : ‖networkGradDiff g x₀ y‖ ^ 2 ≤ M * ⟪y, networkGradDiff g x₀ y⟫_ℝ := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi : y i + x₀ ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact (PiLp.norm_apply_le y i).trans hy
    have hi := (hMᵢ_bound i (y i + x₀) hyi x₀ (Metric.mem_closedBall_self hR0)).1
    have hnn : 0 ≤ ⟪g i (y i + x₀) - g i x₀, y i⟫_ℝ := by
      simpa using (FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
        (fun z _ ↦ hg i z)).mp (hf i) x₀ (mem_univ _) (y i + x₀) (mem_univ _)
    rw [add_sub_cancel_right] at hi
    rw [networkGradDiff_apply, real_inner_comm]
    exact hi.trans (mul_le_mul_of_nonneg_right (hM_le i) hnn)
  refine ⟨hc1, ?_⟩
  by_cases h0 : ‖networkGradDiff g x₀ y‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖networkGradDiff g x₀ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs : ‖networkGradDiff g x₀ y‖ ^ 2 ≤ (M * ‖y‖) * ‖networkGradDiff g x₀ y‖ :=
      hc1.trans ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hMpos.le).trans_eq (by ring))
    exact le_of_mul_le_mul_right (by linarith [sq ‖networkGradDiff g x₀ y‖]) hpos

/-- Compact-set Lipschitz bound for `PaperLib.Optimization.networkGradDiff` on any real inner
product space `H`. -/
theorem exists_networkGradDiff_lipschitz_on_isCompact {g : ι → H → H}
    (hlip : ∀ i, LocallyLipschitz (g i)) {K : Set (PiLp 2 fun _ : ι ↦ H)} (hK : IsCompact K)
    (x₀ : H) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ K, ‖networkGradDiff g x₀ y‖ ≤ M * ‖y‖ := by
  have hcomp : ∀ i : ι, IsCompact (((fun y : PiLp 2 fun _ : ι ↦ H ↦ y i + x₀) '' K) ∪ {x₀}) :=
    fun i ↦ (hK.image (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ H) i).continuous).add
      continuous_const)).union isCompact_singleton
  choose Mᵢ _ hMᵢ_lip using fun i : ι ↦
    FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact (hlip i) (hcomp i)
  let M : ℝ := 1 + ∑ i : ι, (Mᵢ i : ℝ)
  have hMpos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (Mᵢ i).2)
  have hM_le : ∀ i : ι, (Mᵢ i : ℝ) ≤ M := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (Mᵢ j).2) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨M, hMpos, fun y hy ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMpos.le (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdist := (hMᵢ_lip i).dist_le_mul (y i + x₀) (Or.inl ⟨y, hy, rfl⟩) x₀ (Or.inr rfl)
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right] at hdist
  have hle_M : ‖g i (y i + x₀) - g i x₀‖ ≤ M * ‖y i‖ :=
    hdist.trans (mul_le_mul_of_nonneg_right (hM_le i) (norm_nonneg _))
  rw [networkGradDiff_apply, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMpos.le (norm_nonneg _))).mpr hle_M

end NetworkProperties

example :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x ^ 2 else 2 * x ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 2 * x else 4 * x
    let y : PiLp 2 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    StrongConvexOn univ (2 : ℝ) (networkCost f) ∧
    LipschitzWith 4 (networkGrad g) ∧
    (∀ x, HasGradientAt (networkCost f) (networkGrad g x) x) ∧
    0 < networkCost f y ∧
    networkGradDiff g 0 y ≠ 0 := by
  dsimp only
  have hf_sc : ∀ i : Fin 2, StrongConvexOn univ (2 : ℝ)
      (fun x : ℝ ↦ if i = 0 then x ^ 2 else 2 * x ^ 2) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa using FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
        (f := fun x : ℝ ↦ x ^ 2) (g := fun x ↦ 2 * x) (g' := fun _ ↦ 2)
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
        (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) (fun _ _ ↦ le_rfl)
    · simpa using FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
        (f := fun x : ℝ ↦ 2 * x ^ 2) (g := fun x ↦ 4 * x) (g' := fun _ ↦ (4 : ℝ))
        (fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring)
        (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul (4 : ℝ))
        (fun _ _ ↦ by norm_num)
  have hg_grad : ∀ i : Fin 2, ∀ x : ℝ,
      HasGradientAt (fun z : ℝ ↦ if i = 0 then z ^ 2 else 2 * z ^ 2)
        (if i = 0 then 2 * x else 4 * x) x := by
    rw [Fin.forall_fin_two]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simpa using (hasDerivAt_pow 2 x).hasGradientAt'
    · simpa using ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by ring) |>.hasGradientAt'
  have hg_lip : ∀ i : Fin 2, LipschitzWith 4 (fun x : ℝ ↦ if i = 0 then 2 * x else 4 * x) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simpa using lipschitzWith_iff_dist_le_mul.mpr fun x y : ℝ ↦ by
        simp only [dist_eq_norm, Real.norm_eq_abs, ← mul_sub, abs_mul]
        norm_num
        linarith [abs_nonneg (x - y)]
    · simpa using lipschitzWith_iff_dist_le_mul.mpr fun x y : ℝ ↦ by
        simp [dist_eq_norm, Real.norm_eq_abs, ← mul_sub]
  refine ⟨strongConvexOn_networkCost hf_sc (fun _ ↦ le_rfl),
    lipschitzWith_networkGrad hg_lip (fun _ ↦ le_rfl),
    fun x ↦ hasGradientAt_networkCost hg_grad x, ?_, ?_⟩
  · norm_num [networkCost_def, Fin.sum_univ_two]
  · intro h
    have h0 := congrArg (fun z : PiLp 2 fun _ : Fin 2 ↦ ℝ ↦ z 0) h
    simp [networkGradDiff_apply] at h0

end PaperLib.Optimization
