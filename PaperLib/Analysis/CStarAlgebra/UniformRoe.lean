/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Uniform Roe $C^*$-Algebras on Pseudometric Spaces

This module develops controlled uniform propagation, the unital algebraic uniform Roe $*$-algebra
$\mathbb{C}_u[Y]$, and its operator-norm closure, the unital uniform Roe $C^*$-algebra
$C^*_u(Y) \subseteq \mathcal{B}(\ell^2(Y, \mathbb{C}))$, on an arbitrary pseudometric space
$(Y, d)$ under standard Lean axioms.

Acting with multiplicity one on $\ell^2(Y, \mathbb{C})$ via `PaperLib.ell2Basis Y`, the identity
operator has uniform propagation $0$, so $\mathbb{C}_u[Y]$ and $C^*_u(Y)$ are unital
$*$-subalgebras of $\mathcal{B}(\ell^2(Y, \mathbb{C}))$. Norm-closedness yields spectral and
inverse permanence and closure under continuous functional calculus, including positive and inverse
square roots of coercive self-adjoint operators, while the Schur test builds bounded
finite-propagation operators from controlled kernels.

## Main declarations

* `ContinuousLinearMap.ext_ell2Basis`, `ContinuousLinearMap.norm_inner_ell2Basis_le`: matrix-entry
  extensionality and uniform norm bound $|\langle \delta_u, A \delta_v \rangle| \le \|A\|$.
* `ContinuousLinearMap.HasUniformPropagationLE`, `ContinuousLinearMap.HasFiniteUniformPropagation`:
  uniform propagation at most $R \ge 0$ and finite uniform propagation on $\ell^2(Y, \mathbb{C})$,
  with closure under monotonicity, `0`, `id`/`1`, addition, negation, subtraction, scalar
  multiplication, Hilbert adjoint `star`, and composition/multiplication.
* `Metric.algebraicUniformRoeAlgebra`, `Metric.uniformRoeSubalgebra`, `Metric.UniformRoeAlgebra`,
  `Metric.instIsClosedUniformRoeSubalgebra`, `Metric.instStarOrderedRingUniformRoeAlgebra`:
  $\mathbb{C}_u[Y]$, $C^*_u(Y)$, and the bundled unital $C^*$-algebra `Metric.UniformRoeAlgebra Y`.
* `ContinuousLinearMap.smul_one_le_iff_isSelfAdjoint_and_re_inner_ge`,
  `ContinuousLinearMap.isPositive_and_isUnit_of_coercive`,
  `Metric.inv_mem_uniformRoeSubalgebra`, `Metric.spectrum_eq_of_mem_uniformRoeSubalgebra`,
  `Metric.cfc_complex_mem_uniformRoeSubalgebra`,
  `Metric.exists_posSqrt_and_inv_mem_uniformRoeSubalgebra`: Loewner-order characterization of
  coercivity, inverse and spectral permanence in $C^*_u(Y)$, and positive square-root and inverse
  square-root closure for coercive self-adjoint operators in $C^*_u(Y)$.
* `Metric.HasBoundedGeometryDiscrete`, `Metric.hasBoundedGeometryDiscrete_iff_ball`,
  `Metric.HasBoundedGeometryDiscrete.exists_slice_bound`,
  `ContinuousLinearMap.ofBoundedPropKernel`,
  `ContinuousLinearMap.inner_ell2Basis_ofBoundedPropKernel`,
  `ContinuousLinearMap.norm_ofBoundedPropKernel_le`,
  `ContinuousLinearMap.hasUniformPropagationLE_ofBoundedPropKernel`,
  `ContinuousLinearMap.ofBoundedPropKernel_mem_uniformRoeSubalgebra`,
  `ContinuousLinearMap.star_ofBoundedPropKernel`: discrete bounded geometry and Schur-test bounded
  kernel operators $T_K \in \mathbb{C}_u[Y] \subseteq C^*_u(Y)$ with $\|T_K\| \le N M$ and
  $(T_K)^* = T_{K^*}$.
* `Metric.not_mem_uniformRoeSubalgebra_of_forall_exists_gt_dist`, `Metric.intShift`,
  `Metric.intShift_mem_uniformRoeSubalgebra`, `Metric.intReflect`,
  `Metric.intReflect_not_mem_uniformRoeSubalgebra`, `Metric.intCoerciveLaplacian`,
  `Metric.exists_posSqrt_intCoerciveLaplacian`: off-diagonal decay obstruction and concrete
  witnesses on $\mathbb{Z}$ separating $S \in C^*_u(\mathbb{Z})$ from
  $J \notin C^*_u(\mathbb{Z})$, plus a non-diagonal coercive self-adjoint witness in
  $C^*_u(\mathbb{Z})$.
-/

@[expose] public section

open Filter Metric PaperLib Set Topology
open scoped ComplexOrder InnerProductSpace NNReal

universe u

namespace ContinuousLinearMap

/-! ### Matrix Determination and Controlled Uniform Propagation on $\ell^2(Y, \mathbb{C})$ -/

section BasisExt

private lemma lp_single_eq_smul_ell2Basis {Y : Type u} [DecidableEq Y] (y : Y) (c : ℂ) :
    lp.single 2 y c = c • ell2Basis Y y := by
  ext x
  by_cases hx : x = y
  · subst hx; simp
  · simp [ell2Basis_apply_of_ne hx, lp.single_apply, Pi.single_eq_of_ne hx]

/-- Every matrix entry $\langle \delta_u, A \delta_v \rangle_{\mathbb{C}}$ of a bounded operator
$A$ on $\ell^2(Y, \mathbb{C})$ is bounded in norm by $\|A\|$. -/
theorem norm_inner_ell2Basis_le {Y : Type u}
    (A : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) (u v : Y) :
    ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖ ≤ ‖A‖ := calc
  ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖
    ≤ ‖ell2Basis Y u‖ * ‖A (ell2Basis Y v)‖ := norm_inner_le_norm _ _
  _ ≤ 1 * (‖A‖ * ‖ell2Basis Y v‖) := by
      rw [norm_ell2Basis]; gcongr; exact A.le_opNorm (ell2Basis Y v)
  _ = ‖A‖ := by rw [norm_ell2Basis, mul_one, one_mul]

/-- Two bounded linear operators on $\ell^2(Y, \mathbb{C})$ are equal if and only if they have the
same matrix coefficients with respect to `PaperLib.ell2Basis Y`. -/
theorem ext_ell2Basis {Y : Type u} {A B : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (h : ∀ u v : Y, ⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ = ⟪ell2Basis Y u, B (ell2Basis Y v)⟫_ℂ) :
    A = B := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hbasis : ∀ v : Y, A (ell2Basis Y v) = B (ell2Basis Y v) := fun v ↦ by
    ext u; simpa [inner_ell2Basis_left] using h u v
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hA := (lp.hasSum_single (by norm_num) f).map A A.continuous
  have hB := (lp.hasSum_single (by norm_num) f).map B B.continuous
  have hfun : (A ∘ fun y : Y ↦ lp.single 2 y (f y)) = (B ∘ fun y : Y ↦ lp.single 2 y (f y)) := by
    ext y; simp only [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul, hbasis y]
  rw [hfun] at hA; exact hA.unique hB

end BasisExt

section UniformPropagation

variable {Y : Type u} [PseudoMetricSpace Y]

/-- A bounded operator $T$ on $\ell^2(Y, \mathbb{C})$ has **uniform propagation at most $R$** if
$0 \le R$ and $\langle \delta_u, T \delta_v \rangle_{\mathbb{C}} = 0$ whenever $d(u, v) > R$. -/
def HasUniformPropagationLE (R : ℝ) (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    Prop :=
  0 ≤ R ∧ ∀ u v : Y, R < dist u v → ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0

lemma hasUniformPropagationLE_def (R : ℝ) (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasUniformPropagationLE R T =
      (0 ≤ R ∧ ∀ u v : Y, R < dist u v → ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0) := rfl

@[grind =]
theorem hasUniformPropagationLE_iff (R : ℝ) (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasUniformPropagationLE R T ↔
      0 ≤ R ∧ ∀ u v : Y, R < dist u v → ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0 := Iff.rfl

/-- The zero operator on $\ell^2(Y, \mathbb{C})$ has uniform propagation at most $0$. -/
theorem hasUniformPropagationLE_zero :
    HasUniformPropagationLE (0 : ℝ) (0 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  ⟨le_rfl, fun _ _ _ ↦ by simp⟩

/-- The identity operator on $\ell^2(Y, \mathbb{C})$ has uniform propagation at most $0$. -/
theorem hasUniformPropagationLE_id :
    HasUniformPropagationLE (0 : ℝ) (ContinuousLinearMap.id ℂ (lp (fun _ : Y ↦ ℂ) 2)) :=
  ⟨le_rfl, fun u v huv ↦ by
    have hne : v ≠ u := fun h ↦ by subst h; simp at huv
    simp [inner_ell2Basis_of_ne hne]⟩

/-- The multiplicative unit $1$ on $\ell^2(Y, \mathbb{C})$ has uniform propagation at most $0$. -/
theorem hasUniformPropagationLE_one :
    HasUniformPropagationLE (0 : ℝ) (1 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  hasUniformPropagationLE_id

/-- A bounded operator $T$ on $\ell^2(Y, \mathbb{C})$ has **finite uniform propagation** if there
exists $R \in \mathbb{R}$ such that `HasUniformPropagationLE R T` holds. -/
def HasFiniteUniformPropagation (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) : Prop :=
  ∃ R : ℝ, HasUniformPropagationLE R T

lemma hasFiniteUniformPropagation_def (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasFiniteUniformPropagation T = (∃ R : ℝ, HasUniformPropagationLE R T) := rfl

@[simp, grind =]
theorem hasFiniteUniformPropagation_iff (T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :
    HasFiniteUniformPropagation T ↔ ∃ R : ℝ, HasUniformPropagationLE R T := Iff.rfl

/-- The zero operator on $\ell^2(Y, \mathbb{C})$ has finite uniform propagation. -/
theorem hasFiniteUniformPropagation_zero :
    HasFiniteUniformPropagation (0 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  ⟨0, hasUniformPropagationLE_zero⟩

/-- The identity operator on $\ell^2(Y, \mathbb{C})$ has finite uniform propagation. -/
theorem hasFiniteUniformPropagation_id :
    HasFiniteUniformPropagation (ContinuousLinearMap.id ℂ (lp (fun _ : Y ↦ ℂ) 2)) :=
  ⟨0, hasUniformPropagationLE_id⟩

/-- The multiplicative unit $1$ on $\ell^2(Y, \mathbb{C})$ has finite uniform propagation. -/
theorem hasFiniteUniformPropagation_one :
    HasFiniteUniformPropagation (1 : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  ⟨0, hasUniformPropagationLE_one⟩

section Operations

variable {R R₁ R₂ : ℝ} {T S : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}

/-- Nonnegativity of any admissible uniform propagation bound $R$. -/
theorem HasUniformPropagationLE.nonneg (hT : HasUniformPropagationLE R T) : 0 ≤ R := hT.1

/-- Off-diagonal vanishing of matrix entries beyond the propagation radius $R$. -/
theorem HasUniformPropagationLE.inner_eq_zero (hT : HasUniformPropagationLE R T) {u v : Y}
    (huv : R < dist u v) : ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = 0 := hT.2 u v huv

/-- Monotonicity of uniform propagation with respect to the scale parameter $R$. -/
theorem HasUniformPropagationLE.mono (hT : HasUniformPropagationLE R₁ T) (hR : R₁ ≤ R₂) :
    HasUniformPropagationLE R₂ T :=
  ⟨hT.1.trans hR, fun u v huv ↦ hT.2 u v (lt_of_le_of_lt hR huv)⟩

/-- Sum of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation at most
$\max(R_1, R_2)$. -/
theorem HasUniformPropagationLE.add (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (max R₁ R₂) (T + S) :=
  ⟨le_max_of_le_left hT.1, fun u v huv ↦ by
    rw [add_apply, inner_add_right, hT.2 u v (lt_of_le_of_lt (le_max_left R₁ R₂) huv),
      hS.2 u v (lt_of_le_of_lt (le_max_right R₁ R₂) huv), add_zero]⟩

/-- Scalar multiplication preserves uniform propagation bounds. -/
theorem HasUniformPropagationLE.smul (hT : HasUniformPropagationLE R T) (c : ℂ) :
    HasUniformPropagationLE R (c • T) :=
  ⟨hT.1, fun u v huv ↦ by rw [smul_apply, inner_smul_right, hT.2 u v huv, mul_zero]⟩

/-- Negation preserves uniform propagation bounds. -/
theorem HasUniformPropagationLE.neg (hT : HasUniformPropagationLE R T) :
    HasUniformPropagationLE R (-T) := by simpa using hT.smul (-1 : ℂ)

/-- Difference of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation
at most $\max(R_1, R_2)$. -/
theorem HasUniformPropagationLE.sub (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (max R₁ R₂) (T - S) := by
  rw [sub_eq_add_neg]; exact hT.add hS.neg

/-- Taking the Hilbert-space adjoint (`star`) preserves uniform propagation bounds. -/
theorem HasUniformPropagationLE.star_op (hT : HasUniformPropagationLE R T) :
    HasUniformPropagationLE R (star T) :=
  ⟨hT.1, fun u v huv ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, hT.2 v u (by rwa [dist_comm]), map_zero]⟩

/-- Composition of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation
at most $R_1 + R_2$. -/
theorem HasUniformPropagationLE.comp (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (R₁ + R₂) (T.comp S) := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine ⟨add_nonneg hT.1 hS.1, fun u v huv ↦ ?_⟩
  let w := S (ell2Basis Y v)
  let φ : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] ℂ := (innerSL ℂ (ell2Basis Y u)).comp T
  have hmap := (lp.hasSum_single (by norm_num) w).map φ φ.continuous
  have hzero : (φ ∘ fun y : Y ↦ lp.single 2 y (w y)) = 0 := by
    ext y; rw [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul, Pi.zero_apply]
    change w y * ⟪ell2Basis Y u, T (ell2Basis Y y)⟫_ℂ = 0
    have htri := dist_triangle u y v
    by_cases h1 : R₁ < dist u y
    · rw [hT.2 u y h1, mul_zero]
    · rw [show w y = 0 by simpa [w, inner_ell2Basis_left] using hS.2 y v (by linarith), zero_mul]
  rw [hzero] at hmap; exact hmap.unique hasSum_zero

/-- Product of operators of uniform propagation $\le R_1$ and $\le R_2$ has uniform propagation at
most $R_1 + R_2$. -/
theorem HasUniformPropagationLE.mul (hT : HasUniformPropagationLE R₁ T)
    (hS : HasUniformPropagationLE R₂ S) : HasUniformPropagationLE (R₁ + R₂) (T * S) := hT.comp hS

/-- Any operator satisfying `HasUniformPropagationLE R T` has finite uniform propagation. -/
theorem HasUniformPropagationLE.hasFiniteUniformPropagation (hT : HasUniformPropagationLE R T) :
    HasFiniteUniformPropagation T := ⟨R, hT⟩

/-- Finite uniform propagation is closed under addition. -/
theorem HasFiniteUniformPropagation.add (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T + S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨max R₁ R₂, hR₁.add hR₂⟩

/-- Finite uniform propagation is closed under scalar multiplication. -/
theorem HasFiniteUniformPropagation.smul (hT : HasFiniteUniformPropagation T) (c : ℂ) :
    HasFiniteUniformPropagation (c • T) := let ⟨R, hR⟩ := hT; ⟨R, hR.smul c⟩

/-- Finite uniform propagation is closed under negation. -/
theorem HasFiniteUniformPropagation.neg (hT : HasFiniteUniformPropagation T) :
    HasFiniteUniformPropagation (-T) := let ⟨R, hR⟩ := hT; ⟨R, hR.neg⟩

/-- Finite uniform propagation is closed under subtraction. -/
theorem HasFiniteUniformPropagation.sub (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T - S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨max R₁ R₂, hR₁.sub hR₂⟩

/-- Finite uniform propagation is closed under the Hilbert-space adjoint (`star`). -/
theorem HasFiniteUniformPropagation.star_op (hT : HasFiniteUniformPropagation T) :
    HasFiniteUniformPropagation (star T) := let ⟨R, hR⟩ := hT; ⟨R, hR.star_op⟩

/-- Finite uniform propagation is closed under composition. -/
theorem HasFiniteUniformPropagation.comp (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T.comp S) :=
  let ⟨R₁, hR₁⟩ := hT; let ⟨R₂, hR₂⟩ := hS; ⟨R₁ + R₂, hR₁.comp hR₂⟩

/-- Finite uniform propagation is closed under operator multiplication. -/
theorem HasFiniteUniformPropagation.mul (hT : HasFiniteUniformPropagation T)
    (hS : HasFiniteUniformPropagation S) : HasFiniteUniformPropagation (T * S) := hT.comp hS

end Operations

end UniformPropagation

/-! ### Coercivity, Loewner Order, and Operator Invertibility on Hilbert Spaces -/

section Coercivity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Characterization of the Loewner lower bound `(c : ℂ) • 1 ≤ G` on a complex Hilbert space:
`(c : ℂ) • 1 ≤ G` holds if and only if `G` is self-adjoint and
`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ` for all `ξ : H`. -/
theorem smul_one_le_iff_isSelfAdjoint_and_re_inner_ge (G : H →L[ℂ] H) (c : ℝ) :
    (c : ℂ) • (1 : H →L[ℂ] H) ≤ G ↔
      IsSelfAdjoint G ∧ ∀ ξ : H, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ := by
  have hc_sa : IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) := by
    change star ((c : ℂ) • (1 : H →L[ℂ] H)) = (c : ℂ) • (1 : H →L[ℂ] H); simp
  have hinner_c : ∀ ξ : H, RCLike.re ⟪((c : ℂ) • (1 : H →L[ℂ] H)) ξ, ξ⟫_ℂ = c * ‖ξ‖ ^ 2 := fun ξ ↦
    by rw [smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal,
      ← RCLike.ofReal_eq_complex_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  rw [ContinuousLinearMap.le_def]
  refine ⟨fun hpos ↦ ?_, fun ⟨hG_sa, hcoer⟩ ↦ ?_⟩
  · have hsub_sa : IsSelfAdjoint (G - (c : ℂ) • (1 : H →L[ℂ] H)) :=
      isSelfAdjoint_iff_isSymmetric.mpr hpos.isSymmetric
    refine ⟨by simpa using hsub_sa.add hc_sa, fun ξ ↦ ?_⟩
    have h0 : 0 ≤ RCLike.re ⟪(G - (c : ℂ) • (1 : H →L[ℂ] H)) ξ, ξ⟫_ℂ := hpos.re_inner_nonneg_left ξ
    rwa [sub_apply, inner_sub_left, map_sub, hinner_c, sub_nonneg, inner_re_symm] at h0
  · refine ⟨isSelfAdjoint_iff_isSymmetric.mp (hG_sa.sub hc_sa), fun ξ ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(G - (c : ℂ) • (1 : H →L[ℂ] H)) ξ, ξ⟫_ℂ
    rw [sub_apply, inner_sub_left, map_sub, hinner_c, sub_nonneg, inner_re_symm]; exact hcoer ξ

/-- Every self-adjoint coercive operator `G : H →L[ℂ] H` satisfying
`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ` with `c > 0` is positive (`G.IsPositive`, i.e., `0 ≤ G`) and
invertible in `H →L[ℂ] H`. -/
theorem isPositive_and_isUnit_of_coercive {G : H →L[ℂ] H} (hG_sa : IsSelfAdjoint G)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ ξ : H, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ) :
    G.IsPositive ∧ IsUnit G := by
  have hpos : G.IsPositive := ⟨isSelfAdjoint_iff_isSymmetric.mp hG_sa, fun ξ ↦ by
    change 0 ≤ RCLike.re ⟪G ξ, ξ⟫_ℂ
    rw [inner_re_symm]; exact (mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hcoer ξ)⟩
  refine ⟨hpos, isUnit_of_forall_le_norm_inner_map G (c := ⟨c, hc.le⟩) hc fun ξ ↦ calc
    ‖ξ‖ ^ 2 * c = c * ‖ξ‖ ^ 2 := mul_comm _ _
    _ ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ := hcoer ξ
    _ = RCLike.re ⟪G ξ, ξ⟫_ℂ := inner_re_symm ξ (G ξ)
    _ ≤ ‖⟪G ξ, ξ⟫_ℂ‖ := RCLike.re_le_norm _⟩

private theorem closedSubalgebra_inv_mem (A_sub : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A_sub : Set (H →L[ℂ] H))] (u : (H →L[ℂ] H)ˣ) (hu : u.val ∈ A_sub) :
    (u⁻¹).val ∈ A_sub := by
  let a : ↥A_sub := ⟨u.val, hu⟩
  have ha_unit : IsUnit a := (StarSubalgebra.coe_isUnit A_sub).mp u.isUnit
  let v : (↥A_sub)ˣ := ha_unit.unit
  have hv_val : v.val.val = u.val := congrArg Subtype.val ha_unit.unit_spec
  have hv_mul : u.val * (v⁻¹).val.val = 1 := by
    rw [← hv_val]; exact congrArg Subtype.val v.mul_inv
  have hinv_eq : (u⁻¹).val = (v⁻¹).val.val := calc
    (u⁻¹).val = (u⁻¹).val * 1 := (mul_one _).symm
    _ = (u⁻¹).val * (u.val * (v⁻¹).val.val) := by rw [hv_mul]
    _ = ((u⁻¹).val * u.val) * (v⁻¹).val.val := (mul_assoc _ _ _).symm
    _ = (v⁻¹).val.val := by rw [u.inv_mul, one_mul]
  rw [hinv_eq]; exact (v⁻¹).val.prop

private theorem closedSubalgebra_exists_posSqrt_and_inv_mem (A_sub : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A_sub : Set (H →L[ℂ] H))] {G : H →L[ℂ] H} (hG : G ∈ A_sub)
    (hG_sa : IsSelfAdjoint G) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ ξ : H, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ) :
    ∃ S S_inv : H →L[ℂ] H,
      S ∈ A_sub ∧ S_inv ∈ A_sub ∧ IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧
        S.IsPositive ∧ S_inv.IsPositive ∧ S.comp S = G ∧ S.comp S_inv = 1 ∧ S_inv.comp S = 1 := by
  obtain ⟨hG_pos, hG_unit⟩ := isPositive_and_isUnit_of_coercive hG_sa hc hcoer
  have hG_nonneg : 0 ≤ G := nonneg_iff_isPositive.mpr hG_pos
  let S : H →L[ℂ] H := CFC.sqrt G
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg G
  have hS_pos : S.IsPositive := nonneg_iff_isPositive.mp hS_nonneg
  have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS_nonneg
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG_nonneg
  have hS_mem : S ∈ A_sub := by
    have hS_eq : S = cfc (fun z : ℂ ↦ (Real.sqrt z.re : ℂ)) G := by
      change CFC.sqrt G = _
      rw [CFC.sqrt_eq_real_sqrt G hG_nonneg, cfcₙ_eq_cfc, cfc_real_eq_complex Real.sqrt hG_sa]
    rw [hS_eq]; exact cfc_mem (fun z : ℂ ↦ (Real.sqrt z.re : ℂ)) hG
  let uG : (H →L[ℂ] H)ˣ := hG_unit.unit
  have huG_val : uG.val = G := hG_unit.unit_spec
  have hS_right : S * (S * (uG⁻¹).val) = 1 := by rw [← mul_assoc, hS_sq, ← huG_val, uG.mul_inv]
  have hS_left : ((uG⁻¹).val * S) * S = 1 := by rw [mul_assoc, hS_sq, ← huG_val, uG.inv_mul]
  let uS : (H →L[ℂ] H)ˣ :=
    ⟨S, S * (uG⁻¹).val, hS_right, left_inv_eq_right_inv hS_left hS_right ▸ hS_left⟩
  let S_inv : H →L[ℂ] H := (uS⁻¹).val
  have hS_inv_mem : S_inv ∈ A_sub := closedSubalgebra_inv_mem A_sub uS hS_mem
  have hmul_right : S * S_inv = 1 := uS.mul_inv
  have hmul_left : S_inv * S = 1 := uS.inv_mul
  have hS_inv_sa : IsSelfAdjoint S_inv := by
    change star S_inv = S_inv
    have hstar_left : star S_inv * S = 1 := by
      have := congrArg star hmul_right; rwa [star_mul, hS_sa.star_eq, star_one] at this
    symm
    calc S_inv = (star S_inv * S) * S_inv := by rw [hstar_left, one_mul]
      _ = star S_inv * (S * S_inv) := mul_assoc _ _ _
      _ = star S_inv := by rw [hmul_right, mul_one]
  have hS_inv_pos : S_inv.IsPositive := by
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp hS_inv_sa, fun ξ ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪S_inv ξ, ξ⟫_ℂ
    have h1 : ⟪S_inv ξ, ξ⟫_ℂ = ⟪S_inv ξ, S (S_inv ξ)⟫_ℂ :=
      congrArg (⟪S_inv ξ, ·⟫_ℂ) (DFunLike.congr_fun hmul_right ξ).symm
    rw [h1, inner_re_symm]; exact hS_pos.re_inner_nonneg_left (S_inv ξ)
  exact ⟨S, S_inv, hS_mem, hS_inv_mem, hS_sa, hS_inv_sa, hS_pos, hS_inv_pos,
    hS_sq, hmul_right, hmul_left⟩

end Coercivity

end ContinuousLinearMap

namespace Metric

/-! ### Algebraic Uniform Roe $*$-Algebra and Uniform Roe $C^*$-Algebra -/

section UniformRoeAlgebra

/-- The **algebraic uniform Roe $*$-algebra** $\mathbb{C}_u[Y]$ of a pseudometric space $(Y, d)$:
the unital $*$-subalgebra of bounded operators on $\ell^2(Y, \mathbb{C})$ with finite uniform
propagation. -/
noncomputable def algebraicUniformRoeAlgebra (Y : Type u) [PseudoMetricSpace Y] :
    StarSubalgebra ℂ (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) where
  carrier := {T | T.HasFiniteUniformPropagation}
  mul_mem' ha hb := ha.mul hb
  one_mem' := ContinuousLinearMap.hasFiniteUniformPropagation_one
  add_mem' ha hb := ha.add hb
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ContinuousLinearMap.hasFiniteUniformPropagation_one.smul c
  star_mem' ha := ha.star_op

lemma algebraicUniformRoeAlgebra_def (Y : Type u) [PseudoMetricSpace Y] :
    (algebraicUniformRoeAlgebra Y :
      Set (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)) =
      {T | T.HasFiniteUniformPropagation} := rfl

@[simp, grind =]
theorem mem_algebraicUniformRoeAlgebra_iff {Y : Type u} [PseudoMetricSpace Y]
    {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2} :
    T ∈ algebraicUniformRoeAlgebra Y ↔ T.HasFiniteUniformPropagation := Iff.rfl

/-- The **uniform Roe $C^*$-subalgebra** $C^*_u(Y) \subseteq \mathcal{B}(\ell^2(Y, \mathbb{C}))$:
the operator-norm closure of `Metric.algebraicUniformRoeAlgebra Y`. -/
noncomputable def uniformRoeSubalgebra (Y : Type u) [PseudoMetricSpace Y] :
    StarSubalgebra ℂ (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  (algebraicUniformRoeAlgebra Y).topologicalClosure

lemma uniformRoeSubalgebra_def (Y : Type u) [PseudoMetricSpace Y] :
    uniformRoeSubalgebra Y = (algebraicUniformRoeAlgebra Y).topologicalClosure := rfl

@[grind =]
theorem mem_uniformRoeSubalgebra_iff {Y : Type u} [PseudoMetricSpace Y]
    {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2} :
    T ∈ uniformRoeSubalgebra Y ↔
      T ∈ closure (algebraicUniformRoeAlgebra Y :
        Set (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)) := Iff.rfl

/-- `Metric.uniformRoeSubalgebra Y` is closed in the operator-norm topology on
$\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
instance instIsClosedUniformRoeSubalgebra (Y : Type u) [PseudoMetricSpace Y] :
    IsClosed (uniformRoeSubalgebra Y :
      Set (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)) :=
  (algebraicUniformRoeAlgebra Y).isClosed_topologicalClosure

/-- Every operator in the algebraic uniform Roe $*$-algebra belongs to $C^*_u(Y)$. -/
theorem algebraicUniformRoeAlgebra_le_uniformRoeSubalgebra (Y : Type u) [PseudoMetricSpace Y] :
    algebraicUniformRoeAlgebra Y ≤ uniformRoeSubalgebra Y :=
  StarSubalgebra.le_topologicalClosure (algebraicUniformRoeAlgebra Y)

end UniformRoeAlgebra

end Metric

namespace ContinuousLinearMap

/-- Any operator of finite uniform propagation belongs to `Metric.uniformRoeSubalgebra Y`. -/
theorem HasFiniteUniformPropagation.mem_uniformRoeSubalgebra
    {Y : Type u} [PseudoMetricSpace Y] {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hT : T.HasFiniteUniformPropagation) : T ∈ Metric.uniformRoeSubalgebra Y :=
  Metric.algebraicUniformRoeAlgebra_le_uniformRoeSubalgebra Y hT

/-- Any operator with uniform propagation at most $R$ belongs to `Metric.uniformRoeSubalgebra Y`. -/
theorem HasUniformPropagationLE.mem_uniformRoeSubalgebra
    {Y : Type u} [PseudoMetricSpace Y] {R : ℝ}
    {T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hT : T.HasUniformPropagationLE R) : T ∈ Metric.uniformRoeSubalgebra Y :=
  hT.hasFiniteUniformPropagation.mem_uniformRoeSubalgebra

end ContinuousLinearMap

namespace Metric

section UniformRoeAlgebra

/-- The **uniform Roe $C^*$-algebra** $C^*_u(Y)$ of a pseudometric space $(Y, d)$, inheriting
`CStarAlgebra`, `PartialOrder`, and `StarOrderedRing` from $\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
abbrev UniformRoeAlgebra (Y : Type u) [PseudoMetricSpace Y] : Type u :=
  ↥(uniformRoeSubalgebra Y)

/-- `StarOrderedRing` instance on `Metric.UniformRoeAlgebra Y` inherited from the Loewner order on
$\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
instance instStarOrderedRingUniformRoeAlgebra (Y : Type u) [PseudoMetricSpace Y] :
    StarOrderedRing (UniformRoeAlgebra Y) :=
  (fun {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] ↦
    Subtype.starOrderedRing (𝕜 := ℂ) S) (uniformRoeSubalgebra Y)

end UniformRoeAlgebra

/-! ### Inverse, Spectral, and Positive Square-Root Closure in $C^*_u(Y)$ -/

section SpectralAndSqrtClosure

variable {Y : Type u} [PseudoMetricSpace Y]

/-- **Inverse closure (Wiener-type permanence) of $C^*_u(Y)$**: if a unit
$u \in \mathcal{B}(\ell^2(Y, \mathbb{C}))^\times$ lies in `Metric.uniformRoeSubalgebra Y`, then its
inverse $u^{-1}$ also lies in `Metric.uniformRoeSubalgebra Y`. -/
theorem inv_mem_uniformRoeSubalgebra
    (u : (lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)ˣ)
    (hu : (u : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) ∈ uniformRoeSubalgebra Y) :
    (↑(u⁻¹) : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) ∈ uniformRoeSubalgebra Y :=
  ContinuousLinearMap.closedSubalgebra_inv_mem (uniformRoeSubalgebra Y) u hu

/-- **Spectral permanence of $C^*_u(Y)$**: for every element $a \in C^*_u(Y)$, its complex spectrum
in `Metric.UniformRoeAlgebra Y` coincides with its operator spectrum in
$\mathcal{B}(\ell^2(Y, \mathbb{C}))$. -/
theorem spectrum_eq_of_mem_uniformRoeSubalgebra (a : UniformRoeAlgebra Y) :
    spectrum ℂ a = spectrum ℂ (a : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2) :=
  StarSubalgebra.spectrum_eq (uniformRoeSubalgebra Y)

/-- Closure of `Metric.uniformRoeSubalgebra Y` under the complex continuous functional calculus. -/
theorem cfc_complex_mem_uniformRoeSubalgebra
    {G : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hG : G ∈ uniformRoeSubalgebra Y) (f : ℂ → ℂ) : cfc f G ∈ uniformRoeSubalgebra Y :=
  cfc_mem f hG

/-- **Positive square-root and inverse square-root closure in $C^*_u(Y)$**: if
$G \in C^*_u(Y)$ is self-adjoint and coercive (`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ` for all `ξ`
with `c > 0`), then there exist self-adjoint positive invertible operators $S, S_{\mathrm{inv}}$ in
`Metric.uniformRoeSubalgebra Y` satisfying $S \circ S = G$, $S \circ S_{\mathrm{inv}} = 1$, and
$S_{\mathrm{inv}} \circ S = 1$. -/
theorem exists_posSqrt_and_inv_mem_uniformRoeSubalgebra
    {G : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2}
    (hG : G ∈ uniformRoeSubalgebra Y) (hG_sa : IsSelfAdjoint G) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ ξ : lp (fun _ : Y ↦ ℂ) 2, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G ξ⟫_ℂ) :
    ∃ S S_inv : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2,
      S ∈ uniformRoeSubalgebra Y ∧ S_inv ∈ uniformRoeSubalgebra Y ∧
        IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧ S.IsPositive ∧ S_inv.IsPositive ∧
        S.comp S = G ∧ S.comp S_inv = 1 ∧ S_inv.comp S = 1 :=
  ContinuousLinearMap.closedSubalgebra_exists_posSqrt_and_inv_mem
    (uniformRoeSubalgebra Y) hG hG_sa hc hcoer

end SpectralAndSqrtClosure

/-! ### Discrete Bounded Geometry -/

section BoundedGeometryDiscrete

/-- A pseudometric space $(Y, d)$ has **discrete bounded geometry** (uniform local finiteness) if
for every radius $R > 0$ there exists $N \in \mathbb{N}$ such that every closed ball
`Metric.closedBall u R` is finite and has cardinality at most $N$. -/
def HasBoundedGeometryDiscrete (Y : Type u) [PseudoMetricSpace Y] : Prop :=
  ∀ R > 0, ∃ N : ℕ, ∀ u : Y, (closedBall u R).Finite ∧ (closedBall u R).ncard ≤ N

lemma hasBoundedGeometryDiscrete_def (Y : Type u) [PseudoMetricSpace Y] :
    HasBoundedGeometryDiscrete Y =
      (∀ R > 0, ∃ N : ℕ, ∀ u : Y, (closedBall u R).Finite ∧ (closedBall u R).ncard ≤ N) := rfl

@[simp, grind =]
theorem hasBoundedGeometryDiscrete_iff (Y : Type u) [PseudoMetricSpace Y] :
    HasBoundedGeometryDiscrete Y ↔
      ∀ R > 0, ∃ N : ℕ, ∀ u : Y, (closedBall u R).Finite ∧ (closedBall u R).ncard ≤ N := Iff.rfl

/-- Equivalence of `Metric.HasBoundedGeometryDiscrete` with uniform open-ball finiteness and
cardinality bounds across all radii $R > 0$. -/
theorem hasBoundedGeometryDiscrete_iff_ball (Y : Type u) [PseudoMetricSpace Y] :
    HasBoundedGeometryDiscrete Y ↔
      ∀ R > 0, ∃ N : ℕ, ∀ u : Y, (ball u R).Finite ∧ (ball u R).ncard ≤ N := by
  refine ⟨fun hY R hR ↦ ?_, fun hY R _ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hY R hR
    exact ⟨N, fun u ↦ ⟨(hN u).1.subset ball_subset_closedBall,
      (Set.ncard_le_ncard ball_subset_closedBall (hN u).1).trans (hN u).2⟩⟩
  · obtain ⟨N, hN⟩ := hY (R + 1) (by linarith)
    refine ⟨N, fun u ↦ ?_⟩
    have hsub : closedBall u R ⊆ ball u (R + 1) := closedBall_subset_ball (by linarith)
    exact ⟨(hN u).1.subset hsub, (Set.ncard_le_ncard hsub (hN u).1).trans (hN u).2⟩

/-- Under `Metric.HasBoundedGeometryDiscrete Y`, for every real threshold $R \in \mathbb{R}$
(including $R \le 0$) there exists $N \in \mathbb{N}$ uniformly bounding the cardinality of all
row slices $\{v \mid d(u, v) \le R\}$ and column slices $\{u \mid d(u, v) \le R\}$. -/
theorem HasBoundedGeometryDiscrete.exists_slice_bound {Y : Type u} [PseudoMetricSpace Y]
    (hY : HasBoundedGeometryDiscrete Y) (R : ℝ) :
    ∃ N : ℕ,
      (∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N) ∧
      (∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N) := by
  obtain ⟨N, hN⟩ := hY (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  have hrow : ∀ u : Y, {v : Y | dist u v ≤ R} ⊆ closedBall u (max R 1) := fun u v hv ↦ by
    rw [mem_closedBall, dist_comm]; exact hv.trans (le_max_left R 1)
  have hcol : ∀ v : Y, {u : Y | dist u v ≤ R} ⊆ closedBall v (max R 1) := fun _ _ hu ↦
    hu.trans (le_max_left R 1)
  exact ⟨N,
    fun u ↦ ⟨(hN u).1.subset (hrow u), (Set.ncard_le_ncard (hrow u) (hN u).1).trans (hN u).2⟩,
    fun v ↦ ⟨(hN v).1.subset (hcol v), (Set.ncard_le_ncard (hcol v) (hN v).1).trans (hN v).2⟩⟩

/-- Every finite pseudometric space has discrete bounded geometry. -/
theorem hasBoundedGeometryDiscrete_of_finite (Y : Type u) [PseudoMetricSpace Y] [Finite Y] :
    HasBoundedGeometryDiscrete Y := fun _ _ ↦
  ⟨(Set.univ : Set Y).ncard, fun _ ↦
    ⟨Set.toFinite _, Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)⟩⟩

/-- The integer lattice $\mathbb{Z}$ has discrete bounded geometry. -/
theorem hasBoundedGeometryDiscrete_int : HasBoundedGeometryDiscrete ℤ := by
  intro R _
  let m : ℤ := ⌊R⌋₊
  refine ⟨2 * ⌊R⌋₊ + 1, fun u ↦ ?_⟩
  let I : Finset ℤ := Finset.Icc (u - m) (u + m)
  have hsub : closedBall u R ⊆ (I : Set ℤ) := fun v hv ↦ by
    rw [mem_closedBall, Int.dist_eq] at hv
    obtain ⟨h1, h2⟩ := abs_le.mp hv
    have hlt1 : -((⌊R⌋₊ : ℝ) + 1) < ((v - u : ℤ) : ℝ) := by
      have : -R ≤ ((v - u : ℤ) : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one R]
    have hlt2 : ((v - u : ℤ) : ℝ) < (⌊R⌋₊ : ℝ) + 1 := by
      have : ((v - u : ℤ) : ℝ) ≤ R := by exact_mod_cast h2
      linarith [Nat.lt_floor_add_one R]
    have hv1 : -((m : ℤ) + 1) < v - u := by exact_mod_cast hlt1
    have hv2 : v - u < m + 1 := by exact_mod_cast hlt2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  refine ⟨I.finite_toSet.subset hsub, ?_⟩
  calc (closedBall u R).ncard ≤ (I : Set ℤ).ncard := Set.ncard_le_ncard hsub I.finite_toSet
    _ = I.card := Set.ncard_coe_finset I
    _ ≤ 2 * ⌊R⌋₊ + 1 := by rw [Int.card_Icc]; omega

/-- The Euclidean line $\mathbb{R}$ does not have discrete bounded geometry. -/
theorem not_hasBoundedGeometryDiscrete_real : ¬ HasBoundedGeometryDiscrete ℝ := by
  intro hR
  obtain ⟨_, hN⟩ := hR 1 zero_lt_one
  have hfin := (hN 0).1
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hfin
  exact Set.Icc_infinite (by norm_num) hfin

end BoundedGeometryDiscrete

end Metric

namespace ContinuousLinearMap

/-! ### Schur-Test Bounded Kernel Operators of Controlled Propagation -/

section SchurKernel

variable {Y : Type u} [PseudoMetricSpace Y]

private lemma schur_row_sq_le {K : Y → Y → ℂ} {R M : ℝ} {N : ℕ} (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
    (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
    (f : lp (fun _ : Y ↦ ℂ) 2) (u : Y) :
    ‖∑ v ∈ (hrow u).1.toFinset, K u v * f v‖ ^ 2 ≤
      (N : ℝ) * M ^ 2 * ∑ v ∈ (hrow u).1.toFinset, ‖f v‖ ^ 2 := by
  let Fu : Finset Y := (hrow u).1.toFinset
  have hcard : (Fu.card : ℝ) ≤ N := by
    exact_mod_cast (Set.ncard_eq_toFinset_card _ (hrow u).1 ▸ (hrow u).2 : Fu.card ≤ N)
  have hnorm_sum : ‖∑ v ∈ Fu, K u v * f v‖ ≤ M * ∑ v ∈ Fu, ‖f v‖ := calc
    ‖∑ v ∈ Fu, K u v * f v‖ ≤ ∑ v ∈ Fu, ‖K u v * f v‖ := norm_sum_le Fu _
    _ = ∑ v ∈ Fu, ‖K u v‖ * ‖f v‖ := by simp_rw [norm_mul]
    _ ≤ ∑ v ∈ Fu, M * ‖f v‖ := by gcongr with v _; exact hbound u v
    _ = M * ∑ v ∈ Fu, ‖f v‖ := (Finset.mul_sum Fu _ M).symm
  have hcs : (∑ v ∈ Fu, ‖f v‖) ^ 2 ≤ (Fu.card : ℝ) * ∑ v ∈ Fu, ‖f v‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Fu (fun _ : Y ↦ (1 : ℝ)) (fun v : Y ↦ ‖f v‖)
  calc ‖∑ v ∈ Fu, K u v * f v‖ ^ 2 ≤ (M * ∑ v ∈ Fu, ‖f v‖) ^ 2 := by gcongr
    _ = M ^ 2 * (∑ v ∈ Fu, ‖f v‖) ^ 2 := mul_pow _ _ 2
    _ ≤ M ^ 2 * ((Fu.card : ℝ) * ∑ v ∈ Fu, ‖f v‖ ^ 2) := by gcongr
    _ ≤ M ^ 2 * ((N : ℝ) * ∑ v ∈ Fu, ‖f v‖ ^ 2) := by gcongr
    _ = (N : ℝ) * M ^ 2 * ∑ v ∈ Fu, ‖f v‖ ^ 2 := by ring

private lemma schur_finset_sum_sq_le {K : Y → Y → ℂ} {R M : ℝ} {N : ℕ}
    (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
    (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
    (hcol : ∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N)
    (f : lp (fun _ : Y ↦ ℂ) 2) (s : Finset Y) :
    ∑ u ∈ s, ‖∑ v ∈ (hrow u).1.toFinset, K u v * f v‖ ^ 2 ≤ ((N : ℝ) * M * ‖f‖) ^ 2 := by
  classical
  let F : Y → Finset Y := fun u ↦ (hrow u).1.toFinset
  let C : Y → Finset Y := fun v ↦ (hcol v).1.toFinset
  let W : Finset Y := s.biUnion F
  have hcol_card : ∀ v : Y, ((C v).card : ℝ) ≤ N := fun v ↦ by
    exact_mod_cast (Set.ncard_eq_toFinset_card _ (hcol v).1 ▸ (hcol v).2 : (C v).card ≤ N)
  have hswap : ∑ u ∈ s, ∑ v ∈ F u, ‖f v‖ ^ 2 ≤ (N : ℝ) * ∑ v ∈ W, ‖f v‖ ^ 2 := by
    have hrewrite : ∀ u ∈ s,
        ∑ v ∈ F u, ‖f v‖ ^ 2 = ∑ v ∈ W, (if v ∈ F u then ‖f v‖ ^ 2 else 0) := fun u hu ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp only [Finset.mem_filter, W, Finset.mem_biUnion]
      exact ⟨fun hv ↦ ⟨⟨u, hu, hv⟩, hv⟩, fun hv ↦ hv.2⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    calc ∑ v ∈ W, ∑ u ∈ s, (if v ∈ F u then ‖f v‖ ^ 2 else 0)
        = ∑ v ∈ W, ((s.filter fun u ↦ v ∈ F u).card : ℝ) * ‖f v‖ ^ 2 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, (N : ℝ) * ‖f v‖ ^ 2 := by
            refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hsub : (s.filter fun u ↦ v ∈ F u).card ≤ (C v).card :=
              Finset.card_le_card fun u hu ↦ by
                simp only [Finset.mem_filter, F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
                simp only [C, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hu.2
            exact (Nat.cast_le.mpr hsub).trans (hcol_card v)
      _ = (N : ℝ) * ∑ v ∈ W, ‖f v‖ ^ 2 := (Finset.mul_sum W _ (N : ℝ)).symm
  have hW_le : ∑ v ∈ W, ‖f v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.sum_rpow_le_norm_rpow hp f W
  have hNM : 0 ≤ (N : ℝ) * M ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg M)
  calc ∑ u ∈ s, ‖∑ v ∈ F u, K u v * f v‖ ^ 2
      ≤ ∑ u ∈ s, (N : ℝ) * M ^ 2 * ∑ v ∈ F u, ‖f v‖ ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ schur_row_sq_le hbound hrow f u
    _ = (N : ℝ) * M ^ 2 * ∑ u ∈ s, ∑ v ∈ F u, ‖f v‖ ^ 2 := (Finset.mul_sum s _ _).symm
    _ ≤ (N : ℝ) * M ^ 2 * ((N : ℝ) * ∑ v ∈ W, ‖f v‖ ^ 2) := mul_le_mul_of_nonneg_left hswap hNM
    _ ≤ (N : ℝ) * M ^ 2 * ((N : ℝ) * ‖f‖ ^ 2) := by gcongr
    _ = ((N : ℝ) * M * ‖f‖) ^ 2 := by ring

/-- **Schur-test bounded kernel operator** $T_K \in \mathcal{B}(\ell^2(Y, \mathbb{C}))$ associated
to a kernel $K : Y \to Y \to \mathbb{C}$ truncated to $\{ (u, v) \mid d(u, v) \le R \}$ with
uniform entrywise bound $\|K(u, v)\| \le M$ ($0 \le M$) and uniform row and column $R$-slice
cardinality bounds $\le N$. -/
noncomputable def ofBoundedPropKernel (K : Y → Y → ℂ) {R M : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
    (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
    (hcol : ∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N) :
    lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun u ↦ ∑ v ∈ (hrow u).1.toFinset, K u v * f v,
        (memℓp_gen_iff (by norm_num)).mpr <| by
          have hsum : Summable (fun u : Y ↦ ‖∑ v ∈ (hrow u).1.toFinset, K u v * f v‖ ^ 2) :=
            summable_of_sum_le (fun _ ↦ sq_nonneg _) (schur_finset_sum_sq_le hbound hrow hcol f)
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hsum⟩
      map_add' := fun f g ↦ by
        ext u; simp only [lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext u
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    ((N : ℝ) * M)
    fun f ↦ by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      have hC : 0 ≤ (N : ℝ) * M * ‖f‖ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hM) (norm_nonneg f)
      refine lp.norm_le_of_forall_sum_le hp hC fun s ↦ ?_
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using schur_finset_sum_sq_le hbound hrow hcol f s

section KernelProperties

variable (K : Y → Y → ℂ) {R M : ℝ} {N : ℕ} (hM : 0 ≤ M)
  (hbound : ∀ u v : Y, ‖K u v‖ ≤ M)
  (hrow : ∀ u : Y, {v : Y | dist u v ≤ R}.Finite ∧ {v : Y | dist u v ≤ R}.ncard ≤ N)
  (hcol : ∀ v : Y, {u : Y | dist u v ≤ R}.Finite ∧ {u : Y | dist u v ≤ R}.ncard ≤ N)

@[simp, grind =]
theorem ofBoundedPropKernel_apply (f : lp (fun _ : Y ↦ ℂ) 2) (u : Y) :
    ofBoundedPropKernel K hM hbound hrow hcol f u =
      ∑ v ∈ (hrow u).1.toFinset, K u v * f v := rfl

/-- Evaluation of `ContinuousLinearMap.ofBoundedPropKernel` as an unconditional series over `Y`. -/
theorem ofBoundedPropKernel_apply_tsum (hsupp : ∀ u v : Y, R < dist u v → K u v = 0)
    (f : lp (fun _ : Y ↦ ℂ) 2) (u : Y) :
    ofBoundedPropKernel K hM hbound hrow hcol f u = ∑' v : Y, K u v * f v := by
  rw [ofBoundedPropKernel_apply, tsum_eq_sum]; intro v hv
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hv; rw [hsupp u v hv, zero_mul]

/-- Matrix entries of `ContinuousLinearMap.ofBoundedPropKernel` on `PaperLib.ell2Basis Y` recover
the kernel $K$: $\langle \delta_u, T_K \delta_v \rangle_{\mathbb{C}} = K(u, v)$. -/
@[grind =]
theorem inner_ell2Basis_ofBoundedPropKernel (hsupp : ∀ u v : Y, R < dist u v → K u v = 0)
    (u v : Y) :
    ⟪ell2Basis Y u,
      ofBoundedPropKernel K hM hbound hrow hcol (ell2Basis Y v)⟫_ℂ = K u v := by
  rw [inner_ell2Basis_left, ofBoundedPropKernel_apply]
  by_cases hv : v ∈ (hrow u).1.toFinset
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv; rw [ell2Basis_apply_of_ne hwv, mul_zero]
    · intro hnot; exact (hnot hv).elim
  · rw [Finset.sum_eq_zero]
    · symm; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hv; exact hsupp u v hv
    · intro w hw; rw [ell2Basis_apply_of_ne (fun h : w = v ↦ hv (h ▸ hw)), mul_zero]

/-- **Schur operator-norm bound**: $\|T_K\| \le N M$. -/
theorem norm_ofBoundedPropKernel_le :
    ‖ofBoundedPropKernel K hM hbound hrow hcol‖ ≤ (N : ℝ) * M :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Nat.cast_nonneg N) hM) _

/-- `ContinuousLinearMap.ofBoundedPropKernel` has uniform propagation at most $R$. -/
theorem hasUniformPropagationLE_ofBoundedPropKernel (hR : 0 ≤ R)
    (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    HasUniformPropagationLE R (ofBoundedPropKernel K hM hbound hrow hcol) :=
  ⟨hR, fun u v huv ↦ by
    rw [inner_ell2Basis_ofBoundedPropKernel K hM hbound hrow hcol hsupp]
    exact hsupp u v huv⟩

/-- `ContinuousLinearMap.ofBoundedPropKernel` belongs to `Metric.algebraicUniformRoeAlgebra Y`. -/
theorem ofBoundedPropKernel_mem_algebraicUniformRoeAlgebra (hR : 0 ≤ R)
    (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    ofBoundedPropKernel K hM hbound hrow hcol ∈ Metric.algebraicUniformRoeAlgebra Y :=
  ⟨R, hasUniformPropagationLE_ofBoundedPropKernel K hM hbound hrow hcol hR hsupp⟩

/-- `ContinuousLinearMap.ofBoundedPropKernel` belongs to `Metric.uniformRoeSubalgebra Y`. -/
theorem ofBoundedPropKernel_mem_uniformRoeSubalgebra (hR : 0 ≤ R)
    (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    ofBoundedPropKernel K hM hbound hrow hcol ∈ Metric.uniformRoeSubalgebra Y :=
  (hasUniformPropagationLE_ofBoundedPropKernel K hM hbound hrow hcol hR hsupp
    ).mem_uniformRoeSubalgebra

/-- **Adjoint formula for Schur kernel operators**: $(T_K)^* = T_{K^*}$, where
$K^*(u, v) = \overline{K(v, u)}$. -/
theorem star_ofBoundedPropKernel (hsupp : ∀ u v : Y, R < dist u v → K u v = 0) :
    star (ofBoundedPropKernel K hM hbound hrow hcol) =
      ofBoundedPropKernel (fun u v ↦ star (K v u)) hM
        (fun u v ↦ by simpa using hbound v u) hrow hcol := by
  refine ext_ell2Basis fun u v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ell2Basis_ofBoundedPropKernel K hM hbound hrow hcol hsupp,
    inner_ell2Basis_ofBoundedPropKernel (fun u v ↦ star (K v u)) hM
      (fun u v ↦ by simpa using hbound v u) hrow hcol
      (fun u v huv ↦ by rw [hsupp v u (by rwa [dist_comm]), star_zero])]
  rfl

end KernelProperties

/-- On a pseudometric space with `Metric.HasBoundedGeometryDiscrete Y`, every uniformly bounded
kernel $K : Y \to Y \to \mathbb{C}$ supported within distance $R \ge 0$ defines a bounded operator
in `Metric.algebraicUniformRoeAlgebra Y` (and hence in `Metric.uniformRoeSubalgebra Y`). -/
theorem exists_ofBoundedPropKernel_of_hasBoundedGeometryDiscrete
    (hY : Metric.HasBoundedGeometryDiscrete Y) (K : Y → Y → ℂ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hsupp : ∀ u v : Y, R < dist u v → K u v = 0)
    (hbound : ∀ u v : Y, ‖K u v‖ ≤ M) :
    ∃ T : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2,
      T ∈ Metric.algebraicUniformRoeAlgebra Y ∧ T ∈ Metric.uniformRoeSubalgebra Y ∧
        HasUniformPropagationLE R T ∧
        (∀ u v : Y, ⟪ell2Basis Y u, T (ell2Basis Y v)⟫_ℂ = K u v) := by
  obtain ⟨N, hrow, hcol⟩ := hY.exists_slice_bound R
  exact ⟨ofBoundedPropKernel K hM hbound hrow hcol,
    ofBoundedPropKernel_mem_algebraicUniformRoeAlgebra K hM hbound hrow hcol hR hsupp,
    ofBoundedPropKernel_mem_uniformRoeSubalgebra K hM hbound hrow hcol hR hsupp,
    hasUniformPropagationLE_ofBoundedPropKernel K hM hbound hrow hcol hR hsupp,
    inner_ell2Basis_ofBoundedPropKernel K hM hbound hrow hcol hsupp⟩

end SchurKernel

end ContinuousLinearMap

namespace Metric

/-! ### Off-Diagonal Decay Obstruction and Concrete Witnesses on $\mathbb{Z}$ -/

section Witnesses

/-- **Quantitative off-diagonal obstruction for $C^*_u(Y)$**: if there exists $c > 0$ such that for
every $R \ge 0$ one can find $u, v \in Y$ with $R < d(u, v)$ and
$c \le \|\langle \delta_u, A \delta_v \rangle_{\mathbb{C}}\|$, then
$A \notin \mathrm{uniformRoeSubalgebra}\,Y$. -/
theorem not_mem_uniformRoeSubalgebra_of_forall_exists_gt_dist {Y : Type u} [PseudoMetricSpace Y]
    {A : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2} {c : ℝ} (hc : 0 < c)
    (hfar : ∀ R ≥ 0, ∃ u v : Y, R < dist u v ∧ c ≤ ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖) :
    A ∉ uniformRoeSubalgebra Y := by
  intro hA
  rw [mem_uniformRoeSubalgebra_iff, Metric.mem_closure_iff] at hA
  obtain ⟨T, ⟨R, hR⟩, hdist⟩ := hA (c / 2) (half_pos hc)
  rw [dist_eq_norm] at hdist
  obtain ⟨u, v, huv, hc_le⟩ := hfar R hR.nonneg
  have hle : c ≤ ‖A - T‖ := calc
    c ≤ ‖⟪ell2Basis Y u, A (ell2Basis Y v)⟫_ℂ‖ := hc_le
    _ = ‖⟪ell2Basis Y u, (A - T) (ell2Basis Y v)⟫_ℂ‖ := by
          rw [sub_apply, inner_sub_right, hR.inner_eq_zero huv, sub_zero]
    _ ≤ ‖A - T‖ := ContinuousLinearMap.norm_inner_ell2Basis_le (A - T) u v
  linarith

/-- Unitary bilateral shift $S$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ given by
$(S f)(k) = f(k - 1)$. -/
noncomputable def intShift : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpPermCLM (Equiv.subRight (1 : ℤ))

@[simp, grind =]
theorem intShift_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) : intShift f k = f (k - 1) := rfl

@[simp, grind =]
theorem intShift_ell2Basis (k : ℤ) : intShift (ell2Basis ℤ k) = ell2Basis ℤ (k + 1) := by
  ext m; rw [intShift_apply]
  by_cases hm : m = k + 1
  · subst hm; simp
  · rw [ell2Basis_apply_of_ne (by omega : m - 1 ≠ k), ell2Basis_apply_of_ne hm]

/-- `Metric.intShift` has uniform propagation at most $1$ on $\mathbb{Z}$. -/
theorem hasUniformPropagationLE_one_intShift : intShift.HasUniformPropagationLE (1 : ℝ) := by
  refine ⟨zero_le_one, fun u v huv ↦ ?_⟩
  rw [intShift_ell2Basis, inner_ell2Basis_left]
  refine ell2Basis_apply_of_ne fun h ↦ ?_
  subst h; rw [Int.dist_eq] at huv; push_cast at huv; norm_num at huv

/-- Sharpness of the propagation bound on `Metric.intShift`: `intShift` does not have uniform
propagation at most $0$. -/
theorem not_hasUniformPropagationLE_zero_intShift :
    ¬ intShift.HasUniformPropagationLE (0 : ℝ) := fun h0 ↦ by
  have h := h0.inner_eq_zero (u := 1) (v := 0) (by rw [Int.dist_eq]; norm_num)
  rw [intShift_ell2Basis, zero_add, inner_ell2Basis_left, ell2Basis_apply_self] at h
  exact one_ne_zero h

/-- `Metric.intShift` belongs to the algebraic uniform Roe $*$-algebra
$\mathbb{C}_u[\mathbb{Z}]$. -/
theorem intShift_mem_algebraicUniformRoeAlgebra : intShift ∈ algebraicUniformRoeAlgebra ℤ :=
  ⟨1, hasUniformPropagationLE_one_intShift⟩

/-- Positive membership witness on $\mathbb{Z}$:
`Metric.intShift ∈ Metric.uniformRoeSubalgebra ℤ`. -/
theorem intShift_mem_uniformRoeSubalgebra : intShift ∈ uniformRoeSubalgebra ℤ :=
  hasUniformPropagationLE_one_intShift.mem_uniformRoeSubalgebra

/-- Unitary coordinate reflection $J$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ given by
$(J f)(k) = f(-k)$. -/
noncomputable def intReflect : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpPermCLM (Equiv.neg ℤ)

@[simp, grind =]
theorem intReflect_apply (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) : intReflect f k = f (-k) := rfl

@[simp, grind =]
theorem intReflect_ell2Basis (k : ℤ) : intReflect (ell2Basis ℤ k) = ell2Basis ℤ (-k) := by
  ext m; rw [intReflect_apply]
  by_cases hm : m = -k
  · subst hm; simp
  · rw [ell2Basis_apply_of_ne (by omega : -m ≠ k), ell2Basis_apply_of_ne hm]

/-- Separation witness on $\mathbb{Z}$: the coordinate reflection `Metric.intReflect` does not
belong to `Metric.uniformRoeSubalgebra ℤ` (not even in the operator-norm closure
$C^*_u(\mathbb{Z})$). -/
theorem intReflect_not_mem_uniformRoeSubalgebra : intReflect ∉ uniformRoeSubalgebra ℤ := by
  refine not_mem_uniformRoeSubalgebra_of_forall_exists_gt_dist zero_lt_one fun R _ ↦ ?_
  let k : ℤ := (⌊R⌋₊ : ℤ) + 1
  refine ⟨-k, k, ?_, ?_⟩
  · rw [Int.dist_eq, Int.cast_neg, show -(k : ℝ) - (k : ℝ) = -(2 * (k : ℝ)) by ring, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    have hk : (k : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by push_cast [k]; rfl
    linarith [Nat.lt_floor_add_one R]
  · rw [intReflect_ell2Basis, inner_ell2Basis_left, ell2Basis_apply_self, norm_one]

/-- Consequently, `Metric.intReflect` does not have finite uniform propagation and lies outside
`Metric.algebraicUniformRoeAlgebra ℤ`. -/
theorem intReflect_not_mem_algebraicUniformRoeAlgebra :
    intReflect ∉ algebraicUniformRoeAlgebra ℤ := fun h ↦
  intReflect_not_mem_uniformRoeSubalgebra (algebraicUniformRoeAlgebra_le_uniformRoeSubalgebra ℤ h)

/-- Concrete non-diagonal coercive self-adjoint operator $G = 3 \cdot 1 + S + S^*$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$ in $\mathbb{C}_u[\mathbb{Z}] \subseteq C^*_u(\mathbb{Z})$. -/
noncomputable def intCoerciveLaplacian : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (3 : ℂ) • 1 + intShift + star intShift

private lemma opNorm_intShift_le_one : ‖intShift‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  exact le_of_eq (congrArg (· ^ (1 / (2 : ENNReal).toReal))
    ((Equiv.subRight (1 : ℤ)).tsum_eq fun k ↦ ‖f k‖ ^ (2 : ENNReal).toReal))

/-- Non-vacuity witness on $\mathbb{Z}$: `Metric.intCoerciveLaplacian` lies in
`Metric.uniformRoeSubalgebra ℤ`, is self-adjoint and non-diagonal
($\langle \delta_1, G \delta_0 \rangle_{\mathbb{C}} = 1$), satisfies
`1 * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, intCoerciveLaplacian ξ⟫_ℂ` for all `ξ`, and admits self-adjoint
positive square root and inverse square root inside `Metric.uniformRoeSubalgebra ℤ`. -/
theorem exists_posSqrt_intCoerciveLaplacian :
    intCoerciveLaplacian ∈ uniformRoeSubalgebra ℤ ∧
      IsSelfAdjoint intCoerciveLaplacian ∧
      ⟪ell2Basis ℤ 1, intCoerciveLaplacian (ell2Basis ℤ 0)⟫_ℂ = 1 ∧
      (∀ ξ : lp (fun _ : ℤ ↦ ℂ) 2, 1 * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, intCoerciveLaplacian ξ⟫_ℂ) ∧
      ∃ S S_inv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
        S ∈ uniformRoeSubalgebra ℤ ∧ S_inv ∈ uniformRoeSubalgebra ℤ ∧
          IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧ S.IsPositive ∧ S_inv.IsPositive ∧
          S.comp S = intCoerciveLaplacian ∧ S.comp S_inv = 1 ∧ S_inv.comp S = 1 := by
  let threeId : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := (3 : ℂ) • 1
  have hdef : intCoerciveLaplacian = threeId + intShift + star intShift := rfl
  have hmem : intCoerciveLaplacian ∈ uniformRoeSubalgebra ℤ :=
    (uniformRoeSubalgebra ℤ).add_mem
      ((uniformRoeSubalgebra ℤ).add_mem
        ((uniformRoeSubalgebra ℤ).smul_mem (uniformRoeSubalgebra ℤ).one_mem (3 : ℂ))
        intShift_mem_uniformRoeSubalgebra)
      ((uniformRoeSubalgebra ℤ).star_mem' intShift_mem_uniformRoeSubalgebra)
  have hsa : IsSelfAdjoint intCoerciveLaplacian := by
    change star (threeId + intShift + star intShift) = threeId + intShift + star intShift
    simp [threeId, star_add, add_assoc, add_comm intShift (star intShift)]
  have hoff : ⟪ell2Basis ℤ 1, intCoerciveLaplacian (ell2Basis ℤ 0)⟫_ℂ = 1 := by
    rw [hdef, add_apply, add_apply, inner_add_right, inner_add_right]
    have h0 : ⟪ell2Basis ℤ 1, threeId (ell2Basis ℤ 0)⟫_ℂ = 0 := by simp [threeId]
    have h1 : ⟪ell2Basis ℤ 1, intShift (ell2Basis ℤ 0)⟫_ℂ = 1 := by simp
    have h2 : ⟪ell2Basis ℤ 1, (star intShift) (ell2Basis ℤ 0)⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        intShift_ell2Basis, ← inner_conj_symm,
        inner_ell2Basis_of_ne (by decide : (1 : ℤ) + 1 ≠ 0), map_zero]
    rw [h0, h1, h2]; ring
  have hcoer : ∀ ξ : lp (fun _ : ℤ ↦ ℂ) 2,
      1 * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, intCoerciveLaplacian ξ⟫_ℂ := fun ξ ↦ by
    have hnorm (A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (hA : ‖A‖ ≤ 1) :
        -(‖ξ‖ ^ 2) ≤ RCLike.re ⟪ξ, A ξ⟫_ℂ := by
      have hb : ‖⟪ξ, A ξ⟫_ℂ‖ ≤ ‖ξ‖ ^ 2 := calc
        ‖⟪ξ, A ξ⟫_ℂ‖ ≤ ‖ξ‖ * (‖A‖ * ‖ξ‖) :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact A.le_opNorm ξ)
        _ ≤ ‖ξ‖ * (1 * ‖ξ‖) := by gcongr
        _ = ‖ξ‖ ^ 2 := by ring
      exact (neg_le_neg hb).trans (abs_le.mp (RCLike.abs_re_le_norm _)).1
    have hre1 := hnorm intShift opNorm_intShift_le_one
    have hre2 := hnorm (star intShift) (by simpa using opNorm_intShift_le_one)
    have h3 : RCLike.re ⟪ξ, threeId ξ⟫_ℂ = 3 * ‖ξ‖ ^ 2 := by
      have hc : (3 : ℂ) = RCLike.ofReal (3 : ℝ) := by norm_num
      simp only [threeId, smul_apply, one_apply_eq_self, inner_smul_right, hc,
        RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    rw [hdef, add_apply, add_apply, inner_add_right, inner_add_right, map_add, map_add, h3]
    linarith
  exact ⟨hmem, hsa, hoff, hcoer,
    exists_posSqrt_and_inv_mem_uniformRoeSubalgebra hmem hsa zero_lt_one hcoer⟩

end Witnesses

end Metric
