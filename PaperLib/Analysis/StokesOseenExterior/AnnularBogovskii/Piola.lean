/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Piola Pushforward on Zero-Trace Sobolev Spaces

This module constructs two reusable first-order Sobolev operators on open subsets of
$\mathbb{R}^3 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$:

1. **Bounded smooth-coefficient multiplication on $W^{1, p}_0(V)$** (`contDiffOnSMulW1p0`):
   Given $a \in C^\infty(V)$ with $|a| \le M$ and $\|Da\| \le M$ on $V$, pointwise multiplication
   $u \mapsto a u$ defines a continuous linear operator on $W^{1, p}_0(V)$ with weak gradient
   $a \nabla u + u \nabla a$, without requiring smoothness or boundedness of $a$ outside $V$.
2. **Weak Piola pushforward on $W^{1, q}_0$ vector fields** (`piolaPushforward`):
   Given mutually inverse $C^\infty$ diffeomorphisms $\Phi : V \to U$ and $\Psi : U \to V$ between
   open subsets of $\mathbb{R}^3$ with positive Jacobian $\det D\Phi > 0$ on $V$ and controlled
   derivatives and Piola matrix
   $M_{ij}(y) = (\det D\Phi(y)) \, (D\Psi(\Phi(y)) e_j)_i$, the contravariant Piola transform
   $(\mathcal{P} u)_i(y) = \sum_{j=0}^2 M_{ij}(y) \, u_j(\Phi(y))$ maps $(W^{1, q}_0(U))^3$
   continuously into $(W^{1, q}_0(V))^3$, intertwines the weak divergence via
   $\mathrm{div}(\mathcal{P} u)(y) = (\det D\Phi(y)) \, (\mathrm{div}\,u)(\Phi(y))$ almost
   everywhere on $V$ by distributional change of variables, and satisfies explicit $L^q(V)$ value
   and gradient norm bounds.

## Main declarations

* `AnnularBogovskii.contDiffOnSMulW1p0`: continuous linear multiplication operator on
  $W^{1, p}_0(V)$ by a function smooth on $V$ with bounded value and derivative on $V$.
* `AnnularBogovskii.value_contDiffOnSMulW1p0_ae`, `AnnularBogovskii.gradient_contDiffOnSMulW1p0_ae`:
  almost-everywhere value and Leibniz weak-gradient formulas for `contDiffOnSMulW1p0`.
* `AnnularBogovskii.norm_value_contDiffOnSMulW1p0_le`,
  `AnnularBogovskii.norm_gradient_contDiffOnSMulW1p0_le`: $L^p(V)$ value and gradient bounds for
  `contDiffOnSMulW1p0`.
* `AnnularBogovskii.piolaMatrix`: the Piola transformation matrix
  $M_{ij}(y) = (\det D\Phi(y)) \, (D\Psi(\Phi(y)) e_j)_i$.
* `AnnularBogovskii.piolaPushforward`: bundled continuous linear Piola transform
  $(W^{1, q}_0(U))^3 \toL[\mathbb{R}] (W^{1, q}_0(V))^3$.
* `AnnularBogovskii.piolaPushforward_div_ae`: almost-everywhere weak divergence intertwining
  identity for `piolaPushforward`.
* `AnnularBogovskii.piolaPushforward_grad_eLpNorm_le`: explicit $L^q(V)$ gradient norm bound for
  `piolaPushforward`.
* `AnnularBogovskii.piolaPushforward_value_norm_le`: explicit $L^q(V)$ component value norm bound
  for `piolaPushforward`.

## Source correspondence

* Reusable Sobolev Piola transform infrastructure for annular and curvilinear Bogovskii operators.
-/

public section

noncomputable section

namespace AnnularBogovskii

open Filter TauCeti _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Smooth-on-domain multiplication on $W^{1, p}_0(V)$ -/

section ContDiffOnSMul

variable {V : Opens (EuclideanSpace ℝ (Fin 3))} {p : ENNReal} [Fact (1 ≤ p)]

private lemma norm_gradient_le_of_fderiv {a : E3 → ℝ} {y : E3} {B : ℝ} (h : ‖fderiv ℝ a y‖ ≤ B) :
    ‖_root_.gradient a y‖ ≤ B := by
  simpa only [gradient, LinearIsometryEquiv.norm_map] using h

private lemma memLp_contDiffOn_smul_value {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V) {M : ℝ}
    (hM : 0 ≤ M) (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M) (u : W1p volume V p) :
    MemLp (fun y ↦ a y * W1p.value u y) p (volume.restrict V) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M)
    ((ha.continuousOn.aestronglyMeasurable V.isOpen.measurableSet).mul
      (Lp.aestronglyMeasurable (W1p.value u))) ?_
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (haM y hy) (abs_nonneg _)

private lemma memLp_contDiffOn_smul_gradient {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V) {M : ℝ}
    (hM : 0 ≤ M) (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M) (u : W1p volume V p) :
    MemLp (fun y ↦ a y • W1p.gradient u y + W1p.value u y • _root_.gradient a y)
      p (volume.restrict V) := by
  have hg_meas : AEStronglyMeasurable (_root_.gradient a) (volume.restrict (V : Set E3)) :=
    ((InnerProductSpace.toDual ℝ E3).symm.continuous.measurable.comp
      (measurable_fderiv ℝ a)).aestronglyMeasurable
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M)
      ((ha.continuousOn.aestronglyMeasurable V.isOpen.measurableSet).smul
        (Lp.aestronglyMeasurable (W1p.gradient u))) ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (haM y hy) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul hg_meas) ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_gradient_le_of_fderiv (hdaM y hy)) (abs_nonneg _)

private def contDiffOnSMulW1p (a : E3 → ℝ) (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M) (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M)
    (u : W1p volume V p) : W1p volume V p :=
  W1p.mk ((memLp_contDiffOn_smul_value ha hM haM u).toLp _)
    ((memLp_contDiffOn_smul_gradient ha hM haM hdaM u).toLp _)
    (by
      have hv := (memLp_contDiffOn_smul_value (p := p) ha hM haM u).coeFn_toLp
      have hg := (memLp_contDiffOn_smul_gradient (p := p) ha hM haM hdaM u).coeFn_toLp
      refine (((W1p.hasWeakFDerivOn u).contDiffOn_smul_gradient ha).congr_ae ?_).congr_ae_deriv
        (hg.mono fun y hy ↦ by simp only [hy])
      filter_upwards [hv] with y hy
      simpa only [smul_eq_mul] using hy.symm)

private lemma value_contDiffOnSMulW1p_ae {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V) {M : ℝ}
    (hM : 0 ≤ M) (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M) (u : W1p volume V p) :
    ∀ᵐ y ∂volume.restrict V,
      W1p.value (contDiffOnSMulW1p a ha hM haM hdaM u) y = a y * W1p.value u y := by
  rw [contDiffOnSMulW1p, W1p.value_mk]; exact MemLp.coeFn_toLp _

private lemma gradient_contDiffOnSMulW1p_ae {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V) {M : ℝ}
    (hM : 0 ≤ M) (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M) (u : W1p volume V p) :
    ∀ᵐ y ∂volume.restrict V,
      W1p.gradient (contDiffOnSMulW1p a ha hM haM hdaM u) y =
        a y • W1p.gradient u y + W1p.value u y • _root_.gradient a y := by
  rw [contDiffOnSMulW1p, W1p.gradient_mk]; exact MemLp.coeFn_toLp _

private lemma norm_value_contDiffOnSMulW1p_le_of_bounds {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V)
    {M B₀ : ℝ} (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀) (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M) (haB : ∀ y ∈ (V : Set E3), |a y| ≤ B₀)
    (u : W1p volume V p) :
    ‖W1p.value (contDiffOnSMulW1p a ha hM haM hdaM u)‖ ≤ B₀ * ‖W1p.value u‖ := by
  simpa only [zero_mul, add_zero] using
    (Lp.norm_le_add_of_ae_norm_le (g := W1p.value u) (h := W1p.value u) hB₀ (le_refl (0 : ℝ))
      (by
        filter_upwards [value_contDiffOnSMulW1p_ae ha hM haM hdaM u,
          ae_restrict_mem V.isOpen.measurableSet] with y hv hy
        rw [hv, zero_mul, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (haB y hy) (abs_nonneg _)))

private lemma norm_gradient_contDiffOnSMulW1p_le_of_bounds {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V)
    {M B₀ B₁ : ℝ} (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M) (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M)
    (haB : ∀ y ∈ (V : Set E3), |a y| ≤ B₀) (hdaB : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ B₁)
    (u : W1p volume V p) :
    ‖W1p.gradient (contDiffOnSMulW1p a ha hM haM hdaM u)‖ ≤
      B₀ * ‖W1p.gradient u‖ + B₁ * ‖W1p.value u‖ := by
  refine Lp.norm_le_add_of_ae_norm_le hB₀ hB₁ ?_
  filter_upwards [gradient_contDiffOnSMulW1p_ae ha hM haM hdaM u,
    ae_restrict_mem V.isOpen.measurableSet] with y hg hy
  rw [hg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (haB y hy) (norm_nonneg _)
  · rw [norm_smul, mul_comm B₁]
    exact mul_le_mul_of_nonneg_left (norm_gradient_le_of_fderiv (hdaB y hy)) (norm_nonneg _)

private def contDiffOnSMulW1pL (a : E3 → ℝ) (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M) (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M) :
    W1p volume V p →L[ℝ] W1p volume V p :=
  LinearMap.mkContinuous
    { toFun := contDiffOnSMulW1p a ha hM haM hdaM
      map_add' := fun u v ↦ by
        have hval : ∀ w z : W1p volume V p, W1p.value (w + z) = W1p.value w + W1p.value z :=
          fun w z ↦ by rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
        refine W1p.ext_value (Lp.ext ?_)
        rw [hval]
        filter_upwards [value_contDiffOnSMulW1p_ae ha hM haM hdaM (u + v),
          value_contDiffOnSMulW1p_ae ha hM haM hdaM u, value_contDiffOnSMulW1p_ae ha hM haM hdaM v,
          Lp.coeFn_add (W1p.value (contDiffOnSMulW1p a ha hM haM hdaM u))
            (W1p.value (contDiffOnSMulW1p a ha hM haM hdaM v)),
          Lp.coeFn_add (W1p.value u) (W1p.value v)] with y h h₁ h₂ hadd hadd'
        simp only [h, h₁, h₂, hadd, hadd', hval u v, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        have hval : ∀ (r : ℝ) (w : W1p volume V p), W1p.value (r • w) = r • W1p.value w :=
          fun r w ↦ by rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
        refine W1p.ext_value (Lp.ext ?_)
        rw [RingHom.id_apply, hval]
        filter_upwards [value_contDiffOnSMulW1p_ae ha hM haM hdaM (c • u),
          value_contDiffOnSMulW1p_ae ha hM haM hdaM u,
          Lp.coeFn_smul c (W1p.value (contDiffOnSMulW1p a ha hM haM hdaM u)),
          Lp.coeFn_smul c (W1p.value u)] with y h h₁ hsmul hsmul'
        simp only [h, h₁, hsmul, hsmul', hval c u, Pi.smul_apply, smul_eq_mul]; ring }
    (3 * M) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hv := norm_value_contDiffOnSMulW1p_le_of_bounds ha hM hM haM hdaM haM u
      have hg := norm_gradient_contDiffOnSMulW1p_le_of_bounds ha hM hM hM haM hdaM haM hdaM u
      have hju := W1p.norm_value_le u
      have hgu := W1p.norm_gradient_le u
      have htot := W1p.norm_le_norm_value_add_norm_gradient (contDiffOnSMulW1p a ha hM haM hdaM u)
      nlinarith

private lemma contDiffOnSMulW1p_mem_w1p0Submodule {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V)
    {M : ℝ} (hM : 0 ≤ M) (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M)
    {u : W1p volume V p} (hu : u ∈ w1p0Submodule volume V p) :
    contDiffOnSMulW1p a ha hM haM hdaM u ∈ w1p0Submodule volume V p := by
  refine w1p0Submodule_subset_of_isClosed
    ((w1p0Submodule volume V p).isClosed.preimage (contDiffOnSMulW1pL a ha hM haM hdaM).continuous)
    (fun φ ↦ ?_) hu
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn ha φ
  have heq : contDiffOnSMulW1p a ha hM haM hdaM (W1p.ofTestFunctionₗ volume V p φ) =
      W1p.ofTestFunctionₗ volume V p Φ := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [W1p.value_ofTestFunctionₗ]
    filter_upwards [value_contDiffOnSMulW1p_ae ha hM haM hdaM (W1p.ofTestFunctionₗ volume V p φ),
      testFunctionLp_apply_ae (mu := volume) p φ,
      testFunctionLp_apply_ae (mu := volume) p Φ] with y h h₁ h₂
    rw [h, W1p.value_ofTestFunctionₗ, h₁, h₂, hΦ]; simp only [smul_eq_mul]
  refine Set.mem_preimage.mpr ?_
  change contDiffOnSMulW1p a ha hM haM hdaM (W1p.ofTestFunctionₗ volume V p φ) ∈
    w1p0Submodule volume V p
  rw [heq]; exact W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ

/-- Continuous linear multiplication operator $u \mapsto a u$ on $W^{1, p}_0(V)$ for a scalar
coefficient $a$ smooth on the open set $V \subseteq \mathbb{R}^3$ with $|a| \le M$ and
$\|Da\| \le M$ on $V$. -/
def contDiffOnSMulW1p0 (a : EuclideanSpace ℝ (Fin 3) → ℝ) (ha : ContDiffOn ℝ ∞ a V)
    {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ a y‖ ≤ M) :
    W1p0 volume V p →L[ℝ] W1p0 volume V p :=
  ContinuousLinearMap.codRestrict
    ((contDiffOnSMulW1pL a ha hM haM hdaM).comp (w1p0Submodule volume V p).toSubmodule.subtypeL)
    (w1p0Submodule volume V p).toSubmodule
    (fun u ↦ contDiffOnSMulW1p_mem_w1p0Submodule ha hM haM hdaM u.2)

private lemma coe_contDiffOnSMulW1p0 {a : E3 → ℝ} (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set E3), |a y| ≤ M) (hdaM : ∀ y ∈ (V : Set E3), ‖fderiv ℝ a y‖ ≤ M)
    (u : W1p0 volume V p) :
    (contDiffOnSMulW1p0 a ha hM haM hdaM u : W1p volume V p) =
      contDiffOnSMulW1p a ha hM haM hdaM (u : W1p volume V p) :=
  rfl

/-- Almost everywhere on $V$, the value of `contDiffOnSMulW1p0 a ... u` is $a(y) \, u(y)$. -/
theorem value_contDiffOnSMulW1p0_ae {a : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ a y‖ ≤ M)
    (u : W1p0 volume V p) :
    ∀ᵐ y ∂volume.restrict V,
      W1p.value (contDiffOnSMulW1p0 a ha hM haM hdaM u : W1p volume V p) y =
        a y * W1p.value (u : W1p volume V p) y := by
  rw [coe_contDiffOnSMulW1p0]
  exact value_contDiffOnSMulW1p_ae ha hM haM hdaM (u : W1p volume V p)

/-- Almost everywhere on $V$, the weak gradient of `contDiffOnSMulW1p0 a ... u` satisfies the
Leibniz formula $a(y) \nabla u(y) + u(y) \nabla a(y)$. -/
theorem gradient_contDiffOnSMulW1p0_ae {a : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ a y‖ ≤ M)
    (u : W1p0 volume V p) :
    ∀ᵐ y ∂volume.restrict V,
      W1p.gradient (contDiffOnSMulW1p0 a ha hM haM hdaM u : W1p volume V p) y =
        a y • W1p.gradient (u : W1p volume V p) y +
          W1p.value (u : W1p volume V p) y • _root_.gradient a y := by
  rw [coe_contDiffOnSMulW1p0]
  exact gradient_contDiffOnSMulW1p_ae ha hM haM hdaM (u : W1p volume V p)

/-- The $L^p(V)$ norm of the value component of `contDiffOnSMulW1p0 a ... u` is at most
$M \|u\|_{L^p(V)}$. -/
theorem norm_value_contDiffOnSMulW1p0_le {a : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ a y‖ ≤ M)
    (u : W1p0 volume V p) :
    ‖W1p.value (contDiffOnSMulW1p0 a ha hM haM hdaM u : W1p volume V p)‖ ≤
      M * ‖W1p.value (u : W1p volume V p)‖ := by
  rw [coe_contDiffOnSMulW1p0]
  exact norm_value_contDiffOnSMulW1p_le_of_bounds ha hM hM haM hdaM haM (u : W1p volume V p)

/-- The $L^p(V)$ norm of the weak gradient of `contDiffOnSMulW1p0 a ... u` is at most
$M \|\nabla u\|_{L^p(V)} + M \|u\|_{L^p(V)}$. -/
theorem norm_gradient_contDiffOnSMulW1p0_le {a : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ContDiffOn ℝ ∞ a V) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), |a y| ≤ M)
    (hdaM : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ a y‖ ≤ M)
    (u : W1p0 volume V p) :
    ‖W1p.gradient (contDiffOnSMulW1p0 a ha hM haM hdaM u : W1p volume V p)‖ ≤
      M * ‖W1p.gradient (u : W1p volume V p)‖ + M * ‖W1p.value (u : W1p volume V p)‖ := by
  rw [coe_contDiffOnSMulW1p0]
  exact norm_gradient_contDiffOnSMulW1p_le_of_bounds ha hM hM hM haM hdaM haM hdaM
    (u : W1p volume V p)

end ContDiffOnSMul

/-! ### Determinant smoothness, bounds, and the Piola matrix -/

section PiolaMatrix

private def clmEntry (i j : Fin 3) (A : E3 →L[ℝ] E3) : ℝ :=
  A (EuclideanSpace.single j (1 : ℝ)) i

private lemma det_clm_eq_fin_three (A : E3 →L[ℝ] E3) :
    A.det =
      (clmEntry 0 0 A * clmEntry 1 1 A * clmEntry 2 2 A +
       clmEntry 0 1 A * clmEntry 1 2 A * clmEntry 2 0 A +
       clmEntry 0 2 A * clmEntry 1 0 A * clmEntry 2 1 A) -
      (clmEntry 0 2 A * clmEntry 1 1 A * clmEntry 2 0 A +
       clmEntry 0 1 A * clmEntry 1 0 A * clmEntry 2 2 A +
       clmEntry 0 0 A * clmEntry 1 2 A * clmEntry 2 1 A) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (A : E3 →ₗ[ℝ] E3) = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3, LinearMap.toMatrix b b (A : E3 →ₗ[ℝ] E3) i j = clmEntry i j A :=
    fun i j ↦ by
      rw [LinearMap.toMatrix_apply]
      have hb : b j = EuclideanSpace.single j (1 : ℝ) := EuclideanSpace.basisFun_apply _ _ j
      rw [hb]; rfl
  simp only [hentry]; ring

private lemma contDiff_det_euclid3 : ContDiff ℝ ∞ (fun A : E3 →L[ℝ] E3 ↦ A.det) := by
  have he : ∀ i j : Fin 3, ContDiff ℝ ∞ (clmEntry i j) := fun i j ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp
      ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j (1 : ℝ))).contDiff)
  have hfun : (fun A : E3 →L[ℝ] E3 ↦ A.det) = fun A ↦
      (clmEntry 0 0 A * clmEntry 1 1 A * clmEntry 2 2 A +
       clmEntry 0 1 A * clmEntry 1 2 A * clmEntry 2 0 A +
       clmEntry 0 2 A * clmEntry 1 0 A * clmEntry 2 1 A) -
      (clmEntry 0 2 A * clmEntry 1 1 A * clmEntry 2 0 A +
       clmEntry 0 1 A * clmEntry 1 0 A * clmEntry 2 2 A +
       clmEntry 0 0 A * clmEntry 1 2 A * clmEntry 2 1 A) := funext det_clm_eq_fin_three
  rw [hfun]
  exact (((he 0 0).mul (he 1 1)).mul (he 2 2)
    |>.add (((he 0 1).mul (he 1 2)).mul (he 2 0))
    |>.add (((he 0 2).mul (he 1 0)).mul (he 2 1))).sub
    ((((he 0 2).mul (he 1 1)).mul (he 2 0))
      |>.add (((he 0 1).mul (he 1 0)).mul (he 2 2))
      |>.add (((he 0 0).mul (he 1 2)).mul (he 2 1)))

private lemma abs_det_clm_le (A : E3 →L[ℝ] E3) : |A.det| ≤ 6 * ‖A‖ ^ 3 := by
  have he : ∀ i j : Fin 3, |clmEntry i j A| ≤ ‖A‖ := fun i j ↦ by
    have h1 : |clmEntry i j A| ≤ ‖A (EuclideanSpace.single j (1 : ℝ))‖ := by
      simpa only [clmEntry, Real.norm_eq_abs] using
        PiLp.norm_apply_le (A (EuclideanSpace.single j (1 : ℝ))) i
    have h2 := A.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by simp [PiLp.norm_single]
    rw [h3, mul_one] at h2; exact h1.trans h2
  have ht : ∀ i₀ j₀ i₁ j₁ i₂ j₂ : Fin 3,
      |clmEntry i₀ j₀ A * clmEntry i₁ j₁ A * clmEntry i₂ j₂ A| ≤ ‖A‖ ^ 3 := by
    intro i₀ j₀ i₁ j₁ i₂ j₂
    rw [abs_mul, abs_mul, pow_three, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (he i₀ j₀) (he i₁ j₁) (abs_nonneg _) (norm_nonneg _))
      (he i₂ j₂) (abs_nonneg _) (by positivity)
  rw [det_clm_eq_fin_three]
  have hs1 : |clmEntry 0 0 A * clmEntry 1 1 A * clmEntry 2 2 A +
      clmEntry 0 1 A * clmEntry 1 2 A * clmEntry 2 0 A +
      clmEntry 0 2 A * clmEntry 1 0 A * clmEntry 2 1 A| ≤ 3 * ‖A‖ ^ 3 := by
    have h1 := abs_add_le
      (clmEntry 0 0 A * clmEntry 1 1 A * clmEntry 2 2 A +
        clmEntry 0 1 A * clmEntry 1 2 A * clmEntry 2 0 A)
      (clmEntry 0 2 A * clmEntry 1 0 A * clmEntry 2 1 A)
    have h2 := abs_add_le
      (clmEntry 0 0 A * clmEntry 1 1 A * clmEntry 2 2 A)
      (clmEntry 0 1 A * clmEntry 1 2 A * clmEntry 2 0 A)
    linarith [ht 0 0 1 1 2 2, ht 0 1 1 2 2 0, ht 0 2 1 0 2 1]
  have hs2 : |clmEntry 0 2 A * clmEntry 1 1 A * clmEntry 2 0 A +
      clmEntry 0 1 A * clmEntry 1 0 A * clmEntry 2 2 A +
      clmEntry 0 0 A * clmEntry 1 2 A * clmEntry 2 1 A| ≤ 3 * ‖A‖ ^ 3 := by
    have h1 := abs_add_le
      (clmEntry 0 2 A * clmEntry 1 1 A * clmEntry 2 0 A +
        clmEntry 0 1 A * clmEntry 1 0 A * clmEntry 2 2 A)
      (clmEntry 0 0 A * clmEntry 1 2 A * clmEntry 2 1 A)
    have h2 := abs_add_le
      (clmEntry 0 2 A * clmEntry 1 1 A * clmEntry 2 0 A)
      (clmEntry 0 1 A * clmEntry 1 0 A * clmEntry 2 2 A)
    linarith [ht 0 2 1 1 2 0, ht 0 1 1 0 2 2, ht 0 0 1 2 2 1]
  have hsub := abs_sub
    (clmEntry 0 0 A * clmEntry 1 1 A * clmEntry 2 2 A +
      clmEntry 0 1 A * clmEntry 1 2 A * clmEntry 2 0 A +
      clmEntry 0 2 A * clmEntry 1 0 A * clmEntry 2 1 A)
    (clmEntry 0 2 A * clmEntry 1 1 A * clmEntry 2 0 A +
      clmEntry 0 1 A * clmEntry 1 0 A * clmEntry 2 2 A +
      clmEntry 0 0 A * clmEntry 1 2 A * clmEntry 2 1 A)
  linarith

/-- The contravariant Piola transformation matrix
$M_{ij}(y) = (\det D\Phi(y)) \, (D\Psi(\Phi(y)) e_j)_i$ associated with maps
$\Phi, \Psi : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def piolaMatrix (Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (fderiv ℝ Φ y).det * (fderiv ℝ Ψ (Φ y) (EuclideanSpace.single j 1)) i

@[simp]
theorem piolaMatrix_apply (Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    piolaMatrix Φ Ψ y i j =
      (fderiv ℝ Φ y).det * (fderiv ℝ Ψ (Φ y) (EuclideanSpace.single j 1)) i := by
  rw [piolaMatrix]

/-- Each entry $y \mapsto M_{ij}(y)$ of `piolaMatrix Φ Ψ` is $C^\infty$ on $V$ when $\Phi$ is
$C^\infty$ on $V$ mapping $V$ into $U$ and $\Psi$ is $C^\infty$ on $U$. -/
theorem contDiffOn_piolaMatrix {U V : Opens (EuclideanSpace ℝ (Fin 3))}
    {Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_maps : MapsTo Φ V U) (hΨ_cd : ContDiffOn ℝ ∞ Ψ U)
    (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y ↦ piolaMatrix Φ Ψ y i j) V := by
  have hdet : ContDiffOn ℝ ∞ (fun y ↦ (fderiv ℝ Φ y).det) V :=
    contDiff_det_euclid3.comp_contDiffOn (hΦ_cd.fderiv_of_isOpen V.isOpen (by simp))
  have hΨ_comp : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ Ψ (Φ y)) V :=
    (hΨ_cd.fderiv_of_isOpen U.isOpen (by simp)).comp hΦ_cd hΦ_maps
  have hentry : ContDiffOn ℝ ∞ (fun y ↦ (fderiv ℝ Ψ (Φ y) (EuclideanSpace.single j 1)) i) V :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hΨ_comp.clm_apply contDiffOn_const)
  simpa only [piolaMatrix_apply] using hdet.mul hentry

end PiolaMatrix

/-! ### Weak Piola pushforward on $(W^{1, q}_0)^3$ -/

section PiolaPushforward

variable {U V : Opens (EuclideanSpace ℝ (Fin 3))} {q : ℝ}

private lemma value_sum_fin3_ae [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Fin 3 → W1p0 volume V (ENNReal.ofReal q)) :
    ∀ᵐ y ∂volume.restrict (V : Set E3),
      W1p.value ((∑ j : Fin 3, f j : W1p0 volume V (ENNReal.ofReal q)) :
          W1p volume V (ENNReal.ofReal q)) y =
        ∑ j : Fin 3, W1p.value (f j : W1p volume V (ENNReal.ofReal q)) y := by
  have hlin : W1p.value ((∑ j : Fin 3, f j : W1p0 volume V (ENNReal.ofReal q)) :
        W1p volume V (ENNReal.ofReal q)) =
      (W1p.value (f 0 : W1p volume V (ENNReal.ofReal q)) +
        W1p.value (f 1 : W1p volume V (ENNReal.ofReal q))) +
        W1p.value (f 2 : W1p volume V (ENNReal.ofReal q)) := by
    simp only [← W1p0.valueL_apply, Fin.sum_univ_three, map_add]
  filter_upwards [Lp.coeFn_add
      (W1p.value (f 0 : W1p volume V (ENNReal.ofReal q)) +
        W1p.value (f 1 : W1p volume V (ENNReal.ofReal q)))
      (W1p.value (f 2 : W1p volume V (ENNReal.ofReal q))),
    Lp.coeFn_add (W1p.value (f 0 : W1p volume V (ENNReal.ofReal q)))
      (W1p.value (f 1 : W1p volume V (ENNReal.ofReal q)))] with y h1 h2
  rw [hlin, h1, Pi.add_apply, h2, Pi.add_apply, Fin.sum_univ_three]

section CoreOperator

variable (Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  [Fact (1 ≤ ENNReal.ofReal q)]
  (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
  (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨ_maps : MapsTo Ψ U V) (hΨΦ : LeftInvOn Ψ Φ V)
  {LΦ : ℝ} (hLΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ Φ y‖ ≤ LΦ)
  {cΦ : ℝ} (hcΦ_pos : 0 < cΦ)
  (hcΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), cΦ ≤ |(fderiv ℝ Φ y).det|)
  {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
  (hM_bdd : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ∀ i j : Fin 3,
    |piolaMatrix Φ Ψ y i j| ≤ B₀ ∧ ‖fderiv ℝ (fun z ↦ piolaMatrix Φ Ψ z i j) y‖ ≤ B₁)

private def compW1p0 :
    W1p0 volume U (ENNReal.ofReal q) →L[ℝ] W1p0 volume V (ENNReal.ofReal q) :=
  ContinuousLinearMap.codRestrict
    ((W1p.compL (mu := volume) (p := ENNReal.ofReal q) Φ ENNReal.ofReal_ne_top
        (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ).comp
      (w1p0Submodule volume U (ENNReal.ofReal q)).toSubmodule.subtypeL)
    (w1p0Submodule volume V (ENNReal.ofReal q)).toSubmodule
    (fun u ↦ W1p.compL_mem_w1p0Submodule_of_leftInvOn Φ ENNReal.ofReal_ne_top
      (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ
      hΨ_cd.continuousOn hΨ_maps hΨΦ u.2)

private lemma value_compW1p0_ae (w : W1p0 volume U (ENNReal.ofReal q)) :
    ∀ᵐ y ∂volume.restrict (V : Set E3),
      W1p.value (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w :
          W1p volume V (ENNReal.ofReal q)) y =
        W1p.value (w : W1p volume U (ENNReal.ofReal q)) (Φ y) :=
  W1p.value_compL_ae Φ ENNReal.ofReal_ne_top (hΦ_cd.differentiableOn (by simp))
    hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ (w : W1p volume U (ENNReal.ofReal q))

private lemma gradient_compW1p0_ae (w : W1p0 volume U (ENNReal.ofReal q)) :
    ∀ᵐ y ∂volume.restrict (V : Set E3),
      W1p.gradient (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w :
          W1p volume V (ENNReal.ofReal q)) y =
        (fderiv ℝ Φ y).adjoint (W1p.gradient (w : W1p volume U (ENNReal.ofReal q)) (Φ y)) :=
  W1p.gradient_compL_ae Φ ENNReal.ofReal_ne_top (hΦ_cd.differentiableOn (by simp))
    hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ (w : W1p volume U (ENNReal.ofReal q))

private lemma compW1p0_apply (w : W1p0 volume U (ENNReal.ofReal q)) :
    compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w =
      ⟨W1p.compL Φ ENNReal.ofReal_ne_top (hΦ_cd.differentiableOn (by simp))
          hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ (w : W1p volume U (ENNReal.ofReal q)),
        W1p.compL_mem_w1p0Submodule_of_leftInvOn Φ ENNReal.ofReal_ne_top
          (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ
          hΨ_cd.continuousOn hΨ_maps hΨΦ w.2⟩ :=
  rfl

private def piolaTermL (i j : Fin 3) :
    W1p0 volume U (ENNReal.ofReal q) →L[ℝ] W1p0 volume V (ENNReal.ofReal q) :=
  (contDiffOnSMulW1p0 (V := V) (p := ENNReal.ofReal q) (fun y ↦ piolaMatrix Φ Ψ y i j)
    (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j) (add_nonneg hB₀ hB₁)
    (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
    (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))).comp
  (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ)

private lemma piolaTermL_apply (i j : Fin 3) (w : W1p0 volume U (ENNReal.ofReal q)) :
    piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ hB₀ hB₁ hM_bdd i j w =
      contDiffOnSMulW1p0 (V := V) (p := ENNReal.ofReal q) (fun y ↦ piolaMatrix Φ Ψ y i j)
        (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j) (add_nonneg hB₀ hB₁)
        (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
        (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))
        (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w) :=
  rfl

private lemma coe_piolaTermL_apply (i j : Fin 3) (w : W1p0 volume U (ENNReal.ofReal q)) :
    (piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd i j w : W1p volume V (ENNReal.ofReal q)) =
      contDiffOnSMulW1p (fun y ↦ piolaMatrix Φ Ψ y i j)
        (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j) (add_nonneg hB₀ hB₁)
        (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
        (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))
        (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w :
          W1p volume V (ENNReal.ofReal q)) :=
  rfl

private lemma norm_value_piolaTermL_le (i j : Fin 3) (w : W1p0 volume U (ENNReal.ofReal q)) :
    ‖W1p.value (piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd i j w : W1p volume V (ENNReal.ofReal q))‖ ≤
      B₀ * ‖W1p.value (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w :
        W1p volume V (ENNReal.ofReal q))‖ := by
  rw [coe_piolaTermL_apply]
  exact norm_value_contDiffOnSMulW1p_le_of_bounds
    (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j) (add_nonneg hB₀ hB₁) hB₀
    (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
    (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))
    (fun y hy ↦ (hM_bdd y hy i j).1) _

private lemma norm_gradient_piolaTermL_le (i j : Fin 3) (w : W1p0 volume U (ENNReal.ofReal q)) :
    ‖W1p.gradient (piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd i j w : W1p volume V (ENNReal.ofReal q))‖ ≤
      B₀ * ‖W1p.gradient (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w :
        W1p volume V (ENNReal.ofReal q))‖ +
      B₁ * ‖W1p.value (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ w :
        W1p volume V (ENNReal.ofReal q))‖ := by
  refine (le_of_eq (congrArg (fun z ↦ ‖W1p.gradient z‖)
    (coe_piolaTermL_apply Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
      hB₀ hB₁ hM_bdd i j w))).trans ?_
  exact norm_gradient_contDiffOnSMulW1p_le_of_bounds
    (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j) (add_nonneg hB₀ hB₁) hB₀ hB₁
    (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
    (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))
    (fun y hy ↦ (hM_bdd y hy i j).1) (fun y hy ↦ (hM_bdd y hy i j).2) _

/-- **Weak Piola pushforward on $(W^{1, q}_0)^3$.** Given smooth mutually inverse maps
$\Phi : V \to U$ and $\Psi : U \to V$ with controlled derivatives and Piola matrix bounds,
`piolaPushforward` sends $u \in (W^{1, q}_0(U))^3$ to the zero-trace vector field on $V$ with
components $(\mathcal{P} u)_i = \sum_{j=0}^2 M_{ij} \, (u_j \circ \Phi)$. -/
def piolaPushforward :
    (Fin 3 → W1p0 volume U (ENNReal.ofReal q)) →L[ℝ]
      (Fin 3 → W1p0 volume V (ENNReal.ofReal q)) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin 3,
      (piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd i j).comp (ContinuousLinearMap.proj j)

private lemma piolaPushforward_eq_sum_piolaTermL
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q)) (i : Fin 3) :
    piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd u i =
      ∑ j : Fin 3, piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd i j (u j) := by
  simp only [piolaPushforward, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Evaluating the $i$-th component of `piolaPushforward` expands into the sum over $j$ of the
smooth-coefficient products $M_{ij} \, (u_j \circ \Phi)$ in $W^{1, q}_0(V)$. -/
theorem piolaPushforward_apply_def
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q)) (i : Fin 3) :
    piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd u i =
      ∑ j : Fin 3,
        contDiffOnSMulW1p0 (V := V) (p := ENNReal.ofReal q) (fun y ↦ piolaMatrix Φ Ψ y i j)
          (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j) (add_nonneg hB₀ hB₁)
          (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
          (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))
          ⟨W1p.compL Φ ENNReal.ofReal_ne_top (hΦ_cd.differentiableOn (by simp))
              hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ (u j : W1p volume U (ENNReal.ofReal q)),
            W1p.compL_mem_w1p0Submodule_of_leftInvOn Φ ENNReal.ofReal_ne_top
              (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps hLΦ hcΦ_pos hcΦ
              hΨ_cd.continuousOn hΨ_maps hΨΦ (u j).2⟩ := by
  refine (piolaPushforward_eq_sum_piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ
    hcΦ_pos hcΦ hB₀ hB₁ hM_bdd u i).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (piolaTermL_apply Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
    hB₀ hB₁ hM_bdd i j (u j)).trans
    (congrArg _ (compW1p0_apply Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j)))

/-- Almost everywhere on $V$, the $i$-th component of `piolaPushforward ... u` evaluates to
$\sum_{j=0}^2 M_{ij}(y) \, u_j(\Phi(y))$. -/
theorem piolaPushforward_value_ae
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q)) (i : Fin 3) :
    ∀ᵐ y ∂volume.restrict V,
      W1p.value (piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
          hB₀ hB₁ hM_bdd u i : W1p volume V (ENNReal.ofReal q)) y =
        ∑ j : Fin 3,
          piolaMatrix Φ Ψ y i j * W1p.value (u j : W1p volume U (ENNReal.ofReal q)) (Φ y) := by
  rw [piolaPushforward_eq_sum_piolaTermL]
  have hterm : ∀ j : Fin 3, ∀ᵐ y ∂volume.restrict (V : Set E3),
      W1p.value (piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
          hB₀ hB₁ hM_bdd i j (u j) : W1p volume V (ENNReal.ofReal q)) y =
        piolaMatrix Φ Ψ y i j * W1p.value (u j : W1p volume U (ENNReal.ofReal q)) (Φ y) := by
    intro j
    rw [piolaTermL_apply]
    filter_upwards [value_contDiffOnSMulW1p0_ae (contDiffOn_piolaMatrix hΦ_cd hΦ_maps hΨ_cd i j)
        (add_nonneg hB₀ hB₁)
        (fun y hy ↦ (hM_bdd y hy i j).1.trans (le_add_of_nonneg_right hB₁))
        (fun y hy ↦ (hM_bdd y hy i j).2.trans (le_add_of_nonneg_left hB₀))
        (compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j)),
      value_compW1p0_ae Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j)]
      with y h1 h2
    rw [h1, h2]
  filter_upwards [value_sum_fin3_ae (fun j ↦ piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps
      hΨΦ hLΦ hcΦ_pos hcΦ hB₀ hB₁ hM_bdd i j (u j)),
    eventually_all.mpr hterm] with y hsum hj
  simpa only [hj] using hsum

end CoreOperator

/-! #### Jacobian inverse lower bound and $L^q$ bounds -/

section NormBounds

private lemma det_fderiv_Ψ_mul_det_fderiv_Φ {Φ Ψ : E3 → E3}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨΦ : LeftInvOn Ψ Φ V) {y : E3} (hy : y ∈ (V : Set E3)) :
    (fderiv ℝ Ψ (Φ y)).det * (fderiv ℝ Φ y).det = 1 := by
  have hΦ_diff : DifferentiableAt ℝ Φ y :=
    (hΦ_cd.differentiableOn (by simp) y hy).differentiableAt (V.isOpen.mem_nhds hy)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ y) :=
    (hΨ_cd.differentiableOn (by simp) (Φ y) (hΦ_maps hy)).differentiableAt
      (U.isOpen.mem_nhds (hΦ_maps hy))
  have hev : (Ψ ∘ Φ) =ᶠ[𝓝 y] fun z ↦ z := by
    filter_upwards [V.isOpen.mem_nhds hy] with z hz using hΨΦ hz
  have hcomp : fderiv ℝ (Ψ ∘ Φ) y = (fderiv ℝ Ψ (Φ y)).comp (fderiv ℝ Φ y) :=
    fderiv_comp y hΨ_diff hΦ_diff
  have hid : fderiv ℝ (Ψ ∘ Φ) y = ContinuousLinearMap.id ℝ E3 := by
    rw [hev.fderiv_eq, fderiv_fun_id]
  have hdet := congrArg (fun L : E3 →L[ℝ] E3 ↦ L.det) (hcomp.symm.trans hid)
  change LinearMap.det ((fderiv ℝ Ψ (Φ y) : E3 →ₗ[ℝ] E3).comp (fderiv ℝ Φ y : E3 →ₗ[ℝ] E3)) =
    LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) at hdet
  rwa [LinearMap.det_comp, LinearMap.det_id] at hdet

private lemma map_restrict_le_CΨ_smul {Φ Ψ : E3 → E3}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨΦ : LeftInvOn Ψ Φ V)
    (hΦ_det_pos : ∀ y ∈ (V : Set E3), 0 < (fderiv ℝ Φ y).det)
    {CΨ : ℝ} (hCΨ_pos : 0 < CΨ) (hdetΨ_le : ∀ x ∈ (U : Set E3), (fderiv ℝ Ψ x).det ≤ CΨ) :
    (volume.restrict (V : Set E3)).map Φ ≤ ENNReal.ofReal CΨ • volume.restrict (U : Set E3) := by
  have hinv : ∀ y ∈ (V : Set E3), CΨ⁻¹ ≤ |(fderiv ℝ Φ y).det| := fun y hy ↦ by
    have hprod := det_fderiv_Ψ_mul_det_fderiv_Φ hΦ_cd hΦ_maps hΨ_cd hΨΦ hy
    have hdΦ := hΦ_det_pos y hy
    rw [abs_of_pos hdΦ]
    refine (inv_le_iff_one_le_mul₀ hCΨ_pos).mpr ?_
    calc (1 : ℝ) = (fderiv ℝ Ψ (Φ y)).det * (fderiv ℝ Φ y).det := hprod.symm
      _ ≤ CΨ * (fderiv ℝ Φ y).det :=
          mul_le_mul_of_nonneg_right (hdetΨ_le (Φ y) (hΦ_maps hy)) hdΦ.le
      _ = (fderiv ℝ Φ y).det * CΨ := mul_comm _ _
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (μ := volume) V.isOpen
    (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps (inv_pos.mpr hCΨ_pos) hinv
  rwa [ENNReal.ofReal_inv_of_pos hCΨ_pos, inv_inv] at hmap

private lemma eLpNorm_comp_Φ_toReal_le {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 1 ≤ r)
    {Φ Ψ : E3 → E3} (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨΦ : LeftInvOn Ψ Φ V)
    (hΦ_det_pos : ∀ y ∈ (V : Set E3), 0 < (fderiv ℝ Φ y).det) {CΨ : ℝ} (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ (U : Set E3), (fderiv ℝ Ψ x).det ≤ CΨ)
    (g : Lp F (ENNReal.ofReal r) (volume.restrict (U : Set E3))) :
    (eLpNorm (fun y ↦ g (Φ y)) (ENNReal.ofReal r) (volume.restrict (V : Set E3))).toReal ≤
      CΨ ^ (1 / r) * ‖g‖ := by
  have hm : AEMeasurable Φ (volume.restrict (V : Set E3)) :=
    (hΦ_cd.differentiableOn (by simp)).continuousOn.aemeasurable V.isOpen.measurableSet
  have hmap := map_restrict_le_CΨ_smul hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨΦ hΦ_det_pos hCΨ_pos hdetΨ_le
  have hle := eLpNorm_comp_le_of_map_le_smul (g := (g : E3 → F)) hm hmap (ENNReal.ofReal r)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hexp : (1 / ENNReal.ofReal r).toReal = 1 / r := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hr_pos.le]
  have hfin : ENNReal.ofReal CΨ ^ (1 / ENNReal.ofReal r).toReal *
      eLpNorm g (ENNReal.ofReal r) (volume.restrict (U : Set E3)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top g)
  refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hCΨ_pos.le, hexp,
    Lp.norm_def]

/-- **Componentwise $L^q$ value bound for `piolaPushforward`.** For each $i \in \{0, 1, 2\}$,
$\|(\mathcal{P} u)_i\|_{L^q(V)} \le 3 B_0 C_\Psi^{1/q} \sum_{j=0}^2 \|u_j\|_{L^q(U)}$. -/
theorem piolaPushforward_value_norm_le (hq : 1 ≤ q)
    (Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨ_maps : MapsTo Ψ U V) (hΨΦ : LeftInvOn Ψ Φ V)
    {LΦ : ℝ} (hLΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ Φ y‖ ≤ LΦ)
    {cΦ : ℝ} (hcΦ_pos : 0 < cΦ)
    (hcΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), cΦ ≤ |(fderiv ℝ Φ y).det|)
    (hΦ_det_pos : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), 0 < (fderiv ℝ Φ y).det)
    {CΨ : ℝ} (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin 3))), (fderiv ℝ Ψ x).det ≤ CΨ)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hM_bdd : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ∀ i j : Fin 3,
      |piolaMatrix Φ Ψ y i j| ≤ B₀ ∧ ‖fderiv ℝ (fun z ↦ piolaMatrix Φ Ψ z i j) y‖ ≤ B₁)
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q)) (i : Fin 3) :
    ‖W1p.value (piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
        hB₀ hB₁ hM_bdd u i : W1p volume V (ENNReal.ofReal q))‖ ≤
      3 * B₀ * CΨ ^ (1 / q) *
        (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U (ENNReal.ofReal q))‖) := by
  rw [piolaPushforward_eq_sum_piolaTermL]
  let term := fun j : Fin 3 ↦ piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ
    hcΦ_pos hcΦ hB₀ hB₁ hM_bdd i j (u j)
  have hsum_val : W1p.value ((∑ j : Fin 3, term j : W1p0 volume V (ENNReal.ofReal q)) :
        W1p volume V (ENNReal.ofReal q)) =
      ∑ j : Fin 3, W1p.value (term j : W1p volume V (ENNReal.ofReal q)) := by
    simp only [← W1p0.valueL_apply, map_sum]
  have h1 : ‖W1p.value ((∑ j : Fin 3, term j : W1p0 volume V (ENNReal.ofReal q)) :
        W1p volume V (ENNReal.ofReal q))‖ ≤
      B₀ * CΨ ^ (1 / q) *
        (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U (ENNReal.ofReal q))‖) := by
    rw [hsum_val]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ j : Fin 3, ‖W1p.value (term j : W1p volume V (ENNReal.ofReal q))‖
        ≤ ∑ j : Fin 3, B₀ * (CΨ ^ (1 / q) *
            ‖W1p.value (u j : W1p volume U (ENNReal.ofReal q))‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (norm_value_piolaTermL_le Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos
            hcΦ hB₀ hB₁ hM_bdd i j (u j)).trans (mul_le_mul_of_nonneg_left ?_ hB₀)
          rw [Lp.norm_def, eLpNorm_congr_ae
            (value_compW1p0_ae Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j))]
          exact eLpNorm_comp_Φ_toReal_le hq hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨΦ hΦ_det_pos hCΨ_pos
            hdetΨ_le (W1p.value (u j : W1p volume U (ENNReal.ofReal q)))
      _ = B₀ * CΨ ^ (1 / q) *
            (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U (ENNReal.ofReal q))‖) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
  have hnn : 0 ≤ B₀ * CΨ ^ (1 / q) *
      (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U (ENNReal.ofReal q))‖) :=
    mul_nonneg (mul_nonneg hB₀ (Real.rpow_nonneg hCΨ_pos.le _))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  change ‖W1p.value ((∑ j : Fin 3, term j : W1p0 volume V (ENNReal.ofReal q)) :
      W1p volume V (ENNReal.ofReal q))‖ ≤ _
  linarith

private lemma norm_toLp_two_fin3_le {E : Type*} [SeminormedAddCommGroup E] (f : Fin 3 → E) :
    ‖WithLp.toLp 2 f‖ ≤ ∑ i : Fin 3, ‖f i‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three]
  nlinarith [norm_nonneg (f 0), norm_nonneg (f 1), norm_nonneg (f 2)]

private lemma continuous_adjoint_apply :
    Continuous fun p : (E3 →L[ℝ] E3) × E3 ↦ p.1.adjoint p.2 := by
  fun_prop

private lemma toReal_eLpNorm_toLp_two_fin3_le {r : ℝ} (hr : 1 ≤ r)
    (G : Fin 3 → Lp E3 (ENNReal.ofReal r) (volume.restrict (V : Set E3))) :
    (eLpNorm (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ G i y))
        (ENNReal.ofReal r) (volume.restrict V)).toReal ≤ ∑ i : Fin 3, ‖G i‖ := by
  let pr := ENNReal.ofReal r
  have hp1 : 1 ≤ pr := ENNReal.one_le_ofReal.mpr hr
  have hmeas : AEStronglyMeasurable (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ G i y))
      (volume.restrict (V : Set E3)) := by
    have hsum_eq : (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ G i y)) =
        ∑ i : Fin 3, fun y ↦ WithLp.toLp 2 (Pi.single i (G i y)) := by
      ext y j
      simp only [Finset.sum_apply, PiLp.add_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [hsum_eq]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    have hcont_i : Continuous (fun v : E3 ↦ WithLp.toLp 2 (Pi.single i v : Fin 3 → E3)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa only [Pi.single_eq_same] using continuous_id'
        · simpa only [Pi.single_eq_of_ne hj] using continuous_const)
    exact hcont_i.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (G i))
  have heLp_le : eLpNorm (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ G i y)) pr (volume.restrict V) ≤
      ∑ i : Fin 3, eLpNorm (G i) pr (volume.restrict V) := by
    calc eLpNorm (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ G i y)) pr (volume.restrict V)
        ≤ eLpNorm (((fun y ↦ ‖G 0 y‖) + fun y ↦ ‖G 1 y‖) + fun y ↦ ‖G 2 y‖)
            pr (volume.restrict V) := by
          refine eLpNorm_mono_ae_real hmeas (ae_of_all _ fun y ↦ ?_)
          simpa only [Fin.sum_univ_three, Pi.add_apply] using norm_toLp_two_fin3_le (fun i ↦ G i y)
      _ ≤ (eLpNorm (fun y ↦ ‖G 0 y‖) pr (volume.restrict V) +
            eLpNorm (fun y ↦ ‖G 1 y‖) pr (volume.restrict V)) +
          eLpNorm (fun y ↦ ‖G 2 y‖) pr (volume.restrict V) := by
        have h012 := eLpNorm_add_le (f := (fun y ↦ ‖G 0 y‖) + fun y ↦ ‖G 1 y‖)
          (g := fun y ↦ ‖G 2 y‖) (μ := volume.restrict (V : Set E3)) hp1
        have h01 := eLpNorm_add_le (f := fun y ↦ ‖G 0 y‖) (g := fun y ↦ ‖G 1 y‖)
          (μ := volume.restrict (V : Set E3)) hp1
        exact h012.trans (add_le_add h01 le_rfl)
      _ = ∑ i : Fin 3, eLpNorm (G i) pr (volume.restrict V) := by
        simp only [Fin.sum_univ_three, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  have hfin_sum : (∑ i : Fin 3, eLpNorm (G i) pr (volume.restrict V)) ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ Lp.eLpNorm_lt_top (G i))
  refine (ENNReal.toReal_mono hfin_sum heLp_le).trans_eq ?_
  rw [ENNReal.toReal_sum fun i _ ↦ Lp.eLpNorm_ne_top (G i)]
  exact Finset.sum_congr rfl fun i _ ↦ (Lp.norm_def (G i)).symm

/-- **Full $L^q$ gradient norm bound for `piolaPushforward`.** The Frobenius-type $L^q(V)$ norm of
the weak gradient tensor $(\nabla (\mathcal{P} u)_i)_{i=0}^2$ is bounded in terms of the $L^q(U)$
gradient and value norms of $u$. -/
theorem piolaPushforward_grad_eLpNorm_le (hq : 1 ≤ q)
    (Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨ_maps : MapsTo Ψ U V) (hΨΦ : LeftInvOn Ψ Φ V)
    {LΦ : ℝ} (hLΦ_pos : 0 < LΦ)
    (hLΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ Φ y‖ ≤ LΦ)
    {cΦ : ℝ} (hcΦ_pos : 0 < cΦ)
    (hcΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), cΦ ≤ |(fderiv ℝ Φ y).det|)
    (hΦ_det_pos : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), 0 < (fderiv ℝ Φ y).det)
    {CΨ : ℝ} (hCΨ_pos : 0 < CΨ)
    (hdetΨ_le : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin 3))), (fderiv ℝ Ψ x).det ≤ CΨ)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hM_bdd : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ∀ i j : Fin 3,
      |piolaMatrix Φ Ψ y i j| ≤ B₀ ∧ ‖fderiv ℝ (fun z ↦ piolaMatrix Φ Ψ z i j) y‖ ≤ B₁)
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q)) :
    (eLpNorm
        (fun y ↦ WithLp.toLp 2 (fun i : Fin 3 ↦
          W1p.gradient
            (piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
              hB₀ hB₁ hM_bdd u i : W1p volume V (ENNReal.ofReal q)) y))
        (ENNReal.ofReal q) (volume.restrict V)).toReal ≤
      9 * CΨ ^ (1 / q) *
        (B₀ * LΦ *
          (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U (ENNReal.ofReal q))‖) +
        B₁ *
          (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U (ENNReal.ofReal q))‖)) := by
  let pq := ENNReal.ofReal q
  let w := piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
    hB₀ hB₁ hM_bdd u
  let G : Fin 3 → Lp E3 pq (volume.restrict (V : Set E3)) :=
    fun i ↦ W1p.gradient (w i : W1p volume V pq)
  have htoReal_le := toReal_eLpNorm_toLp_two_fin3_le hq G
  have hcomp_bounds : ∀ j : Fin 3,
      let cu := compW1p0 Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j)
      ‖W1p.value (cu : W1p volume V pq)‖ ≤
        CΨ ^ (1 / q) * ‖W1p.value (u j : W1p volume U pq)‖ ∧
      ‖W1p.gradient (cu : W1p volume V pq)‖ ≤
        LΦ * (CΨ ^ (1 / q) * ‖W1p.gradient (u j : W1p volume U pq)‖) := by
    intro j cu
    refine ⟨?_, ?_⟩
    · rw [Lp.norm_def, eLpNorm_congr_ae
        (value_compW1p0_ae Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j))]
      exact eLpNorm_comp_Φ_toReal_le hq hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨΦ hΦ_det_pos hCΨ_pos hdetΨ_le
        (W1p.value (u j : W1p volume U pq))
    · let gu := W1p.gradient (u j : W1p volume U pq)
      have hm : AEMeasurable Φ (volume.restrict (V : Set E3)) :=
        (hΦ_cd.differentiableOn (by simp)).continuousOn.aemeasurable V.isOpen.measurableSet
      have hmap :=
        map_restrict_le_CΨ_smul hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨΦ hΦ_det_pos hCΨ_pos hdetΨ_le
      have hgu_meas : AEStronglyMeasurable (fun y ↦ gu (Φ y)) (volume.restrict (V : Set E3)) :=
        (Lp.aestronglyMeasurable gu).comp_aemeasurable_of_map_absolutelyContinuous hm
          (Measure.absolutelyContinuous_of_le_smul hmap)
      have hadj_meas : AEStronglyMeasurable (fun y ↦ (fderiv ℝ Φ y).adjoint (gu (Φ y)))
          (volume.restrict (V : Set E3)) :=
        continuous_adjoint_apply.comp_aestronglyMeasurable
          ((measurable_fderiv ℝ Φ).aestronglyMeasurable.prodMk hgu_meas)
      have heLp1 : eLpNorm (fun y ↦ (fderiv ℝ Φ y).adjoint (gu (Φ y))) pq (volume.restrict V) ≤
          ENNReal.ofReal LΦ * eLpNorm (fun y ↦ gu (Φ y)) pq (volume.restrict V) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hadj_meas ?_ pq
        filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
        calc ‖(fderiv ℝ Φ y).adjoint (gu (Φ y))‖
            ≤ ‖(fderiv ℝ Φ y).adjoint‖ * ‖gu (Φ y)‖ := (fderiv ℝ Φ y).adjoint.le_opNorm _
          _ = ‖fderiv ℝ Φ y‖ * ‖gu (Φ y)‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ LΦ * ‖gu (Φ y)‖ := mul_le_mul_of_nonneg_right (hLΦ y hy) (norm_nonneg _)
      have hgu_ne_top : eLpNorm (fun y ↦ gu (Φ y)) pq (volume.restrict V) ≠ ⊤ :=
        ((eLpNorm_comp_le_of_map_le_smul (g := (gu : E3 → E3)) hm hmap pq).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
            ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top gu))).ne
      rw [Lp.norm_def, eLpNorm_congr_ae
        (gradient_compW1p0_ae Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ (u j))]
      calc (eLpNorm (fun y ↦ (fderiv ℝ Φ y).adjoint (gu (Φ y))) pq (volume.restrict V)).toReal
          ≤ (ENNReal.ofReal LΦ * eLpNorm (fun y ↦ gu (Φ y)) pq (volume.restrict V)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgu_ne_top) heLp1
        _ = LΦ * (eLpNorm (fun y ↦ gu (Φ y)) pq (volume.restrict V)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLΦ_pos.le]
        _ ≤ LΦ * (CΨ ^ (1 / q) * ‖gu‖) :=
            mul_le_mul_of_nonneg_left
              (eLpNorm_comp_Φ_toReal_le hq hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨΦ hΦ_det_pos
                hCΨ_pos hdetΨ_le gu) hLΦ_pos.le
  have hGi_le : ∀ i : Fin 3, ‖G i‖ ≤
      CΨ ^ (1 / q) *
        (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U pq)‖) +
         B₁ * (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U pq)‖)) := by
    intro i
    let term := fun j : Fin 3 ↦ piolaTermL Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ
      hcΦ_pos hcΦ hB₀ hB₁ hM_bdd i j (u j)
    have hGi_sum : G i = ∑ j : Fin 3, W1p.gradient (term j : W1p volume V pq) := by
      have hw_i : w i = ∑ j : Fin 3, term j := piolaPushforward_eq_sum_piolaTermL Φ Ψ hΦ_cd
        hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ hB₀ hB₁ hM_bdd u i
      simp only [G, ← W1p.gradientL_apply, hw_i, Submodule.coe_sum, map_sum]
    rw [hGi_sum]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ j : Fin 3, ‖W1p.gradient (term j : W1p volume V pq)‖
        ≤ ∑ j : Fin 3, CΨ ^ (1 / q) *
            (B₀ * LΦ * ‖W1p.gradient (u j : W1p volume U pq)‖ +
             B₁ * ‖W1p.value (u j : W1p volume U pq)‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := norm_gradient_piolaTermL_le Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ
            hcΦ_pos hcΦ hB₀ hB₁ hM_bdd i j (u j)
          have hB0g := mul_le_mul_of_nonneg_left (hcomp_bounds j).2 hB₀
          have hB1v := mul_le_mul_of_nonneg_left (hcomp_bounds j).1 hB₁
          linarith
      _ = CΨ ^ (1 / q) *
            (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U pq)‖) +
             B₁ * (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U pq)‖)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ i : Fin 3, ‖G i‖ ≤
      3 * CΨ ^ (1 / q) *
        (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U pq)‖) +
         B₁ * (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U pq)‖)) := by
    calc ∑ i : Fin 3, ‖G i‖
        ≤ ∑ _i : Fin 3, CΨ ^ (1 / q) *
            (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U pq)‖) +
             B₁ * (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U pq)‖)) :=
          Finset.sum_le_sum fun i _ ↦ hGi_le i
      _ = 3 * CΨ ^ (1 / q) *
            (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U pq)‖) +
             B₁ * (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U pq)‖)) := by
          simp [Finset.sum_const, mul_assoc]
  have hRHS_nn : 0 ≤ CΨ ^ (1 / q) *
      (B₀ * LΦ * (∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume U pq)‖) +
       B₁ * (∑ j : Fin 3, ‖W1p.value (u j : W1p volume U pq)‖)) :=
    mul_nonneg (Real.rpow_nonneg hCΨ_pos.le _)
      (add_nonneg
        (mul_nonneg (mul_nonneg hB₀ hLΦ_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (mul_nonneg hB₁ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  linarith

end NormBounds

/-! #### Weak divergence intertwining (`piolaPushforward_div_ae`) -/

section DivergenceIntertwining

private def pushforwardTestFunction {Φ Ψ : E3 → E3}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΦΨ : LeftInvOn Φ Ψ U) (ψ : 𝓓(V, ℝ)) : 𝓓(U, ℝ) := by
  let K : Set E3 := Φ '' tsupport (ψ : E3 → ℝ)
  have hK_compact : IsCompact K :=
    ψ.hasCompactSupport.isCompact.image_of_continuousOn (hΦ_cd.continuousOn.mono ψ.tsupport_subset)
  have hKU : K ⊆ (U : Set E3) := (hΦ_maps.mono_left ψ.tsupport_subset).image_subset
  let θ : E3 → ℝ := (U : Set E3).indicator fun x ↦ ψ (Ψ x)
  have hθ_zero_off_K : ∀ x ∈ Kᶜ, θ x = 0 := by
    intro x hxK; dsimp only [θ]
    by_cases hxU : x ∈ (U : Set E3)
    · rw [Set.indicator_of_mem hxU]
      exact image_eq_zero_of_notMem_tsupport fun hΨx ↦ hxK ⟨Ψ x, hΨx, hΦΨ hxU⟩
    · exact Set.indicator_of_notMem hxU _
  have hsmooth : ContDiff ℝ ∞ θ := by
    refine contDiff_of_contDiffOn_union_of_isOpen
      ((ψ.contDiff.comp_contDiffOn hΨ_cd).congr fun x hx ↦ Set.indicator_of_mem hx _)
      ((contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ hθ_zero_off_K x hx)
      (Set.eq_univ_of_forall fun x ↦ (em (x ∈ K)).imp (hKU ·) id)
      U.isOpen hK_compact.isClosed.isOpen_compl
  have hsupp_sub : Function.support θ ⊆ K := fun x hx ↦
    by_contra fun hxK ↦ hx (hθ_zero_off_K x hxK)
  exact ⟨θ, hsmooth, HasCompactSupport.of_support_subset_isCompact hK_compact hsupp_sub,
    (closure_minimal hsupp_sub hK_compact.isClosed).trans hKU⟩

private lemma pushforwardTestFunction_apply_of_mem {Φ Ψ : E3 → E3}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΦΨ : LeftInvOn Φ Ψ U) (ψ : 𝓓(V, ℝ))
    {x : E3} (hx : x ∈ (U : Set E3)) :
    pushforwardTestFunction hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ x = ψ (Ψ x) := by
  change (U : Set E3).indicator (fun z ↦ ψ (Ψ z)) x = ψ (Ψ x)
  exact Set.indicator_of_mem hx _

private lemma fderiv_pushforwardTestFunction_of_mem {Φ Ψ : E3 → E3}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΦΨ : LeftInvOn Φ Ψ U) (ψ : 𝓓(V, ℝ))
    {x : E3} (hx : x ∈ (U : Set E3)) :
    fderiv ℝ (pushforwardTestFunction hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ : E3 → ℝ) x =
      (fderiv ℝ (ψ : E3 → ℝ) (Ψ x)).comp (fderiv ℝ Ψ x) := by
  have hev : (pushforwardTestFunction hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ : E3 → ℝ) =ᶠ[𝓝 x]
      fun z ↦ ψ (Ψ z) := by
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    exact pushforwardTestFunction_apply_of_mem hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ hz
  rw [hev.fderiv_eq]
  exact fderiv_comp x (ψ.contDiff.differentiable (by simp) (Ψ x))
    ((hΨ_cd.differentiableOn (by simp) x hx).differentiableAt (U.isOpen.mem_nhds hx))

private lemma inner_single_right_euclid3 (v : E3) (k : Fin 3) :
    ⟪v, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = v k := by
  simp [PiLp.inner_apply, PiLp.single_apply]

private lemma setIntegral_w1p_grad_coord_testFunction {Ω : Opens E3} {r : ENNReal} [Fact (1 ≤ r)]
    (w : W1p volume Ω r) (ψ : 𝓓(Ω, ℝ)) (k : Fin 3) :
    ∫ y in (Ω : Set E3), (ψ : E3 → ℝ) y * W1p.gradient w y k =
      -∫ y in (Ω : Set E3),
        lineDeriv ℝ (ψ : E3 → ℝ) y (EuclideanSpace.single k (1 : ℝ)) * W1p.value w y := by
  let ek : E3 := EuclideanSpace.single k (1 : ℝ)
  have hibp := ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn ek
    ).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ ek,
    ← setIntegral_smul_eq_integral_smul ψ] at hibp
  have h1 : (∫ y in (Ω : Set E3), (ψ : E3 → ℝ) y • innerSL ℝ (W1p.gradient w y) ek) =
      ∫ y in (Ω : Set E3), (ψ : E3 → ℝ) y * W1p.gradient w y k :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by
      rw [innerSL_apply_apply, inner_single_right_euclid3, smul_eq_mul]
  have h2 : (∫ y in (Ω : Set E3), lineDeriv ℝ (ψ : E3 → ℝ) y ek • W1p.value w y) =
      ∫ y in (Ω : Set E3), lineDeriv ℝ (ψ : E3 → ℝ) y ek * W1p.value w y :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by rw [smul_eq_mul]
  linarith

private lemma setIntegral_testFunctionTuple_ibp {Ω : Opens E3}
    (φ : Fin 3 → 𝓓(Ω, ℝ)) (θ : 𝓓(Ω, ℝ)) :
    -(∫ x in (Ω : Set E3),
      ⟪∑ j : Fin 3, (φ j : E3 → ℝ) x • EuclideanSpace.single j (1 : ℝ),
        _root_.gradient (θ : E3 → ℝ) x⟫_ℝ) =
      ∫ x in (Ω : Set E3),
        (θ : E3 → ℝ) x * (∑ j : Fin 3, _root_.gradient (φ j : E3 → ℝ) x j) := by
  have hpoint : ∀ x : E3,
      ⟪∑ j : Fin 3, (φ j : E3 → ℝ) x • EuclideanSpace.single j (1 : ℝ),
        _root_.gradient (θ : E3 → ℝ) x⟫_ℝ =
        ∑ j : Fin 3, lineDeriv ℝ (θ : E3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
          (φ j : E3 → ℝ) x := fun x ↦ by
    have hθ_d : DifferentiableAt ℝ (θ : E3 → ℝ) x := θ.contDiff.differentiable (by simp) x
    simp only [sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm _ (EuclideanSpace.single j (1 : ℝ)), inner_gradient_left,
      ← hθ_d.lineDeriv_eq_fderiv, mul_comm]
  have hint_j : ∀ j : Fin 3, Integrable
      (fun x ↦ lineDeriv ℝ (θ : E3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
        (φ j : E3 → ℝ) x) (volume.restrict (Ω : Set E3)) := fun j ↦ by
    have hloc := (hasWeakFDerivOn_testFunction (μ := volume) (φ j)).locallyIntegrableOn
    simpa only [IntegrableOn, smul_eq_mul] using
      (integrable_lineDeriv_smul_of_locallyIntegrableOn hloc θ
        (EuclideanSpace.single j (1 : ℝ))).integrableOn
  have hint_div_j : ∀ j : Fin 3, Integrable
      (fun x ↦ (θ : E3 → ℝ) x * _root_.gradient (φ j : E3 → ℝ) x j)
      (volume.restrict (Ω : Set E3)) := fun j ↦ by
    have hloc : LocallyIntegrableOn (fun x ↦ _root_.gradient (φ j : E3 → ℝ) x j) Ω volume :=
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp
        (ContDiff.continuous_gradient (φ j).contDiff (by simp))
        ).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    simpa only [IntegrableOn, smul_eq_mul] using (θ.integrable_smul hloc).integrableOn
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j, ← Finset.sum_neg_distrib]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_div_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let ej : E3 := EuclideanSpace.single j (1 : ℝ)
  have hibp := ((hasWeakFDerivOn_testFunction (μ := volume) (φ j)).hasWeakLineDerivOn ej
    ).integral_lineDeriv_smul_eq_neg_integral_smul θ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul θ ej,
    ← setIntegral_smul_eq_integral_smul θ] at hibp
  have h1 : (∫ x in (Ω : Set E3), lineDeriv ℝ (θ : E3 → ℝ) x ej • (φ j : E3 → ℝ) x) =
      ∫ x in (Ω : Set E3), lineDeriv ℝ (θ : E3 → ℝ) x ej * (φ j : E3 → ℝ) x :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by rw [smul_eq_mul]
  have h2 : (∫ x in (Ω : Set E3),
      (θ : E3 → ℝ) x • innerSL ℝ (_root_.gradient (φ j : E3 → ℝ) x) ej) =
      ∫ x in (Ω : Set E3), (θ : E3 → ℝ) x * _root_.gradient (φ j : E3 → ℝ) x j :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by
      rw [innerSL_apply_apply, inner_single_right_euclid3, smul_eq_mul]
  linarith

private lemma piolaPushforward_div_ae_ofTestFunction (Φ Ψ : E3 → E3)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨ_maps : MapsTo Ψ U V)
    (hΨΦ : LeftInvOn Ψ Φ V) (hΦΨ : LeftInvOn Φ Ψ U)
    {LΦ : ℝ} (hLΦ : ∀ y ∈ (V : Set E3), ‖fderiv ℝ Φ y‖ ≤ LΦ)
    {cΦ : ℝ} (hcΦ_pos : 0 < cΦ) (hcΦ : ∀ y ∈ (V : Set E3), cΦ ≤ |(fderiv ℝ Φ y).det|)
    (hΦ_det_pos : ∀ y ∈ (V : Set E3), 0 < (fderiv ℝ Φ y).det)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hM_bdd : ∀ y ∈ (V : Set E3), ∀ i j : Fin 3,
      |piolaMatrix Φ Ψ y i j| ≤ B₀ ∧ ‖fderiv ℝ (fun z ↦ piolaMatrix Φ Ψ z i j) y‖ ≤ B₁)
    (φ : Fin 3 → 𝓓(U, ℝ)) :
    let u : Fin 3 → W1p0 volume U (ENNReal.ofReal q) := fun j ↦
      ⟨W1p.ofTestFunctionₗ volume U (ENNReal.ofReal q) (φ j),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ j)⟩
    ∀ᵐ y ∂volume.restrict V,
      (∑ i : Fin 3,
        W1p.gradient
          (piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
            hB₀ hB₁ hM_bdd u i : W1p volume V (ENNReal.ofReal q)) y i) =
      (fderiv ℝ Φ y).det * (∑ j : Fin 3, _root_.gradient (φ j : E3 → ℝ) (Φ y) j) := by
  intro u
  let pq := ENNReal.ofReal q
  let w := piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
    hB₀ hB₁ hM_bdd u
  let divW : E3 → ℝ := fun y ↦ ∑ i : Fin 3, W1p.gradient (w i : W1p volume V pq) y i
  let divU : E3 → ℝ := fun x ↦ ∑ j : Fin 3, _root_.gradient (φ j : E3 → ℝ) x j
  let rhs : E3 → ℝ := fun y ↦ (fderiv ℝ Φ y).det * divU (Φ y)
  have hmΦ : AEMeasurable Φ (volume.restrict (V : Set E3)) :=
    (hΦ_cd.differentiableOn (by simp)).continuousOn.aemeasurable V.isOpen.measurableSet
  have hacΦ : Measure.AbsolutelyContinuous ((volume.restrict V).map Φ) (volume.restrict U) :=
    Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume V.isOpen
        (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps hcΦ_pos hcΦ)
  have hw_val : ∀ i : Fin 3, ∀ᵐ y ∂volume.restrict V,
      W1p.value (w i : W1p volume V pq) y =
        ∑ j : Fin 3, piolaMatrix Φ Ψ y i j * (φ j : E3 → ℝ) (Φ y) := fun i ↦ by
    have hφ_pull : ∀ j : Fin 3, ∀ᵐ y ∂volume.restrict V,
        W1p.value (u j : W1p volume U pq) (Φ y) = (φ j : E3 → ℝ) (Φ y) := fun j ↦
      ae_comp_of_map_absolutelyContinuous hmΦ hacΦ
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := pq) (φ j))
    filter_upwards [piolaPushforward_value_ae Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ
        hcΦ_pos hcΦ hB₀ hB₁ hM_bdd u i, eventually_all.mpr hφ_pull] with y hy hpull
    simpa only [hpull] using hy
  have hloc_i : ∀ i : Fin 3,
      LocallyIntegrableOn (fun y ↦ W1p.gradient (w i : W1p volume V pq) y i) V volume := fun i ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).locallyIntegrableOn_comp
      (Lp.locallyIntegrableOn (W1p.gradient (w i : W1p volume V pq)) Fact.out)
  have hdivW_loc : LocallyIntegrableOn divW V volume :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦ hloc_i i
  have hrhs_cont : ContinuousOn rhs V := by
    have hdet_c : ContinuousOn (fun y ↦ (fderiv ℝ Φ y).det) V :=
      contDiff_det_euclid3.continuous.comp_continuousOn
        (hΦ_cd.continuousOn_fderiv_of_isOpen V.isOpen (by simp))
    have hc_j : ∀ j : Fin 3, Continuous (fun x ↦ _root_.gradient (φ j : E3 → ℝ) x j) := fun j ↦
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp
        (ContDiff.continuous_gradient (φ j).contDiff (by simp))
    have hdivU_eq : divU = fun x ↦ (_root_.gradient (φ 0 : E3 → ℝ) x 0 +
        _root_.gradient (φ 1 : E3 → ℝ) x 1) + _root_.gradient (φ 2 : E3 → ℝ) x 2 :=
      funext fun x ↦ by simp only [divU, Fin.sum_univ_three]
    have hdivU_c : Continuous divU := by
      rw [hdivU_eq]; exact ((hc_j 0).add (hc_j 1)).add (hc_j 2)
    exact hdet_c.mul (hdivU_c.comp_continuousOn hΦ_cd.continuousOn)
  have hdiff_loc : LocallyIntegrableOn (fun y ↦ divW y - rhs y) V volume :=
    hdivW_loc.sub (hrhs_cont.locallyIntegrableOn V.isOpen.measurableSet)
  have hae_zero : ∀ᵐ y ∂volume.restrict V, divW y - rhs y = 0 := by
    rw [ae_restrict_iff' V.isOpen.measurableSet]
    refine V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg hgc hgs ↦ ?_
    let ψ : 𝓓(V, ℝ) := ⟨g, hg, hgc, hgs⟩
    let θ : 𝓓(U, ℝ) := pushforwardTestFunction hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ
    change (∫ y, (ψ : E3 → ℝ) y • (divW y - rhs y)) = 0
    rw [← setIntegral_smul_eq_integral_smul ψ]
    have hint_divW : IntegrableOn (fun y ↦ (ψ : E3 → ℝ) y * divW y) V volume := by
      simpa only [smul_eq_mul] using (ψ.integrable_smul hdivW_loc).integrableOn
    have hint_rhs : IntegrableOn (fun y ↦ (ψ : E3 → ℝ) y * rhs y) V volume := by
      simpa only [smul_eq_mul] using
        (ψ.integrable_smul (hrhs_cont.locallyIntegrableOn V.isOpen.measurableSet)).integrableOn
    have hsub_int : (∫ y in (V : Set E3), (ψ : E3 → ℝ) y • (divW y - rhs y)) =
        (∫ y in (V : Set E3), (ψ : E3 → ℝ) y * divW y) -
        (∫ y in (V : Set E3), (ψ : E3 → ℝ) y * rhs y) := by
      simp_rw [smul_eq_mul, mul_sub]; exact integral_sub hint_divW hint_rhs
    rw [hsub_int, sub_eq_zero]
    let uTilde : E3 → E3 := fun x ↦
      ∑ j : Fin 3, (φ j : E3 → ℝ) x • EuclideanSpace.single j (1 : ℝ)
    have hΦ_fw : ∀ y ∈ (V : Set E3), HasFDerivWithinAt Φ (fderiv ℝ Φ y) V y := fun y hy ↦
      ((hΦ_cd.differentiableOn (by simp) y hy).differentiableAt
        (V.isOpen.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
    have hU_eq : Φ '' (V : Set E3) = (U : Set E3) :=
      Subset.antisymm hΦ_maps.image_subset fun x hx ↦ ⟨Ψ x, hΨ_maps hx, hΦΨ hx⟩
    have hLHS : (∫ y in (V : Set E3), (ψ : E3 → ℝ) y * divW y) =
        -∫ y in (V : Set E3),
          |(fderiv ℝ Φ y).det| • ⟪uTilde (Φ y), _root_.gradient (θ : E3 → ℝ) (Φ y)⟫_ℝ := by
      have hsum1 : (∫ y in (V : Set E3), (ψ : E3 → ℝ) y * divW y) =
          ∑ i : Fin 3, ∫ y in (V : Set E3),
            (ψ : E3 → ℝ) y * W1p.gradient (w i : W1p volume V pq) y i := by
        simp_rw [divW, Finset.mul_sum]
        refine integral_finsetSum Finset.univ fun i _ ↦ ?_
        simpa only [IntegrableOn, smul_eq_mul] using (ψ.integrable_smul (hloc_i i)).integrableOn
      rw [hsum1]
      simp_rw [setIntegral_w1p_grad_coord_testFunction _ ψ, Finset.sum_neg_distrib]
      congr 1
      have hint_i : ∀ i : Fin 3, Integrable
          (fun y ↦ lineDeriv ℝ (ψ : E3 → ℝ) y (EuclideanSpace.single i (1 : ℝ)) *
            W1p.value (w i : W1p volume V pq) y) (volume.restrict (V : Set E3)) := fun i ↦ by
        have hloc := (W1p.hasWeakFDerivOn (w i : W1p volume V pq)).locallyIntegrableOn
        simpa only [IntegrableOn, smul_eq_mul] using
          (integrable_lineDeriv_smul_of_locallyIntegrableOn hloc ψ
            (EuclideanSpace.single i (1 : ℝ))).integrableOn
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      refine integral_congr_ae ?_
      filter_upwards [eventually_all.mpr hw_val, ae_restrict_mem V.isOpen.measurableSet]
        with y hy_val hyV
      have hψ_diff : DifferentiableAt ℝ (ψ : E3 → ℝ) y := ψ.contDiff.differentiable (by simp) y
      have hline : ∀ i : Fin 3,
          lineDeriv ℝ (ψ : E3 → ℝ) y (EuclideanSpace.single i (1 : ℝ)) =
            _root_.gradient (ψ : E3 → ℝ) y i := fun i ↦ by
        rw [hψ_diff.lineDeriv_eq_fderiv, ← inner_gradient_left, inner_single_right_euclid3]
      simp_rw [hy_val, hline]
      have hvec : (∑ i : Fin 3, _root_.gradient (ψ : E3 → ℝ) y i *
            ∑ j : Fin 3, piolaMatrix Φ Ψ y i j * (φ j : E3 → ℝ) (Φ y)) =
          (fderiv ℝ Φ y).det *
            ⟪fderiv ℝ Ψ (Φ y) (uTilde (Φ y)), _root_.gradient (ψ : E3 → ℝ) y⟫_ℝ := by
        have hlin_u : fderiv ℝ Ψ (Φ y) (uTilde (Φ y)) =
            ∑ j : Fin 3,
              (φ j : E3 → ℝ) (Φ y) • fderiv ℝ Ψ (Φ y) (EuclideanSpace.single j (1 : ℝ)) := by
          simp only [uTilde, map_sum, map_smul]
        have hsum_coord : ∀ (g : Fin 3 → E3) (i : Fin 3),
            (∑ j : Fin 3, g j) i = ∑ j : Fin 3, g j i := fun g i ↦ by
          simp only [Fin.sum_univ_three, PiLp.add_apply]
        rw [hlin_u, PiLp.inner_apply]
        simp only [hsum_coord, PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
          piolaMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvec, abs_of_pos (hΦ_det_pos y hyV), smul_eq_mul]
      congr 1
      rw [real_inner_comm, inner_gradient_left]
      have hfθ := fderiv_pushforwardTestFunction_of_mem hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ (hΦ_maps hyV)
      have happ : fderiv ℝ (θ : E3 → ℝ) (Φ y) (uTilde (Φ y)) =
          fderiv ℝ (ψ : E3 → ℝ) y (fderiv ℝ Ψ (Φ y) (uTilde (Φ y))) := by
        rw [hfθ, ContinuousLinearMap.comp_apply, hΨΦ hyV]
      rw [← happ, ← inner_gradient_left, real_inner_comm]
    have hcov1 : (∫ y in (V : Set E3),
          |(fderiv ℝ Φ y).det| • ⟪uTilde (Φ y), _root_.gradient (θ : E3 → ℝ) (Φ y)⟫_ℝ) =
        ∫ x in (U : Set E3), ⟪uTilde x, _root_.gradient (θ : E3 → ℝ) x⟫_ℝ := by
      rw [← hU_eq, integral_image_eq_integral_abs_det_fderiv_smul volume V.isOpen.measurableSet
        hΦ_fw hΦ_inj]
    have hibp_U : -(∫ x in (U : Set E3), ⟪uTilde x, _root_.gradient (θ : E3 → ℝ) x⟫_ℝ) =
        ∫ x in (U : Set E3), (θ : E3 → ℝ) x * divU x :=
      setIntegral_testFunctionTuple_ibp φ θ
    have hcov2 : (∫ x in (U : Set E3), (θ : E3 → ℝ) x * divU x) =
        ∫ y in (V : Set E3), (ψ : E3 → ℝ) y * rhs y := by
      rw [← hU_eq, integral_image_eq_integral_abs_det_fderiv_smul volume V.isOpen.measurableSet
        hΦ_fw hΦ_inj]
      refine setIntegral_congr_fun V.isOpen.measurableSet fun y hyV ↦ ?_
      have hθ_Φy : (θ : E3 → ℝ) (Φ y) = (ψ : E3 → ℝ) y := by
        rw [pushforwardTestFunction_apply_of_mem hΦ_cd hΦ_maps hΨ_cd hΦΨ ψ (hΦ_maps hyV),
          hΨΦ hyV]
      rw [abs_of_pos (hΦ_det_pos y hyV), hθ_Φy, smul_eq_mul]; dsimp only [rhs]; ring
    rw [hLHS, hcov1, hibp_U, hcov2]
  filter_upwards [hae_zero] with y hy using sub_eq_zero.mp hy

private lemma w1p0_forall_of_isClosed [Fact (1 ≤ ENNReal.ofReal q)] {Ω : Opens E3}
    {P : W1p0 volume Ω (ENNReal.ofReal q) → Prop}
    (hP : IsClosed {w : W1p0 volume Ω (ENNReal.ofReal q) | P w})
    (htest : ∀ φ : 𝓓(Ω, ℝ),
      P ⟨W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal q) φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩)
    (w : W1p0 volume Ω (ENNReal.ofReal q)) : P w := by
  obtain ⟨S, hS_closed, hS_eq⟩ := isClosed_induced_iff.mp hP
  have hw : (w : W1p volume Ω (ENNReal.ofReal q)) ∈ S :=
    w1p0Submodule_subset_of_isClosed hS_closed
      (fun φ ↦ by
        have hmem : (⟨W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal q) φ,
            W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
              W1p0 volume Ω (ENNReal.ofReal q)) ∈ Subtype.val ⁻¹' S := by
          rw [hS_eq]; exact htest φ
        exact hmem)
      w.2
  have hw' : w ∈ Subtype.val ⁻¹' S := hw
  rwa [hS_eq] at hw'

private def divW1p0L [Fact (1 ≤ ENNReal.ofReal q)] (Ω : Opens E3) :
    (Fin 3 → W1p0 volume Ω (ENNReal.ofReal q)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set E3)) :=
  ∑ k : Fin 3,
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).compLpL (ENNReal.ofReal q)
      (volume.restrict (Ω : Set E3))).comp
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := ENNReal.ofReal q)).comp
        ((w1p0Submodule volume Ω (ENNReal.ofReal q)).toSubmodule.subtypeL.comp
          (ContinuousLinearMap.proj k)))

private lemma divW1p0L_ae [Fact (1 ≤ ENNReal.ofReal q)] (Ω : Opens E3)
    (v : Fin 3 → W1p0 volume Ω (ENNReal.ofReal q)) :
    divW1p0L Ω v =ᵐ[volume.restrict (Ω : Set E3)]
      fun z ↦ ∑ k : Fin 3, W1p.gradient (v k : W1p volume Ω (ENNReal.ofReal q)) z k := by
  let pq := ENNReal.ofReal q
  let fk : Fin 3 → Lp ℝ pq (volume.restrict (Ω : Set E3)) := fun k ↦
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).compLpL pq (volume.restrict (Ω : Set E3)))
      (W1p.gradient (v k : W1p volume Ω pq))
  have hdiv_eq : divW1p0L Ω v = ∑ k : Fin 3, fk k := by
    simp only [divW1p0L, fk, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, W1p.gradientL_apply]
    rfl
  have hfk : ∀ k : Fin 3, fk k =ᵐ[volume.restrict (Ω : Set E3)]
      fun z ↦ W1p.gradient (v k : W1p volume Ω pq) z k := fun k ↦
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).coeFn_compLpL (W1p.gradient (v k : W1p volume Ω pq))
  rw [hdiv_eq]
  have hsum_fn : (∑ k : Fin 3, fk k) =ᵐ[volume.restrict (Ω : Set E3)]
      fun z ↦ ∑ k : Fin 3, fk k z := by
    simp only [Fin.sum_univ_three]
    filter_upwards [Lp.coeFn_add (fk 0 + fk 1) (fk 2), Lp.coeFn_add (fk 0) (fk 1)] with z h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply]
  filter_upwards [hsum_fn, eventually_all.mpr hfk] with z hz hk
  simpa only [fk, hk] using hz

/-- **Weak divergence intertwining of `piolaPushforward`.** For every
$u \in (W^{1, q}_0(U))^3$, almost everywhere on $V$ the weak divergence of $\mathcal{P} u$ equals
$(\det D\Phi(y)) \, (\mathrm{div}\, u)(\Phi(y))$. -/
theorem piolaPushforward_div_ae
    (Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hΦ_cd : ContDiffOn ℝ ∞ Φ V) (hΦ_inj : InjOn Φ V) (hΦ_maps : MapsTo Φ V U)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ U) (hΨ_maps : MapsTo Ψ U V)
    (hΨΦ : LeftInvOn Ψ Φ V) (hΦΨ : LeftInvOn Φ Ψ U)
    {LΦ : ℝ} (hLΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ Φ y‖ ≤ LΦ)
    {cΦ : ℝ} (hcΦ_pos : 0 < cΦ)
    (hcΦ : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), cΦ ≤ |(fderiv ℝ Φ y).det|)
    (hΦ_det_pos : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), 0 < (fderiv ℝ Φ y).det)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hM_bdd : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin 3))), ∀ i j : Fin 3,
      |piolaMatrix Φ Ψ y i j| ≤ B₀ ∧ ‖fderiv ℝ (fun z ↦ piolaMatrix Φ Ψ z i j) y‖ ≤ B₁)
    (u : Fin 3 → W1p0 volume U (ENNReal.ofReal q)) :
    ∀ᵐ y ∂volume.restrict V,
      (∑ i : Fin 3,
        W1p.gradient
          (piolaPushforward Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ hcΦ_pos hcΦ
            hB₀ hB₁ hM_bdd u i : W1p volume V (ENNReal.ofReal q)) y i) =
      (fderiv ℝ Φ y).det *
        (∑ j : Fin 3,
          W1p.gradient (u j : W1p volume U (ENNReal.ofReal q)) (Φ y) j) := by
  let pq := ENNReal.ofReal q
  let P_op := piolaPushforward (q := q) Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps hΨΦ hLΦ
    hcΦ_pos hcΦ hB₀ hB₁ hM_bdd
  let L₁ := (divW1p0L (q := q) V).comp P_op
  let divUL := divW1p0L (q := q) U
  have hmΦ : AEMeasurable Φ (volume.restrict (V : Set E3)) :=
    (hΦ_cd.differentiableOn (by simp)).continuousOn.aemeasurable V.isOpen.measurableSet
  have hmapΦ := map_restrict_le_smul_restrict_of_differentiableOn (μ := volume) V.isOpen
    (hΦ_cd.differentiableOn (by simp)) hΦ_inj hΦ_maps hcΦ_pos hcΦ
  have hacΦ := Measure.absolutelyContinuous_of_le_smul hmapΦ
  let Ddet : ℝ := 6 * max 1 LΦ ^ 3
  have hDdet_nn : 0 ≤ Ddet := by positivity
  have hdet_le : ∀ y ∈ (V : Set E3), |(fderiv ℝ Φ y).det| ≤ Ddet := fun y hy ↦
    (abs_det_clm_le (fderiv ℝ Φ y)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((hLΦ y hy).trans (le_max_right 1 LΦ)) 3) (by norm_num))
  have hdet_meas : AEStronglyMeasurable (fun y ↦ (fderiv ℝ Φ y).det)
      (volume.restrict (V : Set E3)) :=
    (contDiff_det_euclid3.continuous.comp_continuousOn
      (hΦ_cd.continuousOn_fderiv_of_isOpen V.isOpen (by simp))).aestronglyMeasurable
      V.isOpen.measurableSet
  have hpull_memLp : ∀ f : Lp ℝ pq (volume.restrict (U : Set E3)),
      MemLp (fun y ↦ (fderiv ℝ Φ y).det * f (Φ y)) pq (volume.restrict (V : Set E3)) := fun f ↦ by
    have hfΦ_meas : AEStronglyMeasurable (fun y ↦ f (Φ y)) (volume.restrict (V : Set E3)) :=
      (Lp.aestronglyMeasurable f).comp_aemeasurable_of_map_absolutelyContinuous hmΦ hacΦ
    have hfΦ_mem : MemLp (fun y ↦ f (Φ y)) pq (volume.restrict (V : Set E3)) :=
      (eLpNorm_comp_le_of_map_le_smul (g := (f : E3 → ℝ)) hmΦ hmapΦ pq).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hcΦ_pos).ne')) (Lp.eLpNorm_lt_top f))
    refine MemLp.of_le (hfΦ_mem.const_mul Ddet) (hdet_meas.mul hfΦ_meas) ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hDdet_nn]
    exact mul_le_mul_of_nonneg_right (hdet_le y hy) (abs_nonneg _)
  let Cpull : ℝ := Ddet * (((ENNReal.ofReal cΦ)⁻¹ ^ (1 / pq).toReal).toReal)
  let pullDetL : Lp ℝ pq (volume.restrict (U : Set E3)) →L[ℝ]
      Lp ℝ pq (volume.restrict (V : Set E3)) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hpull_memLp f).toLp _
        map_add' := fun f g ↦ by
          rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
          filter_upwards [ae_comp_of_map_absolutelyContinuous hmΦ hacΦ (Lp.coeFn_add f g)]
            with y hy
          simp only [hy, Pi.add_apply, mul_add]
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
          filter_upwards [ae_comp_of_map_absolutelyContinuous hmΦ hacΦ (Lp.coeFn_smul c f)]
            with y hy
          simp only [hy, Pi.smul_apply, smul_eq_mul]; ring }
      Cpull fun f ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
        have hfΦ_meas : AEStronglyMeasurable (fun y ↦ f (Φ y)) (volume.restrict (V : Set E3)) :=
          (Lp.aestronglyMeasurable f).comp_aemeasurable_of_map_absolutelyContinuous hmΦ hacΦ
        have he1 : eLpNorm (fun y ↦ (fderiv ℝ Φ y).det * f (Φ y)) pq (volume.restrict V) ≤
            ENNReal.ofReal Ddet *
              ((ENNReal.ofReal cΦ)⁻¹ ^ (1 / pq).toReal * eLpNorm f pq (volume.restrict U)) := by
          calc eLpNorm (fun y ↦ (fderiv ℝ Φ y).det * f (Φ y)) pq (volume.restrict V)
              ≤ ENNReal.ofReal Ddet * eLpNorm (fun y ↦ f (Φ y)) pq (volume.restrict V) := by
                refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hdet_meas.mul hfΦ_meas) ?_ pq
                filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
                dsimp only [Pi.mul_apply]
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hdet_le y hy) (abs_nonneg _)
            _ ≤ ENNReal.ofReal Ddet * ((ENNReal.ofReal cΦ)⁻¹ ^ (1 / pq).toReal *
                  eLpNorm f pq (volume.restrict U)) := by
                gcongr
                exact eLpNorm_comp_le_of_map_le_smul (g := (f : E3 → ℝ)) hmΦ hmapΦ pq
        have hfin : ENNReal.ofReal Ddet *
            ((ENNReal.ofReal cΦ)⁻¹ ^ (1 / pq).toReal * eLpNorm f pq (volume.restrict U)) ≠ ⊤ :=
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
              (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hcΦ_pos).ne'))
              (Lp.eLpNorm_lt_top f))).ne
        refine (ENNReal.toReal_mono hfin he1).trans ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hDdet_nn,
          ← Lp.norm_def, ← mul_assoc]
  let L₂ := pullDetL.comp divUL
  have hL₁_ae : ∀ v : Fin 3 → W1p0 volume U pq, L₁ v =ᵐ[volume.restrict (V : Set E3)]
      fun y ↦ ∑ i : Fin 3, W1p.gradient (P_op v i : W1p volume V pq) y i :=
    fun v ↦ divW1p0L_ae V (P_op v)
  have hL₂_ae : ∀ v : Fin 3 → W1p0 volume U pq, L₂ v =ᵐ[volume.restrict (V : Set E3)]
      fun y ↦ (fderiv ℝ Φ y).det *
        (∑ j : Fin 3, W1p.gradient (v j : W1p volume U pq) (Φ y) j) := fun v ↦ by
    filter_upwards [(hpull_memLp (divUL v)).coeFn_toLp,
      ae_comp_of_map_absolutelyContinuous hmΦ hacΦ (divW1p0L_ae U v)] with y h1 h2
    change pullDetL (divUL v) y = _
    rw [show pullDetL (divUL v) = (hpull_memLp (divUL v)).toLp _ from rfl, h1, h2]
  have hsingle_eq : ∀ (j₀ : Fin 3) (w₀ : W1p0 volume U pq),
      L₁ (Pi.single j₀ w₀) = L₂ (Pi.single j₀ w₀) := fun j₀ ↦ by
    have hcont_single : Continuous (fun w₀ : W1p0 volume U pq ↦
        (Pi.single j₀ w₀ : Fin 3 → W1p0 volume U pq)) := by
      classical
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = j₀
      · subst hj; simpa only [Pi.single_eq_same] using continuous_id'
      · simpa only [Pi.single_eq_of_ne hj] using continuous_const
    refine w1p0_forall_of_isClosed
      (isClosed_eq (L₁.continuous.comp hcont_single) (L₂.continuous.comp hcont_single))
      (fun φ₀ ↦ ?_)
    classical
    let φ : Fin 3 → 𝓓(U, ℝ) := Pi.single j₀ φ₀
    let uφ : Fin 3 → W1p0 volume U pq := fun j ↦
      ⟨W1p.ofTestFunctionₗ volume U pq (φ j), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ j)⟩
    have huφ_eq : uφ = Pi.single j₀
        ⟨W1p.ofTestFunctionₗ volume U pq φ₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₀⟩ := by
      ext j : 1
      apply Subtype.ext
      by_cases hj : j = j₀
      · subst hj; simp only [uφ, φ, Pi.single_eq_same]
      · simp only [uφ, φ, Pi.single_eq_of_ne hj, ZeroMemClass.coe_zero]
        exact (W1p.ofTestFunctionₗ volume U pq).map_zero
    have huφ_L_eq : L₁ uφ = L₂ uφ := by
      apply Lp.ext
      have hgrad_φ : ∀ j : Fin 3, ∀ᵐ y ∂volume.restrict V,
          W1p.gradient (uφ j : W1p volume U pq) (Φ y) j =
            _root_.gradient (φ j : E3 → ℝ) (Φ y) j := fun j ↦ by
        have hg_ae : W1p.gradient (uφ j : W1p volume U pq) =ᵐ[volume.restrict (U : Set E3)]
            _root_.gradient (φ j : E3 → ℝ) := by
          change W1p.gradient (W1p.ofTestFunctionₗ volume U pq (φ j)) =ᵐ[volume.restrict U] _
          rw [W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) pq (φ j)
        filter_upwards [ae_comp_of_map_absolutelyContinuous hmΦ hacΦ hg_ae] with y hy
        rw [hy]
      filter_upwards [hL₁_ae uφ, hL₂_ae uφ,
        piolaPushforward_div_ae_ofTestFunction (q := q) Φ Ψ hΦ_cd hΦ_inj hΦ_maps hΨ_cd hΨ_maps
          hΨΦ hΦΨ hLΦ hcΦ_pos hcΦ hΦ_det_pos hB₀ hB₁ hM_bdd φ,
        eventually_all.mpr hgrad_φ] with y h1 h2 hdiv hgr
      have hrhs : (fderiv ℝ Φ y).det * (∑ j : Fin 3, _root_.gradient (φ j : E3 → ℝ) (Φ y) j) =
          (fderiv ℝ Φ y).det * (∑ j : Fin 3, W1p.gradient (uφ j : W1p volume U pq) (Φ y) j) := by
        simp only [hgr]
      exact h1.trans (hdiv.trans (hrhs.trans h2.symm))
    exact (congrArg L₁ huφ_eq.symm).trans (huφ_L_eq.trans (congrArg L₂ huφ_eq))
  have hL_eq : L₁ u = L₂ u := by
    classical
    have hu_sum : (∑ j₀ : Fin 3, Pi.single j₀ (u j₀)) = u := Finset.univ_sum_single u
    calc L₁ u = L₁ (∑ j₀ : Fin 3, Pi.single j₀ (u j₀)) := congrArg L₁ hu_sum.symm
      _ = ∑ j₀ : Fin 3, L₁ (Pi.single j₀ (u j₀)) := map_sum L₁ _ _
      _ = ∑ j₀ : Fin 3, L₂ (Pi.single j₀ (u j₀)) :=
          Finset.sum_congr rfl fun j₀ _ ↦ hsingle_eq j₀ (u j₀)
      _ = L₂ (∑ j₀ : Fin 3, Pi.single j₀ (u j₀)) := (map_sum L₂ _ _).symm
      _ = L₂ u := congrArg L₂ hu_sum
  filter_upwards [hL₁_ae u, hL₂_ae u, Lp.ext_iff.mp hL_eq] with y h1 h2 heq
  exact h1.symm.trans (heq.trans h2)

end DivergenceIntertwining

end PiolaPushforward

end AnnularBogovskii
