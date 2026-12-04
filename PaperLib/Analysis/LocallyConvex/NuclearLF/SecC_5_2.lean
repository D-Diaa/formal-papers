/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_2.Basic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_2.Grothendieck
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_2.WeakHolomorphy
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.UniformSpace.Pi

/-!
# Holomorphic Vector-Valued Functions on Locally Convex Spaces

This module provides the unified public interface for holomorphic functions taking values in
Hausdorff locally convex complex topological vector spaces, assembling the core definitions,
weak-holomorphy characterizations, Grothendieck's holomorphy theorem on quasi-complete spaces,
Dunford's theorem on complex Banach spaces, and concrete non-vacuity and sharpness witnesses.

## Main declarations

### Definitions and Pettis contour integrals (`SecC_5_2.Basic`)
- `LocallyConvex.evalDual`, `LocallyConvex.evalDual_injective`: canonical linear embedding
  `E →ₗ[ℂ] (StrongDual ℂ E →ₗ[ℂ] ℂ)` and its injectivity on Hausdorff locally convex spaces.
- `LocallyConvex.IsWeaklyContinuousOn`, `LocallyConvex.IsWeaklyContDiffOn`,
  `LocallyConvex.IsWeaklyHolomorphicOn`: weak continuity (equivalent to continuity into
  `WeakSpace ℂ E`), weak `C^k` differentiability, and weak holomorphy.
- `LocallyConvex.HasComplexDerivAt`, `LocallyConvex.IsComplexDifferentiableOn`: strong complex
  differentiability in a general complex TVS, agreeing with `HasDerivAt` and `DifferentiableOn ℂ`
  on complex normed spaces.
- `LocallyConvex.IsPositivelyOrientedJordanContour`, `LocallyConvex.pettisContourIntegral`,
  `LocallyConvex.pettisCauchyIntegral`: positively oriented simple closed piecewise-`C¹` contours
  and Pettis contour/Cauchy integrals into `(StrongDual ℂ E) →ₗ[ℂ] ℂ`.
- `LocallyConvex.convenientSpace_of_quasiCompleteSpace`,
  `LocallyConvex.completeSpace_diskSpan_of_quasiCompleteSpace`: complex Banach disk structure on
  the span of a closed bounded `ℂ`-balanced convex disk in a quasi-complete locally convex space.

### Weak holomorphy characterizations (`SecC_5_2.WeakHolomorphy`)
- `LocallyConvex.isWeaklyHolomorphicOn_tfae`: without quasi-completeness, weak holomorphy on an
  open set `Ω ⊆ ℂ` is equivalent to weak continuity plus vanishing Pettis contour integrals over
  positively oriented Jordan contours in `Ω`, and to weak continuity plus the order-0 Pettis
  Cauchy integral formula in `(E')*`.
- `LocallyConvex.pettisCauchyIntegral_eq_weakIteratedDeriv`: all-order Pettis Cauchy integral
  formula in `(E')*` for weakly holomorphic functions.

### Grothendieck's holomorphy theorem (`SecC_5_2.Grothendieck`)
- `LocallyConvex.IsWeaklyHolomorphicOn.continuousOn`: weak holomorphy on an open set `Ω ⊆ ℂ`
  implies continuity into `E` without requiring quasi-completeness.
- `LocallyConvex.grothendieck_holomorphy_tfae`: for a quasi-complete Hausdorff locally convex
  complex TVS `E` and open `Ω ⊆ ℂ`, weak holomorphy, strong complex differentiability, continuity
  with all-order Pettis Cauchy integrals landing in `E`, and local uniform Taylor series
  convergence on every closed disc `closedBall z₀ r ⊆ Ω` are pairwise equivalent.
- `LocallyConvex.IsWeaklyHolomorphicOn.isComplexDifferentiableOn_iteratedDeriv`: every iterated
  complex derivative `complexIteratedDeriv k f` is strongly complex-differentiable on `Ω` and
  satisfies `φ (complexIteratedDeriv k f z) = iteratedDeriv k (fun w ↦ φ (f w)) z`.
- `LocallyConvex.isWeaklyHolomorphicOn_iff_differentiableOn_banach`: specialization to complex
  Banach spaces (Dunford's theorem).

### Non-vacuity and sharpness witnesses
- `LocallyConvex.isWeaklyHolomorphicOn_euclideanSpace_quad` and
  `LocallyConvex.hasComplexDerivAt_euclideanSpace_quad`: concrete finite-dimensional Banach space
  witness on `EuclideanSpace ℂ (Fin 2)`.
- `LocallyConvex.isComplexDifferentiableOn_piNat_pow` and
  `LocallyConvex.isWeaklyHolomorphicOn_piNat_pow`: concrete infinite-dimensional non-normable
  Fréchet space witness on `ℕ → ℂ` (equipped with the product topology, which is complete,
  quasi-complete, Hausdorff, and locally convex).
- `LocallyConvex.isWeaklyContDiffOn_conj_and_not_isWeaklyHolomorphicOn`: sharpness witness
  showing complex conjugation is weakly `C^k` for every `k : ℕ` and continuous, yet neither
  weakly holomorphic nor strongly complex-differentiable.
-/

@[expose] public section

open Complex Filter Metric Set Topology

namespace LocallyConvex

/-! ### Convenient equivalence corollaries -/

/-- On a quasi-complete Hausdorff locally convex complex TVS `E`, a function `f : ℂ → E` is
weakly holomorphic on an open set `Ω ⊆ ℂ` if and only if it is strongly complex-differentiable
on `Ω`. -/
theorem isWeaklyHolomorphicOn_iff_isComplexDifferentiableOn {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsWeaklyHolomorphicOn f Ω ↔ IsComplexDifferentiableOn f Ω :=
  (grothendieck_holomorphy_tfae hΩ).out 1 2

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Concrete finite-dimensional Banach witness: `z ↦ (z, z²)` in `EuclideanSpace ℂ (Fin 2)` has
strong complex derivative `(1, 2z)` at every `z : ℂ`. -/
theorem hasComplexDerivAt_euclideanSpace_quad (z : ℂ) :
    HasComplexDerivAt (fun w : ℂ ↦ WithLp.toLp (2 : ENNReal) ![w, w ^ 2])
      (WithLp.toLp (2 : ENNReal) ![(1 : ℂ), 2 * z]) z := by
  rw [hasComplexDerivAt_iff_hasDerivAt]
  have hpi : HasDerivAt (fun w : ℂ ↦ ![w, w ^ 2]) ![(1 : ℂ), 2 * z] z := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_pi_nhds]
    intro i
    fin_cases i
    · have h0 : HasDerivAt (fun w : ℂ ↦ w) (1 : ℂ) z := hasDerivAt_id z
      rw [hasDerivAt_iff_tendsto_slope] at h0
      exact h0.congr fun w ↦ by simp [slope_def_module]
    · have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
        simpa [pow_one] using hasDerivAt_pow 2 z
      rw [hasDerivAt_iff_tendsto_slope] at h1
      exact h1.congr fun w ↦ by simp [slope_def_module]
  have hlin : HasFDerivAt (fun v : Fin 2 → ℂ ↦ WithLp.toLp (2 : ENNReal) v)
      (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap ![z, z ^ 2] :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.hasFDerivAt
  exact hlin.comp_hasDerivAt z hpi

/-- Concrete finite-dimensional Banach witness: `z ↦ (z, z²)` in `EuclideanSpace ℂ (Fin 2)` is
strongly complex-differentiable and weakly holomorphic on `Set.univ`, with explicit
`complexDeriv`. -/
theorem isWeaklyHolomorphicOn_euclideanSpace_quad :
    IsWeaklyHolomorphicOn (fun w : ℂ ↦ WithLp.toLp (2 : ENNReal) ![w, w ^ 2]) Set.univ ∧
      IsComplexDifferentiableOn (fun w : ℂ ↦ WithLp.toLp (2 : ENNReal) ![w, w ^ 2]) Set.univ ∧
      ∀ z : ℂ, complexDeriv (fun w : ℂ ↦ WithLp.toLp (2 : ENNReal) ![w, w ^ 2]) z =
        WithLp.toLp (2 : ENNReal) ![(1 : ℂ), 2 * z] := by
  have hdiff : IsComplexDifferentiableOn (fun w : ℂ ↦ WithLp.toLp (2 : ENNReal) ![w, w ^ 2])
      Set.univ :=
    fun z _ ↦ ⟨WithLp.toLp (2 : ENNReal) ![(1 : ℂ), 2 * z], hasComplexDerivAt_euclideanSpace_quad z⟩
  exact ⟨hdiff.isWeaklyHolomorphicOn, hdiff,
    fun z ↦ (hasComplexDerivAt_euclideanSpace_quad z).complexDeriv_eq⟩

/-- Concrete infinite-dimensional non-normable Fréchet witness: on the sequence space `ℕ → ℂ`
with the product topology (complete, hence quasi-complete, Hausdorff, and locally convex), the
moment curve `z ↦ (n ↦ z ^ n)` has strong complex derivative `n ↦ n * z ^ (n - 1)` at every
`z : ℂ`. -/
theorem hasComplexDerivAt_piNat_pow (z : ℂ) :
    HasComplexDerivAt (fun w : ℂ ↦ fun n : ℕ ↦ w ^ n) (fun n : ℕ ↦ (n : ℂ) * z ^ (n - 1)) z := by
  rw [hasComplexDerivAt_def, tendsto_pi_nhds]
  intro n
  have hcoord : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z :=
    hasDerivAt_pow n z
  rw [hasDerivAt_iff_tendsto_slope] at hcoord
  refine hcoord.congr fun w ↦ ?_
  simp [slope_def_module, smul_eq_mul]

/-- Concrete infinite-dimensional non-normable Fréchet witness: `z ↦ (n ↦ z ^ n)` into `ℕ → ℂ`
is strongly complex-differentiable and weakly holomorphic on `Set.univ`, and satisfies all four
equivalent conditions of `grothendieck_holomorphy_tfae` on `ℕ → ℂ`. -/
theorem isComplexDifferentiableOn_piNat_pow :
    IsComplexDifferentiableOn (fun w : ℂ ↦ fun n : ℕ ↦ w ^ n) Set.univ :=
  fun z _ ↦ ⟨fun n : ℕ ↦ (n : ℂ) * z ^ (n - 1), hasComplexDerivAt_piNat_pow z⟩

/-- The Fréchet witness `z ↦ (n ↦ z ^ n)` into `ℕ → ℂ` is weakly holomorphic on `Set.univ`,
and its Taylor series on every closed disc converges uniformly in the product topology. -/
theorem isWeaklyHolomorphicOn_piNat_pow :
    IsWeaklyHolomorphicOn (fun w : ℂ ↦ fun n : ℕ ↦ w ^ n) Set.univ ∧
      ∀ (z₀ : ℂ) (r : ℝ), 0 < r →
        TendstoUniformlyOn
          (fun N z ↦ ∑ n ∈ Finset.range N,
            (n.factorial : ℂ)⁻¹ • (z - z₀) ^ n •
              complexIteratedDeriv n (fun w : ℂ ↦ fun k : ℕ ↦ w ^ k) z₀)
          (fun w : ℂ ↦ fun k : ℕ ↦ w ^ k) atTop (closedBall z₀ r) := by
  have hwh : IsWeaklyHolomorphicOn (fun w : ℂ ↦ fun n : ℕ ↦ w ^ n) Set.univ :=
    isComplexDifferentiableOn_piNat_pow.isWeaklyHolomorphicOn
  refine ⟨hwh, fun z₀ r hr ↦ ?_⟩
  exact hwh.tendstoUniformlyOn_taylorSeries_closedBall isOpen_univ hr (subset_univ _)

/-- Sharpness witness: complex conjugation `z ↦ starRingEnd ℂ z` is continuous and weakly `C^k`
for every `k : ℕ`, yet is neither weakly holomorphic nor strongly complex-differentiable on
`Set.univ`. -/
theorem isWeaklyContDiffOn_conj_and_not_isWeaklyHolomorphicOn :
    ContinuousOn (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ ∧
      (∀ k : ℕ, IsWeaklyContDiffOn k (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ) ∧
      ¬ IsWeaklyHolomorphicOn (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ ∧
      ¬ IsComplexDifferentiableOn (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ :=
    Complex.conjCLE.continuous.continuousOn
  have hck : ∀ k : ℕ, IsWeaklyContDiffOn k (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ := by
    intro k φ
    have hcomp : (fun z : ℂ ↦ φ ((starRingEnd ℂ) z)) =
        (φ.restrictScalars ℝ).comp Complex.conjCLE.toContinuousLinearMap := by
      ext z
      rfl
    rw [hcomp]
    exact ((φ.restrictScalars ℝ).comp Complex.conjCLE.toContinuousLinearMap).contDiff.contDiffOn
  have hnot_wh : ¬ IsWeaklyHolomorphicOn (fun z : ℂ ↦ (starRingEnd ℂ) z) Set.univ := by
    intro hwh
    have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ (starRingEnd ℂ) z) 0 := by
      have h1 := hwh (ContinuousLinearMap.id ℂ ℂ) 0 (mem_univ 0)
      simpa using h1.differentiableAt (isOpen_univ.mem_nhds (mem_univ 0))
    set c : ℂ := deriv (fun z : ℂ ↦ (starRingEnd ℂ) z) 0
    have hc : HasDerivAt (fun z : ℂ ↦ (starRingEnd ℂ) z) c 0 := hdiff.hasDerivAt
    have hc_real : HasDerivAt (fun t : ℝ ↦ (starRingEnd ℂ) (t : ℂ)) c 0 := by
      simpa using hc.comp_ofReal
    have hc_real1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have hconj_real : (fun t : ℝ ↦ (starRingEnd ℂ) (t : ℂ)) = fun t : ℝ ↦ (t : ℂ) := by
      ext t
      exact Complex.conj_ofReal t
    rw [hconj_real] at hc_real
    have hc_eq_one : c = 1 := hc_real.unique hc_real1
    have hci : HasDerivAt (fun t : ℝ ↦ (starRingEnd ℂ) ((t : ℂ) * Complex.I))
        (c * Complex.I) 0 := by
      have hcomp_c : HasDerivAt (fun z : ℂ ↦ (starRingEnd ℂ) (z * Complex.I))
          (c * Complex.I) 0 := by
        have hmul : HasDerivAt (fun z : ℂ ↦ z * Complex.I) Complex.I 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).mul_const Complex.I
        have hc' : HasDerivAt (fun z : ℂ ↦ (starRingEnd ℂ) z) c ((0 : ℂ) * Complex.I) := by
          simpa using hc
        exact hc'.comp (0 : ℂ) hmul
      simpa using hcomp_c.comp_ofReal
    have hci_neg : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * Complex.I)) (-Complex.I) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      exact hline.neg
    have hconj_imag : (fun t : ℝ ↦ (starRingEnd ℂ) ((t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ -((t : ℂ) * Complex.I) := by
      ext t
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj_imag] at hci
    have hc_eq_neg : c * Complex.I = -Complex.I := hci.unique hci_neg
    rw [hc_eq_one, one_mul] at hc_eq_neg
    have hI_zero : (2 : ℂ) * Complex.I = 0 := by
      calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
        _ = Complex.I - (-Complex.I) := by ring
        _ = Complex.I - Complex.I := by rw [← hc_eq_neg]
        _ = 0 := sub_self _
    have hI_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact hI_ne hI_zero
  exact ⟨hcont, hck, hnot_wh, fun hcd ↦ hnot_wh hcd.isWeaklyHolomorphicOn⟩

end LocallyConvex
