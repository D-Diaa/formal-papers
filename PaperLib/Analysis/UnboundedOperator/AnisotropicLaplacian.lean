/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Sobolev.ParitySubspace
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import PaperLib.Analysis.Fourier.BochnerMultiplier
import PaperLib.Analysis.UnboundedOperator.Multiplication
import PaperLib.Analysis.UnboundedOperator.RealMultiplication
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Anisotropic Weighted Laplacians on $L^2(\mathbb{R}^d)$

This module develops the Fourier-side construction and spectral, Sobolev, resolvent, and
symmetry-reduction theory of the $d$-dimensional anisotropic free kinetic operator
$$H^0_a = -\sum_{i=0}^{d-1} a_i \partial_i^2$$
on $L^2(\mathbb{R}^d; \mathbb{C})$ for an arbitrary family of nonnegative weights
`a : Fin d → ℝ≥0`, defined via unitary conjugation of the Fourier-side multiplication operator by
the diagonal quadratic symbol `ξ ↦ ∑ i, (a i : ℝ) * (ξ i) ^ 2` under the Bochner–Plancherel
equivalence `MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d`.

## Main definitions

- `PaperLib.Analysis.UnboundedOperator.anisotropicSymbol`: the diagonal weighted kinetic symbol
  `ξ ↦ ∑ i : Fin d, (a i : ℝ) * (ξ i) ^ 2` on `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.Analysis.UnboundedOperator.coordReflect`: the $i$-th coordinate reflection as a linear
  isometry equivalence on `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.Analysis.UnboundedOperator.anisotropicWeights2D`: the 2D weight vector
  `i ↦ ![ε^2, 1]` recovering $-\varepsilon^2 \partial_x^2 - \partial_y^2$.
- `PaperLib.Analysis.UnboundedOperator.anisotropicFreeOp`: the unbounded operator $H^0_a$ on
  $L^2(\mathbb{R}^d; \mathbb{C})$.

## Main results

- `PaperLib.Analysis.UnboundedOperator.isSelfAdjoint_anisotropicFreeOp`: $H^0_a$ is self-adjoint.
- `PaperLib.Analysis.UnboundedOperator.isNonnegative_anisotropicFreeOp`: $H^0_a$ is nonnegative.
- `PaperLib.Analysis.UnboundedOperator.spectrum_anisotropicFreeOp_eq` and
  `PaperLib.Analysis.UnboundedOperator.spectrum_anisotropicFreeOp_eq_singleton_zero`:
  $\sigma(H^0_a) = [0, \infty)$ whenever some $a_i > 0$, and $\sigma(H^0_0) = \{0\}$.
- `PaperLib.Analysis.UnboundedOperator.bochnerPlancherel_subInv_anisotropicFreeOp_apply_ae` and
  `PaperLib.Analysis.UnboundedOperator.subInv_anisotropicFreeOp_sub_subInv`: Fourier-side
  multiplier formula and first resolvent identity for `(anisotropicFreeOp a).subInv`.
- `PaperLib.Analysis.UnboundedOperator.mem_anisotropicFreeOp_domain_of_memSobolev` and
  `PaperLib.Analysis.UnboundedOperator.mem_anisotropicFreeOp_domain_iff_memSobolev`:
  $H^2(\mathbb{R}^d) \subseteq \mathrm{dom}(H^0_a)$, with equality whenever all $a_i > 0$.
- `PaperLib.Analysis.UnboundedOperator.bochnerPlancherelEquiv_pullbackL2`: general orthogonal
  equivariance of `MeasureTheory.Lp.bochnerPlancherelEquiv` on finite-dimensional real inner
  product spaces.
- `PaperLib.Analysis.UnboundedOperator.isReducing_anisotropicFreeOp_paritySubspace` and
  `PaperLib.Analysis.UnboundedOperator.isReducing_anisotropicFreeOp_coordReflect`: parity reduction
  of $H^0_a$ under involutive orthogonal symmetries (in particular all coordinate reflections)
  and resolvent invariance.

## References

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press, 1980, Chapter VIII.
- E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge University Press, 1995,
  doi:10.1017/CBO9780511623721.
- K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer, 2012,
  Chapters 3–5, doi:10.1007/978-94-007-4753-1.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped BesselPotentialSpace ComplexConjugate FourierTransform InnerProductSpace NNReal ENNReal
open scoped RealInnerProductSpace SchwartzMap TemperedDistribution

namespace PaperLib.Analysis.UnboundedOperator

/-! ### 1. Anisotropic Kinetic Symbol and Coordinate Reflections -/

/-- The $d$-dimensional diagonal weighted kinetic symbol
`ξ ↦ ∑ i : Fin d, (a i : ℝ) * (ξ i) ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
def anisotropicSymbol {d : ℕ} (a : Fin d → ℝ≥0) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (a i : ℝ) * (ξ i) ^ 2

/-- Pointwise evaluation of `anisotropicSymbol`. -/
theorem anisotropicSymbol_apply {d : ℕ} (a : Fin d → ℝ≥0) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol a ξ = ∑ i : Fin d, (a i : ℝ) * (ξ i) ^ 2 := by
  rfl

/-- The anisotropic kinetic symbol is everywhere nonnegative. -/
theorem anisotropicSymbol_nonneg {d : ℕ} (a : Fin d → ℝ≥0) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ anisotropicSymbol a ξ := by
  rw [anisotropicSymbol_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (a i).coe_nonneg (sq_nonneg _)

/-- The anisotropic kinetic symbol vanishes at the origin. -/
@[simp]
theorem anisotropicSymbol_zero {d : ℕ} (a : Fin d → ℝ≥0) : anisotropicSymbol a 0 = 0 := by
  simp [anisotropicSymbol_apply]

/-- For constant unit weights `fun _ ↦ 1`, the kinetic symbol equals `‖ξ‖ ^ 2`. -/
@[simp]
theorem anisotropicSymbol_one {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol (fun _ : Fin d ↦ (1 : ℝ≥0)) ξ = ‖ξ‖ ^ 2 := by
  rw [anisotropicSymbol_apply, EuclideanSpace.norm_sq_eq]
  simp

/-- The anisotropic kinetic symbol is even. -/
@[simp]
theorem anisotropicSymbol_neg {d : ℕ} (a : Fin d → ℝ≥0) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol a (-ξ) = anisotropicSymbol a ξ := by
  simp [anisotropicSymbol_apply]

/-- Continuity of `anisotropicSymbol a`. -/
@[fun_prop]
theorem continuous_anisotropicSymbol {d : ℕ} (a : Fin d → ℝ≥0) :
    Continuous (anisotropicSymbol a) := by
  have heq : anisotropicSymbol a =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (a i : ℝ) * (ξ i) ^ 2 := by
    ext ξ
    exact anisotropicSymbol_apply a ξ
  rw [heq]
  fun_prop

/-- Measurability of `anisotropicSymbol a`. -/
@[fun_prop]
theorem measurable_anisotropicSymbol {d : ℕ} (a : Fin d → ℝ≥0) :
    Measurable (anisotropicSymbol a) :=
  (continuous_anisotropicSymbol a).measurable

/-- Quadratic upper bound for `anisotropicSymbol a` from a uniform upper bound on the weights. -/
theorem anisotropicSymbol_le_of_le {d : ℕ} {a : Fin d → ℝ≥0} {C : ℝ}
    (hC : ∀ i, (a i : ℝ) ≤ C) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol a ξ ≤ C * ‖ξ‖ ^ 2 := by
  rw [anisotropicSymbol_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)

/-- Quadratic lower bound for `anisotropicSymbol a` from a uniform lower bound on the weights. -/
theorem le_anisotropicSymbol_of_le {d : ℕ} {a : Fin d → ℝ≥0} {c : ℝ}
    (hc : ∀ i, c ≤ (a i : ℝ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    c * ‖ξ‖ ^ 2 ≤ anisotropicSymbol a ξ := by
  rw [anisotropicSymbol_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

/-- Quadratic lower comparison of `anisotropicSymbol a` with `‖ξ‖ ^ 2` when `d ≠ 0`. -/
theorem anisotropicSymbol_lower_bound {d : ℕ} [NeZero d] (a : Fin d → ℝ≥0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (a i : ℝ)) * ‖ξ‖ ^ 2 ≤
      anisotropicSymbol a ξ :=
  le_anisotropicSymbol_of_le
    (fun i ↦ Finset.inf'_le (fun j ↦ (a j : ℝ)) (Finset.mem_univ i)) ξ

/-- Quadratic upper comparison of `anisotropicSymbol a` with `‖ξ‖ ^ 2` when `d ≠ 0`. -/
theorem anisotropicSymbol_upper_bound {d : ℕ} [NeZero d] (a : Fin d → ℝ≥0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol a ξ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (a i : ℝ)) * ‖ξ‖ ^ 2 :=
  anisotropicSymbol_le_of_le
    (fun i ↦ Finset.le_sup' (fun j ↦ (a j : ℝ)) (Finset.mem_univ i)) ξ

private def coordReflectFun {d : ℕ} (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j = i then -ξ j else ξ j

/-- Reflection across the `i`-th coordinate hyperplane on `EuclideanSpace ℝ (Fin d)`. -/
def coordReflect {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := coordReflectFun i
  invFun := coordReflectFun i
  map_add' u v := by
    ext j
    simp only [coordReflectFun, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext j
    simp only [coordReflectFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv u := by
    ext j
    simp only [coordReflectFun]
    split_ifs <;> simp
  right_inv u := by
    ext j
    simp only [coordReflectFun]
    split_ifs <;> simp
  norm_map' u := by
    change ‖coordReflectFun i u‖ = ‖u‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖(if j = i then -u j else u j)‖ ^ 2 = ‖u j‖ ^ 2
    split_ifs <;> simp

/-- Pointwise coordinate formula for `coordReflect`. -/
@[simp]
theorem coordReflect_apply {d : ℕ} (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordReflect i ξ j = if j = i then -ξ j else ξ j := by
  rfl

/-- `coordReflect i` is an involution. -/
@[simp]
theorem coordReflect_involutive {d : ℕ} (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    coordReflect i (coordReflect i ξ) = ξ :=
  (coordReflect i).symm_apply_apply ξ

/-- Every coordinate reflection leaves `anisotropicSymbol a` invariant. -/
@[simp]
theorem anisotropicSymbol_coordReflect {d : ℕ} (a : Fin d → ℝ≥0) (i : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol a (coordReflect i ξ) = anisotropicSymbol a ξ := by
  rw [anisotropicSymbol_apply, anisotropicSymbol_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordReflect_apply]
  split_ifs <;> simp

/-- 2D anisotropic weight vector `![ε^2, 1]` corresponding to `-ε^2 ∂_x^2 - ∂_y^2`. -/
@[expose] def anisotropicWeights2D (ε : ℝ) : Fin 2 → ℝ≥0 :=
  ![⟨ε ^ 2, sq_nonneg ε⟩, 1]

/-- Evaluation of `anisotropicSymbol` at the 2D weights `anisotropicWeights2D ε`. -/
@[simp]
theorem anisotropicSymbol_anisotropicWeights2D (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    anisotropicSymbol (anisotropicWeights2D ε) ξ = ε ^ 2 * (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
  rw [anisotropicSymbol_apply, Fin.sum_univ_two]
  change ε ^ 2 * (ξ 0) ^ 2 + 1 * (ξ 1) ^ 2 = ε ^ 2 * (ξ 0) ^ 2 + (ξ 1) ^ 2
  ring

/-- The 0th coordinate reflection on `EuclideanSpace ℝ (Fin 2)` equals
`SobolevParity.reflectX2D`. -/
theorem coordReflect_two_zero_eq_reflectX2D :
    coordReflect (0 : Fin 2) = SobolevParity.reflectX2D := by
  ext ξ j
  fin_cases j <;> simp

/-! ### 2. $d$-Dimensional Anisotropic Free Kinetic Operator -/

/-- The $d$-dimensional anisotropic free kinetic operator
`H⁰_a = -∑ i : Fin d, a i • ∂_i²` on `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`,
defined by unitary conjugation of the Fourier-side multiplication operator by
`anisotropicSymbol a`. -/
def anisotropicFreeOp {d : ℕ} (a : Fin d → ℝ≥0) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearPMap.unitaryConj
    (MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d).symm
    (MeasureTheory.l2MultOp volume (fun ξ ↦ (anisotropicSymbol a ξ : ℂ)))

/-- Domain characterization of `anisotropicFreeOp a` in Fourier variables. -/
theorem mem_anisotropicFreeOp_domain_iff {d : ℕ} (a : Fin d → ℝ≥0)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ψ ∈ (anisotropicFreeOp a).domain ↔
      MemLp (fun ξ ↦ (anisotropicSymbol a ξ : ℂ) *
        MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d ψ ξ) 2 volume := by
  rw [anisotropicFreeOp, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, MeasureTheory.l2MultOp_domain,
    MeasureTheory.mem_l2MultOpDomain_iff]

/-- Almost-everywhere Fourier-side action of `anisotropicFreeOp a`. -/
theorem bochnerPlancherel_anisotropicFreeOp_apply_ae {d : ℕ} (a : Fin d → ℝ≥0)
    (ψ : (anisotropicFreeOp a).domain) :
    (MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
        (anisotropicFreeOp a ψ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (anisotropicSymbol a ξ : ℂ) *
        MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
          (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ := by
  dsimp only [anisotropicFreeOp] at ψ ⊢
  let F := MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
  let M := MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun ξ ↦ (anisotropicSymbol a ξ : ℂ))
  have hmem : F (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∈ M.domain := by
    have hψ := ψ.property
    rwa [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at hψ
  have happ : F (LinearPMap.unitaryConj F.symm M ψ) =
      M ⟨F (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))), hmem⟩ := by
    rw [LinearPMap.unitaryConj_apply]
    simp [F]
  rw [happ]
  exact MeasureTheory.l2MultOp_apply_ae volume (fun ξ ↦ (anisotropicSymbol a ξ : ℂ))
    ⟨F (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))), hmem⟩

/-- The anisotropic free kinetic operator `anisotropicFreeOp a` is self-adjoint on
`L²(ℝ^d; ℂ)`. -/
theorem isSelfAdjoint_anisotropicFreeOp {d : ℕ} (a : Fin d → ℝ≥0) :
    IsSelfAdjoint (anisotropicFreeOp a) := by
  rw [anisotropicFreeOp]
  exact MeasureTheory.isSelfAdjoint_unitaryConj_l2MultOp_ofReal
    (measurable_anisotropicSymbol a).aemeasurable
    (MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d).symm

/-- The anisotropic free kinetic operator `anisotropicFreeOp a` is nonnegative. -/
theorem isNonnegative_anisotropicFreeOp {d : ℕ} (a : Fin d → ℝ≥0) :
    (anisotropicFreeOp a).IsNonnegative := by
  rw [anisotropicFreeOp, LinearPMap.isNonnegative_unitaryConj_iff,
    LinearPMap.isNonnegative_iff]
  intro f
  rw [L2.inner_def]
  have hM := MeasureTheory.l2MultOp_apply_ae
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun ξ ↦ (anisotropicSymbol a ξ : ℂ)) f
  have hpw : ∀ᵐ ξ ∂volume,
      ⟪(f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ,
          (MeasureTheory.l2MultOp volume (fun ξ ↦ (anisotropicSymbol a ξ : ℂ)) f :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ⟫_ℂ =
        ((anisotropicSymbol a ξ *
          ‖(f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hM] with ξ hξ
    rw [hξ, RCLike.inner_apply, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc,
      Complex.mul_conj']
  have hint_eq :
      (∫ ξ : EuclideanSpace ℝ (Fin d),
          ⟪(f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ,
              (MeasureTheory.l2MultOp volume (fun ξ ↦ (anisotropicSymbol a ξ : ℂ)) f :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ⟫_ℂ) =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          ((anisotropicSymbol a ξ *
            ‖(f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2 : ℝ) : ℂ) :=
    integral_congr_ae hpw
  have hint_re :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((anisotropicSymbol a ξ *
          ‖(f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    (L2.integrable_inner (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (MeasureTheory.l2MultOp volume (fun ξ ↦ (anisotropicSymbol a ξ : ℂ)) f)).congr hpw
  rw [hint_eq, ← integral_re hint_re]
  apply integral_nonneg
  intro ξ
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact mul_nonneg (anisotropicSymbol_nonneg a ξ) (sq_nonneg _)

private theorem l2MultOp_ofReal_eq_mulRealLp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) :
    MeasureTheory.l2MultOp μ (fun x ↦ (f x : ℂ)) = MeasureTheory.mulRealLp μ f := by
  refine LinearPMap.ext ?_ ?_
  · ext g
    simp [MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff,
      MeasureTheory.mem_mulRealLp_domain_iff]
  · intro g hg₁ hg₂
    apply Lp.ext_iff.mpr
    exact (MeasureTheory.l2MultOp_apply_ae μ (fun x ↦ (f x : ℂ)) ⟨g, hg₁⟩).trans
      (MeasureTheory.coeFn_mulRealLp_apply μ f ⟨g, hg₂⟩).symm

private theorem spectrum_anisotropicFreeOp_eq_closure_image {d : ℕ} (a : Fin d → ℝ≥0) :
    (anisotropicFreeOp a).spectrum =
      Complex.ofReal '' closure (anisotropicSymbol a '' Set.univ) := by
  rw [anisotropicFreeOp, LinearPMap.spectrum_unitaryConj, l2MultOp_ofReal_eq_mulRealLp,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume (anisotropicSymbol a)
      (measurable_anisotropicSymbol a).aemeasurable]
  congr 1
  exact MeasureTheory.essentialRange_eq_closure_image_of_continuousOn
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (s := Set.univ) isOpen_univ (by simp)
    (fun U hU _ hne ↦ hU.measure_ne_zero volume hne)
    (continuous_anisotropicSymbol a).continuousOn

/-- Whenever at least one weight `a i` is strictly positive, the spectrum of `anisotropicFreeOp a`
equals `[0, ∞)` (embedded in `ℂ`). -/
theorem spectrum_anisotropicFreeOp_eq {d : ℕ} {a : Fin d → ℝ≥0} (ha : ∃ i, 0 < a i) :
    (anisotropicFreeOp a).spectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [spectrum_anisotropicFreeOp_eq_closure_image]
  congr 1
  have himg : anisotropicSymbol a '' Set.univ = Set.Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨ξ, -, rfl⟩
      exact anisotropicSymbol_nonneg a ξ
    · intro ht
      obtain ⟨i, hi⟩ := ha
      let ξ : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (Function.update (0 : Fin d → ℝ) i (Real.sqrt (t / (a i : ℝ))))
      refine ⟨ξ, trivial, ?_⟩
      rw [anisotropicSymbol_apply]
      have hai_pos : (0 : ℝ) < (a i : ℝ) := NNReal.coe_pos.mpr hi
      have hsum : (∑ j : Fin d, (a j : ℝ) * (ξ j) ^ 2) = (a i : ℝ) * (ξ i) ^ 2 := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ (hni (Finset.mem_univ i)).elim)
        have hξj : ξ j = 0 := by simp [ξ, Function.update_of_ne hji]
        rw [hξj]
        ring
      have hξi : ξ i = Real.sqrt (t / (a i : ℝ)) := by simp [ξ]
      rw [hsum, hξi, Real.sq_sqrt (div_nonneg ht hai_pos.le), mul_div_cancel₀ _ hai_pos.ne']
  rw [himg, isClosed_Ici.closure_eq]

/-- When all weights vanish, the spectrum of `anisotropicFreeOp a` equals `{0}`. -/
theorem spectrum_anisotropicFreeOp_eq_singleton_zero {d : ℕ} {a : Fin d → ℝ≥0}
    (ha : ∀ i, a i = 0) :
    (anisotropicFreeOp a).spectrum = {0} := by
  rw [spectrum_anisotropicFreeOp_eq_closure_image]
  have himg : anisotropicSymbol a '' Set.univ = {0} := by
    ext t
    constructor
    · rintro ⟨ξ, -, rfl⟩
      simp [anisotropicSymbol_apply, ha]
    · rintro rfl
      refine ⟨0, trivial, anisotropicSymbol_zero a⟩
  rw [himg, isClosed_singleton.closure_eq]
  ext z
  simp

/-- The spectrum of `anisotropicFreeOp a` is contained in `[0, ∞) ⊆ ℂ` for every weight family
`a : Fin d → ℝ≥0`. -/
theorem spectrum_anisotropicFreeOp_subset {d : ℕ} (a : Fin d → ℝ≥0) :
    (anisotropicFreeOp a).spectrum ⊆ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  by_cases ha : ∃ i, 0 < a i
  · exact (spectrum_anisotropicFreeOp_eq ha).subset
  · push Not at ha
    have ha0 : ∀ i, a i = 0 := fun i ↦ le_antisymm (ha i) bot_le
    rw [spectrum_anisotropicFreeOp_eq_singleton_zero ha0]
    rintro z rfl
    exact ⟨0, le_rfl, Complex.ofReal_zero⟩

/-- Characterization of the resolvent set of `anisotropicFreeOp a` when some weight is positive. -/
theorem mem_resolventSet_anisotropicFreeOp_iff {d : ℕ} {a : Fin d → ℝ≥0} (ha : ∃ i, 0 < a i)
    (z : ℂ) :
    z ∈ (anisotropicFreeOp a).resolventSet ↔ z ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [← spectrum_anisotropicFreeOp_eq ha, LinearPMap.mem_spectrum_iff, not_not]

/-- Every complex number outside `[0, ∞)` lies in the resolvent set of `anisotropicFreeOp a`. -/
theorem mem_resolventSet_anisotropicFreeOp {d : ℕ} (a : Fin d → ℝ≥0) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    z ∈ (anisotropicFreeOp a).resolventSet := by
  rw [← not_not (a := z ∈ (anisotropicFreeOp a).resolventSet), ← LinearPMap.mem_spectrum_iff]
  exact fun hmem ↦ hz (spectrum_anisotropicFreeOp_subset a hmem)

/-! ### 3. Resolvent Formula and First Resolvent Identity via `LinearPMap.subInv` -/

/-- Almost-everywhere Fourier-side multiplier formula for `(anisotropicFreeOp a).subInv z`
when `z ∈ (anisotropicFreeOp a).resolventSet`. -/
theorem bochnerPlancherel_subInv_anisotropicFreeOp_apply_ae {d : ℕ} (a : Fin d → ℝ≥0) {z : ℂ}
    (hz : z ∈ (anisotropicFreeOp a).resolventSet)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
        ((anisotropicFreeOp a).subInv z ψ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((anisotropicSymbol a ξ : ℂ) - z)⁻¹ *
        MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d ψ ξ := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
  let M := MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (anisotropicSymbol a)
  have hz_M : z ∈ M.resolventSet := by
    rw [← not_not (a := z ∈ M.resolventSet), ← LinearPMap.mem_spectrum_iff]
    dsimp only [M]
    rw [← l2MultOp_ofReal_eq_mulRealLp, ← LinearPMap.spectrum_unitaryConj F.symm,
      ← anisotropicFreeOp, LinearPMap.mem_spectrum_iff, not_not]
    exact hz
  have hconj : F ((anisotropicFreeOp a).subInv z ψ) = -(M.resolvent z (F ψ)) := by
    rw [anisotropicFreeOp, LinearPMap.unitaryConj_subInv, l2MultOp_ofReal_eq_mulRealLp]
    change F (F.symm ((M.subInv z) (F ψ))) = -(M.resolvent z (F ψ))
    rw [LinearIsometryEquiv.apply_symm_apply, LinearPMap.subInv_apply hz_M]
  rw [hconj]
  have hneg := Lp.coeFn_neg (M.resolvent z (F ψ))
  have hres := MeasureTheory.resolvent_mulRealLp_apply_ae
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (anisotropicSymbol a)
    (measurable_anisotropicSymbol a).aemeasurable hz_M (F ψ)
  filter_upwards [hneg, hres] with ξ hξ1 hξ2
  rw [hξ1, Pi.neg_apply, hξ2, ← neg_mul, ← inv_neg, neg_sub]

/-- First resolvent identity for `(anisotropicFreeOp a).subInv`. -/
theorem subInv_anisotropicFreeOp_sub_subInv {d : ℕ} (a : Fin d → ℝ≥0) {z w : ℂ}
    (hz : z ∈ (anisotropicFreeOp a).resolventSet)
    (hw : w ∈ (anisotropicFreeOp a).resolventSet) :
    (anisotropicFreeOp a).subInv z - (anisotropicFreeOp a).subInv w =
      (z - w) • ((anisotropicFreeOp a).subInv z ∘L (anisotropicFreeOp a).subInv w) := by
  rw [LinearPMap.subInv_eq_neg_resolvent hz, LinearPMap.subInv_eq_neg_resolvent hw]
  have hid := LinearPMap.resolvent_sub_resolvent (A := anisotropicFreeOp a) hz hw
  apply ContinuousLinearMap.ext
  intro ψ
  have hψ := congrArg (fun T :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦ T ψ) hid
  simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_neg,
    neg_neg] at hψ ⊢
  calc
    -((anisotropicFreeOp a).resolvent z ψ) - -((anisotropicFreeOp a).resolvent w ψ)
        = -((anisotropicFreeOp a).resolvent z ψ - (anisotropicFreeOp a).resolvent w ψ) := by
          abel
    _ = -((w - z) • ((anisotropicFreeOp a).resolvent z ((anisotropicFreeOp a).resolvent w ψ))) := by
          rw [hψ]
    _ = (z - w) • ((anisotropicFreeOp a).resolvent z ((anisotropicFreeOp a).resolvent w ψ)) := by
          rw [← neg_smul, neg_sub]

/-! ### 4. Sobolev Domain Characterization (`D(H⁰_a) = H²(ℝ^d)`) -/

private theorem memLp_two_comp_smul_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : c ≠ 0) (f : E → ℂ) :
    MemLp (fun x : E ↦ f (c • x)) 2 volume ↔ MemLp f 2 volume := by
  have haux : ∀ {a : ℝ}, a ≠ 0 → ∀ g : E → ℂ,
      MemLp g 2 volume → MemLp (fun x : E ↦ g (a • x)) 2 volume := by
    intro a ha g hg
    rw [memLp_iff, MeasureTheory.eLpNorm_comp_smul_two hg.aestronglyMeasurable ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top
  refine ⟨fun h ↦ ?_, haux hc f⟩
  have h' := haux (inv_ne_zero hc) (fun x : E ↦ f (c • x)) h
  refine h'.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [smul_smul, mul_inv_cancel₀ hc]

private theorem bochnerPlancherel_ae_dilate {d : ℕ}
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d ψ :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
  have hinv_ne : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have h1 := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
    (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hinv_ne (𝓕 ψ)
  filter_upwards [h1] with ξ hξ
  have heq :
      (MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d ψ :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        (MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ
          (2 * Real.pi)⁻¹ hinv_ne (𝓕 ψ) : EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
    rw [MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace_def,
      MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    rfl
  rw [heq, hξ, finrank_euclideanSpace_fin]
  simp [Complex.real_smul]

/-- Every `H²(ℝ^d)` function lies in the domain of `anisotropicFreeOp a` for any nonnegative
weights `a : Fin d → ℝ≥0`. -/
theorem mem_anisotropicFreeOp_domain_of_memSobolev {d : ℕ} (a : Fin d → ℝ≥0)
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hψ : TemperedDistribution.MemSobolev 2 2 (ψ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) :
    ψ ∈ (anisotropicFreeOp a).domain := by
  rw [mem_anisotropicFreeOp_domain_iff]
  have hF0 :
      MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ ((1 + ‖η‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) •
        ((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) η) 2 volume :=
    (TemperedDistribution.memSobolev_two_iff_memLp_smul_fourier (s := 2)).mp hψ
  have hF :
      MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ ((1 + ‖η‖ ^ 2 : ℝ) : ℂ) *
        ((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) η) 2 volume := by
    refine hF0.ae_eq (Filter.Eventually.of_forall fun η ↦ ?_)
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h22, Real.rpow_one, Complex.real_smul]
  have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinv_ne : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero hc_pos.ne'
  have hdil_F :
      MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 : ℝ) : ℂ) *
            ((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)) 2 volume :=
    (memLp_two_comp_smul_iff hinv_ne _).mpr hF
  let C0 : ℝ := |(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2)
  have hC0_pos : 0 < C0 := by positivity
  let Ca : ℝ := ((Finset.univ.sup a : ℝ≥0) : ℝ)
  have hCa_nonneg : 0 ≤ Ca := (Finset.univ.sup a).coe_nonneg
  let M : ℝ := Ca * (2 * Real.pi) ^ 2 * C0
  have hM_nonneg : 0 ≤ M := by positivity
  have hdom :
      MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          M • (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 : ℝ) : ℂ) *
            ((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ))) 2 volume :=
    hdil_F.const_smul M
  have hmeas :
      AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (anisotropicSymbol a ξ : ℂ) *
          MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d ψ ξ) volume :=
    (Complex.continuous_ofReal.comp (continuous_anisotropicSymbol a)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine hdom.mono hmeas ?_
  filter_upwards [bochnerPlancherel_ae_dilate ψ] with ξ hξ
  rw [hξ, norm_mul, norm_mul, norm_smul, Real.norm_of_nonneg hM_nonneg, norm_mul]
  have hsym_le : ‖(anisotropicSymbol a ξ : ℂ)‖ ≤ Ca * ‖ξ‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (anisotropicSymbol_nonneg a ξ)]
    exact anisotropicSymbol_le_of_le
      (fun i ↦ NNReal.coe_le_coe.mpr (Finset.le_sup (f := a) (Finset.mem_univ i))) ξ
  have hnorm_xi : ‖ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    field_simp
  have hle_one_add : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 ≤ 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by linarith
  have hC0_norm : ‖(C0 : ℂ)‖ = C0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hC0_pos.le]
  have h1_norm :
      ‖((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 : ℝ) : ℂ)‖ = 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hC0_norm, h1_norm]
  calc
    ‖(anisotropicSymbol a ξ : ℂ)‖ *
        (C0 * ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖)
        ≤ (Ca * ‖ξ‖ ^ 2) *
            (C0 * ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖) := by
          gcongr
    _ = M * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 *
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ := by
          rw [hnorm_xi]; dsimp only [M]; ring
    _ ≤ M * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) *
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ := by
          gcongr
    _ = M * ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) *
          ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖) := by ring

/-- Domain characterization of `anisotropicFreeOp a` when every coordinate weight is strictly
positive (`∀ i, 0 < a i`): `dom(H⁰_a) = H²(ℝ^d)`. -/
theorem mem_anisotropicFreeOp_domain_iff_memSobolev {d : ℕ} {a : Fin d → ℝ≥0}
    (ha : ∀ i, 0 < a i) (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ψ ∈ (anisotropicFreeOp a).domain ↔
      TemperedDistribution.MemSobolev 2 2 (ψ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  constructor
  · intro hdom
    rw [mem_anisotropicFreeOp_domain_iff] at hdom
    rw [TemperedDistribution.memSobolev_two_iff_memLp_smul_fourier]
    rcases d with _ | n
    · refine (Lp.memLp (𝓕 ψ)).ae_eq (Filter.Eventually.of_forall fun η ↦ ?_)
      have hη : η = 0 := Subsingleton.elim η 0
      simp [hη]
    · have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hc_ne : (2 * Real.pi : ℝ) ≠ 0 := hc_pos.ne'
      have hinv_ne : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero hc_ne
      let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦ (a i : ℝ)
      have hcmin_pos : 0 < cmin :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ NNReal.coe_pos.mpr (ha i)
      let C0 : ℝ := |(2 * Real.pi)⁻¹| ^ (((n + 1 : ℕ) : ℝ) / 2)
      have hC0_pos : 0 < C0 := by positivity
      have hqmp := Measure.quasiMeasurePreserving_smul
        (E := EuclideanSpace ℝ (Fin (n + 1))) volume hc_ne
      have hboch_c := hqmp.ae_eq_comp (bochnerPlancherel_ae_dilate ψ)
      have hdom_c :
          MemLp (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
              (anisotropicSymbol a ((2 * Real.pi) • η) : ℂ) *
                MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ (n + 1) ψ
                  ((2 * Real.pi) • η)) 2 volume :=
        (memLp_two_comp_smul_iff hc_ne _).mpr hdom
      let K : ℝ := (cmin * (2 * Real.pi) ^ 2 * C0)⁻¹
      have hK_pos : 0 < K := by positivity
      have hnorm_bound :
          MemLp (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
              ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                  EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖ +
                K * ‖(anisotropicSymbol a ((2 * Real.pi) • η) : ℂ) *
                  MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ (n + 1) ψ
                    ((2 * Real.pi) • η)‖) 2 volume :=
        (Lp.memLp (𝓕 ψ)).norm.add (hdom_c.norm.const_mul K)
      have hmeas :
          AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
              ((1 + ‖η‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) •
                ((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                  EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η) volume := by
        have hcont : Continuous fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (1 + ‖η‖ ^ 2) ^ ((2 : ℝ) / 2) := by
          have h22 : (2 : ℝ) / 2 = 1 := by norm_num
          simp_rw [h22, Real.rpow_one]
          fun_prop
        exact hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
      refine hnorm_bound.mono' hmeas ?_
      filter_upwards [hboch_c] with η hη
      dsimp only [Function.comp_apply] at hη
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hη
      have h22 : (2 : ℝ) / 2 = 1 := by norm_num
      rw [h22, Real.rpow_one, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul]
      refine add_le_add le_rfl ?_
      rw [hη, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (anisotropicSymbol_nonneg a _), Complex.norm_real,
        Real.norm_of_nonneg hC0_pos.le]
      have hlb : cmin * ((2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ≤
          anisotropicSymbol a ((2 * Real.pi) • η) := by
        have h1 := anisotropicSymbol_lower_bound a ((2 * Real.pi) • η)
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow] at h1
        exact h1
      have hstep :
          (cmin * (2 * Real.pi) ^ 2 * C0) *
              (‖η‖ ^ 2 *
                ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                  EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖) ≤
            anisotropicSymbol a ((2 * Real.pi) • η) *
              (C0 *
                ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                  EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖) := by
        calc
          (cmin * (2 * Real.pi) ^ 2 * C0) *
              (‖η‖ ^ 2 *
                ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                  EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖)
              = (cmin * ((2 * Real.pi) ^ 2 * ‖η‖ ^ 2)) *
                  (C0 *
                    ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                      EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖) := by ring
          _ ≤ anisotropicSymbol a ((2 * Real.pi) • η) *
                (C0 *
                  ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                    EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖) := by
              gcongr
      have hprod_pos : 0 < cmin * (2 * Real.pi) ^ 2 * C0 := by positivity
      calc
        ‖η‖ ^ 2 *
            ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
              EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖
            = K * ((cmin * (2 * Real.pi) ^ 2 * C0) *
                (‖η‖ ^ 2 *
                  ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                    EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖)) := by
              dsimp only [K]
              rw [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul]
        _ ≤ K * (anisotropicSymbol a ((2 * Real.pi) • η) *
              (C0 *
                ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
                  EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖)) :=
            mul_le_mul_of_nonneg_left hstep hK_pos.le
  · exact mem_anisotropicFreeOp_domain_of_memSobolev a

/-- Every element of the Bessel potential space `H^2(ℝ^d)` embeds into the domain of
`anisotropicFreeOp a`. -/
theorem toLpCLM_mem_anisotropicFreeOp_domain {d : ℕ} (a : Fin d → ℝ≥0)
    (u : H^{2}(EuclideanSpace ℝ (Fin d))) :
    BesselPotentialSpace.toLpCLM 2 (by norm_num) u ∈ (anisotropicFreeOp a).domain := by
  apply mem_anisotropicFreeOp_domain_of_memSobolev a
  rw [BesselPotentialSpace.toDistr_toLpCLM]
  exact u.memSobolev_toDistr

/-! ### 5. Orthogonal Symmetries, Coordinate Reflections, and Parity Reduction -/

/-- The Bochner–Plancherel transform commutes with pullback along any real linear isometry
equivalence `U : E ≃ₗᵢ[ℝ] E` on any finite-dimensional real inner product space `E`. -/
theorem bochnerPlancherelEquiv_pullbackL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : E ≃ₗᵢ[ℝ] E)
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ (SobolevParity.pullbackL2 U ψ) =
      SobolevParity.pullbackL2 U (MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ ψ) := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E) :
      𝓢(E, ℂ) → Lp ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) (by simp)
  have hcont₁ : Continuous (fun f : Lp ℂ 2 (volume : Measure E) ↦
      F (SobolevParity.pullbackL2 U f)) :=
    F.continuous.comp (SobolevParity.pullbackL2 U).continuous
  have hcont₂ : Continuous (fun f : Lp ℂ 2 (volume : Measure E) ↦
      SobolevParity.pullbackL2 U (F f)) :=
    (SobolevParity.pullbackL2 U).continuous.comp F.continuous
  refine congrFun (hdense.equalizer hcont₁ hcont₂ ?_) ψ
  funext φ
  dsimp only [Function.comp_apply]
  change F (SobolevParity.pullbackL2 U (φ.toLp 2 volume)) =
    SobolevParity.pullbackL2 U (F (φ.toLp 2 volume))
  let φU : 𝓢(E, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ
  have h1 : SobolevParity.pullbackL2 U (φ.toLp 2 volume) = φU.toLp 2 volume :=
    SobolevParity.pullbackL2_toLp_schwartz U φ
  rw [h1]
  apply Lp.ext_iff.mpr
  have hL : (F (φU.toLp 2 volume) : E → ℂ) =ᵐ[volume] MeasureTheory.bochnerFourier (φU : E → ℂ) :=
    φU.integrable.coeFn_bochnerPlancherelEquiv_toLp (φU.memLp 2 volume)
  have hR1 := SobolevParity.coeFn_pullbackL2_ae U (F (φ.toLp 2 volume))
  have hR0 : (F (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume] MeasureTheory.bochnerFourier (φ : E → ℂ) :=
    φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume)
  have hR2 := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp hR0
  filter_upwards [hL, hR1, hR2] with ξ hξL hξR1 hξR2
  dsimp only [Function.comp_apply] at hξR2
  rw [hξL, hξR1, hξR2, MeasureTheory.bochnerFourier_apply, MeasureTheory.bochnerFourier_apply]
  congr 1
  have hchg := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun y : E ↦ Complex.exp (-(⟪U.symm y, ξ⟫_ℝ : ℂ) * Complex.I) • φ y)
  have hLHS :
      (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φU x) =
        ∫ x : E, Complex.exp (-(⟪U.symm (U x), ξ⟫_ℝ : ℂ) * Complex.I) • φ (U x) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hφU : φU x = φ (U x) := rfl
    rw [hφU, U.symm_apply_apply]
  rw [hLHS, hchg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hinner : ⟪U.symm y, ξ⟫_ℝ = ⟪y, U ξ⟫_ℝ := by
    have h := U.inner_map_map (U.symm y) ξ
    simpa [U.apply_symm_apply] using h.symm
  rw [hinner]

private theorem anisotropicSymbol_symm_of_inv {d : ℕ} {a : Fin d → ℝ≥0}
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol a (U.symm ξ) = anisotropicSymbol a ξ := by
  have h := hU (U.symm ξ)
  rw [U.apply_symm_apply] at h
  exact h.symm

/-- An orthogonal symmetry `U` preserving `anisotropicSymbol a` preserves the domain of
`anisotropicFreeOp a`. -/
theorem pullbackL2_mem_anisotropicFreeOp_domain_iff {d : ℕ} (a : Fin d → ℝ≥0)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    SobolevParity.pullbackL2 U ψ ∈ (anisotropicFreeOp a).domain ↔
      ψ ∈ (anisotropicFreeOp a).domain := by
  have haux :
      ∀ (V : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
        (∀ ξ, anisotropicSymbol a (V ξ) = anisotropicSymbol a ξ) →
        ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
          f ∈ (anisotropicFreeOp a).domain →
            SobolevParity.pullbackL2 V f ∈ (anisotropicFreeOp a).domain := by
    intro V hV f hf
    rw [mem_anisotropicFreeOp_domain_iff] at hf ⊢
    rw [MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace_def,
      bochnerPlancherelEquiv_pullbackL2 V f]
    have hcomp := hf.comp_measurePreserving V.measurePreserving
    refine hcomp.ae_eq ?_
    filter_upwards [SobolevParity.coeFn_pullbackL2_ae V
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f)] with ξ hξ
    dsimp only [Function.comp_apply]
    rw [hξ, hV, MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace_def]
  constructor
  · intro h
    have h1 := haux U.symm (anisotropicSymbol_symm_of_inv hU) (SobolevParity.pullbackL2 U ψ) h
    have hid : SobolevParity.pullbackL2 U.symm (SobolevParity.pullbackL2 U ψ) = ψ := by
      apply Lp.ext_iff.mpr
      have hA := SobolevParity.coeFn_pullbackL2_ae U.symm (SobolevParity.pullbackL2 U ψ)
      have hB := U.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (SobolevParity.coeFn_pullbackL2_ae U ψ)
      filter_upwards [hA, hB] with ξ hξA hξB
      dsimp only [Function.comp_apply] at hξB
      rw [hξA, hξB, U.apply_symm_apply]
    rwa [hid] at h1
  · exact haux U hU ψ

/-- `anisotropicFreeOp a` commutes with pullback along any orthogonal symmetry preserving
`anisotropicSymbol a`. -/
theorem anisotropicFreeOp_pullbackL2 {d : ℕ} (a : Fin d → ℝ≥0)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (ψ : (anisotropicFreeOp a).domain) :
    anisotropicFreeOp a
        ⟨SobolevParity.pullbackL2 U
            (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
          (pullbackL2_mem_anisotropicFreeOp_domain_iff a hU
            (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))).mpr ψ.property⟩ =
      SobolevParity.pullbackL2 U (anisotropicFreeOp a ψ) := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
  apply F.injective
  apply Lp.ext_iff.mpr
  have hL := bochnerPlancherel_anisotropicFreeOp_apply_ae a
    ⟨SobolevParity.pullbackL2 U (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (pullbackL2_mem_anisotropicFreeOp_domain_iff a hU
        (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))).mpr ψ.property⟩
  have hR1 := SobolevParity.coeFn_pullbackL2_ae U (F (anisotropicFreeOp a ψ))
  have hR2 := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (bochnerPlancherel_anisotropicFreeOp_apply_ae a ψ)
  have hψR := SobolevParity.coeFn_pullbackL2_ae U
    (F (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
  have hF_pull : ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      F (SobolevParity.pullbackL2 U g) = SobolevParity.pullbackL2 U (F g) := fun g ↦ by
    simpa only [F, MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace_def] using
      bochnerPlancherelEquiv_pullbackL2 U g
  rw [hF_pull]
  filter_upwards [hL, hR1, hR2, hψR] with ξ hξL hξR1 hξR2 hξψ
  dsimp only [Function.comp_apply] at hξR2
  rw [hξL, hF_pull, hξψ, hξR1, hξR2, hU]

/-- `(anisotropicFreeOp a).subInv z` commutes with pullback along any orthogonal symmetry
preserving `anisotropicSymbol a`, for every `z : ℂ`. -/
theorem subInv_anisotropicFreeOp_pullbackL2 {d : ℕ} (a : Fin d → ℝ≥0)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (z : ℂ) (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (anisotropicFreeOp a).subInv z (SobolevParity.pullbackL2 U ψ) =
      SobolevParity.pullbackL2 U ((anisotropicFreeOp a).subInv z ψ) := by
  by_cases hz : z ∈ (anisotropicFreeOp a).resolventSet
  · let F := MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
    apply F.injective
    apply Lp.ext_iff.mpr
    have hL := bochnerPlancherel_subInv_anisotropicFreeOp_apply_ae a hz
      (SobolevParity.pullbackL2 U ψ)
    have hR1 := SobolevParity.coeFn_pullbackL2_ae U (F ((anisotropicFreeOp a).subInv z ψ))
    have hR2 := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (bochnerPlancherel_subInv_anisotropicFreeOp_apply_ae a hz ψ)
    have hψR := SobolevParity.coeFn_pullbackL2_ae U (F ψ)
    have hF_pull : ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        F (SobolevParity.pullbackL2 U g) = SobolevParity.pullbackL2 U (F g) := fun g ↦ by
      simpa only [F, MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace_def] using
        bochnerPlancherelEquiv_pullbackL2 U g
    rw [hF_pull]
    filter_upwards [hL, hR1, hR2, hψR] with ξ hξL hξR1 hξR2 hξψ
    dsimp only [Function.comp_apply] at hξR2
    rw [hξL, hF_pull, hξψ, hξR1, hξR2, hU]
  · rw [LinearPMap.subInv_eq_zero_of_notMem_resolventSet hz, zero_apply, zero_apply, map_zero]

private theorem orthogonal_paritySubspace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x) (σ : SobolevParity.ParitySign) :
    (SobolevParity.paritySubspace S σ)ᗮ =
      SobolevParity.paritySubspace S (match σ with | .even => .odd | .odd => .even) := by
  have horth := Submodule.isOrtho_iff_inner_eq.mp (SobolevParity.isOrtho_paritySubspace_even_odd S)
  ext x
  cases σ with
  | even =>
    constructor
    · intro hx
      have hdecomp :
          x = SobolevParity.parityProj S .even x + SobolevParity.parityProj S .odd x := by
        have hsum := congrArg (fun T : H →L[ℂ] H ↦ T x) (SobolevParity.parityProj_even_add_odd S)
        simpa using hsum.symm
      have heven_zero : SobolevParity.parityProj S .even x = 0 := by
        rw [SobolevParity.parityProj_eq_starProjection S hS .even]
        exact (Submodule.starProjection_apply_eq_zero_iff
          (SobolevParity.paritySubspace S .even)).mpr hx
      rw [hdecomp, heven_zero, zero_add]
      exact SobolevParity.parityProj_apply_mem_paritySubspace S hS .odd x
    · intro hx y hy
      exact horth y hy x hx
  | odd =>
    constructor
    · intro hx
      have hdecomp :
          x = SobolevParity.parityProj S .even x + SobolevParity.parityProj S .odd x := by
        have hsum := congrArg (fun T : H →L[ℂ] H ↦ T x) (SobolevParity.parityProj_even_add_odd S)
        simpa using hsum.symm
      have hodd_zero : SobolevParity.parityProj S .odd x = 0 := by
        rw [SobolevParity.parityProj_eq_starProjection S hS .odd]
        exact (Submodule.starProjection_apply_eq_zero_iff (SobolevParity.paritySubspace S .odd)).mpr
          hx
      rw [hdecomp, hodd_zero, add_zero]
      exact SobolevParity.parityProj_apply_mem_paritySubspace S hS .even x
    · intro hx y hy
      rw [← inner_conj_symm, horth x hx y hy, map_zero]

private theorem isInvariant_anisotropicFreeOp_paritySubspace {d : ℕ} (a : Fin d → ℝ≥0)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU_sym : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (σ : SobolevParity.ParitySign) :
    (anisotropicFreeOp a).IsInvariant
      (SobolevParity.paritySubspace (SobolevParity.pullbackL2 U) σ) := by
  rw [LinearPMap.isInvariant_iff]
  intro ψ hψ
  rw [SobolevParity.mem_paritySubspace_iff] at hψ ⊢
  rw [← anisotropicFreeOp_pullbackL2 a hU_sym ψ]
  have hpair :
      (⟨SobolevParity.pullbackL2 U
            (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
          (pullbackL2_mem_anisotropicFreeOp_domain_iff a hU_sym
            (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))).mpr ψ.property⟩ :
          (anisotropicFreeOp a).domain) = (σ.sign : ℂ) • ψ :=
    Subtype.ext hψ
  rw [hpair]
  exact LinearPMap.map_smul (anisotropicFreeOp a) (σ.sign : ℂ) ψ

/-- For any involutive orthogonal symmetry `U` preserving `anisotropicSymbol a`, the even and odd
parity subspaces `SobolevParity.paritySubspace (SobolevParity.pullbackL2 U) σ` reduce
`anisotropicFreeOp a`. -/
theorem isReducing_anisotropicFreeOp_paritySubspace {d : ℕ} (a : Fin d → ℝ≥0)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU_inv : ∀ ξ, U (U ξ) = ξ)
    (hU_sym : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (σ : SobolevParity.ParitySign) :
    (anisotropicFreeOp a).IsReducing
      (SobolevParity.paritySubspace (SobolevParity.pullbackL2 U) σ) := by
  have hS : ∀ x, SobolevParity.pullbackL2 U (SobolevParity.pullbackL2 U x) = x :=
    SobolevParity.pullbackL2_involutive U hU_inv
  refine
    { starProjection_mem_domain := fun {x} hx ↦ ?_
      isInvariant := isInvariant_anisotropicFreeOp_paritySubspace a hU_sym σ
      isInvariant_orthogonal := ?_ }
  · rw [← SobolevParity.parityProj_eq_starProjection (SobolevParity.pullbackL2 U) hS σ,
      SobolevParity.parityProj_apply]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ hx (Submodule.smul_mem _ _ ?_))
    exact (pullbackL2_mem_anisotropicFreeOp_domain_iff a hU_sym x).mpr hx
  · rw [orthogonal_paritySubspace (SobolevParity.pullbackL2 U) hS σ]
    exact isInvariant_anisotropicFreeOp_paritySubspace a hU_sym _

/-- `(anisotropicFreeOp a).subInv z` leaves every parity subspace of an orthogonal symmetry
preserving `anisotropicSymbol a` invariant, for every `z : ℂ`. -/
theorem subInv_anisotropicFreeOp_mem_paritySubspace {d : ℕ} (a : Fin d → ℝ≥0)
    {U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hU_sym : ∀ ξ, anisotropicSymbol a (U ξ) = anisotropicSymbol a ξ)
    (z : ℂ) (σ : SobolevParity.ParitySign)
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hψ : ψ ∈ SobolevParity.paritySubspace (SobolevParity.pullbackL2 U) σ) :
    (anisotropicFreeOp a).subInv z ψ ∈
      SobolevParity.paritySubspace (SobolevParity.pullbackL2 U) σ := by
  rw [SobolevParity.mem_paritySubspace_iff] at hψ ⊢
  rw [← subInv_anisotropicFreeOp_pullbackL2 a hU_sym z ψ, hψ, map_smul]

/-- For every coordinate `i : Fin d`, the `i`-th coordinate-reflection parity subspace reduces
`anisotropicFreeOp a`. -/
theorem isReducing_anisotropicFreeOp_coordReflect {d : ℕ} (a : Fin d → ℝ≥0) (i : Fin d)
    (σ : SobolevParity.ParitySign) :
    (anisotropicFreeOp a).IsReducing
      (SobolevParity.paritySubspace (SobolevParity.pullbackL2 (coordReflect i)) σ) :=
  isReducing_anisotropicFreeOp_paritySubspace a (coordReflect_involutive i)
    (anisotropicSymbol_coordReflect a i) σ

/-- `(anisotropicFreeOp a).subInv z` leaves every coordinate-reflection parity subspace
invariant. -/
theorem subInv_anisotropicFreeOp_mem_coordReflect {d : ℕ} (a : Fin d → ℝ≥0) (i : Fin d)
    (z : ℂ) (σ : SobolevParity.ParitySign)
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hψ : ψ ∈ SobolevParity.paritySubspace (SobolevParity.pullbackL2 (coordReflect i)) σ) :
    (anisotropicFreeOp a).subInv z ψ ∈
      SobolevParity.paritySubspace (SobolevParity.pullbackL2 (coordReflect i)) σ :=
  subInv_anisotropicFreeOp_mem_paritySubspace a (anisotropicSymbol_coordReflect a i) z σ hψ

/-- Specialization to 2D: the `x`-parity subspace `SobolevParity.l2ParityX2D σ` reduces
`anisotropicFreeOp (anisotropicWeights2D ε)` for every `ε : ℝ`. -/
theorem isReducing_anisotropicFreeOp_anisotropicWeights2D_l2ParityX2D (ε : ℝ)
    (σ : SobolevParity.ParitySign) :
    (anisotropicFreeOp (anisotropicWeights2D ε)).IsReducing (SobolevParity.l2ParityX2D σ) := by
  have h := isReducing_anisotropicFreeOp_coordReflect (anisotropicWeights2D ε) 0 σ
  rw [coordReflect_two_zero_eq_reflectX2D, ← SobolevParity.reflectX2DL2_def] at h
  exact h

/-! ### 6. Compiled Spectral and Domain Witnesses -/

/-- Witness: `-1` lies in the resolvent set of the isotropic unit-weight Laplacian
`anisotropicFreeOp (fun _ : Fin d ↦ 1)`. -/
theorem neg_one_mem_resolventSet_anisotropicFreeOp_one {d : ℕ} :
    (-1 : ℂ) ∈ (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).resolventSet := by
  apply mem_resolventSet_anisotropicFreeOp
  rintro ⟨r, hr, heq⟩
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith [show (0 : ℝ) ≤ r from hr]

/-- Witness: `-1` does not belong to the spectrum of `anisotropicFreeOp (fun _ : Fin d ↦ 1)`. -/
theorem neg_one_notMem_spectrum_anisotropicFreeOp_one {d : ℕ} :
    (-1 : ℂ) ∉ (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).spectrum := by
  rw [LinearPMap.mem_spectrum_iff, not_not]
  exact neg_one_mem_resolventSet_anisotropicFreeOp_one

/-- Witness: `0` belongs to the spectrum of `anisotropicFreeOp (fun _ : Fin d ↦ 1)`. -/
theorem zero_mem_spectrum_anisotropicFreeOp_one {d : ℕ} :
    (0 : ℂ) ∈ (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).spectrum := by
  rcases d with _ | n
  · rw [spectrum_anisotropicFreeOp_eq_singleton_zero (fun i ↦ i.elim0)]
    rfl
  · rw [spectrum_anisotropicFreeOp_eq ⟨0, zero_lt_one⟩]
    exact ⟨0, le_rfl, Complex.ofReal_zero⟩

/-- Positive witness: `(anisotropicFreeOp (fun _ : Fin d ↦ 1)).subInv (-1)` is a nonzero
bounded operator. -/
theorem subInv_anisotropicFreeOp_one_neg_one_ne_zero {d : ℕ} :
    (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).subInv (-1) ≠ 0 := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  have hs_meas : MeasurableSet s := measurableSet_ball
  have hs_fin : volume s ≠ ⊤ := measure_ball_lt_top.ne
  have hs_pos : volume s ≠ 0 := Metric.isOpen_ball.measure_ne_zero volume ⟨0, by simp⟩
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp 2 hs_meas hs_fin (1 : ℂ)
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hnorm : ‖g‖ = 0 := by rw [hg0, norm_zero]
    have hval : ‖g‖ = (volume s).toReal ^ (1 / 2 : ℝ) * ‖(1 : ℂ)‖ := by
      simp [g, norm_indicatorConstLp, Measure.real_def]
    rw [hval, norm_one, mul_one] at hnorm
    have hvol_pos : 0 < (volume s).toReal := ENNReal.toReal_pos hs_pos hs_fin
    exact (Real.rpow_pos_of_pos hvol_pos _).ne' hnorm
  intro hR0
  have hsub := LinearPMap.apply_subInv_sub
    (neg_one_mem_resolventSet_anisotropicFreeOp_one (d := d)) g
  have hRg : (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).subInv (-1) g = 0 :=
    congrArg (fun T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦ T g) hR0
  have hdom_mem :
      (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).subInv (-1) g ∈
        (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).domain :=
    LinearPMap.subInv_apply_mem_domain neg_one_mem_resolventSet_anisotropicFreeOp_one g
  have hsub0 :
      anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))
        ⟨(anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).subInv (-1) g, hdom_mem⟩ = 0 := by
    have hpair :
        (⟨(anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).subInv (-1) g, hdom_mem⟩ :
          (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).domain) = 0 :=
      Subtype.ext hRg
    rw [hpair]
    exact LinearPMap.map_zero (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0)))
  rw [hsub0, hRg, smul_zero, sub_zero] at hsub
  exact hg_ne hsub.symm

/-- Positive witness: there exists a nonzero element in the domain of
`anisotropicFreeOp (fun _ : Fin d ↦ 1)`. -/
theorem exists_nonzero_mem_anisotropicFreeOp_one_domain {d : ℕ} :
    ∃ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ψ ∈ (anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).domain ∧ ψ ≠ 0 := by
  by_contra h
  push Not at h
  apply subInv_anisotropicFreeOp_one_neg_one_ne_zero (d := d)
  apply ContinuousLinearMap.ext
  intro f
  simp only [zero_apply]
  exact h ((anisotropicFreeOp (fun _ : Fin d ↦ (1 : ℝ≥0))).subInv (-1) f)
    (LinearPMap.subInv_apply_mem_domain neg_one_mem_resolventSet_anisotropicFreeOp_one f)

end PaperLib.Analysis.UnboundedOperator

end
