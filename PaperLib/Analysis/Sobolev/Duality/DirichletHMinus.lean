/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Slab

/-!
# Dirichlet $H^1_0$ and Dual $H^{-1}$ Hilbert Spaces, $L^2$-Embedding, and Eigenmode Parseval

This module constructs the Dirichlet-gradient Hilbert space
`PaperLib.Analysis.Sobolev.Duality.DirichletH1` on an open set `Ω ⊆ E` whenever the Dirichlet form
`W1p0.dirichletForm volume Ω` is coercive (in particular, on any bounded open set in a nontrivial
finite-dimensional real inner-product space via
`PaperLib.Analysis.Sobolev.Duality.isCoercive_dirichletForm_of_isBounded`), together with its dual
Hilbert space `PaperLib.Analysis.Sobolev.Duality.DirichletHMinus` equipped with the Riesz Laplacian
isometry `PaperLib.Analysis.Sobolev.Duality.dirichletLaplacianLI` and the canonical dense injective
embedding `PaperLib.Analysis.Sobolev.Duality.lpToDirichletHMinus` of $L^2(\Omega)$ into
$H^{-1}(\Omega)$. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.Sobolev.Duality.DirichletH1`: the Dirichlet-gradient Hilbert space wrapping
  `W1p0 volume Ω 2` with inner product `⟪u, v⟫_ℝ = W1p0.dirichletForm volume Ω u.toW1p0 v.toW1p0`,
  together with `PaperLib.Analysis.Sobolev.Duality.dirichletH1Core`, the continuous linear
  equivalence `PaperLib.Analysis.Sobolev.Duality.dirichletH1Equiv`, and the weak-gradient isometry
  `PaperLib.Analysis.Sobolev.Duality.dirichletGradLI`.
- `PaperLib.Analysis.Sobolev.Duality.DirichletHMinus`: the dual Hilbert space $H^{-1}(\Omega)$
  wrapping `StrongDual ℝ (DirichletH1 hcoercive)` with Fréchet–Riesz Dirichlet Laplacian isometry
  `PaperLib.Analysis.Sobolev.Duality.dirichletLaplacianLI`.
- `PaperLib.Analysis.Sobolev.Duality.lpToDirichletHMinus`: the canonical continuous linear embedding
  `L²(Ω) →L[ℝ] DirichletHMinus hcoercive`.
- `PaperLib.Analysis.Sobolev.Duality.dirichletHMinusEigenbasis`: the Hilbert basis of
  `DirichletHMinus hcoercive` formed by scaled Dirichlet eigenmodes.

## Main results

- `PaperLib.Analysis.Sobolev.Duality.mul_norm_sq_le_dirichletForm_self_of_subset_ball`,
  `PaperLib.Analysis.Sobolev.Duality.isCoercive_dirichletForm_of_isBounded`: quantitative ball
  Poincaré coercivity and bounded-domain coercivity of `W1p0.dirichletForm volume Ω` on arbitrary
  nontrivial finite-dimensional real inner-product spaces.
- `PaperLib.Analysis.Sobolev.Duality.norm_dirichletH1_le`,
  `PaperLib.Analysis.Sobolev.Duality.sqrt_mul_norm_toW1p0_le`: two-sided quantitative norm
  equivalence bounds between `DirichletH1 hcoercive` and `W1p0 volume Ω 2`.
- `PaperLib.Analysis.Sobolev.Duality.lpToDirichletHMinus_injective`,
  `PaperLib.Analysis.Sobolev.Duality.denseRange_lpToDirichletHMinus`: injectivity and dense range
  of the canonical embedding $L^2(\Omega) \hookrightarrow H^{-1}(\Omega)$.
- `PaperLib.Analysis.Sobolev.Duality.inner_lpToDirichletHMinus_left`,
  `PaperLib.Analysis.Sobolev.Duality.inner_lpToDirichletHMinus_right`: Riesz-preimage pairing
  formulas for `lpToDirichletHMinus`.
- `PaperLib.Analysis.Sobolev.Duality.dirichletHMinus_orthonormal_eigenmodes`,
  `PaperLib.Analysis.Sobolev.Duality.dirichletHMinus_parseval_eigenmodes`,
  `PaperLib.Analysis.Sobolev.Duality.dirichletHMinus_parseval_eval_eigenmodes`,
  `PaperLib.Analysis.Sobolev.Duality.hasSum_sq_lpToDirichletHMinus_eigenmodes`: eigenmode
  orthonormality and Parseval identities in $H^{-1}(\Omega)$.
- `PaperLib.Analysis.Sobolev.Duality.unitSquare_dirichletHMinus_nontrivial`: positive non-vacuity
  witness on the planar unit square $(0, 1)^2$.

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, Vol. 19,
  American Mathematical Society, 2010, §5.9.1 & §6.5. DOI: `10.1090/gsm/019`.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Universitext,
  Springer New York, 2011, Ch. 8–9. DOI: `10.1007/978-0-387-70914-7`.
- J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, Vol. 96,
  Springer New York, 1985, Ch. I. DOI: `10.1007/978-1-4757-3828-5`.
- J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Grundlehren der mathematischen Wissenschaften, Vol. 181, Springer Berlin Heidelberg, 1972,
  Ch. 1. DOI: `10.1007/978-3-642-65161-8`.
- G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics, Vol. 181,
  American Mathematical Society, 2017, Ch. 11–13. DOI: `10.1090/gsm/181`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev.Duality

open Bornology Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal Gradient InnerProductSpace

section BoundedCoercivity

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

private lemma testFunction_norm_value_le_of_subset_ball {c : E} {R : ℝ}
    (hΩ : (Ω : Set E) ⊆ Metric.ball c R) (φ : TestFunction Ω ℝ ⊤) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ≤
      max (2 * R) 0 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ := by
  have hpos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set n : ℕ := Module.finrank ℝ E - 1
  have hn : Module.finrank ℝ E = n + 1 := (Nat.sub_add_cancel hpos).symm
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := b.repr
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := φ ∘ e.symm
  have hcont : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).comp e.symm.contDiff
  have hsupp : Function.support ψ ⊆ Metric.ball (e c) R := by
    intro y hy
    have hmem : e.symm y ∈ Ω := φ.tsupport_subset (subset_tsupport _ hy)
    have hball : dist (e.symm y) c < R := Metric.mem_ball.mp (hΩ hmem)
    rw [Metric.mem_ball, ← e.symm.dist_map y (e c), e.symm_apply_apply]
    exact hball
  have hpoinc : eLpNorm ψ 2 volume ≤ ENNReal.ofReal (2 * R) * eLpNorm (fderiv ℝ ψ) 2 volume :=
    eLpNorm_le_eLpNorm_fderiv_of_support_subset_ball hcont hsupp (by norm_num)
  have hmp : MeasurePreserving e.symm volume volume := b.measurePreserving_repr_symm
  have hL : eLpNorm ψ 2 volume = eLpNorm (φ : E → ℝ) 2 (volume.restrict Ω) := by
    have h1 : eLpNorm (φ ∘ e.symm) 2 volume = eLpNorm (φ : E → ℝ) 2 volume :=
      eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable hmp
    have hind : (Ω : Set E).indicator (φ : E → ℝ) = φ := by
      ext x
      by_cases hx : x ∈ (Ω : Set E)
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx]
        symm
        by_contra hne
        exact hx (φ.tsupport_subset (subset_tsupport _ hne))
    rw [h1, ← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet, hind]
  have hgrad_cont : Continuous (fun x ↦ gradient (φ : E → ℝ) x) := by
    have hfd : Continuous (fderiv ℝ (φ : E → ℝ)) := φ.contDiff.continuous_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd
  have hR : eLpNorm (fderiv ℝ ψ) 2 volume =
      eLpNorm (fun x ↦ gradient (φ : E → ℝ) x) 2 (volume.restrict Ω) := by
    have hnorm : ∀ y, ‖fderiv ℝ ψ y‖ = ‖gradient (φ : E → ℝ) (e.symm y)‖ := fun y ↦ by
      have hd1 : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) (e.symm y)) (e.symm y) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hd2 : HasFDerivAt (e.symm : EuclideanSpace ℝ (Fin (n + 1)) → E)
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap y :=
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      have hf : fderiv ℝ ψ y = (fderiv ℝ (φ : E → ℝ) (e.symm y)).comp
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
        (hd1.comp y hd2).fderiv
      rw [hf]
      have hop : ‖(fderiv ℝ (φ : E → ℝ) (e.symm y)).comp
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ =
          ‖fderiv ℝ (φ : E → ℝ) (e.symm y)‖ :=
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (fderiv ℝ (φ : E → ℝ) (e.symm y)) e.symm
      rw [hop, TauCeti.norm_gradient_eq_norm_fderiv]
    have h1 : eLpNorm (fderiv ℝ ψ) 2 volume =
        eLpNorm (fun y ↦ gradient (φ : E → ℝ) (e.symm y)) 2 volume := by
      have hf1 : AEStronglyMeasurable (fderiv ℝ ψ) volume :=
        (hcont.continuous_fderiv one_ne_zero).aestronglyMeasurable
      have hf2 : AEStronglyMeasurable (fun y ↦ gradient (φ : E → ℝ) (e.symm y)) volume :=
        (hgrad_cont.comp e.symm.continuous).aestronglyMeasurable
      rw [← eLpNorm_norm (hf := hf1), ← eLpNorm_norm (hf := hf2)]
      congr 1
      ext y
      exact hnorm y
    have h2 : eLpNorm (fun y ↦ gradient (φ : E → ℝ) (e.symm y)) 2 volume =
        eLpNorm (fun x ↦ gradient (φ : E → ℝ) x) 2 volume :=
      eLpNorm_comp_measurePreserving hgrad_cont.aestronglyMeasurable hmp
    have hind : (Ω : Set E).indicator (fun x ↦ gradient (φ : E → ℝ) x) =
        fun x ↦ gradient (φ : E → ℝ) x := by
      ext x
      by_cases hx : x ∈ (Ω : Set E)
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx]
        symm
        exact TauCeti.gradient_of_notMem_tsupport (fun hmem ↦ hx (φ.tsupport_subset hmem))
    rw [h1, h2, ← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
      hind]
  rw [hL, hR] at hpoinc
  have hlt2 : eLpNorm (fun x ↦ gradient (φ : E → ℝ) x) 2 (volume.restrict Ω) < ⊤ := by
    have hts : HasCompactSupport (fun x ↦ gradient (φ : E → ℝ) x) := by
      refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport ?_
      intro x hx
      by_contra hnot
      exact hx (TauCeti.gradient_of_notMem_tsupport hnot)
    exact (hgrad_cont.memLp_of_hasCompactSupport hts).eLpNorm_lt_top
  rw [W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ, norm_testFunctionLp,
    norm_gradientTestFunctionLp]
  have hfin : ENNReal.ofReal (2 * R) *
      eLpNorm (fun x ↦ gradient (φ : E → ℝ) x) 2 (volume.restrict Ω) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt2.ne
  have hle := ENNReal.toReal_mono hfin hpoinc
  rw [ENNReal.toReal_mul] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  by_cases hR0 : 0 ≤ 2 * R
  · rw [ENNReal.toReal_ofReal hR0, max_eq_left hR0]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hR0), ENNReal.toReal_zero,
      max_eq_right (le_of_not_ge hR0)]

private lemma norm_value_le_of_subset_ball {c : E} {R : ℝ}
    (hΩ : (Ω : Set E) ⊆ Metric.ball c R) {u : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Ω 2) :
    ‖W1p.value u‖ ≤ max (2 * R) 0 * ‖W1p.gradient u‖ := by
  let s : Set (W1p volume Ω 2) :=
    {v | ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) v‖ ≤
      max (2 * R) 0 * ‖W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) v‖}
  have hs : IsClosed s :=
    isClosed_le (continuous_norm.comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous)
      (continuous_const.mul
        (continuous_norm.comp (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous))
  have htest : ∀ φ : TestFunction Ω ℝ ⊤, W1p.ofTestFunctionₗ volume Ω 2 φ ∈ s := fun φ ↦ by
    simpa only [s, mem_ofPred_eq, W1p.valueL_apply, W1p.gradientL_apply] using
      testFunction_norm_value_le_of_subset_ball hΩ φ
  simpa only [s, mem_ofPred_eq, W1p.valueL_apply, W1p.gradientL_apply] using
    w1p0Submodule_subset_of_isClosed hs htest hu

/-- **Quantitative ball Poincaré coercivity of the Dirichlet form.** Whenever an open set `Ω ⊆ E`
in a nontrivial finite-dimensional real inner-product space lies in `Metric.ball c R`, every
`u ∈ W1p0 volume Ω 2` satisfies `(1 + 4 * R ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ W1p0.dirichletForm volume Ω u u`. -/
theorem mul_norm_sq_le_dirichletForm_self_of_subset_ball {c : E} {R : ℝ}
    (hΩ : (Ω : Set E) ⊆ Metric.ball c R) (u : W1p0 volume Ω 2) :
    (1 + 4 * R ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ W1p0.dirichletForm volume Ω u u := by
  have hnorm_sq : ‖u‖ ^ 2 =
      ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 + ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1p volume Ω 2)
  have hpoinc : ‖W1p.value (u : W1p volume Ω 2)‖ ≤
      max (2 * R) 0 * ‖W1p.gradient (u : W1p volume Ω 2)‖ :=
    norm_value_le_of_subset_ball hΩ u.property
  have hmax : max (2 * R) 0 ^ 2 ≤ 4 * R ^ 2 := by
    rcases le_total (2 * R) 0 with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hpos : 0 < 1 + 4 * R ^ 2 := by positivity
  rw [W1p0.dirichletForm_apply_self, hnorm_sq, inv_mul_le_iff₀ hpos]
  have hsq : ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
      max (2 * R) 0 ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
    have hmul := mul_le_mul hpoinc hpoinc (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    linarith [sq (‖W1p.value (u : W1p volume Ω 2)‖), sq (max (2 * R) 0),
      sq (‖W1p.gradient (u : W1p volume Ω 2)‖)]
  nlinarith [sq_nonneg ‖W1p.gradient (u : W1p volume Ω 2)‖]

/-- **Coercivity of the Dirichlet form on bounded domains.** Any bounded open subset `Ω ⊆ E` of a
nontrivial finite-dimensional real inner-product space lies in a ball `Metric.ball 0 R`, so
Poincaré's inequality yields coercivity of `W1p0.dirichletForm volume Ω`. -/
theorem isCoercive_dirichletForm_of_isBounded (hΩ : IsBounded (Ω : Set E)) :
    IsCoercive (W1p0.dirichletForm volume Ω) := by
  obtain ⟨R, hball⟩ := hΩ.subset_ball 0
  refine ⟨(1 + 4 * R ^ 2)⁻¹, by positivity, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact mul_norm_sq_le_dirichletForm_self_of_subset_ball hball u

end BoundedCoercivity

section DirichletH1Space

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The homogeneous-gradient Hilbert space $H^1_0(\Omega)$ wrapping `W1p0 volume Ω 2`, endowed with
the Dirichlet inner product `⟪u, v⟫_ℝ = W1p0.dirichletForm volume Ω u.toW1p0 v.toW1p0` when the
Dirichlet form is coercive. -/
@[ext]
structure DirichletH1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (hcoercive : IsCoercive (W1p0.dirichletForm volume Ω)) where
  /-- The underlying Sobolev element in `W1p0 volume Ω 2`. -/
  toW1p0 : W1p0 volume Ω 2

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  (hcoercive : IsCoercive (W1p0.dirichletForm volume Ω))

instance : Zero (DirichletH1 hcoercive) := ⟨⟨0⟩⟩

instance : Add (DirichletH1 hcoercive) := ⟨fun u v ↦ ⟨u.toW1p0 + v.toW1p0⟩⟩

instance : Neg (DirichletH1 hcoercive) := ⟨fun u ↦ ⟨-u.toW1p0⟩⟩

instance : Sub (DirichletH1 hcoercive) := ⟨fun u v ↦ ⟨u.toW1p0 - v.toW1p0⟩⟩

instance : SMul ℝ (DirichletH1 hcoercive) := ⟨fun c u ↦ ⟨c • u.toW1p0⟩⟩

instance : AddCommGroup (DirichletH1 hcoercive) where
  add_assoc _ _ _ := DirichletH1.ext (add_assoc _ _ _)
  zero_add _ := DirichletH1.ext (zero_add _)
  add_zero _ := DirichletH1.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := DirichletH1.ext (neg_add_cancel _)
  add_comm _ _ := DirichletH1.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DirichletH1.ext (sub_eq_add_neg _ _)

instance : Module ℝ (DirichletH1 hcoercive) where
  one_smul _ := DirichletH1.ext (one_smul _ _)
  mul_smul _ _ _ := DirichletH1.ext (mul_smul _ _ _)
  smul_zero _ := DirichletH1.ext (smul_zero _)
  smul_add _ _ _ := DirichletH1.ext (smul_add _ _ _)
  add_smul _ _ _ := DirichletH1.ext (add_smul _ _ _)
  zero_smul _ := DirichletH1.ext (zero_smul _ _)

@[simp] theorem toW1p0_zero : ((0 : DirichletH1 hcoercive)).toW1p0 = 0 := rfl

@[simp] theorem toW1p0_add (u v : DirichletH1 hcoercive) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := rfl

@[simp] theorem toW1p0_neg (u : DirichletH1 hcoercive) : (-u).toW1p0 = -u.toW1p0 := rfl

@[simp] theorem toW1p0_sub (u v : DirichletH1 hcoercive) :
    (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := rfl

@[simp] theorem toW1p0_smul (c : ℝ) (u : DirichletH1 hcoercive) :
    (c • u).toW1p0 = c • u.toW1p0 := rfl

/-- Core inner-product data on `DirichletH1 hcoercive` induced by `W1p0.dirichletForm`. -/
@[expose, instance_reducible]
def dirichletH1Core : InnerProductSpace.Core ℝ (DirichletH1 hcoercive) where
  inner u v := W1p0.dirichletForm volume Ω u.toW1p0 v.toW1p0
  conj_inner_symm u v := by
    simp only [conj_trivial, W1p0.dirichletForm_apply]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, W1p0.dirichletForm_apply_self]
    positivity
  add_left u v w := by
    simp only [toW1p0_add, map_add, add_apply]
  smul_left u v r := by
    simp only [toW1p0_smul, map_smul, smul_apply, smul_eq_mul, conj_trivial]
  definite u hu := by
    have hC := hcoercive.choose_spec.1
    have hle := hcoercive.choose_spec.2
    have h0 : hcoercive.choose * ‖u.toW1p0‖ ^ 2 ≤ 0 := by
      have h1 := (hle u.toW1p0).trans hu.le
      rwa [mul_assoc, ← sq] at h1
    have hsq0 : ‖u.toW1p0‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h0 hC
    have hnorm : ‖u.toW1p0‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact DirichletH1.ext (norm_eq_zero.mp hnorm)

instance : NormedAddCommGroup (DirichletH1 hcoercive) :=
  (dirichletH1Core hcoercive).toNormedAddCommGroup

instance : InnerProductSpace ℝ (DirichletH1 hcoercive) :=
  InnerProductSpace.ofCore (dirichletH1Core hcoercive).toCore

/-- The inner product on `DirichletH1 hcoercive` is the Dirichlet form `∫_Ω ⟪∇u, ∇v⟫`. -/
@[simp, grind =]
theorem inner_dirichletH1_eq (u v : DirichletH1 hcoercive) :
    ⟪u, v⟫_ℝ = W1p0.dirichletForm volume Ω u.toW1p0 v.toW1p0 := rfl

/-- The squared norm on `DirichletH1 hcoercive` equals `‖∇u‖_{L²(Ω)}²`. -/
theorem norm_sq_dirichletH1_eq (u : DirichletH1 hcoercive) :
    ‖u‖ ^ 2 = ‖W1p.gradient (u.toW1p0 : W1p volume Ω 2)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_dirichletH1_eq, W1p0.dirichletForm_apply_self]

/-- The norm on `DirichletH1 hcoercive` equals `‖∇u‖_{L²(Ω)}`. -/
@[simp]
theorem norm_dirichletH1_eq (u : DirichletH1 hcoercive) :
    ‖u‖ = ‖W1p.gradient (u.toW1p0 : W1p volume Ω 2)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact norm_sq_dirichletH1_eq hcoercive u

/-- Upper norm comparison `‖u‖_{H¹₀,D} ≤ ‖u.toW1p0‖_{H¹}`. -/
theorem norm_dirichletH1_le (u : DirichletH1 hcoercive) :
    ‖u‖ ≤ ‖u.toW1p0‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_dirichletH1_eq]
  exact W1p0.dirichletForm_apply_self_le u.toW1p0

/-- Quantitative lower norm comparison `√c * ‖u.toW1p0‖_{H¹} ≤ ‖u‖_{H¹₀,D}` for any coercivity
constant `c ≥ 0` of `W1p0.dirichletForm volume Ω`. -/
theorem sqrt_mul_norm_toW1p0_le {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ w : W1p0 volume Ω 2, c * ‖w‖ * ‖w‖ ≤ W1p0.dirichletForm volume Ω w w)
    (u : DirichletH1 hcoercive) :
    Real.sqrt c * ‖u.toW1p0‖ ≤ ‖u‖ := by
  have hsq : c * ‖u.toW1p0‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u, inner_dirichletH1_eq, sq, ← mul_assoc]
    exact hle u.toW1p0
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hc]
  exact hsq

/-- Canonical continuous linear equivalence between `DirichletH1 hcoercive` and `W1p0 volume Ω 2`.
Coercivity and energy boundedness identify the Dirichlet-gradient norm with the ambient $H^1$
norm. -/
def dirichletH1Equiv : DirichletH1 hcoercive ≃L[ℝ] W1p0 volume Ω 2 where
  toFun := DirichletH1.toW1p0
  invFun := DirichletH1.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    let toLin : DirichletH1 hcoercive →ₗ[ℝ] W1p0 volume Ω 2 :=
      { toFun := DirichletH1.toW1p0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let C := hcoercive.choose
    have hC : 0 < C := hcoercive.choose_spec.1
    have hbd : ∀ u : DirichletH1 hcoercive, ‖toLin u‖ ≤ (Real.sqrt C)⁻¹ * ‖u‖ := fun u ↦ by
      rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hC), mul_comm]
      exact sqrt_mul_norm_toW1p0_le hcoercive hC.le hcoercive.choose_spec.2 u
    exact (toLin.mkContinuous (Real.sqrt C)⁻¹ hbd).continuous
  continuous_invFun := by
    let invLin : W1p0 volume Ω 2 →ₗ[ℝ] DirichletH1 hcoercive :=
      { toFun := DirichletH1.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hbd : ∀ w : W1p0 volume Ω 2, ‖invLin w‖ ≤ 1 * ‖w‖ := fun w ↦ by
      rw [one_mul]
      exact norm_dirichletH1_le hcoercive ⟨w⟩
    exact (invLin.mkContinuous 1 hbd).continuous

@[simp, grind =]
theorem dirichletH1Equiv_apply (u : DirichletH1 hcoercive) :
    dirichletH1Equiv hcoercive u = u.toW1p0 := by rfl

@[simp, grind =]
theorem dirichletH1Equiv_symm_apply (w : W1p0 volume Ω 2) :
    ((dirichletH1Equiv hcoercive).symm w).toW1p0 = w := by rfl

instance : CompleteSpace (DirichletH1 hcoercive) := by
  let e := dirichletH1Equiv hcoercive
  let u : DirichletH1 hcoercive ≃ᵤ W1p0 volume Ω 2 :=
    ⟨e.toEquiv, e.toContinuousLinearMap.uniformContinuous,
      e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact u.completeSpace_iff.2 inferInstance

instance : SeparableSpace (DirichletH1 hcoercive) := by
  have : SeparableSpace (W1p0 volume Ω 2) := W1p0.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ∞)
  exact (dirichletH1Equiv hcoercive).symm.surjective.denseRange.separableSpace
    (dirichletH1Equiv hcoercive).symm.continuous

/-- The weak-gradient linear isometry `DirichletH1 hcoercive →ₗᵢ[ℝ] L²(Ω; E)`. -/
def dirichletGradLI : DirichletH1 hcoercive →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) where
  toLinearMap :=
    { toFun := fun u ↦ W1p0.gradientL u.toW1p0
      map_add' := fun u v ↦ by simp only [toW1p0_add, map_add]
      map_smul' := fun c u ↦ by simp only [toW1p0_smul, map_smul, RingHom.id_apply] }
  norm_map' u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, W1p0.gradientL_apply, norm_dirichletH1_eq]

theorem dirichletGradLI_def (u : DirichletH1 hcoercive) :
    dirichletGradLI hcoercive u = W1p0.gradientL u.toW1p0 := by rfl

@[simp, grind =]
theorem dirichletGradLI_apply (u : DirichletH1 hcoercive) :
    dirichletGradLI hcoercive u = W1p.gradient (u.toW1p0 : W1p volume Ω 2) := by
  rw [dirichletGradLI_def, W1p0.gradientL_apply]

end

end DirichletH1Space

section DirichletSpaces

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The dual Hilbert space $H^{-1}(\Omega)$ wrapping `StrongDual ℝ (DirichletH1 hcoercive)`,
equipped with the Hilbert structure transferred from `DirichletH1 hcoercive` via the Fréchet–Riesz
Laplacian isometry. -/
@[ext]
structure DirichletHMinus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (hcoercive : IsCoercive (W1p0.dirichletForm volume Ω)) where
  /-- The underlying continuous linear functional in `(DirichletH1 hcoercive)*`. -/
  toStrongDual : StrongDual ℝ (DirichletH1 hcoercive)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  (hcoercive : IsCoercive (W1p0.dirichletForm volume Ω))

instance : Zero (DirichletHMinus hcoercive) := ⟨⟨0⟩⟩

instance : Add (DirichletHMinus hcoercive) := ⟨fun φ ψ ↦ ⟨φ.toStrongDual + ψ.toStrongDual⟩⟩

instance : Neg (DirichletHMinus hcoercive) := ⟨fun φ ↦ ⟨-φ.toStrongDual⟩⟩

instance : Sub (DirichletHMinus hcoercive) := ⟨fun φ ψ ↦ ⟨φ.toStrongDual - ψ.toStrongDual⟩⟩

instance : SMul ℝ (DirichletHMinus hcoercive) := ⟨fun c φ ↦ ⟨c • φ.toStrongDual⟩⟩

instance : AddCommGroup (DirichletHMinus hcoercive) where
  add_assoc _ _ _ := DirichletHMinus.ext (add_assoc _ _ _)
  zero_add _ := DirichletHMinus.ext (zero_add _)
  add_zero _ := DirichletHMinus.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := DirichletHMinus.ext (neg_add_cancel _)
  add_comm _ _ := DirichletHMinus.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DirichletHMinus.ext (sub_eq_add_neg _ _)

instance : Module ℝ (DirichletHMinus hcoercive) where
  one_smul _ := DirichletHMinus.ext (one_smul _ _)
  mul_smul _ _ _ := DirichletHMinus.ext (mul_smul _ _ _)
  smul_zero _ := DirichletHMinus.ext (smul_zero _)
  smul_add _ _ _ := DirichletHMinus.ext (smul_add _ _ _)
  add_smul _ _ _ := DirichletHMinus.ext (add_smul _ _ _)
  zero_smul _ := DirichletHMinus.ext (zero_smul _ _)

@[simp] theorem toStrongDual_zero : ((0 : DirichletHMinus hcoercive)).toStrongDual = 0 := rfl

@[simp] theorem toStrongDual_add (φ ψ : DirichletHMinus hcoercive) :
    (φ + ψ).toStrongDual = φ.toStrongDual + ψ.toStrongDual := rfl

@[simp] theorem toStrongDual_neg (φ : DirichletHMinus hcoercive) :
    (-φ).toStrongDual = -φ.toStrongDual := rfl

@[simp] theorem toStrongDual_sub (φ ψ : DirichletHMinus hcoercive) :
    (φ - ψ).toStrongDual = φ.toStrongDual - ψ.toStrongDual := rfl

@[simp] theorem toStrongDual_smul (c : ℝ) (φ : DirichletHMinus hcoercive) :
    (c • φ).toStrongDual = c • φ.toStrongDual := rfl

instance : NormedAddCommGroup (DirichletHMinus hcoercive) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ‖φ.toStrongDual‖
      map_zero' := norm_zero (E := StrongDual ℝ (DirichletH1 hcoercive))
      neg' := fun φ ↦ norm_neg φ.toStrongDual
      add_le' := fun φ ψ ↦ norm_add_le φ.toStrongDual ψ.toStrongDual
      eq_zero_of_map_eq_zero' := fun φ h ↦
        DirichletHMinus.ext ((norm_eq_zero (a := φ.toStrongDual)).mp h) }

instance : InnerProductSpace ℝ (DirichletHMinus hcoercive) :=
  { (inferInstance : Module ℝ (DirichletHMinus hcoercive)) with
    norm_smul_le := fun c φ ↦ by
      change ‖(c • φ).toStrongDual‖ ≤ ‖c‖ * ‖φ.toStrongDual‖
      rw [toStrongDual_smul]
      exact ContinuousLinearMap.opNorm_smul_le c φ.toStrongDual
    inner := fun φ ψ ↦
      ψ.toStrongDual ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ.toStrongDual)
    norm_sq_eq_re_inner := fun φ ↦ by
      change ‖φ.toStrongDual‖ ^ 2 = RCLike.re (φ.toStrongDual
        ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ.toStrongDual))
      rw [RCLike.re_to_real, ← (InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm.norm_map,
        ← real_inner_self_eq_norm_sq, InnerProductSpace.toDual_symm_apply]
    conj_inner_symm := fun φ ψ ↦ by
      change starRingEnd ℝ (φ.toStrongDual
          ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm ψ.toStrongDual)) =
        ψ.toStrongDual ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ.toStrongDual)
      rw [conj_trivial, ← InnerProductSpace.toDual_symm_apply,
        ← InnerProductSpace.toDual_symm_apply, real_inner_comm]
    add_left := fun φ₁ φ₂ ψ ↦ by
      change ψ.toStrongDual
          ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm (φ₁ + φ₂).toStrongDual) =
        ψ.toStrongDual ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ₁.toStrongDual) +
          ψ.toStrongDual ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ₂.toStrongDual)
      rw [toStrongDual_add, map_add, map_add]
    smul_left := fun φ ψ r ↦ by
      change ψ.toStrongDual
          ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm (r • φ).toStrongDual) =
        starRingEnd ℝ r *
          ψ.toStrongDual ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ.toStrongDual)
      rw [toStrongDual_smul, map_smul, map_smul, smul_eq_mul, conj_trivial] }

/-- The operator norm on `DirichletHMinus hcoercive` equals the dual operator norm of its
underlying functional. -/
@[simp]
theorem norm_dirichletHMinus_eq (φ : DirichletHMinus hcoercive) : ‖φ‖ = ‖φ.toStrongDual‖ := by rfl

/-- The Fréchet–Riesz Dirichlet Laplacian isometry
`DirichletH1 hcoercive ≃ₗᵢ[ℝ] DirichletHMinus hcoercive`. -/
def dirichletLaplacianLI : DirichletH1 hcoercive ≃ₗᵢ[ℝ] DirichletHMinus hcoercive :=
  { toLinearEquiv :=
      { toFun := fun u ↦ ⟨InnerProductSpace.toDual ℝ (DirichletH1 hcoercive) u⟩
        invFun := fun φ ↦ (InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm φ.toStrongDual
        left_inv := fun u ↦ (InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).symm_apply_apply u
        right_inv := fun φ ↦ DirichletHMinus.ext
          ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).apply_symm_apply φ.toStrongDual)
        map_add' := fun _ _ ↦ DirichletHMinus.ext (by ext v; simp)
        map_smul' := fun _ _ ↦ DirichletHMinus.ext (by ext v; simp) }
    norm_map' := fun u ↦ (norm_dirichletHMinus_eq hcoercive _).trans
      ((InnerProductSpace.toDual ℝ (DirichletH1 hcoercive)).norm_map u) }

theorem dirichletLaplacianLI_def (u : DirichletH1 hcoercive) :
    dirichletLaplacianLI hcoercive u = ⟨InnerProductSpace.toDual ℝ (DirichletH1 hcoercive) u⟩ := by
  rfl

/-- Applying `dirichletLaplacianLI hcoercive` yields the Dirichlet inner-product functional. -/
@[simp, grind =]
theorem dirichletLaplacianLI_apply (u v : DirichletH1 hcoercive) :
    (dirichletLaplacianLI hcoercive u).toStrongDual v = ⟪u, v⟫_ℝ := by
  rw [dirichletLaplacianLI_def, InnerProductSpace.toDual_apply_apply]

/-- Pairing a dual element `φ` with `v : DirichletH1 hcoercive` equals the `DirichletH1` inner
product with `dirichletLaplacianLI.symm φ`. -/
theorem dirichletLaplacianLI_symm_apply (φ : DirichletHMinus hcoercive)
    (v : DirichletH1 hcoercive) :
    ⟪(dirichletLaplacianLI hcoercive).symm φ, v⟫_ℝ = φ.toStrongDual v := by
  rw [← dirichletLaplacianLI_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The inner product on `DirichletHMinus hcoercive` equals evaluation of `ψ` on
`dirichletLaplacianLI.symm φ`. -/
@[simp]
theorem inner_dirichletHMinus_eq (φ ψ : DirichletHMinus hcoercive) :
    ⟪φ, ψ⟫_ℝ = ψ.toStrongDual ((dirichletLaplacianLI hcoercive).symm φ) := by rfl

instance : CompleteSpace (DirichletHMinus hcoercive) := by
  let e := dirichletLaplacianLI hcoercive
  let u : DirichletH1 hcoercive ≃ᵤ DirichletHMinus hcoercive :=
    ⟨e.toEquiv, e.isometry.uniformContinuous, e.symm.isometry.uniformContinuous⟩
  exact u.completeSpace_iff.1 inferInstance

instance : SeparableSpace (DirichletHMinus hcoercive) :=
  (dirichletLaplacianLI hcoercive).surjective.denseRange.separableSpace
    (dirichletLaplacianLI hcoercive).continuous

end DirichletSpaces

section LpEmbedding

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  (hcoercive : IsCoercive (W1p0.dirichletForm volume Ω))

/-- Canonical continuous linear embedding `L²(Ω) →L[ℝ] DirichletHMinus hcoercive` sending `f` to the
functional `u ↦ ⟪f, W1p0.valueL u.toW1p0⟫_ℝ`. -/
def lpToDirichletHMinus :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] DirichletHMinus hcoercive :=
  let valMap : DirichletH1 hcoercive →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
      (dirichletH1Equiv hcoercive).toContinuousLinearMap
  let toHMinus : StrongDual ℝ (DirichletH1 hcoercive) →L[ℝ] DirichletHMinus hcoercive :=
    LinearMap.mkContinuous
      { toFun := DirichletHMinus.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun T ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_dirichletHMinus_eq]
  toHMinus.comp ((valMap.precomp ℝ).comp (innerSL ℝ))

/-- Evaluating the embedded functional `lpToDirichletHMinus hcoercive f` at
`u : DirichletH1 hcoercive` yields the $L^2(\Omega)$ inner product `⟪f, W1p0.valueL u.toW1p0⟫_ℝ`. -/
@[simp, grind =]
theorem lpToDirichletHMinus_apply (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u : DirichletH1 hcoercive) :
    (lpToDirichletHMinus hcoercive f).toStrongDual u =
      ⟪f, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) u.toW1p0⟫_ℝ := by rfl

/-- Pairing `φ : DirichletHMinus hcoercive` on the left with `lpToDirichletHMinus hcoercive f` on
the right reduces to the $L^2(\Omega)$ pairing against the $H^1_0$ Riesz preimage of `φ`. -/
theorem inner_lpToDirichletHMinus_right (φ : DirichletHMinus hcoercive)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪φ, lpToDirichletHMinus hcoercive f⟫_ℝ =
      ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
        ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, f⟫_ℝ := by
  rw [inner_dirichletHMinus_eq, lpToDirichletHMinus_apply, real_inner_comm]

/-- Pairing `lpToDirichletHMinus hcoercive f` on the left with `φ : DirichletHMinus hcoercive` on
the right reduces to the $L^2(\Omega)$ pairing against the $H^1_0$ Riesz preimage of `φ`. -/
theorem inner_lpToDirichletHMinus_left (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (φ : DirichletHMinus hcoercive) :
    ⟪lpToDirichletHMinus hcoercive f, φ⟫_ℝ =
      ⟪f, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
        ((dirichletLaplacianLI hcoercive).symm φ).toW1p0⟫_ℝ := by
  rw [real_inner_comm, inner_lpToDirichletHMinus_right, real_inner_comm]

/-- **Injectivity of `L²(Ω) ↪ H⁻¹(Ω)`.** Since `W1p0.valueL` has dense range in `L²(Ω)`, the
pairing embedding `lpToDirichletHMinus hcoercive` is injective. -/
theorem lpToDirichletHMinus_injective :
    Function.Injective (lpToDirichletHMinus hcoercive) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have horth : ∀ w : W1p0 volume Ω 2,
      ⟪f, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) w⟫_ℝ = 0 := fun w ↦ by
    have h0 := congrArg (fun φ : DirichletHMinus hcoercive ↦ φ.toStrongDual ⟨w⟩) hf
    simpa only [lpToDirichletHMinus_apply, toStrongDual_zero, zero_apply] using h0
  have hdense : DenseRange (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    W1p0.denseRange_valueL_two
  have hclm : innerSL ℝ f = 0 :=
    DFunLike.ext _ _ fun y ↦
      congrFun (hdense.equalizer (innerSL ℝ f).continuous continuous_const (funext horth)) y
  have hnorm : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← innerSL_apply_apply ℝ f f, hclm, zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- **Density of `L²(Ω)` inside `H⁻¹(Ω)`.** The range of `lpToDirichletHMinus hcoercive` is dense
in `DirichletHMinus hcoercive`. -/
theorem denseRange_lpToDirichletHMinus :
    DenseRange (lpToDirichletHMinus hcoercive) := by
  let S : Submodule ℝ (DirichletHMinus hcoercive) :=
    LinearMap.range (lpToDirichletHMinus hcoercive).toLinearMap
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    have hself : ⟪lpToDirichletHMinus hcoercive
        (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
          ((dirichletLaplacianLI hcoercive).symm φ).toW1p0), φ⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hφ _ ⟨_, rfl⟩
    rw [inner_lpToDirichletHMinus_left, real_inner_self_eq_norm_sq] at hself
    have hval0 : W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
        ((dirichletLaplacianLI hcoercive).symm φ).toW1p0 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
    have hw0 : ((dirichletLaplacianLI hcoercive).symm φ).toW1p0 = 0 := by
      apply Subtype.ext
      apply W1p.ext_value
      simpa only [W1p0.valueL_apply, ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero] using
        hval0
    have hsymm0 : (dirichletLaplacianLI hcoercive).symm φ = 0 := DirichletH1.ext hw0
    simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using
      congrArg (dirichletLaplacianLI hcoercive) hsymm0
  have htop : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    exact (Submodule.orthogonal_le S.le_topologicalClosure).trans hbot.le
  have hcl : closure (Set.range (lpToDirichletHMinus hcoercive)) = Set.univ := by
    have hset : (S.topologicalClosure : Set (DirichletHMinus hcoercive)) = Set.univ := by
      rw [htop]
      rfl
    simpa only [S, Submodule.topologicalClosure_coe, LinearMap.coe_range,
      ContinuousLinearMap.coe_coe] using hset
  exact dense_iff_closure_eq.mpr hcl

/-- **Eigenmode orthonormality in `H⁻¹(Ω)`.** Given an `L²`-orthonormal sequence `(e_k)` of
Dirichlet eigenfunctions `u_k ∈ H¹₀(Ω)` with positive eigenvalues `λ_k > 0` satisfying
`⟪u_k, v⟫_{H¹₀} = λ_k ⟪e_k, v⟫_{L²}`, the scaled sequence `k ↦ √(λ_k) • ι(e_k)` is orthonormal
in `DirichletHMinus hcoercive`. -/
theorem dirichletHMinus_orthonormal_eigenmodes
    {e : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))} (he : Orthonormal ℝ e)
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (u : ℕ → DirichletH1 hcoercive)
    (hue : ∀ k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (u k).toW1p0 = e k)
    (heig : ∀ (k : ℕ) (v : DirichletH1 hcoercive),
      ⟪u k, v⟫_ℝ = lam k * ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v.toW1p0⟫_ℝ) :
    Orthonormal ℝ (fun k ↦ Real.sqrt (lam k) • lpToDirichletHMinus hcoercive (e k)) := by
  have hpre : ∀ k, (dirichletLaplacianLI hcoercive).symm (lpToDirichletHMinus hcoercive (e k)) =
      (lam k)⁻¹ • u k := by
    intro k
    apply (dirichletLaplacianLI hcoercive).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    rw [map_smul, toStrongDual_smul, smul_apply, smul_eq_mul,
      dirichletLaplacianLI_apply, lpToDirichletHMinus_apply, heig k v]
    field_simp [(hlam k).ne']
  rw [orthonormal_iff_ite]
  intro j k
  rw [real_inner_smul_left, real_inner_smul_right, inner_lpToDirichletHMinus_right, hpre j,
    toW1p0_smul, map_smul, hue j, real_inner_smul_left, (orthonormal_iff_ite.1 he) j k]
  by_cases hjk : j = k
  · subst hjk
    have hsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j := Real.mul_self_sqrt (hlam j).le
    rw [ite_eq_left rfl, mul_one]
    calc Real.sqrt (lam j) * (Real.sqrt (lam j) * (lam j)⁻¹)
        = (Real.sqrt (lam j) * Real.sqrt (lam j)) * (lam j)⁻¹ := by ring
      _ = lam j * (lam j)⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ (hlam j).ne'
  · simp [hjk]

/-- The Hilbert basis of `DirichletHMinus hcoercive` formed by scaled eigenmodes
`k ↦ √(λ_k) • lpToDirichletHMinus hcoercive (e_k)` when `(e_k)` is an `L²(Ω)` Hilbert basis. -/
def dirichletHMinusEigenbasis
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (u : ℕ → DirichletH1 hcoercive)
    (hue : ∀ k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (u k).toW1p0 = e k)
    (heig : ∀ (k : ℕ) (v : DirichletH1 hcoercive),
      ⟪u k, v⟫_ℝ = lam k * ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v.toW1p0⟫_ℝ) :
    HilbertBasis ℕ ℝ (DirichletHMinus hcoercive) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (dirichletHMinus_orthonormal_eigenmodes hcoercive e.orthonormal hlam u hue heig) <| by
      rw [Submodule.eq_bot_iff]
      intro φ hφ
      have he0 : ∀ k, ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
          ((dirichletLaplacianLI hcoercive).symm φ).toW1p0⟫_ℝ = 0 := by
        intro k
        have hk := (Submodule.mem_orthogonal _ _).1 hφ _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [inner_smul_left, conj_trivial, inner_lpToDirichletHMinus_left] at hk
        exact (mul_eq_zero.1 hk).resolve_left (Real.sqrt_pos.2 (hlam k)).ne'
      have hval0 : W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
          ((dirichletLaplacianLI hcoercive).symm φ).toW1p0 = 0 := by
        apply e.repr.injective
        ext k
        simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply, e.repr_apply_apply] using he0 k
      have hw0 : ((dirichletLaplacianLI hcoercive).symm φ).toW1p0 = 0 := by
        apply Subtype.ext
        apply W1p.ext_value
        simpa only [W1p0.valueL_apply, ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero] using
          hval0
      have hsymm0 : (dirichletLaplacianLI hcoercive).symm φ = 0 := DirichletH1.ext hw0
      simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using
        congrArg (dirichletLaplacianLI hcoercive) hsymm0

@[simp]
theorem dirichletHMinusEigenbasis_apply
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (u : ℕ → DirichletH1 hcoercive)
    (hue : ∀ k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (u k).toW1p0 = e k)
    (heig : ∀ (k : ℕ) (v : DirichletH1 hcoercive),
      ⟪u k, v⟫_ℝ = lam k * ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v.toW1p0⟫_ℝ)
    (k : ℕ) :
    dirichletHMinusEigenbasis hcoercive e hlam u hue heig k =
      Real.sqrt (lam k) • lpToDirichletHMinus hcoercive (e k) := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- **Eigenmode Parseval identity in `H⁻¹(Ω)`.** For any Dirichlet eigenbasis `(e_k)` of `L²(Ω)`
with eigenvalues `λ_k > 0` and every `φ ∈ DirichletHMinus hcoercive`,
`∑' k, λ_k * ⟪W1p0.valueL (dirichletLaplacianLI.symm φ).toW1p0, e_k⟫_{L²}² = ‖φ‖_{H⁻¹}²`. -/
theorem dirichletHMinus_parseval_eigenmodes
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (u : ℕ → DirichletH1 hcoercive)
    (hue : ∀ k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (u k).toW1p0 = e k)
    (heig : ∀ (k : ℕ) (v : DirichletH1 hcoercive),
      ⟪u k, v⟫_ℝ = lam k * ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v.toW1p0⟫_ℝ)
    (φ : DirichletHMinus hcoercive) :
    HasSum (fun k ↦ lam k *
        ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
          ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ ^ 2)
      (‖φ‖ ^ 2) := by
  let B : HilbertBasis ℕ ℝ (DirichletHMinus hcoercive) :=
    dirichletHMinusEigenbasis hcoercive e hlam u hue heig
  have hsum := B.hasSum_inner_mul_inner φ φ
  rw [real_inner_self_eq_norm_sq] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hk : B k = Real.sqrt (lam k) • lpToDirichletHMinus hcoercive (e k) :=
    dirichletHMinusEigenbasis_apply hcoercive e hlam u hue heig k
  have hcomm : ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
      ((dirichletLaplacianLI hcoercive).symm φ).toW1p0⟫_ℝ =
      ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
        ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ := real_inner_comm _ _
  rw [hk, real_inner_smul_right, real_inner_smul_left, inner_lpToDirichletHMinus_right,
    inner_lpToDirichletHMinus_left, hcomm]
  have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k := Real.mul_self_sqrt (hlam k).le
  calc lam k * ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
          ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ ^ 2
      = (Real.sqrt (lam k) * Real.sqrt (lam k)) *
          ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
            ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ ^ 2 := by rw [hsq]
    _ = (Real.sqrt (lam k) *
          ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
            ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ) *
        (Real.sqrt (lam k) *
          ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
            ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ) := by ring

/-- **Dual-evaluation eigenmode Parseval identity in `H⁻¹(Ω)`.** For any Dirichlet eigenbasis
`(e_k)` of `L²(Ω)` with lifts `u_k ∈ H¹₀(Ω)` and eigenvalues `λ_k > 0`, every
`φ ∈ DirichletHMinus hcoercive` satisfies `∑' k, λ_k⁻¹ * φ(u_k)² = ‖φ‖_{H⁻¹}²`. -/
theorem dirichletHMinus_parseval_eval_eigenmodes
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (u : ℕ → DirichletH1 hcoercive)
    (hue : ∀ k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (u k).toW1p0 = e k)
    (heig : ∀ (k : ℕ) (v : DirichletH1 hcoercive),
      ⟪u k, v⟫_ℝ = lam k * ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v.toW1p0⟫_ℝ)
    (φ : DirichletHMinus hcoercive) :
    HasSum (fun k ↦ (lam k)⁻¹ * (φ.toStrongDual (u k)) ^ 2) (‖φ‖ ^ 2) := by
  refine (dirichletHMinus_parseval_eigenmodes hcoercive e hlam u hue heig φ).congr_fun fun k ↦ ?_
  have heval : φ.toStrongDual (u k) = lam k *
      ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
        ((dirichletLaplacianLI hcoercive).symm φ).toW1p0, e k⟫_ℝ := by
    rw [← dirichletLaplacianLI_symm_apply hcoercive φ (u k), real_inner_comm, heig k,
      real_inner_comm (e k)]
  rw [heval]
  field_simp [(hlam k).ne']

/-- Parseval expansion of `‖lpToDirichletHMinus hcoercive f‖²` as `∑' k, λ_k⁻¹ * ⟪f, e_k⟫²` for
any `f ∈ L²(Ω)`. -/
theorem hasSum_sq_lpToDirichletHMinus_eigenmodes
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (u : ℕ → DirichletH1 hcoercive)
    (hue : ∀ k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (u k).toW1p0 = e k)
    (heig : ∀ (k : ℕ) (v : DirichletH1 hcoercive),
      ⟪u k, v⟫_ℝ = lam k * ⟪e k, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v.toW1p0⟫_ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    HasSum (fun k ↦ (lam k)⁻¹ * ⟪f, e k⟫_ℝ ^ 2)
      (‖lpToDirichletHMinus hcoercive f‖ ^ 2) := by
  have hsum := dirichletHMinus_parseval_eigenmodes hcoercive e hlam u hue heig
    (lpToDirichletHMinus hcoercive f)
  refine hsum.congr_fun fun k ↦ ?_
  have hpre : (dirichletLaplacianLI hcoercive).symm (lpToDirichletHMinus hcoercive (e k)) =
      (lam k)⁻¹ • u k := by
    apply (dirichletLaplacianLI hcoercive).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    rw [map_smul, toStrongDual_smul, smul_apply, smul_eq_mul,
      dirichletLaplacianLI_apply, lpToDirichletHMinus_apply, heig k v]
    field_simp [(hlam k).ne']
  have hpair : ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
      ((dirichletLaplacianLI hcoercive).symm (lpToDirichletHMinus hcoercive f)).toW1p0, e k⟫_ℝ =
      (lam k)⁻¹ * ⟪f, e k⟫_ℝ := by
    calc ⟪W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) ((dirichletLaplacianLI hcoercive).symm
            (lpToDirichletHMinus hcoercive f)).toW1p0, e k⟫_ℝ
        = ⟪lpToDirichletHMinus hcoercive f, lpToDirichletHMinus hcoercive (e k)⟫_ℝ := by
          rw [inner_lpToDirichletHMinus_right]
      _ = ⟪f, W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
            ((dirichletLaplacianLI hcoercive).symm
              (lpToDirichletHMinus hcoercive (e k))).toW1p0⟫_ℝ := by
          rw [inner_lpToDirichletHMinus_left]
      _ = (lam k)⁻¹ * ⟪f, e k⟫_ℝ := by
          rw [hpre, toW1p0_smul, map_smul, hue k, real_inner_smul_right]
  rw [hpair]
  field_simp [(hlam k).ne']

end LpEmbedding

section Witness

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Positive non-vacuity witness on the planar unit square `(0, 1)²`: the Dirichlet form is
coercive and both `DirichletH1` and `DirichletHMinus` are nontrivial Hilbert spaces. -/
theorem unitSquare_dirichletHMinus_nontrivial :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨{x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}, by
        have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
          PiLp.continuous_apply 2 _ 0
        have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
          PiLp.continuous_apply 2 _ 1
        have hopen : IsOpen ({x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 0} ∩
            {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1} ∩
            ({x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 1} ∩
            {x : EuclideanSpace ℝ (Fin 2) | x 1 < 1})) :=
          ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
            ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))
        convert hopen using 1
        ext x
        simp [and_assoc]⟩
    ∃ hcoercive : IsCoercive (W1p0.dirichletForm volume Ω),
      Nontrivial (DirichletH1 hcoercive) ∧ Nontrivial (DirichletHMinus hcoercive) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}, by
      have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
        PiLp.continuous_apply 2 _ 0
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
        PiLp.continuous_apply 2 _ 1
      have hopen : IsOpen ({x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 0} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1} ∩
          ({x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < x 1} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 1 < 1})) :=
        ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
          ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))
      convert hopen using 1
      ext x
      simp [and_assoc]⟩
  have hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, fun x hx ↦ ?_⟩
    have h0 : |x 0| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
    have h1 : |x 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have s0 : ‖x 0‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
        exact h0
      have s1 : ‖x 1‖ ^ 2 ≤ 1 := by
        rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
        exact h1
      linarith
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).1 hsq
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by
      change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      norm_num⟩
  have hcoercive := isCoercive_dirichletForm_of_isBounded hbd
  have hntW : Nontrivial (W1p0 volume Ω 2) := W1p0.nontrivial_of_nonempty hne
  have hnt1 : Nontrivial (DirichletH1 hcoercive) :=
    (dirichletH1Equiv hcoercive).symm.injective.nontrivial
  have hntM : Nontrivial (DirichletHMinus hcoercive) :=
    (dirichletLaplacianLI hcoercive).injective.nontrivial
  exact ⟨hcoercive, hnt1, hntM⟩

end Witness

end PaperLib.Analysis.Sobolev.Duality

end
