/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.AffineConnection.Exponential
public import PaperLib.Geometry.Manifold.AffineConnection.MetricTorsion
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Affine Jacobi Fields with Torsion and Second-Order Linear ODE Uniqueness

This module develops Jacobi fields along affine geodesics for an arbitrary smooth affine
connection `cov : CovariantDerivative I E (TangentSpace I : M → Type _)` (with neither a metric
compatibility assumption nor torsion-freeness), together with uniqueness for general second-order
linear homogeneous ODEs on compact real intervals.

## Main declarations

- `PaperLib.Manifold.eq_zero_of_linear_derivWithin_of_mem_Icc`,
  `PaperLib.Manifold.eq_zero_of_secondDerivWithin_norm_le_of_mem_Icc`,
  `PaperLib.Manifold.eq_zero_of_secondDerivWithin_linear_of_mem_Icc`: uniqueness of solutions with
  zero initial data for first- and second-order linear homogeneous ODEs on compact intervals
  `Icc a b`.
- `PaperLib.Manifold.IsAffineJacobiFieldOn`: predicate for a `C²` tangent field `V` along an
  affine geodesic `γ` satisfying the torsion-Jacobi equation
  `D_t D_t V = R(γ', V) γ' + D_t(τ(γ', V))`, with API (`isAffineJacobiFieldOn_iff`,
  `.uniqueDiffOn`, `.differentiableWithinAt_sectionCoord`, `.contMDiffOn_alongCurveWithin`,
  `.differentiableWithinAt_sectionCoord_alongCurveWithin`, `isAffineJacobiFieldOn_zero`,
  `.const_smul`, `.add`, `.congr`, `.alongCurveWithin_subset`, `.mono`) and the Levi-Civita
  equivalence `PaperLib.Manifold.isAffineJacobiFieldOn_leviCivita_iff_isJacobiFieldOn`.
- `PaperLib.Manifold.isAffineJacobiFieldOn_curveVelocity_fst`,
  `PaperLib.Manifold.isAffineJacobiFieldOn_variationField`: transverse velocities of families of
  affine geodesics are affine Jacobi fields.
- `PaperLib.Manifold.isAffineJacobiFieldOn_mfderiv_affineExp`,
  `PaperLib.Manifold.mfderiv_affineExp_smul_zero`,
  `PaperLib.Manifold.alongCurveWithin_mfderiv_affineExp_zero`: radial variation Jacobi field
  `t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w)` with initial data `(0, w)`.
- `PaperLib.Manifold.IsAffineJacobiFieldOn.alongCurveWithin_alongCurveWithin_of_eq_zero`,
  `PaperLib.Manifold.IsAffineJacobiFieldOn.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero`,
  `PaperLib.Manifold.IsAffineJacobiFieldOn.eq_of_eq_of_alongCurveWithin_eq`,
  `PaperLib.Manifold.IsAffineJacobiFieldOn.eq_mfderiv_affineExp`: second covariant derivative at a
  zero of an affine Jacobi field and uniqueness via the chart linear ODE system.
- `PaperLib.Manifold.alongCurveWithin_torsion_mfderiv_affineExp_euclid3_ne_zero`: non-vacuity and
  sharpness witness on `EuclideanSpace ℝ (Fin 3)` with `euclid3SkewTwoTensor` showing the torsion
  term `D_t(τ(γ', J))` is genuinely nonzero and contributes to `D_t² J(0) ≠ 0`.

## References

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, 1963, Ch. III & VIII.
- J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, Springer, 2018, Chapter 10.
-/

public section

open Bundle _root_.CovariantDerivative Filter Manifold Module Set
open PaperLib.CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff Manifold PaperLib.Manifold.TangentSpaceManifold Topology

noncomputable section

namespace PaperLib.Manifold

/-! ### 1. Second-order linear homogeneous ODE uniqueness on compact intervals -/

section LinearODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **First-order linear homogeneous ODE uniqueness on compact intervals**: if `g : ℝ → F` has
within-derivative `L t (g t)` on `Icc a b` for `L : ℝ → F →L[ℝ] F` continuous on `Icc a b`, and
`g c = 0` at some `c ∈ Icc a b`, then `g t = 0` for all `t ∈ Icc a b`. -/
theorem eq_zero_of_linear_derivWithin_of_mem_Icc {g : ℝ → F} {L : ℝ → F →L[ℝ] F} {a b c : ℝ}
    (hL : ContinuousOn L (Icc a b))
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (L t (g t)) (Icc a b) t)
    (hc : c ∈ Icc a b) (hgc : g c = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K) hg (fun t ht ↦ ?_) hc hgc
  exact (ContinuousLinearMap.le_opNorm (L t) (g t)).trans
    (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg (g t)))

/-- **Second-order norm-controlled ODE uniqueness on compact intervals**: if `f` has
within-derivative `f'` and `‖f'' t‖ ≤ C₁ * ‖f' t‖ + C₂ * ‖f t‖` within `Icc a b`, and
`f c = 0`, `f' c = 0` for some `c ∈ Icc a b`, then `f t = 0 ∧ f' t = 0` for all `t ∈ Icc a b`. -/
theorem eq_zero_of_secondDerivWithin_norm_le_of_mem_Icc {f f' f'' : ℝ → F} {C₁ C₂ a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f' (f'' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, ‖f'' t‖ ≤ C₁ * ‖f' t‖ + C₂ * ‖f t‖)
    (hc : c ∈ Icc a b) (hfc : f c = 0) (hf'c : f' c = 0) :
    ∀ t ∈ Icc a b, f t = 0 ∧ f' t = 0 := by
  let K : ℝ := max 1 (max C₁ 0 + max C₂ 0)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : max C₁ 0 + max C₂ 0 ≤ K := le_max_right _ _
  have hzero : ∀ t ∈ Icc a b, (f t, f' t) = (0 : F × F) :=
    eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K)
      (f := fun t ↦ (f t, f' t)) (f' := fun t ↦ (f' t, f'' t))
      (fun t ht ↦ (hf t ht).prodMk (hf' t ht))
      (fun t ht ↦ by
        rw [Prod.norm_def, Prod.norm_def]
        refine max_le ?_ ?_
        · exact (le_max_right ‖f t‖ ‖f' t‖).trans
            (le_mul_of_one_le_left (le_max_of_le_right (norm_nonneg _)) hK1)
        · have h1 : C₁ * ‖f' t‖ ≤ max C₁ 0 * max ‖f t‖ ‖f' t‖ :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _))
          have h2 : C₂ * ‖f t‖ ≤ max C₂ 0 * max ‖f t‖ ‖f' t‖ :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_right _ _))
          calc ‖f'' t‖ ≤ C₁ * ‖f' t‖ + C₂ * ‖f t‖ := hbound t ht
            _ ≤ (max C₁ 0 + max C₂ 0) * max ‖f t‖ ‖f' t‖ := by linarith
            _ ≤ K * max ‖f t‖ ‖f' t‖ :=
              mul_le_mul_of_nonneg_right hK2 (le_max_of_le_left (norm_nonneg _)))
      hc (Prod.ext hfc hf'c)
  exact fun t ht ↦ Prod.ext_iff.mp (hzero t ht)

/-- **Second-order linear homogeneous ODE uniqueness on compact intervals**: if `f` has
within-derivative `f'` and `f'` has within-derivative `A t (f' t) + B t (f t)` on `Icc a b` for
continuous `A, B : ℝ → F →L[ℝ] F`, and `f c = 0`, `f' c = 0` at some `c ∈ Icc a b`, then
`f t = 0 ∧ f' t = 0` for all `t ∈ Icc a b`. -/
theorem eq_zero_of_secondDerivWithin_linear_of_mem_Icc {f f' : ℝ → F} {A B : ℝ → F →L[ℝ] F}
    {a b c : ℝ} (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f' (A t (f' t) + B t (f t)) (Icc a b) t)
    (hc : c ∈ Icc a b) (hfc : f c = 0) (hf'c : f' c = 0) :
    ∀ t ∈ Icc a b, f t = 0 ∧ f' t = 0 := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  refine eq_zero_of_secondDerivWithin_norm_le_of_mem_Icc (C₁ := C₁) (C₂ := C₂) hf hf'
    (fun t ht ↦ ?_) hc hfc hf'c
  calc ‖A t (f' t) + B t (f t)‖
      ≤ ‖A t (f' t)‖ + ‖B t (f t)‖ := norm_add_le _ _
    _ ≤ ‖A t‖ * ‖f' t‖ + ‖B t‖ * ‖f t‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ C₁ * ‖f' t‖ + C₂ * ‖f t‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hC₁ t ht) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hC₂ t ht) (norm_nonneg _))

end LinearODE

/-! ### 2. Affine Jacobi fields with torsion and basic API -/

section Helpers

private theorem continuousOn_clm_apply {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : ℝ → E' →L[ℝ] F'} {s : Set ℝ} (h : ∀ a : E', ContinuousOn (fun r ↦ f r a) s) :
    ContinuousOn f s :=
  contDiffOn_zero.mp fun r hr ↦ contMDiffWithinAt_iff_contDiffWithinAt.mp <|
    TauCeti.contMDiffWithinAt_clm_apply.2 fun a ↦
      contMDiffWithinAt_iff_contDiffWithinAt.mpr ((contDiffOn_zero.mpr (h a)) r hr)

private def chartLinearSystemOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R T T' : ℝ → E →L[ℝ] E) (Γ : ℝ → E →L[ℝ] E →L[ℝ] E) (u' : ℝ → E) (r : ℝ) :
    (E × E) →L[ℝ] (E × E) :=
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  let gu : E →L[ℝ] E := (Γ r).flip (u' r)
  let L₁ : (E × E) →L[ℝ] E := snd - gu.comp fst
  let L₂ : (E × E) →L[ℝ] E :=
    ((R r + T' r).comp fst + (T r).comp L₁ + (gu.comp (T r)).comp fst) - gu.comp snd
  L₁.prod L₂

private theorem chartLinearSystemOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R T T' : ℝ → E →L[ℝ] E) (Γ : ℝ → E →L[ℝ] E →L[ℝ] E) (u' : ℝ → E) (r : ℝ) (z : E × E) :
    chartLinearSystemOp R T T' Γ u' r z =
      (z.2 - Γ r z.1 (u' r),
        R r z.1 + T' r z.1 + T r (z.2 - Γ r z.1 (u' r)) +
          Γ r (T r z.1) (u' r) - Γ r z.2 (u' r)) :=
  rfl

private theorem continuousOn_chartLinearSystemOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R T T' : ℝ → E →L[ℝ] E} {Γ : ℝ → E →L[ℝ] E →L[ℝ] E} {u' : ℝ → E} {I₀ : Set ℝ}
    (hR : ContinuousOn R I₀) (hT : ContinuousOn T I₀) (hT' : ContinuousOn T' I₀)
    (hΓ : ContinuousOn Γ I₀) (hu' : ContinuousOn u' I₀) :
    ContinuousOn (chartLinearSystemOp R T T' Γ u') I₀ :=
  continuousOn_clm_apply fun z r hr ↦ by
    refine ContinuousWithinAt.prodMk ?_ ?_
    · exact (continuousWithinAt_const (b := z.2)).sub
        (((hΓ r hr).clm_apply (continuousWithinAt_const (b := z.1))).clm_apply (hu' r hr))
    · have h1 := (hR r hr).clm_apply (continuousWithinAt_const (b := z.1))
      have h2 := (hT' r hr).clm_apply (continuousWithinAt_const (b := z.1))
      have h3 := (hT r hr).clm_apply ((continuousWithinAt_const (b := z.2)).sub
        (((hΓ r hr).clm_apply (continuousWithinAt_const (b := z.1))).clm_apply (hu' r hr)))
      have h4 := ((hΓ r hr).clm_apply
        ((hT r hr).clm_apply (continuousWithinAt_const (b := z.1)))).clm_apply (hu' r hr)
      have h5 := ((hΓ r hr).clm_apply (continuousWithinAt_const (b := z.2))).clm_apply (hu' r hr)
      exact (((h1.add h2).add h3).add h4).sub h5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem contMDiffOn_alongCurveWithin_one_of_infty
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin cov γ V s r)) s := by
  let _ : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro t ht
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hx : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  let _ : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  have hVt : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent (1 + 1 : ℕ∞ω)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t := by
    simpa only [one_add_one_eq_two] using hV t ht
  have hγ : ContMDiffWithinAt 𝓘(ℝ, ℝ) I (1 + 1 : ℕ∞ω) γ s t :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I)
      (n := (1 + 1 : ℕ∞ω))).contMDiffAt.comp_contMDiffWithinAt t hVt
  have hle : (1 : ℕ∞ω) ≤ 1 + 1 := le_self_add
  have hv : ContDiffWithinAt ℝ (1 + 1 : ℕ∞ω) (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
    (contDiffWithinAt_sectionCoord_iff γ V hγ hx).2 hVt
  have hu : ContDiffWithinAt ℝ (1 + 1 : ℕ∞ω) (extChartAt I (γ t) ∘ γ) s t :=
    ((contMDiffAt_extChartAt' (by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hx)).comp_contMDiffWithinAt
        t hγ).contDiffWithinAt
  have hΓ : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) 1
      (christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))) (γ t) :=
    ((contMDiffOn_christoffelMap (n := ∞) (finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).of_le (by simp)
  have hcoord : ContDiffWithinAt ℝ 1 (alongCurveInChartWithin cov γ V s (γ t)) s t := by
    rw [funext (alongCurveInChartWithin_apply cov γ V s (γ t))]
    exact (hv.derivWithin hs le_rfl ht).add
      (((hΓ.comp_contMDiffWithinAt t (hγ.of_le hle)).contDiffWithinAt.clm_apply
        (hv.of_le hle)).clm_apply (hu.derivWithin hs le_rfl ht))
  exact (contDiffWithinAt_sectionCoord_iff γ (alongCurveWithin cov γ V s)
    (hγ.of_le hle) hx).1 (hcoord.congr_of_eventuallyEq_of_mem
      (eventuallyEq_sectionCoord_alongCurveWithin cov γ V hx (hVt.of_le hle)) ht)

private theorem contMDiffOn_torsion_clm
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {U : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (U r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r)
        (cov.torsion (γ r) (U r))) s := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : ∀ x : M, TopologicalSpace (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    fun _ ↦ inferInstance
  let _ : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    fun _ ↦ inferInstance
  let _ : ∀ x : M, Module ℝ (TangentSpace I x →L[ℝ] TangentSpace I x) := fun _ ↦ inferInstance
  let _ : ∀ x : M, IsTopologicalAddGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    fun _ ↦ inferInstance
  let _ : ∀ x : M, ContinuousSMul ℝ (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    fun _ ↦ inferInstance
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I)
      (n := 1)).comp_contMDiffOn hU
  have hτ : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
      (fun r ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
        (γ r) (cov.torsion (γ r))) s :=
    ((contMDiff_torsion cov).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn hγ
  exact hτ.clm_bundle_apply hU

private theorem contMDiffOn_torsion_apply_one
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (U r)) s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (cov.torsion (γ r) (U r) (V r))) s :=
  (contMDiffOn_torsion_clm cov hU).clm_bundle_apply hV

end Helpers

section AffineJacobi

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s u : Set ℝ} {t t₀ : ℝ}

variable (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- **An affine Jacobi field with torsion**: a `C²` tangent field `V` along an affine geodesic `γ`
on `s` solving `D_t D_t V = R(γ', V) γ' + D_t(τ(γ', V))`, where all covariant and curve
derivatives are taken within `s`. -/
structure IsAffineJacobiFieldOn
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) : Prop where
  /-- The base curve is an affine geodesic for `cov` on `s`. -/
  isAffineGeodesicOn : IsAffineGeodesicOn cov γ s
  /-- The section lift is `C²` on `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s
  /-- The affine Jacobi equation with torsion on `s`. -/
  equation : ∀ r ∈ s,
    alongCurveWithin cov γ (alongCurveWithin cov γ V s) s r =
      cov.curvatureTensor (γ r) (curveVelocityWithin I γ s r) (V r)
          (curveVelocityWithin I γ s r) +
        alongCurveWithin cov γ
          (fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t)) s r

variable {cov}

/-- Characterization of `IsAffineJacobiFieldOn` by its geodesic, regularity, and equation fields. -/
theorem isAffineJacobiFieldOn_iff : IsAffineJacobiFieldOn cov γ V s ↔
    IsAffineGeodesicOn cov γ s ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s ∧
      ∀ r ∈ s,
        alongCurveWithin cov γ (alongCurveWithin cov γ V s) s r =
          cov.curvatureTensor (γ r) (curveVelocityWithin I γ s r) (V r)
              (curveVelocityWithin I γ s r) +
            alongCurveWithin cov γ
              (fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t)) s r :=
  ⟨fun h ↦ ⟨h.isAffineGeodesicOn, h.contMDiffOn, h.equation⟩,
   fun ⟨hγ, hV, hEq⟩ ↦ ⟨hγ, hV, hEq⟩⟩

/-- The parameter set of an affine Jacobi field has unique derivatives. -/
theorem IsAffineJacobiFieldOn.uniqueDiffOn (h : IsAffineJacobiFieldOn cov γ V s) :
    UniqueDiffOn ℝ s :=
  h.isAffineGeodesicOn.uniqueDiffOn

/-- The coordinate reading of an affine Jacobi field is differentiable within its parameter set. -/
theorem IsAffineJacobiFieldOn.differentiableWithinAt_sectionCoord
    (h : IsAffineJacobiFieldOn cov γ V s) (ht : t ∈ s) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord γ V
    ((h.contMDiffOn t ht).mdifferentiableWithinAt (by norm_num))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

/-- The first covariant derivative of an affine Jacobi field has a `C¹` tangent-bundle lift. -/
theorem IsAffineJacobiFieldOn.contMDiffOn_alongCurveWithin
    (h : IsAffineJacobiFieldOn cov γ V s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin cov γ V s r)) s :=
  contMDiffOn_alongCurveWithin_one_of_infty cov γ V h.uniqueDiffOn h.contMDiffOn

/-- The covariant derivative of an affine Jacobi field has differentiable coordinate readings within
its parameter set. -/
theorem IsAffineJacobiFieldOn.differentiableWithinAt_sectionCoord_alongCurveWithin
    (h : IsAffineJacobiFieldOn cov γ V s) (ht : t ∈ s) :
    DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (alongCurveWithin cov γ V s) (γ t)) s t :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord γ (alongCurveWithin cov γ V s)
    ((h.contMDiffOn_alongCurveWithin t ht).mdifferentiableWithinAt one_ne_zero)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

private theorem IsAffineJacobiFieldOn.contMDiffOn_torsion_curveVelocityWithin
    (h : IsAffineJacobiFieldOn cov γ V s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t)
        (cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t))) s := by
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ s r)) s := by
    simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ s)] using
      h.isAffineGeodesicOn.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1)
        (by norm_num) h.uniqueDiffOn.uniqueMDiffOn
  exact contMDiffOn_torsion_apply_one cov hvel (h.contMDiffOn.of_le one_le_two)

private theorem IsAffineJacobiFieldOn.differentiableWithinAt_sectionCoord_torsion
    (h : IsAffineJacobiFieldOn cov γ V s) {x : M}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) (ht : t ∈ s) :
    DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ
        (fun r ↦ cov.torsion (γ r) (curveVelocityWithin I γ s r) (V r)) x) s t :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord γ _
    ((h.contMDiffOn_torsion_curveVelocityWithin t ht).mdifferentiableWithinAt one_ne_zero) hx

/-- The zero field is an affine Jacobi field along every affine geodesic. -/
theorem isAffineJacobiFieldOn_zero (hγ : IsAffineGeodesicOn cov γ s) :
    IsAffineJacobiFieldOn cov γ (fun r ↦ (0 : TangentSpace I (γ r))) s := by
  refine ⟨hγ, (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp_contMDiffOn hγ.contMDiffOn,
    fun r _ ↦ ?_⟩
  have hzero : alongCurveWithin cov γ (fun r ↦ (0 : TangentSpace I (γ r))) s = fun _ ↦ 0 :=
    funext fun t ↦ alongCurveWithin_zero cov γ s t
  simp [hzero]

/-- Multiplication by a constant real scalar preserves affine Jacobi fields. -/
theorem IsAffineJacobiFieldOn.const_smul (h : IsAffineJacobiFieldOn cov γ V s) (c : ℝ) :
    IsAffineJacobiFieldOn cov γ (fun r ↦ c • V r) s := by
  refine ⟨h.isAffineGeodesicOn, contMDiffOn_const.smul_totalSpace h.contMDiffOn, fun r hr ↦ ?_⟩
  have hfirst : alongCurveWithin cov γ (fun r ↦ c • V r) s =
      fun r ↦ c • alongCurveWithin cov γ V s r :=
    funext fun t ↦ alongCurveWithin_const_smul cov γ V c s t
  have htors : (fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (c • V t)) =
      fun t ↦ c • cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t) :=
    funext fun t ↦ map_smul _ c (V t)
  rw [hfirst, alongCurveWithin_const_smul, htors, alongCurveWithin_const_smul, map_smul,
    LinearMap.smul_apply, ← smul_add, h.equation r hr]

/-- A field agreeing with an affine Jacobi field on `s` is again an affine Jacobi field on `s`. -/
theorem IsAffineJacobiFieldOn.congr (h : IsAffineJacobiFieldOn cov γ V s)
    (hWV : ∀ r ∈ s, W r = V r) : IsAffineJacobiFieldOn cov γ W s := by
  have hfirst : ∀ r ∈ s, alongCurveWithin cov γ W s r = alongCurveWithin cov γ V s r :=
    fun r hr ↦ alongCurveWithin_congr cov γ W
      (Filter.mem_of_superset self_mem_nhdsWithin (hWV ·)) (hWV r hr)
  refine ⟨h.isAffineGeodesicOn, h.contMDiffOn.congr fun r hr ↦ by rw [hWV r hr],
    fun r hr ↦ ?_⟩
  have htors : ∀ t ∈ s, cov.torsion (γ t) (curveVelocityWithin I γ s t) (W t) =
      cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t) :=
    fun t ht ↦ by rw [hWV t ht]
  rw [alongCurveWithin_congr cov γ _
      (Filter.mem_of_superset self_mem_nhdsWithin (hfirst ·)) (hfirst r hr),
    alongCurveWithin_congr cov γ _
      (Filter.mem_of_superset self_mem_nhdsWithin (htors ·)) (htors r hr),
    hWV r hr]
  exact h.equation r hr

/-- Sums of affine Jacobi fields along the same affine geodesic are affine Jacobi fields. -/
theorem IsAffineJacobiFieldOn.add (hV : IsAffineJacobiFieldOn cov γ V s)
    (hW : IsAffineJacobiFieldOn cov γ W s) :
    IsAffineJacobiFieldOn cov γ (fun r ↦ V r + W r) s := by
  have hfirst : ∀ r ∈ s, alongCurveWithin cov γ (fun r ↦ V r + W r) s r =
      alongCurveWithin cov γ V s r + alongCurveWithin cov γ W s r :=
    fun r hr ↦ alongCurveWithin_add cov γ V W s
      (hV.differentiableWithinAt_sectionCoord hr) (hW.differentiableWithinAt_sectionCoord hr)
  have htors_eq : (fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t + W t)) =
      fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t) +
        cov.torsion (γ t) (curveVelocityWithin I γ s t) (W t) :=
    funext fun t ↦ map_add _ (V t) (W t)
  refine ⟨hV.isAffineGeodesicOn, hV.contMDiffOn.add_sectionAlong hW.contMDiffOn, fun r hr ↦ ?_⟩
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)
  rw [alongCurveWithin_congr cov γ _
      (Filter.mem_of_superset self_mem_nhdsWithin (hfirst ·)) (hfirst r hr),
    alongCurveWithin_add cov γ _ _ s
      (hV.differentiableWithinAt_sectionCoord_alongCurveWithin hr)
      (hW.differentiableWithinAt_sectionCoord_alongCurveWithin hr),
    htors_eq,
    alongCurveWithin_add cov γ _ _ s
      (hV.differentiableWithinAt_sectionCoord_torsion hbase hr)
      (hW.differentiableWithinAt_sectionCoord_torsion hbase hr),
    map_add, LinearMap.add_apply, hV.equation r hr, hW.equation r hr]
  abel

/-- The covariant derivative of an affine Jacobi field within a smaller parameter set agrees with
the one within the original set at points of unique differentiability. -/
theorem IsAffineJacobiFieldOn.alongCurveWithin_subset (h : IsAffineJacobiFieldOn cov γ V s)
    (hu : UniqueDiffWithinAt ℝ u t) (hus : u ⊆ s) (ht : t ∈ u) :
    alongCurveWithin cov γ V u t = alongCurveWithin cov γ V s t :=
  _root_.CovariantDerivative.alongCurveWithin_subset cov γ V hus hu
    (h.differentiableWithinAt_sectionCoord (hus ht))
    (by
      have hd := (h.isAffineGeodesicOn.mdifferentiableOn t (hus ht))
      simpa [writtenInExtChartAt] using hd.differentiableWithinAt_writtenInExtChartAt)

/-- Restricting the parameter set preserves an affine Jacobi field when derivatives on the smaller
set are unique. -/
theorem IsAffineJacobiFieldOn.mono (h : IsAffineJacobiFieldOn cov γ V s)
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) : IsAffineJacobiFieldOn cov γ V u := by
  have hcurve (r : ℝ) (hr : r ∈ s) :
      DifferentiableWithinAt ℝ (extChartAt I (γ r) ∘ γ) s r := by
    simpa [writtenInExtChartAt] using
      (h.isAffineGeodesicOn.mdifferentiableOn r hr).differentiableWithinAt_writtenInExtChartAt
  have hfirst : ∀ r ∈ u, alongCurveWithin cov γ V u r = alongCurveWithin cov γ V s r :=
    fun r hr ↦ h.alongCurveWithin_subset (hu r hr) hus hr
  refine ⟨h.isAffineGeodesicOn.mono hu hus, h.contMDiffOn.mono hus, fun r hr ↦ ?_⟩
  have hvel : ∀ t ∈ u, curveVelocityWithin I γ u t = curveVelocityWithin I γ s t := fun t ht ↦
    curveVelocityWithin_subset hus (hu t ht) (h.isAffineGeodesicOn.mdifferentiableOn t (hus ht))
  have htors : ∀ t ∈ u, cov.torsion (γ t) (curveVelocityWithin I γ u t) (V t) =
      cov.torsion (γ t) (curveVelocityWithin I γ s t) (V t) := fun t ht ↦ by rw [hvel t ht]
  rw [alongCurveWithin_congr cov γ _
      (Filter.mem_of_superset self_mem_nhdsWithin (hfirst ·)) (hfirst r hr),
    _root_.CovariantDerivative.alongCurveWithin_subset cov γ _ hus (hu r hr)
      (h.differentiableWithinAt_sectionCoord_alongCurveWithin (hus hr)) (hcurve r (hus hr)),
    alongCurveWithin_congr cov γ _
      (Filter.mem_of_superset self_mem_nhdsWithin (htors ·)) (htors r hr),
    _root_.CovariantDerivative.alongCurveWithin_subset cov γ _ hus (hu r hr)
      (h.differentiableWithinAt_sectionCoord_torsion
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)) (hus hr))
      (hcurve r (hus hr)),
    hvel r hr]
  exact h.equation r (hus hr)

/-- **Levi-Civita reduction**: for the Levi-Civita connection of a smooth Riemannian manifold,
`IsAffineJacobiFieldOn (leviCivitaConnection I M) γ V s` is equivalent to `IsJacobiFieldOn`. -/
theorem isAffineJacobiFieldOn_leviCivita_iff_isJacobiFieldOn
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsAffineJacobiFieldOn (leviCivitaConnection I M) γ V s ↔ IsJacobiFieldOn I γ V s := by
  have htor : (leviCivitaConnection I M).torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  rw [isAffineJacobiFieldOn_iff, isJacobiFieldOn_iff]
  refine ⟨fun ⟨hgeo, hV, hEq⟩ ↦ ⟨⟨hgeo.uniqueDiffOn, hgeo.contMDiffOn,
      hgeo.accelerationWithin_eq_zero⟩, hV, fun r hr ↦ ?_⟩,
    fun ⟨hgeo, hV, hEq⟩ ↦ ⟨⟨hgeo.uniqueDiffOn, hgeo.contMDiffOn,
      hgeo.accelerationWithin_eq_zero⟩, hV, fun r hr ↦ ?_⟩⟩
  · have h := hEq r hr
    simp only [htor, Pi.zero_apply, zero_apply, alongCurveWithin_zero, add_zero] at h
    rw [curvatureTensor_antisymm, LinearMap.neg_apply, eq_neg_iff_add_eq_zero] at h
    exact h
  · simp only [htor, Pi.zero_apply, zero_apply, alongCurveWithin_zero, add_zero]
    rw [curvatureTensor_antisymm, LinearMap.neg_apply, eq_neg_iff_add_eq_zero]
    exact hEq r hr

end AffineJacobi

/-! ### 3. Variations through affine geodesics and the affine exponential map -/

section Variation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  {F : ℝ → ℝ → M} {s : Set ℝ} {u : ℝ}

/-- **The transverse velocity of a family of affine geodesics is an affine Jacobi field.** Let
`F : ℝ → ℝ → M` be `C³` on `{u} × s` for an open set `s`, and suppose at every `t ∈ s` the
curves `F q` have vanishing `cov`-acceleration at `t` for `q` near `u`. Then
`t ↦ curveVelocity I (fun q ↦ F q t) u` satisfies `IsAffineJacobiFieldOn cov (F u) _ s`. -/
theorem isAffineJacobiFieldOn_curveVelocity_fst (hs : IsOpen s)
    (hF : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t))
    (hgeod : ∀ t ∈ s, ∀ᶠ q in 𝓝 u, acceleration cov (F q) t = 0) :
    IsAffineJacobiFieldOn cov (F u) (fun t ↦ curveVelocity I (fun q ↦ F q t) u) s := by
  have hW (t : ℝ) (ht : t ∈ s) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (curveVelocity I (F z.1) z.2)) (u, t) :=
    (hF t ht).contMDiffAt_curveVelocity_snd (by norm_num)
  have hV (t : ℝ) (ht : t ∈ s) : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F u r) (curveVelocity I (fun q ↦ F q r) u)) t := by
    have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.2 z.1) (t, u) :=
      (hF t ht).comp (t, u) (contMDiff_iff_contDiff.mpr
        (by fun_prop : ContDiff ℝ 3 fun z : ℝ × ℝ ↦ (z.2, z.1))).contMDiffAt
    exact (hswap.contMDiffAt_curveVelocity_snd (f := fun a b ↦ F b a) (by norm_num)).comp t
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) u)).contMDiffAt
  have hgeo : IsAffineGeodesicOn cov (F u) s := by
    refine (isAffineGeodesicOn_iff_of_isOpen hs).2
      ⟨fun t ht ↦ ?_, fun t ht ↦ (hgeod t ht).self_of_nhds⟩
    exact ((hF t ht).comp t (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 3) u)).contMDiffAt).of_le (by norm_num) |>.contMDiffWithinAt
  have hV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F u r) (curveVelocity I (fun q ↦ F q r) u)) s :=
    fun t ht ↦ (hV t ht).contMDiffWithinAt
  refine ⟨hgeo, hV_on, fun r hr ↦ ?_⟩
  have hman2 : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let V : ∀ t, TangentSpace I (F u t) := fun t ↦ curveVelocity I (fun q ↦ F q t) u
  let A : ∀ t, TangentSpace I (F u t) := fun t ↦
    alongCurve cov (fun q ↦ F q t) (fun q ↦ curveVelocity I (F q) t) u
  let B : ∀ t, TangentSpace I (F u t) := fun t ↦
    cov.torsion (F u t) (curveVelocity I (F u) t) (V t)
  have htors (t : ℝ) (ht : t ∈ s) : alongCurveWithin cov (F u) V s t = A t + B t := by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds ht), add_comm]
    exact sub_eq_iff_eq_add.mp (alongCurve_curveVelocity_fst_sub_snd cov ((hF t ht).of_le
      (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)))
  have hinner : ∀ᶠ t in 𝓝 r, alongCurveWithin cov (F u) V s t = A t + B t :=
    Eventually.mono (hs.mem_nhds hr) htors
  have hLHS_diff : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (F u) (alongCurveWithin cov (F u) V s) (F u r)) r :=
    TauCeti.Manifold.differentiableAt_sectionCoord (F u) _
      (((contMDiffOn_alongCurveWithin_one_of_infty cov (F u) V hs.uniqueDiffOn
        hV_on r hr).contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F u r))
  have hB_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (F u t) (B t)) s :=
    contMDiffOn_torsion_apply_one cov
      (fun t ht ↦ ((hW t ht).comp t (contMDiff_iff_contDiff.mpr
        (contDiff_prodMk_right (n := 2) u)).contMDiffAt).contMDiffWithinAt.of_le one_le_two)
      (hV_on.of_le one_le_two)
  have hB_diff : DifferentiableAt ℝ (sectionCoord ℝ (F := E) (F u) B (F u r)) r :=
    TauCeti.Manifold.differentiableAt_sectionCoord (F u) B
      ((hB_on.contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F u r))
  have hA_diff : DifferentiableAt ℝ (sectionCoord ℝ (F := E) (F u) A (F u r)) r := by
    refine (hLHS_diff.sub hB_diff).congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds hr] with t ht
    rw [Pi.sub_apply, sectionCoord_apply, sectionCoord_apply, sectionCoord_apply,
      ← map_sub, htors t ht, add_sub_cancel_right]
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds hr),
    alongCurve_congr cov (F u) _ hinner,
    alongCurve_add cov (F u) A B hA_diff hB_diff]
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov
    (W := fun q t ↦ curveVelocity I (F q) t) (hW r hr)
  have hzero : alongCurve cov (fun q ↦ F q r)
      (fun q ↦ alongCurve cov (F q) (fun t ↦ curveVelocity I (F q) t) r) u = 0 := by
    have h0 : ∀ᶠ q in 𝓝 u,
        alongCurve cov (F q) (fun t ↦ curveVelocity I (F q) t) r =
          (0 : TangentSpace I (F q r)) :=
      (hgeod r hr).mono fun q hq ↦ by rw [acceleration_def] at hq; exact hq
    rw [alongCurve_congr cov (fun q ↦ F q r) _ h0]
    exact alongCurve_zero _ _ _
  rw [hzero, zero_sub, neg_eq_iff_eq_neg] at hcomm
  have hA_eq : alongCurve cov (F u) A r =
      cov.curvatureTensor (F u r) (curveVelocityWithin I (F u) s r) (V r)
        (curveVelocityWithin I (F u) s r) := by
    rw [hcomm, curvatureTensor_antisymm, LinearMap.neg_apply, neg_neg,
      curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr)]
  have hB_eq : alongCurve cov (F u) B r =
      alongCurveWithin cov (F u)
        (fun t ↦ cov.torsion (F u t) (curveVelocityWithin I (F u) s t) (V t)) s r := by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hs.mem_nhds hr)]
    refine alongCurve_congr cov (F u) _ (Eventually.mono (hs.mem_nhds hr) fun t ht ↦ ?_)
    dsimp only [B]
    rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)]
  rw [hA_eq, hB_eq]

/-- **The variation field of a family of affine geodesics is an affine Jacobi field.** -/
theorem isAffineJacobiFieldOn_variationField (hs : IsOpen s)
    (hF : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hgeod : ∀ t ∈ s, ∀ᶠ q in 𝓝 0, acceleration cov (F q) t = 0) :
    IsAffineJacobiFieldOn cov (F 0) (variationField I F) s := by
  rw [variationField_def]
  exact isAffineJacobiFieldOn_curveVelocity_fst hs hF hgeod

end Variation

section AffineExpJacobi

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

private abbrev affineRadialFamily (p : M) (v w : TangentSpace I p) (q t : ℝ) : M :=
  affineExp cov p (t • (v + q • w))

/-- **The differential of the affine exponential map along a ray is an affine Jacobi field.**
Along `t ↦ affineExp cov p (t • v)` on `affineGeodesicInterval cov p v`, the field
`t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w)` satisfies `IsAffineJacobiFieldOn`. -/
theorem isAffineJacobiFieldOn_mfderiv_affineExp (p : M) (v w : TangentSpace I p) :
    IsAffineJacobiFieldOn cov (fun t : ℝ ↦ affineExp cov p (t • v))
      (fun t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w))
      (affineGeodesicInterval cov p v) := by
  have hF : ∀ q t : ℝ, affineRadialFamily cov p v w q t = affineExp cov p (t • (v + q • w)) :=
    fun _ _ ↦ rfl
  have hJ := isAffineJacobiFieldOn_variationField (cov := cov) isOpen_affineGeodesicInterval
    (fun t ht ↦ (contMDiffAt_affineRadialVariation hF (u := 0)
      (by simpa using mem_affineGeodesicInterval_iff_smul_mem_affineExpDomain.1 ht)).of_le
      (by norm_cast))
    (fun t ht ↦ eventually_acceleration_affineRadialVariation_eq_zero hF ht)
  rw [affineRadialVariation_zero hF] at hJ
  exact hJ.congr fun t ht ↦ (variationField_affineRadialVariation hF ht).symm

omit [I.Boundaryless] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- The radial variation Jacobi field `t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w)`
vanishes at `t = 0`. -/
theorem mfderiv_affineExp_smul_zero (p : M) (v w : TangentSpace I p) :
    mfderiv 𝓘(ℝ, E) I (affineExp cov p) ((0 : ℝ) • v) ((0 : ℝ) • w) = 0 := by
  rw [zero_smul ℝ (w : E)]
  exact (mfderiv 𝓘(ℝ, E) I (affineExp cov p) ((0 : ℝ) • v)).map_zero

private theorem alongCurve_variationField_affineRadialFamily_zero
    (p : M) (v w : TangentSpace I p) :
    alongCurve cov (affineRadialFamily cov p v w 0)
      (variationField I (affineRadialFamily cov p v w)) 0 = w := by
  have hman2 : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  set F := affineRadialFamily cov p v w
  have hF : ∀ q t : ℝ, F q t = affineExp cov p (t • (v + q • w)) := fun _ _ ↦ rfl
  have hreg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (minSmoothness ℝ 2) (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, 0) :=
    (contMDiffAt_affineRadialVariation hF (by simp)).of_le (by simp)
  have hcomm := alongCurve_curveVelocity_fst_sub_snd cov hreg
  have hbase : (fun q : ℝ ↦ F q 0) = fun _ ↦ p := funext fun q ↦ by
    rw [hF, zero_smul, affineExp_zero]
  have htvel : curveVelocity I (fun q ↦ F q 0) 0 = 0 := by
    rw [hbase]
    exact curveVelocity_const (I := I) p
  rw [htvel, map_zero, sub_eq_zero] at hcomm
  rw [variationField_def, hcomm, hbase]
  have hvel (q : ℝ) : (curveVelocity I (F q) 0 : TangentSpace I p) = v + (q - 0) • w := by
    simpa only [hF, sub_zero] using curveVelocity_affineExp_smul_zero cov p (v + q • w)
  refine (alongCurve_congr cov (fun _ ↦ p) (fun q ↦ curveVelocity I (F q) 0)
    (W := fun q : ℝ ↦ v + (q - 0) • w) (Eventually.of_forall hvel)).trans ?_
  rw [← alongCurveWithin_univ]
  exact alongCurveWithin_const_add_smul cov uniqueDiffWithinAt_univ v w 0

/-- **The initial covariant derivative of `t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w)`
at `t = 0` is `w`.** -/
@[simp] theorem alongCurveWithin_mfderiv_affineExp_zero (p : M) (v w : TangentSpace I p) :
    alongCurveWithin cov (fun t : ℝ ↦ affineExp cov p (t • v))
      (fun t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w))
      (affineGeodesicInterval cov p v) 0 = w := by
  set F := affineRadialFamily cov p v w
  have hF : ∀ q t : ℝ, F q t = affineExp cov p (t • (v + q • w)) := fun _ _ ↦ rfl
  have h0 : (0 : ℝ) ∈ affineGeodesicInterval cov p v := zero_mem_affineGeodesicInterval
  have hfield : ∀ᶠ t in 𝓝 (0 : ℝ),
      (mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w) : TangentSpace I (F 0 t)) =
        variationField I F t := by
    filter_upwards [isOpen_affineGeodesicInterval.mem_nhds h0] with t ht
    exact (variationField_affineRadialVariation hF ht).symm
  rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_affineGeodesicInterval.mem_nhds h0),
    ← affineRadialVariation_zero hF]
  exact (alongCurve_congr _ (F 0) _ hfield).trans
    (alongCurve_variationField_affineRadialFamily_zero cov p v w)

end AffineExpJacobi

/-! ### 4. Second covariant derivative at a zero and uniqueness via chart coordinates -/

section ChartOps

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

variable (I) in
private def chartCurvatureOp
    (Γ : M → E →L[ℝ] E →L[ℝ] E) (γ : ℝ → M) (x₀ : M) (I₀ : Set ℝ) (r : ℝ) : E →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) x₀
  let u' := derivWithin (extChartAt I x₀ ∘ γ) I₀ r
  let T := curveVelocityWithin I γ I₀ r
  (mvfderiv I Γ (γ r) T) u' -
    (((mvfderiv I Γ (γ r)).comp (e.symmL ℝ (γ r))).flip u').flip u' +
    ((Γ (γ r)).flip u').comp (Γ (γ r) u') -
    Γ (γ r) (Γ (γ r) u' u')

omit [T2Space M] [FiniteDimensional ℝ E] in
variable (I) in
private theorem chartCurvatureOp_apply_vec
    (Γ : M → E →L[ℝ] E →L[ℝ] E) (γ : ℝ → M) (x₀ : M) (I₀ : Set ℝ) (r : ℝ) (a : E) :
    let e := trivializationAt E (TangentSpace I) x₀
    let u' := derivWithin (extChartAt I x₀ ∘ γ) I₀ r
    chartCurvatureOp I Γ γ x₀ I₀ r a =
      mvfderiv I Γ (γ r) (curveVelocityWithin I γ I₀ r) u' a -
        mvfderiv I Γ (γ r) (e.symmL ℝ (γ r) a) u' u' +
        Γ (γ r) (Γ (γ r) u' a) u' -
        Γ (γ r) (Γ (γ r) u' u') a :=
  rfl

private theorem chartCurvatureOp_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (γ : ℝ → M) (x₀ : M) (I₀ : Set ℝ)
    {r : ℝ} (hr : γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hTr : (trivializationAt E (TangentSpace I) x₀).symm (γ r)
        (derivWithin (extChartAt I x₀ ∘ γ) I₀ r) = curveVelocityWithin I γ I₀ r)
    (v : TangentSpace I (γ r)) :
    let e := trivializationAt E (TangentSpace I) x₀
    let Γ := christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
    chartCurvatureOp I Γ γ x₀ I₀ r (e.continuousLinearMapAt ℝ (γ r) v) =
      e.continuousLinearMapAt ℝ (γ r) (cov.curvatureTensor (γ r)
        (curveVelocityWithin I γ I₀ r) v (curveVelocityWithin I γ I₀ r)) := by
  dsimp only
  let e := trivializationAt E (TangentSpace I) x₀
  have hv : e.symm (γ r) (e.continuousLinearMapAt ℝ (γ r) v) = v := by
    rw [← e.symmL_apply (R := ℝ) hr, e.symmL_continuousLinearMapAt hr]
  have hxsrc : γ r ∈ (extChartAt I x₀).source := by
    simpa only [e, extChartAt_source, TangentBundle.trivializationAt_baseSet] using hr
  have hcurv := curvatureTensor_symm_trivializationAt cov (finBasis ℝ E) x₀ hxsrc
    (derivWithin (extChartAt I x₀ ∘ γ) I₀ r) (e.continuousLinearMapAt ℝ (γ r) v)
    (derivWithin (extChartAt I x₀ ∘ γ) I₀ r)
  rw [hTr, hv] at hcurv
  rw [hcurv, ← e.symmL_apply (R := ℝ) hr, e.continuousLinearMapAt_symmL (R := ℝ) hr,
    chartCurvatureOp_apply_vec]
  dsimp only [e]
  rw [(trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hr]

omit [T2Space M] [FiniteDimensional ℝ E] in
variable (I) in
private theorem continuousOn_mvfderiv_along_symm
    {Γ : M → E →L[ℝ] E →L[ℝ] E} {γ : ℝ → M} {x₀ : M} {I₀ : Set ℝ}
    (hγ : ContinuousOn γ I₀)
    (hbase : ∀ r ∈ I₀, γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hΓ_smooth : CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] ∞ Γ) (a : E) :
    ContinuousOn
      (fun r ↦ mvfderiv I Γ (γ r) ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ r) a))
      I₀ := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x₀
  intro r hr
  have hmvf : ContinuousAt (fun q : TangentBundle I M ↦ mvfderiv I Γ q.1 q.2)
      (TotalSpace.mk' E (γ r) (e.symm (γ r) a)) :=
    ((hΓ_smooth.contMDiffAt (e.open_baseSet.mem_nhds
      (hbase r hr))).contMDiffAt_mvfderiv_apply (m := 0) (by simp)).continuousAt
  have hsymm : ContinuousOn (fun r ↦ (TotalSpace.mk' E (γ r) (e.symm (γ r) a) :
      TangentBundle I M)) I₀ :=
    (contMDiffOn_symm_baseSet (I := I) (e := e) (n := ∞) a).continuousOn.comp hγ hbase
  refine (hmvf.comp_continuousWithinAt
    (f := fun t ↦ (TotalSpace.mk' E (γ t) (e.symm (γ t) a) : TangentBundle I M))
    (hsymm r hr)).congr (fun t ht ↦ ?_) ?_
  · rw [e.symmL_apply (hbase t ht)]; rfl
  · rw [e.symmL_apply (hbase r hr)]; rfl

omit [T2Space M] in
variable (I) in
private theorem continuousOn_chartCurvatureOp
    {Γ : M → E →L[ℝ] E →L[ℝ] E} {γ : ℝ → M} {x₀ : M} {I₀ : Set ℝ}
    (hI₀ : UniqueDiffOn ℝ I₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ I₀)
    (hbase : ∀ r ∈ I₀, γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hΓ_smooth : CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] ∞ Γ) :
    ContinuousOn (chartCurvatureOp I Γ γ x₀ I₀) I₀ := by
  let _ : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x₀
  have hΓ_cont : ContinuousOn (fun r ↦ Γ (γ r)) I₀ :=
    hΓ_smooth.continuousOn.comp hγ.continuousOn hbase
  have hu2 : ContDiffOn ℝ 2 (extChartAt I x₀ ∘ γ) I₀ := fun r hr ↦
    ((contMDiffAt_extChartAt' (I := I) (n := 2)
      (by simpa only [e, TangentBundle.trivializationAt_baseSet] using
        hbase r hr)).comp_contMDiffWithinAt r (hγ r hr)).contDiffWithinAt
  have hu' : ContinuousOn (derivWithin (extChartAt I x₀ ∘ γ) I₀) I₀ :=
    (hu2.derivWithin (m := 0) hI₀ (by norm_num)).continuousOn
  have hT1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ I₀ r)) I₀ := by
    simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ I₀)] using
      hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num) hI₀.uniqueMDiffOn
  have hmvf_T : ContinuousOn
      (fun r ↦ mvfderiv I Γ (γ r) (curveVelocityWithin I γ I₀ r)) I₀ := fun r hr ↦
    ((hΓ_smooth.contMDiffAt (e.open_baseSet.mem_nhds (hbase r hr))).contMDiffAt_mvfderiv_apply
      (m := 0) (by simp)).continuousAt.comp_continuousWithinAt
      (f := fun t ↦ (TotalSpace.mk' E (γ t) (curveVelocityWithin I γ I₀ t) : TangentBundle I M))
      (hT1.continuousOn r hr)
  have hmvf_symm := continuousOn_mvfderiv_along_symm I hγ.continuousOn hbase hΓ_smooth
  refine continuousOn_clm_apply fun a ↦ ?_
  have heq : (fun t ↦ chartCurvatureOp I Γ γ x₀ I₀ t a) = fun t ↦
      mvfderiv I Γ (γ t) (curveVelocityWithin I γ I₀ t) (derivWithin (extChartAt I x₀ ∘ γ) I₀ t) a -
        mvfderiv I Γ (γ t) (e.symmL ℝ (γ t) a)
          (derivWithin (extChartAt I x₀ ∘ γ) I₀ t) (derivWithin (extChartAt I x₀ ∘ γ) I₀ t) +
        Γ (γ t) (Γ (γ t) (derivWithin (extChartAt I x₀ ∘ γ) I₀ t) a)
          (derivWithin (extChartAt I x₀ ∘ γ) I₀ t) -
        Γ (γ t) (Γ (γ t) (derivWithin (extChartAt I x₀ ∘ γ) I₀ t)
          (derivWithin (extChartAt I x₀ ∘ γ) I₀ t)) a :=
    funext fun t ↦ chartCurvatureOp_apply_vec I Γ γ x₀ I₀ t a
  rw [heq]
  exact fun r hr ↦ by
    have h1 := ((hmvf_T r hr).clm_apply (hu' r hr)).clm_apply (continuousWithinAt_const (b := a))
    have h2 := ((hmvf_symm a r hr).clm_apply (hu' r hr)).clm_apply (hu' r hr)
    have h3 := ((hΓ_cont r hr).clm_apply
      (((hΓ_cont r hr).clm_apply (hu' r hr)).clm_apply
        (continuousWithinAt_const (b := a)))).clm_apply (hu' r hr)
    have h4 := ((hΓ_cont r hr).clm_apply
      (((hΓ_cont r hr).clm_apply (hu' r hr)).clm_apply (hu' r hr))).clm_apply
      (continuousWithinAt_const (b := a))
    exact ((h1.sub h2).add h3).sub h4

private def chartTorsionOp
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (x₀ : M) (I₀ : Set ℝ) (r : ℝ) : E →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) x₀
  (e.continuousLinearMapAt ℝ (γ r)).comp
    ((cov.torsion (γ r) (curveVelocityWithin I γ I₀ r)).comp (e.symmL ℝ (γ r)))

private theorem contDiffOn_chartTorsionOp
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {x₀ : M} {I₀ : Set ℝ}
    (hI₀ : UniqueDiffOn ℝ I₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ I₀)
    (hbase : ∀ r ∈ I₀, γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContDiffOn ℝ 1 (chartTorsionOp cov γ x₀ I₀) I₀ := fun r hr ↦ by
  let _ : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  refine TauCeti.contMDiffWithinAt_clm_apply.2 fun a ↦
    contMDiffWithinAt_iff_contDiffWithinAt.2 ?_
  let e := trivializationAt E (TangentSpace I) x₀
  have hT1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ I₀ r)) I₀ := by
    simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ I₀)] using
      hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num) hI₀.uniqueMDiffOn
  have ha1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (e.symm (γ t) a)) I₀ :=
    ((contMDiffOn_symm_baseSet (e := e) (n := ∞) a).of_le (by simp)).comp
      (hγ.of_le one_le_two) hbase
  have hSa := contMDiffOn_torsion_apply_one cov hT1 ha1
  let S_a : ∀ t, TangentSpace I (γ t) :=
    fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ I₀ t) (e.symm (γ t) a)
  have hsec := (contDiffWithinAt_sectionCoord_iff (V := TangentSpace I) γ S_a
    ((hγ r hr).of_le one_le_two) (hbase r hr)).2 (hSa r hr)
  refine hsec.congr_of_eventuallyEq_of_mem ?_ hr
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t)
      (cov.torsion (γ t) (curveVelocityWithin I γ I₀ t)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) a)) =
    sectionCoord ℝ (F := E) (V := TangentSpace I) γ S_a x₀ t
  rw [sectionCoord_apply, (trivializationAt E (TangentSpace I) x₀).symmL_apply (R := ℝ)
    (hbase t ht)]

end ChartOps

section Uniqueness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t₀ t : ℝ}

/-- At a zero `V t₀ = 0` of an affine Jacobi field, the curvature term vanishes and
`alongCurveWithin_clm_apply_of_eq_zero` gives
`D_t D_t V(t₀) = cov.torsion (γ t₀) (γ'(t₀)) (D_t V(t₀))`. -/
theorem IsAffineJacobiFieldOn.alongCurveWithin_alongCurveWithin_of_eq_zero
    (h : IsAffineJacobiFieldOn cov γ V s) (ht₀ : t₀ ∈ s) (hV : V t₀ = 0) :
    alongCurveWithin cov γ (alongCurveWithin cov γ V s) s t₀ =
      cov.torsion (γ t₀) (curveVelocityWithin I γ s t₀) (alongCurveWithin cov γ V s t₀) := by
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ s r)) s := by
    simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ s)] using
      h.isAffineGeodesicOn.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1)
        (by norm_num) h.uniqueDiffOn.uniqueMDiffOn
  have hA : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ r)
        (cov.torsion (γ r) (curveVelocityWithin I γ s r))) s t₀ :=
    (contMDiffOn_torsion_clm cov hvel t₀ ht₀).mdifferentiableWithinAt one_ne_zero
  have hVt₀ := (h.contMDiffOn t₀ ht₀).mdifferentiableWithinAt (by norm_num)
  rw [h.equation t₀ ht₀, hV, map_zero, LinearMap.zero_apply, zero_add]
  exact alongCurveWithin_clm_apply_of_eq_zero cov γ V
    (fun r ↦ cov.torsion (γ r) (curveVelocityWithin I γ s r)) hA hVt₀ hV

private theorem affineJacobi_eq_zero_of_chart
    (h : IsAffineJacobiFieldOn cov γ V s) {p q c : ℝ} (hpq : p < q) (hsub : Icc p q ⊆ s)
    (x₀ : M) (hbase : ∀ r ∈ Icc p q, γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hc : c ∈ Icc p q) (hVc : V c = 0) (hDVc : alongCurveWithin cov γ V s c = 0) :
    ∀ r ∈ Icc p q, V r = 0 ∧ alongCurveWithin cov γ V s r = 0 := by
  let _ : IsManifold I (∞ + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let I₀ : Set ℝ := Icc p q
  have hI₀ : UniqueDiffOn ℝ I₀ := uniqueDiffOn_Icc hpq
  have h' : IsAffineJacobiFieldOn cov γ V I₀ := h.mono hI₀ hsub
  set e := trivializationAt E (TangentSpace I) x₀
  let D : ∀ r, TangentSpace I (γ r) := alongCurveWithin cov γ V I₀
  let T : ∀ r, TangentSpace I (γ r) := curveVelocityWithin I γ I₀
  let u' : ℝ → E := derivWithin (extChartAt I x₀ ∘ γ) I₀
  let v : ℝ → E := sectionCoord ℝ (F := E) γ V x₀
  let d : ℝ → E := sectionCoord ℝ (F := E) γ D x₀
  let Γ := christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  let _ : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ I₀ := h'.isAffineGeodesicOn.contMDiffOn
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ I₀ := h'.isAffineGeodesicOn.mdifferentiableOn
  have hu2 : ContDiffOn ℝ 2 (extChartAt I x₀ ∘ γ) I₀ := fun r hr ↦
    ((contMDiffAt_extChartAt' (I := I) (n := 2)
      (by simpa only [e, TangentBundle.trivializationAt_baseSet] using
        hbase r hr)).comp_contMDiffWithinAt r (hγ r hr)).contDiffWithinAt
  have hu' : ContinuousOn u' I₀ := (hu2.derivWithin (m := 0) hI₀ (by norm_num)).continuousOn
  have hv_diff (r : ℝ) (hr : r ∈ I₀) : DifferentiableWithinAt ℝ v I₀ r :=
    ((contDiffWithinAt_sectionCoord_iff γ V (hγ r hr) (hbase r hr)).2
      (h'.contMDiffOn r hr)).differentiableWithinAt (by norm_num)
  have hd_diff (r : ℝ) (hr : r ∈ I₀) : DifferentiableWithinAt ℝ d I₀ r :=
    ((contDiffWithinAt_sectionCoord_iff γ D ((hγ r hr).of_le one_le_two) (hbase r hr)).2
      (h'.contMDiffOn_alongCurveWithin r hr)).differentiableWithinAt one_ne_zero
  have hΓ_smooth : CMDiff[e.baseSet] ∞ Γ := contMDiffOn_christoffelMap (n := ∞) (finBasis ℝ E) _
  have hΓ_cont : ContinuousOn (fun r ↦ Γ (γ r)) I₀ :=
    hΓ_smooth.continuousOn.comp hγ.continuousOn hbase
  let R_op := chartCurvatureOp I Γ γ x₀ I₀
  let T_op := chartTorsionOp cov γ x₀ I₀
  let T_op' := derivWithin T_op I₀
  have hR_cont : ContinuousOn R_op I₀ := continuousOn_chartCurvatureOp I hI₀ hγ hbase hΓ_smooth
  have hT_diff : ContDiffOn ℝ 1 T_op I₀ := contDiffOn_chartTorsionOp cov hI₀ hγ hbase
  have hT'_cont : ContinuousOn T_op' I₀ :=
    (hT_diff.derivWithin (m := 0) hI₀ (by norm_num)).continuousOn
  have hR_apply (r : ℝ) (hr : r ∈ I₀) :
      R_op r (v r) =
        e.continuousLinearMapAt ℝ (γ r) (cov.curvatureTensor (γ r) (T r) (V r) (T r)) := by
    have hTr : e.symm (γ r) (u' r) = T r := by
      have hu'T := derivWithin_extChartAt_comp γ (hbase r hr) (hI₀ r hr)
        (hasMFDerivWithinAt_curveVelocityWithin (hγd r hr))
      rw [← e.symmL_apply (R := ℝ) (hbase r hr), show u' r = _ from hu'T,
        e.symmL_continuousLinearMapAt (hbase r hr)]
    dsimp only [R_op, v, T]
    rw [sectionCoord_apply]
    exact chartCurvatureOp_apply cov γ x₀ I₀ (hbase r hr) hTr (V r)
  have hv_deriv (r : ℝ) (hr : r ∈ I₀) :
      HasDerivWithinAt v (d r - Γ (γ r) (v r) (u' r)) I₀ r := by
    have hchart := symmL_alongCurveInChartWithin cov γ V (hbase r hr) (hγd r hr)
      (h'.differentiableWithinAt_sectionCoord hr)
    have heq := congrArg (e.continuousLinearMapAt ℝ (γ r)) hchart
    rw [e.continuousLinearMapAt_symmL (R := ℝ) (hbase r hr), alongCurveInChartWithin_apply] at heq
    dsimp only [v, d, u', Γ]
    rw [← sectionCoord_apply (F := E) γ D x₀ r] at heq
    exact (hv_diff r hr).hasDerivWithinAt.congr_deriv (eq_sub_of_add_eq heq)
  have hd_deriv (r : ℝ) (hr : r ∈ I₀) :
      HasDerivWithinAt d (R_op r (v r) + T_op' r (v r) + T_op r (d r - Γ (γ r) (v r) (u' r)) +
        Γ (γ r) (T_op r (v r)) (u' r) - Γ (γ r) (d r) (u' r)) I₀ r := by
    let W_tors : ∀ t, TangentSpace I (γ t) := fun t ↦ cov.torsion (γ t) (T t) (V t)
    have hD_chart := symmL_alongCurveInChartWithin cov γ D (hbase r hr) (hγd r hr)
      (h'.differentiableWithinAt_sectionCoord_alongCurveWithin hr)
    have hW_chart := symmL_alongCurveInChartWithin cov γ W_tors (hbase r hr) (hγd r hr)
      (h'.differentiableWithinAt_sectionCoord_torsion
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)) hr)
    have heq := congrArg (e.continuousLinearMapAt ℝ (γ r)) (h'.equation r hr)
    rw [← hD_chart, ← hW_chart, map_add, e.continuousLinearMapAt_symmL (R := ℝ) (hbase r hr),
      e.continuousLinearMapAt_symmL (R := ℝ) (hbase r hr), alongCurveInChartWithin_apply,
      alongCurveInChartWithin_apply] at heq
    have hW_eq : ∀ t ∈ I₀, sectionCoord ℝ (F := E) γ W_tors x₀ t = T_op t (v t) := fun t ht ↦ by
      dsimp only [T_op, chartTorsionOp, W_tors, v, T]
      rw [sectionCoord_apply, sectionCoord_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt (hbase t ht)]
    have hTv : HasDerivWithinAt (fun t ↦ T_op t (v t))
        (T_op' r (v r) + T_op r (d r - Γ (γ r) (v r) (u' r))) I₀ r :=
      (((hT_diff r hr).differentiableWithinAt one_ne_zero).hasDerivWithinAt).clm_apply
        (hv_deriv r hr)
    have hW_deriv : derivWithin (sectionCoord ℝ (F := E) γ W_tors x₀) I₀ r =
        T_op' r (v r) + T_op r (d r - Γ (γ r) (v r) (u' r)) :=
      (hTv.congr hW_eq (hW_eq r hr)).derivWithin (hI₀ r hr)
    rw [hW_deriv, hW_eq r hr, ← hR_apply r hr] at heq
    have hdd : derivWithin d I₀ r =
        R_op r (v r) + T_op' r (v r) + T_op r (d r - Γ (γ r) (v r) (u' r)) +
          Γ (γ r) (T_op r (v r)) (u' r) - Γ (γ r) (d r) (u' r) :=
      eq_sub_of_add_eq (by simpa only [d, u', Γ, add_assoc] using heq)
    exact (hd_diff r hr).hasDerivWithinAt.congr_deriv hdd
  let L := chartLinearSystemOp R_op T_op T_op' (fun r ↦ Γ (γ r)) u'
  have hL_cont : ContinuousOn L I₀ :=
    continuousOn_chartLinearSystemOp hR_cont hT_diff.continuousOn hT'_cont hΓ_cont hu'
  have hc_sub : D c = 0 := (h.alongCurveWithin_subset (hI₀ c hc) hsub hc).trans hDVc
  have hv_c : v c = 0 := by dsimp only [v]; rw [sectionCoord_apply, hVc, map_zero]
  have hd_c : d c = 0 := by dsimp only [d]; rw [sectionCoord_apply, hc_sub, map_zero]
  have hg_zero := eq_zero_of_linear_derivWithin_of_mem_Icc hL_cont
    (fun r hr ↦ by
      rw [chartLinearSystemOp_apply]
      exact (hv_deriv r hr).prodMk (hd_deriv r hr))
    hc (Prod.ext hv_c hd_c)
  intro r hr
  obtain ⟨hv0, hd0⟩ := Prod.mk.inj (hg_zero r hr)
  have hVr : V r = 0 := by
    have heq := congrArg (e.symmL ℝ (γ r)) hv0
    dsimp only [v] at heq
    rw [sectionCoord_apply, e.symmL_continuousLinearMapAt (hbase r hr), map_zero] at heq
    exact heq
  have hDr : alongCurveWithin cov γ V s r = 0 := by
    have heq := congrArg (e.symmL ℝ (γ r)) hd0
    dsimp only [d] at heq
    rw [sectionCoord_apply, e.symmL_continuousLinearMapAt (hbase r hr), map_zero] at heq
    exact (h.alongCurveWithin_subset (hI₀ r hr) hsub hr).symm.trans heq
  exact ⟨hVr, hDr⟩

/-- **Vanishing of affine Jacobi fields from zero initial data**: an affine Jacobi field whose
value and covariant derivative vanish at one point of a preconnected parameter set vanishes on that
set. -/
theorem IsAffineJacobiFieldOn.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero
    (h : IsAffineJacobiFieldOn cov γ V s) (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hV : V t₀ = 0) (hDV : alongCurveWithin cov γ V s t₀ = 0) (ht : t ∈ s) :
    V t = 0 := by
  classical
  rcases eq_or_ne t₀ t with rfl | hne
  · exact hV
  let a := min t₀ t
  let b := max t₀ t
  have hab_lt : a < b := lt_of_le_of_ne min_le_max fun heq ↦ hne (by
    rcases min_cases t₀ t with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases t₀ t with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith)
  have hab_sub : Icc a b ⊆ s := hs.Icc_subset
    (by rcases min_choice t₀ t with h1 | h1 <;> simpa only [a, h1])
    (by rcases max_choice t₀ t with h1 | h1 <;> simpa only [b, h1])
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    h.isAffineGeodesicOn.contMDiffOn.continuousOn.mono hab_sub
  let S : Set ℝ := {r ∈ Icc a b | V r = 0 ∧ alongCurveWithin cov γ V s r = 0}
  have hδ (r : ℝ) : ∃ δ > 0, r ∈ Icc a b →
      ∀ u ∈ Icc a b, u ∈ Ioo (r - δ) (r + δ) →
        γ u ∈ (trivializationAt E (TangentSpace I) (γ r)).baseSet := by
    by_cases hr : r ∈ Icc a b
    · have hmem := (hγ_cont r hr).preimage_mem_nhdsWithin
        ((trivializationAt E (TangentSpace I) (γ r)).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)))
      rw [Metric.mem_nhdsWithin_iff] at hmem
      obtain ⟨δ, hδpos, hδball⟩ := hmem
      exact ⟨δ, hδpos, fun _ u hu1 hu2 ↦ hδball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu2.1], by linarith [hu2.2]⟩, hu1⟩⟩
    · exact ⟨1, one_pos, fun habs ↦ absurd habs hr⟩
  choose δ hδpos hδbase using hδ
  have hpropagate {r u : ℝ} (hr : r ∈ Icc a b) (hu : u ∈ Icc a b)
      (hu_oo : u ∈ Ioo (r - δ r / 2) (r + δ r / 2))
      {c : ℝ} (hc : c = r ∨ c = u) (hVc : V c = 0) (hDVc : alongCurveWithin cov γ V s c = 0) :
      ∀ w ∈ Icc a b, w = r ∨ w = u → V w = 0 ∧ alongCurveWithin cov γ V s w = 0 := by
    let p := max a (r - δ r / 2)
    let q := min b (r + δ r / 2)
    have hhalf : 0 < δ r / 2 := half_pos (hδpos r)
    have hpq : p < q := by
      simp only [p, q, lt_min_iff, max_lt_iff]
      exact ⟨⟨hab_lt, by linarith [hr.2]⟩, ⟨by linarith [hr.1], by linarith⟩⟩
    have hsub : Icc p q ⊆ s := fun w hw ↦
      hab_sub ⟨(le_max_left _ _).trans hw.1, hw.2.trans (min_le_left _ _)⟩
    have hbase : ∀ w ∈ Icc p q, γ w ∈ (trivializationAt E (TangentSpace I) (γ r)).baseSet :=
      fun w hw ↦ hδbase r hr w ⟨(le_max_left _ _).trans hw.1, hw.2.trans (min_le_left _ _)⟩
        ⟨by linarith [(le_max_right a (r - δ r / 2)).trans hw.1],
         by linarith [hw.2.trans (min_le_right b (r + δ r / 2))]⟩
    have hr_pq : r ∈ Icc p q := ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩
    have hu_pq : u ∈ Icc p q := ⟨max_le hu.1 hu_oo.1.le, le_min hu.2 hu_oo.2.le⟩
    have hc_pq : c ∈ Icc p q := hc.elim (fun hcr ↦ hcr ▸ hr_pq) (fun hcu ↦ hcu ▸ hu_pq)
    have hres := affineJacobi_eq_zero_of_chart h hpq hsub (γ r) hbase hc_pq hVc hDVc
    intro w _ hw
    exact hw.elim (fun hwr ↦ hwr ▸ hres r hr_pq) (fun hwu ↦ hwu ▸ hres u hu_pq)
  let U₁ : Set ℝ := ⋃ (r : ℝ) (_ : r ∈ S), Ioo (r - δ r / 2) (r + δ r / 2)
  let U₂ : Set ℝ := ⋃ (r : ℝ) (_ : r ∈ Icc a b \ S), Ioo (r - δ r / 2) (r + δ r / 2)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hcov_union : Icc a b ⊆ U₁ ∪ U₂ := fun r hr ↦ by
    by_cases hrs : r ∈ S
    · exact Or.inl (mem_biUnion hrs ⟨by linarith [hδpos r], by linarith [hδpos r]⟩)
    · exact Or.inr (mem_biUnion ⟨hr, hrs⟩ ⟨by linarith [hδpos r], by linarith [hδpos r]⟩)
  have hU₁_sub : Icc a b ∩ U₁ ⊆ S := by
    rintro u ⟨hu, hU1⟩
    simp only [U₁, mem_iUnion, exists_prop] at hU1
    obtain ⟨r, hrS, hu_oo⟩ := hU1
    have hres := hpropagate hrS.1 hu hu_oo (Or.inl rfl) hrS.2.1 hrS.2.2 u hu (Or.inr rfl)
    exact ⟨hu, hres.1, hres.2⟩
  have ht₀_ab : t₀ ∈ Icc a b := ⟨min_le_left t₀ t, le_max_left t₀ t⟩
  have ht₀_S : t₀ ∈ S := ⟨ht₀_ab, hV, hDV⟩
  have ht₀_U1 : t₀ ∈ Icc a b ∩ U₁ := ⟨ht₀_ab,
    mem_biUnion ht₀_S ⟨by linarith [hδpos t₀], by linarith [hδpos t₀]⟩⟩
  have ht_ab : t ∈ Icc a b := ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  by_contra hne_t
  have ht_U2 : t ∈ Icc a b ∩ U₂ := ⟨ht_ab,
    mem_biUnion ⟨ht_ab, fun hts ↦ hne_t hts.2.1⟩ ⟨by linarith [hδpos t], by linarith [hδpos t]⟩⟩
  obtain ⟨u, hu, hu1, hu2⟩ :=
    isPreconnected_Icc (a := a) (b := b) U₁ U₂ hU₁_open hU₂_open hcov_union
      ⟨t₀, ht₀_U1⟩ ⟨t, ht_U2⟩
  have huS : u ∈ S := hU₁_sub ⟨hu, hu1⟩
  simp only [U₂, mem_iUnion, exists_prop] at hu2
  obtain ⟨r, ⟨hr, hr_notS⟩, hu_oo⟩ := hu2
  have hres := hpropagate hr hu hu_oo (Or.inr rfl) huS.2.1 huS.2.2 r hr (Or.inl rfl)
  exact hr_notS ⟨hr, hres.1, hres.2⟩

/-- **Uniqueness of affine Jacobi fields**: two affine Jacobi fields along the same affine
geodesic with the same value and covariant derivative at one parameter of a preconnected parameter
set agree on that set. -/
theorem IsAffineJacobiFieldOn.eq_of_eq_of_alongCurveWithin_eq
    (hV : IsAffineJacobiFieldOn cov γ V s) (hW : IsAffineJacobiFieldOn cov γ W s)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : V t₀ = W t₀)
    (h₁ : alongCurveWithin cov γ V s t₀ = alongCurveWithin cov γ W s t₀) (ht : t ∈ s) :
    V t = W t := by
  have hW' := hW.const_smul (-1)
  have hD : alongCurveWithin cov γ (fun r ↦ V r + (-1 : ℝ) • W r) s t₀ =
      alongCurveWithin cov γ V s t₀ + (-1 : ℝ) • alongCurveWithin cov γ W s t₀ := by
    rw [alongCurveWithin_add cov γ V _ s (hV.differentiableWithinAt_sectionCoord ht₀)
      (hW'.differentiableWithinAt_sectionCoord ht₀), alongCurveWithin_const_smul]
  have h := (hV.add hW').eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero hs ht₀
    (by simp [h₀]) (by rw [hD, h₁, neg_one_smul, add_neg_cancel]) ht
  simpa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using h

/-- **Affine Jacobi fields along a radial geodesic compute the differential of `affineExp`.**
Any affine Jacobi field `X` along `t ↦ affineExp cov p (t • v)` on a preconnected subset
`s ⊆ affineGeodesicInterval cov p v` containing `0` with `X 0 = 0` and `D_t X 0 = w` equals
`t ↦ mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w)` on `s`. -/
theorem IsAffineJacobiFieldOn.eq_mfderiv_affineExp [I.Boundaryless] {p : M}
    {v w : TangentSpace I p} {X : ∀ t : ℝ, TangentSpace I (affineExp cov p (t • v))}
    {s : Set ℝ} (hX : IsAffineJacobiFieldOn cov (fun t : ℝ ↦ affineExp cov p (t • v)) X s)
    (hs : IsPreconnected s) (hsub : s ⊆ affineGeodesicInterval cov p v) (h0 : (0 : ℝ) ∈ s)
    (hX0 : X 0 = 0)
    (hDX0 : alongCurveWithin cov (fun t : ℝ ↦ affineExp cov p (t • v)) X s 0 = w)
    {t : ℝ} (ht : t ∈ s) :
    X t = mfderiv 𝓘(ℝ, E) I (affineExp cov p) (t • v) (t • w) := by
  have hJ := isAffineJacobiFieldOn_mfderiv_affineExp cov p v w
  refine hX.eq_of_eq_of_alongCurveWithin_eq (hJ.mono hX.uniqueDiffOn hsub) hs h0 ?_ ?_ ht
  · rw [hX0, mfderiv_affineExp_smul_zero]
  · rw [hDX0, hJ.alongCurveWithin_subset (hX.uniqueDiffOn 0 h0) hsub h0,
      alongCurveWithin_mfderiv_affineExp_zero]

end Uniqueness

/-! ### 5. Non-vacuity and sharpness witness with nonzero torsion -/

section Witness

/-- **Non-vacuity and sharpness witness with nonzero torsion**: on `EuclideanSpace ℝ (Fin 3)`,
the smooth metric connection `cov` with prescribed skew torsion `euclid3SkewTwoTensor` has
nonzero torsion, and along the radial affine geodesic `γ(t) = affineExp cov 0 (t • e₀)` the
radial Jacobi field `J(t) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (affineExp cov 0) (t • e₀) (t • e₁)`
satisfies `J(0) = 0`, `D_t J(0) = e₁`, and nonzero torsion contribution
`D_t(τ(γ', J))(0) ≠ 0`, forcing `D_t² J(0) ≠ 0` despite `R(γ'(0), J(0))γ'(0) = 0`. -/
theorem alongCurveWithin_torsion_mfderiv_affineExp_euclid3_ne_zero :
    let E := EuclideanSpace ℝ (Fin 3)
    let I := 𝓘(ℝ, E)
    let cov := (SmoothMetricConnection.ofSkewTorsion I E euclid3SkewTwoTensor).cov
    let e₀ : TangentSpace I (0 : E) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₁ : TangentSpace I (0 : E) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let γ : ℝ → E := fun t ↦ affineExp cov (0 : E) (t • e₀)
    let s := affineGeodesicInterval cov (0 : E) e₀
    let J : ∀ t, TangentSpace I (γ t) :=
      fun t ↦ mfderiv I I (affineExp cov (0 : E)) (t • e₀) (t • e₁)
    IsAffineJacobiFieldOn cov γ J s ∧
      cov.torsion ≠ 0 ∧
      alongCurveWithin cov γ
        (fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (J t)) s 0 ≠ 0 ∧
      alongCurveWithin cov γ (alongCurveWithin cov γ J s) s 0 ≠ 0 := by
  intro E I cov e₀ e₁ γ s J
  have hJ : IsAffineJacobiFieldOn cov γ J s :=
    isAffineJacobiFieldOn_mfderiv_affineExp cov (0 : E) e₀ e₁
  have htor_ne : cov.torsion (0 : E) e₀ e₁ ≠ 0 := by
    have hcomm := alongCurve_curveVelocity_euclid3_ne_zero
    dsimp only at hcomm
    let e₀' : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₁' : E := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let f : ℝ → ℝ → E := fun u v ↦ u • e₀' + v • e₁'
    have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (minSmoothness ℝ 2)
        (fun z : ℝ × ℝ ↦ f z.1 z.2) (0, 0) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact (contMDiff_iff_contDiff.mpr (by dsimp [f]; fun_prop)).contMDiffAt
    have hsub := alongCurve_curveVelocity_fst_sub_snd cov hf
    have hvel_lin (c : ℝ → E) (v : E) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0)
        (hd : HasDerivAt c v 0) : curveVelocity I c 0 = v := by
      have hr := derivWithin_extChartAt_comp (x := c 0) (s := univ) c
        (FiberBundle.mem_baseSet_trivializationAt _ _ (c 0)) uniqueDiffWithinAt_univ
        (hasMFDerivAt_curveVelocity hc).hasMFDerivWithinAt
      rw [derivWithin_univ, continuousLinearMapAt_trivializationAt_self,
        extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hr
      exact hr.symm.trans hd.deriv
    have hvel0 : curveVelocity I (f 0) 0 = e₁ :=
      hvel_lin (f 0) e₁' (mdifferentiableAt_iff_differentiableAt.mpr (by dsimp [f]; fun_prop))
        (by dsimp [f]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₁')
    have hvel1 : curveVelocity I (fun q ↦ f q 0) 0 = e₀ :=
      hvel_lin (fun q ↦ f q 0) e₀'
        (mdifferentiableAt_iff_differentiableAt.mpr (by dsimp [f]; fun_prop))
        (by dsimp [f]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀')
    have hf00 : f 0 0 = (0 : E) := by simp [f]
    have htor_eq : cov.torsion (0 : E) e₁ e₀ ≠ 0 := by
      change alongCurve cov (f 0) (fun r ↦ curveVelocity I (fun q ↦ f q r) 0) 0 -
          alongCurve cov (fun q ↦ f q 0) (fun q ↦ curveVelocity I (f q) 0) 0 ≠ 0 at hcomm
      rw [hsub, hf00, hvel0, hvel1] at hcomm
      exact hcomm
    intro h0
    apply htor_eq
    rw [cov.torsion_antisymm, h0, neg_zero]
  have hcov_tor_ne : cov.torsion ≠ 0 := fun h0 ↦ htor_ne (by rw [h0]; simp)
  have hγ0 : γ 0 = (0 : E) := by dsimp only [γ]; rw [zero_smul, affineExp_zero]
  have hvel0 : curveVelocityWithin I γ s 0 = e₀ := by
    dsimp only [γ, s]
    rw [curveVelocityWithin_of_mem_nhds (isOpen_affineGeodesicInterval.mem_nhds
      zero_mem_affineGeodesicInterval)]
    exact curveVelocity_affineExp_smul_zero cov (0 : E) e₀
  have hJ0 : J 0 = 0 := mfderiv_affineExp_smul_zero cov (0 : E) e₀ e₁
  have hDJ0 : alongCurveWithin cov γ J s 0 = e₁ :=
    alongCurveWithin_mfderiv_affineExp_zero cov (0 : E) e₀ e₁
  have hpt : ∀ x : E, x = (0 : E) → ∀ u v : E, cov.torsion x u v = cov.torsion (0 : E) u v :=
    fun x hx u v ↦ hx ▸ rfl
  have hDDJ0 : alongCurveWithin cov γ (alongCurveWithin cov γ J s) s 0 =
      cov.torsion (0 : E) e₀ e₁ := by
    have h := hJ.alongCurveWithin_alongCurveWithin_of_eq_zero zero_mem_affineGeodesicInterval hJ0
    rw [hvel0, hDJ0] at h
    exact h.trans (hpt (γ 0) hγ0 e₀ e₁)
  have htor_deriv0 : alongCurveWithin cov γ
      (fun t ↦ cov.torsion (γ t) (curveVelocityWithin I γ s t) (J t)) s 0 =
      cov.torsion (0 : E) e₀ e₁ := by
    have heq := hJ.equation 0 zero_mem_affineGeodesicInterval
    rw [hJ0, map_zero, LinearMap.zero_apply, zero_add] at heq
    exact heq.symm.trans hDDJ0
  refine ⟨hJ, hcov_tor_ne, ?_, ?_⟩
  · rw [htor_deriv0]; exact htor_ne
  · rw [hDDJ0]; exact htor_ne

end Witness

end PaperLib.Manifold

end
