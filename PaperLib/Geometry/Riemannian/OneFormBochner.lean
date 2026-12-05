/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import PaperLib.Geometry.Riemannian.WeightedBishopGromov.SmoothCutoff

/-!
# Bochner–Weitzenböck Formula for One-Forms and Weighted $L^2$ Liouville Theorems

Metric-dual calculus of smooth $1$-forms on $(M, g)$, Bochner's identity for closed and harmonic
$1$-forms, the smooth regularized Kato inequality, and Yau's weighted $L^2$-subharmonic Liouville
theorems on complete smooth metric measure spaces $(M, g, e^{-f} dV_g)$.

## Main declarations
- `Manifold.rieszVectorField`, `Manifold.alternatingFormInner_one_self_eq_norm_sq_rieszVectorField`
- `Manifold.mextDerivₗ_one_eq_zero_iff_leviCivita_symm`, `Manifold.IsHarmonicOneForm`,
  `Manifold.codifferential_one_eq_neg_divergence`,
  `Manifold.mem_harmonicForms_one_iff_isHarmonicOneForm`
- `Manifold.laplaceBeltrami_norm_sq_of_inner_leviCivita_comm`,
  `Manifold.IsHarmonicOneForm.laplaceBeltrami_norm_sq`,
  `Manifold.IsHarmonicOneForm.weightedLaplacian_norm_sq`,
  `Manifold.norm_mgradient_sqrt_norm_sq_add_sq_le`
- `Manifold.mgradient_eq_zero_of_weightedLaplacian_nonneg_of_integrable`,
  `Manifold.apply_eq_of_weightedLaplacian_nonneg_of_integrable`,
  `Manifold.eq_zero_of_weightedLaplacian_norm_sq_ge_of_integrable`, `Manifold.realCoordOneForm`

## References
- S. Bochner, *Vector fields and Ricci curvature*, Bull. Amer. Math. Soc. 52 (1946), 776–797.
- S.-T. Yau, *Some function-theoretic properties of complete Riemannian manifold and their
  applications to geometry*, Indiana Univ. Math. J. 25 (1976), 659–670.
- P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171 (2016), Chapter 9.
- S. Pigola, M. Rimoldi, and A. G. Setti, *Remarks on non-compact gradient Ricci solitons*,
  Math. Z. 268 (2011), 777–790.
-/

@[expose] public section
noncomputable section
open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology
namespace Manifold

/-! ### 1. Musical Isomorphism (`rieszVectorField`) and Pointwise Form Norm -/
section MusicalIso
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **metric-dual (sharp) vector field** $\alpha^\#$ of a smooth $1$-form $\alpha$. -/
def rieszVectorField (α : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)

/-- Definitional unfolding of `Manifold.rieszVectorField`. -/
theorem rieszVectorField_def (α : SmoothForm I M ℝ 1) (x : M) : rieszVectorField α x =
    Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x) := rfl

/-- Characteristic identity $\langle \alpha^\#(x), v\rangle = \alpha_x(v)$. -/
@[simp] theorem inner_rieszVectorField_left (α : SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) : inner ℝ (rieszVectorField α x) v = α.1 x ![v] := by
  rw [rieszVectorField_def, Riemannian.Tensor.inner_rieszDual,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Symmetric characteristic identity $\langle v, \alpha^\#(x)\rangle = \alpha_x(v)$. -/
@[simp] theorem inner_rieszVectorField_right (α : SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) : inner ℝ v (rieszVectorField α x) = α.1 x ![v] := by
  rw [real_inner_comm, inner_rieszVectorField_left]

/-- The metric-dual vector field of the zero $1$-form vanishes. -/
@[simp] theorem rieszVectorField_zero (x : M) :
    rieszVectorField (I := I) (0 : SmoothForm I M ℝ 1) x = 0 := ext_inner_right ℝ fun _ ↦ by simp

/-- The metric-dual vector field is additive in the $1$-form. -/
@[simp] theorem rieszVectorField_add (α β : SmoothForm I M ℝ 1) (x : M) :
    rieszVectorField (α + β) x = rieszVectorField α x + rieszVectorField β x :=
  ext_inner_right ℝ fun _ ↦ by simp [inner_add_left]

/-- The metric-dual vector field commutes with real scalar multiplication. -/
@[simp] theorem rieszVectorField_smul (c : ℝ) (α : SmoothForm I M ℝ 1) (x : M) :
    rieszVectorField (c • α) x = c • rieszVectorField α x :=
  ext_inner_right ℝ fun _ ↦ by simp [real_inner_smul_left]

/-- A smooth $1$-form vanishes identically if and only if its metric-dual vector field does. -/
theorem rieszVectorField_eq_zero_iff (α : SmoothForm I M ℝ 1) :
    (∀ x, rieszVectorField α x = 0) ↔ α = 0 :=
  ⟨fun h ↦ Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, ← inner_rieszVectorField_left,
      h x, inner_zero_left]; simp), fun h x ↦ by rw [h, rieszVectorField_zero]⟩

private theorem smoothForm_one_eq_alternatingFormEquiv (α : SmoothForm I M ℝ 1) (x : M) :
    α.1 x = alternatingFormEquiv (TangentSpace I x) 1
      (exteriorPower.ιMulti ℝ 1 ![rieszVectorField α x]) := by
  ext v; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl,
    alternatingFormEquiv_ιMulti_apply, Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero,
    Matrix.cons_val_zero, Matrix.cons_val_zero, inner_rieszVectorField_left]

/-- Pointwise Gram inner product of $1$-forms equals $\langle \alpha^\#, \beta^\#\rangle$. -/
theorem alternatingFormInner_one_eq_inner_rieszVectorField (α β : SmoothForm I M ℝ 1) (x : M) :
    alternatingFormInner (TangentSpace I x) 1 (α.1 x) (β.1 x) =
      inner ℝ (rieszVectorField α x) (rieszVectorField β x) := by
  rw [smoothForm_one_eq_alternatingFormEquiv α x, smoothForm_one_eq_alternatingFormEquiv β x,
    alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_unique,
    Matrix.of_apply, Fin.default_eq_zero, Matrix.cons_val_zero, Matrix.cons_val_zero]

/-- Pointwise squared norm of a smooth $1$-form equals $\|\alpha^\#(x)\|^2$. -/
theorem alternatingFormInner_one_self_eq_norm_sq_rieszVectorField (α : SmoothForm I M ℝ 1)
    (x : M) : alternatingFormInner (TangentSpace I x) 1 (α.1 x) (α.1 x) =
      ‖rieszVectorField α x‖ ^ 2 := by
  rw [alternatingFormInner_one_eq_inner_rieszVectorField, real_inner_self_eq_norm_sq]

/-- Pairing $\nabla f$ with $\alpha^\#$ equals $\alpha(\nabla f)$ and $df(\alpha^\#)$. -/
theorem inner_mgradient_rieszVectorField (f : M → ℝ) (α : SmoothForm I M ℝ 1) (x : M) :
    inner ℝ (mgradient I f x) (rieszVectorField α x) = α.1 x ![mgradient I f x] ∧
      inner ℝ (mgradient I f x) (rieszVectorField α x) = mvfderiv I f x (rieszVectorField α x) :=
  ⟨inner_rieszVectorField_right α x (mgradient I f x), inner_mgradient (rieszVectorField α x)⟩

section Smoothness
variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
/-- On a smooth Riemannian manifold, $\alpha^\#$ is a $C^\infty$ vector field. -/
theorem contMDiff_rieszVectorField (α : SmoothForm I M ℝ 1) :
    ContMDiff I I.tangent ∞ (T% (rieszVectorField α)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact fun x ↦ Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x)
    fun j ↦ (contMDiffAt_totalSpace_iff.1
      (((SmoothForm.degreeOneEquiv α).contMDiff x).clm_bundle_apply
        ((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
          ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt' x))))).2

/-- The pointwise squared norm $x \mapsto \|\alpha^\#(x)\|^2$ of a smooth $1$-form is $C^\infty$. -/
theorem contMDiff_norm_sq_rieszVectorField (α : SmoothForm I M ℝ 1) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖rieszVectorField α x‖ ^ 2) := by
  rw [show (fun x ↦ ‖rieszVectorField α x‖ ^ 2) = fun x ↦ inner ℝ (rieszVectorField α x)
    (rieszVectorField α x) from funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
    (contMDiff_rieszVectorField α) (contMDiff_rieszVectorField α)
end Smoothness
end MusicalIso

/-! ### 2. Closedness, Harmonic One-Forms, and the Oriented Hodge Bridge -/
section SmoothRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise exterior derivative of a smooth $1$-form:
$d\alpha_x(u, v) = \langle \nabla_u \alpha^\#, v\rangle - \langle \nabla_v \alpha^\#, u\rangle$. -/
theorem mextDeriv_one_apply_eq_sub_inner_leviCivita (α : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x) : (mextDerivₗ I 1 α).1 x ![u, v] =
      inner ℝ ((leviCivitaConnection I M) (rieszVectorField α) x u) v -
        inner ℝ ((leviCivitaConnection I M) (rieszVectorField α) x v) u := by
  set cov := leviCivitaConnection I M
  set φ : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ SmoothForm.degreeOneEquiv α y
  have hφ := ((SmoothForm.degreeOneEquiv α).contMDiff x).mdifferentiableAt (by simp)
  have hφ_eq (y : M) (w : TangentSpace I y) : φ y w = inner ℝ (rieszVectorField α y) w := by
    rw [inner_rieszVectorField_left, ← SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hhom (a b : TangentSpace I x) : cov.hom (CovariantDerivative.trivial ℝ) φ x a b =
      inner ℝ (cov (rieszVectorField α) x a) b := by
    have hd := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend E a) ((contMDiff_rieszVectorField α x).mdifferentiableAt (by simp))
      (FiberBundle.mdifferentiableAt_extend I E b)
    simp only [FiberBundle.extend_apply_self] at hd
    rw [cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hφ a b,
      CovariantDerivative.trivial_apply, show (fun y ↦ φ y (FiberBundle.extend E b y)) =
        fun y ↦ inner ℝ (rieszVectorField α y) (FiberBundle.extend E b y) from
          funext fun y ↦ hφ_eq y _, hd]
    change inner ℝ (cov (rieszVectorField α) x a) b + inner ℝ (rieszVectorField α x)
      (cov (FiberBundle.extend E b) x a) - φ x (cov (FiberBundle.extend E b) x a) = _
    rw [hφ_eq x]; ring
  rw [mextDerivₗ_apply, show α.1 = fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
    (TangentSpace I y) ℝ (0 : Fin 1) (φ y) from funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦
      by rw [show w = ![w 0] from funext fun i ↦ by fin_cases i; rfl,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
        SmoothForm.degreeOneEquiv_apply_apply_vec],
    cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero
      (congrFun (torsion_leviCivitaConnection_eq_zero I) x) hφ u v, hhom u v, hhom v u]

/-- A smooth $1$-form $\alpha$ is closed iff $(u, v) \mapsto \langle \nabla_u \alpha^\#, v\rangle$
is symmetric everywhere. -/
theorem mextDerivₗ_one_eq_zero_iff_leviCivita_symm (α : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 α = 0 ↔ ∀ (x : M) (u v : TangentSpace I x),
      inner ℝ ((leviCivitaConnection I M) (rieszVectorField α) x u) v =
        inner ℝ ((leviCivitaConnection I M) (rieszVectorField α) x v) u :=
  ⟨fun h x u v ↦ by
    have hpt : (mextDerivₗ I 1 α).1 x ![u, v] = 0 := by simp [h]
    rwa [mextDeriv_one_apply_eq_sub_inner_leviCivita, sub_eq_zero] at hpt,
   fun hsym ↦ Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ by
    rw [show w = ![w 0, w 1] from funext fun i ↦ by fin_cases i <;> rfl]
    change (mextDerivₗ I 1 α).1 x ![w 0, w 1] = 0
    rw [mextDeriv_one_apply_eq_sub_inner_leviCivita, hsym x (w 0) (w 1), sub_self])⟩

variable (I) in
/-- **Orientation-free harmonic $1$-form**: $d\alpha = 0$ and $\mathrm{div}\,\alpha^\# = 0$. -/
def IsHarmonicOneForm (α : SmoothForm I M ℝ 1) : Prop :=
  mextDerivₗ I 1 α = 0 ∧ ∀ x : M, divergence I (rieszVectorField α) x = 0

/-- Definitional unfolding of `Manifold.IsHarmonicOneForm`. -/
theorem isHarmonicOneForm_def (α : SmoothForm I M ℝ 1) : IsHarmonicOneForm I α ↔
    mextDerivₗ I 1 α = 0 ∧ ∀ x : M, divergence I (rieszVectorField α) x = 0 := Iff.rfl

/-- Characterization of `Manifold.IsHarmonicOneForm`. -/
@[simp] theorem isHarmonicOneForm_iff (α : SmoothForm I M ℝ 1) : IsHarmonicOneForm I α ↔
    mextDerivₗ I 1 α = 0 ∧ ∀ x : M, divergence I (rieszVectorField α) x = 0 := Iff.rfl

/-- A harmonic $1$-form is closed. -/
theorem IsHarmonicOneForm.mextDeriv_eq_zero {α : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) : mextDerivₗ I 1 α = 0 := hα.1

/-- The metric-dual vector field of a harmonic $1$-form is divergence-free. -/
theorem IsHarmonicOneForm.divergence_eq_zero {α : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) (x : M) : divergence I (rieszVectorField α) x = 0 := hα.2 x

/-- The covariant derivative of the metric-dual vector field of a harmonic $1$-form is symmetric. -/
theorem IsHarmonicOneForm.inner_leviCivita_comm {α : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) (rieszVectorField α) x u) v =
      inner ℝ ((leviCivitaConnection I M) (rieszVectorField α) x v) u :=
  (mextDerivₗ_one_eq_zero_iff_leviCivita_symm α).mp hα.1 x u v

/-- The zero $1$-form is harmonic. -/
theorem isHarmonicOneForm_zero : IsHarmonicOneForm I (0 : SmoothForm I M ℝ 1) :=
  ⟨map_zero _, fun _ ↦ by
    rw [show rieszVectorField (I := I) (0 : SmoothForm I M ℝ 1) = 0 from
      funext rieszVectorField_zero, divergence_zero]⟩

/-- The sum of two harmonic $1$-forms is harmonic. -/
theorem IsHarmonicOneForm.add {α β : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) (hβ : IsHarmonicOneForm I β) : IsHarmonicOneForm I (α + β) :=
  ⟨by rw [map_add, hα.1, hβ.1, add_zero], fun x ↦ by
    rw [show rieszVectorField (α + β) = rieszVectorField α + rieszVectorField β from
      funext (rieszVectorField_add α β), divergence_add I _ _ x
      ((contMDiff_rieszVectorField α x).mdifferentiableAt (by simp))
      ((contMDiff_rieszVectorField β x).mdifferentiableAt (by simp)), hα.2 x, hβ.2 x, add_zero]⟩

/-- A real scalar multiple of a harmonic $1$-form is harmonic. -/
theorem IsHarmonicOneForm.smul {α : SmoothForm I M ℝ 1} (hα : IsHarmonicOneForm I α) (c : ℝ) :
    IsHarmonicOneForm I (c • α) :=
  ⟨by rw [map_smul, hα.1, smul_zero], fun x ↦ by
    rw [show rieszVectorField (c • α) = c • rieszVectorField α from
      funext (rieszVectorField_smul c α), divergence_smul I c _ x
      ((contMDiff_rieszVectorField α x).mdifferentiableAt (by simp)), hα.2 x, mul_zero]⟩

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Hodge star of a $1$-form**: $\star \alpha = \iota_{\alpha^\#} \mathrm{vol}$. -/
theorem hodgeStar_one_eq_interior_rieszVectorField {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hl : 1 + l = l + 1)
    (α : SmoothForm I M ℝ 1) : RoughForm.hodgeStar o hl α.1 =
      (riemannianVolumeForm o).interior (rieszVectorField α) := by
  funext x; let _ := o.fact_finrank_tangentSpace x; ext w
  rw [RoughForm.hodgeStar_apply, smoothForm_one_eq_alternatingFormEquiv α x,
    _root_.Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, RoughForm.interior_apply,
    riemannianVolumeForm_apply, Fin.append_left_eq_cons]
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self, Matrix.cons_val_zero]; rfl

/-- **Codifferential of a $1$-form**: $(d^*\alpha)_x(0) = -\mathrm{div}\,\alpha^\#(x)$. -/
theorem codifferential_one_eq_neg_divergence {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hkl : 0 + 1 + l = l + 1)
    (α : SmoothForm I M ℝ 1) (x : M) :
    (SmoothForm.codifferential o hkl α).1 x 0 = -divergence I (rieszVectorField α) x := by
  rw [SmoothForm.codifferential_apply o hkl (by omega : l + 1 + 0 = l + 1),
    Odd.neg_one_pow ⟨l + 1, by ring⟩]
  simp only [SetLike.val_smul, SmoothForm.coe_hodgeStar, mextDerivₗ_apply]
  rw [hodgeStar_one_eq_interior_rieszVectorField o hkl α, mextDeriv_interior_riemannianVolumeForm o
    ((contMDiff_rieszVectorField α).mdifferentiable (by simp)),
    RoughForm.hodgeStar_smul_riemannianVolumeForm]; simp [RoughForm.ofFunction_apply]

/-- A smooth $1$-form is coclosed ($d^*\alpha = 0$) iff $\mathrm{div}\,\alpha^\# = 0$ everywhere. -/
theorem codifferential_one_eq_zero_iff_divergence_eq_zero {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hkl : 0 + 1 + l = l + 1)
    (α : SmoothForm I M ℝ 1) : SmoothForm.codifferential o hkl α = 0 ↔
      ∀ x : M, divergence I (rieszVectorField α) x = 0 :=
  ⟨fun h x ↦ by
    have hx := codifferential_one_eq_neg_divergence o hkl α x; rw [h] at hx
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at hx
    linarith,
   fun h ↦ Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [Subsingleton.elim v 0, codifferential_one_eq_neg_divergence o hkl α x, h x, neg_zero]; rfl)⟩

/-- Every orientation-free harmonic $1$-form lies in the Hodge harmonic subspace. -/
theorem IsHarmonicOneForm.mem_harmonicForms {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hl : 1 + l = l + 1)
    {α : SmoothForm I M ℝ 1} (hα : IsHarmonicOneForm I α) : α ∈ harmonicForms o hl := by
  rw [TauCeti.mem_harmonicForms]
  have hcod := (codifferential_one_eq_zero_iff_divergence_eq_zero o
    (by omega : 0 + 1 + l = l + 1) α).mpr hα.2
  rcases l with _ | l
  · rw [SmoothForm.hodgeLaplacian_add_one_zero, hcod, map_zero]
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hl (by omega), hα.1, hcod,
      map_zero, map_zero, add_zero]

/-- **Oriented Hodge bridge**: on a compact oriented boundaryless Riemannian manifold,
`α ∈ TauCeti.harmonicForms o hl ↔ IsHarmonicOneForm I α`. -/
theorem mem_harmonicForms_one_iff_isHarmonicOneForm [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin (l + 1)))
    (hl : 1 + l = l + 1) (α : SmoothForm I M ℝ 1) :
    α ∈ harmonicForms o hl ↔ IsHarmonicOneForm I α := by
  rw [mem_harmonicForms_add_one_iff o hl, isHarmonicOneForm_iff,
    codifferential_one_eq_zero_iff_divergence_eq_zero o hl]

/-! ### 3. Bochner–Weitzenböck Identity and Smooth Kato Inequality -/
private def covBilinForm (X : Π y : M, TangentSpace I y) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ).comp (leviCivitaConnection I M X y)

private theorem mdifferentiableAt_covBilinForm_apply {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) {x : M} {σ τ : Π y : M, TangentSpace I y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ covBilinForm (I := I) X y (σ y) (τ y)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hhom := (inferInstance :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞).contMDiff.contMDiff hX.contMDiffOn
  exact mdifferentiableAt_inner
    (((hhom.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply hσ) hτ

/-- Gradient of $\|X\|^2$: $\langle \nabla \|X\|^2, u\rangle = 2\langle \nabla_u X, X\rangle$. -/
theorem inner_mgradient_norm_sq {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (x : M) (u : TangentSpace I x) :
    inner ℝ (mgradient I (fun y ↦ ‖X y‖ ^ 2) x) u =
      2 * inner ℝ ((leviCivitaConnection I M) X x u) (X x) := by
  have hd := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (FiberBundle.extend E u)
    ((hX x).mdifferentiableAt (by simp)) ((hX x).mdifferentiableAt (by simp))
  simp only [FiberBundle.extend_apply_self] at hd
  rw [inner_mgradient, show (fun y ↦ ‖X y‖ ^ 2) = fun y ↦ inner ℝ (X y) (X y) from
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm, hd, real_inner_comm (X x)]; ring

private theorem inner_secondCovariantDerivative_eq_derivBilinearTensor [T2Space M]
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent ∞ (T% X))
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) X x u v) w =
      (leviCivitaConnection I M).derivBilinearTensor (covBilinForm (I := I) X) x v w u := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hd := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (FiberBundle.extend E u)
    ((cov.contMDiff_apply hV hX).mdifferentiable (by simp) x) (hW.mdifferentiable (by simp) x)
  simp only [FiberBundle.extend_apply_self] at hd
  rw [cov.derivBilinearTensor_apply (fun _ _ hσ hτ ↦ mdifferentiableAt_covBilinForm_apply hX hσ hτ)
    (hV.mdifferentiable (by simp) x) (hW.mdifferentiable (by simp) x) u]
  simp only [covBilinForm, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
  rw [hd, cov.secondCovariantDerivative_apply cov hX x hV]; simp only [cov, inner_sub_left]; ring

/-- **Bochner–Weitzenböck identity for symmetric covariant derivatives**: for smooth $X$ with
symmetric $\nabla X$, $\Delta \|X\|^2 = 2\sum_i \|\nabla_{b_i} X\|^2 + 2\,d(\mathrm{div}\,X)(X) +
2\,\mathrm{Ric}(X, X)$. -/
theorem laplaceBeltrami_norm_sq_of_inner_leviCivita_comm [T2Space M]
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hsym : ∀ (y : M) (u v : TangentSpace I y),
      inner ℝ ((leviCivitaConnection I M) X y u) v = inner ℝ ((leviCivitaConnection I M) X y v) u)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x = 2 * ∑ i, ‖(leviCivitaConnection I M) X x (b i)‖ ^ 2 +
      2 * mvfderiv I (divergence I X) x (X x) + 2 * (leviCivitaConnection I M).ricciTensor x
        (X x) (X x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have ht := (isTorsionFree_iff_torsion_eq_zero cov).2 (torsion_leviCivitaConnection_eq_zero I)
  have hcomm (u v w : TangentSpace I x) : inner ℝ (cov.secondCovariantDerivative cov X x u v) w =
      inner ℝ (cov.secondCovariantDerivative cov X x u w) v := by
    obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    rw [inner_secondCovariantDerivative_eq_derivBilinearTensor hX,
      inner_secondCovariantDerivative_eq_derivBilinearTensor hX,
      cov.derivBilinearTensor_apply (fun _ _ hσ hτ ↦ mdifferentiableAt_covBilinForm_apply hX hσ hτ)
        (hV.mdifferentiable (by simp) x) (hW.mdifferentiable (by simp) x) u,
      cov.derivBilinearTensor_apply (fun _ _ hσ hτ ↦ mdifferentiableAt_covBilinForm_apply hX hσ hτ)
        (hW.mdifferentiable (by simp) x) (hV.mdifferentiable (by simp) x) u,
      show (fun y ↦ covBilinForm (I := I) X y (V y) (W y)) =
        fun y ↦ covBilinForm (I := I) X y (W y) (V y) from funext fun y ↦ hsym y _ _]
    simp only [covBilinForm, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
    rw [hsym x (cov V x u) (W x), hsym x (V x) (cov W x u)]; ring
  have hswap (i : ι) : inner ℝ (cov.secondCovariantDerivative cov X x (b i) (b i)) (X x) =
      cov.derivBilinearTensor (covBilinForm (I := I) X) x (b i) (b i) (X x) +
        inner ℝ (b i) (cov.curvatureTensor x (b i) (X x) (X x)) := by
    have hR := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hX x (b i) (X x)
    rw [hcomm, ← inner_secondCovariantDerivative_eq_derivBilinearTensor hX, ← hR, inner_sub_right,
      real_inner_comm (b i), real_inner_comm (b i)]; ring
  have htr := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_bilinFormTrace
    (fun _ _ hσ hτ ↦ mdifferentiableAt_covBilinForm_apply hX hσ hτ) b (X x)
  rw [show (fun y ↦ bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (covBilinForm (I := I) X y)))
    = divergence I X from funext fun y ↦ by
      rw [bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y)),
        divergence_eq_sum_inner I X y (stdOrthonormalBasis ℝ (TangentSpace I y))]
      simp [covBilinForm]] at htr
  rw [laplaceBeltrami_eq_sum_hessian I _ x b]
  simp only [(isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hessian_norm_sq hX x,
    real_inner_self_eq_norm_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_congr rfl fun i _ ↦ hswap i, Finset.sum_add_distrib, ← htr,
    cov.ricciTensor_eq_sum_inner x b]; ring

/-- **Bochner–Weitzenböck identity for harmonic $1$-forms**. -/
theorem IsHarmonicOneForm.laplaceBeltrami_norm_sq [T2Space M] {α : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ ‖rieszVectorField α y‖ ^ 2) x =
      2 * (leviCivitaConnection I M).ricciTensor x (rieszVectorField α x) (rieszVectorField α x) +
        2 * ∑ i, ‖(leviCivitaConnection I M) (rieszVectorField α) x (b i)‖ ^ 2 := by
  have hboch := laplaceBeltrami_norm_sq_of_inner_leviCivita_comm
    (contMDiff_rieszVectorField α) hα.inner_leviCivita_comm x b
  rw [show divergence I (rieszVectorField α) = fun _ ↦ (0 : ℝ) from funext hα.2,
    mvfderiv_const, zero_apply, mul_zero, add_zero] at hboch; linarith

/-- **Weighted Bochner–Weitzenböck identity for harmonic $1$-forms**. -/
theorem IsHarmonicOneForm.weightedLaplacian_norm_sq [T2Space M] (f : M → ℝ)
    {α : SmoothForm I M ℝ 1} (hα : IsHarmonicOneForm I α) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    weightedLaplacian I f (fun y ↦ ‖rieszVectorField α y‖ ^ 2) x =
      2 * (leviCivitaConnection I M).ricciTensor x (rieszVectorField α x) (rieszVectorField α x) +
        2 * ∑ i, ‖(leviCivitaConnection I M) (rieszVectorField α) x (b i)‖ ^ 2 -
        inner ℝ (mgradient I f x) (mgradient I (fun y ↦ ‖rieszVectorField α y‖ ^ 2) x) := by
  rw [weightedLaplacian_def, hα.laplaceBeltrami_norm_sq x b]

omit [FiniteDimensional ℝ E] in
/-- For smooth $X$ and $\varepsilon > 0$, $\sqrt{\|X\|^2 + \varepsilon^2}$ is $C^\infty$. -/
theorem contMDiff_sqrt_norm_sq_add_sq {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (‖X y‖ ^ 2 + ε ^ 2)) := by
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖X y‖ ^ 2) := by
    rw [show (fun y ↦ ‖X y‖ ^ 2) = fun y ↦ inner ℝ (X y) (X y) from
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
    exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hX hX
  exact fun x ↦ (Real.contDiffAt_sqrt (n := ∞) (by positivity : ‖X x‖ ^ 2 + ε ^ 2 ≠ 0))
    |>.comp_contMDiffAt (f := fun y ↦ ‖X y‖ ^ 2 + ε ^ 2) ((hnorm.add contMDiff_const) x)

/-- Gradient chain rule: $\nabla \|X\|^2 = 2\sqrt{\|X\|^2 + \varepsilon^2}\,
\nabla \sqrt{\|X\|^2 + \varepsilon^2}$. -/
theorem mgradient_norm_sq_eq_two_mul_sqrt_smul_mgradient {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) {ε : ℝ} (hε : 0 < ε) (x : M) :
    mgradient I (fun y ↦ ‖X y‖ ^ 2) x = (2 * Real.sqrt (‖X x‖ ^ 2 + ε ^ 2)) •
      mgradient I (fun y ↦ Real.sqrt (‖X y‖ ^ 2 + ε ^ 2)) x := by
  set u : M → ℝ := fun y ↦ Real.sqrt (‖X y‖ ^ 2 + ε ^ 2)
  rw [show (fun y ↦ ‖X y‖ ^ 2) = (fun t : ℝ ↦ t ^ 2 - ε ^ 2) ∘ u from funext fun y ↦ by
    simp only [Function.comp_apply, u]; rw [Real.sq_sqrt (by positivity)]; ring]
  exact mgradient_comp_hasDerivAt
    (by simpa [pow_one] using ((hasDerivAt_pow 2 (u x)).sub_const (ε ^ 2)))
    ((contMDiff_sqrt_norm_sq_add_sq hX hε x).mdifferentiableAt (by simp))

/-- **Smooth regularized Kato inequality**: $\|\nabla \sqrt{\|X\|^2 + \varepsilon^2}\|^2 \le
\sum_i \|\nabla_{b_i} X\|^2$. -/
theorem norm_mgradient_sqrt_norm_sq_add_sq_le {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) {ε : ℝ} (hε : 0 < ε) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ‖mgradient I (fun y ↦ Real.sqrt (‖X y‖ ^ 2 + ε ^ 2)) x‖ ^ 2 ≤
      ∑ i, ‖(leviCivitaConnection I M) X x (b i)‖ ^ 2 := by
  set u : M → ℝ := fun y ↦ Real.sqrt (‖X y‖ ^ 2 + ε ^ 2)
  have hnorm_rel : ‖mgradient I (fun y ↦ ‖X y‖ ^ 2) x‖ ^ 2 =
      4 * (‖X x‖ ^ 2 + ε ^ 2) * ‖mgradient I u x‖ ^ 2 := by
    rw [mgradient_norm_sq_eq_two_mul_sqrt_smul_mgradient hX hε x, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * u x), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcs : ‖mgradient I (fun y ↦ ‖X y‖ ^ 2) x‖ ^ 2 ≤
      4 * ‖X x‖ ^ 2 * ∑ i, ‖(leviCivitaConnection I M) X x (b i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_comm (b i), ← sq, real_inner_comm, inner_mgradient_norm_sq hX x (b i)]
    have h2 : inner ℝ ((leviCivitaConnection I M) X x (b i)) (X x) ^ 2 ≤
        (‖(leviCivitaConnection I M) X x (b i)‖ * ‖X x‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                       exact abs_real_inner_le_norm _ _)
    nlinarith
  nlinarith [sq_nonneg ε, show 0 < 4 * (‖X x‖ ^ 2 + ε ^ 2) by positivity,
    Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖(leviCivitaConnection I M) X x (b i)‖]
end SmoothRiemannian

/-! ### 4. Yau's Weighted $L^2$-Subharmonic Liouville Theorems -/
section WeightedLiouville
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Yau's weighted $L^2$-subharmonic Liouville theorem (gradient vanishing)**: on a complete
boundaryless Riemannian manifold, any nonnegative $C^2$ function $u \in L^2(e^{-f} dV_g)$ with
$\Delta_f u \ge 0$ satisfies $\nabla u = 0$ everywhere. -/
theorem mgradient_eq_zero_of_weightedLaplacian_nonneg_of_integrable
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hu0 : ∀ x, 0 ≤ u x) (hΔ : ∀ x, 0 ≤ weightedLaplacian I f u x)
    (hint : Integrable (fun x ↦ u x ^ 2 * Real.exp (-f x)) (riemannianVolume I M))
    (z : M) : mgradient I u z = 0 := by
  have : ProperSpace M := properSpace_of_completeSpace I
  set μ := riemannianVolume I M; set g : M → ℝ := fun x ↦ ‖mgradient I u x‖ ^ 2 * Real.exp (-f x)
  have hg_cont : Continuous g := (continuous_norm_sq_mgradient (hu.of_le one_le_two)).mul
    (Real.continuous_exp.comp hf.continuous.neg)
  have hg_nn (x : M) : 0 ≤ g x := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hbound (r : ℝ) (hr : 1 ≤ r) :
      ∫ x in Metric.ball z 1, g x ∂μ ≤ (100 / r ^ 2) * ∫ x, u x ^ 2 * Real.exp (-f x) ∂μ := by
    obtain ⟨η, hη, hηc, -, hη_bd, hη_one, hη_grad⟩ :=
      exists_smooth_cutoff_ball (I := I) z (show r < 2 * r by linarith)
    set v : M → ℝ := fun x ↦ η x ^ 2 * u x
    have hη1 : ContMDiff I 𝓘(ℝ) 1 η := hη.of_le (by simp)
    have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le one_le_two
    have hη2c : HasCompactSupport (fun x ↦ η x ^ 2) := by
      rw [show (fun x ↦ η x ^ 2) = η * η from funext fun _ ↦ sq _]; exact hηc.mul_right
    have hv : ContMDiff I 𝓘(ℝ) 1 v := (hη1.pow 2).mul hu1
    have hcross_le : ∫ x, inner ℝ (mgradient I u x) (mgradient I v x) * Real.exp (-f x) ∂μ ≤ 0 := by
      have := integral_mul_weightedLaplacian hf hu hv hη2c.mul_right
      linarith [integral_nonneg (μ := μ) fun x ↦ mul_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg (η x)) (hu0 x)) (hΔ x)) (Real.exp_pos (-f x)).le]
    have hpt (x : M) : η x ^ 2 * g x ≤ 2 * (inner ℝ (mgradient I u x) (mgradient I v x) *
        Real.exp (-f x)) + (100 / r ^ 2) * (u x ^ 2 * Real.exp (-f x)) := by
      have hinner_v : inner ℝ (mgradient I u x) (mgradient I v x) = η x ^ 2 * ‖mgradient I u x‖ ^ 2
          + 2 * η x * u x * inner ℝ (mgradient I u x) (mgradient I η x) := by
        have hηd := hη1.mdifferentiable one_ne_zero
        rw [show mgradient I v x = (η x ^ 2) • mgradient I u x + (2 * η x * u x) • mgradient I η x
            by rw [show v = (η * η) * u from funext fun _ ↦ by simp [v, sq],
              mgradient_mul (hηd.mul hηd) (hu1.mdifferentiable one_ne_zero), mgradient_mul hηd hηd]
               simp only [Pi.mul_apply, sq, smul_add, smul_smul]; module,
          inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hgrad_sq : ‖mgradient I η x‖ ^ 2 ≤ 25 / r ^ 2 := by
        have hle : ‖mgradient I η x‖ ≤ 5 / r := by
          simpa only [show 2 * r - r = r by ring] using hη_grad x
        nlinarith [norm_nonneg (mgradient I η x), show (5 / r) ^ 2 = 25 / r ^ 2 by ring]
      have h1 : -inner ℝ (mgradient I u x) (mgradient I η x) ≤
          ‖mgradient I u x‖ * ‖mgradient I η x‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hyoung : η x ^ 2 * ‖mgradient I u x‖ ^ 2 ≤
          2 * inner ℝ (mgradient I u x) (mgradient I v x) + 4 * (25 / r ^ 2) * u x ^ 2 := by
        nlinarith [hinner_v, mul_nonneg (hη_bd x).1 (hu0 x),
          sq_nonneg (η x * ‖mgradient I u x‖ - 2 * u x * ‖mgradient I η x‖),
          show 4 * u x ^ 2 * ‖mgradient I η x‖ ^ 2 ≤ 4 * (25 / r ^ 2) * u x ^ 2 by
            nlinarith [sq_nonneg (u x)]]
      calc η x ^ 2 * g x = η x ^ 2 * ‖mgradient I u x‖ ^ 2 * Real.exp (-f x) := by
            dsimp only [g]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hyoung (Real.exp_pos _).le
        _ = _ := by ring
    have hint_ηg : Integrable (fun x ↦ η x ^ 2 * g x) μ :=
      ((hη.continuous.pow 2).mul hg_cont).integrable_of_hasCompactSupport hη2c.mul_right
    have hint_cross : Integrable (fun x ↦ inner ℝ (mgradient I u x) (mgradient I v x) *
        Real.exp (-f x)) μ :=
      ((continuous_inner_mgradient hu1 hv).mul (Real.continuous_exp.comp hf.continuous.neg))
        |>.integrable_of_hasCompactSupport ((show HasCompactSupport (fun x ↦
          inner ℝ (mgradient I u x) (mgradient I v x)) by
            rw [show (fun x ↦ inner ℝ (mgradient I u x) (mgradient I v x)) = fun x ↦
              inner ℝ (mgradient I v x) (mgradient I u x) from funext fun _ ↦ real_inner_comm _ _]
            exact hη2c.mul_right.inner_mgradient (mgradient I u)).mul_right)
    have hball_le : ∫ x in Metric.ball z 1, g x ∂μ ≤ ∫ x, η x ^ 2 * g x ∂μ := by
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (g := fun x ↦ η x ^ 2 * g x)
        fun x hx ↦ by dsimp only; rw [hη_one x (Metric.ball_subset_ball hr hx), one_pow, one_mul]]
      exact setIntegral_le_integral hint_ηg
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hg_nn x))
    have hmono := integral_mono hint_ηg
      ((hint_cross.const_mul 2).add (hint.const_mul (100 / r ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hint_cross.const_mul 2) (hint.const_mul (100 / r ^ 2)),
      integral_const_mul, integral_const_mul] at hmono; linarith
  have hI0_eq : ∫ x in Metric.ball z 1, g x ∂μ = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x in Metric.ball z 1, g x ∂μ := lt_of_le_of_ne
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦ hg_nn x) (Ne.symm hne)
    set C := ∫ x, u x ^ 2 * Real.exp (-f x) ∂μ
    set r : ℝ := max 1 (100 * C / (∫ x in Metric.ball z 1, g x ∂μ) + 1)
    have hlt : (100 / r ^ 2) * C < ∫ x in Metric.ball z 1, g x ∂μ := by
      have hr1 : 1 ≤ r := le_max_left _ _
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < r ^ 2)]
      nlinarith [(div_lt_iff₀ hpos).mp (show 100 * C / (∫ x in Metric.ball z 1, g x ∂μ) < r by
        linarith [le_max_right (1 : ℝ) (100 * C / (∫ x in Metric.ball z 1, g x ∂μ) + 1)]),
        show r ≤ r ^ 2 by nlinarith]
    linarith [hbound r (le_max_left _ _)]
  have hae : μ.restrict (Metric.ball z 1) {x | g x ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using (integral_eq_zero_iff_of_nonneg hg_nn
      ((hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set
        Metric.ball_subset_closedBall)).mp hI0_eq
  have hgz : g z = 0 := by
    by_contra hne
    have hU : IsOpen (Metric.ball z 1 ∩ {x | 0 < g x}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const hg_cont)
    have hle : μ (Metric.ball z 1 ∩ {x | 0 < g x}) ≤
        μ.restrict (Metric.ball z 1) {x | g x ≠ 0} := by
      rw [← show μ.restrict (Metric.ball z 1) (Metric.ball z 1 ∩ {x | 0 < g x}) =
        μ (Metric.ball z 1 ∩ {x | 0 < g x}) by
          rw [Measure.restrict_apply hU.measurableSet, Set.inter_eq_left.mpr Set.inter_subset_left]]
      exact measure_mono fun _ hx ↦ hx.2.ne'
    exact (hU.measure_pos μ ⟨z, Metric.mem_ball_self one_pos, lt_of_le_of_ne (hg_nn z)
      (Ne.symm hne)⟩).ne' (nonpos_iff_eq_zero.mp (hae ▸ hle))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hgz).resolve_right (Real.exp_pos _).ne'))

/-- **Yau's weighted $L^2$-subharmonic Liouville theorem (constancy)**: on a connected complete
boundaryless Riemannian manifold, any nonnegative $C^2$ function $u \in L^2(e^{-f} dV_g)$ with
$\Delta_f u \ge 0$ is constant. -/
theorem apply_eq_of_weightedLaplacian_nonneg_of_integrable [PreconnectedSpace M]
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hu0 : ∀ x, 0 ≤ u x) (hΔ : ∀ x, 0 ≤ weightedLaplacian I f u x)
    (hint : Integrable (fun x ↦ u x ^ 2 * Real.exp (-f x)) (riemannianVolume I M))
    (x y : M) : u x = u y :=
  (hu.mdifferentiable (by norm_num)).apply_eq_of_mfderiv_eq_zero (fun z ↦
    mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp
      (mgradient_eq_zero_of_weightedLaplacian_nonneg_of_integrable hf hu hu0 hΔ hint z))) x y

/-- **Weighted $L^2$ Bochner vanishing theorem**: if $X \in L^2(e^{-f} dV_g)$ is smooth and
$c\|X\|^2 + 2\sum_i \|\nabla_{b_i} X\|^2 \le \Delta_f \|X\|^2$ everywhere for some $c > 0$, then
$X = 0$ identically. -/
theorem eq_zero_of_weightedLaplacian_norm_sq_ge_of_integrable
    {f : M → ℝ} {X : Π x : M, TangentSpace I x} {c : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hX : ContMDiff I I.tangent ∞ (T% X)) (hc : 0 < c)
    (hint : Integrable (fun x ↦ ‖X x‖ ^ 2 * Real.exp (-f x)) (riemannianVolume I M))
    (hboch : ∀ x : M, c * ‖X x‖ ^ 2 + 2 * ∑ i, ‖(leviCivitaConnection I M) X x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 ≤
      weightedLaplacian I f (fun y ↦ ‖X y‖ ^ 2) x) (x : M) : X x = 0 := by
  set u₁ : M → ℝ := fun y ↦ Real.sqrt (‖X y‖ ^ 2 + (1 : ℝ) ^ 2); set v₁ : M → ℝ := fun y ↦ u₁ y - 1
  have hu₁ : ContMDiff I 𝓘(ℝ) ∞ u₁ := contMDiff_sqrt_norm_sq_add_sq hX one_pos
  have hv₁ : ContMDiff I 𝓘(ℝ) 2 v₁ := (hu₁.sub contMDiff_const).of_le (by simp)
  have hu₁_ge (y : M) : 1 ≤ u₁ y := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖X y‖])
  have hv₁_int : Integrable (fun y ↦ v₁ y ^ 2 * Real.exp (-f y)) (riemannianVolume I M) :=
    hint.mono' (((hv₁.continuous.pow 2).mul (Real.continuous_exp.comp hf.continuous.neg))
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ by
        have hsq : u₁ y ^ 2 = ‖X y‖ ^ 2 + 1 := by
          simpa [u₁] using Real.sq_sqrt (by positivity : 0 ≤ ‖X y‖ ^ 2 + (1 : ℝ) ^ 2)
        have hvle : v₁ y ^ 2 ≤ ‖X y‖ ^ 2 := by have := hu₁_ge y; dsimp only [v₁]; nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right hvle (Real.exp_pos _).le)
  have hdφ (t : ℝ) : deriv (fun s : ℝ ↦ (s + 1) ^ 2 - 1) t = 2 * (t + 1) :=
    (show HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2 - 1) (2 * (t + 1)) t by
      simpa [mul_comm, mul_assoc] using (((hasDerivAt_id t).add_const 1).pow 2).sub_const 1).deriv
  have hddφ (t : ℝ) : deriv (deriv (fun s : ℝ ↦ (s + 1) ^ 2 - 1)) t = 2 := by
    rw [show deriv (fun s : ℝ ↦ (s + 1) ^ 2 - 1) = fun s ↦ 2 * (s + 1) from funext hdφ]
    exact (show HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)) 2 t by
      simpa using ((hasDerivAt_id t).add_const 1).const_mul 2).deriv
  have hkey (y : M) : c * ‖X y‖ ^ 2 ≤ 2 * u₁ y * weightedLaplacian I f v₁ y := by
    have hchain := weightedLaplacian_comp f
      (by fun_prop : ContDiff ℝ 2 (fun t : ℝ ↦ (t + 1) ^ 2 - 1)) hv₁ y
    have hgv : mgradient I v₁ y = mgradient I u₁ y := by
      rw [show v₁ = u₁ + fun _ ↦ (-1 : ℝ) from funext fun _ ↦ sub_eq_add_neg _ _,
        mgradient_add (hu₁.mdifferentiable (by simp)) (mdifferentiable_const (c := (-1 : ℝ))),
        Pi.add_apply, mgradient_const, Pi.zero_apply, add_zero]
    rw [← show (fun z ↦ ‖X z‖ ^ 2) = (fun t : ℝ ↦ (t + 1) ^ 2 - 1) ∘ v₁ from funext fun z ↦ by
      simp only [Function.comp_apply, v₁, u₁, sub_add_cancel]; rw [Real.sq_sqrt (by positivity)]
      ring, hdφ, hddφ, hgv, sub_add_cancel] at hchain
    linarith [hboch y, norm_mgradient_sqrt_norm_sq_add_sq_le hX one_pos y
      (stdOrthonormalBasis ℝ (TangentSpace I y))]
  have hgrad0 : mgradient I v₁ = 0 := funext fun y ↦
    mgradient_eq_zero_of_weightedLaplacian_nonneg_of_integrable hf hv₁
      (fun w ↦ sub_nonneg.mpr (hu₁_ge w))
      (fun w ↦ by nlinarith [hkey w, hu₁_ge w, mul_nonneg hc.le (sq_nonneg ‖X w‖)]) hv₁_int y
  have hΔ0 : weightedLaplacian I f v₁ x = 0 := by
    rw [weightedLaplacian_def, laplaceBeltrami_def, hgrad0, divergence_zero, Pi.zero_apply,
      inner_zero_right, sub_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by simpa [hΔ0] using hkey x) hc) (sq_nonneg _)))
end WeightedLiouville

/-! ### 5. Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section RealWitness
/-- The canonical coordinate $1$-form $dx$ on the real line $\mathbb{R}$. -/
def realCoordOneForm : SmoothForm 𝓘(ℝ) ℝ ℝ 1 := SmoothForm.degreeOneEquiv.symm
  ⟨fun x ↦ mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x, contMDiff_id.contMDiff_totalSpaceMk_mvfderiv⟩

/-- The metric-dual vector field of $dx$ on $\mathbb{R}$ is $\nabla(\mathrm{id})$. -/
theorem rieszVectorField_realCoordOneForm (x : ℝ) :
    rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x = mgradient 𝓘(ℝ) (id : ℝ → ℝ) x :=
  ext_inner_right ℝ fun _ ↦ by rw [inner_rieszVectorField_left, inner_mgradient, realCoordOneForm,
    SmoothForm.degreeOneEquiv_symm_apply_apply]; rfl

/-- The pointwise norm of $(dx)^\#$ on $\mathbb{R}$ is identically $1$. -/
theorem norm_rieszVectorField_realCoordOneForm (x : ℝ) :
    ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x‖ = 1 := by
  have hgrad1 : gradient (id : ℝ → ℝ) x = (1 : ℝ) := ext_inner_right ℝ fun _ ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_id]; simp
  have hsq : ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, rieszVectorField_realCoordOneForm, inner_mgradient,
      mgradient_eq_gradient, hgrad1, mvfderiv_eq_fderiv, fderiv_id]; rfl
  nlinarith [norm_nonneg (rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x)]

/-- The coordinate $1$-form $dx$ on $\mathbb{R}$ is nonzero. -/
theorem realCoordOneForm_ne_zero : realCoordOneForm ≠ 0 := fun h ↦ by
  have h1 := norm_rieszVectorField_realCoordOneForm 0
  rw [h, rieszVectorField_zero, norm_zero] at h1; exact zero_ne_one h1

/-- The coordinate $1$-form $dx$ on $\mathbb{R}$ is harmonic. -/
theorem isHarmonicOneForm_realCoordOneForm : IsHarmonicOneForm 𝓘(ℝ) realCoordOneForm := by
  let f₀ : SmoothForm 𝓘(ℝ) ℝ ℝ 0 := ⟨RoughForm.ofFunction 𝓘(ℝ) (id : ℝ → ℝ),
    (isSmoothForm_ofFunction_iff.mpr contMDiff_id).mem_smoothBundleForms⟩
  have hreal_eq : realCoordOneForm = mextDerivₗ 𝓘(ℝ) 0 f₀ :=
    Subtype.ext (funext fun _ ↦ ContinuousAlternatingMap.ext fun _ ↦ by
      rw [mextDerivₗ_apply, mextDeriv_ofFunction,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, realCoordOneForm,
        SmoothForm.degreeOneEquiv_symm_apply_apply]; rfl)
  refine ⟨by rw [hreal_eq]; simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := 𝓘(ℝ)) (M := ℝ) (k := 0)) f₀, fun x ↦ ?_⟩
  rw [show rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm = mgradient 𝓘(ℝ) (id : ℝ → ℝ) from
      funext rieszVectorField_realCoordOneForm, ← laplaceBeltrami_def,
    laplaceBeltrami_eq_laplacian (by fun_prop : ContDiff ℝ 2 (id : ℝ → ℝ)) x,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext fun _ ↦ deriv_id _, deriv_const]

private theorem exists_riemannianVolume_real_eq_smul_volume :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ riemannianVolume 𝓘(ℝ) ℝ = c • volume := by
  dsimp only; let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  have hdens (y : ℝ) : chartVolumeDensity (I := 𝓘(ℝ)) (0 : ℝ) y =
      chartVolumeDensity (I := 𝓘(ℝ)) (0 : ℝ) 0 := by
    rw [chartVolumeDensity_def, chartVolumeDensity_def]; congr 2; ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      TangentBundle.symmL_model_space]; rfl
  have h1 : riemannianVolume 𝓘(ℝ) ℝ = ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ)) (0 : ℝ) 0) •
      (Module.finBasis ℝ ℝ).addHaar := by
    ext s hs
    have hl := setLIntegral_riemannianVolume_of_subset (I := 𝓘(ℝ)) (α := (0 : ℝ))
      (Set.subset_univ s) hs (fun _ ↦ 1)
    simp only [lintegral_one, Measure.restrict_apply_univ, mul_one, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, Set.image_id, hdens] at hl
    rw [hl, lintegral_const, Measure.restrict_apply_univ, smul_apply, smul_eq_mul]
  set c₁ := ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ)) (0 : ℝ) 0)
  set c₂ := Measure.addHaarScalarFactor ((Module.finBasis ℝ ℝ).addHaar) (volume : Measure ℝ)
  have h2 : (Module.finBasis ℝ ℝ).addHaar = c₂ • (volume : Measure ℝ) :=
    Measure.isAddLeftInvariant_eq_smul (Module.finBasis ℝ ℝ).addHaar volume
  have hc₂0 : (c₂ : ENNReal) ≠ 0 := fun h ↦
    (isOpen_univ.measure_pos (Module.finBasis ℝ ℝ).addHaar Set.univ_nonempty).ne'
      (by simp [show (Module.finBasis ℝ ℝ).addHaar = 0 by
        rw [h2, ENNReal.coe_eq_zero.mp h, zero_smul]])
  exact ⟨c₁ * c₂, mul_ne_zero (ENNReal.ofReal_pos.mpr
    (chartVolumeDensity_pos (I := 𝓘(ℝ)) (0 : ℝ) (by simp))).ne' hc₂0,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top, by
      ext s hs; simp [h1, h2, mul_assoc]⟩

/-- The harmonic $1$-form $dx$ on $\mathbb{R}$ is not in unweighted $L^2(\mathbb{R})$. -/
theorem not_integrable_norm_sq_realCoordOneForm :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
    ¬ Integrable (fun x : ℝ ↦ ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x‖ ^ 2)
      (riemannianVolume 𝓘(ℝ) ℝ) := by
  dsimp only; let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  obtain ⟨c, hc0, hctop, hvol⟩ := exists_riemannianVolume_real_eq_smul_volume
  rw [show (fun x : ℝ ↦ ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x‖ ^ 2) = fun _ ↦ (1 : ℝ)
    from funext fun x ↦ by rw [norm_rieszVectorField_realCoordOneForm, one_pow], hvol,
    integrable_smul_measure hc0 hctop]
  intro hint; rcases integrable_const_iff.mp hint with h0 | hfin
  · exact one_ne_zero h0
  · exact (not_lt_of_ge (by simp : (⊤ : ENNReal) ≤ volume (Set.univ : Set ℝ)))
      hfin.measure_univ_lt_top

/-- The harmonic $1$-form $dx$ on $\mathbb{R}$ lies in $L^2(\mathbb{R}, e^{-x^2/2}\,dx)$. -/
theorem integrable_norm_sq_realCoordOneForm_gaussian :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
    Integrable (fun x : ℝ ↦ ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x‖ ^ 2 *
      Real.exp (-(x ^ 2 / 2))) (riemannianVolume 𝓘(ℝ) ℝ) := by
  dsimp only; let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  obtain ⟨c, hc0, hctop, hvol⟩ := exists_riemannianVolume_real_eq_smul_volume
  rw [show (fun x : ℝ ↦ ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm x‖ ^ 2 *
        Real.exp (-(x ^ 2 / 2))) = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) from
      funext fun x ↦ by rw [norm_rieszVectorField_realCoordOneForm, one_pow, one_mul]; ring_nf,
    hvol, integrable_smul_measure hc0 hctop]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

/-- For $f(x) = x^2 / 2$ on $\mathbb{R}$, $\Delta_f \|(dx)^\#\|^2 = 0$, showing sharpness of
$c > 0$ in `Manifold.eq_zero_of_weightedLaplacian_norm_sq_ge_of_integrable`. -/
theorem weightedLaplacian_norm_sq_realCoordOneForm (x : ℝ) :
    weightedLaplacian 𝓘(ℝ) (fun y : ℝ ↦ y ^ 2 / 2)
      (fun y : ℝ ↦ ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm y‖ ^ 2) x = 0 := by
  rw [show (fun y : ℝ ↦ ‖rieszVectorField (I := 𝓘(ℝ)) realCoordOneForm y‖ ^ 2) = fun _ ↦ (1 : ℝ)
    from funext fun y ↦ by rw [norm_rieszVectorField_realCoordOneForm, one_pow],
    weightedLaplacian_const_right]
end RealWitness
end Manifold
