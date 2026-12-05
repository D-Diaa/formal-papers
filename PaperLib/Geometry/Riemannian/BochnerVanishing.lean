/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.YanoIntegral
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Sphere.Connected

/-!
# Bochner's Vanishing and Parallelism Theorems on Compact Riemannian Manifolds

For compact boundaryless Riemannian manifolds $(M, g)$, this module formalizes the integrated
Bochner–Weitzenböck identity for closed divergence-free $1$-forms (expressed via the fibrewise
metric dual `Riemannian.Tensor.rieszDual` and the squared covariant derivative norm
`TauCeti.Manifold.covDerivSqNorm` from `PaperLib.Geometry.Riemannian.YanoIntegral`), Bochner's
parallelism theorem, the first harmonic bound ($\dim \mathcal{H}^1(M) \le \dim M$ under
$\mathrm{Ric} \ge 0$), and Bochner's vanishing theorems ($\mathcal{H}^1(M) =
\mathcal{H}^{m-1}(M) = \bot$ and $H^1_{\mathrm{dR}}(M) = 0$ under quasi-positive Ricci curvature
and Hodge splitting), along with positive round-sphere ($S^n$, $n \ge 2$) and flat-circle ($S^1$)
sharpness witnesses, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
- S. Bochner, *Vector fields and Ricci curvature*, Bull. Amer. Math. Soc. 52 (1946), 776–797.
- P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171 (2016), Chapter 9.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

/-! ### 1. Internal Metric-Dual Calculus, Hodge Bridge, and Pointwise Helpers -/

section MusicalIsoBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def sharpVectorField (α : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)

private theorem inner_sharpVectorField_left (α : SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) : inner ℝ (sharpVectorField α x) v = α.1 x ![v] := by
  rw [sharpVectorField, Riemannian.Tensor.inner_rieszDual,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

private theorem sharpVectorField_zero (x : M) :
    sharpVectorField (I := I) (0 : SmoothForm I M ℝ 1) x = 0 :=
  ext_inner_right ℝ fun _ ↦ by simp [inner_sharpVectorField_left]

private theorem sharpVectorField_eq_zero_iff (α : SmoothForm I M ℝ 1) :
    (∀ x, sharpVectorField α x = 0) ↔ α = 0 :=
  ⟨fun h ↦ Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl,
      ← inner_sharpVectorField_left, h x, inner_zero_left]; simp),
   fun h x ↦ by rw [h, sharpVectorField_zero]⟩

private theorem smoothForm_one_eq_alternatingFormEquiv (α : SmoothForm I M ℝ 1) (x : M) :
    α.1 x = alternatingFormEquiv (TangentSpace I x) 1
      (exteriorPower.ιMulti ℝ 1 ![sharpVectorField α x]) := by
  ext v; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl,
    alternatingFormEquiv_ιMulti_apply, Matrix.det_unique, Matrix.of_apply,
    Fin.default_eq_zero, Matrix.cons_val_zero, Matrix.cons_val_zero, inner_sharpVectorField_left]

private theorem hodgeStar_one_eq_interior_sharpVectorField {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hl : 1 + l = l + 1)
    (α : SmoothForm I M ℝ 1) :
    RoughForm.hodgeStar o hl α.1 = (riemannianVolumeForm o).interior (sharpVectorField α) := by
  funext x; let _ := o.fact_finrank_tangentSpace x; ext w
  rw [RoughForm.hodgeStar_apply, smoothForm_one_eq_alternatingFormEquiv α x,
    _root_.Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, RoughForm.interior_apply,
    riemannianVolumeForm_apply, Fin.append_left_eq_cons]
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self, Matrix.cons_val_zero]; rfl
end MusicalIsoBase

section SmoothBochnerTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_sharpVectorField (α : SmoothForm I M ℝ 1) :
    ContMDiff I I.tangent ∞ (T% (sharpVectorField α)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact fun x ↦ Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x)
    fun j ↦ (contMDiffAt_totalSpace_iff.1
      (((SmoothForm.degreeOneEquiv α).contMDiff x).clm_bundle_apply
        ((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
          ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt' x))))).2

private theorem contMDiff_norm_sq_sharpVectorField (α : SmoothForm I M ℝ 1) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖sharpVectorField α x‖ ^ 2) := by
  rw [show (fun x ↦ ‖sharpVectorField α x‖ ^ 2) = fun x ↦
    inner ℝ (sharpVectorField α x) (sharpVectorField α x) from
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
    (contMDiff_sharpVectorField α) (contMDiff_sharpVectorField α)

private theorem mextDeriv_one_apply_eq_sub_inner_leviCivita (α : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x) : (mextDerivₗ I 1 α).1 x ![u, v] =
      inner ℝ ((leviCivitaConnection I M) (sharpVectorField α) x u) v -
        inner ℝ ((leviCivitaConnection I M) (sharpVectorField α) x v) u := by
  set cov := leviCivitaConnection I M
  set φ : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ SmoothForm.degreeOneEquiv α y
  have hφ := ((SmoothForm.degreeOneEquiv α).contMDiff x).mdifferentiableAt (by simp)
  have hφ_eq (y : M) (w : TangentSpace I y) : φ y w = inner ℝ (sharpVectorField α y) w := by
    rw [inner_sharpVectorField_left, ← SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hhom (a b : TangentSpace I x) : cov.hom (CovariantDerivative.trivial ℝ) φ x a b =
      inner ℝ (cov (sharpVectorField α) x a) b := by
    have hd := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend E a) ((contMDiff_sharpVectorField α x).mdifferentiableAt (by simp))
      (FiberBundle.mdifferentiableAt_extend I E b)
    simp only [FiberBundle.extend_apply_self] at hd
    rw [cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hφ a b,
      CovariantDerivative.trivial_apply,
      show (fun y ↦ φ y (FiberBundle.extend E b y)) =
        fun y ↦ inner ℝ (sharpVectorField α y) (FiberBundle.extend E b y) from
          funext fun y ↦ hφ_eq y _, hd]
    change inner ℝ (cov (sharpVectorField α) x a) b + inner ℝ (sharpVectorField α x)
      (cov (FiberBundle.extend E b) x a) - φ x (cov (FiberBundle.extend E b) x a) = _
    rw [hφ_eq x]; ring
  rw [mextDerivₗ_apply, show α.1 = fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
    (TangentSpace I y) ℝ (0 : Fin 1) (φ y) from funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦
      by rw [show w = ![w 0] from funext fun i ↦ by fin_cases i; rfl,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
        SmoothForm.degreeOneEquiv_apply_apply_vec],
    cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero
      (congrFun (torsion_leviCivitaConnection_eq_zero I) x) hφ u v, hhom u v, hhom v u]

private theorem mextDerivₗ_one_eq_zero_iff_leviCivita_symm (α : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 α = 0 ↔ ∀ (x : M) (u v : TangentSpace I x),
      inner ℝ ((leviCivitaConnection I M) (sharpVectorField α) x u) v =
        inner ℝ ((leviCivitaConnection I M) (sharpVectorField α) x v) u :=
  ⟨fun h x u v ↦ by
    have hpt : (mextDerivₗ I 1 α).1 x ![u, v] = 0 := by simp [h]
    rwa [mextDeriv_one_apply_eq_sub_inner_leviCivita, sub_eq_zero] at hpt,
   fun hsym ↦ Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ by
    rw [show w = ![w 0, w 1] from funext fun i ↦ by fin_cases i <;> rfl]
    change (mextDerivₗ I 1 α).1 x ![w 0, w 1] = 0
    rw [mextDeriv_one_apply_eq_sub_inner_leviCivita, hsym x (w 0) (w 1), sub_self])⟩

variable (I) in
private def IsHarmonicOneForm (α : SmoothForm I M ℝ 1) : Prop :=
  mextDerivₗ I 1 α = 0 ∧ ∀ x : M, divergence I (sharpVectorField α) x = 0

private theorem IsHarmonicOneForm.inner_leviCivita_comm {α : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) (sharpVectorField α) x u) v =
      inner ℝ ((leviCivitaConnection I M) (sharpVectorField α) x v) u :=
  (mextDerivₗ_one_eq_zero_iff_leviCivita_symm α).mp hα.1 x u v

private theorem codifferential_one_eq_neg_divergence {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hkl : 0 + 1 + l = l + 1)
    (α : SmoothForm I M ℝ 1) (x : M) :
    (SmoothForm.codifferential o hkl α).1 x 0 = -divergence I (sharpVectorField α) x := by
  rw [SmoothForm.codifferential_apply o hkl (by omega : l + 1 + 0 = l + 1),
    Odd.neg_one_pow ⟨l + 1, by ring⟩]
  simp only [SetLike.val_smul, SmoothForm.coe_hodgeStar, mextDerivₗ_apply]
  rw [hodgeStar_one_eq_interior_sharpVectorField o hkl α,
    mextDeriv_interior_riemannianVolumeForm o
      ((contMDiff_sharpVectorField α).mdifferentiable (by simp)),
    RoughForm.hodgeStar_smul_riemannianVolumeForm]; simp [RoughForm.ofFunction_apply]

private theorem codifferential_one_eq_zero_iff_divergence_eq_zero {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hkl : 0 + 1 + l = l + 1)
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.codifferential o hkl α = 0 ↔ ∀ x : M, divergence I (sharpVectorField α) x = 0 :=
  ⟨fun h x ↦ by
    have hx := codifferential_one_eq_neg_divergence o hkl α x; rw [h] at hx
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at hx
    linarith,
   fun h ↦ Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [Subsingleton.elim v 0, codifferential_one_eq_neg_divergence o hkl α x, h x, neg_zero]; rfl)⟩

private theorem mem_harmonicForms_one_iff_isHarmonicOneForm [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (α : SmoothForm I M ℝ 1) :
    α ∈ harmonicForms o h1l ↔ IsHarmonicOneForm I α := by
  revert o h1l; rcases m with _ | m'
  · intro o h1l; exact absurd h1l (by omega)
  · intro o h1l; obtain rfl : m' = l := by omega
    rw [mem_harmonicForms_add_one_iff o h1l, IsHarmonicOneForm,
      codifferential_one_eq_zero_iff_divergence_eq_zero o h1l]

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

private theorem inner_mgradient_norm_sq {X : Π y : M, TangentSpace I y}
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

private theorem laplaceBeltrami_norm_sq_of_inner_leviCivita_comm [T2Space M]
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hsym : ∀ (y : M) (u v : TangentSpace I y),
      inner ℝ ((leviCivitaConnection I M) X y u) v = inner ℝ ((leviCivitaConnection I M) X y v) u)
    (x : M) :
    laplaceBeltrami I (fun y ↦ ‖X y‖ ^ 2) x = 2 * covDerivSqNorm I X x +
      2 * mvfderiv I (divergence I X) x (X x) +
      2 * (leviCivitaConnection I M).ricciTensor x (X x) (X x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have ht := (isTorsionFree_iff_torsion_eq_zero cov).2 (torsion_leviCivitaConnection_eq_zero I)
  have hcomm (u v w : TangentSpace I x) :
      inner ℝ (cov.secondCovariantDerivative cov X x u v) w =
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
  have hswap (i) : inner ℝ (cov.secondCovariantDerivative cov X x (b i) (b i)) (X x) =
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
  simp only [(isMetricCompatible_leviCivitaConnection I).hessian_norm_sq hX x,
    real_inner_self_eq_norm_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_congr rfl fun i _ ↦ hswap i, Finset.sum_add_distrib, ← htr,
    cov.ricciTensor_eq_sum_inner x b, ← covDerivSqNorm_eq_sum X x b]; ring

private theorem laplaceBeltrami_norm_sq_sharpVectorField_of_isHarmonicOneForm [T2Space M]
    {α : SmoothForm I M ℝ 1} (hα : IsHarmonicOneForm I α) (x : M) :
    laplaceBeltrami I (fun y ↦ ‖sharpVectorField α y‖ ^ 2) x =
      2 * (leviCivitaConnection I M).ricciTensor x (sharpVectorField α x) (sharpVectorField α x) +
        2 * covDerivSqNorm I (sharpVectorField α) x := by
  have hboch := laplaceBeltrami_norm_sq_of_inner_leviCivita_comm
    (contMDiff_sharpVectorField α) hα.inner_leviCivita_comm x
  rw [show divergence I (sharpVectorField α) = fun _ ↦ (0 : ℝ) from funext hα.2,
    mvfderiv_const, zero_apply, mul_zero, add_zero] at hboch; linarith

private lemma continuous_laplaceBeltrami_norm_sq_sharpVectorField (α : SmoothForm I M ℝ 1) :
    Continuous (laplaceBeltrami I (fun y ↦ ‖sharpVectorField α y‖ ^ 2)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : ContMDiff I I.tangent 1 (T% (mgradient I (fun y ↦ ‖sharpVectorField α y‖ ^ 2))) :=
    (contMDiff_mgradient (n := ∞) (contMDiff_norm_sq_sharpVectorField α)).of_le (by simp)
  rw [show laplaceBeltrami I (fun y ↦ ‖sharpVectorField α y‖ ^ 2) =
    divergence I (mgradient I (fun y ↦ ‖sharpVectorField α y‖ ^ 2)) from
      funext (laplaceBeltrami_def I _)]
  exact (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) hgrad).continuous

private lemma half_laplaceBeltrami_norm_sq_eq [T2Space M] {α : SmoothForm I M ℝ 1}
    (hα : IsHarmonicOneForm I α) (y : M) :
    (1 / 2 : ℝ) * laplaceBeltrami I (fun z ↦ ‖sharpVectorField α z‖ ^ 2) y =
      (leviCivitaConnection I M).ricciTensor y (sharpVectorField α y) (sharpVectorField α y) +
        covDerivSqNorm I (sharpVectorField α) y := by
  rw [laplaceBeltrami_norm_sq_sharpVectorField_of_isHarmonicOneForm hα y]; ring

/-! ### 2. Integrated Bochner–Weitzenböck Identities -/

/-- **Integrated Bochner–Weitzenböck identity for closed divergence-free $1$-forms**:
$\int_M \bigl(\mathrm{Ric}(\alpha^\#, \alpha^\#) + |\nabla \alpha^\#|^2\bigr)\,dV_g = 0$. -/
theorem integral_ricci_add_covDerivSqNorm_eq_zero [I.Boundaryless] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0) :
    ∫ x, ((leviCivitaConnection I M).ricciTensor x
        (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x))
        (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)) +
      covDerivSqNorm I
        (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x)
        ∂riemannianVolume I M = 0 := by
  have hα : IsHarmonicOneForm I α := ⟨hdα, hdiv⟩
  have hΔ : ∫ x, laplaceBeltrami I (fun y ↦ ‖sharpVectorField α y‖ ^ 2) x ∂riemannianVolume I M =
      0 := integral_laplaceBeltrami_eq_zero ((contMDiff_norm_sq_sharpVectorField α).of_le (by simp))
        (HasCompactSupport.of_compactSpace _)
  change ∫ x, ((leviCivitaConnection I M).ricciTensor x
      (sharpVectorField α x) (sharpVectorField α x) +
    covDerivSqNorm I (sharpVectorField α) x) ∂riemannianVolume I M = 0
  simp_rw [← half_laplaceBeltrami_norm_sq_eq hα, integral_const_mul, hΔ, mul_zero]

/-- **Integrated Bochner–Weitzenböck identity in arbitrary pointwise orthonormal frames**. -/
theorem integral_ricci_add_sum_norm_leviCivita_eq_zero_of_basis [I.Boundaryless] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (b : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x))
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0) :
    ∫ x, ((leviCivitaConnection I M).ricciTensor x
        (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x))
        (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)) +
      ∑ i, ‖(leviCivitaConnection I M)
        (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y))
        x (b x i)‖ ^ 2) ∂riemannianVolume I M = 0 := by
  simp_rw [← covDerivSqNorm_eq_sum
    (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) _ (b _)]
  exact integral_ricci_add_covDerivSqNorm_eq_zero hdα hdiv

/-! ### 3. Bochner Parallelism and First Harmonic Bound under `Ric ≥ 0` -/

private lemma norm_sharpVectorField_eq_of_forall_leviCivita_eq_zero [PreconnectedSpace M]
    {α : SmoothForm I M ℝ 1}
    (hpar : ∀ x, (leviCivitaConnection I M) (sharpVectorField α) x = 0) (x y : M) :
    ‖sharpVectorField α x‖ = ‖sharpVectorField α y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
    ((contMDiff_norm_sq_sharpVectorField α).mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
      (fun z ↦ mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp (ext_inner_right ℝ fun u ↦ by
        rw [inner_mgradient_norm_sq (contMDiff_sharpVectorField α) z u, hpar z, zero_apply,
          inner_zero_left, mul_zero, inner_zero_left]))) x y

private lemma pointwise_bochner_vanishing_of_isHarmonicOneForm_of_ricci_nonneg
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hα : IsHarmonicOneForm I α) (x : M) :
    (leviCivitaConnection I M).ricciTensor x (sharpVectorField α x) (sharpVectorField α x) = 0 ∧
      covDerivSqNorm I (sharpVectorField α) x = 0 := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let f : M → ℝ := fun y ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun z ↦ ‖sharpVectorField α z‖ ^ 2) y
  have hf_eq := half_laplaceBeltrami_norm_sq_eq hα
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_laplaceBeltrami_norm_sq_sharpVectorField α)
  have hf_nn (y : M) : 0 ≤ f y := by
    dsimp only [f]; rw [hf_eq y]; exact add_nonneg (hRic y _)
      (covDerivSqNorm_nonneg (sharpVectorField α) y)
  have hf0 : f x = 0 := by
    refine le_antisymm ?_ (hf_nn x); by_contra hlt
    have hpos := lintegral_riemannianVolume_pos (I := I) hf_cont ⟨x, not_le.1 hlt⟩
    have hf_int : Integrable f (riemannianVolume I M) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall hf_nn)
    have hI0 : ∫ y, f y ∂riemannianVolume I M = 0 := by
      simp_rw [f, hf_eq]
      exact integral_ricci_add_covDerivSqNorm_eq_zero hα.1 hα.2
    rw [hI0, ENNReal.ofReal_zero] at heq; exact hpos.ne heq
  dsimp only [f] at hf0; rw [hf_eq x] at hf0
  exact (add_eq_zero_iff_of_nonneg (hRic x _) (covDerivSqNorm_nonneg (sharpVectorField α) x)).1 hf0

/-- **Bochner parallelism under nonnegative Ricci curvature** (orientation-free). -/
theorem leviCivita_rieszDual_eq_zero_of_ricci_nonneg [I.Boundaryless] [T2Space M]
    [CompactSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0)
    (x : M) :
    (leviCivitaConnection I M)
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0 :=
  covDerivSqNorm_eq_zero_iff.mp
    (pointwise_bochner_vanishing_of_isHarmonicOneForm_of_ricci_nonneg hRic ⟨hdα, hdiv⟩ x).2

/-- Under $\mathrm{Ric} \ge 0$, $\mathrm{Ric}_x(\alpha^\#(x), \alpha^\#(x)) = 0$ everywhere. -/
theorem ricci_rieszDual_eq_zero_of_ricci_nonneg [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0)
    (x : M) :
    (leviCivitaConnection I M).ricciTensor x
      (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x))
      (Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)) = 0 :=
  (pointwise_bochner_vanishing_of_isHarmonicOneForm_of_ricci_nonneg hRic ⟨hdα, hdiv⟩ x).1

/-- Under $\mathrm{Ric} \ge 0$ on a compact preconnected boundaryless manifold, $\|\alpha^\#\|$ is
constant. -/
theorem norm_rieszDual_eq_of_ricci_nonneg [I.Boundaryless] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0)
    (x y : M) :
    ‖Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)‖ =
      ‖Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)‖ :=
  norm_sharpVectorField_eq_of_forall_leviCivita_eq_zero
    (leviCivita_rieszDual_eq_zero_of_ricci_nonneg hRic hdα hdiv) x y

/-- Under $\mathrm{Ric} \ge 0$ on a compact preconnected boundaryless manifold, a closed
divergence-free $1$-form whose metric dual vanishes at one point vanishes identically. -/
theorem eq_zero_of_closed_divergence_zero_of_rieszDual_eq_zero_of_ricci_nonneg [I.Boundaryless]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0)
    (p : M) (hp : Riemannian.Tensor.rieszDual (I := I) p (SmoothForm.degreeOneEquiv α p) = 0) :
    α = 0 :=
  (sharpVectorField_eq_zero_iff α).1 fun x ↦ norm_eq_zero.1 <|
    (norm_rieszDual_eq_of_ricci_nonneg hRic hdα hdiv x p).trans (by rw [hp, norm_zero])

/-- **Bochner's vanishing theorem** (orientation-free): under $\mathrm{Ric} \ge 0$ everywhere and
$\mathrm{Ric}_p > 0$ at one point $p \in M$, every closed divergence-free $1$-form vanishes. -/
theorem eq_zero_of_closed_divergence_zero_of_ricci_nonneg_of_pos [I.Boundaryless] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v)
    {α : SmoothForm I M ℝ 1} (hdα : mextDerivₗ I 1 α = 0)
    (hdiv : ∀ x : M, divergence I
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0) :
    α = 0 := by
  obtain ⟨p, hp⟩ := hPos
  exact eq_zero_of_closed_divergence_zero_of_rieszDual_eq_zero_of_ricci_nonneg hRic hdα hdiv p
    (by_contra fun hne ↦ (hp _ hne).ne' (ricci_rieszDual_eq_zero_of_ricci_nonneg hRic hdα hdiv p))

variable (I M) in
/-- Evaluation $\alpha \mapsto \alpha^\#(p)$ as an $\mathbb{R}$-linear map
$\mathcal{H}^1(M) \to T_p M$. -/
@[expose] def harmonicSharpEval {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (p : M) : harmonicForms o h1l →ₗ[ℝ] TangentSpace I p where
  toFun α := Riemannian.Tensor.rieszDual (I := I) p (SmoothForm.degreeOneEquiv α.1 p)
  map_add' α β := by
    simp only [Submodule.coe_add, map_add, ContMDiffSection.coe_add, Pi.add_apply]
  map_smul' c α := by
    simp only [SetLike.val_smul, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      RingHom.id_apply]

/-- Definitional unfolding of `RiemannianGeometry.harmonicSharpEval`. -/
theorem harmonicSharpEval_def {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (p : M) : harmonicSharpEval I M o h1l p =
      { toFun := fun α ↦
          Riemannian.Tensor.rieszDual (I := I) p (SmoothForm.degreeOneEquiv α.1 p)
        map_add' := fun α β ↦ by
          simp only [Submodule.coe_add, map_add, ContMDiffSection.coe_add, Pi.add_apply]
        map_smul' := fun c α ↦ by
          simp only [SetLike.val_smul, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
            RingHom.id_apply] } := rfl

/-- Pointwise evaluation of `RiemannianGeometry.harmonicSharpEval`. -/
@[simp] theorem harmonicSharpEval_apply {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (p : M) (α : harmonicForms o h1l) :
    harmonicSharpEval I M o h1l p α =
      Riemannian.Tensor.rieszDual (I := I) p (SmoothForm.degreeOneEquiv α.1 p) := rfl

section CompactOriented
variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

private lemma pointwise_bochner_vanishing_of_mem_harmonicForms {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hα : α ∈ harmonicForms o h1l) (x : M) :
    (leviCivitaConnection I M).ricciTensor x (sharpVectorField α x) (sharpVectorField α x) = 0 ∧
      covDerivSqNorm I (sharpVectorField α) x = 0 := by
  have hα_harm := (mem_harmonicForms_one_iff_isHarmonicOneForm o h1l α).1 hα
  let f : M → ℝ := fun y ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun z ↦ ‖sharpVectorField α z‖ ^ 2) y
  have hf_eq := half_laplaceBeltrami_norm_sq_eq hα_harm
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_laplaceBeltrami_norm_sq_sharpVectorField α)
  have hf_nn (y : M) : 0 ≤ f y := by
    dsimp only [f]; rw [hf_eq y]; exact add_nonneg (hRic y _)
      (covDerivSqNorm_nonneg (sharpVectorField α) y)
  have hI0 : integralTopForm o (fun y ↦ f y • riemannianVolumeForm o y) = 0 := by
    revert o h1l hα; rcases m with _ | m' <;> intro o h1l hα
    · exact absurd h1l (by omega)
    · obtain rfl : l = m' := by omega
      let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
      let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
      let g : M → ℝ := fun z ↦ ‖sharpVectorField α z‖ ^ 2
      have hX : ContMDiff I I.tangent 1 (T% (mgradient I g)) :=
        (contMDiff_mgradient (n := ∞) (contMDiff_norm_sq_sharpVectorField α)).of_le (by simp)
      have hstokes := integralTopForm_mextDeriv_eq_zero (I := I) o
        ((isSmoothForm_riemannianVolumeForm o).interior hX)
        (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _))
      rw [mextDeriv_interior_riemannianVolumeForm o (hX.mdifferentiable one_ne_zero),
        show (fun y ↦ divergence I (mgradient I g) y • riemannianVolumeForm o y) =
          fun y ↦ laplaceBeltrami I g y • riemannianVolumeForm o y from
            funext fun y ↦ by rw [← laplaceBeltrami_def]] at hstokes
      rw [show (fun y ↦ f y • riemannianVolumeForm o y) =
        fun y ↦ ((1 / 2 : ℝ) * laplaceBeltrami I g y) • riemannianVolumeForm o y from rfl,
        integralTopForm_mul_smul_riemannianVolumeForm, hstokes, mul_zero]
  have hf0 : f x = 0 := by
    have _ : NeZero m := ⟨by omega⟩
    refine le_antisymm ?_ (hf_nn x); by_contra hlt
    obtain ⟨c₀, hc₀, horth₀⟩ :=
      Manifold.Orientation.exists_basis_orientationAt_eq_and_orthonormal o x
    have hvol_pos : 0 < riemannianVolumeForm o x c₀ := by
      rw [riemannianVolumeForm_apply_of_orthonormal o x c₀ hc₀ horth₀]; exact one_pos
    have htop_pos := integralTopForm_pos o (isSmoothForm_smul_riemannianVolumeForm o hf_cont)
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _))
      (fun y c hc ↦ by
        let _ := o.fact_finrank_tangentSpace y
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, riemannianVolumeForm_apply]
        exact mul_nonneg (hf_nn y) ((_root_.Orientation.volumeForm_apply_pos_iff.2 hc).le))
      ⟨x, c₀, hc₀, by
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        exact mul_pos (not_le.1 hlt) hvol_pos⟩
    exact htop_pos.ne' hI0
  dsimp only [f] at hf0; rw [hf_eq x] at hf0
  exact (add_eq_zero_iff_of_nonneg (hRic x _) (covDerivSqNorm_nonneg (sharpVectorField α) x)).1 hf0

/-- **Bochner parallelism for Hodge harmonic $1$-forms** under `[BoundarylessManifold I M]`. -/
theorem leviCivita_rieszDual_eq_zero_of_mem_harmonicForms {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hα : α ∈ harmonicForms o h1l) (x : M) :
    (leviCivitaConnection I M)
      (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)) x = 0 :=
  covDerivSqNorm_eq_zero_iff.mp
    (pointwise_bochner_vanishing_of_mem_harmonicForms o h1l hRic hα x).2

section Preconnected
variable [PreconnectedSpace M]

/-- Under $\mathrm{Ric} \ge 0$ on a compact preconnected oriented boundaryless manifold,
every $\alpha \in \mathcal{H}^1(M)$ has constant pointwise norm $\|\alpha^\#(x)\|$. -/
theorem norm_rieszDual_eq_of_mem_harmonicForms {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {α : SmoothForm I M ℝ 1} (hα : α ∈ harmonicForms o h1l) (x y : M) :
    ‖Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv α x)‖ =
      ‖Riemannian.Tensor.rieszDual (I := I) y (SmoothForm.degreeOneEquiv α y)‖ :=
  norm_sharpVectorField_eq_of_forall_leviCivita_eq_zero
    (leviCivita_rieszDual_eq_zero_of_mem_harmonicForms o h1l hRic hα) x y

/-- Under $\mathrm{Ric} \ge 0$, $\alpha \mapsto \alpha^\#(p)$ is injective on $\mathcal{H}^1(M)$. -/
theorem harmonicSharpEval_injective {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (p : M) : Function.Injective (harmonicSharpEval I M o h1l p) := by
  rw [injective_iff_map_eq_zero]; intro α hαp; apply Subtype.ext
  refine (sharpVectorField_eq_zero_iff α.1).1 fun x ↦ norm_eq_zero.1 <|
    (norm_rieszDual_eq_of_mem_harmonicForms o h1l hRic α.2 x p).trans ?_
  rw [harmonicSharpEval_apply] at hαp; rw [hαp, norm_zero]

/-- Under $\mathrm{Ric} \ge 0$, $\mathcal{H}^1(M)$ is finite-dimensional over $\mathbb{R}$. -/
theorem finite_harmonicForms_one_of_ricci_nonneg {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    Module.Finite ℝ (harmonicForms o h1l) := by
  by_cases hM : Nonempty M
  · obtain ⟨p⟩ := hM
    exact Module.Finite.of_injective (harmonicSharpEval I M o h1l p)
      (harmonicSharpEval_injective o h1l hRic p)
  · let _ : AddCommGroup ↥(harmonicForms o h1l) := Submodule.addCommGroup _
    have _ : Subsingleton (harmonicForms o h1l) :=
      ⟨fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun x ↦ (hM ⟨x⟩).elim))⟩
    infer_instance

/-- **Bochner's first harmonic bound ($\mathrm{Ric} \ge 0 \implies \dim \mathcal{H}^1(M) \le
\dim M$)**: $\dim_{\mathbb{R}} \mathcal{H}^1(M) \le \dim_{\mathbb{R}} E$. -/
theorem finrank_harmonicForms_one_le_finrank_model {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    Module.finrank ℝ (harmonicForms o h1l) ≤ Module.finrank ℝ E := by
  by_cases hM : Nonempty M
  · obtain ⟨p⟩ := hM
    simpa [TauCeti.finrank_tangentSpace] using
      (harmonicSharpEval I M o h1l p).finrank_le_finrank_of_injective
        (harmonicSharpEval_injective o h1l hRic p)
  · have _ : Subsingleton (harmonicForms o h1l) :=
      ⟨fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun x ↦ (hM ⟨x⟩).elim))⟩
    rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _

/-! ### 4. Bochner's Vanishing Theorem under Quasi-Positive Ricci Curvature -/

/-- **Bochner's vanishing theorem for Hodge harmonic $1$-forms**: under $\mathrm{Ric} \ge 0$
everywhere and $\mathrm{Ric}_p > 0$ at one point, every $\alpha \in \mathcal{H}^1(M)$ vanishes. -/
theorem eq_zero_of_mem_harmonicForms_one_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v)
    {α : SmoothForm I M ℝ 1} (hα : α ∈ harmonicForms o h1l) : α = 0 := by
  obtain ⟨p, hp⟩ := hPos
  have hvp : Riemannian.Tensor.rieszDual (I := I) p (SmoothForm.degreeOneEquiv α p) = 0 :=
    by_contra fun hne ↦
      (hp _ hne).ne' (pointwise_bochner_vanishing_of_mem_harmonicForms o h1l hRic hα p).1
  exact (sharpVectorField_eq_zero_iff α).1 fun x ↦ norm_eq_zero.1 <|
    (norm_rieszDual_eq_of_mem_harmonicForms o h1l hRic hα x p).trans (by rw [hvp, norm_zero])

/-- Under quasi-positive Ricci curvature, $\mathcal{H}^1(M) = \bot$. -/
theorem harmonicForms_eq_bot_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    harmonicForms o h1l = ⊥ :=
  eq_bot_iff.mpr fun _ hα ↦
    eq_zero_of_mem_harmonicForms_one_of_ricci_nonneg_of_pos o h1l hRic hPos hα

/-- Under quasi-positive Ricci curvature, $\dim_{\mathbb{R}} \mathcal{H}^1(M) = 0$. -/
theorem finrank_harmonicForms_one_eq_zero_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    Module.finrank ℝ (harmonicForms o h1l) = 0 := by
  rw [harmonicForms_eq_bot_of_ricci_nonneg_of_pos o h1l hRic hPos, finrank_bot]

/-- **Bochner vanishing in complementary degree $m - 1$**: $\mathcal{H}^{m - 1}(M) = \bot$. -/
theorem harmonicForms_codim_one_eq_bot_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hl1 : l + 1 = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    harmonicForms o hl1 = ⊥ := by
  have h1l : 1 + l = m := by omega
  have hbot := harmonicForms_eq_bot_of_ricci_nonneg_of_pos o h1l hRic hPos
  rw [eq_bot_iff]; intro β hβ; let e := harmonicForms.hodgeStar o h1l hl1
  have hsymm0 : e.symm ⟨β, hβ⟩ = 0 := Subtype.ext <| by
    rw [ZeroMemClass.coe_zero, ← Submodule.mem_bot (R := ℝ), ← hbot]; exact (e.symm ⟨β, hβ⟩).2
  exact congrArg Subtype.val
    ((e.apply_symm_apply ⟨β, hβ⟩).symm.trans (by rw [hsymm0, e.map_zero]))

/-- Under quasi-positive Ricci curvature, $\dim_{\mathbb{R}} \mathcal{H}^{m - 1}(M) = 0$. -/
theorem finrank_harmonicForms_codim_one_eq_zero_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hl1 : l + 1 = m)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    Module.finrank ℝ (harmonicForms o hl1) = 0 := by
  rw [harmonicForms_codim_one_eq_bot_of_ricci_nonneg_of_pos o hl1 hRic hPos, finrank_bot]

/-- Under Hodge decomposition in degree $1$, quasi-positive Ricci curvature implies
$Z^1(M) = B^1(M)$. -/
theorem closedForms_one_eq_exactForms_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hHodge : harmonicForms o h1l ⊔ exactForms I M 1 ⊔ coexactForms o h1l = ⊤)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    closedForms I M 1 = exactForms I M 1 := by
  have h := closedForms_inf_sup_coexactForms o h1l
  rwa [hHodge, inf_top_eq, harmonicForms_eq_bot_of_ricci_nonneg_of_pos o h1l hRic hPos,
    bot_sup_eq] at h

/-- Under Hodge decomposition in degree $1$, quasi-positive Ricci curvature implies
$H^1_{\mathrm{dR}}(M) = 0$. -/
theorem deRhamCohomology_one_subsingleton_of_ricci_nonneg_of_pos {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hHodge : harmonicForms o h1l ⊔ exactForms I M 1 ⊔ coexactForms o h1l = ⊤)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hPos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    Subsingleton (deRhamCohomology I M 1) := by
  have hce := closedForms_one_eq_exactForms_of_ricci_nonneg_of_pos o h1l hHodge hRic hPos
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I 1 c
  exact (deRhamCohomology.mk_eq_zero_iff I 1 φ).2 (hce ▸ φ.2)
end Preconnected
end CompactOriented
end SmoothBochnerTheory

/-! ### 5. Non-Degenerate Sphere Witness and Flat Circle Sharpness Witness -/

section Witnesses
section SphereWitness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- On the round unit sphere $S^n$ ($n \ge 1$), the Ricci tensor is positive semidefinite. -/
theorem ricciTensor_sphere_nonneg (hn : 1 ≤ n) (p : Metric.sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    0 ≤ (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).ricciTensor p v v := by
  rw [TauCeti.ricciTensor_sphere]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) real_inner_self_nonneg

/-- On the round unit sphere $S^n$ ($n \ge 2$), the Ricci tensor is strictly positive definite. -/
theorem ricciTensor_sphere_pos (hn : 2 ≤ n) (p : Metric.sphere (0 : E) 1)
    {v : TangentSpace (𝓡 n) p} (hv : v ≠ 0) :
    0 < (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).ricciTensor p v v := by
  rw [TauCeti.ricciTensor_sphere]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast hn)) (real_inner_self_pos.mpr hv)

/-- **Positive witness on $S^n$ ($n \ge 2$)**: $\mathcal{H}^1(S^n) = \bot$. -/
theorem harmonicForms_sphere_one_eq_bot (o : _root_.Orientation ℝ E (Fin (n + 1))) (hn : 2 ≤ n)
    {l : ℕ} (h1l : 1 + l = n) : harmonicForms o.sphereOrientation h1l = ⊥ := by
  have _ : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have _ : NeZero n := ⟨by omega⟩
  have _ : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = n + 1)
  obtain ⟨p⟩ : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact harmonicForms_eq_bot_of_ricci_nonneg_of_pos o.sphereOrientation h1l
    (ricciTensor_sphere_nonneg (by omega)) ⟨p, fun _ hv ↦ ricciTensor_sphere_pos hn p hv⟩

/-- **Complementary-degree witness on $S^n$ ($n \ge 2$)**: $\mathcal{H}^{n - 1}(S^n) = \bot$. -/
theorem harmonicForms_sphere_codim_one_eq_bot (o : _root_.Orientation ℝ E (Fin (n + 1)))
    (hn : 2 ≤ n) {l : ℕ} (hl1 : l + 1 = n) : harmonicForms o.sphereOrientation hl1 = ⊥ := by
  have _ : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have _ : NeZero n := ⟨by omega⟩
  have _ : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = n + 1)
  obtain ⟨p⟩ : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact harmonicForms_codim_one_eq_bot_of_ricci_nonneg_of_pos o.sphereOrientation hl1
    (ricciTensor_sphere_nonneg (by omega)) ⟨p, fun _ hv ↦ ricciTensor_sphere_pos hn p hv⟩
end SphereWitness

section CircleSharpness
attribute [local instance] finrank_real_complex_fact'

/-- Local Riemannian bundle instance on `Circle` inherited from the unit sphere in `ℂ`. -/
local instance instRiemannianBundleCircleBochner :
    RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instRiemannianBundleSphere (E := ℂ) (n := 1)

local instance instIsContMDiffRiemannianBundleCircleBochner :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)

/-- The round unit circle $S^1$ is Ricci-flat ($\mathrm{Ric} = 0$ everywhere). -/
theorem ricciTensor_circle_eq_zero (z : Circle) (u v : TangentSpace (𝓡 1) z) :
    (leviCivitaConnection (𝓡 1) Circle).ricciTensor z u v = 0 := by
  rw [CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one
    (cov := leviCivitaConnection (𝓡 1) Circle) z (by simp)]; simp

private lemma norm_curveVelocity_circleExp (t : ℝ) :
    ‖Manifold.curveVelocity (𝓡 1) Circle.exp t‖ = 1 := by
  let f : ℝ → Metric.sphere (0 : ℂ) 1 := Circle.exp
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) (f t) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hv : Manifold.curveVelocity 𝓘(ℝ, ℂ) (Subtype.val ∘ f) t =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) Subtype.val (f t) (Manifold.curveVelocity (𝓡 1) f t) := by
    simpa only [Manifold.curveVelocityWithin_univ] using
      Manifold.curveVelocityWithin_map (s := Set.univ) hc uniqueDiffWithinAt_univ
        ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
  change ‖Manifold.curveVelocity (𝓡 1) f t‖ = 1
  rw [TauCeti.norm_tangentSpace_sphere (E := ℂ) (n := 1) (f t), mvfderiv_apply_eq_mfderiv_apply,
    ← hv, Manifold.curveVelocity_eq_deriv, Function.comp_def]
  change ‖deriv (fun r ↦ (Circle.exp r : ℂ)) t‖ = 1
  rw [(hasDerivAt_coe_circleExp t).deriv, Circle.coe_exp, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_exp]; simp

private lemma circleAngularForm_eq_riemannianVolumeForm :
    circleAngularForm = riemannianVolumeForm circleOrientation := by
  funext z; obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let v : TangentSpace (𝓡 1) (Circle.exp t) := Manifold.curveVelocity (𝓡 1) Circle.exp t
  have hv1 : ‖v‖ = 1 := norm_curveVelocity_circleExp t
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ v) :=
    linearIndependent_unique_iff.mpr fun h ↦ by rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ v)) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hli, Fintype.card_fin, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin]
  let b := Module.Basis.mk hli hsp; have hb_eq : ⇑b = fun _ : Fin 1 ↦ v :=
    Module.Basis.coe_mk hli hsp
  have hb_val : circleAngularForm (Circle.exp t) b = 1 := by
    rw [hb_eq]; exact circleAngularForm_apply_curveVelocity_circleExp t
  exact eq_riemannianVolumeForm_of_apply_of_orthonormal circleOrientation (Circle.exp t)
    (circleAngularForm (Circle.exp t)) b
    ((orientation_eq_orientationAt_circleOrientation_iff b).2 (hb_val.symm ▸ one_pos))
    (by rw [orthonormal_iff_ite]; intro i j; simp [Subsingleton.elim i j, hb_eq, hv1]) hb_val

/-- The angular $1$-form $d\theta$ on the unit circle $S^1$ is harmonic. -/
theorem circleAngularClosedForm_mem_harmonicForms :
    (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) ∈
      harmonicForms circleOrientation (Nat.add_zero 1) := by
  rw [TauCeti.mem_harmonicForms, SmoothForm.hodgeLaplacian_add_one_zero]
  have hcod : SmoothForm.codifferential circleOrientation (Nat.add_zero 1)
      (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) = 0 := by
    rw [SmoothForm.codifferential_apply circleOrientation (Nat.add_zero 1) (Nat.add_zero 1)]
    have hstar : SmoothForm.hodgeStar circleOrientation (Nat.add_zero 1)
        (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) =
        SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ)) := by
      apply Subtype.ext
      rw [SmoothForm.coe_hodgeStar, coe_circleAngularClosedForm,
        circleAngularForm_eq_riemannianVolumeForm,
        show riemannianVolumeForm circleOrientation =
          fun x ↦ (1 : ℝ) • riemannianVolumeForm circleOrientation x from
            funext fun x ↦ (one_smul ℝ _).symm,
        RoughForm.hodgeStar_smul_riemannianVolumeForm, SmoothForm.coe_ofFunction]
      ext x v; simp only [RoughForm.ofFunction_apply]; rfl
    have hconst : mextDerivₗ (𝓡 1) 0 (SmoothForm.ofFunction (I := 𝓡 1) (M := Circle)
        (ContMDiffMap.const (1 : ℝ))) = 0 := by
      apply Subtype.ext; ext x v
      rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
      change mextDeriv (RoughForm.ofFunction (𝓡 1) (fun _ : Circle ↦ (1 : ℝ))) x v = 0
      rw [mextDeriv_ofFunction, mvfderiv_const]; simp
    rw [hstar, hconst, map_zero, smul_zero]
  rw [hcod, map_zero]

/-- The angular $1$-form $d\theta$ on $S^1$ is nonzero. -/
theorem circleAngularClosedForm_ne_zero :
    (circleAngularClosedForm : SmoothForm (𝓡 1) Circle ℝ 1) ≠ 0 := fun h ↦
  circleAngularForm_ne_zero 1 (by rw [← coe_circleAngularClosedForm, h]; rfl)

/-- **Sharpness of Bochner's bound on $S^1$**: $\dim_{\mathbb{R}} \mathcal{H}^1(S^1) = 1 =
\dim_{\mathbb{R}} \mathbb{R}$. -/
theorem finrank_harmonicForms_circle_one :
    Module.finrank ℝ (harmonicForms circleOrientation (Nat.add_zero 1)) = 1 := by
  have hle : Module.finrank ℝ (harmonicForms circleOrientation (Nat.add_zero 1)) ≤ 1 := by
    simpa [finrank_euclideanSpace_fin] using
      finrank_harmonicForms_one_le_finrank_model circleOrientation (Nat.add_zero 1)
        fun z v ↦ (ricciTensor_circle_eq_zero z v v).ge
  have _ : Module.Finite ℝ (harmonicForms circleOrientation (Nat.add_zero 1)) :=
    finite_harmonicForms_one_of_ricci_nonneg circleOrientation (Nat.add_zero 1)
      fun z v ↦ (ricciTensor_circle_eq_zero z v v).ge
  have hpos : 0 < Module.finrank ℝ (harmonicForms circleOrientation (Nat.add_zero 1)) := by
    let _ : AddCommGroup ↥(harmonicForms circleOrientation (Nat.add_zero 1)) :=
      Submodule.addCommGroup _
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, circleAngularClosedForm_mem_harmonicForms⟩,
      fun h ↦ circleAngularClosedForm_ne_zero (congrArg Subtype.val h)⟩
  omega
end CircleSharpness
end Witnesses
end RiemannianGeometry
