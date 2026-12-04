/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.Basic
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Trivial-Bundle Witnesses for Donaldson–Uhlenbeck–Yau (under standard Lean axioms)

Base-case (under standard Lean axioms) witnesses and non-uniqueness / non-stability counterexamples
on trivial
holomorphic vector bundles for the Donaldson–Uhlenbeck–Yau correspondence:
- Every trivial holomorphic bundle over a Kähler manifold admits a flat Hermitian–Einstein metric
  (`trivial_admitsHermitianEinsteinMetric`).
- Trivial line bundles over `GaussianComplexTorus` and `OnePoint ℂ` are slope stable and admit
  Hermitian–Einstein metrics (`trivial_lineBundle_gaussianComplexTorus_stable_and_he`,
  `trivial_lineBundle_onePoint_stable_and_he`).
- The rank-2 trivial bundle over `GaussianComplexTorus` is not slope stable and admits
  non-proportional Hermitian–Einstein metrics
  (`trivial_rankTwo_gaussianComplexTorus_not_stable_and_nonunique_he`).

## Main declarations

- `TauCeti.trivial_admitsHermitianEinsteinMetric`,
  `TauCeti.trivial_lineBundle_gaussianComplexTorus_stable_and_he`,
  `TauCeti.trivial_lineBundle_onePoint_stable_and_he`,
  `TauCeti.trivial_rankTwo_gaussianComplexTorus_not_stable_and_nonunique_he`.
-/

@[expose] public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle MeasureTheory Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open PaperLib.Geometry.Complex (GaussianComplexTorus isKahler_gaussianTorusKahlerForm)

section TrivialBundleBaseCase

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Constant smooth Riemannian metric on the trivial bundle `Bundle.Trivial M F` induced by a
positive-definite symmetric bilinear form `B : F →L[ℝ] F →L[ℝ] ℝ`. -/
private def trivialConstMetric (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : ∀ u w, B u w = B w u) (hpos : ∀ u, u ≠ 0 → 0 < B u u) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F (Bundle.Trivial M F) :=
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  { inner := fun _ ↦ B
    symm := fun _ ↦ hsymm
    pos := fun _ ↦ hpos
    isVonNBounded := fun _ ↦ B.isVonNBounded_setOf_lt_one_of_pos hpos
    contMDiff := fun x ↦ by
      rw [contMDiffAt_section_iff]
      have hconst : (fun y : M ↦
          (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
            (fun b ↦ Bundle.Trivial M F b →L[ℝ] Bundle.Trivial M F b →L[ℝ] ℝ) x ⟨y, B⟩).2) =
          fun _ ↦ B := by
        funext y; ext u w
        simp [hom_trivializationAt_apply, inCoordinates, Trivial.fiberBundle_trivializationAt']
      rw [hconst]
      exact contMDiffAt_const }

omit [FiniteDimensional ℂ E] [T2Space M] in
private theorem isBundleChernConnection_trivial (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : ∀ u w, B u w = B w u) (hpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hI : ∀ u w, B (Complex.I • u) (Complex.I • w) = B u w) :
    IsBundleChernConnection E F (Bundle.Trivial M F)
      (trivialConstMetric (E := E) (M := M) B hsymm hpos)
      (fun _ u w ↦ hI u w)
      (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F) := by
  refine isBundleChernConnection_of_real_metricCompatible ?_ ?_ ?_
  · rw [CovariantDerivative.isComplexConnection_iff]
    intro s x hs
    have hs' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) s x := by
      simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using hs
    ext v
    have hIclm : (Complex.I • s : M → F) =
        (LinearMap.lsmul ℂ F Complex.I).toContinuousLinearMap.restrictScalars ℝ ∘ s := rfl
    rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, hIclm]
    exact ((LinearMap.lsmul ℂ F Complex.I).toContinuousLinearMap.restrictScalars
      ℝ).mvfderiv_comp_apply hs' v
  · intro x s t hs ht v
    have hs' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) s x := by
      simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using hs
    have ht' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) t x := by
      simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using ht
    have hB : HasFDerivAt (fun p : F × F ↦ B p.1 p.2)
        (B.isBoundedBilinearMap.deriv (s x, t x)) (s x, t x) :=
      B.isBoundedBilinearMap.hasFDerivAt (s x, t x)
    have hfst := (ContinuousLinearMap.fst ℝ F F).mvfderiv_comp_apply (hs'.prodMk_space ht') v
    have hsnd := (ContinuousLinearMap.snd ℝ F F).mvfderiv_comp_apply (hs'.prodMk_space ht') v
    change mvfderiv 𝓘(ℝ, E) s x v = (mvfderiv 𝓘(ℝ, E) (fun y ↦ (s y, t y)) x v).1 at hfst
    change mvfderiv 𝓘(ℝ, E) t x v = (mvfderiv 𝓘(ℝ, E) (fun y ↦ (s y, t y)) x v).2 at hsnd
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, E))
      (g := fun y ↦ (s y, t y)) hB.differentiableAt (hs'.prodMk_space ht') v
    have hfn : (fun y ↦ (trivialConstMetric (E := E) (M := M) B hsymm hpos).inner y (s y) (t y)) =
        (fun p : F × F ↦ B p.1 p.2) ∘ fun y ↦ (s y, t y) := rfl
    rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, hfn, hcomp,
      hB.fderiv, IsBoundedBilinearMap.deriv_apply]
    change B (s x) ((mvfderiv 𝓘(ℝ, E) (fun y ↦ (s y, t y)) x v).2) +
        B ((mvfderiv 𝓘(ℝ, E) (fun y ↦ (s y, t y)) x v).1) (t x) =
      B (mvfderiv 𝓘(ℝ, E) s x v) (t x) + B (s x) (mvfderiv 𝓘(ℝ, E) t x v)
    rw [← hfst, ← hsnd, add_comm]
  · intro s x _
    have hsymmL (w : F) : (Trivial.trivialization M F).symmL ℂ x w = w := by
      rw [Trivialization.symmL_apply _ (mem_univ x)]
      simp
    ext v
    simp only [CovariantDerivative.trivial_apply, holomorphicDbar_apply,
      SmoothAlmostComplexStructure.zeroOnePart_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, hsymmL]

private theorem curvatureTensor_trivial_eq_zero (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) (w : F) :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F).curvatureTensor x u v w = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  let s : Π y : M, Bundle.Trivial M F y := fun _ ↦ w
  have hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) := fun y ↦ by
    rw [contMDiffAt_section_iff]
    simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, s] using
      (contMDiffAt_const (c := w))
  have hcurv := (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F).curvatureTensor_apply x
    hX hY hs
  rw [hXx, hYx, curvatureOperator_apply] at hcurv
  have htriv (y : M) : CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F s y = 0 := by
    ext ξ
    simp [CovariantDerivative.trivial_apply, mvfderiv, s, mfderiv_const]
  have hzero (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
      (fun y ↦ CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F s y (Z y)) =
        fun _ ↦ (0 : F) := funext fun y ↦ by rw [htriv y]; rfl
  rw [hcurv, hzero X, hzero Y, htriv x]
  simp [CovariantDerivative.trivial_apply, mvfderiv, mfderiv_const]

private theorem kahlerCurvatureEnd_trivial_eq_zero (hσ : σ.IsKahler E) (x : M) :
    kahlerCurvatureEnd hσ (CovariantDerivative.trivial (I := 𝓘(ℝ, E)) (M := M) F) x = 0 :=
  kahlerCurvatureEnd_eq_zero_of_curvatureTensor_eq_zero hσ _ x
    fun u v w ↦ curvatureTensor_trivial_eq_zero x u v w

private theorem trivialConstMetric_isHermitianEinsteinMetric_zero (hσ : σ.IsKahler E)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : ∀ u w, B u w = B w u) (hpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hI : ∀ u w, B (Complex.I • u) (Complex.I • w) = B u w) :
    IsHermitianEinsteinMetric hσ
      (trivialConstMetric (E := E) (M := M) B hsymm hpos) (fun _ u w ↦ hI u w) 0 := by
  refine ⟨CovariantDerivative.trivial F, inferInstance,
    isBundleChernConnection_trivial B hsymm hpos hI, fun x ↦ ?_⟩
  rw [kahlerCurvatureEnd_trivial_eq_zero hσ x]
  simp

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ F] in
private theorem contMDiffWithinAt_trivial_clm_comp (P₀ : F →L[ℂ] F) {U : Set M} {x : M}
    {s : Π y : M, Bundle.Trivial M F y}
    (hs : ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) U x) :
    ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ P₀ (s y))) U x := by
  rw [contMDiffWithinAt_section_iff] at hs ⊢
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] at hs ⊢
  exact ((P₀.restrictScalars ℝ).contMDiff.contMDiffAt (x := s x)).comp_contMDiffWithinAt x hs

omit [FiniteDimensional ℂ E] [T2Space M] [FiniteDimensional ℂ F] in
private theorem holomorphicDbar_trivial_clm_comp (P₀ : F →L[ℂ] F)
    {s : Π y : M, Bundle.Trivial M F y} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    holomorphicDbar E F (Bundle.Trivial M F) (fun y ↦ P₀ (s y)) x v =
      P₀ (holomorphicDbar E F (Bundle.Trivial M F) s x v) := by
  have hs' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) s x := by
    simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hs
  have hcomp : mvfderiv 𝓘(ℝ, E) (fun y ↦ P₀ (s y)) x =
      (P₀.restrictScalars ℝ).comp (mvfderiv 𝓘(ℝ, E) s x) :=
    ((P₀.restrictScalars ℝ).hasMFDerivAt.comp x hs'.hasMFDerivAt).mfderiv
  have hsymmL (w : F) : (Trivial.trivialization M F).symmL ℂ x w = w := by
    rw [Trivialization.symmL_apply _ (mem_univ x)]
    simp
  simp only [holomorphicDbar_apply, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply, hsymmL, hcomp, ContinuousLinearMap.comp_apply]
  change (2⁻¹ : ℝ) • (P₀ _ + Complex.I • P₀ _) = P₀ ((2⁻¹ : ℝ) • (_ + Complex.I • _))
  rw [map_smul_of_tower, map_add, map_smul]

end TrivialBundleBaseCase

section TrivialInnerProductBaseCase

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Base case (under standard Lean axioms) (flat trivial holomorphic vector bundles with explicit
factor `0`)**: on
any Kähler manifold `(M, σ)`, every finite-rank trivial holomorphic bundle `Bundle.Trivial M F`
with a complex inner product on `F` admits a smooth Hermitian–Einstein metric with Einstein factor
`0`. -/
theorem trivial_exists_isHermitianEinsteinMetric_zero (hσ : σ.IsKahler E) :
    ∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F (Bundle.Trivial M F))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric hσ h hI 0 := by
  let B : F →L[ℝ] F →L[ℝ] ℝ := LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun w ↦ (inner ℂ u w).re
          map_add' := fun w₁ w₂ ↦ by simp [inner_add_right]
          map_smul' := fun r w ↦ by
            simp [← Complex.coe_smul, inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext w; simp [inner_add_left]
      map_smul' := fun r u ↦ by
        ext w; simp [← Complex.coe_smul, inner_smul_left] }
    1 fun u w ↦ by
      rw [one_mul]
      exact (Complex.abs_re_le_norm (inner ℂ u w)).trans (norm_inner_le_norm u w)
  have hB (u w : F) : B u w = (inner ℂ u w).re := rfl
  have hsymm (u w : F) : B u w = B w u := by
    rw [hB, hB, ← inner_conj_symm w u]; exact Complex.conj_re _
  have hpos (u : F) (hu : u ≠ 0) : 0 < B u u := by
    have hsq : (inner ℂ u u).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hB, hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hI (u w : F) : B (Complex.I • u) (Complex.I • w) = B u w := by
    rw [hB, hB, inner_smul_left, inner_smul_right]; simp
  exact ⟨trivialConstMetric B hsymm hpos, fun _ u w ↦ hI u w,
    trivialConstMetric_isHermitianEinsteinMetric_zero hσ B hsymm hpos hI⟩

/-- **Base case (under standard Lean axioms) (flat trivial holomorphic vector bundles)**: on any
Kähler manifold
`(M, σ)`, every finite-rank trivial holomorphic bundle `Bundle.Trivial M F` with a complex inner
product on `F` admits a flat (`γ = 0`) smooth Hermitian–Einstein metric. -/
theorem trivial_admitsHermitianEinsteinMetric (hσ : σ.IsKahler E) :
    AdmitsHermitianEinsteinMetric F (Bundle.Trivial M F) hσ := by
  obtain ⟨h, hI, hHE⟩ := trivial_exists_isHermitianEinsteinMetric_zero (F := F) hσ
  exact ⟨h, hI, 0, hHE⟩

end TrivialInnerProductBaseCase

/-- **Base Case (under standard Lean axioms) 1 (`𝒪` on `GaussianComplexTorus`)**: the trivial
holomorphic line bundle
on the flat Gaussian complex torus is `σ`-slope stable, `σ`-slope polystable, and admits a flat
Hermitian–Einstein metric. -/
theorem trivial_lineBundle_gaussianComplexTorus_stable_and_he :
    IsKahlerSlopeStable ℂ (Bundle.Trivial GaussianComplexTorus ℂ) isKahler_gaussianTorusKahlerForm ∧
    IsKahlerSlopePolystable ℂ (Bundle.Trivial GaussianComplexTorus ℂ)
      isKahler_gaussianTorusKahlerForm ∧
    AdmitsHermitianEinsteinMetric ℂ (Bundle.Trivial GaussianComplexTorus ℂ)
      isKahler_gaussianTorusKahlerForm := by
  have hst : IsKahlerSlopeStable ℂ (Bundle.Trivial GaussianComplexTorus ℂ)
      isKahler_gaussianTorusKahlerForm :=
    isKahlerSlopeStable_of_finrank_eq_one isKahler_gaussianTorusKahlerForm (Module.finrank_self ℂ)
  exact ⟨hst, hst.isKahlerSlopePolystable (by simp),
    trivial_admitsHermitianEinsteinMetric isKahler_gaussianTorusKahlerForm⟩

/-- **Base Case (under standard Lean axioms) 2 (`𝒪` on `OnePoint ℂ`)**: the trivial holomorphic line
bundle on the
Riemann sphere `(OnePoint ℂ, ω_FS)` is `σ`-slope stable, `σ`-slope polystable, and admits a flat
Hermitian–Einstein metric. -/
theorem trivial_lineBundle_onePoint_stable_and_he :
    IsKahlerSlopeStable ℂ (Bundle.Trivial (OnePoint ℂ) ℂ) OnePoint.isKahler_fubiniStudyForm ∧
    IsKahlerSlopePolystable ℂ (Bundle.Trivial (OnePoint ℂ) ℂ) OnePoint.isKahler_fubiniStudyForm ∧
    AdmitsHermitianEinsteinMetric ℂ (Bundle.Trivial (OnePoint ℂ) ℂ)
      OnePoint.isKahler_fubiniStudyForm := by
  have hst : IsKahlerSlopeStable ℂ (Bundle.Trivial (OnePoint ℂ) ℂ)
      OnePoint.isKahler_fubiniStudyForm :=
    isKahlerSlopeStable_of_finrank_eq_one OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ)
  exact ⟨hst, hst.isKahlerSlopePolystable (by simp),
    trivial_admitsHermitianEinsteinMetric OnePoint.isKahler_fubiniStudyForm⟩

private def diagFin2Form (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun (u : Fin 2 → ℂ) ↦
        { toFun := fun (w : Fin 2 → ℂ) ↦
            a * ((u 0).re * (w 0).re + (u 0).im * (w 0).im) +
              b * ((u 1).re * (w 1).re + (u 1).im * (w 1).im)
          map_add' := fun w₁ w₂ ↦ by
            simp only [Pi.add_apply, Complex.add_re, Complex.add_im]; ring
          map_smul' := fun r w ↦ by
            simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          Complex.add_re, Complex.add_im]
        ring
      map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, RingHom.id_apply, smul_eq_mul]
        ring }
    (2 * (a + b)) fun u w ↦ by
      have hre (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have him (z : ℂ) : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hterm (z₁ z₂ : ℂ) : |z₁.re * z₂.re + z₁.im * z₂.im| ≤ 2 * (‖z₁‖ * ‖z₂‖) := by
        calc |z₁.re * z₂.re + z₁.im * z₂.im|
            ≤ |z₁.re * z₂.re| + |z₁.im * z₂.im| := abs_add_le _ _
          _ = |z₁.re| * |z₂.re| + |z₁.im| * |z₂.im| := by rw [abs_mul, abs_mul]
          _ ≤ ‖z₁‖ * ‖z₂‖ + ‖z₁‖ * ‖z₂‖ := add_le_add
              (mul_le_mul (hre z₁) (hre z₂) (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (him z₁) (him z₂) (abs_nonneg _) (norm_nonneg _))
          _ = 2 * (‖z₁‖ * ‖z₂‖) := by ring
      have h0 : ‖u 0‖ * ‖w 0‖ ≤ ‖u‖ * ‖w‖ :=
        mul_le_mul (norm_le_pi_norm u 0) (norm_le_pi_norm w 0) (norm_nonneg _) (norm_nonneg _)
      have h1 : ‖u 1‖ * ‖w 1‖ ≤ ‖u‖ * ‖w‖ :=
        mul_le_mul (norm_le_pi_norm u 1) (norm_le_pi_norm w 1) (norm_nonneg _) (norm_nonneg _)
      calc |a * ((u 0).re * (w 0).re + (u 0).im * (w 0).im) +
              b * ((u 1).re * (w 1).re + (u 1).im * (w 1).im)|
          ≤ |a * ((u 0).re * (w 0).re + (u 0).im * (w 0).im)| +
              |b * ((u 1).re * (w 1).re + (u 1).im * (w 1).im)| := abs_add_le _ _
        _ = a * |(u 0).re * (w 0).re + (u 0).im * (w 0).im| +
              b * |(u 1).re * (w 1).re + (u 1).im * (w 1).im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (2 * (‖u 0‖ * ‖w 0‖)) + b * (2 * (‖u 1‖ * ‖w 1‖)) := add_le_add
            (mul_le_mul_of_nonneg_left (hterm (u 0) (w 0)) ha)
            (mul_le_mul_of_nonneg_left (hterm (u 1) (w 1)) hb)
        _ ≤ a * (2 * (‖u‖ * ‖w‖)) + b * (2 * (‖u‖ * ‖w‖)) := add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by norm_num)) ha)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hb)
        _ = 2 * (a + b) * ‖u‖ * ‖w‖ := by ring

private theorem diagFin2Form_apply {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u w : Fin 2 → ℂ) :
    diagFin2Form a b ha hb u w =
      a * ((u 0).re * (w 0).re + (u 0).im * (w 0).im) +
        b * ((u 1).re * (w 1).re + (u 1).im * (w 1).im) := rfl

private theorem diagFin2Form_symm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u w : Fin 2 → ℂ) :
    diagFin2Form a b ha hb u w = diagFin2Form a b ha hb w u := by
  rw [diagFin2Form_apply, diagFin2Form_apply]; ring

private theorem diagFin2Form_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    0 < diagFin2Form a b ha.le hb.le u u := by
  rw [diagFin2Form_apply]
  by_contra hle; push Not at hle
  have h00 : 0 ≤ (u 0).re * (u 0).re := mul_self_nonneg _
  have h01 : 0 ≤ (u 0).im * (u 0).im := mul_self_nonneg _
  have h10 : 0 ≤ (u 1).re * (u 1).re := mul_self_nonneg _
  have h11 : 0 ≤ (u 1).im * (u 1).im := mul_self_nonneg _
  have h0 : (u 0).re * (u 0).re + (u 0).im * (u 0).im = 0 := by nlinarith
  have h1 : (u 1).re * (u 1).re + (u 1).im * (u 1).im = 0 := by nlinarith
  refine hu (funext fun i ↦ ?_)
  fin_cases i
  · dsimp
    exact Complex.ext (mul_self_eq_zero.mp (by linarith)) (mul_self_eq_zero.mp (by linarith))
  · dsimp
    exact Complex.ext (mul_self_eq_zero.mp (by linarith)) (mul_self_eq_zero.mp (by linarith))

private theorem diagFin2Form_I_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u w : Fin 2 → ℂ) :
    diagFin2Form a b ha hb (Complex.I • u) (Complex.I • w) = diagFin2Form a b ha hb u w := by
  rw [diagFin2Form_apply, diagFin2Form_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.I_mul]; ring

private def fin2FirstProj : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun (u : Fin 2 → ℂ) ↦ u 0 • (![1, 0] : Fin 2 → ℂ)
      map_add' := fun u w ↦ by simp [Pi.add_apply, add_smul]
      map_smul' := fun c u ↦ by simp [Pi.smul_apply, mul_smul] }
    1 fun u ↦ by
      rw [one_mul]
      change ‖u 0 • (![1, 0] : Fin 2 → ℂ)‖ ≤ ‖u‖
      rw [norm_smul]
      have he0 : ‖(![1, 0] : Fin 2 → ℂ)‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
          intro i; fin_cases i <;> simp
        · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℂ) 0
      rw [he0, mul_one]; exact norm_le_pi_norm u 0

private theorem isWeaklyHolomorphicSubbundle_fin2FirstProj :
    let B₁ := diagFin2Form 1 1 zero_le_one zero_le_one
    let h₁ := trivialConstMetric (E := ℂ) (M := GaussianComplexTorus) B₁
      (diagFin2Form_symm zero_le_one zero_le_one)
      (fun _ hu ↦ diagFin2Form_pos zero_lt_one zero_lt_one hu)
    let hI₁' : ∀ x (u w : Fin 2 → ℂ),
        h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w :=
      fun _ ↦ diagFin2Form_I_inv zero_le_one zero_le_one
    let P : Π _ : GaussianComplexTorus, (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := fun _ ↦ fin2FirstProj
    IsWeaklyHolomorphicSubbundle isKahler_gaussianTorusKahlerForm h₁ hI₁'
      (CovariantDerivative.trivial (Fin 2 → ℂ)) ∅ P 1 ∧
      ∀ x : GaussianComplexTorus, secondFundamentalFormNormSq isKahler_gaussianTorusKahlerForm h₁
        hI₁' (CovariantDerivative.trivial (Fin 2 → ℂ)) P x = 0 := by
  dsimp only
  let B₁ := diagFin2Form 1 1 zero_le_one zero_le_one
  let h₁ := trivialConstMetric (E := ℂ) (M := GaussianComplexTorus) B₁
    (diagFin2Form_symm zero_le_one zero_le_one)
    (fun _ hu ↦ diagFin2Form_pos zero_lt_one zero_lt_one hu)
  let hI₁' : ∀ x (u w : Fin 2 → ℂ), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w :=
    fun _ ↦ diagFin2Form_I_inv zero_le_one zero_le_one
  let P : Π _ : GaussianComplexTorus, (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := fun _ ↦ fin2FirstProj
  have hP₀_apply (u : Fin 2 → ℂ) : fin2FirstProj u = u 0 • (![1, 0] : Fin 2 → ℂ) := rfl
  have hP₀_coord0 (u : Fin 2 → ℂ) : fin2FirstProj u 0 = u 0 := by simp [hP₀_apply]
  have hP₀_coord1 (u : Fin 2 → ℂ) : fin2FirstProj u 1 = 0 := by simp [hP₀_apply]
  have hP₀_idem (u : Fin 2 → ℂ) : fin2FirstProj (fin2FirstProj u) = fin2FirstProj u := by
    rw [hP₀_apply, hP₀_coord0, ← hP₀_apply]
  have hβ_zero (x : GaussianComplexTorus) (v : TangentSpace 𝓘(ℝ, ℂ) x) (w : Fin 2 → ℂ) :
      secondFundamentalFormAt (CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (Fin 2 → ℂ)) P x v w =
        0 := by
    have hconst : (fun y : GaussianComplexTorus ↦
        P y (FiberBundle.extend (Fin 2 → ℂ) (E := Bundle.Trivial GaussianComplexTorus (Fin 2 → ℂ))
          (x := x) w y)) = fun _ ↦ fin2FirstProj w := funext fun y ↦ by
      change fin2FirstProj (FiberBundle.extend (Fin 2 → ℂ)
        (E := Bundle.Trivial GaussianComplexTorus (Fin 2 → ℂ)) (x := x) w y) = fin2FirstProj w
      simp [FiberBundle.extend, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
    rw [secondFundamentalFormAt_def, hconst]
    simp [CovariantDerivative.trivial_apply, mvfderiv, mfderiv_const]
  have hnorm_zero (x : GaussianComplexTorus) :
      secondFundamentalFormNormSq isKahler_gaussianTorusKahlerForm h₁ hI₁'
        (CovariantDerivative.trivial (Fin 2 → ℂ)) P x = 0 :=
    secondFundamentalFormNormSq_eq_zero_of_eq_zero isKahler_gaussianTorusKahlerForm h₁ hI₁'
      (CovariantDerivative.trivial (Fin 2 → ℂ)) P x (hβ_zero x)
  refine ⟨isWeaklyHolomorphicSubbundle_iff.mpr ⟨isCodimTwoNull_empty ℂ GaussianComplexTorus,
    Nat.zero_lt_one, by simp, ?_, fun _ _ u ↦ hP₀_idem u, ?_, ?_, ?_,
    (MeasureTheory.integrable_zero _ _ _).congr
      (Filter.Eventually.of_forall fun x ↦ (hnorm_zero x.ofWithMetric).symm)⟩,
    hnorm_zero⟩
  · intro s hs x hx; exact contMDiffWithinAt_trivial_clm_comp fin2FirstProj (hs x hx)
  · intro x _ u w
    let _ : RiemannianBundle (Bundle.Trivial GaussianComplexTorus (Fin 2 → ℂ)) :=
      ⟨h₁.toRiemannianMetric⟩
    dsimp only
    rw [h₁.complexInnerProductSpace_inner hI₁' x, h₁.complexInnerProductSpace_inner hI₁' x]
    change (B₁ (fin2FirstProj u) w : ℂ) + Complex.I * (B₁ (Complex.I • fin2FirstProj u) w : ℂ) =
      (B₁ u (fin2FirstProj w) : ℂ) + Complex.I * (B₁ (Complex.I • u) (fin2FirstProj w) : ℂ)
    simp [B₁, diagFin2Form_apply, hP₀_coord0, hP₀_coord1, Pi.smul_apply]
  · intro x _
    have hrg : LinearMap.range fin2FirstProj.toLinearMap =
        Submodule.span ℂ ({(![1, 0] : Fin 2 → ℂ)} : Set (Fin 2 → ℂ)) := by
      ext u; simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
      refine ⟨fun ⟨v, hv⟩ ↦ ⟨v 0, hv⟩, fun ⟨c, hc⟩ ↦ ⟨c • ![1, 0], ?_⟩⟩
      rw [← hc]; simp [hP₀_apply]
    change Module.finrank ℂ (LinearMap.range fin2FirstProj.toLinearMap) = 1
    rw [hrg, finrank_span_singleton]
    intro h0; have := congrArg (fun f : Fin 2 → ℂ ↦ f 0) h0; simp at this
  · intro x _ s hs v
    rw [show (fun y ↦ P y (s y)) = fun y ↦ fin2FirstProj (s y) from rfl,
      holomorphicDbar_trivial_clm_comp fin2FirstProj hs v]
    change fin2FirstProj _ - fin2FirstProj (fin2FirstProj _) = 0
    rw [hP₀_idem, sub_self]

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (stability is sharp for uniqueness up
to scaling)**:
the trivial rank-2 holomorphic bundle `Bundle.Trivial GaussianComplexTorus (Fin 2 → ℂ)` is NOT
`σ`-slope stable (its rank-1 trivial summand has equal slope `0 = 0`), and it admits two flat
Hermitian–Einstein metrics (`|u₀|² + |u₁|²` and `|u₀|² + 2|u₁|²`) that do NOT differ by a
constant scalar multiple. -/
theorem trivial_rankTwo_gaussianComplexTorus_not_stable_and_nonunique_he :
    ¬ IsKahlerSlopeStable (Fin 2 → ℂ)
        (Bundle.Trivial GaussianComplexTorus (Fin 2 → ℂ))
        isKahler_gaussianTorusKahlerForm ∧
      ∃ (h₁ h₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (Fin 2 → ℂ)
            (Bundle.Trivial GaussianComplexTorus (Fin 2 → ℂ)))
        (hI₁ : ∀ x (u w : Fin 2 → ℂ),
          h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
        (hI₂ : ∀ x (u w : Fin 2 → ℂ),
          h₂.inner x (Complex.I • u) (Complex.I • w) = h₂.inner x u w),
        IsHermitianEinsteinMetric isKahler_gaussianTorusKahlerForm h₁ hI₁ 0 ∧
        IsHermitianEinsteinMetric isKahler_gaussianTorusKahlerForm h₂ hI₂ 0 ∧
        ∀ c : ℝ, 0 < c → ¬ ∀ x u w, h₂.inner x u w = c * h₁.inner x u w := by
  let B₁ := diagFin2Form 1 1 zero_le_one zero_le_one
  let B₂ := diagFin2Form 1 2 zero_le_one (by norm_num)
  have hsymm₁ := diagFin2Form_symm (a := 1) (b := 1) zero_le_one zero_le_one
  have hsymm₂ := diagFin2Form_symm (a := 1) (b := 2) zero_le_one (by norm_num)
  have hpos₁ : ∀ u, u ≠ 0 → 0 < B₁ u u := fun _ hu ↦ diagFin2Form_pos zero_lt_one zero_lt_one hu
  have hpos₂ : ∀ u, u ≠ 0 → 0 < B₂ u u := fun _ hu ↦ diagFin2Form_pos zero_lt_one zero_lt_two hu
  have hI₁ := diagFin2Form_I_inv (a := 1) (b := 1) zero_le_one zero_le_one
  have hI₂ := diagFin2Form_I_inv (a := 1) (b := 2) zero_le_one (by norm_num)
  let h₁ := trivialConstMetric (E := ℂ) (M := GaussianComplexTorus) B₁ hsymm₁ hpos₁
  let h₂ := trivialConstMetric (E := ℂ) (M := GaussianComplexTorus) B₂ hsymm₂ hpos₂
  have hI₁' : ∀ x (u w : Fin 2 → ℂ), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w :=
    fun _ ↦ hI₁
  have hI₂' : ∀ x (u w : Fin 2 → ℂ), h₂.inner x (Complex.I • u) (Complex.I • w) = h₂.inner x u w :=
    fun _ ↦ hI₂
  constructor
  · intro hst
    obtain ⟨hW, hnorm_zero⟩ := isWeaklyHolomorphicSubbundle_fin2FirstProj
    have hChern := isBundleChernConnection_trivial (E := ℂ) (M := GaussianComplexTorus)
      B₁ hsymm₁ hpos₁ hI₁
    have hlt := isKahlerSlopeStable_iff.mp hst h₁ hI₁' (CovariantDerivative.trivial (Fin 2 → ℂ))
      hChern ∅ (fun _ ↦ fin2FirstProj) 1 hW
    have hsub0 : kahlerSubbundleSlope isKahler_gaussianTorusKahlerForm h₁ hI₁'
        (CovariantDerivative.trivial (Fin 2 → ℂ)) ∅ (fun _ ↦ fin2FirstProj) 1 = 0 :=
      kahlerSubbundleSlope_eq_zero_of_curv_eq_zero isKahler_gaussianTorusKahlerForm h₁ hI₁'
        (CovariantDerivative.trivial (Fin 2 → ℂ)) ∅ (fun _ ↦ fin2FirstProj) 1
        (kahlerCurvatureEnd_trivial_eq_zero isKahler_gaussianTorusKahlerForm) hnorm_zero
    have hbun0 : kahlerBundleSlope isKahler_gaussianTorusKahlerForm
        (CovariantDerivative.trivial (Fin 2 → ℂ)) = 0 :=
      kahlerBundleSlope_eq_zero_of_curv_eq_zero isKahler_gaussianTorusKahlerForm
        (CovariantDerivative.trivial (Fin 2 → ℂ))
        (kahlerCurvatureEnd_trivial_eq_zero isKahler_gaussianTorusKahlerForm)
    rw [hsub0, hbun0] at hlt; exact lt_irrefl 0 hlt
  · refine ⟨h₁, h₂, hI₁', hI₂',
      trivialConstMetric_isHermitianEinsteinMetric_zero isKahler_gaussianTorusKahlerForm
        B₁ hsymm₁ hpos₁ hI₁,
      trivialConstMetric_isHermitianEinsteinMetric_zero isKahler_gaussianTorusKahlerForm
        B₂ hsymm₂ hpos₂ hI₂, fun c _ hsc ↦ ?_⟩
    have h0 : B₂ ![1, 0] ![1, 0] = c * B₁ ![1, 0] ![1, 0] := hsc 0 ![1, 0] ![1, 0]
    have h1 : B₂ ![0, 1] ![0, 1] = c * B₁ ![0, 1] ![0, 1] := hsc 0 ![0, 1] ![0, 1]
    simp [B₁, B₂, diagFin2Form_apply] at h0 h1; linarith


end TauCeti
end
