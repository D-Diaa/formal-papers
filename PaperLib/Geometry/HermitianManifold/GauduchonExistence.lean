/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.HermitianManifold.GauduchonDDbar
public import PaperLib.Geometry.Riemannian.EllipticDriftRegularity

import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ConnectedComponents

/-!
# Gauduchon's Conformal Metric Theorem

Unconditional proof of Gauduchon's Conformal Metric Theorem under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), constructing a smooth positive conformal factor `exp(u)` making
`exp(u) • σ` Gauduchon (`d d^c ((exp(u) • σ)^{n-1}) = 0`) on any compact Hausdorff complex
manifold `(M, σ)` and proving uniqueness of the exponent `u` up to an additive real constant on
connected components when `2 ≤ n`.

1. **Fredholm–Sobolev bridge**: `HermitianManifold.gauduchonDirichletDriftForm` pairs the
   Dirichlet energy with the Gauduchon torsion drift `V = -2 • gauduchonDrift hσ` on
   `SobolevH1 𝓘(ℝ, E) M`, matching the top-form pairing of `i ∂ ∂̄ φ ∧ σ^m`
   (`HermitianManifold.gauduchonDirichletDriftForm_ofSmooth`) and identifying the smooth adjoint
   kernel with `ker (realDDcWedge E (σ.wedgePow m))`
   (`HermitianManifold.mem_ker_flip_gauduchonDirichletDriftForm_iff`).
2. **Connected density theorem**: `HermitianManifold.exists_smooth_gauduchon_density_connected` and
   `HermitianManifold.unique_smooth_gauduchon_density_connected` show that on a connected compact
   Hausdorff complex manifold of dimension `m + 1`, the adjoint kernel is 1-dimensional and spanned
   by an everywhere strictly positive smooth function `f₀` solving `d d^c (f₀ σ^m) = 0`, using
   Gårding–Fredholm index zero, elliptic regularity, bump-function separation, and the `C²` drift
   strong minimum principle.
3. **Conformal Gauduchon theorems**:
   `HermitianManifold.gauduchon_conformal_form_exists_of_finrank_eq_zero`,
   `HermitianManifold.gauduchon_conformal_form_exists_connected`,
   `HermitianManifold.conformal_gauduchon_unique_of_connected`, and
   `HermitianManifold.exists_conformal_gauduchon_of_compact` for arbitrary compact Hausdorff complex
   manifolds (including disconnected, empty, and `n = 0, 1` cases).
-/

public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Module Set TauCeti TauCeti.Manifold
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology
open scoped TauCeti.ComplexManifold

open SmoothAlmostComplexStructure

namespace HermitianManifold

/-! ### 1. Fredholm–Sobolev Bridge for the Gauduchon Operator -/

section FredholmBridge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] [CompactSpace M] in
private abbrev hermRiem {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

omit [FiniteDimensional ℂ E] [CompactSpace M] in
private abbrev hermContinuous [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] :
    IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)

omit [CompactSpace M] in
private lemma contMDiff_gauduchonDriftNegTwo
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (T% (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact contMDiff_const.smul_section (contMDiff_gauduchonDrift hσ)

/-- The canonical Gauduchon elliptic bilinear form `D + driftFormH1 (-2 • V_σ)` on `H¹(M)`
equipped with the Hermitian Riemannian metric `g_σ(u, v) = σ(u, J_M v)`. -/
def gauduchonDirichletDriftForm [MeasurableSpace M] [BorelSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    SobolevH1 𝓘(ℝ, E) M →L[ℝ] SobolevH1 𝓘(ℝ, E) M →L[ℝ] ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  SobolevH1.dirichletForm (I := 𝓘(ℝ, E)) (M := M) +
    Manifold.driftFormH1 𝓘(ℝ, E) M (fun x ↦ (-2 : ℝ) • gauduchonDrift hσ x)

/-- Definitional formula for `HermitianManifold.gauduchonDirichletDriftForm`. -/
theorem gauduchonDirichletDriftForm_def [MeasurableSpace M] [BorelSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    gauduchonDirichletDriftForm hσ =
      SobolevH1.dirichletForm (I := 𝓘(ℝ, E)) (M := M) +
        Manifold.driftFormH1 𝓘(ℝ, E) M (fun x ↦ (-2 : ℝ) • gauduchonDrift hσ x) := by
  rw [gauduchonDirichletDriftForm]

omit [CompactSpace M] in
private lemma topFormRatio_funSMulₗ_cast
    [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] {m : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * (m + 1))))
    (ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m)) (x : M) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    topFormRatio o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.funSMulₗ ψ Ω)).1 x =
      ψ x * topFormRatio o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) Ω).1 x := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := o.fact_finrank_tangentSpace x
  let b₀ : OrthonormalBasis (Fin (2 * (m + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)).reindex
      (finCongr (o.fact_finrank_tangentSpace x).out)
  have hne : Nonempty (Fin (2 * (m + 1))) := ⟨⟨0, by omega⟩⟩
  let c₀ := b₀.adjustToOrientation (o.orientationAt x)
  have hc₀ : c₀.toBasis.orientation = o.orientationAt x :=
    b₀.orientation_adjustToOrientation (o.orientationAt x)
  rw [topFormRatio_eq_apply_of_orthonormal o _ x c₀ hc₀,
    topFormRatio_eq_apply_of_orthonormal o _ x c₀ hc₀,
    SmoothForm.cast_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, SmoothForm.cast_apply]

/-- **Gauduchon–Fredholm bilinear form bridge**: on smooth functions `φ, ψ`,
`gauduchonDirichletDriftForm hσ (ofSmooth φ) (ofSmooth ψ)` equals
`(-2 / m!) * ∫_M ψ (i∂∂̄ φ ∧ σ^m)`. -/
theorem gauduchonDirichletDriftForm_ofSmooth [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
    gauduchonDirichletDriftForm hσ (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth ψ) =
      (-2 / (m.factorial : ℝ)) *
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * m = 2 * (m + 1))
            (SmoothForm.funSMulₗ ψ (SmoothForm.wedge (realIDelDelBar E φ) (σ.wedgePow m)))).1 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  let Ω := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
    (SmoothForm.funSMulₗ ψ (SmoothForm.wedge (realIDelDelBar E φ) (σ.wedgePow m)))
  have hV_cont : Continuous (T% (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x)) :=
    (contMDiff_gauduchonDriftNegTwo hσ).continuous
  rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
    SobolevH1.dirichletForm_ofSmooth, Manifold.driftFormH1_ofSmooth hV_cont]
  have hgreen := integral_mul_laplaceBeltrami (I := 𝓘(ℝ, E)) (ψ.contMDiff.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (φ.contMDiff.of_le (by simp))
  have hdir : (∫ x, ⟪mgradient 𝓘(ℝ, E) φ x, mgradient 𝓘(ℝ, E) ψ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M) =
      ∫ x, ψ x * (-laplaceBeltrami 𝓘(ℝ, E) φ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _),
      neg_eq_iff_eq_neg.mp hgreen.symm, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have htop : integralTopForm o Ω.1 =
      ∫ x, topFormRatio o Ω.1 x ∂riemannianVolume 𝓘(ℝ, E) M :=
    integralTopForm_eq_integral_topFormRatio o (Ω.isSmoothForm.of_le bot_le)
  have hpt : ∀ x : M,
      (-2 / (m.factorial : ℝ)) * topFormRatio o Ω.1 x =
        ψ x * (-laplaceBeltrami 𝓘(ℝ, E) φ x) +
          mvfderiv 𝓘(ℝ, E) φ x ((-2 : ℝ) • gauduchonDrift hσ x) * ψ x := fun x ↦ by
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [topFormRatio_funSMulₗ_cast o ψ _, topFormRatio_realIDelDelBar_wedge_eq hm hσ φ x]
    rw [map_smul, smul_eq_mul]
    field_simp [hfac]; ring
  rw [htop, ← integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint1 : Integrable (fun x ↦ ψ x * (-laplaceBeltrami 𝓘(ℝ, E) φ x))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((map_continuous ψ).mul
      (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).neg).integrable_of_compactSpace
  have hint2 : Integrable (fun x ↦ mvfderiv 𝓘(ℝ, E) φ x ((-2 : ℝ) • gauduchonDrift hσ x) * ψ x)
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (((φ.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hV_cont).mul
      (map_continuous ψ)).integrable_of_compactSpace
  rw [integral_add hint1 hint2, hdir]

/-- A smooth function `f` lies in the adjoint kernel of `gauduchonDirichletDriftForm hσ`
if and only if `realDDcWedge E (σ.wedgePow m) f = 0`. -/
theorem mem_ker_flip_gauduchonDirichletDriftForm_iff [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    SobolevH1.ofSmooth f ∈ (gauduchonDirichletDriftForm hσ).flip.ker ↔
      realDDcWedge E (σ.wedgePow m) f = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  dsimp only
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  rw [realDDcWedge_wedgePow_eq_zero_iff_forall_integral hm o hσ f]
  have hker : SobolevH1.ofSmooth f ∈ (gauduchonDirichletDriftForm hσ).flip.ker ↔
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        gauduchonDirichletDriftForm hσ (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth f) = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h φ
      have h' := DFunLike.congr_fun h (SobolevH1.ofSmooth φ)
      simpa [ContinuousLinearMap.flip_apply] using h'
    · intro h
      ext w
      change gauduchonDirichletDriftForm hσ w (SobolevH1.ofSmooth f) = 0
      refine SobolevH1.induction_on w
        (isClosed_eq ((gauduchonDirichletDriftForm hσ).flip (SobolevH1.ofSmooth f)).continuous
          continuous_const) h
  rw [hker]
  refine forall_congr' fun φ ↦ ?_
  rw [gauduchonDirichletDriftForm_ofSmooth hm hσ φ f]
  have hc : (-2 / (m.factorial : ℝ)) ≠ 0 :=
    div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  dsimp only [o]
  simp [hc]

end FredholmBridge

/-! ### 2. Smooth Drift Strong Minimum Principle and Connected Gauduchon Density -/

section SmoothDriftSMP

open scoped Matrix

private def modelToEuc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma modelToEuc_symm_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (i : Fin (Module.finrank ℝ E)) :
    (modelToEuc E).symm (EuclideanSpace.single i 1) = Module.finBasis ℝ E i := by
  have h1 : modelToEuc E (Module.finBasis ℝ E i) = EuclideanSpace.single i 1 := by
    rw [← EuclideanSpace.basisFun_apply]
    simp [modelToEuc]
  simpa only [(modelToEuc E).symm_apply_apply] using (congrArg (modelToEuc E).symm h1).symm

private lemma exists_pos_quad_lower_bound_on_compact {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKne : K.Nonempty)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcont : ∀ i j, ContinuousOn (fun z ↦ a z i j) K) (hpos : ∀ z ∈ K, (a z).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ := by
  let q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ (WithLp.ofLp p.2) ⬝ᵥ (a p.1 *ᵥ WithLp.ofLp p.2)
  have hq_cont : ContinuousOn q (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
    have heq : q = fun p ↦ ∑ i, ∑ j, p.2 i * (a p.1 i j * p.2 j) := by
      funext p
      simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hcoord (k : ι) : ContinuousOn
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 k)
        (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
      ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn
    have ha_ij : ContinuousOn
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a p.1 i j)
        (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
      (hcont i j).comp continuousOn_fst fun _ hp ↦ hp.1
    exact (hcoord i).mul (ha_ij.mul (hcoord j))
  have hcomp : IsCompact (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
    hK.prod (isCompact_sphere 0 1)
  have hne : (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty :=
    hKne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨⟨z₀, ξ₀⟩, hmem₀, hmin⟩ := hcomp.exists_isMinOn hne hq_cont
  have hlam_pos : 0 < q (z₀, ξ₀) := by
    have hξ₀_ne : (WithLp.ofLp ξ₀ : ι → ℝ) ≠ 0 := fun h0 ↦ by
      have hnorm : ‖ξ₀‖ = 1 := by simpa using hmem₀.2
      have hξ0 : ξ₀ = 0 := WithLp.ofLp_injective 2 h0
      rw [hξ0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp (hpos z₀ hmem₀.1)).2 hξ₀_ne
    simpa only [q, star_trivial] using hpd
  refine ⟨q (z₀, ξ₀), hlam_pos, fun z hz ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let u : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hlam_le : q (z₀, ξ₀) ≤ q (z, u) := hmin ⟨hz, hu_mem⟩
    have hscale : q (z, ξ) = ‖ξ‖ ^ 2 * q (z, u) := by
      have hξu : ξ = ‖ξ‖ • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      dsimp only [q]
      conv_lhs => rw [hξu]
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [Matrix.toQuadraticForm'_apply]
    change q (z₀, ξ₀) * ‖ξ‖ ^ 2 ≤ q (z, ξ)
    rw [hscale]
    nlinarith [sq_nonneg ‖ξ‖]

section ChartNondiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_chartLocalFrame_coord (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f y) (k : Fin (Module.finrank ℝ E)) :
    mvfderiv I f y (Riemannian.Tensor.chartLocalFrame (I := I) α k y) =
      fderiv ℝ (f ∘ (extChartAt I α).symm ∘ (modelToEuc E).symm)
        (modelToEuc E (extChartAt I α y)) (EuclideanSpace.single k 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [Riemannian.Tensor.mvfderiv_chartLocalFrame α hy hf]
  have hsymm_eq : (modelToEuc E).symm (modelToEuc E (extChartAt I α y)) = extChartAt I α y :=
    (modelToEuc E).symm_apply_apply _
  have hdiff_ext : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm)
      ((modelToEuc E).symm (modelToEuc E (extChartAt I α y))) := by
    rw [hsymm_eq]
    have hmem : extChartAt I α y ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by rwa [extChartAt_source])
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α y) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hmem
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hy' : (extChartAt I α).symm (extChartAt I α y) = y :=
      (extChartAt I α).left_inv (by rwa [extChartAt_source])
    exact mdifferentiableAt_iff_differentiableAt.mp ((hy'.symm ▸ hf).comp _ hsymm)
  have hcomp := (hdiff_ext.hasFDerivAt.comp (modelToEuc E (extChartAt I α y))
    (modelToEuc E).symm.hasFDerivAt).fderiv
  rw [hsymm_eq] at hcomp
  change fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α y) (Module.finBasis ℝ E k) = _
  rw [← Function.comp_assoc, hcomp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, modelToEuc_symm_single]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma localFrameCoeff_mgradient (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (k : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (mgradient I f y) =
      ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) α y k j *
        mvfderiv I f y (Riemannian.Tensor.chartLocalFrame (I := I) α j y) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hexp := (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := I) α hy
    (mgradient I f y)).1
  conv_lhs => rw [← hexp]
  rw [map_sum]
  have hcoeff (j : Fin (Module.finrank ℝ E)) :
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (inner ℝ (Riemannian.Tensor.chartDualFrame (I := I) α j y) (mgradient I f y) •
          Riemannian.Tensor.chartLocalFrame (I := I) α j y) =
      if k = j then inner ℝ (Riemannian.Tensor.chartDualFrame (I := I) α j y) (mgradient I f y)
      else 0 := by
    rw [map_smul, Riemannian.Tensor.chartLocalFrame_def, localFrameCoeff_localFrame
      (Module.finBasis ℝ E) hy_base, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, mul_one]
    · simp only [hkj, ↓reduceIte, mul_zero]
  simp_rw [hcoeff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Riemannian.Tensor.chartDualFrame_apply, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

private def cTarget (α : M) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  (modelToEuc E).symm ⁻¹' (extChartAt I α).target

private def cInv (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : M :=
  (extChartAt I α).symm ((modelToEuc E).symm z)

private def cFwd (α : M) (y : M) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  modelToEuc E (extChartAt I α y)

private def cRho (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  chartVolumeDensity (I := I) α (cInv (I := I) α z)

private def cGInv (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Riemannian.Tensor.chartInvGramMatrix (I := I) α (cInv (I := I) α z)

private def cDivA (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  cRho (I := I) α z • cGInv (I := I) α z

private def cDrift0 (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ∑ j, ((cRho (I := I) α z)⁻¹ * ∑ k, fderiv ℝ (fun w ↦ cDivA (I := I) α w k j) z
    (EuclideanSpace.single k 1)) • EuclideanSpace.single j 1

private def cDriftX (α : M) (X : Π x : M, TangentSpace I x)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  modelToEuc E (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I α).symm X ((modelToEuc E).symm z))

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma cInv_contMDiffOn (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ (cInv (I := I) α)
      (cTarget (I := I) α) :=
  (contMDiffOn_extChartAt_symm α).comp (modelToEuc E).symm.contDiff.contMDiff.contMDiffOn
    fun _ hz ↦ hz

omit [I.Boundaryless] in
private lemma cRho_contDiffOn (α : M) :
    ContDiffOn ℝ ∞ (cRho (I := I) α) (cTarget (I := I) α) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine contMDiffOn_iff_contDiffOn.1 ?_
  exact (contMDiffOn_chartVolumeDensity (I := I) α).comp (cInv_contMDiffOn α) fun z hz ↦ by
    have hmem : cInv (I := I) α z ∈ (extChartAt I α).source := (extChartAt I α).map_target hz
    simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hmem

omit [I.Boundaryless] in
private lemma cGInv_contDiffOn (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z ↦ cGInv (I := I) α z i j) (cTarget (I := I) α) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine contMDiffOn_iff_contDiffOn.1 ?_
  exact (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) α i j).comp
    (cInv_contMDiffOn α) fun z hz ↦ by
      have hmem : cInv (I := I) α z ∈ (extChartAt I α).source := (extChartAt I α).map_target hz
      simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        hmem

private lemma cDrift0_continuousOn (α : M) :
    ContinuousOn (cDrift0 (I := I) α) (cTarget (I := I) α) := by
  have hopen : IsOpen (cTarget (I := I) α) :=
    (isOpen_extChartAt_target α).preimage (modelToEuc E).symm.continuous
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hρ_pos : ∀ z ∈ cTarget (I := I) α, 0 < cRho (I := I) α z := fun z hz ↦
    chartVolumeDensity_pos α (by
      dsimp only [cInv]
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I α).map_target hz)
  have hinv : ContinuousOn (fun z ↦ (cRho (I := I) α z)⁻¹) (cTarget (I := I) α) :=
    (cRho_contDiffOn α).continuousOn.inv₀ fun z hz ↦ (hρ_pos z hz).ne'
  have hsum : ContinuousOn (fun z ↦ ∑ k, fderiv ℝ (fun w ↦ cDivA (I := I) α w k j) z
      (EuclideanSpace.single k 1)) (cTarget (I := I) α) := by
    refine continuousOn_finsetSum _ fun k _ ↦ ?_
    have hd : ContDiffOn ℝ 1 (fun w ↦ cDivA (I := I) α w k j) (cTarget (I := I) α) :=
      ((cRho_contDiffOn α).mul (cGInv_contDiffOn α k j)).of_le (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp_continuousOn
      (hd.continuousOn_fderiv_of_isOpen hopen le_rfl))
  exact (hinv.mul hsum).smul continuousOn_const

private lemma laplaceBeltrami_and_mvfderiv_inChart (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ cTarget (I := I) α)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (X : Π x : M, TangentSpace I x) :
    let u := f ∘ cInv (I := I) α
    laplaceBeltrami I f (cInv (I := I) α z) +
        mvfderiv I f (cInv (I := I) α z) (X (cInv (I := I) α z)) =
      ∑ k, ∑ j, cGInv (I := I) α z k j * fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u z (cDrift0 (I := I) α z + cDriftX (I := I) α X z) := by
  intro u
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hopen : IsOpen (cTarget (I := I) α) :=
    (isOpen_extChartAt_target α).preimage (modelToEuc E).symm.continuous
  have hy_ext : cInv (I := I) α z ∈ (extChartAt I α).source := (extChartAt I α).map_target hz
  have hy_src : cInv (I := I) α z ∈ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hy_base : cInv (I := I) α z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy_src
  have hfwd : cFwd (I := I) α (cInv (I := I) α z) = z := by
    dsimp only [cFwd, cInv]; rw [(extChartAt I α).right_inv hz, (modelToEuc E).apply_symm_apply]
  have hu_c2 : ContDiffAt ℝ 2 u z :=
    contMDiffAt_iff_contDiffAt.mp <| (hf.contMDiffAt).comp z
      (((cInv_contMDiffOn α).of_le (by simp)).contMDiffAt (hopen.mem_nhds hz))
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha_diff (k j : Fin (Module.finrank ℝ E)) :
      DifferentiableAt ℝ (fun w ↦ cDivA (I := I) α w k j) z :=
    (((cRho_contDiffOn α).mul (cGInv_contDiffOn α k j)).contDiffAt
      (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hgrad_c1 : ContMDiffAt I I.tangent 1 (fun x ↦ TotalSpace.mk' E x (mgradient I f x))
      (cInv (I := I) α z) :=
    contMDiffAt_mgradient (I := I) (f := f) (x := cInv (I := I) α z) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf.contMDiffAt)
  have hlap : cRho (I := I) α z * laplaceBeltrami I f (cInv (I := I) α z) =
      ∑ k, ∑ j, (fderiv ℝ (fun w ↦ cDivA (I := I) α w k j) z (EuclideanSpace.single k 1) *
          fderiv ℝ u z (EuclideanSpace.single j 1) +
        cDivA (I := I) α z k j * fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) := by
    have hρ_def : cRho (I := I) α z = chartVolumeDensity (I := I) α (cInv (I := I) α z) := rfl
    rw [hρ_def, laplaceBeltrami_def, chartVolumeDensity_mul_divergence α hy_base
      (hgrad_c1.mdifferentiableAt one_ne_zero)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let φ_k : M → ℝ := fun x ↦ chartVolumeDensity (I := I) α x *
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k x
        (mgradient I f x)
    let ψ_k : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun w ↦
      ∑ j, cDivA (I := I) α w k j * fderiv ℝ u w (EuclideanSpace.single j 1)
    have hψ_ev : φ_k =ᶠ[𝓝 (cInv (I := I) α z)] ψ_k ∘ cFwd (I := I) α := by
      have hsrc_ev : ∀ᶠ x in 𝓝 (cInv (I := I) α z), x ∈ (chartAt H α).source :=
        (chartAt H α).open_source.mem_nhds hy_src
      filter_upwards [hsrc_ev] with x hx
      dsimp only [φ_k, ψ_k, Function.comp_apply]
      rw [localFrameCoeff_mgradient α hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mvfderiv_chartLocalFrame_coord α hx (hf.mdifferentiable (by simp) x)]
      have hcf : cInv (I := I) α (cFwd (I := I) α x) = x := by
        dsimp only [cInv, cFwd]
        rw [(modelToEuc E).symm_apply_apply, (extChartAt I α).left_inv
          (by rwa [extChartAt_source])]
      dsimp only [cDivA, cRho, cGInv]
      rw [hcf, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    have hd_j (j : Fin (Module.finrank ℝ E)) :
        DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      hdu_diff.clm_apply (differentiableAt_const _)
    have hd_prod (j : Fin (Module.finrank ℝ E)) :
        DifferentiableAt ℝ (fun w ↦ cDivA (I := I) α w k j *
          fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      (ha_diff k j).mul (hd_j j)
    have hψ_diff : DifferentiableAt ℝ ψ_k z := DifferentiableAt.fun_sum fun j _ ↦ hd_prod j
    have hfwd_cont : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
        (cFwd (I := I) α) (cInv (I := I) α z) :=
      (modelToEuc E).contDiff.contMDiff.contMDiffAt.comp (cInv (I := I) α z)
        ((contMDiffOn_extChartAt (I := I) (x := α)).contMDiffAt
          ((chartAt H α).open_source.mem_nhds hy_src))
    have hψ_comp_mdiff : MDifferentiableAt I 𝓘(ℝ) (ψ_k ∘ cFwd (I := I) α)
        (cInv (I := I) α z) :=
      ((hfwd ▸ hψ_diff.mdifferentiableAt).comp (cInv (I := I) α z)
        (hfwd_cont.mdifferentiableAt (by simp)))
    rw [hψ_ev.mvfderiv_eq, mvfderiv_chartLocalFrame_coord α hy_src hψ_comp_mdiff k,
      show (modelToEuc E) (extChartAt I α (cInv (I := I) α z)) = z from hfwd]
    have hcomp_ev : (ψ_k ∘ cFwd (I := I) α) ∘ cInv (I := I) α =ᶠ[𝓝 z] ψ_k := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      dsimp only [Function.comp_apply, cFwd, cInv]
      rw [(extChartAt I α).right_inv hw, (modelToEuc E).apply_symm_apply]
    have hfn_eq : (ψ_k ∘ cFwd (I := I) α) ∘ (extChartAt I α).symm ∘ (modelToEuc E).symm =
        (ψ_k ∘ cFwd (I := I) α) ∘ cInv (I := I) α := rfl
    rw [hfn_eq, hcomp_ev.fderiv_eq]
    change fderiv ℝ (fun w ↦ ∑ j, cDivA (I := I) α w k j * fderiv ℝ u w (EuclideanSpace.single j 1))
      z (EuclideanSpace.single k 1) = _
    rw [fderiv_fun_sum fun j _ ↦ hd_prod j, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul (ha_diff k j) (hd_j j), add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_clm_apply_const_apply hdu_diff]
    ring
  have hρ_pos : 0 < cRho (I := I) α z := chartVolumeDensity_pos α hy_base
  have hlap' : laplaceBeltrami I f (cInv (I := I) α z) =
      ∑ k, ∑ j, cGInv (I := I) α z k j * fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u z (cDrift0 (I := I) α z) := by
    rw [← mul_left_cancel_iff_of_pos hρ_pos, hlap]
    have hdrift : cRho (I := I) α z * fderiv ℝ u z (cDrift0 (I := I) α z) =
        ∑ j, (∑ k, fderiv ℝ (fun w ↦ cDivA (I := I) α w k j) z (EuclideanSpace.single k 1)) *
          fderiv ℝ u z (EuclideanSpace.single j 1) := by
      dsimp only [cDrift0]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      field_simp [hρ_pos.ne']
    rw [mul_add, hdrift, Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib]
    conv_rhs => rw [add_comm]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cDivA]; rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hmvf : mvfderiv I f (cInv (I := I) α z) (X (cInv (I := I) α z)) =
      fderiv ℝ u z (cDriftX (I := I) α X z) := by
    have hmv := TauCeti.fderivWithin_chart_apply_mpullbackWithin (I := I) (p := f) (U := X) hz
    rw [I.range_eq_univ, fderivWithin_univ, VectorField.mpullbackWithin_univ] at hmv
    have hwc : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm) ((modelToEuc E).symm z) :=
      ((contMDiffOn_iff_contDiffOn.1 ((hf.of_le (by simp)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm α))).contDiffAt
          ((isOpen_extChartAt_target α).mem_nhds hz)).differentiableAt one_ne_zero
    have hcomp := (hwc.hasFDerivAt.comp z (modelToEuc E).symm.hasFDerivAt).fderiv
    have hvp : (modelToEuc E).symm (cDriftX (I := I) α X z) =
        VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I α).symm X ((modelToEuc E).symm z) :=
      (modelToEuc E).symm_apply_apply _
    change _ = fderiv ℝ ((f ∘ (extChartAt I α).symm) ∘ (modelToEuc E).symm) z
      (cDriftX (I := I) α X z)
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hvp]
    exact hmv.symm
  rw [hlap', hmvf, map_add, add_assoc]

private lemma eq_zero_of_laplaceBeltrami_add_mvfderiv_le_of_nonneg
    [ConnectedSpace M] (hdim : 0 < Module.finrank ℝ E)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hnn : ∀ x : M, 0 ≤ u x)
    (hineq : ∀ x : M, laplaceBeltrami I u x + mvfderiv I u x (X x) ≤ c₀ * u x)
    (hx₀ : ∃ x₀ : M, u x₀ = 0) : ∀ x : M, u x = 0 := by
  let _ : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hdim⟩⟩
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let S : Set M := {x : M | u x = 0}
  have hS_closed : IsClosed S := isClosed_eq hu.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hup : u p = 0 := hp
    let z₀ := cFwd (I := I) p p
    have hopen : IsOpen (cTarget (I := I) p) :=
      (isOpen_extChartAt_target p).preimage (modelToEuc E).symm.continuous
    have hz₀_t : z₀ ∈ cTarget (I := I) p := by
      dsimp only [cTarget, z₀, cFwd]
      rw [mem_preimage, (modelToEuc E).symm_apply_apply]
      exact mem_extChartAt_target p
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀_t
    let K := Metric.closedBall z₀ (r / 2)
    let U := Metric.ball z₀ (r / 2)
    have hK_sub : K ⊆ cTarget (I := I) p :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball_sub
    have hU_sub : U ⊆ cTarget (I := I) p := Metric.ball_subset_closedBall.trans hK_sub
    have hK_cpt : IsCompact K := isCompact_closedBall z₀ (r / 2)
    have hK_ne : K.Nonempty := ⟨z₀, Metric.mem_closedBall_self (half_pos hr).le⟩
    have hg_pd : ∀ z ∈ cTarget (I := I) p, (cGInv (I := I) p z).PosDef := fun z hz ↦ by
      have hbase : cInv (I := I) p z ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
        dsimp only [cInv]
        simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (extChartAt I p).map_target hz
      dsimp only [cGInv]
      rw [Riemannian.Tensor.chartInvGramMatrix_def]
      exact (Riemannian.Tensor.posDef_chartGramMatrix p hbase).inv
    obtain ⟨lam, hlam, hlam_le⟩ := exists_pos_quad_lower_bound_on_compact hK_cpt hK_ne
      (fun i j ↦ (cGInv_contDiffOn p i j).continuousOn.mono hK_sub)
      (fun z hz ↦ hg_pd z (hK_sub hz))
    have hbX_cont : ContinuousOn (cDriftX (I := I) p X) (cTarget (I := I) p) := by
      have hpull := (hX.contMDiffOn (s := Set.univ)).contDiffOn_mpullback_extChartAt_symm
        (n := (∞ : ℕ∞ω)) (x := p) (by simp)
      rw [preimage_univ, inter_univ, (isOpen_extChartAt_target p).interior_eq] at hpull
      exact (modelToEuc E).continuous.comp_continuousOn
        (hpull.continuousOn.comp (modelToEuc E).symm.continuous.continuousOn fun _ hz ↦ hz)
    let b := fun z ↦ cDrift0 (I := I) p z + cDriftX (I := I) p X z
    have hb_cont : ContinuousOn b (cTarget (I := I) p) := (cDrift0_continuousOn p).add hbX_cont
    have htr_cont : ContinuousOn (fun z ↦ (cGInv (I := I) p z).trace) (cTarget (I := I) p) := by
      have hfun : (fun z ↦ (cGInv (I := I) p z).trace) =
          fun z ↦ ∑ i, cGInv (I := I) p z i i := rfl
      rw [hfun]
      exact continuousOn_finsetSum _ fun i _ ↦ (cGInv_contDiffOn p i i).continuousOn
    let w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := (-u) ∘ cInv (I := I) p
    have hw_c2 : ∀ z ∈ U, ContDiffAt ℝ 2 w z := fun z hz ↦
      contMDiffAt_iff_contDiffAt.mp <| (hu.neg.contMDiffAt).comp z
        (((cInv_contMDiffOn p).of_le (by simp)).contMDiffAt (hopen.mem_nhds (hU_sub hz)))
    have ha_loc : ∀ z ∈ U, ∃ l > 0, ∀ᶠ q in 𝓝 z, ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        l * ‖ξ‖ ^ 2 ≤ (cGInv (I := I) p q).toQuadraticForm' ξ := fun z hz ↦
      ⟨lam, hlam, Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
        fun q hq ξ ↦ hlam_le q (Metric.ball_subset_closedBall hq) ξ⟩
    have htr_bdd : ∀ z ∈ U, (𝓝 z).IsBoundedUnder (· ≤ ·)
        fun q ↦ (cGInv (I := I) p q).trace := fun z hz ↦ by
      refine ⟨(cGInv (I := I) p z).trace + 1, ?_⟩
      have hcat := (htr_cont.continuousAt (hopen.mem_nhds (hU_sub hz))).tendsto
        (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [hcat] with q hq
      rw [Metric.mem_ball, Real.dist_eq] at hq
      linarith [(abs_lt.mp hq).2]
    have hb_bdd : ∀ z ∈ U, (𝓝 z).IsBoundedUnder (· ≤ ·) fun q ↦ ‖b q‖ := fun z hz ↦ by
      refine ⟨‖b z‖ + 1, ?_⟩
      have hcat := ((hb_cont.continuousAt (hopen.mem_nhds (hU_sub hz))).norm).tendsto
        (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [hcat] with q hq
      rw [Metric.mem_ball, Real.dist_eq] at hq
      linarith [(abs_lt.mp hq).2]
    have hsub : ∀ z ∈ U, (fun _ ↦ c₀) z * w z ≤
        ∑ i, ∑ j, cGInv (I := I) p z i j * fderiv ℝ (fderiv ℝ w) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ w z (b z) := fun z hz ↦ by
      have hneg := laplaceBeltrami_and_mvfderiv_inChart p (hU_sub hz) hu.neg X
      dsimp only at hneg
      have hneg_fn : (-u) ∘ cInv (I := I) p = (fun x ↦ -u x) ∘ cInv (I := I) p := rfl
      have hlap_neg := laplaceBeltrami_neg I hu (cInv (I := I) p z)
      have hmv_neg := mvfderiv_neg (I := I) (g := u) (x := cInv (I := I) p z)
      have hineq_y := hineq (cInv (I := I) p z)
      dsimp only [b, w]
      rw [hneg_fn, ← hneg]
      change c₀ * (-u (cInv (I := I) p z)) ≤
        laplaceBeltrami I (-u) (cInv (I := I) p z) +
          mvfderiv I (-u) (cInv (I := I) p z) (X (cInv (I := I) p z))
      rw [hlap_neg, hmv_neg, _root_.neg_apply]
      linarith
    have hwz₀ : w z₀ = 0 := by
      dsimp only [w, Function.comp_apply, z₀, cInv, cFwd]
      rw [Pi.neg_apply, (modelToEuc E).symm_apply_apply,
        (extChartAt I p).left_inv (mem_extChartAt_source p), hup, neg_zero]
    have hw_max : IsMaxOn w U z₀ := fun z _ ↦ by
      rw [hwz₀]
      exact neg_nonpos.mpr (hnn (cInv (I := I) p z))
    have heq_on := TauCeti.PDE.eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
      Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr))
        (convex_ball z₀ (r / 2)).isPreconnected
      hw_c2 ha_loc htr_bdd hb_bdd (fun _ _ ↦ hc₀) (fun _ _ ↦ isBoundedUnder_const)
      hsub (by rw [hwz₀]) hw_max
    let V : Set M := (chartAt H p).source ∩ cFwd (I := I) p ⁻¹' U
    have hV_open : IsOpen V := by
      have hfwd_cont : ContinuousOn (cFwd (I := I) p) (chartAt H p).source :=
        (modelToEuc E).continuous.comp_continuousOn
          (by simpa [extChartAt_source] using continuousOn_extChartAt (I := I) p)
      exact hfwd_cont.isOpen_inter_preimage (chartAt H p).open_source Metric.isOpen_ball
    have hpV : p ∈ V := ⟨mem_chart_source H p, Metric.mem_ball_self (half_pos hr)⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hpV) fun q hq ↦ ?_
    have hwq := heq_on hq.2
    simp only [Function.const_apply, hwz₀, w, Function.comp_apply, Pi.neg_apply, neg_eq_zero] at hwq
    have hc : cInv (I := I) p (cFwd (I := I) p q) = q := by
      dsimp only [cInv, cFwd]
      rw [(modelToEuc E).symm_apply_apply, (extChartAt I p).left_inv
        (by simpa [extChartAt_source] using hq.1)]
    rwa [hc] at hwq
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hx₀
  intro x
  exact Set.eq_univ_iff_forall.mp hS_univ x

end ChartNondiv

end SmoothDriftSMP

section ConnectedDensity

private lemma ofSmooth_injective {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    Function.Injective
      (SobolevH1.ofSmooth : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ → SobolevH1 𝓘(ℝ, E) M) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  dsimp only
  intro f g hfg
  have hae : (f : M → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] (g : M → ℝ) := by
    have ht : SobolevH1.toLp (SobolevH1.ofSmooth f) = SobolevH1.toLp (SobolevH1.ofSmooth g) :=
      congrArg SobolevH1.toLp hfg
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq f, SobolevH1.toLp_ofSmooth_ae_eq g] with x hf hg
    rw [← hf, ← hg, ht]
  exact ContMDiffMap.ext (congrFun (((map_continuous f).ae_eq_iff_eq _
    (map_continuous g)).mp hae))

private lemma exists_smooth_nonneg_bump {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, 0 ≤ g x) ∧ g x₀ = 1 ∧ ∀ x : M, g x ≠ 0 → x ∈ U := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.of_le (m := ∞) (n := ∞) le_rfl
  obtain ⟨ρ, hρ_ball, hρ_sub⟩ := exists_contDiffBump_extChartAt_subset (I := 𝓘(ℝ, E)) hU hx₀
  have htsupp_ball : tsupport (ρ : E → ℝ) ⊆ Metric.closedBall (extChartAt 𝓘(ℝ, E) x₀ x₀) ρ.rOut :=
    closure_minimal (fun y hy ↦ Metric.ball_subset_closedBall
      (ρ.support_eq ▸ Function.mem_support.mpr hy)) Metric.isClosed_closedBall
  obtain ⟨u, hu_smooth, _, hu_supp, hu_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (n := ∞) (c := x₀)
      (ρ.contDiff : ContDiff ℝ ∞ ρ) ρ.hasCompactSupport (htsupp_ball.trans hρ_ball)
  refine ⟨⟨u, hu_smooth⟩, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hxu : x ∈ tsupport u
    · obtain ⟨y, hy, rfl⟩ := hu_supp hxu
      change 0 ≤ u ((extChartAt 𝓘(ℝ, E) x₀).symm y)
      rw [hu_eq y (hρ_ball (htsupp_ball hy))]
      exact ρ.nonneg' y
    · change 0 ≤ u x
      rw [image_eq_zero_of_notMem_tsupport hxu]
  · have heq := hu_eq (extChartAt 𝓘(ℝ, E) x₀ x₀)
      ((extChartAt 𝓘(ℝ, E) x₀).map_source (mem_extChartAt_source x₀))
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀)] at heq
    change u x₀ = 1
    rw [heq, ρ.one_of_mem_closedBall (Metric.mem_closedBall_self ρ.rIn_pos.le)]
  · have hxu : x ∈ tsupport u := subset_tsupport u (by simpa using hx)
    obtain ⟨y, hy, rfl⟩ := hu_supp hxu
    exact hρ_sub (Set.mem_image_of_mem _ (htsupp_ball hy))

private lemma eq_const_of_neg_laplaceBeltrami_add_mvfderiv_le {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hle : let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
      let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ x : M, -laplaceBeltrami 𝓘(ℝ, E) u x +
        mvfderiv 𝓘(ℝ, E) u x ((-2 : ℝ) • gauduchonDrift hσ x) ≤ 0) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨x_max, -, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (map_continuous u).continuousOn
  let h : M → ℝ := fun x ↦ u x_max - u x
  have hh_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 h := (contMDiff_const.sub u.contMDiff).of_le (by simp)
  have hh_nn : ∀ x : M, 0 ≤ h x := fun x ↦ sub_nonneg.mpr (hx_max (Set.mem_univ x))
  have hV_pos : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (T% (fun x : M ↦ -((-2 : ℝ) • gauduchonDrift hσ x))) := by
    have heq : (T% (fun x : M ↦ -((-2 : ℝ) • gauduchonDrift hσ x))) =
        T% (fun x : M ↦ (2 : ℝ) • gauduchonDrift hσ x) := by
      funext x; rw [neg_smul, _root_.neg_neg]
    rw [heq]
    exact contMDiff_const.smul_section (contMDiff_gauduchonDrift hσ)
  have hh_ineq : ∀ x : M, laplaceBeltrami 𝓘(ℝ, E) h x +
      mvfderiv 𝓘(ℝ, E) h x (-((-2 : ℝ) • gauduchonDrift hσ x)) ≤ 0 * h x := fun x ↦ by
    have hcd2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u := u.contMDiff.of_le (by simp)
    have hsub_fn : h = (fun _ : M ↦ u x_max) - ⇑u := rfl
    have hdu : mvfderiv 𝓘(ℝ, E) ((fun _ : M ↦ u x_max) - ⇑u) x = -mvfderiv 𝓘(ℝ, E) u x := by
      have h1 := mvfderiv_sub (I := 𝓘(ℝ, E)) (mdifferentiableAt_const (c := u x_max))
        (hcd2.mdifferentiable (by simp) x)
      rwa [mvfderiv_const (I := 𝓘(ℝ, E)) (x := x) (c := u x_max), zero_sub] at h1
    rw [hsub_fn, laplaceBeltrami_sub 𝓘(ℝ, E) contMDiff_const hcd2,
      laplaceBeltrami_const 𝓘(ℝ, E), zero_sub, hdu, _root_.neg_apply,
      map_neg, _root_.neg_neg]
    linarith [hle x]
  have hdimR : 0 < Module.finrank ℝ E := by rw [finrank_real_of_complex E, hm]; omega
  have hh_zero := eq_zero_of_laplaceBeltrami_add_mvfderiv_le_of_nonneg hdimR
    hV_pos le_rfl hh_cd hh_nn hh_ineq ⟨x_max, sub_self _⟩
  exact ⟨u x_max, fun x ↦ by have hx := hh_zero x; dsimp only [h] at hx; linarith⟩

private lemma finrank_ker_flip_gauduchon_eq_one {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    Module.finrank ℝ (gauduchonDirichletDriftForm hσ).flip.ker = 1 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  dsimp only
  let B := gauduchonDirichletDriftForm hσ
  let V : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ (-2 : ℝ) • gauduchonDrift hσ x
  have hV_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) := contMDiff_gauduchonDriftNegTwo hσ
  have hone_ne : SobolevH1.ofSmooth (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ≠ 0 := fun h0 ↦ by
    have h1 : (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := ofSmooth_injective (by simpa using h0)
    have hx := DFunLike.congr_fun h1 (Classical.arbitrary M); simp at hx
  have hone_mem : SobolevH1.ofSmooth (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ B.ker := by
    rw [LinearMap.mem_ker]; ext v; change B (SobolevH1.ofSmooth 1) v = 0
    refine SobolevH1.induction_on v
      (isClosed_eq (B (SobolevH1.ofSmooth 1)).continuous continuous_const) fun ψ ↦ ?_
    change gauduchonDirichletDriftForm hσ (SobolevH1.ofSmooth 1) (SobolevH1.ofSmooth ψ) = 0
    rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
      SobolevH1.dirichletForm_ofSmooth, Manifold.driftFormH1_ofSmooth hV_cd.continuous]
    have h1_fn : (1 : M → ℝ) = fun _ ↦ 1 := rfl
    have hmg : mgradient 𝓘(ℝ, E) (1 : M → ℝ) = 0 := by rw [h1_fn, mgradient_const]
    have hmv (x : M) : mvfderiv 𝓘(ℝ, E) (1 : M → ℝ) x = 0 := by
      rw [h1_fn]; exact mvfderiv_const (I := 𝓘(ℝ, E)) (x := x) (c := (1 : ℝ))
    simp only [ContMDiffMap.coe_one, hmg, Pi.zero_apply, inner_zero_left, integral_zero, hmv,
      zero_apply, zero_mul, add_zero]
  have hker_sub : B.ker = Submodule.span ℝ
      {SobolevH1.ofSmooth (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)} := by
    refine le_antisymm (fun w hw ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hone_mem))
    have hw_weak : ∀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        SobolevH1.dirichletForm w (SobolevH1.ofSmooth v) +
          Manifold.driftFormH1 𝓘(ℝ, E) M V w (SobolevH1.ofSmooth v) +
          ∫ x, (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x * SobolevH1.toLp w x * v x
            ∂riemannianVolume 𝓘(ℝ, E) M =
          ∫ x, (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x * v x ∂riemannianVolume 𝓘(ℝ, E) M :=
      fun v ↦ by
        have hbw : B w (SobolevH1.ofSmooth v) = 0 :=
          DFunLike.congr_fun (LinearMap.mem_ker.mp hw) (SobolevH1.ofSmooth v)
        dsimp only [B] at hbw
        rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
          show (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x) = V from rfl] at hbw
        simpa using hbw
    obtain ⟨u, hu_eq, hu_pde⟩ := Manifold.exists_smooth_of_weak_divDrift V hV_cd 0 0 w hw_weak
    obtain ⟨c, hc⟩ := eq_const_of_neg_laplaceBeltrami_add_mvfderiv_le hm hσ u fun x ↦ by
      have hpde := hu_pde x
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, add_zero] at hpde; exact hpde.le
    have hu_const : u = c • (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) := by ext x; simp [hc x]
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← hu_eq, hu_const, map_smul]⟩
  obtain ⟨C₀, β, hC₀, hG⟩ :=
    Manifold.exists_garding_dirichletForm_add_driftFormH1 (I := 𝓘(ℝ, E)) (M := M) hV_cd.continuous
  have hG' (w : SobolevH1 𝓘(ℝ, E) M) : C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖SobolevH1.toLp w‖ ^ 2 := by
    dsimp only [B]
    rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
      show (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x) = V from rfl]
    exact hG w
  have hflip := IsCompactOperator.finrank_ker_flip_eq_finrank_ker_of_garding
    (SobolevH1.isCompactOperator_toLp (I := 𝓘(ℝ, E)) (M := M)) hC₀ hG'
  rw [hflip, hker_sub, finrank_span_singleton hone_ne]

private lemma adjoint_ker_no_sign_change {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hflip_span : let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
      let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
      let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
      let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      (gauduchonDirichletDriftForm hσ).flip.ker = Submodule.span ℝ {SobolevH1.ofSmooth f₀}) :
    ¬ ((∃ x₁ : M, 0 < f₀ x₁) ∧ (∃ x₂ : M, f₀ x₂ < 0)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let B := gauduchonDirichletDriftForm hσ
  let V : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ (-2 : ℝ) • gauduchonDrift hσ x
  have hV_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) := contMDiff_gauduchonDriftNegTwo hσ
  rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  obtain ⟨g₁, hg₁_nn, hg₁_x₁, hg₁_supp⟩ :=
    exists_smooth_nonneg_bump (E := E) (isOpen_lt continuous_const (map_continuous f₀)) hx₁
  obtain ⟨g₂, hg₂_nn, hg₂_x₂, hg₂_supp⟩ :=
    exists_smooth_nonneg_bump (E := E) (isOpen_lt (map_continuous f₀) continuous_const) hx₂
  let a₁ : ℝ := ∫ x, g₁ x * f₀ x ∂riemannianVolume 𝓘(ℝ, E) M
  let a₂ : ℝ := ∫ x, g₂ x * (-f₀ x) ∂riemannianVolume 𝓘(ℝ, E) M
  have hc₁ : Continuous (fun x ↦ g₁ x * f₀ x) := (map_continuous g₁).mul (map_continuous f₀)
  have hc₂ : Continuous (fun x ↦ g₂ x * (-f₀ x)) :=
    (map_continuous g₂).mul (map_continuous f₀).neg
  have ha₁_nn (x : M) : 0 ≤ g₁ x * f₀ x := by
    by_cases hg : g₁ x = 0 <;> [simp [hg]; exact mul_nonneg (hg₁_nn x) (hg₁_supp x hg).le]
  have ha₂_nn (x : M) : 0 ≤ g₂ x * (-f₀ x) := by
    by_cases hg : g₂ x = 0
    · simp [hg]
    · exact mul_nonneg (hg₂_nn x) (neg_nonneg.mpr (hg₂_supp x hg).le)
  have ha₁_pos : 0 < a₁ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg ha₁_nn hc₁.integrable_of_compactSpace]
    exact (isOpen_ne_fun hc₁ continuous_const).measure_pos _ ⟨x₁, by simp [hg₁_x₁, hx₁.ne']⟩
  have ha₂_pos : 0 < a₂ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg ha₂_nn hc₂.integrable_of_compactSpace]
    exact (isOpen_ne_fun hc₂ continuous_const).measure_pos _ ⟨x₂, by simp [hg₂_x₂, hx₂.ne]⟩
  let F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := a₂ • g₁ + a₁ • g₂
  have hF_nn (x : M) : 0 ≤ F x :=
    add_nonneg (mul_nonneg ha₂_pos.le (hg₁_nn x)) (mul_nonneg ha₁_pos.le (hg₂_nn x))
  have hF_x₁ : 0 < F x₁ := by
    change 0 < a₂ * g₁ x₁ + a₁ * g₂ x₁; rw [hg₁_x₁, mul_one]
    exact add_pos_of_pos_of_nonneg ha₂_pos (mul_nonneg ha₁_pos.le (hg₂_nn x₁))
  have hF_orth : ∫ x, F x * f₀ x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    have heq : (fun x ↦ F x * f₀ x) = fun x ↦ a₂ * (g₁ x * f₀ x) - a₁ * (g₂ x * (-f₀ x)) := by
      ext x; change (a₂ * g₁ x + a₁ * g₂ x) * f₀ x = _; ring
    rw [heq, integral_sub (hc₁.const_mul a₂).integrable_of_compactSpace
      (hc₂.const_mul a₁).integrable_of_compactSpace, integral_const_mul, integral_const_mul]
    change a₂ * a₁ - a₁ * a₂ = 0; ring
  let FC : C(M, ℝ) := ⟨F, map_continuous F⟩
  let F_lp := ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, E) M) ℝ FC
  let ℓ : StrongDual ℝ (SobolevH1 𝓘(ℝ, E) M) := -((_root_.innerSL ℝ F_lp).comp SobolevH1.toLp)
  have hℓ_apply (v : SobolevH1 𝓘(ℝ, E) M) :
      ℓ v = -∫ x, F x * SobolevH1.toLp v x ∂riemannianVolume 𝓘(ℝ, E) M := by
    dsimp only [ℓ]
    rw [_root_.neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm, MeasureTheory.L2.inner_toLp_continuousMap]
    simp only [FC, ContinuousMap.coe_mk, conj_trivial]
  have hℓ_compat : ∀ w : SobolevH1 𝓘(ℝ, E) M, (∀ v, B v w = 0) → ℓ w = 0 := by
    intro w hw
    have hw_mem : w ∈ B.flip.ker := LinearMap.mem_ker.mpr (by ext v; exact hw v)
    dsimp only at hflip_span
    rw [hflip_span, Submodule.mem_span_singleton] at hw_mem
    obtain ⟨c, rfl⟩ := hw_mem
    rw [map_smul, smul_eq_mul, hℓ_apply]
    have hae : (fun x ↦ F x * SobolevH1.toLp (SobolevH1.ofSmooth f₀) x) =ᵐ[
        riemannianVolume 𝓘(ℝ, E) M] fun x ↦ F x * f₀ x := by
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq f₀] with x hx; rw [hx]
    rw [integral_congr_ae hae, hF_orth, neg_zero, mul_zero]
  obtain ⟨C₀, β, hC₀, hG⟩ :=
    Manifold.exists_garding_dirichletForm_add_driftFormH1 (I := 𝓘(ℝ, E)) (M := M) hV_cd.continuous
  have hG' (w : SobolevH1 𝓘(ℝ, E) M) : C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖SobolevH1.toLp w‖ ^ 2 := by
    dsimp only [B]
    rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
      show (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x) = V from rfl]
    exact hG w
  obtain ⟨u_sol, hu_sol⟩ := (IsCompactOperator.exists_forall_apply_eq_iff_of_garding
    (SobolevH1.isCompactOperator_toLp (I := 𝓘(ℝ, E)) (M := M)) hC₀ hG' ℓ).mpr hℓ_compat
  have hu_weak : ∀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SobolevH1.dirichletForm u_sol (SobolevH1.ofSmooth v) +
        Manifold.driftFormH1 𝓘(ℝ, E) M V u_sol (SobolevH1.ofSmooth v) +
        ∫ x, (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x * SobolevH1.toLp u_sol x * v x
          ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, (-F) x * v x ∂riemannianVolume 𝓘(ℝ, E) M := fun v ↦ by
    have hbu := hu_sol (SobolevH1.ofSmooth v)
    rw [hℓ_apply, ← integral_neg] at hbu
    have hae : (fun x ↦ -(F x * SobolevH1.toLp (SobolevH1.ofSmooth v) x)) =ᵐ[
        riemannianVolume 𝓘(ℝ, E) M] fun x ↦ (-F) x * v x := by
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq v] with x hx
      rw [hx]; change -(F x * v x) = (-F x) * v x; ring
    rw [integral_congr_ae hae] at hbu
    dsimp only [B] at hbu
    rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
      show (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x) = V from rfl] at hbu
    simpa using hbu
  obtain ⟨u, _, hu_pde⟩ := Manifold.exists_smooth_of_weak_divDrift V hV_cd 0 (-F) u_sol hu_weak
  obtain ⟨c, hc⟩ := eq_const_of_neg_laplaceBeltrami_add_mvfderiv_le hm hσ u fun x ↦ by
    have hpde := hu_pde x
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, add_zero,
      ContMDiffMap.coe_neg, Pi.neg_apply] at hpde
    linarith [hF_nn x]
  have hufn : (u : M → ℝ) = fun _ ↦ c := funext hc
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hpde1 := hu_pde x₁
  have hlap0 : laplaceBeltrami 𝓘(ℝ, E) u x₁ = 0 := by rw [hufn, laplaceBeltrami_const]
  have hmv0 : mvfderiv 𝓘(ℝ, E) u x₁ (V x₁) = 0 := by
    rw [hufn, mvfderiv_const (I := 𝓘(ℝ, E)), zero_apply]
  simp only [hlap0, hmv0, neg_zero, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, add_zero,
    ContMDiffMap.coe_neg, Pi.neg_apply, zero_eq_neg] at hpde1
  exact hF_x₁.ne' hpde1

private lemma exists_pos_of_nonneg_nonzero_adjoint_ker {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {f₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hf₁_nn : ∀ x : M, 0 ≤ f₁ x) (hf₁_ne : f₁ ≠ 0)
    (hf₁_pde : let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
      let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ x : M, laplaceBeltrami 𝓘(ℝ, E) f₁ x +
          mvfderiv 𝓘(ℝ, E) f₁ x ((-2 : ℝ) • gauduchonDrift hσ x) =
        -divergence 𝓘(ℝ, E) (fun y : M ↦ (-2 : ℝ) • gauduchonDrift hσ y) x * f₁ x) :
    ∀ x : M, 0 < f₁ x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let V : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ (-2 : ℝ) • gauduchonDrift hσ x
  have hV_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) := contMDiff_gauduchonDriftNegTwo hσ
  have hdiv_cont : Continuous (divergence 𝓘(ℝ, E) V) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (hV_cd.of_le (by simp))).continuous
  obtain ⟨x_div, -, hx_div⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hdiv_cont.abs.continuousOn
  let M₀ : ℝ := |divergence 𝓘(ℝ, E) V x_div|
  intro x; by_contra hle; push Not at hle
  have hf₁_ineq (y : M) : laplaceBeltrami 𝓘(ℝ, E) f₁ y + mvfderiv 𝓘(ℝ, E) f₁ y (V y) ≤
    M₀ * f₁ y := by
    rw [hf₁_pde y]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hx_div (Set.mem_univ y))) (hf₁_nn y)
  have hdimR : 0 < Module.finrank ℝ E := by rw [finrank_real_of_complex E, hm]; omega
  exact hf₁_ne (ContMDiffMap.ext (eq_zero_of_laplaceBeltrami_add_mvfderiv_le_of_nonneg hdimR hV_cd
    (abs_nonneg _) (f₁.contMDiff.of_le (by simp)) hf₁_nn hf₁_ineq ⟨x, le_antisymm hle (hf₁_nn x)⟩))

/-- **Connected Gauduchon density existence theorem**: on a connected compact Hausdorff complex
manifold `(M, σ)` of complex dimension `m + 1`, there exists an everywhere strictly positive smooth
real function `f₀` solving `realDDcWedge E (σ.wedgePow m) f₀ = 0`. -/
theorem exists_smooth_gauduchon_density_connected {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    ∃ f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, 0 < f₀ x) ∧ realDDcWedge E (σ.wedgePow m) f₀ = 0 := by
  classical
  let _ : MeasurableSpace M := borel M; let _ : BorelSpace M := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let B := gauduchonDirichletDriftForm hσ
  let V : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ (-2 : ℝ) • gauduchonDrift hσ x
  have hV_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) := contMDiff_gauduchonDriftNegTwo hσ
  have hflip_rank : Module.finrank ℝ B.flip.ker = 1 := finrank_ker_flip_gauduchon_eq_one hm hσ
  have _ : FiniteDimensional ℝ B.flip.ker :=
    Module.finite_of_finrank_pos (by rw [hflip_rank]; exact one_pos)
  have hnt : Nontrivial B.flip.ker := Module.finrank_pos_iff.mp (by rw [hflip_rank]; exact one_pos)
  obtain ⟨⟨w₀, hw₀_mem⟩, hw₀_sub_ne⟩ := exists_ne (0 : B.flip.ker)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_sub_ne (Subtype.ext h0)
  have hflip_span : B.flip.ker = Submodule.span ℝ {w₀} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem))
    (by rw [finrank_span_singleton hw₀_ne, hflip_rank])).symm
  have hw₀_weak : ∀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SobolevH1.dirichletForm (SobolevH1.ofSmooth v) w₀ +
        Manifold.driftFormH1 𝓘(ℝ, E) M V (SobolevH1.ofSmooth v) w₀ +
        ∫ x, (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x * v x * SobolevH1.toLp w₀ x
          ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x * v x ∂riemannianVolume 𝓘(ℝ, E) M :=
    fun v ↦ by
      have hbw : B (SobolevH1.ofSmooth v) w₀ = 0 :=
        DFunLike.congr_fun (LinearMap.mem_ker.mp hw₀_mem) (SobolevH1.ofSmooth v)
      dsimp only [B] at hbw
      rw [gauduchonDirichletDriftForm_def, add_apply, add_apply,
        show (fun x : M ↦ (-2 : ℝ) • gauduchonDrift hσ x) = V from rfl] at hbw
      simpa using hbw
  obtain ⟨f₀, hf₀_eq, hf₀_pde⟩ :=
    Manifold.exists_smooth_of_weak_divAdjDrift V hV_cd 0 0 w₀ hw₀_weak
  have hno_sign := adjoint_ker_no_sign_change hm hσ (f₀ := f₀)
    (by dsimp only; rw [hf₀_eq]; exact hflip_span)
  let f₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := if ∃ x : M, f₀ x < 0 then -f₀ else f₀
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hw₀_ne (by rw [← hf₀_eq, h0, map_zero])
  have hf₁_nn : ∀ x : M, 0 ≤ f₁ x := fun x ↦ by
    dsimp only [f₁]
    split_ifs with hneg
    · have hnpos : ¬ ∃ x₁ : M, 0 < f₀ x₁ := fun hpos ↦ hno_sign ⟨hpos, hneg⟩
      push Not at hnpos; exact neg_nonneg.mpr (hnpos x)
    · push Not at hneg; exact hneg x
  have hf₁_ne : f₁ ≠ 0 := by dsimp only [f₁]; split_ifs <;> simp [hf₀_ne]
  have hf₁_mem : SobolevH1.ofSmooth f₁ ∈ B.flip.ker := by
    dsimp only [f₁]; split_ifs
    · rw [map_neg, hf₀_eq]; exact B.flip.ker.neg_mem hw₀_mem
    · rw [hf₀_eq]; exact hw₀_mem
  have hf₁_pde : let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ x : M, laplaceBeltrami 𝓘(ℝ, E) f₁ x + mvfderiv 𝓘(ℝ, E) f₁ x (V x) =
        -divergence 𝓘(ℝ, E) V x * f₁ x := fun x ↦ by
    let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hpde := hf₀_pde x
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, add_zero] at hpde
    dsimp only [f₁]; split_ifs
    · have hcd2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f₀ := f₀.contMDiff.of_le (by simp)
      change laplaceBeltrami 𝓘(ℝ, E) (-⇑f₀) x + mvfderiv 𝓘(ℝ, E) (-⇑f₀) x (V x) =
        -divergence 𝓘(ℝ, E) V x * (-f₀ x)
      rw [laplaceBeltrami_neg 𝓘(ℝ, E) hcd2, mvfderiv_neg, _root_.neg_apply]; linarith
    · linarith
  exact ⟨f₁, exists_pos_of_nonneg_nonzero_adjoint_ker hm hσ hf₁_nn hf₁_ne hf₁_pde,
    (mem_ker_flip_gauduchonDirichletDriftForm_iff hm hσ f₁).mp hf₁_mem⟩

/-- **Uniqueness of Gauduchon density on connected compact complex manifolds**: on a connected
compact Hausdorff complex manifold `(M, σ)` of complex dimension `m + 1`, the space of smooth
solutions to `realDDcWedge E (σ.wedgePow m) f = 0` is 1-dimensional, so any solution is a constant
real multiple of any nonzero solution `f₁`. -/
theorem unique_smooth_gauduchon_density_connected {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {f₁ f₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf₁ : realDDcWedge E (σ.wedgePow m) f₁ = 0) (hf₁_ne : f₁ ≠ 0)
    (hf₂ : realDDcWedge E (σ.wedgePow m) f₂ = 0) :
    ∃ c : ℝ, f₂ = c • f₁ := by
  let _ : MeasurableSpace M := borel M; let _ : BorelSpace M := ⟨rfl⟩
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := hermRiem hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E _ := hermContinuous (M := M)
  have hflip_rank : Module.finrank ℝ (gauduchonDirichletDriftForm hσ).flip.ker = 1 :=
    finrank_ker_flip_gauduchon_eq_one hm hσ
  have hw₁_mem : SobolevH1.ofSmooth f₁ ∈ (gauduchonDirichletDriftForm hσ).flip.ker :=
    (mem_ker_flip_gauduchonDirichletDriftForm_iff hm hσ f₁).mpr hf₁
  have hw₁_ne : SobolevH1.ofSmooth f₁ ≠ 0 :=
    fun h0 ↦ hf₁_ne (ofSmooth_injective (by simpa using h0))
  have _ : FiniteDimensional ℝ (gauduchonDirichletDriftForm hσ).flip.ker :=
    Module.finite_of_finrank_pos (by simp [hflip_rank])
  have hflip_span : (gauduchonDirichletDriftForm hσ).flip.ker =
      Submodule.span ℝ {SobolevH1.ofSmooth f₁} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem))
      (by rw [finrank_span_singleton hw₁_ne, hflip_rank])).symm
  have hw₂_mem : SobolevH1.ofSmooth f₂ ∈ (gauduchonDirichletDriftForm hσ).flip.ker :=
    (mem_ker_flip_gauduchonDirichletDriftForm_iff hm hσ f₂).mpr hf₂
  rw [hflip_span, Submodule.mem_span_singleton] at hw₂_mem
  obtain ⟨c, hc⟩ := hw₂_mem
  exact ⟨c, ofSmooth_injective (by rw [map_smul, hc])⟩

end ConnectedDensity

/-! ### 3. Conformal Gauduchon Metric Theorems -/

section ConformalGauduchon

private lemma mpullback_wedgePow {E M₁ M₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℂ, E) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℂ, E) ∞ M₂]
    (f : M₁ → M₂) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (φ : SmoothTwoForm 𝓘(ℝ, E) M₂) (m : ℕ) :
    SmoothForm.mpullback f hf (φ.wedgePow m) = (SmoothForm.mpullback f hf φ).wedgePow m := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M₁ := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) 1 M₂ := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  induction m with
  | zero =>
    apply SmoothBundleForm.ext; intro x v
    rw [SmoothForm.mpullback_apply, SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
    exact (ContinuousAlternatingMap.wedgePow_zero_apply _ _).trans
      (ContinuousAlternatingMap.wedgePow_zero_apply _ _).symm
  | succ m ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_succ, SmoothForm.mpullback_wedge, ih]

private lemma mpullback_funSMulₗ {E M₁ M₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℂ, E) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℂ, E) ∞ M₂]
    (f : M₁ → M₂) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (g : C^∞⟮𝓘(ℝ, E), M₂; 𝓘(ℝ, ℝ), ℝ⟯) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M₂ ℝ k) :
    SmoothForm.mpullback f hf (SmoothForm.funSMulₗ g φ) =
      SmoothForm.funSMulₗ ⟨g ∘ f, g.contMDiff.comp hf⟩ (SmoothForm.mpullback f hf φ) := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M₁ := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) 1 M₂ := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let gf : C^∞⟮𝓘(ℝ, E), M₁; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨g ∘ f, g.contMDiff.comp hf⟩
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.mpullback_apply]
  change (SmoothForm.funSMulₗ g φ).1 (f x) _ = (SmoothForm.funSMulₗ gf _).1 x v
  rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, SmoothForm.mpullback_apply]
  rfl

/-- On a zero-dimensional complex manifold (`finrank ℂ E = 0`), any Hermitian `2`-form is
trivially Gauduchon with conformal exponent `u = 0`. -/
theorem gauduchon_conformal_form_exists_of_finrank_eq_zero {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (hm : Module.finrank ℂ E = 0) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SmoothTwoForm.IsGauduchon E hm
        (SmoothForm.funSMulₗ
          ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩ σ) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hsub : Subsingleton E :=
    Module.finrank_zero_iff.mp (by rw [finrank_real_of_complex E, hm, mul_zero])
  refine ⟨0, SmoothTwoForm.isGauduchon_iff.mpr
    ⟨(isHermitian_funSMulₗ_iff_of_pos fun _ ↦ Real.exp_pos _).mpr hσ, ?_⟩⟩
  apply SmoothBundleForm.ext; intro x v
  exact ContinuousAlternatingMap.map_coord_zero _ 0 (hsub.elim (v 0) 0)

/-- **Connected Gauduchon conformal metric existence**: on a connected compact Hausdorff complex
manifold `(M, σ)` of any complex dimension `n`, there exists `u ∈ C^∞(M, ℝ)` such that
`exp(u) • σ` is Gauduchon. -/
theorem gauduchon_conformal_form_exists_connected {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SmoothTwoForm.IsGauduchon E hn
        (SmoothForm.funSMulₗ
          ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩ σ) := by
  rcases n with _ | _ | k
  · exact gauduchon_conformal_form_exists_of_finrank_eq_zero hn hσ
  · refine ⟨0, ((isHermitian_funSMulₗ_iff_of_pos fun _ ↦ Real.exp_pos _).mpr
      hσ).isGauduchon_of_finrank_eq_one hn⟩
  · obtain ⟨f₀, hf₀_pos, hf₀_eq⟩ := exists_smooth_gauduchon_density_connected hn hσ
    let r := smoothRootReal f₀ hf₀_pos (k + 1)
    let u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ Real.log (r x), fun x ↦ (Real.contDiffAt_log.mpr
        (smoothRootReal_pos f₀ hf₀_pos (k + 1) x).ne').contMDiffAt.comp x (r.contMDiff x)⟩
    have hexp : (⟨fun x ↦ Real.exp (u x),
        Real.contDiff_exp.contMDiff.comp u.contMDiff⟩ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = r :=
      ContMDiffMap.ext fun x ↦ Real.exp_log (smoothRootReal_pos f₀ hf₀_pos (k + 1) x)
    refine ⟨u, ?_⟩; rw [hexp]
    exact (isGauduchon_funSMulₗ_smoothRootReal_iff hn (Nat.succ_pos k) hf₀_pos).mpr ⟨hσ, hf₀_eq⟩

/-- **Uniqueness of conformal Gauduchon exponent on connected manifolds (`n ≥ 2`)**: on a
connected compact Hausdorff complex manifold of complex dimension `n ≥ 2`, any two conformal
Gauduchon exponents `u₁, u₂` for `σ` differ by a constant. -/
theorem conformal_gauduchon_unique_of_connected {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn2 : 2 ≤ n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {u₁ u₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hu₁ : SmoothTwoForm.IsGauduchon E hn (SmoothForm.funSMulₗ
      ⟨fun x ↦ Real.exp (u₁ x), Real.contDiff_exp.contMDiff.comp u₁.contMDiff⟩ σ))
    (hu₂ : SmoothTwoForm.IsGauduchon E hn (SmoothForm.funSMulₗ
      ⟨fun x ↦ Real.exp (u₂ x), Real.contDiff_exp.contMDiff.comp u₂.contMDiff⟩ σ)) :
    ∃ c : ℝ, ∀ x : M, u₁ x - u₂ x = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let g₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ Real.exp (u₁ x), Real.contDiff_exp.contMDiff.comp u₁.contMDiff⟩
  let g₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ Real.exp (u₂ x), Real.contDiff_exp.contMDiff.comp u₂.contMDiff⟩
  have hf₁ := ((isGauduchon_iff_realDDcWedge_eq_zero hn fun _ ↦ Real.exp_pos _).mp hu₁).2
  have hf₂ := ((isGauduchon_iff_realDDcWedge_eq_zero hn fun _ ↦ Real.exp_pos _).mp hu₂).2
  let x₀ : M := Classical.arbitrary M
  have hf₁_ne : g₁ ^ m ≠ 0 := fun h0 ↦ (pow_pos (Real.exp_pos (u₁ x₀)) m).ne'
    (congrArg (fun φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ φ x₀) h0)
  obtain ⟨c, hc⟩ := unique_smooth_gauduchon_density_connected hn hσ hf₁ hf₁_ne hf₂
  have hx₀ := congrArg (fun φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ φ x₀) hc
  change (Real.exp (u₂ x₀)) ^ m = c * (Real.exp (u₁ x₀)) ^ m at hx₀
  have hc_pos : 0 < c := pos_of_mul_pos_left
    (hx₀ ▸ pow_pos (Real.exp_pos (u₂ x₀)) m) (pow_pos (Real.exp_pos (u₁ x₀)) m).le
  refine ⟨-(m : ℝ)⁻¹ * Real.log c, fun x ↦ ?_⟩
  have hx := congrArg (fun φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ φ x) hc
  change (Real.exp (u₂ x)) ^ m = c * (Real.exp (u₁ x)) ^ m at hx
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at hx
  have hm_eq := Real.exp_injective
    (show Real.exp ((m : ℝ) * u₂ x) = Real.exp (Real.log c + (m : ℝ) * u₁ x) by
      rw [Real.exp_add, Real.exp_log hc_pos, hx])
  have hlog : (m : ℝ) * (-(m : ℝ)⁻¹ * Real.log c) = -Real.log c := by
    field_simp [hm_pos.ne']
  exact mul_left_cancel₀ hm_pos.ne' (by linarith)

private lemma exists_conformal_gauduchon_opens {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [LocallyConnectedSpace M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (C : ConnectedComponents M) :
    ∃ u₀ : C^∞⟮𝓘(ℝ, E), C.opens; 𝓘(ℝ, ℝ), ℝ⟯, SmoothTwoForm.IsGauduchon E hn
      (SmoothForm.funSMulₗ ⟨fun y ↦ Real.exp (u₀ y), Real.contDiff_exp.contMDiff.comp
        u₀.contMDiff⟩ (SmoothForm.mpullback (Subtype.val : C.opens → M)
          ((TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ, E))
            (n := ∞)).restrictScalars ℝ).contMDiff σ)) := by
  let _ : CompactSpace C.opens :=
    isCompact_iff_compactSpace.mp (ConnectedComponents.isClopen_opens C).isClosed.isCompact
  let _ : ConnectedSpace C.opens := isConnected_iff_connectedSpace.mp <| by
    obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep C
    have hx₀' : ConnectedComponents.mk x₀ = C := hx₀
    rw [← hx₀', ConnectedComponents.coe_opens_mk]
    exact isConnected_connectedComponent
  exact gauduchon_conformal_form_exists_connected hn
    (hσ.mpullback_of_isLocalDiffeomorph TauCeti.isLocalDiffeomorph_subtype_val)

/-- **Gauduchon's Conformal Metric Theorem**: on any compact Hausdorff smooth complex manifold
`(M, σ)` of complex dimension `n` (possibly disconnected, empty, or with `n ≤ 1`), every smooth
Hermitian `2`-form `σ` admits a smooth conformal factor `exp(u)` making `exp(u) • σ`
Gauduchon. -/
theorem exists_conformal_gauduchon_of_compact {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      SmoothTwoForm.IsGauduchon E hn
        (SmoothForm.funSMulₗ
          ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩ σ) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let uC (C : ConnectedComponents M) := Classical.choose (exists_conformal_gauduchon_opens hn hσ C)
  let huC (C : ConnectedComponents M) :=
    Classical.choose_spec (exists_conformal_gauduchon_opens hn hσ C)
  let u_raw : M → ℝ := fun x ↦ uC (ConnectedComponents.mk x)
    ⟨x, ConnectedComponents.mem_opens.mpr rfl⟩
  have hu_eq_on (C : ConnectedComponents M) (y : C.opens) : u_raw y = uC C y := by
    have hcongr : ∀ {D : ConnectedComponents M} (_ : D = C) (hp : (y : M) ∈ D.opens),
        uC D ⟨y, hp⟩ = uC C y := by rintro _ rfl hp; rfl
    exact hcongr (ConnectedComponents.mem_opens.mp y.2) _
  have hu_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u_raw := fun x ↦ by
    let C := ConnectedComponents.mk x
    let xC : C.opens := ⟨x, ConnectedComponents.mem_opens.mpr rfl⟩
    have hsub : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y : C.opens ↦ u_raw y) xC := by
      simpa only [funext (hu_eq_on C)] using (uC C).contMDiff.contMDiffAt (x := xC)
    exact contMDiffAt_subtype_iff.mp hsub
  let u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u_raw, hu_smooth⟩
  let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.contMDiff.comp u.contMDiff⟩
  refine ⟨u, SmoothTwoForm.isGauduchon_iff.mpr
    ⟨(isHermitian_funSMulₗ_iff_of_pos fun _ ↦ Real.exp_pos _).mpr hσ, ?_⟩⟩
  apply SmoothBundleForm.ext; intro x v
  let C := ConnectedComponents.mk x
  let xC : C.opens := ⟨x, ConnectedComponents.mem_opens.mpr rfl⟩
  let ιC : C.opens → M := Subtype.val
  have hι_loc : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ιC :=
    TauCeti.isLocalDiffeomorph_subtype_val
  have hι_R : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ιC := hι_loc.restrictScalars ℝ
  let _ : IsManifold 𝓘(ℝ, E) 2 C.opens := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) 1 C.opens := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hsurj := (hι_R.isInvertible_mfderiv (by simp) xC).surjective
  let w : Fin (2 * (n - 1) + 1 + 1) → TangentSpace 𝓘(ℝ, E) xC :=
    fun i ↦ Classical.choose (hsurj (v i))
  have hw (i) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ιC xC (w i) = v i := Classical.choose_spec (hsurj (v i))
  have hpull_eq :
      SmoothForm.mpullback ιC hι_R.contMDiff
        (mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1) + 1) ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM ((SmoothForm.funSMulₗ g σ).wedgePow (n - 1))))) =
      mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1) + 1) ((ofComplexManifold E C.opens).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM ((SmoothForm.funSMulₗ
          ⟨fun y ↦ Real.exp (uC C y), Real.contDiff_exp.contMDiff.comp (uC C).contMDiff⟩
          (SmoothForm.mpullback ιC hι_R.contMDiff σ)).wedgePow (n - 1)))) := by
    have hJ : IsPseudoholomorphic (ofComplexManifold E C.opens) (ofComplexManifold E M) ιC :=
      isPseudoholomorphic_ofComplexManifold_iff.mpr (hι_loc.contMDiff.mdifferentiable (by simp))
    have hg_eq : (⟨g ∘ ιC, g.contMDiff.comp hι_R.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, E), C.opens; 𝓘(ℝ, ℝ), ℝ⟯) =
        ⟨fun y ↦ Real.exp (uC C y), Real.contDiff_exp.contMDiff.comp (uC C).contMDiff⟩ :=
      ContMDiffMap.ext fun y ↦ by
        change Real.exp (u_raw y) = Real.exp (uC C y); rw [hu_eq_on C y]
    rw [← SmoothForm.mextDerivₗ_mpullback, SmoothAlmostComplexStructure.mpullback_dC _ _ hJ,
      SmoothForm.mpullback_mapCoeff, mpullback_wedgePow, mpullback_funSMulₗ, hg_eq]
  have hev := congrArg (fun η : SmoothForm 𝓘(ℝ, E) C.opens ℂ (2 * (n - 1) + 1 + 1) ↦ η.1 xC w)
    (hpull_eq.trans (SmoothTwoForm.isGauduchon_iff.mp (huC C)).2)
  rw [SmoothForm.mpullback_apply] at hev; simp only [ιC, xC, hw] at hev; exact hev

end ConformalGauduchon

end HermitianManifold

end
