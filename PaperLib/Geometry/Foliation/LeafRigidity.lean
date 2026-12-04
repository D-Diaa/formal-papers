/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.CodimOneEuclidean
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein
import PaperLib.Geometry.MeanCurvatureBernstein.ConstantMeanCurvature
import PaperLib.Geometry.MeanCurvatureBernstein.HigherLimit
import PaperLib.Geometry.MeanCurvatureBernstein.SimonsConeRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Leaf Stability, Flat-Leaf Rigidity, and the Stable Bernstein Property for Euclidean Foliations
Theory (under standard Lean axioms) of leaf stability, flat-leaf rigidity, the canonical Stable
Bernstein property, and
vertical-translate graphical foliations for codimension-one foliations of `ℝ^{n+1}`:
1. **Intrinsic Oshikiri leaf stability**: `pullbackNormalCurvatureVec`, Gauss divergence identity,
   `oshikiri_integral_stability_identity`, and `isStableMinimalLeaf_of_minimal`.
2. **Flat-leaf and parallel-hyperplane rigidity**:
   `isParallelHyperplaneFoliation_iff_forall_shapeOpNormSq_eq_zero` and `n = 1` rigidity.
3. **Canonical Stable Bernstein properties (`PaperLib/CONJECTURES.md` pattern)**:
   `StableBernsteinProperty`, `StableBernsteinFoliationProperty`, conditional bridges, and `n = 1`.
4. **Vertical-translate graphical foliations**: `graphTranslateFoliation`, unconditional `n ≤ 7`
   rigidity, and unconditional `n ≥ 8` counterexamples.

## Main declarations
- `TauCeti.Manifold.pullbackNormalCurvatureVec`, `TauCeti.Manifold.IsStableMinimalLeaf`,
  `TauCeti.Manifold.oshikiri_integral_stability_identity`,
  `TauCeti.Manifold.isStableMinimalLeaf_of_minimal`.
- `TauCeti.Manifold.IsParallelHyperplaneFoliation`,
  `TauCeti.Manifold.isParallelHyperplaneFoliation_iff_forall_shapeOpNormSq_eq_zero`.
- `TauCeti.Manifold.hypersurfaceMeanCurvature`, `TauCeti.Manifold.hypersurfaceSecondFFNormSq`,
  `TauCeti.Manifold.IsStableMinimalHypersurface`, `TauCeti.Manifold.StableBernsteinProperty`,
  `TauCeti.Manifold.StableBernsteinFoliationProperty`,
  `TauCeti.Manifold.isParallelHyperplaneFoliation_of_stableBernsteinProperty`,
  `TauCeti.Manifold.stableBernsteinProperty_one`,
  `TauCeti.Manifold.stableBernsteinFoliationProperty_one`.
- `TauCeti.Manifold.graphBaseProj`, `TauCeti.Manifold.graphTranslateNormal`,
  `TauCeti.Manifold.graphTranslateFoliation`,
  `TauCeti.Manifold.exists_nonParallel_minimal_foliation_of_eight_le`,
  `TauCeti.Manifold.not_stableBernsteinFoliationProperty_of_eight_le`. -/

public section

open Bundle Filter Function Manifold MeasureTheory Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff Gradient InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Intrinsic Oshikiri leaf stability -/

section IntrinsicStability

variable {n : ℕ} {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p)]
/-- The **pulled-back normal curvature vector field** `P(p) ∈ T_p L` of `ι : L → ℝ^{n+1}` satisfying
`⟪P(p), w⟫ = ⟪T(ι(p)), dι_p(w)⟫`, where `T = normalCurvatureVec N`. -/
def pullbackNormalCurvatureVec [IsManifold (𝓡 n) 1 L]
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (ι : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) : TangentSpace (𝓡 n) p :=
  Riemannian.Tensor.rieszDual p
    ((innerSL ℝ (normalCurvatureVec N (ι p))).comp (mvfderiv (𝓡 n) ι p))

theorem pullbackNormalCurvatureVec_def [IsManifold (𝓡 n) 1 L]
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (ι : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) :
    pullbackNormalCurvatureVec N ι p = Riemannian.Tensor.rieszDual p
      ((innerSL ℝ (normalCurvatureVec N (ι p))).comp (mvfderiv (𝓡 n) ι p)) := by
  rw [pullbackNormalCurvatureVec]

/-- Characteristic inner-product identity of `pullbackNormalCurvatureVec`. -/
@[simp, grind =] theorem inner_pullbackNormalCurvatureVec [IsManifold (𝓡 n) 1 L]
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (ι : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) (w : TangentSpace (𝓡 n) p) :
    ⟪pullbackNormalCurvatureVec N ι p, w⟫ =
      ⟪normalCurvatureVec N (ι p), mfderiv (𝓡 n) (𝓡 (n + 1)) ι p w⟫ := by
  rw [pullbackNormalCurvatureVec]; exact Riemannian.Tensor.inner_rieszDual _ w

/-- Adjoint expression `pullbackNormalCurvatureVec N ι p = (dι_p)^* (T(ι(p)))`. -/
theorem pullbackNormalCurvatureVec_eq_adjoint [IsManifold (𝓡 n) 1 L]
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (ι : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) :
    pullbackNormalCurvatureVec N ι p = (mvfderiv (𝓡 n) ι p).adjoint (normalCurvatureVec N (ι p)) :=
  ext_inner_right ℝ fun w ↦ by
    rw [inner_pullbackNormalCurvatureVec, ContinuousLinearMap.adjoint_inner_left]; rfl

section LeafFoliation

variable {r : ℕ∞ω} {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
  {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {ι : L → EuclideanSpace ℝ (Fin (n + 1))}

private def tangentEquivOrthogonal {ιr : ℕ∞ω}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN_unit : ∀ x, ‖N x‖ = 1) (hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ιr ι)
    (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p)) (p : L) :
    TangentSpace (𝓡 n) p ≃ₗᵢ[ℝ] (ℝ ∙ N (ι p))ᗮ := by
  let φ : TangentSpace (𝓡 n) p →ₗᵢ[ℝ] (ℝ ∙ N (ι p))ᗮ :=
    { toFun := fun v ↦ ⟨mvfderiv (𝓡 n) ι p v,
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 ((hFN (ι p) _).1 (htan p v))⟩
      map_add' := fun v w ↦ Subtype.ext (map_add _ v w)
      map_smul' := fun c v ↦ Subtype.ext (map_smul _ c v)
      norm_map' := fun v ↦ by
        change ‖mvfderiv (𝓡 n) ι p v‖ = ‖v‖
        rw [← PaperLib.Geometry.Riemannian.norm_mfderiv_eq_norm_mvfderiv, hι.norm_mfderiv] }
  have hdom : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := finrank_euclideanSpace_fin
  have hcod : Module.finrank ℝ (ℝ ∙ N (ι p))ᗮ = n := by
    have hne : N (ι p) ≠ 0 := fun h0 ↦ by
      have h1 := hN_unit (ι p); rw [h0, norm_zero] at h1; norm_num at h1
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N (ι p))
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum; omega
  exact { LinearEquiv.ofBijective φ.toLinearMap ⟨φ.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdom.trans hcod.symm)).1
      φ.injective⟩ with norm_map' := φ.norm_map }

/-- Pushing `pullbackNormalCurvatureVec N ι p` forward by `dι_p` recovers `normalCurvatureVec N`. -/
theorem mfderiv_pullbackNormalCurvatureVec [IsManifold (𝓡 n) 1 L] {ιr : ℕ∞ω}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN_unit : ∀ x, ‖N x‖ = 1) (hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ιr ι)
    (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p))
    {p : L} (hN : DifferentiableAt ℝ N (ι p)) :
    mfderiv (𝓡 n) (𝓡 (n + 1)) ι p (pullbackNormalCurvatureVec N ι p) =
      normalCurvatureVec N (ι p) := by
  let ψ := tangentEquivOrthogonal hFN hN_unit hι htan p
  have hT : normalCurvatureVec N (ι p) ∈ (ℝ ∙ N (ι p))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (inner_normalCurvatureVec_normal hN hN_unit)
  let w₀ : TangentSpace (𝓡 n) p := ψ.symm ⟨normalCurvatureVec N (ι p), hT⟩
  have hP : pullbackNormalCurvatureVec N ι p = w₀ := ext_inner_right ℝ fun w ↦ by
    rw [inner_pullbackNormalCurvatureVec]
    have hψw₀ : (ψ w₀ : EuclideanSpace ℝ (Fin (n + 1))) = normalCurvatureVec N (ι p) := by simp [w₀]
    change ⟪normalCurvatureVec N (ι p), (ψ w : EuclideanSpace ℝ (Fin (n + 1)))⟫ = ⟪w₀, w⟫
    rw [← hψw₀]; exact ψ.inner_map_map w₀ w
  rw [hP]; change (ψ w₀ : EuclideanSpace ℝ (Fin (n + 1))) = normalCurvatureVec N (ι p); simp [w₀]

/-- `pullbackNormalCurvatureVec N ι p` has the same norm as `normalCurvatureVec N (ι p)`. -/
theorem norm_pullbackNormalCurvatureVec [IsManifold (𝓡 n) 1 L] {ιr : ℕ∞ω}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN_unit : ∀ x, ‖N x‖ = 1) (hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ιr ι)
    (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p))
    {p : L} (hN : DifferentiableAt ℝ N (ι p)) :
    ‖pullbackNormalCurvatureVec N ι p‖ = ‖normalCurvatureVec N (ι p)‖ := by
  rw [← hι.norm_mfderiv p, mfderiv_pullbackNormalCurvatureVec hFN hN_unit hι htan hN]
  exact norm_tangentSpace_vectorSpace

/-- For a `C²` map `ι : L → ℝ^{n+1}` and `C²` normal field `N`, `pullbackNormalCurvatureVec N ι`
is a `C¹` tangent vector field on `L`. -/
theorem contMDiff_pullbackNormalCurvatureVec [IsManifold (𝓡 n) 2 L]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (hN : ContDiff ℝ 2 N) (hι : ContMDiff (𝓡 n) (𝓡 (n + 1)) 2 ι) :
    ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% (pullbackNormalCurvatureVec N ι)) := by
  have : IsManifold (𝓡 n) ((1 : ℕ∞ω) + 1) L := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 n) 2 L)
  have hι' : ContMDiff (𝓡 n) (𝓡 (n + 1)) ((1 : ℕ∞ω) + 1) ι := by
    simpa only [one_add_one_eq_two] using hι
  let W : (p : L) → TangentSpace (𝓡 (n + 1)) (ι p) :=
    fun p ↦ (NormedSpace.fromTangentSpace (ι p)).symm (normalCurvatureVec N (ι p))
  have hW : ContMDiff (𝓡 n) ((𝓡 (n + 1)).prod (𝓡 (n + 1))) 1
      (fun p : L ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) (ι p) (W p)) := fun p ↦ by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨(hι'.of_le le_self_add) p, ?_⟩
    have htriv : (fun q ↦ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡 (n + 1))) (ι p) ⟨ι q, W q⟩).2) = fun q ↦ normalCurvatureVec N (ι q) :=
      funext fun q ↦ by simp [W]; rfl
    rw [htriv]
    exact ((contDiff_normalCurvatureVec (r := 1) hN).contMDiff.comp (hι'.of_le le_self_add)) p
  refine (hι'.mfderiv_adjoint_apply hW).congr fun p ↦ congrArg (TotalSpace.mk' _ p) ?_
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_pullbackNormalCurvatureVec, ContinuousLinearMap.adjoint_inner_left,
    inner_tangentSpace_vectorSpace]; simp only [W]; rfl

/-- **Gauss divergence identity**: for a `C²` isometric immersion `ι : L → ℝ^{n+1}` tangent to `F`,
`divergence (𝓡 n) (pullbackNormalCurvatureVec N ι) p = leafDiv N (normalCurvatureVec N) (ι p)`. -/
theorem divergence_pullbackNormalCurvatureVec [IsManifold (𝓡 n) 2 L]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1)
    (hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι)
    (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p)) (p : L) :
    divergence (𝓡 n) (pullbackNormalCurvatureVec N ι) p =
      leafDiv N (normalCurvatureVec N) (ι p) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let ψ := tangentEquivOrthogonal hFN hN_unit hι htan p
  have hg (q : L) (v w : TangentSpace (𝓡 n) q) :
      inner ℝ v w = inner ℝ (mvfderiv (𝓡 n) ι q v) (mvfderiv (𝓡 n) ι q w) := by
    rw [← inner_mfderiv_eq_inner_mvfderiv (F := EuclideanSpace ℝ (Fin (n + 1))),
      hι.inner_mfderiv]
  have hP_diff : MDiffAt (T% (pullbackNormalCurvatureVec N ι)) p :=
    (contMDiff_pullbackNormalCurvatureVec hN hι.contMDiff p).mdifferentiableAt one_ne_zero
  have hpush : (fun q ↦ mvfderiv (𝓡 n) ι q (pullbackNormalCurvatureVec N ι q)) =
      normalCurvatureVec N ∘ ι := funext fun q ↦
    mfderiv_pullbackNormalCurvatureVec hFN hN_unit hι htan (hN.differentiable (by norm_num) (ι q))
  have hT_diff : DifferentiableAt ℝ (normalCurvatureVec N) (ι p) :=
    (contDiff_normalCurvatureVec (r := 1) hN).differentiable one_ne_zero (ι p)
  rw [divergence_eq_sum_inner (𝓡 n) _ p b, leafDiv_def,
    tangentialTrace_eq_sum_orthonormal (fderiv ℝ (normalCurvatureVec N) (ι p)) (hN_unit (ι p))
      (b.map ψ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hLC := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 n) (M := L)
  have hgauss := hLC.inner_apply_eq_inner_mvfderiv (hι.contMDiff p) hg
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (b i)) hP_diff (b i)
  rw [show FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i) p = b i by simp, hpush] at hgauss
  rw [hgauss, TauCeti.mvfderiv_comp_apply_of_differentiableAt hT_diff
    (hι.mdifferentiableAt (by norm_num) p)]; rfl

/-- **Stability of a minimal leaf**: `0 ≤ ∫_L (‖∇ u‖² - |A(ι)|² u²) dV_L` for every compactly
supported `C¹` function `u : L → ℝ`. -/
def IsStableMinimalLeaf [IsManifold (𝓡 n) 1 L] [MeasurableSpace L] [BorelSpace L] [LindelofSpace L]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (ι : L → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ u : L → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 1 u → HasCompactSupport u →
    0 ≤ ∫ p, (‖mgradient (𝓡 n) u p‖ ^ 2 - shapeOpNormSq N (ι p) * (u p) ^ 2)
      ∂riemannianVolume (𝓡 n) L

/-- Definitional unfolding for `IsStableMinimalLeaf`. -/
@[simp, grind =]
theorem isStableMinimalLeaf_iff [IsManifold (𝓡 n) 1 L] [MeasurableSpace L] [BorelSpace L]
    [LindelofSpace L]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (ι : L → EuclideanSpace ℝ (Fin (n + 1))) :
    IsStableMinimalLeaf N ι ↔
      ∀ u : L → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 1 u → HasCompactSupport u →
        0 ≤ ∫ p, (‖mgradient (𝓡 n) u p‖ ^ 2 - shapeOpNormSq N (ι p) * (u p) ^ 2)
          ∂riemannianVolume (𝓡 n) L := by rw [IsStableMinimalLeaf]

/-- **Intrinsic Oshikiri pointwise stability identity**: on any `C²` isometric immersion
`ι : L → ℝ^{n+1}` tangent to a minimal foliation (`leafMeanCurvature N ≡ 0`),
`‖∇ u‖² - |A(ι)|² u² = ‖∇ u + u P‖² - div_L(u² P)` for every `C¹` function `u : L → ℝ`. -/
theorem oshikiri_pointwise_intrinsic_stability_identity (hn : 1 ≤ n)
    [IsManifold (𝓡 n) 2 L]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1) (hmin : ∀ x, leafMeanCurvature N x = 0)
    (hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι)
    (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p))
    {u : L → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) (p : L) :
    ‖mgradient (𝓡 n) u p‖ ^ 2 - shapeOpNormSq N (ι p) * (u p) ^ 2 =
      ‖mgradient (𝓡 n) u p + u p • pullbackNormalCurvatureVec N ι p‖ ^ 2 -
        divergence (𝓡 n) ((fun q ↦ (u q) ^ 2) • pullbackNormalCurvatureVec N ι) p := by
  let P := pullbackNormalCurvatureVec N ι
  have hP_diff : MDiffAt (T% P) p :=
    (contMDiff_pullbackNormalCurvatureVec hN hι.contMDiff p).mdifferentiableAt one_ne_zero
  have hu_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ) u p := (hu p).mdifferentiableAt one_ne_zero
  have hdivP : divergence (𝓡 n) P p = shapeOpNormSq N (ι p) + ‖P p‖ ^ 2 := by
    rw [divergence_pullbackNormalCurvatureVec hFN hN hN_unit hι htan p,
      leafDiv_normalCurvatureVec_of_minimal hn hN hN_unit hmin (ι p),
      norm_pullbackNormalCurvatureVec hFN hN_unit hι htan (hN.differentiable (by norm_num) (ι p))]
  have hdu2 : mvfderiv (𝓡 n) (fun q ↦ (u q) ^ 2) p (P p) =
      2 * u p * ⟪mgradient (𝓡 n) u p, P p⟫ := by
    rw [show (fun q ↦ (u q) ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ u from rfl,
      TauCeti.mvfderiv_scalar_comp hu_diff (hasDerivAt_pow 2 (u p)).differentiableAt,
      smul_apply, smul_eq_mul, inner_mgradient, (hasDerivAt_pow 2 (u p)).deriv]; ring
  have hnorm_add : ‖mgradient (𝓡 n) u p + u p • P p‖ ^ 2 =
      ‖mgradient (𝓡 n) u p‖ ^ 2 + 2 * u p * ⟪mgradient (𝓡 n) u p, P p⟫ + (u p) ^ 2 * ‖P p‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [divergence_smul_function (𝓡 n) _ P p ((hu.pow 2 p).mdifferentiableAt one_ne_zero) hP_diff,
    hdivP, hdu2, hnorm_add]; ring

section IntegralStability

variable [IsManifold (𝓡 n) ∞ L] [T2Space L] [SigmaCompactSpace L]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun p : L ↦ TangentSpace (𝓡 n) p)]
  [MeasurableSpace L] [BorelSpace L]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
  (hn : 1 ≤ n)
  (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
    (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
  (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1) (hmin : ∀ x, leafMeanCurvature N x = 0)
  (hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι)
  (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p))

include hn hFN hN hN_unit hmin hι htan

/-- **Oshikiri's integral stability identity**: for every compactly supported `C¹` function
`u : L → ℝ` on a boundaryless `C²` isometric immersion `ι : L → ℝ^{n+1}` tangent to a minimal
foliation (`leafMeanCurvature N ≡ 0`), `∫_L (‖∇ u‖² - |A(ι)|² u²) dV_L = ∫_L ‖∇ u + u P‖² dV_L`. -/
theorem oshikiri_integral_stability_identity {u : L → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u)
    (huc : HasCompactSupport u) :
    ∫ p, (‖mgradient (𝓡 n) u p‖ ^ 2 - shapeOpNormSq N (ι p) * (u p) ^ 2) ∂riemannianVolume (𝓡 n) L =
      ∫ p, ‖mgradient (𝓡 n) u p + u p • pullbackNormalCurvatureVec N ι p‖ ^ 2
        ∂riemannianVolume (𝓡 n) L := by
  let P := pullbackNormalCurvatureVec N ι
  let X : (p : L) → TangentSpace (𝓡 n) p := fun q ↦ (u q) ^ 2 • P q
  have hP := contMDiff_pullbackNormalCurvatureVec hN hι.contMDiff
  have hX : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% X) := (hu.pow 2).smul_section hP
  have hu2_supp : HasCompactSupport (fun q ↦ (u q) ^ 2) :=
    huc.mono' fun q hq ↦ subset_tsupport u fun h0 ↦ hq (by simp [h0])
  have hXc : HasCompactSupport (β := EuclideanSpace ℝ (Fin n)) X :=
    hu2_supp.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_left (α := EuclideanSpace ℝ (Fin n)) (fun q ↦ (u q) ^ 2) P)
  have hinner_cont : Continuous fun p ↦ ⟪mgradient (𝓡 n) u p, P p⟫ := by
    have : IsManifold (𝓡 n) ((0 : ℕ∞ω) + 1) L := by simp only [zero_add]; infer_instance
    have : IsContMDiffRiemannianBundle (𝓡 n) 0 (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p) := IsContinuousRiemannianBundle.toIsContMDiffZero
    exact (ContMDiff.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
      (E := fun p : L ↦ TangentSpace (𝓡 n) p) (b := id)
      (contMDiff_mgradient (I := 𝓡 n) (n := 0) (by simpa only [zero_add] using hu))
      (hP.of_le zero_le_one)).continuous
  have hP_norm_cont : Continuous fun p ↦ ‖P p‖ ^ 2 := by
    rw [show (fun p ↦ ‖P p‖ ^ 2) = fun p ↦ ‖normalCurvatureVec N (ι p)‖ ^ 2 from funext fun p ↦ by
      rw [norm_pullbackNormalCurvatureVec hFN hN_unit hι htan
        (hN.differentiable (by norm_num) (ι p))]]
    exact (((contDiff_normalCurvatureVec (r := 1) hN).continuous.comp
      hι.contMDiff.continuous).norm).pow 2
  have hf1_cont : Continuous fun p ↦ ‖mgradient (𝓡 n) u p + u p • P p‖ ^ 2 := by
    rw [show (fun p ↦ ‖mgradient (𝓡 n) u p + u p • P p‖ ^ 2) = fun p ↦
        ‖mgradient (𝓡 n) u p‖ ^ 2 + 2 * u p * ⟪mgradient (𝓡 n) u p, P p⟫ + (u p) ^ 2 * ‖P p‖ ^ 2
      from funext fun p ↦ by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring]
    exact ((continuous_norm_sq_mgradient hu).add
      ((continuous_const.mul hu.continuous).mul hinner_cont)).add
      ((hu.continuous.pow 2).mul hP_norm_cont)
  have hf1_supp : HasCompactSupport fun p ↦ ‖mgradient (𝓡 n) u p + u p • P p‖ ^ 2 :=
    huc.mono' fun p hp ↦ by_contra fun hnot ↦ hp <| by
      have hev : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      simp [hev.self_of_nhds, mgradient_eq_zero_iff.2 (hev.mvfderiv_eq.trans mvfderiv_zero)]
  have hpt : (fun p ↦ ‖mgradient (𝓡 n) u p‖ ^ 2 - shapeOpNormSq N (ι p) * (u p) ^ 2) =
      fun p ↦ ‖mgradient (𝓡 n) u p + u p • P p‖ ^ 2 - divergence (𝓡 n) X p := funext fun p ↦
    oshikiri_pointwise_intrinsic_stability_identity hn hFN hN hN_unit hmin hι htan hu p
  rw [hpt, integral_sub (hf1_cont.integrable_of_hasCompactSupport hf1_supp)
    (integrable_divergence hX hXc), integral_divergence_eq_zero hX hXc, sub_zero]

/-- **Oshikiri's leaf stability theorem**: every smooth boundaryless `C²` isometric immersion
`ι : L → ℝ^{n+1}` (`1 ≤ n`) tangent to a minimal codimension-one foliation is a stable minimal
hypersurface. -/
theorem isStableMinimalLeaf_of_minimal : IsStableMinimalLeaf N ι := by
  rw [isStableMinimalLeaf_iff]; intro u hu huc
  rw [oshikiri_integral_stability_identity hn hFN hN hN_unit hmin hι htan hu huc]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end IntegralStability

end LeafFoliation

end IntrinsicStability

/-! ### 2. Flat-leaf and parallel-hyperplane rigidity -/

section FlatLeafRigidity

/-- A codimension-one foliation `F` of `ℝ^{n+1}` is a **parallel-hyperplane foliation** if there
exists a unit vector `ν` such that every leaf `F.leaf x` is the affine hyperplane orthogonal to `ν`
through `x`. -/
def IsParallelHyperplaneFoliation {n : ℕ} {r : ℕ∞ω}
    (F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n) : Prop :=
  ∃ ν : EuclideanSpace ℝ (Fin (n + 1)), ‖ν‖ = 1 ∧ ∀ x, F.leaf x = TauCeti.affineHyperplane ν ⟪ν, x⟫

@[simp, grind =] theorem isParallelHyperplaneFoliation_iff {n : ℕ} {r : ℕ∞ω}
    (F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n) :
    IsParallelHyperplaneFoliation F ↔ ∃ ν : EuclideanSpace ℝ (Fin (n + 1)),
      ‖ν‖ = 1 ∧ ∀ x, F.leaf x = TauCeti.affineHyperplane ν ⟪ν, x⟫ := by
  rw [IsParallelHyperplaneFoliation]

private theorem unit_eq_or_neg_of_inner_sq_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ ^ 2 = 1) :
    u = v ∨ u = -v := by
  rcases sq_eq_one_iff.1 h with h1 | hm1
  · exact Or.inl <| sub_eq_zero.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      rw [norm_sub_sq_real, hu, hv, h1]; ring
  · exact Or.inr <| eq_neg_of_add_eq_zero_left <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      rw [norm_add_sq_real, hu, hv, hm1]; ring

private theorem unit_normal_eq_or_neg_of_leaf_eq_affineHyperplane {n : ℕ} {r : ℕ∞ω}
    {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
    {x₀ x ν₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ c : ℝ} (hν₀ : ‖ν₀‖ = 1) (hν : ‖ν‖ = 1)
    (h0 : F.leaf x₀ = TauCeti.affineHyperplane ν₀ c₀)
    (hx : F.leaf x = TauCeti.affineHyperplane ν c) :
    ν = ν₀ ∨ ν = -ν₀ := by
  have hν₀_sq : ⟪ν₀, ν₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν₀, one_pow]
  have hν_sq : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  set a : ℝ := ⟪ν₀, ν⟫
  by_cases ha : a ^ 2 = 1
  · exact unit_eq_or_neg_of_inner_sq_eq_one hν hν₀ (by rw [real_inner_comm]; exact ha)
  · exfalso
    set d : ℝ := 1 - a ^ 2
    have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    let z : EuclideanSpace ℝ (Fin (n + 1)) := ((c₀ - a * c) / d) • ν₀ + ((c - a * c₀) / d) • ν
    have hz0 : ⟪ν₀, z⟫ = c₀ := by
      simp only [z, inner_add_right, real_inner_smul_right, hν₀_sq, a]; field_simp [hd]; ring
    have hzx : ⟪ν, z⟫ = c := by
      simp only [z, inner_add_right, real_inner_smul_right, hν_sq]
      rw [real_inner_comm ν₀ ν, show ⟪ν₀, ν⟫ = a from rfl]; field_simp [hd]; dsimp only [d]; ring
    have hz_mem0 : F.SameLeaf x₀ z := by
      rw [← F.mem_leaf, h0, TauCeti.mem_affineHyperplane_iff]; exact hz0
    have hz_memx : F.SameLeaf x z := by
      rw [← F.mem_leaf, hx, TauCeti.mem_affineHyperplane_iff]; exact hzx
    have hleaf_eq : F.leaf x₀ = F.leaf x := F.leaf_eq_leaf_iff.2 (hz_mem0.trans hz_memx.symm)
    let w : EuclideanSpace ℝ (Fin (n + 1)) := ν - a • ν₀
    have hzw0 : z + w ∈ F.leaf x₀ := by
      rw [h0, TauCeti.mem_affineHyperplane_iff, inner_add_right, hz0]
      simp only [w, inner_sub_right, real_inner_smul_right, hν₀_sq, a]; ring
    have hzwx : z + w ∈ TauCeti.affineHyperplane ν c := by rwa [← hx, ← hleaf_eq]
    rw [TauCeti.mem_affineHyperplane_iff, inner_add_right, hzx] at hzwx
    have hνw : ⟪ν, w⟫ = d := by
      simp only [w, inner_sub_right, real_inner_smul_right, hν_sq]
      rw [real_inner_comm ν₀ ν]; dsimp only [a, d]; ring
    exact hd (by linarith)

/-- **Parallel-hyperplane criterion**: if every leaf of a codimension-one foliation `F` of
`ℝ^{n+1}` is an affine hyperplane, then all leaves are parallel affine hyperplanes. -/
theorem isParallelHyperplaneFoliation_of_forall_leaf_eq_affineHyperplane {n : ℕ} {r : ℕ∞ω}
    {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
    (hleaf : ∀ x, ∃ ν : EuclideanSpace ℝ (Fin (n + 1)), ∃ c : ℝ,
      ‖ν‖ = 1 ∧ F.leaf x = TauCeti.affineHyperplane ν c) :
    IsParallelHyperplaneFoliation F := by
  obtain ⟨ν₀, c₀, hν₀, hleaf0⟩ := hleaf 0
  rw [isParallelHyperplaneFoliation_iff]; refine ⟨ν₀, hν₀, fun x ↦ ?_⟩
  obtain ⟨ν, c, hν, hleafx⟩ := hleaf x
  have hc : c = ⟪ν, x⟫ := (TauCeti.mem_affineHyperplane_iff.1 (hleafx ▸ F.mem_leaf_self x)).symm
  rcases unit_normal_eq_or_neg_of_leaf_eq_affineHyperplane hν₀ hν hleaf0 hleafx with rfl | rfl
  · rw [hleafx, hc]
  · rw [hleafx, hc, inner_neg_left, TauCeti.affineHyperplane_neg]

private theorem eq_origin_of_pm_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : E → E} {ν : E} (hcont : Continuous N) (hν : ‖ν‖ = 1) (hpm : ∀ y, N y = ν ∨ N y = -ν)
    (x : E) : N x = N 0 := by
  have hν_sq : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hval (y : E) : ⟪ν, N y⟫ = 1 ∨ ⟪ν, N y⟫ = -1 := by
    rcases hpm y with h | h <;> [left; right] <;> simp [h, hν]
  have hc : Continuous (fun y ↦ ⟪ν, N y⟫) := continuous_const.inner hcont
  have hclop : IsClopen {y | ⟪ν, N y⟫ = ⟪ν, N 0⟫} :=
    ⟨isClosed_eq hc continuous_const, by
      rw [show {y | ⟪ν, N y⟫ = ⟪ν, N 0⟫} = {y | ⟪ν, N y⟫ ≠ -⟪ν, N 0⟫} by
        ext y
        rcases hval y with hy | hy <;> rcases hval 0 with h0 | h0 <;> simp [hy, h0] <;> norm_num]
      exact isOpen_ne_fun hc continuous_const⟩
  have hx : ⟪ν, N x⟫ = ⟪ν, N 0⟫ := Set.eq_univ_iff_forall.1 (hclop.eq_univ ⟨0, rfl⟩) x
  rcases hpm x with h1 | h1 <;> rcases hpm 0 with h0 | h0
  · rw [h1, h0]
  · rw [h1, h0, inner_neg_right, hν_sq] at hx; norm_num at hx
  · rw [h1, h0, inner_neg_right, hν_sq] at hx; norm_num at hx
  · rw [h1, h0]

section OrientedFlatLeaf

variable {n : ℕ} {r : ℕ∞ω} {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
  {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
    (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
  (hN : ContDiff ℝ 1 N) (hN_unit : ∀ x, ‖N x‖ = 1)

include hFN hN hN_unit

/-- **Flat-leaf theorem**: if `shapeOpNormSq N x = 0` everywhere for a `C¹` unit normal `N` of `F`,
then every leaf `F.leaf x` equals `TauCeti.affineHyperplane (N x) ⟪N x, x⟫`. -/
theorem leaf_eq_affineHyperplane_of_shapeOpNormSq_eq_zero
    (hA : ∀ x, shapeOpNormSq N x = 0) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    F.leaf x = TauCeti.affineHyperplane (N x) ⟪N x, x⟫ := by
  have hdN_tan (z v : EuclideanSpace ℝ (Fin (n + 1)))
      (hv : (v : TangentSpace (𝓡 (n + 1)) z) ∈ F.distribution z) : fderiv ℝ N z v = 0 := by
    have h0 := (shapeOpNormSq_eq_zero_iff hFN (hN.differentiable one_ne_zero z) hN_unit).1
      (hA z) v hv
    rwa [shapeOp_apply, neg_eq_zero] at h0
  have hN_leaf (a b : EuclideanSpace ℝ (Fin (n + 1))) (hab : F.SameLeaf a b) : N a = N b :=
    ext_inner_left ℝ fun e ↦ by
      have hconst : IsLeafConstant F (fun z ↦ ⟪e, N z⟫) :=
        (isLeafConstant_iff_forall_fderiv_eq_zero (contDiff_const.inner ℝ hN)).2 fun z v hv ↦ by
          change fderiv ℝ ((innerSL ℝ e) ∘ N) z v = 0
          have hfd := ((innerSL ℝ e).hasFDerivAt.comp z
            (hN.differentiable one_ne_zero z).hasFDerivAt).fderiv
          rw [hfd, ContinuousLinearMap.comp_apply, hdN_tan z v hv, map_zero]
      exact (isLeafConstant_iff F _).1 hconst a b hab
  ext y; rw [F.mem_leaf, TauCeti.mem_affineHyperplane_iff]
  constructor
  · intro hy
    have hR : F.SameLeaf ≤ fun a b ↦ N a = N b ∧ ⟪N a, a⟫ = ⟪N b, b⟫ :=
      F.sameLeaf_le ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
          fun h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
        fun a b hab ↦ by
          obtain ⟨γ, hγ, htan, rfl, rfl⟩ := TauCeti.Foliation.joinedByTangentCurve_iff.1 hab
          have hNab : N (γ 0) = N (γ 1) := hN_leaf _ _ hab.sameLeaf
          have hdiff : DifferentiableOn ℝ γ (Icc 0 1) :=
            (contMDiffOn_iff_contDiffOn.1 hγ).differentiableOn one_ne_zero
          have hconst := constant_of_derivWithin_zero (f := (innerSL ℝ (N (γ 0))) ∘ γ)
            (((innerSL ℝ (N (γ 0))).differentiable).comp_differentiableOn hdiff)
            (fun t ht ↦ by
              have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
              have hNt : N (γ t) = N (γ 0) := (hN_leaf _ _ (F.sameLeaf_of_contMDiffOn_of_tangent
                hγ htan (left_mem_Icc.2 zero_le_one) ht')).symm
              rw [((innerSL ℝ (N (γ 0))).hasFDerivAt.comp_hasDerivWithinAt t
                (hdiff t ht').hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht'),
                innerSL_apply_apply, ← hNt]
              have hmem := htan t ht'; rw [curveVelocityWithin_eq_derivWithin] at hmem
              exact (hFN (γ t) _).1 hmem) 1 (right_mem_Icc.2 zero_le_one)
          exact ⟨hNab, by rw [← hNab]; exact hconst.symm⟩
    exact (hR x y hy).1 ▸ (hR x y hy).2.symm
  · intro hy
    let w : EuclideanSpace ℝ (Fin (n + 1)) := y - x
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ x + t • w
    let g : ℝ → ℝ := fun t ↦ ⟪N (γ t), w⟫
    let c : ℝ → ℝ := fun t ↦ ⟪normalCurvatureVec N (γ t), w⟫
    have hγ_cd : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ_deriv (t : ℝ) : HasDerivAt γ w t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
    have hc_cont : Continuous c :=
      (((contDiff_normalCurvatureVec (r := 0) hN).continuous).comp hγ_cd.continuous).inner
        continuous_const
    have hg_deriv (t : ℝ) : HasDerivAt g (g t * c t) t := by
      have hfd : HasDerivAt (fun s ↦ N (γ s)) (fderiv ℝ N (γ t) w) t :=
        (hN.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hdecomp : fderiv ℝ N (γ t) w = g t • normalCurvatureVec N (γ t) := by
        have h0 := hdN_tan (γ t) (w - g t • N (γ t)) <| (hFN (γ t) _).2 <| by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN_unit,
            one_pow, mul_one]; exact sub_self _
        rw [map_sub, map_smul, sub_eq_zero] at h0; rw [h0, normalCurvatureVec_def]
      have hgt : HasDerivAt g ⟪fderiv ℝ N (γ t) w, w⟫ t := by
        simpa [g] using hfd.inner ℝ (hasDerivAt_const t w)
      rwa [hdecomp, real_inner_smul_left] at hgt
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-(∫ s in (0 : ℝ)..t, c s))
    have hprod_deriv (t : ℝ) : HasDerivAt (fun s ↦ φ s * g s) 0 t := by
      have hφ : HasDerivAt φ (φ t * -c t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 t)
          (hc_cont.stronglyMeasurableAtFilter _ _) hc_cont.continuousAt).neg.exp
      convert hφ.mul (hg_deriv t) using 1; ring
    have hprod_const (t : ℝ) : φ t * g t = φ 0 * g 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hprod_deriv s).differentiableAt)
        (fun s ↦ (hprod_deriv s).deriv) t 0
    have hg0 : g 0 = 0 := by simp [g, γ, w, inner_sub_right, hy]
    have hg_zero (t : ℝ) : g t = 0 :=
      (mul_eq_zero.1 (by rw [hprod_const t, hg0, mul_zero])).resolve_left (Real.exp_pos _).ne'
    refine (TauCeti.Foliation.joinedByTangentCurve_iff.2 ⟨γ, hγ_cd.contDiffOn.contMDiffOn,
      fun t ht ↦ ?_, by simp [γ], by simp [γ, w]⟩).sameLeaf
    rw [curveVelocityWithin_eq_derivWithin,
      (hγ_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact (hFN (γ t) w).2 (hg_zero t)

/-- If `shapeOpNormSq N x = 0` everywhere for a `C¹` unit normal `N` of `F`, then `N` is globally
constant on `ℝ^{n+1}`. -/
theorem normal_eq_const_of_shapeOpNormSq_eq_zero
    (hA : ∀ x, shapeOpNormSq N x = 0) (x : EuclideanSpace ℝ (Fin (n + 1))) : N x = N 0 := by
  have hleaf := leaf_eq_affineHyperplane_of_shapeOpNormSq_eq_zero hFN hN hN_unit hA
  exact eq_origin_of_pm_unit hN.continuous (hN_unit 0)
    (fun y ↦ unit_normal_eq_or_neg_of_leaf_eq_affineHyperplane (hN_unit 0) (hN_unit y)
      (hleaf 0) (hleaf y)) x

/-- **Totally geodesic foliations are parallel hyperplanes**: if `shapeOpNormSq N x = 0` everywhere,
then `F` is a parallel-hyperplane foliation. -/
theorem isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero
    (hA : ∀ x, shapeOpNormSq N x = 0) : IsParallelHyperplaneFoliation F :=
  isParallelHyperplaneFoliation_of_forall_leaf_eq_affineHyperplane fun x ↦
    ⟨N x, ⟪N x, x⟫, hN_unit x,
      leaf_eq_affineHyperplane_of_shapeOpNormSq_eq_zero hFN hN hN_unit hA x⟩

/-- Converse: a parallel-hyperplane foliation with `C¹` unit normal `N` has `shapeOpNormSq = 0`. -/
theorem shapeOpNormSq_eq_zero_of_isParallelHyperplaneFoliation
    (hpar : IsParallelHyperplaneFoliation F) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    shapeOpNormSq N x = 0 := by
  obtain ⟨ν, hν, hleaf⟩ := (isParallelHyperplaneFoliation_iff F).1 hpar
  have hlc : IsLeafConstant F (fun y ↦ ⟪ν, y⟫) := (isLeafConstant_iff F _).2 fun a b hab ↦ by
    have hb : b ∈ F.leaf a := F.mem_leaf.2 hab
    rw [hleaf a, TauCeti.mem_affineHyperplane_iff] at hb; exact hb.symm
  have hν_orth (y v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ⟪N y, v⟫ = 0) : ⟪ν, v⟫ = 0 := by
    simpa only [ContinuousLinearMap.fderiv, innerSL_apply_apply] using
      (isLeafConstant_iff_forall_fderiv_eq_zero (innerSL ℝ ν).contDiff).1 hlc y v ((hFN y v).2 hv)
  have hν_sq : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hpm (y : EuclideanSpace ℝ (Fin (n + 1))) : N y = ν ∨ N y = -ν := by
    have hNy_sq : ⟪N y, N y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN_unit y, one_pow]
    have hw0 : ⟪ν, ν - ⟪N y, ν⟫ • N y⟫ = 0 := hν_orth y _ <| by
      rw [inner_sub_right, real_inner_smul_right, hNy_sq, mul_one, sub_self]
    rw [inner_sub_right, real_inner_smul_right, hν_sq, real_inner_comm (N y) ν] at hw0
    exact unit_eq_or_neg_of_inner_sq_eq_one (hN_unit y) hν (by nlinarith)
  rw [shapeOpNormSq_def, shapeOp_def,
    show N = fun _ ↦ N 0 from funext (eq_origin_of_pm_unit hN.continuous hν hpm),
    fderiv_const_apply]; simp

/-- Full characterization: a transversely oriented `C¹` codimension-one foliation `F` of `ℝ^{n+1}`
is a parallel-hyperplane foliation iff `shapeOpNormSq N x = 0` everywhere. -/
theorem isParallelHyperplaneFoliation_iff_forall_shapeOpNormSq_eq_zero :
    IsParallelHyperplaneFoliation F ↔ ∀ x, shapeOpNormSq N x = 0 :=
  ⟨fun hpar x ↦ shapeOpNormSq_eq_zero_of_isParallelHyperplaneFoliation hFN hN hN_unit hpar x,
    isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero hFN hN hN_unit⟩

end OrientedFlatLeaf

private def tangentToOrthogonalIsometry {k : ℕ} {x u : EuclideanSpace ℝ (Fin k)}
    {D : Submodule ℝ (TangentSpace (𝓡 k) x)}
    (hD : ∀ v : EuclideanSpace ℝ (Fin k), (v : TangentSpace (𝓡 k) x) ∈ D ↔ ⟪u, v⟫ = 0) :
    D ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ :=
  let φ := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  { toFun := fun z ↦ ⟨φ z.1, Submodule.mem_orthogonal_singleton_iff_inner_right.2
      ((hD (φ z.1)).1 z.2)⟩
    invFun := fun w ↦ ⟨φ.symm w.1, (hD (φ (φ.symm w.1))).2 <| by
      rw [φ.apply_symm_apply]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2⟩
    left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
    right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1)
    map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add φ z₁.1 z₂.1)
    map_smul' := fun c z ↦ Subtype.ext (map_smul φ c z.1)
    norm_map' := fun z ↦ by
      change ‖φ z.1‖ = ‖z.1‖
      have hsq : ‖φ z.1‖ ^ 2 = ‖z.1‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← inner_tangentSpace_vectorSpace]
      nlinarith [norm_nonneg z.1, norm_nonneg (φ z.1)] }

/-- **Unconditional `n = 1` rigidity**: on `ℝ²`, every minimal codimension-one foliation has
identically vanishing `shapeOpNormSq N`. -/
theorem shapeOpNormSq_eq_zero_of_minimal_fin_one {r : ℕ∞ω}
    {F : TauCeti.Foliation (𝓡 2) r (EuclideanSpace ℝ (Fin 2)) 1}
    {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin 2)),
      (v : TangentSpace (𝓡 2) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 1 N) (hN_unit : ∀ x, ‖N x‖ = 1)
    (hmin : ∀ x, leafMeanCurvature N x = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeOpNormSq N x = 0 := by
  let b' : OrthonormalBasis (Fin 1) ℝ (F.distribution x) :=
    (stdOrthonormalBasis ℝ (F.distribution x)).reindex (finCongr (F.finrank_distribution x))
  have htr : ⟪shapeOp N x (NormedSpace.fromTangentSpace x (b' 0).1),
      NormedSpace.fromTangentSpace x (b' 0).1⟫ = 0 := by
    have h := tangentialTrace_shapeOp_eq_mul_leafMeanCurvature (n := 1) le_rfl
      (hN.differentiable one_ne_zero x) hN_unit
    rw [hmin x, mul_zero, tangentialTrace_eq_sum_orthonormal (shapeOp N x) (hN_unit x)
      (b'.map (tangentToOrthogonalIsometry (hFN x))), Fin.sum_univ_one] at h
    exact h
  rw [shapeOpNormSq_eq_sum_sq hFN (hN.differentiable one_ne_zero x) hN_unit b',
    Fin.sum_univ_one, Fin.sum_univ_one, htr, zero_pow two_ne_zero]

/-- **Unconditional `n = 1` parallel-line rigidity**: every minimal codimension-one foliation of
`ℝ²` with `C¹` unit normal is a parallel-line foliation. -/
theorem isParallelHyperplaneFoliation_of_minimal_fin_one {r : ℕ∞ω}
    {F : TauCeti.Foliation (𝓡 2) r (EuclideanSpace ℝ (Fin 2)) 1}
    {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin 2)),
      (v : TangentSpace (𝓡 2) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 1 N) (hN_unit : ∀ x, ‖N x‖ = 1) (hmin : ∀ x, leafMeanCurvature N x = 0) :
    IsParallelHyperplaneFoliation F :=
  isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero hFN hN hN_unit
    (shapeOpNormSq_eq_zero_of_minimal_fin_one hFN hN hN_unit hmin)

end FlatLeafRigidity

/-! ### 3. Canonical Stable Bernstein properties (`PaperLib/CONJECTURES.md` pattern) -/

section StableBernstein

section HypersurfaceOperators

variable {n : ℕ} {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p)]

/-- **Intrinsic mean curvature** of a two-sided hypersurface immersion `ι : L → ℝ^{n+1}` with unit
normal `ν : L → ℝ^{n+1}`, defined basis-independently as `-(1 / n) tr ((dι_p)^* ∘ dν_p)`. -/
def hypersurfaceMeanCurvature (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) : ℝ :=
  -(LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
    ((mvfderiv (𝓡 n) ι p).adjoint.comp (mvfderiv (𝓡 n) ν p)).toLinearMap) / (n : ℝ)

theorem hypersurfaceMeanCurvature_def (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) :
    hypersurfaceMeanCurvature ι ν p = -(LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
      ((mvfderiv (𝓡 n) ι p).adjoint.comp (mvfderiv (𝓡 n) ν p)).toLinearMap) / (n : ℝ) := by
  rw [hypersurfaceMeanCurvature]

/-- Orthonormal-basis formula for `hypersurfaceMeanCurvature`. -/
theorem hypersurfaceMeanCurvature_eq_sum_orthonormal (ι ν : L → EuclideanSpace ℝ (Fin (n + 1)))
    (p : L) {α : Type*} [Fintype α] (b : OrthonormalBasis α ℝ (TangentSpace (𝓡 n) p)) :
    hypersurfaceMeanCurvature ι ν p =
      -(∑ i, ⟪mvfderiv (𝓡 n) ν p (b i), mvfderiv (𝓡 n) ι p (b i)⟫) / (n : ℝ) := by
  rw [hypersurfaceMeanCurvature_def, LinearMap.trace_eq_sum_inner _ b]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- **Squared norm of the second fundamental form** `|A_L|²(p) = tr ((dν_p)^* ∘ dν_p)`. -/
def hypersurfaceSecondFFNormSq (ν : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) : ℝ :=
  LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
    ((mvfderiv (𝓡 n) ν p).adjoint.comp (mvfderiv (𝓡 n) ν p)).toLinearMap

theorem hypersurfaceSecondFFNormSq_def (ν : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L) :
    hypersurfaceSecondFFNormSq ν p = LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
      ((mvfderiv (𝓡 n) ν p).adjoint.comp (mvfderiv (𝓡 n) ν p)).toLinearMap := by
  rw [hypersurfaceSecondFFNormSq]

/-- Orthonormal-basis formula `|A_L|²(p) = ∑_i ‖dν_p(b_i)‖²`. -/
theorem hypersurfaceSecondFFNormSq_eq_sum_orthonormal (ν : L → EuclideanSpace ℝ (Fin (n + 1)))
    (p : L) {α : Type*} [Fintype α] (b : OrthonormalBasis α ℝ (TangentSpace (𝓡 n) p)) :
    hypersurfaceSecondFFNormSq ν p = ∑ i, ‖mvfderiv (𝓡 n) ν p (b i)‖ ^ 2 := by
  rw [hypersurfaceSecondFFNormSq_def, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- **Stability of a two-sided minimal hypersurface**: `0 ≤ ∫_L (‖∇ u‖² - |A_L|² u²) dV_L` for
every compactly supported `C¹` function `u : L → ℝ`. -/
def IsStableMinimalHypersurface [IsManifold (𝓡 n) 1 L] [MeasurableSpace L] [BorelSpace L]
    [LindelofSpace L]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (ν : L → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ u : L → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 1 u → HasCompactSupport u →
    0 ≤ ∫ p, (‖mgradient (𝓡 n) u p‖ ^ 2 - hypersurfaceSecondFFNormSq ν p * (u p) ^ 2)
      ∂riemannianVolume (𝓡 n) L

@[simp, grind =] theorem isStableMinimalHypersurface_iff [IsManifold (𝓡 n) 1 L] [MeasurableSpace L]
    [BorelSpace L] [LindelofSpace L]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
    (ν : L → EuclideanSpace ℝ (Fin (n + 1))) :
    IsStableMinimalHypersurface ν ↔ ∀ u : L → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 1 u → HasCompactSupport u →
      0 ≤ ∫ p, (‖mgradient (𝓡 n) u p‖ ^ 2 - hypersurfaceSecondFFNormSq ν p * (u p) ^ 2)
        ∂riemannianVolume (𝓡 n) L := by rw [IsStableMinimalHypersurface]

section LeafAgreement

variable {r ιr : ℕ∞ω} {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
  {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {ι : L → EuclideanSpace ℝ (Fin (n + 1))}
  (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
    (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
  (hN_unit : ∀ x, ‖N x‖ = 1) (hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ιr ι)
  (hιr : ιr ≠ 0) (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p))

include hFN hN_unit hι hιr htan

/-- Agreement of `hypersurfaceMeanCurvature` along an isometric leaf immersion with
`leafMeanCurvature`. -/
theorem hypersurfaceMeanCurvature_comp_eq_leafMeanCurvature (hn : 1 ≤ n) {p : L}
    (hN : DifferentiableAt ℝ N (ι p)) :
    hypersurfaceMeanCurvature ι (N ∘ ι) p = leafMeanCurvature N (ι p) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let ψ := tangentEquivOrthogonal hFN hN_unit hι htan p
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  rw [hypersurfaceMeanCurvature_eq_sum_orthonormal ι (N ∘ ι) p b]
  have htr : (n : ℝ) * leafMeanCurvature N (ι p) =
      -(∑ i, ⟪mvfderiv (𝓡 n) (N ∘ ι) p (b i), mvfderiv (𝓡 n) ι p (b i)⟫) := by
    rw [← tangentialTrace_shapeOp_eq_mul_leafMeanCurvature hn hN hN_unit,
      tangentialTrace_eq_sum_orthonormal (shapeOp N (ι p)) (hN_unit (ι p)) (b.map ψ),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hN (hι.mdifferentiableAt hιr p) (b i),
      ← inner_neg_left, ← shapeOp_apply]; rfl
  rw [← htr, mul_div_cancel_left₀ _ hn0]

/-- Agreement of `hypersurfaceSecondFFNormSq` along an isometric leaf immersion with
`shapeOpNormSq`. -/
theorem hypersurfaceSecondFFNormSq_comp_eq_shapeOpNormSq {p : L} (hN : DifferentiableAt ℝ N (ι p)) :
    hypersurfaceSecondFFNormSq (N ∘ ι) p = shapeOpNormSq N (ι p) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let ψ := tangentEquivOrthogonal hFN hN_unit hι htan p
  let bD := (b.map ψ).map (tangentToOrthogonalIsometry (hFN (ι p))).symm
  rw [hypersurfaceSecondFFNormSq_eq_sum_orthonormal (N ∘ ι) p b,
    shapeOpNormSq_eq_sum_sq hFN hN hN_unit bD]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horth : shapeOp N (ι p) (mvfderiv (𝓡 n) ι p (b i)) ∈ (ℝ ∙ N (ι p))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (inner_shapeOp_normal hN hN_unit _)
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hN (hι.mdifferentiableAt hιr p) (b i),
    show fderiv ℝ N (ι p) (mvfderiv (𝓡 n) ι p (b i)) =
      -(shapeOp N (ι p) (mvfderiv (𝓡 n) ι p (b i))) by rw [shapeOp_apply, neg_neg], norm_neg]
  have hparseval := (b.map ψ).sum_sq_inner_left ⟨shapeOp N (ι p) (mvfderiv (𝓡 n) ι p (b i)), horth⟩
  change ‖(⟨shapeOp N (ι p) (mvfderiv (𝓡 n) ι p (b i)), horth⟩ : (ℝ ∙ N (ι p))ᗮ)‖ ^ 2 = _
  rw [← hparseval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoe (k : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p))) :
      NormedSpace.fromTangentSpace (ι p) (bD k).1 = mvfderiv (𝓡 n) ι p (b k) := by
    change NormedSpace.fromTangentSpace (ι p)
      ((NormedSpace.fromTangentSpace (ι p)).symm ((b.map ψ) k).1) = mvfderiv (𝓡 n) ι p (b k)
    rw [(NormedSpace.fromTangentSpace (ι p)).apply_symm_apply]; rfl
  rw [hcoe i, hcoe j, Submodule.coe_inner]; rfl

end LeafAgreement

end HypersurfaceOperators

/-- **Canonical Stable Bernstein Property in dimension `n`**: every complete connected smooth
two-sided stable minimal hypersurface `ι : L → ℝ^{n+1}` with unit normal `ν` has constant Gauss map
`ν`. Proved unconditionally for `n = 1` below, established for `2 ≤ n ≤ 6` in
`PaperLib.Geometry.Foliation.StableBernstein`, open in the critical dimension `n = 7`, and false
for `n ≥ 8`. -/
def StableBernsteinProperty (n : ℕ) : Prop :=
  ∀ (L : Type) [MetricSpace L] [CompleteSpace L] [ConnectedSpace L] [SigmaCompactSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    [RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsRiemannianManifold (𝓡 n) L] [MeasurableSpace L] [BorelSpace L]
    (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))),
    IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι → ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ν →
    (∀ p, ‖ν p‖ = 1) → (∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0) →
    (∀ p, hypersurfaceMeanCurvature ι ν p = 0) → IsStableMinimalHypersurface ν → ∀ p q, ν p = ν q

@[simp, grind =] theorem stableBernsteinProperty_iff (n : ℕ) :
    StableBernsteinProperty n ↔
      ∀ (L : Type) [MetricSpace L] [CompleteSpace L] [ConnectedSpace L] [SigmaCompactSpace L]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
        [RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p)]
        [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
          (fun p : L ↦ TangentSpace (𝓡 n) p)]
        [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
        [IsRiemannianManifold (𝓡 n) L] [MeasurableSpace L] [BorelSpace L]
        (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))),
        IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι → ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ν →
        (∀ p, ‖ν p‖ = 1) → (∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0) →
        (∀ p, hypersurfaceMeanCurvature ι ν p = 0) →
        IsStableMinimalHypersurface ν → ∀ p q, ν p = ν q := by rw [StableBernsteinProperty]

/-- **Canonical Stable Bernstein Property for Minimal Foliations in dimension `n`**: every smooth
transversely oriented minimal codimension-one foliation of `ℝ^{n+1}` is totally geodesic
(`∀ x, shapeOpNormSq N x = 0`). -/
def StableBernsteinFoliationProperty (n : ℕ) : Prop :=
  ∀ (F : TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n)
    (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
    ContDiff ℝ ∞ N → (∀ x, ‖N x‖ = 1) →
    (∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0) →
    (∀ x, leafMeanCurvature N x = 0) → ∀ x, shapeOpNormSq N x = 0

@[simp, grind =] theorem stableBernsteinFoliationProperty_iff (n : ℕ) :
    StableBernsteinFoliationProperty n ↔
      ∀ (F : TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n)
        (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
        ContDiff ℝ ∞ N → (∀ x, ‖N x‖ = 1) →
        (∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
          (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0) →
        (∀ x, leafMeanCurvature N x = 0) → ∀ x, shapeOpNormSq N x = 0 := by
  rw [StableBernsteinFoliationProperty]

/-- `StableBernsteinFoliationProperty n` is equivalent to every smooth minimal codimension-one
foliation of `ℝ^{n+1}` being a parallel-hyperplane foliation. -/
theorem stableBernsteinFoliationProperty_iff_isParallelHyperplaneFoliation (n : ℕ) :
    StableBernsteinFoliationProperty n ↔
      ∀ (F : TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n)
        (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
        ContDiff ℝ ∞ N → (∀ x, ‖N x‖ = 1) →
        (∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
          (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0) →
        (∀ x, leafMeanCurvature N x = 0) → IsParallelHyperplaneFoliation F := by
  rw [stableBernsteinFoliationProperty_iff]
  exact ⟨fun h F N hN hN_unit hFN hmin ↦ isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero hFN
      (hN.of_le (by simp)) hN_unit (h F N hN hN_unit hFN hmin),
    fun h F N hN hN_unit hFN hmin x ↦ shapeOpNormSq_eq_zero_of_isParallelHyperplaneFoliation hFN
      (hN.of_le (by simp)) hN_unit (h F N hN hN_unit hFN hmin) x⟩

private theorem eq_of_mvfderiv_eq_zero {n : ℕ} {L : Type*} [TopologicalSpace L] [ConnectedSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) 1 L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : L → E}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, E) 1 g) (h0 : ∀ p, mvfderiv (𝓡 n) g p = 0) (p q : L) :
    g p = g q := by
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    let φ := extChartAt (𝓡 n) x
    have hopen : IsOpen φ.target := isOpen_extChartAt_target (I := 𝓡 n) x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (φ x) (mem_extChartAt_target (I := 𝓡 n) x)
    filter_upwards [Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) x)
      ((continuousAt_extChartAt (I := 𝓡 n) x).preimage_mem_nhds (Metric.ball_mem_nhds (φ x) hr))]
      with y ⟨hys, hyb⟩
    have heq := (convex_ball (φ x) r).is_const_of_fderivWithin_eq_zero
      ((contMDiffOn_iff_contDiffOn.1 ((hg.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓡 n) x)).mono hball)).differentiableOn one_ne_zero)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; ext v
        rw [← TauCeti.mvfderiv_eq_fderiv_apply (g ∘ φ.symm) z v]
        have hmf := mvfderiv_comp_apply (I := 𝓡 n) (I' := 𝓡 n) z
          ((hg (φ.symm z)).mdifferentiableAt one_ne_zero)
          (((contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
            (hopen.mem_nhds (hball hz))).mdifferentiableAt one_ne_zero) v
        rwa [h0 (φ.symm z), zero_apply] at hmf) hyb (Metric.mem_ball_self hr)
    dsimp only [Function.comp_apply] at heq
    rwa [φ.left_inv hys, φ.left_inv (mem_extChartAt_source (I := 𝓡 n) x)] at heq
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p) (mem_univ q)

/-- If a `C¹` map `ι : L → ℝ^{n+1}` on a connected smooth manifold has constant orthogonal unit
normal `ν`, then `Set.range ι` lies inside the affine hyperplane through `ι p₀`. -/
theorem range_subset_affineHyperplane_of_normal_const {n : ℕ} {L : Type*} [TopologicalSpace L]
    [ConnectedSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) 1 L]
    {ι ν : L → EuclideanSpace ℝ (Fin (n + 1))} (hι : ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ι)
    (horth : ∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0)
    (hconst : ∀ p q, ν p = ν q) (p₀ : L) :
    Set.range ι ⊆ TauCeti.affineHyperplane (ν p₀) ⟪ν p₀, ι p₀⟫ := by
  rintro _ ⟨p, rfl⟩; rw [TauCeti.mem_affineHyperplane_iff]
  refine eq_of_mvfderiv_eq_zero (n := n) ((innerSL ℝ (ν p₀)).contDiff.contMDiff.comp hι)
    (fun q ↦ ?_) p p₀
  ext v
  have hcomp := (innerSL ℝ (ν p₀)).mvfderiv_comp_apply ((hι q).mdifferentiableAt one_ne_zero) v
  change mvfderiv (𝓡 n) ((innerSL ℝ (ν p₀)) ∘ ι) q v = 0
  rw [hcomp, innerSL_apply_apply, hconst p₀ q]; exact horth q v

/-- **Conditional leaf-to-foliation rigidity**: under `StableBernsteinProperty n` (`1 ≤ n`), if `F`
is a minimal codimension-one foliation of `ℝ^{n+1}` with `C²` unit normal `N` and `ι p` lies on a
complete connected smooth leaf isometric immersion `(L, ι)` tangent to `F`, then
`shapeOpNormSq N (ι p) = 0`. -/
theorem shapeOpNormSq_eq_zero_of_stableBernsteinProperty {n : ℕ} (hn : 1 ≤ n)
    (hSB : StableBernsteinProperty n) {r : ℕ∞ω}
    {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1) (hmin : ∀ x, leafMeanCurvature N x = 0)
    {L : Type} [MetricSpace L] [CompleteSpace L] [ConnectedSpace L] [SigmaCompactSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    [RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsRiemannianManifold (𝓡 n) L] [MeasurableSpace L] [BorelSpace L]
    {ι : L → EuclideanSpace ℝ (Fin (n + 1))}
    (hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι)
    (htan : ∀ p v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v ∈ F.distribution (ι p)) (p : L) :
    shapeOpNormSq N (ι p) = 0 := by
  have hν_cmd : ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 (N ∘ ι) :=
    (hN.of_le (by norm_num)).contMDiff.comp (hι.contMDiff.of_le (by norm_num))
  have hν_min (q : L) : hypersurfaceMeanCurvature ι (N ∘ ι) q = 0 := by
    rw [hypersurfaceMeanCurvature_comp_eq_leafMeanCurvature hFN hN_unit hι (by norm_num) htan hn
      (hN.differentiable (by norm_num) (ι q)), hmin (ι q)]
  have hν_stab : IsStableMinimalHypersurface (N ∘ ι) := by
    rw [isStableMinimalHypersurface_iff]; intro u hu huc
    rw [show (fun q ↦ ‖mgradient (𝓡 n) u q‖ ^ 2 - hypersurfaceSecondFFNormSq (N ∘ ι) q * (u q) ^ 2)
      = fun q ↦ ‖mgradient (𝓡 n) u q‖ ^ 2 - shapeOpNormSq N (ι q) * (u q) ^ 2 from funext fun q ↦ by
        rw [hypersurfaceSecondFFNormSq_comp_eq_shapeOpNormSq hFN hN_unit hι (by norm_num) htan
          (hN.differentiable (by norm_num) (ι q))]]
    exact (isStableMinimalLeaf_iff N ι).1
      (isStableMinimalLeaf_of_minimal hn hFN hN hN_unit hmin hι htan) u hu huc
  have hconst := (stableBernsteinProperty_iff n).1 hSB L ι (N ∘ ι) hι hν_cmd
    (fun q ↦ hN_unit (ι q)) (fun q v ↦ (hFN (ι q) _).1 (htan q v)) hν_min hν_stab
  rw [← hypersurfaceSecondFFNormSq_comp_eq_shapeOpNormSq hFN hN_unit hι (by norm_num) htan
    (hN.differentiable (by norm_num) (ι p)), hypersurfaceSecondFFNormSq_def,
    show N ∘ ι = fun _ ↦ N (ι p) from funext fun q ↦ hconst q p, mvfderiv_const]; simp

/-- **Conditional parallel-hyperplane rigidity**: under `StableBernsteinProperty n` (`1 ≤ n`),
every minimal codimension-one foliation of `ℝ^{n+1}` whose leaves are covered by complete connected
smooth isometric immersions is a parallel-hyperplane foliation. -/
theorem isParallelHyperplaneFoliation_of_stableBernsteinProperty {n : ℕ} (hn : 1 ≤ n)
    (hSB : StableBernsteinProperty n) {r : ℕ∞ω}
    {F : TauCeti.Foliation (𝓡 (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1))) n}
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1) (hmin : ∀ x, leafMeanCurvature N x = 0)
    (hcover : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∃ (L : Type) (_ : MetricSpace L) (_ : CompleteSpace L) (_ : ConnectedSpace L)
        (_ : SigmaCompactSpace L) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L)
        (_ : IsManifold (𝓡 n) ∞ L) (_ : RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
          (fun p : L ↦ TangentSpace (𝓡 n) p))
        (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
          (fun p : L ↦ TangentSpace (𝓡 n) p))
        (_ : IsRiemannianManifold (𝓡 n) L) (_ : MeasurableSpace L) (_ : BorelSpace L)
        (ι : L → EuclideanSpace ℝ (Fin (n + 1))) (p : L),
        PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι ∧
        (∀ q v, mfderiv (𝓡 n) (𝓡 (n + 1)) ι q v ∈ F.distribution (ι q)) ∧ ι p = x) :
    IsParallelHyperplaneFoliation F := by
  refine isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero hFN (hN.of_le (by norm_num))
    hN_unit fun x ↦ ?_
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, ι, p, hι, htan, rfl⟩ := hcover x
  exact shapeOpNormSq_eq_zero_of_stableBernsteinProperty hn hSB hFN hN hN_unit hmin hι htan p

/-- **Unconditional (under standard Lean axioms) `n = 1` Stable Bernstein theorem**: every connected
two-sided minimal curve in `ℝ²` has constant unit normal. -/
theorem stableBernsteinProperty_one : StableBernsteinProperty 1 := by
  rw [stableBernsteinProperty_iff]
  intro L _ _ _ _ _ _ _ _ _ _ _ _ ι ν hι hν hν_unit horth hmin _ p q
  refine eq_of_mvfderiv_eq_zero (n := 1) hν (fun x ↦ ?_) p q
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) x)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)))
  let e : TangentSpace (𝓡 1) x := b 0
  let t : EuclideanSpace ℝ (Fin 2) := mvfderiv (𝓡 1) ι x e
  have ht_norm : ‖t‖ = 1 := by
    rw [show ‖t‖ = ‖mfderiv (𝓡 1) (𝓡 2) ι x e‖ from
      (norm_mfderiv_eq_norm_mvfderiv (F := EuclideanSpace ℝ (Fin 2)) _ _ _).symm,
      hι.norm_mfderiv, b.orthonormal.1 0]
  have hdn_t : ⟪mvfderiv (𝓡 1) ν x e, t⟫ = 0 := by
    have h := hmin x; rw [hypersurfaceMeanCurvature_eq_sum_orthonormal ι ν x b] at h
    simpa [e, t] using h
  have hdn_ν : ⟪mvfderiv (𝓡 1) ν x e, ν x⟫ = 0 := by
    have h0 := congrArg (fun f : L → ℝ ↦ mvfderiv (𝓡 1) f x e)
      (funext fun y ↦ by rw [real_inner_self_eq_norm_sq, hν_unit y, one_pow] :
        (fun y ↦ ⟪ν y, ν y⟫) = fun _ ↦ (1 : ℝ))
    rw [mvfderiv_const, zero_apply,
      TauCeti.mvfderiv_inner_apply ((hν x).mdifferentiableAt one_ne_zero)
        ((hν x).mdifferentiableAt one_ne_zero),
      real_inner_comm (mvfderiv (𝓡 1) ν x e) (ν x)] at h0; linarith
  have horth2 : Orthonormal ℝ ![t, ν x] := by
    have hνt : ⟪ν x, t⟫ = 0 := horth x e
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [ht_norm, hν_unit x, hνt, real_inner_comm]
  let B : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk horth2 (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card horth2.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]).ge
  have hdn_zero : mvfderiv (𝓡 1) ν x e = 0 := by
    have hrep := (B.sum_repr' (mvfderiv (𝓡 1) ν x e)).symm
    rw [Fin.sum_univ_two, show B 0 = t by simp [B], show B 1 = ν x by simp [B],
      real_inner_comm (mvfderiv (𝓡 1) ν x e) t, hdn_t,
      real_inner_comm (mvfderiv (𝓡 1) ν x e) (ν x), hdn_ν] at hrep; simpa using hrep
  ext v
  rw [show v = ⟪e, v⟫ • e by simpa [e] using (b.sum_repr' v).symm, map_smul, hdn_zero, smul_zero,
    zero_apply]

/-- **Unconditional (under standard Lean axioms) `n = 1` Stable Bernstein property for foliations**.
-/
theorem stableBernsteinFoliationProperty_one : StableBernsteinFoliationProperty 1 := by
  rw [stableBernsteinFoliationProperty_iff]
  exact fun _ _ hN hN_unit hFN hmin x ↦
    shapeOpNormSq_eq_zero_of_minimal_fin_one hFN (hN.of_le (by simp)) hN_unit hmin x

end StableBernstein

/-! ### 4. Graphical vertical-translate foliations: `n ≤ 7` rigidity and `n ≥ 8` counterexamples -/

section GraphTranslateFoliation

variable {n : ℕ}

/-- Horizontal projection `ℝ^{n+1} →L[ℝ] ℝⁿ` dropping the last coordinate `Fin.last n`. -/
def graphBaseProj (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ y i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Coordinate evaluation of `graphBaseProj`. -/
@[simp, grind =]
theorem graphBaseProj_apply (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    graphBaseProj n y i = y i.castSucc := by rw [graphBaseProj]; rfl

@[simp] theorem graphBaseProj_single_castSucc (i : Fin n) (a : ℝ) :
    graphBaseProj n (EuclideanSpace.single i.castSucc a) = EuclideanSpace.single i a := by
  ext j; simp [EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem graphBaseProj_single_last (a : ℝ) :
    graphBaseProj n (EuclideanSpace.single (Fin.last n) a) = 0 := by
  ext j; simp [EuclideanSpace.single, Fin.castSucc_ne_last j]

@[simp] theorem graphBaseProj_graphImmersion (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : graphBaseProj n (TauCeti.graphImmersion u x) = x := by
  ext i; simp

private theorem graphBaseProj_adjoint_castSucc (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (graphBaseProj n).adjoint x i.castSucc = x i := by
  simpa [EuclideanSpace.inner_single_left] using
    (graphBaseProj n).adjoint_inner_right (EuclideanSpace.single i.castSucc (1 : ℝ)) x

private theorem graphBaseProj_adjoint_last (x : EuclideanSpace ℝ (Fin n)) :
    (graphBaseProj n).adjoint x (Fin.last n) = 0 := by
  simpa [EuclideanSpace.inner_single_left] using
    (graphBaseProj n).adjoint_inner_right (EuclideanSpace.single (Fin.last n) (1 : ℝ)) x

/-- The **vertical-translate upward unit normal field** `N_u(x, t) = ν_u(x)` on `ℝ^{n+1}`. -/
def graphTranslateNormal (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  TauCeti.graphUpwardNormal u (graphBaseProj n y)

/-- Definitional formula for `graphTranslateNormal`. -/
theorem graphTranslateNormal_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    graphTranslateNormal u y = TauCeti.graphUpwardNormal u (graphBaseProj n y) := by
  rw [graphTranslateNormal]

/-- `graphTranslateNormal u` has unit Euclidean norm everywhere. -/
theorem norm_graphTranslateNormal_eq_one (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ‖graphTranslateNormal u y‖ = 1 := by
  rw [graphTranslateNormal]; exact TauCeti.norm_graphUpwardNormal_eq_one u (graphBaseProj n y)

private theorem contDiff_grad_coord {r : ℕ∞ω} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (r + 1) u) (i : Fin n) : ContDiff ℝ r (fun x ↦ (∇ u x) i) := by
  rw [show (fun x ↦ (∇ u x) i) = fun x ↦ ⟪∇ u x, EuclideanSpace.single i (1 : ℝ)⟫ from
    funext fun x ↦ by rw [EuclideanSpace.inner_single_right]; simp]
  exact (hu.gradient_right le_rfl).inner ℝ contDiff_const

private theorem contDiff_graphUpwardNormal {r : ℕ∞ω} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (r + 1) u) : ContDiff ℝ r (TauCeti.graphUpwardNormal u) := by
  have hgrad : ContDiff ℝ r (∇ u) := hu.gradient_right le_rfl
  have hinv : ContDiff ℝ r (fun x ↦ (TauCeti.graphAreaElement u x)⁻¹) :=
    ((show ContDiff ℝ r (TauCeti.graphAreaElement u) by
      rw [TauCeti.graphAreaElement_def]
      exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp hgrad)).sqrt fun _ ↦ by
        dsimp only [Function.comp_apply]; positivity).inv fun x ↦
      TauCeti.graphAreaElement_ne_zero u x)
  rw [show TauCeti.graphUpwardNormal u = fun x ↦
      -(TauCeti.graphAreaElement u x)⁻¹ • (graphBaseProj n).adjoint (∇ u x) +
      (TauCeti.graphAreaElement u x)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ) from
    funext fun x ↦ by
      ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [graphBaseProj_adjoint_last, EuclideanSpace.single]
      · simp [graphBaseProj_adjoint_castSucc, EuclideanSpace.single, Fin.castSucc_ne_last]]
  exact (hinv.neg.smul ((graphBaseProj n).adjoint.contDiff.comp hgrad)).add
    (hinv.smul contDiff_const)

/-- Smoothness of `graphTranslateNormal u` for a `C^(r+1)` height function `u : ℝⁿ → ℝ`. -/
theorem contDiff_graphTranslateNormal {r : ℕ∞ω} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (r + 1) u) : ContDiff ℝ r (graphTranslateNormal u) :=
  (contDiff_graphUpwardNormal hu).comp (graphBaseProj n).contDiff

private def graphHeightDefect (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := y (Fin.last n) - u (graphBaseProj n y)

private theorem contDiff_graphHeightDefect {r : ℕ∞ω} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ r u) : ContDiff ℝ r (graphHeightDefect u) := by
  rw [show graphHeightDefect u = fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ), y⟫ - u (graphBaseProj n y) from
    funext fun y ↦ by simp [graphHeightDefect, EuclideanSpace.inner_single_left]]
  exact (contDiff_const.inner ℝ contDiff_id).sub (hu.comp (graphBaseProj n).contDiff)

private theorem hasFDerivAt_graphHeightDefect {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hu : DifferentiableAt ℝ u (graphBaseProj n y)) :
    HasFDerivAt (graphHeightDefect u)
      (TauCeti.graphAreaElement u (graphBaseProj n y) •
        innerSL ℝ (graphTranslateNormal u y)) y := by
  have hlast : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z (Fin.last n))
      (innerSL ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ))) y := by
    rw [show (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z (Fin.last n)) =
        innerSL ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ)) from
      funext fun z ↦ by rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp]
    exact (innerSL ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ))).hasFDerivAt
  refine (hlast.sub (hu.hasFDerivAt.comp y (graphBaseProj n).hasFDerivAt)).congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
  rw [graphTranslateNormal_def, PiLp.inner_apply, Fin.sum_univ_castSucc,
    ← inner_gradient_left (f := u) (x := graphBaseProj n y), PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, TauCeti.graphUpwardNormal_castSucc,
    TauCeti.graphUpwardNormal_last, graphBaseProj_apply]
  have hv := TauCeti.graphAreaElement_ne_zero u (graphBaseProj n y)
  rw [mul_add, Finset.mul_sum,
    show TauCeti.graphAreaElement u (graphBaseProj n y) *
        (v (Fin.last n) * (TauCeti.graphAreaElement u (graphBaseProj n y))⁻¹) = v (Fin.last n) by
      field_simp [hv],
    show ∑ i : Fin n, TauCeti.graphAreaElement u (graphBaseProj n y) *
        (v i.castSucc * (-(TauCeti.graphAreaElement u (graphBaseProj n y))⁻¹ *
          (∇ u (graphBaseProj n y)) i)) = -(∑ i : Fin n, v i.castSucc * (∇ u (graphBaseProj n y)) i)
      by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hv]]
  ring

private def graphTranslateDistribution (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Submodule ℝ (TangentSpace (𝓡 (n + 1)) y) :=
  ((ℝ ∙ graphTranslateNormal u y)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))).map
    (NormedSpace.fromTangentSpace y).symm.toLinearMap

private theorem mem_graphTranslateDistribution_iff (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y v : EuclideanSpace ℝ (Fin (n + 1))) :
    (v : TangentSpace (𝓡 (n + 1)) y) ∈ graphTranslateDistribution u y ↔
      ⟪graphTranslateNormal u y, v⟫ = 0 := by
  constructor
  · rintro ⟨w, hw, hwv⟩
    have hEq : w = v := by
      have h := congrArg (NormedSpace.fromTangentSpace y) hwv
      exact ((NormedSpace.fromTangentSpace y).apply_symm_apply w).symm.trans h
    exact hEq ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
  · exact fun hv ↦ ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv, rfl⟩

/-- **Vertical-translate graphical foliation**: for any smooth entire `u : ℝⁿ → ℝ`, the smooth
codimension-one foliation of `ℝ^{n+1}` orthogonal to `graphTranslateNormal u`. -/
def graphTranslateFoliation {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u) :
    TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n where
  one_le := by simp
  distribution := graphTranslateDistribution u
  isContMDiffDistribution := by
    let X : Fin n → (y : EuclideanSpace ℝ (Fin (n + 1))) → TangentSpace (𝓡 (n + 1)) y :=
      fun i y ↦ (NormedSpace.fromTangentSpace y).symm
        (EuclideanSpace.single i.castSucc (1 : ℝ) +
          (∇ u (graphBaseProj n y) i) • EuclideanSpace.single (Fin.last n) (1 : ℝ))
    have hX_orth (i : Fin n) (y : EuclideanSpace ℝ (Fin (n + 1))) :
        ⟪graphTranslateNormal u y, NormedSpace.fromTangentSpace y (X i y)⟫ = 0 := by
      change ⟪graphTranslateNormal u y, EuclideanSpace.single i.castSucc (1 : ℝ) +
        (∇ u (graphBaseProj n y) i) • EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫ = 0
      rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right]
      simp only [graphTranslateNormal_def, TauCeti.graphUpwardNormal_castSucc,
        TauCeti.graphUpwardNormal_last, one_mul, conj_trivial]; ring
    have hX_li (y : EuclideanSpace ℝ (Fin (n + 1))) :
        LinearIndependent ℝ (fun i : Fin n ↦ X i y) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hXj (j : Fin n) :
          graphBaseProj n (NormedSpace.fromTangentSpace y (X j y)) =
            EuclideanSpace.single j (1 : ℝ) := by
        change graphBaseProj n (EuclideanSpace.single j.castSucc (1 : ℝ) +
          (∇ u (graphBaseProj n y) j) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) = _
        simp [map_add, map_smul]
      have hproj := congrArg (fun v ↦ graphBaseProj n (NormedSpace.fromTangentSpace y v)) hg
      simp only [map_sum, map_smul, map_zero, hXj] at hproj
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hproj
      simpa [EuclideanSpace.single, Pi.single_apply] using hi
    exact TauCeti.IsDistributionFrameOn.isContMDiffDistribution (D := graphTranslateDistribution u)
      (X := X)
      { contMDiffOn := fun i ↦ (contMDiff_vectorSpace_iff_contDiff.2 <| contDiff_const.add <|
          ((contDiff_grad_coord (r := ∞) (by simpa using hu) i).comp
            (graphBaseProj n).contDiff).smul contDiff_const).contMDiffOn
        linearIndependent := fun {y} _ ↦ hX_li y
        span_eq := fun {y} _ ↦ by
          have hle : Submodule.span ℝ (Set.range fun i : Fin n ↦ X i y) ≤
              graphTranslateDistribution u y := Submodule.span_le.2 <| by
            rintro _ ⟨i, rfl⟩; exact (mem_graphTranslateDistribution_iff u y _).2 (hX_orth i y)
          have hne : graphTranslateNormal u y ≠ 0 := fun h0 ↦ by
            have h1 := norm_graphTranslateNormal_eq_one u y
            rw [h0, norm_zero] at h1; norm_num at h1
          have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ graphTranslateNormal u y)
          rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum
          have hmap : Module.finrank ℝ (graphTranslateDistribution u y) =
              Module.finrank ℝ (ℝ ∙ graphTranslateNormal u y)ᗮ :=
            (LinearEquiv.finrank_eq
              (((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toLinearEquiv).submoduleMap
                (ℝ ∙ graphTranslateNormal u y)ᗮ)).symm
          exact Submodule.eq_of_le_of_finrank_eq hle
            (by rw [finrank_span_eq_card (hX_li y), Fintype.card_fin]; omega) }
  isInvolutiveDistribution := by
    rw [TauCeti.isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD x hx
    let V₀ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ V y
    let W₀ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ W y
    have hV_diff : DifferentiableAt ℝ V₀ x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.1
        ((hV x hx).mdifferentiableAt (hU.mem_nhds hx))
    have hW_diff : DifferentiableAt ℝ W₀ x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.1
        ((hW x hx).mdifferentiableAt (hU.mem_nhds hx))
    have hfd_h (y : EuclideanSpace ℝ (Fin (n + 1))) :=
      (hasFDerivAt_graphHeightDefect (hu.differentiable (by simp) (graphBaseProj n y))).fderiv
    have hfZ (Z₀ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (hZD : ∀ y ∈ U, (Z₀ y : TangentSpace (𝓡 (n + 1)) y) ∈ graphTranslateDistribution u y) :
        (fun y ↦ fderiv ℝ (graphHeightDefect u) y (Z₀ y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hfd_h y, smul_apply, innerSL_apply_apply, smul_eq_mul,
        (mem_graphTranslateDistribution_iff u y (Z₀ y)).1 (hZD y hy), mul_zero]
    have hbr := fderiv_apply_lieBracket (𝕜 := ℝ) (V := V₀) (W := W₀)
      (contDiff_graphHeightDefect (r := (2 : ℕ∞ω)) (hu.of_le (by simp))).contDiffAt
      (by simp [minSmoothness_of_isRCLikeNormedField]) hV_diff hW_diff
    rw [(hfZ W₀ hWD).fderiv_eq, (hfZ V₀ hVD).fderiv_eq, fderiv_const_apply, hfd_h x] at hbr
    simp only [zero_apply, sub_self, smul_apply, innerSL_apply_apply, smul_eq_mul] at hbr
    exact (mem_graphTranslateDistribution_iff u x _).2 <| by
      rw [show (mlieBracket (𝓡 (n + 1)) V W x : EuclideanSpace ℝ (Fin (n + 1))) =
        lieBracket ℝ V₀ W₀ x from congrFun mlieBracket_eq_lieBracket x]
      exact (mul_eq_zero.1 hbr).resolve_left
        (TauCeti.graphAreaElement_ne_zero u (graphBaseProj n x))

/-- The tangent distribution of `graphTranslateFoliation hu` is orthogonal to
`graphTranslateNormal u`. -/
@[simp, grind =]
theorem mem_distribution_graphTranslateFoliation_iff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ u) (y v : EuclideanSpace ℝ (Fin (n + 1))) :
    (v : TangentSpace (𝓡 (n + 1)) y) ∈ (graphTranslateFoliation hu).distribution y ↔
      ⟪graphTranslateNormal u y, v⟫ = 0 := by
  rw [graphTranslateFoliation]; exact mem_graphTranslateDistribution_iff u y v

/-- Explicit leaf description: `(graphTranslateFoliation hu).leaf x` is the vertical translate
`{y | y (Fin.last n) - u (graphBaseProj n y) = x (Fin.last n) - u (graphBaseProj n x)}`. -/
theorem leaf_graphTranslateFoliation {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (graphTranslateFoliation hu).leaf x =
      {y | y (Fin.last n) - u (graphBaseProj n y) = x (Fin.last n) - u (graphBaseProj n x)} := by
  ext y; rw [(graphTranslateFoliation hu).mem_leaf]
  change (graphTranslateFoliation hu).SameLeaf x y ↔ graphHeightDefect u y = graphHeightDefect u x
  constructor
  · intro hxy
    have hlc : IsLeafConstant (graphTranslateFoliation hu) (graphHeightDefect u) :=
      (isLeafConstant_iff_forall_fderiv_eq_zero
        (contDiff_graphHeightDefect (hu.of_le (by simp)))).2 fun z v hv ↦ by
        have hfd := hasFDerivAt_graphHeightDefect (hu.differentiable (by simp) (graphBaseProj n z))
        rw [hfd.fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul,
          (mem_distribution_graphTranslateFoliation_iff hu z v).1 hv, mul_zero]
    exact ((isLeafConstant_iff (graphTranslateFoliation hu) _).1 hlc x y hxy).symm
  · intro hy
    let c : ℝ := graphHeightDefect u x
    let p : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ (1 - t) • graphBaseProj n x + t • graphBaseProj n y
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun t ↦ TauCeti.graphImmersion u (p t) + c • EuclideanSpace.single (Fin.last n) (1 : ℝ)
    have hγ_cd : ContDiff ℝ 1 γ := by
      have hgi : ContDiff ℝ 1 (TauCeti.graphImmersion u) := by
        rw [show TauCeti.graphImmersion u = fun z ↦
            (graphBaseProj n).adjoint z + (u z) • EuclideanSpace.single (Fin.last n) (1 : ℝ) from
          funext fun z ↦ by
            ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp [graphBaseProj_adjoint_last, EuclideanSpace.single]
            · simp [graphBaseProj_adjoint_castSucc, EuclideanSpace.single, Fin.castSucc_ne_last]]
        exact (graphBaseProj n).adjoint.contDiff.add ((hu.of_le (by simp)).smul contDiff_const)
      exact (hgi.comp (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const))).add contDiff_const
    have hhγ (t : ℝ) : graphHeightDefect u (γ t) = c := by
      simp [graphHeightDefect, show graphBaseProj n (γ t) = p t by simp [γ, map_add, map_smul],
        γ, EuclideanSpace.single]
    refine (TauCeti.Foliation.joinedByTangentCurve_iff.2 ⟨γ, hγ_cd.contDiffOn.contMDiffOn,
      fun t ht ↦ ?_,
      by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
         · simp [γ, p, c, graphHeightDefect, EuclideanSpace.single]
         · simp [γ, p, EuclideanSpace.single, Fin.castSucc_ne_last],
      by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
         · simp [γ, p, c, EuclideanSpace.single]; dsimp only [graphHeightDefect] at hy ⊢; linarith
         · simp [γ, p, EuclideanSpace.single, Fin.castSucc_ne_last]⟩).sameLeaf
    rw [curveVelocityWithin_eq_derivWithin]
    refine (mem_distribution_graphTranslateFoliation_iff hu (γ t) _).2 ?_
    have hfd := hasFDerivAt_graphHeightDefect (hu.differentiable (by simp) (graphBaseProj n (γ t)))
    have hder := (hfd.comp_hasDerivWithinAt t
      ((hγ_cd.differentiable one_ne_zero t).differentiableWithinAt.hasDerivWithinAt)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [show graphHeightDefect u ∘ γ = Function.const ℝ c from funext hhγ,
      derivWithin_const, smul_apply, innerSL_apply_apply, smul_eq_mul] at hder
    exact (mul_eq_zero.1 hder.symm).resolve_left
      (TauCeti.graphAreaElement_ne_zero u (graphBaseProj n (γ t)))

/-- **Divergence identity for graphical vertical-translate normals**:
`divVec (graphTranslateNormal u) y = -TauCeti.graphMeanCurvature u (graphBaseProj n y)`. -/
theorem divVec_graphTranslateNormal {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    divVec (graphTranslateNormal u) y = -TauCeti.graphMeanCurvature u (graphBaseProj n y) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hN_diff : DifferentiableAt ℝ (TauCeti.graphUpwardNormal u) (graphBaseProj n y) :=
    (contDiff_graphUpwardNormal (by simpa only [one_add_one_eq_two] using hu)).differentiable
      one_ne_zero _
  rw [divVec_eq_sum_orthonormal _ y b, Fin.sum_univ_castSucc,
    TauCeti.graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu.contDiffAt,
    ← Finset.sum_neg_distrib]
  have hfd_comp : fderiv ℝ (graphTranslateNormal u) y =
      (fderiv ℝ (TauCeti.graphUpwardNormal u) (graphBaseProj n y)).comp (graphBaseProj n) :=
    (hN_diff.hasFDerivAt.comp y (graphBaseProj n).hasFDerivAt).fderiv
  rw [show ⟪fderiv ℝ (graphTranslateNormal u) y (b (Fin.last n)), b (Fin.last n)⟫ = 0 by
    rw [hfd_comp, ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply,
      graphBaseProj_single_last, map_zero, inner_zero_left], add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfd_comp, ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply,
    graphBaseProj_single_castSucc, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have heval := congrArg
    (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i (1 : ℝ)))
    ((innerSL ℝ (EuclideanSpace.single i.castSucc (1 : ℝ))).hasFDerivAt.comp
      (graphBaseProj n y) hN_diff.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, one_mul, conj_trivial] at heval
  rw [← heval, show (innerSL ℝ (EuclideanSpace.single i.castSucc (1 : ℝ))) ∘
        TauCeti.graphUpwardNormal u = -(fun z ↦ (∇ u z) i / TauCeti.graphAreaElement u z) from
      funext fun z ↦ by
        simp only [Function.comp_apply, Pi.neg_apply, innerSL_apply_apply,
          EuclideanSpace.inner_single_left, one_mul, conj_trivial,
          TauCeti.graphUpwardNormal_castSucc, div_eq_inv_mul, neg_mul], fderiv_neg, neg_apply]

/-- **Mean curvature of a vertical-translate graphical foliation**:
`leafMeanCurvature (graphTranslateNormal u) y = graphMeanCurvature u (graphBaseProj n y) / n`. -/
theorem leafMeanCurvature_graphTranslateFoliation {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    leafMeanCurvature (graphTranslateNormal u) y =
      TauCeti.graphMeanCurvature u (graphBaseProj n y) / (n : ℝ) := by
  rw [leafMeanCurvature_euclideanSpace, divVec_graphTranslateNormal hu y, neg_neg]

/-- Every `C²` entire minimal graph `u` has `leafMeanCurvature (graphTranslateNormal u) = 0`. -/
theorem leafMeanCurvature_graphTranslateFoliation_eq_zero_of_minimal
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x, TauCeti.graphMeanCurvature u x = 0) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    leafMeanCurvature (graphTranslateNormal u) y = 0 := by
  rw [leafMeanCurvature_graphTranslateFoliation hu y, hH, zero_div]

/-- `graphTranslateFoliation hu` is a parallel-hyperplane foliation iff `u` is globally affine. -/
theorem isParallelHyperplaneFoliation_graphTranslateFoliation_iff_isAffineGraphFun
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsParallelHyperplaneFoliation (graphTranslateFoliation hu) ↔ TauCeti.IsAffineGraphFun u := by
  constructor
  · intro hpar
    obtain ⟨ν, _, hleaf⟩ := (isParallelHyperplaneFoliation_iff _).1 hpar
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := TauCeti.graphImmersion u 0
    have hmem_graph (x : EuclideanSpace ℝ (Fin n)) :
        TauCeti.graphImmersion u x ∈ (graphTranslateFoliation hu).leaf x₀ := by
      rw [leaf_graphTranslateFoliation hu x₀]; simp [x₀]
    have hν_last : ν (Fin.last n) ≠ 0 := fun h0 ↦ by
      let y₁ : EuclideanSpace ℝ (Fin (n + 1)) := x₀ + EuclideanSpace.single (Fin.last n) (1 : ℝ)
      have hy₁ : y₁ ∈ TauCeti.affineHyperplane ν ⟪ν, x₀⟫ := by
        rw [TauCeti.mem_affineHyperplane_iff, inner_add_right, EuclideanSpace.inner_single_right,
          one_mul, conj_trivial, h0, add_zero]
      rw [← hleaf x₀, leaf_graphTranslateFoliation hu x₀] at hy₁
      have hy₁' : y₁ (Fin.last n) - u (graphBaseProj n y₁) =
          x₀ (Fin.last n) - u (graphBaseProj n x₀) := hy₁
      rw [show graphBaseProj n y₁ = 0 by simp [y₁, x₀, map_add],
        show y₁ (Fin.last n) = u 0 + 1 by simp [y₁, x₀, EuclideanSpace.single]] at hy₁'
      simp [x₀] at hy₁'
    let c : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ -(ν (Fin.last n))⁻¹ * ν i.castSucc
    rw [TauCeti.isAffineGraphFun_iff]; refine ⟨u 0, c, fun x ↦ ?_⟩
    have hx := hmem_graph x
    rw [hleaf x₀, TauCeti.mem_affineHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_castSucc,
      PiLp.inner_apply, Fin.sum_univ_castSucc] at hx
    simp only [x₀, RCLike.inner_apply, conj_trivial, TauCeti.graphImmersion_castSucc,
      TauCeti.graphImmersion_last, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [show ⟪c, x⟫ = -(ν (Fin.last n))⁻¹ * ∑ i : Fin n, x i * ν i.castSucc by
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [c, RCLike.inner_apply, conj_trivial]; ring]
    have hsub := congrArg (· * (ν (Fin.last n))⁻¹)
      (by linarith : (u x - u 0) * ν (Fin.last n) = -(∑ i : Fin n, x i * ν i.castSucc))
    simp only [mul_assoc, mul_inv_cancel₀ hν_last, mul_one] at hsub; linarith
  · intro haff
    refine isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero
      (mem_distribution_graphTranslateFoliation_iff hu)
      ((contDiff_graphTranslateNormal (r := ∞) (by simpa using hu)).of_le (by simp))
      (norm_graphTranslateNormal_eq_one u) fun x ↦ ?_
    rw [shapeOpNormSq_def, shapeOp_def, show graphTranslateNormal u =
      fun _ ↦ TauCeti.graphUpwardNormal u 0 from
        funext fun y ↦ haff.graphUpwardNormal_eq_origin (graphBaseProj n y),
      fderiv_const_apply]; simp

/-- **Unconditional (under standard Lean axioms) `n ≤ 7` rigidity for minimal graphical
  foliations**:
for `n ≤ 7`, every smooth vertical-translate graphical foliation with vanishing mean curvature is a
parallel-hyperplane foliation. -/
theorem isParallelHyperplaneFoliation_graphTranslateFoliation_of_le_seven (hn : n ≤ 7)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hmin : ∀ y, leafMeanCurvature (graphTranslateNormal u) y = 0) :
    IsParallelHyperplaneFoliation (graphTranslateFoliation hu) := by
  rw [isParallelHyperplaneFoliation_graphTranslateFoliation_iff_isAffineGraphFun hu]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact TauCeti.isAffineGraphFun_fin_zero u
  · refine TauCeti.simons_bernstein_minimal_graph_proof hn (hu.of_le (by simp)) fun x ↦ ?_
    have hy := hmin (TauCeti.graphImmersion u x)
    rw [leafMeanCurvature_graphTranslateFoliation (hu.of_le (by simp)),
      graphBaseProj_graphImmersion, div_eq_zero_iff] at hy
    exact hy.resolve_right (Nat.cast_ne_zero.2 hn_pos.ne')

/-- **Unconditional (under standard Lean axioms) `n ≤ 7` rigidity for CMC graphical foliations**:
  for
`1 ≤ n ≤ 7`,
every smooth CMC vertical-translate graphical foliation is a parallel-hyperplane foliation. -/
theorem isParallelHyperplaneFoliation_graphTranslateFoliation_of_cmc_of_le_seven
    (hn1 : 1 ≤ n) (hn7 : n ≤ 7) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hcmc : IsCMCFoliation (graphTranslateFoliation hu) (graphTranslateNormal u)) :
    IsParallelHyperplaneFoliation (graphTranslateFoliation hu) := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.1 hn1⟩
  have hH_const (x : EuclideanSpace ℝ (Fin n)) :
      TauCeti.graphMeanCurvature u x = TauCeti.graphMeanCurvature u 0 := by
    have hEq := (isLeafConstant_iff (graphTranslateFoliation hu) _).1
      ((isCMCFoliation_iff (graphTranslateFoliation hu) (graphTranslateNormal u)).1 hcmc) _ _
      (by rw [← (graphTranslateFoliation hu).mem_leaf, leaf_graphTranslateFoliation hu]; simp :
        (graphTranslateFoliation hu).SameLeaf
          (TauCeti.graphImmersion u x) (TauCeti.graphImmersion u 0))
    rw [leafMeanCurvature_graphTranslateFoliation (hu.of_le (by simp)),
      leafMeanCurvature_graphTranslateFoliation (hu.of_le (by simp)),
      graphBaseProj_graphImmersion, graphBaseProj_graphImmersion] at hEq
    exact (div_left_inj₀ (Nat.cast_ne_zero.2 (NeZero.ne n))).1 hEq
  exact isParallelHyperplaneFoliation_graphTranslateFoliation_of_le_seven hn7 hu
    (leafMeanCurvature_graphTranslateFoliation_eq_zero_of_minimal (hu.of_le (by simp)) fun x ↦
      (hH_const x).trans (TauCeti.eq_zero_of_graphMeanCurvature_eq_const (hu.of_le (by simp))
        hH_const))

/-- **Unconditional (under standard Lean axioms) `n ≥ 8` counterexample**: for every `n ≥ 8`, there
exists a smooth transversely oriented minimal codimension-one foliation of `ℝ^{n+1}` that is NOT a
parallel-hyperplane foliation (vertical translates of the cylindrically lifted
Bombieri–De Giorgi–Giusti entire minimal graph). -/
theorem exists_nonParallel_minimal_foliation_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ∃ (F : TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n)
      (N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      ContDiff ℝ ∞ N ∧ (∀ x, ‖N x‖ = 1) ∧
      (∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
        (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0) ∧
      (∀ x, leafMeanCurvature N x = 0) ∧ ¬ IsParallelHyperplaneFoliation F := by
  obtain ⟨u₈, hu₈, hH₈, hna⟩ := TauCeti.exists_nonAffine_entire_minimal_graph_fin_eight
  let u := TauCeti.cylindricalGraphLift hn u₈
  have hu_inf : ContDiff ℝ ∞ u := TauCeti.contDiff_cylindricalGraphLift hn hu₈
  refine ⟨graphTranslateFoliation hu_inf, graphTranslateNormal u,
    contDiff_graphTranslateNormal (r := ∞) (by simpa using hu_inf),
    norm_graphTranslateNormal_eq_one u, mem_distribution_graphTranslateFoliation_iff hu_inf,
    leafMeanCurvature_graphTranslateFoliation_eq_zero_of_minimal (hu_inf.of_le (by simp)) fun x ↦ by
      rw [TauCeti.graphMeanCurvature_cylindricalGraphLift hn ((hu₈.of_le (by simp)).contDiffAt)]
      exact hH₈ _, ?_⟩
  rwa [isParallelHyperplaneFoliation_graphTranslateFoliation_iff_isAffineGraphFun hu_inf,
    TauCeti.isAffineGraphFun_cylindricalGraphLift_iff hn u₈]

/-- **Sharp `n ≥ 8` failure of `StableBernsteinFoliationProperty`**: for every `n ≥ 8`,
`¬ StableBernsteinFoliationProperty n`. -/
theorem not_stableBernsteinFoliationProperty_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ¬ StableBernsteinFoliationProperty n := by
  rw [stableBernsteinFoliationProperty_iff_isParallelHyperplaneFoliation]; intro hSB
  obtain ⟨F, N, hN, hNu, hFN, hmin, hnp⟩ := exists_nonParallel_minimal_foliation_of_eight_le hn
  exact hnp (hSB F N hN hNu hFN hmin)

end GraphTranslateFoliation

end TauCeti.Manifold

end
