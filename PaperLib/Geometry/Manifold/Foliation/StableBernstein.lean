/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.LeafRigidity

import PaperLib.Geometry.Foliation.LeafCompleteness
import TauCeti.Geometry.Sphere.Connected

/-!
# Stable Bernstein Leaf-to-Foliation Rigidity and Sharpness Witnesses

Unconditional leaf-to-foliation reductions, base-case witnesses, and sharpness counterexamples
(proved under standard Lean axioms) connecting `TauCeti.Manifold.StableBernsteinProperty` for
complete two-sided stable minimal hypersurfaces in `ℝ^{n+1}` to minimal codimension-one foliations
of `ℝ^{n+1}`:

1. **Leaf-to-foliation reduction**: using the complete intrinsic leaf manifold
   `TauCeti.Manifold.FoliationLeaf F x`, `StableBernsteinProperty n` (`1 ≤ n`) unconditionally
   implies `shapeOpNormSq N x = 0`, `IsParallelHyperplaneFoliation F`, and
   `StableBernsteinFoliationProperty n`.
2. **Base-case witness and affine-hyperplane containment**:
   - `PaperLib.Geometry.Foliation.range_subset_affineHyperplane_of_stableBernsteinProperty`:
     under `StableBernsteinProperty n`, every complete, connected, `σ`-compact, boundaryless smooth
     two-sided stable minimal hypersurface in `ℝ^{n+1}` lies in a single affine hyperplane.
   - `PaperLib.Geometry.Foliation.exists_complete_flat_stable_minimal_hypersurface`:
     for every `1 ≤ n`, the coordinate hyperplane `ℝⁿ ↪ ℝ^{n+1}` with constant unit normal `e_{n+1}`
     provides a nontrivial complete flat stable minimal hypersurface witness.
3. **Hypothesis-sharpness counterexamples**:
   - `PaperLib.Geometry.Foliation.not_stableBernsteinProperty_of_eight_le` and
     `PaperLib.Geometry.Foliation.exists_nonConstant_stable_minimal_hypersurface_of_eight_le`:
     for every `8 ≤ n`, `StableBernsteinProperty n` fails and there exists a complete stable minimal
     hypersurface with non-constant Gauss map (via the Bombieri–De Giorgi–Giusti counterexample).
   - `PaperLib.Geometry.Foliation.exists_complete_sphere_nonConstant_normal`:
     for every `1 ≤ n`, the round unit `n`-sphere `Sⁿ ⊂ ℝ^{n+1}` satisfies all completeness,
     connectedness, `σ`-compactness, isometric-immersion, and unit-normal hypotheses while having
     constant nonzero mean curvature `-1` and non-constant Gauss map.

## Main results
- `PaperLib.Geometry.Foliation.shapeOpNormSq_eq_zero_of_minimal_of_stableBernsteinProperty`
- `PaperLib.Geometry.Foliation.isParallelHyperplaneFoliation_of_minimal_of_stableBernsteinProperty`
- `PaperLib.Geometry.Foliation.stableBernsteinFoliationProperty_of_stableBernsteinProperty`
- `PaperLib.Geometry.Foliation.range_subset_affineHyperplane_of_stableBernsteinProperty`
- `PaperLib.Geometry.Foliation.exists_complete_flat_stable_minimal_hypersurface`
- `PaperLib.Geometry.Foliation.not_stableBernsteinProperty_of_eight_le`
- `PaperLib.Geometry.Foliation.exists_nonConstant_stable_minimal_hypersurface_of_eight_le`
- `PaperLib.Geometry.Foliation.exists_complete_sphere_nonConstant_normal`

## References
- E. Bombieri, E. De Giorgi, and E. Giusti, *Minimal cones and the Bernstein problem*,
  Invent. Math. 7 (1969), 243–268, DOI: `10.1007/bf01404309`.
- A. Candel and L. Conlon, *Foliations I*, Graduate Studies in Mathematics 23,
  American Mathematical Society, 1999, DOI: `10.1090/gsm/023`.
- T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Graduate Studies in
  Mathematics 121, American Mathematical Society, 2011, DOI: `10.1090/gsm/121`.
- G. Oshikiri, *A remark on minimal foliations*, Tohoku Math. J. 33 (1981), 133–137,
  DOI: `10.2748/tmj/1178229500`.
-/

open Bundle Function Manifold MeasureTheory Metric Module Set TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.Foliation

/-! ### 1. Leaf-to-Foliation Reduction -/

section LeafToFoliation

/-- **Unconditional leaf-to-foliation second-fundamental-form vanishing**: assuming
`StableBernsteinProperty n` (`1 ≤ n`), every smooth codimension-one foliation `F` of `ℝ^{n+1}`
orthogonal to a `C²` unit normal `N` with `leafMeanCurvature N = 0` has identically vanishing
squared shape-operator norm `shapeOpNormSq N x = 0`, proved under standard Lean axioms via the
complete intrinsic leaf manifold `FoliationLeaf F x`. -/
public theorem shapeOpNormSq_eq_zero_of_minimal_of_stableBernsteinProperty {n : ℕ} (hn : 1 ≤ n)
    (hSB : StableBernsteinProperty n)
    {F : TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n}
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1)
    (hmin : ∀ x, leafMeanCurvature N x = 0) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    shapeOpNormSq N x = 0 := by
  rw [← foliationLeafInclusion_basepoint F x]
  exact shapeOpNormSq_eq_zero_of_stableBernsteinProperty hn hSB hFN hN hN_unit hmin
    ((isIsometricImmersion_foliationLeafInclusion F x).of_le (by simp))
    (mfderiv_foliationLeafInclusion_mem_distribution F x) (foliationLeafBasepoint F x)

/-- **Unconditional leaf-to-foliation parallel-hyperplane rigidity**: assuming
`StableBernsteinProperty n` (`1 ≤ n`), every smooth codimension-one foliation `F` of `ℝ^{n+1}`
orthogonal to a `C²` unit normal `N` with `leafMeanCurvature N = 0` is a parallel-hyperplane
foliation (without any extrinsic properness or leaf-covering hypothesis). -/
public theorem isParallelHyperplaneFoliation_of_minimal_of_stableBernsteinProperty {n : ℕ}
    (hn : 1 ≤ n) (hSB : StableBernsteinProperty n)
    {F : TauCeti.Foliation (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) n}
    {N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hFN : ∀ x (v : EuclideanSpace ℝ (Fin (n + 1))),
      (v : TangentSpace (𝓡 (n + 1)) x) ∈ F.distribution x ↔ ⟪N x, v⟫ = 0)
    (hN : ContDiff ℝ 2 N) (hN_unit : ∀ x, ‖N x‖ = 1)
    (hmin : ∀ x, leafMeanCurvature N x = 0) :
    IsParallelHyperplaneFoliation F :=
  isParallelHyperplaneFoliation_of_shapeOpNormSq_eq_zero hFN (hN.of_le (by norm_num)) hN_unit
    (shapeOpNormSq_eq_zero_of_minimal_of_stableBernsteinProperty hn hSB hFN hN hN_unit hmin)

/-- **Unconditional leaf-to-foliation implication (`1 ≤ n`)**: in every positive dimension `n`,
`StableBernsteinProperty n` unconditionally implies `StableBernsteinFoliationProperty n`. -/
public theorem stableBernsteinFoliationProperty_of_stableBernsteinProperty {n : ℕ} (hn : 1 ≤ n)
    (hSB : StableBernsteinProperty n) : StableBernsteinFoliationProperty n := by
  rw [stableBernsteinFoliationProperty_iff]
  exact fun _ _ hN hN_unit hFN hmin x ↦
    shapeOpNormSq_eq_zero_of_minimal_of_stableBernsteinProperty hn hSB hFN (hN.of_le (by simp))
      hN_unit hmin x

/-- **Affine-hyperplane containment under `StableBernsteinProperty n`**: assuming
`StableBernsteinProperty n`, the image `Set.range ι` of any complete connected `σ`-compact
stable minimal `C²` isometrically immersed hypersurface `ι : L → ℝ^{n+1}` lies inside the single
affine hyperplane `{y ∈ ℝ^{n+1} | ⟪ν p₀, y⟫ = ⟪ν p₀, ι p₀⟫}` through any basepoint `p₀ : L`. -/
public theorem range_subset_affineHyperplane_of_stableBernsteinProperty {n : ℕ}
    (hSB : StableBernsteinProperty n)
    {L : Type} [MetricSpace L] [CompleteSpace L] [ConnectedSpace L] [SigmaCompactSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    [RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p)]
    [IsRiemannianManifold (𝓡 n) L] [MeasurableSpace L] [BorelSpace L]
    {ι ν : L → EuclideanSpace ℝ (Fin (n + 1))}
    (hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι)
    (hν : ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ν)
    (hν_unit : ∀ p, ‖ν p‖ = 1)
    (horth : ∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0)
    (hmin : ∀ p, hypersurfaceMeanCurvature ι ν p = 0)
    (hstab : IsStableMinimalHypersurface ν) (p₀ : L) :
    Set.range ι ⊆ TauCeti.affineHyperplane (ν p₀) ⟪ν p₀, ι p₀⟫ :=
  range_subset_affineHyperplane_of_normal_const (hι.contMDiff.of_le (by norm_num)) horth
    (((stableBernsteinProperty_iff n).mp hSB) L ι ν hι hν hν_unit horth hmin hstab) p₀

end LeafToFoliation

/-! ### 2. Base-Case Witness and Sharpness Counterexamples -/

section Witnesses

/-- **Base-case and joint non-vacuity witness (`1 ≤ n`)**: for every `1 ≤ n`, the coordinate
hyperplane embedding `euclideanSpaceIncl n (n + 1) : ℝⁿ ↪ ℝ^{n+1}` with upward unit normal
`e_{n+1}` furnishes a nontrivial, complete, connected, second-countable, `σ`-compact, boundaryless
smooth `n`-dimensional Riemannian manifold `L` satisfying every hypothesis of
`StableBernsteinProperty n` together with `IsIsometricEmbedding` and constant Gauss map. -/
public theorem exists_complete_flat_stable_minimal_hypersurface (n : ℕ) (hn : 1 ≤ n) :
    ∃ (L : Type) (_ : MetricSpace L) (_ : CompleteSpace L) (_ : ConnectedSpace L)
      (_ : SecondCountableTopology L) (_ : SigmaCompactSpace L)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L) (_ : IsManifold (𝓡 n) ∞ L)
      (_ : RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsRiemannianManifold (𝓡 n) L) (_ : MeasurableSpace L) (_ : BorelSpace L)
      (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))),
      Nontrivial L ∧
      IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) ∞ ι ∧
      IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ ν ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ν ∧
      (∀ p, ‖ν p‖ = 1) ∧
      (∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0) ∧
      (∀ p, hypersurfaceMeanCurvature ι ν p = 0) ∧
      IsStableMinimalHypersurface ν ∧
      (∀ p q, ν p = ν q) := by
  let L := EuclideanSpace ℝ (Fin n)
  have hcontRiem : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun p : L ↦ TangentSpace (𝓡 n) p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ω)
  have hnt : Nontrivial L :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let ι : L → EuclideanSpace ℝ (Fin (n + 1)) := euclideanSpaceIncl n (n + 1)
  let e_last : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  let ν : L → EuclideanSpace ℝ (Fin (n + 1)) := fun _ ↦ e_last
  have hι_emb : IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) ∞ ι :=
    isIsometricEmbedding_euclideanSpaceIncl (Nat.le_succ n)
  have hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι :=
    hι_emb.isIsometricImmersion.of_le (by simp)
  have horth (p : L) (v : TangentSpace (𝓡 n) p) :
      ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0 := by
    have hcomp_zero : (innerSL ℝ e_last) ∘ ι = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
      simp [Function.comp_apply, e_last, ι, EuclideanSpace.inner_single_left]
    have hder := (innerSL ℝ e_last).mvfderiv_comp_apply (hι.mdifferentiableAt (by simp) p) v
    change ⟪e_last, mvfderiv (𝓡 n) ι p v⟫ = 0
    rw [← innerSL_apply_apply ℝ, ← hder, hcomp_zero, mvfderiv_const]; rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hcontRiem, inferInstance,
    inferInstance, inferInstance, ι, ν, hnt, hι_emb, hι, contMDiff_const, contMDiff_const,
    fun _ ↦ by simp [ν, e_last, EuclideanSpace.single, PiLp.norm_single], horth,
    fun p ↦ by rw [hypersurfaceMeanCurvature_def]; simp [ν, mvfderiv_const], ?_, fun _ _ ↦ rfl⟩
  rw [isStableMinimalHypersurface_iff]
  intro u _ _
  refine MeasureTheory.integral_nonneg fun p ↦ ?_
  have hA0 : hypersurfaceSecondFFNormSq ν p = 0 := by
    rw [hypersurfaceSecondFFNormSq_def]
    simp [ν, mvfderiv_const]
  rw [hA0, zero_mul, sub_zero]
  exact sq_nonneg _

/-- **`n ≥ 8` refutation of `StableBernsteinProperty`**: for every `8 ≤ n`,
`¬ StableBernsteinProperty n`, proved under standard Lean axioms by contraposition from
`stableBernsteinFoliationProperty_of_stableBernsteinProperty` and the Bombieri–De Giorgi–Giusti
foliation counterexample `not_stableBernsteinFoliationProperty_of_eight_le`. -/
public theorem not_stableBernsteinProperty_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ¬ StableBernsteinProperty n := fun hSB ↦
  not_stableBernsteinFoliationProperty_of_eight_le hn
    (stableBernsteinFoliationProperty_of_stableBernsteinProperty (by omega) hSB)

/-- **Dimension-sharpness counterexample (`8 ≤ n`)**: for every `8 ≤ n`, there exists a complete,
connected, `σ`-compact, boundaryless smooth `n`-dimensional Riemannian manifold `L` with a `C²`
isometric immersion `ι : L → ℝ^{n+1}` and `C¹` unit orthogonal normal `ν` that is minimal and
stable, yet has non-constant Gauss map (`∃ p q : L, ν p ≠ ν q`), showing `StableBernsteinProperty n`
fails for every `n ≥ 8`. -/
public theorem exists_nonConstant_stable_minimal_hypersurface_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ∃ (L : Type) (_ : MetricSpace L) (_ : CompleteSpace L) (_ : ConnectedSpace L)
      (_ : SigmaCompactSpace L) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L)
      (_ : IsManifold (𝓡 n) ∞ L)
      (_ : RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsRiemannianManifold (𝓡 n) L) (_ : MeasurableSpace L) (_ : BorelSpace L)
      (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))),
      IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ν ∧
      (∀ p, ‖ν p‖ = 1) ∧
      (∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0) ∧
      (∀ p, hypersurfaceMeanCurvature ι ν p = 0) ∧
      IsStableMinimalHypersurface ν ∧
      ∃ p q : L, ν p ≠ ν q := by
  by_contra h
  refine not_stableBernsteinProperty_of_eight_le hn ((stableBernsteinProperty_iff n).2 ?_)
  intro L _ _ _ _ _ _ _ _ _ _ _ _ ι ν hι hν hν_unit horth hmin hstab p q
  by_contra hpq
  exact h ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, ν, hι, hν, hν_unit, horth, hmin, hstab, p, q, hpq⟩

/-- **Minimality/stability sharpness witness on the round unit sphere (`1 ≤ n`)**: on the round
unit `n`-sphere `Metric.sphere (0 : ℝ^{n+1}) 1` equipped with its intrinsic Riemannian metric
(`isIsometricEmbedding_coe_sphere_euclideanSpace`), all carrier, completeness,
connectedness, `σ`-compactness, isometric-immersion, and unit-orthogonal-normal hypotheses of
`StableBernsteinProperty n` hold in every dimension `1 ≤ n`, while the outward unit normal
`p ↦ p.1` has constant nonzero mean curvature `-1` and is non-constant (`e_0 ≠ -e_0`), showing
the minimality and stability hypotheses cannot be omitted. -/
public theorem exists_complete_sphere_nonConstant_normal {n : ℕ} (hn : 1 ≤ n) :
    ∃ (L : Type) (_ : MetricSpace L) (_ : CompleteSpace L) (_ : ConnectedSpace L)
      (_ : SigmaCompactSpace L) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L)
      (_ : IsManifold (𝓡 n) ∞ L)
      (_ : RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsRiemannianManifold (𝓡 n) L) (_ : MeasurableSpace L) (_ : BorelSpace L)
      (ι ν : L → EuclideanSpace ℝ (Fin (n + 1))),
      CompactSpace L ∧
      Set.range ι = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧
      ν = ι ∧
      IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) ∞ ι ∧
      IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) 1 ν ∧
      (∀ p, ‖ν p‖ = 1) ∧
      (∀ p v, ⟪ν p, mfderiv (𝓡 n) (𝓡 (n + 1)) ι p v⟫ = 0) ∧
      (∀ p, hypersurfaceMeanCurvature ι ν p = -1) ∧
      ∃ p q : L, ν p ≠ ν q := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S := Metric.sphere (0 : E) 1
  have hconn : ConnectedSpace S := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
  let ms : MetricSpace S := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) S
  have hcomp : @CompleteSpace S ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ S ms.toUniformSpace).mpr
      (@IsCompact.isComplete S ms.toUniformSpace Set.univ isCompact_univ)
  have hriem : @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
      (𝓡 n) S _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 n) S _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  let ι : S → E := Subtype.val
  have hι_emb : IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) ∞ ι :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace n).of_le le_top
  have hι : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 ι :=
    hι_emb.isIsometricImmersion.of_le (by simp)
  have hH (p : S) : hypersurfaceMeanCurvature ι ι p = -1 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hypersurfaceMeanCurvature_eq_sum_orthonormal ι ι p b]
    have hsum : ∑ i, ⟪mvfderiv (𝓡 n) ι p (b i), mvfderiv (𝓡 n) ι p (b i)⟫ = (n : ℝ) := by
      have hterm (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p))) :
          ⟪mvfderiv (𝓡 n) ι p (b i), mvfderiv (𝓡 n) ι p (b i)⟫ = 1 := by
        rw [← TauCeti.inner_tangentSpace_sphere p (b i) (b i), real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, one_pow]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := finrank_euclideanSpace_fin
      simp [hdim]
    rw [hsum, neg_div, div_self hn0]
  let e₀ : E := EuclideanSpace.basisFun (Fin (n + 1)) ℝ ⟨0, by omega⟩
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 ⟨0, by omega⟩
  have he₀ : e₀ ∈ Metric.sphere (0 : E) 1 := by simp [he₀_norm]
  have hne₀ : -e₀ ∈ Metric.sphere (0 : E) 1 := by simp [he₀_norm]
  refine ⟨S, ms, hcomp, hconn, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hriem, inferInstance, inferInstance, ι, ι, inferInstance,
    Subtype.range_coe, rfl, hι_emb, hι, hι_emb.contMDiff.of_le (by simp), fun p ↦ by simp [ι],
    fun p v ↦ by
      rw [← mvfderiv_apply_eq_mfderiv_apply]
      exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p v,
    hH, ⟨e₀, he₀⟩, ⟨-e₀, hne₀⟩, fun hEq ↦ ?_⟩
  have h1 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have h2 : ⟪e₀, e₀⟫ = ⟪e₀, -e₀⟫ := congrArg (⟪e₀, ·⟫) hEq
  rw [inner_neg_right, h1] at h2
  linarith

end Witnesses

end PaperLib.Geometry.Foliation

end
