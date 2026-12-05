/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.SmoothAmbientIsotopy.Basic
public import TauCeti.KnotTheory.SmoothCircle
import PaperLib.KnotTheory.Slice.AmbientIsotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.AddCircle
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Rotation
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.Geometry.Manifold.SmoothIsotopy.Orientation
import TauCeti.Geometry.Sphere.Connected

/-!
# Smooth disc isotopy in the 3-sphere

A smooth knot `K : S¹ ↪ S³` that bounds a smoothly embedded closed 2-disc `ψ : D² ↪ S³` is
smoothly ambient isotopic to the standard unknot.

The proof avoids boundary extension of `ψ` completely:
1. A radial shrinking isotopy inside `D²` moves `∂D²` smoothly to the interior circle of radius
   `1 / 2`, reducing to a circle embedded strictly in the open interior of `D²` via
   `SmoothIsotopic.smoothAmbientIsotopic`.
2. An explicit 4D cross product gives a smooth unit normal vector field `ν` to `ψ` on `ball 0 (3/4)`
   orthogonal to both `ψ` and its tangent plane; the geodesic normal map
   `(x, t) ↦ cos t • ψ(x) + sin t • ν(x)` thickens the interior disc to a smooth embedding
   `ℝ³ ↪ S³` sending the unit horizontal circle to the shrunk knot.
3. The Palais–Cerf ambient disc theorem (`exists_diffeotopy_eqOn_of_isOrientationPreservingAt`)
   aligns this thickening with inverse stereographic projection (which sends the unit horizontal
   circle to `unknot`), and any circle reparametrization or orientation reversal of `unknot` is
   absorbed by `Diffeomorph.exists_diffeotopy_final_eq_or_final_eq_comp_neg` and a determinant-1
   rotation of `ℝ⁴`.

## Main results

* `TauCeti.smoothAmbientIsotopic_unknot_of_closedBall_embedding`: a smooth knot bounding a smoothly
  embedded closed 2-disc in `S³` is smoothly ambient isotopic to `unknot`.
-/

noncomputable section

open Metric Module Set Function Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : E4) 1

private local instance : Fact (finrank ℝ E2 = 2) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

private local instance : ConnectedSpace S3 := connectedSpace_sphere 3

/-! ### Unknot reversal and reparametrization -/

/-- The determinant-1 linear isometry `(x₀, x₁, x₂, x₃) ↦ (x₀, -x₁, -x₂, x₃)` of `ℝ⁴`. -/
private def unknotFlipIso : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (fun i : Fin 4 => if i = 1 ∨ i = 2 then -x i else x i)
  invFun x := WithLp.toLp 2 (fun i : Fin 4 => if i = 1 ∨ i = 2 then -x i else x i)
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp

private theorem det_unknotFlipIso :
    (LinearEquiv.det unknotFlipIso.toLinearEquiv : ℝ) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b unknotFlipIso.toLinearMap =
      Matrix.diagonal (![(1 : ℝ), -1, -1, 1]) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, unknotFlipIso, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
        PiLp.single_apply]
  rw [hM, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The unknot is smoothly ambient isotopic to its orientation reversal via a `π`-rotation in
the `(x₁, x₂)`-plane of `ℝ⁴`. -/
private theorem smoothAmbientIsotopic_unknot_reverse :
    SmoothEmbedding.SmoothAmbientIsotopic unknot unknot.reverse := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeotopy_final_apply_eq_of_det_eq_one (n := 3) (m := ∞)
    det_unknotFlipIso
  refine SmoothEmbedding.SmoothAmbientIsotopic.of_diffeotopy Φ fun z => Subtype.ext ?_
  rw [hΦ (unknot z), SmoothCircleEmbedding.reverse_apply]
  ext i
  fin_cases i <;>
    simp [unknotFlipIso, PiLp.single_apply]

/-- Any smooth knot in `S³` having the same image as `unknot` is smoothly ambient isotopic to
`unknot`. -/
private theorem smoothAmbientIsotopic_unknot_of_range_eq
    (K : SmoothCircleEmbedding (𝓡 3) S3) (hK : range K = range unknot) :
    SmoothEmbedding.SmoothAmbientIsotopic K unknot := by
  obtain ⟨τ₀, hτ₀, -⟩ := SmoothCircleEmbedding.existsUnique_diffeomorph_of_range_eq hK.symm
  let e : AddCircle (2 * Real.pi) ≃ₘ⟮𝓘(ℝ), 𝓡 1⟯ Circle := addCircleDiffeomorphCircle ∞
  let φ : AddCircle (2 * Real.pi) ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (2 * Real.pi) :=
    (e.trans τ₀).trans e.symm
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨Ψ, hΨ | hΨ⟩ := φ.exists_diffeotopy_final_eq_or_final_eq_comp_neg (by simp)
  · let Fmap : C^∞⟮(𝓡∂ 1).prod (𝓡 1), I × Circle; 𝓡 3, S3⟯ :=
      ⟨fun p => unknot (e (Ψ (p.1, e.symm p.2))),
        unknot.contMDiff.comp (e.contMDiff.comp (Ψ.contMDiff.comp
          (contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd))))⟩
    have hiso : SmoothIsotopic unknot.toContMDiffMap K.toContMDiffMap := by
      refine smoothIsotopic_def.mpr ⟨{
        toContMDiffMap := Fmap
        map_zero_left := fun z => by
          change unknot (e (Ψ (0, e.symm z))) = unknot z
          rw [Ψ.apply_zero, e.apply_symm_apply]
        map_one_left := fun z => by
          change unknot (e (Ψ (1, e.symm z))) = K z
          rw [← Ψ.final_apply, hΨ]
          simp only [φ, Diffeomorph.coe_trans, comp_apply, Diffeomorph.apply_symm_apply, hτ₀,
            SmoothEmbedding.compDiffeomorph_apply]
        isSmoothEmbedding := fun t => by
          let τ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle := (e.symm.trans (Ψ.timeSlice t)).trans e
          have heq : (fun x => Fmap (t, x)) = ⇑(unknot.compDiffeomorph τ) := by
            funext x
            change unknot (e (Ψ (t, e.symm x))) = _
            rw [SmoothEmbedding.compDiffeomorph_apply]
            simp [τ, Diffeotopy.timeSlice_apply]
          rw [heq]
          exact (unknot.compDiffeomorph τ).isSmoothEmbedding }⟩
    exact (SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.mpr
      (SmoothIsotopic.smoothAmbientIsotopic hiso)).symm
  · have hrefl (z : Circle) : e.symm (circleReflection z) = -(e.symm z) := by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      have hcr : circleReflection (Circle.exp x) = Circle.exp (-x) := by
        rw [circleReflection_apply, Circle.exp_neg]
      rw [hcr, addCircleDiffeomorphCircle_symm_apply_exp,
        addCircleDiffeomorphCircle_symm_apply_exp, AddCircle.coe_neg]
    let Fmap : C^∞⟮(𝓡∂ 1).prod (𝓡 1), I × Circle; 𝓡 3, S3⟯ :=
      ⟨fun p => unknot (e (Ψ (p.1, e.symm (circleReflection p.2)))),
        unknot.contMDiff.comp (e.contMDiff.comp (Ψ.contMDiff.comp
          (contMDiff_fst.prodMk
            (e.symm.contMDiff.comp (circleReflection.contMDiff.comp contMDiff_snd)))))⟩
    have hiso : SmoothIsotopic unknot.reverse.toContMDiffMap K.toContMDiffMap := by
      refine smoothIsotopic_def.mpr ⟨{
        toContMDiffMap := Fmap
        map_zero_left := fun z => by
          change unknot (e (Ψ (0, e.symm (circleReflection z)))) = unknot.reverse z
          rw [Ψ.apply_zero, e.apply_symm_apply, SmoothCircleEmbedding.reverse_apply,
            circleReflection_apply]
        map_one_left := fun z => by
          change unknot (e (Ψ (1, e.symm (circleReflection z)))) = K z
          rw [← Ψ.final_apply, hΨ, comp_apply, hrefl, neg_neg]
          simp only [φ, Diffeomorph.coe_trans, comp_apply, Diffeomorph.apply_symm_apply, hτ₀,
            SmoothEmbedding.compDiffeomorph_apply]
        isSmoothEmbedding := fun t => by
          let τ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
            ((circleReflection.trans e.symm).trans (Ψ.timeSlice t)).trans e
          have heq : (fun x => Fmap (t, x)) = ⇑(unknot.compDiffeomorph τ) := by
            funext x
            change unknot (e (Ψ (t, e.symm (circleReflection x)))) = _
            rw [SmoothEmbedding.compDiffeomorph_apply]
            simp [τ, Diffeotopy.timeSlice_apply]
          rw [heq]
          exact (unknot.compDiffeomorph τ).isSmoothEmbedding }⟩
    exact (smoothAmbientIsotopic_unknot_reverse.trans
      (SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.mpr
        (SmoothIsotopic.smoothAmbientIsotopic hiso))).symm

/-! ### Radial shrinking inside the closed 2-disc -/

/-- The standard isometric identification `ℂ ≃ₗᵢ[ℝ] ℝ²`. -/
private def complexToE2 : ℂ ≃ₗᵢ[ℝ] E2 where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  left_inv z := by apply Complex.ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    congr 1
    simp [Fin.sum_univ_two, sq]

private theorem norm_complexToE2_circle (z : Circle) : ‖complexToE2 z‖ = 1 := by
  rw [complexToE2.norm_map, Circle.norm_coe]

/-- Concentric circle of radius `r ∈ (0, 1]` inside the closed unit 2-disc. -/
private def circleInBall (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : Circle) :
    closedBall (0 : E2) 1 :=
  ⟨r • complexToE2 z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0, norm_complexToE2_circle,
      mul_one]
    exact hr1⟩

private theorem contMDiff_circleInBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (circleInBall r hr0 hr1) := by
  rw [contMDiff_iff_comp_subtypeVal_closedBall]
  exact ((contDiff_const_smul r).comp complexToE2.toContinuousLinearEquiv.contDiff).contMDiff.comp
    (contMDiff_coe_sphere (m := ∞) (n := 1))

private theorem isDiffImmersionAt_circleInBall {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) (𝓡∂ 2) (circleInBall r hr0.le hr1) z := by
  refine IsDiffImmersionAt.of_comp
    ((contMDiff_circleInBall hr0.le hr1).mdifferentiable (by simp) z)
    ((contMDiff_subtypeVal_closedBall (k := ∞)).mdifferentiable (by simp) _) ?_
  let L : ℂ ≃L[ℝ] E2 :=
    complexToE2.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0.ne'))
  let coeC : Circle → ℂ := fun w => (w : ℂ)
  have hcomp : Subtype.val ∘ circleInBall r hr0.le hr1 = ⇑L ∘ coeC := by
    funext w
    change r • complexToE2 w = (Units.mk0 r hr0.ne') • complexToE2 w
    rw [Units.smul_def, Units.val_mk0]
  rw [hcomp]
  refine L.isDiffImmersionAt.comp ?_
  rw [isDiffImmersionAt_iff]
  refine ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional fun u₁ u₂ h => ?_
  exact injective_mvfderiv_subtypeVal_sphere (n := 1) z
    (congrArg (NormedSpace.fromTangentSpace (z : ℂ)) h)

private theorem isSmoothEmbedding_comp_circleInBall
    {ψ : closedBall (0 : E2) 1 → S3} (hψ : IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ ψ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ψ ∘ circleInBall r hr0.le hr1) := by
  have hsmooth : ContMDiff (𝓡 1) (𝓡 3) ∞ (ψ ∘ circleInBall r hr0.le hr1) :=
    hψ.isImmersion.contMDiff.comp (contMDiff_circleInBall hr0.le hr1)
  have himm : IsImmersion (𝓡 1) (𝓡 3) ∞ (ψ ∘ circleInBall r hr0.le hr1) := by
    refine hsmooth.isImmersion_of_injective_mfderiv (by simp) fun z => ?_
    exact ((hψ.isImmersion.isDiffImmersionAt (by simp) _).comp
      (isDiffImmersionAt_circleInBall hr0 hr1 z)).mfderiv_injective
  have hinj : Injective (ψ ∘ circleInBall r hr0.le hr1) := by
    intro z₁ z₂ h
    have h1 := Subtype.ext_iff.mp (hψ.isEmbedding.injective h)
    have h2 : complexToE2 z₁ = complexToE2 z₂ := smul_right_injective E2 hr0.ne' h1
    exact Subtype.ext (complexToE2.injective h2)
  exact ⟨himm, (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hsmooth.continuous hinj hsmooth.continuous.isClosedMap).isEmbedding⟩

/-- Radial shrinking gives a smooth ambient isotopy from `ψ ∘ circleInBall 1` to
`ψ ∘ circleInBall (1/2)`. -/
private theorem smoothAmbientIsotopic_radial_shrink
    {ψ : closedBall (0 : E2) 1 → S3} (hψ : IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ ψ) :
    SmoothEmbedding.SmoothAmbientIsotopic
      (SmoothEmbedding.ofIsSmoothEmbedding (ψ ∘ circleInBall 1 zero_le_one le_rfl)
        (isSmoothEmbedding_comp_circleInBall hψ zero_lt_one le_rfl))
      (SmoothEmbedding.ofIsSmoothEmbedding (ψ ∘ circleInBall (1 / 2) (by norm_num) (by norm_num))
        (isSmoothEmbedding_comp_circleInBall hψ (by norm_num) (by norm_num))) := by
  have hrad_mem (p : I × Circle) :
      ((1 - (p.1 : ℝ) / 2) • complexToE2 p.2) ∈ closedBall (0 : E2) 1 := by
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
      norm_complexToE2_circle, mul_one]
    linarith
  let rad : I × Circle → closedBall (0 : E2) 1 :=
    fun p => ⟨(1 - (p.1 : ℝ) / 2) • complexToE2 p.2, hrad_mem p⟩
  have hrad_smooth : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ rad := by
    rw [contMDiff_iff_comp_subtypeVal_closedBall]
    exact (contMDiff_const.sub ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).div_const 2)).smul
      (complexToE2.toContinuousLinearEquiv.contDiff.contMDiff.comp
        ((contMDiff_coe_sphere (m := ∞) (n := 1)).comp contMDiff_snd))
  let Fmap : C^∞⟮(𝓡∂ 1).prod (𝓡 1), I × Circle; 𝓡 3, S3⟯ :=
    ⟨fun p => ψ (rad p), hψ.isImmersion.contMDiff.comp hrad_smooth⟩
  refine SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.mpr
    (SmoothIsotopic.smoothAmbientIsotopic (smoothIsotopic_def.mpr ⟨{
    toContMDiffMap := Fmap
    map_zero_left := fun z => by
      change ψ (rad (0, z)) =
        SmoothEmbedding.ofIsSmoothEmbedding (ψ ∘ circleInBall 1 zero_le_one le_rfl)
          (isSmoothEmbedding_comp_circleInBall hψ zero_lt_one le_rfl) z
      rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
      change ψ (rad (0, z)) = ψ (circleInBall 1 zero_le_one le_rfl z)
      congr 1; apply Subtype.ext; simp [rad, circleInBall]
    map_one_left := fun z => by
      change ψ (rad (1, z)) =
        SmoothEmbedding.ofIsSmoothEmbedding (ψ ∘ circleInBall (1 / 2) (by norm_num) (by norm_num))
          (isSmoothEmbedding_comp_circleInBall hψ (by norm_num) (by norm_num)) z
      rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
      change ψ (rad (1, z)) = ψ (circleInBall (1 / 2) (by norm_num) (by norm_num) z)
      congr 1; apply Subtype.ext; simp [rad, circleInBall]; norm_num
    isSmoothEmbedding := fun t => by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hr0 : 0 < 1 - (t : ℝ) / 2 := by linarith
      have hr1 : 1 - (t : ℝ) / 2 ≤ 1 := by linarith
      have heq : (fun z => Fmap (t, z)) = ψ ∘ circleInBall (1 - (t : ℝ) / 2) hr0.le hr1 := by
        ext z; rfl
      rw [heq]
      exact isSmoothEmbedding_comp_circleInBall hψ hr0 hr1 }⟩))

/-! ### Explicit 4D cross product -/

/-- The `3 × 3` determinant of three 3-tuples. -/
private def det3 (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ) : ℝ :=
  x₁ * (y₂ * z₃ - y₃ * z₂) - x₂ * (y₁ * z₃ - y₃ * z₁) + x₃ * (y₁ * z₂ - y₂ * z₁)

/-- The trilinear 4D cross product `cross4 a b c`, orthogonal to `a`, `b`, and `c` and satisfying
`⟪cross4 a b c, d⟫ = det ![d, a, b, c]`. -/
private def cross4 (a b c : E4) : E4 :=
  WithLp.toLp 2 ![
    det3 (a 1) (a 2) (a 3) (b 1) (b 2) (b 3) (c 1) (c 2) (c 3),
    -det3 (a 0) (a 2) (a 3) (b 0) (b 2) (b 3) (c 0) (c 2) (c 3),
    det3 (a 0) (a 1) (a 3) (b 0) (b 1) (b 3) (c 0) (c 1) (c 3),
    -det3 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2)]

private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * det3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3) -
      A 0 1 * det3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3) +
      A 0 2 * det3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3) -
      A 0 3 * det3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, det3, Fin.succAbove]
  ring

private theorem inner_cross4_eq_det (a b c d : E4) :
    ⟪cross4 a b c, d⟫ = Matrix.det (Matrix.of (fun i j : Fin 4 => (![d, a, b, c] i) j)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, det_fin_four]
  simp only [star_trivial, cross4, det3, WithLp.ofLp_toLp, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem inner_cross4_first (a b c : E4) : ⟪cross4 a b c, a⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial, cross4, det3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem inner_cross4_second (a b c : E4) : ⟪cross4 a b c, b⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial, cross4, det3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem inner_cross4_third (a b c : E4) : ⟪cross4 a b c, c⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [star_trivial, cross4, det3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem contDiff_cross4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b c : X → E4} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x => cross4 (a x) (b x) (c x)) := by
  have hcoord (f : X → E4) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
      ContDiff ℝ ∞ (fun x => f x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf
  have hd (f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : X → ℝ)
      (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hf₃ : ContDiff ℝ ∞ f₃)
      (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hg₃ : ContDiff ℝ ∞ g₃)
      (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂) (hh₃ : ContDiff ℝ ∞ h₃) :
      ContDiff ℝ ∞ (fun x => det3 (f₁ x) (f₂ x) (f₃ x) (g₁ x) (g₂ x) (g₃ x)
        (h₁ x) (h₂ x) (h₃ x)) := by
    unfold det3
    fun_prop
  have hpi : ContDiff ℝ ∞ (fun x (i : Fin 4) => cross4 (a x) (b x) (c x) i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact hd _ _ _ _ _ _ _ _ _ (hcoord a ha 1) (hcoord a ha 2) (hcoord a ha 3)
        (hcoord b hb 1) (hcoord b hb 2) (hcoord b hb 3)
        (hcoord c hc 1) (hcoord c hc 2) (hcoord c hc 3)
    · exact (hd _ _ _ _ _ _ _ _ _ (hcoord a ha 0) (hcoord a ha 2) (hcoord a ha 3)
        (hcoord b hb 0) (hcoord b hb 2) (hcoord b hb 3)
        (hcoord c hc 0) (hcoord c hc 2) (hcoord c hc 3)).neg
    · exact hd _ _ _ _ _ _ _ _ _ (hcoord a ha 0) (hcoord a ha 1) (hcoord a ha 3)
        (hcoord b hb 0) (hcoord b hb 1) (hcoord b hb 3)
        (hcoord c hc 0) (hcoord c hc 1) (hcoord c hc 3)
    · exact (hd _ _ _ _ _ _ _ _ _ (hcoord a ha 0) (hcoord a ha 1) (hcoord a ha 2)
        (hcoord b hb 0) (hcoord b hb 1) (hcoord b hb 2)
        (hcoord c hc 0) (hcoord c hc 1) (hcoord c hc 2)).neg
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private theorem cross4_ne_zero_of_linearIndependent {a b c : E4}
    (hli : LinearIndependent ℝ ![a, b, c]) : cross4 a b c ≠ 0 := by
  intro hzero
  have hcard : finrank ℝ (Submodule.span ℝ (Set.range ![a, b, c])) < finrank ℝ E4 := by
    rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]
    norm_num
  have hne_top : Submodule.span ℝ (Set.range ![a, b, c]) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hcard
    exact lt_irrefl _ hcard
  have hbot : (Submodule.span ℝ (Set.range ![a, b, c]))ᗮ ≠ ⊥ := by
    intro h
    exact hne_top (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨d, hd_mem, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hda : ⟪a, d⟫ = 0 := hd_mem a (Submodule.subset_span ⟨0, rfl⟩)
  have hdb : ⟪b, d⟫ = 0 := hd_mem b (Submodule.subset_span ⟨1, rfl⟩)
  have hdc : ⟪c, d⟫ = 0 := hd_mem c (Submodule.subset_span ⟨2, rfl⟩)
  have hli4 : LinearIndependent ℝ ![d, a, b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgd : g 0 • d + (g 1 • a + g 2 • b + g 3 • c) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hg
    have hd_dot : ⟪g 0 • d + (g 1 • a + g 2 • b + g 3 • c), d⟫ = 0 := by
      rw [hgd, inner_zero_left]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hda, hdb, hdc,
      mul_zero, add_zero] at hd_dot
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hd_dot).resolve_right (inner_self_ne_zero.mpr hd0)
    have hrest : ∑ i : Fin 3, g i.succ • ![a, b, c] i = 0 := by
      rw [Fin.sum_univ_three]
      simpa [hg0, add_assoc] using hgd
    have hrest0 := Fintype.linearIndependent_iff.mp hli (fun i => g i.succ) hrest
    intro i
    fin_cases i
    · exact hg0
    · exact hrest0 0
    · exact hrest0 1
    · exact hrest0 2
  have hdet0 : Matrix.det (Matrix.of (fun i j : Fin 4 => (![d, a, b, c] i) j)) = 0 := by
    rw [← inner_cross4_eq_det, hzero, inner_zero_left]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j : Fin 4 => (![d, a, b, c] i) j)
  have hM_li : LinearIndependent ℝ M := by
    have hM_eq : M = (EuclideanSpace.equiv (Fin 4) ℝ) ∘ ![d, a, b, c] := by
      ext i j; rfl
    rw [hM_eq]
    exact hli4.map' (EuclideanSpace.equiv (Fin 4) ℝ).toLinearMap
      (LinearEquiv.ker _)
  exact ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hM_li)).ne_zero hdet0

/-! ### Smooth squashing diffeomorphisms -/

/-- Smooth diffeomorphism `ℝ² ≃ₘ ball 0 (3/4)` satisfying `squashToThreeQuarters x = (1/2) • x`
whenever `‖x‖ = 1`. -/
private def squashToThreeQuarters (x : E2) : E2 :=
  (3 / (2 * Real.sqrt (5 + 4 * ‖x‖ ^ 2))) • x

private theorem norm_squashToThreeQuarters_lt (x : E2) :
    ‖squashToThreeQuarters x‖ < 3 / 4 := by
  have hpos : 0 < 5 + 4 * ‖x‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (5 + 4 * ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [squashToThreeQuarters, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hsq : (2 * ‖x‖) ^ 2 < (Real.sqrt (5 + 4 * ‖x‖ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hpos.le]
    nlinarith [sq_nonneg ‖x‖]
  have hlt : 2 * ‖x‖ < Real.sqrt (5 + 4 * ‖x‖ ^ 2) := by
    nlinarith [norm_nonneg x, hsqrt_pos]
  linarith

private theorem squashToThreeQuarters_of_norm_eq_one {x : E2} (hx : ‖x‖ = 1) :
    squashToThreeQuarters x = (1 / 2 : ℝ) • x := by
  rw [squashToThreeQuarters, hx]
  have h9 : Real.sqrt (5 + 4 * (1 : ℝ) ^ 2) = 3 := by
    rw [show (5 + 4 * (1 : ℝ) ^ 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  norm_num

private def unsquashFromThreeQuarters (y : E2) : E2 :=
  (2 * Real.sqrt 5 / Real.sqrt (9 - 16 * ‖y‖ ^ 2)) • y

private theorem unsquashFromThreeQuarters_leftInv (x : E2) :
    unsquashFromThreeQuarters (squashToThreeQuarters x) = x := by
  have hpos : 0 < 5 + 4 * ‖x‖ ^ 2 := by positivity
  have hsq : Real.sqrt (5 + 4 * ‖x‖ ^ 2) ^ 2 = 5 + 4 * ‖x‖ ^ 2 := Real.sq_sqrt hpos.le
  have hsqrt_pos : 0 < Real.sqrt (5 + 4 * ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm_y : ‖squashToThreeQuarters x‖ ^ 2 = 9 * ‖x‖ ^ 2 / (4 * (5 + 4 * ‖x‖ ^ 2)) := by
    rw [squashToThreeQuarters, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      mul_pow, hsq]
    ring
  have hden : 9 - 16 * ‖squashToThreeQuarters x‖ ^ 2 = 45 / (5 + 4 * ‖x‖ ^ 2) := by
    rw [hnorm_y]
    field_simp
    ring
  have hsqrt_den : Real.sqrt (9 - 16 * ‖squashToThreeQuarters x‖ ^ 2) =
      3 * Real.sqrt 5 / Real.sqrt (5 + 4 * ‖x‖ ^ 2) := by
    rw [hden, Real.sqrt_div (by norm_num),
      show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [unsquashFromThreeQuarters, hsqrt_den, squashToThreeQuarters, smul_smul]
  have hfac :
      2 * Real.sqrt 5 / (3 * Real.sqrt 5 / Real.sqrt (5 + 4 * ‖x‖ ^ 2)) *
        (3 / (2 * Real.sqrt (5 + 4 * ‖x‖ ^ 2))) = 1 := by
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    field_simp
  rw [hfac, one_smul]

private theorem contDiff_squashToThreeQuarters : ContDiff ℝ ∞ squashToThreeQuarters := by
  have hinner : ContDiff ℝ ∞ (fun x : E2 => 5 + 4 * ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hsqrt : ContDiff ℝ ∞ (fun x : E2 => Real.sqrt (5 + 4 * ‖x‖ ^ 2)) :=
    hinner.sqrt fun x => by positivity
  exact (contDiff_const.div (contDiff_const.mul hsqrt) fun x => by positivity).smul contDiff_id

private theorem contDiffAt_unsquashFromThreeQuarters {y : E2} (hy : ‖y‖ < 3 / 4) :
    ContDiffAt ℝ ∞ unsquashFromThreeQuarters y := by
  have hpos : 0 < 9 - 16 * ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hinner : ContDiffAt ℝ ∞ (fun z : E2 => 9 - 16 * ‖z‖ ^ 2) y :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun z : E2 => Real.sqrt (9 - 16 * ‖z‖ ^ 2)) y :=
    hinner.sqrt hpos.ne'
  exact (contDiffAt_const.div hsqrt (Real.sqrt_pos.mpr hpos).ne').smul contDiffAt_id

/-- Smooth diffeomorphism `ℝ³ ≃ₘ ball (0 : ℝ²) 2 × (-δ, δ)` fixing `(a, b, 0)` on the unit
horizontal circle `a² + b² = 1`. -/
private def squashE3 (δ : ℝ) (v : E3) : E2 × ℝ :=
  let u : E2 := WithLp.toLp 2 ![v 0, v 1]
  ((2 / Real.sqrt (3 + ‖u‖ ^ 2)) • u, (δ / Real.sqrt (1 + (v 2) ^ 2)) * v 2)

private def unsquashE3 (δ : ℝ) (p : E2 × ℝ) : E3 :=
  let u : E2 := (Real.sqrt 3 / Real.sqrt (4 - ‖p.1‖ ^ 2)) • p.1
  let z : ℝ := p.2 / Real.sqrt (δ ^ 2 - p.2 ^ 2)
  WithLp.toLp 2 ![u 0, u 1, z]

private theorem squashE3_mem {δ : ℝ} (hδ : 0 < δ) (v : E3) :
    ‖(squashE3 δ v).1‖ < 2 ∧ |(squashE3 δ v).2| < δ := by
  constructor
  · set u : E2 := WithLp.toLp 2 ![v 0, v 1]
    have hpos : 0 < 3 + ‖u‖ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (3 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr hpos
    change ‖(2 / Real.sqrt (3 + ‖u‖ ^ 2)) • u‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hsqrt_pos]
    have hsq : ‖u‖ ^ 2 < (Real.sqrt (3 + ‖u‖ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; linarith
    have hlt : ‖u‖ < Real.sqrt (3 + ‖u‖ ^ 2) := by nlinarith [norm_nonneg u, hsqrt_pos]
    linarith
  · have hpos : 0 < 1 + (v 2) ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (1 + (v 2) ^ 2) := Real.sqrt_pos.mpr hpos
    change |(δ / Real.sqrt (1 + (v 2) ^ 2)) * v 2| < δ
    rw [abs_mul, abs_of_pos (div_pos hδ hsqrt_pos), div_mul_eq_mul_div,
      div_lt_iff₀ hsqrt_pos]
    have hsq : |v 2| ^ 2 < (Real.sqrt (1 + (v 2) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le, sq_abs]; linarith
    have hlt : |v 2| < Real.sqrt (1 + (v 2) ^ 2) := by nlinarith [abs_nonneg (v 2), hsqrt_pos]
    nlinarith

private theorem unsquashE3_leftInv {δ : ℝ} (hδ : 0 < δ) (v : E3) :
    unsquashE3 δ (squashE3 δ v) = v := by
  set u : E2 := WithLp.toLp 2 ![v 0, v 1]
  have hpos1 : 0 < 3 + ‖u‖ ^ 2 := by positivity
  have hsq1 : Real.sqrt (3 + ‖u‖ ^ 2) ^ 2 = 3 + ‖u‖ ^ 2 := Real.sq_sqrt hpos1.le
  have hsqrt1 : 0 < Real.sqrt (3 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr hpos1
  have hnorm_u : ‖(squashE3 δ v).1‖ ^ 2 = 4 * ‖u‖ ^ 2 / (3 + ‖u‖ ^ 2) := by
    change ‖(2 / Real.sqrt (3 + ‖u‖ ^ 2)) • u‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, hsq1]
    ring
  have hden1 : 4 - ‖(squashE3 δ v).1‖ ^ 2 = 12 / (3 + ‖u‖ ^ 2) := by
    rw [hnorm_u]; field_simp; ring
  have hsqrt_den1 : Real.sqrt (4 - ‖(squashE3 δ v).1‖ ^ 2) =
      2 * Real.sqrt 3 / Real.sqrt (3 + ‖u‖ ^ 2) := by
    rw [hden1, Real.sqrt_div (by norm_num), show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hu_rec : (Real.sqrt 3 / Real.sqrt (4 - ‖(squashE3 δ v).1‖ ^ 2)) • (squashE3 δ v).1 = u := by
    change (Real.sqrt 3 / Real.sqrt (4 - ‖(squashE3 δ v).1‖ ^ 2)) •
      ((2 / Real.sqrt (3 + ‖u‖ ^ 2)) • u) = u
    rw [hsqrt_den1, smul_smul]
    have hfac :
        Real.sqrt 3 / (2 * Real.sqrt 3 / Real.sqrt (3 + ‖u‖ ^ 2)) *
          (2 / Real.sqrt (3 + ‖u‖ ^ 2)) = 1 := by
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
    rw [hfac, one_smul]
  have hpos2 : 0 < 1 + (v 2) ^ 2 := by positivity
  have hsq2 : Real.sqrt (1 + (v 2) ^ 2) ^ 2 = 1 + (v 2) ^ 2 := Real.sq_sqrt hpos2.le
  have hsqrt2 : 0 < Real.sqrt (1 + (v 2) ^ 2) := Real.sqrt_pos.mpr hpos2
  have hden2 : δ ^ 2 - (squashE3 δ v).2 ^ 2 = δ ^ 2 / (1 + (v 2) ^ 2) := by
    change δ ^ 2 - ((δ / Real.sqrt (1 + (v 2) ^ 2)) * v 2) ^ 2 = _
    rw [mul_pow, div_pow, hsq2]
    field_simp
    ring
  have hsqrt_den2 : Real.sqrt (δ ^ 2 - (squashE3 δ v).2 ^ 2) =
      δ / Real.sqrt (1 + (v 2) ^ 2) := by
    rw [hden2, Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]
  have hz_rec : (squashE3 δ v).2 / Real.sqrt (δ ^ 2 - (squashE3 δ v).2 ^ 2) = v 2 := by
    rw [hsqrt_den2]
    change (δ / Real.sqrt (1 + (v 2) ^ 2)) * v 2 / (δ / Real.sqrt (1 + (v 2) ^ 2)) = v 2
    have hne : δ / Real.sqrt (1 + (v 2) ^ 2) ≠ 0 := (div_pos hδ hsqrt2).ne'
    field_simp
  ext i
  fin_cases i
  · change ((Real.sqrt 3 / Real.sqrt (4 - ‖(squashE3 δ v).1‖ ^ 2)) • (squashE3 δ v).1) 0 = v 0
    rw [hu_rec]; rfl
  · change ((Real.sqrt 3 / Real.sqrt (4 - ‖(squashE3 δ v).1‖ ^ 2)) • (squashE3 δ v).1) 1 = v 1
    rw [hu_rec]; rfl
  · exact hz_rec

private theorem contDiff_squashE3 (δ : ℝ) : ContDiff ℝ ∞ (squashE3 δ) := by
  have hu : ContDiff ℝ ∞ (fun v : E3 => (WithLp.toLp 2 ![v 0, v 1] : E2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ (fun v : E3 => (squashE3 δ v).1) := by
    have hinner : ContDiff ℝ ∞ (fun v : E3 => 3 + ‖(WithLp.toLp 2 ![v 0, v 1] : E2)‖ ^ 2) :=
      contDiff_const.add ((contDiff_norm_sq ℝ).comp hu)
    have hsqrt : ContDiff ℝ ∞ (fun v : E3 =>
        Real.sqrt (3 + ‖(WithLp.toLp 2 ![v 0, v 1] : E2)‖ ^ 2)) :=
      hinner.sqrt fun v => by positivity
    exact (contDiff_const.div hsqrt fun v => by positivity).smul hu
  have h2 : ContDiff ℝ ∞ (fun v : E3 => (squashE3 δ v).2) := by
    have hv2 : ContDiff ℝ ∞ (fun v : E3 => v 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hinner : ContDiff ℝ ∞ (fun v : E3 => 1 + (v 2) ^ 2) :=
      contDiff_const.add (hv2.pow 2)
    have hsqrt : ContDiff ℝ ∞ (fun v : E3 => Real.sqrt (1 + (v 2) ^ 2)) :=
      hinner.sqrt fun v => by positivity
    exact (contDiff_const.div hsqrt fun v => by positivity).mul hv2
  exact h1.prodMk h2

private theorem contDiffAt_unsquashE3 {δ : ℝ} {p : E2 × ℝ} (hp1 : ‖p.1‖ < 2) (hp2 : |p.2| < δ) :
    ContDiffAt ℝ ∞ (unsquashE3 δ) p := by
  have hpos1 : 0 < 4 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
  have hpos2 : 0 < δ ^ 2 - p.2 ^ 2 := by
    have hδ : 0 < δ := (abs_nonneg p.2).trans_lt hp2
    nlinarith [sq_abs p.2, abs_nonneg p.2]
  have hu : ContDiffAt ℝ ∞
      (fun q : E2 × ℝ => (Real.sqrt 3 / Real.sqrt (4 - ‖q.1‖ ^ 2)) • q.1) p := by
    have hinner : ContDiffAt ℝ ∞ (fun q : E2 × ℝ => 4 - ‖q.1‖ ^ 2) p :=
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).contDiffAt
    exact (contDiffAt_const.div (hinner.sqrt hpos1.ne') (Real.sqrt_pos.mpr hpos1).ne').smul
      contDiffAt_fst
  have hz : ContDiffAt ℝ ∞ (fun q : E2 × ℝ => q.2 / Real.sqrt (δ ^ 2 - q.2 ^ 2)) p := by
    have hinner : ContDiffAt ℝ ∞ (fun q : E2 × ℝ => δ ^ 2 - q.2 ^ 2) p :=
      (contDiff_const.sub (contDiff_snd.pow 2)).contDiffAt
    exact contDiffAt_snd.div (hinner.sqrt hpos2.ne') (Real.sqrt_pos.mpr hpos2).ne'
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp p
    (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hu
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hu
  · exact hz

/-- The horizontal unit circle in `ℝ³`. -/
private def circleInE3 (z : Circle) : E3 :=
  WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, 0]

private theorem norm_circleInE3 (z : Circle) : ‖circleInE3 z‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [circleInE3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero]
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply (z : ℂ)
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow] at h1
    linarith [sq (z : ℂ).re, sq (z : ℂ).im]
  rw [hz, Real.sqrt_one]

private theorem squashE3_circleInE3 (δ : ℝ) (z : Circle) :
    squashE3 δ (circleInE3 z) = (complexToE2 z, 0) := by
  have hu : (WithLp.toLp 2 ![circleInE3 z 0, circleInE3 z 1] : E2) = complexToE2 z := by
    ext i; fin_cases i <;> simp [circleInE3, complexToE2]
  refine Prod.ext ?_ ?_
  · change (2 / Real.sqrt (3 + ‖(WithLp.toLp 2 ![circleInE3 z 0, circleInE3 z 1] : E2)‖ ^ 2)) •
      (WithLp.toLp 2 ![circleInE3 z 0, circleInE3 z 1] : E2) = complexToE2 z
    rw [hu, norm_complexToE2_circle]
    have h4 : Real.sqrt (3 + (1 : ℝ) ^ 2) = 2 := by
      rw [show (3 + (1 : ℝ) ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, div_self two_ne_zero, one_smul]
  · change (δ / Real.sqrt (1 + (circleInE3 z 2) ^ 2)) * circleInE3 z 2 = 0
    simp [circleInE3]

/-! ### Normal-frame thickening of the interior disc to `ℝ³ ↪ S³` -/

/-- Given a smooth embedding `ψ : D² ↪ S³`, thickens its restriction to the interior disc
`ball 0 (3/4)` into a smooth embedding `ℝ³ ↪ S³` sending `circleInE3 z` to
`ψ (circleInBall (1/2) z)`. -/
private theorem exists_thickening_embedding
    {ψ : closedBall (0 : E2) 1 → S3} (hψ : IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ ψ) :
    ∃ F : SmoothEmbedding 𝓘(ℝ, E3) (𝓡 3) ∞ E3 S3,
      ∀ z : Circle, F (circleInE3 z) = ψ (circleInBall (1 / 2) (by norm_num) (by norm_num) z) := by
  let sBall : E2 → closedBall (0 : E2) 1 := fun x =>
    ⟨squashToThreeQuarters x, mem_closedBall_zero_iff.mpr
      ((norm_squashToThreeQuarters_lt x).le.trans (by norm_num))⟩
  have hsBall_smooth : ContMDiff 𝓘(ℝ, E2) (𝓡∂ 2) ∞ sBall := by
    rw [contMDiff_iff_comp_subtypeVal_closedBall]
    exact contDiff_squashToThreeQuarters.contMDiff
  have hsBall_diffImm (x : E2) : IsDiffImmersionAt 𝓘(ℝ, E2) (𝓡∂ 2) sBall x := by
    refine IsDiffImmersionAt.of_comp (hsBall_smooth.mdifferentiable (by simp) x)
      ((contMDiff_subtypeVal_closedBall (k := ∞)).mdifferentiable (by simp) _) ?_
    have hcomp : Subtype.val ∘ sBall = squashToThreeQuarters := rfl
    rw [hcomp, isDiffImmersionAt_iff]
    have hleft : unsquashFromThreeQuarters ∘ squashToThreeQuarters = id :=
      funext unsquashFromThreeQuarters_leftInv
    have hf1 : DifferentiableAt ℝ unsquashFromThreeQuarters (squashToThreeQuarters x) :=
      (contDiffAt_unsquashFromThreeQuarters (norm_squashToThreeQuarters_lt x)).differentiableAt
        (by simp)
    have hf2 : DifferentiableAt ℝ squashToThreeQuarters x :=
      contDiff_squashToThreeQuarters.differentiable (by simp) x
    have hchain := fderiv_comp x hf1 hf2
    rw [hleft, fderiv_id] at hchain
    refine ⟨(NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap.comp
      ((fderiv ℝ unsquashFromThreeQuarters (squashToThreeQuarters x)).comp
        (NormedSpace.fromTangentSpace (squashToThreeQuarters x)).toContinuousLinearMap),
      fun v => ?_⟩
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (NormedSpace.fromTangentSpace x v)) hchain
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
  let φS : E2 → S3 := ψ ∘ sBall
  have hφS_smooth : ContMDiff 𝓘(ℝ, E2) (𝓡 3) ∞ φS :=
    hψ.isImmersion.contMDiff.comp hsBall_smooth
  let φ : E2 → E4 := fun x => (φS x : E4)
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere (m := ∞) (n := 3)).comp hφS_smooth)
  have hφ_norm (x : E2) : ‖φ x‖ = 1 := mem_sphere_zero_iff_norm.mp (φS x).2
  have hφ_inj : Injective φ := by
    intro x y h
    have h1 : sBall x = sBall y := hψ.isEmbedding.injective (Subtype.ext h)
    have h2 : squashToThreeQuarters x = squashToThreeQuarters y := Subtype.ext_iff.mp h1
    simpa [unsquashFromThreeQuarters_leftInv] using congrArg unsquashFromThreeQuarters h2
  have hφ_deriv_inj (x : E2) : Injective (fderiv ℝ φ x) := by
    have hφ_eq : φ = (Subtype.val : S3 → E4) ∘ φS := rfl
    have hmd1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (φS x) :=
      (contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) _
    have hmd2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 3) φS x :=
      hφS_smooth.mdifferentiable (by simp) x
    have hchain : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) φ x =
        (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (φS x)).comp
          (mfderiv 𝓘(ℝ, E2) (𝓡 3) φS x) := by
      rw [hφ_eq, mfderiv_comp x hmd1 hmd2]
    have hval_inj : Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (φS x)) :=
      fun u₁ u₂ h => injective_mvfderiv_subtypeVal_sphere (n := 3) (φS x)
        (congrArg (NormedSpace.fromTangentSpace (φS x : E4)) h)
    have hφS_inj : Injective (mfderiv 𝓘(ℝ, E2) (𝓡 3) φS x) :=
      ((hψ.isImmersion.isDiffImmersionAt (by simp) _).comp (hsBall_diffImm x)).mfderiv_injective
    have hmf_inj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) φ x) := by
      rw [hchain]
      exact hval_inj.comp hφS_inj
    intro v₁ v₂ hv
    have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) φ x ((NormedSpace.fromTangentSpace x).symm v₁) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) φ x ((NormedSpace.fromTangentSpace x).symm v₂) := by
      rw [mfderiv_eq_fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, hv]
    exact (NormedSpace.fromTangentSpace x).symm.injective (hmf_inj h1)
  have hφ_orth (x : E2) (v : E2) : ⟪φ x, fderiv ℝ φ x v⟫ = 0 := by
    have hconst : (fun y => ⟪φ y, φ y⟫) = fun _ => (1 : ℝ) := by
      ext y; rw [real_inner_self_eq_norm_sq, hφ_norm y, one_pow]
    have hd := ((hφ_smooth.differentiable (by simp) x).hasFDerivAt).inner ℝ
      ((hφ_smooth.differentiable (by simp) x).hasFDerivAt)
    have hzero : HasFDerivAt (fun y => ⟪φ y, φ y⟫) (0 : E2 →L[ℝ] ℝ) x := by
      rw [hconst]; exact hasFDerivAt_const 1 x
    have heq := hd.unique hzero
    have hv := congrArg (fun T : E2 →L[ℝ] ℝ => T v) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply,
      real_inner_comm (φ x) (fderiv ℝ φ x v)] at hv
    linarith
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  let u₁ : E2 → E4 := fun x => fderiv ℝ φ x e₀
  let u₂ : E2 → E4 := fun x => fderiv ℝ φ x e₁
  have hu₁_smooth : ContDiff ℝ ∞ u₁ :=
    (hφ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hu₂_smooth : ContDiff ℝ ∞ u₂ :=
    (hφ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hli_frame (x : E2) : LinearIndependent ℝ ![φ x, u₁ x, u₂ x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • φ x + fderiv ℝ φ x (g 1 • e₀ + g 2 • e₁) = 0 := by
      simpa [Fin.sum_univ_three, u₁, u₂, map_add, map_smul, add_assoc] using hg
    have hdot : ⟪φ x, g 0 • φ x + fderiv ℝ φ x (g 1 • e₀ + g 2 • e₁)⟫ = 0 := by
      rw [hsum, inner_zero_right]
    rw [inner_add_right, inner_smul_right, hφ_orth x, add_zero, real_inner_self_eq_norm_sq,
      hφ_norm x, one_pow, mul_one] at hdot
    have hv0 : g 1 • e₀ + g 2 • e₁ = 0 := by
      apply hφ_deriv_inj x
      rw [map_zero]
      simpa [hdot] using hsum
    have h1 : g 1 = 0 := by
      have := congrArg (fun w : E2 => w 0) hv0
      simpa [e₀, e₁, PiLp.single_apply] using this
    have h2 : g 2 = 0 := by
      have := congrArg (fun w : E2 => w 1) hv0
      simpa [e₀, e₁, PiLp.single_apply] using this
    intro i; fin_cases i
    · exact hdot
    · exact h1
    · exact h2
  let w : E2 → E4 := fun x => cross4 (φ x) (u₁ x) (u₂ x)
  have hw_smooth : ContDiff ℝ ∞ w := contDiff_cross4 hφ_smooth hu₁_smooth hu₂_smooth
  have hw_ne (x : E2) : w x ≠ 0 := cross4_ne_zero_of_linearIndependent (hli_frame x)
  let ν : E2 → E4 := fun x => ‖w x‖⁻¹ • w x
  have hν_smooth : ContDiff ℝ ∞ ν :=
    ((hw_smooth.norm ℝ hw_ne).inv fun x => norm_ne_zero_iff.mpr (hw_ne x)).smul hw_smooth
  have hν_norm (x : E2) : ‖ν x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne x))]
  have hν_orth_φ (x : E2) : ⟪ν x, φ x⟫ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_cross4_first, mul_zero]
  have hν_orth_u₁ (x : E2) : ⟪ν x, u₁ x⟫ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_cross4_second, mul_zero]
  have hν_orth_u₂ (x : E2) : ⟪ν x, u₂ x⟫ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_cross4_third, mul_zero]
  let Fraw : E2 × ℝ → E4 := fun p => Real.cos p.2 • φ p.1 + Real.sin p.2 • ν p.1
  have hFraw_smooth : ContDiff ℝ ∞ Fraw :=
    ((Real.contDiff_cos.comp contDiff_snd).smul (hφ_smooth.comp contDiff_fst)).add
      ((Real.contDiff_sin.comp contDiff_snd).smul (hν_smooth.comp contDiff_fst))
  have hFraw_norm (p : E2 × ℝ) : ‖Fraw p‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul,
      hφ_norm, hν_norm, mul_one, mul_one, inner_smul_left, inner_smul_right,
      real_inner_comm (ν p.1) (φ p.1), hν_orth_φ, mul_zero, mul_zero, mul_zero, add_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq, one_pow]
  -- Determinant function measuring linear independence of `(Fraw, ∂₁Fraw, ∂₂Fraw, ∂_t Fraw)`.
  let dF : E2 × ℝ → (E2 × ℝ →L[ℝ] E4) := fderiv ℝ Fraw
  let det4 : E2 × ℝ → ℝ := fun p =>
    Matrix.det (Matrix.of (fun i j : Fin 4 =>
      (![Fraw p, dF p (e₀, 0), dF p (e₁, 0), dF p (0, 1)] i) j))
  have hdet4_cont : Continuous det4 := by
    have hdF_cont : Continuous dF := (hFraw_smooth.fderiv_right (m := ∞) (by simp)).continuous
    have hc (i : Fin 4) (j : Fin 4) : Continuous (fun p =>
        (![Fraw p, dF p (e₀, 0), dF p (e₁, 0), dF p (0, 1)] i) j) := by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hFraw_smooth.continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hdF_cont.clm_apply continuous_const)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hdF_cont.clm_apply continuous_const)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hdF_cont.clm_apply continuous_const)
    exact (continuous_pi fun i => continuous_pi fun j => hc i j).matrix_det
  have hFraw_deriv_zero (x : E2) :
      dF (x, 0) (e₀, 0) = u₁ x ∧ dF (x, 0) (e₁, 0) = u₂ x ∧ dF (x, 0) (0, 1) = ν x := by
    have hcomp_x : (fun y : E2 => Fraw (y, 0)) = φ := by
      ext y; simp [Fraw]
    have hdx (v : E2) : dF (x, 0) (v, 0) = fderiv ℝ φ x v := by
      have hd1 := (hFraw_smooth.differentiable (by simp) (x, 0)).hasFDerivAt
      have hd2 : HasFDerivAt (fun y : E2 => (y, (0 : ℝ)))
          ((ContinuousLinearMap.id ℝ E2).prod 0) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
      have hc := hd1.comp x hd2
      rw [show Fraw ∘ (fun y : E2 => (y, (0 : ℝ))) = φ from hcomp_x] at hc
      have huniq := hc.unique (hφ_smooth.differentiable (by simp) x).hasFDerivAt
      have := congr($huniq v)
      simpa [dF] using this
    have hdt : dF (x, 0) (0, 1) = ν x := by
      have hd1 := (hFraw_smooth.differentiable (by simp) (x, 0)).hasFDerivAt
      have hd2 : HasFDerivAt (fun t : ℝ => (x, t))
          ((0 : ℝ →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
        (hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0)
      have hc := hd1.comp 0 hd2
      have hderiv_t : HasDerivAt (fun t : ℝ => Fraw (x, t)) (ν x) 0 := by
        have hc1 : HasDerivAt (fun t : ℝ => Real.cos t • φ x) (-Real.sin 0 • φ x) 0 :=
          (Real.hasDerivAt_cos 0).smul_const (φ x)
        have hc2 : HasDerivAt (fun t : ℝ => Real.sin t • ν x) (Real.cos 0 • ν x) 0 :=
          (Real.hasDerivAt_sin 0).smul_const (ν x)
        have hc12 : HasDerivAt (fun t : ℝ => Real.cos t • φ x + Real.sin t • ν x)
            (-Real.sin 0 • φ x + Real.cos 0 • ν x) 0 := HasDerivAt.add hc1 hc2
        rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at hc12
        exact hc12
      have huniq := hc.hasDerivAt.unique hderiv_t
      simpa [dF] using huniq
    exact ⟨hdx e₀, hdx e₁, hdt⟩
  have hdet4_ne_zero (x : E2) : det4 (x, 0) ≠ 0 := by
    have ⟨h1, h2, h3⟩ := hFraw_deriv_zero x
    have h0 : Fraw (x, 0) = φ x := by simp [Fraw]
    have hdet_eq : det4 (x, 0) =
        Matrix.det (Matrix.of (fun i j : Fin 4 => (![φ x, u₁ x, u₂ x, ν x] i) j)) := by
      simp [det4, h0, h1, h2, h3]
    rw [hdet_eq]
    have hdet_neg :
        Matrix.det (Matrix.of (fun i j : Fin 4 => (![φ x, u₁ x, u₂ x, ν x] i) j)) =
          -Matrix.det (Matrix.of (fun i j : Fin 4 => (![ν x, φ x, u₁ x, u₂ x] i) j)) := by
      rw [det_fin_four, det_fin_four]
      simp only [det3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdet_neg, ← inner_cross4_eq_det]
    have hpos : ⟪w x, ν x⟫ = ‖w x‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [norm_ne_zero_iff.mpr (hw_ne x)]
    change -(⟪w x, ν x⟫) ≠ 0
    rw [hpos]
    exact neg_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne x))
  have hdF_inj_of_det4 {p : E2 × ℝ} (hdet : det4 p ≠ 0) : Injective (dF p) := by
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j : Fin 4 =>
      (![Fraw p, dF p (e₀, 0), dF p (e₁, 0), dF p (0, 1)] i) j)
    have hliM : LinearIndependent ℝ M :=
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hliV : LinearIndependent ℝ ![Fraw p, dF p (e₀, 0), dF p (e₁, 0), dF p (0, 1)] := by
      have hM_eq : M = (EuclideanSpace.equiv (Fin 4) ℝ) ∘
          ![Fraw p, dF p (e₀, 0), dF p (e₁, 0), dF p (0, 1)] := by ext i j; rfl
      rw [hM_eq] at hliM
      exact hliM.of_comp (EuclideanSpace.equiv (Fin 4) ℝ).toLinearMap
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_decomp :
        v = (v.1 0) • (e₀, (0 : ℝ)) + (v.1 1) • (e₁, (0 : ℝ)) + v.2 • (0, (1 : ℝ)) := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [e₀, e₁]
      · simp
    have hsum : ∑ i : Fin 4, (![0, v.1 0, v.1 1, v.2] i) •
        (![Fraw p, dF p (e₀, 0), dF p (e₁, 0), dF p (0, 1)] i) = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, zero_add]
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hv_decomp, hv]
    have hzero := Fintype.linearIndependent_iff.mp hliV ![0, v.1 0, v.1 1, v.2] hsum
    apply Prod.ext
    · ext i; fin_cases i
      · exact hzero 1
      · exact hzero 2
    · exact hzero 3
  -- Local injectivity of `Fraw` around `(x, 0)` via `(p, r) ↦ (1 + r) • Fraw p`.
  have hFraw_locInj (x : E2) : ∃ U ∈ 𝓝 (x, (0 : ℝ)), InjOn Fraw U := by
    let G : (E2 × ℝ) × ℝ → E4 := fun q => (1 + q.2) • Fraw q.1
    have hG_smooth : ContDiff ℝ ∞ G :=
      (contDiff_const.add contDiff_snd).smul (hFraw_smooth.comp contDiff_fst)
    have hG_deriv_inj : Injective (fderiv ℝ G ((x, 0), 0)) := by
      have hG1 (v : E2 × ℝ) : fderiv ℝ G ((x, 0), 0) (v, 0) = dF (x, 0) v := by
        have hd1 := (hG_smooth.differentiable (by simp) ((x, 0), 0)).hasFDerivAt
        have hd2 : HasFDerivAt (fun p : E2 × ℝ => (p, (0 : ℝ)))
            ((ContinuousLinearMap.id ℝ (E2 × ℝ)).prod 0) (x, 0) :=
          (hasFDerivAt_id _).prodMk (hasFDerivAt_const 0 _)
        have hc := hd1.comp (x, 0) hd2
        have hcomp : G ∘ (fun p : E2 × ℝ => (p, (0 : ℝ))) = Fraw := by ext p; simp [G]
        rw [hcomp] at hc
        have huniq := hc.unique (hFraw_smooth.differentiable (by simp) (x, 0)).hasFDerivAt
        simpa [dF] using congr($huniq v)
      have hG2 : fderiv ℝ G ((x, 0), 0) (0, 1) = φ x := by
        have hd1 := (hG_smooth.differentiable (by simp) ((x, 0), 0)).hasFDerivAt
        have hd2 : HasFDerivAt (fun r : ℝ => ((x, (0 : ℝ)), r))
            ((0 : ℝ →L[ℝ] E2 × ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
          (hasFDerivAt_const _ 0).prodMk (hasFDerivAt_id 0)
        have hc := hd1.comp 0 hd2
        have hderiv : HasDerivAt (fun r : ℝ => (1 + r) • Fraw (x, 0)) (φ x) 0 := by
          simpa [Fraw] using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).smul_const
            (Fraw (x, 0))
        simpa [G] using hc.hasDerivAt.unique hderiv
      rw [injective_iff_map_eq_zero]
      intro ⟨v, r⟩ hvr
      have hdecomp : fderiv ℝ G ((x, 0), 0) (v, r) = dF (x, 0) v + r • φ x := by
        have hsplit : (v, r) = (v, 0) + r • (0, (1 : ℝ)) := by simp
        rw [hsplit, map_add, map_smul, hG1, hG2]
      rw [hdecomp] at hvr
      have ⟨h1, h2, h3⟩ := hFraw_deriv_zero x
      have hv_decomp :
          v = (v.1 0) • (e₀, (0 : ℝ)) + (v.1 1) • (e₁, (0 : ℝ)) + v.2 • (0, (1 : ℝ)) := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [e₀, e₁]
        · simp
      have hdv : dF (x, 0) v = v.1 0 • u₁ x + v.1 1 • u₂ x + v.2 • ν x := by
        conv_lhs => rw [hv_decomp]
        rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
      have hdot : ⟪dF (x, 0) v + r • φ x, φ x⟫ = 0 := by rw [hvr, inner_zero_left]
      rw [hdv] at hdot
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, u₁, u₂,
        real_inner_comm (φ x) (fderiv ℝ φ x e₀), real_inner_comm (φ x) (fderiv ℝ φ x e₁),
        hφ_orth x e₀, hφ_orth x e₁, hν_orth_φ x, real_inner_self_eq_norm_sq, hφ_norm x,
        mul_zero, zero_add, one_pow, mul_one] at hdot
      have hv0 : v = 0 := by
        apply hdF_inj_of_det4 (hdet4_ne_zero x)
        rw [map_zero]
        simpa [hdot] using hvr
      exact Prod.ext hv0 hdot
    have hfin : finrank ℝ ((E2 × ℝ) × ℝ) = finrank ℝ E4 := by
      simp [Module.finrank_prod]
    let eLin : ((E2 × ℝ) × ℝ) ≃L[ℝ] E4 :=
      (LinearEquiv.ofInjective (fderiv ℝ G ((x, 0), 0)).toLinearMap hG_deriv_inj
        |>.trans (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq
          (by rw [LinearMap.finrank_range_of_inj hG_deriv_inj, hfin])))).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt G (eLin : ((E2 × ℝ) × ℝ) →L[ℝ] E4) ((x, 0), 0) := by
      have heq : (eLin : ((E2 × ℝ) × ℝ) →L[ℝ] E4) = fderiv ℝ G ((x, 0), 0) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [heq]
      exact hG_smooth.hasStrictFDerivAt (x := ((x, 0), 0)) (by simp)
    let L := hstrict.toOpenPartialHomeomorph G
    have hmem : ((x, 0), (0 : ℝ)) ∈ L.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hopen : IsOpen L.source := L.open_source
    let U : Set (E2 × ℝ) := {p | (p, (0 : ℝ)) ∈ L.source}
    have hU_open : IsOpen U := hopen.preimage (continuous_id.prodMk continuous_const)
    refine ⟨U, hU_open.mem_nhds hmem, fun p hp q hq hpq => ?_⟩
    have hGeq : G (p, 0) = G (q, 0) := by simp [G, hpq]
    have hLeq : L (p, 0) = L (q, 0) := hGeq
    have hinj := L.injOn hp hq hLeq
    exact congrArg Prod.fst hinj
  -- Choose `δ₁ > 0` so `det4 ≠ 0` on `closedBall (0 : E2) 2 × [-δ₁, δ₁]`.
  have hK : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall 0 2
  obtain ⟨δ₁, hδ₁_pos, hδ₁_det⟩ :
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ closedBall (0 : E2) 2, ∀ t ∈ Icc (-δ₁) δ₁, det4 (x, t) ≠ 0 := by
    have hopen : IsOpen {p : E2 × ℝ | det4 p ≠ 0} := isOpen_ne_fun hdet4_cont continuous_const
    have hsub : closedBall (0 : E2) 2 ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ {p | det4 p ≠ 0} := by
      rintro ⟨x, t⟩ ⟨_, ht⟩
      simp only [mem_singleton_iff] at ht
      subst ht
      exact hdet4_ne_zero x
    obtain ⟨U, V, hU, hV, hKU, h0V, hUV⟩ :=
      generalized_tube_lemma hK isCompact_singleton hopen hsub
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V rfl)
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, fun x hx t ht => hUV ⟨hKU hx, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt (half_lt_self hδ₁_pos)
  -- Choose `δ ∈ (0, δ₁]` so `Fraw` is injective on `closedBall (0 : E2) 2 × [-δ, δ]`.
  obtain ⟨δ, hδ_pos, hδ_le, hδ_inj⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧
        InjOn Fraw (closedBall (0 : E2) 2 ×ˢ Icc (-δ) δ) := by
    by_contra hcontra
    push Not at hcontra
    have hseq : ∀ n : ℕ, ∃ p q : E2 × ℝ,
        p ∈ closedBall (0 : E2) 2 ×ˢ Icc (-(δ₁ / (n + 1 : ℝ))) (δ₁ / (n + 1 : ℝ)) ∧
        q ∈ closedBall (0 : E2) 2 ×ˢ Icc (-(δ₁ / (n + 1 : ℝ))) (δ₁ / (n + 1 : ℝ)) ∧
        Fraw p = Fraw q ∧ p ≠ q := by
      intro n
      have hdn : 0 < δ₁ / (n + 1 : ℝ) := by positivity
      have hdn_le : δ₁ / (n + 1 : ℝ) ≤ δ₁ := div_le_self hδ₁_pos.le (by linarith)
      have hnot := hcontra (δ₁ / (n + 1 : ℝ)) hdn hdn_le
      unfold InjOn at hnot
      push Not at hnot
      obtain ⟨p, hp, q, hq, hEq, hne⟩ := hnot
      exact ⟨p, q, hp, hq, hEq, hne⟩
    choose p q hp hq hFpq hpq using hseq
    have hpK : ∀ n, (p n).1 ∈ closedBall (0 : E2) 2 := fun n => (hp n).1
    have hqK : ∀ n, (q n).1 ∈ closedBall (0 : E2) 2 := fun n => (hq n).1
    obtain ⟨x, hxK, φ₁, hφ₁_mono, hpx⟩ := hK.tendsto_subseq hpK
    obtain ⟨y, hyK, φ₂, hφ₂_mono, hqy⟩ := hK.tendsto_subseq (fun n => hqK (φ₁ n))
    let ψn : ℕ → ℕ := φ₁ ∘ φ₂
    have hψn_mono : StrictMono ψn := hφ₁_mono.comp hφ₂_mono
    have hpx' : Tendsto (fun n => (p (ψn n)).1) atTop (𝓝 x) :=
      hpx.comp hφ₂_mono.tendsto_atTop
    have hpt : Tendsto (fun n => (p (ψn n)).2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => δ₁ / ((ψn n : ℝ) + 1)) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, abs_le]
        exact (hp (ψn n)).2
      · have h0 : Tendsto (fun n : ℕ => δ₁ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h0.comp hψn_mono.tendsto_atTop
    have hqt : Tendsto (fun n => (q (ψn n)).2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => δ₁ / ((ψn n : ℝ) + 1)) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, abs_le]
        exact (hq (ψn n)).2
      · have h0 : Tendsto (fun n : ℕ => δ₁ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h0.comp hψn_mono.tendsto_atTop
    have hp_lim : Tendsto (fun n => p (ψn n)) atTop (𝓝 (x, 0)) := hpx'.prodMk_nhds hpt
    have hq_lim : Tendsto (fun n => q (ψn n)) atTop (𝓝 (y, 0)) := hqy.prodMk_nhds hqt
    have hFlim1 : Tendsto (fun n => Fraw (p (ψn n))) atTop (𝓝 (Fraw (x, 0))) :=
      (hFraw_smooth.continuous.tendsto _).comp hp_lim
    have hFlim2 : Tendsto (fun n => Fraw (q (ψn n))) atTop (𝓝 (Fraw (y, 0))) :=
      (hFraw_smooth.continuous.tendsto _).comp hq_lim
    have hFxy : Fraw (x, 0) = Fraw (y, 0) := by
      have hFlim1' : Tendsto (fun n => Fraw (q (ψn n))) atTop (𝓝 (Fraw (x, 0))) := by
        simpa only [hFpq] using hFlim1
      exact tendsto_nhds_unique hFlim1' hFlim2
    have hxy : x = y := hφ_inj (by simpa [Fraw] using hFxy)
    subst hxy
    obtain ⟨U, hU, hU_inj⟩ := hFraw_locInj x
    have hevp : ∀ᶠ n in atTop, p (ψn n) ∈ U := hp_lim.eventually hU
    have hevq : ∀ᶠ n in atTop, q (ψn n) ∈ U := hq_lim.eventually hU
    obtain ⟨n, hpn, hqn⟩ := (hevp.and hevq).exists
    exact hpq (ψn n) (hU_inj hpn hqn (hFpq (ψn n)))
  -- Assemble `F : E3 → S3` by `F v = ⟨Fraw (squashE3 δ v), ...⟩`.
  let Ffun : E3 → S3 := fun v => ⟨Fraw (squashE3 δ v), mem_sphere_zero_iff_norm.mpr (hFraw_norm _)⟩
  have hF_smooth : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ Ffun :=
    (hFraw_smooth.comp (contDiff_squashE3 δ)).contMDiff.codRestrict_sphere _
  have hF_inj : Injective Ffun := by
    intro v₁ v₂ h
    have h1 : Fraw (squashE3 δ v₁) = Fraw (squashE3 δ v₂) := Subtype.ext_iff.mp h
    have hm1 := squashE3_mem hδ_pos v₁
    have hm2 := squashE3_mem hδ_pos v₂
    have hsq_eq : squashE3 δ v₁ = squashE3 δ v₂ :=
      hδ_inj ⟨mem_closedBall_zero_iff.mpr hm1.1.le, abs_le.mp hm1.2.le⟩
        ⟨mem_closedBall_zero_iff.mpr hm2.1.le, abs_le.mp hm2.2.le⟩ h1
    simpa [unsquashE3_leftInv hδ_pos] using congrArg (unsquashE3 δ) hsq_eq
  have hF_imm : IsImmersion 𝓘(ℝ, E3) (𝓡 3) ∞ Ffun := by
    refine hF_smooth.isImmersion_of_injective_mfderiv (by simp) fun v => ?_
    have hval : (Subtype.val : S3 → E4) ∘ Ffun = Fraw ∘ squashE3 δ := rfl
    have hmd1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (Ffun v) :=
      (contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) _
    have hmd2 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) Ffun v :=
      hF_smooth.mdifferentiable (by simp) v
    have hchain : (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (Ffun v)).comp
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) Ffun v) =
          (NormedSpace.fromTangentSpace ((Fraw ∘ squashE3 δ) v)).symm.toContinuousLinearMap.comp
            (((dF (squashE3 δ v)).comp (fderiv ℝ (squashE3 δ) v)).comp
              (NormedSpace.fromTangentSpace v).toContinuousLinearMap) := by
      rw [← mfderiv_comp v hmd1 hmd2, hval, mfderiv_eq_fderiv,
        fderiv_comp v (hFraw_smooth.differentiable (by simp) _)
          ((contDiff_squashE3 δ).differentiable (by simp) v)]
    have hm := squashE3_mem hδ_pos v
    have hdet : det4 (squashE3 δ v) ≠ 0 :=
      hδ₁_det _ (mem_closedBall_zero_iff.mpr hm.1.le) _
        (abs_le.mp (hm.2.le.trans hδ_le))
    have hsq_inj : Injective (fderiv ℝ (squashE3 δ) v) := by
      have hleft : unsquashE3 δ ∘ squashE3 δ = id := funext (unsquashE3_leftInv hδ_pos)
      have hc := fderiv_comp v
        ((contDiffAt_unsquashE3 hm.1 hm.2).differentiableAt (by simp))
        ((contDiff_squashE3 δ).differentiable (by simp) v)
      rw [hleft, fderiv_id] at hc
      exact Function.LeftInverse.injective (g := fderiv ℝ (unsquashE3 δ) (squashE3 δ v))
        fun w => by
          have h1 := congrArg (fun T : E3 →L[ℝ] E3 => T w) hc
          simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1.symm
    have hcomp_inj : Injective ((mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (Ffun v)).comp
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) Ffun v)) := by
      rw [hchain]
      exact (NormedSpace.fromTangentSpace ((Fraw ∘ squashE3 δ) v)).symm.injective.comp
        ((hdF_inj_of_det4 hdet).comp (hsq_inj.comp (NormedSpace.fromTangentSpace v).injective))
    exact Injective.of_comp hcomp_inj
  have hF_locDiff : IsLocalDiffeomorph 𝓘(ℝ, E3) (𝓡 3) ∞ Ffun :=
    hF_imm.isLocalDiffeomorph rfl (by simp)
  have hF_emb : IsSmoothEmbedding 𝓘(ℝ, E3) (𝓡 3) ∞ Ffun :=
    ⟨hF_imm, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      hF_smooth.continuous hF_inj hF_locDiff.isOpenMap).isEmbedding⟩
  refine ⟨SmoothEmbedding.ofIsSmoothEmbedding Ffun hF_emb, fun z => Subtype.ext ?_⟩
  rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
  change Fraw (squashE3 δ (circleInE3 z)) =
    (ψ (circleInBall (1 / 2) (by norm_num) (by norm_num) z) : E4)
  rw [squashE3_circleInE3]
  simp only [Fraw, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  change (ψ (sBall (complexToE2 z)) : E4) = _
  congr 2
  apply Subtype.ext
  exact squashToThreeQuarters_of_norm_eq_one (norm_complexToE2_circle z)

/-! ### Standard stereographic model for `unknot` and Palais–Cerf alignment -/

/-- Inverse stereographic projection from `(0, 0, 0, -1)` sending `circleInE3 z` to `unknot z`. -/
private def invStereoVec (v : E3) : E4 :=
  (1 / (1 + ‖v‖ ^ 2)) • WithLp.toLp 2 ![2 * v 0, 2 * v 1, 2 * v 2, 1 - ‖v‖ ^ 2]

private theorem norm_invStereoVec (v : E3) : ‖invStereoVec v‖ = 1 := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, invStereoVec, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow]
  rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![2 * v 0, 2 * v 1, 2 * v 2, 1 - ‖v‖ ^ 2]),
    Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, one_pow]
  field_simp [hpos.ne']
  nlinarith [hv]

private def stereoBack (y : E4) : E3 :=
  (1 / (1 + y 3)) • WithLp.toLp 2 ![y 0, y 1, y 2]

private theorem stereoBack_leftInv (v : E3) : stereoBack (invStereoVec v) = v := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  ext i
  fin_cases i <;>
    · simp [stereoBack, invStereoVec]
      field_simp [hpos.ne']
      ring

private theorem contDiff_invStereoVec : ContDiff ℝ ∞ invStereoVec := by
  have hden : ContDiff ℝ ∞ (fun v : E3 => 1 / (1 + ‖v‖ ^ 2)) :=
    contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun v => by positivity
  have hvec : ContDiff ℝ ∞ (fun v : E3 =>
      (WithLp.toLp 2 ![2 * v 0, 2 * v 1, 2 * v 2, 1 - ‖v‖ ^ 2] : E4)) := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    · exact contDiff_const.sub (contDiff_norm_sq ℝ)
  exact hden.smul hvec

private theorem contDiffAt_stereoBack {y : E4} (hy : 1 + y 3 ≠ 0) :
    ContDiffAt ℝ ∞ stereoBack y := by
  have hden : ContDiffAt ℝ ∞ (fun w : E4 => 1 / (1 + w 3)) y :=
    contDiffAt_const.div
      (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt) hy
  have hvec : ContDiff ℝ ∞ (fun w : E4 => (WithLp.toLp 2 ![w 0, w 1, w 2] : E3)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  exact hden.smul hvec.contDiffAt

private def unknotModelEmbedding : SmoothEmbedding 𝓘(ℝ, E3) (𝓡 3) ∞ E3 S3 := by
  let g : E3 → S3 := fun v => ⟨invStereoVec v, mem_sphere_zero_iff_norm.mpr (norm_invStereoVec v)⟩
  have hg_smooth : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ g :=
    contDiff_invStereoVec.contMDiff.codRestrict_sphere _
  have hpos3 (v : E3) : 1 + invStereoVec v 3 ≠ 0 := by
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have h3 : 1 + invStereoVec v 3 = 2 / (1 + ‖v‖ ^ 2) := by
      simp only [invStereoVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
      field_simp [hpos.ne']
      ring
    rw [h3]; positivity
  have hg_imm : IsImmersion 𝓘(ℝ, E3) (𝓡 3) ∞ g := by
    refine hg_smooth.isImmersion_of_injective_mfderiv (by simp) fun v => ?_
    have hmd1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (g v) :=
      (contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) _
    have hmd2 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) g v := hg_smooth.mdifferentiable (by simp) v
    have hcomp_f : stereoBack ∘ invStereoVec = id := funext stereoBack_leftInv
    have hfchain := fderiv_comp v ((contDiffAt_stereoBack (hpos3 v)).differentiableAt (by simp))
      (contDiff_invStereoVec.differentiable (by simp) v)
    rw [hcomp_f, fderiv_id] at hfchain
    have hfinj : Injective (fderiv ℝ invStereoVec v) :=
      Function.LeftInverse.injective (g := fderiv ℝ stereoBack (invStereoVec v)) fun w => by
        have h1 := congrArg (fun T : E3 →L[ℝ] E3 => T w) hfchain
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1.symm
    have hinv_eq : (Subtype.val : S3 → E4) ∘ g = invStereoVec := rfl
    have hchain := mfderiv_comp v hmd1 hmd2
    rw [hinv_eq, mfderiv_eq_fderiv] at hchain
    have hcomp_inj : Injective ((mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (g v)).comp
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) g v)) := by
      rw [← hchain]
      exact (NormedSpace.fromTangentSpace (invStereoVec v)).symm.injective.comp
        (hfinj.comp (NormedSpace.fromTangentSpace v).injective)
    exact Injective.of_comp hcomp_inj
  have hg_inj : Injective g := fun v₁ v₂ h => by
    have h' := congrArg stereoBack (Subtype.ext_iff.mp h)
    simpa [g, stereoBack_leftInv] using h'
  have hg_emb : IsSmoothEmbedding 𝓘(ℝ, E3) (𝓡 3) ∞ g :=
    ⟨hg_imm, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      hg_smooth.continuous hg_inj (hg_imm.isLocalDiffeomorph rfl (by simp)).isOpenMap).isEmbedding⟩
  exact SmoothEmbedding.ofIsSmoothEmbedding g hg_emb

private theorem unknotModelEmbedding_circleInE3 (z : Circle) :
    unknotModelEmbedding (circleInE3 z) = unknot z := by
  apply Subtype.ext
  rw [unknotModelEmbedding, SmoothEmbedding.ofIsSmoothEmbedding_apply]
  change invStereoVec (circleInE3 z) = (unknot z : E4)
  ext i
  rw [invStereoVec, norm_circleInE3]
  fin_cases i <;> simp [circleInE3] <;> ring

/-- Reflection `(v₀, v₁, v₂) ↦ (v₀, v₁, -v₂)` of `ℝ³`, fixing the horizontal plane pointwise and
reversing orientation. -/
private def reflE3 : E3 ≃L[ℝ] E3 :=
  { toFun := fun v => WithLp.toLp 2 ![v 0, v 1, -v 2]
    invFun := fun v => WithLp.toLp 2 ![v 0, v 1, -v 2]
    map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun c v => by ext i; fin_cases i <;> simp
    left_inv := fun v => by ext i; fin_cases i <;> simp
    right_inv := fun v => by ext i; fin_cases i <;> simp
    continuous_toFun := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.neg
    continuous_invFun := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.neg }

private theorem det_reflE3_neg : LinearMap.det (reflE3 : E3 →ₗ[ℝ] E3) < 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (reflE3 : E3 →ₗ[ℝ] E3) =
      Matrix.diagonal (![(1 : ℝ), 1, -1]) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, reflE3, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [hM, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- Precomposing with `reflE3` if necessary turns any smooth embedding `ℝ³ ↪ S³` into one that
preserves orientations at `0` while agreeing on the horizontal circle `circleInE3`. -/
private theorem exists_orientationPreserving_matching_circle
    (f : SmoothEmbedding 𝓘(ℝ, E3) (𝓡 3) ∞ E3 S3)
    (o3 : Manifold.Orientation 𝓘(ℝ, E3) E3 (Fin 3))
    (oS3 : Manifold.Orientation (𝓡 3) S3 (Fin 3)) :
    ∃ f' : SmoothEmbedding 𝓘(ℝ, E3) (𝓡 3) ∞ E3 S3,
      o3.IsOrientationPreservingAt oS3 f' 0 ∧
        ∀ z : Circle, f' (circleInE3 z) = f (circleInE3 z) := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ f 0 :=
    f.isLocalDiffeomorph rfl (by simp) 0
  rcases hloc.isOrientationPreservingAt_or_isOrientationReversingAt (by simp) o3 oS3 with hp | hr
  · exact ⟨f, hp, fun _ => rfl⟩
  · refine ⟨f.compDiffeomorph reflE3.toDiffeomorph, ?_, fun z => ?_⟩
    · have h0 : reflE3 0 = 0 := map_zero reflE3
      rw [SmoothEmbedding.coe_compDiffeomorph]
      exact Manifold.Orientation.isOrientationPreservingAt_comp_of_det_neg
        (h0.symm ▸ hr) det_reflE3_neg
    · rw [SmoothEmbedding.compDiffeomorph_apply]
      congr 1
      change (WithLp.toLp 2 ![((circleInE3 z) 0), ((circleInE3 z) 1), -((circleInE3 z) 2)] : E3) =
        circleInE3 z
      ext i
      fin_cases i <;> simp [circleInE3]

public section

/-- A smooth knot in `S³` that bounds a smoothly embedded closed 2-disc `ψ : D² ↪ S³` is smoothly
ambient isotopic to the standard unknot. -/
theorem smoothAmbientIsotopic_unknot_of_closedBall_embedding
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hψ : IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ ψ)
    (hbdry : ψ '' (𝓡∂ 2).boundary (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = Set.range K) :
    SmoothEmbedding.SmoothAmbientIsotopic K unknot := by
  let K₁ : SmoothCircleEmbedding (𝓡 3) S3 :=
    SmoothEmbedding.ofIsSmoothEmbedding (ψ ∘ circleInBall 1 zero_le_one le_rfl)
      (isSmoothEmbedding_comp_circleInBall hψ zero_lt_one le_rfl)
  let Khalf : SmoothCircleEmbedding (𝓡 3) S3 :=
    SmoothEmbedding.ofIsSmoothEmbedding (ψ ∘ circleInBall (1 / 2) (by norm_num) (by norm_num))
      (isSmoothEmbedding_comp_circleInBall hψ (by norm_num) (by norm_num))
  have hrange_K₁ : range K₁ = range K := by
    rw [← hbdry]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨circleInBall 1 zero_le_one le_rfl z, ?_, ?_⟩
      · rw [boundary_closedBall, mem_preimage, mem_sphere_zero_iff_norm]
        change ‖(1 : ℝ) • complexToE2 z‖ = 1
        rw [one_smul, norm_complexToE2_circle]
      · rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
        rfl
    · rintro ⟨x, hx, rfl⟩
      rw [boundary_closedBall, mem_preimage, mem_sphere_zero_iff_norm] at hx
      let z : Circle := ⟨complexToE2.symm x, mem_sphere_zero_iff_norm.mpr
        (by rw [complexToE2.symm.norm_map, hx])⟩
      refine ⟨z, ?_⟩
      rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
      change ψ (circleInBall 1 zero_le_one le_rfl z) = ψ x
      congr 1
      apply Subtype.ext
      change (1 : ℝ) • complexToE2 (complexToE2.symm x) = x
      rw [one_smul, LinearIsometryEquiv.apply_symm_apply]
  have hshrink : SmoothEmbedding.SmoothAmbientIsotopic K₁ Khalf :=
    smoothAmbientIsotopic_radial_shrink hψ
  obtain ⟨F, hF_circ⟩ := exists_thickening_embedding hψ
  let o3 : Manifold.Orientation 𝓘(ℝ, E3) E3 (Fin 3) :=
    Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation (by simp)
  let oS3 : Manifold.Orientation (𝓡 3) S3 (Fin 3) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
  obtain ⟨F', hF'_op, hF'_circ⟩ := exists_orientationPreserving_matching_circle F o3 oS3
  obtain ⟨G', hG'_op, hG'_circ⟩ :=
    exists_orientationPreserving_matching_circle unknotModelEmbedding o3 oS3
  obtain ⟨Φ, -, -, -, hΦ⟩ := F'.exists_diffeotopy_eqOn_of_isOrientationPreservingAt G' o3 oS3
    hF'_op hG'_op (isCompact_closedBall (0 : E3) 1)
  have hhalf_unknot : SmoothEmbedding.SmoothAmbientIsotopic Khalf unknot := by
    refine SmoothEmbedding.SmoothAmbientIsotopic.of_diffeotopy Φ fun z => ?_
    have hz_mem : circleInE3 z ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_circleInE3]
    have hstep := hΦ hz_mem
    simp only [comp_apply, hF'_circ z, hG'_circ z, hF_circ z,
      unknotModelEmbedding_circleInE3 z] at hstep
    change Φ.final (Khalf z) = unknot z
    rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
    exact hstep
  have hK₁_unknot : SmoothEmbedding.SmoothAmbientIsotopic K₁ unknot :=
    hshrink.trans hhalf_unknot
  obtain ⟨Ψ, hΨ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp hK₁_unknot
  let K' : SmoothCircleEmbedding (𝓡 3) S3 := K.transDiffeomorph Ψ.final
  have hKK' : SmoothEmbedding.SmoothAmbientIsotopic K K' :=
    SmoothEmbedding.SmoothAmbientIsotopic.of_diffeotopy Ψ fun z =>
      (SmoothEmbedding.transDiffeomorph_apply K Ψ.final z).symm
  have hrange_K' : range K' = range unknot := by
    have h1 : range K' = Ψ.final '' range K := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨K z, ⟨z, rfl⟩, (SmoothEmbedding.transDiffeomorph_apply K Ψ.final z).symm⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, SmoothEmbedding.transDiffeomorph_apply K Ψ.final z⟩
    rw [h1, ← hrange_K₁]
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (hΨ z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨K₁ z, ⟨z, rfl⟩, hΨ z⟩
  exact hKK'.trans (smoothAmbientIsotopic_unknot_of_range_eq K' hrange_K')

end

end TauCeti
