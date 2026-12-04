/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Conformal Riemannian Metrics and 2D Laplacian Invariance on Riemann Surfaces

On any compact Hausdorff Riemann surface `X`, we construct a smooth (`C^∞`) Riemannian metric `g`
on the underlying real manifold that is invariant under multiplication by `I` in preferred tangent
coordinates at every point, and prove the 2D conformal invariance of the Laplace–Beltrami operator:
in any preferred chart `α`,
`chartVolumeDensity α y * laplaceBeltrami φ y = √(det E) * Δ (φ ∘ e_α⁻¹) (e_α y)`,
where `E = Matrix.gram ℝ (Module.finBasis ℝ ℂ)`.

We also provide chart pushforwards of Euclidean test functions `pushTestFn`, local integrability
pullbacks, and pointwise agreement on chart overlaps from a.e. identities.

## Main definitions and results

* `TauCeti.RiemannSurface.stdGramMatrix`: the Euclidean Gram matrix of `Module.finBasis ℝ ℂ`.
* `TauCeti.RiemannSurface.exists_conformal_metric`: existence of a smooth `I`-invariant Riemannian
  metric on any compact Hausdorff Riemann surface.
* `TauCeti.RiemannSurface.chartVolumeDensity_mul_laplaceBeltrami_eq`: 2D conformal invariance of
  the Laplace–Beltrami operator.
* `TauCeti.RiemannSurface.pushTestFn`: smooth pushforward of a coordinate test function.
* `TauCeti.RiemannSurface.integral_mul_neg_laplaceBeltrami_pushTestFn`: conversion of the weak
  Laplace–Beltrami pairing on `WithMetric g` to the Euclidean Laplacian pairing in charts.
-/

public noncomputable section

open Bundle Complex Filter InnerProductSpace Laplacian MeasureTheory Metric
  Riemannian.Tensor Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold Matrix

namespace TauCeti.RiemannSurface

/-! ### Section 1: Euclidean Gram matrix and trace identity on `ℂ` -/

/-- The Euclidean Gram matrix of `Module.finBasis ℝ ℂ`. -/
def stdGramMatrix :
    Matrix (Fin (Module.finrank ℝ ℂ)) (Fin (Module.finrank ℝ ℂ)) ℝ :=
  Matrix.gram ℝ (Module.finBasis ℝ ℂ)

/-- Entrywise evaluation of `stdGramMatrix`. -/
@[simp]
theorem stdGramMatrix_apply (i j : Fin (Module.finrank ℝ ℂ)) :
    stdGramMatrix i j = inner ℝ (Module.finBasis ℝ ℂ i) (Module.finBasis ℝ ℂ j) :=
  Matrix.gram_apply (Module.finBasis ℝ ℂ) i j

/-- `stdGramMatrix` is positive definite. -/
theorem stdGramMatrix_posDef : stdGramMatrix.PosDef :=
  Matrix.posDef_gram_of_linearIndependent (Module.finBasis ℝ ℂ).linearIndependent

/-- `stdGramMatrix` has strictly positive determinant. -/
theorem stdGramMatrix_det_pos : 0 < stdGramMatrix.det :=
  stdGramMatrix_posDef.det_pos

/-- For any continuous real bilinear form `H` on `ℂ`, the inverse-Gram contraction in
`Module.finBasis ℝ ℂ` equals the Euclidean trace `TauCeti.traceL H`. -/
private theorem sum_stdGramMatrix_inv_mul_eq_traceL (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    ∑ k, ∑ j, stdGramMatrix⁻¹ k j * H (Module.finBasis ℝ ℂ k) (Module.finBasis ℝ ℂ j) =
      TauCeti.traceL H := by
  set b := Module.finBasis ℝ ℂ
  set v := stdOrthonormalBasis ℝ ℂ
  set M : Matrix (Fin (Module.finrank ℝ ℂ)) (Fin (Module.finrank ℝ ℂ)) ℝ :=
    Matrix.of fun r k ↦ inner ℝ (v r) (b k)
  have hb_exp (k : Fin (Module.finrank ℝ ℂ)) : b k = ∑ r, M r k • v r := by
    have h := v.sum_repr' (b k)
    simpa [M] using h.symm
  have hv_ortho := orthonormal_iff_ite.mp v.orthonormal
  have hE : stdGramMatrix = Mᵀ * M := by
    ext k j
    rw [stdGramMatrix_apply, Matrix.mul_apply]
    conv_lhs => rw [hb_exp k, hb_exp j]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hv_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.transpose_apply, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hM_unit : IsUnit M.det := by
    have hdet := stdGramMatrix_det_pos.ne'
    rw [hE, Matrix.det_mul, Matrix.det_transpose] at hdet
    exact isUnit_iff_ne_zero.mpr (mul_self_ne_zero.mp hdet)
  have hMEM : M * stdGramMatrix⁻¹ * Mᵀ = 1 := by
    have hMt_unit : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
    have hEinv : stdGramMatrix⁻¹ = M⁻¹ * Mᵀ⁻¹ := by
      rw [hE, Matrix.mul_inv_rev]
    rw [hEinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mul,
      Matrix.nonsing_inv_mul Mᵀ hMt_unit]
  have hsum (r s : Fin (Module.finrank ℝ ℂ)) :
      ∑ k, ∑ j, stdGramMatrix⁻¹ k j * (M r k * M s j) = if r = s then 1 else 0 := by
    have h := congrFun (congrFun hMEM r) s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    rw [← h]
    calc
      ∑ k, ∑ j, stdGramMatrix⁻¹ k j * (M r k * M s j)
          = ∑ j, ∑ k, M r k * stdGramMatrix⁻¹ k j * M s j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j, (∑ k, M r k * stdGramMatrix⁻¹ k j) * M s j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  rw [TauCeti.traceL_apply]
  calc
    ∑ k, ∑ j, stdGramMatrix⁻¹ k j * H (b k) (b j)
        = ∑ k, ∑ j, ∑ r, ∑ s,
            (stdGramMatrix⁻¹ k j * (M r k * M s j)) * H (v r) (v s) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [hb_exp k, hb_exp j]
          simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r, ∑ s, (∑ k, ∑ j, stdGramMatrix⁻¹ k j * (M r k * M s j)) * H (v r) (v s) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ r, ∑ s, (if r = s then (1 : ℝ) else 0) * H (v r) (v s) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hsum r s]
    _ = ∑ r, H (v r) (v r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Any symmetric real bilinear form on `ℂ` invariant under multiplication by `I` is a scalar
multiple of the standard Euclidean inner product `inner ℝ`. -/
private theorem inner_eq_const_mul_of_I_inv (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u)
    (hI : ∀ u v, B (I * u) (I * v) = B u v) (u v : ℂ) :
    B u v = B 1 1 * inner ℝ u v := by
  have h1I : B 1 I = 0 := by
    have h := hI 1 I
    rw [mul_one, I_mul_I, map_neg, hsym I 1] at h
    linarith
  have hI1 : B I 1 = 0 := by rw [hsym, h1I]
  have hII : B I I = B 1 1 := by
    have h := hI 1 1
    rwa [mul_one] at h
  have hu : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp
  have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, h1I, hI1, hII,
    mul_zero, add_zero, zero_add]
  rw [Complex.inner]
  simp only [mul_re, conj_re, conj_im]
  ring

/-! ### Section 2: Smooth conformal metric and 2D conformal invariance -/

/-- Existence of a smooth Riemannian metric on the underlying real manifold of a compact Hausdorff
Riemann surface `X` that is invariant under multiplication by `I` in preferred tangent coordinates
at every point. -/
theorem exists_conformal_metric
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] :
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
      IsManifold.restrictScalars_of_ne_zero ∞ (by simp) ‹IsManifold 𝓘(ℂ) ω X›
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x),
      ∀ (x : X) (u v : ℂ),
        g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * u))
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * v)) =
        g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm u)
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp) ‹IsManifold 𝓘(ℂ) ω X›
  let _ : IsManifold 𝓘(ℝ, ℂ) (((⊤ : ℕ∞) : ℕ∞ω) + 1) X := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ X)
  let _ : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero 1 (by simp) ‹IsManifold 𝓘(ℂ) ω X›
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 X :=
    IsManifold.restrictScalars_of_ne_zero 1 (by simp) ‹IsManifold 𝓘(ℂ) ω X›
  let _ : ContMDiffVectorBundle (⊤ : ℕ∞) ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) 𝓘(ℝ, ℂ) :=
    TangentBundle.contMDiffVectorBundle
  let φ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  let gLoc (x b : X) :
      TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ
      ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).continuousLinearMapAt ℝ b)).comp
      (φ.comp ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).continuousLinearMapAt ℝ b))
  have : ∀ b : X, ContinuousAdd (TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let : ∀ b : X, AddCommGroup (TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] ℝ) :=
    fun _ ↦ inferInstance
  let S (b : X) :
      Set (TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] ℝ) :=
    {q | (∀ v w, q v w = q w v) ∧ (∀ v, v ≠ 0 → 0 < q v v) ∧
      Bornology.IsVonNBounded ℝ {v | q v v < 1}} ∩
    {q | ∀ u v : ℂ,
      q ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm (I * u))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm (I * v)) =
      q ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm v)}
  have hconv (b : X) : Convex ℝ (S b) := by
    refine Convex.inter convex_setOfPred_symm_pos_isVonNBounded ?_
    intro q₁ hq₁ q₂ hq₂ a c _ _ _ u v
    simp only [add_apply, smul_apply, smul_eq_mul, hq₁ u v, hq₂ u v]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    (fun b : X ↦ TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] ℝ) S hconv fun x ↦ by
      refine ⟨(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).baseSet,
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x),
        gLoc x, Manifold.contMDiffOn_trivializationAt_pullbackForm φ x, fun b hb ↦ ?_⟩
      have hbx : b ∈ (chartAt ℂ x).source := by
        simpa only [TangentBundle.trivializationAt_baseSet] using hb
      set L := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).continuousLinearEquivAt ℝ b hb
      refine ⟨L.mem_setOfPred_symm_pos_isVonNBounded_of_inner fun v w ↦ ?_, fun u v ↦ ?_⟩
      · simp only [gLoc, φ, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
          Trivialization.coe_continuousLinearEquivAt_eq _ hb]
        rfl
      · have hclm (w : ℂ) :
            (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).continuousLinearMapAt ℝ b
              ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm w) =
            tangentCoordChange 𝓘(ℝ, ℂ) b x b w := by
          rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
          change (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x
            ⟨b, (tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm w⟩).2 = _
          rw [TangentBundle.trivializationAt_apply]
          simp
          rfl
        have heval (a c : ℂ) :
            gLoc x b ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm a)
              ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).symm c) =
            inner ℝ (tangentCoordChange 𝓘(ℝ, ℂ) b x b a)
              (tangentCoordChange 𝓘(ℝ, ℂ) b x b c) := by
          simp only [gLoc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
            φ, hclm]
          rfl
        have hsmul (w : ℂ) :
            tangentCoordChange 𝓘(ℝ, ℂ) b x b (I * w) =
              I * tangentCoordChange 𝓘(ℝ, ℂ) b x b w := by
          simpa only [smul_eq_mul] using
            TauCeti.tangentCoordChange_smul ℝ (𝕜' := ℂ) (x := b) (y := x) (z := b)
              ⟨mem_chart_source ℂ b, hbx⟩ I w
        rw [heval, heval, hsmul u, hsmul v, Complex.inner, Complex.inner]
        congr 1
        simp only [map_mul, conj_I]
        ring_nf
        simp only [I_sq]
        ring
  exact ⟨⟨s, fun b ↦ (hs b).1.1, fun b ↦ (hs b).1.2.1, fun b ↦ (hs b).1.2.2, s.contMDiff⟩,
    fun b u v ↦ (hs b).2 u v⟩

section OnWithMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- In any preferred chart of `M := WithMetric g` for an `I`-invariant metric `g`, the metric at a
point `y` in the chart source is a positive scalar multiple of the Euclidean inner product on `ℂ`.
-/
private theorem withMetric_chart_inner_conformal
    [IsManifold 𝓘(ℂ) ω X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (hI : ∀ (x : X) (u v : ℂ),
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * u))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * v)) =
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v))
    (α : WithMetric g) {y : WithMetric g} (hy : y ∈ (chartAt ℂ α).source) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ u v : ℂ,
      inner ℝ
        ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).symmL ℝ y u)
        ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).symmL ℝ y v) =
      lam * inner ℝ u v := by
  let _ : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero 1 (by simp) ‹IsManifold 𝓘(ℂ) ω X›
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hyX : y.ofWithMetric ∈ (chartAt ℂ α.ofWithMetric).source :=
    (WithMetric.mem_chartAt_source_iff α y).1 hy
  set T : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) y :=
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).symmL ℝ y
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (innerSL ℝ).bilinearComp T T
  have hB_apply (u v : ℂ) : B u v = inner ℝ (T u) (T v) := rfl
  have hB_symm (u v : ℂ) : B u v = B v u := by
    rw [hB_apply, hB_apply]
    exact real_inner_comm _ _
  have hsymm_cast (w : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) WithMetric.ofWithMetric y (T w) =
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) y.ofWithMetric).symm
          (tangentCoordChange 𝓘(ℝ, ℂ) α.ofWithMetric y.ofWithMetric y.ofWithMetric w) := by
    have hbase : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hy
    have hbase' : y.ofWithMetric ∈
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α.ofWithMetric).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hyX
    rw [WithMetric.mfderiv_ofWithMetric_apply]
    have h1 : T w =
        ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).linearEquivAt ℝ y hbase).symm w := by
      rw [Trivialization.symmL_apply _ hbase]
      rfl
    have h2 : ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α.ofWithMetric).linearEquivAt
        ℝ y.ofWithMetric hbase').symm w =
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α.ofWithMetric).symmL ℝ y.ofWithMetric w := by
      rw [Trivialization.symmL_apply _ hbase']
      rfl
    rw [h1, WithMetric.trivializationAt_linearEquivAt_symm_apply α y hbase hbase' w, h2,
      TangentBundle.symmL_trivializationAt_eq_core hyX]
    rfl
  have hB_I (u v : ℂ) : B (I * u) (I * v) = B u v := by
    rw [hB_apply, hB_apply, WithMetric.inner_def, WithMetric.inner_def, hsymm_cast, hsymm_cast,
      hsymm_cast, hsymm_cast]
    have hsmul (w : ℂ) :
        tangentCoordChange 𝓘(ℝ, ℂ) α.ofWithMetric y.ofWithMetric y.ofWithMetric (I * w) =
          I * tangentCoordChange 𝓘(ℝ, ℂ) α.ofWithMetric y.ofWithMetric y.ofWithMetric w := by
      simpa only [smul_eq_mul] using
        TauCeti.tangentCoordChange_smul ℝ (𝕜' := ℂ) (x := α.ofWithMetric)
          (y := y.ofWithMetric) (z := y.ofWithMetric) ⟨hyX, mem_chart_source ℂ y.ofWithMetric⟩ I w
    rw [hsmul u, hsmul v]
    exact hI y.ofWithMetric _ _
  have hT1_ne : T 1 ≠ 0 := by
    have hbase : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hy
    intro h0
    have h := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).continuousLinearMapAt_symmL
      (R := ℝ) hbase (1 : ℂ)
    rw [show (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).symmL ℝ y 1 = T 1 from rfl, h0,
      map_zero] at h
    exact zero_ne_one h
  have hlam : 0 < B 1 1 := by
    rw [hB_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hT1_ne)
  exact ⟨B 1 1, hlam, fun u v ↦ inner_eq_const_mul_of_I_inv B hB_symm hB_I u v⟩

/-- In a conformal metric on a Riemann surface, `chartVolumeDensity * localFrameCoeff (mgradient φ)`
is independent of the conformal factor and equals `√(det E)` times the Euclidean inverse-Gram
derivative of `φ ∘ (extChartAt α).symm`. -/
private theorem chartVolumeDensity_mul_localFrameCoeff_mgradient
    [IsManifold 𝓘(ℂ) ω X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (hI : ∀ (x : X) (u v : ℂ),
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * u))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * v)) =
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v))
    (α : WithMetric g) {y : WithMetric g} (hy : y ∈ (chartAt ℂ α).source)
    {φ : WithMetric g → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) φ y)
    (k : Fin (Module.finrank ℝ ℂ)) :
    chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α y *
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).localFrameCoeff 𝓘(ℝ, ℂ)
        (Module.finBasis ℝ ℂ) k y (mgradient 𝓘(ℝ, ℂ) φ y) =
      Real.sqrt stdGramMatrix.det *
        ∑ j, stdGramMatrix⁻¹ k j *
          fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm)
            (extChartAt 𝓘(ℝ, ℂ) α y) (Module.finBasis ℝ ℂ j) := by
  obtain ⟨lam, hlam, hinner⟩ := withMetric_chart_inner_conformal hreal g hI α hy
  have hG : chartGramMatrix (I := 𝓘(ℝ, ℂ)) α y = lam • stdGramMatrix := by
    ext i j
    simp only [chartGramMatrix_apply, chartLocalFrame_eq_symmL, Matrix.smul_apply, smul_eq_mul,
      stdGramMatrix_apply]
    exact hinner (Module.finBasis ℝ ℂ i) (Module.finBasis ℝ ℂ j)
  have hdet : (chartGramMatrix (I := 𝓘(ℝ, ℂ)) α y).det = lam ^ 2 * stdGramMatrix.det := by
    rw [hG, Matrix.det_smul, Fintype.card_fin]
    congr 1
    rw [Complex.finrank_real_complex]
  have hρ : chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α y = lam * Real.sqrt stdGramMatrix.det := by
    rw [chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hGinv : chartInvGramMatrix (I := 𝓘(ℝ, ℂ)) α y = lam⁻¹ • stdGramMatrix⁻¹ := by
    have hmul : (lam⁻¹ • stdGramMatrix⁻¹) * chartGramMatrix (I := 𝓘(ℝ, ℂ)) α y = 1 := by
      rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
        Matrix.nonsing_inv_mul _ stdGramMatrix_det_pos.ne'.isUnit]
    have hright := chartGramMatrix_mul_chartInvGramMatrix (I := 𝓘(ℝ, ℂ)) α hy
    calc
      chartInvGramMatrix (I := 𝓘(ℝ, ℂ)) α y
          = 1 * chartInvGramMatrix (I := 𝓘(ℝ, ℂ)) α y := (Matrix.one_mul _).symm
      _ = ((lam⁻¹ • stdGramMatrix⁻¹) * chartGramMatrix (I := 𝓘(ℝ, ℂ)) α y) *
            chartInvGramMatrix (I := 𝓘(ℝ, ℂ)) α y := by rw [hmul]
      _ = (lam⁻¹ • stdGramMatrix⁻¹) *
            (chartGramMatrix (I := 𝓘(ℝ, ℂ)) α y * chartInvGramMatrix (I := 𝓘(ℝ, ℂ)) α y) := by
          rw [Matrix.mul_assoc]
      _ = lam⁻¹ • stdGramMatrix⁻¹ := by rw [hright, Matrix.mul_one]
  have hcoeff :
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).localFrameCoeff 𝓘(ℝ, ℂ)
          (Module.finBasis ℝ ℂ) k y (mgradient 𝓘(ℝ, ℂ) φ y) =
        inner ℝ (chartDualFrame (I := 𝓘(ℝ, ℂ)) α k y) (mgradient 𝓘(ℝ, ℂ) φ y) := by
    have hbase : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hy
    have hexp := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).eq_sum_localFrameCoeff_smul
      (I := 𝓘(ℝ, ℂ)) (b := Module.finBasis ℝ ℂ) (s := mgradient 𝓘(ℝ, ℂ) φ) hbase
    conv_rhs => rw [hexp]
    simp only [inner_sum, real_inner_smul_right, ← chartLocalFrame_def,
      inner_chartDualFrame (I := 𝓘(ℝ, ℂ)) α hy, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hcoeff, inner_mgradient_right, chartDualFrame_apply, map_sum]
  simp only [map_smul, smul_eq_mul, hGinv, Matrix.smul_apply]
  rw [hρ]
  have hmv (j : Fin (Module.finrank ℝ ℂ)) :
      mvfderiv 𝓘(ℝ, ℂ) φ y (chartLocalFrame (I := 𝓘(ℝ, ℂ)) α j y) =
        fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm)
          (extChartAt 𝓘(ℝ, ℂ) α y) (Module.finBasis ℝ ℂ j) :=
    mvfderiv_chartLocalFrame (I := 𝓘(ℝ, ℂ)) α hy hφ j
  simp_rw [hmv]
  calc
    lam * Real.sqrt stdGramMatrix.det *
        ∑ j, (lam⁻¹ * stdGramMatrix⁻¹ k j) *
          fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm)
            (extChartAt 𝓘(ℝ, ℂ) α y) (Module.finBasis ℝ ℂ j)
        = (lam * lam⁻¹) * (Real.sqrt stdGramMatrix.det *
            ∑ j, stdGramMatrix⁻¹ k j *
              fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm)
                (extChartAt 𝓘(ℝ, ℂ) α y) (Module.finBasis ℝ ℂ j)) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = Real.sqrt stdGramMatrix.det *
          ∑ j, stdGramMatrix⁻¹ k j *
            fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm)
              (extChartAt 𝓘(ℝ, ℂ) α y) (Module.finBasis ℝ ℂ j) := by
          rw [mul_inv_cancel₀ hlam.ne', one_mul]

/-- **2D conformal invariance of the Laplace–Beltrami operator.** For any `C²` function `φ` near `y`
in a preferred chart `α` of `M := WithMetric g` (for an `I`-invariant metric `g`),
`ρ_α(y) · Δ_g φ(y) = √(det E) · Δ(φ ∘ e_α⁻¹)(e_α y)`. -/
theorem chartVolumeDensity_mul_laplaceBeltrami_eq
    [IsManifold 𝓘(ℂ) ω X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (hI : ∀ (x : X) (u v : ℂ),
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * u))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * v)) =
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v))
    (α : WithMetric g) {y : WithMetric g} (hy : y ∈ (chartAt ℂ α).source)
    {φ : WithMetric g → ℝ} (hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 φ y) :
    chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α y * laplaceBeltrami 𝓘(ℝ, ℂ) φ y =
      Real.sqrt stdGramMatrix.det *
        Δ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) (extChartAt 𝓘(ℝ, ℂ) α y) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) 2 (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, ℂ) (1 + 1) (WithMetric g) := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold 𝓘(ℝ, ℂ) 2 (WithMetric g))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
      (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hbase : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hgrad : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun x ↦ TotalSpace.mk' ℂ x (mgradient 𝓘(ℝ, ℂ) φ x)) y := by
    have h := contMDiffAt_mgradient (I := 𝓘(ℝ, ℂ)) (n := 1)
      (by simpa only [one_add_one_eq_two] using hφ)
    exact h.mdifferentiableAt one_ne_zero
  obtain ⟨U, hU_nhds, hφU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hφ
  obtain ⟨V, hVU, hVopen, hyV⟩ := mem_nhds_iff.1 hU_nhds
  have hU_open : V ∩ (chartAt ℂ α).source ∈ 𝓝 y :=
    Filter.inter_mem (hVopen.mem_nhds hyV) ((chartAt ℂ α).open_source.mem_nhds hy)
  set Φ : ℂ → ℝ := φ ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm
  set z₀ : ℂ := extChartAt 𝓘(ℝ, ℂ) α y
  have hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) α).target :=
    (extChartAt 𝓘(ℝ, ℂ) α).map_source (by rwa [extChartAt_source])
  have hΦ_c2 : ContDiffAt ℝ 2 Φ z₀ := by
    have hsymm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 (extChartAt 𝓘(ℝ, ℂ) α).symm z₀ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := 2) α).contMDiffAt
        ((isOpen_extChartAt_target α).mem_nhds hz₀)
    have hy' : (extChartAt 𝓘(ℝ, ℂ) α).symm z₀ = y :=
      (extChartAt 𝓘(ℝ, ℂ) α).left_inv (by rwa [extChartAt_source])
    exact contMDiffAt_iff_contDiffAt.1 ((hy'.symm ▸ hφ).comp z₀ hsymm)
  have hΦ_df : DifferentiableAt ℝ (fderiv ℝ Φ) z₀ :=
    (hΦ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [laplaceBeltrami_def, chartVolumeDensity_mul_divergence (I := 𝓘(ℝ, ℂ)) α hbase hgrad]
  have hterm (k : Fin (Module.finrank ℝ ℂ)) :
      mvfderiv 𝓘(ℝ, ℂ) (fun z ↦ chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α z *
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).localFrameCoeff 𝓘(ℝ, ℂ)
          (Module.finBasis ℝ ℂ) k z (mgradient 𝓘(ℝ, ℂ) φ z)) y
        (chartLocalFrame (I := 𝓘(ℝ, ℂ)) α k y) =
      Real.sqrt stdGramMatrix.det *
        ∑ j, stdGramMatrix⁻¹ k j *
          fderiv ℝ (fderiv ℝ Φ) z₀ (Module.finBasis ℝ ℂ k) (Module.finBasis ℝ ℂ j) := by
    set G_k : WithMetric g → ℝ := fun z ↦
      Real.sqrt stdGramMatrix.det *
        ∑ j, stdGramMatrix⁻¹ k j *
          fderiv ℝ Φ (extChartAt 𝓘(ℝ, ℂ) α z) (Module.finBasis ℝ ℂ j)
    have hev : (fun z ↦ chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α z *
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).localFrameCoeff 𝓘(ℝ, ℂ)
          (Module.finBasis ℝ ℂ) k z (mgradient 𝓘(ℝ, ℂ) φ z)) =ᶠ[𝓝 y] G_k := by
      filter_upwards [hU_open] with x ⟨hxV, hxsrc⟩
      have hφx : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) φ x :=
        ((hφU.mono hVU).contMDiffAt (hVopen.mem_nhds hxV)).mdifferentiableAt (by simp)
      exact chartVolumeDensity_mul_localFrameCoeff_mgradient hreal g hI α hxsrc hφx k
    have hGk_comp : G_k ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm =ᶠ[𝓝 z₀]
        fun w ↦ Real.sqrt stdGramMatrix.det *
          ∑ j, stdGramMatrix⁻¹ k j * fderiv ℝ Φ w (Module.finBasis ℝ ℂ j) := by
      filter_upwards [(isOpen_extChartAt_target α).mem_nhds hz₀] with w hw
      simp only [Function.comp_apply, G_k, (extChartAt 𝓘(ℝ, ℂ) α).right_inv hw]
    have hdiff_rhs : DifferentiableAt ℝ
        (fun w ↦ Real.sqrt stdGramMatrix.det *
          ∑ j, stdGramMatrix⁻¹ k j * fderiv ℝ Φ w (Module.finBasis ℝ ℂ j)) z₀ := by
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.const_mul ?_ _
      exact hΦ_df.clm_apply (differentiableAt_const _)
    have hGk_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) G_k y := by
      have he_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) α) y :=
        ((contMDiffOn_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := α)).contMDiffAt
          ((chartAt ℂ α).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
      exact MDifferentiableAt.comp (f := extChartAt 𝓘(ℝ, ℂ) α)
        (g := fun w ↦ Real.sqrt stdGramMatrix.det *
          ∑ j, stdGramMatrix⁻¹ k j * fderiv ℝ Φ w (Module.finBasis ℝ ℂ j))
        y hdiff_rhs.mdifferentiableAt he_diff
    rw [hev.mvfderiv_eq, mvfderiv_chartLocalFrame (I := 𝓘(ℝ, ℂ)) α hy hGk_diff k,
      hGk_comp.fderiv_eq]
    rw [fderiv_const_mul (DifferentiableAt.fun_sum fun j _ ↦
      DifferentiableAt.const_mul (hΦ_df.clm_apply (differentiableAt_const _)) _),
      smul_apply, smul_eq_mul,
      fderiv_fun_sum fun j _ ↦
        DifferentiableAt.const_mul (hΦ_df.clm_apply (differentiableAt_const _)) _,
      sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hΦ_df.clm_apply (differentiableAt_const _)),
      smul_apply, smul_eq_mul,
      fderiv_clm_apply hΦ_df (differentiableAt_const _)]
    simp
  simp_rw [hterm, ← Finset.mul_sum, sum_stdGramMatrix_inv_mul_eq_traceL, laplacian_eq_traceL]

/-! ### Section 3: Test-function pushforwards, local integrability, and overlap agreement -/

/-- Smooth pushforward of a coordinate test function `φ ∈ 𝓓(Ω, ℝ)` supported inside a preferred
chart `α` of `M := WithMetric g`. -/
def pushTestFn
    [T2Space X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (α : WithMetric g) {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target)
    (φ : 𝓓(Ω, ℝ)) : C^∞⟮𝓘(ℝ, ℂ), WithMetric g; ℝ⟯ := by
  classical
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let f : WithMetric g → ℝ := fun x ↦
    if x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source then φ (extChartAt 𝓘(ℝ, ℂ) α x) else 0
  have hK_sub : tsupport (φ : ℂ → ℝ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target :=
    φ.tsupport_subset.trans hΩ
  have hKM : IsCompact ((extChartAt 𝓘(ℝ, ℂ) α).symm '' tsupport (φ : ℂ → ℝ)) :=
    φ.hasCompactSupport.image_of_continuousOn
      ((continuousOn_extChartAt_symm α).mono hK_sub)
  have hf_zero_off : ∀ x, x ∉ (extChartAt 𝓘(ℝ, ℂ) α).symm '' tsupport (φ : ℂ → ℝ) → f x = 0 := by
    intro x hx
    by_cases hxsrc : x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source
    · simp only [f, hxsrc, ↓reduceIte]
      by_contra hne
      exact hx ⟨extChartAt 𝓘(ℝ, ℂ) α x, subset_tsupport _ hne,
        (extChartAt 𝓘(ℝ, ℂ) α).left_inv hxsrc⟩
    · simp only [f, hxsrc, ↓reduceIte]
  have hf_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hxsrc : x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source
    · have hev : f =ᶠ[𝓝 x] (φ : ℂ → ℝ) ∘ extChartAt 𝓘(ℝ, ℂ) α := by
        filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxsrc] with y hy
        simp only [f, hy, ↓reduceIte, Function.comp_apply]
      have hφ_c : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (φ : ℂ → ℝ) (extChartAt 𝓘(ℝ, ℂ) α x) :=
        contMDiffAt_iff_contDiffAt.2 φ.contDiff.contDiffAt
      have he_c : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extChartAt 𝓘(ℝ, ℂ) α) x :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := α)).contMDiffAt
          ((chartAt ℂ α).open_source.mem_nhds (by rwa [← extChartAt_source (I := 𝓘(ℝ, ℂ))]))
      exact (hφ_c.comp x he_c).congr_of_eventuallyEq hev
    · have hxK : x ∉ (extChartAt 𝓘(ℝ, ℂ) α).symm '' tsupport (φ : ℂ → ℝ) := by
        rintro ⟨z, hz, rfl⟩
        exact hxsrc ((extChartAt 𝓘(ℝ, ℂ) α).map_target (hK_sub hz))
      have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hKM.isClosed.isOpen_compl.mem_nhds hxK) hf_zero_off
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨f, hf_smooth⟩

/-- Evaluation of `pushTestFn` inside the chart source. -/
theorem pushTestFn_apply_of_mem
    [T2Space X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (α : WithMetric g) {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target)
    (φ : 𝓓(Ω, ℝ)) {x : WithMetric g} (hx : x ∈ (chartAt ℂ α).source) :
    pushTestFn hreal g α hΩ φ x = φ (extChartAt 𝓘(ℝ, ℂ) α x) := by
  classical
  have hx' : x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source := by rwa [extChartAt_source]
  change (if x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source then φ (extChartAt 𝓘(ℝ, ℂ) α x) else 0) = _
  simp only [hx', ↓reduceIte]

/-- The support of `pushTestFn` lies in the chart image of `tsupport φ`. -/
theorem pushTestFn_tsupport_subset
    [T2Space X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (α : WithMetric g) {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target)
    (φ : 𝓓(Ω, ℝ)) :
    tsupport (pushTestFn hreal g α hΩ φ : WithMetric g → ℝ) ⊆
      (extChartAt 𝓘(ℝ, ℂ) α).symm '' tsupport (φ : ℂ → ℝ) := by
  classical
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  have hK_sub : tsupport (φ : ℂ → ℝ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target :=
    φ.tsupport_subset.trans hΩ
  have hKM : IsCompact ((extChartAt 𝓘(ℝ, ℂ) α).symm '' tsupport (φ : ℂ → ℝ)) :=
    φ.hasCompactSupport.image_of_continuousOn
      ((continuousOn_extChartAt_symm α).mono hK_sub)
  refine closure_minimal ?_ hKM.isClosed
  intro x hx
  by_contra hnot
  apply hx
  by_cases hxsrc : x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source
  · rw [pushTestFn_apply_of_mem hreal g α hΩ φ (by rwa [← extChartAt_source (I := 𝓘(ℝ, ℂ))])]
    by_contra hne
    exact hnot ⟨extChartAt 𝓘(ℝ, ℂ) α x, subset_tsupport _ hne,
      (extChartAt 𝓘(ℝ, ℂ) α).left_inv hxsrc⟩
  · change (if x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source then φ (extChartAt 𝓘(ℝ, ℂ) α x) else 0) = 0
    simp only [hxsrc, ↓reduceIte]

/-- The Laplace–Beltrami operator vanishes outside `tsupport φ`. -/
theorem laplaceBeltrami_eq_zero_of_notMem_tsupport
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    {φ : WithMetric g → ℝ} {x : WithMetric g} (hx : x ∉ tsupport φ) :
    let _ : IsManifold 𝓘(ℝ, ℂ) 2 (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
        (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    laplaceBeltrami 𝓘(ℝ, ℂ) φ x = 0 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) 2 (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
      (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hnotG : x ∉ tsupport (α := ℂ) (mgradient 𝓘(ℝ, ℂ) φ) := by
    intro hmem
    have hsub : tsupport (α := ℂ) (mgradient 𝓘(ℝ, ℂ) φ) ⊆ tsupport φ := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
      by_contra hynot
      exact hy (mgradient_eq_zero_iff.2 <|
        (notMem_tsupport_iff_eventuallyEq.1 hynot).mvfderiv_eq.trans mvfderiv_zero)
    exact hx (hsub hmem)
  dsimp only
  rw [laplaceBeltrami_def, divergence_eq_zero_of_notMem_tsupport 𝓘(ℝ, ℂ) hnotG]

/-- Integration of `u * (-laplaceBeltrami (pushTestFn φ))` against `riemannianVolume` converts
directly to `-√(det E)` times the Euclidean integral of `Δφ * (u ∘ e_α⁻¹)`. -/
theorem integral_mul_neg_laplaceBeltrami_pushTestFn
    [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (hI : ∀ (x : X) (u v : ℂ),
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * u))
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (I * v)) =
      g.inner x ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v))
    (α : WithMetric g) {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target)
    (φ : 𝓓(Ω, ℝ)) (u : WithMetric g → ℝ) :
    let _ : IsManifold 𝓘(ℝ, ℂ) 2 (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
        (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∫ x, u x * -laplaceBeltrami 𝓘(ℝ, ℂ) (pushTestFn hreal g α hΩ φ) x
        ∂riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g) =
      -(Real.sqrt stdGramMatrix.det *
        ∫ z, Δ (φ : ℂ → ℝ) z * u ((extChartAt 𝓘(ℝ, ℂ) α).symm z)
          ∂(Module.finBasis ℝ ℂ).addHaar) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) 2 (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
      (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  dsimp only
  set Φ := pushTestFn hreal g α hΩ φ
  have htsup : tsupport (Φ : WithMetric g → ℝ) ⊆ (chartAt ℂ α).source := by
    refine (pushTestFn_tsupport_subset hreal g α hΩ φ).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
    exact (extChartAt 𝓘(ℝ, ℂ) α).map_target (hΩ (φ.tsupport_subset hz))
  have hzero_compl (x : WithMetric g) (hx : x ∉ (chartAt ℂ α).source) :
      u x * -laplaceBeltrami 𝓘(ℝ, ℂ) Φ x = 0 := by
    rw [laplaceBeltrami_eq_zero_of_notMem_tsupport hreal g (fun h ↦ hx (htsup h)), neg_zero,
      mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl,
    setIntegral_riemannianVolume_of_subset subset_rfl (chartAt ℂ α).open_source.measurableSet,
    ← extChartAt_source (I := 𝓘(ℝ, ℂ)), (extChartAt 𝓘(ℝ, ℂ) α).image_source_eq_target]
  have hcongr : ∀ z ∈ (extChartAt 𝓘(ℝ, ℂ) α).target,
      chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α ((extChartAt 𝓘(ℝ, ℂ) α).symm z) •
        (u ((extChartAt 𝓘(ℝ, ℂ) α).symm z) *
          -laplaceBeltrami 𝓘(ℝ, ℂ) Φ ((extChartAt 𝓘(ℝ, ℂ) α).symm z)) =
      -(Real.sqrt stdGramMatrix.det *
        (Δ (φ : ℂ → ℝ) z * u ((extChartAt 𝓘(ℝ, ℂ) α).symm z))) := by
    intro z hz
    have hy : (extChartAt 𝓘(ℝ, ℂ) α).symm z ∈ (chartAt ℂ α).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
      exact (extChartAt 𝓘(ℝ, ℂ) α).map_target hz
    have hΦ2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 (Φ : WithMetric g → ℝ)
        ((extChartAt 𝓘(ℝ, ℂ) α).symm z) :=
      (Φ.contMDiff.of_le (by simp)).contMDiffAt
    have hconf := chartVolumeDensity_mul_laplaceBeltrami_eq hreal g hI α hy hΦ2
    rw [(extChartAt 𝓘(ℝ, ℂ) α).right_inv hz] at hconf
    have hcomp_ev : ((Φ : WithMetric g → ℝ) ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) =ᶠ[𝓝 z]
        (φ : ℂ → ℝ) := by
      filter_upwards [(isOpen_extChartAt_target α).mem_nhds hz] with w hw
      have hw' : (extChartAt 𝓘(ℝ, ℂ) α).symm w ∈ (chartAt ℂ α).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
        exact (extChartAt 𝓘(ℝ, ℂ) α).map_target hw
      simp only [Function.comp_apply, Φ, pushTestFn_apply_of_mem hreal g α hΩ φ hw',
        (extChartAt 𝓘(ℝ, ℂ) α).right_inv hw]
    have hΔeq : Δ ((Φ : WithMetric g → ℝ) ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) z =
        Δ (φ : ℂ → ℝ) z := by
      rw [laplacian_eq_traceL, laplacian_eq_traceL, hcomp_ev.fderiv.fderiv_eq]
    rw [hΔeq] at hconf
    rw [smul_eq_mul]
    calc
      chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α ((extChartAt 𝓘(ℝ, ℂ) α).symm z) *
          (u ((extChartAt 𝓘(ℝ, ℂ) α).symm z) *
            -laplaceBeltrami 𝓘(ℝ, ℂ) Φ ((extChartAt 𝓘(ℝ, ℂ) α).symm z))
          = -(u ((extChartAt 𝓘(ℝ, ℂ) α).symm z) *
              (chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α ((extChartAt 𝓘(ℝ, ℂ) α).symm z) *
                laplaceBeltrami 𝓘(ℝ, ℂ) Φ ((extChartAt 𝓘(ℝ, ℂ) α).symm z))) := by ring
      _ = -(u ((extChartAt 𝓘(ℝ, ℂ) α).symm z) *
            (Real.sqrt stdGramMatrix.det * Δ (φ : ℂ → ℝ) z)) := by rw [hconf]
      _ = -(Real.sqrt stdGramMatrix.det *
            (Δ (φ : ℂ → ℝ) z * u ((extChartAt 𝓘(ℝ, ℂ) α).symm z))) := by ring
  rw [setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet hcongr,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hnot : z ∉ tsupport (Δ (φ : ℂ → ℝ)) := fun h ↦
        hz (hΩ (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset (φ : ℂ → ℝ) h)))
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, mul_zero, neg_zero],
    integral_neg, integral_const_mul]

/-- Any Borel-measurable function integrable for `riemannianVolume` pulls back in any chart to a
locally integrable function for `(Module.finBasis ℝ ℂ).addHaar`. -/
theorem locallyIntegrableOn_comp_extChartAt_symm
    [CompactSpace X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (α : WithMetric g) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩt : Ω ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target)
    {u : WithMetric g → ℝ} (hu_meas : Measurable u)
    (hu_int : Integrable u (riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g))) :
    LocallyIntegrableOn (u ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm) Ω (Module.finBasis ℝ ℂ).addHaar := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  obtain ⟨r', hr', hcb⟩ : ∃ r' > 0, closedBall z r' ⊆ Ω :=
    ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  have hcb_t : closedBall z r' ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target := hcb.trans hΩt
  have hρ_cont : ContinuousOn
      (fun w ↦ chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α ((extChartAt 𝓘(ℝ, ℂ) α).symm w))
      (closedBall z r') := by
    have : IsManifold 𝓘(ℝ, ℂ) (0 + 1) (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 ℂ
        (fun x : WithMetric g ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    refine ((contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, ℂ)) (n := 0) α).continuousOn.comp
      ((continuousOn_extChartAt_symm α).mono hcb_t)) fun w hw ↦ ?_
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt 𝓘(ℝ, ℂ) α).map_target (hcb_t hw)
  obtain ⟨zmin, hzmin, hmin⟩ :=
    (isCompact_closedBall z r').exists_isMinOn ⟨z, mem_closedBall_self hr'.le⟩ hρ_cont
  set m := chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α ((extChartAt 𝓘(ℝ, ℂ) α).symm zmin)
  have hm_pos : 0 < m :=
    chartVolumeDensity_pos (I := 𝓘(ℝ, ℂ)) α (by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt 𝓘(ℝ, ℂ) α).map_target (hcb_t hzmin))
  refine ⟨ball z r', nhdsWithin_le_nhds (ball_mem_nhds z hr'), ?_, ?_⟩
  · have hcont : ContinuousOn (extChartAt 𝓘(ℝ, ℂ) α).symm (ball z r') :=
      (continuousOn_extChartAt_symm α).mono (ball_subset_closedBall.trans hcb_t)
    exact (hu_meas.comp_aemeasurable
      (hcont.aemeasurable measurableSet_ball)).aestronglyMeasurable
  · have hle := setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := 𝓘(ℝ, ℂ)) α
      isOpen_ball (ball_subset_closedBall.trans hcb_t) hm_pos
      (fun w hw ↦ hmin (ball_subset_closedBall hw)) (fun x ↦ ‖u x‖ₑ)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_int.2)

/-- If two continuous functions on open subsets of two chart targets agree a.e. with the same
Borel-measurable function `u` in their respective charts, then they agree pointwise on the overlap.
-/
theorem eq_on_chart_overlap_of_ae_eq
    [CompactSpace X]
    (hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (α β : WithMetric g) {Ωα Ωβ : Set ℂ} (hΩα : IsOpen Ωα) (hΩβ : IsOpen Ωβ)
    (hΩαt : Ωα ⊆ (extChartAt 𝓘(ℝ, ℂ) α).target)
    (hΩβt : Ωβ ⊆ (extChartAt 𝓘(ℝ, ℂ) β).target)
    {u : WithMetric g → ℝ} (hu_meas : Measurable u) {vα vβ : ℂ → ℝ}
    (hvα_cont : ContinuousOn vα Ωα) (hvβ_cont : ContinuousOn vβ Ωβ)
    (hα : u ∘ (extChartAt 𝓘(ℝ, ℂ) α).symm =ᵐ[(Module.finBasis ℝ ℂ).addHaar.restrict Ωα] vα)
    (hβ : u ∘ (extChartAt 𝓘(ℝ, ℂ) β).symm =ᵐ[(Module.finBasis ℝ ℂ).addHaar.restrict Ωβ] vβ)
    {x : WithMetric g}
    (hxα : x ∈ (extChartAt 𝓘(ℝ, ℂ) α).source ∧ extChartAt 𝓘(ℝ, ℂ) α x ∈ Ωα)
    (hxβ : x ∈ (extChartAt 𝓘(ℝ, ℂ) β).source ∧ extChartAt 𝓘(ℝ, ℂ) β x ∈ Ωβ) :
    vα (extChartAt 𝓘(ℝ, ℂ) α x) = vβ (extChartAt 𝓘(ℝ, ℂ) β x) := by
  let Uα := (extChartAt 𝓘(ℝ, ℂ) α).source ∩ extChartAt 𝓘(ℝ, ℂ) α ⁻¹' Ωα
  let Uβ := (extChartAt 𝓘(ℝ, ℂ) β).source ∩ extChartAt 𝓘(ℝ, ℂ) β ⁻¹' Ωβ
  let S := Uα ∩ Uβ
  have hS_open : IsOpen S :=
    (isOpen_extChartAt_preimage' α hΩα).inter (isOpen_extChartAt_preimage' β hΩβ)
  have htransfer : ∀ (γ : WithMetric g) {Ωγ : Set ℂ} (hΩγ : IsOpen Ωγ)
      (hΩγt : Ωγ ⊆ (extChartAt 𝓘(ℝ, ℂ) γ).target) {vγ : ℂ → ℝ},
      ContinuousOn vγ Ωγ →
      u ∘ (extChartAt 𝓘(ℝ, ℂ) γ).symm =ᵐ[(Module.finBasis ℝ ℂ).addHaar.restrict Ωγ] vγ →
      u =ᵐ[(riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g)).restrict
        ((extChartAt 𝓘(ℝ, ℂ) γ).source ∩ extChartAt 𝓘(ℝ, ℂ) γ ⁻¹' Ωγ)]
        fun y ↦ vγ (extChartAt 𝓘(ℝ, ℂ) γ y) := by
    intro γ Ωγ hΩγ hΩγt vγ hvγ_cont hγ
    set Uγ := (extChartAt 𝓘(ℝ, ℂ) γ).source ∩ extChartAt 𝓘(ℝ, ℂ) γ ⁻¹' Ωγ
    have hUγ_open : IsOpen Uγ := isOpen_extChartAt_preimage' γ hΩγ
    set N : Set (WithMetric g) := Uγ ∩ {y | u y ≠ vγ (extChartAt 𝓘(ℝ, ℂ) γ y)}
    have hcont_Uγ : ContinuousOn (fun y ↦ vγ (extChartAt 𝓘(ℝ, ℂ) γ y)) Uγ :=
      hvγ_cont.comp ((continuousOn_extChartAt γ).mono inter_subset_left) inter_subset_right
    have hN_meas : MeasurableSet N := by
      have hsub_meas : Measurable (fun y : Uγ ↦ u y.1 - vγ (extChartAt 𝓘(ℝ, ℂ) γ y.1)) :=
        (hu_meas.comp measurable_subtype_coe).sub
          (continuousOn_iff_continuous_domRestrict.1 hcont_Uγ).measurable
      have hpre :
          MeasurableSet (Subtype.val ⁻¹' {y | u y ≠ vγ (extChartAt 𝓘(ℝ, ℂ) γ y)} : Set Uγ) := by
        have heq : (Subtype.val ⁻¹' {y | u y ≠ vγ (extChartAt 𝓘(ℝ, ℂ) γ y)} : Set Uγ) =
            (fun y : Uγ ↦ u y.1 - vγ (extChartAt 𝓘(ℝ, ℂ) γ y.1)) ⁻¹' {(0 : ℝ)}ᶜ := by
          ext ⟨y, hy⟩
          simp [sub_eq_zero]
        rw [heq]
        exact hsub_meas (measurableSet_singleton 0).compl
      have hN_eq : N = Subtype.val '' (Subtype.val ⁻¹'
          {y | u y ≠ vγ (extChartAt 𝓘(ℝ, ℂ) γ y)} : Set Uγ) := by
        ext y
        simp [N, and_comm]
      rw [hN_eq]
      exact (MeasurableEmbedding.subtype_coe hUγ_open.measurableSet).measurableSet_image.2 hpre
    have hμN : riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g) N = 0 := by
      have h1 : riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g) N =
          ∫⁻ y in Uγ, N.indicator 1 y ∂riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g) := by
        rw [lintegral_indicator_one hN_meas, Measure.restrict_apply hN_meas,
          inter_eq_left.2 inter_subset_left]
      rw [h1, setLIntegral_riemannianVolume_inter_preimage (I := 𝓘(ℝ, ℂ)) γ hΩγ hΩγt]
      have hae0 : (fun z ↦ ENNReal.ofReal
          (chartVolumeDensity (I := 𝓘(ℝ, ℂ)) γ ((extChartAt 𝓘(ℝ, ℂ) γ).symm z)) *
          N.indicator 1 ((extChartAt 𝓘(ℝ, ℂ) γ).symm z))
          =ᵐ[(Module.finBasis ℝ ℂ).addHaar.restrict Ωγ] (fun _ ↦ 0) := by
        filter_upwards [ae_restrict_mem hΩγ.measurableSet, hγ] with z hzΩ hz_eq
        have hnotN : (extChartAt 𝓘(ℝ, ℂ) γ).symm z ∉ N := by
          rintro ⟨-, hne⟩
          apply hne
          simpa only [Function.comp_apply, (extChartAt 𝓘(ℝ, ℂ) γ).right_inv (hΩγt hzΩ)] using hz_eq
        rw [Set.indicator_of_notMem hnotN, mul_zero]
      rw [lintegral_congr_ae hae0, lintegral_zero]
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hUγ_open.measurableSet]
    simpa only [N, Set.inter_comm] using hμN
  have hS_ae : (fun y ↦ vα (extChartAt 𝓘(ℝ, ℂ) α y))
      =ᵐ[(riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g)).restrict S]
      (fun y ↦ vβ (extChartAt 𝓘(ℝ, ℂ) β y)) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (s := S) inter_subset_left
      (htransfer α hΩα hΩαt hvα_cont hα)
    have h2 := ae_restrict_of_ae_restrict_of_subset (s := S) inter_subset_right
      (htransfer β hΩβ hΩβt hvβ_cont hβ)
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm h1) h2
  by_contra hne
  set V : Set (WithMetric g) :=
    S ∩ {y | vα (extChartAt 𝓘(ℝ, ℂ) α y) ≠ vβ (extChartAt 𝓘(ℝ, ℂ) β y)}
  have hvα_S : ContinuousOn (fun y ↦ vα (extChartAt 𝓘(ℝ, ℂ) α y)) S :=
    hvα_cont.comp ((continuousOn_extChartAt α).mono (inter_subset_left.trans inter_subset_left))
      (inter_subset_left.trans inter_subset_right)
  have hvβ_S : ContinuousOn (fun y ↦ vβ (extChartAt 𝓘(ℝ, ℂ) β y)) S :=
    hvβ_cont.comp ((continuousOn_extChartAt β).mono (inter_subset_right.trans inter_subset_left))
      (inter_subset_right.trans inter_subset_right)
  have hV_open : IsOpen V := by
    have hopen_sub :
        IsOpen {y : S | vα (extChartAt 𝓘(ℝ, ℂ) α y.1) ≠ vβ (extChartAt 𝓘(ℝ, ℂ) β y.1)} :=
      isOpen_ne_fun (continuousOn_iff_continuous_domRestrict.1 hvα_S)
        (continuousOn_iff_continuous_domRestrict.1 hvβ_S)
    have hV_eq : V = Subtype.val ''
        {y : S | vα (extChartAt 𝓘(ℝ, ℂ) α y.1) ≠ vβ (extChartAt 𝓘(ℝ, ℂ) β y.1)} := by
      ext y
      simp [V, and_comm]
    rw [hV_eq]
    exact hS_open.isOpenMap_subtype_val _ hopen_sub
  have hV_sub : V ⊆ (chartAt ℂ α).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, ℂ))]
    exact inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  have hV_pos : 0 < riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g) V := by
    rw [riemannianVolume_apply_of_subset hV_sub]
    exact chartRiemannianVolume_pos_of_isOpen_subset_source (I := 𝓘(ℝ, ℂ)) α hV_open hV_sub
      ⟨x, ⟨hxα, hxβ⟩, hne⟩
  have hV_zero : riemannianVolume 𝓘(ℝ, ℂ) (WithMetric g) V = 0 := by
    have h0 := ae_iff.1 hS_ae
    rw [Measure.restrict_apply' hS_open.measurableSet] at h0
    simpa only [V, Set.inter_comm] using h0
  exact hV_pos.ne' hV_zero

end OnWithMetric

end TauCeti.RiemannSurface
