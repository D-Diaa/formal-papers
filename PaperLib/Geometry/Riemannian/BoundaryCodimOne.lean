/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryDivergence
public import PaperLib.Geometry.Riemannian.CodimOneGauss

import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Boundary Mean Curvature, Tangential–Normal Splittings, and Flat Closed-Ball Witnesses

Under standard Lean axioms, codimension-one boundary calculus on smooth Riemannian `(n +
1)`-manifolds with boundary
modeled on `𝓡∂ (n + 1)`: boundary mean curvature, orthonormal-basis trace formulas and curvature
bounds, tangential–normal splittings for the Riemannian gradient, Hessian, and Laplace–Beltrami
operator along `∂M`, and concrete `[Nontrivial]` witnesses on `FlatClosedBall n`.

## Main declarations (in `TauCeti.Manifold`)

* `boundaryMeanCurvature`, `finrank_orthogonal_unitOutwardNormal`,
  `boundaryMeanCurvature_eq_sum_of_orthonormalBasis`,
  `boundaryMeanCurvature_eq_sum_ambient_orthonormalBasis`,
  `boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis`:
  unnormalized boundary mean curvature `H` on `(ℝ ∙ unitOutwardNormal hx)ᗮ` and trace formulas over
  tangent, ambient, and intrinsic boundary orthonormal bases.
* `boundaryMeanCurvature_ge_of_boundarySecondFundamentalForm_ge`,
  `boundaryMeanCurvature_nonneg_of_isConvexBoundary`,
  `boundaryMeanCurvature_eq_mul_of_eq_inner`:
  lower bounds (`II ≥ c g_{∂M} ⇒ H ≥ n c`, `IsConvexBoundary ⇒ H ≥ 0`) and umbilic trace identity
  (`II = c g_{∂M} ⇒ H = n c`).
* `scalarSecondFundamentalForm_boundaryInclusion`, `scalarMeanCurvature_boundaryInclusion`,
  `mgradient_boundary_eq`, `norm_sq_mgradient_boundary_eq`,
  `boundarySecondFundamentalForm_mgradient_eq`,
  `hessian_boundaryInclusion_unitOutwardNormal_eq`, `hessian_mgradient_unitOutwardNormal_eq`,
  `laplaceBeltrami_boundary_eq`:
  coincidence of boundary and codimension-one second fundamental forms and mean curvatures, plus
  tangential–normal gradient, Hessian–normal, and Laplace–Beltrami decompositions along `∂M`.
* `flatClosedBallHalfNormSq`, `mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal`,
  `fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal`,
  `boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion`,
  `boundaryMeanCurvature_flatClosedBall`, `laplaceBeltrami_flatClosedBallHalfNormSq`,
  `inner_mgradient_flatClosedBallHalfNormSq_unitOutwardNormal`,
  `integral_laplaceBeltrami_flatClosedBallHalfNormSq_eq_boundary`:
  concrete witnesses on `FlatClosedBall n` (`II = g_{∂M}`, `H = n`, and divergence-theorem identity
  `(n + 1) vol(B) = vol(∂B)` for `u(x) = ‖x‖² / 2`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module
  Riemannian.Tensor Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

/-! ### 1. Boundary Mean Curvature and Orthonormal Trace Bounds -/

section BoundaryMeanCurvature

private lemma sum_diag_bilinForm_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι₁ ℝ W) (c : OrthonormalBasis ι₂ ℝ W) (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    ∑ i, B (b i) (b i) = ∑ l, B (c l) (c l) := by
  have hrep (i : ι₁) : b i = ∑ k, inner ℝ (c k) (b i) • c k := (c.sum_repr' (b i)).symm
  calc ∑ i, B (b i) (b i)
      = ∑ i, ∑ l, ∑ k, (inner ℝ (b i) (c l) * inner ℝ (c k) (b i)) * B (c k) (c l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hrep i]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [real_inner_comm (c l) (b i)]; ring
    _ = ∑ l, ∑ k, (∑ i, inner ℝ (b i) (c l) * inner ℝ (c k) (b i)) * B (c k) (c l) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
    _ = ∑ l, ∑ k, inner ℝ (c k) (c l) * B (c k) (c l) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            congr 1; simpa only [mul_comm (inner ℝ (c k) (b _))] using
              b.sum_inner_mul_inner (c k) (c l)
    _ = ∑ l, B (c l) (c l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_eq_single l]
          · rw [real_inner_self_eq_norm_sq, c.orthonormal.1 l, one_pow, one_mul]
          · intro k _ hkl; rw [c.orthonormal.2 hkl, zero_mul]
          · intro hl; exact (hl (Finset.mem_univ l)).elim

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The **boundary mean curvature** `H(x)` at `x ∈ ∂M`: the trace of `boundarySecondFundamentalForm`
on `(ℝ ∙ unitOutwardNormal hx)ᗮ` (unnormalized convention `H = n` on the unit sphere). -/
def boundaryMeanCurvature {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) : ℝ :=
  let b := stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {unitOutwardNormal hx})ᗮ
  ∑ i, boundarySecondFundamentalForm hx (b i : TangentSpace (𝓡∂ (n + 1)) x)
    (b i : TangentSpace (𝓡∂ (n + 1)) x)

theorem boundaryMeanCurvature_def {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    boundaryMeanCurvature hx =
      let b := stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {unitOutwardNormal hx})ᗮ
      ∑ i, boundarySecondFundamentalForm hx (b i : TangentSpace (𝓡∂ (n + 1)) x)
        (b i : TangentSpace (𝓡∂ (n + 1)) x) := by rfl

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
  (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The orthogonal complement `(ℝ ∙ unitOutwardNormal hx)ᗮ` inside `T_x M` has dimension `n`. -/
theorem finrank_orthogonal_unitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    Module.finrank ℝ ↥(Submodule.span ℝ {unitOutwardNormal hx})ᗮ = n := by
  have hν : unitOutwardNormal hx ≠ 0 := fun h ↦ by
    have hn := norm_unitOutwardNormal hx; simp [h] at hn
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {unitOutwardNormal hx})
  rw [finrank_span_singleton hν, _root_.TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin] at hsum
  omega

private def boundarySecondFundamentalFormBilin {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    TangentSpace (𝓡∂ (n + 1)) x →ₗ[ℝ] TangentSpace (𝓡∂ (n + 1)) x →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ boundarySecondFundamentalForm hx v w
      map_add' := fun w₁ w₂ ↦ boundarySecondFundamentalForm_add_right hx v w₁ w₂
      map_smul' := fun c w ↦ boundarySecondFundamentalForm_smul_right hx c v w }
  map_add' v₁ v₂ := by ext w; exact boundarySecondFundamentalForm_add_left hx v₁ v₂ w
  map_smul' c v := by ext w; exact boundarySecondFundamentalForm_smul_left hx c v w

/-- Orthonormal-basis trace formula for `boundaryMeanCurvature` on `(ℝ ∙ unitOutwardNormal hx)ᗮ`. -/
theorem boundaryMeanCurvature_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι] {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (b : OrthonormalBasis ι ℝ ↥(Submodule.span ℝ {unitOutwardNormal hx})ᗮ) :
    boundaryMeanCurvature hx =
      ∑ i, boundarySecondFundamentalForm hx (b i : TangentSpace (𝓡∂ (n + 1)) x)
        (b i : TangentSpace (𝓡∂ (n + 1)) x) := by
  let K := (Submodule.span ℝ {unitOutwardNormal hx})ᗮ
  exact sum_diag_bilinForm_eq (stdOrthonormalBasis ℝ ↥K) b
    ((boundarySecondFundamentalFormBilin hx).compl₁₂ K.subtype K.subtype)

/-- Ambient orthonormal-basis trace formula: `boundaryMeanCurvature hx = ∑ i, II(B i, B i)`. -/
theorem boundaryMeanCurvature_eq_sum_ambient_orthonormalBasis {ι : Type*} [Fintype ι] {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (B : OrthonormalBasis ι ℝ (TangentSpace (𝓡∂ (n + 1)) x)) :
    boundaryMeanCurvature hx = ∑ i, boundarySecondFundamentalForm hx (B i) (B i) := by
  let K := (Submodule.span ℝ {unitOutwardNormal hx})ᗮ
  let b₀ := stdOrthonormalBasis ℝ ↥K
  let f : Option (Fin (Module.finrank ℝ ↥K)) → TangentSpace (𝓡∂ (n + 1)) x := fun o ↦
    match o with | some i => (b₀ i : TangentSpace (𝓡∂ (n + 1)) x) | none => unitOutwardNormal hx
  have hon : Orthonormal ℝ f := by
    refine ⟨fun o ↦ ?_, fun o₁ o₂ hne ↦ ?_⟩
    · cases o with
      | none => exact norm_unitOutwardNormal hx
      | some i => simpa only [f, Submodule.norm_coe] using b₀.orthonormal.1 i
    · cases o₁ <;> cases o₂
      · exact (hne rfl).elim
      · exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton _)) (b₀ _).2
      · exact Submodule.inner_left_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton _)) (b₀ _).2
      · exact b₀.orthonormal.2 fun h ↦ hne (congrArg some h)
  have hcard : Fintype.card (Option (Fin (Module.finrank ℝ ↥K))) =
      Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x) := by
    rw [Fintype.card_option, Fintype.card_fin, finrank_orthogonal_unitOutwardNormal hx,
      _root_.TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let B₀ := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hB₀ (o) : B₀ o = f o := by
    simp only [B₀, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have htrace := sum_diag_bilinForm_eq B₀ B (boundarySecondFundamentalFormBilin hx)
  rw [boundaryMeanCurvature_def]; dsimp only
  simpa only [boundarySecondFundamentalFormBilin, LinearMap.coe_mk, AddHom.coe_mk, hB₀,
    Fintype.sum_option, f, boundarySecondFundamentalForm_unitOutwardNormal_left, zero_add]
    using htrace

/-- Pointwise lower bound: if `II(v, v) ≥ c ‖v‖²` on tangential vectors, then `H(x) ≥ n * c`. -/
theorem boundaryMeanCurvature_ge_of_boundarySecondFundamentalForm_ge {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) {c : ℝ}
    (hge : ∀ v : TangentSpace (𝓡∂ (n + 1)) x,
      inner ℝ v (unitOutwardNormal hx) = 0 → c * ‖v‖ ^ 2 ≤ boundarySecondFundamentalForm hx v v) :
    (n : ℝ) * c ≤ boundaryMeanCurvature hx := by
  let K := (Submodule.span ℝ {unitOutwardNormal hx})ᗮ
  let b := stdOrthonormalBasis ℝ ↥K
  rw [boundaryMeanCurvature_def]
  calc (n : ℝ) * c = ∑ _i : Fin (Module.finrank ℝ ↥K), c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          finrank_orthogonal_unitOutwardNormal hx, nsmul_eq_mul]
    _ ≤ ∑ i : Fin (Module.finrank ℝ ↥K), boundarySecondFundamentalForm hx
          (b i : TangentSpace (𝓡∂ (n + 1)) x) (b i : TangentSpace (𝓡∂ (n + 1)) x) :=
        Finset.sum_le_sum fun i _ ↦ by
          have horth : inner ℝ (b i : TangentSpace (𝓡∂ (n + 1)) x) (unitOutwardNormal hx) = 0 :=
            Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton _))
              (b i).2
          have hnorm : ‖(b i : TangentSpace (𝓡∂ (n + 1)) x)‖ = 1 := b.orthonormal.1 i
          simpa only [hnorm, one_pow, mul_one] using hge (b i) horth

/-- On any manifold with convex boundary (`IsConvexBoundary n M`), `boundaryMeanCurvature ≥ 0`. -/
theorem boundaryMeanCurvature_nonneg_of_isConvexBoundary (hconv : IsConvexBoundary n M) {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) : 0 ≤ boundaryMeanCurvature hx := by
  have hc := isConvexBoundary_iff.mp hconv
  simpa using boundaryMeanCurvature_ge_of_boundarySecondFundamentalForm_ge hx (c := 0)
    fun v _ ↦ by simpa using hc x hx v

/-- Umbilic boundary trace identity: if `II(v, w) = c ⟪v, w⟫` on tangential vectors, `H = n * c`. -/
theorem boundaryMeanCurvature_eq_mul_of_eq_inner {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) {c : ℝ}
    (heq : ∀ v w : TangentSpace (𝓡∂ (n + 1)) x,
      inner ℝ v (unitOutwardNormal hx) = 0 → inner ℝ w (unitOutwardNormal hx) = 0 →
        boundarySecondFundamentalForm hx v w = c * inner ℝ v w) :
    boundaryMeanCurvature hx = (n : ℝ) * c := by
  let K := (Submodule.span ℝ {unitOutwardNormal hx})ᗮ
  let b := stdOrthonormalBasis ℝ ↥K
  rw [boundaryMeanCurvature_def]; dsimp only
  have hterm (i : Fin (Module.finrank ℝ ↥K)) : boundarySecondFundamentalForm hx
      ((stdOrthonormalBasis ℝ ↥K) i : TangentSpace (𝓡∂ (n + 1)) x)
      ((stdOrthonormalBasis ℝ ↥K) i : TangentSpace (𝓡∂ (n + 1)) x) = c := by
    have horth : inner ℝ (b i : TangentSpace (𝓡∂ (n + 1)) x) (unitOutwardNormal hx) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton _)) (b i).2
    change boundarySecondFundamentalForm hx (b i : TangentSpace (𝓡∂ (n + 1)) x)
      (b i : TangentSpace (𝓡∂ (n + 1)) x) = c
    rw [heq (b i) (b i) horth horth, real_inner_self_eq_norm_sq,
      (show ‖(b i : TangentSpace (𝓡∂ (n + 1)) x)‖ = 1 from b.orthonormal.1 i), one_pow, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_orthogonal_unitOutwardNormal hx, nsmul_eq_mul]

end BoundaryMeanCurvature

/-! ### 2. Tangential–Normal Gradient, Hessian, and Laplace–Beltrami Splittings -/

section TangentialNormalSplittings

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
  (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- `unitOutwardNormal y.2` belongs to `(range (mfderiv boundaryInclusion y))ᗮ`. -/
theorem unitOutwardNormal_mem_orthogonal_range_mfderiv (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    unitOutwardNormal y.2 ∈
      (LinearMap.range (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y).toLinearMap)ᗮ :=
  (Submodule.mem_orthogonal' _ _).mpr fun _ ⟨u, hu⟩ ↦
    hu ▸ inner_unitOutwardNormal_boundaryTangent y.2 u

/-- Trace formula for `boundaryMeanCurvature` along any orthonormal basis of `T_y(∂M)`. -/
theorem boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis {ι : Type*} [Fintype ι]
    (y : ↥((𝓡∂ (n + 1)).boundary M)) (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) y)) :
    boundaryMeanCurvature y.2 =
      ∑ i, boundarySecondFundamentalForm y.2
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i))
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hcodim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by simp
  let B := codimOneAmbientOrthonormalBasis
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 1) one_ne_zero (by simp))
    y hcodim b (unitOutwardNormal_mem_orthogonal_range_mfderiv y) (norm_unitOutwardNormal y.2)
  rw [boundaryMeanCurvature_eq_sum_ambient_orthonormalBasis y.2 B, Fintype.sum_option]
  simp only [B, codimOneAmbientOrthonormalBasis_none, codimOneAmbientOrthonormalBasis_some,
    boundarySecondFundamentalForm_unitOutwardNormal_left, zero_add]

/-- Coincidence of `scalarSecondFundamentalForm` of `boundaryInclusion` and
`boundarySecondFundamentalForm`. -/
theorem scalarSecondFundamentalForm_boundaryInclusion [T2Space M]
    (y : ↥((𝓡∂ (n + 1)).boundary M)) (u w : TangentSpace (𝓡 n) y) :
    scalarSecondFundamentalForm (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (unitOutwardNormal y.2) u w =
      boundarySecondFundamentalForm y.2
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y w) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  let φ := boundaryInclusion (n := n) (M := M)
  have hφ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) 2 φ := contMDiff_boundaryInclusion (by simp)
  obtain ⟨N, hN_cmd, _, hN_bd⟩ := exists_local_contMDiffOn_unitOutwardNormal y.2
  have hU : (chartAt (EuclideanHalfSpace (n + 1)) y.1).source ∈ 𝓝 y.1 :=
    (chartAt _ y.1).open_source.mem_nhds (mem_chart_source _ y.1)
  have hN_md : MDiffAt (T% N) y.1 := (hN_cmd.contMDiffAt hU).mdifferentiableAt (by simp)
  let W : (z : ↥((𝓡∂ (n + 1)).boundary M)) → TangentSpace (𝓡 n) z :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w
  have hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (T% W) y :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) w
  set γ := maximalGeodesic (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) y u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic y u
  have hs_nhds : geodesicInterval (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) y u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = y := maximalGeodesic_zero y u
  have hφγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (φ ∘ γ) 0 :=
    ((hφ (γ 0)).mdifferentiableAt (by norm_num)).comp 0 hγ_md
  have hN_at : MDiffAt (T% N) ((φ ∘ γ) 0) := by
    simpa only [Function.comp_apply, hγ0, φ, boundaryInclusion_apply] using hN_md
  have hN_coord := differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ N ((φ ∘ γ) r))
    (hN_at.comp 0 hφγ_md) (FiberBundle.mem_baseSet_trivializationAt
      (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) _)
  have hW_γ0 : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (T% W) (γ 0) := by rwa [hγ0]
  have hW_M_coord := (hφ (γ 0)).differentiableAt_sectionCoord_mfderiv le_rfl hγ_md
    (differentiableAt_sectionCoord γ (fun r ↦ W (γ r)) (hW_γ0.comp 0 hγ_md)
      (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) _))
  have hU_φγ0 : (chartAt (EuclideanHalfSpace (n + 1)) y.1).source ∈ 𝓝 ((φ ∘ γ) 0) := by
    simpa only [Function.comp_apply, hγ0, φ, boundaryInclusion_apply] using hU
  have hzero_ev : (fun r ↦ inner ℝ (N ((φ ∘ γ) r)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) φ (γ r)
      (W (γ r)))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hφγ_md.continuousAt.preimage_mem_nhds hU_φγ0] with r hr
    rw [Function.comp_apply, show φ (γ r) = (γ r).1 from rfl, hN_bd (γ r).1 hr (γ r).2]
    exact inner_unitOutwardNormal_boundaryTangent (γ r).2 (W (γ r))
  have huniq := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique
    (((isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))).hasDerivAt_inner_alongCurve
      hφγ_md hN_coord hW_M_coord).congr_of_eventuallyEq hzero_ev.symm)
  rw [alongCurve_pullback (leviCivitaConnection (𝓡∂ (n + 1)) M) (φ ∘ γ) N
      (hasMFDerivAt_curveVelocity hφγ_md) hN_at,
    alongCurve_mfderiv_comp_eq_ambientCovDerivAlong (hφ (γ 0)) hW_γ0 hγ_md,
    show curveVelocity (𝓡∂ (n + 1)) (φ ∘ γ) 0 =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) φ (γ 0) (curveVelocity (𝓡 n) γ 0) by
      rw [curveVelocity_apply, curveVelocity_apply]
      exact mfderiv_comp_apply 0 ((hφ (γ 0)).mdifferentiableAt (by norm_num)) hγ_md (1 : ℝ)]
      at huniq
  have hcast : ∀ (z : ↥((𝓡∂ (n + 1)).boundary M)) (hz : z = y) (u' : TangentSpace (𝓡 n) z),
      HEq u' u → (0 : ℝ) = inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M N (φ z)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) φ z u')) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) φ z (W z)) +
        inner ℝ (N (φ z)) (ambientCovDerivAlong (𝓡 n) (𝓡∂ (n + 1)) φ W z u') →
      (0 : ℝ) = inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) φ y u)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) φ y w) +
        inner ℝ (unitOutwardNormal y.2) (ambientCovDerivAlong (𝓡 n) (𝓡∂ (n + 1)) φ W y u) := by
    rintro z rfl u' hu' h; rcases heq_iff_eq.mp hu' with rfl
    dsimp only [W, φ] at h
    rwa [FiberBundle.extend_apply_self, boundaryInclusion_apply,
      hN_bd z.1 (mem_chart_source _ z.1) z.2] at h
  have h0 := hcast (γ 0) hγ0 (curveVelocity (𝓡 n) γ 0)
    (by rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq) huniq
  have hgauss := ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 2) (by norm_num) (by simp)) hW u
  simp only [W, FiberBundle.extend_apply_self] at hgauss
  rw [hgauss, inner_add_right, inner_unitOutwardNormal_boundaryTangent y.2 _, zero_add,
    real_inner_comm _ (unitOutwardNormal y.2)] at h0
  have hweing := boundarySecondFundamentalForm_eq_inner_normal_deriv y.2 hN_md
    (Eventually.mono hU hN_bd)
    (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 u)
    (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 w)
  rw [scalarSecondFundamentalForm_def, hweing]; linarith

/-- Coincidence of `scalarMeanCurvature` of `boundaryInclusion` and `boundaryMeanCurvature`. -/
theorem scalarMeanCurvature_boundaryInclusion [T2Space M]
    (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    scalarMeanCurvature (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (unitOutwardNormal y.2) =
      boundaryMeanCurvature y.2 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [scalarMeanCurvature_def, boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis y
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y))]
  exact Finset.sum_congr rfl fun _ _ ↦ scalarSecondFundamentalForm_boundaryInclusion y _ _

/-- **Vector tangential–normal gradient splitting along `∂M`**:
`∇v(y.1) = dι_y(∇_{∂M}(v|_{∂M})(y)) + ⟪∇v(y.1), ν⟫ • ν`. -/
theorem mgradient_boundary_eq {v : M → ℝ} (y : ↥((𝓡∂ (n + 1)).boundary M))
    (hv : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) v y.1) :
    mgradient (𝓡∂ (n + 1)) v y.1 =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (mgradient (𝓡 n) (boundaryRestrict v) y) +
        inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) • unitOutwardNormal y.2 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  exact mgradient_eq_mfderiv_add_inner_smul_of_codim_one
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 1) one_ne_zero (by simp)) hv
    (by simp) (unitOutwardNormal_mem_orthogonal_range_mfderiv y) (norm_unitOutwardNormal y.2)

/-- **Pythagorean tangential–normal gradient splitting along `∂M`**:
`‖∇v(y.1)‖² = ‖∇_{∂M}(v|_{∂M})(y)‖² + ⟪∇v(y.1), ν⟫²`. -/
theorem norm_sq_mgradient_boundary_eq {v : M → ℝ} (y : ↥((𝓡∂ (n + 1)).boundary M))
    (hv : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) v y.1) :
    ‖mgradient (𝓡∂ (n + 1)) v y.1‖ ^ 2 =
      ‖mgradient (𝓡 n) (boundaryRestrict v) y‖ ^ 2 +
        (inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  exact norm_sq_mgradient_eq_tangential_add_normal_sq
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 1) one_ne_zero (by simp)) hv
    (by simp) (unitOutwardNormal_mem_orthogonal_range_mfderiv y) (norm_unitOutwardNormal y.2)

/-- Evaluating `boundarySecondFundamentalForm` on `∇v(y.1)` equals evaluating it on
`dι_y(∇_{∂M}(v|_{∂M})(y))`. -/
theorem boundarySecondFundamentalForm_mgradient_eq {v : M → ℝ} (y : ↥((𝓡∂ (n + 1)).boundary M))
    (hv : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) v y.1) :
    boundarySecondFundamentalForm y.2
        (mgradient (𝓡∂ (n + 1)) v y.1) (mgradient (𝓡∂ (n + 1)) v y.1) =
      boundarySecondFundamentalForm y.2
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (mgradient (𝓡 n) (boundaryRestrict v) y))
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y
          (mgradient (𝓡 n) (boundaryRestrict v) y)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  conv_lhs => rw [mgradient_boundary_eq y hv]
  simp only [boundarySecondFundamentalForm_add_left, boundarySecondFundamentalForm_add_right,
    boundarySecondFundamentalForm_smul_left, boundarySecondFundamentalForm_smul_right,
    boundarySecondFundamentalForm_unitOutwardNormal_left,
    boundarySecondFundamentalForm_unitOutwardNormal_right, mul_zero, add_zero]

/-- **Boundary Hessian–normal identity along a tangential vector**:
`(∇²v)_{y.1}(dι_y u, ν) = ⟪u, ∇_{∂M} χ(y)⟫ - II(dι_y u, dι_y(∇_{∂M} f(y)))`. -/
theorem hessian_boundaryInclusion_unitOutwardNormal_eq {v : M → ℝ}
    (y : ↥((𝓡∂ (n + 1)).boundary M)) (hv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v y.1)
    (u : TangentSpace (𝓡 n) y) :
    hessian (𝓡∂ (n + 1)) v y.1 (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u)
        (unitOutwardNormal y.2) =
      inner ℝ u (mgradient (𝓡 n)
          (fun z : ↥((𝓡∂ (n + 1)).boundary M) ↦
            inner ℝ (mgradient (𝓡∂ (n + 1)) v z.1) (unitOutwardNormal z.2)) y) -
        boundarySecondFundamentalForm y.2
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y
            (mgradient (𝓡 n) (boundaryRestrict v) y)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  let E_M := EuclideanSpace ℝ (Fin (n + 1))
  set dιu : TangentSpace (𝓡∂ (n + 1)) y.1 := mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u
  obtain ⟨N, hN_cmd, hN_norm, hN_bd⟩ := exists_local_contMDiffOn_unitOutwardNormal y.2
  have hU : (chartAt (EuclideanHalfSpace (n + 1)) y.1).source ∈ 𝓝 y.1 :=
    (chartAt _ y.1).open_source.mem_nhds (mem_chart_source _ y.1)
  have hN_md : MDiffAt (T% N) y.1 := (hN_cmd.contMDiffAt hU).mdifferentiableAt (by simp)
  have hgrad_md : MDiffAt (T% (mgradient (𝓡∂ (n + 1)) v)) y.1 :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hv)).mdifferentiableAt
      one_ne_zero
  let χ : ↥((𝓡∂ (n + 1)).boundary M) → ℝ := fun z ↦
    inner ℝ (mgradient (𝓡∂ (n + 1)) v z.1) (unitOutwardNormal z.2)
  let χ_ext : M → ℝ := fun z ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) v z) (N z)
  have hχ_ext_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) χ_ext y.1 :=
    MDifferentiableAt.inner_bundle (IB := 𝓡∂ (n + 1)) (F := E_M)
      (E := fun z : M ↦ TangentSpace (𝓡∂ (n + 1)) z) (b := id) hgrad_md hN_md
  have hχ_ev : χ =ᶠ[𝓝 y] χ_ext ∘ boundaryInclusion := by
    filter_upwards [((contMDiff_boundaryInclusion one_ne_zero).continuous.continuousAt
      ).preimage_mem_nhds hU] with z hz
    dsimp only [χ, χ_ext, Function.comp_apply]
    rw [boundaryInclusion_apply, hN_bd z.1 hz z.2]
  have hdχ : inner ℝ u (mgradient (𝓡 n) χ y) = mvfderiv (𝓡∂ (n + 1)) χ_ext y.1 dιu := by
    rw [inner_mgradient_right, hχ_ev.mvfderiv_eq,
      mvfderiv_comp y hχ_ext_md ((contMDiff_boundaryInclusion one_ne_zero y).mdifferentiableAt
        one_ne_zero), ContinuousLinearMap.comp_apply]
  have hmet := (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))).mvfderiv_inner_eq
    (FiberBundle.extend E_M dιu) hgrad_md hN_md
  dsimp only at hmet
  rw [FiberBundle.extend_apply_self, hN_bd y.1 (mem_chart_source _ y.1) y.2] at hmet
  have hNN_ev : (fun z : M ↦ inner ℝ (N z) (N z)) =ᶠ[𝓝 y.1] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU] with z hz; rw [real_inner_self_eq_norm_sq, hN_norm z hz, one_pow]
  have hNN_met := (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))).mvfderiv_inner_eq
    (FiberBundle.extend E_M dιu) hN_md hN_md
  dsimp only at hNN_met
  rw [FiberBundle.extend_apply_self, hNN_ev.mvfderiv_eq, mvfderiv_const, zero_apply,
    hN_bd y.1 (mem_chart_source _ y.1) y.2] at hNN_met
  have hν_orth : inner ℝ (unitOutwardNormal y.2)
      (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1 dιu) = 0 := by
    linarith [real_inner_comm (unitOutwardNormal y.2)
      (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1 dιu)]
  have hweing := boundarySecondFundamentalForm_eq_inner_normal_deriv y.2 hN_md
    (Eventually.mono hU hN_bd)
    (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 u)
    (by
      rw [real_inner_comm]
      exact inner_unitOutwardNormal_boundaryTangent y.2 (mgradient (𝓡 n) (boundaryRestrict v) y))
  rw [mgradient_boundary_eq y (hv.mdifferentiableAt (by norm_num)), inner_add_left,
    real_inner_smul_left, hν_orth, mul_zero, add_zero,
    real_inner_comm (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1 dιu) _, ← hweing,
    ← hessian_def] at hmet
  change _ = inner ℝ u (mgradient (𝓡 n) χ y) - _; rw [hdχ, hmet]; ring

/-- **Boundary Hessian–normal identity along the ambient gradient**:
`(∇²v)_{y.1}(∇v(y.1), ν) = ⟪∇_{∂M} f(y), ∇_{∂M} χ(y)⟫ - II(dι_y(∇_{∂M} f(y)), dι_y(∇_{∂M} f(y)))
+ χ(y) * (∇²v)_{y.1}(ν, ν)`. -/
theorem hessian_mgradient_unitOutwardNormal_eq {v : M → ℝ}
    (y : ↥((𝓡∂ (n + 1)).boundary M)) (hv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v y.1) :
    hessian (𝓡∂ (n + 1)) v y.1 (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) =
      inner ℝ (mgradient (𝓡 n) (boundaryRestrict v) y)
          (mgradient (𝓡 n)
            (fun z : ↥((𝓡∂ (n + 1)).boundary M) ↦
              inner ℝ (mgradient (𝓡∂ (n + 1)) v z.1) (unitOutwardNormal z.2)) y) -
        boundarySecondFundamentalForm y.2
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (mgradient (𝓡 n) (boundaryRestrict v) y))
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y
            (mgradient (𝓡 n) (boundaryRestrict v) y)) +
        inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) *
          hessian (𝓡∂ (n + 1)) v y.1 (unitOutwardNormal y.2) (unitOutwardNormal y.2) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  conv_lhs =>
    rw [mgradient_boundary_eq y (hv.mdifferentiableAt (by norm_num)), hessian_def, map_add,
      map_smul, inner_add_left, real_inner_smul_left, ← hessian_def, ← hessian_def]
  rw [hessian_boundaryInclusion_unitOutwardNormal_eq y hv (mgradient (𝓡 n) (boundaryRestrict v) y)]

/-- **Ambient-to-boundary Laplace–Beltrami decomposition**:
`Δ_M v(y.1) = Δ_{∂M}(v|_{∂M})(y) + (∇²v)_{y.1}(ν, ν) + H(y.2) * ⟪∇v(y.1), ν⟫`. -/
theorem laplaceBeltrami_boundary_eq [T2Space M] {v : M → ℝ} (y : ↥((𝓡∂ (n + 1)).boundary M))
    (hv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v y.1) :
    laplaceBeltrami (𝓡∂ (n + 1)) v y.1 =
      laplaceBeltrami (𝓡 n) (boundaryRestrict v) y +
        hessian (𝓡∂ (n + 1)) v y.1 (unitOutwardNormal y.2) (unitOutwardNormal y.2) +
        boundaryMeanCurvature y.2 *
          inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [← scalarMeanCurvature_boundaryInclusion y]
  exact laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 2) (by norm_num) (by simp))
    hv (by simp) (unitOutwardNormal_mem_orthogonal_range_mfderiv y) (norm_unitOutwardNormal y.2)

end TangentialNormalSplittings

/-! ### 3. Concrete Witnesses on `FlatClosedBall n` -/

section FlatClosedBallWitnesses

/-- Smooth quadratic witness `u(x) = ‖x‖² / 2` on `FlatClosedBall n`. -/
def flatClosedBallHalfNormSq (n : ℕ) (x : FlatClosedBall n) : ℝ :=
  ‖flatClosedBallVal n x‖ ^ 2 / 2

theorem flatClosedBallHalfNormSq_def (n : ℕ) :
    flatClosedBallHalfNormSq n = fun x ↦ ‖flatClosedBallVal n x‖ ^ 2 / 2 := by rfl

@[simp, grind =]
theorem flatClosedBallHalfNormSq_apply (n : ℕ) (x : FlatClosedBall n) :
    flatClosedBallHalfNormSq n x = ‖flatClosedBallVal n x‖ ^ 2 / 2 := by rfl

/-- `flatClosedBallHalfNormSq n` is `C^∞` on `FlatClosedBall n`. -/
theorem contMDiff_flatClosedBallHalfNormSq (n : ℕ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (flatClosedBallHalfNormSq n) :=
  contMDiff_comp_flatClosedBallVal ((contDiff_norm_sq ℝ).div_const 2)

private lemma fromTangentSpace_mfderiv_mgradient_halfNormSq (n : ℕ) (x : FlatClosedBall n) :
    NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)) =
      flatClosedBallVal n x := by
  have hsmul : flatClosedBallHalfNormSq n = ((2 : ℝ)⁻¹ : ℝ) •
      ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2) ∘ flatClosedBallVal n) := by
    ext z; simp [flatClosedBallHalfNormSq, div_eq_inv_mul]
  have hmg : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun z ↦ ‖z‖ ^ 2)
        (flatClosedBallVal n x)) = (2 : ℝ) • flatClosedBallVal n x := by
    simp only [mgradient_norm_sq_model_space, NormedSpace.fromTangentSpace_apply, two_smul]
    exact two_nsmul (flatClosedBallVal n x)
  rw [hsmul, mgradient_smul, Pi.smul_apply, map_smul,
    (isLocalRiemannianIsometry_flatClosedBallVal n).mfderiv_mgradient_comp
      (((contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiable one_ne_zero) _), map_smul, hmg,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- On `∂(FlatClosedBall n)`, the gradient of `‖x‖² / 2` equals `unitOutwardNormal`. -/
theorem mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x = unitOutwardNormal hx := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set g₀ := mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  have hmf := fromTangentSpace_mfderiv_mgradient_halfNormSq n x
  have hx_norm : ‖flatClosedBallVal n x‖ = 1 := (mem_boundary_flatClosedBall_iff n x).mp hx
  have hnorm : ‖g₀‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, ← hiso.inner_mfderiv x, inner_tangentSpace_vectorSpace, hmf,
      ← norm_eq_sqrt_real_inner, hx_norm]
  have horth : ∀ v : TangentSpace (𝓡 n) (⟨x, hx⟩ : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))),
      inner ℝ g₀ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val ⟨x, hx⟩ v) = 0 := fun v ↦ by
    have hconst : boundaryRestrict (n := n) (flatClosedBallHalfNormSq n) = fun _ ↦ (1 : ℝ) / 2 := by
      ext ⟨z, hz⟩; simp [(mem_boundary_flatClosedBall_iff n z).mp hz]
    rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp (⟨x, hx⟩ : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)))
        (((contMDiff_flatClosedBallHalfNormSq n).of_le (by simp)).mdifferentiable one_ne_zero x)
        ((contMDiff_boundaryInclusion (n := n) (M := FlatClosedBall n) (r := 1)
          one_ne_zero).mdifferentiable one_ne_zero ⟨x, hx⟩)]
    change (mfderiv (𝓡 n) 𝓘(ℝ) (boundaryRestrict (n := n) (flatClosedBallHalfNormSq n))
      ⟨x, hx⟩ v) = 0
    rw [hconst, mfderiv_const]; rfl
  have hout : TauCeti.IsOutwardPointing x g₀ := by
    have hval : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) WithMetric.ofWithMetric x g₀ =
        (TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm
          (x.ofWithMetric : E) := by
      apply (TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).injective
      rw [(TauCeti.subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).apply_symm_apply]
      have hte := ContinuousLinearMap.ext_iff.mp
        (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n + 1) x.ofWithMetric)
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) WithMetric.ofWithMetric x g₀)
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hte
      have hfn : flatClosedBallVal n =
          (Subtype.val : Metric.closedBall (0 : E) 1 → E) ∘ WithMetric.ofWithMetric :=
        funext (flatClosedBallVal_def n)
      have hmf' : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) x g₀) = flatClosedBallVal n x := hmf
      rw [hfn] at hmf'
      dsimp only [Function.comp_apply] at hmf'
      rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply] at hmf'
      exact hte.trans hmf'
    have hx' : x.ofWithMetric ∈ (𝓡∂ (n + 1)).boundary (Metric.closedBall (0 : E) 1) := by
      simpa only [ModelWithCorners.boundary, Set.mem_ofPred_eq,
        ModelWithCorners.isBoundaryPoint_iff, WithMetric.extChartAt_apply] using hx
    have hrad := TauCeti.isOutwardPointing_closedBall_radial x.ofWithMetric hx'
    rw [TauCeti.isOutwardPointing_iff] at hrad ⊢
    refine ⟨hx, ?_⟩
    rw [show (extChartAt (𝓡∂ (n + 1)) x : FlatClosedBall n → E) =
      (extChartAt (𝓡∂ (n + 1)) x.ofWithMetric) ∘ WithMetric.ofWithMetric from
      funext (WithMetric.extChartAt_apply x), WithMetric.mfderiv_comp_ofWithMetric,
      ContinuousLinearMap.comp_apply, hval]
    exact hrad.2
  exact eq_unitOutwardNormal_of_isUnitOutwardNormal hx
    ((isUnitOutwardNormal_iff hx g₀).mpr ⟨hnorm, hout, horth⟩)

/-- Pushforward of `unitOutwardNormal hx` under `flatClosedBallVal n` is `flatClosedBallVal n x`. -/
theorem fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
        (unitOutwardNormal hx)) = flatClosedBallVal n x := by
  rw [← mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hx]
  exact fromTangentSpace_mfderiv_mgradient_halfNormSq n x

private lemma hessian_flatClosedBallHalfNormSq_eq_inner (n : ℕ) (x : FlatClosedBall n)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x v w = inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let U : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hU_cd : ContDiff ℝ 2 U := (contDiff_norm_sq ℝ).div_const 2
  have hfd1 (z : E) : HasFDerivAt U (innerSL ℝ z) z := by
    have h0 := ((hasFDerivAt_id z).norm_sq).const_smul ((2 : ℝ)⁻¹)
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [U, div_eq_inv_mul, smul_eq_mul]) |>.congr_fderiv ?_
    ext q; simp [smul_eq_mul]
  have hgradU : gradient U = id := by
    ext z : 1; exact ext_inner_right ℝ fun q ↦ by
      rw [inner_gradient_left, (hfd1 z).fderiv, innerSL_apply_apply]; rfl
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  change hessian (𝓡∂ (n + 1)) (U ∘ flatClosedBallVal n) x v w = _
  rw [hiso.hessian_comp hU_cd.contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by rw [hgradU]; exact differentiableAt_id),
    iteratedFDeriv_two_apply, show fderiv ℝ U = fun z ↦ innerSL ℝ z from funext fun z ↦
      (hfd1 z).fderiv, (innerSL ℝ).hasFDerivAt.fderiv]
  change inner ℝ (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal n) x v))
    (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal n) x w)) = _
  rw [← inner_tangentSpace_vectorSpace, hiso.inner_mfderiv]

/-- On `∂(FlatClosedBall n)`, `II(dι_y u, dι_y w) = ⟪u, w⟫`. -/
theorem boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion {n : ℕ}
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) (u w : TangentSpace (𝓡 n) y) :
    boundarySecondFundamentalForm y.2
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y w) = inner ℝ u w := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 (FlatClosedBall n) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) (FlatClosedBall n) := by
    rw [one_add_one_eq_two]; infer_instance
  have hN_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (T% (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n))) y.1 :=
    (contMDiffAt_mgradient (n := 1)
      ((contMDiff_flatClosedBallHalfNormSq n).of_le (by simp) y.1)).mdifferentiableAt one_ne_zero
  rw [boundarySecondFundamentalForm_eq_inner_normal_deriv y.2 hN_md
      (Eventually.of_forall fun _ hz ↦ mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hz)
      (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 u)
      (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 w),
    ← hessian_def, hessian_flatClosedBallHalfNormSq_eq_inner, ← inner_tangentSpace_boundary]

/-- At every boundary point of `FlatClosedBall n`, the boundary mean curvature equals `n`. -/
@[simp]
theorem boundaryMeanCurvature_flatClosedBall {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    boundaryMeanCurvature hx = (n : ℝ) := by
  let y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) := ⟨x, hx⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)
  change boundaryMeanCurvature y.2 = (n : ℝ)
  rw [boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis y b]
  have hterm (i) : boundarySecondFundamentalForm y.2
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i))
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i)) = 1 := by
    rw [boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    _root_.TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, nsmul_eq_mul, mul_one]

/-- On `FlatClosedBall n`, `Δ(‖x‖² / 2) = n + 1` everywhere. -/
@[simp]
theorem laplaceBeltrami_flatClosedBallHalfNormSq (n : ℕ) (x : FlatClosedBall n) :
    laplaceBeltrami (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x = ((n + 1 : ℕ) : ℝ) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (n + 1)) x)
  rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x b]
  have hterm (i) : hessian (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x (b i) (b i) = 1 := by
    rw [hessian_flatClosedBallHalfNormSq_eq_inner, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    _root_.TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, nsmul_eq_mul, mul_one]

/-- On `∂(FlatClosedBall n)`, `⟪∇(‖x‖² / 2), ν⟫ = 1`. -/
theorem inner_mgradient_flatClosedBallHalfNormSq_unitOutwardNormal {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x) (unitOutwardNormal hx) = 1 := by
  rw [mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hx, real_inner_self_eq_norm_sq,
    norm_unitOutwardNormal hx, one_pow]

/-- Concrete divergence-theorem witness on `FlatClosedBall n` for `u(x) = ‖x‖² / 2`:
`(n + 1) * vol(FlatClosedBall n) = vol(∂(FlatClosedBall n))`. -/
theorem integral_laplaceBeltrami_flatClosedBallHalfNormSq_eq_boundary (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) *
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) univ).toReal =
      (TauCeti.riemannianVolume (𝓡 n)
        ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) univ).toReal := by
  have h := integral_laplaceBeltrami_eq_boundary
    ((contMDiff_flatClosedBallHalfNormSq n).of_le (by simp))
  simp only [laplaceBeltrami_flatClosedBallHalfNormSq,
    inner_mgradient_flatClosedBallHalfNormSq_unitOutwardNormal, integral_const,
    Measure.real_def, smul_eq_mul, mul_one] at h
  linarith

end FlatClosedBallWitnesses

end TauCeti.Manifold

end
