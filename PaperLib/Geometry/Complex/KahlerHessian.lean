/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import Mathlib.Analysis.Complex.Norm
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Kähler Hessian Decomposition and Fundamental Divergence Identities

Reusable real-manifold Kähler Hessian decomposition and pointwise and weighted integral Kähler
divergence identities on smooth Kähler manifolds `(M, g, J)`.

For a real-valued function `f : M → ℝ` with Riemannian gradient `X = mgradient I f` and
Levi-Civita Hessian endomorphism `H x v = leviCivitaConnection I M X x v`, an almost complex
structure `J` splits `H` into its `J`-commuting (`(1, 1)`) part `kahlerHessianPos J f` (`H⁺`) and
its `J`-anticommuting (`(2, 0) + (0, 2)`) part `kahlerHessianNeg J f` (`H⁻`):

* `H⁺(v) = (1 / 2) • (H(v) - J(H(J v)))`, `H⁻(v) = (1 / 2) • (H(v) + J(H(J v)))`.

When `J` is a Kähler structure (`hK : J.IsKahlerStructure`), both `H⁺` and `H⁻` are self-adjoint and
Hilbert–Schmidt orthogonal (`‖H‖²_HS = ‖H⁺‖²_HS + ‖H⁻‖²_HS`), with `tr(H⁺) = Δ_g f` and
`tr(H⁻) = 0`. Combining the contracted Kähler Ricci identity for `div(J(H(J X)))` with the standard
Bochner formula yields the three fundamental pointwise Kähler divergence identities and their closed
weighted integral corollaries.

## Main declarations

* `TauCeti.Manifold.kahlerHessianPos`, `TauCeti.Manifold.kahlerHessianNeg`: the `J`-commuting and
  `J`-anticommuting parts of the Levi-Civita Hessian endomorphism.
* `TauCeti.Manifold.kahlerHessianPos_add_neg`, `TauCeti.Manifold.kahlerHessianPos_comp_J`,
  `TauCeti.Manifold.kahlerHessianNeg_comp_J`, `TauCeti.Manifold.inner_kahlerHessianPos_left`,
  `TauCeti.Manifold.inner_kahlerHessianNeg_left`,
  `TauCeti.Manifold.sum_inner_kahlerHessianPos_kahlerHessianNeg`,
  `TauCeti.Manifold.sq_hilbertSchmidtNorm_hessian_eq_add`,
  `TauCeti.Manifold.trace_kahlerHessianPos`, `TauCeti.Manifold.trace_kahlerHessianNeg`: algebraic,
  Hilbert–Schmidt, trace, and smoothness properties of `H⁺` and `H⁻`.
* `TauCeti.Manifold.divergence_J_mgradient_eq_zero`, `TauCeti.Manifold.covDeriv_mgradient_J_sub`,
  `TauCeti.Manifold.divergence_J_hessian_J_mgradient`: Kähler vector-field and Ricci divergence
  identities.
* `TauCeti.Manifold.divergence_kahlerHessianPos_mgradient`, `TauCeti.Manifold.hscDivergenceField`,
  `TauCeti.Manifold.hscDivergenceField_eq`, `TauCeti.Manifold.divergence_hscDivergenceField`,
  `TauCeti.Manifold.divergence_norm_sq_mul_mgradient`: the three fundamental pointwise Kähler
  divergence identities, together with closed-manifold integral corollaries
  `TauCeti.Manifold.integral_hilbertSchmidtNormSq_kahlerHessianPos_eq`,
  `TauCeti.Manifold.integral_weighted_kahlerHessianPos`, and
  `TauCeti.Manifold.integral_weighted_hscDivergenceField`.
* `TauCeti.Manifold.kahlerHessian_complex_plane_witnesses`: `[Nontrivial]` witnesses on flat `ℂ`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### Part 1: Finite-dimensional Hilbert–Schmidt norm and smoothness helpers -/

section HilbertSchmidtHelpers

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- On a finite-dimensional real inner product space, the squared Hilbert–Schmidt norm of
`T : W →L[ℝ] W` in any orthonormal basis `b` is `∑ i, ‖T (b i)‖ ^ 2`. -/
theorem sq_hilbertSchmidtNorm_eq_sum_norm_sq {ι : Type*} [Fintype ι] (T : W →L[ℝ] W)
    (b : OrthonormalBasis ι ℝ W) :
    let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    T.hilbertSchmidtNorm ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  dsimp only
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis, ContinuousLinearMap.hilbertSchmidtEnergy_def,
    tsum_fintype]
  have hsum : (∑ i, ‖T (b.toHilbertBasis i)‖ₑ ^ 2) =
      ENNReal.ofReal (∑ i, ‖T (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.coe_toHilbertBasis, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Double-sum Parseval expansion `‖T‖²_HS = ∑ i, ∑ j, ⟪T (b i), b j⟫²` in any orthonormal basis. -/
theorem sq_hilbertSchmidtNorm_eq_sum_inner_sq {ι : Type*} [Fintype ι] (T : W →L[ℝ] W)
    (b : OrthonormalBasis ι ℝ W) :
    let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    T.hilbertSchmidtNorm ^ 2 = ∑ i, ∑ j, ⟪T (b i), b j⟫ ^ 2 := by
  dsimp only
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [sq_hilbertSchmidtNorm_eq_sum_norm_sq T b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (T (b i)) (T (b i))]
  simp only [real_inner_comm (b _), sq]

/-- Pythagorean identity for Hilbert–Schmidt orthogonal operators (`∑ i, ⟪A (b i), B (b i)⟫ = 0`).
-/
theorem sq_hilbertSchmidtNorm_add_of_sum_inner_eq_zero {ι : Type*} [Fintype ι]
    (A B : W →L[ℝ] W) (b : OrthonormalBasis ι ℝ W)
    (horth : ∑ i, ⟪A (b i), B (b i)⟫ = 0) :
    let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    (A + B).hilbertSchmidtNorm ^ 2 = A.hilbertSchmidtNorm ^ 2 + B.hilbertSchmidtNorm ^ 2 := by
  dsimp only
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [sq_hilbertSchmidtNorm_eq_sum_norm_sq (A + B) b, sq_hilbertSchmidtNorm_eq_sum_norm_sq A b,
    sq_hilbertSchmidtNorm_eq_sum_norm_sq B b]
  have hpt (i : ι) : ‖(A + B) (b i)‖ ^ 2 =
      ‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2 + 2 * ⟪A (b i), B (b i)⟫ := by
    rw [add_apply, norm_add_sq_real]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

end HilbertSchmidtHelpers

section SmoothHilbertSchmidt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- If `A` is a smooth section of `End(TM)`, then its pointwise squared Hilbert–Schmidt norm
`x ↦ (A x).hilbertSchmidtNorm ^ 2` is smooth on `M`. -/
theorem contMDiff_sq_hilbertSchmidtNorm {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      let _ : CompleteSpace (TangentSpace I x) :=
        FiniteDimensional.completeSpace ℝ (TangentSpace I x)
      (A x).hilbertSchmidtNorm ^ 2) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x₀
  set F := Riemannian.Tensor.chartLocalFrame (I := I) x₀ with hFdef
  set D := Riemannian.Tensor.chartDualFrame (I := I) x₀ with hDdef
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
    mem_baseSet_trivializationAt E _ x₀
  have hU := (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀
  have hF (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (F i)) x₀ :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (n := ∞) x₀ i).contMDiffAt hU
  have hD (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (D i)) x₀ :=
    Riemannian.Tensor.contMDiffAt_chartDualFrame (n := ∞) x₀ hx₀ i
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ⟪A y (F i y), A y (D i y)⟫) x₀ :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      ((hA x₀).clm_bundle_apply (hF i)) ((hA x₀).clm_bundle_apply (hD i))
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ∑ i, ⟪A y (F i y), A y (D i y)⟫) x₀ :=
    ContMDiffAt.sum fun i _ ↦ hterm i
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  have hyc : y ∈ (chartAt H x₀).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  dsimp only
  let _ : CompleteSpace (TangentSpace I y) := FiniteDimensional.completeSpace ℝ (TangentSpace I y)
  let B : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪A y u, A y v⟫)
      (fun _ _ _ ↦ by rw [map_add, inner_add_left])
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun _ _ _ ↦ by rw [map_add, inner_add_right])
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_right, smul_eq_mul])
  let b := stdOrthonormalBasis ℝ (TangentSpace I y)
  have h1 : (A y).hilbertSchmidtNorm ^ 2 = TauCeti.bilinFormTrace B := by
    rw [sq_hilbertSchmidtNorm_eq_sum_norm_sq (A y) b, TauCeti.bilinFormTrace_eq_sum B b]
    refine Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
  have hb : ⇑((trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy) =
      fun i ↦ F i y :=
    funext fun i ↦ (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source x₀ hyc i).symm
  let b₀ := (trivializationAt E (TangentSpace I) x₀).basisAt (Module.finBasis ℝ E) hy
  have hgram : Matrix.gram ℝ b₀ = Riemannian.Tensor.chartGramMatrix (I := I) x₀ y := by
    ext i j; rw [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, hb]
  have hinv : (Matrix.gram ℝ b₀)⁻¹ = Riemannian.Tensor.chartInvGramMatrix (I := I) x₀ y :=
    Matrix.inv_eq_left_inv
      (hgram ▸ Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix (I := I) x₀ hyc)
  rw [h1, TauCeti.bilinFormTrace_eq_sum_inv_gram B b₀, hinv, hb]
  simp only [hDdef, Riemannian.Tensor.chartDualFrame_apply, B, LinearMap.mk₂_apply, ← hFdef,
    map_sum, map_smul, inner_sum, real_inner_smul_right]

end SmoothHilbertSchmidt

/-! ### Part 2: Kähler Hessian `(1, 1)` and `(2, 0) + (0, 2)` decomposition -/

section KahlerHessianSplit

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The `J`-commuting (`(1, 1)`) part `H⁺` of the Levi-Civita Hessian endomorphism `v ↦ ∇_v (∇ f)`:
`kahlerHessianPos J f x v = (1 / 2) • (H x v - J x (H x (J x v)))`. -/
def kahlerHessianPos (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let H := leviCivitaConnection I M (mgradient I f) x
  (1 / 2 : ℝ) • (H - (J.toEndomorphism x).comp (H.comp (J.toEndomorphism x)))

/-- Definitional expansion of `kahlerHessianPos`. -/
theorem kahlerHessianPos_def (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    kahlerHessianPos J f x =
      let H := leviCivitaConnection I M (mgradient I f) x
      (1 / 2 : ℝ) • (H - (J.toEndomorphism x).comp (H.comp (J.toEndomorphism x))) :=
  (rfl)

@[simp, grind =]
theorem kahlerHessianPos_apply (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    kahlerHessianPos J f x v =
      (1 / 2 : ℝ) • (leviCivitaConnection I M (mgradient I f) x v -
        J x (leviCivitaConnection I M (mgradient I f) x (J x v))) :=
  (rfl)

/-- The `J`-anticommuting (`(2, 0) + (0, 2)`) part `H⁻` of the Levi-Civita Hessian endomorphism
`v ↦ ∇_v (∇ f)`: `kahlerHessianNeg J f x v = (1 / 2) • (H x v + J x (H x (J x v)))`. -/
def kahlerHessianNeg (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let H := leviCivitaConnection I M (mgradient I f) x
  (1 / 2 : ℝ) • (H + (J.toEndomorphism x).comp (H.comp (J.toEndomorphism x)))

/-- Definitional expansion of `kahlerHessianNeg`. -/
theorem kahlerHessianNeg_def (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    kahlerHessianNeg J f x =
      let H := leviCivitaConnection I M (mgradient I f) x
      (1 / 2 : ℝ) • (H + (J.toEndomorphism x).comp (H.comp (J.toEndomorphism x))) :=
  (rfl)

@[simp, grind =]
theorem kahlerHessianNeg_apply (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    kahlerHessianNeg J f x v =
      (1 / 2 : ℝ) • (leviCivitaConnection I M (mgradient I f) x v +
        J x (leviCivitaConnection I M (mgradient I f) x (J x v))) :=
  (rfl)

@[simp]
theorem kahlerHessianPos_const (J : SmoothAlmostComplexStructure I M) (c : ℝ) (x : M) :
    kahlerHessianPos J (fun _ : M ↦ c) x = 0 := by
  ext v; simp [kahlerHessianPos_apply, (J.toEndomorphism x).map_zero]

@[simp]
theorem kahlerHessianNeg_const (J : SmoothAlmostComplexStructure I M) (c : ℝ) (x : M) :
    kahlerHessianNeg J (fun _ : M ↦ c) x = 0 := by
  ext v; simp [kahlerHessianNeg_apply, (J.toEndomorphism x).map_zero]

@[simp]
theorem kahlerHessianPos_zero (J : SmoothAlmostComplexStructure I M) (x : M) :
    kahlerHessianPos J (0 : M → ℝ) x = 0 :=
  kahlerHessianPos_const J 0 x

@[simp]
theorem kahlerHessianNeg_zero (J : SmoothAlmostComplexStructure I M) (x : M) :
    kahlerHessianNeg J (0 : M → ℝ) x = 0 :=
  kahlerHessianNeg_const J 0 x

/-- Pointwise decomposition `H⁺ v + H⁻ v = H v`. -/
theorem kahlerHessianPos_add_neg (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    kahlerHessianPos J f x v + kahlerHessianNeg J f x v =
      leviCivitaConnection I M (mgradient I f) x v := by
  rw [kahlerHessianPos_apply, kahlerHessianNeg_apply]; module

/-- Operator-level decomposition `H⁺ + H⁻ = H`. -/
theorem kahlerHessianPos_add_kahlerHessianNeg (J : SmoothAlmostComplexStructure I M) (f : M → ℝ)
    (x : M) :
    kahlerHessianPos J f x + kahlerHessianNeg J f x =
      leviCivitaConnection I M (mgradient I f) x :=
  ContinuousLinearMap.ext (kahlerHessianPos_add_neg J f x)

/-- Pointwise difference `H⁻ v - H⁺ v = J (H (J v))`. -/
theorem kahlerHessianNeg_sub_pos (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    kahlerHessianNeg J f x v - kahlerHessianPos J f x v =
      J x (leviCivitaConnection I M (mgradient I f) x (J x v)) := by
  rw [kahlerHessianPos_apply, kahlerHessianNeg_apply]; module

/-- `kahlerHessianPos` commutes with `J`: `H⁺ (J v) = J (H⁺ v)`. -/
theorem kahlerHessianPos_comp_J (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    kahlerHessianPos J f x (J x v) = J x (kahlerHessianPos J f x v) := by
  have hJw (a : TangentSpace I x) : J x a = J.toEndomorphism x a := rfl
  rw [kahlerHessianPos_apply, kahlerHessianPos_apply]
  simp only [hJw, J.apply_apply, map_neg, map_smul, map_sub]
  module

/-- `kahlerHessianNeg` anticommutes with `J`: `H⁻ (J v) = -J (H⁻ v)`. -/
theorem kahlerHessianNeg_comp_J (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    kahlerHessianNeg J f x (J x v) = -J x (kahlerHessianNeg J f x v) := by
  have hJw (a : TangentSpace I x) : J x a = J.toEndomorphism x a := rfl
  rw [kahlerHessianNeg_apply, kahlerHessianNeg_apply]
  simp only [hJw, J.apply_apply, map_neg, map_smul, map_add]
  module

private def fiberLinearIsometryEquiv {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x where
  toLinearEquiv :=
    { toFun := fun v ↦ J x v
      map_add' := (J.toEndomorphism x).map_add
      map_smul' := (J.toEndomorphism x).map_smul
      invFun := fun v ↦ -(J x v)
      left_inv := fun v ↦ by simp only [J.apply_apply, _root_.neg_neg]
      right_inv := fun v ↦ by
        change J.toEndomorphism x (-(J.toEndomorphism x v)) = v
        rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg] }
  norm_map' := hJ.norm_apply x

private lemma inner_hessian_symm {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (ε : ℝ) (u v : TangentSpace I x) :
    ⟪(1 / 2 : ℝ) • (leviCivitaConnection I M (mgradient I f) x u +
        ε • J x (leviCivitaConnection I M (mgradient I f) x (J x u))), v⟫ =
      ⟪u, (1 / 2 : ℝ) • (leviCivitaConnection I M (mgradient I f) x v +
        ε • J x (leviCivitaConnection I M (mgradient I f) x (J x v)))⟫ := by
  have hsym (a b : TangentSpace I x) :
      ⟪leviCivitaConnection I M (mgradient I f) x a, b⟫ =
        ⟪a, leviCivitaConnection I M (mgradient I f) x b⟫ := by
    rw [← hessian_def, hessian_symm x hf, hessian_def, real_inner_comm]
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hsym u v, hJ.inner_apply_left,
    hsym (J x u) (J x v), hJ.inner_apply_left]
  ring

/-- When `J` is Riemannian-Hermitian and `f` is `C²` at `x`, `H⁺` is `g`-self-adjoint at `x`. -/
theorem inner_kahlerHessianPos_left {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    ⟪kahlerHessianPos J f x u, v⟫ = ⟪u, kahlerHessianPos J f x v⟫ := by
  simpa only [kahlerHessianPos_apply, sub_eq_add_neg, neg_one_smul] using
    inner_hessian_symm hJ hf (-1) u v

/-- When `J` is Riemannian-Hermitian and `f` is `C²` at `x`, `H⁻` is `g`-self-adjoint at `x`. -/
theorem inner_kahlerHessianNeg_left {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    ⟪kahlerHessianNeg J f x u, v⟫ = ⟪u, kahlerHessianNeg J f x v⟫ := by
  simpa only [kahlerHessianNeg_apply, one_smul] using inner_hessian_symm hJ hf 1 u v

/-- Hilbert–Schmidt orthogonality of `H⁺` and `H⁻` in every orthonormal basis `b` of `T_x M`. -/
theorem sum_inner_kahlerHessianPos_kahlerHessianNeg {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (f : M → ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪kahlerHessianPos J f x (b i), kahlerHessianNeg J f x (b i)⟫ = 0 := by
  let bJ := b.map (fiberLinearIsometryEquiv hJ x)
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪kahlerHessianPos J f x u, kahlerHessianNeg J f x v⟫)
      (fun _ _ _ ↦ by rw [map_add, inner_add_left])
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun _ _ _ ↦ by rw [map_add, inner_add_right])
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_right, smul_eq_mul])
  have h1 := TauCeti.bilinFormTrace_eq_sum B b
  have h2 := TauCeti.bilinFormTrace_eq_sum B bJ
  have h3 : (∑ i, B (bJ i) (bJ i)) = -∑ i, B (b i) (b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪kahlerHessianPos J f x (J x (b i)), kahlerHessianNeg J f x (J x (b i))⟫ = _
    rw [kahlerHessianPos_comp_J, kahlerHessianNeg_comp_J, inner_neg_right, hJ.inner_apply]
    rfl
  have hsum : (∑ i, B (b i) (b i)) = 0 := by linarith
  exact hsum

/-- **Hilbert–Schmidt norm decomposition of the Hessian**:
`‖H x‖²_HS = ‖H⁺ x‖²_HS + ‖H⁻ x‖²_HS`. -/
theorem sq_hilbertSchmidtNorm_hessian_eq_add {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (f : M → ℝ) (x : M) :
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    (leviCivitaConnection I M (mgradient I f) x).hilbertSchmidtNorm ^ 2 =
      (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2 +
        (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2 := by
  dsimp only
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [← kahlerHessianPos_add_kahlerHessianNeg J f x]
  exact sq_hilbertSchmidtNorm_add_of_sum_inner_eq_zero _ _ b
    (sum_inner_kahlerHessianPos_kahlerHessianNeg hJ f x b)

/-- The trace of `H⁻` vanishes identically whenever `J` is Riemannian-Hermitian. -/
@[simp, grind =]
theorem trace_kahlerHessianNeg {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (f : M → ℝ) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (kahlerHessianNeg J f x).toLinearMap = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bJ := b.map (fiberLinearIsometryEquiv hJ x)
  have h1 := LinearMap.trace_eq_sum_inner (kahlerHessianNeg J f x).toLinearMap b
  have h2 := LinearMap.trace_eq_sum_inner (kahlerHessianNeg J f x).toLinearMap bJ
  have h3 : (∑ i, ⟪bJ i, (kahlerHessianNeg J f x).toLinearMap (bJ i)⟫) =
      -∑ i, ⟪b i, (kahlerHessianNeg J f x).toLinearMap (b i)⟫ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪J x (b i), kahlerHessianNeg J f x (J x (b i))⟫ = _
    rw [kahlerHessianNeg_comp_J, inner_neg_right, hJ.inner_apply]
    rfl
  linarith

/-- The trace of `H⁺` equals the Laplace–Beltrami operator `laplaceBeltrami I f x`. -/
@[simp, grind =]
theorem trace_kahlerHessianPos {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (f : M → ℝ) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (kahlerHessianPos J f x).toLinearMap =
      laplaceBeltrami I f x := by
  have h := congrArg (LinearMap.trace ℝ (TangentSpace I x))
    (congrArg ContinuousLinearMap.toLinearMap (kahlerHessianPos_add_kahlerHessianNeg J f x))
  rw [ContinuousLinearMap.toLinearMap_add, map_add, trace_kahlerHessianNeg hJ, add_zero] at h
  rw [laplaceBeltrami_def, divergence_def]
  exact h

private lemma contMDiff_kahlerHessianAux [T2Space M] (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ε : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        ((1 / 2 : ℝ) • (leviCivitaConnection I M (mgradient I f) x +
          ε • (J.toEndomorphism x).comp
            ((leviCivitaConnection I M (mgradient I f) x).comp (J.toEndomorphism x))))) := by
  rw [contMDiff_hom_iff (I := I) (V := fun y : M ↦ TangentSpace I y)
    (W := fun y : M ↦ TangentSpace I y)]
  intro s hs
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hJ := J.toEndomorphism.contMDiff
  have h1 : CMDiff ∞ (T% (fun x ↦ leviCivitaConnection I M (mgradient I f) x (s x))) :=
    (leviCivitaConnection I M).contMDiff_apply hs hG
  have h2 : CMDiff ∞ (T% (fun x ↦ J x (leviCivitaConnection I M (mgradient I f) x (J x (s x))))) :=
    hJ.clm_bundle_apply ((leviCivitaConnection I M).contMDiff_apply (hJ.clm_bundle_apply hs) hG)
  have h2' := (contMDiff_const (c := ε)).smul_section h2
  exact (contMDiff_const (c := (1 / 2 : ℝ))).smul_section (h1.add_section h2')

/-- Smoothness of `kahlerHessianPos J f` as a section of `End(TM)` for smooth `f`. -/
theorem contMDiff_kahlerHessianPos [T2Space M] (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (kahlerHessianPos J f x)) := by
  simpa only [kahlerHessianPos_def, sub_eq_add_neg, neg_one_smul] using
    contMDiff_kahlerHessianAux J hf (-1)

/-- Smoothness of `kahlerHessianNeg J f` as a section of `End(TM)` for smooth `f`. -/
theorem contMDiff_kahlerHessianNeg [T2Space M] (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (kahlerHessianNeg J f x)) := by
  simpa only [kahlerHessianNeg_def, one_smul] using contMDiff_kahlerHessianAux J hf 1

/-- Smoothness of the `(1, 1)`-Hessian gradient vector field `x ↦ H⁺ x (∇ f x)`. -/
theorem contMDiff_kahlerHessianPos_mgradient [T2Space M] (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (fun x ↦ kahlerHessianPos J f x (mgradient I f x))) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (contMDiff_kahlerHessianPos J hf).clm_bundle_apply (contMDiff_mgradient hf)

/-- Smoothness of the `(2, 0) + (0, 2)`-Hessian gradient vector field `x ↦ H⁻ x (∇ f x)`. -/
theorem contMDiff_kahlerHessianNeg_mgradient [T2Space M] (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (fun x ↦ kahlerHessianNeg J f x (mgradient I f x))) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (contMDiff_kahlerHessianNeg J hf).clm_bundle_apply (contMDiff_mgradient hf)

/-- Smoothness of `x ↦ (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2` for smooth `f`. -/
theorem contMDiff_sq_hilbertSchmidtNorm_kahlerHessianPos [T2Space M]
    (J : SmoothAlmostComplexStructure I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      let _ : CompleteSpace (TangentSpace I x) :=
        FiniteDimensional.completeSpace ℝ (TangentSpace I x)
      (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2) :=
  contMDiff_sq_hilbertSchmidtNorm (contMDiff_kahlerHessianPos J hf)

/-- Smoothness of `x ↦ (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2` for smooth `f`. -/
theorem contMDiff_sq_hilbertSchmidtNorm_kahlerHessianNeg [T2Space M]
    (J : SmoothAlmostComplexStructure I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      let _ : CompleteSpace (TangentSpace I x) :=
        FiniteDimensional.completeSpace ℝ (TangentSpace I x)
      (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2) :=
  contMDiff_sq_hilbertSchmidtNorm (contMDiff_kahlerHessianNeg J hf)

end KahlerHessianSplit

/-! ### Part 3: Fundamental Kähler vector-field and Ricci divergence identities -/

section KahlerRicciDivergence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem leviCivita_apply_J {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {W : Π y : M, TangentSpace I y} {x : M}
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ J y (W y)) x v = J x (leviCivitaConnection I M W x v) := by
  have h0 := hK.leviCivita_hom_eq_zero x v (W x)
  rw [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M)
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)) hW v] at h0
  exact sub_eq_zero.mp h0

private theorem curvatureTensor_apply_J {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (J x w) =
      J x ((leviCivitaConnection I M).curvatureTensor x u v w) := by
  let cov := leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hJW : CMDiff ∞ (T% (fun y ↦ J y (W y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hW
  have hcovW {A : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) :
      CMDiff ∞ (T% (fun y ↦ cov W y (A y))) :=
    cov.contMDiff_apply hA hW
  have hcovJW (A : Π y : M, TangentSpace I y) :
      (fun y ↦ cov (fun z ↦ J z (W z)) y (A y)) = fun y ↦ J y (cov W y (A y)) :=
    funext fun y ↦ leviCivita_apply_J hK (hW.mdifferentiableAt (by simp)) (A y)
  rw [cov.curvatureTensor_apply x hU hV hJW, cov.curvatureTensor_apply x hU hV hW,
    curvatureOperator_apply, curvatureOperator_apply, hcovJW V, hcovJW U,
    leviCivita_apply_J hK ((hcovW hV).mdifferentiableAt (by simp)),
    leviCivita_apply_J hK ((hcovW hU).mdifferentiableAt (by simp)),
    leviCivita_apply_J hK (hW.mdifferentiableAt (by simp))]
  change _ = J.toEndomorphism x _; simp only [map_sub]; rfl

private theorem ricciTensor_J_J {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (J x u) (J x v) =
      (leviCivitaConnection I M).ricciTensor x u v := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bJ := b.map (fiberLinearIsometryEquiv hK.isRiemannianHermitian x)
  rw [cov.ricciTensor_eq_sum_inner x bJ (J x u) (J x v), cov.ricciTensor_eq_sum_inner x b u v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show bJ i = J x (b i) from rfl, curvatureTensor_apply_J hK,
    hK.isRiemannianHermitian.inner_apply, real_inner_comm _ (b i),
    hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion,
    curvatureTensor_apply_J hK, hK.isRiemannianHermitian.inner_apply,
    hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion, real_inner_comm]

omit [T2Space M] in
/-- On a Kähler manifold, the `J`-rotated gradient `x ↦ J x (mgradient I f x)` of any `C²` function
is divergence-free: `div(J ∇f) = 0`. -/
theorem divergence_J_mgradient_eq_zero {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    divergence I (fun y ↦ J y (mgradient I f y)) x = 0 := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hG : MDiffAt (T% (mgradient I f)) x :=
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])).mdifferentiableAt one_ne_zero
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [divergence_eq_sum_inner I _ x b]
  have hsum : ∑ i, ⟪leviCivitaConnection I M (fun y ↦ J y (mgradient I f y)) x (b i), b i⟫ =
      -∑ i, ⟪leviCivitaConnection I M (mgradient I f) x (b i), J x (b i)⟫ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [leviCivita_apply_J hK hG, hK.isRiemannianHermitian.inner_apply_left]
  let bJ := b.map (fiberLinearIsometryEquiv hK.isRiemannianHermitian x)
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪leviCivitaConnection I M (mgradient I f) x u, J x v⟫)
      (fun _ _ _ ↦ by rw [map_add, inner_add_left])
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun a u v ↦ by
        change ⟪_, J.toEndomorphism x (u + v)⟫ = _; rw [map_add, inner_add_right])
      (fun c a v ↦ by
        change ⟪_, J.toEndomorphism x (c • v)⟫ = _
        rw [map_smul, real_inner_smul_right, smul_eq_mul])
  have h1 := TauCeti.bilinFormTrace_eq_sum B b
  have h2 := TauCeti.bilinFormTrace_eq_sum B bJ
  have h3 : (∑ i, B (bJ i) (bJ i)) = -∑ i, B (b i) (b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪leviCivitaConnection I M (mgradient I f) x (J x (b i)), J x (J x (b i))⟫ =
      -⟪leviCivitaConnection I M (mgradient I f) x (b i), J x (b i)⟫
    rw [J.apply_apply, inner_neg_right, ← hessian_def, hessian_symm x hf.contMDiffAt, hessian_def]
  change _ = (0 : ℝ)
  have hB : ∑ i, B (b i) (b i) = 0 := by linarith
  linarith [show ∑ i, ⟪leviCivitaConnection I M (mgradient I f) x (b i), J x (b i)⟫ =
    ∑ i, B (b i) (b i) from rfl]

omit [T2Space M] in
/-- Commutator identity for `X = ∇f` and `JX`:
`∇_X (JX) - ∇_{JX} X = (2 : ℝ) • J (H⁻ X)`. -/
theorem covDeriv_mgradient_J_sub {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    leviCivitaConnection I M (fun y ↦ J y (mgradient I f y)) x (mgradient I f x) -
        leviCivitaConnection I M (mgradient I f) x (J x (mgradient I f x)) =
      (2 : ℝ) • J x (kahlerHessianNeg J f x (mgradient I f x)) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hG : MDiffAt (T% (mgradient I f)) x :=
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])).mdifferentiableAt one_ne_zero
  have hJw (a : TangentSpace I x) : J x a = J.toEndomorphism x a := rfl
  rw [leviCivita_apply_J hK hG, kahlerHessianNeg_apply]
  simp only [hJw, map_smul, map_add, J.apply_apply]
  module

private def skewHessianForm (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  ContinuousLinearMap.flip
    (((innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ).comp
      (leviCivitaConnection I M (mgradient I f) y)).flip.comp (J.toEndomorphism y))

omit [T2Space M] in
private theorem skewHessianForm_apply (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (y : M)
    (u w : TangentSpace I y) :
    skewHessianForm J f y u w = ⟪leviCivitaConnection I M (mgradient I f) y u, J y w⟫ :=
  (rfl)

omit [T2Space M] in
private theorem mdifferentiableAt_skewHessianForm_apply (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} {σ τ : Π y : M, TangentSpace I y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ skewHessianForm J f y (σ y) (τ y)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (leviCivitaConnection I M (mgradient I f) y))
      Set.univ :=
    (inferInstance : ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞).contMDiff.contMDiff
      hG.contMDiffOn
  have hGσ : MDiffAt (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y (σ y))) x :=
    ((hhom.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply hσ
  have hJτ : MDiffAt (T% (fun y ↦ J y (τ y))) x := J.mdifferentiableAt_apply hτ
  exact mdifferentiableAt_inner hGσ hJτ

private theorem trace_secondCovDeriv_skewHessianForm_eq_zero {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    ∑ i, ⟪(leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
        (mgradient I f) x w (b i), J x (b i)⟫ = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hb_zero : (fun y ↦ TauCeti.bilinFormTrace
      (ContinuousLinearMap.toLinearMap₁₂ (skewHessianForm J f y))) = fun _ ↦ 0 := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    let byJ := by_.map (fiberLinearIsometryEquiv hK.isRiemannianHermitian y)
    have ht1 := TauCeti.bilinFormTrace_eq_sum
      (ContinuousLinearMap.toLinearMap₁₂ (skewHessianForm J f y)) by_
    have ht2 := TauCeti.bilinFormTrace_eq_sum
      (ContinuousLinearMap.toLinearMap₁₂ (skewHessianForm J f y)) byJ
    have ht3 : (∑ i, (ContinuousLinearMap.toLinearMap₁₂ (skewHessianForm J f y))
        (byJ i) (byJ i)) =
        -∑ i, (ContinuousLinearMap.toLinearMap₁₂ (skewHessianForm J f y)) (by_ i) (by_ i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪leviCivitaConnection I M (mgradient I f) y (J y (by_ i)), J y (J y (by_ i))⟫ =
        -⟪leviCivitaConnection I M (mgradient I f) y (by_ i), J y (by_ i)⟫
      rw [J.apply_apply, inner_neg_right, ← hessian_def,
        hessian_symm y (hf.of_le (by simp)).contMDiffAt, hessian_def]
    linarith
  have htr := hcov.mvfderiv_bilinFormTrace
    (fun _ _ hσ hτ ↦ mdifferentiableAt_skewHessianForm_apply J hf hσ hτ) b w
  rw [hb_zero, mvfderiv_const, zero_apply] at htr
  have hterm_eq (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).derivBilinearTensor (skewHessianForm J f) x (b i) (b i) w =
        ⟪(leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
          (mgradient I f) x w (b i), J x (b i)⟫ := by
    obtain ⟨V, hV, hVx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hVd : MDiffAt (T% V) x := hV.mdifferentiable (by simp) x
    have hJVd : MDiffAt (T% (fun y ↦ J y (V y))) x :=
      (J.toEndomorphism.contMDiff.clm_bundle_apply hV).mdifferentiable (by simp) x
    rw [← hVx, (leviCivitaConnection I M).derivBilinearTensor_apply
        (fun _ _ hσ hτ ↦ mdifferentiableAt_skewHessianForm_apply J hf hσ hτ) hVd hVd,
      inner_secondCovariantDerivative_mgradient_eq_mvfderiv_hessian hf hV hJVd]
    simp only [skewHessianForm_apply, hessian_def, leviCivita_apply_J hK hVd]
  simp_rw [← hterm_eq]
  exact htr.symm

omit [T2Space M] in
private theorem sum_inner_hessian_J_hessian_eq {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) {f : M → ℝ} {x : M} (hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    (-∑ i, ⟪leviCivitaConnection I M (mgradient I f) x
        (J x (leviCivitaConnection I M (mgradient I f) x (b i))), J x (b i)⟫) =
      (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2 -
        (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2 := by
  dsimp only
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  have hpt (i : ι) :
      -⟪leviCivitaConnection I M (mgradient I f) x
          (J x (leviCivitaConnection I M (mgradient I f) x (b i))), J x (b i)⟫ =
        ‖kahlerHessianNeg J f x (b i)‖ ^ 2 - ‖kahlerHessianPos J f x (b i)‖ ^ 2 := by
    set u := kahlerHessianPos J f x (b i)
    set v := kahlerHessianNeg J f x (b i)
    have hsplit : u + v = leviCivitaConnection I M (mgradient I f) x (b i) :=
      kahlerHessianPos_add_neg J f x (b i)
    have hdiff := kahlerHessianNeg_sub_pos J f x
      (leviCivitaConnection I M (mgradient I f) x (b i))
    have hn_u : ⟪kahlerHessianNeg J f x u, b i⟫ = ⟪u, v⟫ :=
      inner_kahlerHessianNeg_left hJ hf2 u (b i)
    have hn_v : ⟪kahlerHessianNeg J f x v, b i⟫ = ‖v‖ ^ 2 := by
      rw [inner_kahlerHessianNeg_left hJ hf2 v (b i), real_inner_self_eq_norm_sq]
    have hp_u : ⟪kahlerHessianPos J f x u, b i⟫ = ‖u‖ ^ 2 := by
      rw [inner_kahlerHessianPos_left hJ hf2 u (b i), real_inner_self_eq_norm_sq]
    have hp_v : ⟪kahlerHessianPos J f x v, b i⟫ = ⟪u, v⟫ := by
      rw [inner_kahlerHessianPos_left hJ hf2 v (b i), real_inner_comm]
    rw [hJ.inner_apply_right, _root_.neg_neg, ← hdiff, ← hsplit, map_add, map_add,
      inner_sub_left, inner_add_left, inner_add_left, hn_u, hn_v, hp_u, hp_v]
    ring
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ ↦ hpt i,
    Finset.sum_sub_distrib,
    sq_hilbertSchmidtNorm_eq_sum_norm_sq (kahlerHessianNeg J f x) b,
    sq_hilbertSchmidtNorm_eq_sum_norm_sq (kahlerHessianPos J f x) b]

/-- **Kähler Ricci divergence identity**:
`div(J (H (J X))) = Ric_g(X, X) - ‖H⁺‖²_HS + ‖H⁻‖²_HS`. -/
theorem divergence_J_hessian_J_mgradient {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    divergence I
        (fun y ↦ J y (leviCivitaConnection I M (mgradient I f) y (J y (mgradient I f y)))) x =
      (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x) -
        (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2 +
        (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2 := by
  dsimp only
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have ht : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 hLC.torsion
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hJG : CMDiff ∞ (T% (fun y ↦ J y (mgradient I f y))) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply hG
  have hY : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y
      (J y (mgradient I f y)))) :=
    (leviCivitaConnection I M).contMDiff_apply hJG hG
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [divergence_eq_sum_inner I _ x b]
  have hpt_all (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ⟪leviCivitaConnection I M (fun y ↦ J y (leviCivitaConnection I M (mgradient I f) y
          (J y (mgradient I f y)))) x (b i), b i⟫ =
        (-⟪(leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
            (mgradient I f) x (J x (mgradient I f x)) (b i), J x (b i)⟫ +
          ⟪b i, (leviCivitaConnection I M).curvatureTensor x (b i) (J x (mgradient I f x))
            (J x (mgradient I f x))⟫) -
          ⟪leviCivitaConnection I M (mgradient I f) x
            (J x (leviCivitaConnection I M (mgradient I f) x (b i))), J x (b i)⟫ := by
    have h2 := (leviCivitaConnection I M).secondCovariantDerivative_apply
      (leviCivitaConnection I M) hG x hJG (b i)
    have hR := (leviCivitaConnection I M).secondCovariantDerivative_sub_swap_of_isTorsionFree
      (leviCivitaConnection I M) ht hG x (b i) (J x (mgradient I f x))
    have hcurv : -⟪(leviCivitaConnection I M).curvatureTensor x (b i)
          (J x (mgradient I f x)) (mgradient I f x), J x (b i)⟫ =
        ⟪b i, (leviCivitaConnection I M).curvatureTensor x (b i) (J x (mgradient I f x))
          (J x (mgradient I f x))⟫ := by
      rw [curvatureTensor_apply_J hK, ← hK.isRiemannianHermitian.inner_apply_left,
        real_inner_comm]
    rw [leviCivita_apply_J hK ((hY x).mdifferentiableAt (by simp)) (b i),
      hK.isRiemannianHermitian.inner_apply_left, eq_add_of_sub_eq h2.symm,
      leviCivita_apply_J hK ((hG x).mdifferentiableAt (by simp)) (b i), inner_add_left,
      eq_add_of_sub_eq hR, inner_add_left]
    linarith
  rw [Finset.sum_congr rfl fun i _ ↦ hpt_all i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, trace_secondCovDeriv_skewHessianForm_eq_zero hK hf x b,
    ← (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b, ricciTensor_J_J hK]
  have hq := sum_inner_hessian_J_hessian_eq hK.isRiemannianHermitian
    (hf.of_le (by simp)).contMDiffAt b
  dsimp only at hq
  linarith

/-- **Riemannian Hessian divergence identity** (pointwise Bochner form):
`div(H X) = Ric_g(X, X) + ‖H‖²_HS + ⟪X, ∇(Δ_g f)⟫`. -/
theorem divergence_hessian_mgradient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y)) x =
      (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x) +
        (leviCivitaConnection I M (mgradient I f) x).hilbertSchmidtNorm ^ 2 +
        ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫ := by
  dsimp only
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  -- Identify `(1 / 2) • ∇(‖X‖²) = H X`.
  have hgrad_sq : mgradient I (fun y ↦ ‖mgradient I f y‖ ^ 2) =
      (2 : ℝ) • fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y) := by
    funext y
    refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
    have hfun : (fun z ↦ ‖mgradient I f z‖ ^ 2) = fun z ↦ ⟪mgradient I f z, mgradient I f z⟫ :=
      funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
    have hd := hcov.mvfderiv_inner_eq (extend E v) (hG.mdifferentiable (by simp) y)
      (hG.mdifferentiable (by simp) y)
    simp only [extend_apply_self] at hd
    rw [hfun, hd, Pi.smul_apply, real_inner_smul_left, ← hessian_def,
      hessian_symm y (hf.of_le (by simp)).contMDiffAt, hessian_def,
      real_inner_comm (mgradient I f y)]
    ring
  have hHX : MDiffAt (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y
      (mgradient I f y))) x :=
    ((leviCivitaConnection I M).contMDiff_apply hG hG).mdifferentiableAt (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hboch := laplaceBeltrami_norm_sq_mgradient hf x b
  rw [laplaceBeltrami_def, hgrad_sq, divergence_smul I 2 _ x hHX] at hboch
  have hhs : (leviCivitaConnection I M (mgradient I f) x).hilbertSchmidtNorm ^ 2 =
      ∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_sum_inner_sq _ b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hessian_def]
  have hinner_lap : mvfderiv I (laplaceBeltrami I f) x (mgradient I f x) =
      ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫ := by
    rw [real_inner_comm, inner_mgradient]
  linarith

end KahlerRicciDivergence

/-! ### Part 4: The three fundamental Kähler divergence identities and integral corollaries -/

section KahlerDivergenceIdentities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Fundamental Kähler Divergence Identity 1** (`(1, 1)`-Hessian divergence identity):
`div(H⁺ X) = ‖H⁺‖²_HS + (1 / 2) * ⟪X, ∇(Δ_g f)⟫`. -/
theorem divergence_kahlerHessianPos_mgradient {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    divergence I (fun y ↦ kahlerHessianPos J f y (mgradient I f y)) x =
      (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2 +
        (1 / 2 : ℝ) * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫ := by
  dsimp only
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hJ := J.toEndomorphism.contMDiff
  let U₁ : Π y : M, TangentSpace I y :=
    fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y)
  let U₂ : Π y : M, TangentSpace I y :=
    fun y ↦ J y (leviCivitaConnection I M (mgradient I f) y (J y (mgradient I f y)))
  have hc₁ : CMDiff ∞ (T% U₁) := (leviCivitaConnection I M).contMDiff_apply hG hG
  have hc₂ : CMDiff ∞ (T% U₂) :=
    hJ.clm_bundle_apply ((leviCivitaConnection I M).contMDiff_apply
      (hJ.clm_bundle_apply hG) hG)
  have hcneg₂ : CMDiff ∞ (T% ((-1 : ℝ) • U₂)) := contMDiff_const.smul_section hc₂
  have hcsum : CMDiff ∞ (T% (U₁ + (-1 : ℝ) • U₂)) := hc₁.add_section hcneg₂
  have hfn : (fun y ↦ kahlerHessianPos J f y (mgradient I f y)) =
      (1 / 2 : ℝ) • (U₁ + (-1 : ℝ) • U₂) := by
    funext y; simp [kahlerHessianPos_apply, U₁, U₂, sub_eq_add_neg]
  rw [hfn, divergence_smul I (1 / 2) _ x (hcsum.mdifferentiableAt (by simp)),
    divergence_add I U₁ ((-1 : ℝ) • U₂) x (hc₁.mdifferentiableAt (by simp))
      (hcneg₂.mdifferentiableAt (by simp)),
    divergence_smul I (-1) U₂ x (hc₂.mdifferentiableAt (by simp)),
    divergence_hessian_mgradient hf x, divergence_J_hessian_J_mgradient hK hf x,
    sq_hilbertSchmidtNorm_hessian_eq_add hK.isRiemannianHermitian f x]
  ring

/-- Companion `(2, 0) + (0, 2)`-Hessian divergence identity:
`div(H⁻ X) = Ric_g(X, X) + ‖H⁻‖²_HS + (1 / 2) * ⟪X, ∇(Δ_g f)⟫`. -/
theorem divergence_kahlerHessianNeg_mgradient {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
    divergence I (fun y ↦ kahlerHessianNeg J f y (mgradient I f y)) x =
      (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x) +
        (kahlerHessianNeg J f x).hilbertSchmidtNorm ^ 2 +
        (1 / 2 : ℝ) * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫ := by
  dsimp only
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  have hsum : (fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y)) =
      (fun y ↦ kahlerHessianPos J f y (mgradient I f y)) +
        fun y ↦ kahlerHessianNeg J f y (mgradient I f y) :=
    funext fun y ↦ (kahlerHessianPos_add_neg J f y (mgradient I f y)).symm
  have hd := divergence_hessian_mgradient hf x
  dsimp only at hd
  rw [hsum, divergence_add I _ _ x
      ((contMDiff_kahlerHessianPos_mgradient J hf).mdifferentiableAt (by simp))
      ((contMDiff_kahlerHessianNeg_mgradient J hf).mdifferentiableAt (by simp)),
    divergence_kahlerHessianPos_mgradient hK hf x,
    sq_hilbertSchmidtNorm_hessian_eq_add hK.isRiemannianHermitian f x] at hd
  linarith

omit [T2Space M] in
/-- The holomorphic-sectional-curvature divergence vector field `W_f`:
`hscDivergenceField J f x = ⟪H (JX), JX⟫ • X - ⟪H X, JX⟫ • JX`. -/
def hscDivergenceField (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    TangentSpace I x :=
  let X := mgradient I f x
  let H := leviCivitaConnection I M (mgradient I f) x
  ⟪H (J x X), J x X⟫ • X - ⟪H X, J x X⟫ • J x X

omit [T2Space M] in
/-- Definitional expansion of `hscDivergenceField`. -/
theorem hscDivergenceField_def (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    hscDivergenceField J f x =
      let X := mgradient I f x
      let H := leviCivitaConnection I M (mgradient I f) x
      ⟪H (J x X), J x X⟫ • X - ⟪H X, J x X⟫ • J x X :=
  (rfl)

omit [T2Space M] in
@[simp, grind =]
theorem hscDivergenceField_apply (J : SmoothAlmostComplexStructure I M) (f : M → ℝ) (x : M) :
    hscDivergenceField J f x =
      ⟪leviCivitaConnection I M (mgradient I f) x (J x (mgradient I f x)),
          J x (mgradient I f x)⟫ • mgradient I f x -
        ⟪leviCivitaConnection I M (mgradient I f) x (mgradient I f x),
          J x (mgradient I f x)⟫ • J x (mgradient I f x) :=
  (rfl)

omit [T2Space M] in
/-- Decomposition of `hscDivergenceField` in terms of `H⁺` and `H⁻`:
`hscDivergenceField J f x = ⟪H⁺ X - H⁻ X, X⟫ • X - ⟪H⁻ X, JX⟫ • JX`. -/
theorem hscDivergenceField_eq {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    hscDivergenceField J f x =
      ⟪kahlerHessianPos J f x (mgradient I f x) - kahlerHessianNeg J f x (mgradient I f x),
          mgradient I f x⟫ • mgradient I f x -
        ⟪kahlerHessianNeg J f x (mgradient I f x), J x (mgradient I f x)⟫ •
          J x (mgradient I f x) := by
  have h1 : ⟪leviCivitaConnection I M (mgradient I f) x (J x (mgradient I f x)),
      J x (mgradient I f x)⟫ =
      ⟪kahlerHessianPos J f x (mgradient I f x) - kahlerHessianNeg J f x (mgradient I f x),
        mgradient I f x⟫ := by
    rw [hJ.inner_apply_right, ← kahlerHessianNeg_sub_pos J f x (mgradient I f x),
      ← inner_neg_left, neg_sub]
  have hp : ⟪kahlerHessianPos J f x (mgradient I f x), J x (mgradient I f x)⟫ = 0 := by
    have hs : ⟪kahlerHessianPos J f x (mgradient I f x), J x (mgradient I f x)⟫ =
        -⟪kahlerHessianPos J f x (mgradient I f x), J x (mgradient I f x)⟫ := by
      calc ⟪kahlerHessianPos J f x (mgradient I f x), J x (mgradient I f x)⟫
          = ⟪mgradient I f x, kahlerHessianPos J f x (J x (mgradient I f x))⟫ :=
            inner_kahlerHessianPos_left hJ hf _ _
        _ = ⟪mgradient I f x, J x (kahlerHessianPos J f x (mgradient I f x))⟫ := by
            rw [kahlerHessianPos_comp_J]
        _ = -⟪kahlerHessianPos J f x (mgradient I f x), J x (mgradient I f x)⟫ := by
            rw [hJ.inner_apply_right, real_inner_comm]
    linarith
  have h2 : ⟪leviCivitaConnection I M (mgradient I f) x (mgradient I f x),
      J x (mgradient I f x)⟫ =
      ⟪kahlerHessianNeg J f x (mgradient I f x), J x (mgradient I f x)⟫ := by
    rw [← kahlerHessianPos_add_neg J f x (mgradient I f x), inner_add_left, hp, zero_add]
  rw [hscDivergenceField_apply, h1, h2]

omit [T2Space M] in
/-- Smoothness of `hscDivergenceField J f` for smooth `f`. -/
theorem contMDiff_hscDivergenceField (J : SmoothAlmostComplexStructure I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (hscDivergenceField J f)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hJG : CMDiff ∞ (T% (fun y ↦ J y (mgradient I f y))) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply hG
  have hHJG : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y
      (J y (mgradient I f y)))) :=
    (leviCivitaConnection I M).contMDiff_apply hJG hG
  have hHG : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y
      (mgradient I f y))) :=
    (leviCivitaConnection I M).contMDiff_apply hG hG
  have ha : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪leviCivitaConnection I M (mgradient I f) y
      (J y (mgradient I f y)), J y (mgradient I f y)⟫) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hHJG hJG
  have hb : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪leviCivitaConnection I M (mgradient I f) y
      (mgradient I f y), J y (mgradient I f y)⟫) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hHG hJG
  exact (ha.smul_section hG).sub_section (hb.smul_section hJG)

/-- **Fundamental Kähler Divergence Identity 2** (holomorphic sectional curvature divergence
identity):
`div(W_f) = -⟪R(X, JX)(JX), X⟫ + (Δ_g f) * ⟪H⁺ X - H⁻ X, X⟫ + 2 * ‖H⁺ X‖² - 4 * ‖H⁻ X‖² +
2 * ⟪H⁻ X, H⁺ X⟫`. -/
theorem divergence_hscDivergenceField {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let X := mgradient I f x
    let Hpos := kahlerHessianPos J f x X
    let Hneg := kahlerHessianNeg J f x X
    divergence I (hscDivergenceField J f) x =
      -⟪(leviCivitaConnection I M).curvatureTensor x X (J x X) (J x X), X⟫ +
        laplaceBeltrami I f x * ⟪Hpos - Hneg, X⟫ +
        2 * ‖Hpos‖ ^ 2 - 4 * ‖Hneg‖ ^ 2 + 2 * ⟪Hneg, Hpos⟫ := by
  dsimp only
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hcov := hLC.isMetricCompatible
  have hJ := hK.isRiemannianHermitian
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hJG : CMDiff ∞ (T% (fun y ↦ J y (mgradient I f y))) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply hG
  have hHJG : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y
      (J y (mgradient I f y)))) :=
    (leviCivitaConnection I M).contMDiff_apply hJG hG
  have hHG : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y
      (mgradient I f y))) :=
    (leviCivitaConnection I M).contMDiff_apply hG hG
  set a : M → ℝ := fun y ↦
    ⟪leviCivitaConnection I M (mgradient I f) y (J y (mgradient I f y)), J y (mgradient I f y)⟫
  set b : M → ℝ := fun y ↦
    ⟪leviCivitaConnection I M (mgradient I f) y (mgradient I f y), J y (mgradient I f y)⟫
  have ha : ContMDiff I 𝓘(ℝ) ∞ a :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hHJG hJG
  have hb : ContMDiff I 𝓘(ℝ) ∞ b :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hHG hJG
  let V₁ : Π y : M, TangentSpace I y := a • mgradient I f
  let V₂ : Π y : M, TangentSpace I y := b • fun y ↦ J y (mgradient I f y)
  have hc₁ : CMDiff ∞ (T% V₁) := ha.smul_section hG
  have hc₂ : CMDiff ∞ (T% V₂) := hb.smul_section hJG
  have hcneg₂ : CMDiff ∞ (T% ((-1 : ℝ) • V₂)) := contMDiff_const.smul_section hc₂
  have hW_eq : hscDivergenceField J f = V₁ + (-1 : ℝ) • V₂ := by
    funext y; simp [hscDivergenceField_apply, V₁, V₂, a, b, sub_eq_add_neg]
  rw [hW_eq, divergence_add I V₁ ((-1 : ℝ) • V₂) x
      (hc₁.mdifferentiableAt (by simp)) (hcneg₂.mdifferentiableAt (by simp)),
    divergence_smul I (-1) V₂ x (hc₂.mdifferentiableAt (by simp)),
    divergence_smul_function I a (mgradient I f) x
      (ha.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp)),
    divergence_smul_function I b (fun y ↦ J y (mgradient I f y)) x
      (hb.mdifferentiableAt (by simp)) (hJG.mdifferentiableAt (by simp)),
    ← laplaceBeltrami_def, divergence_J_mgradient_eq_zero hK hf2 x]
  have hda := hcov.mvfderiv_inner_eq (x := x) (mgradient I f)
    ((hHJG x).mdifferentiableAt (by simp)) ((hJG x).mdifferentiableAt (by simp))
  have hdb := hcov.mvfderiv_inner_eq (x := x) (fun y ↦ J y (mgradient I f y))
    ((hHG x).mdifferentiableAt (by simp)) ((hJG x).mdifferentiableAt (by simp))
  have hcurv : leviCivitaConnection I M
        (fun y ↦ leviCivitaConnection I M (mgradient I f) y (J y (mgradient I f y))) x
        (mgradient I f x) -
      leviCivitaConnection I M
        (fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y)) x
        (J x (mgradient I f x)) =
      (leviCivitaConnection I M).curvatureTensor x (mgradient I f x) (J x (mgradient I f x))
          (mgradient I f x) +
        leviCivitaConnection I M (mgradient I f) x
          ((2 : ℝ) • J x (kahlerHessianNeg J f x (mgradient I f x))) := by
    have hR := (leviCivitaConnection I M).curvatureTensor_apply x hG hJG hG
    rw [curvatureOperator_apply] at hR
    have hbr : mlieBracket I (mgradient I f) (fun y ↦ J y (mgradient I f y)) x =
        (2 : ℝ) • J x (kahlerHessianNeg J f x (mgradient I f x)) := by
      rw [← (leviCivitaConnection I M).torsion_eq_zero_iff.mp hLC.torsion
          ((hG x).mdifferentiableAt (by simp)) ((hJG x).mdifferentiableAt (by simp))]
      exact covDeriv_mgradient_J_sub hK hf2 x
    rw [hbr] at hR
    exact eq_add_of_sub_eq hR.symm
  have hR_pair :
      ⟪(leviCivitaConnection I M).curvatureTensor x (mgradient I f x) (J x (mgradient I f x))
          (mgradient I f x), J x (mgradient I f x)⟫ =
        -⟪(leviCivitaConnection I M).curvatureTensor x (mgradient I f x) (J x (mgradient I f x))
            (J x (mgradient I f x)), mgradient I f x⟫ := by
    rw [hcov.inner_curvatureTensor_eq_neg x, real_inner_comm]
  have hbr_pair :
      ⟪leviCivitaConnection I M (mgradient I f) x
          ((2 : ℝ) • J x (kahlerHessianNeg J f x (mgradient I f x))), J x (mgradient I f x)⟫ =
        2 * ⟪kahlerHessianNeg J f x (mgradient I f x),
            kahlerHessianPos J f x (mgradient I f x)⟫ -
          2 * ‖kahlerHessianNeg J f x (mgradient I f x)‖ ^ 2 := by
    have hdiff := kahlerHessianNeg_sub_pos J f x (kahlerHessianNeg J f x (mgradient I f x))
    rw [map_smul, real_inner_smul_left, hJ.inner_apply_right, ← hdiff,
      inner_sub_left, inner_kahlerHessianNeg_left hJ hf2.contMDiffAt,
      inner_kahlerHessianPos_left hJ hf2.contMDiffAt, real_inner_self_eq_norm_sq]
    ring
  have hrem :
      ⟪leviCivitaConnection I M (mgradient I f) x (J x (mgradient I f x)),
          leviCivitaConnection I M (fun y ↦ J y (mgradient I f y)) x (mgradient I f x)⟫ -
        ⟪leviCivitaConnection I M (mgradient I f) x (mgradient I f x),
          leviCivitaConnection I M (fun y ↦ J y (mgradient I f y)) x (J x (mgradient I f x))⟫ =
        2 * ‖kahlerHessianPos J f x (mgradient I f x)‖ ^ 2 -
          2 * ‖kahlerHessianNeg J f x (mgradient I f x)‖ ^ 2 := by
    set u := kahlerHessianPos J f x (mgradient I f x)
    set v := kahlerHessianNeg J f x (mgradient I f x)
    have hsplit : u + v = leviCivitaConnection I M (mgradient I f) x (mgradient I f x) :=
      kahlerHessianPos_add_neg J f x (mgradient I f x)
    have hdiff : v - u = J x (leviCivitaConnection I M (mgradient I f) x (J x (mgradient I f x))) :=
      kahlerHessianNeg_sub_pos J f x (mgradient I f x)
    rw [leviCivita_apply_J hK ((hG x).mdifferentiableAt (by simp)) (mgradient I f x),
      leviCivita_apply_J hK ((hG x).mdifferentiableAt (by simp)) (J x (mgradient I f x)),
      hJ.inner_apply_right, ← hdiff, ← hsplit,
      inner_sub_left, inner_add_right, inner_add_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have ha_eq : a x =
      ⟪kahlerHessianPos J f x (mgradient I f x) - kahlerHessianNeg J f x (mgradient I f x),
        mgradient I f x⟫ := by
    dsimp [a]
    rw [hJ.inner_apply_right, ← kahlerHessianNeg_sub_pos J f x (mgradient I f x),
      ← inner_neg_left, neg_sub]
  have hcomb : mvfderiv I a x (mgradient I f x) - mvfderiv I b x (J x (mgradient I f x)) =
      ⟪leviCivitaConnection I M
            (fun y ↦ leviCivitaConnection I M (mgradient I f) y (J y (mgradient I f y))) x
            (mgradient I f x) -
          leviCivitaConnection I M
            (fun y ↦ leviCivitaConnection I M (mgradient I f) y (mgradient I f y)) x
            (J x (mgradient I f x)),
        J x (mgradient I f x)⟫ +
        (⟪leviCivitaConnection I M (mgradient I f) x (J x (mgradient I f x)),
            leviCivitaConnection I M (fun y ↦ J y (mgradient I f y)) x (mgradient I f x)⟫ -
          ⟪leviCivitaConnection I M (mgradient I f) x (mgradient I f x),
            leviCivitaConnection I M (fun y ↦ J y (mgradient I f y)) x
              (J x (mgradient I f x))⟫) := by
    dsimp [a, b]
    rw [hda, hdb, inner_sub_left]
    ring
  rw [hcurv, inner_add_left, hR_pair, hbr_pair, hrem] at hcomb
  rw [ha_eq]
  linarith

omit [T2Space M] in
/-- **Fundamental Kähler Divergence Identity 3** (weighted gradient divergence identity):
`div((‖X‖² * f) • X) = 2 * f * ⟪H X, X⟫ + ‖X‖⁴ + ‖X‖² * f * Δ_g f`. -/
theorem divergence_norm_sq_mul_mgradient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let X := mgradient I f x
    divergence I (fun y ↦ (‖mgradient I f y‖ ^ 2 * f y) • mgradient I f y) x =
      2 * f x * ⟪leviCivitaConnection I M (mgradient I f) x X, X⟫ +
        ‖X‖ ^ 4 + ‖X‖ ^ 2 * f x * laplaceBeltrami I f x := by
  dsimp only
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I f y‖ ^ 2) := by
    have hfun : (fun y ↦ ‖mgradient I f y‖ ^ 2) = fun y ↦ ⟪mgradient I f y, mgradient I f y⟫ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    rw [hfun]
    exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hG hG
  have hprod : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖mgradient I f y‖ ^ 2 * f y) x :=
    ((hsq.mul hf) x).mdifferentiableAt (by simp)
  rw [show (fun y ↦ (‖mgradient I f y‖ ^ 2 * f y) • mgradient I f y) =
      (fun y ↦ ‖mgradient I f y‖ ^ 2 * f y) • mgradient I f from rfl,
    divergence_smul_function I _ (mgradient I f) x hprod ((hG x).mdifferentiableAt (by simp)),
    ← laplaceBeltrami_def]
  have hd_prod : mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2 * f y) x (mgradient I f x) =
      mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2) x (mgradient I f x) * f x +
        ‖mgradient I f x‖ ^ 2 * mvfderiv I f x (mgradient I f x) := by
    rw [show (fun y ↦ ‖mgradient I f y‖ ^ 2 * f y) =
      (fun y ↦ ‖mgradient I f y‖ ^ 2) * f from rfl,
      mvfderiv_mul ((hsq x).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hd_sq : mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2) x (mgradient I f x) =
      2 * ⟪leviCivitaConnection I M (mgradient I f) x (mgradient I f x), mgradient I f x⟫ := by
    have hfun : (fun y ↦ ‖mgradient I f y‖ ^ 2) = fun y ↦ ⟪mgradient I f y, mgradient I f y⟫ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    have hsym := real_inner_comm (mgradient I f x)
      (leviCivitaConnection I M (mgradient I f) x (mgradient I f x))
    rw [hfun, hcov.mvfderiv_inner_eq (x := x) (mgradient I f)
      ((hG x).mdifferentiableAt (by simp)) ((hG x).mdifferentiableAt (by simp))]
    linarith
  have hd_f : mvfderiv I f x (mgradient I f x) = ‖mgradient I f x‖ ^ 2 := by
    rw [← inner_mgradient, real_inner_self_eq_norm_sq]
  rw [hd_prod, hd_sq, hd_f]
  ring

section ClosedIntegralIdentities

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)

/-- On a closed Kähler manifold, integrating Identity 1 gives the global `L²` identity
`∫ ‖H⁺‖²_HS dV = (1 / 2) * ∫ (Δ_g f)² dV`. -/
theorem integral_hilbertSchmidtNormSq_kahlerHessianPos_eq {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∫ x, (let _ : CompleteSpace (TangentSpace I x) :=
        FiniteDimensional.completeSpace ℝ (TangentSpace I x)
      (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2) ∂riemannianVolume I M =
      (1 / 2 : ℝ) * ∫ x, laplaceBeltrami I f x ^ 2 ∂riemannianVolume I M := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hdiv0 := integral_divergence_eq_zero
    ((contMDiff_kahlerHessianPos_mgradient J hf).of_le (by simp))
    (HasCompactSupport.of_compactSpace _)
  have hL : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I f) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hf
  have hhs_cont := (contMDiff_sq_hilbertSchmidtNorm_kahlerHessianPos J hf).continuous
  have hhs_int : Integrable (fun x ↦
      let _ : CompleteSpace (TangentSpace I x) :=
        FiniteDimensional.completeSpace ℝ (TangentSpace I x)
      (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2) (riemannianVolume I M) :=
    hhs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgrad_int : Integrable
      (fun x ↦ ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫) (riemannianVolume I M) :=
    (contMDiff_inner_mgradient (n := ∞) hf hL).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [divergence_kahlerHessianPos_mgradient hK hf] at hdiv0
  rw [integral_add hhs_int (hgrad_int.const_mul (1 / 2 : ℝ)), integral_const_mul] at hdiv0
  have hgreen := integral_mul_laplaceBeltrami (hL.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (hf.of_le (by simp))
  have hcomm : (∫ x, ⟪mgradient I (laplaceBeltrami I f) x, mgradient I f x⟫
      ∂riemannianVolume I M) =
      ∫ x, ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫ ∂riemannianVolume I M :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  simp only [← sq] at hgreen
  linarith

/-- Weighted integral `(1, 1)`-Hessian identity against any smooth scalar weight `p : M → ℝ`:
`∫ p * (‖H⁺‖²_HS + (1 / 2) * ⟪X, ∇(Δ_g f)⟫) dV + ∫ ⟪∇p, H⁺ X⟫ dV = 0`. -/
theorem integral_weighted_kahlerHessianPos {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f p : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ∫ x, p x * ((let _ : CompleteSpace (TangentSpace I x) :=
          FiniteDimensional.completeSpace ℝ (TangentSpace I x)
        (kahlerHessianPos J f x).hilbertSchmidtNorm ^ 2) +
        (1 / 2 : ℝ) * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫)
      ∂riemannianVolume I M +
      ∫ x, ⟪mgradient I p x, kahlerHessianPos J f x (mgradient I f x)⟫
        ∂riemannianVolume I M = 0 := by
  have hibp := integral_mul_divergence (hp.of_le (by simp)) (HasCompactSupport.of_compactSpace p)
    ((contMDiff_kahlerHessianPos_mgradient J hf).of_le (by simp))
  simp_rw [divergence_kahlerHessianPos_mgradient hK hf, ← inner_mgradient] at hibp
  linarith

/-- Weighted integral holomorphic-sectional-curvature identity against any smooth scalar weight
`p : M → ℝ`. -/
theorem integral_weighted_hscDivergenceField {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {f p : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ∫ x, p x * (-⟪(leviCivitaConnection I M).curvatureTensor x (mgradient I f x)
            (J x (mgradient I f x)) (J x (mgradient I f x)), mgradient I f x⟫ +
          laplaceBeltrami I f x *
            ⟪kahlerHessianPos J f x (mgradient I f x) -
              kahlerHessianNeg J f x (mgradient I f x), mgradient I f x⟫ +
          2 * ‖kahlerHessianPos J f x (mgradient I f x)‖ ^ 2 -
          4 * ‖kahlerHessianNeg J f x (mgradient I f x)‖ ^ 2 +
          2 * ⟪kahlerHessianNeg J f x (mgradient I f x),
            kahlerHessianPos J f x (mgradient I f x)⟫)
      ∂riemannianVolume I M +
      ∫ x, ⟪mgradient I p x, hscDivergenceField J f x⟫ ∂riemannianVolume I M = 0 := by
  have hibp := integral_mul_divergence (hp.of_le (by simp)) (HasCompactSupport.of_compactSpace p)
    ((contMDiff_hscDivergenceField J hf).of_le (by simp))
  simp_rw [divergence_hscDivergenceField hK hf, ← inner_mgradient] at hibp
  linarith

end ClosedIntegralIdentities

end KahlerDivergenceIdentities

/-! ### Part 5: Non-vacuity witnesses (`[Nontrivial]`) on flat `ℂ` -/

section Witnesses

private lemma leviCivita_modelSpace_complex {g : ℂ → ℂ} {dg : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hg : HasFDerivAt g dg z) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    leviCivitaConnection 𝓘(ℝ, ℂ) ℂ (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (g w)) z v =
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (dg (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v)) := by
  have hd : HasFDerivAt (fun w : ℂ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (g w)) dg z := hg
  apply (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).injective
  have hv : v = (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v) := rfl
  rw [hv, leviCivitaConnection_eq_fderiv_model_space hd.differentiableAt, hd.fderiv]
  rfl

/-- **Non-vacuity witnesses on flat `ℂ`** (`[Nontrivial ℂ]`):
1. `J_ℂ = SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ` is a Kähler structure on `ℂ` with its
   standard flat metric.
2. For `f₁(z) = z.re ^ 2 + z.im ^ 2`, `kahlerHessianPos J_ℂ f₁ z = (2 : ℝ) • id` and
   `kahlerHessianNeg J_ℂ f₁ z = 0` everywhere (pure `(1, 1)` Hessian).
3. For `f₂(z) = z.re ^ 2 - z.im ^ 2`, `kahlerHessianPos J_ℂ f₂ z = 0` everywhere while
   `kahlerHessianNeg J_ℂ f₂ 0 ≠ 0` (pure `(2, 0) + (0, 2)` Hessian). -/
theorem kahlerHessian_complex_plane_witnesses :
    let Jℂ := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
    let f₁ : ℂ → ℝ := fun z ↦ z.re ^ 2 + z.im ^ 2
    let f₂ : ℂ → ℝ := fun z ↦ z.re ^ 2 - z.im ^ 2
    Nontrivial ℂ ∧
      Jℂ.IsKahlerStructure ∧
      (∀ z : ℂ, kahlerHessianPos Jℂ f₁ z =
        (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) ∧
        kahlerHessianNeg Jℂ f₁ z = 0) ∧
      (∀ z : ℂ, kahlerHessianPos Jℂ f₂ z = 0) ∧
      kahlerHessianNeg Jℂ f₂ 0 ≠ 0 := by
  dsimp only
  set Jℂ := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
  let f₁ : ℂ → ℝ := fun z ↦ z.re ^ 2 + z.im ^ 2
  let f₂ : ℂ → ℝ := fun z ↦ z.re ^ 2 - z.im ^ 2
  have hHerm : Jℂ.IsRiemannianHermitian := fun z u v ↦ by
    rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace,
      SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold,
      SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold]
    simp only [smul_eq_mul, Complex.inner, map_mul, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  have hK : Jℂ.IsKahlerStructure := by
    refine ⟨hHerm, fun z u v ↦ ?_⟩
    let v₀ : ℂ := tangentSpaceCastModel 𝓘(ℝ, ℂ) z v
    let V : Π w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w :=
      fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm v₀
    have hVd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent (T% V) z :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v₀)
    have hJV : (fun w ↦ Jℂ w (V w)) =
        fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (Complex.I * v₀) := by
      funext w
      apply (tangentSpaceCastModel 𝓘(ℝ, ℂ) w).injective
      change NormedSpace.fromTangentSpace w (Jℂ w (V w)) =
        NormedSpace.fromTangentSpace w ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (Complex.I * v₀))
      rw [SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold, smul_eq_mul]; rfl
    have hVz : V z = v := ContinuousLinearEquiv.symm_apply_apply _ _
    rw [← hVz, (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ).hom_apply (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ)
      (Jℂ.toEndomorphism.contMDiff.mdifferentiableAt (x := z) (by simp)) hVd u]
    rw [hJV, leviCivita_modelSpace_complex (hasFDerivAt_const (Complex.I * v₀) z) u,
      leviCivita_modelSpace_complex (hasFDerivAt_const v₀ z) u]
    simp [(Jℂ.toEndomorphism z).map_zero]
  -- Witness 1: `f₁(z) = ‖z‖²`.
  have hf₁_eq : f₁ = fun z : ℂ ↦ ‖z‖ ^ 2 := by
    funext z; dsimp [f₁]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hH₁ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      leviCivitaConnection 𝓘(ℝ, ℂ) ℂ (mgradient 𝓘(ℝ, ℂ) f₁) z v = (2 : ℝ) • v := by
    have hgrad : mgradient 𝓘(ℝ, ℂ) f₁ =
        fun w : ℂ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm ((2 : ℝ) • w) := by
      funext w
      rw [hf₁_eq]
      have h := mgradient_norm_sq_model_space w
      dsimp only at h
      rw [h]
      change (2 : ℕ) • w = (2 : ℝ) • w
      rw [two_smul ℕ w, two_smul ℝ w]
    have hg₁ : HasFDerivAt (fun w : ℂ ↦ (2 : ℝ) • w)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).const_smul (2 : ℝ)
    rw [hgrad, leviCivita_modelSpace_complex hg₁ v]
    rfl
  have hw₁ (z : ℂ) : kahlerHessianPos Jℂ f₁ z =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) ∧
      kahlerHessianNeg Jℂ f₁ z = 0 := by
    have hJsmul (v : TangentSpace 𝓘(ℝ, ℂ) z) : Jℂ z ((2 : ℝ) • Jℂ z v) = (2 : ℝ) • (-v) := by
      rw [show Jℂ z ((2 : ℝ) • Jℂ z v) = (2 : ℝ) • Jℂ z (Jℂ z v) from
        (Jℂ.toEndomorphism z).map_smul _ _, Jℂ.apply_apply]
    refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
    · rw [kahlerHessianPos_apply, hH₁, hH₁, hJsmul]
      simp only [smul_apply, ContinuousLinearMap.id_apply]; module
    · rw [kahlerHessianNeg_apply, hH₁, hH₁, hJsmul]
      simp only [zero_apply]; module
  -- Witness 2: `f₂(z) = z.re² - z.im²`.
  have hgrad₂ : mgradient 𝓘(ℝ, ℂ) f₂ =
      fun z : ℂ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm ((2 : ℝ) • starRingEnd ℂ z) := by
    funext z
    refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
    have hdf : HasFDerivAt f₂ ((2 * z.re) • Complex.reCLM - (2 * z.im) • Complex.imCLM) z := by
      convert ((Complex.reCLM.hasFDerivAt (x := z)).pow 2).sub
        ((Complex.imCLM.hasFDerivAt (x := z)).pow 2)
      · rfl
      · simp [mul_comm]
      · simp [mul_comm]
    rw [mvfderiv_eq_fderiv, hdf.fderiv, inner_tangentSpace_vectorSpace]
    change ⟪(2 : ℝ) • starRingEnd ℂ z, NormedSpace.fromTangentSpace z v⟫ = _
    simp only [real_inner_smul_left, Complex.inner, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe, FunLike.coe_sub, FunLike.coe_smul, Function.comp_apply,
      Pi.sub_apply, Pi.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.mul_re, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hH₂ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      leviCivitaConnection 𝓘(ℝ, ℂ) ℂ (mgradient 𝓘(ℝ, ℂ) f₂) z v =
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm
          ((2 : ℝ) • starRingEnd ℂ (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v)) := by
    have hg₂ : HasFDerivAt (fun w : ℂ ↦ (2 : ℝ) • starRingEnd ℂ w)
        ((2 : ℝ) • Complex.conjCLE.toContinuousLinearMap) z :=
      (Complex.conjCLE.hasFDerivAt).const_smul (2 : ℝ)
    rw [hgrad₂, leviCivita_modelSpace_complex hg₂ v]
    rfl
  have hJH₂J (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      Jℂ z (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ (mgradient 𝓘(ℝ, ℂ) f₂) z (Jℂ z v)) =
        leviCivitaConnection 𝓘(ℝ, ℂ) ℂ (mgradient 𝓘(ℝ, ℂ) f₂) z v := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).injective
    have hmul (w : TangentSpace 𝓘(ℝ, ℂ) z) :
        tangentSpaceCastModel 𝓘(ℝ, ℂ) z (Jℂ z w) =
          Complex.I * tangentSpaceCastModel 𝓘(ℝ, ℂ) z w := by
      change NormedSpace.fromTangentSpace z (Jℂ z w) = Complex.I * NormedSpace.fromTangentSpace z w
      rw [SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold, smul_eq_mul]
    rw [hmul _, hH₂ z (Jℂ z v), hH₂ z v, hmul v]
    change Complex.I * ((2 : ℝ) • starRingEnd ℂ
        (Complex.I * tangentSpaceCastModel 𝓘(ℝ, ℂ) z v)) =
      (2 : ℝ) • starRingEnd ℂ (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v)
    simp only [map_mul, Complex.conj_I, Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hw₂_pos (z : ℂ) : kahlerHessianPos Jℂ f₂ z = 0 := by
    ext v; rw [kahlerHessianPos_apply, hJH₂J, sub_self, smul_zero]; rfl
  have hw₂_neg : kahlerHessianNeg Jℂ f₂ 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) ↦
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ)
        (L ((tangentSpaceCastModel 𝓘(ℝ, ℂ) (0 : ℂ)).symm (1 : ℂ)))) h0
    rw [kahlerHessianNeg_apply, hJH₂J, hH₂] at h1
    change ((1 / 2 : ℝ) • ((2 : ℝ) • starRingEnd ℂ (1 : ℂ) +
      (2 : ℝ) • starRingEnd ℂ (1 : ℂ))) = 0 at h1
    norm_num at h1
  exact ⟨inferInstance, hK, hw₁, hw₂_pos, hw₂_neg⟩

end Witnesses

end TauCeti.Manifold
end
