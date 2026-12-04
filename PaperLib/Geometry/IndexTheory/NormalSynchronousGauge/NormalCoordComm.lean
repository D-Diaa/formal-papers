/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.NormalChart
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Normal Coordinate Commutativity, Curvature Commutator, and Radial Gauge Identities

This module establishes the Lie-bracket commutativity of geodesic normal coordinate vector fields,
their local-frame and directional-derivative identities along `normalMap`, the simplified
curvature-tensor commutator formula on normal neighbourhoods, and the general Banach-space and
normed-algebra radial (Fock–Schwinger) gauge 1-jet and ray-integral reconstruction formulas.

## Main declarations

* `TauCeti.mlieBracket_normalCoordinateField_eq_zero_of_mem` and
  `TauCeti.mlieBracket_normalCoordinateField_eq_zero`: normal coordinate vector fields commute on
  every normal neighbourhood.
* `TauCeti.isLocalFrameOn_normalCoordinateField_basis`: normal coordinate fields of any
  tangent-space basis form a `C^∞` local frame on the normal neighbourhood.
* `TauCeti.mvfderiv_normalCoordinateField_normalMap` and
  `TauCeti.mvfderiv_normalCoordinateField_normalMap_real`: differentiating along the `i`-th normal
  coordinate field at `normalMap I M x₀ e y` equals the `i`-th coordinate partial derivative of
  `f ∘ normalMap I M x₀ e` at `y`.
* `TauCeti.curvatureTensor_normalCoordinateField_eq_of_mem` and
  `TauCeti.curvatureTensor_normalCoordinateField_self`: curvature tensor on normal coordinate
  fields reduces to the commutator of covariant derivatives.
* `TauCeti.radialGauge_zero`, `TauCeti.radialGauge_fderiv_skew`,
  `TauCeti.radialGauge_fderiv_eq_half_of_antisymm`, `TauCeti.hasDerivAt_smul_radialGauge`,
  `TauCeti.radialGauge_eq_intervalIntegral`, and
  `TauCeti.radialGauge_eq_intervalIntegral_of_commutator`: radial gauge 1-jet and ray-integral
  identities in Banach spaces and normed algebras.
* `TauCeti.normalCoordComm_euclidean_fin2_witness`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti

/-! ### 1. Commutativity, local frame, and directional derivative of normal coordinate fields -/

section NormalCoordFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a normal neighbourhood, any two normal coordinate vector fields commute with respect to the
manifold Lie bracket. -/
theorem mlieBracket_normalCoordinateField_eq_zero_of_mem {x₀ : M} {U : Set (TangentSpace I x₀)}
    (h : IsNormalDomain I M x₀ U) (w₁ w₂ : TangentSpace I x₀)
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' U) :
    mlieBracket I (normalCoordinateField I M x₀ U w₁)
      (normalCoordinateField I M x₀ U w₂) q = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I x₀) ∞ (riemannianLog I M x₀ U) q :=
    h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq)
  have hV : MDifferentiableAt 𝓘(ℝ, TangentSpace I x₀) 𝓘(ℝ, TangentSpace I x₀).tangent
      (T% (constVectorField w₁)) (riemannianLog I M x₀ U q) :=
    (contMDiff_constVectorField w₁ (n := 1)).mdifferentiable one_ne_zero _
  have hW : MDifferentiableAt 𝓘(ℝ, TangentSpace I x₀) 𝓘(ℝ, TangentSpace I x₀).tangent
      (T% (constVectorField w₂)) (riemannianLog I M x₀ U q) :=
    (contMDiff_constVectorField w₂ (n := 1)).mdifferentiable one_ne_zero _
  have hpull := mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, TangentSpace I x₀))
    (f := riemannianLog I M x₀ U) hV hW hlog (by simp)
  have hcw : ∀ w : TangentSpace I x₀,
      constVectorField w = fun _ : TangentSpace I x₀ ↦ (w : TangentSpace I x₀) := fun w ↦ by
    funext z
    rw [constVectorField_apply, NormedSpace.fromTangentSpace_symm_apply]
  have hconst : mlieBracket 𝓘(ℝ, TangentSpace I x₀)
      (constVectorField w₁) (constVectorField w₂) =
      (0 : Π z : TangentSpace I x₀, TangentSpace 𝓘(ℝ, TangentSpace I x₀) z) := by
    rw [hcw w₁, hcw w₂]
    funext z
    exact mlieBracket_const_model_space (𝕜 := ℝ) (F := TangentSpace I x₀) w₁ w₂ z
  rw [normalCoordinateField_def, normalCoordinateField_def, ← hpull, hconst]
  rw [mpullback_apply]
  exact map_zero _

/-- At the exponential image of any vector in a normal domain, two normal coordinate vector fields
have vanishing manifold Lie bracket. -/
theorem mlieBracket_normalCoordinateField_eq_zero {x₀ : M} {U : Set (TangentSpace I x₀)}
    (h : IsNormalDomain I M x₀ U) (w₁ w₂ : TangentSpace I x₀)
    {v : TangentSpace I x₀} (hv : v ∈ U) :
    mlieBracket I (normalCoordinateField I M x₀ U w₁)
      (normalCoordinateField I M x₀ U w₂) (riemannianExp I M x₀ v) = 0 :=
  mlieBracket_normalCoordinateField_eq_zero_of_mem h w₁ w₂ (mem_image_of_mem _ hv)

/-- Normal coordinate fields associated to any basis of `TangentSpace I x₀` form a `C^∞` local
frame of the tangent bundle on the normal neighbourhood. -/
theorem isLocalFrameOn_normalCoordinateField_basis {ι : Type*} {x₀ : M}
    {U : Set (TangentSpace I x₀)} (h : IsNormalDomain I M x₀ U)
    (e : Module.Basis ι ℝ (TangentSpace I x₀)) :
    IsLocalFrameOn I E ∞ (fun i ↦ normalCoordinateField I M x₀ U (e i))
      (riemannianExp I M x₀ '' U) where
  linearIndependent {q} hq :=
    h.linearIndependent_normalCoordinateField e.linearIndependent hq
  generating {q} hq := by
    obtain ⟨v, hv, rfl⟩ := hq
    let L : TangentSpace I x₀ →L[ℝ] TangentSpace I (riemannianExp I M x₀ v) :=
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v).comp
        (NormedSpace.fromTangentSpace v).symm.toContinuousLinearMap
    have hL : (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v).IsInvertible :=
      (h.isLocalDiffeomorphOn ⟨v, hv⟩).isInvertible_mfderiv (by simp)
    intro u _
    let w : TangentSpace I x₀ := NormedSpace.fromTangentSpace v
      ((mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v).inverse u)
    have hw_span : w ∈ Submodule.span ℝ (Set.range e) := by
      rw [e.span_eq]
      exact Submodule.mem_top
    have hmap : L w ∈ Submodule.map L.toLinearMap (Submodule.span ℝ (Set.range e)) :=
      Submodule.mem_map_of_mem hw_span
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hLw : L w = u := by
      change (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v)
        ((NormedSpace.fromTangentSpace v).symm (NormedSpace.fromTangentSpace v
          ((mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v).inverse u))) = u
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hL.self_apply_inverse u
    have hfun : (L.toLinearMap ∘ e) =
        fun i ↦ normalCoordinateField I M x₀ U (e i) (riemannianExp I M x₀ v) := by
      funext i
      exact (h.normalCoordinateField_riemannianExp hv (e i)).symm
    rw [hLw, hfun] at hmap
    exact hmap
  contMDiffOn i := h.contMDiffOn_normalCoordinateField (e i)

/-- On a normal ball, the manifold directional derivative of `f` along the `i`-th normal
coordinate field at `normalMap I M x₀ e y` equals the `i`-th coordinate partial derivative of
`f ∘ normalMap I M x₀ e` at `y`. -/
theorem mvfderiv_normalCoordinateField_normalMap [I.Boundaryless] [T2Space M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {n : ℕ} {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {f : M → F'} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    (hf : MDiffAt f (normalMap I M x₀ e y)) (i : Fin n) :
    mvfderiv I f (normalMap I M x₀ e y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y)) =
      fderiv ℝ (f ∘ normalMap I M x₀ e) y (EuclideanSpace.single i (1 : ℝ)) := by
  have hnorm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y :=
    ((contMDiffOn_normalMap h e).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [normalCoordinateField_normalMap h e hy i,
    ← mvfderiv_comp_apply y hf hnorm (EuclideanSpace.single i (1 : ℝ)), mvfderiv_eq_fderiv]
  rfl

/-- Scalar specialization of `mvfderiv_normalCoordinateField_normalMap` to `ℝ`-valued functions. -/
theorem mvfderiv_normalCoordinateField_normalMap_real [I.Boundaryless] [T2Space M]
    {n : ℕ} {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {f : M → ℝ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    (hf : MDiffAt f (normalMap I M x₀ e y)) (i : Fin n) :
    mvfderiv I f (normalMap I M x₀ e y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y)) =
      fderiv ℝ (f ∘ normalMap I M x₀ e) y (EuclideanSpace.single i (1 : ℝ)) :=
  mvfderiv_normalCoordinateField_normalMap h e hy hf i

end NormalCoordFields

/-! ### 2. Curvature tensor on normal coordinate fields -/

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- On a normal neighbourhood, the curvature tensor evaluated on two normal coordinate vector fields
equals the commutator of their covariant derivatives, as the Lie-bracket term vanishes. -/
theorem curvatureTensor_normalCoordinateField_eq_of_mem {x₀ : M}
    {U : Set (TangentSpace I x₀)} (h : IsNormalDomain I M x₀ U)
    (w₁ w₂ : TangentSpace I x₀) {σ : Π y : M, V y}
    (hσ : CMDiff[riemannianExp I M x₀ '' U] ∞ (T% σ))
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' U) :
    cov.curvatureTensor q (normalCoordinateField I M x₀ U w₁ q)
        (normalCoordinateField I M x₀ U w₂ q) (σ q) =
      cov (fun y ↦ cov σ y (normalCoordinateField I M x₀ U w₂ y)) q
          (normalCoordinateField I M x₀ U w₁ q) -
        cov (fun y ↦ cov σ y (normalCoordinateField I M x₀ U w₁ y)) q
          (normalCoordinateField I M x₀ U w₂ q) := by
  rw [cov.curvatureTensor_apply_of_contMDiffOn q h.isOpen_image hq
    (h.contMDiffOn_normalCoordinateField w₁) (h.contMDiffOn_normalCoordinateField w₂) hσ,
    curvatureOperator_apply, mlieBracket_normalCoordinateField_eq_zero_of_mem h w₁ w₂ hq,
    map_zero, sub_zero]

/-- At the basepoint `x₀` of a normal domain, the curvature tensor evaluated on tangent vectors
`w₁, w₂` equals the commutator of covariant derivatives along the normal coordinate fields of
`w₁` and `w₂`. -/
theorem curvatureTensor_normalCoordinateField_self [I.Boundaryless] {x₀ : M}
    {U : Set (TangentSpace I x₀)} (h : IsNormalDomain I M x₀ U)
    (w₁ w₂ : TangentSpace I x₀) {σ : Π y : M, V y}
    (hσ : CMDiff[riemannianExp I M x₀ '' U] ∞ (T% σ)) :
    cov.curvatureTensor x₀ w₁ w₂ (σ x₀) =
      cov (fun y ↦ cov σ y (normalCoordinateField I M x₀ U w₂ y)) x₀ w₁ -
        cov (fun y ↦ cov σ y (normalCoordinateField I M x₀ U w₁ y)) x₀ w₂ := by
  have hmem := curvatureTensor_normalCoordinateField_eq_of_mem cov h w₁ w₂ hσ h.self_mem_image
  simpa only [h.normalCoordinateField_self] using hmem

end Curvature

/-! ### 3. Radial gauge 1-jet and ray-integral identities -/

section RadialGauge

variable {n : ℕ} {r : ℝ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {Γ : EuclideanSpace ℝ (Fin n) → Fin n → A}

private lemma smul_mem_ball_of_mem_nhds_zero {y : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • y ∈ Metric.ball 0 r := by
  have hcont : ContinuousAt (fun t : ℝ ↦ t • y) (0 : ℝ) := continuousAt_id.smul continuousAt_const
  exact hcont.preimage_mem_nhds
    (by rw [zero_smul]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

private lemma radial_sum_eq_zero_of_smul_mem {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : t ≠ 0) (hty : t • y ∈ Metric.ball 0 r)
    (hradi : ∀ z ∈ Metric.ball 0 r, ∑ j : Fin n, z j • Γ z j = 0) :
    ∑ j : Fin n, y j • Γ (t • y) j = 0 := by
  have hsum := hradi (t • y) hty
  have hsmul : t • ∑ j : Fin n, y j • Γ (t • y) j = 0 := by
    rw [Finset.smul_sum]
    simpa only [PiLp.smul_apply, smul_eq_mul, smul_smul] using hsum
  exact (smul_eq_zero.mp hsmul).resolve_left ht

private lemma sum_single_smul {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (i : Fin n) (f : Fin n → B) :
    ∑ j : Fin n, (EuclideanSpace.single i (1 : ℝ)) j • f j = f i := by
  classical
  have hcoord : ∀ j : Fin n, (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
    intro j
    change Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j = if j = i then 1 else 0
    simp [Pi.single_apply]
  simp only [hcoord, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma euclideanSpace_sum_single (y : EuclideanSpace ℝ (Fin n)) :
    y = ∑ p : Fin n, y p • EuclideanSpace.single p (1 : ℝ) := by
  classical
  ext j
  simp [Pi.single_apply]

private lemma hasDerivAt_smul_ray (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • v) v t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
    (hasDerivAt_id t).smul_const v
  rwa [one_smul] at h1

/-- Any continuous radial-gauge 1-form `Γ` on a ball around `0` satisfying `∑ j, y j • Γ y j = 0`
vanishes at the origin. -/
theorem radialGauge_zero (hr : 0 < r) (i : Fin n)
    (hcont : ContinuousAt (fun z ↦ Γ z i) 0)
    (hradi : ∀ y ∈ Metric.ball 0 r, ∑ j : Fin n, y j • Γ y j = 0) :
    Γ 0 i = 0 := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), Γ (t • e) i = 0 := by
    filter_upwards [nhdsWithin_le_nhds (smul_mem_ball_of_mem_nhds_zero (y := e) hr),
      self_mem_nhdsWithin] with t htball htne
    have hsum := radial_sum_eq_zero_of_smul_mem htne htball hradi
    simpa only [e, sum_single_smul] using hsum
  have hlim : Tendsto (fun t : ℝ ↦ Γ (t • e) i) (𝓝[≠] (0 : ℝ)) (𝓝 (Γ 0 i)) := by
    have ht : Tendsto (fun t : ℝ ↦ t • e) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t • e) 0 := continuousAt_id.smul continuousAt_const
      simpa only [zero_smul] using hc.continuousWithinAt.tendsto
    exact hcont.tendsto.comp ht
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm))

private lemma radialGauge_fderiv_quad_eq_zero (hr : 0 < r)
    (hdiff : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ Γ z j) 0)
    (hradi : ∀ y ∈ Metric.ball 0 r, ∑ j : Fin n, y j • Γ y j = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v j • fderiv ℝ (fun z ↦ Γ z j) 0 v = 0 := by
  let φ : ℝ → A := fun t ↦ ∑ j : Fin n, v j • Γ (t • v) j
  have hφ_zero : φ =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [smul_mem_ball_of_mem_nhds_zero (y := v) hr] with t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [φ, zero_smul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [radialGauge_zero hr j (hdiff j).continuousAt hradi, smul_zero]
    · exact radial_sum_eq_zero_of_smul_mem ht0 ht hradi
  have hderiv0 : HasDerivAt φ 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : A)).congr_of_eventuallyEq hφ_zero
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v (0 : ℝ) := hasDerivAt_smul_ray v 0
  have hterm : ∀ j : Fin n, HasDerivAt (fun t : ℝ ↦ v j • Γ (t • v) j)
      (v j • fderiv ℝ (fun z ↦ Γ z j) 0 v) 0 := fun j ↦ by
    have hfd : HasFDerivAt (fun z ↦ Γ z j) (fderiv ℝ (fun z ↦ Γ z j) 0) ((0 : ℝ) • v) := by
      simpa only [zero_smul] using (hdiff j).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    exact hcomp.const_smul (v j)
  have hderiv1 : HasDerivAt φ (∑ j : Fin n, v j • fderiv ℝ (fun z ↦ Γ z j) 0 v) 0 := by
    simpa only [φ] using HasDerivAt.fun_sum fun j _ ↦ hterm j
  exact hderiv1.unique hderiv0

/-- The first derivative of a differentiable radial-gauge 1-form at the origin is skew-symmetric:
`∂_p Γ_i(0) + ∂_i Γ_p(0) = 0`. -/
theorem radialGauge_fderiv_skew (hr : 0 < r)
    (hdiff : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ Γ z j) 0)
    (hradi : ∀ y ∈ Metric.ball 0 r, ∑ j : Fin n, y j • Γ y j = 0)
    (i p : Fin n) :
    fderiv ℝ (fun z ↦ Γ z i) 0 (EuclideanSpace.single p 1) +
      fderiv ℝ (fun z ↦ Γ z p) 0 (EuclideanSpace.single i 1) = 0 := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ep := EuclideanSpace.single p (1 : ℝ)
  have h1 := radialGauge_fderiv_quad_eq_zero hr hdiff hradi ei
  have h2 := radialGauge_fderiv_quad_eq_zero hr hdiff hradi ep
  have h12 := radialGauge_fderiv_quad_eq_zero hr hdiff hradi (ei + ep)
  rw [sum_single_smul i] at h1
  rw [sum_single_smul p] at h2
  have hexp : ∑ j : Fin n, (ei + ep) j • fderiv ℝ (fun z ↦ Γ z j) 0 (ei + ep) =
      fderiv ℝ (fun z ↦ Γ z i) 0 (ei + ep) + fderiv ℝ (fun z ↦ Γ z p) 0 (ei + ep) := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    rw [sum_single_smul i, sum_single_smul p]
  rw [hexp, map_add, map_add, h1, h2, zero_add, add_zero] at h12
  exact h12

/-- If a differentiable radial-gauge 1-form satisfies `∂_p Γ_i(0) - ∂_i Γ_p(0) = R`, then
`∂_p Γ_i(0) = (1 / 2 : ℝ) • R`. -/
theorem radialGauge_fderiv_eq_half_of_antisymm (hr : 0 < r)
    (hdiff : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ Γ z j) 0)
    (hradi : ∀ y ∈ Metric.ball 0 r, ∑ j : Fin n, y j • Γ y j = 0)
    (i p : Fin n) {R : A}
    (hR : fderiv ℝ (fun z ↦ Γ z i) 0 (EuclideanSpace.single p 1) -
        fderiv ℝ (fun z ↦ Γ z p) 0 (EuclideanSpace.single i 1) = R) :
    fderiv ℝ (fun z ↦ Γ z i) 0 (EuclideanSpace.single p 1) = (1 / 2 : ℝ) • R := by
  have hskew := radialGauge_fderiv_skew hr hdiff hradi i p
  have htwo : (2 : ℝ) • fderiv ℝ (fun z ↦ Γ z i) 0 (EuclideanSpace.single p 1) = R := by
    rw [two_smul, ← hR]
    have hneg : -fderiv ℝ (fun z ↦ Γ z p) 0 (EuclideanSpace.single i 1) =
        fderiv ℝ (fun z ↦ Γ z i) 0 (EuclideanSpace.single p 1) :=
      neg_eq_of_add_eq_zero_left hskew
    rw [sub_eq_add_neg, hneg]
  rw [← htwo, smul_smul]
  norm_num

private lemma coord_proj_hasFDerivAt (j : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap) z := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  exact L.hasFDerivAt

/-- Along any ray `s ↦ s • y` inside `Metric.ball 0 r`, the derivative of `s ↦ s • Γ (s • y) i`
equals `∑ p, (t * y p) • (∂_p Γ_i(t • y) - ∂_i Γ_p(t • y))`. -/
theorem hasDerivAt_smul_radialGauge
    {y : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hty : t • y ∈ Metric.ball 0 r)
    (hdiff : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ Γ z j) (t • y))
    (hradi : ∀ z ∈ Metric.ball 0 r, ∑ j : Fin n, z j • Γ z j = 0)
    (i : Fin n) :
    HasDerivAt (fun s : ℝ ↦ s • Γ (s • y) i)
      (∑ p : Fin n, (t * y p) •
        (fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
          fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1))) t := by
  have hF_zero : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, z j • Γ z j) =ᶠ[𝓝 (t • y)] 0 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hty) hradi
  have hF_deriv0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, z j • Γ z j)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] A) (t • y) :=
    (hasFDerivAt_const (0 : A) (t • y)).congr_of_eventuallyEq hF_zero
  have hF_deriv1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, z j • Γ z j)
      (∑ j : Fin n,
        ((t • y) j • fderiv ℝ (fun z ↦ Γ z j) (t • y) +
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
            (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap).smulRight (Γ (t • y) j)))
      (t • y) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact (coord_proj_hasFDerivAt j (t • y)).smul (hdiff j).hasFDerivAt
  have hF_eq := hF_deriv1.unique hF_deriv0
  have hFei := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] A ↦
    L (EuclideanSpace.single i (1 : ℝ))) hF_eq
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_apply] at hFei
  have hΓ_eq : Γ (t • y) i =
      -(∑ p : Fin n, (t * y p) •
        fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1)) := by
    have hsum1 : ∑ j : Fin n, ((LinearMap.toContinuousLinearMap
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
        (EuclideanSpace.single i (1 : ℝ)) j) • Γ (t • y) j = Γ (t • y) i :=
      sum_single_smul i (fun j ↦ Γ (t • y) j)
    have hsum2 : ∑ j : Fin n, (t • y) j •
          fderiv ℝ (fun z ↦ Γ z j) (t • y) (EuclideanSpace.single i 1) =
        ∑ p : Fin n, (t * y p) •
          fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rfl
    rw [Finset.sum_add_distrib, hsum1, hsum2] at hFei
    exact eq_neg_of_add_eq_zero_right hFei
  have hline : HasDerivAt (fun s : ℝ ↦ s • y) y t := hasDerivAt_smul_ray y t
  have hcomp : HasDerivAt (fun s : ℝ ↦ Γ (s • y) i)
      (fderiv ℝ (fun z ↦ Γ z i) (t • y) y) t := by
    simpa only [Function.comp_def] using (hdiff i).hasFDerivAt.comp_hasDerivAt t hline
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • Γ (s • y) i)
      (t • fderiv ℝ (fun z ↦ Γ z i) (t • y) y + (1 : ℝ) • Γ (t • y) i) t :=
    (hasDerivAt_id t).smul hcomp
  refine hsmul.congr_deriv ?_
  have hy_sum : fderiv ℝ (fun z ↦ Γ z i) (t • y) y =
      ∑ p : Fin n, y p • fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) := by
    have h1 := congrArg (fderiv ℝ (fun z ↦ Γ z i) (t • y)) (euclideanSpace_sum_single y)
    simpa only [map_sum, map_smul] using h1
  rw [one_smul, hΓ_eq, hy_sum, Finset.smul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul, smul_sub]

private lemma smul_mem_ball_of_Icc {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • y ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right] at hy ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  calc
    t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
    _ = ‖y‖ := one_mul _
    _ < r := hy

/-- **Radial-gauge ray-integral formula** in a Banach space: for a `C¹` 1-form `Γ` on
`Metric.ball 0 r` satisfying `∑ j, y j • Γ y j = 0`,
`Γ y i = ∫ t in 0..1, ∑ p, (t * y p) • (∂_p Γ_i(t • y) - ∂_i Γ_p(t • y))`. -/
theorem radialGauge_eq_intervalIntegral [CompleteSpace A]
    (hΓ : ∀ j : Fin n, ContDiffOn ℝ 1 (fun z ↦ Γ z j) (Metric.ball 0 r))
    (hradi : ∀ z ∈ Metric.ball 0 r, ∑ j : Fin n, z j • Γ z j = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    Γ y i = ∫ t in (0 : ℝ)..1, ∑ p : Fin n, (t * y p) •
      (fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
        fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1)) := by
  have hdiff : ∀ j : Fin n, ∀ z ∈ Metric.ball 0 r, DifferentiableAt ℝ (fun w ↦ Γ w j) z :=
    fun j z hz ↦ ((hΓ j).differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hcont_fd : ∀ j : Fin n, ContinuousOn (fun z ↦ fderiv ℝ (fun w ↦ Γ w j) z)
      (Metric.ball 0 r) :=
    fun j ↦ (hΓ j).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hcont_ray : ContinuousOn (fun t : ℝ ↦ ∑ p : Fin n, (t * y p) •
      (fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
        fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1))) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum _ fun p _ ↦ ?_
    have hline : ContinuousOn (fun t : ℝ ↦ t • y) (Set.Icc (0 : ℝ) 1) :=
      (continuous_id.smul continuous_const).continuousOn
    have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun z ↦ Γ z i) (t • y)
        (EuclideanSpace.single p 1)) (Set.Icc (0 : ℝ) 1) :=
      ((hcont_fd i).comp hline fun t ht ↦ smul_mem_ball_of_Icc hy ht).clm_apply
        continuousOn_const
    have h2 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun z ↦ Γ z p) (t • y)
        (EuclideanSpace.single i 1)) (Set.Icc (0 : ℝ) 1) :=
      ((hcont_fd p).comp hline fun t ht ↦ smul_mem_ball_of_Icc hy ht).clm_apply
        continuousOn_const
    exact (continuousOn_id.mul continuousOn_const).smul (h1.sub h2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s • Γ (s • y) i)
    (f' := fun t : ℝ ↦ ∑ p : Fin n, (t * y p) •
      (fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
        fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1)))
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t ht ↦ by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      exact hasDerivAt_smul_radialGauge (smul_mem_ball_of_Icc hy ht')
        (fun j ↦ hdiff j (t • y) (smul_mem_ball_of_Icc hy ht')) hradi i)
    (hcont_ray.intervalIntegrable_of_Icc zero_le_one)
  simpa only [one_smul, zero_smul, sub_zero] using hftc.symm

end RadialGauge

section RadialGaugeRing

variable {n : ℕ} {r : ℝ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {Γ : EuclideanSpace ℝ (Fin n) → Fin n → A}

/-- **Non-abelian radial-gauge ray-integral formula** in a complete normed `ℝ`-algebra: the
commutator term `[Γ_p(t • y), Γ_i(t • y)]` vanishes upon contraction with `t * y p`, so `Γ y i` is
reconstructed from the full curvature 2-form `∂_p Γ_i - ∂_i Γ_p + [Γ_p, Γ_i]`. -/
theorem radialGauge_eq_intervalIntegral_of_commutator
    (hΓ : ∀ j : Fin n, ContDiffOn ℝ 1 (fun z ↦ Γ z j) (Metric.ball 0 r))
    (hradi : ∀ z ∈ Metric.ball 0 r, ∑ j : Fin n, z j • Γ z j = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    Γ y i = ∫ t in (0 : ℝ)..1, ∑ p : Fin n, (t * y p) •
      ((fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
          fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1)) +
        (Γ (t • y) p * Γ (t • y) i - Γ (t • y) i * Γ (t • y) p)) := by
  have hr : 0 < r := (norm_nonneg y).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∑ p : Fin n, (t * y p) •
        ((fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
            fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1)) +
          (Γ (t • y) p * Γ (t • y) i - Γ (t • y) i * Γ (t • y) p))) =
      ∑ p : Fin n, (t * y p) •
        (fderiv ℝ (fun z ↦ Γ z i) (t • y) (EuclideanSpace.single p 1) -
          fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single i 1)) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
    have hrad_t : ∑ p : Fin n, y p • Γ (t • y) p = 0 := by
      by_cases ht0 : t = 0
      · subst ht0
        simp only [zero_smul]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [radialGauge_zero hr p ((hΓ p).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))) hradi, smul_zero]
      · exact radial_sum_eq_zero_of_smul_mem ht0 (smul_mem_ball_of_Icc hy ht') hradi
    have hcomm_zero :
        ∑ p : Fin n, (t * y p) • (Γ (t • y) p * Γ (t • y) i - Γ (t • y) i * Γ (t • y) p) = 0 := by
      calc
        ∑ p : Fin n, (t * y p) • (Γ (t • y) p * Γ (t • y) i - Γ (t • y) i * Γ (t • y) p)
          = t • ∑ p : Fin n, (y p • Γ (t • y) p * Γ (t • y) i -
              Γ (t • y) i * (y p • Γ (t • y) p)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [mul_smul, smul_sub, smul_mul_assoc, mul_smul_comm]
        _ = t • ((∑ p : Fin n, y p • Γ (t • y) p) * Γ (t • y) i -
              Γ (t • y) i * ∑ p : Fin n, y p • Γ (t • y) p) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = 0 := by rw [hrad_t, zero_mul, mul_zero, sub_self, smul_zero]
    simp_rw [smul_add, Finset.sum_add_distrib, hcomm_zero, add_zero]
  rw [intervalIntegral.integral_congr hcongr]
  exact radialGauge_eq_intervalIntegral hΓ hradi hy i

end RadialGaugeRing

/-! ### 4. Non-vacuity witness on Euclidean 2-space -/

section EuclideanWitness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exhibiting:
1. Commutativity and the `C^∞` local-frame property of normal coordinate vector fields on the unit
   normal ball;
2. An active non-zero radial-gauge 1-form `Γ(y) = (-y₁, y₀)` satisfying `∑ i, y i • Γ y i = 0`,
   with vanishing value at `0`, skew-symmetric first derivatives, and exact ray-integral
   reconstruction. -/
theorem normalCoordComm_euclidean_fin2_witness (q y : EuclideanSpace ℝ (Fin 2))
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ e : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0),
        IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞
            (fun i ↦ normalCoordinateField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2)) 0 (Metric.ball 0 1) (e.toBasis i))
            (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 ''
              Metric.ball 0 1) ∧
          mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (normalCoordinateField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2)) 0 (Metric.ball 0 1) (e 0))
            (normalCoordinateField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2)) 0 (Metric.ball 0 1) (e 1)) q = 0) ∧
      ∃ Γ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ,
        (∀ z, ∑ i : Fin 2, z i • Γ z i = 0) ∧
        Γ (EuclideanSpace.single 0 1) 1 = 1 ∧
        Γ 0 0 = 0 ∧
        fderiv ℝ (fun z ↦ Γ z 1) 0 (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z ↦ Γ z 0) 0 (EuclideanSpace.single 1 1) = 0 ∧
        Γ y 1 = ∫ t in (0 : ℝ)..1, ∑ p : Fin 2, (t * y p) •
          (fderiv ℝ (fun z ↦ Γ z 1) (t • y) (EuclideanSpace.single p 1) -
            fderiv ℝ (fun z ↦ Γ z p) (t • y) (EuclideanSpace.single 1 1)) := by
  let F := EuclideanSpace ℝ (Fin 2)
  let iso : F ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, F) (0 : F) :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace (0 : F)).symm.toLinearEquiv
      norm_map' := fun v ↦ by
        change ‖(NormedSpace.fromTangentSpace (0 : F)).symm v‖ = ‖v‖
        simpa using (norm_tangentSpace_vectorSpace (x := (0 : F))
          (v := (NormedSpace.fromTangentSpace (0 : F)).symm v)) }
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).map iso
  have hdom : IsNormalDomain 𝓘(ℝ, F) F 0 (Metric.ball 0 1) :=
    isNormalDomain_ball_model_space 0 one_pos
  have hq_img : q ∈ riemannianExp 𝓘(ℝ, F) F 0 '' Metric.ball 0 1 := by
    refine ⟨iso q, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, iso.norm_map]
      simpa only [Metric.mem_ball, dist_zero_right] using hq
    · rw [riemannianExp_model_space, zero_add]; rfl
  let Γ : F → Fin 2 → ℝ := fun z i ↦ if i = 0 then -z 1 else z 0
  have hΓ_rad : ∀ z : F, ∑ i : Fin 2, z i • Γ z i = 0 := fun z ↦ by
    rw [Fin.sum_univ_two]
    simp only [Γ, Fin.isValue, ite_true, one_ne_zero, ite_false, smul_eq_mul]
    ring
  have hrpos : (0 : ℝ) < ‖y‖ + 1 := by linarith [norm_nonneg y]
  have hΓ_cd : ∀ j : Fin 2, ContDiffOn ℝ 1 (fun z : F ↦ Γ z j) (Metric.ball 0 (‖y‖ + 1)) := by
    intro j
    let proj : Fin 2 → (F →L[ℝ] ℝ) := fun k ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
    fin_cases j
    · exact (-(proj 1)).contDiff.contDiffOn.congr fun z _ ↦ rfl
    · exact (proj 0).contDiff.contDiffOn.congr fun z _ ↦ rfl
  have hy_ball : y ∈ Metric.ball (0 : F) (‖y‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hΓ_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun z : F ↦ Γ z j) 0 := fun j ↦
    ((hΓ_cd j).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hrpos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrpos))
  have hΓ_val : Γ (EuclideanSpace.single 0 (1 : ℝ)) 1 = 1 := by
    change (if (1 : Fin 2) = 0 then -(Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ) 1)
      else Pi.single (M := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 : ℝ) 0) = 1
    simp
  refine ⟨inferInstance, ⟨e, isLocalFrameOn_normalCoordinateField_basis hdom e.toBasis,
    mlieBracket_normalCoordinateField_eq_zero_of_mem hdom (e 0) (e 1) hq_img⟩,
    Γ, hΓ_rad, hΓ_val, ?_, ?_, ?_⟩
  · exact radialGauge_zero (r := ‖y‖ + 1) hrpos 0 (hΓ_diff 0).continuousAt
      fun z _ ↦ hΓ_rad z
  · exact radialGauge_fderiv_skew (r := ‖y‖ + 1) hrpos hΓ_diff
      (fun z _ ↦ hΓ_rad z) 1 0
  · exact radialGauge_eq_intervalIntegral hΓ_cd (fun z _ ↦ hΓ_rad z) hy_ball 1

end EuclideanWitness

end TauCeti

end
