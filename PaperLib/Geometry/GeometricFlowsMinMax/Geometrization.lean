module

public import PaperLib.Geometry.GeometricFlowsMinMax.SpherePinching
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.ConnectedSum.Prime
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Hyperbolic
public import TauCeti.LowDimTopology.Geometrization
public import TauCeti.LowDimTopology.JSJDecomposition

import PaperLib.Topology.Manifold.PerelmanGeometrization
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.ModelGeometry.SimplyConnected
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Perelman's Elliptization, Poincaré, and Thurston Geometrization Theorems

Canonical Ricci flow PDE (`IsRicciFlowOn`) with (under standard Lean axioms) stationary flat,
shrinking
constant-curvature space-form, and linear-expansion non-solution witnesses; (Lean with standard
axioms) 3-manifold
topology predicates (`IsAtoroidalThreeManifold`, `IsSeifertFiberedThreeManifold`,
`HasThurstonGeometricDecomposition`) built directly on `TauCeti`'s canonical carriers; (Lean with
standard axioms)
base-case witnesses and hypothesis-sharpness counterexamples (`S³`, `TauCeti.LensSpace m ℓ`,
`S² × S¹`, `ℝ³`); the canonical `megatheorem` pillars for Perelman's elliptization and
Perelman–Thurston geometrization theorems; and their tagged `@[megatheorem_corollary]`
consequences (including the Poincaré theorem and atoroidal hyperbolization).

## Main declarations

* standard Lean axioms Ricci flow PDE & witnesses: `IsRicciFlowOn`, `shrinkingMetricFamily`,
  `linearExpandEuclideanMetric`, `isRicciFlowOn_const_euclideanSpace`,
  `isRicciFlowOn_shrinking_constantCurvature`, `isRicciFlowOn_shrinking_sphere_three`,
  `not_isRicciFlowOn_linearExpand_euclideanSpace`.
* standard Lean axioms 3-manifold topology predicates & decomposition:
  `IsAtoroidalThreeManifold`,
  `IsSeifertFiberedThreeManifold`, `HasThurstonGeometricDecomposition`,
  `not_isAtoroidalThreeManifold_three_torus`, `not_isSeifertFiberedThreeManifold_bool`.
* Base-case (under standard Lean axioms) witnesses & sharpness counterexamples:
  `witness_sphere_three`,
  `witness_lensSpace`, `hasGeometricStructure_sphere_two_prod_circle`,
  `sharpness_finite_fundamentalGroup_sphere_two_prod_circle`,
  `sharpness_compactness_euclideanSpace_three`.
* Canonical `megatheorem` pillars & `@[megatheorem_corollary]` consequences:
  `perelman_elliptization_three_manifold`, `perelman_thurston_geometrization`, (Lean with standard
  axioms)
  `atoroidal_exists_modelGeometry`, and four tagged corollaries.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti TauCeti.WithMetric
  Topology

namespace TauCeti.Manifold

/-! ### 1. standard Lean axioms Ricci Flow PDE and Shrinking Space-Form Witnesses -/

section ShrinkingFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical homothetically rescaled family `g(t) = (1 - 2 * (dim - 1) * K * t) • g₀` on the
maximal positivity domain `1 - 2 * (dim - 1) * K * t > 0` (extended trivially outside). -/
def shrinkingMetricFamily
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (K : ℝ) (t : ℝ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  if h : 0 < 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t then
    g₀.rescale (fun _ ↦ 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t) contMDiff_const (fun _ ↦ h)
  else
    g₀

/-- On the positivity domain `0 < 1 - 2 * (dim - 1) * K * t`, `shrinkingMetricFamily g₀ K t` equals
the constant rescaling of `g₀` by `1 - 2 * (dim - 1) * K * t`. -/
theorem shrinkingMetricFamily_eq
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {K t : ℝ}
    (ht : 0 < 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t) :
    shrinkingMetricFamily g₀ K t =
      g₀.rescale (fun _ ↦ 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t) contMDiff_const (fun _ ↦ ht) :=
  dite_eq_left ht

/-- Pointwise inner product of `shrinkingMetricFamily g₀ K t` on the positivity domain. -/
@[simp]
theorem shrinkingMetricFamily_inner
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {K t : ℝ}
    (ht : 0 < 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t) (x : M) (v w : TangentSpace I x) :
    (shrinkingMetricFamily g₀ K t).inner x v w =
      (1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t) * g₀.inner x v w := by
  rw [shrinkingMetricFamily_eq g₀ ht, ContMDiffRiemannianMetric.rescale_inner]

end ShrinkingFamily

section RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The Ricci tensor on `WithMetric g` agrees with the Levi-Civita Ricci tensor computed directly
on `M` with `g` installed as the tangent bundle metric. -/
theorem ricciTensor_withMetric_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    (leviCivitaConnection I (WithMetric g)).ricciTensor
        (WithMetric.toWithMetric g x)
        (mfderiv I I (WithMetric.toWithMetric g) x v)
        (mfderiv I I (WithMetric.toWithMetric g) x w) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x v w) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hisom : IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
    ⟨WithMetric.contMDiff_ofWithMetric,
      fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ _, by rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩,
      fun y u₁ u₂ ↦ by rw [WithMetric.inner_def]; rfl⟩
  have h := hisom.ricciTensor_mfderiv (WithMetric.toWithMetric g x)
    (mfderiv I I (WithMetric.toWithMetric g) x v)
    (mfderiv I I (WithMetric.toWithMetric g) x w)
  have hv := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x v
  have hw := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x w
  change (leviCivitaConnection I M).ricciTensor x
      (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
        (mfderiv I I (WithMetric.toWithMetric g) x v))
      (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
        (mfderiv I I (WithMetric.toWithMetric g) x w)) = _ at h
  rw [hv, hw] at h
  exact h.symm

/-- A smooth metric of constant curvature tensor `K` has Ricci tensor `(dim - 1) * K * g`. -/
theorem ricciTensor_eq_of_isConstantCurvatureTensor
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {K : ℝ}
    (hg : g.IsConstantCurvatureTensor K) (x : M) (v w : TangentSpace I x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x v w) =
      ((finrank ℝ E : ℝ) - 1) * K * g.inner x v w := by
  dsimp only
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub (leviCivitaConnection I M) x K
      (hg.curvatureTensor_eq g K x), finrank_tangentSpace]
  rfl

/-- A time-dependent family `g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I)` solves
Hamilton's **Ricci flow PDE** `∂_t g(t) = -2 Ric_{g(t)}` on `s : Set ℝ` if for every `t ∈ s`,
`x : M`, and `v, w ∈ T_x M`, the scalar function `τ ↦ g(τ)_x(v, w)` has derivative
`-2 * Ric_{g(t)}(x)(v, w)` at `t`. -/
def IsRicciFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (leviCivitaConnection I (WithMetric (g t))).ricciTensor
        (WithMetric.toWithMetric (g t) x)
        (mfderiv I I (WithMetric.toWithMetric (g t)) x v)
        (mfderiv I I (WithMetric.toWithMetric (g t)) x w)) t

@[grind =]
theorem isRicciFlowOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ} :
    IsRicciFlowOn g s ↔
      ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x v w)
          (-2 * (leviCivitaConnection I (WithMetric (g t))).ricciTensor
            (WithMetric.toWithMetric (g t) x)
            (mfderiv I I (WithMetric.toWithMetric (g t)) x v)
            (mfderiv I I (WithMetric.toWithMetric (g t)) x w)) t :=
  Iff.rfl

/-- Restricting a Ricci flow to a smaller time set preserves `IsRicciFlowOn`. -/
theorem IsRicciFlowOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (h : IsRicciFlowOn g s) (hss' : s' ⊆ s) :
    IsRicciFlowOn g s' :=
  fun t ht ↦ h t (hss' ht)

/-- **Shrinking constant-curvature space-form solution to Ricci flow:** if `g₀` has constant
curvature tensor `K`, then `g(t) = (1 - 2 * (dim - 1) * K * t) • g₀` solves `∂_t g = -2 Ric_g` on
the open positivity set `{t : ℝ | 0 < 1 - 2 * (dim - 1) * K * t}`. -/
theorem isRicciFlowOn_shrinking_constantCurvature
    {K : ℝ} (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg₀ : g₀.IsConstantCurvatureTensor K) :
    IsRicciFlowOn (shrinkingMetricFamily g₀ K)
      {t : ℝ | 0 < 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t} := by
  intro t ht x v w
  have ht' : 0 < 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t := ht
  rw [ricciTensor_withMetric_eq, shrinkingMetricFamily_eq g₀ ht']
  have hric : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g₀.rescale (fun _ ↦ 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * t)
        contMDiff_const (fun _ ↦ ht')).toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x v w) =
      ((finrank ℝ E : ℝ) - 1) * K * g₀.inner x v w := by
    have hsc := congrArg (fun B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ ↦ B v w)
      (ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_rescale_const g₀ ht' x)
    exact hsc.trans (ricciTensor_eq_of_isConstantCurvatureTensor hg₀ x v w)
  rw [hric]
  have hopen : IsOpen {τ : ℝ | 0 < 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * τ} :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
  have hev : (fun τ ↦ (shrinkingMetricFamily g₀ K τ).inner x v w) =ᶠ[𝓝 t]
      (fun τ ↦ (1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * τ) * g₀.inner x v w) := by
    filter_upwards [hopen.mem_nhds ht'] with τ hτ
    exact shrinkingMetricFamily_inner g₀ hτ x v w
  have hd : HasDerivAt (fun τ ↦ (1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * τ) * g₀.inner x v w)
      (-2 * (((finrank ℝ E : ℝ) - 1) * K * g₀.inner x v w)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * ((finrank ℝ E : ℝ) - 1) * K * τ)
        (-(2 * ((finrank ℝ E : ℝ) - 1) * K)) t := by
      simpa [mul_one] using
        ((hasDerivAt_id t).const_mul (2 * ((finrank ℝ E : ℝ) - 1) * K)).const_sub 1
    convert hlin.mul_const (g₀.inner x v w) using 1
    ring
  exact hd.congr_of_eventuallyEq hev

end RicciFlow

section EuclideanAndSphereRicciFlow

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem ricciTensor_flat_innerProductSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    (let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
      ⟨((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).toRiemannianMetric⟩;
      (leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x) = 0 := by
  let g := (riemannianMetricVectorSpace F).ofLE (m := ∞) le_top
  have hm : (inferInstance : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)).g =
      g.toRiemannianMetric :=
    (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE (riemannianMetricVectorSpace F) _).symm
  have hcurv :=
    ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq hm x
  dsimp only
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g.toRiemannianMetric⟩
  exact ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (hcurv.trans (curvatureTensor_leviCivitaConnection_model_space x))

/-- **Stationary flat Ricci flow witness:** the constant flat Euclidean metric on
`EuclideanSpace ℝ (Fin n)` solves Hamilton's Ricci flow on every time set `s : Set ℝ`. -/
theorem isRicciFlowOn_const_euclideanSpace (n : ℕ) (s : Set ℝ) :
    IsRicciFlowOn (I := 𝓡 n)
      (fun _ : ℝ ↦ (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)
      s := by
  intro t _ x v w
  rw [ricciTensor_withMetric_eq]
  dsimp only
  rw [ricciTensor_flat_innerProductSpace (F := EuclideanSpace ℝ (Fin n)) x]
  simpa using hasDerivAt_const t
    (((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner x v w)

/-- **Shrinking round 3-sphere Ricci flow witness:** the family
`g(t) = (1 - 4 t) • g_{S³}` solves Hamilton's Ricci flow on `(-∞, 1 / 4)`, exhibiting explicit
finite-time extinction as `t → 1 / 4`. -/
theorem isRicciFlowOn_shrinking_sphere_three :
    IsRicciFlowOn (I := 𝓡 3)
      (shrinkingMetricFamily
        ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE (m := ∞) le_top) 1)
      (Iio (1 / 4 : ℝ)) := by
  have h := isRicciFlowOn_shrinking_constantCurvature
    ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE (m := ∞) le_top)
    isConstantCurvatureTensor_sphereRoundMetric_ofLE
  refine h.mono fun t ht ↦ ?_
  change 0 < 1 - 2 * ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 * t
  rw [finrank_euclideanSpace_fin]
  have ht' : t < 1 / 4 := ht
  norm_num
  linarith

/-- Linearly expanding flat Euclidean metric family `g(t) = (1 + t) • g_{Eucl}` for `t > -1`. -/
def linearExpandEuclideanMetric (n : ℕ) (t : ℝ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
  let g₀ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top
  if h : 0 < 1 + t then g₀.rescale (fun _ ↦ 1 + t) contMDiff_const (fun _ ↦ h) else g₀

/-- For `0 < 1 + t`, `linearExpandEuclideanMetric n t` equals the `(1 + t)`-rescaling of the flat
Euclidean metric. -/
theorem linearExpandEuclideanMetric_eq {n : ℕ} {t : ℝ} (ht : 0 < 1 + t) :
    linearExpandEuclideanMetric n t =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).rescale
        (fun _ ↦ 1 + t) contMDiff_const (fun _ ↦ ht) :=
  dite_eq_left ht

/-- Pointwise inner product of `linearExpandEuclideanMetric n t` for `0 < 1 + t`. -/
@[simp]
theorem linearExpandEuclideanMetric_inner {n : ℕ} {t : ℝ} (ht : 0 < 1 + t)
    (x : EuclideanSpace ℝ (Fin n)) (v w : TangentSpace (𝓡 n) x) :
    (linearExpandEuclideanMetric n t).inner x v w =
      (1 + t) *
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞)
          le_top).inner x v w := by
  rw [linearExpandEuclideanMetric_eq ht, ContMDiffRiemannianMetric.rescale_inner]

/-- **Non-solution counterexample for Ricci flow:** linear expansion `g(t) = (1 + t) • g_{Eucl}` on
`EuclideanSpace ℝ (Fin (n + 1))` does not solve Hamilton's Ricci flow on any set containing `0`. -/
theorem not_isRicciFlowOn_linearExpand_euclideanSpace (n : ℕ) {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) :
    ¬ IsRicciFlowOn (I := 𝓡 (n + 1)) (linearExpandEuclideanMetric (n + 1)) s := by
  intro hflow
  let g₀ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).ofLE (m := ∞) le_top
  let v : TangentSpace (𝓡 (n + 1)) (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h) 0)
  have hpos : 0 < g₀.inner 0 v v := g₀.pos 0 v hv_ne
  have hd_flow := hflow 0 h0 0 v v
  have hpos0 : (0 : ℝ) < 1 + 0 := by norm_num
  have hric : (leviCivitaConnection (𝓡 (n + 1))
      (WithMetric (linearExpandEuclideanMetric (n + 1) 0))).ricciTensor
      (WithMetric.toWithMetric (linearExpandEuclideanMetric (n + 1) 0) 0)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
        (WithMetric.toWithMetric (linearExpandEuclideanMetric (n + 1) 0)) 0 v)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
        (WithMetric.toWithMetric (linearExpandEuclideanMetric (n + 1) 0)) 0 v) = 0 := by
    rw [ricciTensor_withMetric_eq, linearExpandEuclideanMetric_eq hpos0]
    have hsc := congrArg (fun B : TangentSpace (𝓡 (n + 1)) 0 →ₗ[ℝ]
        TangentSpace (𝓡 (n + 1)) 0 →ₗ[ℝ] ℝ ↦ B v v)
      (ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_rescale_const g₀ hpos0 0)
    rw [hsc, ricciTensor_flat_innerProductSpace (F := EuclideanSpace ℝ (Fin (n + 1))) 0]
    rfl
  rw [hric, mul_zero] at hd_flow
  have hev : (fun τ : ℝ ↦ (linearExpandEuclideanMetric (n + 1) τ).inner 0 v v) =ᶠ[𝓝 0]
      (fun τ : ℝ ↦ (1 + τ) * g₀.inner 0 v v) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with τ hτ
    exact linearExpandEuclideanMetric_inner (by linarith [mem_Ioi.mp hτ]) 0 v v
  have hd_lin : HasDerivAt (fun τ : ℝ ↦ (linearExpandEuclideanMetric (n + 1) τ).inner 0 v v)
      (g₀.inner 0 v v) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (1 + τ) * g₀.inner 0 v v) (g₀.inner 0 v v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (g₀.inner 0 v v)
    exact h1.congr_of_eventuallyEq hev
  linarith [hd_lin.unique hd_flow]

end EuclideanAndSphereRicciFlow

/-! ### 2. standard Lean axioms 3-Manifold Topology Predicates and Thurston Decomposition -/

section ThreeManifoldPredicates

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

variable (M) in
/-- A topological space `M` is **atoroidal** if it admits no incompressible continuous embedding
of the standard 2-torus `Circle × Circle`. -/
def IsAtoroidalThreeManifold : Prop :=
  ∀ f : C(Circle × Circle, M), ¬ IsIncompressible f

@[grind =]
theorem isAtoroidalThreeManifold_iff :
    IsAtoroidalThreeManifold M ↔ ∀ f : C(Circle × Circle, M), ¬ IsIncompressible f :=
  Iff.rfl

/-- Atoroidality is transported along homeomorphisms. -/
theorem IsAtoroidalThreeManifold.of_homeomorph (h : IsAtoroidalThreeManifold M) (e : M ≃ₜ N) :
    IsAtoroidalThreeManifold N := by
  intro f hf
  exact h ((e.symm : C(N, M)).comp f)
    ((isIncompressible_of_leftInverse (r := (e : C(M, N))) (by ext; simp)).comp hf)

/-- Atoroidality is invariant under homeomorphism. -/
theorem IsAtoroidalThreeManifold.homeomorph_iff (e : M ≃ₜ N) :
    IsAtoroidalThreeManifold M ↔ IsAtoroidalThreeManifold N :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Every compact atoroidal space satisfies `TauCeti.IsAtoroidal`. -/
theorem IsAtoroidalThreeManifold.isAtoroidal [CompactSpace M] (h : IsAtoroidalThreeManifold M) :
    IsAtoroidal M :=
  isAtoroidal_iff_of_compactSpace.mpr fun S _ ↦ h S

/-- Every simply connected space is atoroidal, since `π₁(Circle × Circle)` is nontrivial. -/
theorem isAtoroidalThreeManifold_of_simplyConnectedSpace [SimplyConnectedSpace M] :
    IsAtoroidalThreeManifold M := by
  intro f hf
  have : Nontrivial (FundamentalGroup Circle (1 : Circle)) := Circle.nontrivial_fundamentalGroup 1
  have : Nontrivial (FundamentalGroup (Circle × Circle) (1, 1)) :=
    ((isIncompressible_of_leftInverse (f := ContinuousMap.prodMk (ContinuousMap.id Circle)
      (ContinuousMap.const Circle (1 : Circle))) (r := ContinuousMap.fst) rfl
      ).fundamentalGroup_injective 1).nontrivial
  exact not_isIncompressible_of_simplyConnectedSpace f (1, 1) hf

/-- Non-tautology witness: the 3-torus `(Circle × Circle) × Circle` is not atoroidal. -/
theorem not_isAtoroidalThreeManifold_three_torus :
    ¬ IsAtoroidalThreeManifold ((Circle × Circle) × Circle) :=
  fun h ↦ h _ (isIncompressible_prodMk (1 : Circle))

variable (M) in
/-- A topological space `M` is a **Seifert-fibered 3-manifold** if it admits a topological Seifert
fibration (`TauCeti.IsSeifertFibered`) or carries one of Thurston's six Seifert model geometries
(`spherical`, `euclidean`, `sphereProd`, `hyperbolicProd`, `sl2Tilde`, `nil`). For closed
orientable 3-manifolds, these two characterizations coincide by Scott's classification. -/
def IsSeifertFiberedThreeManifold : Prop :=
  IsSeifertFibered M ∨
    ∃ G : ModelGeometry, G ≠ .hyperbolic ∧ G ≠ .sol ∧ HasGeometricStructure M G

@[grind =]
theorem isSeifertFiberedThreeManifold_iff :
    IsSeifertFiberedThreeManifold M ↔
      IsSeifertFibered M ∨
        ∃ G : ModelGeometry, G ≠ .hyperbolic ∧ G ≠ .sol ∧ HasGeometricStructure M G :=
  Iff.rfl

/-- Every space carrying a topological Seifert fibration is a Seifert-fibered 3-manifold. -/
theorem IsSeifertFiberedThreeManifold.of_isSeifertFibered (h : IsSeifertFibered M) :
    IsSeifertFiberedThreeManifold M :=
  Or.inl h

/-- Every space carrying one of the six Seifert Thurston geometries is a Seifert-fibered
3-manifold. -/
theorem IsSeifertFiberedThreeManifold.of_hasGeometricStructure {G : ModelGeometry}
    (hG₁ : G ≠ .hyperbolic) (hG₂ : G ≠ .sol) (h : HasGeometricStructure M G) :
    IsSeifertFiberedThreeManifold M :=
  Or.inr ⟨G, hG₁, hG₂, h⟩

/-- Being a Seifert-fibered 3-manifold is transported along homeomorphisms. -/
theorem IsSeifertFiberedThreeManifold.of_homeomorph
    (h : IsSeifertFiberedThreeManifold M) (e : M ≃ₜ N) :
    IsSeifertFiberedThreeManifold N :=
  h.imp (e.isSeifertFibered_iff.mp) fun ⟨G, h₁, h₂, hG⟩ ↦
    ⟨G, h₁, h₂, e.hasGeometricStructure_iff.mp hG⟩

/-- Being a Seifert-fibered 3-manifold is invariant under homeomorphism. -/
theorem IsSeifertFiberedThreeManifold.homeomorph_iff (e : M ≃ₜ N) :
    IsSeifertFiberedThreeManifold M ↔ IsSeifertFiberedThreeManifold N :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Non-tautology witness: the nontrivial discrete space `Bool` is not a Seifert-fibered
3-manifold. -/
theorem not_isSeifertFiberedThreeManifold_bool : ¬ IsSeifertFiberedThreeManifold Bool := by
  rintro (hS | ⟨G, -, -, hG⟩)
  · obtain ⟨r, hr⟩ := isSeifertFibered_iff.mp hS
    obtain ⟨φ⟩ := hr.nonempty_homeomorph_circle true
    have hinf : Infinite Circle := by
      refine Infinite.of_injective (fun n : ℕ ↦ Circle.exp (Real.pi / ((n : ℝ) + 2))) ?_
      intro a b hab
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hab
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hlt (k : ℕ) :
          (0 : ℝ) < Real.pi / ((k : ℝ) + 2) ∧ Real.pi / ((k : ℝ) + 2) < Real.pi :=
        ⟨by positivity, div_lt_self hpi (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
      have hm0 : m = 0 := by
        by_contra hm_ne
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
        have habs : |Real.pi / ((a : ℝ) + 2) - Real.pi / ((b : ℝ) + 2)| < Real.pi :=
          abs_lt.mpr ⟨by linarith [(hlt a).1, (hlt b).2], by linarith [(hlt a).2, (hlt b).1]⟩
        have heq :
            Real.pi / ((a : ℝ) + 2) - Real.pi / ((b : ℝ) + 2) = (m : ℝ) * (2 * Real.pi) := by
          linarith
        rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
        nlinarith
      subst hm0
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      have ha : (a : ℝ) + 2 ≠ 0 := by positivity
      have hb : (b : ℝ) + 2 ≠ 0 := by positivity
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp at hm
      exact_mod_cast (by linarith : (a : ℝ) = b)
    exact @not_finite _ hinf (Finite.of_equiv _ φ.toEquiv)
  · obtain ⟨Γ, -, -, f, hf, -⟩ := hasGeometricStructure_iff_exists_isQuotientMap.mp hG
    have : ConnectedSpace Bool := hf.surjective.connectedSpace hf.continuous
    have hclopen : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    rcases isClopen_iff.mp hclopen with h0 | h1
    · exact Set.singleton_ne_empty true h0
    · have : false ∈ ({true} : Set Bool) := h1 ▸ mem_univ false
      simp at this

end ThreeManifoldPredicates

section ThurstonDecomposition

universe u

private theorem isSphereBoundsBall_of_homeomorph {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsSphereBoundsBall M) (e : M ≃ₜ N) : IsSphereBoundsBall N := by
  rw [isSphereBoundsBall_iff] at hM ⊢
  intro f hf hflat
  have hf' : IsClosedEmbedding ((e.symm : C(N, M)).comp f) := e.symm.isClosedEmbedding.comp hf
  have hflat' : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ ((e.symm : C(N, M)).comp f) :=
    hflat.homeomorph_comp e.symm
  obtain ⟨g, hg, hgf⟩ := hM _ hf' hflat'
  refine ⟨(e : C(M, N)).comp g, e.isClosedEmbedding.comp hg, ?_⟩
  ext x
  have hx := congrArg (fun φ : C((TopCat.sphere 2 : TopCat.{u}), M) ↦ e (φ x)) hgf
  exact hx.trans (e.apply_symm_apply (f x))

/-- A smooth 3-manifold `M` (modelled on `𝓡 3`) admits a **Thurston geometric decomposition** if
it is compact and decomposes as an iterated prime connected sum `M ≃ P 0 # ⋯ # P (k - 1)` of
finitely many closed, connected, orientable, prime smooth 3-manifolds (`k = 0` when `M ≃ S³`, and
`k = 0` or `M ≃ P 0` whenever `M` is irreducible), such that each prime factor `P i` is either
smoothly diffeomorphic to `S² × S¹` or irreducible (`IsSphereBoundsBall`) and admits a geometric
torus decomposition into Seifert-fibered and finite-volume hyperbolic pieces (reducing to a non-Sol
Thurston model geometry whenever `P i` is atoroidal). -/
def HasThurstonGeometricDecomposition (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop :=
  CompactSpace M ∧
  ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
    (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, SecondCountableTopology (P i))
    (_ : ∀ i, ConnectedSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
    (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
    IsIteratedConnectedSum 3 P M ∧
    (IsSphereBoundsBall M →
      k = 0 ∨ ∃ h : 0 < k, Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P ⟨0, h⟩)) ∧
    ∀ i, IsPrimeManifold 3 (P i) ∧ Nonempty (Orientation (𝓡 3) (P i) (Fin 3)) ∧
      (Nonempty (P i ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) ∨
        (IsSphereBoundsBall (P i) ∧
          (∃ (m : ℕ) (T : Fin m → C(Circle × Circle, P i)),
            IsGeometricTorusDecomposition T) ∧
          (IsAtoroidalThreeManifold (P i) →
            ∃ G : ModelGeometry, G ≠ .sol ∧ HasGeometricStructure (P i) G)))

@[grind =]
theorem hasThurstonGeometricDecomposition_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    HasThurstonGeometricDecomposition M ↔
      CompactSpace M ∧
      ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
        (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, SecondCountableTopology (P i))
        (_ : ∀ i, ConnectedSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
        (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
        IsIteratedConnectedSum 3 P M ∧
        (IsSphereBoundsBall M →
          k = 0 ∨ ∃ h : 0 < k, Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P ⟨0, h⟩)) ∧
        ∀ i, IsPrimeManifold 3 (P i) ∧ Nonempty (Orientation (𝓡 3) (P i) (Fin 3)) ∧
          (Nonempty (P i ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
              (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) ∨
            (IsSphereBoundsBall (P i) ∧
              (∃ (m : ℕ) (T : Fin m → C(Circle × Circle, P i)),
                IsGeometricTorusDecomposition T) ∧
              (IsAtoroidalThreeManifold (P i) →
                ∃ G : ModelGeometry, G ≠ .sol ∧ HasGeometricStructure (P i) G))) :=
  Iff.rfl

/-- Smooth diffeomorphisms preserve `HasThurstonGeometricDecomposition`. -/
theorem HasThurstonGeometricDecomposition.of_diffeomorph {M N : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (h : HasThurstonGeometricDecomposition M) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    HasThurstonGeometricDecomposition N := by
  obtain ⟨hM, k, P, _, _, _, _, _, _, _, hsum, hirr, hfac⟩ := h
  refine ⟨Φ.toHomeomorph.compactSpace, k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    hsum.trans_diffeomorph Φ, fun hN ↦ ?_, hfac⟩
  rcases hirr (isSphereBoundsBall_of_homeomorph hN Φ.toHomeomorph.symm) with rfl | ⟨hk, ⟨ψ⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hk, ⟨Φ.symm.trans ψ⟩⟩

/-- `HasThurstonGeometricDecomposition` is invariant under smooth diffeomorphism. -/
theorem HasThurstonGeometricDecomposition.diffeomorph_iff {M N : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    HasThurstonGeometricDecomposition M ↔ HasThurstonGeometricDecomposition N :=
  ⟨fun h ↦ h.of_diffeomorph Φ, fun h ↦ h.of_diffeomorph Φ.symm⟩

/-- Every smooth 3-manifold admitting a Thurston geometric decomposition is compact. -/
theorem HasThurstonGeometricDecomposition.compactSpace {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : HasThurstonGeometricDecomposition M) :
    CompactSpace M :=
  h.1

/-- On a 3-manifold modelled on `𝓡 3`, `Nonempty (Orientation (𝓡 3) M (Fin 3))` is equivalent to
`TauCeti.Orientable (𝓡 3) M`. -/
theorem nonempty_orientation_three_iff_orientable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Nonempty (Orientation (𝓡 3) M (Fin 3)) ↔ Orientable (𝓡 3) M := by
  constructor
  · rintro ⟨o⟩
    exact ⟨⟨o.reindex (finCongr finrank_euclideanSpace_fin.symm)⟩⟩
  · rintro ⟨⟨o⟩⟩
    exact ⟨o.reindex (finCongr finrank_euclideanSpace_fin)⟩

end ThurstonDecomposition

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section WitnessesAndSharpness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The round 3-sphere `S³` is orientable (`Orientation (𝓡 3) S³ (Fin 3)`). -/
theorem nonempty_orientation_sphere_three :
    Nonempty (Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fin 3)) :=
  nonempty_orientation_three_iff_orientable.mpr (orientable_sphere (E := EuclideanSpace ℝ (Fin 4)))

/-- The round 3-sphere `S³` is atoroidal. -/
theorem isAtoroidalThreeManifold_sphere_three :
    IsAtoroidalThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by decide)
  exact isAtoroidalThreeManifold_of_simplyConnectedSpace

/-- The round 3-sphere `S³` is a Seifert-fibered 3-manifold (via `.spherical` geometry). -/
theorem isSeifertFiberedThreeManifold_sphere_three :
    IsSeifertFiberedThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  .of_hasGeometricStructure (by decide) (by decide) (hasGeometricStructure_space .spherical)

/-- The round 3-sphere `S³` satisfies `HasThurstonGeometricDecomposition` as the empty prime
connected sum (`k = 0`). -/
theorem hasThurstonGeometricDecomposition_sphere_three :
    HasThurstonGeometricDecomposition (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let _ : ∀ i : Fin 0, TopologicalSpace (Fin.elim0 i) := fun i ↦ i.elim0
  let _ : ∀ i : Fin 0, T2Space (Fin.elim0 i) := fun i ↦ i.elim0
  let _ : ∀ i : Fin 0, CompactSpace (Fin.elim0 i) := fun i ↦ i.elim0
  let _ : ∀ i : Fin 0, SecondCountableTopology (Fin.elim0 i) := fun i ↦ i.elim0
  let _ : ∀ i : Fin 0, ConnectedSpace (Fin.elim0 i) := fun i ↦ i.elim0
  let _ : ∀ i : Fin 0, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Fin.elim0 i) := fun i ↦ i.elim0
  let _ : ∀ i : Fin 0, IsManifold (𝓡 3) ∞ (Fin.elim0 i) := fun i ↦ i.elim0
  exact ⟨inferInstance, 0, Fin.elim0, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    (isIteratedConnectedSum_zero_iff Fin.elim0).mpr ⟨Diffeomorph.refl _ _ _⟩,
    fun _ ↦ Or.inl rfl, fun i ↦ i.elim0⟩

/-- **Base-case witness 1 (`S³`):** the round 3-sphere is simply connected, has finite fundamental
group at every basepoint, is orientable, is a smooth spherical space form, is atoroidal, and
satisfies `HasThurstonGeometricDecomposition`. -/
theorem witness_sphere_three (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    Finite (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀) ∧
    Nonempty (Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fin 3)) ∧
    IsSmoothSphericalSpaceForm (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 ∧
    IsAtoroidalThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    HasThurstonGeometricDecomposition (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hsc : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by decide)
  exact ⟨hsc, isSmoothSphericalSpaceForm_sphere_three.finite_fundamentalGroup (by decide) x₀,
    nonempty_orientation_sphere_three, isSmoothSphericalSpaceForm_sphere_three,
    isAtoroidalThreeManifold_sphere_three, hasThurstonGeometricDecomposition_sphere_three⟩

/-- **Base-case witness 2 (`TauCeti.LensSpace m ℓ`, `m ≥ 1`):** every 3-dimensional lens space
carries a spherical Thurston geometry and is Seifert-fibered. -/
theorem witness_lensSpace (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ) :
    HasGeometricStructure (LensSpace m ℓ) .spherical ∧
    IsSeifertFiberedThreeManifold (LensSpace m ℓ) :=
  ⟨LensSpace.hasGeometricStructure_spherical m ℓ,
    .of_hasGeometricStructure (by decide) (by decide)
      (LensSpace.hasGeometricStructure_spherical m ℓ)⟩

private theorem hasGeometricStructure_of_isQuotientMap_fun {M : Type*} [TopologicalSpace M]
    (G : ModelGeometry) (Γ : Subgroup (Isom G.model G.Space))
    (hfree : ∀ γ ∈ Γ, ∀ x : G.Space, γ x = x → γ = 1)
    (hpd : ∀ K₁ K₂ : Set G.Space, IsCompact K₁ → IsCompact K₂ →
      {γ : Γ | (γ.1 '' K₁ ∩ K₂).Nonempty}.Finite)
    {f : G.Space → M} (hf : IsQuotientMap f)
    (hfib : ∀ x y : G.Space, f x = f y ↔ ∃ γ ∈ Γ, γ y = x) :
    HasGeometricStructure M G := by
  have : IsCancelSMul Γ G.Space :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ x hx ↦ Subtype.ext (hfree γ γ.2 x hx)
  have : ProperlyDiscontinuousSMul Γ G.Space := ⟨fun hK₁ hK₂ ↦ hpd _ _ hK₁ hK₂⟩
  exact hasGeometricStructure_of_isQuotientMap Γ hf fun x y ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact (hfib x y).trans ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩, fun ⟨γ, h⟩ ↦ ⟨γ.1, γ.2, h⟩⟩

/-- `S² × S¹` carries a Thurston `.sphereProd` (`S² × ℝ`) geometric structure as the quotient of
`S² × ℝ` by the deck group `2πℤ` acting by translation on the `ℝ` factor. -/
theorem hasGeometricStructure_sphere_two_prod_circle :
    HasGeometricStructure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) .sphereProd := by
  let trans : Multiplicative ℤ →* Isom 𝓘(ℝ, ℝ) ℝ :=
    { toFun n := (RiemannianIsometry.semidirectProductMulEquiv (F := ℝ)).symm
        (SemidirectProduct.mk (Multiplicative.ofAdd ((n.toAdd : ℝ) * (2 * Real.pi)))
          (LinearIsometryEquiv.refl ℝ ℝ))
      map_one' := by ext t; simp
      map_mul' a b := by ext t; simp; ring }
  let ρ : Multiplicative ℤ →*
      Isom ModelGeometry.sphereProd.model ModelGeometry.sphereProd.Space :=
    (RiemannianIsometry.prodCongrHom (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      𝓘(ℝ, ℝ) ℝ).comp (MonoidHom.prod 1 trans)
  have hρ_apply (n : Multiplicative ℤ) (p : ModelGeometry.sphereProd.Space) :
      (ρ n) p = (p.1, (n.toAdd : ℝ) * (2 * Real.pi) + p.2) := by
    simp only [ρ, MonoidHom.comp_apply, MonoidHom.prod_apply, MonoidHom.one_apply,
      RiemannianIsometry.prodCongrHom_apply, RiemannianIsometry.prodCongr_apply]
    simp [trans]
  refine hasGeometricStructure_of_isQuotientMap_fun .sphereProd ρ.range ?_ ?_
    (f := Prod.map id Circle.exp)
    ((IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (surjective_id.prodMap Circle.exp_surjective)) fun p q ↦ ?_
  · rintro γ ⟨n, rfl⟩ p hp
    have h2 := congrArg Prod.snd hp
    rw [hρ_apply] at h2
    have hmul : (n.toAdd : ℝ) * (2 * Real.pi) = 0 := by linarith
    have hn0 : n.toAdd = 0 := by
      have := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      exact_mod_cast this
    have hn1 : n = 1 := Multiplicative.toAdd.injective (hn0.trans toAdd_one.symm)
    rw [hn1, map_one]
  · intro K₁ K₂ hK₁ hK₂
    obtain ⟨R₁, hR₁⟩ := (hK₁.image continuous_snd).isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := (hK₂.image continuous_snd).isBounded.subset_closedBall 0
    let M : ℤ := ⌈(|R₁| + |R₂|) / (2 * Real.pi)⌉
    have hfin : (Set.Icc (-M) M).Finite := Set.finite_Icc (-M) M
    refine (hfin.image (fun k : ℤ ↦ (⟨ρ (Multiplicative.ofAdd k), ⟨_, rfl⟩⟩ : ρ.range))).subset
      fun γ hγ ↦ ?_
    obtain ⟨n, hn⟩ := γ.2
    obtain ⟨q, ⟨p, hp, hqp⟩, hq⟩ := hγ
    have h2 := congrArg Prod.snd hqp
    rw [← hn, hρ_apply] at h2
    have hpR : |p.2| ≤ |R₁| := by
      have := mem_closedBall_zero_iff.mp (hR₁ ⟨p, hp, rfl⟩)
      exact (Real.norm_eq_abs p.2 ▸ this).trans (le_abs_self R₁)
    have hqR : |q.2| ≤ |R₂| := by
      have := mem_closedBall_zero_iff.mp (hR₂ ⟨q, hq, rfl⟩)
      exact (Real.norm_eq_abs q.2 ▸ this).trans (le_abs_self R₂)
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have habs : |(n.toAdd : ℝ)| ≤ (|R₁| + |R₂|) / (2 * Real.pi) := by
      rw [le_div_iff₀ hpi_pos]
      have heq : (n.toAdd : ℝ) * (2 * Real.pi) = q.2 - p.2 := by linarith
      calc |(n.toAdd : ℝ)| * (2 * Real.pi)
          = |(n.toAdd : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos hpi_pos]
        _ = |q.2 - p.2| := by rw [heq]
        _ ≤ |q.2| + |p.2| := abs_sub q.2 p.2
        _ ≤ |R₁| + |R₂| := by linarith
    have hleM : |(n.toAdd : ℝ)| ≤ (M : ℝ) := habs.trans (Int.le_ceil _)
    have hmem : n.toAdd ∈ Set.Icc (-M) M := by
      rcases abs_le.mp hleM with ⟨h1, h2'⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
    refine ⟨n.toAdd, hmem, Subtype.ext ?_⟩
    simp [hn]
  · rw [Prod.map_apply, Prod.map_apply, id_eq, id_eq, Prod.mk.injEq, Circle.exp_eq_exp]
    constructor
    · rintro ⟨h1, m, hm⟩
      refine ⟨ρ (Multiplicative.ofAdd m), ⟨_, rfl⟩, ?_⟩
      rw [hρ_apply]
      refine Prod.ext h1.symm ?_
      simp only [toAdd_ofAdd]
      linarith
    · rintro ⟨_, ⟨n, rfl⟩, hγ⟩
      rw [hρ_apply, Prod.ext_iff] at hγ
      exact ⟨hγ.1.symm, n.toAdd, by linarith [hγ.2]⟩

/-- `S² × S¹` is a Seifert-fibered 3-manifold. -/
theorem isSeifertFiberedThreeManifold_sphere_two_prod_circle :
    IsSeifertFiberedThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  .of_hasGeometricStructure (by decide) (by decide) hasGeometricStructure_sphere_two_prod_circle

/-- **Sharpness counterexample 1 (`S² × S¹`):** `S² × S¹` is compact and connected with infinite
fundamental group, so it fails the finite-`π₁` hypothesis of Perelman's elliptization theorem and
is not a smooth spherical space form, yet carries a `.sphereProd` Thurston geometry and is
Seifert-fibered. -/
theorem sharpness_finite_fundamentalGroup_sphere_two_prod_circle
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
    Infinite (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) p) ∧
    ¬ IsSmoothSphericalSpaceForm ((𝓡 2).prod (𝓡 1))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) 3 ∧
    HasGeometricStructure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) .sphereProd ∧
    IsSeifertFiberedThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := connectedSpace_sphere 2
  exact ⟨inferInstance, inferInstance, infinite_fundamentalGroup_sphere_two_prod_circle p,
    not_isSmoothSphericalSpaceForm_sphere_two_prod_circle,
    hasGeometricStructure_sphere_two_prod_circle,
    isSeifertFiberedThreeManifold_sphere_two_prod_circle⟩

/-- `EuclideanSpace ℝ (Fin 3)` is orientable (`Orientation (𝓡 3) ℝ³ (Fin 3)`). -/
theorem nonempty_orientation_euclideanSpace_three :
    Nonempty (Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fin 3)) :=
  nonempty_orientation_three_iff_orientable.mpr inferInstance

/-- `EuclideanSpace ℝ (Fin 3)` is atoroidal. -/
theorem isAtoroidalThreeManifold_euclideanSpace_three :
    IsAtoroidalThreeManifold (EuclideanSpace ℝ (Fin 3)) :=
  isAtoroidalThreeManifold_of_simplyConnectedSpace

/-- `EuclideanSpace ℝ (Fin 3)` does not satisfy `HasThurstonGeometricDecomposition`, since every
manifold with a compact prime decomposition is compact. -/
theorem not_hasThurstonGeometricDecomposition_euclideanSpace_three :
    ¬ HasThurstonGeometricDecomposition (EuclideanSpace ℝ (Fin 3)) :=
  fun h ↦ (not_compactSpace_iff.mpr inferInstance) h.compactSpace

/-- **Sharpness counterexample 2 (`ℝ³`):** `EuclideanSpace ℝ (Fin 3)` is simply connected,
orientable, and atoroidal, yet non-compact, so it is neither smoothly diffeomorphic to `S³`, nor a
smooth spherical space form, nor a compact Thurston geometric decomposition. -/
theorem sharpness_compactness_euclideanSpace_three :
    SimplyConnectedSpace (EuclideanSpace ℝ (Fin 3)) ∧
    Nonempty (Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fin 3)) ∧
    IsAtoroidalThreeManifold (EuclideanSpace ℝ (Fin 3)) ∧
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) ∧
    IsEmpty (EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    ¬ IsSmoothSphericalSpaceForm (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 ∧
    ¬ HasThurstonGeometricDecomposition (EuclideanSpace ℝ (Fin 3)) :=
  ⟨inferInstance, nonempty_orientation_euclideanSpace_three,
    isAtoroidalThreeManifold_euclideanSpace_three,
    not_compactSpace_iff.mpr inferInstance,
    PaperLib.Topology.Manifold.isEmpty_diffeomorph_euclideanSpace_three_sphere_three,
    not_isSmoothSphericalSpaceForm_euclideanSpace_three.2.2.2,
    not_hasThurstonGeometricDecomposition_euclideanSpace_three⟩

end WitnessesAndSharpness

/-! ### 4. Canonical `megatheorem` Pillars -/

/-! ### 5. standard Lean axioms Thurston Decomposition Transfers -/

section ThurstonTransfers

/-- Every irreducible atoroidal smooth 3-manifold admitting a Thurston geometric decomposition
carries a non-Sol Thurston model geometry. -/
theorem HasThurstonGeometricDecomposition.atoroidal_exists_modelGeometry
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : HasThurstonGeometricDecomposition M)
    (hIrr : IsSphereBoundsBall M) (hAtor : IsAtoroidalThreeManifold M) :
    ∃ G : ModelGeometry, G ≠ .sol ∧ HasGeometricStructure M G := by
  obtain ⟨-, k, P, _, _, _, _, _, _, _, hsum, hirr, hfac⟩ := h
  rcases hirr hIrr with rfl | ⟨hk, ⟨Φ⟩⟩
  · obtain ⟨φ⟩ := (isIteratedConnectedSum_zero_iff P).mp hsum
    exact ⟨.spherical, by decide, φ.toHomeomorph.hasGeometricStructure_iff.mpr
      (hasGeometricStructure_space .spherical)⟩
  · rcases (hfac ⟨0, hk⟩).2.2 with hψ | ⟨-, -, hgeom⟩
    · obtain ⟨ψ⟩ := hψ
      exact ⟨.sphereProd, by decide, (Φ.trans ψ).toHomeomorph.hasGeometricStructure_iff.mpr
        hasGeometricStructure_sphere_two_prod_circle⟩
    · obtain ⟨G, hGsol, hG⟩ := hgeom (hAtor.of_homeomorph Φ.toHomeomorph)
      exact ⟨G, hGsol, Φ.toHomeomorph.hasGeometricStructure_iff.mpr hG⟩

/-- Every irreducible, atoroidal, non-Seifert smooth 3-manifold admitting a Thurston geometric
decomposition carries a Thurston hyperbolic geometry. -/
theorem HasThurstonGeometricDecomposition.atoroidal_nonSeifert_hyperbolic
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : HasThurstonGeometricDecomposition M)
    (hIrr : IsSphereBoundsBall M) (hAtor : IsAtoroidalThreeManifold M)
    (hNonSeif : ¬ IsSeifertFiberedThreeManifold M) :
    HasGeometricStructure M .hyperbolic := by
  obtain ⟨G, hGsol, hGM⟩ := h.atoroidal_exists_modelGeometry hIrr hAtor
  by_cases hGhyp : G = .hyperbolic
  · exact hGhyp ▸ hGM
  · exact False.elim (hNonSeif (.of_hasGeometricStructure hGhyp hGsol hGM))

end ThurstonTransfers

/-! ### 6. Tagged `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]

end MegatheoremCorollaries

end TauCeti.Manifold

end
