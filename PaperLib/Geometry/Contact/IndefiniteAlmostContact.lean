module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Indefinite Almost Contact Metric Manifolds and Semi-Symmetric Non-Metric Connections

This module develops smooth indefinite almost contact metric structures `(φ, ξ, η, g)` over
pseudo-Riemannian metrics `ContMDiffNondegenerateMetric` of arbitrary signature, indefinite
cosymplectic and nearly cosymplectic structures together with the structural operator
`H̄_x u = φ_x ((∇⁰_ξ φ)_x u)` and its six fundamental identities, semi-symmetric non-metric (SSNM)
connections `∇_X Y = ∇⁰_X Y + η(Y) X` with Koszul uniqueness, curvature transformation formula, and
space-form rigidity in dimension `≥ 3` (concrete `5`-dimensional cosymplectic, Kenmotsu, and
strictly nearly cosymplectic manifold models are constructed in sibling `Geometry.Contact` leaves).

## Main declarations
- `Manifold.IndefiniteAlmostContactMetric`: smooth almost contact structure `(φ, ξ, η)`
  compatible with a `ContMDiffNondegenerateMetric` `g`.
- `Manifold.IndefiniteAlmostContactMetric.covDerivPhi`, `IsCosymplectic`,
  `IsNearlyCosymplectic`, `nearlyCosymplecticOp`: covariant derivative of `φ`, cosymplectic and
  nearly cosymplectic predicates, and `H̄ = φ ∘ (∇⁰_ξ φ)` with its six structural identities.
- `Manifold.IndefiniteAlmostContactMetric.IsSemiSymmetricNonMetricConn`,
  `ssnmPerturbation`, `semiSymmetricNonMetricConn`,
  `isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn`,
  `eq_semiSymmetricNonMetricConn_of_isSemiSymmetricNonMetricConn`,
  `curvatureOperator_semiSymmetricNonMetricConn`, `curvatureTensor_semiSymmetricNonMetricConn`,
  `eq_zero_of_ssnm_constant_curvature`: existence, smoothness, Koszul uniqueness, curvature, and
  ambient space-form rigidity of semi-symmetric non-metric connections.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

/-! ### 1. Smooth Indefinite Almost Contact Metric Structures -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A smooth indefinite almost contact metric structure `(φ, ξ, η, g)` on `(M, I)` equipped with a
smooth nondegenerate metric `g` of arbitrary signature assigns a pointwise
`TauCeti.AlmostContactStructure (TangentSpace I x)` such that `ξ` is smooth, `φ` preserves smooth
vector fields, and `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
structure IndefiniteAlmostContactMetric where
  /-- The underlying pointwise almost contact structure at each point of `M`. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- Smoothness of the characteristic vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of the `(1, 1)`-tensor field `φ`, acting on smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toAlmostContact x).φ (X x))
  /-- Indefinite metric compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    g x ((toAlmostContact x).φ u) ((toAlmostContact x).φ v) =
      g x u v - (toAlmostContact x).η u * (toAlmostContact x).η v

end Definition

namespace IndefiniteAlmostContactMetric

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- The `(1, 1)`-tensor field `φ` of an indefinite almost contact metric structure at `x : M`. -/
def φ (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ

/-- The characteristic (Reeb) vector field `ξ` of an indefinite almost contact metric structure. -/
def ξ (S : IndefiniteAlmostContactMetric I M g) (x : M) : TangentSpace I x :=
  (S.toAlmostContact x).ξ

/-- The structure `1`-form `η` of an indefinite almost contact metric structure at `x : M`. -/
def η (S : IndefiniteAlmostContactMetric I M g) (x : M) : Module.Dual ℝ (TangentSpace I x) :=
  (S.toAlmostContact x).η

theorem φ_def (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    S.φ x = (S.toAlmostContact x).φ := by rfl

theorem ξ_def (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    S.ξ x = (S.toAlmostContact x).ξ := by rfl

theorem η_def (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    S.η x = (S.toAlmostContact x).η := by rfl

/-- Smoothness of the characteristic vector field `S.ξ`. -/
theorem contMDiff_ξ_section (S : IndefiniteAlmostContactMetric I M g) : CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ

/-- Two indefinite almost contact metric structures with the same pointwise `(φ, ξ, η)` are
equal. -/
@[ext]
theorem ext {S₁ S₂ : IndefiniteAlmostContactMetric I M g}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  funext x; exact TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x)

@[simp, grind =]
theorem φ_apply_φ (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x := (S.toAlmostContact x).φ_apply_φ u

@[simp, grind =]
theorem η_ξ (S : IndefiniteAlmostContactMetric I M g) (x : M) : S.η x (S.ξ x) = 1 :=
  (S.toAlmostContact x).η_ξ

@[simp, grind =]
theorem φ_ξ (S : IndefiniteAlmostContactMetric I M g) (x : M) : S.φ x (S.ξ x) = 0 :=
  (S.toAlmostContact x).φ_ξ

@[simp, grind =]
theorem η_φ (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u

/-- Indefinite metric compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
@[grind =]
theorem apply_φ_φ (S : IndefiniteAlmostContactMetric I M g) (x : M) (u v : TangentSpace I x) :
    g x (S.φ x u) (S.φ x v) = g x u v - S.η x u * S.η x v := S.metric_φ_φ x u v

@[simp, grind =]
theorem apply_ξ_right (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    g x u (S.ξ x) = S.η x u := by
  have h := S.apply_φ_φ x u (S.ξ x); rw [S.φ_ξ, map_zero, S.η_ξ, mul_one] at h; linarith

@[simp, grind =]
theorem apply_ξ_left (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    g x (S.ξ x) u = S.η x u := by rw [g.apply_comm, S.apply_ξ_right]

/-- The characteristic vector field `ξ` is spacelike of unit squared norm `g(ξ, ξ) = 1`. -/
@[grind =]
theorem apply_ξ_self (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    g x (S.ξ x) (S.ξ x) = 1 := by rw [S.apply_ξ_right, S.η_ξ]

/-- `g`-skew-adjointness of `φ` in the left slot: `g(φ u, v) = -g(u, φ v)`. -/
theorem apply_φ_left (S : IndefiniteAlmostContactMetric I M g) (x : M) (u v : TangentSpace I x) :
    g x (S.φ x u) v = -g x u (S.φ x v) := by
  have h := S.apply_φ_φ x u (S.φ x v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, map_add, map_neg, map_smul, S.apply_ξ_right,
    S.η_φ, smul_eq_mul, mul_zero, add_zero] at h
  linarith

/-- `g`-skew-adjointness of `φ` in the right slot: `g(u, φ v) = -g(φ u, v)`. -/
theorem apply_φ_right (S : IndefiniteAlmostContactMetric I M g) (x : M) (u v : TangentSpace I x) :
    g x u (S.φ x v) = -g x (S.φ x u) v := by rw [S.apply_φ_left, neg_neg]

@[simp, grind =]
theorem apply_φ_self (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    g x (S.φ x u) u = 0 := by
  have h := S.apply_φ_left x u u; rw [g.apply_comm x u (S.φ x u)] at h; linarith

/-- The continuous linear `1`-form `η_x : T_x M →L[ℝ] ℝ`, continuous via metric duality with `ξ`. -/
def ηCLM (S : IndefiniteAlmostContactMetric I M g) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  ContinuousLinearMap.mk (S.η x) ((g x (S.ξ x)).continuous.congr fun u ↦ S.apply_ξ_left x u)

theorem ηCLM_def (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    (S.ηCLM x).toLinearMap = S.η x := by rfl

@[simp, grind =]
theorem ηCLM_apply (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    S.ηCLM x u = S.η x u := by rfl

/-- `S.ηCLM x` coincides with the metric contraction `g x (S.ξ x)`. -/
theorem ηCLM_eq_apply_ξ (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    S.ηCLM x = g x (S.ξ x) := by ext u; simp

/-- Smoothness of `S.ηCLM` as a section of the cotangent bundle `Hom(TM, ℝ)`. -/
theorem contMDiff_ηCLM (S : IndefiniteAlmostContactMetric I M g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.ηCLM x)) := by
  have heq : S.ηCLM = fun x ↦ g x (S.ξ x) := funext S.ηCLM_eq_apply_ξ
  rw [heq]; exact g.contMDiff.clm_bundle_apply S.contMDiff_ξ_section

/-- Smoothness of the scalar function `x ↦ η_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_η_apply (S : IndefiniteAlmostContactMetric I M g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := fun x ↦
  (contMDiffAt_totalSpace_iff.mp
    ((S.contMDiff_ηCLM x).clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) (hX x))).2

/-- Differentiability at `x` of the characteristic vector field `ξ`. -/
theorem mdifferentiableAt_ξ (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    MDiffAt (T% S.ξ) x := (S.contMDiff_ξ_section x).mdifferentiableAt (by simp)

/-- Differentiability at `x` of `y ↦ η_y (Y y)` for any vector field `Y` differentiable at `x`. -/
theorem mdifferentiableAt_η_apply (S : IndefiniteAlmostContactMetric I M g)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ S.η y (Y y)) x := by
  have hfun : (fun y ↦ S.η y (Y y)) = fun y ↦ g y (Y y) (S.ξ y) :=
    funext fun y ↦ (S.apply_ξ_right y (Y y)).symm
  rw [hfun]; exact g.mdifferentiableAt_apply hY (S.mdifferentiableAt_ξ x)

/-- For any `g`-compatible connection `cov₀`, `∇⁰_u ξ` is `g`-orthogonal to `ξ`:
`η(∇⁰_u ξ) = 0`. -/
theorem η_covDeriv_ξ {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hMC : g.IsMetricCompatible cov₀) (x : M) (u : TangentSpace I x) :
    S.η x (cov₀ S.ξ x u) = 0 := by
  have hm := hMC.mvfderiv_eq (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x) u
  have hconst : (fun y ↦ g y (S.ξ y) (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.apply_ξ_self
  rw [hconst, mvfderiv_const, zero_apply, S.apply_ξ_right, S.apply_ξ_left] at hm; linarith

end Pointwise

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- The `(1, 1)`-tensor field `φ` at `x : M` packaged as a continuous linear endomorphism. -/
def φCLM (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x := by
  let _ := FiberBundle.t2Space E (TangentSpace I) x
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  exact (S.φ x).toContinuousLinearMap

theorem φCLM_def (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    (S.φCLM x).toLinearMap = S.φ x := by ext u; simp [φCLM]

@[simp, grind =]
theorem φCLM_apply (S : IndefiniteAlmostContactMetric I M g) (x : M) (u : TangentSpace I x) :
    S.φCLM x u = S.φ x u := by simp [φCLM]

/-- Smoothness of `S.φCLM` as a section of the endomorphism bundle `Hom(TM, TM)`. -/
theorem contMDiff_φCLM [T2Space M] (S : IndefiniteAlmostContactMetric I M g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.φCLM x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff S.φCLM).2 fun _ hX ↦ by
    simpa [φCLM_apply, φ_def] using S.contMDiff_φ_apply hX

/-- Differentiability at `x` of `S.φCLM` as a section of `Hom(TM, TM)`. -/
theorem mdifferentiableAt_φCLM [T2Space M] (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.φCLM y)) x :=
  (S.contMDiff_φCLM x).mdifferentiableAt (by simp)

/-! ### 2. Indefinite Nearly Cosymplectic Manifolds and Structural Operator `H̄` -/

/-- The covariant derivative `(∇⁰ φ)_x : T_x M →L[ℝ] T_x M →L[ℝ] T_x M` of `φ` with respect to a
connection `cov₀`, defined via the induced connection `cov₀.hom cov₀` on `Hom(TM, TM)`. -/
def covDerivPhi (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov₀.hom cov₀ S.φCLM x

theorem covDerivPhi_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    S.covDerivPhi cov₀ x = cov₀.hom cov₀ S.φCLM x := by rfl

/-- Evaluation formula `(∇⁰_u φ) (Y x) = ∇⁰_u (φ Y) - φ (∇⁰_u Y)` for any `Y` differentiable at
`x`. -/
theorem covDerivPhi_apply [T2Space M] (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.covDerivPhi cov₀ x u (Y x) =
      cov₀ (fun y ↦ S.φ y (Y y)) x u - S.φ x (cov₀ Y x u) := by
  simpa [covDerivPhi_def, φCLM_apply] using cov₀.hom_apply cov₀ (S.mdifferentiableAt_φCLM x) hY u

/-- An indefinite almost contact metric structure `S` is *cosymplectic* with respect to `cov₀` if
`∇⁰ φ = 0` everywhere on `M`. -/
def IsCosymplectic (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ x (u v : TangentSpace I x), S.covDerivPhi cov₀ x u v = 0

theorem isCosymplectic_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsCosymplectic cov₀ ↔ ∀ x (u v : TangentSpace I x), S.covDerivPhi cov₀ x u v = 0 := Iff.rfl

@[simp, grind =]
theorem isCosymplectic_iff (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsCosymplectic cov₀ ↔ ∀ x (u v : TangentSpace I x), S.covDerivPhi cov₀ x u v = 0 := Iff.rfl

/-- An indefinite almost contact metric structure `S` is *nearly cosymplectic* with respect to
`cov₀` if `(∇⁰_u φ) v + (∇⁰_v φ) u = 0` for all tangent vectors `u, v`. -/
def IsNearlyCosymplectic (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ x (u v : TangentSpace I x), S.covDerivPhi cov₀ x u v + S.covDerivPhi cov₀ x v u = 0

theorem isNearlyCosymplectic_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsNearlyCosymplectic cov₀ ↔
      ∀ x (u v : TangentSpace I x), S.covDerivPhi cov₀ x u v + S.covDerivPhi cov₀ x v u = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isNearlyCosymplectic_iff (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsNearlyCosymplectic cov₀ ↔
      ∀ x (u v : TangentSpace I x), S.covDerivPhi cov₀ x u v + S.covDerivPhi cov₀ x v u = 0 :=
  Iff.rfl

/-- Every cosymplectic indefinite almost contact metric structure is nearly cosymplectic. -/
theorem IsCosymplectic.isNearlyCosymplectic {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (hC : S.IsCosymplectic cov₀) :
    S.IsNearlyCosymplectic cov₀ := fun x u v ↦ by rw [hC x u v, hC x v u, add_zero]

/-- On a nearly cosymplectic manifold, `(∇⁰_u φ) u = 0` for every tangent vector `u`. -/
theorem IsNearlyCosymplectic.covDerivPhi_self {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u : TangentSpace I x) :
    S.covDerivPhi cov₀ x u u = 0 := by
  have h := hNC x u u; rw [← two_smul ℝ] at h; exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- On a nearly cosymplectic manifold, `(∇⁰_u φ) v = -(∇⁰_v φ) u`. -/
theorem IsNearlyCosymplectic.covDerivPhi_swap {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u v : TangentSpace I x) :
    S.covDerivPhi cov₀ x u v = -S.covDerivPhi cov₀ x v u :=
  eq_neg_of_add_eq_zero_left (hNC x u v)

/-- The structural operator `H̄_x : T_x M →L[ℝ] T_x M` defined by `H̄_x u = φ_x ((∇⁰_ξ φ)_x u)`. -/
def nearlyCosymplecticOp (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.φCLM x).comp (S.covDerivPhi cov₀ x (S.ξ x))

theorem nearlyCosymplecticOp_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    S.nearlyCosymplecticOp cov₀ x = (S.φCLM x).comp (S.covDerivPhi cov₀ x (S.ξ x)) := by rfl

@[simp, grind =]
theorem nearlyCosymplecticOp_apply (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u : TangentSpace I x) :
    S.nearlyCosymplecticOp cov₀ x u = S.φ x (S.covDerivPhi cov₀ x (S.ξ x) u) := by
  simp [nearlyCosymplecticOp_def]

/-- For a cosymplectic structure, the structural operator `H̄` vanishes identically. -/
theorem IsCosymplectic.nearlyCosymplecticOp_eq_zero {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hC : S.IsCosymplectic cov₀) (x : M) :
    S.nearlyCosymplecticOp cov₀ x = 0 := by
  ext u; rw [nearlyCosymplecticOp_apply, hC x (S.ξ x) u, map_zero, zero_apply]

/-- Fundamental identity (2): on a nearly cosymplectic manifold, `H̄_x (ξ_x) = 0`. -/
theorem nearlyCosymplecticOp_ξ {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) :
    S.nearlyCosymplecticOp cov₀ x (S.ξ x) = 0 := by
  rw [nearlyCosymplecticOp_apply, hNC.covDerivPhi_self, map_zero]

/-- Fundamental identity (3): the `1`-form `η` annihilates `H̄_x u` for every `u`. -/
@[grind =]
theorem η_nearlyCosymplecticOp (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u : TangentSpace I x) :
    S.η x (S.nearlyCosymplecticOp cov₀ x u) = 0 := by
  rw [nearlyCosymplecticOp_apply, S.η_φ]

section NearlyCosymplecticIdentities

variable [T2Space M] {S : IndefiniteAlmostContactMetric I M g}
  {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

private theorem covDerivPhi_ξ_right (x : M) (u : TangentSpace I x) :
    S.covDerivPhi cov₀ x u (S.ξ x) = -S.φ x (cov₀ S.ξ x u) := by
  rw [S.covDerivPhi_apply cov₀ (S.mdifferentiableAt_ξ x) u]
  have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [hzero, cov₀.zero, Pi.zero_apply, zero_apply, zero_sub]

private theorem covDerivPhi_φ_add_φ_covDerivPhi (hMC : g.IsMetricCompatible cov₀)
    (x : M) (u v : TangentSpace I x) :
    S.covDerivPhi cov₀ x u (S.φ x v) + S.φ x (S.covDerivPhi cov₀ x u v) =
      g x v (cov₀ S.ξ x u) • S.ξ x + S.η x v • cov₀ S.ξ x u := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hv : Y x = v := extend_apply_self ..
  let φY : Π y : M, TangentSpace I y := fun y ↦ S.φ y (Y y)
  have hφY : MDiffAt (T% φY) x := by
    simpa [φY, φCLM_apply] using (S.mdifferentiableAt_φCLM x).clm_bundle_apply hY
  have h1 : S.covDerivPhi cov₀ x u (S.φ x v) =
      cov₀ (fun y ↦ S.φ y (φY y)) x u - S.φ x (cov₀ φY x u) := by
    rw [← hv]; exact S.covDerivPhi_apply cov₀ hφY u
  have h2 : S.covDerivPhi cov₀ x u v = cov₀ φY x u - S.φ x (cov₀ Y x u) := by
    rw [← hv]; exact S.covDerivPhi_apply cov₀ hY u
  have hsq : (fun y ↦ S.φ y (φY y)) = (fun y ↦ S.η y (Y y)) • S.ξ - Y :=
    funext fun y ↦ by change S.φ y (S.φ y (Y y)) = S.η y (Y y) • S.ξ y - Y y; rw [S.φ_apply_φ]; abel
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY
  have hcov_sq : cov₀ (fun y ↦ S.φ y (φY y)) x u =
      mvfderiv I (fun y ↦ S.η y (Y y)) x u • S.ξ x + S.η x v • cov₀ S.ξ x u - cov₀ Y x u := by
    rw [hsq, cov₀.isCovariantDerivativeOnUniv.sub (hηY.smul_section (S.mdifferentiableAt_ξ x)) hY,
      cov₀.isCovariantDerivativeOnUniv.leibniz (S.mdifferentiableAt_ξ x) hηY]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hv]; abel
  have hm : mvfderiv I (fun y ↦ S.η y (Y y)) x u =
      S.η x (cov₀ Y x u) + g x v (cov₀ S.ξ x u) := by
    have hfun : (fun y ↦ S.η y (Y y)) = fun y ↦ g y (Y y) (S.ξ y) :=
      funext fun y ↦ (S.apply_ξ_right y (Y y)).symm
    rw [hfun, hMC.mvfderiv_eq hY (S.mdifferentiableAt_ξ x) u, S.apply_ξ_right, hv]
  rw [h1, h2, hcov_sq, hm, map_sub, S.φ_apply_φ]; module

private theorem apply_covDerivPhi_skew (hMC : g.IsMetricCompatible cov₀)
    (x : M) (u v w : TangentSpace I x) :
    g x (S.covDerivPhi cov₀ x u v) w = -g x v (S.covDerivPhi cov₀ x u w) := by
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := by
    simpa [φCLM_apply] using (S.mdifferentiableAt_φCLM x).clm_bundle_apply hY
  have hφZ : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := by
    simpa [φCLM_apply] using (S.mdifferentiableAt_φCLM x).clm_bundle_apply hZ
  have hm1 := hMC.mvfderiv_eq hφY hZ u; have hm2 := hMC.mvfderiv_eq hY hφZ u
  have hskew : (fun y ↦ g y (S.φ y (Y y)) (Z y)) = -fun y ↦ g y (Y y) (S.φ y (Z y)) :=
    funext fun y ↦ S.apply_φ_left y (Y y) (Z y)
  have hmv : mvfderiv I (fun y ↦ g y (S.φ y (Y y)) (Z y)) x u =
      -mvfderiv I (fun y ↦ g y (Y y) (S.φ y (Z y))) x u := by rw [hskew, mvfderiv_neg, neg_apply]
  rw [← hv, ← hw, S.covDerivPhi_apply cov₀ hY u, S.covDerivPhi_apply cov₀ hZ u]
  simp only [map_sub, sub_apply]
  rw [S.apply_φ_left x (cov₀ Y x u) (Z x), S.apply_φ_right x (Y x) (cov₀ Z x u)]; linarith

/-- Fundamental identity (1): on a nearly cosymplectic manifold with `g`-compatible connection
`cov₀`, `∇⁰_u ξ = -H̄_x u`. -/
theorem covDeriv_ξ_eq_neg_nearlyCosymplecticOp (hMC : g.IsMetricCompatible cov₀)
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u : TangentSpace I x) :
    cov₀ S.ξ x u = -S.nearlyCosymplecticOp cov₀ x u := by
  have hswap : S.covDerivPhi cov₀ x (S.ξ x) u = S.φ x (cov₀ S.ξ x u) := by
    rw [hNC.covDerivPhi_swap x (S.ξ x) u, covDerivPhi_ξ_right, neg_neg]
  rw [nearlyCosymplecticOp_apply, hswap, S.φ_apply_φ, S.η_covDeriv_ξ hMC, zero_smul, add_zero,
    neg_neg]

/-- Fundamental identity (4): on a nearly cosymplectic manifold with `g`-compatible connection
`cov₀`, `(∇⁰_u φ) ξ = φ(H̄_x u)`. -/
theorem covDerivPhi_ξ (hMC : g.IsMetricCompatible cov₀) (hNC : S.IsNearlyCosymplectic cov₀)
    (x : M) (u : TangentSpace I x) :
    S.covDerivPhi cov₀ x u (S.ξ x) = S.φ x (S.nearlyCosymplecticOp cov₀ x u) := by
  rw [covDerivPhi_ξ_right, S.covDeriv_ξ_eq_neg_nearlyCosymplecticOp hMC hNC, map_neg, neg_neg]

private theorem covDerivPhi_ξ_φ_eq_neg_nearlyCosymplecticOp (hMC : g.IsMetricCompatible cov₀)
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u : TangentSpace I x) :
    S.covDerivPhi cov₀ x (S.ξ x) (S.φ x u) = -S.nearlyCosymplecticOp cov₀ x u := by
  have hξξ : cov₀ S.ξ x (S.ξ x) = 0 := by
    rw [S.covDeriv_ξ_eq_neg_nearlyCosymplecticOp hMC hNC, S.nearlyCosymplecticOp_ξ hNC, neg_zero]
  have h := covDerivPhi_φ_add_φ_covDerivPhi (S := S) hMC x (S.ξ x) u
  rw [hξξ, map_zero, zero_smul, smul_zero, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Fundamental identity (5): `H̄` anticommutes with `φ`: `H̄_x (φ_x u) + φ_x (H̄_x u) = 0`. -/
theorem nearlyCosymplecticOp_φ_add_φ_nearlyCosymplecticOp (hMC : g.IsMetricCompatible cov₀)
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u : TangentSpace I x) :
    S.nearlyCosymplecticOp cov₀ x (S.φ x u) + S.φ x (S.nearlyCosymplecticOp cov₀ x u) = 0 := by
  rw [nearlyCosymplecticOp_apply, covDerivPhi_ξ_φ_eq_neg_nearlyCosymplecticOp hMC hNC, map_neg,
    neg_add_cancel]

/-- Fundamental identity (6): `H̄` is `g`-skew-adjoint: `g(H̄_x u, v) = -g(u, H̄_x v)`. -/
theorem apply_nearlyCosymplecticOp_left (hMC : g.IsMetricCompatible cov₀)
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u v : TangentSpace I x) :
    g x (S.nearlyCosymplecticOp cov₀ x u) v = -g x u (S.nearlyCosymplecticOp cov₀ x v) := by
  rw [nearlyCosymplecticOp_apply, S.apply_φ_left, apply_covDerivPhi_skew hMC, neg_neg,
    covDerivPhi_ξ_φ_eq_neg_nearlyCosymplecticOp hMC hNC, map_neg]

/-- Right-slot `g`-skew-adjointness of `H̄`: `g(u, H̄_x v) = -g(H̄_x u, v)`. -/
theorem apply_nearlyCosymplecticOp_right (hMC : g.IsMetricCompatible cov₀)
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u v : TangentSpace I x) :
    g x u (S.nearlyCosymplecticOp cov₀ x v) = -g x (S.nearlyCosymplecticOp cov₀ x u) v := by
  rw [S.apply_nearlyCosymplecticOp_left hMC hNC, neg_neg]

/-- Every tangent vector `u` is `g`-orthogonal to `H̄_x u`: `g(H̄_x u, u) = 0`. -/
theorem apply_nearlyCosymplecticOp_self (hMC : g.IsMetricCompatible cov₀)
    (hNC : S.IsNearlyCosymplectic cov₀) (x : M) (u : TangentSpace I x) :
    g x (S.nearlyCosymplecticOp cov₀ x u) u = 0 := by
  have h := S.apply_nearlyCosymplecticOp_left hMC hNC x u u
  rw [g.apply_comm x u (S.nearlyCosymplecticOp cov₀ x u)] at h; linarith

/-- Levi-Civita specialization of `covDeriv_ξ_eq_neg_nearlyCosymplecticOp`. -/
theorem covDeriv_ξ_eq_neg_nearlyCosymplecticOp_of_isLeviCivitaConnection
    (hLC : g.IsLeviCivitaConnection cov₀) (hNC : S.IsNearlyCosymplectic cov₀)
    (x : M) (u : TangentSpace I x) :
    cov₀ S.ξ x u = -S.nearlyCosymplecticOp cov₀ x u :=
  S.covDeriv_ξ_eq_neg_nearlyCosymplecticOp hLC.isMetricCompatible hNC x u

/-- Levi-Civita specialization of `covDerivPhi_ξ`. -/
theorem covDerivPhi_ξ_of_isLeviCivitaConnection
    (hLC : g.IsLeviCivitaConnection cov₀) (hNC : S.IsNearlyCosymplectic cov₀)
    (x : M) (u : TangentSpace I x) :
    S.covDerivPhi cov₀ x u (S.ξ x) = S.φ x (S.nearlyCosymplecticOp cov₀ x u) :=
  S.covDerivPhi_ξ hLC.isMetricCompatible hNC x u

/-- Levi-Civita specialization of `nearlyCosymplecticOp_φ_add_φ_nearlyCosymplecticOp`. -/
theorem nearlyCosymplecticOp_φ_add_φ_nearlyCosymplecticOp_of_isLeviCivitaConnection
    (hLC : g.IsLeviCivitaConnection cov₀) (hNC : S.IsNearlyCosymplectic cov₀)
    (x : M) (u : TangentSpace I x) :
    S.nearlyCosymplecticOp cov₀ x (S.φ x u) + S.φ x (S.nearlyCosymplecticOp cov₀ x u) = 0 :=
  S.nearlyCosymplecticOp_φ_add_φ_nearlyCosymplecticOp hLC.isMetricCompatible hNC x u

/-- Levi-Civita specialization of `apply_nearlyCosymplecticOp_left`. -/
theorem apply_nearlyCosymplecticOp_left_of_isLeviCivitaConnection
    (hLC : g.IsLeviCivitaConnection cov₀) (hNC : S.IsNearlyCosymplectic cov₀)
    (x : M) (u v : TangentSpace I x) :
    g x (S.nearlyCosymplecticOp cov₀ x u) v = -g x u (S.nearlyCosymplecticOp cov₀ x v) :=
  S.apply_nearlyCosymplecticOp_left hLC.isMetricCompatible hNC x u v

/-- Levi-Civita specialization of `apply_nearlyCosymplecticOp_self`. -/
theorem apply_nearlyCosymplecticOp_self_of_isLeviCivitaConnection
    (hLC : g.IsLeviCivitaConnection cov₀) (hNC : S.IsNearlyCosymplectic cov₀)
    (x : M) (u : TangentSpace I x) :
    g x (S.nearlyCosymplecticOp cov₀ x u) u = 0 :=
  S.apply_nearlyCosymplecticOp_self hLC.isMetricCompatible hNC x u

end NearlyCosymplecticIdentities

/-! ### 3. Semi-Symmetric Non-Metric Connections -/

/-- A connection `cov` on `TM` is a *semi-symmetric non-metric connection* associated with `(φ, ξ,
η, g)` if `(∇_u g)(v, w) = -η(v) g(u, w) - η(w) g(u, v)` and
`∇_X Y - ∇_Y X - [X, Y] = η(Y) X - η(X) Y`. -/
structure IsSemiSymmetricNonMetricConn (S : IndefiniteAlmostContactMetric I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop where
  /-- Non-metricity identity `(∇_u g)(v, w) = -η(v) g(u, w) - η(w) g(u, v)`. -/
  derivBilinearTensor_eq : ∀ x (u v w : TangentSpace I x),
    cov.derivBilinearTensor (fun y ↦ g y) x v w u = -S.η x v * g x u w - S.η x w * g x u v
  /-- Semi-symmetric torsion identity `T(X, Y) = η(Y) X - η(X) Y`. -/
  torsion_eq : ∀ {X Y : Π y : M, TangentSpace I y} {x : M},
    MDiffAt (T% X) x → MDiffAt (T% Y) x →
      cov Y x (X x) - cov X x (Y x) - mlieBracket I X Y x = S.η x (Y x) • X x - S.η x (X x) • Y x

theorem isSemiSymmetricNonMetricConn_def (S : IndefiniteAlmostContactMetric I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsSemiSymmetricNonMetricConn cov ↔
      (∀ x (u v w : TangentSpace I x),
        cov.derivBilinearTensor (fun y ↦ g y) x v w u = -S.η x v * g x u w - S.η x w * g x u v) ∧
      (∀ {X Y : Π y : M, TangentSpace I y} {x : M}, MDiffAt (T% X) x → MDiffAt (T% Y) x →
        cov Y x (X x) - cov X x (Y x) - mlieBracket I X Y x =
          S.η x (Y x) • X x - S.η x (X x) • Y x) :=
  ⟨fun h ↦ ⟨h.derivBilinearTensor_eq, h.torsion_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =]
theorem isSemiSymmetricNonMetricConn_iff (S : IndefiniteAlmostContactMetric I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsSemiSymmetricNonMetricConn cov ↔
      (∀ x (u v w : TangentSpace I x),
        cov.derivBilinearTensor (fun y ↦ g y) x v w u = -S.η x v * g x u w - S.η x w * g x u v) ∧
      (∀ {X Y : Π y : M, TangentSpace I y} {x : M}, MDiffAt (T% X) x → MDiffAt (T% Y) x →
        cov Y x (X x) - cov X x (Y x) - mlieBracket I X Y x =
          S.η x (Y x) • X x - S.η x (X x) • Y x) :=
  S.isSemiSymmetricNonMetricConn_def cov

end FiniteDim

section SSNMConstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- The endomorphism-valued `1`-form `A_x(y, u) = η_x(y) • u` perturbing `∇⁰` into `∇ = ∇⁰ + A`. -/
def ssnmPerturbation (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (S.ηCLM x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x))

theorem ssnmPerturbation_def (S : IndefiniteAlmostContactMetric I M g) (x : M) :
    S.ssnmPerturbation x =
      let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
      (S.ηCLM x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x)) := by rfl

@[simp, grind =]
theorem ssnmPerturbation_apply (S : IndefiniteAlmostContactMetric I M g) (x : M)
    (y u : TangentSpace I x) : S.ssnmPerturbation x y u = S.η x y • u := by rfl

/-- The semi-symmetric non-metric connection `∇_u Y = ∇⁰_u Y + η(Y) • u`. -/
def semiSymmetricNonMetricConn (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  cov₀.addOneForm S.ssnmPerturbation

theorem semiSymmetricNonMetricConn_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.semiSymmetricNonMetricConn cov₀ = cov₀.addOneForm S.ssnmPerturbation := by rfl

@[simp, grind =]
theorem semiSymmetricNonMetricConn_apply (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    S.semiSymmetricNonMetricConn cov₀ Y x u = cov₀ Y x u + S.η x (Y x) • u := by rfl

private theorem contMDiff_id_tangent :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := E) (V := TangentSpace I) (F₂ := E) (W := TangentSpace I)
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx _ ↦ ?_
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hx]
  rw [Trivialization.symmL_apply _ hx]
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) a).apply_mk_symm hx v)

/-- Smoothness of `S.semiSymmetricNonMetricConn cov₀` whenever `cov₀` is smooth. -/
instance instContMDiffCovariantDerivativeSemiSymmetricNonMetricConn
    (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [hcov₀ : ContMDiffCovariantDerivative cov₀ ∞] :
    ContMDiffCovariantDerivative (S.semiSymmetricNonMetricConn cov₀) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (hσ.of_le (by simp))
    have hsum := (hcov₀.contMDiff.contMDiff hσ).add_section
      ((S.contMDiff_η_apply hσ').contMDiffOn.smul_section contMDiff_id_tangent.contMDiffOn)
    refine hsum.congr fun x _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E) x) ?_
    ext u; simp

end SSNMConstruction

section SSNMTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Existence of the semi-symmetric non-metric connection.** For any Levi-Civita connection
`cov₀` of `g`, `S.semiSymmetricNonMetricConn cov₀` satisfies `S.IsSemiSymmetricNonMetricConn`. -/
theorem isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn
    (S : IndefiniteAlmostContactMetric I M g)
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hLC : g.IsLeviCivitaConnection cov₀) :
    S.IsSemiSymmetricNonMetricConn (S.semiSymmetricNonMetricConn cov₀) where
  derivBilinearTensor_eq x u v w := by
    rw [(S.semiSymmetricNonMetricConn cov₀).derivBilinearTensor_apply_eq_extend
      (fun _ _ ↦ g.mdifferentiableAt_apply) v w u]
    have hm := hLC.isMetricCompatible.mvfderiv_eq
      (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u
    simp only [semiSymmetricNonMetricConn_apply, extend_apply_self] at hm ⊢
    rw [hm, map_add, add_apply, map_smul, smul_apply, map_add, map_smul, smul_eq_mul,
      smul_eq_mul, g.apply_comm x v u]; ring
  torsion_eq {X Y x} hX hY := by
    have ht := (cov₀.torsion_eq_zero_iff.mp hLC.torsion) hX hY
    simp only [semiSymmetricNonMetricConn_apply]; rw [← ht]; abel

/-- **Koszul uniqueness of the semi-symmetric non-metric connection.** Any connection `cov`
satisfying `S.IsSemiSymmetricNonMetricConn cov` coincides with `S.semiSymmetricNonMetricConn cov₀`
on every vector field `Y` differentiable at `x`. -/
theorem eq_semiSymmetricNonMetricConn_of_isSemiSymmetricNonMetricConn
    {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hLC : g.IsLeviCivitaConnection cov₀) (hSSNM : S.IsSemiSymmetricNonMetricConn cov)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    cov Y x u = S.semiSymmetricNonMetricConn cov₀ Y x u := by
  let cov₁ := S.semiSymmetricNonMetricConn cov₀
  have hSSNM₁ := S.isSemiSymmetricNonMetricConn_semiSymmetricNonMetricConn hLC
  let A (U V W : Π y : M, TangentSpace I y) : ℝ := g x (cov V x (U x) - cov₁ V x (U x)) (W x)
  have hskew {U V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
      A U V W + A U W V = 0 := by
    have hd := hSSNM.derivBilinearTensor_eq x (U x) (V x) (W x)
    have hd₁ := hSSNM₁.derivBilinearTensor_eq x (U x) (V x) (W x)
    rw [cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hV hW] at hd
    rw [cov₁.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hV hW] at hd₁
    have heq := hd.trans hd₁.symm
    simp only [A, map_sub, sub_apply]
    rw [g.apply_comm x (cov W x (U x)) (V x), g.apply_comm x (cov₁ W x (U x)) (V x)]; linarith
  have hsymm {U V W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
      A U V W = A V U W := by
    have heq := (hSSNM.torsion_eq hU hV).trans (hSSNM₁.torsion_eq hU hV).symm
    have hdiff : cov V x (U x) - cov₁ V x (U x) = cov U x (V x) - cov₁ U x (V x) := by
      calc cov V x (U x) - cov₁ V x (U x)
          = (cov V x (U x) - cov U x (V x) - mlieBracket I U V x) -
              (cov₁ V x (U x) - cov₁ U x (V x) - mlieBracket I U V x) +
              (cov U x (V x) - cov₁ U x (V x)) := by abel
        _ = cov U x (V x) - cov₁ U x (V x) := by rw [heq, sub_self, zero_add]
    exact congrArg (fun q ↦ g x q (W x)) hdiff
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Z hZ
  let X := extend E u
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hu : X x = u := extend_apply_self ..
  have hA0 : A X Y Z = 0 := by
    linarith [hskew (U := X) hY hZ, hsymm (W := Y) hX hZ, hskew (U := Z) hX hY,
      hsymm (W := X) hZ hY, hskew (U := Y) hZ hX, hsymm (W := Z) hY hX]
  simp only [A, hu, map_sub, sub_apply] at hA0; linarith

/-- **Curvature operator transformation formula for the semi-symmetric non-metric connection.**
For a Levi-Civita connection `cov₀` of `g` and fields `X, Y, Z` with differentiable covariant
derivatives at `x`,
`R^∇(X, Y) Z = R^{∇⁰}(X, Y) Z + (g(∇⁰_X ξ, Z) - η(X) η(Z)) Y - (g(∇⁰_Y ξ, Z) - η(Y) η(Z)) X`. -/
theorem curvatureOperator_semiSymmetricNonMetricConn
    (S : IndefiniteAlmostContactMetric I M g)
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hLC : g.IsLeviCivitaConnection cov₀) {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hXZ : MDiffAt (T% fun y ↦ cov₀ Z y (X y)) x)
    (hYZ : MDiffAt (T% fun y ↦ cov₀ Z y (Y y)) x) :
    (S.semiSymmetricNonMetricConn cov₀).curvatureOperator X Y Z x =
      cov₀.curvatureOperator X Y Z x +
        (g x (cov₀ S.ξ x (X x)) (Z x) - S.η x (X x) * S.η x (Z x)) • Y x -
        (g x (cov₀ S.ξ x (Y x)) (Z x) - S.η x (Y x) * S.η x (Z x)) • X x := by
  have hηZ : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ
  rw [semiSymmetricNonMetricConn_def,
    cov₀.curvatureOperator_addOneForm_of_torsion_eq_zero hLC.torsion S.ssnmPerturbation
      hX hY hXZ hYZ (hηZ.smul_section hX) (hηZ.smul_section hY)]
  have hcovA {U : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (v : TangentSpace I x) :
      cov₀ (fun y ↦ S.ssnmPerturbation y (Z y) (U y)) x v =
        mvfderiv I (fun y ↦ S.η y (Z y)) x v • U x + S.η x (Z x) • cov₀ U x v := by
    have heq : (fun y ↦ S.ssnmPerturbation y (Z y) (U y)) = (fun y ↦ S.η y (Z y)) • U := by
      funext y; simp
    rw [heq, cov₀.isCovariantDerivativeOnUniv.leibniz hU hηZ]; simp [add_comm]
  have hm (v : TangentSpace I x) : mvfderiv I (fun y ↦ S.η y (Z y)) x v =
      S.η x (cov₀ Z x v) + g x (cov₀ S.ξ x v) (Z x) := by
    have hfun : (fun y ↦ S.η y (Z y)) = fun y ↦ g y (Z y) (S.ξ y) :=
      funext fun y ↦ (S.apply_ξ_right y (Z y)).symm
    rw [hfun, hLC.isMetricCompatible.mvfderiv_eq hZ (S.mdifferentiableAt_ξ x) v,
      S.apply_ξ_right, g.apply_comm x (Z x)]
  have hAA (u v w : TangentSpace I x) :
      S.ssnmPerturbation x (S.ssnmPerturbation x w u) v = (S.η x w * S.η x u) • v := by
    rw [ssnmPerturbation_apply, ssnmPerturbation_apply, LinearMap.map_smul, smul_eq_mul]
  rw [hcovA hY (X x), hcovA hX (Y x), hm (X x), hm (Y x), hAA, hAA]
  simp only [ssnmPerturbation_apply]
  module

/-- **Pointwise `(1, 3)`-curvature tensor formula for the semi-symmetric non-metric connection.**
`R^∇(u, v) w = R^{∇⁰}(u, v) w + (g(∇⁰_u ξ, w) - η(u) η(w)) v - (g(∇⁰_v ξ, w) - η(v) η(w)) u`. -/
theorem curvatureTensor_semiSymmetricNonMetricConn [T2Space M]
    (S : IndefiniteAlmostContactMetric I M g)
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov₀ ∞]
    (hLC : g.IsLeviCivitaConnection cov₀) (x : M) (u v w : TangentSpace I x) :
    (S.semiSymmetricNonMetricConn cov₀).curvatureTensor x u v w =
      cov₀.curvatureTensor x u v w +
        (g x (cov₀ S.ξ x u) w - S.η x u * S.η x w) • v -
        (g x (cov₀ S.ξ x v) w - S.η x v * S.η x w) • u := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [(S.semiSymmetricNonMetricConn cov₀).curvatureTensor_apply x hX hY hZ,
    cov₀.curvatureTensor_apply x hX hY hZ]
  exact S.curvatureOperator_semiSymmetricNonMetricConn hLC
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
    (hZ.mdifferentiable (by simp) x)
    ((cov₀.contMDiff_apply hX hZ).mdifferentiable (by simp) x)
    ((cov₀.contMDiff_apply hY hZ).mdifferentiable (by simp) x)

/-- **Ambient space-form rigidity for semi-symmetric non-metric connections.** If `M` is nonempty
of dimension at least `3` and `S.semiSymmetricNonMetricConn cov₀` has constant curvature form
`R^∇(u, v) w = c • (g(v, w) u - g(u, w) v)`, then `c = 0`. -/
theorem eq_zero_of_ssnm_constant_curvature [T2Space M] [Nonempty M]
    (S : IndefiniteAlmostContactMetric I M g)
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov₀ ∞]
    (hdim : 3 ≤ Module.finrank ℝ E) (hLC : g.IsLeviCivitaConnection cov₀) {c : ℝ}
    (hcurv : ∀ x (u v w : TangentSpace I x),
      (S.semiSymmetricNonMetricConn cov₀).curvatureTensor x u v w =
        c • (g x v w • u - g x u w • v)) :
    c = 0 := by
  let α (y : M) (u w : TangentSpace I y) : ℝ :=
    c * g y u w + g y (cov₀ S.ξ y u) w - S.η y u * S.η y w
  have hR₀ (y : M) (u v w : TangentSpace I y) :
      cov₀.curvatureTensor y u v w = α y v w • u - α y u w • v := by
    have hc := (S.curvatureTensor_semiSymmetricNonMetricConn hLC y u v w).symm.trans
      (hcurv y u v w)
    dsimp only [α]
    calc cov₀.curvatureTensor y u v w
        = (cov₀.curvatureTensor y u v w +
            (g y (cov₀ S.ξ y u) w - S.η y u * S.η y w) • v -
            (g y (cov₀ S.ξ y v) w - S.η y v * S.η y w) • u) -
            (g y (cov₀ S.ξ y u) w - S.η y u * S.η y w) • v +
            (g y (cov₀ S.ξ y v) w - S.η y v * S.η y w) • u := by abel
      _ = _ := by rw [hc]; module
  have hskew (y : M) (u v w : TangentSpace I y) :
      α y v w * g y u w = α y u w * g y v w := by
    have h0 := hLC.apply_curvatureTensor_eq_neg y u v w w
    rw [g.apply_comm y w] at h0
    have hself : g y (cov₀.curvatureTensor y u v w) w = 0 := by linarith
    rw [hR₀, map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at hself; linarith
  have hα_ξ_right (y : M) (u : TangentSpace I y) : α y u (S.ξ y) = (c - 1) * S.η y u := by
    dsimp only [α]
    rw [S.apply_ξ_right, S.apply_ξ_right, S.η_covDeriv_ξ hLC.isMetricCompatible, S.η_ξ]; ring
  have hα_ξ_left_ker (y : M) {z : TangentSpace I y} (hz : S.η y z = 0) : α y (S.ξ y) z = 0 := by
    by_cases hz0 : z = 0
    · subst hz0; simp [α]
    · by_contra hne; apply hz0; refine (g.nondegenerate y).2 z fun v ↦ ?_
      have hs := hskew y (S.ξ y) v z; rw [S.apply_ξ_left, hz, mul_zero] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left hne
  have hcov_ξ (y : M) (u : TangentSpace I y) : cov₀ S.ξ y u = -u + S.η y u • S.ξ y := by
    rw [← sub_eq_zero]; refine (g.nondegenerate y).1 _ fun w ↦ ?_
    let u₀ := u - S.η y u • S.ξ y; let w₀ := w - S.η y w • S.ξ y
    have hu₀ : S.η y u₀ = 0 := by simp [u₀]
    have hw₀ : S.η y w₀ = 0 := by simp [w₀]
    have hs := hskew y (S.ξ y) u₀ (S.ξ y + w₀)
    have h1 : g y (S.ξ y) (S.ξ y + w₀) = 1 := by
      rw [map_add, S.apply_ξ_self, S.apply_ξ_left, hw₀, add_zero]
    have h2 : g y u₀ (S.ξ y + w₀) = g y u₀ w₀ := by rw [map_add, S.apply_ξ_right, hu₀, zero_add]
    have h3 : α y (S.ξ y) (S.ξ y + w₀) = c - 1 := by
      have ha : α y (S.ξ y) (S.ξ y + w₀) = α y (S.ξ y) (S.ξ y) + α y (S.ξ y) w₀ := by
        dsimp only [α]; simp only [map_add]; ring
      rw [ha, hα_ξ_right, S.η_ξ, mul_one, hα_ξ_left_ker y hw₀, add_zero]
    have h4 : α y u₀ (S.ξ y + w₀) = α y u₀ w₀ := by
      have ha : α y u₀ (S.ξ y + w₀) = α y u₀ (S.ξ y) + α y u₀ w₀ := by
        dsimp only [α]; simp only [map_add]; ring
      rw [ha, hα_ξ_right, hu₀, mul_zero, zero_add]
    rw [h1, h2, h3, h4] at hs
    have hpair_ker : g y (cov₀ S.ξ y u₀) w₀ = -g y u₀ w₀ := by
      dsimp only [α] at hs; rw [hu₀] at hs; linarith
    have hξξ : g y (cov₀ S.ξ y (S.ξ y)) w₀ = 0 := by
      have h0 := hα_ξ_left_ker y hw₀; dsimp only [α] at h0; rw [S.apply_ξ_left, hw₀] at h0; linarith
    have hu_d : u = u₀ + S.η y u • S.ξ y := by simp [u₀]
    have hw_d : w = w₀ + S.η y w • S.ξ y := by simp [w₀]
    calc g y (cov₀ S.ξ y u - (-u + S.η y u • S.ξ y)) w
        = g y (cov₀ S.ξ y u₀ + S.η y u • cov₀ S.ξ y (S.ξ y) + u₀) (w₀ + S.η y w • S.ξ y) := by
          conv_lhs => rw [hu_d, hw_d]
          congr 2
          simp only [map_add, map_smul, hu₀, S.η_ξ, smul_eq_mul, mul_one, zero_add]; abel
      _ = 0 := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.apply_ξ_right,
            S.η_covDeriv_ξ hLC.isMetricCompatible, hu₀, hpair_ker, hξξ]; ring
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (S.η x₀)) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (S.η x₀)
    have hrange : LinearMap.range (S.η x₀) = ⊤ := eq_top_iff.mpr fun r _ ↦ ⟨r • S.ξ x₀, by simp⟩
    have hfin : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
    rw [hrange, finrank_top, Module.finrank_self, hfin] at hrk; omega
  have : Nontrivial (LinearMap.ker (S.η x₀)) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨u₀, hu₀⟩, hu₀_ne⟩ := exists_ne (0 : LinearMap.ker (S.η x₀))
  have hu₀_val : u₀ ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
  have hηu₀ : S.η x₀ u₀ = 0 := LinearMap.mem_ker.mp hu₀
  obtain ⟨X, hX, hXx₀⟩ := exists_contMDiff_section_eq I E ∞ u₀
  have hXd : MDiffAt (T% X) x₀ := (hX x₀).mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x₀ := S.mdifferentiableAt_ξ x₀
  have hcov_ξξ : (fun y ↦ cov₀ S.ξ y (S.ξ y)) = (0 : Π y : M, TangentSpace I y) := funext fun y ↦ by
    rw [hcov_ξ, S.η_ξ, one_smul, neg_add_cancel]; rfl
  have hcov_Xξ : (fun y ↦ cov₀ S.ξ y (X y)) = (fun y ↦ S.η y (X y)) • S.ξ - X :=
    funext fun y ↦ by change cov₀ S.ξ y (X y) = S.η y (X y) • S.ξ y - X y; rw [hcov_ξ]; abel
  have hηX : MDiffAt (fun y ↦ S.η y (X y)) x₀ := S.mdifferentiableAt_η_apply hXd
  have hterm2 : cov₀ (fun y ↦ cov₀ S.ξ y (X y)) x₀ (S.ξ x₀) =
      -cov₀ X x₀ (S.ξ x₀) + S.η x₀ (cov₀ X x₀ (S.ξ x₀)) • S.ξ x₀ := by
    rw [hcov_Xξ, cov₀.isCovariantDerivativeOnUniv.sub (hηX.smul_section hξd) hXd,
      cov₀.isCovariantDerivativeOnUniv.leibniz hξd hηX]
    have hm : mvfderiv I (fun y ↦ S.η y (X y)) x₀ (S.ξ x₀) = S.η x₀ (cov₀ X x₀ (S.ξ x₀)) := by
      have hfun : (fun y ↦ S.η y (X y)) = fun y ↦ g y (X y) (S.ξ y) :=
        funext fun y ↦ (S.apply_ξ_right y (X y)).symm
      rw [hfun, hLC.isMetricCompatible.mvfderiv_eq hXd hξd (S.ξ x₀), S.apply_ξ_right,
        congrFun hcov_ξξ x₀, Pi.zero_apply, map_zero, add_zero]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hm,
      congrFun hcov_ξξ x₀, Pi.zero_apply, smul_zero]; abel
  have hbr : mlieBracket I X S.ξ x₀ = -u₀ - cov₀ X x₀ (S.ξ x₀) := by
    rw [← (cov₀.torsion_eq_zero_iff.mp hLC.torsion) hXd hξd, hcov_ξ, hXx₀, hηu₀, zero_smul,
      add_zero]
  have hcurv_calc : cov₀.curvatureTensor x₀ u₀ (S.ξ x₀) (S.ξ x₀) = -u₀ := by
    rw [← hXx₀, cov₀.curvatureTensor_apply x₀ hX S.contMDiff_ξ_section S.contMDiff_ξ_section,
      curvatureOperator_apply, hcov_ξξ, cov₀.zero, Pi.zero_apply, zero_apply,
      hterm2, hcov_ξ x₀ (mlieBracket I X S.ξ x₀), hbr, hXx₀]
    simp only [map_sub, map_neg, hηu₀, neg_zero, zero_sub]; module
  have hcurv_form : cov₀.curvatureTensor x₀ u₀ (S.ξ x₀) (S.ξ x₀) = (c - 1) • u₀ := by
    rw [hR₀, hα_ξ_right, S.η_ξ, mul_one, hα_ξ_right, hηu₀, mul_zero, zero_smul, sub_zero]
  have heq : (c - 1) • u₀ = -u₀ := hcurv_form.symm.trans hcurv_calc
  have hcu₀ : c • u₀ = 0 := by
    calc c • u₀ = (c - 1) • u₀ + u₀ := by module
      _ = 0 := by rw [heq, neg_add_cancel]
  exact (smul_eq_zero.mp hcu₀).resolve_right hu₀_val

end SSNMTheory


section Subclasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- An indefinite almost contact metric structure `S` is *strictly nearly cosymplectic* with
respect to `cov₀` if it is nearly cosymplectic (`(∇⁰_u φ) v + (∇⁰_v φ) u = 0`) and not
cosymplectic (`∇⁰ φ ≠ 0`). -/
def IsStrictlyNearlyCosymplectic (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  S.IsNearlyCosymplectic cov₀ ∧ ¬ S.IsCosymplectic cov₀

theorem isStrictlyNearlyCosymplectic_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsStrictlyNearlyCosymplectic cov₀ ↔
      S.IsNearlyCosymplectic cov₀ ∧ ¬ S.IsCosymplectic cov₀ :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlyNearlyCosymplectic_iff (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    S.IsStrictlyNearlyCosymplectic cov₀ ↔
      S.IsNearlyCosymplectic cov₀ ∧ ¬ S.IsCosymplectic cov₀ :=
  Iff.rfl

/-- If `S` is nearly cosymplectic and `S.nearlyCosymplecticOp cov₀ x ≠ 0` at some point `x`, then
`S` is strictly nearly cosymplectic. -/
theorem IsNearlyCosymplectic.isStrictlyNearlyCosymplectic_of_nearlyCosymplecticOp_ne_zero
    {S : IndefiniteAlmostContactMetric I M g}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hNC : S.IsNearlyCosymplectic cov₀) {x : M} (hne : S.nearlyCosymplecticOp cov₀ x ≠ 0) :
    S.IsStrictlyNearlyCosymplectic cov₀ :=
  ⟨hNC, fun hC ↦ hne (hC.nearlyCosymplecticOp_eq_zero x)⟩

/-- An indefinite almost contact metric structure `S` is *indefinite `β`-Kenmotsu* with respect to
`cov₀` (for scalar `β : ℝ`) if `(∇⁰_u φ) v = β • (g(φ u, v) • ξ - η(v) • φ u)` for all tangent
vectors `u, v`, matching Oubiña's `(0, β)` trans-Sasakian convention. At `β = -1`, using
`g(φ u, v) = -g(u, φ v)`, this gives `(∇⁰_u φ) v = η(v) • φ u + g(u, φ v) • ξ`. -/
def IsBetaKenmotsu (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (β : ℝ) : Prop :=
  ∀ x (u v : TangentSpace I x),
    S.covDerivPhi cov₀ x u v = β • (g x (S.φ x u) v • S.ξ x - S.η x v • S.φ x u)

theorem isBetaKenmotsu_def (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (β : ℝ) :
    S.IsBetaKenmotsu cov₀ β ↔
      ∀ x (u v : TangentSpace I x),
        S.covDerivPhi cov₀ x u v = β • (g x (S.φ x u) v • S.ξ x - S.η x v • S.φ x u) :=
  Iff.rfl

@[simp, grind =]
theorem isBetaKenmotsu_iff (S : IndefiniteAlmostContactMetric I M g)
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (β : ℝ) :
    S.IsBetaKenmotsu cov₀ β ↔
      ∀ x (u v : TangentSpace I x),
        S.covDerivPhi cov₀ x u v = β • (g x (S.φ x u) v • S.ξ x - S.η x v • S.φ x u) :=
  Iff.rfl

end Subclasses

end IndefiniteAlmostContactMetric

end Manifold
