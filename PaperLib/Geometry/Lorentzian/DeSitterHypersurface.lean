module

public import PaperLib.Geometry.Hyperbolic.DeSitter
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Spacelike Hypersurfaces in de Sitter Space

Coordinate-free differential geometry of smooth spacelike hypersurfaces in scaled de Sitter space
$\mathbb{S}_1^{m+1}(c) \subset \mathbb{R}_1^{m+2}$ of constant sectional curvature $c > 0$,
modelled in ambient Minkowski space `ℝ × F` equipped with `TauCeti.lorentzForm`.

## Main declarations

* `Lorentzian.deSitterSpaceWith`: scaled de Sitter space `{x ∈ ℝ × F | lorentzForm x x = c⁻¹}`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface`: smooth spacelike isometric immersion `φ` into
  `deSitterSpaceWith F c` with unit timelike normal field `η`.
* `Lorentzian.shapeOp`: Weingarten / shape operator `A_x : T_x M →L[ℝ] T_x M` defined via the
  Riesz dual of `(v, w) ↦ -lorentzForm (dη_x v) (dφ_x w)`.
* `Lorentzian.meanCurv`: normalized mean curvature function `f = -m⁻¹ tr A`.
* `Lorentzian.IsTotallyUmbilical`: totally umbilical predicate `A_x = (-f x) • id`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface.weingarten`: Weingarten equation
  `dη_x v = -dφ_x (A_x v)`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface.gauss`: ambient Gauss formula
  `D_X(dφ Y) = dφ(∇_X Y) - ⟪A X, Y⟫ η - c ⟪X, Y⟫ φ`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface.curvatureTensor_eq`: Gauss curvature equation
  `R(u, v) w = c (⟪v, w⟫ u - ⟪u, w⟫ v) - (⟪A v, w⟫ A u - ⟪A u, w⟫ A v)`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface.codazzi`: Codazzi symmetry
  `(∇_u A) v = (∇_v A) u`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface.scalarCurvature_eq`: scalar curvature identity
  `S = m (m - 1) c - m² f² + |A|²`.
* `Lorentzian.IsSpacelikeDeSitterHypersurface.divergence_shapeOp_apply`: divergence identity
  `∑_i ⟪(∇_{e_i} A) e_i, v⟫ = -m df(v)`.
* `Lorentzian.sphericalSliceImmersion`, `Lorentzian.sphericalSliceNormal`, and
  `Lorentzian.isSpacelikeDeSitterHypersurface_sphericalSlice`: concrete totally umbilical
  spherical slice witnesses (both non-minimal and minimal) in `deSitterSpaceWith`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 4.
* S. Montiel, *An integral inequality for compact spacelike hypersurfaces in de Sitter space and
  applications to the case of constant mean curvature*, Indiana Univ. Math. J. 37 (1988), 909–917.
-/

public section
open PaperLib.Geometry.Hyperboloid

noncomputable section

open Bundle FiberBundle Manifold Metric Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Lorentzian

/-! ### 1. Scaled de Sitter space -/

section DeSitterSpaceWith

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Scaled de Sitter space** $\mathbb{S}_1^{m+1}(c) = \{x \in \mathbb{R} \times F \mid
\langle x, x \rangle_{\mathrm{L}} = c^{-1}\}$ of constant sectional curvature $c > 0$ in ambient
Minkowski space `ℝ × F`. -/
def deSitterSpaceWith (c : ℝ) : Set (ℝ × F) :=
  {x | TauCeti.lorentzForm x x = c⁻¹}

theorem deSitterSpaceWith_def (c : ℝ) :
    deSitterSpaceWith F c = {x : ℝ × F | TauCeti.lorentzForm x x = c⁻¹} := by
  rw [deSitterSpaceWith]

@[simp]
theorem mem_deSitterSpaceWith_iff {c : ℝ} {x : ℝ × F} :
    x ∈ deSitterSpaceWith F c ↔ TauCeti.lorentzForm x x = c⁻¹ := by
  rw [deSitterSpaceWith]
  rfl

@[simp]
theorem deSitterSpaceWith_one :
    deSitterSpaceWith F 1 = deSitterSpace F := by
  ext x
  simp [deSitterSpaceWith_def, deSitterSpace_def]

end DeSitterSpaceWith

/-! ### 2. Lorentz bilinear calculus helpers -/

section LorentzHelpers

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma lorentzForm_add_left (u v w : ℝ × F) :
    TauCeti.lorentzForm (u + v) w = TauCeti.lorentzForm u w + TauCeti.lorentzForm v w := by
  simp [TauCeti.lorentzForm_apply]

private lemma lorentzForm_sub_left (u v w : ℝ × F) :
    TauCeti.lorentzForm (u - v) w = TauCeti.lorentzForm u w - TauCeti.lorentzForm v w := by
  simp [TauCeti.lorentzForm_apply]

private lemma lorentzForm_neg_left (u v : ℝ × F) :
    TauCeti.lorentzForm (-u) v = -TauCeti.lorentzForm u v := by
  simp [TauCeti.lorentzForm_apply]

private lemma lorentzForm_smul_left (a : ℝ) (u v : ℝ × F) :
    TauCeti.lorentzForm (a • u) v = a * TauCeti.lorentzForm u v := by
  simp [TauCeti.lorentzForm_apply]

private lemma lorentzForm_add_right (u v w : ℝ × F) :
    TauCeti.lorentzForm u (v + w) = TauCeti.lorentzForm u v + TauCeti.lorentzForm u w :=
  map_add (TauCeti.lorentzForm u) v w

private lemma lorentzForm_sub_right (u v w : ℝ × F) :
    TauCeti.lorentzForm u (v - w) = TauCeti.lorentzForm u v - TauCeti.lorentzForm u w :=
  map_sub (TauCeti.lorentzForm u) v w

private lemma lorentzForm_neg_right (u v : ℝ × F) :
    TauCeti.lorentzForm u (-v) = -TauCeti.lorentzForm u v :=
  map_neg (TauCeti.lorentzForm u) v

private lemma lorentzForm_smul_right (a : ℝ) (u v : ℝ × F) :
    TauCeti.lorentzForm u (a • v) = a * TauCeti.lorentzForm u v := by
  simp

private lemma lorentzForm_zero_left (v : ℝ × F) : TauCeti.lorentzForm 0 v = 0 := by
  simp

private lemma lorentzForm_zero_right (u : ℝ × F) : TauCeti.lorentzForm u 0 = 0 :=
  map_zero (TauCeti.lorentzForm u)

private lemma isBoundedBilinearMap_lorentzForm :
    IsBoundedBilinearMap ℝ (fun p : (ℝ × F) × (ℝ × F) ↦ TauCeti.lorentzForm p.1 p.2) :=
  (TauCeti.lorentzForm (E := F)).isBoundedBilinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Product rule for `TauCeti.lorentzForm` along a smooth manifold. -/
private lemma mvfderiv_lorentzForm_apply {g g' : M → ℝ × F} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ × F) g x) (hg' : MDifferentiableAt I 𝓘(ℝ, ℝ × F) g' x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ TauCeti.lorentzForm (g y) (g' y)) x v =
      TauCeti.lorentzForm (mvfderiv I g x v) (g' x) +
        TauCeti.lorentzForm (g x) (mvfderiv I g' x v) := by
  have hpair : HasMFDerivAt I 𝓘(ℝ, (ℝ × F) × (ℝ × F)) (fun y ↦ (g y, g' y)) x
      ((mvfderiv I g x).prod (mvfderiv I g' x)) :=
    hg.hasMFDerivAt.prodMk hg'.hasMFDerivAt
  have hbil := isBoundedBilinearMap_lorentzForm (F := F)
  have hder : HasFDerivAt (fun p : (ℝ × F) × (ℝ × F) ↦ TauCeti.lorentzForm p.1 p.2)
      (hbil.deriv (g x, g' x)) (g x, g' x) :=
    hbil.hasFDerivAt (g x, g' x)
  have hpair' : mvfderiv I (fun y ↦ (g y, g' y)) x =
      (mvfderiv I g x).prod (mvfderiv I g' x) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [mvfderiv_apply_eq_mfderiv_apply (fun y ↦ (g y, g' y)) x w, hpair.mfderiv]
    exact ContinuousLinearMap.prod_apply _ _ _
  rw [← Function.comp_def (fun p : (ℝ × F) × (ℝ × F) ↦ TauCeti.lorentzForm p.1 p.2)
      (fun y ↦ (g y, g' y)),
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun y ↦ (g y, g' y))
      (φ := fun p : (ℝ × F) × (ℝ × F) ↦ TauCeti.lorentzForm p.1 p.2)
      hder.differentiableAt hpair.mdifferentiableAt,
    hder.fderiv, hpair']
  simp only [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply, add_comm]

/-- Smoothness of `y ↦ lorentzForm (g y) (g' y)` for smooth maps into Minkowski space. -/
private lemma contMDiff_lorentzForm_apply {n : ℕ∞ω} {g g' : M → ℝ × F}
    (hg : ContMDiff I 𝓘(ℝ, ℝ × F) n g) (hg' : ContMDiff I 𝓘(ℝ, ℝ × F) n g') :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ TauCeti.lorentzForm (g y) (g' y)) := by
  have hbil : ContDiff ℝ n (fun p : (ℝ × F) × (ℝ × F) ↦ TauCeti.lorentzForm p.1 p.2) :=
    (isBoundedBilinearMap_lorentzForm (F := F)).contDiff
  exact hbil.contMDiff.comp (hg.prodMk_space hg')

private lemma contMDiffOn_lorentzForm_apply {n : ℕ∞ω} {s : Set M} {g g' : M → ℝ × F}
    (hg : ContMDiffOn I 𝓘(ℝ, ℝ × F) n g s) (hg' : ContMDiffOn I 𝓘(ℝ, ℝ × F) n g' s) :
    ContMDiffOn I 𝓘(ℝ) n (fun y ↦ TauCeti.lorentzForm (g y) (g' y)) s := by
  have hbil : ContDiff ℝ n (fun p : (ℝ × F) × (ℝ × F) ↦ TauCeti.lorentzForm p.1 p.2) :=
    (isBoundedBilinearMap_lorentzForm (F := F)).contDiff
  exact hbil.contMDiff.comp_contMDiffOn (hg.prodMk_space hg')

end LorentzHelpers

/-! ### 3. Spacelike hypersurfaces in de Sitter space and the shape operator -/

section HypersurfaceDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A smooth **spacelike hypersurface** `φ : M → ℝ × F` in scaled de Sitter space
`deSitterSpaceWith F c` (`c > 0`) equipped with a smooth unit timelike normal field `η`.
The ambient Minkowski space `ℝ × F` carries `TauCeti.lorentzForm`, and `φ` pulls this form back
to the Riemannian metric on `M`. -/
structure IsSpacelikeDeSitterHypersurface (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (c : ℝ) (φ η : M → ℝ × F) : Prop where
  /-- Positive constant sectional curvature parameter of de Sitter space. -/
  hc : 0 < c
  /-- Hypersurface codimension condition `dim F = dim M + 1` (so `dim (ℝ × F) = dim M + 2`). -/
  hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1
  /-- Smoothness of the ambient immersion `φ`. -/
  contMDiff_φ : ContMDiff I 𝓘(ℝ, ℝ × F) ∞ φ
  /-- Smoothness of the ambient unit timelike normal field `η`. -/
  contMDiff_η : ContMDiff I 𝓘(ℝ, ℝ × F) ∞ η
  /-- `φ` takes values in scaled de Sitter space `deSitterSpaceWith F c`. -/
  mem_deSitter : ∀ x, φ x ∈ deSitterSpaceWith F c
  /-- `η` is a unit timelike vector field: `⟨η, η⟩_L = -1`. -/
  lorentzForm_η_self : ∀ x, TauCeti.lorentzForm (η x) (η x) = -1
  /-- `η` is tangent to de Sitter space: `⟨η, φ⟩_L = 0`. -/
  lorentzForm_η_φ : ∀ x, TauCeti.lorentzForm (η x) (φ x) = 0
  /-- `η` is normal to the hypersurface: `⟨η, dφ v⟩_L = 0`. -/
  lorentzForm_η_mvfderiv : ∀ x (v : TangentSpace I x),
    TauCeti.lorentzForm (η x) (mvfderiv I φ x v) = 0
  /-- `φ` is a spacelike isometric immersion: `⟨dφ v, dφ w⟩_L = ⟪v, w⟫`. -/
  lorentzForm_mvfderiv : ∀ x (v w : TangentSpace I x),
    TauCeti.lorentzForm (mvfderiv I φ x v) (mvfderiv I φ x w) = inner ℝ v w

end HypersurfaceDefs

section ShapeOpDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **shape operator** (Weingarten endomorphism) `A_x : T_x M →L[ℝ] T_x M` of a spacelike
hypersurface `(φ, η)` in de Sitter space, defined pointwise via the Riesz dual of the bilinear
form `(v, w) ↦ -⟨dη_x v, dφ_x w⟩_L`. Under `IsSpacelikeDeSitterHypersurface`, it satisfies the
Weingarten equation `dη_x v = -dφ_x (A_x v)`. -/
def shapeOp (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (-(((ContinuousLinearMap.compL ℝ (TangentSpace I x) (ℝ × F) ℝ).flip (mvfderiv I φ x)).comp
      (TauCeti.lorentzForm (E := F))).comp (mvfderiv I η x))

theorem shapeOp_def (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (x : M) :
    shapeOp I φ η x =
      (Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (-(((ContinuousLinearMap.compL ℝ (TangentSpace I x) (ℝ × F) ℝ).flip (mvfderiv I φ x)).comp
          (TauCeti.lorentzForm (E := F))).comp (mvfderiv I η x)) := by
  rw [shapeOp]

@[simp]
theorem inner_shapeOp (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (x : M) (v w : TangentSpace I x) :
    inner ℝ (shapeOp I φ η x v) w =
      -TauCeti.lorentzForm (mvfderiv I η x v) (mvfderiv I φ x w) := by
  rw [shapeOp_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Riemannian.Tensor.inner_rieszDual,
    neg_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

/-- The normalized **mean curvature** function `f(x) = -m⁻¹ tr A_x` of a spacelike hypersurface
`(φ, η)` in de Sitter space, matching the sign convention `tr A = -m f` for a timelike normal. -/
def meanCurv (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (x : M) : ℝ :=
  -(Module.finrank ℝ E : ℝ)⁻¹ *
    LinearMap.trace ℝ (TangentSpace I x) (shapeOp I φ η x).toLinearMap

theorem meanCurv_def (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (x : M) :
    meanCurv I φ η x =
      -(Module.finrank ℝ E : ℝ)⁻¹ *
        LinearMap.trace ℝ (TangentSpace I x) (shapeOp I φ η x).toLinearMap := by
  rw [meanCurv]

/-- Trace of the shape operator in terms of the normalized mean curvature:
`tr A_x = -m f(x)` when `0 < dim M`. -/
theorem trace_shapeOp_eq (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (hdim : 0 < Module.finrank ℝ E) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (shapeOp I φ η x).toLinearMap =
      -(Module.finrank ℝ E : ℝ) * meanCurv I φ η x := by
  have hm : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [meanCurv_def]
  field_simp [hm]

/-- A spacelike hypersurface `(φ, η)` is **totally umbilical** if at every point `x` its shape
operator is the scalar multiple `(-meanCurv I φ η x) • id`. -/
def IsTotallyUmbilical (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) : Prop :=
  ∀ x : M, shapeOp I φ η x = (-meanCurv I φ η x) • ContinuousLinearMap.id ℝ (TangentSpace I x)

theorem isTotallyUmbilical_iff (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) :
    IsTotallyUmbilical I φ η ↔
      ∀ x : M, shapeOp I φ η x =
        (-meanCurv I φ η x) • ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [IsTotallyUmbilical]

/-- When `0 < dim M`, total umbilicity is equivalent to `A_x` being a scalar multiple of the
identity at every point. -/
theorem isTotallyUmbilical_iff_exists_smul (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ η : M → ℝ × F) (hdim : 0 < Module.finrank ℝ E) :
    IsTotallyUmbilical I φ η ↔
      ∀ x : M, ∃ r : ℝ, shapeOp I φ η x = r • ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  constructor
  · intro h x
    exact ⟨-meanCurv I φ η x, h x⟩
  · intro h x
    obtain ⟨r, hr⟩ := h x
    have htr : LinearMap.trace ℝ (TangentSpace I x) (shapeOp I φ η x).toLinearMap =
        (Module.finrank ℝ E : ℝ) * r := by
      rw [hr]
      have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
        TauCeti.finrank_tangentSpace x
      simp [LinearMap.trace_id, hfin, mul_comm]
    have hm : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
    have hf : -meanCurv I φ η x = r := by
      rw [meanCurv_def, htr]
      field_simp [hm]
    rw [hf, hr]

end ShapeOpDefs

/-! ### 4. Ambient orthogonal decomposition, Weingarten, and Gauss formulas -/

namespace IsSpacelikeDeSitterHypersurface

section FirstOrder

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

/-- The immersion `φ` has `lorentzForm (φ x) (φ x) = c⁻¹`. -/
theorem lorentzForm_φ_self (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) :
    TauCeti.lorentzForm (φ x) (φ x) = c⁻¹ :=
  (mem_deSitterSpaceWith_iff (F := F)).mp (h.mem_deSitter x)

/-- Differentiating `⟨φ, φ⟩_L = c⁻¹` shows `φ x` is Lorentz-orthogonal to `dφ_x v`. -/
theorem lorentzForm_φ_mvfderiv (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    (v : TangentSpace I x) :
    TauCeti.lorentzForm (φ x) (mvfderiv I φ x v) = 0 := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, ℝ × F) φ x := (h.contMDiff_φ x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ TauCeti.lorentzForm (φ y) (φ y)) = fun _ ↦ c⁻¹ :=
    funext h.lorentzForm_φ_self
  have hd := mvfderiv_lorentzForm_apply (I := I) hφ hφ v
  rw [hconst, mvfderiv_const, zero_apply, TauCeti.lorentzForm_comm (mvfderiv I φ x v)] at hd
  linarith

/-- Differentiating `⟨η, η⟩_L = -1` shows `η x` is Lorentz-orthogonal to `dη_x v`. -/
theorem lorentzForm_η_mvfderiv_η (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    (v : TangentSpace I x) :
    TauCeti.lorentzForm (η x) (mvfderiv I η x v) = 0 := by
  have hη : MDifferentiableAt I 𝓘(ℝ, ℝ × F) η x := (h.contMDiff_η x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ TauCeti.lorentzForm (η y) (η y)) = fun _ ↦ -1 :=
    funext h.lorentzForm_η_self
  have hd := mvfderiv_lorentzForm_apply (I := I) hη hη v
  rw [hconst, mvfderiv_const, zero_apply,
    TauCeti.lorentzForm_comm (mvfderiv I η x v)] at hd
  linarith

/-- Differentiating `⟨η, φ⟩_L = 0` shows `φ x` is Lorentz-orthogonal to `dη_x v`. -/
theorem lorentzForm_φ_mvfderiv_η (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    (v : TangentSpace I x) :
    TauCeti.lorentzForm (φ x) (mvfderiv I η x v) = 0 := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, ℝ × F) φ x := (h.contMDiff_φ x).mdifferentiableAt (by simp)
  have hη : MDifferentiableAt I 𝓘(ℝ, ℝ × F) η x := (h.contMDiff_η x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ TauCeti.lorentzForm (η y) (φ y)) = fun _ ↦ 0 :=
    funext h.lorentzForm_η_φ
  have hd := mvfderiv_lorentzForm_apply (I := I) hη hφ v
  rw [hconst, mvfderiv_const, zero_apply, h.lorentzForm_η_mvfderiv x v,
    add_zero, TauCeti.lorentzForm_comm] at hd
  exact hd.symm

/-- The differential `dφ_x` is injective at every point `x : M`. -/
theorem injective_mvfderiv_φ (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) :
    Function.Injective (mvfderiv I φ x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hnorm : inner ℝ v v = 0 := by
    rw [← h.lorentzForm_mvfderiv x v v, hv, lorentzForm_zero_left]
  exact inner_self_eq_zero.mp hnorm

end FirstOrder

section ShapeOpSymmAndSmooth

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

/-- **Symmetry of the shape operator**: `⟪A_x v, w⟫ = ⟪v, A_x w⟫`. -/
theorem inner_shapeOp_symm (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    (v w : TangentSpace I x) :
    inner ℝ (shapeOp I φ η x v) w = inner ℝ v (shapeOp I φ η x w) := by
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le hmin
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  have hφ : ContMDiffAt I 𝓘(ℝ, ℝ × F) ∞ φ x := h.contMDiff_φ x
  have hη : MDifferentiableAt I 𝓘(ℝ, ℝ × F) η x := (h.contMDiff_η x).mdifferentiableAt (by simp)
  have hdφV : MDifferentiableAt I 𝓘(ℝ, ℝ × F) (fun y ↦ mvfderiv I φ y (V y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp) hV
  have hdφW : MDifferentiableAt I 𝓘(ℝ, ℝ × F) (fun y ↦ mvfderiv I φ y (W y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp) hW
  have hVW :
      TauCeti.lorentzForm (mvfderiv I η x (V x)) (mvfderiv I φ x (W x)) +
        TauCeti.lorentzForm (η x) (mvfderiv I (fun y ↦ mvfderiv I φ y (W y)) x (V x)) = 0 := by
    have h0 : (fun y ↦ TauCeti.lorentzForm (η y) (mvfderiv I φ y (W y))) = fun _ ↦ 0 :=
      funext fun y ↦ h.lorentzForm_η_mvfderiv y (W y)
    have hd := mvfderiv_lorentzForm_apply (I := I) hη hdφW (V x)
    rw [h0, mvfderiv_const, zero_apply] at hd
    exact hd.symm
  have hWV :
      TauCeti.lorentzForm (mvfderiv I η x (W x)) (mvfderiv I φ x (V x)) +
        TauCeti.lorentzForm (η x) (mvfderiv I (fun y ↦ mvfderiv I φ y (V y)) x (W x)) = 0 := by
    have h0 : (fun y ↦ TauCeti.lorentzForm (η y) (mvfderiv I φ y (V y))) = fun _ ↦ 0 :=
      funext fun y ↦ h.lorentzForm_η_mvfderiv y (V y)
    have hd := mvfderiv_lorentzForm_apply (I := I) hη hdφV (W x)
    rw [h0, mvfderiv_const, zero_apply] at hd
    exact hd.symm
  have hbr := mvfderiv_mlieBracket hφ hmin hV hW
  have hbrη : TauCeti.lorentzForm (η x) (mvfderiv I (fun y ↦ mvfderiv I φ y (W y)) x (V x)) -
      TauCeti.lorentzForm (η x) (mvfderiv I (fun y ↦ mvfderiv I φ y (V y)) x (W x)) = 0 := by
    rw [← lorentzForm_sub_right, ← hbr, h.lorentzForm_η_mvfderiv x]
  rw [hVx, hWx] at hVW hWV hbrη
  rw [real_inner_comm (shapeOp I φ η x w) v, inner_shapeOp, inner_shapeOp]
  linarith

/-- Smoothness of the shape operator as a section of the endomorphism bundle `End(TM)`. -/
theorem contMDiff_shapeOp [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (shapeOp I φ η x)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    have hinf : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [hinf]
    infer_instance
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX x
  let a := x
  have hx : x ∈ (chartAt H a).source := mem_chart_source H x
  let Φ : (y : M) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ -((TauCeti.lorentzForm (mvfderiv I η y (X y))).comp (mvfderiv I φ y))
  have hΦ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ Φ y (Riemannian.Tensor.chartLocalFrame (I := I) a j y)) x := by
    intro j
    have hopen : IsOpen (chartAt H a).source := (chartAt H a).open_source
    have hframe : ContMDiffOn I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := I) a j y))
        (chartAt H a).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) a j
    have hdηX : ContMDiffOn I 𝓘(ℝ, ℝ × F) ∞
        (fun y ↦ mvfderiv I η y (X y)) (chartAt H a).source :=
      h.contMDiff_η.contMDiffOn.contMDiffOn_mvfderiv_apply hopen hX.contMDiffOn (by simp)
    have hdφF : ContMDiffOn I 𝓘(ℝ, ℝ × F) ∞
        (fun y ↦ mvfderiv I φ y (Riemannian.Tensor.chartLocalFrame (I := I) a j y))
        (chartAt H a).source :=
      h.contMDiff_φ.contMDiffOn.contMDiffOn_mvfderiv_apply hopen hframe (by simp)
    have hL : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ -TauCeti.lorentzForm (mvfderiv I η y (X y))
          (mvfderiv I φ y (Riemannian.Tensor.chartLocalFrame (I := I) a j y)))
        (chartAt H a).source :=
      (contMDiffOn_lorentzForm_apply hdηX hdφF).neg
    exact (hL.contMDiffAt (hopen.mem_nhds hx)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ by simp [Φ])
  have hR := Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) a hx hΦ
  exact hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    dsimp only
    exact congrArg (TotalSpace.mk' E y) (ext_inner_right ℝ fun w ↦ by
      rw [inner_shapeOp, Riemannian.Tensor.inner_rieszDual]
      simp [Φ]))

/-- Smoothness of the normalized mean curvature function `meanCurv I φ η`. -/
theorem contMDiff_meanCurv [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) :
    ContMDiff I 𝓘(ℝ) ∞ (meanCurv I φ η) := by
  have hA := h.contMDiff_shapeOp
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have he : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (shapeOp I φ η y))
      e.baseSet := hA.contMDiffOn
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (eh ⟨y, shapeOp I φ η y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact he
  have ht : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ -(Module.finrank ℝ E : ℝ)⁻¹ *
        TauCeti.traceCLM ℝ E ((eh ⟨y, shapeOp I φ η y⟩).2)) e.baseSet :=
    contMDiffOn_const.mul (ContMDiffOn.clm_apply contMDiffOn_const heh)
  have hEq (y : M) (hy : y ∈ e.baseSet) :
      -(Module.finrank ℝ E : ℝ)⁻¹ * TauCeti.traceCLM ℝ E ((eh ⟨y, shapeOp I φ η y⟩).2) =
        meanCurv I φ η y := by
    let L := e.continuousLinearEquivAt ℝ y hy
    have hconj : (eh ⟨y, shapeOp I φ η y⟩).2 =
        L.toContinuousLinearMap.comp
          ((shapeOp I φ η y).comp L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy]
    rw [hconj, TauCeti.traceCLM_apply, meanCurv_def]
    have hcomp :
        (L.toContinuousLinearMap.comp
          ((shapeOp I φ η y).comp L.symm.toContinuousLinearMap)).toLinearMap =
          L.toLinearEquiv.conj (shapeOp I φ η y).toLinearMap := by
      ext v
      rfl
    rw [hcomp, LinearMap.trace_conj']
  exact (ht.congr fun y hy ↦ (hEq y hy).symm).contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))

end ShapeOpSymmAndSmooth

section FiniteDimAmbient

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

/-- The ambient Minkowski space `ℝ × F` decomposes orthogonally at every `x : M` as
`w = dφ_x v + (c * ⟨φ x, w⟩_L) • φ x - ⟨η x, w⟩_L • η x` where `v ∈ T_x M` is uniquely
determined by `∀ u, ⟪v, u⟫ = ⟨w, dφ_x u⟩_L`. -/
theorem ambient_decomp (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) (w : ℝ × F) :
    let v : TangentSpace I x :=
      Riemannian.Tensor.rieszDual (I := I) x ((TauCeti.lorentzForm w).comp (mvfderiv I φ x))
    w = mvfderiv I φ x v + (c * TauCeti.lorentzForm (φ x) w) • φ x -
      TauCeti.lorentzForm (η x) w • η x := by
  intro v
  have hv_inner : ∀ u : TangentSpace I x,
      inner ℝ v u = TauCeti.lorentzForm w (mvfderiv I φ x u) := fun u ↦ by
    simp [v, Riemannian.Tensor.inner_rieszDual]
  let Ψ : (TangentSpace I x × ℝ × ℝ) →ₗ[ℝ] ℝ × F :=
    { toFun := fun p ↦ mvfderiv I φ x p.1 + p.2.1 • φ x + p.2.2 • η x
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        abel
      map_smul' := fun a p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul,
          RingHom.id_apply, smul_eq_mul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨u, a, b⟩ hp
    change mvfderiv I φ x u + a • φ x + b • η x = 0 at hp
    have hφ0 : TauCeti.lorentzForm (φ x) (mvfderiv I φ x u + a • φ x + b • η x) = 0 := by
      rw [hp, lorentzForm_zero_right]
    rw [lorentzForm_add_right, lorentzForm_add_right, lorentzForm_smul_right,
      lorentzForm_smul_right, h.lorentzForm_φ_mvfderiv x u, h.lorentzForm_φ_self x,
      TauCeti.lorentzForm_comm (φ x) (η x), h.lorentzForm_η_φ x] at hφ0
    have ha : a = 0 := by
      have hc0 : c⁻¹ ≠ 0 := inv_ne_zero h.hc.ne'
      have ha' : a * c⁻¹ = 0 := by linarith
      exact (mul_eq_zero.mp ha').resolve_right hc0
    have hη0 : TauCeti.lorentzForm (η x) (mvfderiv I φ x u + a • φ x + b • η x) = 0 := by
      rw [hp, lorentzForm_zero_right]
    rw [lorentzForm_add_right, lorentzForm_add_right, lorentzForm_smul_right,
      lorentzForm_smul_right, h.lorentzForm_η_mvfderiv x u, h.lorentzForm_η_φ x,
      h.lorentzForm_η_self x] at hη0
    have hb : b = 0 := by linarith
    rw [ha, hb, zero_smul, zero_smul, add_zero, add_zero] at hp
    have hu : u = 0 := h.injective_mvfderiv_φ x (hp.trans (map_zero (mvfderiv I φ x)).symm)
    ext <;> simp [hu, ha, hb]
  have hfin_eq :
      Module.finrank ℝ (TangentSpace I x × ℝ × ℝ) = Module.finrank ℝ (ℝ × F) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      TauCeti.finrank_tangentSpace x, Module.finrank_self, h.hdim]
    omega
  have hΨ_surj : Function.Surjective Ψ :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq |>.mp hΨ_inj
  obtain ⟨⟨u, a, b⟩, hwu⟩ := hΨ_surj w
  change mvfderiv I φ x u + a • φ x + b • η x = w at hwu
  have ha : a = c * TauCeti.lorentzForm (φ x) w := by
    have h1 : TauCeti.lorentzForm (φ x) w = a * c⁻¹ := by
      rw [← hwu, lorentzForm_add_right, lorentzForm_add_right, lorentzForm_smul_right,
        lorentzForm_smul_right, h.lorentzForm_φ_mvfderiv x u, h.lorentzForm_φ_self x,
        TauCeti.lorentzForm_comm (φ x) (η x), h.lorentzForm_η_φ x]
      ring
    have hc0 : c ≠ 0 := h.hc.ne'
    rw [h1]
    field_simp [hc0]
  have hb : b = -TauCeti.lorentzForm (η x) w := by
    have h1 : TauCeti.lorentzForm (η x) w = -b := by
      rw [← hwu, lorentzForm_add_right, lorentzForm_add_right, lorentzForm_smul_right,
        lorentzForm_smul_right, h.lorentzForm_η_mvfderiv x u, h.lorentzForm_η_φ x,
        h.lorentzForm_η_self x]
      ring
    linarith
  have hu : u = v := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [hv_inner z, ← hwu, lorentzForm_add_left, lorentzForm_add_left, lorentzForm_smul_left,
      lorentzForm_smul_left, h.lorentzForm_mvfderiv x u z, h.lorentzForm_φ_mvfderiv x z,
      h.lorentzForm_η_mvfderiv x z]
    ring
  calc w = mvfderiv I φ x u + a • φ x + b • η x := hwu.symm
    _ = mvfderiv I φ x v + (c * TauCeti.lorentzForm (φ x) w) • φ x -
        TauCeti.lorentzForm (η x) w • η x := by
      rw [hu, ha, hb, neg_smul, ← sub_eq_add_neg]

/-- Two ambient vectors in `ℝ × F` are equal if they have the same Lorentz pairings with `φ x`,
`η x`, and every tangent vector `dφ_x u`. -/
theorem eq_of_lorentzForm_eq (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    {w₁ w₂ : ℝ × F}
    (hφ : TauCeti.lorentzForm (φ x) w₁ = TauCeti.lorentzForm (φ x) w₂)
    (hη : TauCeti.lorentzForm (η x) w₁ = TauCeti.lorentzForm (η x) w₂)
    (ht : ∀ u : TangentSpace I x,
      TauCeti.lorentzForm w₁ (mvfderiv I φ x u) = TauCeti.lorentzForm w₂ (mvfderiv I φ x u)) :
    w₁ = w₂ := by
  have hd1 := h.ambient_decomp x w₁
  have hd2 := h.ambient_decomp x w₂
  dsimp only at hd1 hd2
  have hcomp :
      (TauCeti.lorentzForm w₁).comp (mvfderiv I φ x) =
        (TauCeti.lorentzForm w₂).comp (mvfderiv I φ x) := by
    ext u
    exact ht u
  rw [hd1, hd2, hφ, hη, hcomp]

/-- **Weingarten equation**: `dη_x v = -dφ_x (A_x v)`. -/
theorem weingarten (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) (v : TangentSpace I x) :
    mvfderiv I η x v = -mvfderiv I φ x (shapeOp I φ η x v) := by
  apply h.eq_of_lorentzForm_eq x
  · rw [h.lorentzForm_φ_mvfderiv_η x v, lorentzForm_neg_right, h.lorentzForm_φ_mvfderiv x,
      neg_zero]
  · rw [h.lorentzForm_η_mvfderiv_η x v, lorentzForm_neg_right, h.lorentzForm_η_mvfderiv x,
      neg_zero]
  · intro u
    rw [lorentzForm_neg_left, h.lorentzForm_mvfderiv x, inner_shapeOp, neg_neg]

/-- **Gauss formula** in ambient Minkowski space: for differentiable vector fields `X, Y`,
`D_X(dφ Y) = dφ(∇_X Y) - ⟪A X, Y⟫ η - c ⟪X, Y⟫ φ`. -/
theorem gauss [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (h : IsSpacelikeDeSitterHypersurface I c φ η)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x (X x) =
      mvfderiv I φ x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) -
        inner ℝ (shapeOp I φ η x (X x)) (Y x) • η x -
        (c * inner ℝ (X x) (Y x)) • φ x := by
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le hmin
  have hφ : ContMDiffAt I 𝓘(ℝ, ℝ × F) ∞ φ x := h.contMDiff_φ x
  have hφ_d : MDifferentiableAt I 𝓘(ℝ, ℝ × F) φ x := hφ.mdifferentiableAt (by simp)
  have hη_d : MDifferentiableAt I 𝓘(ℝ, ℝ × F) η x := (h.contMDiff_η x).mdifferentiableAt (by simp)
  have hdφY : MDifferentiableAt I 𝓘(ℝ, ℝ × F) (fun y ↦ mvfderiv I φ y (Y y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp) hY
  apply h.eq_of_lorentzForm_eq x
  · have h0 : (fun y ↦ TauCeti.lorentzForm (φ y) (mvfderiv I φ y (Y y))) = fun _ ↦ 0 :=
      funext fun y ↦ h.lorentzForm_φ_mvfderiv y (Y y)
    have hd := mvfderiv_lorentzForm_apply (I := I) hφ_d hdφY (X x)
    rw [h0, mvfderiv_const, zero_apply, h.lorentzForm_mvfderiv x (X x) (Y x)] at hd
    have hLHS : TauCeti.lorentzForm (φ x)
        (mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x (X x)) = -inner ℝ (X x) (Y x) := by
      linarith
    rw [hLHS, lorentzForm_sub_right, lorentzForm_sub_right, lorentzForm_smul_right,
      lorentzForm_smul_right, h.lorentzForm_φ_mvfderiv x,
      TauCeti.lorentzForm_comm (φ x) (η x), h.lorentzForm_η_φ x, h.lorentzForm_φ_self x]
    have hc0 : c ≠ 0 := h.hc.ne'
    field_simp [hc0]
    ring
  · have h0 : (fun y ↦ TauCeti.lorentzForm (η y) (mvfderiv I φ y (Y y))) = fun _ ↦ 0 :=
      funext fun y ↦ h.lorentzForm_η_mvfderiv y (Y y)
    have hd := mvfderiv_lorentzForm_apply (I := I) hη_d hdφY (X x)
    rw [h0, mvfderiv_const, zero_apply] at hd
    have hLHS : TauCeti.lorentzForm (η x)
        (mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x (X x)) =
        inner ℝ (shapeOp I φ η x (X x)) (Y x) := by
      rw [inner_shapeOp]
      linarith
    rw [hLHS, lorentzForm_sub_right, lorentzForm_sub_right, lorentzForm_smul_right,
      lorentzForm_smul_right, h.lorentzForm_η_mvfderiv x, h.lorentzForm_η_self x,
      h.lorentzForm_η_φ x]
    ring
  · intro u
    let Z : Π y : M, TangentSpace I y := FiberBundle.extend E u
    have hZ : MDiffAt (T% Z) x := FiberBundle.mdifferentiableAt_extend I E u
    have hZx : Z x = u := FiberBundle.extend_apply_self E u
    let D : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) → ℝ × F :=
      fun U V ↦ mvfderiv I (fun y ↦ mvfderiv I φ y (V y)) x (U x)
    let K : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) →
        (Π y : M, TangentSpace I y) → ℝ :=
      fun U V W ↦ TauCeti.lorentzForm (D U V) (mvfderiv I φ x (W x))
    have hdiff {U V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
        (hW : MDiffAt (T% W) x) :
        mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x (U x) = K U V W + K U W V := by
      have heq : (fun y ↦ inner ℝ (V y) (W y)) =
          fun y ↦ TauCeti.lorentzForm (mvfderiv I φ y (V y)) (mvfderiv I φ y (W y)) :=
        funext fun y ↦ (h.lorentzForm_mvfderiv y (V y) (W y)).symm
      rw [heq, mvfderiv_lorentzForm_apply
        (TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp) hV)
        (TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp) hW),
        TauCeti.lorentzForm_comm (mvfderiv I φ x (V x))]
    have hbracket {U V W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x)
        (hV : MDiffAt (T% V) x) :
        inner ℝ (mlieBracket I U V x) (W x) = K U V W - K V U W := by
      rw [← h.lorentzForm_mvfderiv x, mvfderiv_mlieBracket hφ hmin hU hV, lorentzForm_sub_left]
    have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul hX hY hZ
    rw [TauCeti.Manifold.koszul_apply, hdiff hY hZ, hdiff hZ hX, hdiff hX hY,
      hbracket hX hY, hbracket hX hZ, hbracket hY hZ] at hk
    simp only [K, D, hZx] at hk
    rw [lorentzForm_sub_left, lorentzForm_sub_left, lorentzForm_smul_left, lorentzForm_smul_left,
      h.lorentzForm_mvfderiv x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) u,
      h.lorentzForm_η_mvfderiv x u, h.lorentzForm_φ_mvfderiv x u]
    linarith

end FiniteDimAmbient

section GaussCodazziAndScalar

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

/-- Differentiating `dφ_y (Z y)` along smooth vector fields `X, Y` and taking the
commutator yields both the Gauss curvature equation and the Codazzi symmetry. -/
private theorem gauss_codazzi_commutator [T2Space M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η)
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mvfderiv I φ x
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x) -
          (c • (inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x) -
            (inner ℝ (shapeOp I φ η x (Y x)) (Z x) • shapeOp I φ η x (X x) -
              inner ℝ (shapeOp I φ η x (X x)) (Z x) • shapeOp I φ η x (Y x)))) +
      (inner ℝ (((CovariantDerivative.leviCivitaConnection I M).hom
          (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) (Y x) (X x) -
        ((CovariantDerivative.leviCivitaConnection I M).hom
          (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) (X x) (Y x))
        (Z x)) • η x = 0 := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le hmin
  have hcov_met := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hcov_tor := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I (M := M)
  have hA_smooth := h.contMDiff_shapeOp
  have hAdiff (y : M) : MDiffAt (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) z (shapeOp I φ η z)) y :=
    (hA_smooth y).mdifferentiableAt (by simp)
  have hXd (y : M) : MDiffAt (T% X) y := (hX y).mdifferentiableAt (by simp)
  have hYd (y : M) : MDiffAt (T% Y) y := (hY y).mdifferentiableAt (by simp)
  have hZd (y : M) : MDiffAt (T% Z) y := (hZ y).mdifferentiableAt (by simp)
  have hXYd : MDiffAt (T% (mlieBracket I X Y)) x :=
    ((VectorField.contMDiff_mlieBracket hX hY) x).mdifferentiableAt (by simp)
  have hφ : ContMDiffAt I 𝓘(ℝ, ℝ × F) ∞ φ x := h.contMDiff_φ x
  have hφd : MDifferentiableAt I 𝓘(ℝ, ℝ × F) φ x := hφ.mdifferentiableAt (by simp)
  have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ × F) η x := (h.contMDiff_η x).mdifferentiableAt (by simp)
  have hsecond (U V : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I φ z (Z z)) y (V y)) x (U x) =
        mvfderiv I φ x (cov (fun y ↦ cov Z y (V y)) x (U x) +
          inner ℝ (shapeOp I φ η x (V x)) (Z x) • shapeOp I φ η x (U x) -
          (c * inner ℝ (V x) (Z x)) • U x) -
        (inner ℝ (shapeOp I φ η x (U x)) (cov Z x (V x)) +
          mvfderiv I (fun y ↦ inner ℝ (shapeOp I φ η y (V y)) (Z y)) x (U x)) • η x -
        (c * inner ℝ (U x) (cov Z x (V x)) +
          c * mvfderiv I (fun y ↦ inner ℝ (V y) (Z y)) x (U x)) • φ x := by
    have hUd (y : M) : MDiffAt (T% U) y := (hU y).mdifferentiableAt (by simp)
    have hVd (y : M) : MDiffAt (T% V) y := (hV y).mdifferentiableAt (by simp)
    have hZ' : CMDiff (∞ + 1) (T% Z) := by simpa using hZ
    have hcovVZ : CMDiff ∞ (T% (fun y ↦ cov Z y (V y))) := cov.contMDiff_apply hV hZ'
    have hcovVZd : MDiffAt (T% (fun y ↦ cov Z y (V y))) x := (hcovVZ x).mdifferentiableAt (by simp)
    have hEq : (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I φ z (Z z)) y (V y)) =
        ((fun y ↦ mvfderiv I φ y (cov Z y (V y))) -
          ((fun y ↦ inner ℝ (shapeOp I φ η y (V y)) (Z y)) • η)) -
          ((fun y ↦ c * inner ℝ (V y) (Z y)) • φ) :=
      funext fun y ↦ h.gauss (hVd y) (hZd y)
    have ht1 : MDifferentiableAt I 𝓘(ℝ, ℝ × F) (fun y ↦ mvfderiv I φ y (cov Z y (V y))) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp) hcovVZd
    have ha2 : MDiffAt (fun y ↦ inner ℝ (shapeOp I φ η y (V y)) (Z y)) x :=
      TauCeti.Manifold.mdifferentiableAt_inner ((hAdiff x).clm_bundle_apply (hVd x)) (hZd x)
    have ha3 : MDiffAt (fun y ↦ c * inner ℝ (V y) (Z y)) x :=
      (mdifferentiableAt_const (c := c)).mul
        (TauCeti.Manifold.mdifferentiableAt_inner (hVd x) (hZd x))
    have hmul : mvfderiv I (fun y ↦ c * inner ℝ (V y) (Z y)) x (U x) =
        c * mvfderiv I (fun y ↦ inner ℝ (V y) (Z y)) x (U x) := by
      have hfun : (fun y ↦ c * inner ℝ (V y) (Z y)) = c • fun y ↦ inner ℝ (V y) (Z y) := rfl
      have hsc := TauCeti.mvfderiv_const_smul_field (I := I) (fun y ↦ inner ℝ (V y) (Z y)) x c
      simpa only [hfun, smul_apply, smul_eq_mul] using
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (U x)) hsc
    rw [hEq, mvfderiv_sub (ht1.sub (ha2.smul hηd)) (ha3.smul hφd),
      mvfderiv_sub ht1 (ha2.smul hηd), sub_apply, sub_apply,
      mvfderiv_smul ha2 hηd, mvfderiv_smul ha3 hφd, add_apply, add_apply,
      smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, h.gauss (hUd x) hcovVZd, h.weingarten x (U x), hmul,
      map_sub (mvfderiv I φ x), map_add (mvfderiv I φ x), map_smul, map_smul]
    simp only [smul_neg]
    module
  have hdφZ_smooth : ContMDiff I 𝓘(ℝ, ℝ × F) ∞ (fun y ↦ mvfderiv I φ y (Z y)) :=
    (h.contMDiff_φ.contMDiff_mvfderiv_apply (by simp)).comp (hZ : CMDiff ∞ (T% Z))
  have hcomm :
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I φ z (Z z)) y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I φ z (Z z)) y (X y)) x (Y x) -
        mvfderiv I (fun y ↦ mvfderiv I φ y (Z y)) x (mlieBracket I X Y x) = 0 :=
    sub_eq_zero.mpr (mvfderiv_mlieBracket (hdφZ_smooth x) hmin (hXd x) (hYd x)).symm
  rw [hsecond X Y hX hY, hsecond Y X hY hX, h.gauss hXYd (hZd x)] at hcomm
  have hdAYZ : mvfderiv I (fun y ↦ inner ℝ (shapeOp I φ η y (Y y)) (Z y)) x (X x) =
      inner ℝ ((cov.hom cov (shapeOp I φ η) x) (X x) (Y x) +
        shapeOp I φ η x (cov Y x (X x))) (Z x) +
      inner ℝ (shapeOp I φ η x (Y x)) (cov Z x (X x)) := by
    rw [hcov_met.mvfderiv_inner_eq X ((hAdiff x).clm_bundle_apply (hYd x)) (hZd x),
      CovariantDerivative.hom_apply cov cov (hAdiff x) (hYd x) (X x), sub_add_cancel]
  have hdAXZ : mvfderiv I (fun y ↦ inner ℝ (shapeOp I φ η y (X y)) (Z y)) x (Y x) =
      inner ℝ ((cov.hom cov (shapeOp I φ η) x) (Y x) (X x) +
        shapeOp I φ η x (cov X x (Y x))) (Z x) +
      inner ℝ (shapeOp I φ η x (X x)) (cov Z x (Y x)) := by
    rw [hcov_met.mvfderiv_inner_eq Y ((hAdiff x).clm_bundle_apply (hXd x)) (hZd x),
      CovariantDerivative.hom_apply cov cov (hAdiff x) (hXd x) (Y x), sub_add_cancel]
  have hdYZ := hcov_met.mvfderiv_inner_eq X (hYd x) (hZd x)
  have hdXZ := hcov_met.mvfderiv_inner_eq Y (hXd x) (hZd x)
  have htor : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x := by
    have ht := CovariantDerivative.torsion_apply cov (hXd x) (hYd x)
    have h0 : cov.torsion x (X x) (Y x) = 0 := by rw [hcov_tor]; simp
    rw [h0] at ht; exact sub_eq_zero.mp ht.symm
  have hR_eq : cov.curvatureTensor x (X x) (Y x) (Z x) =
      cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x) -
        cov Z x (mlieBracket I X Y x) := by
    rw [cov.curvatureTensor_apply x hX hY hZ, CovariantDerivative.curvatureOperator_apply]
  rw [hdAYZ, hdAXZ, hdYZ, hdXZ] at hcomm
  have hφ_coeff :
      (c * inner ℝ (Y x) (cov Z x (X x)) +
          c * (inner ℝ (cov X x (Y x)) (Z x) + inner ℝ (X x) (cov Z x (Y x)))) -
        (c * inner ℝ (X x) (cov Z x (Y x)) +
          c * (inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x)))) +
        c * inner ℝ (mlieBracket I X Y x) (Z x) = 0 := by
    rw [← htor, inner_sub_left]; ring
  have hη_coeff :
      inner ℝ (shapeOp I φ η x (Y x)) (cov Z x (X x)) +
          (inner ℝ ((cov.hom cov (shapeOp I φ η) x) (Y x) (X x) +
            shapeOp I φ η x (cov X x (Y x))) (Z x) +
            inner ℝ (shapeOp I φ η x (X x)) (cov Z x (Y x))) -
        (inner ℝ (shapeOp I φ η x (X x)) (cov Z x (Y x)) +
          (inner ℝ ((cov.hom cov (shapeOp I φ η) x) (X x) (Y x) +
            shapeOp I φ η x (cov Y x (X x))) (Z x) +
            inner ℝ (shapeOp I φ η x (Y x)) (cov Z x (X x)))) +
        inner ℝ (shapeOp I φ η x (mlieBracket I X Y x)) (Z x) =
      inner ℝ ((cov.hom cov (shapeOp I φ η) x) (Y x) (X x)) (Z x) -
        inner ℝ ((cov.hom cov (shapeOp I φ η) x) (X x) (Y x)) (Z x) := by
    rw [← htor, map_sub, inner_sub_left, inner_add_left, inner_add_left]; ring
  rw [← hcomm, hR_eq]
  simp only [map_add, map_sub, map_smul, inner_sub_left]
  dsimp only at hdYZ hdXZ
  set rφ := -(c * inner ℝ (X x) (cov Z x (Y x)) +
      c * (inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x)))) -
    -(c * inner ℝ (Y x) (cov Z x (X x)) +
      c * (inner ℝ (cov X x (Y x)) (Z x) + inner ℝ (X x) (cov Z x (Y x)))) -
    -(c * inner ℝ (mlieBracket I X Y x) (Z x))
  have hrφ : rφ = 0 := by dsimp [rφ]; linarith [hφ_coeff]
  have h_sub : mvfderiv I φ x (cov (fun y ↦ cov Z y (Y y)) x (X x)) -
      mvfderiv I φ x (cov (fun y ↦ cov Z y (X y)) x (Y x)) -
      mvfderiv I φ x (cov Z x (mlieBracket I X Y x)) -
      (c • (inner ℝ (Y x) (Z x) • mvfderiv I φ x (X x) -
        inner ℝ (X x) (Z x) • mvfderiv I φ x (Y x)) -
        (inner ℝ (shapeOp I φ η x (Y x)) (Z x) • mvfderiv I φ x (shapeOp I φ η x (X x)) -
          inner ℝ (shapeOp I φ η x (X x)) (Z x) • mvfderiv I φ x (shapeOp I φ η x (Y x)))) +
      (inner ℝ ((cov.hom cov (shapeOp I φ η) x) (Y x) (X x)) (Z x) -
        inner ℝ ((cov.hom cov (shapeOp I φ η) x) (X x) (Y x)) (Z x)) • η x =
      (mvfderiv I φ x (cov (fun y ↦ cov Z y (Y y)) x (X x)) +
          inner ℝ (shapeOp I φ η x (Y x)) (Z x) • mvfderiv I φ x (shapeOp I φ η x (X x)) -
          (c * inner ℝ (Y x) (Z x)) • mvfderiv I φ x (X x) -
          (inner ℝ (shapeOp I φ η x (X x)) (cov Z x (Y x)) +
            (inner ℝ ((cov.hom cov (shapeOp I φ η) x) (X x) (Y x) +
              shapeOp I φ η x (cov Y x (X x))) (Z x) +
              inner ℝ (shapeOp I φ η x (Y x)) (cov Z x (X x)))) • η x -
          (c * inner ℝ (X x) (cov Z x (Y x)) +
            c * (inner ℝ (cov Y x (X x)) (Z x) + inner ℝ (Y x) (cov Z x (X x)))) • φ x) -
        (mvfderiv I φ x (cov (fun y ↦ cov Z y (X y)) x (Y x)) +
          inner ℝ (shapeOp I φ η x (X x)) (Z x) • mvfderiv I φ x (shapeOp I φ η x (Y x)) -
          (c * inner ℝ (X x) (Z x)) • mvfderiv I φ x (Y x) -
          (inner ℝ (shapeOp I φ η x (Y x)) (cov Z x (X x)) +
            (inner ℝ ((cov.hom cov (shapeOp I φ η) x) (Y x) (X x) +
              shapeOp I φ η x (cov X x (Y x))) (Z x) +
              inner ℝ (shapeOp I φ η x (X x)) (cov Z x (Y x)))) • η x -
          (c * inner ℝ (Y x) (cov Z x (X x)) +
            c * (inner ℝ (cov X x (Y x)) (Z x) + inner ℝ (X x) (cov Z x (Y x)))) • φ x) -
        (mvfderiv I φ x (cov Z x (mlieBracket I X Y x)) -
          inner ℝ (shapeOp I φ η x (mlieBracket I X Y x)) (Z x) • η x -
          (c * inner ℝ (mlieBracket I X Y x) (Z x)) • φ x) -
        rφ • φ x := by
    rw [← hη_coeff]; dsimp [rφ]; simp only [mul_smul]; module
  have h_eq := h_sub
  change _ = _ at h_eq
  rw [h_eq, hrφ, zero_smul, sub_zero]

/-- **Gauss curvature equation**: for every `x : M` and `u, v, w ∈ T_x M`,
`R(u, v) w = c (⟪v, w⟫ u - ⟪u, w⟫ v) - (⟪A v, w⟫ A u - ⟪A u, w⟫ A v)`. -/
theorem curvatureTensor_eq [T2Space M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v w =
      c • (inner ℝ v w • u - inner ℝ u w • v) -
        (inner ℝ (shapeOp I φ η x v) w • shapeOp I φ η x u -
          inner ℝ (shapeOp I φ η x u) w • shapeOp I φ η x v) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hc := h.gauss_codazzi_commutator hX hY hZ x
  set T := (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x) -
    (c • (inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x) -
      (inner ℝ (shapeOp I φ η x (Y x)) (Z x) • shapeOp I φ η x (X x) -
        inner ℝ (shapeOp I φ η x (X x)) (Z x) • shapeOp I φ η x (Y x)))
  refine sub_eq_zero.mp (ext_inner_right ℝ fun z ↦ ?_)
  have h0 := congrArg (fun a : ℝ × F ↦ TauCeti.lorentzForm a (mvfderiv I φ x z)) hc
  rw [lorentzForm_zero_left, lorentzForm_add_left, lorentzForm_smul_left,
    h.lorentzForm_mvfderiv x T z, h.lorentzForm_η_mvfderiv x z, mul_zero, add_zero] at h0
  rw [inner_zero_left]
  exact h0

/-- **Codazzi equation**: `(∇_u A) v = (∇_v A) u` for all `x : M` and `u, v ∈ T_x M`. -/
theorem codazzi [T2Space M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) (u v : TangentSpace I x) :
    ((CovariantDerivative.leviCivitaConnection I M).hom
      (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) u v =
    ((CovariantDerivative.leviCivitaConnection I M).hom
      (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) v u := by
  refine ext_inner_right ℝ fun w ↦ ?_
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hc := h.gauss_codazzi_commutator hX hY hZ x
  have hη0 := congrArg (fun a : ℝ × F ↦ TauCeti.lorentzForm (η x) a) hc
  rw [lorentzForm_zero_right, lorentzForm_add_right, lorentzForm_smul_right,
    h.lorentzForm_η_mvfderiv x, h.lorentzForm_η_self x, zero_add] at hη0
  have hr : inner ℝ (((CovariantDerivative.leviCivitaConnection I M).hom
      (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) (Y x) (X x) -
    ((CovariantDerivative.leviCivitaConnection I M).hom
      (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) (X x) (Y x))
    (Z x) = 0 := by linarith
  rw [inner_sub_left, sub_eq_zero] at hr
  exact hr.symm

/-- **Scalar curvature identity** in terms of an orthonormal basis `b` of `T_x M`:
`S(x) = m (m - 1) c - m² f(x)² + ∑_i ‖A_x (b i)‖²`. -/
theorem scalarCurvature_eq_sum [T2Space M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * c -
        (Module.finrank ℝ E : ℝ) ^ 2 * meanCurv I φ η x ^ 2 +
        ∑ i, ‖shapeOp I φ η x (b i)‖ ^ 2 := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  rw [cov.scalarCurvature_eq_sum_inner_curvatureTensor x b]
  have hterm (k j : ι) :
      inner ℝ (b k)
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x (b k) (b j) (b j)) =
      c * (inner ℝ (b j) (b j) * inner ℝ (b k) (b k) - inner ℝ (b k) (b j) ^ 2) -
        (inner ℝ (shapeOp I φ η x (b j)) (b j) * inner ℝ (shapeOp I φ η x (b k)) (b k) -
          inner ℝ (shapeOp I φ η x (b k)) (b j) ^ 2) := by
    rw [h.curvatureTensor_eq x (b k) (b j) (b j), inner_sub_right, inner_smul_right,
      inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, ← h.inner_shapeOp_symm x (b k) (b j),
      real_inner_comm (shapeOp I φ η x (b k)) (b k)]
    ring
  have hterm' (k j : ι) :
      inner ℝ (b k) (cov.curvatureTensor x (b k) (b j) (b j)) =
      c * (inner ℝ (b j) (b j) * inner ℝ (b k) (b k) - inner ℝ (b k) (b j) ^ 2) -
        (inner ℝ (shapeOp I φ η x (b j)) (b j) * inner ℝ (shapeOp I φ η x (b k)) (b k) -
          inner ℝ (shapeOp I φ η x (b k)) (b j) ^ 2) := hterm k j
  simp_rw [hterm']
  classical
  have h1 : (∑ j : ι, ∑ k : ι,
      c * (inner ℝ (b j) (b j) * inner ℝ (b k) (b k) - inner ℝ (b k) (b j) ^ 2)) =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * c := by
    have hcard : (Fintype.card ι : ℝ) = Module.finrank ℝ E := by
      rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace x]
    have hinner (k j : ι) :
        c * (inner ℝ (b j) (b j) * inner ℝ (b k) (b k) - inner ℝ (b k) (b j) ^ 2) =
        c * (1 - if k = j then (1 : ℝ) else 0) := by
      rw [b.inner_eq_one j, b.inner_eq_one k, b.inner_eq_ite k j]; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : (∑ j : ι, ∑ k : ι, c * (1 - if k = j then (1 : ℝ) else 0)) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * c := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hsum, hcard]
  have htr : ∑ j : ι, inner ℝ (shapeOp I φ η x (b j)) (b j) =
      -(Module.finrank ℝ E : ℝ) * meanCurv I φ η x := by
    by_cases hdim : 0 < Module.finrank ℝ E
    · rw [← trace_shapeOp_eq I φ η hdim x,
        LinearMap.trace_eq_sum_inner (shapeOp I φ η x).toLinearMap b]
      refine Finset.sum_congr rfl fun j _ ↦ real_inner_comm (b j) _
    · have hm0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
      have hcard0 : Fintype.card ι = 0 := by
        rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace x, hm0]
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      simp [hm0]
  have h2 : (∑ j : ι, ∑ k : ι,
      inner ℝ (shapeOp I φ η x (b j)) (b j) * inner ℝ (shapeOp I φ η x (b k)) (b k)) =
      (Module.finrank ℝ E : ℝ) ^ 2 * meanCurv I φ η x ^ 2 := by
    have hfac : (∑ j : ι, ∑ k : ι,
        inner ℝ (shapeOp I φ η x (b j)) (b j) * inner ℝ (shapeOp I φ η x (b k)) (b k)) =
        (∑ j : ι, inner ℝ (shapeOp I φ η x (b j)) (b j)) *
          (∑ k : ι, inner ℝ (shapeOp I φ η x (b k)) (b k)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    rw [hfac, htr]; ring
  have h3 : (∑ j : ι, ∑ k : ι, inner ℝ (shapeOp I φ η x (b k)) (b j) ^ 2) =
      ∑ k : ι, ‖shapeOp I φ η x (b k)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : ∑ j : ι, inner ℝ (shapeOp I φ η x (b k)) (b j) ^ 2 =
        inner ℝ (shapeOp I φ η x (b k)) (shapeOp I φ η x (b k)) := by
      rw [← b.sum_inner_mul_inner (shapeOp I φ η x (b k)) (shapeOp I φ η x (b k))]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b j), sq]
    rw [hsq, real_inner_self_eq_norm_sq]
  simp_rw [Finset.sum_sub_distrib, h1, h2, h3]
  ring

/-- **Scalar curvature identity** in terms of the Frobenius norm `‖A_x‖_F`:
`S(x) = m (m - 1) c - m² f(x)² + ‖A_x‖_F²`. -/
theorem scalarCurvature_eq [T2Space M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * c -
        (Module.finrank ℝ E : ℝ) ^ 2 * meanCurv I φ η x ^ 2 +
        TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (TangentSpace I x) (TangentSpace I x)
          (shapeOp I φ η x).toLinearMap ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [h.scalarCurvature_eq_sum x b,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b (shapeOp I φ η x).toLinearMap]
  rfl

/-- **Divergence of the shape operator**: for any orthonormal basis `b` of `T_x M` and `v ∈ T_x M`,
`∑_i ⟪(∇_{b i} A) (b i), v⟫ = -m df_x(v)` (so `div A = -m grad f`). -/
theorem divergence_shapeOp_apply [T2Space M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    ∑ i, inner ℝ (((CovariantDerivative.leviCivitaConnection I M).hom
        (CovariantDerivative.leviCivitaConnection I M) (shapeOp I φ η) x) (b i) (b i)) v =
      -(Module.finrank ℝ E : ℝ) * mvfderiv I (meanCurv I φ η) x v := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hAdiff : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (shapeOp I φ η y)) x :=
    (h.contMDiff_shapeOp x).mdifferentiableAt (by simp)
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ).comp (shapeOp I φ η y)
  have hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    simpa [B] using TauCeti.Manifold.mdifferentiableAt_inner (hAdiff.clm_bundle_apply hσ) hτ
  have htr_fun : (fun y ↦ TauCeti.bilinFormTrace (B y).toLinearMap₁₂) =
      fun y ↦ -(Module.finrank ℝ E : ℝ) * meanCurv I φ η y := by
    funext y
    let byy := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.bilinFormTrace_eq_sum _ byy]
    simp only [B, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply]
    by_cases hdim : 0 < Module.finrank ℝ E
    · rw [← trace_shapeOp_eq I φ η hdim y,
        LinearMap.trace_eq_sum_inner (shapeOp I φ η y).toLinearMap byy]
      refine Finset.sum_congr rfl fun j _ ↦ real_inner_comm (byy j) _
    · have hm0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
      have hcard0 : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I y))) = 0 := by
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace y, hm0]
      have : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I y))) :=
        Fintype.card_eq_zero_iff.mp hcard0
      simp [hm0]
  have hderiv_tr : mvfderiv I (fun y ↦ -(Module.finrank ℝ E : ℝ) * meanCurv I φ η y) x v =
      -(Module.finrank ℝ E : ℝ) * mvfderiv I (meanCurv I φ η) x v := by
    have hfun : (fun y ↦ -(Module.finrank ℝ E : ℝ) * meanCurv I φ η y) =
        (-(Module.finrank ℝ E : ℝ)) • meanCurv I φ η := rfl
    have hsc := TauCeti.mvfderiv_const_smul_field (I := I) (meanCurv I φ η) x
      (-(Module.finrank ℝ E : ℝ))
    simpa only [hfun, smul_apply, smul_eq_mul] using
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) hsc
  rw [← hderiv_tr, ← htr_fun, hcov.mvfderiv_bilinFormTrace hB b v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : MDiffAt (T% (FiberBundle.extend E (b i))) x :=
    FiberBundle.mdifferentiableAt_extend I E (b i)
  have hderiv := cov.derivBilinearTensor_apply hB hbi hbi v
  simp only [FiberBundle.extend_apply_self, B, ContinuousLinearMap.coe_comp,
    Function.comp_apply, innerSL_apply_apply] at hderiv
  have hmet := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) (hAdiff.clm_bundle_apply hbi) hbi
  simp only [FiberBundle.extend_apply_self] at hmet
  have hhom := CovariantDerivative.hom_apply cov cov hAdiff hbi v
  simp only [FiberBundle.extend_apply_self] at hhom
  have hsymm_deriv : ∀ z u w : TangentSpace I x,
      inner ℝ ((cov.hom cov (shapeOp I φ η) x) z u) w =
        inner ℝ u ((cov.hom cov (shapeOp I φ η) x) z w) := by
    intro z u w
    let U : Π y : M, TangentSpace I y := FiberBundle.extend E u
    let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
    have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E u
    have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
    have hfun : (fun y ↦ inner ℝ (shapeOp I φ η y (U y)) (W y)) =
        fun y ↦ inner ℝ (U y) (shapeOp I φ η y (W y)) :=
      funext fun y ↦ h.inner_shapeOp_symm y (U y) (W y)
    have hL := hcov.mvfderiv_inner_eq (FiberBundle.extend E z) (hAdiff.clm_bundle_apply hU) hW
    have hR := hcov.mvfderiv_inner_eq (FiberBundle.extend E z) hU (hAdiff.clm_bundle_apply hW)
    rw [hfun] at hL
    have heq := hL.symm.trans hR
    have h1 := CovariantDerivative.hom_apply cov cov hAdiff hU z
    have h2 := CovariantDerivative.hom_apply cov cov hAdiff hW z
    simp only [U, W, FiberBundle.extend_apply_self] at heq h1 h2
    rw [h1, h2, inner_sub_left, inner_sub_right]
    have hs1 := h.inner_shapeOp_symm x (cov U x z) w
    have hs2 := (h.inner_shapeOp_symm x u (cov W x z)).symm
    linarith
  have hval : cov.derivBilinearTensor B x (b i) (b i) v =
      inner ℝ ((cov.hom cov (shapeOp I φ η) x) v (b i)) (b i) := by
    rw [hderiv, hmet, hhom, inner_sub_left]; ring
  rw [hval, hsymm_deriv v (b i) (b i), show (cov.hom cov (shapeOp I φ η) x) v (b i) =
    (cov.hom cov (shapeOp I φ η) x) (b i) v from (h.codazzi x (b i) v).symm,
    ← hsymm_deriv (b i) (b i) v]

end GaussCodazziAndScalar

end IsSpacelikeDeSitterHypersurface

/-! ### 6. Concrete non-vacuity witnesses: totally umbilical spherical slices -/

section SphericalSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)]

/-- Ambient immersion `φ(θ) = (sinh t / √c, (cosh t / √c) • θ)` of a totally umbilical
spherical slice into scaled de Sitter space `deSitterSpaceWith E c`. -/
def sphericalSliceImmersion (c t : ℝ) (θ : sphere (0 : E) 1) : ℝ × E :=
  (Real.sinh t / Real.sqrt c, (Real.cosh t / Real.sqrt c) • (θ : E))

/-- Unit timelike normal field `η(θ) = (cosh t, sinh t • θ)` along the spherical slice. -/
def sphericalSliceNormal (t : ℝ) (θ : sphere (0 : E) 1) : ℝ × E :=
  (Real.cosh t, Real.sinh t • (θ : E))

theorem sphericalSliceImmersion_def (c t : ℝ) (θ : sphere (0 : E) 1) :
    sphericalSliceImmersion c t θ =
      (Real.sinh t / Real.sqrt c, (Real.cosh t / Real.sqrt c) • (θ : E)) := by
  rw [sphericalSliceImmersion]

theorem sphericalSliceNormal_def (t : ℝ) (θ : sphere (0 : E) 1) :
    sphericalSliceNormal t θ = (Real.cosh t, Real.sinh t • (θ : E)) := by
  rw [sphericalSliceNormal]

private lemma mvfderiv_sphericalSlice_map (a b r : ℝ) (hr : 0 < r)
    (p : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr))
    (v : TangentSpace (𝓡 m) p) :
    mvfderiv (𝓡 m)
        (fun q : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr) ↦
          ((a, b • (q.ofWithMetric : E)) : ℝ × E))
        p v =
      (0, b • mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) p.ofWithMetric
        (mfderiv (𝓡 m) (𝓡 m) TauCeti.WithMetric.ofWithMetric p v)) := by
  have hcomp :
      (fun q : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr) ↦
        ((a, b • (q.ofWithMetric : E)) : ℝ × E)) =
      (fun q : sphere (0 : E) 1 ↦ (a, b • (q : E))) ∘ TauCeti.WithMetric.ofWithMetric := rfl
  rw [hcomp, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hlin : (fun q : sphere (0 : E) 1 ↦ (a, b • (q : E))) =
      (fun x : E ↦ (a, b • x)) ∘ ((↑) : sphere (0 : E) 1 → E) := rfl
  have hι : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) p.ofWithMetric :=
    (contMDiff_coe_sphere (m := 1) p.ofWithMetric).mdifferentiableAt one_ne_zero
  let L : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (b • ContinuousLinearMap.id ℝ E)
  have hF : HasFDerivAt (fun x : E ↦ (a, b • x)) L (p.ofWithMetric : E) :=
    (hasFDerivAt_const (𝕜 := ℝ) a (p.ofWithMetric : E)).prodMk
      ((hasFDerivAt_id (p.ofWithMetric : E)).const_smul b)
  rw [hlin, TauCeti.mvfderiv_comp_apply_of_differentiableAt hF.differentiableAt hι, hF.fderiv]
  rfl

/-- Every spherical slice `S^m(cosh t / √c)` embeds as a smooth spacelike hypersurface in
`deSitterSpaceWith E c` (`c > 0`, `t : ℝ`). -/
theorem isSpacelikeDeSitterHypersurface_sphericalSlice {c : ℝ} (hc : 0 < c) (t : ℝ) :
    let r : ℝ := Real.cosh t / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos t) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr
    IsSpacelikeDeSitterHypersurface (𝓡 m) c
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c t q.ofWithMetric)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal t q.ofWithMetric) := by
  intro r hr g
  have hdimE : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    rw [finrank_euclideanSpace_fin]; exact Fact.out
  have hnorm_sq (θ : sphere (0 : E) 1) : ⟪(θ : E), (θ : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  have hdφ (q : TauCeti.WithMetric g) (v : TangentSpace (𝓡 m) q) :
      mvfderiv (𝓡 m) (fun p ↦ sphericalSliceImmersion c t p.ofWithMetric) q v =
        (0, r • mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) q.ofWithMetric
          (mfderiv (𝓡 m) (𝓡 m) TauCeti.WithMetric.ofWithMetric q v)) :=
    mvfderiv_sphericalSlice_map (Real.sinh t / Real.sqrt c) r r hr q v
  refine
    { hc := hc
      hdim := hdimE
      contMDiff_φ := (contDiff_const.prodMk (contDiff_const.smul contDiff_id)).contMDiff.comp
        ((contMDiff_coe_sphere (E := E) (n := m) (m := ∞)).comp
          (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g)))
      contMDiff_η := (contDiff_const.prodMk (contDiff_const.smul contDiff_id)).contMDiff.comp
        ((contMDiff_coe_sphere (E := E) (n := m) (m := ∞)).comp
          (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g)))
      mem_deSitter := fun q ↦ by
        rw [mem_deSitterSpaceWith_iff, sphericalSliceImmersion_def, TauCeti.lorentzForm_apply,
          real_inner_smul_left, real_inner_smul_right, hnorm_sq q.ofWithMetric]
        calc (Real.cosh t / Real.sqrt c) * ((Real.cosh t / Real.sqrt c) * 1) -
              (Real.sinh t / Real.sqrt c) * (Real.sinh t / Real.sqrt c)
            = (Real.cosh t ^ 2 - Real.sinh t ^ 2) / Real.sqrt c ^ 2 := by ring
          _ = c⁻¹ := by rw [Real.cosh_sq_sub_sinh_sq t, Real.sq_sqrt hc.le, one_div]
      lorentzForm_η_self := fun q ↦ by
        rw [sphericalSliceNormal_def, TauCeti.lorentzForm_apply, real_inner_smul_left,
          real_inner_smul_right, hnorm_sq q.ofWithMetric]
        linarith [Real.cosh_sq_sub_sinh_sq t]
      lorentzForm_η_φ := fun q ↦ by
        rw [sphericalSliceNormal_def, sphericalSliceImmersion_def, TauCeti.lorentzForm_apply,
          real_inner_smul_left, real_inner_smul_right, hnorm_sq q.ofWithMetric]; ring
      lorentzForm_η_mvfderiv := fun q v ↦ by
        rw [hdφ q v, sphericalSliceNormal_def, TauCeti.lorentzForm_apply, real_inner_smul_left,
          real_inner_smul_right, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]; ring
      lorentzForm_mvfderiv := fun q v w ↦ by
        rw [hdφ q v, hdφ q w, TauCeti.lorentzForm_apply, real_inner_smul_left,
          real_inner_smul_right, zero_mul, sub_zero, TauCeti.WithMetric.inner_def,
          TauCeti.sphereRoundMetricOfRadius_inner, TauCeti.inner_tangentSpace_sphere]; ring }

/-- The shape operator of the spherical slice `S^m(cosh t / √c)` is `-(√c * tanh t) • id`. -/
theorem shapeOp_sphericalSlice {c : ℝ} (hc : 0 < c) (t : ℝ) :
    let r : ℝ := Real.cosh t / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos t) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr
    ∀ q : TauCeti.WithMetric g,
      shapeOp (𝓡 m)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c t q.ofWithMetric)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal t q.ofWithMetric) q =
      -(Real.sqrt c * Real.tanh t) • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 m) q) := by
  intro r hr g q
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  have hdφ := mvfderiv_sphericalSlice_map (E := E) (m := m) (Real.sinh t / Real.sqrt c) r r hr q w
  have hdη := mvfderiv_sphericalSlice_map (E := E) (m := m) (Real.cosh t) (Real.sinh t) r hr q v
  rw [inner_shapeOp, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    show (fun p : TauCeti.WithMetric g ↦ sphericalSliceImmersion c t p.ofWithMetric) =
      fun p ↦ (Real.sinh t / Real.sqrt c, r • (p.ofWithMetric : E)) from rfl,
    show (fun p : TauCeti.WithMetric g ↦ sphericalSliceNormal t p.ofWithMetric) =
      fun p ↦ (Real.cosh t, Real.sinh t • (p.ofWithMetric : E)) from rfl,
    hdη, hdφ, TauCeti.lorentzForm_apply, real_inner_smul_left, real_inner_smul_right, zero_mul,
    sub_zero, TauCeti.WithMetric.inner_def, TauCeti.sphereRoundMetricOfRadius_inner,
    TauCeti.inner_tangentSpace_sphere, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  dsimp only [r]
  field_simp [hcosh, hsqrt]
  ring

/-- For `0 < m`, the normalized mean curvature of the spherical slice `S^m(cosh t / √c)` is
the constant `√c * tanh t`. -/
theorem meanCurv_sphericalSlice {c : ℝ} (hc : 0 < c) (hm : 0 < m) (t : ℝ) :
    let r : ℝ := Real.cosh t / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos t) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr
    ∀ q : TauCeti.WithMetric g,
      meanCurv (𝓡 m)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c t q.ofWithMetric)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal t q.ofWithMetric) q =
      Real.sqrt c * Real.tanh t := by
  intro r hr g q
  rw [meanCurv_def, shapeOp_sphericalSlice hc t q]
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 m) q) = m := by
    rw [TauCeti.finrank_tangentSpace q, finrank_euclideanSpace_fin]
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [hfin, hfinE, LinearMap.trace_id]
  field_simp [hm0]

/-- Every spherical slice `S^m(cosh t / √c)` with `0 < m` is totally umbilical in
`deSitterSpaceWith E c`. -/
theorem isTotallyUmbilical_sphericalSlice {c : ℝ} (hc : 0 < c) (hm : 0 < m) (t : ℝ) :
    let r : ℝ := Real.cosh t / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos t) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := m) r hr
    IsTotallyUmbilical (𝓡 m)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c t q.ofWithMetric)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal t q.ofWithMetric) := by
  intro r hr g q
  rw [shapeOp_sphericalSlice hc t q, meanCurv_sphericalSlice hc hm t q]

end SphericalSlice

section SphericalSliceWitnesses

/-- Positive non-minimal witness: the spherical slice at `t = 1` in
`deSitterSpaceWith (EuclideanSpace ℝ (Fin (m + 1))) c` (`m > 0`, `c > 0`) is totally umbilical
with strictly positive constant mean curvature `√c tanh 1`. -/
theorem exists_nonminimal_totallyUmbilical_sphericalSlice {m : ℕ} {c : ℝ} (hc : 0 < c)
    (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact m
    let r : ℝ := Real.cosh 1 / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos 1) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) r hr
    IsSpacelikeDeSitterHypersurface (𝓡 m) c
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 1 q.ofWithMetric)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 1 q.ofWithMetric) ∧
    IsTotallyUmbilical (𝓡 m)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 1 q.ofWithMetric)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 1 q.ofWithMetric) ∧
    ∀ q : TauCeti.WithMetric g,
      0 < meanCurv (𝓡 m)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 1 q.ofWithMetric)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 1 q.ofWithMetric) q := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact m
  intro r hr g
  refine ⟨isSpacelikeDeSitterHypersurface_sphericalSlice hc 1,
    isTotallyUmbilical_sphericalSlice hc hm 1, fun q ↦ ?_⟩
  rw [meanCurv_sphericalSlice hc hm 1 q, Real.tanh_eq_sinh_div_cosh]
  exact mul_pos (Real.sqrt_pos.mpr hc)
    (div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1))

/-- Minimal witness: the equatorial spherical slice at `t = 0` in
`deSitterSpaceWith (EuclideanSpace ℝ (Fin (m + 1))) c` (`m > 0`, `c > 0`) has identically zero
shape operator and mean curvature `0`. -/
theorem minimal_sphericalSlice_zero {m : ℕ} {c : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact m
    let r : ℝ := Real.cosh 0 / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos 0) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) r hr
    IsSpacelikeDeSitterHypersurface (𝓡 m) c
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 0 q.ofWithMetric)
      (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 0 q.ofWithMetric) ∧
    ∀ q : TauCeti.WithMetric g,
      shapeOp (𝓡 m)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 0 q.ofWithMetric)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 0 q.ofWithMetric) q = 0 ∧
      meanCurv (𝓡 m)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 0 q.ofWithMetric)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 0 q.ofWithMetric) q = 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact m
  intro r hr g
  refine ⟨isSpacelikeDeSitterHypersurface_sphericalSlice hc 0, fun q ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [shapeOp_sphericalSlice hc 0 q, Real.tanh_zero, mul_zero, neg_zero, zero_smul]
  · rw [meanCurv_sphericalSlice hc hm 0 q, Real.tanh_zero, mul_zero]

end SphericalSliceWitnesses

end Lorentzian
