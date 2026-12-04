module

public import PaperLib.Geometry.Lie.SymmetricPair
public import PaperLib.Geometry.Riemannian.ConnectionAlgebra
public import PaperLib.Geometry.Riemannian.FlatParallelSplitting
public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.SpecialHolonomy.ManifoldForm
public import PaperLib.Geometry.SpecialHolonomy.SU3Structure
public import PaperLib.Geometry.SpecialHolonomy.Spin7ManifoldForm
public import PaperLib.Geometry.Lie.SymmetricSpace.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric

import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# Riemannian Holonomy Groups, Special Holonomy Stabilizers, and Symmetric Spaces

Piecewise-geodesic Riemannian holonomy, restricted holonomy, basepoint conjugation, orientation
and parallel-subbundle invariance, Euclidean flatness, $G_2$/$\mathrm{Spin}(7)$/$\mathrm{SU}(3)$
holonomy bridges, Cartan curvature of symmetric pairs, hyperbolic witnesses, and Berger spheres.

## Main declarations

- `PaperLib.RiemannianHolonomy`: `PiecewiseGeodesicPath` (`.append`, `.reverse`, `.toPath`),
  `segmentParallelTransport`, `chainParallelTransport`, `holonomyGroupAt`,
  `restrictedHolonomyGroupAt`, `holonomyGroupAtConjEquiv`, `restrictedHolonomyGroupAtConjEquiv`,
  `holonomyGroupAt_subset_specialOrthogonal`, `parallelSubbundle_invariant_under_holonomy`.
- `PaperLib.RiemannianHolonomy` (flat & special): `holonomyGroupAt_euclideanSpace_eq_bot`,
  `IsGeodesicParallelForm`, `alternatingFormStabilizer`, `stdG2Stabilizer`, `stdSpin7Stabilizer`,
  `IsSU3MetricCompatible`, `stdSU3Stabilizer`, `holonomyGroupAt_subset_g2Stabilizer`,
  `holonomyGroupAt_subset_spin7Stabilizer`, `holonomyGroupAt_subset_su3Stabilizer`.
- `PaperLib.SymmetricSpace`: `holonomyLieIdeal`, `holonomyLieSubalgebra`,
  `holonomyLieSubalgebraAmbient`, `symmetricCurvature`, `bilinForm_symmetricCurvature_self`,
  `isRiemannianSymmetricSpace_prod_hasParallelCurvature`,
  `isRiemannianSymmetricSpace_upperHalfSpace_noncompact`, `upperHalfSpace_prod_rank_ge_two`,
  `euclideanSpace_symmetric_flat`, `bergerSphere_symmetric_iff`,
  `bergerSphere_not_symmetric_of_ne_one`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open TauCeti (SmoothForm)
open TauCeti.Manifold (IsGeodesicCurveOn IsParallelSubbundle geodesicParallelSection
  geodesicParallelTransport sectionCoord)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### Part A: Piecewise-Geodesic Riemannian Holonomy and Special Holonomy Bridges -/

namespace PaperLib.RiemannianHolonomy

/-! #### 1. Piecewise-geodesic paths and parallel transport -/

section PiecewisePaths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A **piecewise-geodesic path** from `x` to `y` on a Riemannian manifold `(M, g)` is an
inductive finite concatenation of smooth geodesic segments `γ_i : [a_i, b_i] → M`. -/
inductive PiecewiseGeodesicPath : M → M → Type _ where
  | nil (x : M) : PiecewiseGeodesicPath x x
  | cons {x y z : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
      (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y)
      (tail : PiecewiseGeodesicPath y z) : PiecewiseGeodesicPath x z

variable {I M}

/-- Reversing the parametrization of a geodesic on `[a, b]` via `t ↦ γ (a + b - t)` yields a
geodesic on `[a, b]`. -/
theorem isGeodesicCurveOn_reverse {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) :
    IsGeodesicCurveOn I (fun t ↦ γ (a + b - t)) (Icc a b) := by
  rw [show (fun t ↦ γ (a + b - t)) = γ ∘ (fun t ↦ (-1 : ℝ) * t + (a + b)) by
    funext t; congr 1; ring]
  exact hγ.comp_affine (-1) (a + b) hγ.uniqueDiffOn fun t ht ↦
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

/-- Continuous `Path x y` on `unitInterval` parametrizing a geodesic segment `γ` on `[a, b]`. -/
def geodesicSegmentPath {x y : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y) : Path x y where
  toFun t := γ ((1 - (t : ℝ)) * a + (t : ℝ) * b)
  continuous_toFun := hγ.continuousOn.comp_continuous (by fun_prop) fun t ↦
    ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  source' := by simp [hx]
  target' := by simp [hy]

@[simp] theorem geodesicSegmentPath_apply {x y : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y) (t : unitInterval) :
    geodesicSegmentPath γ a b hab hγ hx hy t = γ ((1 - (t : ℝ)) * a + (t : ℝ) * b) := by rfl

private theorem path_homotopic_hcomp {x₀ x₁ x₂ : M} {p₀ q₀ : Path x₀ x₁} {p₁ q₁ : Path x₁ x₂}
    (hp : p₀.Homotopic q₀) (hq : p₁.Homotopic q₁) : (p₀.trans p₁).Homotopic (q₀.trans q₁) :=
  ⟨hp.some.hcomp hq.some⟩

private theorem path_homotopic_trans_symm {x y z : M} (p : Path x y) (q : Path y z) :
    (p.trans q).symm.Homotopic (q.symm.trans p.symm) := by
  rw [← Path.Homotopic.Quotient.eq]; simp

namespace PiecewiseGeodesicPath

/-- A single geodesic segment `γ : [a, b] → M` viewed as a one-segment piecewise-geodesic path. -/
def single {x y : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y) :
    PiecewiseGeodesicPath I M x y := .cons γ a b hab hγ hx hy (.nil y)

theorem single_def {x y : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y) :
    single γ a b hab hγ hx hy = .cons γ a b hab hγ hx hy (.nil y) := by rfl

/-- Concatenation of two piecewise-geodesic paths `x ⟶ y` and `y ⟶ z`. -/
def append : {x y z : M} → PiecewiseGeodesicPath I M x y → PiecewiseGeodesicPath I M y z →
    PiecewiseGeodesicPath I M x z
  | _, _, _, .nil _, c₂ => c₂
  | _, _, _, .cons γ a b hab hγ hx hy tail, c₂ => .cons γ a b hab hγ hx hy (tail.append c₂)

@[simp] theorem nil_append {x y : M} (c : PiecewiseGeodesicPath I M x y) :
    (nil x).append c = c := by rfl

@[simp] theorem cons_append {x y z w : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y)
    (tail : PiecewiseGeodesicPath I M y z) (c₂ : PiecewiseGeodesicPath I M z w) :
    (cons γ a b hab hγ hx hy tail).append c₂ =
      cons γ a b hab hγ hx hy (tail.append c₂) := by rfl

@[simp] theorem append_nil :
    {x y : M} → (c : PiecewiseGeodesicPath I M x y) → c.append (nil y) = c
  | _, _, .nil _ => by rfl
  | _, _, .cons _ _ _ _ _ _ _ tail => by rw [cons_append, tail.append_nil]

/-- Associativity of piecewise-geodesic path concatenation. -/
theorem append_assoc : {x y z w : M} → (c₁ : PiecewiseGeodesicPath I M x y) →
    (c₂ : PiecewiseGeodesicPath I M y z) → (c₃ : PiecewiseGeodesicPath I M z w) →
    (c₁.append c₂).append c₃ = c₁.append (c₂.append c₃)
  | _, _, _, _, .nil _, _, _ => by rfl
  | _, _, _, _, .cons _ _ _ _ _ _ _ tail, c₂, c₃ => by
      simp only [cons_append, tail.append_assoc c₂ c₃]

/-- Reversal of a piecewise-geodesic path `x ⟶ y` into a piecewise-geodesic path `y ⟶ x`. -/
def reverse : {x y : M} → PiecewiseGeodesicPath I M x y → PiecewiseGeodesicPath I M y x
  | _, _, .nil x => .nil x
  | _, _, .cons γ a b hab hγ hx hy tail =>
      tail.reverse.append (single (fun t ↦ γ (a + b - t)) a b hab (isGeodesicCurveOn_reverse hγ)
        ((congrArg γ (add_sub_cancel_left a b)).trans hy)
        ((congrArg γ (add_sub_cancel_right a b)).trans hx))

@[simp] theorem reverse_nil (x : M) : (nil (I := I) (M := M) x).reverse = nil x := by rfl

theorem reverse_cons {x y z : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y)
    (tail : PiecewiseGeodesicPath I M y z) :
    (cons γ a b hab hγ hx hy tail).reverse =
      tail.reverse.append (single (fun t ↦ γ (a + b - t)) a b hab (isGeodesicCurveOn_reverse hγ)
        ((congrArg γ (add_sub_cancel_left a b)).trans hy)
        ((congrArg γ (add_sub_cancel_right a b)).trans hx)) := by rfl

@[simp] theorem reverse_append : {x y z : M} → (c₁ : PiecewiseGeodesicPath I M x y) →
    (c₂ : PiecewiseGeodesicPath I M y z) → (c₁.append c₂).reverse = c₂.reverse.append c₁.reverse
  | _, _, _, .nil _, _ => by simp
  | _, _, _, .cons _ _ _ _ _ _ _ tail, c₂ => by
      simp [reverse_cons, tail.reverse_append, append_assoc]

/-- Underlying continuous `Path` in `M` obtained by concatenating the reparametrized geodesic
segments of a `PiecewiseGeodesicPath`. -/
def toPath : {x y : M} → PiecewiseGeodesicPath I M x y → Path x y
  | _, _, .nil x => Path.refl x
  | _, _, .cons γ a b hab hγ hx hy tail =>
      (geodesicSegmentPath γ a b hab hγ hx hy).trans tail.toPath

@[simp] theorem toPath_nil (x : M) : (nil (I := I) (M := M) x).toPath = Path.refl x := by rfl

@[simp] theorem toPath_cons {x y z : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y)
    (tail : PiecewiseGeodesicPath I M y z) :
    (cons γ a b hab hγ hx hy tail).toPath =
      (geodesicSegmentPath γ a b hab hγ hx hy).trans tail.toPath := by rfl

/-- `toPath` sends `PiecewiseGeodesicPath.append` to path concatenation up to path homotopy. -/
theorem homotopic_toPath_append : {x y z : M} → (c₁ : PiecewiseGeodesicPath I M x y) →
    (c₂ : PiecewiseGeodesicPath I M y z) →
    (c₁.append c₂).toPath.Homotopic (c₁.toPath.trans c₂.toPath)
  | _, _, _, .nil _, c₂ => (Path.Homotopic.refl_trans c₂.toPath).symm
  | _, _, _, .cons _ _ _ _ _ _ _ tail, c₂ => by
      rw [cons_append, toPath_cons, toPath_cons]
      exact (path_homotopic_hcomp (Path.Homotopic.refl _)
        (tail.homotopic_toPath_append c₂)).trans (Path.Homotopic.trans_assoc _ _ _).symm

/-- Reversing a `PiecewiseGeodesicPath` corresponds under `toPath` to path reversal up to
homotopy. -/
theorem homotopic_toPath_reverse :
    {x y : M} → (c : PiecewiseGeodesicPath I M x y) → c.reverse.toPath.Homotopic c.toPath.symm
  | _, _, .nil x => by
      rw [reverse_nil, toPath_nil, show (Path.refl x).symm = Path.refl x from by ext; rfl]
  | _, _, .cons γ a b hab hγ hx hy tail => by
      rw [reverse_cons, toPath_cons]
      let segRev := single (fun t ↦ γ (a + b - t)) a b hab (isGeodesicCurveOn_reverse hγ)
        ((congrArg γ (add_sub_cancel_left a b)).trans hy)
        ((congrArg γ (add_sub_cancel_right a b)).trans hx)
      have hseg : segRev.toPath.Homotopic (geodesicSegmentPath γ a b hab hγ hx hy).symm := by
        dsimp only [segRev]; rw [single_def, toPath_cons, toPath_nil,
          show geodesicSegmentPath (fun t ↦ γ (a + b - t)) a b hab (isGeodesicCurveOn_reverse hγ)
            ((congrArg γ (add_sub_cancel_left a b)).trans hy)
            ((congrArg γ (add_sub_cancel_right a b)).trans hx) =
            (geodesicSegmentPath γ a b hab hγ hx hy).symm by
          ext t; simp [unitInterval.symm]; congr 1; ring]
        exact Path.Homotopic.trans_refl _
      exact (tail.reverse.homotopic_toPath_append segRev).trans
        ((path_homotopic_hcomp tail.homotopic_toPath_reverse hseg).trans
          (path_homotopic_trans_symm _ _).symm)

end PiecewiseGeodesicPath

end PiecewisePaths

private theorem diffWithin_sectionCoord_of_contMDiffOn'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord γ W
    ((hW t ht).mdifferentiableWithinAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)

section ChainTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Linear-isometric parallel transport along a single geodesic segment `γ : [a, b] → M` with
endpoint identifications `γ a = x` and `γ b = y`. -/
def segmentParallelTransport {x y : M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y := by
  subst hx; subst hy; exact geodesicParallelTransport hγ hab

@[simp] theorem segmentParallelTransport_rfl {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) :
    segmentParallelTransport hab hγ rfl rfl = geodesicParallelTransport hγ hab := by rfl

private theorem segmentParallelTransport_eq_cast {x y : M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) {hx : γ a = x} {hy : γ b = y}
    (v : TangentSpace I x) :
    segmentParallelTransport hab hγ hx hy v =
      hy ▸ geodesicParallelTransport hγ hab (hx.symm ▸ v) := by subst hx; subst hy; rfl

private theorem geodesicParallelSection_reverse_aux {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ∀ t ∈ Icc a b, geodesicParallelSection hγ hab v (a + b - t) =
      geodesicParallelSection (isGeodesicCurveOn_reverse hγ) hab
        (geodesicParallelSection hγ hab v (a + b - a)) t := by
  set γ' : ℝ → M := fun t ↦ γ (a + b - t)
  set V := geodesicParallelSection hγ hab v
  set W : ∀ t, TangentSpace I (γ' t) := fun t ↦ V (a + b - t)
  set φ : ℝ → ℝ := fun t ↦ a + b - t
  have hmaps : MapsTo φ (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hW_coord : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ' W (γ' t)) (Icc a b) t := fun t ht ↦
    diffWithin_sectionCoord_of_contMDiffOn'
      ((TauCeti.Manifold.contMDiffOn_geodesicParallelSection hγ hab v).comp
        (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps) ht
  have hW_par : ∀ t ∈ Icc a b,
      alongCurveWithin (leviCivitaConnection I M) γ' W (Icc a b) t = 0 := fun t ht ↦ by
    have hφ_diff : DifferentiableWithinAt ℝ φ (Icc a b) t :=
      ((hasDerivAt_const t (a + b)).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    have hγ_diff : DifferentiableWithinAt ℝ (extChartAt I (γ (φ t)) ∘ γ) (Icc a b) (φ t) :=
      ((mdifferentiableAt_extChartAt
        (I := I) (mem_chart_source H (γ (φ t)))).comp_mdifferentiableWithinAt (φ t)
        (hγ.mdifferentiableOn (φ t) (hmaps ht))).differentiableWithinAt
    have hV_coord := diffWithin_sectionCoord_of_contMDiffOn'
      (TauCeti.Manifold.contMDiffOn_geodesicParallelSection hγ hab v) (hmaps ht)
    change alongCurveWithin (leviCivitaConnection I M) (γ ∘ φ) (fun r ↦ V (φ r)) (Icc a b) t = 0
    rw [alongCurveWithin_comp _ γ V φ hφ_diff hmaps hγ_diff hV_coord,
      TauCeti.Manifold.alongCurveWithin_geodesicParallelSection hγ hab v (hmaps ht), smul_zero]
  exact fun t ht ↦ TauCeti.Manifold.eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    (isGeodesicCurveOn_reverse hγ) hab hW_coord hW_par rfl ht

/-- Reversing a geodesic segment `[a, b]` inverts `geodesicParallelTransport`. -/
theorem geodesicParallelTransport_reverse {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    geodesicParallelTransport (isGeodesicCurveOn_reverse hγ) hab
      ((congrArg γ (add_sub_cancel_left a b)).symm ▸ geodesicParallelTransport hγ hab v) =
      (congrArg γ (add_sub_cancel_right a b)).symm ▸ v := by
  have haux := geodesicParallelSection_reverse_aux hγ hab v b ⟨hab, le_rfl⟩
  simp only [TauCeti.Manifold.geodesicParallelTransport_apply]
  have h1 : ∀ (r : ℝ) (hr : r = b),
      (congrArg γ hr).symm ▸ geodesicParallelSection hγ hab v b =
        geodesicParallelSection hγ hab v r := fun r hr ↦ by subst hr; rfl
  have h2 : ∀ (r : ℝ) (hr : r = a),
      (congrArg γ hr).symm ▸ v = geodesicParallelSection hγ hab v r := fun r hr ↦ by
    subst hr; exact (TauCeti.Manifold.geodesicParallelSection_apply_left hγ hab v).symm
  rw [h1 _ (add_sub_cancel_left a b), h2 _ (add_sub_cancel_right a b), ← haux]

/-- Reversing a geodesic segment inverts `segmentParallelTransport` for arbitrary endpoint
identifications. -/
theorem segmentParallelTransport_reverse {x y : M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) {hx : γ a = x} {hy : γ b = y}
    {hx' : γ (a + b - b) = x} {hy' : γ (a + b - a) = y} :
    segmentParallelTransport hab (isGeodesicCurveOn_reverse hγ) hy' hx' =
      (segmentParallelTransport hab hγ hx hy).symm := by
  subst hx; subst hy; apply LinearIsometryEquiv.ext; intro w
  obtain ⟨v, rfl⟩ := (geodesicParallelTransport hγ hab).surjective w
  rw [segmentParallelTransport_rfl, LinearIsometryEquiv.symm_apply_apply,
    segmentParallelTransport_eq_cast]
  have h1 : hy' = congrArg γ (add_sub_cancel_left a b) := Subsingleton.elim _ _
  have h2 : hx' = congrArg γ (add_sub_cancel_right a b) := Subsingleton.elim _ _
  rw [h1, h2, geodesicParallelTransport_reverse hγ hab v]
  exact (show ∀ (r : ℝ) (hr : r = a), (congrArg γ hr) ▸ (congrArg γ hr).symm ▸ v = v from
    fun r hr ↦ by subst hr; rfl) (a + b - b) (add_sub_cancel_right a b)

/-- Parallel transport along a piecewise-geodesic path `c : PiecewiseGeodesicPath I M x y`. -/
def chainParallelTransport :
    {x y : M} → PiecewiseGeodesicPath I M x y → (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y)
  | _, _, .nil x => LinearIsometryEquiv.refl ℝ (TangentSpace I x)
  | _, _, .cons _ _ _ hab hγ hx hy tail =>
      (segmentParallelTransport hab hγ hx hy).trans (chainParallelTransport tail)

@[simp] theorem chainParallelTransport_nil (x : M) :
    chainParallelTransport (PiecewiseGeodesicPath.nil (I := I) (M := M) x) =
      LinearIsometryEquiv.refl ℝ (TangentSpace I x) := by rfl

@[simp] theorem chainParallelTransport_cons {x y z : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y)
    (tail : PiecewiseGeodesicPath I M y z) :
    chainParallelTransport (.cons γ a b hab hγ hx hy tail) =
      (segmentParallelTransport hab hγ hx hy).trans (chainParallelTransport tail) := by rfl

@[simp] theorem chainParallelTransport_single {x y : M} (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hx : γ a = x) (hy : γ b = y) :
    chainParallelTransport (.single γ a b hab hγ hx hy) =
      segmentParallelTransport hab hγ hx hy := by ext v; simp [PiecewiseGeodesicPath.single_def]

@[simp] theorem chainParallelTransport_append :
    {x y z : M} → (c₁ : PiecewiseGeodesicPath I M x y) → (c₂ : PiecewiseGeodesicPath I M y z) →
    chainParallelTransport (c₁.append c₂) =
      (chainParallelTransport c₁).trans (chainParallelTransport c₂)
  | _, _, _, .nil _, _ => by ext v; rfl
  | _, _, _, .cons _ _ _ _ _ _ _ tail, c₂ => by
      rw [PiecewiseGeodesicPath.cons_append, chainParallelTransport_cons,
        chainParallelTransport_append tail c₂, chainParallelTransport_cons]; ext v; rfl

@[simp] theorem chainParallelTransport_reverse : {x y : M} → (c : PiecewiseGeodesicPath I M x y) →
    chainParallelTransport c.reverse = (chainParallelTransport c).symm
  | _, _, .nil x => by ext v; rfl
  | _, _, .cons γ a b hab hγ hx hy tail => by
      rw [PiecewiseGeodesicPath.reverse_cons, chainParallelTransport_append,
        chainParallelTransport_single, chainParallelTransport_reverse tail,
        segmentParallelTransport_reverse hab hγ (hx := hx) (hy := hy)
          (hx' := (congrArg γ (add_sub_cancel_right a b)).trans hx)
          (hy' := (congrArg γ (add_sub_cancel_left a b)).trans hy),
        chainParallelTransport_cons]; ext v; rfl

end ChainTransport

/-! #### 2. Holonomy groups, basepoint conjugation, orientation, and parallel subbundles -/

section HolonomyGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **Riemannian holonomy group** $\mathrm{Hol}_x(M, g)$ at `x : M`, consisting of all
linear isometries of `T_x M` realized by parallel transport around piecewise-geodesic loops
at `x`. -/
def holonomyGroupAt (x : M) : Subgroup (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x) where
  carrier := { L | ∃ c : PiecewiseGeodesicPath I M x x, chainParallelTransport c = L }
  one_mem' := ⟨.nil x, chainParallelTransport_nil x⟩
  mul_mem' := by
    rintro L₁ L₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₂.append c₁, ?_⟩; rw [chainParallelTransport_append]; ext v; rfl
  inv_mem' := by rintro L ⟨c, rfl⟩; exact ⟨c.reverse, chainParallelTransport_reverse c⟩

variable {I M}

theorem holonomyGroupAt_def (x : M) :
    (holonomyGroupAt I M x : Set (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x)) =
      { L | ∃ c : PiecewiseGeodesicPath I M x x, chainParallelTransport c = L } := by rfl

@[grind =] theorem mem_holonomyGroupAt_iff {x : M}
    {L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} : L ∈ holonomyGroupAt I M x ↔
      ∃ c : PiecewiseGeodesicPath I M x x, chainParallelTransport c = L := by exact Iff.rfl

variable (I M) in
/-- The **restricted Riemannian holonomy group** $\mathrm{Hol}_x^0(M, g)$ at `x : M`,
consisting of parallel transport around null-homotopic piecewise-geodesic loops at `x`. -/
def restrictedHolonomyGroupAt (x : M) : Subgroup (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x) where
  carrier := { L | ∃ c : PiecewiseGeodesicPath I M x x,
    c.toPath.Homotopic (Path.refl x) ∧ chainParallelTransport c = L }
  one_mem' := ⟨.nil x, Path.Homotopic.refl (Path.refl x), chainParallelTransport_nil x⟩
  mul_mem' := by
    rintro L₁ L₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₂.append c₁, (c₂.homotopic_toPath_append c₁).trans
      ((path_homotopic_hcomp hc₂ hc₁).trans (Path.Homotopic.refl_trans (Path.refl x))), ?_⟩
    rw [chainParallelTransport_append]; ext v; rfl
  inv_mem' := by
    rintro L ⟨c, hc, rfl⟩; refine ⟨c.reverse, ?_, chainParallelTransport_reverse c⟩
    exact c.homotopic_toPath_reverse.trans
      ((show (Path.refl x).symm = Path.refl x from by ext; rfl) ▸ ⟨hc.some.symm₂⟩)

theorem restrictedHolonomyGroupAt_def (x : M) :
    (restrictedHolonomyGroupAt I M x : Set (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x)) =
      { L | ∃ c : PiecewiseGeodesicPath I M x x,
          c.toPath.Homotopic (Path.refl x) ∧ chainParallelTransport c = L } := by rfl

@[grind =] theorem mem_restrictedHolonomyGroupAt_iff {x : M}
    {L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} : L ∈ restrictedHolonomyGroupAt I M x ↔
      ∃ c : PiecewiseGeodesicPath I M x x,
        c.toPath.Homotopic (Path.refl x) ∧ chainParallelTransport c = L := by exact Iff.rfl

/-- The restricted holonomy group is a subgroup of the full holonomy group. -/
theorem restrictedHolonomyGroupAt_le_holonomyGroupAt (x : M) :
    restrictedHolonomyGroupAt I M x ≤ holonomyGroupAt I M x := fun _ ⟨c, _, hc⟩ ↦ ⟨c, hc⟩

/-- On a simply connected Riemannian manifold, the restricted holonomy group coincides with the
full holonomy group. -/
theorem restrictedHolonomyGroupAt_eq_holonomyGroupAt_of_simplyConnected [SimplyConnectedSpace M]
    (x : M) : restrictedHolonomyGroupAt I M x = holonomyGroupAt I M x :=
  le_antisymm (restrictedHolonomyGroupAt_le_holonomyGroupAt x) fun _ ⟨c, hc⟩ ↦
    ⟨c, Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _), hc⟩

/-- Parallel transport along a path `c : x ⟶ y` conjugates `holonomyGroupAt I M x` into
`holonomyGroupAt I M y`. -/
theorem conj_mem_holonomyGroupAt {x y : M} (c : PiecewiseGeodesicPath I M x y)
    {L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} (hL : L ∈ holonomyGroupAt I M x) :
    (chainParallelTransport c).symm.trans (L.trans (chainParallelTransport c)) ∈
      holonomyGroupAt I M y := by
  obtain ⟨ℓ, rfl⟩ := mem_holonomyGroupAt_iff.mp hL
  refine ⟨c.reverse.append (ℓ.append c), ?_⟩
  rw [chainParallelTransport_append, chainParallelTransport_append,
    chainParallelTransport_reverse]

/-- Parallel transport along a path `c : x ⟶ y` conjugates `restrictedHolonomyGroupAt I M x` into
`restrictedHolonomyGroupAt I M y`. -/
theorem conj_mem_restrictedHolonomyGroupAt {x y : M} (c : PiecewiseGeodesicPath I M x y)
    {L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} (hL : L ∈ restrictedHolonomyGroupAt I M x) :
    (chainParallelTransport c).symm.trans (L.trans (chainParallelTransport c)) ∈
      restrictedHolonomyGroupAt I M y := by
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_restrictedHolonomyGroupAt_iff.mp hL
  refine ⟨c.reverse.append (ℓ.append c), ?_, ?_⟩
  · exact ((c.reverse).homotopic_toPath_append (ℓ.append c)).trans
      ((path_homotopic_hcomp c.homotopic_toPath_reverse (ℓ.homotopic_toPath_append c)).trans
        ((path_homotopic_hcomp (Path.Homotopic.refl c.toPath.symm)
          (path_homotopic_hcomp hℓ (Path.Homotopic.refl c.toPath))).trans
          ((path_homotopic_hcomp (Path.Homotopic.refl c.toPath.symm)
            (Path.Homotopic.refl_trans c.toPath)).trans (Path.Homotopic.symm_trans c.toPath))))
  · rw [chainParallelTransport_append, chainParallelTransport_append,
      chainParallelTransport_reverse]

/-- The restricted holonomy group `Hol_x^0(M)` is a normal subgroup of `Hol_x(M)`. -/
theorem restrictedHolonomyGroupAt_normal_subgroupOf (x : M) :
    ((restrictedHolonomyGroupAt I M x).subgroupOf (holonomyGroupAt I M x)).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨c, hc⟩ := mem_holonomyGroupAt_iff.mp g.2
  have hconj := conj_mem_restrictedHolonomyGroupAt c (x := x) (y := x) hn
  rw [Subgroup.mem_subgroupOf]; convert hconj using 2
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hc]; ext v; rfl

/-- Any piecewise-geodesic path `c : x ⟶ y` induces a group isomorphism
`Hol_x(M) ≃* Hol_y(M)` by conjugation with parallel transport along `c`. -/
def holonomyGroupAtConjEquiv {x y : M} (c : PiecewiseGeodesicPath I M x y) :
    holonomyGroupAt I M x ≃* holonomyGroupAt I M y where
  toFun L := ⟨(chainParallelTransport c).symm.trans (L.1.trans (chainParallelTransport c)),
    conj_mem_holonomyGroupAt c L.2⟩
  invFun L := ⟨(chainParallelTransport c).trans (L.1.trans (chainParallelTransport c).symm), by
    simpa only [chainParallelTransport_reverse, LinearIsometryEquiv.symm_symm] using
      conj_mem_holonomyGroupAt c.reverse L.2⟩
  left_inv _ := Subtype.ext <| by ext; simp
  right_inv _ := Subtype.ext <| by ext; simp
  map_mul' _ _ := Subtype.ext <| by ext; simp

@[simp] theorem holonomyGroupAtConjEquiv_apply {x y : M} (c : PiecewiseGeodesicPath I M x y)
    (L : holonomyGroupAt I M x) (v : TangentSpace I y) :
    ((holonomyGroupAtConjEquiv c L : TangentSpace I y ≃ₗᵢ[ℝ] TangentSpace I y) v) =
      chainParallelTransport c (L.1 ((chainParallelTransport c).symm v)) := by rfl

/-- Any piecewise-geodesic path `c : x ⟶ y` induces a group isomorphism
`Hol_x^0(M) ≃* Hol_y^0(M)` by conjugation with parallel transport along `c`. -/
def restrictedHolonomyGroupAtConjEquiv {x y : M} (c : PiecewiseGeodesicPath I M x y) :
    restrictedHolonomyGroupAt I M x ≃* restrictedHolonomyGroupAt I M y where
  toFun L := ⟨(chainParallelTransport c).symm.trans (L.1.trans (chainParallelTransport c)),
    conj_mem_restrictedHolonomyGroupAt c L.2⟩
  invFun L := ⟨(chainParallelTransport c).trans (L.1.trans (chainParallelTransport c).symm), by
    simpa only [chainParallelTransport_reverse, LinearIsometryEquiv.symm_symm] using
      conj_mem_restrictedHolonomyGroupAt c.reverse L.2⟩
  left_inv _ := Subtype.ext <| by ext; simp
  right_inv _ := Subtype.ext <| by ext; simp
  map_mul' _ _ := Subtype.ext <| by ext; simp

@[simp] theorem restrictedHolonomyGroupAtConjEquiv_apply {x y : M}
    (c : PiecewiseGeodesicPath I M x y) (L : restrictedHolonomyGroupAt I M x)
    (v : TangentSpace I y) :
    ((restrictedHolonomyGroupAtConjEquiv c L : TangentSpace I y ≃ₗᵢ[ℝ] TangentSpace I y) v) =
      chainParallelTransport c (L.1 ((chainParallelTransport c).symm v)) := by rfl

/-- Parallel transport along any piecewise-geodesic path preserves a manifold orientation. -/
theorem orientation_map_chainParallelTransport {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation I M ι) : {x y : M} → (c : PiecewiseGeodesicPath I M x y) →
    _root_.Orientation.map ι (chainParallelTransport c).toLinearEquiv (o.orientationAt x) =
      o.orientationAt y
  | _, _, .nil x => by
      rw [chainParallelTransport_nil, LinearIsometryEquiv.toLinearEquiv_refl]
      exact congrArg (· (o.orientationAt x)) (_root_.Orientation.map_refl ι)
  | x, _, .cons γ a b hab hγ hx hy tail => by
      rw [chainParallelTransport_cons, LinearIsometryEquiv.toLinearEquiv_trans,
        _root_.Orientation.map_trans]
      have hseg : _root_.Orientation.map ι (segmentParallelTransport hab hγ hx hy).toLinearEquiv
          (o.orientationAt x) = o.orientationAt _ := by
        subst hx; subst hy
        exact TauCeti.Manifold.orientation_map_geodesicParallelTransport hγ hab o
      rw [hseg]; exact orientation_map_chainParallelTransport o tail

/-- On an oriented smooth Riemannian manifold, every holonomy element at `x` has determinant `1`,
so `Hol_x(M) ⊆ SO(T_x M)`. -/
theorem holonomyGroupAt_subset_specialOrthogonal {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation I M ι) (x : M)
    {L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} (hL : L ∈ holonomyGroupAt I M x) :
    LinearMap.det L.toLinearMap = 1 := by
  obtain ⟨c, rfl⟩ := mem_holonomyGroupAt_iff.mp hL
  have hcard : Fintype.card ι = finrank ℝ (TangentSpace I x) :=
    o.card_eq.trans (TauCeti.finrank_tangentSpace (I := I) x).symm
  exact (LinearIsometryEquiv.orientation_map_eq_self_iff_det_eq_one (o.orientationAt x) hcard
    (chainParallelTransport c)).mp (orientation_map_chainParallelTransport o c)

private theorem geodesicParallelSection_mem_nhds_const
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) :
    ∃ δ > 0, ∀ t ∈ Icc a b ∩ Ioo (t₀ - δ) (t₀ + δ),
      (geodesicParallelSection hγ hab v t ∈ D (γ t) ↔
        geodesicParallelSection hγ hab v t₀ ∈ D (γ t₀)) := by
  obtain ⟨U, e, hU_open, hγU, he_sm, hU_prop⟩ := hD (γ t₀)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    ((hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (hU_open.mem_nhds hγU))
  refine ⟨δ, hδ, ?_⟩
  set J : Set ℝ := Icc a b ∩ Ioo (t₀ - δ) (t₀ + δ)
  have hJ_sub : J ⊆ γ ⁻¹' U := fun t ht ↦ hδ_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩, ht.1⟩
  have ht₀J : t₀ ∈ J := ⟨ht₀, ⟨by linarith, by linarith⟩⟩
  set V := geodesicParallelSection hγ hab v
  let coeff : Fin m → ℝ → ℝ := fun i t ↦ ⟪V t, e i (γ t)⟫_ℝ
  let Vpar : ∀ t, TangentSpace I (γ t) := fun t ↦ ∑ i : Fin m, coeff i t • e i (γ t)
  let Vperp : ∀ t, TangentSpace I (γ t) := fun t ↦ V t - Vpar t
  have hV_coord : ∀ t ∈ J, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) J t :=
    fun t ht ↦ (diffWithin_sectionCoord_of_contMDiffOn'
      (TauCeti.Manifold.contMDiffOn_geodesicParallelSection hγ hab v) ht.1).mono inter_subset_left
  have he_coord : ∀ (i : Fin m) (t : ℝ), t ∈ J →
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ e i (γ r)) (γ t)) J t :=
    fun i t ht ↦ TauCeti.Manifold.differentiableWithinAt_sectionCoord γ (fun r ↦ e i (γ r))
      (((he_sm i).mdifferentiable (by simp) (γ t)).comp_mdifferentiableWithinAt t
        ((hγ.mdifferentiableOn t ht.1).mono inter_subset_left))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hcoeff_diff : ∀ (i : Fin m) (t : ℝ), t ∈ J → DifferentiableWithinAt ℝ (coeff i) J t :=
    fun i t ht ↦ (isMetricCompatible_leviCivitaConnection I).differentiableWithinAt_inner
      ((hγ.mdifferentiableOn t ht.1).mono inter_subset_left) (hV_coord t ht) (he_coord i t ht)
  have hVpar_coord : ∀ t ∈ J,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ Vpar (γ t)) J t := fun t ht ↦
    TauCeti.Manifold.differentiableWithinAt_sectionCoord_sum γ fun i _ ↦ by
      rw [TauCeti.Manifold.sectionCoord_fun_smul]; exact (hcoeff_diff i t ht).smul (he_coord i t ht)
  have hVperp_coord : ∀ t ∈ J,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ Vperp (γ t)) J t := fun t ht ↦ by
    rw [TauCeti.Manifold.sectionCoord_fun_sub]; exact (hV_coord t ht).sub (hVpar_coord t ht)
  have hVperp_orth : ∀ t ∈ J, ∀ u ∈ D (γ t), ⟪Vperp t, u⟫_ℝ = 0 := fun t ht u hu ↦ by
    obtain ⟨horth, hspan, -⟩ := hU_prop (γ t) (hJ_sub ht)
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hu; obtain ⟨c, rfl⟩ := hu
    simp only [inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ ?_
    simp only [Vperp, Vpar, inner_sub_left, sum_inner, real_inner_smul_left, coeff]
    exact sub_eq_zero.mpr ((Finset.sum_eq_single j (fun i _ hij ↦ by rw [horth.2 hij, mul_zero])
      (by simp)).trans (by rw [real_inner_self_eq_norm_sq, horth.1 j, one_pow, mul_one])).symm
  have hVperp_along_mem : ∀ t ∈ J,
      alongCurveWithin (leviCivitaConnection I M) γ Vperp J t ∈ D (γ t) := fun t ht ↦ by
    have hV_par_t : alongCurveWithin (leviCivitaConnection I M) γ V J t = 0 := by
      rw [show J = Icc a b ∩ Ioo (t₀ - δ) (t₀ + δ) from rfl,
        alongCurveWithin_inter _ _ _ (isOpen_Ioo.mem_nhds ht.2),
        TauCeti.Manifold.alongCurveWithin_geodesicParallelSection hγ hab v ht.1]
    have huJ : UniqueDiffWithinAt ℝ J t :=
      (hγ.uniqueDiffOn t ht.1).inter (isOpen_Ioo.mem_nhds ht.2)
    rw [alongCurveWithin_sub _ γ V Vpar J (hV_coord t ht) (hVpar_coord t ht), hV_par_t, zero_sub]
    refine Submodule.neg_mem (D (γ t)) ?_
    rw [show Vpar = fun r ↦ ∑ i : Fin m, (fun s ↦ coeff i s • e i (γ s)) r from rfl,
      alongCurveWithin_sum _ γ Finset.univ _ fun i _ ↦ by
        rw [TauCeti.Manifold.sectionCoord_fun_smul]
        exact (hcoeff_diff i t ht).smul (he_coord i t ht)]
    refine Submodule.sum_mem (D (γ t)) fun i _ ↦ ?_
    rw [alongCurveWithin_smul _ γ (fun s ↦ e i (γ s)) (coeff i) J (hcoeff_diff i t ht)
      (he_coord i t ht), alongCurveWithin_pullback_curveVelocityWithin _ γ (e i) huJ
      ((hγ.mdifferentiableOn t ht.1).mono inter_subset_left) ((he_sm i).mdifferentiable (by simp)
        (γ t))]
    obtain ⟨-, hspan, hpar⟩ := hU_prop (γ t) (hJ_sub ht)
    exact Submodule.add_mem (D (γ t))
      (Submodule.smul_mem (D (γ t)) _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem (D (γ t)) _ (hpar i _))
  have hnorm_const : ∀ t ∈ J, ⟪Vperp t, Vperp t⟫_ℝ = ⟪Vperp t₀, Vperp t₀⟫_ℝ := fun t ht ↦ by
    have hd : ∀ r ∈ J, HasDerivWithinAt (fun s ↦ ⟪Vperp s, Vperp s⟫_ℝ) 0 J r := fun r hr ↦ by
      have hd0 :=
        (isMetricCompatible_leviCivitaConnection I).hasDerivWithinAt_inner_alongCurveWithin
          ((hγ.mdifferentiableOn r hr.1).mono inter_subset_left) (hVperp_coord r hr)
          (hVperp_coord r hr)
      have h2 := hVperp_orth r hr _ (hVperp_along_mem r hr)
      rw [real_inner_comm (Vperp r), h2, add_zero] at hd0; exact hd0
    exact ((convex_Icc a b).inter (convex_Ioo (t₀ - δ) (t₀ + δ))).isPreconnected
      |>.eq_of_hasDerivWithinAt_zero hd ht ht₀J
  have hzero_iff : ∀ t ∈ J, Vperp t = 0 ↔ V t ∈ D (γ t) := fun t ht ↦ by
    constructor
    · intro hz; rw [sub_eq_zero.mp hz]; obtain ⟨-, hspan, -⟩ := hU_prop (γ t) (hJ_sub ht)
      exact Submodule.sum_mem (D (γ t)) fun i _ ↦
        Submodule.smul_mem (D (γ t)) _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    · intro hmem; obtain ⟨horth, hspan, -⟩ := hU_prop (γ t) (hJ_sub ht)
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
      have hci : ∀ i : Fin m, coeff i t = c i := fun i ↦ by
        simp only [coeff, ← hc, sum_inner, real_inner_smul_left]
        exact (Finset.sum_eq_single i (fun j _ hij ↦ by rw [horth.2 hij, mul_zero])
          (by simp)).trans (by rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one])
      exact sub_eq_zero.mpr <| Eq.symm <| by
        dsimp [Vpar]; rw [← hc]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • e i (γ t)) (hci i)
  intro t ht
  have hnz : Vperp t = 0 ↔ Vperp t₀ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ) (x := Vperp t), hnorm_const t ht, inner_self_eq_zero]
  exact (hzero_iff t ht).symm.trans (hnz.trans (hzero_iff t₀ ht₀J))

/-- Parallel sections along any smooth geodesic preserve membership in a parallel subbundle
`IsParallelSubbundle I D m`. -/
theorem geodesicParallelSection_mem_of_isParallelSubbundle
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    {v : TangentSpace I (γ a)} (hv : v ∈ D (γ a)) {t : ℝ} (ht : t ∈ Icc a b) :
    geodesicParallelSection hγ hab v t ∈ D (γ t) := by
  let S : Set (Icc a b) := { s | geodesicParallelSection hγ hab v s.1 ∈ D (γ s.1) }
  have hnhds : ∀ s : Icc a b, ∀ᶠ r in 𝓝 s, (r ∈ S ↔ s ∈ S) := fun s ↦ by
    obtain ⟨δ, hδ, hconst⟩ := geodesicParallelSection_mem_nhds_const hD hγ hab v s.1 s.2
    exact Filter.Eventually.mono ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds
      (show s.1 ∈ Ioo (s.1 - δ) (s.1 + δ) from ⟨by linarith, by linarith⟩))
      fun r hr ↦ hconst r.1 ⟨r.2, hr⟩
  have hclopen : IsClopen S :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs ↦ (hnhds s).mono fun r hr ↦
      mt hr.mp hs), isOpen_iff_mem_nhds.mpr fun s hs ↦ (hnhds s).mono fun r hr ↦ hr.mpr hs⟩
  have ha_mem : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ S := by
    simpa [S, TauCeti.Manifold.geodesicParallelSection_apply_left] using hv
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact ((hclopen.eq_univ ⟨_, ha_mem⟩) ▸ Set.mem_univ (⟨t, ht⟩ : Icc a b) :
    (⟨t, ht⟩ : Icc a b) ∈ S)

/-- Parallel transport along a single geodesic segment preserves any parallel subbundle. -/
theorem geodesicParallelTransport_mem_of_isParallelSubbundle
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    {v : TangentSpace I (γ a)} (hv : v ∈ D (γ a)) :
    geodesicParallelTransport hγ hab v ∈ D (γ b) := by
  rw [TauCeti.Manifold.geodesicParallelTransport_apply]
  exact geodesicParallelSection_mem_of_isParallelSubbundle hD hγ hab hv ⟨hab, le_rfl⟩

/-- Parallel transport along any piecewise-geodesic path preserves a parallel subbundle. -/
theorem chainParallelTransport_mem_of_isParallelSubbundle
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m) :
    {x y : M} → (c : PiecewiseGeodesicPath I M x y) → {v : TangentSpace I x} → v ∈ D x →
      chainParallelTransport c v ∈ D y
  | _, _, .nil _, _, hv => hv
  | _, _, .cons γ a b hab hγ hx hy tail, v, hv => by
      rw [chainParallelTransport_cons, LinearIsometryEquiv.trans_apply]
      refine chainParallelTransport_mem_of_isParallelSubbundle hD tail ?_
      subst hx; subst hy; exact geodesicParallelTransport_mem_of_isParallelSubbundle hD hγ hab hv

/-- Every parallel subbundle `D` on `(M, g)` is invariant under the holonomy group at each
point `x : M`. -/
theorem parallelSubbundle_invariant_under_holonomy
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {m : ℕ} (hD : IsParallelSubbundle I D m)
    (x : M) {L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} (hL : L ∈ holonomyGroupAt I M x)
    {v : TangentSpace I x} (hv : v ∈ D x) : L v ∈ D x := by
  obtain ⟨c, rfl⟩ := mem_holonomyGroupAt_iff.mp hL
  exact chainParallelTransport_mem_of_isParallelSubbundle hD c hv

end HolonomyGroup

/-! #### 3. Flat Euclidean holonomy and special holonomy bridges -/

section FlatAndSpecialHolonomy

section ModelSpaceHolonomy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Parallel transport along any geodesic segment in a finite-dimensional real inner-product space
is the canonical Euclidean identification of tangent spaces. -/
theorem geodesicParallelTransport_model_space {γ : ℝ → F} {a b : ℝ}
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, F) γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace 𝓘(ℝ, F) (γ a)) :
    NormedSpace.fromTangentSpace (γ b) (geodesicParallelTransport hγ hab v) =
      NormedSpace.fromTangentSpace (γ a) v := by
  let w : F := NormedSpace.fromTangentSpace (γ a) v
  let W : ∀ t, TangentSpace 𝓘(ℝ, F) (γ t) := fun _ ↦ w
  have hW_coord : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := F) γ W (γ t)) (Icc a b) t := fun t _ ↦ by
    rw [show sectionCoord ℝ (F := F) γ W (γ t) = fun _ ↦ w by
      ext r; rw [TauCeti.Manifold.sectionCoord_apply,
        TangentBundle.continuousLinearMapAt_model_space]; rfl]
    exact differentiableWithinAt_const w
  have hW_par : ∀ t ∈ Icc a b,
      alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ W (Icc a b) t = 0 := fun t ht ↦ by
    let X : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ w
    have hX : MDiffAt (T% X) (γ t) := by
      simpa only [X] using ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
        (V := fun _ : F ↦ w)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
    change alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ (fun r ↦ X (γ r)) (Icc a b) t = 0
    rw [alongCurveWithin_pullback_curveVelocityWithin _ γ X (hγ.uniqueDiffOn t ht)
      (hγ.mdifferentiableOn t ht) hX,
      show leviCivitaConnection 𝓘(ℝ, F) F X (γ t) = 0 from
        TauCeti.Manifold.leviCivitaConnection_const_model_space w (γ t), zero_apply]
  have heq := TauCeti.Manifold.eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ hab
    hW_coord hW_par (NormedSpace.fromTangentSpace_apply (γ a) v) ⟨hab, le_rfl⟩
  rw [TauCeti.Manifold.geodesicParallelTransport_apply, ← heq]
  exact NormedSpace.fromTangentSpace_apply (γ b) w

/-- Parallel transport along any piecewise-geodesic path in a finite-dimensional real
inner-product space is the canonical Euclidean tangent identification. -/
theorem chainParallelTransport_model_space : {x y : F} →
    (c : PiecewiseGeodesicPath 𝓘(ℝ, F) F x y) → (v : TangentSpace 𝓘(ℝ, F) x) →
    NormedSpace.fromTangentSpace y (chainParallelTransport c v) = NormedSpace.fromTangentSpace x v
  | _, _, .nil _, _ => rfl
  | _, _, .cons γ a b hab hγ hx hy tail, v => by
      rw [chainParallelTransport_cons, LinearIsometryEquiv.trans_apply,
        chainParallelTransport_model_space tail]
      subst hx; subst hy; exact geodesicParallelTransport_model_space hγ hab v

/-- The holonomy group at every point of a finite-dimensional real inner-product space is
trivial (`⊥`). -/
theorem holonomyGroupAt_model_space_eq_bot (x : F) : holonomyGroupAt 𝓘(ℝ, F) F x = ⊥ := by
  rw [eq_bot_iff]; rintro L hL; obtain ⟨c, rfl⟩ := mem_holonomyGroupAt_iff.mp hL
  rw [Subgroup.mem_bot]; ext v
  exact (NormedSpace.fromTangentSpace x).injective (chainParallelTransport_model_space c v)

/-- The holonomy group at every point of Euclidean $n$-space `EuclideanSpace ℝ (Fin n)` is
trivial (`⊥`). -/
theorem holonomyGroupAt_euclideanSpace_eq_bot (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    holonomyGroupAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) x = ⊥ :=
  holonomyGroupAt_model_space_eq_bot x

end ModelSpaceHolonomy

section ParallelForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth $k$-form `φ` is **parallel along geodesics** on `(M, g)` if parallel transport
along every smooth geodesic segment `γ` on `[a, b]` pulls `φ_{γ(b)}` back to `φ_{γ(a)}`. -/
def IsGeodesicParallelForm {k : ℕ} (φ : SmoothForm I M ℝ k) : Prop :=
  ∀ ⦃γ : ℝ → M⦄ ⦃a b : ℝ⦄ (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b),
    (φ.1 (γ b)).compContinuousLinearMap
      (geodesicParallelTransport hγ hab).toLinearIsometry.toContinuousLinearMap = φ.1 (γ a)

variable {I}

@[grind =] theorem isGeodesicParallelForm_iff {k : ℕ} (φ : SmoothForm I M ℝ k) :
    IsGeodesicParallelForm I φ ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃a b : ℝ⦄ (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b),
        (φ.1 (γ b)).compContinuousLinearMap
          (geodesicParallelTransport hγ hab).toLinearIsometry.toContinuousLinearMap =
          φ.1 (γ a) := by exact Iff.rfl

/-- Parallel transport along any piecewise-geodesic path pulls back a geodesic-parallel smooth
$k$-form from the target endpoint to the source endpoint. -/
theorem IsGeodesicParallelForm.chainParallelTransport_comp {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : IsGeodesicParallelForm I φ) : {x y : M} → (c : PiecewiseGeodesicPath I M x y) →
    (φ.1 y).compContinuousLinearMap
      (chainParallelTransport c).toLinearIsometry.toContinuousLinearMap = φ.1 x
  | _, _, .nil _ => by ext v; rfl
  | x, _, .cons γ a b hab hγ hx hy tail => by
      have htail := hφ.chainParallelTransport_comp tail; ext v; rw [chainParallelTransport_cons]
      have hseg : (φ.1 _).compContinuousLinearMap
          (segmentParallelTransport hab hγ hx hy).toLinearIsometry.toContinuousLinearMap =
          φ.1 x := by subst hx; subst hy; exact hφ hγ hab
      exact (DFunLike.congr_fun htail (fun i ↦ segmentParallelTransport hab hγ hx hy (v i))).trans
        (DFunLike.congr_fun hseg v)

/-- The **linear-isometry stabilizer subgroup** of an alternating $k$-form `η` on `V`. -/
def alternatingFormStabilizer (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (η : V [⋀^Fin k]→L[ℝ] ℝ) : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := { L | η.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = η }
  one_mem' := by ext v; rfl
  mul_mem' := by
    rintro L₁ L₂ h₁ h₂; ext v
    exact (DFunLike.congr_fun h₁ (fun i ↦ L₂ (v i))).trans (DFunLike.congr_fun h₂ v)
  inv_mem' := by
    rintro L h; ext v; have h' := DFunLike.congr_fun h (fun i ↦ L.symm (v i))
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at h'
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.inv_def, Function.comp_def]; exact h'.symm

theorem alternatingFormStabilizer_def (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (η : V [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingFormStabilizer V η : Set (V ≃ₗᵢ[ℝ] V)) =
      { L | η.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = η } := by rfl

@[simp, grind =] theorem mem_alternatingFormStabilizer_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {k : ℕ} {η : V [⋀^Fin k]→L[ℝ] ℝ} {L : V ≃ₗᵢ[ℝ] V} :
    L ∈ alternatingFormStabilizer V η ↔
      η.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = η := by exact Iff.rfl

/-- If a smooth $k$-form `φ` is parallel along geodesics, then `Hol_x(M)` lies inside the
stabilizer of `φ_x`. -/
theorem holonomyGroupAt_le_alternatingFormStabilizer {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : IsGeodesicParallelForm I φ) (x : M) :
    holonomyGroupAt I M x ≤ alternatingFormStabilizer (TangentSpace I x) (φ.1 x) := by
  rintro L hL; obtain ⟨c, rfl⟩ := mem_holonomyGroupAt_iff.mp hL
  exact hφ.chainParallelTransport_comp c

private theorem isGeodesicParallelForm_of_apply_const {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} (φ : SmoothForm 𝓘(ℝ, F) F ℝ k) (A : F [⋀^Fin k]→L[ℝ] ℝ)
    (hφ : ∀ (x : F) (v : Fin k → TangentSpace 𝓘(ℝ, F) x),
      φ.1 x v = A (fun i ↦ NormedSpace.fromTangentSpace x (v i))) :
    IsGeodesicParallelForm 𝓘(ℝ, F) φ := fun _ _ _ hγ hab ↦ by
  ext v; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, hφ]
  congr 1; funext i; exact geodesicParallelTransport_model_space hγ hab (v i)

/-- Every constant alternating $k$-form on a finite-dimensional real inner-product space is
parallel along geodesics. -/
theorem isGeodesicParallelForm_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} (A : F [⋀^Fin k]→L[ℝ] ℝ) :
    IsGeodesicParallelForm 𝓘(ℝ, F) (SmoothForm.const A) :=
  isGeodesicParallelForm_of_apply_const (SmoothForm.const A) A fun _ _ ↦ by
    simp only [SmoothForm.const_apply]

end ParallelForms

section SpecialHolonomyBridges

open SpecialHolonomy

private lemma topForm_compContinuousLinearMap_eq_det_smul {n : ℕ}
    (α : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    α.compContinuousLinearMap A = LinearMap.det A.toLinearMap • α := by
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  ext v; have hdet : b.det (⇑A ∘ v) = LinearMap.det A.toLinearMap * b.det v :=
    b.det_comp A.toLinearMap v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, ContinuousAlternatingMap.apply_eq_det_mul α b (⇑A ∘ v),
    ContinuousAlternatingMap.apply_eq_det_mul α b v, hdet]; ring

private theorem det_eq_one_of_topForm_comp {n : ℕ}
    (vol : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ) (hvol_ne : vol ≠ 0)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hvol : vol.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = vol) :
    LinearMap.det L.toLinearMap = 1 := by
  have hcomp := topForm_compContinuousLinearMap_eq_det_smul vol
    L.toLinearIsometry.toContinuousLinearMap
  change vol.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap =
    LinearMap.det L.toLinearMap • vol at hcomp
  rw [hvol] at hcomp
  have hdiff : (LinearMap.det L.toLinearMap - 1) • vol = 0 := by
    rw [sub_smul, one_smul, ← hcomp, sub_self]
  exact (smul_eq_zero.mp hdiff).elim sub_eq_zero.mp (absurd · hvol_ne)

private theorem conj_mem_alternatingFormStabilizer {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {k : ℕ} {α : W [⋀^Fin k]→L[ℝ] ℝ} {β : V [⋀^Fin k]→L[ℝ] ℝ}
    {T : V ≃ₗᵢ[ℝ] W} {L : V ≃ₗᵢ[ℝ] V}
    (hT : α.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap = β)
    (hL : L ∈ alternatingFormStabilizer V β) :
    T.symm.trans (L.trans T) ∈ alternatingFormStabilizer W α := by
  rw [mem_alternatingFormStabilizer_iff]; ext v
  calc α (fun i ↦ T (L (T.symm (v i))))
      = β (fun i ↦ L (T.symm (v i))) := DFunLike.congr_fun hT (fun i ↦ L (T.symm (v i)))
    _ = β (fun i ↦ T.symm (v i)) :=
        DFunLike.congr_fun (mem_alternatingFormStabilizer_iff.mp hL) (fun i ↦ T.symm (v i))
    _ = α (fun i ↦ T (T.symm (v i))) := (DFunLike.congr_fun hT (fun i ↦ T.symm (v i))).symm
    _ = α v := by simp

/-- The standard $G_2$ stabilizer subgroup of `O(ℝ⁷)` fixing `SpecialHolonomy.stdG2Form`. -/
def stdG2Stabilizer : Subgroup (EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7)) :=
  alternatingFormStabilizer (EuclideanSpace ℝ (Fin 7)) stdG2Form

theorem stdG2Stabilizer_def :
    stdG2Stabilizer = alternatingFormStabilizer (EuclideanSpace ℝ (Fin 7)) stdG2Form := by rfl

@[simp, grind =] theorem mem_stdG2Stabilizer_iff
    {L : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7)} : L ∈ stdG2Stabilizer ↔
      stdG2Form.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = stdG2Form :=
  by exact Iff.rfl

/-- Every element of `stdG2Stabilizer` has determinant `1` (`G_2 ⊆ SO(7)`). -/
theorem det_eq_one_of_mem_stdG2Stabilizer
    {L : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7)} (hL : L ∈ stdG2Stabilizer) :
    LinearMap.det L.toLinearMap = 1 := det_eq_one_of_comp_stdG2Form L.toLinearEquiv hL

/-- Positive Euclidean $G_2$ holonomy witness: `constG2Form` on `ℝ⁷` is geodesic-parallel and
metric-compatible, with trivial holonomy contained in the $G_2$ stabilizer. -/
private theorem constG2Form_holonomy_witness (x : EuclideanSpace ℝ (Fin 7)) :
    IsG2MetricCompatible constG2Form stdManifoldOrientation7 ∧
      IsGeodesicParallelForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) constG2Form ∧
      holonomyGroupAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 7)) x = ⊥ ∧
      holonomyGroupAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 7)) x ≤
        alternatingFormStabilizer (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) x)
          (constG2Form.1 x) := by
  have hpar := isGeodesicParallelForm_of_apply_const constG2Form stdG2Form constG2Form_apply
  exact ⟨isG2MetricCompatible_constG2Form, hpar, holonomyGroupAt_euclideanSpace_eq_bot 7 x,
    holonomyGroupAt_le_alternatingFormStabilizer hpar x⟩

/-- The standard $\mathrm{Spin}(7)$ stabilizer subgroup of `O(ℝ⁸)` fixing
`SpecialHolonomy.stdCayleyForm`. -/
def stdSpin7Stabilizer : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)) :=
  alternatingFormStabilizer (EuclideanSpace ℝ (Fin 8)) stdCayleyForm

theorem stdSpin7Stabilizer_def : stdSpin7Stabilizer =
    alternatingFormStabilizer (EuclideanSpace ℝ (Fin 8)) stdCayleyForm := by rfl

@[simp, grind =] theorem mem_stdSpin7Stabilizer_iff
    {L : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)} : L ∈ stdSpin7Stabilizer ↔
      stdCayleyForm.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap =
        stdCayleyForm := by exact Iff.rfl

/-- Every element of `stdSpin7Stabilizer` has determinant `1`
($\mathrm{Spin}(7) \subseteq SO(8)$). -/
theorem det_eq_one_of_mem_stdSpin7Stabilizer
    {L : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)} (hL : L ∈ stdSpin7Stabilizer) :
    LinearMap.det L.toLinearMap = 1 := by
  have h14 : (14 : ℝ) • spin7Vol = (14 : ℕ) • spin7Vol := by norm_cast
  have hvol :
      (14 : ℝ) • (spin7Vol.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap) =
        (14 : ℝ) • spin7Vol := by
    rw [show (14 : ℝ) • (spin7Vol.compContinuousLinearMap
        L.toLinearIsometry.toContinuousLinearMap) =
        ((14 : ℝ) • spin7Vol).compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap by
          ext v; simp,
      h14, ← stdCayleyForm_wedge_self, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      mem_stdSpin7Stabilizer_iff.mp hL, stdCayleyForm_wedge_self, ← h14]
  exact det_eq_one_of_topForm_comp spin7Vol spin7Vol_ne_zero L
    (smul_right_injective _ (by norm_num) hvol)

/-- Positive Euclidean $\mathrm{Spin}(7)$ holonomy witness: `constCayleyForm` on `ℝ⁸` is
geodesic-parallel and metric-compatible, with trivial holonomy contained in the $\mathrm{Spin}(7)$
stabilizer. -/
private theorem constCayleyForm_holonomy_witness (x : EuclideanSpace ℝ (Fin 8)) :
    IsSpin7MetricCompatible constCayleyForm stdManifoldOrientation8 ∧
      IsGeodesicParallelForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) constCayleyForm ∧
      holonomyGroupAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) (EuclideanSpace ℝ (Fin 8)) x = ⊥ ∧
      holonomyGroupAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) (EuclideanSpace ℝ (Fin 8)) x ≤
        alternatingFormStabilizer (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) x)
          (constCayleyForm.1 x) := by
  have hpar := isGeodesicParallelForm_of_apply_const constCayleyForm stdCayleyForm
    constCayleyForm_apply
  exact ⟨isSpin7MetricCompatible_constCayleyForm, hpar, holonomyGroupAt_euclideanSpace_eq_bot 8 x,
    holonomyGroupAt_le_alternatingFormStabilizer hpar x⟩

section SU3MetricCompat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth triple `(η, Ωp, Ωm)` of a $2$-form and two $3$-forms on an oriented Riemannian
$6$-manifold `(M, g, o)` is **$\mathrm{SU}(3)$-metric-compatible** if at each point `x : M` there
is an orientation-preserving linear isometry `T_x M ≃ₗᵢ[ℝ] ℝ⁶` pulling back
`(stdSU3Omega, stdSU3PsiPlus, stdSU3PsiMinus)` to `(η_x, Ωp_x, Ωm_x)`. -/
def IsSU3MetricCompatible (η : SmoothForm I M ℝ 2) (Ωp Ωm : SmoothForm I M ℝ 3)
    (o : TauCeti.Manifold.Orientation I M (Fin 6)) : Prop :=
  ∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6),
    stdSU3Omega.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = η.1 x ∧
    stdSU3PsiPlus.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ωp.1 x ∧
    stdSU3PsiMinus.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ωm.1 x ∧
    _root_.Orientation.map (Fin 6) L.symm.toLinearEquiv su3StdOrientation = o.orientationAt x

@[grind =] theorem isSU3MetricCompatible_iff (η : SmoothForm I M ℝ 2)
    (Ωp Ωm : SmoothForm I M ℝ 3) (o : TauCeti.Manifold.Orientation I M (Fin 6)) :
    IsSU3MetricCompatible η Ωp Ωm o ↔
      ∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6),
        stdSU3Omega.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = η.1 x ∧
        stdSU3PsiPlus.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ωp.1 x ∧
        stdSU3PsiMinus.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ωm.1 x ∧
        _root_.Orientation.map (Fin 6) L.symm.toLinearEquiv su3StdOrientation =
          o.orientationAt x := by exact Iff.rfl

/-- An $\mathrm{SU}(3)$-metric-compatible triple satisfies `IsSU3Compatible` pointwise. -/
theorem IsSU3MetricCompatible.isSU3Compatible {η : SmoothForm I M ℝ 2}
    {Ωp Ωm : SmoothForm I M ℝ 3} {o : TauCeti.Manifold.Orientation I M (Fin 6)}
    (h : IsSU3MetricCompatible η Ωp Ωm o) (x : M) :
    IsSU3Compatible (η.1 x) (Ωp.1 x) (Ωm.1 x) := by
  obtain ⟨L, hη, hp, hm, -⟩ := h x; rw [← hη, ← hp, ← hm]
  exact isSU3Compatible_stdSU3.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap

end SU3MetricCompat

/-- The standard $\mathrm{SU}(3)$ stabilizer subgroup of `O(ℝ⁶)` fixing `stdSU3Omega`,
`stdSU3PsiPlus`, and `stdSU3PsiMinus`. -/
def stdSU3Stabilizer : Subgroup (EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)) :=
  alternatingFormStabilizer (EuclideanSpace ℝ (Fin 6)) stdSU3Omega ⊓
    (alternatingFormStabilizer (EuclideanSpace ℝ (Fin 6)) stdSU3PsiPlus ⊓
      alternatingFormStabilizer (EuclideanSpace ℝ (Fin 6)) stdSU3PsiMinus)

theorem stdSU3Stabilizer_def : stdSU3Stabilizer =
    alternatingFormStabilizer (EuclideanSpace ℝ (Fin 6)) stdSU3Omega ⊓
      (alternatingFormStabilizer (EuclideanSpace ℝ (Fin 6)) stdSU3PsiPlus ⊓
        alternatingFormStabilizer (EuclideanSpace ℝ (Fin 6)) stdSU3PsiMinus) := by rfl

@[grind =] theorem mem_stdSU3Stabilizer_iff
    {L : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)} : L ∈ stdSU3Stabilizer ↔
      stdSU3Omega.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = stdSU3Omega ∧
      stdSU3PsiPlus.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap =
        stdSU3PsiPlus ∧
      stdSU3PsiMinus.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap =
        stdSU3PsiMinus := by simp [stdSU3Stabilizer]

/-- Every element of `stdSU3Stabilizer` commutes with the standard complex structure
`stdSU3ComplexJ`. -/
theorem comm_stdSU3ComplexJ_of_mem_stdSU3Stabilizer
    {L : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)} (hL : L ∈ stdSU3Stabilizer)
    (u : EuclideanSpace ℝ (Fin 6)) : L (stdSU3ComplexJ u) = stdSU3ComplexJ (L u) := by
  have hη := (mem_stdSU3Stabilizer_iff.mp hL).1
  apply ext_inner_right ℝ; intro w; obtain ⟨v, rfl⟩ := L.surjective w
  calc ⟪L (stdSU3ComplexJ u), L v⟫_ℝ
      = ⟪stdSU3ComplexJ u, v⟫_ℝ := L.inner_map_map _ _
    _ = stdSU3Omega ![u, v] := (stdSU3Omega_eq_inner_complexJ u v).symm
    _ = (stdSU3Omega.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap) ![u, v] :=
        by rw [hη]
    _ = stdSU3Omega ![L u, L v] := by
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        congr 1; ext i; fin_cases i <;> rfl
    _ = ⟪stdSU3ComplexJ (L u), L v⟫_ℝ := stdSU3Omega_eq_inner_complexJ (L u) (L v)

/-- Every element of `stdSU3Stabilizer` has determinant `1` (`SU(3) ⊆ SO(6)`). -/
theorem det_eq_one_of_mem_stdSU3Stabilizer
    {L : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)} (hL : L ∈ stdSU3Stabilizer) :
    LinearMap.det L.toLinearMap = 1 := by
  obtain ⟨-, hp, hm⟩ := mem_stdSU3Stabilizer_iff.mp hL
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6) := ⟨finrank_euclideanSpace_fin⟩
  set vol6 := su3StdOrientation.volumeFormL
  have hvol4 : (4 : ℝ) • (vol6.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap) =
      (4 : ℝ) • vol6 := by
    rw [show (4 : ℝ) • (vol6.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap) =
        ((4 : ℝ) • vol6).compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap by
          ext; simp,
      ← stdSU3PsiPlus_wedge_stdSU3PsiMinus,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      hp, hm, stdSU3PsiPlus_wedge_stdSU3PsiMinus]
  exact det_eq_one_of_topForm_comp vol6 su3StdOrientation_volumeFormL_ne_zero L
    (smul_right_injective _ (by norm_num) hvol4)

section ManifoldHolonomyReductions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On an oriented Riemannian $7$-manifold with a geodesic-parallel metric-compatible $G_2$
$3$-form `φ`, the holonomy group at every point fixes `φ_x` and conjugates into `stdG2Stabilizer`
inside $SO(7)$. -/
theorem holonomyGroupAt_subset_g2Stabilizer
    {φ : SmoothForm I M ℝ 3} {o : TauCeti.Manifold.Orientation I M (Fin 7)}
    (hcompat : IsG2MetricCompatible φ o) (hpar : IsGeodesicParallelForm I φ) (x : M) :
    holonomyGroupAt I M x ≤ alternatingFormStabilizer (TangentSpace I x) (φ.1 x) ∧
      ∃ T : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7),
        stdG2Form.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap = φ.1 x ∧
        _root_.Orientation.map (Fin 7) T.symm.toLinearEquiv stdOrientation7 = o.orientationAt x ∧
        ∀ L ∈ holonomyGroupAt I M x,
          T.symm.trans (L.trans T) ∈ stdG2Stabilizer ∧ LinearMap.det L.toLinearMap = 1 := by
  obtain ⟨T, hTφ, hTo⟩ := hcompat x
  exact ⟨holonomyGroupAt_le_alternatingFormStabilizer hpar x, T, hTφ, hTo, fun L hL ↦
    ⟨conj_mem_alternatingFormStabilizer hTφ
      (holonomyGroupAt_le_alternatingFormStabilizer hpar x hL),
     holonomyGroupAt_subset_specialOrthogonal o x hL⟩⟩

/-- On an oriented Riemannian $8$-manifold with a geodesic-parallel metric-compatible
$\mathrm{Spin}(7)$ $4$-form `Ψ`, the holonomy group at every point fixes `Ψ_x` and conjugates into
`stdSpin7Stabilizer` inside $SO(8)$. -/
theorem holonomyGroupAt_subset_spin7Stabilizer
    {Ψ : SmoothForm I M ℝ 4} {o : TauCeti.Manifold.Orientation I M (Fin 8)}
    (hcompat : IsSpin7MetricCompatible Ψ o) (hpar : IsGeodesicParallelForm I Ψ) (x : M) :
    holonomyGroupAt I M x ≤ alternatingFormStabilizer (TangentSpace I x) (Ψ.1 x) ∧
      ∃ T : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8),
        stdCayleyForm.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap = Ψ.1 x ∧
        _root_.Orientation.map (Fin 8) T.symm.toLinearEquiv spin7Orientation = o.orientationAt x ∧
        ∀ L ∈ holonomyGroupAt I M x,
          T.symm.trans (L.trans T) ∈ stdSpin7Stabilizer ∧ LinearMap.det L.toLinearMap = 1 := by
  obtain ⟨T, hTΨ, hTo⟩ := hcompat x
  exact ⟨holonomyGroupAt_le_alternatingFormStabilizer hpar x, T, hTΨ, hTo, fun L hL ↦
    ⟨conj_mem_alternatingFormStabilizer hTΨ
      (holonomyGroupAt_le_alternatingFormStabilizer hpar x hL),
     holonomyGroupAt_subset_specialOrthogonal o x hL⟩⟩

/-- On an oriented Riemannian $6$-manifold with geodesic-parallel $\mathrm{SU}(3)$-compatible
forms `(η, Ωp, Ωm)`, the holonomy group at every point fixes `η_x`, `Ωp_x`, `Ωm_x` and conjugates
into `stdSU3Stabilizer`. -/
theorem holonomyGroupAt_subset_su3Stabilizer
    {η : SmoothForm I M ℝ 2} {Ωp Ωm : SmoothForm I M ℝ 3}
    {o : TauCeti.Manifold.Orientation I M (Fin 6)}
    (hcompat : IsSU3MetricCompatible η Ωp Ωm o) (hη : IsGeodesicParallelForm I η)
    (hp : IsGeodesicParallelForm I Ωp) (hm : IsGeodesicParallelForm I Ωm) (x : M) :
    holonomyGroupAt I M x ≤ alternatingFormStabilizer (TangentSpace I x) (η.1 x) ⊓
        (alternatingFormStabilizer (TangentSpace I x) (Ωp.1 x) ⊓
          alternatingFormStabilizer (TangentSpace I x) (Ωm.1 x)) ∧
      ∃ T : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6),
        stdSU3Omega.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap = η.1 x ∧
        stdSU3PsiPlus.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap = Ωp.1 x ∧
        stdSU3PsiMinus.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap = Ωm.1 x ∧
        _root_.Orientation.map (Fin 6) T.symm.toLinearEquiv su3StdOrientation =
          o.orientationAt x ∧
        ∀ L ∈ holonomyGroupAt I M x,
          T.symm.trans (L.trans T) ∈ stdSU3Stabilizer ∧ LinearMap.det L.toLinearMap = 1 := by
  obtain ⟨T, hTη, hTp, hTm, hTo⟩ := hcompat x
  refine ⟨le_inf (holonomyGroupAt_le_alternatingFormStabilizer hη x)
    (le_inf (holonomyGroupAt_le_alternatingFormStabilizer hp x)
      (holonomyGroupAt_le_alternatingFormStabilizer hm x)),
    T, hTη, hTp, hTm, hTo, fun L hL ↦ ⟨?_, holonomyGroupAt_subset_specialOrthogonal o x hL⟩⟩
  exact mem_stdSU3Stabilizer_iff.mpr
    ⟨conj_mem_alternatingFormStabilizer hTη
       (holonomyGroupAt_le_alternatingFormStabilizer hη x hL),
     conj_mem_alternatingFormStabilizer hTp
       (holonomyGroupAt_le_alternatingFormStabilizer hp x hL),
     conj_mem_alternatingFormStabilizer hTm
       (holonomyGroupAt_le_alternatingFormStabilizer hm x hL)⟩

end ManifoldHolonomyReductions

/-- Constant standard Kähler $2$-form on `EuclideanSpace ℝ (Fin 6)`. -/
def constSU3Omega : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) ℝ 2 :=
  SmoothForm.const stdSU3Omega

/-- Constant standard real holomorphic volume $3$-form on `EuclideanSpace ℝ (Fin 6)`. -/
def constSU3PsiPlus : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) ℝ 3 :=
  SmoothForm.const stdSU3PsiPlus

/-- Constant standard imaginary holomorphic volume $3$-form on `EuclideanSpace ℝ (Fin 6)`. -/
def constSU3PsiMinus : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) ℝ 3 :=
  SmoothForm.const stdSU3PsiMinus

/-- Standard positive manifold orientation on `EuclideanSpace ℝ (Fin 6)`. -/
def stdManifoldOrientation6 : TauCeti.Manifold.Orientation
    𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) (Fin 6) :=
  TauCeti.Manifold.Orientation.model su3StdOrientation (by simp)

/-- Positive Euclidean $\mathrm{SU}(3)$ holonomy witness on `EuclideanSpace ℝ (Fin 6)`. -/
private theorem constSU3_holonomy_witness (x : EuclideanSpace ℝ (Fin 6)) :
    IsSU3MetricCompatible constSU3Omega constSU3PsiPlus constSU3PsiMinus stdManifoldOrientation6 ∧
      IsGeodesicParallelForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) constSU3Omega ∧
      IsGeodesicParallelForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) constSU3PsiPlus ∧
      IsGeodesicParallelForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) constSU3PsiMinus ∧
      holonomyGroupAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) x = ⊥ := by
  have hcompat : IsSU3MetricCompatible constSU3Omega constSU3PsiPlus constSU3PsiMinus
      stdManifoldOrientation6 := fun y ↦ by
    let T : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) y ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
      { (NormedSpace.fromTangentSpace y).toLinearEquiv with
        norm_map' := fun v ↦ (norm_tangentSpace_vectorSpace (v := v)).symm }
    have hpull : ∀ {k : ℕ} (A : EuclideanSpace ℝ (Fin 6) [⋀^Fin k]→L[ℝ] ℝ),
        A.compContinuousLinearMap T.toLinearIsometry.toContinuousLinearMap =
          (SmoothForm.const A).1 y := fun A ↦ by
      ext v; simp [SmoothForm.const_apply]; rfl
    refine ⟨T, hpull stdSU3Omega, hpull stdSU3PsiPlus, hpull stdSU3PsiMinus, ?_⟩
    rw [stdManifoldOrientation6, TauCeti.Manifold.Orientation.orientationAt_model]
    exact congrArg (· su3StdOrientation) (_root_.Orientation.map_refl (Fin 6))
  exact ⟨hcompat, isGeodesicParallelForm_const stdSU3Omega,
    isGeodesicParallelForm_const stdSU3PsiPlus, isGeodesicParallelForm_const stdSU3PsiMinus,
    holonomyGroupAt_euclideanSpace_eq_bot 6 x⟩

end SpecialHolonomyBridges

end FlatAndSpecialHolonomy

end PaperLib.RiemannianHolonomy

/-! ### Part B: Symmetric Pairs, Curvature, and Non-Compact / Non-Symmetric Witnesses -/

namespace PaperLib.SymmetricSpace

open LieAlgebra (IsSymmetricDecomposition)
open PaperLib.SymmetricSpace (HasNegRicciCurvature HasNonCompactFactorRankAtLeastTwo
  HasNonposSectionalCurvature IsNonCompactTypeSymmetricSpace IsRiemannianSymmetricSpace)
open TauCeti (RiemannianIsometry UpperHalfSpace)
open scoped TauCeti

/-! #### 4. Symmetric Lie pairs, infinitesimal holonomy, and Cartan curvature -/

section SymmetricLiePair

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {K : LieSubalgebra R L} {P : Submodule R L}

/-- The **infinitesimal holonomy ideal** `[𝔭, 𝔭] ◁ 𝔨` of a symmetric Lie pair `(𝔨, 𝔭)`. -/
def holonomyLieIdeal (h : IsSymmetricDecomposition K P) : LieIdeal R K := h.bracketSpanLieIdeal

theorem holonomyLieIdeal_def (h : IsSymmetricDecomposition K P) :
    holonomyLieIdeal h = h.bracketSpanLieIdeal := by rfl

/-- The **infinitesimal holonomy subalgebra** `span_R [𝔭, 𝔭] ≤ 𝔨` of a symmetric Lie pair. -/
def holonomyLieSubalgebra (h : IsSymmetricDecomposition K P) : LieSubalgebra R K :=
  (holonomyLieIdeal h).toLieSubalgebra

theorem holonomyLieSubalgebra_def (h : IsSymmetricDecomposition K P) :
    holonomyLieSubalgebra h = (holonomyLieIdeal h).toLieSubalgebra := by rfl

@[grind =] theorem mem_holonomyLieSubalgebra_iff (h : IsSymmetricDecomposition K P)
    {x : K} : x ∈ holonomyLieSubalgebra h ↔
      (x : L) ∈ Submodule.span R { z : L | ∃ u ∈ P, ∃ v ∈ P, ⁅u, v⁆ = z } := by exact Iff.rfl

theorem bracket_mem_holonomyLieSubalgebra (h : IsSymmetricDecomposition K P) (u v : P) :
    (⟨⁅(u : L), (v : L)⁆, h.lie_mem_left u.2 v.2⟩ : K) ∈ holonomyLieSubalgebra h :=
  (mem_holonomyLieSubalgebra_iff h).mpr (Submodule.subset_span ⟨u, u.2, v, v.2, rfl⟩)

/-- The infinitesimal holonomy subalgebra `span_R [𝔭, 𝔭]` embedded as a Lie subalgebra of `L`. -/
def holonomyLieSubalgebraAmbient (h : IsSymmetricDecomposition K P) : LieSubalgebra R L :=
  (holonomyLieSubalgebra h).map K.incl

theorem holonomyLieSubalgebraAmbient_def (h : IsSymmetricDecomposition K P) :
    holonomyLieSubalgebraAmbient h = (holonomyLieSubalgebra h).map K.incl := by rfl

theorem holonomyLieSubalgebraAmbient_le_left (h : IsSymmetricDecomposition K P) :
    holonomyLieSubalgebraAmbient h ≤ K := by rintro x ⟨k, -, rfl⟩; exact k.2

theorem holonomyLieSubalgebraAmbient_le_transvectionLieIdeal (h : IsSymmetricDecomposition K P) :
    holonomyLieSubalgebraAmbient h ≤ h.transvectionLieIdeal.toLieSubalgebra :=
  fun _ ⟨_, hk, hkx⟩ ↦ hkx ▸ h.mem_transvectionLieIdeal_iff.mpr
    (Submodule.mem_sup_left ((mem_holonomyLieSubalgebra_iff h).mp hk))

/-- Skew-symmetry of the Lie triple product `[[x, y], z] = -[[y, x], z]` on `𝔭`. -/
theorem lieTriple_antisymm (h : IsSymmetricDecomposition K P) (x y z : P) :
    h.lieTriple x y z = -h.lieTriple y x z := Subtype.ext <| by
  simp only [IsSymmetricDecomposition.coe_lieTriple_apply, Submodule.coe_neg,
    ← lie_skew (x : L) (y : L), neg_lie]

/-- First Bianchi (Jacobi) identity for the Lie triple product on `𝔭`:
`[[x, y], z] + [[y, z], x] + [[z, x], y] = 0`. -/
theorem lieTriple_jacobi (h : IsSymmetricDecomposition K P) (x y z : P) :
    h.lieTriple x y z + h.lieTriple y z x + h.lieTriple z x y = 0 := h.lieTriple_jacobi x y z

/-- Derivation identity for the Lie triple product on `𝔭`, expressing algebraic parallel
curvature `∇R = 0`. -/
theorem lieTriple_bracket_deriv (h : IsSymmetricDecomposition K P) (u v x y z : P) :
    h.lieTriple u v (h.lieTriple x y z) =
      h.lieTriple (h.lieTriple u v x) y z + h.lieTriple x (h.lieTriple u v y) z +
        h.lieTriple x y (h.lieTriple u v z) := h.lieTriple_lieTriple u v x y z

/-- The **Cartan curvature tensor** $R(x, y)z = -[[x, y], z]$ of a symmetric decomposition
`(K, P)`. -/
def symmetricCurvature (h : IsSymmetricDecomposition K P) : P →ₗ[R] P →ₗ[R] P →ₗ[R] P :=
  -h.lieTriple

theorem symmetricCurvature_def (h : IsSymmetricDecomposition K P) (x y z : P) :
    symmetricCurvature h x y z = -h.lieTriple x y z := by rfl

@[simp, grind =] theorem coe_symmetricCurvature_apply (h : IsSymmetricDecomposition K P)
    (x y z : P) : (symmetricCurvature h x y z : L) = -⁅⁅(x : L), (y : L)⁆, (z : L)⁆ := by rfl

@[simp] theorem symmetricCurvature_self (h : IsSymmetricDecomposition K P) (x z : P) :
    symmetricCurvature h x x z = 0 := by simp [symmetricCurvature_def]

theorem symmetricCurvature_antisymm (h : IsSymmetricDecomposition K P) (x y z : P) :
    symmetricCurvature h x y z = -symmetricCurvature h y x z := by
  rw [symmetricCurvature_def, symmetricCurvature_def, lieTriple_antisymm h x y z]

theorem symmetricCurvature_bianchi (h : IsSymmetricDecomposition K P) (x y z : P) :
    symmetricCurvature h x y z + symmetricCurvature h y z x + symmetricCurvature h z x y = 0 := by
  simp only [symmetricCurvature_def]
  rw [show -h.lieTriple x y z + -h.lieTriple y z x + -h.lieTriple z x y =
    -(h.lieTriple x y z + h.lieTriple y z x + h.lieTriple z x y) by abel,
    h.lieTriple_jacobi, neg_zero]

theorem symmetricCurvature_deriv (h : IsSymmetricDecomposition K P) (u v x y z : P) :
    symmetricCurvature h u v (symmetricCurvature h x y z) =
      symmetricCurvature h (symmetricCurvature h u v x) y z +
        symmetricCurvature h x (symmetricCurvature h u v y) z +
        symmetricCurvature h x y (symmetricCurvature h u v z) := by
  simp only [symmetricCurvature_def, map_neg, LinearMap.neg_apply, neg_neg]
  exact h.lieTriple_lieTriple u v x y z

private lemma bilinForm_bracket_swap {B : LinearMap.BilinForm R L}
    (hB_inv : ∀ a b c : L, B ⁅a, b⁆ c + B b ⁅a, c⁆ = 0) (a b c d : L) :
    B ⁅⁅a, b⁆, c⁆ d = B ⁅a, b⁆ ⁅c, d⁆ := by
  have ha := hB_inv c ⁅a, b⁆ d
  rw [← lie_skew c ⁅a, b⁆, map_neg, LinearMap.neg_apply] at ha; exact eq_of_neg_add_eq_zero ha

/-- Skew-symmetry of `symmetricCurvature` with respect to any `ad`-invariant bilinear form `B`. -/
theorem bilinForm_symmetricCurvature_skew (h : IsSymmetricDecomposition K P)
    {B : LinearMap.BilinForm R L} (hB_inv : ∀ a b c : L, B ⁅a, b⁆ c + B b ⁅a, c⁆ = 0)
    (x y z w : P) :
    B (symmetricCurvature h x y z : L) (w : L) = -B (z : L) (symmetricCurvature h x y w : L) := by
  simp only [coe_symmetricCurvature_apply, map_neg, LinearMap.neg_apply, neg_neg]
  exact neg_eq_iff_add_eq_zero.mpr (hB_inv ⁅(x : L), (y : L)⁆ (z : L) (w : L))

/-- Pair symmetry `B(R(x, y)z, w) = B(R(z, w)x, y)` for any symmetric `ad`-invariant bilinear
form `B`. -/
theorem bilinForm_symmetricCurvature_pair_symm (h : IsSymmetricDecomposition K P)
    {B : LinearMap.BilinForm R L} (hB_sym : ∀ a b : L, B a b = B b a)
    (hB_inv : ∀ a b c : L, B ⁅a, b⁆ c + B b ⁅a, c⁆ = 0) (x y z w : P) :
    B (symmetricCurvature h x y z : L) (w : L) = B (symmetricCurvature h z w x : L) (y : L) := by
  simp only [coe_symmetricCurvature_apply, map_neg, LinearMap.neg_apply]
  rw [bilinForm_bracket_swap hB_inv, bilinForm_bracket_swap hB_inv, hB_sym]

/-- Sectional curvature formula `B(R(x, y)y, x) = B([x, y], [x, y])` for any symmetric
`ad`-invariant bilinear form `B`. -/
theorem bilinForm_symmetricCurvature_self (h : IsSymmetricDecomposition K P)
    {B : LinearMap.BilinForm R L} (hB_inv : ∀ a b c : L, B ⁅a, b⁆ c + B b ⁅a, c⁆ = 0)
    (x y : P) :
    B (symmetricCurvature h x y y : L) (x : L) = B ⁅(x : L), (y : L)⁆ ⁅(x : L), (y : L)⁆ := by
  simp only [coe_symmetricCurvature_apply, map_neg, LinearMap.neg_apply]
  rw [bilinForm_bracket_swap hB_inv,
    show ⁅(y : L), (x : L)⁆ = -⁅(x : L), (y : L)⁆ from neg_eq_iff_eq_neg.mp (lie_skew _ _),
    map_neg, neg_neg]

end SymmetricLiePair

section SymmetricManifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Riemannian isometries preserve parallel curvature (`∇R = 0`) of globally symmetric spaces. -/
theorem hasParallelCurvature_of_riemannianIsometry_of_symmetric
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [MetricSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (hM : IsRiemannianSymmetricSpace I M) :
    (leviCivitaConnection J N).HasParallelCurvature :=
  (RiemannianIsometry.hasParallelCurvature_iff Φ).mpr hM.hasParallelCurvature

/-- The Riemannian product of two globally symmetric Riemannian spaces has parallel curvature. -/
theorem isRiemannianSymmetricSpace_prod_hasParallelCurvature
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [MetricSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold J ∞ N]
    [PreconnectedSpace M] [PreconnectedSpace N]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (hM : IsRiemannianSymmetricSpace I M) (hN : IsRiemannianSymmetricSpace J N) :
    (leviCivitaConnection (I.prod J) (M × N)).HasParallelCurvature := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  let _ : MetricSpace (M × N) := TauCeti.MetricSpace.ofRiemannianMetric (I.prod J) (M × N)
  exact (IsRiemannianSymmetricSpace.prod hM hN).hasParallelCurvature

/-- Every globally symmetric Riemannian manifold has vanishing covariant derivative of curvature
(`∇R = 0`) at every point. -/
theorem derivCurvatureTensor_eq_zero_of_isRiemannianSymmetricSpace
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hM : IsRiemannianSymmetricSpace I M) (x : M) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x = 0 :=
  (CovariantDerivative.hasParallelCurvature_iff _).mp hM.hasParallelCurvature x

/-- Every $2$-dimensional connected globally symmetric Riemannian manifold has constant sectional
curvature. -/
theorem hasConstantSectionalCurvature_of_isRiemannianSymmetricSpace_finrank_two
    [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 2) (hM : IsRiemannianSymmetricSpace I M) (x₀ : M) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
      ((leviCivitaConnection I M).scalarCurvature x₀ / 2) :=
  hM.hasParallelCurvature.hasConstantSectionalCurvature_of_finrank_eq_two
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) hdim x₀

end SymmetricManifolds

/-! #### 5. Symmetric space and non-symmetric homogeneous witnesses -/

section Witnesses

/-- For `d ≥ 1`, the real hyperbolic upper half-space `ℍ^{d+1}` is a globally symmetric space of
non-compact type with parallel curvature, nonpositive sectional curvature, and strictly negative
Ricci curvature. -/
theorem isRiemannianSymmetricSpace_upperHalfSpace_noncompact (d : ℕ) (hd : 1 ≤ d) :
    let I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    let H := UpperHalfSpace (EuclideanSpace ℝ (Fin d))
    let _ := TauCeti.MetricSpace.ofRiemannianMetric I H
    IsRiemannianSymmetricSpace I H ∧ IsNonCompactTypeSymmetricSpace I H ∧
      (leviCivitaConnection I H).HasParallelCurvature ∧
      HasNonposSectionalCurvature I H ∧ HasNegRicciCurvature I H := by
  let I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
  let H := UpperHalfSpace (EuclideanSpace ℝ (Fin d))
  let _ := TauCeti.MetricSpace.ofRiemannianMetric I H
  have hsym := PaperLib.SymmetricSpace.isRiemannianSymmetricSpace_upperHalfSpace d
  exact ⟨hsym, PaperLib.SymmetricSpace.isNonCompactTypeSymmetricSpace_upperHalfSpace d hd,
    hsym.hasParallelCurvature,
    PaperLib.SymmetricSpace.hasNonposSectionalCurvature_upperHalfSpace d,
    PaperLib.SymmetricSpace.hasNegRicciCurvature_upperHalfSpace d hd⟩

/-- The Riemannian product `ℍ² × ℍ²` is a globally symmetric space of non-compact type with a
non-compact factor of rank at least `2`. -/
theorem upperHalfSpace_prod_rank_ge_two :
    let I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    let H := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
    let _ := TauCeti.MetricSpace.ofRiemannianMetric (I.prod I) (H × H)
    HasNonCompactFactorRankAtLeastTwo (I.prod I) (H × H) :=
  PaperLib.SymmetricSpace.hasNonCompactFactorRankAtLeastTwo_upperHalfSpace_prod

/-- Euclidean space `ℝ^{n+1}` is a globally symmetric space with parallel curvature and
nonpositive sectional curvature, yet fails strictly negative Ricci curvature (`Ric = 0`). -/
theorem euclideanSpace_symmetric_flat (n : ℕ) :
    IsRiemannianSymmetricSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1)))).HasParallelCurvature ∧
      HasNonposSectionalCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) ∧
      ¬ HasNegRicciCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨PaperLib.SymmetricSpace.isRiemannianSymmetricSpace_euclideanSpace (n + 1),
    (PaperLib.SymmetricSpace.isRiemannianSymmetricSpace_euclideanSpace
      (n + 1)).hasParallelCurvature,
    PaperLib.SymmetricSpace.hasNonposSectionalCurvature_euclideanSpace (n + 1),
    PaperLib.SymmetricSpace.not_hasNegRicciCurvature_euclideanSpace_succ n⟩

/-- Among Berger spheres `(S³, g_ε)` (`ε > 0`), the curvature tensor is parallel (`∇R = 0`) if
and only if `ε = 1` (the round unit $3$-sphere). -/
theorem bergerSphere_symmetric_iff {ε : ℝ} (hε : 0 < ε) :
    (∀ W X Y Z : Fin 3 → ℝ, Riemannian.bergerCovDerivCurvature ε W X Y Z = 0) ↔ ε = 1 :=
  Riemannian.berger_sphere_parallel_curvature_iff hε

/-- Every squashed or stretched Berger sphere (`ε > 0`, `ε ≠ 1`, for instance `ε = 2`) fails
parallel curvature for every Koszul connection, yielding a non-symmetric homogeneous $3$-manifold
witness. -/
theorem bergerSphere_not_symmetric_of_ne_one (ε : ℝ) (hε : 0 < ε) (hne : ε ≠ 1)
    (nabla : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h_koszul : ∀ X Y Z : Fin 3 → ℝ, 2 * Riemannian.bergerMetric ε (nabla X Y) Z =
      Riemannian.bergerMetric ε (Riemannian.bergerBracket X Y) Z -
        Riemannian.bergerMetric ε (Riemannian.bergerBracket Y Z) X +
        Riemannian.bergerMetric ε (Riemannian.bergerBracket Z X) Y) :
    ∃ W X Y Z : Fin 3 → ℝ, nabla W (Riemannian.bergerCurvature ε X Y Z) -
      Riemannian.bergerCurvature ε (nabla W X) Y Z -
      Riemannian.bergerCurvature ε X (nabla W Y) Z -
      Riemannian.bergerCurvature ε X Y (nabla W Z) ≠ 0 := by
  have hnabla : ∀ X Y : Fin 3 → ℝ, nabla X Y = Riemannian.bergerLeviCivita ε X Y :=
    Riemannian.eq_bergerLeviCivita_of_koszul hε.ne' nabla h_koszul
  have hnot := Riemannian.berger_sphere_not_parallel_curvature ε hε hne nabla h_koszul
  dsimp only at hnot; simp only [hnabla, ← Riemannian.bergerCurvature_def] at hnot
  push Not at hnot; simpa only [hnabla] using hnot

end Witnesses

end PaperLib.SymmetricSpace

end
