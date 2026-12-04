module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

/-!
# Extrinsic Geometry and Minimality of Fiber Slices in Warped Products

Under standard Lean axioms, extrinsic geometry and sharp minimality characterization for vertical
fiber slices $S_{x_0} = \{x_0\} \times N$ in warped products $M \times_f N$ and factor-swapped
warped products $N \times M$.

## Main definitions

- `PaperLib.Geometry.Riemannian.warpedFiberIncl`,
  `PaperLib.Geometry.Riemannian.warpedFiberSlice`,
  `PaperLib.Geometry.Riemannian.swappedWarpedFiberSlice`: slice inclusion `ι_{x₀}(y) = (x₀, y)`,
  vertical fiber slice `{x₀} × N`, and factor-swapped fiber slice `N × {x₀}`.
- `PaperLib.Geometry.Riemannian.rescaledFiberMetric`,
  `PaperLib.Geometry.Riemannian.warpedFiberEmbedding`: constantly rescaled fiber metric
  `f(x₀)^2 g_N` and smooth slice inclusion `(N, f(x₀)^2 g_N) → (M × N, g_M + f^2 g_N)`.
- `PaperLib.Geometry.Riemannian.swappedWarpedProdMetric`,
  `PaperLib.Geometry.Riemannian.swappedWarpedProdIsometry`: factor-swapped warped-product metric
  `f(q.2)^2 g_N(q.1) + g_M(q.2)` on `N × M` and global `RiemannianIsometry` onto `M ×_f N`.

## Main results

- `PaperLib.Geometry.Riemannian.isIsometricEmbedding_warpedFiberEmbedding`,
  `PaperLib.Geometry.Riemannian.range_mfderiv_warpedFiberEmbedding`,
  `PaperLib.Geometry.Riemannian.orthogonal_range_mfderiv_warpedFiberEmbedding`: smooth isometric
  embedding property and tangent--normal splitting along `{x₀} × N`.
- `PaperLib.Geometry.Riemannian.tangentSpaceProdEquiv_immersionMeanCurvature_warpedFiber` and
`PaperLib.Geometry.Riemannian.tangentSpaceProdEquiv_immersionSecondFundamentalFormDiag_warpedFiber`
  give the ambient mean curvature vector and diagonal second fundamental form of a warped slice.
- `PaperLib.Geometry.Riemannian.immersionSecondFundamentalFormDiag_comp_domain_localIsometry`,
  `PaperLib.Geometry.Riemannian.immersionMeanCurvature_comp_domain_localIsometry`: domain
  local-isometry invariance of the diagonal second fundamental form and mean curvature vector.
- `PaperLib.Geometry.Riemannian.isClosedMinimalSubmanifold_warpedFiberSlice_iff`,
  `PaperLib.Geometry.Riemannian.isClosedConnectedMinimalSubmanifold_warpedFiberSlice_iff`,
  `PaperLib.Geometry.Riemannian.isClosedMinimalSubmanifold_swappedWarpedFiberSlice_iff`,
  `PaperLib.Geometry.Riemannian.isClosedConnectedMinimalSubmanifold_swappedWarpedFiberSlice_iff`:
  sharp closed and closed connected minimal submanifold characterizations in `M ×_f N` and
  `N × M`.

## References

- R. L. Bishop and B. O'Neill, *Manifolds of Negative Curvature*, Trans. Amer. Math. Soc. (1969),
  doi:10.1090/s0002-9947-1969-0251664-4.
- J. Cheeger and T. H. Colding, *Lower Bounds on Ricci Curvature and the Almost Rigidity of Warped
  Products*, Ann. of Math. (1996), doi:10.2307/2118589.
- S. Brendle, *Constant mean curvature surfaces in warped product manifolds*, Publ. Math. Inst.
  Hautes Études Sci. (2013), doi:10.1007/s10240-012-0047-5.
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), doi:10.1007/978-1-4757-2201-7.
- T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, AMS Graduate Studies in
  Mathematics 121 (2011), doi:10.1090/gsm/121.
-/

public section
universe u
open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set Topology VectorField
open PaperLib.Geometry.MinimalSurface
open TauCeti TauCeti.Manifold
open TauCeti.WithMetric (toWithMetric ofWithMetric)
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

noncomputable section
namespace PaperLib.Geometry.Riemannian

/-! ### 1. Warped fiber slice, rescaled fiber embedding, and swapped warped product -/

section FiberSliceSet
variable {M N : Type*}

/-- The slice inclusion $\iota_{x_0} \colon N \to M \times N$, $\iota_{x_0}(y) = (x_0, y)$. -/
@[expose] def warpedFiberIncl (x₀ : M) (y : N) : M × N := (x₀, y)

@[grind =] theorem warpedFiberIncl_def (x₀ : M) (y : N) :
    warpedFiberIncl x₀ y = (x₀, y) := rfl

variable (N) in
/-- The vertical fiber slice $S_{x_0} = \{x_0\} \times N$. -/
@[expose] def warpedFiberSlice (x₀ : M) : Set (M × N) := {p | p.1 = x₀}

/-- Explicit set-builder formula for `warpedFiberSlice`. -/
theorem warpedFiberSlice_def (x₀ : M) : warpedFiberSlice N x₀ = {p : M × N | p.1 = x₀} := rfl

@[simp, grind =] theorem mem_warpedFiberSlice_iff {x₀ : M} {p : M × N} :
    p ∈ warpedFiberSlice N x₀ ↔ p.1 = x₀ := Iff.rfl

@[simp] theorem range_warpedFiberIncl (x₀ : M) :
    range (warpedFiberIncl (N := N) x₀) = warpedFiberSlice N x₀ := by
  ext ⟨x, y⟩; simp [warpedFiberIncl_def, eq_comm]

variable (N) in
/-- The factor-swapped fiber slice $N \times \{x_0\}$. -/
@[expose] def swappedWarpedFiberSlice (x₀ : M) : Set (N × M) := {q | q.2 = x₀}

/-- Explicit set-builder formula for `swappedWarpedFiberSlice`. -/
theorem swappedWarpedFiberSlice_def (x₀ : M) :
    swappedWarpedFiberSlice N x₀ = {q : N × M | q.2 = x₀} := rfl

@[simp, grind =] theorem mem_swappedWarpedFiberSlice_iff {x₀ : M} {q : N × M} :
    q ∈ swappedWarpedFiberSlice N x₀ ↔ q.2 = x₀ := Iff.rfl

end FiberSliceSet

section WarpedFiberEmbedding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [FiniteDimensional ℝ F] in
/-- The constantly rescaled smooth Riemannian metric $g_{N, x_0} = f(x_0)^2 g_N$ on `N`. -/
@[expose] def rescaledFiberMetric {f : M → ℝ} (hf₀ : ∀ x, f x ≠ 0)
    (g_N : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (x₀ : M) :
    ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y) :=
  g_N.rescale (fun _ ↦ f x₀ ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero (hf₀ x₀))

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [FiniteDimensional ℝ F] in
/-- Explicit `rescale` formula for `rescaledFiberMetric`. -/
theorem rescaledFiberMetric_def {f : M → ℝ} (hf₀ : ∀ x, f x ≠ 0)
    (g_N : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (x₀ : M) :
    rescaledFiberMetric hf₀ g_N x₀ =
      g_N.rescale (fun _ ↦ f x₀ ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_ne_zero (hf₀ x₀)) := rfl

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [FiniteDimensional ℝ F] in
@[simp] theorem rescaledFiberMetric_inner {f : M → ℝ} (hf₀ : ∀ x, f x ≠ 0)
    (g_N : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (x₀ : M) (y : N) (u v : TangentSpace J y) :
    (rescaledFiberMetric hf₀ g_N x₀).inner y u v = f x₀ ^ 2 * g_N.inner y u v := by
  rw [rescaledFiberMetric_def, ContMDiffRiemannianMetric.rescale_inner]

variable (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
  (g_N : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The smooth slice inclusion of `(N, f(x₀)^2 g_N)` into `(M × N, g_M + f^2 g_N)`. -/
@[expose] def warpedFiberEmbedding (x₀ : M) (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) :=
  toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, y.ofWithMetric)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Explicit `toWithMetric` formula for `warpedFiberEmbedding`. -/
theorem warpedFiberEmbedding_def (x₀ : M) (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    warpedFiberEmbedding g_M f hf hf₀ g_N x₀ y =
      toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) (x₀, y.ofWithMetric) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp, grind =] theorem ofWithMetric_warpedFiberEmbedding (x₀ : M)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    (warpedFiberEmbedding g_M f hf hf₀ g_N x₀ y).ofWithMetric = (x₀, y.ofWithMetric) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem range_warpedFiberEmbedding (x₀ : M) :
    range (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) =
      toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀ := by
  ext q; refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨(x₀, y.ofWithMetric), rfl, rfl⟩, fun ⟨⟨x, y⟩, hx, hq⟩ ↦ ?_⟩
  cases mem_warpedFiberSlice_iff.mp hx
  exact hq ▸ ⟨toWithMetric (rescaledFiberMetric hf₀ g_N x) y, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `warpedFiberEmbedding` is smooth (`C^∞`). -/
theorem contMDiff_warpedFiberEmbedding (x₀ : M) :
    ContMDiff J (I.prod J) ∞ (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) :=
  WithMetric.contMDiff_toWithMetric.comp (contMDiff_const.prodMk WithMetric.contMDiff_ofWithMetric)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Under `tangentSpaceProdEquiv`, the differential of `z ↦ toWithMetric g_W (x₀, z)` sends `u` to
`(0, u)` (pushed forward along `ofWithMetric`). -/
theorem tangentSpaceProdEquiv_mfderiv_toWithMetric_prodMk_const
    (g_W : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p))
    (g_F : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (x₀ : M) (y : WithMetric g_F) (u : TangentSpace J y) :
    tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
        (mfderiv J (I.prod J) (fun z : WithMetric g_F ↦ toWithMetric g_W (x₀, z.ofWithMetric)) y u)
      = (0, mfderiv J J ofWithMetric y u) := by
  have h1 := mfderiv_comp_apply y
    (WithMetric.hasMFDerivAt_toWithMetric (g := g_W) (x₀, y.ofWithMetric)).mdifferentiableAt
    ((mdifferentiableAt_const (I := J) (I' := I)).prodMk
      (WithMetric.hasMFDerivAt_ofWithMetric y).mdifferentiableAt) u
  have h2 := DFunLike.congr_fun
    (mfderiv_prodMk (mdifferentiableAt_const (I := J) (I' := I) (c := x₀))
      (WithMetric.hasMFDerivAt_ofWithMetric y).mdifferentiableAt) u
  rw [mfderiv_const] at h2
  change tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
      (mfderiv J (I.prod J) (toWithMetric g_W ∘ fun z ↦ (x₀, z.ofWithMetric)) y u) = _
  rw [h1, WithMetric.mfderiv_toWithMetric_apply, tangentSpaceProdEquiv_apply]; exact h2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The differential of `warpedFiberEmbedding` sends `u ∈ T_y N` to `(0, u)`. -/
@[simp] theorem tangentSpaceProdEquiv_mfderiv_warpedFiberEmbedding (x₀ : M)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) (u : TangentSpace J y) :
    tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
        (mfderiv J (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y u) =
      (0, mfderiv J J ofWithMetric y u) :=
  tangentSpaceProdEquiv_mfderiv_toWithMetric_prodMk_const
    (g_M.warpedProdTangentSpace f hf hf₀ g_N) (rescaledFiberMetric hf₀ g_N x₀) x₀ y u

/-- `warpedFiberEmbedding` is a `C^∞` isometric embedding of `(N, f(x₀)^2 g_N)` onto `{x₀} × N`. -/
theorem isIsometricEmbedding_warpedFiberEmbedding [I.Boundaryless] [J.Boundaryless] (x₀ : M) :
    IsIsometricEmbedding J (I.prod J) ∞ (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) := by
  let g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
  set φ := warpedFiberEmbedding g_M f hf hf₀ g_N x₀
  refine isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨(isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨contMDiff_warpedFiberEmbedding g_M f hf hf₀ g_N x₀, fun y u v ↦ ?_⟩, ?_⟩
  · rw [WithMetric.inner_def, WithMetric.inner_def, rescaledFiberMetric_inner]
    have hW := g_M.warpedProdTangentSpace_inner f hf hf₀ g_N (φ y).ofWithMetric
      (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) (mfderiv J (I.prod J) φ y u))
      (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) (mfderiv J (I.prod J) φ y v))
    have h1 (w : TangentSpace J y) : tangentSpaceProdEquiv (I := I) (J := J) (φ y).ofWithMetric
        (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) (mfderiv J (I.prod J) φ y w)) =
        (0, mfderiv J J ofWithMetric y w) := by
      change tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) _ = _
      rw [WithMetric.mfderiv_ofWithMetric_apply]
      exact tangentSpaceProdEquiv_mfderiv_warpedFiberEmbedding g_M f hf hf₀ g_N x₀ y w
    rw [h1 u, h1 v, map_zero, zero_add] at hW; exact hW
  · have h := (((WithMetric.homeomorph g_W).symm.isEmbedding).comp
      (isEmbedding_prodMkRight (X := M) (Y := N) x₀)).comp
      (WithMetric.homeomorph (rescaledFiberMetric hf₀ g_N x₀)).isEmbedding
    rwa [show ((⇑(WithMetric.homeomorph g_W).symm ∘ Prod.mk x₀) ∘
        ⇑(WithMetric.homeomorph (rescaledFiberMetric hf₀ g_N x₀))) = φ from
      funext fun z ↦ by simp [φ, g_W, warpedFiberEmbedding_def]] at h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Membership in the tangent image of `warpedFiberEmbedding` is vanishing of the base component. -/
theorem mem_range_mfderiv_warpedFiberEmbedding_iff (x₀ : M)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀))
    (w : TangentSpace (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀ y)) :
    w ∈ LinearMap.range
        (mfderiv J (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y).toLinearMap ↔
      (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) w).1 = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hw1 ↦ ⟨mfderiv J J (toWithMetric _) y.ofWithMetric
      (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) w).2, ?_⟩⟩
  · subst hu; rw [ContinuousLinearMap.coe_coe, tangentSpaceProdEquiv_mfderiv_warpedFiberEmbedding]
  · exact (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)).injective <|
      (tangentSpaceProdEquiv_mfderiv_warpedFiberEmbedding g_M f hf hf₀ g_N x₀ y _).trans
        (Prod.ext hw1.symm (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric _ _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Under `tangentSpaceProdEquiv`, the tangent image of `warpedFiberEmbedding` is `{0} × T_y N`. -/
theorem range_mfderiv_warpedFiberEmbedding (x₀ : M)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    (LinearMap.range
      (mfderiv J (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y).toLinearMap).map
        (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)).toLinearMap =
      LinearMap.ker (LinearMap.fst ℝ (TangentSpace I x₀) (TangentSpace J y.ofWithMetric)) := by
  ext ⟨v₁, v₂⟩; refine ⟨fun ⟨w, hw, heq⟩ ↦ (congrArg Prod.fst heq).symm.trans
    ((mem_range_mfderiv_warpedFiberEmbedding_iff g_M f hf hf₀ g_N x₀ y w).mp hw), fun hv₁ ↦ ?_⟩
  let e := tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
  refine ⟨e.symm (v₁, v₂), (mem_range_mfderiv_warpedFiberEmbedding_iff g_M f hf hf₀ g_N x₀ y
    (e.symm (v₁, v₂))).mpr ?_, e.apply_symm_apply (v₁, v₂)⟩
  dsimp only [e]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv₁

/-- Membership in the normal space to `warpedFiberEmbedding` is vanishing of the fiber component. -/
theorem mem_orthogonal_range_mfderiv_warpedFiberEmbedding_iff (x₀ : M)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀))
    (ν : TangentSpace (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀ y)) :
    ν ∈ (LinearMap.range
        (mfderiv J (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y).toLinearMap)ᗮ ↔
      (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) ν).2 = 0 := by
  let φ := warpedFiberEmbedding g_M f hf hf₀ g_N x₀
  have hin (a b : TangentSpace (I.prod J) (φ y)) := WithMetric.inner_def (φ y) a b
  rw [Submodule.mem_orthogonal]; refine ⟨fun hν ↦ by_contra fun hne ↦ ?_, fun hν₂ w hw ↦ ?_⟩
  · let v₂ : TangentSpace J (φ y).ofWithMetric.2 :=
      (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) ν).2
    let u := mfderiv J J (toWithMetric (rescaledFiberMetric hf₀ g_N x₀)) y.ofWithMetric v₂
    have h0 := (hin (mfderiv J (I.prod J) φ y u) ν).symm.trans (hν _ ⟨u, rfl⟩)
    have hW := g_M.warpedProdTangentSpace_inner f hf hf₀ g_N (φ y).ofWithMetric
      (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) (mfderiv J (I.prod J) φ y u))
      (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) ν)
    have hu_eq : tangentSpaceProdEquiv (I := I) (J := J) (φ y).ofWithMetric
        (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) (mfderiv J (I.prod J) φ y u)) =
        ((0 : TangentSpace I (φ y).ofWithMetric.1), v₂) := by
      change tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) _ = (0, v₂)
      rw [WithMetric.mfderiv_ofWithMetric_apply, tangentSpaceProdEquiv_mfderiv_warpedFiberEmbedding]
      exact Prod.ext rfl (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric y.ofWithMetric v₂)
    have hν_eq : (tangentSpaceProdEquiv (I := I) (J := J) (φ y).ofWithMetric
        (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) ν)).2 = v₂ := by
      change (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) _).2 = v₂
      rw [WithMetric.mfderiv_ofWithMetric_apply]
    rw [hu_eq, hν_eq, map_zero, zero_apply, zero_add] at hW
    exact (mul_pos (sq_pos_of_ne_zero (hf₀ x₀)) (g_N.pos y.ofWithMetric v₂ hne)).ne'
      (hW.symm.trans h0)
  · have hw₁ : (tangentSpaceProdEquiv (I := I) (J := J) (φ y).ofWithMetric
        (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) w)).1 = 0 := by
      change (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) _).1 = 0
      rw [WithMetric.mfderiv_ofWithMetric_apply]
      exact (mem_range_mfderiv_warpedFiberEmbedding_iff g_M f hf hf₀ g_N x₀ y w).mp hw
    have hν₂' : (tangentSpaceProdEquiv (I := I) (J := J) (φ y).ofWithMetric
        (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) ν)).2 = 0 := by
      change (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric) _).2 = 0
      rw [WithMetric.mfderiv_ofWithMetric_apply]; exact hν₂
    have hW := g_M.warpedProdTangentSpace_inner f hf hf₀ g_N (φ y).ofWithMetric
      (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) w)
      (mfderiv (I.prod J) (I.prod J) ofWithMetric (φ y) ν)
    rw [hw₁, hν₂', map_zero, zero_apply, map_zero, mul_zero, add_zero] at hW
    exact (hin w ν).trans hW

/-- Under `tangentSpaceProdEquiv`, the normal space to `warpedFiberEmbedding` lies in the first
factor `T_{x₀} M × {0}`. -/
theorem orthogonal_range_mfderiv_warpedFiberEmbedding (x₀ : M)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    ((LinearMap.range
      (mfderiv J (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y).toLinearMap)ᗮ).map
        (tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ (TangentSpace I x₀) (TangentSpace J y.ofWithMetric)) := by
  ext ⟨v₁, v₂⟩; refine ⟨fun ⟨ν, hν, heq⟩ ↦ (congrArg Prod.snd heq).symm.trans
    ((mem_orthogonal_range_mfderiv_warpedFiberEmbedding_iff g_M f hf hf₀ g_N x₀ y ν).mp hν),
    fun hv₂ ↦ ?_⟩
  let e := tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
  refine ⟨e.symm (v₁, v₂), (mem_orthogonal_range_mfderiv_warpedFiberEmbedding_iff
    g_M f hf hf₀ g_N x₀ y (e.symm (v₁, v₂))).mpr ?_, e.apply_symm_apply (v₁, v₂)⟩
  dsimp only [e]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv₂

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The differential of `Prod.swap` is injective at every point. -/
theorem swap_mfderiv_injective (q : N × M) :
    Injective (mfderiv (J.prod I) (I.prod J) (Prod.swap : N × M → M × N) q) := fun _ _ hvw ↦ by
  rw [TauCeti.mfderiv_swap] at hvw; exact Prod.ext (congrArg Prod.snd hvw) (congrArg Prod.fst hvw)

/-- The factor-swapped smooth warped-product metric $f(q.2)^2 g_N(q.1) + g_M(q.2)$ on `N × M`. -/
@[expose] def swappedWarpedProdMetric :
    ContMDiffRiemannianMetric (J.prod I) ∞ (F × E) (fun q : N × M ↦ TangentSpace (J.prod I) q) :=
  (g_M.warpedProdTangentSpace f hf hf₀ g_N).pullback Prod.swap
    (contMDiff_snd.prodMk contMDiff_fst) (swap_mfderiv_injective (I := I) (J := J))

/-- Explicit `pullback` formula for `swappedWarpedProdMetric`. -/
theorem swappedWarpedProdMetric_def :
    swappedWarpedProdMetric g_M f hf hf₀ g_N =
      (g_M.warpedProdTangentSpace f hf hf₀ g_N).pullback Prod.swap
        (contMDiff_snd.prodMk contMDiff_fst) (swap_mfderiv_injective (I := I) (J := J)) := rfl

@[simp] theorem swappedWarpedProdMetric_inner (q : N × M) (v w : TangentSpace (J.prod I) q) :
    (swappedWarpedProdMetric g_M f hf hf₀ g_N).inner q v w =
      f q.2 ^ 2 * g_N.inner q.1 (tangentSpaceProdEquiv (I := J) (J := I) q v).1
          (tangentSpaceProdEquiv (I := J) (J := I) q w).1 +
        g_M.inner q.2 (tangentSpaceProdEquiv (I := J) (J := I) q v).2
          (tangentSpaceProdEquiv (I := J) (J := I) q w).2 := by
  rw [swappedWarpedProdMetric_def, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.warpedProdTangentSpace_inner, TauCeti.mfderiv_swap,
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply,
    tangentSpaceProdEquiv_apply]
  exact add_comm _ _

/-- Global `C^∞` `RiemannianIsometry` exchanging factors between `N × M` and `M ×_f N`. -/
def swappedWarpedProdIsometry :
    RiemannianIsometry (J.prod I) (I.prod J)
      (WithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N))
      (WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N)) where
  toDiffeomorph := (WithMetric.diffeomorph _ ∞).trans
    ((Diffeomorph.prodComm J I N M ∞).trans (WithMetric.diffeomorph _ ∞).symm)
  inner_mfderiv' q v w := by
    let g_S := swappedWarpedProdMetric g_M f hf hf₀ g_N
    let g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
    have hswap : ContMDiff (J.prod I) (I.prod J) ∞ (Prod.swap : N × M → M × N) :=
      contMDiff_snd.prodMk contMDiff_fst
    let φ : WithMetric g_S → WithMetric g_W := fun z ↦ toWithMetric g_W z.ofWithMetric.swap
    have hcoe : ⇑((WithMetric.diffeomorph g_S ∞).trans
        ((Diffeomorph.prodComm J I N M ∞).trans (WithMetric.diffeomorph g_W ∞).symm)) = φ :=
      funext fun z ↦ by simp [φ]
    change inner ℝ (mfderiv (J.prod I) (I.prod J) _ q v) (mfderiv (J.prod I) (I.prod J) _ q w) = _
    rw [hcoe, WithMetric.inner_def, WithMetric.inner_def]
    have hφ (u : TangentSpace (J.prod I) q) :
        mfderiv (I.prod J) (I.prod J) ofWithMetric (φ q) (mfderiv (J.prod I) (I.prod J) φ q u) =
          mfderiv (J.prod I) (I.prod J) Prod.swap q.ofWithMetric
            (mfderiv (J.prod I) (J.prod I) ofWithMetric q u) := by
      rw [← mfderiv_comp_apply q (WithMetric.hasMFDerivAt_ofWithMetric (φ q)).mdifferentiableAt
        ((WithMetric.contMDiff_toWithMetric.comp
          (hswap.comp WithMetric.contMDiff_ofWithMetric)).mdifferentiableAt (by simp)),
        show ofWithMetric ∘ φ = Prod.swap ∘ ofWithMetric from rfl,
        mfderiv_comp_apply q (hswap.mdifferentiableAt (by simp))
          (WithMetric.hasMFDerivAt_ofWithMetric q).mdifferentiableAt]
    rw [hφ v, hφ w]
    exact (ContMDiffRiemannianMetric.pullback_inner g_W Prod.swap hswap
      (swap_mfderiv_injective (I := I) (J := J)) q.ofWithMetric _ _).symm

@[simp, grind =] theorem swappedWarpedProdIsometry_apply
    (q : WithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N)) :
    swappedWarpedProdIsometry g_M f hf hf₀ g_N q =
      toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) q.ofWithMetric.swap := by
  change ((WithMetric.diffeomorph _ ∞).trans
    ((Diffeomorph.prodComm J I N M ∞).trans (WithMetric.diffeomorph _ ∞).symm)) q = _; simp

@[simp, grind =] theorem swappedWarpedProdIsometry_symm_apply
    (p : WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N)) :
    (swappedWarpedProdIsometry g_M f hf hf₀ g_N).symm p =
      toWithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N) p.ofWithMetric.swap := by
  let Φ := swappedWarpedProdIsometry g_M f hf hf₀ g_N
  exact Φ.injective (by
    change Φ (Φ.symm p) = Φ (toWithMetric _ p.ofWithMetric.swap)
    rw [Φ.apply_symm_apply p, swappedWarpedProdIsometry_apply]; simp)

theorem image_swappedWarpedProdIsometry_swappedWarpedFiberSlice (x₀ : M) :
    swappedWarpedProdIsometry g_M f hf hf₀ g_N ''
        (toWithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N) '' swappedWarpedFiberSlice N x₀) =
      toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀ := by
  let g_S := swappedWarpedProdMetric g_M f hf hf₀ g_N
  ext p; refine ⟨fun ⟨_, ⟨⟨y, x⟩, hx, h1⟩, h2⟩ ↦ ?_, fun ⟨⟨x, y⟩, hx, h1⟩ ↦ ?_⟩
  · cases mem_swappedWarpedFiberSlice_iff.mp hx; subst h1; subst h2
    exact ⟨(x, y), rfl,
      (swappedWarpedProdIsometry_apply g_M f hf hf₀ g_N (toWithMetric g_S (y, x))).symm⟩
  · cases mem_warpedFiberSlice_iff.mp hx; subst h1
    exact ⟨toWithMetric g_S (y, x), ⟨(y, x), rfl, rfl⟩,
      swappedWarpedProdIsometry_apply g_M f hf hf₀ g_N (toWithMetric g_S (y, x))⟩

end WarpedFiberEmbedding

/-! ### 2. Diagonal second fundamental form and ambient mean curvature of `{x₀} × N` -/

section SecondFundamentalForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private lemma contDiffAt_two_deriv_info {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ → V} (hc : ContDiffAt ℝ 2 c 0) :
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c t) ∧ DifferentiableAt ℝ (deriv c) 0 := by
  obtain ⟨U, hU_nhds, hU_C2⟩ := hc.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hW_C2 : ContDiffOn ℝ 2 c W := hU_C2.mono hW_sub
  refine ⟨Filter.eventually_of_mem (hW_open.mem_nhds h0W) fun t ht ↦
      (hW_C2.differentiableOn two_ne_zero).differentiableAt (hW_open.mem_nhds ht),
    (((hW_C2.derivWithin hW_open.uniqueDiffOn (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hW_open.mem_nhds h0W)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW_open.mem_nhds h0W) fun _ ht ↦
        (derivWithin_of_isOpen hW_open ht).symm)⟩

private theorem tangentSpaceProdEquiv_acceleration_warpedProd_fiber
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [RiemannianBundle (fun z : P ↦ TangentSpace I z)]
    [IsContMDiffRiemannianBundle I ∞ E (fun z : P ↦ TangentSpace I z)]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace G Q] [IsManifold J ∞ Q] [T2Space Q]
    [RiemannianBundle (fun w : Q ↦ TangentSpace J w)]
    [IsContMDiffRiemannianBundle J ∞ F (fun w : Q ↦ TangentSpace J w)]
    [RiemannianBundle (fun q : P × Q ↦ TangentSpace (I.prod J) q)]
    [IsContMDiffRiemannianBundle (I.prod J) 1 (E × F) (fun q : P × Q ↦ TangentSpace (I.prod J) q)]
    {h : P → ℝ} (hwarp : IsWarpedProduct I J Q h) {z₀ : P} (hh : MDiffAt h z₀)
    (hz₀ : h z₀ = 1) (y : Q) (u : TangentSpace J y) :
    tangentSpaceProdEquiv (I := I) (J := J) (z₀, y)
        (acceleration (leviCivitaConnection (I.prod J) (P × Q))
          (fun t ↦ (z₀, maximalGeodesic J Q y u t)) 0) =
      (-‖u‖ ^ 2 • mgradient I h z₀, 0) := by
  set γ := maximalGeodesic J Q y u; set s := geodesicInterval J Q y u
  set γ_prod : ℝ → P × Q := fun t ↦ (z₀, γ t); set p₀ : P × Q := (z₀, y)
  have hs_open : IsOpen s := isOpen_geodesicInterval
  have h0s : (0 : ℝ) ∈ s := zero_mem_geodesicInterval
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds h0s
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := J) (M := Q) y u
  have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) J 2 γ s := hgeo.isGeodesicCurveOn.contMDiffOn
  have hγ0 : γ 0 = y := maximalGeodesic_zero y u
  have hp₀ : γ_prod 0 = p₀ := by simp [γ_prod, p₀, hγ0]
  have hvel_model : (curveVelocityWithin J γ s 0 : F) = (u : F) := by
    have hc (q : Q) (hq : γ 0 = q) :
        (cast (congrArg (TangentSpace J) hq) (curveVelocityWithin J γ s 0) : F) =
          (curveVelocityWithin J γ s 0 : F) := by cases hq; rfl
    exact (hc y hγ0).symm.trans (congrArg (fun v : TangentSpace J y ↦ (v : F)) hgeo.velocity_eq)
  let c₂ : ℝ → F := extChartAt J y ∘ γ
  have hc₂_C2At : ContDiffAt ℝ 2 c₂ 0 := contMDiffAt_iff_contDiffAt.mp <|
    (show ContMDiffAt J 𝓘(ℝ, F) 2 (extChartAt J y) (γ 0) by
      rw [hγ0]; exact contMDiffOn_extChartAt.contMDiffAt (chart_source_mem_nhds G y)).comp 0
      (hγ_C2.contMDiffAt hs_nhds)
  obtain ⟨hc₂_diff_ev, hc₂'_diff0⟩ := contDiffAt_two_deriv_info hc₂_C2At
  have hderiv1_c₂_ev : derivWithin c₂ s =ᶠ[𝓝 (0 : ℝ)] deriv c₂ :=
    Filter.eventually_of_mem hs_nhds fun t ht ↦ derivWithin_of_isOpen hs_open ht
  have hderiv1_c₂ : derivWithin c₂ s 0 = u := by
    have hd := derivWithin_extChartAt_comp_curve
      (hgeo.isGeodesicCurveOn.mdifferentiableOn 0 h0s) (hs_open.uniqueDiffOn 0 h0s)
    rw [show extChartAt J (γ 0) ∘ γ = c₂ by rw [hγ0]] at hd; exact hd.trans hvel_model
  have hchart_eq : extChartAt (I.prod J) p₀ ∘ γ_prod = fun t ↦ (extChartAt I z₀ z₀, c₂ t) :=
    funext fun t ↦ by simp [γ_prod, p₀, c₂]
  have hderiv_prod_ev : derivWithin (extChartAt (I.prod J) p₀ ∘ γ_prod) s =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (0, deriv c₂ t) := by
    filter_upwards [hs_nhds, hc₂_diff_ev] with t hts hdt
    rw [hchart_eq, derivWithin_of_isOpen hs_open hts]
    exact (HasDerivAt.prodMk (hasDerivAt_const t (extChartAt I z₀ z₀)) hdt.hasDerivAt).deriv
  have hderiv2_prod : derivWithin (derivWithin (extChartAt (I.prod J) p₀ ∘ γ_prod) s) s 0 =
      (0, deriv (deriv c₂) 0) := by
    rw [derivWithin_of_isOpen hs_open h0s, hderiv_prod_ev.deriv_eq]
    exact (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : E)) hc₂'_diff0.hasDerivAt).deriv
  let e_PQ := trivializationAt (E × F) (TangentSpace (I.prod J)) p₀
  let e_Q := trivializationAt F (TangentSpace J) y
  have hmem_PQ : p₀ ∈ e_PQ.baseSet := mem_baseSet_trivializationAt (E × F) _ p₀
  have hmem_Q : y ∈ e_Q.baseSet := mem_baseSet_trivializationAt F _ y
  have hchart_PQ : p₀ ∈ (chartAt (ModelProd H G) p₀).source := mem_chart_source _ p₀
  have he_Q_u : e_Q.symm y (deriv c₂ 0) = u := by
    rw [← e_Q.symmL_apply (R := ℝ) hmem_Q,
      TangentBundle.symmL_trivializationAt (I := J) (mem_chart_source G y),
      mfderivWithin_range_extChartAt_symm]; exact hderiv1_c₂_ev.self_of_nhds.symm.trans hderiv1_c₂
  have he_PQ_u : e_PQ.symm p₀ (0, deriv c₂ 0) =
      (tangentSpaceProdEquiv (I := I) (J := J) p₀).symm (0, u) :=
    (tangentSpaceProdEquiv (I := I) (J := J) p₀).injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply, ← e_PQ.symmL_apply (R := ℝ) hmem_PQ,
        tangentSpaceProdEquiv_symmL_trivializationAt hchart_PQ, map_zero,
        e_Q.symmL_apply (R := ℝ) hmem_Q, he_Q_u]
  let Y₂ : Π w : Q, TangentSpace J w := fun w ↦ e_Q.symm w (deriv c₂ 0)
  have hY₂_mdiff : MDiffAt (T% Y₂) y := by
    have hread : ∀ᶠ w in 𝓝 y, (e_Q ⟨w, Y₂ w⟩).2 = deriv c₂ 0 :=
      Filter.eventually_of_mem (e_Q.open_baseSet.mem_nhds hmem_Q) fun w hw ↦
        congrArg Prod.snd (e_Q.apply_mk_symm hw (deriv c₂ 0))
    exact (e_Q.mdifferentiableAt_section_iff J _ hmem_Q).2
      (mdifferentiableAt_const.congr_of_eventuallyEq hread)
  have h0P_mdiff : MDiffAt (T% (0 : Π z : P, TangentSpace I z)) z₀ :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
  have hconst_PQ_mdiff : MDiffAt (T% (fun q : P × Q ↦ e_PQ.symm q (0, deriv c₂ 0))) p₀ := by
    have hread : ∀ᶠ q in 𝓝 p₀,
        (e_PQ ⟨q, e_PQ.symm q (0, deriv c₂ 0)⟩).2 = ((0 : E), deriv c₂ 0) :=
      Filter.eventually_of_mem (e_PQ.open_baseSet.mem_nhds hmem_PQ) fun q hq ↦
        congrArg Prod.snd (e_PQ.apply_mk_symm hq ((0 : E), deriv c₂ 0))
    exact (e_PQ.mdifferentiableAt_section_iff (I.prod J) _ hmem_PQ).2
      (mdifferentiableAt_const.congr_of_eventuallyEq hread)
  have hfield_eq : (fun q : P × Q ↦ e_PQ.symm q (0, deriv c₂ 0)) =ᶠ[𝓝 p₀]
      prodVectorField (0 : Π z : P, TangentSpace I z) Y₂ := by
    filter_upwards [(chartAt (ModelProd H G) p₀).open_source.mem_nhds hchart_PQ] with q hq
    have hq_PQ : q ∈ e_PQ.baseSet := by simpa [e_PQ] using hq
    have hq_Q : q.2 ∈ e_Q.baseSet := by
      simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] at hq
      simpa [e_Q] using hq.2
    exact (tangentSpaceProdEquiv (I := I) (J := J) q).injective <| by
      rw [← e_PQ.symmL_apply (R := ℝ) hq_PQ, tangentSpaceProdEquiv_symmL_trivializationAt hq,
        tangentSpaceProdEquiv_prodVectorField, map_zero, Pi.zero_apply,
        e_Q.symmL_apply (R := ℝ) hq_Q]
  have hΓ_PQ : e_PQ.symmL ℝ p₀ (christoffelMap (Module.finBasis ℝ (E × F))
        ((leviCivitaConnection (I.prod J) (P × Q)).isCovariantDerivativeOn (s := e_PQ.baseSet))
        p₀ (0, deriv c₂ 0) (0, deriv c₂ 0)) =
      leviCivitaConnection (I.prod J) (P × Q) (prodVectorField 0 Y₂) p₀
        ((tangentSpaceProdEquiv (I := I) (J := J) p₀).symm (0, u)) := by
    rw [e_PQ.symmL_apply (R := ℝ) hmem_PQ,
      ← covariantDerivative_symm_apply_symm (b := Module.finBasis ℝ (E × F))
        ((leviCivitaConnection (I.prod J) (P × Q)).isCovariantDerivativeOn (s := e_PQ.baseSet))
        hmem_PQ (0, deriv c₂ 0) (0, deriv c₂ 0), he_PQ_u]
    have hcongr :=
      (leviCivitaConnection (I.prod J) (P × Q)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hconst_PQ_mdiff (mdifferentiableAt_prodVectorField h0P_mdiff hY₂_mdiff) univ_mem hfield_eq
    exact DFunLike.congr_fun hcongr _
  have hΓ_Q : e_Q.symmL ℝ y (deriv (deriv c₂) 0) + leviCivitaConnection J Q Y₂ y u = 0 := by
    have hgeo0 := hgeo.isGeodesicCurveOn.accelerationWithin_eq_zero 0 h0s
    rw [accelerationWithin_eq_symmL _ _ hs_open.uniqueDiffOn hγ_C2 h0s (hγ0.symm ▸ hmem_Q)] at hgeo0
    have hderiv2_c₂ : derivWithin (derivWithin c₂ s) s 0 = deriv (deriv c₂) 0 := by
      rw [derivWithin_of_isOpen hs_open h0s, hderiv1_c₂_ev.deriv_eq]
    have hgeo0' : e_Q.symmL ℝ y (deriv (deriv c₂) 0 + christoffelMap (Module.finBasis ℝ F)
        ((leviCivitaConnection J Q).isCovariantDerivativeOn (s := e_Q.baseSet)) y
        (deriv c₂ 0) (deriv c₂ 0)) = 0 := by
      rw [hγ0] at hgeo0; rwa [hderiv2_c₂, hderiv1_c₂_ev.self_of_nhds] at hgeo0
    rwa [map_add, e_Q.symmL_apply (R := ℝ) hmem_Q (christoffelMap _ _ _ _ _),
      ← covariantDerivative_symm_apply_symm (b := Module.finBasis ℝ F)
        ((leviCivitaConnection J Q).isCovariantDerivativeOn (s := e_Q.baseSet)) hmem_Q
        (deriv c₂ 0) (deriv c₂ 0), he_Q_u] at hgeo0'
  rw [← accelerationWithin_of_mem_nhds _ _ hs_nhds]
  have hacc := accelerationWithin_eq_symmL (leviCivitaConnection (I.prod J) (P × Q)) γ_prod
    hs_open.uniqueDiffOn (contMDiffOn_const.prodMk hγ_C2) h0s (hp₀.symm ▸ hmem_PQ)
  rw [hp₀] at hacc; change tangentSpaceProdEquiv (I := I) (J := J) p₀ _ = _
  rw [hacc, hderiv2_prod, hderiv_prod_ev.self_of_nhds, map_add, hΓ_PQ, map_add,
    tangentSpaceProdEquiv_symmL_trivializationAt hchart_PQ, map_zero,
    hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hh h0P_mdiff hY₂_mdiff,
    ContinuousLinearEquiv.apply_symm_apply]
  have hY₂_y : Y₂ y = u := he_Q_u
  simp only [p₀, hz₀, hY₂_y, Pi.zero_apply, ContinuousLinearMap.map_zero, zero_sub, one_mul,
    zero_div, zero_smul, add_zero, real_inner_self_eq_norm_sq, Prod.mk_add_mk, zero_add, neg_smul]
  exact Prod.ext rfl hΓ_Q

variable (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
  (g_N : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))

/-- **Diagonal ambient second fundamental form of a warped fiber slice.** -/
theorem tangentSpaceProdEquiv_immersionSecondFundamentalFormDiag_warpedFiber
    (x₀ : M) (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) (u : TangentSpace J y) :
    tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
        (immersionSecondFundamentalFormDiag J (I.prod J)
          (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y u) =
      (-(‖u‖ ^ 2 / f x₀) • mfderiv I I ofWithMetric (toWithMetric g_M x₀)
        (mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀)), 0) := by
  let P := WithMetric g_M; let Q := WithMetric (rescaledFiberMetric hf₀ g_N x₀)
  have _ : T2Space P := (WithMetric.homeomorph g_M).symm.t2Space
  have _ : T2Space Q := (WithMetric.homeomorph _).symm.t2Space
  let z₀ : P := toWithMetric g_M x₀; let f_P : P → ℝ := fun z ↦ f z.ofWithMetric
  let f_norm : P → ℝ := fun z ↦ (f x₀)⁻¹ * f_P z
  have hf_P : ContMDiff I 𝓘(ℝ) ∞ f_P := hf.comp WithMetric.contMDiff_ofWithMetric
  have hf_norm : ContMDiff I 𝓘(ℝ) ∞ f_norm := contMDiff_const.mul hf_P
  have hf_norm₀ : ∀ z : P, f_norm z ≠ 0 := fun z ↦
    mul_ne_zero (inv_ne_zero (hf₀ x₀)) (hf₀ z.ofWithMetric)
  let g_norm := (WithMetric.metric g_M).warpedProdTangentSpace f_norm hf_norm hf_norm₀
    (WithMetric.metric (rescaledFiberMetric hf₀ g_N x₀))
  let _ : RiemannianBundle (fun q : P × Q ↦ TangentSpace (I.prod J) q) :=
    ⟨g_norm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (fun q : P × Q ↦ TangentSpace (I.prod J) q) := Bundle.instIsContMDiffRiemannianBundle g_norm
  let _ : IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
      (fun q : P × Q ↦ TangentSpace (I.prod J) q) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hwarp : IsWarpedProduct I J Q f_norm := ⟨fun q v w ↦ by
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle,
      ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]; rfl⟩
  let g_W := g_M.warpedProdTangentSpace f hf hf₀ g_N
  let dΨ : Diffeomorph (I.prod J) (I.prod J) (P × Q) (WithMetric g_W) ∞ :=
    ((WithMetric.diffeomorph g_M ∞).prodCongr
      (WithMetric.diffeomorph (rescaledFiberMetric hf₀ g_N x₀) ∞)).trans
      (WithMetric.diffeomorph g_W ∞).symm
  let ψ_fn : P × Q → WithMetric g_W := fun r ↦ toWithMetric g_W (r.1.ofWithMetric, r.2.ofWithMetric)
  have hdΨ_coe : ⇑dΨ = ψ_fn := funext fun ⟨r₁, r₂⟩ ↦ by simp [dΨ, ψ_fn]
  have hψ_mfd (q : P × Q) (ξ : TangentSpace (I.prod J) q) :
      tangentSpaceProdEquiv (I := I) (J := J) (q.1.ofWithMetric, q.2.ofWithMetric)
        (mfderiv (I.prod J) (I.prod J) ofWithMetric (ψ_fn q)
          (mfderiv (I.prod J) (I.prod J) ψ_fn q ξ)) =
      (mfderiv I I ofWithMetric q.1 (tangentSpaceProdEquiv (I := I) (J := J) q ξ).1,
        mfderiv J J ofWithMetric q.2 (tangentSpaceProdEquiv (I := I) (J := J) q ξ).2) := by
    have h1 := mfderiv_comp_apply q
      (WithMetric.hasMFDerivAt_ofWithMetric (ψ_fn q)).mdifferentiableAt
      (hdΨ_coe ▸ dΨ.mdifferentiable (by simp) q) ξ
    rw [← h1, show ofWithMetric ∘ ψ_fn = Prod.map ofWithMetric ofWithMetric from rfl]
    have hpm := Manifold.mfderiv_prodMap_apply
      (WithMetric.hasMFDerivAt_ofWithMetric q.1).mdifferentiableAt
      (WithMetric.hasMFDerivAt_ofWithMetric q.2).mdifferentiableAt
      (tangentSpaceProdEquiv (I := I) (J := J) q ξ)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hpm
    exact (congrArg (tangentSpaceProdEquiv (I := I) (J := J) (q.1.ofWithMetric, q.2.ofWithMetric))
      hpm).trans (ContinuousLinearEquiv.apply_symm_apply _ _)
  let Ψ : RiemannianIsometry (I.prod J) (I.prod J) (P × Q) (WithMetric g_W) :=
    { toDiffeomorph := dΨ
      inner_mfderiv' := fun q v w ↦ by
        rw [hdΨ_coe, WithMetric.inner_def, hwarp.inner_eq, WithMetric.inner_def q.1,
          WithMetric.inner_def q.2, rescaledFiberMetric_inner]
        let mfd_ψ := fun ξ ↦
          mfderiv (I.prod J) (I.prod J) ofWithMetric (ψ_fn q)
            (mfderiv (I.prod J) (I.prod J) ψ_fn q ξ)
        have hW := g_M.warpedProdTangentSpace_inner f hf hf₀ g_N
          (q.1.ofWithMetric, q.2.ofWithMetric) (mfd_ψ v) (mfd_ψ w)
        rw [hψ_mfd q v, hψ_mfd q w] at hW
        change g_W.inner (q.1.ofWithMetric, q.2.ofWithMetric) _ _ = _
        rw [hW]; dsimp only [f_norm, f_P]; field_simp [hf₀ x₀] }
  let ι_norm : Q → P × Q := fun w ↦ (z₀, w)
  have hcomp_emb : Ψ ∘ ι_norm = warpedFiberEmbedding g_M f hf hf₀ g_N x₀ := funext fun w ↦ by
    change dΨ (z₀, w) = _; rw [hdΨ_coe]; rfl
  have hacc_norm := tangentSpaceProdEquiv_acceleration_warpedProd_fiber I J hwarp
    (hf_norm.mdifferentiableAt (by simp)) (inv_mul_cancel₀ (hf₀ x₀)) y u
  have hII_norm : immersionSecondFundamentalFormDiag J (I.prod J) ι_norm y u =
      acceleration (leviCivitaConnection (I.prod J) (P × Q))
        (ι_norm ∘ maximalGeodesic J Q y u) 0 := by
    rw [immersionSecondFundamentalFormDiag_def]
    let a : TangentSpace (I.prod J) (ι_norm y) :=
      acceleration (leviCivitaConnection (I.prod J) (P × Q)) (ι_norm ∘ maximalGeodesic J Q y u) 0
    change (LinearMap.range (mfderiv J (I.prod J) ι_norm y).toLinearMap)ᗮ.starProjection a = a
    rw [Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩; rw [hwarp.inner_eq, ContinuousLinearMap.coe_coe]
    have hmfd : tangentSpaceProdEquiv (I := I) (J := J) (z₀, y)
        (mfderiv J (I.prod J) ι_norm y v) = (0, v) := by
      have h := DFunLike.congr_fun
        (mfderiv_prodMk (mdifferentiableAt_const (I := J) (I' := I) (c := z₀))
          (mdifferentiableAt_id (I := J))) v
      rw [mfderiv_const, mfderiv_id] at h; rw [tangentSpaceProdEquiv_apply]; exact h
    let e_zy := tangentSpaceProdEquiv (I := I) (J := J) (z₀, y)
    let acc_u := acceleration (leviCivitaConnection (I.prod J) (P × Q))
      (fun t ↦ (z₀, maximalGeodesic J Q y u t)) 0
    change inner ℝ (e_zy (mfderiv J (I.prod J) ι_norm y v)).1 (e_zy acc_u).1 +
      f_norm z₀ ^ 2 * inner ℝ (e_zy (mfderiv J (I.prod J) ι_norm y v)).2 (e_zy acc_u).2 = 0
    rw [hmfd, hacc_norm, inner_zero_left, inner_zero_right, mul_zero, add_zero]
  have hgrad_norm : mgradient I f_norm z₀ = (f x₀)⁻¹ • mgradient I f_P z₀ := by
    apply ext_inner_right ℝ; intro v
    rw [inner_mgradient, inner_smul_left, RCLike.conj_to_real, inner_mgradient]
    have hd : mvfderiv I f_norm z₀ = (f x₀)⁻¹ • mvfderiv I f_P z₀ :=
      ((((hf_P z₀).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul
        (f x₀)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).mfderiv
    rw [hd, smul_apply, smul_eq_mul]
  have hcomp_imm := immersionSecondFundamentalFormDiag_comp_isometry J (I.prod J) (I.prod J)
    Ψ.isLocalRiemannianIsometry (f := ι_norm) ((contMDiff_const (c := z₀)).prodMk contMDiff_id) y u
  change _ = mfderiv (I.prod J) (I.prod J) (⇑Ψ) (ι_norm y)
    (immersionSecondFundamentalFormDiag J (I.prod J) ι_norm y u) at hcomp_imm
  rw [← hcomp_emb, hcomp_imm, hII_norm, show (⇑Ψ : P × Q → WithMetric g_W) = ψ_fn from hdΨ_coe]
  let acc₀ := acceleration (leviCivitaConnection (I.prod J) (P × Q))
    (ι_norm ∘ maximalGeodesic J Q y u) 0
  have h0 := hψ_mfd (z₀, y) acc₀
  rw [WithMetric.mfderiv_ofWithMetric_apply] at h0
  exact h0.trans (by
    let e_zy := tangentSpaceProdEquiv (I := I) (J := J) (z₀, y)
    let acc_u := acceleration (leviCivitaConnection (I.prod J) (P × Q))
      (fun t ↦ (z₀, maximalGeodesic J Q y u t)) 0
    change (mfderiv I I ofWithMetric z₀ (e_zy acc_u).1,
      mfderiv J J ofWithMetric y (e_zy acc_u).2) = _
    rw [hacc_norm, hgrad_norm, map_smul, map_smul, map_zero, smul_smul]
    exact Prod.ext (congrArg (· • _) (by ring)) rfl)

/-- **Ambient mean curvature vector of a warped fiber slice.** -/
theorem tangentSpaceProdEquiv_immersionMeanCurvature_warpedFiber
    (x₀ : M) (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
        (immersionMeanCurvature J (I.prod J) (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y) =
      (-((Module.finrank ℝ F : ℝ) / f x₀) • mfderiv I I ofWithMetric (toWithMetric g_M x₀)
        (mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀)), 0) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace J y)
  let eL := tangentSpaceProdEquiv (I := I) (J := J) (x₀, y.ofWithMetric)
  let grad₀ : TangentSpace I x₀ := mfderiv I I ofWithMetric (toWithMetric g_M x₀)
    (mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀))
  have hsum : eL (immersionMeanCurvature J (I.prod J)
        (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y) =
      ∑ i, eL (immersionSecondFundamentalFormDiag J (I.prod J)
        (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y (b i)) := by
    rw [immersionMeanCurvature_def]; exact map_sum eL _ Finset.univ
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace J y))) :
      eL (immersionSecondFundamentalFormDiag J (I.prod J)
          (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y (b i)) =
        (-(1 / f x₀) • grad₀, (0 : TangentSpace J y.ofWithMetric)) := by
    have hII := tangentSpaceProdEquiv_immersionSecondFundamentalFormDiag_warpedFiber
      g_M f hf hf₀ g_N x₀ y (b i)
    rw [b.orthonormal.1 i, one_pow] at hII; exact hII
  refine hsum.trans ((Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hfin : Module.finrank ℝ (TangentSpace J y) = Module.finrank ℝ F := rfl
  rw [hfin, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_mk, smul_zero, smul_smul]
  exact Prod.ext (congrArg (fun c : ℝ ↦ c • grad₀) (by ring)) rfl

end SecondFundamentalForm

/-! ### 3. Domain local-isometry invariance and sharp minimality `iff` -/

section DomainLocalIsometry

private theorem sum_bilin_orthonormalBasis_eq
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  classical
  have hexp (i : ι₁) : B (b₁ i) (b₁ i) =
      ∑ j : ι₂, ∑ l : ι₂, (inner ℝ (b₁ i) (b₂ j) * inner ℝ (b₁ i) (b₂ l)) • B (b₂ j) (b₂ l) := by
    have hrepr : b₁ i = ∑ j : ι₂, inner ℝ (b₁ i) (b₂ j) • b₂ j := by
      simpa only [real_inner_comm (b₂ _) (b₁ i)] using (b₂.sum_repr' (b₁ i)).symm
    conv_lhs => rw [hrepr]
    rw [show B (∑ j : ι₂, inner ℝ (b₁ i) (b₂ j) • b₂ j) =
        ∑ j : ι₂, inner ℝ (b₁ i) (b₂ j) • B (b₂ j) by simp [map_sum, map_smul], LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_smul]
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner (l : ι₂) :
      ∑ i : ι₁, inner ℝ (b₁ i) (b₂ j) * inner ℝ (b₁ i) (b₂ l) = if j = l then 1 else 0 := by
    rw [show ∑ i : ι₁, inner ℝ (b₁ i) (b₂ j) * inner ℝ (b₁ i) (b₂ l) =
        ∑ i : ι₁, inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₁ i) (b₂ l) from
        Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b₁ i) (b₂ j)],
      b₁.sum_inner_mul_inner (b₂ j) (b₂ l), orthonormal_iff_ite.mp b₂.orthonormal j l]
  simp_rw [← Finset.sum_smul, hinner]; simp

private theorem exists_bilinear_immersionSecondFundamentalFormDiag
    {E_Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    {H_Y : Type*} [TopologicalSpace H_Y] (I_Y : ModelWithCorners ℝ E_Y H_Y) [I_Y.Boundaryless]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H_Y Y] [T2Space Y] [IsManifold I_Y ∞ Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
    [IsContMDiffRiemannianBundle I_Y ∞ E_Y (fun y : Y ↦ TangentSpace I_Y y)]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
    [RiemannianBundle (fun z : M ↦ TangentSpace I_M z)]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun z : M ↦ TangentSpace I_M z)]
    {φ : Y → M} (hφ : ContMDiff I_Y I_M 2 φ) (y : Y) :
    ∃ B : TangentSpace I_Y y →ₗ[ℝ] TangentSpace I_Y y →ₗ[ℝ] TangentSpace I_M (φ y),
      ∀ u : TangentSpace I_Y y, immersionSecondFundamentalFormDiag I_Y I_M φ y u = B u u := by
  let cY := extChartAt I_Y y; let cM := extChartAt I_M (φ y)
  let F : E_Y → E_M := writtenInExtChartAt I_Y I_M y φ
  have hF_C2 : ContDiffAt ℝ 2 F (cY y) := by
    have h2 := (contMDiffWithinAt_iff.mp ((hφ y).contMDiffWithinAt (s := univ))).2
    simp only [preimage_univ, inter_univ, I_Y.range_eq_univ] at h2
    exact h2.contDiffAt (univ_mem' fun _ ↦ trivial)
  let D1F := fderiv ℝ F (cY y); let D2F := fderiv ℝ (fderiv ℝ F) (cY y)
  let Γ_Y := christoffelMap (Module.finBasis ℝ E_Y)
    ((leviCivitaConnection I_Y Y).isCovariantDerivativeOn
      (s := (trivializationAt E_Y (TangentSpace I_Y) y).baseSet)) y
  let Γ_M := christoffelMap (Module.finBasis ℝ E_M)
    ((leviCivitaConnection I_M M).isCovariantDerivativeOn
      (s := (trivializationAt E_M (TangentSpace I_M) (φ y)).baseSet)) (φ y)
  let outL : E_M →L[ℝ] TangentSpace I_M (φ y) :=
    (LinearMap.range (mfderiv I_Y I_M φ y).toLinearMap)ᗮ.starProjection.comp
      ((trivializationAt E_M (TangentSpace I_M) (φ y)).symmL ℝ (φ y))
  let mkBilin (L : E_Y →L[ℝ] E_Y →L[ℝ] E_M) : E_Y →ₗ[ℝ] E_Y →ₗ[ℝ] TangentSpace I_M (φ y) :=
    LinearMap.mk₂ ℝ (fun (u v : E_Y) ↦ outL (L u v))
      (fun u₁ u₂ v ↦ by rw [L.map_add, add_apply, outL.map_add])
      (fun c u v ↦ by rw [L.map_smul, smul_apply, outL.map_smul])
      (fun u v₁ v₂ ↦ by rw [(L u).map_add, outL.map_add])
      (fun c u v ↦ by rw [(L u).map_smul, outL.map_smul])
  refine ⟨show TangentSpace I_Y y →ₗ[ℝ] TangentSpace I_Y y →ₗ[ℝ] TangentSpace I_M (φ y) from
    mkBilin D2F - mkBilin ((ContinuousLinearMap.compL ℝ E_Y E_Y E_M D1F).comp Γ_Y) +
      mkBilin ((Γ_M.comp D1F).flip.comp D1F).flip, fun u ↦ ?_⟩
  set γ := maximalGeodesic I_Y Y y u; set s := geodesicInterval I_Y Y y u
  have hs_open : IsOpen s := isOpen_geodesicInterval
  have h0s : (0 : ℝ) ∈ s := zero_mem_geodesicInterval
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds h0s
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I_Y) (M := Y) y u
  have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I_Y 2 γ s := hgeo.isGeodesicCurveOn.contMDiffOn
  have hγ0 : γ 0 = y := maximalGeodesic_zero y u
  have hvel_model : (curveVelocityWithin I_Y γ s 0 : E_Y) = (u : E_Y) := by
    have hc (q : Y) (hq : γ 0 = q) :
        (cast (congrArg (TangentSpace I_Y) hq) (curveVelocityWithin I_Y γ s 0) : E_Y) =
          (curveVelocityWithin I_Y γ s 0 : E_Y) := by cases hq; rfl
    exact (hc y hγ0).symm.trans (congrArg (fun v : TangentSpace I_Y y ↦ (v : E_Y)) hgeo.velocity_eq)
  let u_coord : ℝ → E_Y := cY ∘ γ
  have hu_C2At : ContDiffAt ℝ 2 u_coord 0 := contMDiffAt_iff_contDiffAt.mp <|
    (show ContMDiffAt I_Y 𝓘(ℝ, E_Y) 2 cY (γ 0) by
      rw [hγ0]; exact contMDiffOn_extChartAt.contMDiffAt (chart_source_mem_nhds H_Y y)).comp 0
      (hγ_C2.contMDiffAt hs_nhds)
  obtain ⟨hu_diff_ev, hu'_diff0⟩ := contDiffAt_two_deriv_info hu_C2At
  have hu0 : u_coord 0 = cY y := by simp [u_coord, hγ0]
  have hu'0 : deriv u_coord 0 = (u : E_Y) := by
    rw [← derivWithin_of_isOpen hs_open h0s]
    have hd := derivWithin_extChartAt_comp_curve
      (hgeo.isGeodesicCurveOn.mdifferentiableOn 0 h0s) (hs_open.uniqueDiffOn 0 h0s)
    rw [show extChartAt I_Y (γ 0) ∘ γ = u_coord by dsimp [u_coord, cY]; rw [hγ0]] at hd
    exact hd.trans hvel_model
  have hu''0 : deriv (deriv u_coord) 0 = -Γ_Y u u := by
    have hacc0 := hgeo.isGeodesicCurveOn.accelerationWithin_eq_zero 0 h0s
    let eY := trivializationAt E_Y (TangentSpace I_Y) y
    have hy_mem : y ∈ eY.baseSet := mem_baseSet_trivializationAt E_Y _ y
    rw [accelerationWithin_eq_symmL _ _ hs_open.uniqueDiffOn hγ_C2 h0s (hγ0.symm ▸ hy_mem)] at hacc0
    have hu_ev : derivWithin u_coord s =ᶠ[𝓝 (0 : ℝ)] deriv u_coord :=
      Filter.eventually_of_mem hs_nhds fun _ ht ↦ derivWithin_of_isOpen hs_open ht
    have h2 : derivWithin (derivWithin u_coord s) s 0 = deriv (deriv u_coord) 0 := by
      rw [derivWithin_of_isOpen hs_open h0s, hu_ev.deriv_eq]
    refine eq_neg_of_add_eq_zero_left ((eY.linearEquivAt ℝ y hy_mem).symm.injective ?_)
    rw [map_zero, eY.linearEquivAt_symm_apply y hy_mem, ← eY.symmL_apply (R := ℝ) hy_mem]
    rw [hγ0] at hacc0; rwa [h2, derivWithin_of_isOpen hs_open h0s, hu'0] at hacc0
  let w_coord : ℝ → E_M := cM ∘ (φ ∘ γ)
  have hw_eq : w_coord =ᶠ[𝓝 (0 : ℝ)] F ∘ u_coord := by
    filter_upwards [(hγ_C2.continuousOn.continuousAt hs_nhds).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I_Y) y).mem_nhds
        (hγ0.symm ▸ mem_extChartAt_source (I := I_Y) y))] with t ht
    simp only [w_coord, F, u_coord, writtenInExtChartAt, Function.comp_apply, cY, cM]
    rw [(extChartAt I_Y y).left_inv ht]
  obtain ⟨U_F, hF_Ut, hF_C2_on⟩ := hF_C2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hV_sub, hV_open, hyV⟩ := _root_.mem_nhds_iff.mp hF_Ut
  have hF_diff_ev : ∀ᶠ z in 𝓝 (cY y), DifferentiableAt ℝ F z :=
    Filter.eventually_of_mem (hV_open.mem_nhds hyV) fun z hz ↦
      ((hF_C2_on.mono hV_sub).differentiableOn two_ne_zero).differentiableAt (hV_open.mem_nhds hz)
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) (cY y) :=
    (hF_C2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw'_ev : deriv w_coord =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ F (u_coord t) (deriv u_coord t) := by
    refine hw_eq.deriv.trans ?_
    filter_upwards [hu_diff_ev, (hu0 ▸ hu_diff_ev.self_of_nhds.continuousAt :
      Tendsto u_coord (𝓝 0) (𝓝 (cY y))).eventually hF_diff_ev] with t hut hFt
    exact (hFt.hasFDerivAt.comp_hasDerivAt t hut.hasDerivAt).deriv
  have hw'0 : deriv w_coord 0 = D1F u := by
    rw [hw'_ev.self_of_nhds]; dsimp only [D1F]; rw [hu0, hu'0]
  have hw''0 : deriv (deriv w_coord) 0 = D2F u u - D1F (Γ_Y u u) := by
    have hF'_at : HasFDerivAt (fderiv ℝ F) D2F (u_coord 0) := hu0.symm ▸ hF'_diff.hasFDerivAt
    have hd1 : HasDerivAt (fun t ↦ fderiv ℝ F (u_coord t)) (D2F (deriv u_coord 0)) 0 :=
      hF'_at.comp_hasDerivAt 0 hu_diff_ev.self_of_nhds.hasDerivAt
    rw [hw'_ev.deriv_eq, (hd1.clm_apply hu'_diff0.hasDerivAt).deriv,
      show fderiv ℝ F (u_coord 0) = D1F by rw [hu0], hu'0, hu''0, map_neg, sub_eq_add_neg]
  rw [immersionSecondFundamentalFormDiag_def, ← accelerationWithin_of_mem_nhds _ _ hs_nhds]
  have h0_eq : (φ ∘ γ) 0 = φ y := congrArg φ hγ0
  have haccM := accelerationWithin_eq_symmL (leviCivitaConnection I_M M) (φ ∘ γ)
    hs_open.uniqueDiffOn (hφ.comp_contMDiffOn hγ_C2) h0s
    (h0_eq.symm ▸ mem_baseSet_trivializationAt E_M (TangentSpace I_M) (φ y))
  have hw_ev : derivWithin w_coord s =ᶠ[𝓝 (0 : ℝ)] deriv w_coord :=
    Filter.eventually_of_mem hs_nhds fun _ ht ↦ derivWithin_of_isOpen hs_open ht
  have hw2_within : derivWithin (derivWithin w_coord s) s 0 = deriv (deriv w_coord) 0 := by
    rw [derivWithin_of_isOpen hs_open h0s, hw_ev.deriv_eq]
  rw [h0_eq] at haccM
  change (LinearMap.range (mfderiv I_Y I_M φ y).toLinearMap)ᗮ.starProjection
      (accelerationWithin (leviCivitaConnection I_M M) (φ ∘ γ) s 0) =
    outL (D2F u u) - outL (D1F (Γ_Y u u)) + outL (Γ_M (D1F u) (D1F u))
  rw [haccM, hw2_within, derivWithin_of_isOpen hs_open h0s, hw''0, hw'0]
  change outL (D2F u u - D1F (Γ_Y u u) + Γ_M (D1F u) (D1F u)) = _; rw [map_add, map_sub]

private theorem acceleration_congr_of_eventuallyEq
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 1 M]
    [ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M]
    (cov : CovariantDerivative I_M E_M (fun z : M ↦ TangentSpace I_M z))
    {c₁ c₂ : ℝ → M} (heq : c₁ =ᶠ[𝓝 (0 : ℝ)] c₂) (h0 : c₁ 0 = c₂ 0) :
    h0 ▸ acceleration cov c₁ 0 = acceleration cov c₂ 0 := by
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.mem_nhds_iff.mp heq
  have hsec : sectionCoord ℝ (F := E_M) c₁ (curveVelocity I_M c₁) (c₂ 0) =ᶠ[𝓝 (0 : ℝ)]
      sectionCoord ℝ (F := E_M) c₂ (curveVelocity I_M c₂) (c₂ 0) := by
    filter_upwards [hU_open.mem_nhds h0U] with t ht
    have ht_eq : c₁ =ᶠ[𝓝 t] c₂ := Filter.eventually_of_mem (hU_open.mem_nhds ht) hU_sub
    have hpt (q : M) (hq : c₁ t = q) (v : TangentSpace I_M (c₁ t))
        (w : TangentSpace I_M q) (hvw : (v : E_M) = (w : E_M)) :
        (trivializationAt E_M (TangentSpace I_M) (c₂ 0)).continuousLinearMapAt ℝ (c₁ t) v =
        (trivializationAt E_M (TangentSpace I_M) (c₂ 0)).continuousLinearMapAt ℝ q w := by
      cases hq; have : v = w := hvw; rw [this]
    simpa only [sectionCoord_apply] using
      hpt (c₂ t) (hU_sub ht) _ _ (ht_eq.curveVelocity_eq (I := I_M))
  have hchart : extChartAt I_M (c₂ 0) ∘ c₁ =ᶠ[𝓝 (0 : ℝ)] extChartAt I_M (c₂ 0) ∘ c₂ :=
    heq.fun_comp (extChartAt I_M (c₂ 0))
  have hrec (q : M) (hq : c₁ 0 = q) : hq ▸ acceleration cov c₁ 0 =
      (trivializationAt E_M (TangentSpace I_M) q).symmL ℝ q
        (deriv (sectionCoord ℝ (F := E_M) c₁ (curveVelocity I_M c₁) q) 0 +
          christoffelMap (Module.finBasis ℝ E_M) (cov.isCovariantDerivativeOn
            (s := (trivializationAt E_M (TangentSpace I_M) q).baseSet)) q
            (sectionCoord ℝ (F := E_M) c₁ (curveVelocity I_M c₁) q 0)
            (deriv (extChartAt I_M q ∘ c₁) 0)) := by
    cases hq; rw [acceleration_def, alongCurve_apply, alongCurveInChartWithin_apply]
    simp only [derivWithin_univ]
  rw [hrec (c₂ 0) h0, acceleration_def, alongCurve_apply, alongCurveInChartWithin_apply]
  simp only [derivWithin_univ, hsec.deriv_eq, hchart.deriv_eq, hsec.self_of_nhds]

variable {E_X : Type*} [NormedAddCommGroup E_X] [NormedSpace ℝ E_X] [FiniteDimensional ℝ E_X]
  {H_X : Type*} [TopologicalSpace H_X] (I_X : ModelWithCorners ℝ E_X H_X) [I_X.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H_X X] [T2Space X] [IsManifold I_X ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I_X x)]
  [IsContMDiffRiemannianBundle I_X ∞ E_X (fun x : X ↦ TangentSpace I_X x)]
  {E_Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  {H_Y : Type*} [TopologicalSpace H_Y] (I_Y : ModelWithCorners ℝ E_Y H_Y) [I_Y.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H_Y Y] [T2Space Y] [IsManifold I_Y ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
  [IsContMDiffRiemannianBundle I_Y ∞ E_Y (fun y : Y ↦ TangentSpace I_Y y)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
  [RiemannianBundle (fun z : M ↦ TangentSpace I_M z)]
  [IsContMDiffRiemannianBundle I_M 1 E_M (fun z : M ↦ TangentSpace I_M z)]

/-- **Domain local-isometry invariance of the diagonal second fundamental form.** -/
theorem immersionSecondFundamentalFormDiag_comp_domain_localIsometry
    {α : X → Y} (hα : IsLocalRiemannianIsometry I_X I_Y α)
    (φ : Y → M) (z : X) (u : TangentSpace I_X z) :
    immersionSecondFundamentalFormDiag I_X I_M (φ ∘ α) z u =
      immersionSecondFundamentalFormDiag I_Y I_M φ (α z) (mfderiv I_X I_Y α z u) := by
  have _ : IsContMDiffRiemannianBundle I_X 1 E_X (fun x : X ↦ TangentSpace I_X x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have _ : IsContMDiffRiemannianBundle I_Y 1 E_Y (fun y : Y ↦ TangentSpace I_Y y) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  obtain ⟨a₁, b₁, _, h0₁, γ₁, hγ₁⟩ := exists_geodesicCurveOnFrom_Ioo (I := I_X) (M := X) z u
  obtain ⟨a₂, b₂, _, h0₂, γ₂, hγ₂⟩ :=
    exists_geodesicCurveOnFrom_Ioo (I := I_Y) (M := Y) (α z) (mfderiv I_X I_Y α z u)
  have hαγ₁ : IsGeodesicCurveOnFrom I_Y (α ∘ γ₁) (Ioo a₁ b₁) (α z) (mfderiv I_X I_Y α z u) := by
    refine ⟨TauCeti.IsLocalRiemannianIsometry.isGeodesicCurveOn_comp hα hγ₁.isGeodesicCurveOn,
      h0₁, ?_⟩
    have hlift := tangentMap_curveVelocityLiftWithin (hα.mdifferentiableAt (γ₁ 0))
      (hγ₁.isGeodesicCurveOn.mdifferentiableOn 0 h0₁)
      ((uniqueDiffOn_Ioo a₁ b₁) 0 h0₁).uniqueMDiffWithinAt
    calc TotalSpace.mk' E_Y ((α ∘ γ₁) 0) (curveVelocityWithin I_Y (α ∘ γ₁) (Ioo a₁ b₁) 0)
        = curveVelocityLiftWithin I_Y (α ∘ γ₁) (Ioo a₁ b₁) 0 :=
          (curveVelocityLiftWithin_apply _ _ 0).symm
      _ = tangentMap I_X I_Y α (curveVelocityLiftWithin I_X γ₁ (Ioo a₁ b₁) 0) := hlift.symm
      _ = tangentMap I_X I_Y α (TotalSpace.mk' E_X z u) := by
          simpa only [curveVelocityLiftWithin_apply] using
            congrArg (tangentMap I_X I_Y α) hγ₁.initial_eq
      _ = TotalSpace.mk' E_Y (α z) (mfderiv I_X I_Y α z u) :=
          TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
  have heq_curves : (φ ∘ α) ∘ maximalGeodesic I_X X z u =ᶠ[𝓝 (0 : ℝ)]
      φ ∘ maximalGeodesic I_Y Y (α z) (mfderiv I_X I_Y α z u) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨max_lt h0₁.1 h0₂.1, lt_min h0₁.2 h0₂.2⟩] with t ht
    change φ (α (maximalGeodesic I_X X z u t)) =
      φ (maximalGeodesic I_Y Y (α z) (mfderiv I_X I_Y α z u) t)
    rw [hγ₁.eqOn_maximalGeodesic ⟨(le_max_left a₁ a₂).trans_lt ht.1, (lt_min_iff.mp ht.2).1⟩,
      ← Function.comp_apply (f := α), hαγ₁.eqOn_of_inter hγ₂ ht,
      hγ₂.eqOn_maximalGeodesic ⟨(le_max_right a₁ a₂).trans_lt ht.1, (lt_min_iff.mp ht.2).2⟩]
  have h0_left : ((φ ∘ α) ∘ maximalGeodesic I_X X z u) 0 = φ (α z) := by
    change φ (α (maximalGeodesic I_X X z u 0)) = φ (α z); rw [maximalGeodesic_zero]
  have h0_right : (φ ∘ maximalGeodesic I_Y Y (α z) (mfderiv I_X I_Y α z u)) 0 = φ (α z) := by
    change φ (maximalGeodesic I_Y Y (α z) (mfderiv I_X I_Y α z u) 0) = φ (α z)
    rw [maximalGeodesic_zero]
  have hacc_raw := acceleration_congr_of_eventuallyEq I_M (leviCivitaConnection I_M M) heq_curves
    (h0_left.trans h0_right.symm)
  obtain ⟨_, he_inv⟩ := hα.isInvertible_mfderiv z
  have hrange : LinearMap.range (mfderiv I_X I_M (φ ∘ α) z).toLinearMap =
      LinearMap.range (mfderiv I_Y I_M φ (α z)).toLinearMap :=
    (TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hα.contMDiff.contMDiffOn isOpen_univ (mem_univ z)
      BoundarylessManifold.isInteriorPoint (by simp) he_inv).range_mfderiv_comp (by simp)
  rw [immersionSecondFundamentalFormDiag_def, immersionSecondFundamentalFormDiag_def]
  have htrans (p₁ p₂ : M) (hp₁ : p₁ = φ (α z)) (hp₂ : p₂ = φ (α z))
      (v₁ : TangentSpace I_M p₁) (v₂ : TangentSpace I_M p₂)
      (K₁ K₂ : Submodule ℝ (TangentSpace I_M (φ (α z))))
      (hK : K₁ = K₂) (hv : (hp₁.trans hp₂.symm) ▸ v₁ = v₂) :
      K₁ᗮ.starProjection (hp₁ ▸ v₁) = K₂ᗮ.starProjection (hp₂ ▸ v₂) := by
    cases hp₁; cases hp₂; cases hK; rw [hv]
  have hstep := htrans _ _ h0_left h0_right _ _ _ _ hrange hacc_raw
  have hcast (p : M) (hp : p = φ (α z)) (K : Submodule ℝ (TangentSpace I_M (φ (α z))))
      (v : TangentSpace I_M p) :
      Kᗮ.starProjection (hp ▸ v) = Kᗮ.starProjection (v : TangentSpace I_M (φ (α z))) := by
    cases hp; rfl
  rwa [hcast _ h0_left, hcast _ h0_right] at hstep

/-- **Domain local-isometry invariance of the ambient mean curvature vector.** -/
theorem immersionMeanCurvature_comp_domain_localIsometry
    {α : X → Y} (hα : IsLocalRiemannianIsometry I_X I_Y α)
    {φ : Y → M} (hφ : ContMDiff I_Y I_M 2 φ) (z : X) :
    immersionMeanCurvature I_X I_M (φ ∘ α) z = immersionMeanCurvature I_Y I_M φ (α z) := by
  obtain ⟨e, he⟩ := hα.exists_linearIsometryEquiv_eq_mfderiv z
  obtain ⟨B, hB⟩ := exists_bilinear_immersionSecondFundamentalFormDiag I_Y I_M hφ (α z)
  let bX := stdOrthonormalBasis ℝ (TangentSpace I_X z)
  let bY := stdOrthonormalBasis ℝ (TangentSpace I_Y (α z))
  rw [immersionMeanCurvature_def, immersionMeanCurvature_def,
    show ∑ i, immersionSecondFundamentalFormDiag I_X I_M (φ ∘ α) z (bX i) =
      ∑ i, B ((bX.map e) i) ((bX.map e) i) from Finset.sum_congr rfl fun i _ ↦ by
      rw [immersionSecondFundamentalFormDiag_comp_domain_localIsometry I_X I_Y I_M hα φ z (bX i),
        ← he (bX i), hB, OrthonormalBasis.map_apply],
    Finset.sum_congr rfl fun j _ ↦ hB (bY j)]
  exact sum_bilin_orthonormalBasis_eq B (bX.map e) bY

end DomainLocalIsometry

section MinimalityIff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {k : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [CompactSpace N] [Nonempty N]
  (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
  (g_N : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
    (fun y : N ↦ TangentSpace (𝓡 k) y))

omit [T2Space M] [T2Space N] [CompactSpace N] [Nonempty N] in
private theorem exists_localIsometry_factorization_warpedFiberSlice
    {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
    [RiemannianBundle (fun z : X ↦ TangentSpace (𝓡 k) z)]
    (x₀ : M) {φ : X → WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N)}
    (hφ : IsIsometricEmbedding (𝓡 k) (I.prod (𝓡 k)) ∞ φ)
    (hrange : range φ =
      toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀) :
    ∃ α : X → WithMetric (rescaledFiberMetric hf₀ g_N x₀),
      IsLocalRiemannianIsometry (𝓡 k) (𝓡 k) α ∧
        warpedFiberEmbedding g_M f hf hf₀ g_N x₀ ∘ α = φ := by
  let α : X → WithMetric (rescaledFiberMetric hf₀ g_N x₀) :=
    fun z ↦ toWithMetric (rescaledFiberMetric hf₀ g_N x₀) (φ z).ofWithMetric.2
  have hfac : warpedFiberEmbedding g_M f hf hf₀ g_N x₀ ∘ α = φ := funext fun z ↦ by
    rcases hrange ▸ mem_range_self z with ⟨⟨x, y⟩, hx, hφz⟩
    cases mem_warpedFiberSlice_iff.mp hx
    exact WithMetric.ofWithMetric_injective (by rw [Function.comp_apply,
      ofWithMetric_warpedFiberEmbedding, WithMetric.ofWithMetric_toWithMetric, ← hφz,
      WithMetric.ofWithMetric_toWithMetric])
  have hα_cmd : ContMDiff (𝓡 k) (𝓡 k) ∞ α := WithMetric.contMDiff_toWithMetric.comp
    (contMDiff_snd.comp (WithMetric.contMDiff_ofWithMetric.comp hφ.contMDiff))
  have hι_iso := isIsometricEmbedding_warpedFiberEmbedding g_M f hf hf₀ g_N x₀
  have hα_inner (z : X) (v w : TangentSpace (𝓡 k) z) :
      inner ℝ (mfderiv (𝓡 k) (𝓡 k) α z v) (mfderiv (𝓡 k) (𝓡 k) α z w) = inner ℝ v w := by
    have h1 : inner ℝ (mfderiv (𝓡 k) (I.prod (𝓡 k))
          (warpedFiberEmbedding g_M f hf hf₀ g_N x₀ ∘ α) z v)
        (mfderiv (𝓡 k) (I.prod (𝓡 k))
          (warpedFiberEmbedding g_M f hf hf₀ g_N x₀ ∘ α) z w) = inner ℝ v w := by
      rw [hfac]; exact hφ.inner_mfderiv z v w
    rwa [mfderiv_comp_apply z (hι_iso.contMDiff.mdifferentiableAt (by simp))
        (hα_cmd.mdifferentiableAt (by simp)) v,
      mfderiv_comp_apply z (hι_iso.contMDiff.mdifferentiableAt (by simp))
        (hα_cmd.mdifferentiableAt (by simp)) w, hι_iso.inner_mfderiv (α z)] at h1
  have hα_inv (z : X) : (mfderiv (𝓡 k) (𝓡 k) α z).IsInvertible := by
    have hinj : Injective (mfderiv (𝓡 k) (𝓡 k) α z).toLinearMap := fun v w hvw ↦
      sub_eq_zero.mp <| norm_eq_zero.mp <| by
        rw [norm_eq_sqrt_real_inner, ← hα_inner z (v - w) (v - w), ← ContinuousLinearMap.coe_coe,
          map_sub]
        change Real.sqrt (inner ℝ ((mfderiv (𝓡 k) (𝓡 k) α z).toLinearMap v -
            (mfderiv (𝓡 k) (𝓡 k) α z).toLinearMap w) _) = 0
        rw [hvw, sub_self, inner_zero_left, Real.sqrt_zero]
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 k) z) =
        Module.finrank ℝ (TangentSpace (𝓡 k) (α z)) := rfl
    exact ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun w ↦ LinearMap.linearEquivOfInjective_apply hinj hdim w⟩
  exact ⟨α, ⟨hα_cmd, hα_inv, hα_inner⟩, hfac⟩

omit [I.Boundaryless] [CompactSpace N] [Nonempty N] in
private theorem immersionMeanCurvature_warpedFiberEmbedding_eq_zero_of_mgradient_eq_zero
    {x₀ : M}
    (hgrad : mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀) = 0)
    (y : WithMetric (rescaledFiberMetric hf₀ g_N x₀)) :
    immersionMeanCurvature (𝓡 k) (I.prod (𝓡 k))
      (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y = 0 := by
  let eL := tangentSpaceProdEquiv (I := I) (J := 𝓡 k) (x₀, y.ofWithMetric)
  exact eL.injective (by
    change eL (immersionMeanCurvature (𝓡 k) (I.prod (𝓡 k))
      (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) y) = eL 0
    rw [map_zero]
    exact (tangentSpaceProdEquiv_immersionMeanCurvature_warpedFiber g_M f hf hf₀ g_N x₀ y).trans
      (by rw [hgrad, map_zero, smul_zero]; rfl))

/-- **Sharp closed minimal submanifold criterion for warped fiber slices.** -/
theorem isClosedMinimalSubmanifold_warpedFiberSlice_iff (hk : 1 ≤ k) (x₀ : M) :
    IsClosedMinimalSubmanifold (I.prod (𝓡 k))
        (WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N)) k
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀) ↔
      mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀) = 0 := by
  let g_F := rescaledFiberMetric hf₀ g_N x₀
  have _ : T2Space (WithMetric g_F) := (WithMetric.homeomorph g_F).symm.t2Space
  have _ : Nonempty (WithMetric g_F) := ⟨toWithMetric g_F (Classical.arbitrary N)⟩
  refine ⟨fun hmin ↦ ?_, fun hgrad ↦ isClosedMinimalSubmanifold_of_isIsometricEmbedding
    (X := WithMetric g_F) (isIsometricEmbedding_warpedFiberEmbedding g_M f hf hf₀ g_N x₀)
    (range_warpedFiberEmbedding g_M f hf hf₀ g_N x₀)
    (immersionMeanCurvature_warpedFiberEmbedding_eq_zero_of_mgradient_eq_zero
      g_M f hf hf₀ g_N hgrad)⟩
  rcases isClosedMinimalSubmanifold_iff.mp hmin with
    ⟨X, hTop, hT2, _hComp, ⟨z₀⟩, hChart, hMan, hRiem, hSmooth, φ, hφ, hrange, hH⟩
  obtain ⟨α, hα, hfac⟩ :=
    exists_localIsometry_factorization_warpedFiberSlice g_M f hf hf₀ g_N x₀ hφ hrange
  have hH_slice : immersionMeanCurvature (𝓡 k) (I.prod (𝓡 k))
      (warpedFiberEmbedding g_M f hf hf₀ g_N x₀) (α z₀) = 0 := by
    rw [← immersionMeanCurvature_comp_domain_localIsometry (𝓡 k) (𝓡 k) (I.prod (𝓡 k)) hα
      ((contMDiff_warpedFiberEmbedding g_M f hf hf₀ g_N x₀).of_le (by simp)) z₀, hfac]
    exact hH z₀
  let eL := tangentSpaceProdEquiv (I := I) (J := 𝓡 k) (x₀, (α z₀).ofWithMetric)
  have heq := tangentSpaceProdEquiv_immersionMeanCurvature_warpedFiber g_M f hf hf₀ g_N x₀ (α z₀)
  rw [hH_slice] at heq; change eL 0 = _ at heq; rw [map_zero] at heq
  have hk_ne : (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  have h0 := (smul_eq_zero.mp (congrArg Prod.fst heq).symm).resolve_left
    (neg_ne_zero.mpr (div_ne_zero hk_ne (hf₀ x₀)))
  have hinj := congrArg (mfderiv I I (toWithMetric g_M) x₀) h0
  rwa [WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric, map_zero] at hinj

/-- **Sharp closed connected minimal submanifold criterion for warped fiber slices.** -/
theorem isClosedConnectedMinimalSubmanifold_warpedFiberSlice_iff [ConnectedSpace N]
    (hk : 1 ≤ k) (x₀ : M) :
    IsClosedConnectedMinimalSubmanifold (I.prod (𝓡 k))
        (WithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N)) k
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀) ↔
      mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀) = 0 := by
  let g_F := rescaledFiberMetric hf₀ g_N x₀
  have _ : T2Space (WithMetric g_F) := (WithMetric.homeomorph g_F).symm.t2Space
  have _ : ConnectedSpace (WithMetric g_F) :=
    (WithMetric.homeomorph g_F).symm.connectedSpace_iff.mp inferInstance
  have _ : Nonempty (WithMetric g_F) := ⟨toWithMetric g_F (Classical.arbitrary N)⟩
  exact ⟨fun hS ↦ (isClosedMinimalSubmanifold_warpedFiberSlice_iff g_M f hf hf₀ g_N hk x₀).mp
    hS.isClosedMinimalSubmanifold, fun hgrad ↦
    isClosedConnectedMinimalSubmanifold_of_isIsometricEmbedding (X := WithMetric g_F)
      (isIsometricEmbedding_warpedFiberEmbedding g_M f hf hf₀ g_N x₀)
      (range_warpedFiberEmbedding g_M f hf hf₀ g_N x₀)
      (immersionMeanCurvature_warpedFiberEmbedding_eq_zero_of_mgradient_eq_zero
        g_M f hf hf₀ g_N hgrad)⟩

omit [I.Boundaryless] [T2Space M] [T2Space N] [CompactSpace N] [Nonempty N] in
private theorem symm_image_swappedWarpedProdIsometry_warpedFiberSlice (x₀ : M) :
    (swappedWarpedProdIsometry g_M f hf hf₀ g_N).symm ''
        (toWithMetric (g_M.warpedProdTangentSpace f hf hf₀ g_N) '' warpedFiberSlice N x₀) =
      toWithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N) '' swappedWarpedFiberSlice N x₀ := by
  let Φ := swappedWarpedProdIsometry g_M f hf hf₀ g_N
  rw [← image_swappedWarpedProdIsometry_swappedWarpedFiberSlice g_M f hf hf₀ g_N x₀,
    ← Set.image_comp]
  change (fun z ↦ Φ.symm (Φ z)) '' _ = _; simp

/-- **Sharp closed minimal submanifold criterion for factor-swapped warped fiber slices.** -/
theorem isClosedMinimalSubmanifold_swappedWarpedFiberSlice_iff (hk : 1 ≤ k) (x₀ : M) :
    IsClosedMinimalSubmanifold ((𝓡 k).prod I)
        (WithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N)) k
        (toWithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N) '' swappedWarpedFiberSlice N x₀) ↔
      mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀) = 0 := by
  rw [← isClosedMinimalSubmanifold_warpedFiberSlice_iff g_M f hf hf₀ g_N hk x₀]
  exact ⟨fun h ↦ image_swappedWarpedProdIsometry_swappedWarpedFiberSlice g_M f hf hf₀ g_N x₀ ▸
      h.image_isometry (swappedWarpedProdIsometry g_M f hf hf₀ g_N),
    fun h ↦ symm_image_swappedWarpedProdIsometry_warpedFiberSlice g_M f hf hf₀ g_N x₀ ▸
      h.image_isometry (swappedWarpedProdIsometry g_M f hf hf₀ g_N).symm⟩

/-- **Sharp closed connected minimal submanifold criterion for swapped warped fiber slices.** -/
theorem isClosedConnectedMinimalSubmanifold_swappedWarpedFiberSlice_iff [ConnectedSpace N]
    (hk : 1 ≤ k) (x₀ : M) :
    IsClosedConnectedMinimalSubmanifold ((𝓡 k).prod I)
        (WithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N)) k
        (toWithMetric (swappedWarpedProdMetric g_M f hf hf₀ g_N) '' swappedWarpedFiberSlice N x₀) ↔
      mgradient I (fun z : WithMetric g_M ↦ f z.ofWithMetric) (toWithMetric g_M x₀) = 0 := by
  rw [← isClosedConnectedMinimalSubmanifold_warpedFiberSlice_iff g_M f hf hf₀ g_N hk x₀]
  exact ⟨fun h ↦ image_swappedWarpedProdIsometry_swappedWarpedFiberSlice g_M f hf hf₀ g_N x₀ ▸
      h.image_isometry (swappedWarpedProdIsometry g_M f hf hf₀ g_N),
    fun h ↦ symm_image_swappedWarpedProdIsometry_warpedFiberSlice g_M f hf hf₀ g_N x₀ ▸
      h.image_isometry (swappedWarpedProdIsometry g_M f hf hf₀ g_N).symm⟩

end MinimalityIff
end PaperLib.Geometry.Riemannian
end
