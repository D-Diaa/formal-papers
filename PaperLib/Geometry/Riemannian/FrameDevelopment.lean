/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CurveParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart

/-!
# Horizontal Differential Calculus on the Riemannian Orthonormal Frame Bundle

This module develops smooth test-function calculus, horizontal directional derivatives, and
second-order Bochner horizontal operators on `TauCeti.OrthonormalFrameBundle` over smooth
boundaryless Hausdorff Riemannian manifolds:

1. Local tangent-bundle trivialization coordinates `PaperLib.RiemannianGeometry.frameTrivMap` and
   smoothness `PaperLib.RiemannianGeometry.IsContMDiffFrameBundle` for scalar functions on
   $\mathcal{O}(M)$.
2. Global smooth cutoff geodesic lifts `PaperLib.RiemannianGeometry.horizTestCurve` and
   `PaperLib.RiemannianGeometry.horizTestLift` using `CurveParallelTransport` and
   `Manifold.maximalGeodesic`, yielding the canonical first-order horizontal derivatives
   `PaperLib.RiemannianGeometry.frameHorizDeriv` ($H_k F$) and second-order horizontal
   derivatives `PaperLib.RiemannianGeometry.frameHorizSecondDeriv` ($H_k^2 F$).
3. Identification on base-projected functions $f \circ \pi$ with the Riemannian gradient, Hessian,
   and Laplace–Beltrami operator (`frameHorizDeriv_comp_proj`,
   `frameHorizSecondDeriv_comp_proj`, `sum_frameHorizSecondDeriv_comp_proj`), together with
   properness of the bundle projection (`hasCompactSupport_comp_proj`).

## Main definitions

* `PaperLib.RiemannianGeometry.frameTrivMap`
* `PaperLib.RiemannianGeometry.IsContMDiffFrameBundle`
* `PaperLib.RiemannianGeometry.horizTestCurve`, `PaperLib.RiemannianGeometry.horizTestLift`
* `PaperLib.RiemannianGeometry.frameHorizDeriv`,
  `PaperLib.RiemannianGeometry.frameHorizSecondDeriv`

## Main results

* `PaperLib.RiemannianGeometry.contMDiff_horizTestCurve`
* `PaperLib.RiemannianGeometry.isContMDiffFrameBundle_comp_proj`
* `PaperLib.RiemannianGeometry.frameHorizDeriv_comp_proj`
* `PaperLib.RiemannianGeometry.frameHorizSecondDeriv_comp_proj`
* `PaperLib.RiemannianGeometry.sum_frameHorizSecondDeriv_comp_proj`
* `PaperLib.RiemannianGeometry.hasCompactSupport_comp_proj`

## References

* K. D. Elworthy, *Stochastic Differential Equations on Manifolds*, London Math. Soc. Lecture
  Note Ser. 70, Cambridge Univ. Press, 1982, Ch. VII.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland, 1989, Ch. V §4.
* E. P. Hsu, *Stochastic Analysis on Manifolds*, Grad. Stud. Math. 38, AMS, 2002, Ch. 2–3.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Finset Manifold MeasureTheory MulOpposite Set TauCeti
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.RiemannianGeometry

section FrameBundleHorizontalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Local vector-bundle trivialization coordinates on `TauCeti.OrthonormalFrameBundle` over the
trivialization base set of `x₀ : M`, sending `w` to `(w.proj, triv(w.proj) ∘ w.frame)`. -/
@[expose] def frameTrivMap {d : ℕ} (x₀ : M)
    (w : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) :
    M × (EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
  (w.proj,
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ w.proj).comp
      w.frame.toContinuousLinearMap)

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem frameTrivMap_fst {d : ℕ} (x₀ : M)
    (w : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) :
    (frameTrivMap I x₀ w).1 = w.proj := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem frameTrivMap_snd {d : ℕ} (x₀ : M)
    (w : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) :
    (frameTrivMap I x₀ w).2 =
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ w.proj).comp
        w.frame.toContinuousLinearMap := rfl

variable (I) in
/-- Smoothness (`C^∞`) of a scalar function `F` on `TauCeti.OrthonormalFrameBundle`: around every
frame `u`, `F` agrees on an open neighborhood with a smooth function `G : M × (ℝ^d →L[ℝ] E) → ℝ`
composed with the local tangent-bundle trivialization map `frameTrivMap I u.proj`. -/
@[expose] def IsContMDiffFrameBundle {d : ℕ}
    (F : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  ∀ u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
    (EuclideanSpace ℝ (Fin d)),
    ∃ (s : Set (TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
        (EuclideanSpace ℝ (Fin d))))
      (G : M × (EuclideanSpace ℝ (Fin d) →L[ℝ] E) → ℝ),
      IsOpen s ∧ u ∈ s ∧
        s ⊆ TauCeti.OrthonormalFrameBundle.proj ⁻¹'
          (trivializationAt E (TangentSpace I) u.proj).baseSet ∧
        ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] E)) 𝓘(ℝ) (⊤ : ℕ∞) G ∧
        ∀ w ∈ s, F w = G (frameTrivMap I u.proj w)

omit [FiniteDimensional ℝ E] in
variable (I) in
/-- Pullback of any $C^\infty$ base function $f : M \to \mathbb{R}$ along the frame-bundle
projection is smooth in `IsContMDiffFrameBundle`. -/
theorem isContMDiffFrameBundle_comp_proj {d : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) :
    IsContMDiffFrameBundle (d := d) I (fun u ↦ f u.proj) := by
  intro u
  refine ⟨TauCeti.OrthonormalFrameBundle.proj ⁻¹'
      (trivializationAt E (TangentSpace I) u.proj).baseSet,
    fun p ↦ f p.1,
    (trivializationAt E (TangentSpace I) u.proj).open_baseSet.preimage
      TauCeti.OrthonormalFrameBundle.continuous_proj,
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) u.proj,
    Subset.rfl, hf.comp contMDiff_fst, fun _ _ ↦ rfl⟩

section GeodesicHorizontalOperators

variable [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private lemma exists_smooth_reparam_geodesicInterval {x : M} {v : TangentSpace I x} :
    ∃ (ε : ℝ), 0 < ε ∧ Ioo (-ε) ε ⊆ Manifold.geodesicInterval I M x v := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((Manifold.isOpen_geodesicInterval (I := I) (M := M) (p := x) (v := v)).mem_nhds
      (Manifold.zero_mem_geodesicInterval (I := I) (M := M) (p := x) (v := v)))
  exact ⟨ε, hε, fun t ht ↦
    hball (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using ht)⟩

private def smoothLocalCutoff (ε t : ℝ) : ℝ :=
  t * (1 - Real.smoothTransition ((2 * t / ε) ^ 2 - 1))

private lemma contDiff_smoothLocalCutoff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothLocalCutoff ε) :=
  contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_const.mul contDiff_id).div_const ε).pow 2).sub contDiff_const)))

private lemma smoothLocalCutoff_zero (ε : ℝ) : smoothLocalCutoff ε 0 = 0 := by
  simp [smoothLocalCutoff]

private lemma smoothLocalCutoff_eq_id_nhds {ε : ℝ} (hε : 0 < ε) :
    smoothLocalCutoff ε =ᶠ[𝓝 (0 : ℝ)] id := by
  filter_upwards [isOpen_Ioo.mem_nhds ⟨show -(ε / 2) < 0 by linarith, half_pos hε⟩] with t ht
  have habs : |2 * t / ε| ≤ 1 := abs_le.mpr
    ⟨(le_div_iff₀ hε).mpr (by linarith [ht.1]), (div_le_iff₀ hε).mpr (by linarith [ht.2])⟩
  have hsq : (2 * t / ε) ^ 2 - 1 ≤ 0 := by nlinarith [abs_le.mp habs]
  simp [smoothLocalCutoff, Real.smoothTransition.zero_of_nonpos hsq]

private lemma smoothLocalCutoff_mem_Ioo {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    smoothLocalCutoff ε t ∈ Ioo (-ε) ε := by
  by_cases h1 : (2 * t / ε) ^ 2 - 1 ≥ 1
  · simp [smoothLocalCutoff, Real.smoothTransition.one_of_one_le h1, hε]
  · rw [not_le] at h1
    have ht_lt : (t / ε) ^ 2 < 1 := by
      have : (2 * t / ε) ^ 2 = 4 * (t / ε) ^ 2 := by ring
      linarith
    have hsq : t ^ 2 < ε ^ 2 := by
      rwa [div_pow, div_lt_one (sq_pos_of_pos hε)] at ht_lt
    have habs : |t| < ε := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hmul : |smoothLocalCutoff ε t| ≤ |t| := by
      rw [smoothLocalCutoff, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact mul_le_of_le_one_right (abs_nonneg t)
        (sub_le_self 1 (Real.smoothTransition.nonneg _))
    exact abs_lt.mp (hmul.trans_lt habs)

variable (I) in
/-- Canonical global $C^\infty$ base curve agreeing near $t = 0$ with the Riemannian geodesic
starting at `u.proj` with initial velocity `u.frame (EuclideanSpace.single k 1)`. -/
def horizTestCurve {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) (t : ℝ) : M :=
  let ε := (exists_smooth_reparam_geodesicInterval (I := I) (x := u.proj)
    (v := u.frame (EuclideanSpace.single k 1))).choose
  Manifold.maximalGeodesic I M u.proj (u.frame (EuclideanSpace.single k 1))
    (smoothLocalCutoff ε t)

omit [T2Space M] in
variable (I) in
/-- At $t = 0$, `horizTestCurve I u k 0` equals the basepoint `u.proj`. -/
@[simp]
theorem horizTestCurve_zero {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) : horizTestCurve I u k 0 = u.proj := by
  dsimp only [horizTestCurve]
  rw [smoothLocalCutoff_zero]
  exact Manifold.maximalGeodesic_zero _ _

variable (I) in
/-- Global $C^\infty$ smoothness of `horizTestCurve I u k`. -/
theorem contMDiff_horizTestCurve {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) (horizTestCurve I u k) := by
  let v := u.frame (EuclideanSpace.single k 1)
  have hspec := (exists_smooth_reparam_geodesicInterval (I := I) (x := u.proj) (v := v)).choose_spec
  let ε := (exists_smooth_reparam_geodesicInterval (I := I) (x := u.proj) (v := v)).choose
  have hgeo := (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M)
    u.proj v).isGeodesicCurveOn.contMDiffOn_infty
  intro t
  exact (hgeo.contMDiffAt (Manifold.isOpen_geodesicInterval.mem_nhds
    (hspec.2 (smoothLocalCutoff_mem_Ioo hspec.1 t)))).comp t
      (contDiff_smoothLocalCutoff ε).contMDiff.contMDiffAt

omit [T2Space M] in
variable (I) in
private lemma horizTestCurve_eventuallyEq_maximalGeodesic {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) :
    horizTestCurve I u k =ᶠ[𝓝 (0 : ℝ)]
      Manifold.maximalGeodesic I M u.proj (u.frame (EuclideanSpace.single k 1)) := by
  have hspec := (exists_smooth_reparam_geodesicInterval (I := I) (x := u.proj)
    (v := u.frame (EuclideanSpace.single k 1))).choose_spec
  filter_upwards [smoothLocalCutoff_eq_id_nhds hspec.1] with t ht
  simp only [horizTestCurve, ht, id_eq]

variable (I) in
/-- Canonical global horizontal frame-bundle curve through `u` in the $k$-th frame direction. -/
@[expose] def horizTestLift {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) (t : ℝ) :
    TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)) where
  proj := horizTestCurve I u k t
  frame := ((horizTestCurve_zero I u k).symm ▸ u.frame).trans
    (_root_.RiemannianGeometry.parallelTransport (contMDiff_horizTestCurve I u k) 0 t)

@[simp]
theorem horizTestLift_proj {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) (t : ℝ) :
    (horizTestLift I u k t).proj = horizTestCurve I u k t := rfl

theorem horizTestLift_frame_apply {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (horizTestLift I u k t).frame v =
      _root_.RiemannianGeometry.parallelSection (contMDiff_horizTestCurve I u k) 0
        (((horizTestCurve_zero I u k).symm ▸ u.frame) v) t :=
  rfl

variable (I) in
/-- Canonical $k$-th **horizontal directional derivative** $(H_k F)(u)$ on
`TauCeti.OrthonormalFrameBundle`, defined as $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
F(U_{u,k}(t))$ along the horizontal lift $U_{u,k}$ of $\exp_{\pi(u)}(t\,u(\varepsilon_k))$. -/
@[expose] def frameHorizDeriv {d : ℕ}
    (F : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)) → ℝ)
    (k : Fin d)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) : ℝ :=
  deriv (fun t ↦ F (horizTestLift I u k t)) 0

variable (I) in
/-- Canonical second-order **horizontal derivative** $(H_k^2 F)(u)$ on
`TauCeti.OrthonormalFrameBundle`, defined as
$\left.\frac{\mathrm{d}^2}{\mathrm{d}t^2}\right|_{t=0} F(U_{u,k}(t))$ along the geodesic
horizontal integral curve $U_{u,k}$ of $H_k$; summing over $k$ yields Bochner's horizontal
Laplacian $\Delta_{\mathcal{O}(M)}^{\mathrm{hor}} F(u) = \sum_{k=0}^{d-1} (H_k^2 F)(u)$. -/
@[expose] def frameHorizSecondDeriv {d : ℕ}
    (F : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)) → ℝ)
    (k : Fin d)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) : ℝ :=
  iteratedDeriv 2 (fun t ↦ F (horizTestLift I u k t)) 0

variable (I) in
/-- Congruence of `frameHorizSecondDeriv` for frame-bundle functions agreeing along the
$k$-th horizontal test curve `horizTestLift I u k`. -/
theorem frameHorizSecondDeriv_congr {d : ℕ}
    {F₁ F₂ : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)) → ℝ}
    (k : Fin d)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (hF : ∀ t, F₁ (horizTestLift I u k t) = F₂ (horizTestLift I u k t)) :
    frameHorizSecondDeriv I F₁ k u = frameHorizSecondDeriv I F₂ k u := by
  simp only [frameHorizSecondDeriv, hF]

variable (I) in
/-- Scalar homogeneity of `frameHorizSecondDeriv` on $C^2$-regular horizontal trajectories. -/
theorem frameHorizSecondDeriv_const_mul {d : ℕ} (c : ℝ)
    {F : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)) → ℝ}
    (k : Fin d)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    (hF : ContDiffAt ℝ (2 : ℕ) (fun t ↦ F (horizTestLift I u k t)) 0) :
    frameHorizSecondDeriv I (fun w ↦ c * F w) k u =
      c * frameHorizSecondDeriv I F k u :=
  iteratedDeriv_const_mul c hF

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
private lemma hasDerivAt_comp_point {f : M → ℝ} {x y : M} (hxy : y = x)
    (v : TangentSpace I x) (r : ℝ) :
    (mfderiv I 𝓘(ℝ) f y) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) r) =
      r • ⟪TauCeti.Manifold.mgradient I f x, v⟫_ℝ := by
  subst hxy
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul]
  have hin : (mfderiv I 𝓘(ℝ) f y) v = ⟪TauCeti.Manifold.mgradient I f y, v⟫_ℝ :=
    (TauCeti.Manifold.inner_mgradient (I := I) (f := f) (x := y) v).symm
  change r • ((mfderiv I 𝓘(ℝ) f y) v : ℝ) = _
  rw [hin]
  rfl

variable (I) in
private lemma hasDerivAt_comp_maximalGeodesic {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (x : M) (v : TangentSpace I x) :
    HasDerivAt (f ∘ Manifold.maximalGeodesic I M x v)
      ⟪TauCeti.Manifold.mgradient I f x, v⟫_ℝ 0 := by
  let γ := Manifold.maximalGeodesic I M x v
  have hgeo := Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x v
  have hnhds : Manifold.geodesicInterval I M x v ∈ 𝓝 (0 : ℝ) :=
    Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp
    (((hf (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      (hgeo.hasMFDerivAt_zero hnhds))
  refine hasDerivAt_iff_hasFDerivAt.mpr (hm.congr_fderiv (ContinuousLinearMap.ext fun r : ℝ ↦ ?_))
  exact hasDerivAt_comp_point (Manifold.maximalGeodesic_zero x v) v r

omit [I.Boundaryless] [T2Space M] in
private lemma hessian_congr_point {x y : M} (hxy : x = y)
    (v : TangentSpace I x) (w : TangentSpace I y) (hvw : HEq v w) (f : M → ℝ) :
    ⟪(CovariantDerivative.leviCivitaConnection I M) (TauCeti.Manifold.mgradient I f) x v,
      v⟫_ℝ = TauCeti.Manifold.hessian I f y w w := by
  subst hxy
  cases hvw
  rw [TauCeti.Manifold.hessian_def]

variable (I) in
private lemma hasDerivAt_deriv_comp_maximalGeodesic_eq_hessian {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (x : M) (v : TangentSpace I x) :
    HasDerivAt (deriv (f ∘ Manifold.maximalGeodesic I M x v))
      (TauCeti.Manifold.hessian I f x v v) 0 := by
  let γ := Manifold.maximalGeodesic I M x v
  let J := Manifold.geodesicInterval I M x v
  have hgeo := Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x v
  have hnhds : J ∈ 𝓝 (0 : ℝ) :=
    Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval
  have hγ_smooth := hgeo.isGeodesicCurveOn.contMDiffOn_infty
  have hγ_md : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := fun s hs ↦
    (hγ_smooth.contMDiffAt (Manifold.isOpen_geodesicInterval.mem_nhds hs)).mdifferentiableAt
      (by simp)
  have hderiv_ev : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ inner ℝ (TauCeti.Manifold.mgradient I f (γ s))
        (Manifold.curveVelocity I γ s) := by
    filter_upwards [hnhds] with s hs
    have hcomp : HasDerivAt (f ∘ γ)
        ((mfderiv I 𝓘(ℝ) f (γ s)) (Manifold.curveVelocity I γ s)) s := by
      have hm := hasMFDerivAt_iff_hasFDerivAt.mp
        (((hf (γ s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hγ_md s hs).hasMFDerivAt)
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun r : ℝ ↦ ?_))
      have hr : (r : TangentSpace 𝓘(ℝ, ℝ) s) = r • (1 : TangentSpace 𝓘(ℝ, ℝ) s) := by
        change r = r * (1 : ℝ); ring
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ s) r = r • Manifold.curveVelocity I γ s := by
        rw [Manifold.curveVelocity_apply]
        conv_lhs => rw [hr]
        exact map_smul (mfderiv 𝓘(ℝ, ℝ) I γ s) r (1 : TangentSpace 𝓘(ℝ, ℝ) s)
      change (mfderiv I 𝓘(ℝ) f (γ s)) ((mfderiv 𝓘(ℝ, ℝ) I γ s) r) =
        r • ((mfderiv I 𝓘(ℝ) f (γ s)) (Manifold.curveVelocity I γ s))
      rw [h1, map_smul]
    rw [hcomp.deriv]
    exact (TauCeti.Manifold.inner_mgradient (I := I) (f := f) (x := γ s)
      (Manifold.curveVelocity I γ s)).symm
  have h0J : (0 : ℝ) ∈ J := Manifold.zero_mem_geodesicInterval
  have hγ0_md := hγ_md 0 h0J
  have hgrad_mdiff : MDiffAt (T% (TauCeti.Manifold.mgradient I f)) (γ 0) := by
    let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := (⊤ : ℕ∞)) (by simp)
    exact (TauCeti.Manifold.contMDiffAt_mgradient (I := I) (f := f) (x := γ 0) (n := 1)
      ((hf (γ 0)).of_le (by simp))).mdifferentiableAt one_ne_zero
  have hgrad_coord := differentiableAt_sectionCoord γ
    (fun s ↦ TauCeti.Manifold.mgradient I f (γ s)) (hgrad_mdiff.comp 0 hγ0_md)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0))
  have hvel_coord := by
    let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := (⊤ : ℕ∞)) (by simp)
    exact TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity
      (I := I) (E := E) (γ := γ) (hγ_smooth.of_le (by simp))
      Manifold.isOpen_geodesicInterval h0J
  have hprod :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      hγ0_md hgrad_coord hvel_coord
  have hpull : CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
      (fun s ↦ TauCeti.Manifold.mgradient I f (γ s)) 0 =
      (CovariantDerivative.leviCivitaConnection I M)
        (TauCeti.Manifold.mgradient I f) (γ 0) (Manifold.curveVelocity I γ 0) := by
    rw [← CovariantDerivative.alongCurveWithin_univ]
    have hsub := CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin
      (CovariantDerivative.leviCivitaConnection I M) γ
      (TauCeti.Manifold.mgradient I f) (Manifold.isOpen_geodesicInterval.uniqueDiffOn 0 h0J)
      hγ0_md.mdifferentiableWithinAt hgrad_mdiff
    rw [Manifold.curveVelocityWithin_of_mem_nhds hnhds] at hsub
    rw [← hsub, CovariantDerivative.alongCurveWithin_of_mem_nhds _ _ _ hnhds]
    exact CovariantDerivative.alongCurveWithin_univ _ _ _ _
  have hacc : CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
      (Manifold.curveVelocity I γ) 0 = 0 := by
    rw [← CovariantDerivative.alongCurveWithin_of_mem_nhds _ _ _ hnhds]
    have hacc_w : (CovariantDerivative.leviCivitaConnection I M).accelerationWithin γ J 0 = 0 :=
      hgeo.isGeodesicCurveOn.accelerationWithin_eq_zero 0 h0J
    rw [CovariantDerivative.accelerationWithin_def] at hacc_w
    have hcongr := CovariantDerivative.alongCurveWithin_congr
      (CovariantDerivative.leviCivitaConnection I M) γ
      (Manifold.curveVelocity I γ) (s := J) (t := 0)
      (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds hnhds) fun t ht ↦
        (Manifold.curveVelocityWithin_of_mem_nhds
          (Manifold.isOpen_geodesicInterval.mem_nhds ht)).symm)
      (Manifold.curveVelocityWithin_of_mem_nhds hnhds).symm
    exact hcongr.trans hacc_w
  have hγ0 : γ 0 = x := Manifold.maximalGeodesic_zero x v
  have hcv_heq : HEq (Manifold.curveVelocity I γ 0) v := by
    rw [← Manifold.curveVelocityWithin_of_mem_nhds hnhds]
    exact (Bundle.TotalSpace.ext_iff.mp hgeo.initial_eq).2
  refine (hprod.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
  rw [hpull, hacc, inner_zero_right, add_zero]
  exact hessian_congr_point hγ0 (Manifold.curveVelocity I γ 0) v hcv_heq f

variable (I) in
/-- On a base pullback $f \circ \pi$, the $k$-th horizontal derivative $H_k(f \circ \pi)(u)$ equals
$\langle \nabla_M f(\pi(u)), u(\varepsilon_k)\rangle$. -/
theorem frameHorizDeriv_comp_proj {d : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) (k : Fin d) :
    frameHorizDeriv I (fun w ↦ f w.proj) k u =
      ⟪TauCeti.Manifold.mgradient I f u.proj, u.frame (EuclideanSpace.single k 1)⟫_ℝ := by
  have hev : (fun t ↦ f (horizTestLift I u k t).proj) =ᶠ[𝓝 (0 : ℝ)]
      (f ∘ Manifold.maximalGeodesic I M u.proj (u.frame (EuclideanSpace.single k 1))) :=
    (horizTestCurve_eventuallyEq_maximalGeodesic I u k).mono fun _ ht ↦ congrArg f ht
  rw [frameHorizDeriv, hev.deriv_eq]
  exact (hasDerivAt_comp_maximalGeodesic I hf u.proj (u.frame (EuclideanSpace.single k 1))).deriv

variable (I) in
/-- On a base pullback $f \circ \pi$, $H_k^2(f \circ \pi)(u)$ equals the Riemannian Hessian
$\mathrm{Hess}\, f(u(\varepsilon_k), u(\varepsilon_k))$. -/
theorem frameHorizSecondDeriv_comp_proj {d : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) (k : Fin d) :
    frameHorizSecondDeriv I (fun w ↦ f w.proj) k u =
      TauCeti.Manifold.hessian I f u.proj
        (u.frame (EuclideanSpace.single k 1)) (u.frame (EuclideanSpace.single k 1)) := by
  have hev : (fun t ↦ f (horizTestLift I u k t).proj) =ᶠ[𝓝 (0 : ℝ)]
      (f ∘ Manifold.maximalGeodesic I M u.proj (u.frame (EuclideanSpace.single k 1))) :=
    (horizTestCurve_eventuallyEq_maximalGeodesic I u k).mono fun _ ht ↦ congrArg f ht
  rw [frameHorizSecondDeriv, iteratedDeriv_succ', iteratedDeriv_one, hev.deriv.deriv_eq]
  exact (hasDerivAt_deriv_comp_maximalGeodesic_eq_hessian I hf u.proj
    (u.frame (EuclideanSpace.single k 1))).deriv

variable (I) in
/-- **Bochner Horizontal Laplacian Projection Identity**: on any base pullback $f \circ \pi$,
$\sum_{k=0}^{d-1} H_k^2(f \circ \pi)(u) = \Delta_M f(\pi(u))$. -/
theorem sum_frameHorizSecondDeriv_comp_proj {d : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f)
    (u : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) :
    ∑ k : Fin d, frameHorizSecondDeriv I (fun w ↦ f w.proj) k u =
      TauCeti.Manifold.laplaceBeltrami I f u.proj := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := (⊤ : ℕ∞)) (by simp)
  let b : OrthonormalBasis (Fin d) ℝ (TangentSpace I u.proj) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).map u.frame
  have hb : ∀ k : Fin d, b k = u.frame (EuclideanSpace.single k 1) := fun k ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  simp_rw [frameHorizSecondDeriv_comp_proj I hf u, ← hb]
  exact (TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I f u.proj b).symm

omit [I.Boundaryless] [T2Space M] in
variable (I) in
private lemma isCompact_preimage_proj_of_isCompact_baseSet {d : ℕ}
    (x₀ : M) {K : Set M} (hK : IsCompact K)
    (hK_sub : K ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    IsCompact ((TauCeti.OrthonormalFrameBundle.proj :
      TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
        (EuclideanSpace ℝ (Fin d)) → M) ⁻¹' K) := by
  let O := TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
    (EuclideanSpace ℝ (Fin d))
  by_cases hne : IsEmpty O
  · exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  rw [not_isEmpty_iff] at hne
  obtain ⟨u₀⟩ := hne
  have hdim_d : d = Module.finrank ℝ E := by
    have h2 : Module.finrank ℝ (TangentSpace I u₀.proj) = Module.finrank ℝ E :=
      ((Bundle.Trivialization.continuousLinearEquivAt ℝ
        (trivializationAt E (TangentSpace I) u₀.proj) u₀.proj
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I)
          u₀.proj)).toLinearEquiv).finrank_eq
    simpa [finrank_euclideanSpace_fin, h2] using u₀.frame.toLinearEquiv.finrank_eq
  subst hdim_d
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (⊤ : ℕ∞)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let e := trivializationAt E (TangentSpace I) x₀
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let c := Module.finBasis ℝ E; let bV := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let S : Set (V →L[ℝ] V) := { T | ∀ v, ‖T v‖ = ‖v‖ }
  have hS_sub : S ⊆ Metric.closedBall (0 : V →L[ℝ] V) 1 := fun T hT ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [hT v, one_mul]
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ v : V, { T : V →L[ℝ] V | ‖T v‖ = ‖v‖ } by ext T; simp [S]]
    exact isClosed_iInter fun v ↦ isClosed_eq
      (continuous_norm.comp (continuous_id.clm_apply continuous_const)) continuous_const
  have hS_compact : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hS_closed hS_sub
  let toIso (T : S) : V ≃ₗᵢ[ℝ] V :=
    LinearIsometryEquiv.ofSurjective { toLinearMap := T.1.toLinearMap, norm_map' := T.2 }
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.1.toLinearMap) rfl).mp
        ((_root_.injective_iff_map_eq_zero _).mpr fun v hv ↦ by
          have hTv : (T : V →L[ℝ] V) v = 0 := hv
          exact norm_eq_zero.mp ((T.2 v).symm.trans (by rw [hTv, norm_zero]))))
  let Φ : K × S → O := fun p ↦
    ⟨p.1.1, (toIso p.2).trans (e.orthonormalFrame c bV ⟨p.1.1, hK_sub p.1.2⟩)⟩
  have hcont_frame : Continuous fun q : e.baseSet × V ↦
      (⟨q.1.1, (e.orthonormalFrame c bV q.1) q.2⟩ : TangentBundle I M) := by
    have hsum : (fun q : e.baseSet × V ↦
        (⟨q.1.1, (e.orthonormalFrame c bV q.1) q.2⟩ : TangentBundle I M)) = fun q ↦
          (⟨q.1.1, e.symm q.1.1
            (∑ i, ⟪bV i, q.2⟫_ℝ • (e ⟨q.1.1, e.orthonormalBasis c q.1 i⟩).2)⟩ :
            TangentBundle I M) := by
      funext ⟨y, v⟩
      have h2 : ∑ i, ⟪bV i, v⟫_ℝ • (e ⟨y.1, e.orthonormalBasis c y i⟩).2 =
          (e ⟨y.1, (e.orthonormalFrame c bV y) v⟩).2 := by
        simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) y.2,
          e.orthonormalFrame_apply c bV y v, map_sum, map_smul]
      rw [h2, e.symm_apply_apply_mk y.2]
    rw [hsum]
    exact e.continuousOn_symm.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const.inner continuous_snd).smul
        ((continuous_snd.comp (e.continuousOn.comp_continuous (e.continuous_orthonormalBasis c i)
          fun y ↦ e.mem_source.2 y.2)).comp continuous_fst))) fun q ↦ ⟨q.1.2, mem_univ _⟩
  have hΦ_cont : Continuous Φ := by
    rw [TauCeti.OrthonormalFrameBundle.continuous_iff]
    intro v
    exact (hcont_frame.comp ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
      _).prodMk ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const))).congr
      fun _ ↦ rfl
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  have hrange : Set.range Φ = TauCeti.OrthonormalFrameBundle.proj ⁻¹' K := by
    ext u; simp only [Set.mem_range, Set.mem_preimage, Prod.exists, Subtype.exists]
    refine ⟨by rintro ⟨x, hx, T, _, rfl⟩; exact hx, fun hu ↦ ?_⟩
    let T0 : V ≃ₗᵢ[ℝ] V := u.frame.trans (e.orthonormalFrame c bV ⟨u.proj, hK_sub hu⟩).symm
    refine ⟨u.proj, hu, T0.toContinuousLinearMap, fun v ↦ T0.norm_map v,
      TauCeti.OrthonormalFrameBundle.mk_eq_mk_iff.mpr (LinearIsometryEquiv.ext fun v ↦ ?_)⟩
    change (e.orthonormalFrame c bV ⟨u.proj, hK_sub hu⟩)
      (u.frame.trans (e.orthonormalFrame c bV ⟨u.proj, hK_sub hu⟩).symm v) = u.frame v
    simp
  rw [← hrange]; exact isCompact_range hΦ_cont

omit [I.Boundaryless] in
variable (I) in
/-- Pullback of any compactly supported function $f : M \to \mathbb{R}$ along the orthonormal
frame-bundle projection has compact support in `TauCeti.OrthonormalFrameBundle`. -/
theorem hasCompactSupport_comp_proj {d : ℕ} {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun u : TauCeti.OrthonormalFrameBundle ℝ E
        (fun x : M ↦ TangentSpace I x) (EuclideanSpace ℝ (Fin d)) ↦ f u.proj) := by
  have : LocallyCompactSpace H := I.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (⊤ : ℕ∞))
  have : R1Space (TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) := R1Space.induced _
  have hcov : ∀ x : M, ∃ Kx : Set M, IsCompact Kx ∧ Kx ∈ 𝓝 x ∧
      Kx ⊆ (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦ by
    obtain ⟨Kx, hKx_nhds, hKx_sub, hKx_comp⟩ := local_compact_nhds
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x))
    exact ⟨Kx, hKx_comp, hKx_nhds, hKx_sub⟩
  choose Kx hKx_comp hKx_nhds hKx_sub using hcov
  obtain ⟨t, ht⟩ := hf.elim_nhds_subcover (fun x ↦ interior (Kx x))
    (fun x _ ↦ interior_mem_nhds.mpr (hKx_nhds x))
  have hpre_comp : IsCompact
      ((TauCeti.OrthonormalFrameBundle.proj :
        TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
          (EuclideanSpace ℝ (Fin d)) → M) ⁻¹' tsupport f) :=
    (t.isCompact_biUnion fun x _ ↦
      isCompact_preimage_proj_of_isCompact_baseSet I x (hKx_comp x) (hKx_sub x)).of_isClosed_subset
      (hf.isClosed.preimage TauCeti.OrthonormalFrameBundle.continuous_proj)
      fun u hu ↦ let ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp (ht.2 hu);
        Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_preimage.mpr (interior_subset hux)⟩
  exact HasCompactSupport.of_support_subset_isCompact hpre_comp fun _ hu ↦
    subset_tsupport f (Function.mem_support.mpr hu)

end GeodesicHorizontalOperators

end FrameBundleHorizontalCalculus

end PaperLib.RiemannianGeometry
