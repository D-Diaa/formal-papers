/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.Hadamard.HingeAngle
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.BusemannFunction
import PaperLib.Geometry.Riemannian.HessianComparison
import PaperLib.Geometry.Riemannian.IndexForm
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Betweenness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Curvature Comparison, Hessian Bounds, and Geodesic Convexity on Hadamard Manifolds

Two-sided sectional curvature bounds and isometry invariance, global eikonal and two-sided Hessian
comparison for `dist p`, Euclidean comparison and `CAT(0)` metric structure, geodesic distance
convexity, foot-point projections onto unit-speed geodesics, the triangle angle-sum bound, and
witnesses on `ℝ²` and `ℍ²`, under standard Lean axioms.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Sectional Curvature Upper and Lower Bound Predicates -/

section SectionalCurvatureBounds

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Sectional curvature bounded above by `b` on every linearly independent tangent plane. -/
def HasSectionalCurvatureLe (b : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v ≤ b

/-- Definitional formula for `HasSectionalCurvatureLe`. -/
theorem hasSectionalCurvatureLe_def (b : ℝ) : HasSectionalCurvatureLe I M b =
    (∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ b) := by rfl

@[grind =]
theorem hasSectionalCurvatureLe_iff (b : ℝ) : HasSectionalCurvatureLe I M b ↔
    ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ b := Iff.rfl

/-- Curvature-numerator characterization of `HasSectionalCurvatureLe` on all tangent pairs. -/
theorem hasSectionalCurvatureLe_iff_curvatureTensor (b : ℝ) : HasSectionalCurvatureLe I M b ↔
    ∀ (x : M) (u v : TangentSpace I x),
      ⟪(leviCivitaConnection I M).curvatureTensor x u v v, u⟫_ℝ ≤
        b * (Matrix.gram ℝ ![u, v]).det := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact forall_congr' fun x ↦ (leviCivitaConnection I M).forall_sectionalCurvature_le_iff
    (isMetricCompatible_leviCivitaConnection I) x b

/-- `HasNonposSectionalCurvature` is equivalent to `HasSectionalCurvatureLe I M 0`. -/
@[simp]
theorem hasNonposSectionalCurvature_iff_hasSectionalCurvatureLe_zero :
    HasNonposSectionalCurvature I M ↔ HasSectionalCurvatureLe I M 0 := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [hasNonposSectionalCurvature_iff, hasSectionalCurvatureLe_iff_curvatureTensor]
  exact forall_congr' fun x ↦ (leviCivitaConnection I M).forall_sectionalCurvature_le_iff
    (isMetricCompatible_leviCivitaConnection I) x 0

/-- Sectional curvature bounded below by `a` on every linearly independent tangent plane. -/
def HasSectionalCurvatureGe (a : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    a ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v

/-- Definitional formula for `HasSectionalCurvatureGe`. -/
theorem hasSectionalCurvatureGe_def (a : ℝ) : HasSectionalCurvatureGe I M a =
    (∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      a ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) := by rfl

@[grind =]
theorem hasSectionalCurvatureGe_iff (a : ℝ) : HasSectionalCurvatureGe I M a ↔
    ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      a ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v := Iff.rfl

variable {I M}

/-- Monotonicity of upper sectional curvature bounds. -/
theorem HasSectionalCurvatureLe.mono {b b' : ℝ} (h : HasSectionalCurvatureLe I M b)
    (hbb' : b ≤ b') : HasSectionalCurvatureLe I M b' := fun x u v huv ↦ (h x u v huv).trans hbb'

/-- Any nonpositive upper sectional curvature bound implies `HasNonposSectionalCurvature`. -/
theorem HasSectionalCurvatureLe.hasNonposSectionalCurvature {b : ℝ}
    (h : HasSectionalCurvatureLe I M b) (hb : b ≤ 0) : HasNonposSectionalCurvature I M :=
  (hasNonposSectionalCurvature_iff_hasSectionalCurvatureLe_zero I M).mpr (h.mono hb)

/-- A negative-square upper curvature bound `≤ -κ²` implies `HasNonposSectionalCurvature`. -/
theorem hasSectionalCurvatureLe_neg_sq_imp_nonpos {κ : ℝ}
    (h : HasSectionalCurvatureLe I M (-(κ ^ 2))) : HasNonposSectionalCurvature I M :=
  h.hasNonposSectionalCurvature (neg_nonpos.mpr (sq_nonneg κ))

/-- Monotonicity of lower sectional curvature bounds. -/
theorem HasSectionalCurvatureGe.mono {a a' : ℝ} (h : HasSectionalCurvatureGe I M a)
    (ha : a' ≤ a) : HasSectionalCurvatureGe I M a' := fun x u v huv ↦ ha.trans (h x u v huv)

/-- Constant sectional curvature `k` implies `HasSectionalCurvatureLe I M k`. -/
theorem hasSectionalCurvatureLe_of_hasConstantSectionalCurvature {k : ℝ}
    (h : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k) : HasSectionalCurvatureLe I M k :=
  fun x u v huv ↦ ((h.hasSectionalCurvatureAt x).sectionalCurvature_eq u v huv).le

/-- Constant sectional curvature `k` implies `HasSectionalCurvatureGe I M k`. -/
theorem hasSectionalCurvatureGe_of_hasConstantSectionalCurvature {k : ℝ}
    (h : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k) : HasSectionalCurvatureGe I M k :=
  fun x u v huv ↦ ((h.hasSectionalCurvatureAt x).sectionalCurvature_eq u v huv).ge

end SectionalCurvatureBounds

section CurvatureIsometryInvariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem localIso_pullback_curvPred {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    (P : ℝ → Prop) (hN : ∀ y u v, LinearIndependent ℝ ![u, v] →
      P ((leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) y u v)) :
    ∀ x u v, LinearIndependent ℝ ![u, v] → P ((leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) := fun x u v huv ↦ by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  rw [← hf.sectionalCurvature_mfderiv]; refine hN (f x) _ _ ?_
  rw [show ![mfderiv I J f x u, mfderiv I J f x v] = e.toLinearEquiv ∘ ![u, v] by
    ext i; fin_cases i <;> simp [he]]
  exact (e.toLinearEquiv.toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).mpr huv

private theorem localIso_pushforward_curvPred {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    (hsurj : Function.Surjective f) (P : ℝ → Prop)
    (hM : ∀ x u v, LinearIndependent ℝ ![u, v] → P ((leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)) :
    ∀ y u' v', LinearIndependent ℝ ![u', v'] → P ((leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) y u' v') := fun y u' v' huv ↦ by
  obtain ⟨x, rfl⟩ := hsurj y; obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  obtain ⟨u, rfl⟩ := e.surjective u'; obtain ⟨v, rfl⟩ := e.surjective v'
  have he' : ∀ w, (e : TangentSpace I x → TangentSpace J (f x)) w = mfderiv I J f x w := he
  rw [show ![e u, e v] = e.toLinearEquiv ∘ ![u, v] by ext i; fin_cases i <;> simp] at huv
  rw [he', he', hf.sectionalCurvature_mfderiv]
  exact hM x u v ((e.toLinearEquiv.toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).mp huv)

/-- A local Riemannian isometry pulls back an upper sectional curvature bound from `N` to `M`. -/
theorem IsLocalRiemannianIsometry.hasSectionalCurvatureLe {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {b : ℝ} (hN : HasSectionalCurvatureLe J N b) :
    HasSectionalCurvatureLe I M b := localIso_pullback_curvPred hf (· ≤ b) hN

/-- A local Riemannian isometry pulls back a lower sectional curvature bound from `N` to `M`. -/
theorem IsLocalRiemannianIsometry.hasSectionalCurvatureGe {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {a : ℝ} (hN : HasSectionalCurvatureGe J N a) :
    HasSectionalCurvatureGe I M a := localIso_pullback_curvPred hf (a ≤ ·) hN

/-- A surjective local Riemannian isometry preserves upper sectional curvature bounds. -/
theorem IsLocalRiemannianIsometry.hasSectionalCurvatureLe_iff_of_surjective {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (hsurj : Function.Surjective f) (b : ℝ) :
    HasSectionalCurvatureLe J N b ↔ HasSectionalCurvatureLe I M b :=
  ⟨IsLocalRiemannianIsometry.hasSectionalCurvatureLe hf,
    localIso_pushforward_curvPred hf hsurj (· ≤ b)⟩

/-- A surjective local Riemannian isometry preserves lower sectional curvature bounds. -/
theorem IsLocalRiemannianIsometry.hasSectionalCurvatureGe_iff_of_surjective {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (hsurj : Function.Surjective f) (a : ℝ) :
    HasSectionalCurvatureGe J N a ↔ HasSectionalCurvatureGe I M a :=
  ⟨IsLocalRiemannianIsometry.hasSectionalCurvatureGe hf,
    localIso_pushforward_curvPred hf hsurj (a ≤ ·)⟩

/-- Smooth Riemannian isometries preserve upper sectional curvature bounds. -/
theorem RiemannianIsometry.hasSectionalCurvatureLe_iff (Φ : RiemannianIsometry I J M N) (b : ℝ) :
    HasSectionalCurvatureLe J N b ↔ HasSectionalCurvatureLe I M b :=
  IsLocalRiemannianIsometry.hasSectionalCurvatureLe_iff_of_surjective
    Φ.isLocalRiemannianIsometry Φ.toEquiv.surjective b

/-- Smooth Riemannian isometries preserve lower sectional curvature bounds. -/
theorem RiemannianIsometry.hasSectionalCurvatureGe_iff (Φ : RiemannianIsometry I J M N) (a : ℝ) :
    HasSectionalCurvatureGe J N a ↔ HasSectionalCurvatureGe I M a :=
  IsLocalRiemannianIsometry.hasSectionalCurvatureGe_iff_of_surjective
    Φ.isLocalRiemannianIsometry Φ.toEquiv.surjective a

end CurvatureIsometryInvariance

/-! ### 2. Global Distance Smoothness, Gradient, and Two-Sided Hessian Comparison -/

section HadamardComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [SimplyConnectedSpace M] in
/-- On a complete Riemannian manifold, every maximal geodesic is a global `IsGeodesicCurve`. -/
theorem isGeodesicCurve_maximalGeodesic (q : M) (v : TangentSpace I q) :
    IsGeodesicCurve I (maximalGeodesic I M q v) :=
  isGeodesicCurveOn_univ.mp (geodesicInterval_eq_univ_of_completeSpace q v ▸
    (isGeodesicCurveOnFrom_maximalGeodesic q v).isGeodesicCurveOn)

omit [SimplyConnectedSpace M] in
/-- Initial velocity of `maximalGeodesic I M q v` at `t = 0`. -/
theorem curveVelocity_maximalGeodesic_zero (q : M) (v : TangentSpace I q) :
    curveVelocity I (maximalGeodesic I M q v) 0 =
      tangentSpaceCast I q (maximalGeodesic I M q v 0) v := by
  have hvel := (isGeodesicCurveOnFrom_maximalGeodesic q v).velocity_heq
  rw [geodesicInterval_eq_univ_of_completeSpace, curveVelocityWithin_univ] at hvel
  exact eq_of_heq (hvel.trans (TauCeti.heq_tangentSpaceCast (maximalGeodesic_zero q v).symm v).symm)

omit [SimplyConnectedSpace M] in
/-- Constant speed `‖curveVelocity I (maximalGeodesic I M q v) t‖ = ‖v‖` on a complete manifold. -/
theorem norm_curveVelocity_maximalGeodesic (q : M) (v : TangentSpace I q) (t : ℝ) :
    ‖curveVelocity I (maximalGeodesic I M q v) t‖ = ‖v‖ := by
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) q v
  rw [← curveVelocityWithin_univ, ← hI, norm_curveVelocityWithin_maximalGeodesic (hI ▸ mem_univ t)]

omit [SimplyConnectedSpace M] in
/-- First derivative of `f ∘ maximalGeodesic I M q v` via `mgradient I f`. -/
theorem hasDerivAt_comp_geodesic {f : M → ℝ} {q : M} {v : TangentSpace I q} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (maximalGeodesic I M q v t)) :
    HasDerivAt (f ∘ maximalGeodesic I M q v)
      ⟪mgradient I f (maximalGeodesic I M q v t),
        curveVelocity I (maximalGeodesic I M q v) t⟫_ℝ t := by
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t
    ((isGeodesicCurve_maximalGeodesic q v).contMDiff_infty.contMDiffAt.mdifferentiableAt
      (by simp) (x := t)).hasMFDerivAt)
  refine hasDerivAt_iff_hasFDerivAt.mpr (hm.congr_fderiv (ContinuousLinearMap.ext fun (a : ℝ) ↦ ?_))
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I (maximalGeodesic I M q v) t) (a : TangentSpace 𝓘(ℝ, ℝ) t) =
      a • curveVelocity I (maximalGeodesic I M q v) t := by
    calc _ = (mfderiv 𝓘(ℝ, ℝ) I (maximalGeodesic I M q v) t) (a • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
          congrArg _ (mul_one a).symm
      _ = _ := by rw [map_smul, curveVelocity_apply]; rfl
  change (mfderiv I 𝓘(ℝ) f _) ((mfderiv 𝓘(ℝ, ℝ) I _ t) a) = _; rw [h1, map_smul]
  change a • mvfderiv I f _ _ = _; rw [← inner_mgradient]
  exact (ContinuousLinearMap.toSpanSingleton_apply _ _ _).symm

omit [SimplyConnectedSpace M] in
/-- Second derivative of `f ∘ maximalGeodesic I M q v` equals `hessian I f` along velocity. -/
theorem deriv_deriv_comp_maximalGeodesic_eq_hessian {f : M → ℝ} {q : M}
    {v : TangentSpace I q} {t : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (maximalGeodesic I M q v t)) :
    deriv (deriv (f ∘ maximalGeodesic I M q v)) t =
      hessian I f (maximalGeodesic I M q v t)
        (curveVelocity I (maximalGeodesic I M q v) t)
        (curveVelocity I (maximalGeodesic I M q v) t) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set c := maximalGeodesic I M q v; set w := curveVelocity I c t
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) q v
  have hadd : (fun s ↦ c (t + s)) = maximalGeodesic I M (c t) w := funext fun s ↦ by
    have h := maximalGeodesic_add (I := I) (M := M) (p := q) (v := v)
      (hI ▸ mem_univ t) (hI ▸ mem_univ (t + s))
    rwa [hI, curveVelocityWithin_univ] at h
  have h0 : maximalGeodesic I M (c t) w 0 = c t := maximalGeodesic_zero _ _
  have hvel0 :
      (h0 ▸ curveVelocity I (maximalGeodesic I M (c t) w) 0 : TangentSpace I (c t)) = w := by
    have htr : ∀ (x : M) (hx : x = c t) (u : TangentSpace I x),
        HEq (hx ▸ u : TangentSpace I (c t)) u :=
      fun _ hx _ ↦ by subst hx; rfl
    have hv := (isGeodesicCurveOnFrom_maximalGeodesic (c t) w).velocity_heq
    rw [geodesicInterval_eq_univ_of_completeSpace, curveVelocityWithin_univ] at hv
    exact eq_of_heq ((htr _ h0 _).trans hv)
  have hsec := hasDerivAt_deriv_comp_geodesic_eq_hessian hf (isGeodesicCurve_maximalGeodesic _ w) h0
  rw [hvel0, ← hadd, show deriv (f ∘ fun s ↦ c (t + s)) = fun s ↦ deriv (f ∘ c) (t + s) from
    funext fun s ↦ deriv_comp_const_add (f ∘ c) t s] at hsec
  have h1 := hsec.deriv; rw [deriv_comp_const_add (deriv (f ∘ c)) t 0, add_zero] at h1; exact h1

/-- On a Hadamard manifold, the distance function `dist p` is `C^∞` at every point `z ≠ p`. -/
theorem contMDiffAt_dist_hadamard (hK : HasNonposSectionalCurvature I M)
    {p z : M} (hnez : z ≠ p) : ContMDiffAt I 𝓘(ℝ) ∞ (dist p) z :=
  contMDiffAt_dist_of_mem_ball_ne
    (isNormalDomain_ball_of_hasNonposSectionalCurvature hK p (by positivity : 0 < dist p z + 1))
    (by rw [Metric.mem_ball, dist_comm]; linarith) hnez

/-- On a Hadamard manifold, the gradient of `dist p` at `z ≠ p` equals `-hadamardDir hK z p`. -/
theorem mgradient_dist_eq_neg_hadamardDir (hK : HasNonposSectionalCurvature I M)
    {p z : M} (hnez : z ≠ p) : mgradient I (dist p) z = -hadamardDir hK z p := by
  set s := dist p z; set u := hadamardDir hK p z
  have hgrad := mgradient_dist_eq_curveVelocity
    (isNormalDomain_ball_of_hasNonposSectionalCurvature hK p (by positivity : 0 < s + 1))
    (norm_hadamardDir hK hnez.symm) (dist_pos.mpr hnez.symm) (lt_add_one s)
  rw [show (fun t : ℝ ↦ riemannianExp I M p (t • u)) = maximalGeodesic I M p u from
    funext fun t ↦ riemannianExp_smul p u t] at hgrad
  have hneg := congrArg Neg.neg (hadamardDir_neg_eq hK p z); rw [← map_neg, neg_neg] at hneg
  have htr : ∀ (q₁ q₂ : M) (h₁ : q₁ = z) (h₂ : q₂ = z)
      (v₁ : TangentSpace I q₁) (v₂ : TangentSpace I q₂),
      mgradient I (dist p) q₁ = v₁ → -hadamardDir hK z p = tangentSpaceCast I q₂ z v₂ →
      HEq v₁ v₂ → mgradient I (dist p) z = -hadamardDir hK z p := by
    rintro _ _ rfl rfl v₁ v₂ hg hd hv
    cases eq_of_heq hv; rw [hg, hd]; exact (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v₁)).symm
  exact htr _ _ ((riemannianExp_smul p u s).trans (maximalGeodesic_hadamardDir_dist hK p z))
    (maximalGeodesic_hadamardDir_dist hK p z) _ _ hgrad hneg HEq.rfl

/-- **Global eikonal identity on a Hadamard manifold:** `‖mgradient I (dist p) z‖ = 1` (`z ≠ p`). -/
theorem norm_mgradient_dist_hadamard (hK : HasNonposSectionalCurvature I M)
    {p z : M} (hnez : z ≠ p) : ‖mgradient I (dist p) z‖ = 1 := by
  rw [mgradient_dist_eq_neg_hadamardDir hK hnez, norm_neg, norm_hadamardDir hK hnez]

/-- On a Hadamard manifold, `hessian I (dist p) z (mgradient I (dist p) z) V = 0` for `z ≠ p`. -/
theorem hessian_dist_mgradient_hadamard (hK : HasNonposSectionalCurvature I M)
    {p z : M} (hnez : z ≠ p) (V : TangentSpace I z) :
    hessian I (dist p) z (mgradient I (dist p) z) V = 0 :=
  hessian_dist_mgradient_eq_zero
    (isNormalDomain_ball_of_hasNonposSectionalCurvature hK p (by positivity : 0 < dist p z + 1))
    (by rw [Metric.mem_ball, dist_comm]; linarith) hnez V

/-- **Global Euclidean lower Hessian comparison on a Hadamard manifold.** -/
theorem hessian_dist_ge_inv_dist (hK : HasNonposSectionalCurvature I M)
    {p z : M} (hnez : z ≠ p) (V : TangentSpace I z) :
    (dist p z)⁻¹ * (‖V‖ ^ 2 - ⟪V, mgradient I (dist p) z⟫_ℝ ^ 2) ≤ hessian I (dist p) z V V := by
  have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq
    (isNormalDomain_ball_of_hasNonposSectionalCurvature hK p (by positivity : 0 < dist p z + 1))
    (by rw [Metric.mem_ball, dist_comm]; linarith) hnez (fun h ↦ (lt_irrefl (0 : ℝ) h).elim)
    (fun _ _ w hli ↦ (hasNonposSectionalCurvature_iff I M).mp hK _ w _ hli) V
  rwa [curvatureCotangent_zero_left, real_inner_comm] at hcomp

/-- **Global hyperbolic lower Hessian comparison on a Hadamard manifold** under `K ≤ -κ₁²`. -/
theorem hessian_dist_ge_coth_of_hasSectionalCurvatureLe {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I M (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {p z : M} (hnez : z ≠ p) (V : TangentSpace I z) :
    κ₁ * (Real.cosh (κ₁ * dist p z) / Real.sinh (κ₁ * dist p z)) *
        (‖V‖ ^ 2 - ⟪V, mgradient I (dist p) z⟫_ℝ ^ 2) ≤ hessian I (dist p) z V V := by
  have hb_neg : -(κ₁ ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos hκ₁)
  have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq
    (isNormalDomain_ball_of_hasNonposSectionalCurvature
      (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) p (by positivity : 0 < dist p z + 1))
    (by rw [Metric.mem_ball, dist_comm]; linarith) hnez
    (fun h ↦ (not_lt_of_gt hb_neg h).elim) (fun _ _ w hli ↦ hK₁ _ w _ hli) V
  rwa [curvatureCotangent_of_neg hb_neg, neg_neg, Real.sqrt_sq hκ₁.le, real_inner_comm] at hcomp

/-- Unit-orthogonal helper for the global upper Hessian comparison bound. -/
private theorem hessian_dist_le_coth_of_unit_orth (hK : HasNonposSectionalCurvature I M)
    {κ₂ : ℝ} (hK₂ : HasSectionalCurvatureGe I M (-(κ₂ ^ 2))) (hκ₂ : 0 < κ₂)
    {p z : M} (hnez : z ≠ p) {X : TangentSpace I z} (hX1 : ‖X‖ = 1)
    (hX : ⟪mgradient I (dist p) z, X⟫_ℝ = 0) :
    hessian I (dist p) z X X ≤ κ₂ * (Real.cosh (κ₂ * dist p z) / Real.sinh (κ₂ * dist p z)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  set s := dist p z; set u := hadamardDir hK z p; set γ := maximalGeodesic I M z u
  have hs_pos : 0 < s := dist_pos.mpr hnez.symm
  have hsinh_pos : 0 < Real.sinh (κ₂ * s) := Real.sinh_pos_iff.mpr (mul_pos hκ₂ hs_pos)
  have hu : ‖u‖ = 1 := norm_hadamardDir hK hnez
  have hI_γ := geodesicInterval_eq_univ_of_completeSpace (I := I) z u
  have hγ := isGeodesicCurve_maximalGeodesic z u
  have hγ_on : IsGeodesicCurveOn I γ Set.univ := isGeodesicCurveOn_univ.mpr hγ
  have hγ_Icc : IsGeodesicCurveOn I γ (Icc 0 s) :=
    hγ_on.mono (uniqueDiffOn_Icc hs_pos) (subset_univ _)
  have hγ0 : γ 0 = z := maximalGeodesic_zero z u
  have hγs : γ s = p := by
    rw [show s = dist z p from dist_comm p z]; exact maximalGeodesic_hadamardDir_dist hK z p
  let X₀ : TangentSpace I (γ 0) := tangentSpaceCast I z (γ 0) X
  have hX₀_norm : ‖X₀‖ = 1 := by
    have h : ∀ (q : M) (hq : z = q), ‖tangentSpaceCast I z q X‖ = ‖X‖ := fun _ hq ↦ by
      subst hq; rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl X)]
    exact (h (γ 0) hγ0.symm).trans hX1
  have hX₀_orth : ⟪X₀, curveVelocity I γ 0⟫_ℝ = 0 := by
    rw [curveVelocity_maximalGeodesic_zero]
    have h : ∀ (q : M) (hq : z = q),
        ⟪tangentSpaceCast I z q X, tangentSpaceCast I z q u⟫_ℝ = ⟪X, u⟫_ℝ := fun _ hq ↦ by
      subst hq; rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl X),
        eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u)]
    rw [h (γ 0) hγ0.symm]
    have hX' := hX; rwa [mgradient_dist_eq_neg_hadamardDir hK hnez, inner_neg_left, neg_eq_zero,
      real_inner_comm] at hX'
  obtain ⟨E_sec, hE0, hE_smooth, hE_par, hE_seg⟩ := hγ.exists_parallelSection_univ 0 X₀
  have hE_unit : ∀ t ∈ Icc (0 : ℝ) s, ‖E_sec t‖ = 1 := fun t ht ↦ by
    rw [hE_seg hs_pos ht, norm_geodesicParallelSection _ hs_pos.le X₀ ht, hX₀_norm]
  have hE_orth : ∀ t ∈ Icc (0 : ℝ) s, ⟪E_sec t, curveVelocity I γ t⟫_ℝ = 0 := fun t ht ↦ by
    have hv : ∀ r ∈ Icc (0 : ℝ) s, curveVelocityWithin I γ (Icc 0 s) r = curveVelocity I γ r :=
      fun r hr ↦ by
        rw [← curveVelocityWithin_univ]
        exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hs_pos r hr)
          (hγ.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [hE_seg hs_pos ht, ← hv t ht, inner_geodesicParallelSection_curveVelocityWithin
      hγ_Icc hs_pos.le X₀ ht, hv 0 ⟨le_rfl, hs_pos.le⟩, hX₀_orth]
  let φ : ℝ → ℝ := fun t ↦ Real.sinh (κ₂ * (s - t)) / Real.sinh (κ₂ * s)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (-(κ₂ * Real.cosh (κ₂ * (s - t))) / Real.sinh (κ₂ * s)) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ κ₂ * (s - r)) (-κ₂) t := by
      simpa using ((hasDerivAt_const t s).sub (hasDerivAt_id t)).const_mul κ₂
    simpa [mul_comm, neg_mul] using
      ((Real.hasDerivAt_sinh (κ₂ * (s - t))).comp t h1).div_const (Real.sinh (κ₂ * s))
  let W : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ φ t • E_sec t
  have hW_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) :=
    ((Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const
      _).contMDiff.smul_totalSpace hE_smooth
  let F := exponentialVariation I γ W; let η := maximalGeodesic I M z X
  have hF_left : ∀ ε : ℝ, F ε 0 = η ε := fun ε ↦ by
    dsimp only [F, W, φ]; rw [exponentialVariation_apply, sub_zero, div_self hsinh_pos.ne',
      one_smul, hE0]
    have h : ∀ (q : M) (hq : z = q),
        riemannianExp I M q (ε • tangentSpaceCast I z q X) = η ε := fun _ hq ↦ by
      subst hq; rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl X), riemannianExp_smul]
    exact h (γ 0) hγ0.symm
  have hF_right : ∀ ε : ℝ, F ε s = p := fun ε ↦ by
    dsimp only [F, W, φ]; rw [exponentialVariation_apply, sub_self, mul_zero, Real.sinh_zero,
      zero_div, zero_smul, smul_zero, riemannianExp_zero, hγs]
  have hF_sm : ∀ (ε t : ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2) (ε, t) :=
    fun ε t ↦ contMDiffAt_exponentialVariation γ W (n := (⊤ : ℕ∞)) (hW_smooth t)
      (expDomain_eq_univ_of_completeSpace (I := I) (γ t) ▸ mem_univ _)
  have hbound_ε : ∀ ε : ℝ, (dist p (η ε)) ^ 2 / (2 * s) ≤ energy I (F ε) 0 s := fun ε ↦ by
    have hFε_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F ε) Set.univ :=
      (ContMDiff.of_le (fun t ↦ (hF_sm ε t).comp t
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right ε)).contMDiffAt) (by simp)).contMDiffOn
    have hle : ENNReal.ofReal (dist p (η ε)) ≤ ENNReal.ofReal √(2 * (s - 0) * energy I (F ε) 0 s) :=
      calc ENNReal.ofReal (dist p (η ε)) = edist (F ε 0) (F ε s) := by
            rw [edist_dist, dist_comm, hF_left, hF_right]
        _ ≤ pathELength I (F ε) 0 s :=
            IsRiemannianManifold.edist_le_pathELength (hFε_C1.mono (subset_univ _)) hs_pos.le
        _ ≤ ENNReal.ofReal √(2 * (s - 0) * energy I (F ε) 0 s) :=
            hFε_C1.pathELength_le_ofReal_sqrt_energy (subset_univ _)
    rw [sub_zero] at hle
    have hsq := pow_le_pow_left₀ dist_nonneg
      ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle) 2
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (energy_nonneg (F ε) hs_pos.le))] at hsq
    exact (div_le_iff₀ (by positivity : 0 < 2 * s)).mpr (by linarith)
  have hη0 : η 0 = z := maximalGeodesic_zero z X
  have heq0 : energy I (F 0) 0 s = (dist p (η 0)) ^ 2 / (2 * s) := by
    have hF0 : F 0 = γ := exponentialVariation_zero γ W
    rw [hF0, hη0, energy_maximalGeodesic (hI_γ ▸ mem_univ 0) (hI_γ ▸ mem_univ s), sub_zero, hu]
    change s * 1 ^ 2 / 2 = s ^ 2 / (2 * s); field_simp [hs_pos.ne']
  have hsec_E := hasDerivAt_deriv_energy_exponentialVariation_Icc hs_pos.le hγ_Icc
    hW_smooth.contMDiffOn
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) z :=
    (contMDiffAt_dist_hadamard hK hnez).of_le (by simp)
  have hsec_D : HasDerivAt (deriv (fun ε ↦ (dist p (η ε)) ^ 2 / (2 * s)))
      (hessian I (dist p) z X X) 0 := by
    have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I z) = X := by
      have hvel := (isGeodesicCurveOnFrom_maximalGeodesic z X).velocity_heq
      rw [geodesicInterval_eq_univ_of_completeSpace, curveVelocityWithin_univ] at hvel
      have htr : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
          HEq (hq ▸ w : TangentSpace I z) w := fun _ hq _ ↦ by subst hq; rfl
      exact eq_of_heq ((htr (η 0) hη0 _).trans hvel)
    have hhess_sq :
        hessian I (fun q ↦ (dist p q) ^ 2 / (2 * s)) z X X = hessian I (dist p) z X X := by
      have hcomp := hessian_comp (I := I) (h := fun t : ℝ ↦ t / (2 * s))
        (f := fun q ↦ (dist p q) ^ 2) (x := z) (contDiffAt_id.div_const (2 * s))
        (hdist_c2.pow 2) X X
      change hessian I ((fun t : ℝ ↦ t / (2 * s)) ∘ fun q ↦ (dist p q) ^ 2) z X X = _
      rw [hcomp, show deriv (fun t : ℝ ↦ t / (2 * s)) = fun _ ↦ 1 / (2 * s) from
          funext fun _ ↦ by simp, deriv_const, zero_mul, zero_mul, add_zero,
        hessian_sq hdist_c2 X X, ← inner_mgradient, hX, mul_zero, zero_add]
      change (1 / (2 * s)) * (2 * s * hessian I (dist p) z X X) = _; field_simp [hs_pos.ne']
    have h := hasDerivAt_deriv_comp_geodesic_eq_hessian ((hdist_c2.pow 2).div_const (2 * s))
      (isGeodesicCurve_maximalGeodesic z X) hη0
    rwa [hη_vel0, hhess_sq] at h
  have hhess_le_idx : hessian I (dist p) z X X ≤ geodesicIndexForm I γ W W 0 s := by
    let g_diff : ℝ → ℝ := fun ε ↦ energy I (F ε) 0 s - (dist p (η ε)) ^ 2 / (2 * s)
    have hE_diff : ∀ ε : ℝ, DifferentiableAt ℝ (fun r ↦ energy I (F r) 0 s) ε := fun ε ↦
      (hasDerivAt_energy_curveVelocity_fst (I := I) (F := F) (a := 0) (b := s) (u := ε)
        fun t _ ↦ (hF_sm ε t).of_le (by simp)).differentiableAt
    have hD_c2 : ContDiffAt ℝ 2 (fun r ↦ (dist p (η r)) ^ 2 / (2 * s)) 0 :=
      contMDiffAt_iff_contDiffAt.mp ((hη0.symm ▸ ((hdist_c2.pow 2).div_const (2 * s))).comp 0
        ((isGeodesicCurve_maximalGeodesic z X).contMDiff_infty.contMDiffAt.of_le (by simp)))
    obtain ⟨U, hU_nhds, hU_c1⟩ := hD_c2.contDiffOn (m := 1) (by norm_num) (by simp)
    have hderiv_sub : deriv g_diff =ᶠ[𝓝 0] fun ε ↦
        deriv (fun r ↦ energy I (F r) 0 s) ε - deriv (fun r ↦ (dist p (η r)) ^ 2 / (2 * s)) ε := by
      filter_upwards [(hU_c1.differentiableOn one_ne_zero).eventually_differentiableAt hU_nhds]
        with ε h2
      exact deriv_sub (hE_diff ε) h2
    have hcont_g : ContinuousAt g_diff 0 := (hE_diff 0).continuousAt.sub
      ((((continuous_const.dist (isGeodesicCurve_maximalGeodesic z X).contMDiff_infty.continuous
        ).pow 2).div_const (2 * s)).continuousAt)
    have hnn := TauCeti.deriv_deriv_nonneg_of_isLocalMin hcont_g
      (Filter.Eventually.of_forall fun ε ↦ by
        change g_diff 0 ≤ g_diff ε; dsimp only [g_diff]; rw [heq0, sub_self]
        exact sub_nonneg.mpr (hbound_ε ε))
    rw [((hsec_E.sub hsec_D).congr_of_eventuallyEq hderiv_sub).deriv] at hnn; linarith
  have hDW : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) γ W t =
      (-(κ₂ * Real.cosh (κ₂ * (s - t))) / Real.sinh (κ₂ * s)) • E_sec t := fun t ↦ by
    have hsmul := CovariantDerivative.alongCurveWithin_smul (leviCivitaConnection I M) (γ := γ)
      (V := E_sec) φ Set.univ (hφ_deriv t).differentiableAt.differentiableWithinAt
      (differentiableAt_sectionCoord γ E_sec ((hE_smooth t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
    rwa [alongCurveWithin_univ, alongCurveWithin_univ, derivWithin_univ, (hφ_deriv t).deriv,
      hE_par t, smul_zero, add_zero] at hsmul
  let rhs_fun : ℝ → ℝ := fun t ↦
    (κ₂ ^ 2 * Real.cosh (κ₂ * (s - t)) ^ 2 + κ₂ ^ 2 * Real.sinh (κ₂ * (s - t)) ^ 2) /
      Real.sinh (κ₂ * s) ^ 2
  have hlhs_cont : Continuous (fun t ↦
      ⟪alongCurve (leviCivitaConnection I M) γ W t, alongCurve (leviCivitaConnection I M) γ W t⟫_ℝ -
      ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (W t) (curveVelocity I γ t)
        (curveVelocity I γ t), W t⟫_ℝ) := by
    have hDW_cont : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (γ t) (alongCurve (leviCivitaConnection I M) γ W t)) Set.univ :=
      ((((contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.sub
        contDiff_id)))).neg).div_const _).contMDiff.smul_totalSpace hE_smooth
        ).continuous.continuousOn.congr fun t _ ↦ congrArg (TotalSpace.mk' E (γ t)) (hDW t)
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) Set.univ := by
      simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ Set.univ),
        curveVelocityWithin_univ] using hγ_on.contMDiffOn_curveVelocityLiftWithin_infty
    rw [← continuousOn_univ]
    exact (continuousOn_inner_sectionAlong hDW_cont hDW_cont).sub (continuousOn_inner_sectionAlong
      (contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M) hW_smooth.contMDiffOn
        hvel_sm hvel_sm).continuousOn hW_smooth.continuous.continuousOn)
  have hint_le : geodesicIndexForm I γ W W 0 s ≤ ∫ t in (0 : ℝ)..s, rhs_fun t := by
    rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ (uIcc 0 s))
      (hW_smooth.of_le (by simp)).contMDiffOn (hW_smooth.of_le (by simp)).contMDiffOn]
    refine intervalIntegral.integral_mono_on hs_pos.le (hlhs_cont.intervalIntegrable 0 s)
      ((by fun_prop : Continuous rhs_fun).intervalIntegrable 0 s) fun t ht ↦ ?_
    have h1 : ⟪alongCurve (leviCivitaConnection I M) γ W t,
        alongCurve (leviCivitaConnection I M) γ W t⟫_ℝ =
        κ₂ ^ 2 * Real.cosh (κ₂ * (s - t)) ^ 2 / Real.sinh (κ₂ * s) ^ 2 := by
      rw [hDW t, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hE_unit t ht]; ring
    have hdet : (Matrix.gram ℝ ![W t, curveVelocity I γ t]).det =
        Real.sinh (κ₂ * (s - t)) ^ 2 / Real.sinh (κ₂ * s) ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_curveVelocity_maximalGeodesic, hu, one_pow, mul_one,
        show ⟪W t, curveVelocity I γ t⟫_ℝ = 0 by dsimp only [W]; rw [real_inner_smul_left,
          hE_orth t ht, mul_zero], zero_pow two_ne_zero, sub_zero]
      dsimp only [W, φ]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hE_unit t ht]; ring
    have hR_ge := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (γ t) (curveVelocity I γ t) (-(κ₂ ^ 2))).mp
      (fun w hli ↦ hK₂ (γ t) w (curveVelocity I γ t) hli) (W t)
    rw [hdet] at hR_ge; dsimp only [rhs_fun]; rw [h1]; linarith [show
      (κ₂ ^ 2 * Real.cosh (κ₂ * (s - t)) ^ 2 + κ₂ ^ 2 * Real.sinh (κ₂ * (s - t)) ^ 2) /
        Real.sinh (κ₂ * s) ^ 2 =
      κ₂ ^ 2 * Real.cosh (κ₂ * (s - t)) ^ 2 / Real.sinh (κ₂ * s) ^ 2 -
        -(κ₂ ^ 2) * (Real.sinh (κ₂ * (s - t)) ^ 2 / Real.sinh (κ₂ * s) ^ 2) by ring]
  let Ψ : ℝ → ℝ := fun t ↦
    -(κ₂ * (Real.sinh (κ₂ * (s - t)) * Real.cosh (κ₂ * (s - t))) / Real.sinh (κ₂ * s) ^ 2)
  have hint_eq : ∫ t in (0 : ℝ)..s, rhs_fun t =
      κ₂ * (Real.cosh (κ₂ * s) / Real.sinh (κ₂ * s)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Ψ) (fun t _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ κ₂ * (s - r)) (-κ₂) t := by
          simpa using ((hasDerivAt_const t s).sub (hasDerivAt_id t)).const_mul κ₂
        exact (((((Real.hasDerivAt_sinh (κ₂ * (s - t))).comp t hlin).mul
          ((Real.hasDerivAt_cosh (κ₂ * (s - t))).comp t hlin)).const_mul κ₂).div_const
          (Real.sinh (κ₂ * s) ^ 2)).neg
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by dsimp only [rhs_fun, Function.comp_def]; ring))
      ((by fun_prop : Continuous rhs_fun).intervalIntegrable 0 s)]
    dsimp only [Ψ]
    rw [sub_self, mul_zero, Real.sinh_zero, zero_mul, mul_zero, zero_div, neg_zero, zero_sub,
      sub_zero, neg_neg]; field_simp [hsinh_pos.ne']
  exact hhess_le_idx.trans (hint_le.trans_eq hint_eq)

/-- **Global hyperbolic upper Hessian comparison on a Hadamard manifold** under `K ≥ -κ₂²`. -/
theorem hessian_dist_le_coth_of_hasSectionalCurvatureGe (hK : HasNonposSectionalCurvature I M)
    {κ₂ : ℝ} (hK₂ : HasSectionalCurvatureGe I M (-(κ₂ ^ 2))) (hκ₂ : 0 < κ₂)
    {p z : M} (hnez : z ≠ p) (V : TangentSpace I z) :
    hessian I (dist p) z V V ≤
      κ₂ * (Real.cosh (κ₂ * dist p z) / Real.sinh (κ₂ * dist p z)) *
        (‖V‖ ^ 2 - ⟪V, mgradient I (dist p) z⟫_ℝ ^ 2) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set g := mgradient I (dist p) z; set c := ⟪V, g⟫_ℝ; set X := V - c • g
  have hg1 : ‖g‖ = 1 := norm_mgradient_dist_hadamard hK hnez
  have hX_orth : ⟪g, X⟫_ℝ = 0 := by
    dsimp only [X, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg1, one_pow, mul_one,
      real_inner_comm g V, sub_self]
  have hX_sq : ‖X‖ ^ 2 = ‖V‖ ^ 2 - c ^ 2 := by
    dsimp only [X]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hg1, mul_one, sq_abs, real_inner_smul_right]
    change ‖V‖ ^ 2 - 2 * (c * c) + c ^ 2 = _; ring
  have hhess_eq : hessian I (dist p) z V V = hessian I (dist p) z X X := by
    have hgX := hessian_dist_mgradient_hadamard hK hnez X
    have hXg := (hessian_symm z ((contMDiffAt_dist_hadamard hK hnez).of_le (by simp)) X g).trans hgX
    conv_lhs => rw [show V = X + c • g by dsimp only [X]; abel]
    rw [hessian_add_left, hessian_add_right, hessian_add_right, hessian_smul_left,
      hessian_smul_left, hessian_smul_right, hessian_smul_right, hgX, hXg,
      hessian_dist_mgradient_hadamard hK hnez g]; ring
  rw [hhess_eq, ← hX_sq]
  rcases eq_or_ne X 0 with hX0 | hX0
  · rw [hX0, hessian_zero_left, norm_zero, zero_pow two_ne_zero, mul_zero]
  · set u := (‖X‖⁻¹) • X
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hX0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX0)]
    have hscale : hessian I (dist p) z X X = hessian I (dist p) z u u * ‖X‖ ^ 2 := by
      conv_lhs => rw [show X = ‖X‖ • u by dsimp only [u]; rw [smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX0), one_smul]]
      rw [hessian_smul_left, hessian_smul_right]; ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_right (hessian_dist_le_coth_of_unit_orth hK hK₂ hκ₂ hnez hu1
      (by rw [real_inner_smul_right, hX_orth, mul_zero])) (sq_nonneg _)

/-! ### 3. Euclidean Comparison, `IsCATZeroSpace`, Convexity, Foot Projection, and Angle Sum -/

/-- First and second derivatives of `t ↦ dist p (maximalGeodesic I M q v t) ^ 2 / 2`. -/
private theorem half_dist_sq_maximalGeodesic_calculus (hK : HasNonposSectionalCurvature I M)
    (p q : M) (v : TangentSpace I q) :
    ContDiff ℝ ∞ (fun t ↦ dist p (maximalGeodesic I M q v t) ^ 2 / 2) ∧
      (∀ t : ℝ, deriv (fun s ↦ dist p (maximalGeodesic I M q v s) ^ 2 / 2) t =
        -⟪hadamardLog hK (maximalGeodesic I M q v t) p,
          curveVelocity I (maximalGeodesic I M q v) t⟫_ℝ) ∧
      (∀ t : ℝ, ‖v‖ ^ 2 ≤
        deriv (deriv (fun s ↦ dist p (maximalGeodesic I M q v s) ^ 2 / 2)) t) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set c := maximalGeodesic I M q v; set h : ℝ → ℝ := fun t ↦ dist p (c t) ^ 2 / 2
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ dist p x ^ 2 / 2) := by
    rw [show (fun x : M ↦ dist p x ^ 2 / 2) = fun x ↦ ‖hadamardLog hK p x‖ ^ 2 / 2 from
      funext fun x ↦ by rw [norm_hadamardLog]]
    exact (((contDiff_norm_sq ℝ).div_const 2).contMDiff).comp (contMDiff_hadamardLog hK p)
  have hh_smooth : ContDiff ℝ ∞ h :=
    contMDiff_iff_contDiff.mp (hf_smooth.comp (isGeodesicCurve_maximalGeodesic q v).contMDiff_infty)
  have hd_ne : ∀ t : ℝ, c t ≠ p →
      deriv h t = -⟪hadamardLog hK (c t) p, curveVelocity I c t⟫_ℝ ∧
        ‖v‖ ^ 2 ≤ deriv (deriv h) t := fun t hne ↦ by
    have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) (c t) :=
      (contMDiffAt_dist_hadamard hK hne).of_le (by simp)
    have hd1 : deriv h t = -⟪hadamardLog hK (c t) p, curveVelocity I c t⟫_ℝ := by
      have h1 := ((hasDerivAt_comp_geodesic (hdist_c2.mdifferentiableAt two_ne_zero)).pow 2
        |>.div_const 2).congr_deriv (by ring : 2 * dist p (c t) ^ (2 - 1) * _ / 2 =
          dist p (c t) * ⟪mgradient I (dist p) (c t), curveVelocity I c t⟫_ℝ)
      rw [show deriv h t = _ from h1.deriv, mgradient_dist_eq_neg_hadamardDir hK hne,
        inner_neg_left, mul_neg, ← real_inner_smul_left, dist_comm, dist_smul_hadamardDir]
    have hsec : deriv (deriv h) t = hessian I (fun x ↦ dist p x ^ 2 / 2) (c t)
        (curveVelocity I c t) (curveVelocity I c t) :=
      deriv_deriv_comp_maximalGeodesic_eq_hessian
        ((hf_smooth.contMDiffAt (x := c t)).of_le (by simp))
    have hhess_half : hessian I (fun x ↦ dist p x ^ 2 / 2) (c t)
        (curveVelocity I c t) (curveVelocity I c t) =
        ⟪curveVelocity I c t, mgradient I (dist p) (c t)⟫_ℝ ^ 2 +
          dist p (c t) * hessian I (dist p) (c t) (curveVelocity I c t) (curveVelocity I c t) := by
      have hcomp := hessian_comp (I := I) (h := fun r : ℝ ↦ r / 2) (f := fun x ↦ dist p x ^ 2)
        (x := c t) (contDiffAt_id.div_const 2) (hdist_c2.pow 2)
        (curveVelocity I c t) (curveVelocity I c t)
      change hessian I ((fun r : ℝ ↦ r / 2) ∘ fun x ↦ dist p x ^ 2) (c t) _ _ = _
      rw [hcomp, show deriv (fun r : ℝ ↦ r / 2) = fun _ ↦ 1 / 2 from funext fun _ ↦ by simp,
        deriv_const, zero_mul, zero_mul, add_zero, hessian_sq hdist_c2, ← inner_mgradient,
        real_inner_comm]; ring
    have hd_pos : 0 < dist p (c t) := dist_pos.mpr hne.symm
    have hmul := mul_le_mul_of_nonneg_left (hessian_dist_ge_inv_dist hK hne (curveVelocity I c t))
      hd_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul,
      norm_curveVelocity_maximalGeodesic] at hmul
    exact ⟨hd1, by rw [hsec, hhess_half]; linarith⟩
  refine ⟨hh_smooth, fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases eq_or_ne (c t) p with heq | hne
    · have hmin : IsLocalMin h t := Filter.Eventually.of_forall fun s ↦ by
        change h t ≤ h s; dsimp only [h]; rw [heq, dist_self, zero_pow two_ne_zero, zero_div]
        positivity
      have hz : ⟪hadamardLog hK (c t) p, curveVelocity I c t⟫_ℝ = 0 := by
        have h : ∀ (x : M) (hx : x = p) (w : TangentSpace I x),
            ⟪hadamardLog hK x p, w⟫_ℝ = 0 := fun _ hx _ ↦ by
          subst hx; rw [hadamardLog_self, inner_zero_left]
        exact h (c t) heq _
      rw [hmin.deriv_eq_zero, hz, neg_zero]
    · exact (hd_ne t hne).1
  · rcases eq_or_ne (c t) p with heq | hne
    · rcases eq_or_ne v 0 with rfl | hv0
      · rw [show h = fun _ ↦ dist p q ^ 2 / 2 from funext fun s ↦ by
          dsimp only [h, c]; rw [maximalGeodesic_zero_velocity], norm_zero, zero_pow two_ne_zero]
        simp
      · have htend : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine ge_of_tendsto ((((contDiff_infty_iff_deriv.mp hh_smooth).2).continuous_deriv
            (by simp)).continuousAt.tendsto.comp htend)
          (Filter.Eventually.of_forall fun n ↦ (hd_ne _ fun hEq ↦ ?_).2)
        have hd := dist_maximalGeodesic_eq_abs_mul_norm hK q v (t + 1 / ((n : ℝ) + 1)) t
        change dist (c (t + 1 / ((n : ℝ) + 1))) (c t) = _ at hd
        rw [hEq, heq, dist_self, add_sub_cancel_left] at hd
        linarith [mul_pos (abs_pos.mpr (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0))
          (norm_pos_iff.mpr hv0)]
    · exact (hd_ne t hne).2

/-- Universal quadratic lower bound for `dist p (c t) ^ 2` along any maximal geodesic. -/
private theorem dist_sq_maximalGeodesic_ge (hK : HasNonposSectionalCurvature I M)
    (p q : M) (v : TangentSpace I q) (t₀ t : ℝ) :
    dist p (maximalGeodesic I M q v t₀) ^ 2 -
        2 * ⟪hadamardLog hK (maximalGeodesic I M q v t₀) p,
          curveVelocity I (maximalGeodesic I M q v) t₀⟫_ℝ * (t - t₀) +
        ‖v‖ ^ 2 * (t - t₀) ^ 2 ≤ dist p (maximalGeodesic I M q v t) ^ 2 := by
  obtain ⟨hh_sm, hd1, hd2⟩ := half_dist_sq_maximalGeodesic_calculus hK p q v
  set h : ℝ → ℝ := fun s ↦ dist p (maximalGeodesic I M q v s) ^ 2 / 2
  let ψ : ℝ → ℝ := fun s ↦ h s - ‖v‖ ^ 2 * (s - t₀) ^ 2 / 2
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    hh_sm.sub ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const 2)
  have hψ_d1 : ∀ s : ℝ, deriv ψ s = deriv h s - ‖v‖ ^ 2 * (s - t₀) := fun s ↦ by
    have ha := (((hasDerivAt_pow 2 (s - t₀)).comp s ((hasDerivAt_id s).sub_const t₀)).const_mul
      (‖v‖ ^ 2)).div_const 2 |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring : ‖v‖ ^ 2 * (2 * (s - t₀) ^ (2 - 1) * 1) / 2 = ‖v‖ ^ 2 * (s - t₀))
    exact (((hh_sm.differentiable (by simp) s).hasDerivAt.sub ha).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
  have hψ_mono : Monotone (deriv ψ) :=
    monotone_of_deriv_nonneg ((contDiff_infty_iff_deriv.mp hψ_sm).2.differentiable (by simp))
      fun s ↦ by
        rw [show deriv ψ = fun r ↦ deriv h r - ‖v‖ ^ 2 * (r - t₀) from funext hψ_d1]
        have h2 : HasDerivAt (fun r : ℝ ↦ ‖v‖ ^ 2 * (r - t₀)) (‖v‖ ^ 2) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (‖v‖ ^ 2)
        have hd_eq : deriv (fun r ↦ deriv h r - ‖v‖ ^ 2 * (r - t₀)) s =
            deriv (deriv h) s - ‖v‖ ^ 2 :=
          ((((hh_sm.of_le (by simp)).differentiable_deriv_two s).hasDerivAt.sub h2
            ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
        rw [hd_eq]; exact sub_nonneg.mpr (hd2 s)
  let θ : ℝ → ℝ := fun s ↦ ψ s - ψ t₀ - deriv ψ t₀ * (s - t₀)
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (deriv ψ s - deriv ψ t₀) s := fun s ↦ by
    have h2 : HasDerivAt (fun r : ℝ ↦ deriv ψ t₀ * (r - t₀)) (deriv ψ t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (deriv ψ t₀)
    exact (((((hψ_sm.differentiable (by simp) s).hasDerivAt.sub (hasDerivAt_const s (ψ t₀))).sub
      h2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hθ_nonneg : 0 ≤ θ t := by
    have h0 : θ t₀ = 0 := by simp [θ]
    rcases le_total t₀ t with hle | hle
    · simpa only [h0] using monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
        (fun s _ ↦ (hθ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hθ_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hθ_deriv s).deriv]; exact sub_nonneg.mpr (hψ_mono (interior_subset hs).1))
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    · simpa only [h0] using antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
        (fun s _ ↦ (hθ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hθ_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hθ_deriv s).deriv]; exact sub_nonpos.mpr (hψ_mono (interior_subset hs).2))
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have hdψ0 : deriv ψ t₀ = -⟪hadamardLog hK (maximalGeodesic I M q v t₀) p,
      curveVelocity I (maximalGeodesic I M q v) t₀⟫_ℝ := by
    rw [hψ_d1 t₀, sub_self, mul_zero, sub_zero, hd1 t₀]
  dsimp only [θ, ψ, h] at hθ_nonneg
  rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, hdψ0] at hθ_nonneg; linarith

/-- **Euclidean Law of Cosines comparison on a Hadamard manifold.** -/
theorem dist_sq_ge_of_hasNonposSectionalCurvature (hK : HasNonposSectionalCurvature I M)
    (p₁ p₂ p₃ : M) :
    dist p₁ p₂ ^ 2 ≥ dist p₂ p₃ ^ 2 + dist p₁ p₃ ^ 2 -
      2 * dist p₂ p₃ * dist p₁ p₃ * Real.cos (hadamardAngle hK p₃ p₁ p₂) := by
  rcases eq_or_ne p₂ p₃ with rfl | h23; · simp
  set v := hadamardLog hK p₃ p₂
  have hc0 : maximalGeodesic I M p₃ v 0 = p₃ := maximalGeodesic_zero p₃ v
  have hc1 : maximalGeodesic I M p₃ v 1 = p₂ := by
    rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
  have hinn : ⟪hadamardLog hK (maximalGeodesic I M p₃ v 0) p₁,
      curveVelocity I (maximalGeodesic I M p₃ v) 0⟫_ℝ =
      dist p₃ p₁ * dist p₃ p₂ * Real.cos (hadamardAngle hK p₃ p₁ p₂) := by
    rw [curveVelocity_maximalGeodesic_zero]
    have h : ∀ (q : M) (hq : p₃ = q),
        ⟪hadamardLog hK q p₁, tangentSpaceCast I p₃ q v⟫_ℝ = ⟪hadamardLog hK p₃ p₁, v⟫_ℝ :=
      fun _ hq ↦ by subst hq; rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v)]
    rw [h _ hc0.symm]
    exact inner_hadamardLog_eq_mul_cos_hadamardAngle hK p₃ p₁ p₂
  have hquad := dist_sq_maximalGeodesic_ge hK p₁ p₃ v 0 1
  rw [hinn, hc0, hc1, norm_hadamardLog hK, sub_zero, mul_one, one_pow, mul_one, dist_comm p₃ p₁,
    dist_comm p₃ p₂] at hquad
  linarith

/-- **Every Hadamard manifold is a `CAT(0)` metric space.** -/
theorem isCATZeroSpace_of_hasNonposSectionalCurvature (hK : HasNonposSectionalCurvature I M) :
    TauCeti.IsCATZeroSpace M := by
  have hseg : ∀ x y : M, TauCeti.IsGeodesicSegment (maximalGeodesic I M x (hadamardLog hK x y))
      x y := fun x y ↦
    { source := maximalGeodesic_zero x _
      target := by rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
      dist_eq := fun _ _ _ _ ↦ by
        rw [dist_maximalGeodesic_eq_abs_mul_norm hK, norm_hadamardLog hK] }
  have _ : TauCeti.IsGeodesicSpace M := ⟨fun x y ↦ ⟨_, hseg x y⟩⟩
  rw [TauCeti.isCATZeroSpace_iff_dist_sq_le]
  intro γ x y hγ z t ht; set v := hadamardLog hK x y
  have hγt_eq : γ t = maximalGeodesic I M x v t := by
    have hU := isNormalDomain_ball_of_hasNonposSectionalCurvature hK x
      (by positivity : 0 < dist x y + 1)
    have hpt := hU.eq_riemannianExp_smul_of_dist_add_dist_le Subset.rfl
      (by rw [mem_ball_zero_iff, norm_hadamardLog hK]; linarith)
      (by rw [riemannianExp_hadamardLog, hγ.dist_source_apply ht, hγ.dist_apply_target ht,
        norm_hadamardLog hK]; linarith)
    rw [hpt, hγ.dist_source_apply ht, norm_hadamardLog hK]
    rcases eq_or_ne x y with rfl | hxy
    · simp [v]
    · rw [mul_div_cancel_right₀ t (dist_ne_zero.mpr hxy), riemannianExp_smul]
  rw [hγt_eq]
  have h0 := dist_sq_maximalGeodesic_ge hK z x v t 0
  have h1 := dist_sq_maximalGeodesic_ge hK z x v t 1
  rw [(hseg x y).source, norm_hadamardLog hK] at h0
  rw [(hseg x y).target, norm_hadamardLog hK] at h1
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h1 ht.1]

/-- **Joint convexity of distance between two maximal geodesics on a Hadamard manifold.** -/
theorem convexOn_dist_maximalGeodesic_prod (hK : HasNonposSectionalCurvature I M)
    (p₁ p₂ : M) (v₁ : TangentSpace I p₁) (v₂ : TangentSpace I p₂) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ))
      (fun q : ℝ × ℝ ↦ dist (maximalGeodesic I M p₁ v₁ q.1) (maximalGeodesic I M p₂ v₂ q.2)) := by
  let _ := isCATZeroSpace_of_hasNonposSectionalCurvature hK
  refine ⟨convex_univ, fun ⟨t₀, s₀⟩ _ ⟨t₁, s₁⟩ _ a b ha hb hab ↦ ?_⟩
  have mkSeg : ∀ (p : M) (v : TangentSpace I p) (r₀ r₁ : ℝ),
      TauCeti.IsGeodesicSegment (fun u ↦ maximalGeodesic I M p v ((1 - u) * r₀ + u * r₁))
        (maximalGeodesic I M p v r₀) (maximalGeodesic I M p v r₁) := fun p v r₀ r₁ ↦
    { source := by simp
      target := by simp
      dist_eq := fun u _ w _ ↦ by
        rw [dist_maximalGeodesic_eq_abs_mul_norm hK, dist_maximalGeodesic_eq_abs_mul_norm hK,
          show ((1 - u) * r₀ + u * r₁) - ((1 - w) * r₀ + w * r₁) = (u - w) * (r₁ - r₀) by ring,
          abs_mul, abs_sub_comm r₁ r₀, mul_assoc] }
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, show a = 1 - b by linarith] using
    (mkSeg p₁ v₁ t₀ t₁).dist_le_add (mkSeg p₂ v₂ s₀ s₁) ⟨hb, by linarith⟩

/-- **Convexity of distance between two synchronously parametrized maximal geodesics.** -/
theorem convexOn_dist_maximalGeodesic (hK : HasNonposSectionalCurvature I M)
    (p₁ p₂ : M) (v₁ : TangentSpace I p₁) (v₂ : TangentSpace I p₂) :
    ConvexOn ℝ (Set.univ : Set ℝ)
      (fun t : ℝ ↦ dist (maximalGeodesic I M p₁ v₁ t) (maximalGeodesic I M p₂ v₂ t)) :=
  ⟨convex_univ, fun t₀ _ t₁ _ a b ha hb hab ↦ by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      (convexOn_dist_maximalGeodesic_prod hK p₁ p₂ v₁ v₂).2 (mem_univ (t₀, t₀)) (mem_univ (t₁, t₁))
        ha hb hab⟩

/-- **Convexity of the point-to-geodesic distance along a maximal geodesic.** -/
theorem convexOn_infDist_maximalGeodesic (hK : HasNonposSectionalCurvature I M)
    (p₁ p₂ : M) (v₁ : TangentSpace I p₁) (v₂ : TangentSpace I p₂) :
    ConvexOn ℝ (Set.univ : Set ℝ)
      (fun t : ℝ ↦ Metric.infDist (maximalGeodesic I M p₁ v₁ t)
        (Set.range (maximalGeodesic I M p₂ v₂))) := by
  have hprod := convexOn_dist_maximalGeodesic_prod hK p₁ p₂ v₁ v₂
  have hne : (Set.range (maximalGeodesic I M p₂ v₂)).Nonempty := ⟨p₂, 0, maximalGeodesic_zero p₂ v₂⟩
  refine ⟨convex_univ, fun t₀ _ t₁ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨s₀, rfl⟩, hs₀⟩ := (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (Metric.infDist (maximalGeodesic I M p₁ v₁ t₀) _) hε)
  obtain ⟨_, ⟨s₁, rfl⟩, hs₁⟩ := (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (Metric.infDist (maximalGeodesic I M p₁ v₁ t₁) _) hε)
  have hconv := hprod.2 (mem_univ (t₀, s₀)) (mem_univ (t₁, s₁)) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
  have hle_inf : Metric.infDist (maximalGeodesic I M p₁ v₁ (a * t₀ + b * t₁))
      (Set.range (maximalGeodesic I M p₂ v₂)) ≤
      dist (maximalGeodesic I M p₁ v₁ (a * t₀ + b * t₁))
        (maximalGeodesic I M p₂ v₂ (a * s₀ + b * s₁)) :=
    Metric.infDist_le_dist_of_mem ⟨a * s₀ + b * s₁, rfl⟩
  nlinarith [mul_le_mul_of_nonneg_left hs₀.le ha, mul_le_mul_of_nonneg_left hs₁.le hb]

/-- **Existence and uniqueness of the foot-point parameter along a unit-speed maximal geodesic.** -/
theorem existsUnique_geodesicFootParam (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) :
    ∃! s₀ : ℝ, ∀ s : ℝ,
      dist p (maximalGeodesic I M q u s₀) ≤ dist p (maximalGeodesic I M q u s) := by
  set R := 2 * dist p q + 1; have hR_nn : 0 ≤ R := by positivity
  obtain ⟨s₀, _, hs₀_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith))
    (continuous_const.dist (isGeodesicCurve_maximalGeodesic q u).contMDiff_infty.continuous
      ).continuousOn
  have hs₀_le_q : dist p (maximalGeodesic I M q u s₀) ≤ dist p q := by
    simpa [maximalGeodesic_zero] using hs₀_min ⟨by linarith, hR_nn⟩
  have hs₀_global : ∀ s : ℝ,
      dist p (maximalGeodesic I M q u s₀) ≤ dist p (maximalGeodesic I M q u s) := fun s ↦ by
    by_cases hs : s ∈ Icc (-R) R
    · exact hs₀_min hs
    · rw [mem_Icc, not_and_or] at hs; push Not at hs
      have habs : R < |s| := hs.elim (fun h ↦ by rw [abs_of_neg (by linarith)]; linarith)
        (fun h ↦ by rw [abs_of_pos (by linarith)]; exact h)
      have htri := dist_triangle (maximalGeodesic I M q u 0) p (maximalGeodesic I M q u s)
      have hline := isIsometricLine_maximalGeodesic_of_unit hK hu 0 s
      rw [maximalGeodesic_zero, zero_sub, abs_neg] at hline
      rw [maximalGeodesic_zero, dist_comm q p] at htri; exact hs₀_le_q.trans (by linarith)
  refine ⟨s₀, hs₀_global, fun s₁ hs₁ ↦ ?_⟩
  obtain ⟨_, hd1, _⟩ := half_dist_sq_maximalGeodesic_calculus hK p q u
  have hmin_sq : IsLocalMin (fun s ↦ dist p (maximalGeodesic I M q u s) ^ 2 / 2) s₀ :=
    Filter.Eventually.of_forall fun s ↦ by
      change dist p _ ^ 2 / 2 ≤ dist p _ ^ 2 / 2
      nlinarith [hs₀_global s, dist_nonneg (x := p) (y := maximalGeodesic I M q u s₀)]
  have h0 := hmin_sq.deriv_eq_zero; rw [hd1 s₀, neg_eq_zero] at h0
  have hquad := dist_sq_maximalGeodesic_ge hK p q u s₀ s₁
  rw [h0, hu, le_antisymm (hs₁ s₀) (hs₀_global s₁)] at hquad
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s₁ - s₀)]))

/-- The **foot-point parameter** of `p` along `maximalGeodesic I M q u` (`‖u‖ = 1`). -/
def geodesicFootParam (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) : ℝ :=
  (existsUnique_geodesicFootParam hK p q hu).choose

/-- Definitional formula for `geodesicFootParam`. -/
theorem geodesicFootParam_def (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) :
    geodesicFootParam hK p q hu = (existsUnique_geodesicFootParam hK p q hu).choose := by rfl

/-- The **foot-point projection** of `p` onto `maximalGeodesic I M q u` (`‖u‖ = 1`). -/
def geodesicFootProj (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) : M :=
  maximalGeodesic I M q u (geodesicFootParam hK p q hu)

/-- Definitional formula for `geodesicFootProj`. -/
theorem geodesicFootProj_def (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) :
    geodesicFootProj hK p q hu = maximalGeodesic I M q u (geodesicFootParam hK p q hu) := by rfl

/-- The foot-point projection minimizes distance from `p` along the geodesic. -/
theorem dist_geodesicFootProj_le (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) (s : ℝ) :
    dist p (geodesicFootProj hK p q hu) ≤ dist p (maximalGeodesic I M q u s) :=
  (existsUnique_geodesicFootParam hK p q hu).choose_spec.1 s

/-- **Orthogonality characterization of the foot-point parameter.** -/
theorem geodesicFootParam_eq_iff_inner_hadamardLog_eq_zero (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) (s₀ : ℝ) :
    s₀ = geodesicFootParam hK p q hu ↔
      ⟪hadamardLog hK (maximalGeodesic I M q u s₀) p,
        curveVelocity I (maximalGeodesic I M q u) s₀⟫_ℝ = 0 := by
  constructor
  · rintro rfl
    obtain ⟨_, hd1, _⟩ := half_dist_sq_maximalGeodesic_calculus hK p q u
    have hmin : IsLocalMin (fun s ↦ dist p (maximalGeodesic I M q u s) ^ 2 / 2)
        (geodesicFootParam hK p q hu) := Filter.Eventually.of_forall fun s ↦ by
      have hle := dist_geodesicFootProj_le hK p q hu s; rw [geodesicFootProj_def] at hle
      change dist p _ ^ 2 / 2 ≤ dist p _ ^ 2 / 2
      nlinarith [dist_nonneg (x := p) (y := maximalGeodesic I M q u (geodesicFootParam hK p q hu))]
    have h0 := hmin.deriv_eq_zero; rwa [hd1, neg_eq_zero] at h0
  · intro horth
    refine (existsUnique_geodesicFootParam hK p q hu).choose_spec.2 s₀ fun s ↦ ?_
    have hquad := dist_sq_maximalGeodesic_ge hK p q u s₀ s; rw [horth, hu] at hquad
    nlinarith [sq_nonneg (s - s₀), dist_nonneg (x := p) (y := maximalGeodesic I M q u s₀),
      dist_nonneg (x := p) (y := maximalGeodesic I M q u s)]

/-- **Strong convexity bound around the foot-point projection.** -/
theorem dist_sq_ge_add_sq_sub_geodesicFootParam (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1) (s : ℝ) :
    dist p (geodesicFootProj hK p q hu) ^ 2 + (s - geodesicFootParam hK p q hu) ^ 2 ≤
      dist p (maximalGeodesic I M q u s) ^ 2 := by
  have horth := (geodesicFootParam_eq_iff_inner_hadamardLog_eq_zero hK p q hu
    (geodesicFootParam hK p q hu)).mp rfl
  have hquad := dist_sq_maximalGeodesic_ge hK p q u (geodesicFootParam hK p q hu) s
  rw [horth, hu] at hquad; rw [geodesicFootProj_def]; linarith

/-- Away from the foot-point projection, the geodesic from `p` to `geodesicFootProj` meets `c` at
right angle `π / 2`. -/
theorem hadamardAngle_geodesicFootProj_eq_pi_div_two (hK : HasNonposSectionalCurvature I M)
    (p q : M) {u : TangentSpace I q} (hu : ‖u‖ = 1)
    (hp : p ≠ geodesicFootProj hK p q hu) {s : ℝ} (hs : s ≠ geodesicFootParam hK p q hu) :
    hadamardAngle hK (geodesicFootProj hK p q hu) p (maximalGeodesic I M q u s) = Real.pi / 2 := by
  set s₀ := geodesicFootParam hK p q hu
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) q u
  have hadd := maximalGeodesic_add (I := I) (M := M) (p := q) (v := u)
    (hI ▸ mem_univ s₀) (hI ▸ mem_univ (s₀ + (s - s₀)))
  rw [add_sub_cancel, hI, curveVelocityWithin_univ] at hadd
  have hlog_cs : hadamardLog hK (maximalGeodesic I M q u s₀) (maximalGeodesic I M q u s) =
      (s - s₀) • curveVelocity I (maximalGeodesic I M q u) s₀ := by
    have h1 := hadamardLog_riemannianExp hK (maximalGeodesic I M q u s₀)
      ((s - s₀) • curveVelocity I (maximalGeodesic I M q u) s₀)
    rwa [riemannianExp_smul, ← hadd] at h1
  have hcs_ne : maximalGeodesic I M q u s ≠ maximalGeodesic I M q u s₀ := fun hEq ↦ by
    have hd := isIsometricLine_maximalGeodesic_of_unit hK hu s s₀
    rw [hEq, dist_self] at hd; exact hs (sub_eq_zero.mp (abs_eq_zero.mp hd.symm))
  have horth := (geodesicFootParam_eq_iff_inner_hadamardLog_eq_zero hK p q hu s₀).mp rfl
  rw [geodesicFootProj_def] at hp ⊢
  rw [hadamardAngle_eq_angle_hadamardDir hK hp hcs_ne,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    hadamardDir_def, hadamardDir_def, real_inner_smul_left, real_inner_smul_right, hlog_cs,
    real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero]

/-- **Triangle angle-sum bound on a Hadamard manifold.** -/
theorem hadamardAngle_sum_le_pi (hK : HasNonposSectionalCurvature I M)
    {p₁ p₂ p₃ : M} (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h31 : p₃ ≠ p₁) :
    hadamardAngle hK p₁ p₂ p₃ + hadamardAngle hK p₂ p₃ p₁ + hadamardAngle hK p₃ p₁ p₂ ≤
      Real.pi := by
  set a := dist p₂ p₃; set b := dist p₁ p₃; set c := dist p₁ p₂
  have ha : 0 < a := dist_pos.mpr h23; have hb : 0 < b := dist_pos.mpr h31.symm
  have hc : 0 < c := dist_pos.mpr h12
  have hab : c ≤ a + b := by linarith [dist_triangle p₁ p₃ p₂, dist_comm p₃ p₂]
  have hbc : a ≤ b + c := by linarith [dist_triangle p₂ p₁ p₃, dist_comm p₂ p₁]
  have hca : b ≤ c + a := by linarith [dist_triangle p₁ p₂ p₃]
  set X := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)
  set Y := (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)
  set Z := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
  have hX_ge : -1 ≤ X := (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (b + c - a)])
  have hX_le : X ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (b - c)])
  have hY_ge : -1 ≤ Y := (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (c + a - b)])
  have hY_le : Y ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (c - a)])
  have hα : ∀ (x y z : M) (r : ℝ), r ≤ Real.cos (hadamardAngle hK x y z) →
      hadamardAngle hK x y z ≤ Real.arccos r := fun x y z r hr ↦ by
    simpa only [Real.arccos_cos (hadamardAngle_nonneg hK x y z) (hadamardAngle_le_pi hK x y z)]
      using Real.arccos_le_arccos hr
  have hα1 := hα p₁ p₂ p₃ X ((div_le_iff₀ (by positivity)).mpr (by
    have h := dist_sq_ge_of_hasNonposSectionalCurvature hK p₂ p₃ p₁
    rw [dist_comm p₃ p₁, dist_comm p₂ p₁] at h; linarith))
  have hα2 := hα p₂ p₃ p₁ Y ((div_le_iff₀ (by positivity)).mpr (by
    have h := dist_sq_ge_of_hasNonposSectionalCurvature hK p₃ p₁ p₂
    rw [dist_comm p₃ p₁, dist_comm p₃ p₂] at h; linarith))
  have hα3 := hα p₃ p₁ p₂ Z ((div_le_iff₀ (by positivity)).mpr
    (by linarith [dist_sq_ge_of_hasNonposSectionalCurvature hK p₁ p₂ p₃]))
  have hsum12_le_pi : Real.arccos X + Real.arccos Y ≤ Real.pi := by
    have hXY_nn : 0 ≤ X + Y := by
      rw [show X + Y = (a + b) * (c ^ 2 - (a - b) ^ 2) / (2 * a * b * c) by
        dsimp only [X, Y]; field_simp [ha.ne', hb.ne', hc.ne']; ring]
      exact div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)
    have h := Real.arccos_le_arccos (show -Y ≤ X by linarith); rw [Real.arccos_neg] at h; linarith
  have hheron : Real.sqrt (1 - X ^ 2) * Real.sqrt (1 - Y ^ 2) = Z + X * Y := by
    have hnn : 0 ≤ Z + X * Y := by
      rw [show Z + X * Y = ((a + b + c) * (a + b - c) * (b + c - a) * (c + a - b)) /
          (4 * a * b * c ^ 2) by dsimp only [X, Y, Z]; field_simp [ha.ne', hb.ne', hc.ne']; ring]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (by linarith)) (by positivity)
    rw [← Real.sqrt_mul (by nlinarith),
      show (1 - X ^ 2) * (1 - Y ^ 2) = (Z + X * Y) ^ 2 by
        dsimp only [X, Y, Z]; field_simp [ha.ne', hb.ne', hc.ne']; ring, Real.sqrt_sq hnn]
  have hcos_pi_sub : Real.cos (Real.pi - (Real.arccos X + Real.arccos Y)) = Z := by
    rw [Real.cos_pi_sub, Real.cos_add, Real.cos_arccos hX_ge hX_le, Real.cos_arccos hY_ge hY_le,
      Real.sin_arccos, Real.sin_arccos, hheron]; ring
  have hpi_sub : Real.arccos Z = Real.pi - (Real.arccos X + Real.arccos Y) := by
    rw [← hcos_pi_sub, Real.arccos_cos (by linarith)
      (by linarith [Real.arccos_nonneg X, Real.arccos_nonneg Y])]
  linarith

end HadamardComparison

/-! ### 4. Euclidean and Hyperbolic Curvature Witnesses -/

section Witnesses

/-- **Positive witness on `ℝ²`:** `K = 0`, `CAT(0)`, Euclidean cosine equality, foot projection
at parameter `1`, and angle sum `π` on the unit right triangle `Δ(e₀, e₁, 0)`. -/
theorem euclideanSpace_comparison_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I₂ := 𝓘(ℝ, E₂)
    let hK : HasNonposSectionalCurvature I₂ E₂ := hasNonposSectionalCurvature_model_space
    let _ : SimplyConnectedSpace E₂ :=
      let _ : SimplyConnectedSpace (Set.univ : Set E₂) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set E₂)).contractibleSpace ⟨0, trivial⟩)
      (Homeomorph.Set.univ E₂).symm.toHomotopyEquiv.simplyConnectedSpace
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let e₁ : E₂ := EuclideanSpace.single 1 1
    let u₀ : TangentSpace I₂ (0 : E₂) := (NormedSpace.fromTangentSpace (0 : E₂)).symm e₀
    HasSectionalCurvatureLe I₂ E₂ 0 ∧ HasSectionalCurvatureGe I₂ E₂ 0 ∧
      TauCeti.IsCATZeroSpace E₂ ∧ dist e₀ e₁ ^ 2 = dist e₁ 0 ^ 2 + dist e₀ 0 ^ 2 ∧
      (∃ hu₀ : ‖u₀‖ = 1, geodesicFootParam hK (e₀ + e₁) 0 hu₀ = 1 ∧
        geodesicFootProj hK (e₀ + e₁) 0 hu₀ = e₀) ∧
      hadamardAngle hK e₀ e₁ 0 + hadamardAngle hK e₁ 0 e₀ + hadamardAngle hK 0 e₀ e₁ = Real.pi := by
  intro E₂ I₂ hK instSC e₀ e₁ u₀
  have hge0 : HasSectionalCurvatureGe I₂ E₂ 0 := fun x u v _ ↦ by
    rw [sectionalCurvature_apply,
      curvatureTensor_leviCivitaConnection_model_space (F := E₂) x]; simp
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₁ : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)
  have hnorm_cast : ∀ (p w : E₂),
      ‖((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E₂) p).symm w : TangentSpace I₂ p)‖ = ‖w‖ :=
    fun p w ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace (F := E₂),
        ContinuousLinearEquiv.apply_symm_apply]
  have hu₀ : ‖u₀‖ = 1 := (hnorm_cast 0 e₀).trans he₀
  have hc_eq : ∀ s : ℝ, maximalGeodesic I₂ E₂ 0 u₀ s = s • e₀ := fun s ↦ by
    rw [← riemannianExp_smul, riemannianExp_model_space, zero_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
  have hfoot1 : geodesicFootParam hK (e₀ + e₁) 0 hu₀ = 1 := by
    symm; refine (existsUnique_geodesicFootParam hK (e₀ + e₁) 0 hu₀).choose_spec.2 1 fun s ↦ ?_
    rw [hc_eq 1, hc_eq s, one_smul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      show e₀ + e₁ - s • e₀ = (1 - s) • e₀ + e₁ by module, norm_add_sq_real,
      real_inner_smul_left, he₀₁, mul_zero, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
    nlinarith [sq_nonneg (1 - s)]
  have hcos_eq : ∀ p x y : E₂,
      hadamardAngle hK p x y = InnerProductGeometry.angle (x - p) (y - p) := fun p x y ↦ by
    rw [hadamardAngle_def, (euclideanSpace_cartanHadamard_witness p x).2.1,
      (euclideanSpace_cartanHadamard_witness p y).2.1, InnerProductGeometry.angle,
      InnerProductGeometry.angle, hnorm_cast p (x - p), hnorm_cast p (y - p),
      inner_tangentSpace_vectorSpace (F := E₂), ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hinv_sqrt2 : (Real.sqrt 2)⁻¹ = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, ← one_div,
      div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero, one_mul,
      Real.mul_self_sqrt (by norm_num)]
  have hn_diff : ‖e₁ - e₀‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      norm_sub_sq_real, he₁, he₀, real_inner_comm, he₀₁]; ring
  have ha1 : hadamardAngle hK e₀ e₁ 0 = Real.pi / 4 := by
    rw [hcos_eq, zero_sub, InnerProductGeometry.angle, hn_diff, norm_neg, he₀, mul_one,
      inner_sub_left, inner_neg_right, inner_neg_right, real_inner_comm, he₀₁,
      real_inner_self_eq_norm_sq, he₀]
    norm_num; rw [hinv_sqrt2, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have ha2 : hadamardAngle hK e₁ 0 e₀ = Real.pi / 4 := by
    rw [hcos_eq, zero_sub, InnerProductGeometry.angle, norm_sub_rev, hn_diff, norm_neg, he₁,
      one_mul, inner_sub_right, inner_neg_left, inner_neg_left, real_inner_comm, he₀₁,
      real_inner_self_eq_norm_sq, he₁]
    norm_num; rw [hinv_sqrt2, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨(hasNonposSectionalCurvature_iff_hasSectionalCurvatureLe_zero I₂ E₂).mp hK, hge0,
    isCATZeroSpace_of_hasNonposSectionalCurvature hK,
    by rw [dist_eq_norm, dist_zero_right, dist_zero_right, norm_sub_sq_real, he₀, he₁, he₀₁]; ring,
    ⟨hu₀, hfoot1, by rw [geodesicFootProj_def, hfoot1, hc_eq 1, one_smul]⟩,
    by linarith [euclideanSpace_hingeAngle_witness.1]⟩

/-- **Curvature-pinching and sharpness witness on `ℍ²`:** `UpperHalfSpace ℝ` is `CAT(0)` with
exact curvature bounds `-1 ≤ K ≤ -1`, whereas `HasSectionalCurvatureGe _ _ 0` fails. -/
theorem upperHalfSpace_curvature_sharpness_witness :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let J := 𝓘(ℝ, WithLp 2 (E₁ × ℝ))
    let _ : MetricSpace (UpperHalfSpace E₁) :=
      MetricSpace.ofRiemannianMetric J (UpperHalfSpace E₁)
    let _ : CompleteSpace (UpperHalfSpace E₁) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    HasSectionalCurvatureLe J (UpperHalfSpace E₁) (-1) ∧
      HasSectionalCurvatureGe J (UpperHalfSpace E₁) (-1) ∧
      TauCeti.IsCATZeroSpace (UpperHalfSpace E₁) ∧
      ¬ HasSectionalCurvatureGe J (UpperHalfSpace E₁) 0 := by
  intro E₁ J instMS instCS
  have hconst : (leviCivitaConnection J (UpperHalfSpace E₁)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) (-(1 ^ 2 : ℝ)) := by
    simpa only [one_pow] using UpperHalfSpace.hasConstantSectionalCurvature (E := E₁)
  have hle1 : HasSectionalCurvatureLe J (UpperHalfSpace E₁) (-1) := by
    simpa only [one_pow] using hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst
  have hge1 : HasSectionalCurvatureGe J (UpperHalfSpace E₁) (-1) := by
    simpa only [one_pow] using hasSectionalCurvatureGe_of_hasConstantSectionalCurvature hconst
  refine ⟨hle1, hge1, isCATZeroSpace_of_hasNonposSectionalCurvature
    hasNonposSectionalCurvature_upperHalfSpace, fun hge0 ↦ ?_⟩
  let p₃ : UpperHalfSpace E₁ := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
  let v₀ : TangentSpace J p₃ := (tangentSpaceCastModel J p₃).symm (WithLp.toLp 2 (0, 1))
  let w₀ : TangentSpace J p₃ :=
    (tangentSpaceCastModel J p₃).symm (WithLp.toLp 2 (EuclideanSpace.single 0 1, 0))
  have hp₃_h : UpperHalfSpace.height p₃ = 1 := UpperHalfSpace.height_mk _ _
  have hv₀_inner : ⟪v₀, v₀⟫_ℝ = 1 := by
    rw [UpperHalfSpace.inner_def, hp₃_h, one_pow, div_one]
    change ⟪WithLp.toLp 2 ((0 : E₁), (1 : ℝ)), WithLp.toLp 2 ((0 : E₁), (1 : ℝ))⟫_ℝ = 1
    simp
  have hw₀_inner : ⟪w₀, w₀⟫_ℝ = 1 := by
    rw [UpperHalfSpace.inner_def, hp₃_h, one_pow, div_one]
    change ⟪WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ)),
      WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ))⟫_ℝ = 1
    simp
  have hvw_inner : ⟪w₀, v₀⟫_ℝ = 0 := by
    rw [UpperHalfSpace.inner_def, hp₃_h, one_pow, div_one]
    change ⟪WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ)),
      WithLp.toLp 2 ((0 : E₁), (1 : ℝ))⟫_ℝ = 0
    simp
  have hli : LinearIndependent ℝ ![v₀, w₀] := by
    refine linearIndependent_fin2.mpr ⟨fun h0 ↦ ?_, fun a ha ↦ ?_⟩
    · change w₀ = 0 at h0; rw [h0, inner_zero_left] at hw₀_inner; exact zero_ne_one hw₀_inner
    · change a • w₀ = v₀ at ha
      have h1 := congrArg (fun u ↦ ⟪u, v₀⟫_ℝ) ha
      rw [real_inner_smul_left, hvw_inner, mul_zero, hv₀_inner] at h1
      exact zero_ne_one h1
  linarith [hle1 p₃ v₀ w₀ hli, hge0 p₃ v₀ w₀ hli]

end Witnesses

end Riemannian

end
