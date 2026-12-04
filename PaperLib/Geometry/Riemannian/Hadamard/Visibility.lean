/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Hadamard.VisualBoundary

import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.SpecialFunctions.Arcosh
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Nonsingular
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Endpoint Map, Visibility, and Connecting-Geodesic Uniqueness

The endpoint map `Riemannian.endpointMap`, global visibility
(`Riemannian.surjective_endpointMap_of_hasSectionalCurvatureLe`), uniqueness of connecting
geodesics up to time shift (`Riemannian.eq_unitGeodesicFlow_of_endpointMap_eq`) on Hadamard
manifolds with strictly negative upper sectional curvature `K ≤ -κ₁² < 0`, and flat Euclidean
sharpness witnesses, under standard Lean axioms.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set
open PaperLib.Geometry.Riemannian TauCeti TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Riemannian

section VisibilityHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

private theorem continuous_maximalGeodesic_tangent (t : ℝ) :
    Continuous (fun z : TangentBundle I X ↦ maximalGeodesic I X z.proj z.2 t) :=
  ((FiberBundle.continuous_proj E (TangentSpace I)).comp
    ((continuous_completeGeodesicFlow (isGeodesicallyCompleteAt_of_completeSpace (I := I))).comp
      ((continuous_const (y := t)).prodMk continuous_id))).congr fun z ↦
    completeGeodesicFlow_proj t z

private theorem raysAsymptotic_of_clusterPt_dist_le
    {wT : ℝ → TangentBundle I X} {z₀ : TangentBundle I X}
    (hz₀_norm : ‖z₀.2‖ = 1) (hcl : ClusterPt z₀ (map wT atTop))
    {w : UnitTangentBundle I X} {C : ℝ}
    (hbd : ∀ᶠ T in atTop, ∀ t ∈ Icc (0 : ℝ) (T - C),
      dist (maximalGeodesic I X (wT T).proj (wT T).2 t)
        (maximalGeodesic I X w.1.proj w.1.2 t) ≤ C) :
    RaysAsymptotic I X ⟨z₀, (mem_unitTangentSet_iff I X).mpr hz₀_norm⟩ w := by
  rw [raysAsymptotic_def]
  refine ⟨C, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only; by_contra hgt; push Not at hgt
  have hcont : Continuous (fun z : TangentBundle I X ↦
      dist (maximalGeodesic I X z.proj z.2 t) (maximalGeodesic I X w.1.proj w.1.2 t)) :=
    (continuous_maximalGeodesic_tangent (I := I) (X := X) t).dist continuous_const
  have hfreq := frequently_map.mp (clusterPt_iff_frequently.mp hcl _
    (hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)))
  obtain ⟨T, hT1, hT2, _⟩ :=
    (hfreq.and_eventually (hbd.and (eventually_atTop.mpr ⟨t + C, fun _ h ↦ h⟩))).exists
  exact absurd (hT2 t ⟨ht, by linarith⟩) (not_le_of_gt hT1)

private theorem eq_of_raysAsymptotic_proj_eq [SimplyConnectedSpace X]
    (hK : HasNonposSectionalCurvature I X)
    {v w : UnitTangentBundle I X} (hproj : v.1.proj = w.1.proj)
    (hasym : RaysAsymptotic I X v w) : v = w := by
  have hfut : futureEndpoint I X v = futureEndpoint I X w := futureEndpoint_eq_iff.mpr hasym
  have h1 := visualRayUnitTangent_futureEndpoint_of_proj_eq hK (p := v.1.proj) (v := v) rfl
  have h2 := visualRayUnitTangent_futureEndpoint_of_proj_eq hK (p := v.1.proj) (v := w) hproj.symm
  rw [← h1, hfut, h2]

private theorem dist_maximalGeodesic_le_of_endpoints [SimplyConnectedSpace X]
    (hK : HasNonposSectionalCurvature I X)
    {q₁ q₂ : X} (u₁ : TangentSpace I q₁) (u₂ : TangentSpace I q₂)
    {B C t : ℝ} (hB : 0 < B) (ht : t ∈ Icc 0 B) (h0 : dist q₁ q₂ ≤ C)
    (hB_le : dist (maximalGeodesic I X q₁ u₁ B) (maximalGeodesic I X q₂ u₂ B) ≤ C) :
    dist (maximalGeodesic I X q₁ u₁ t) (maximalGeodesic I X q₂ u₂ t) ≤ C := by
  have htB := (div_le_one hB).mpr ht.2
  have hmem : t = (1 - t / B) * 0 + (t / B) * B := by field_simp [hB.ne']; ring
  have hcv := (convexOn_dist_maximalGeodesic hK q₁ q₂ u₁ u₂).2 (mem_univ 0) (mem_univ B)
    (sub_nonneg.mpr htB) (div_nonneg ht.1 hB.le) (by ring)
  simp only [smul_eq_mul, ← hmem, maximalGeodesic_zero] at hcv
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr htB),
    mul_le_mul_of_nonneg_left hB_le (div_nonneg ht.1 hB.le)]

end VisibilityHelpers

/-! ### 3. Endpoint Map, Visibility, and Connecting-Geodesic Uniqueness in `K ≤ -κ₁²` -/

section VisibilityAndUniqueness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [SimplyConnectedSpace X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

/-- The **endpoint map** `SX → ∂²X` sending `v` to `(v⁻, v⁺)`. -/
def endpointMap (hK : HasNonposSectionalCurvature I X) (v : UnitTangentBundle I X) :
    VisualBoundaryDiagCompl I X :=
  ⟨(pastEndpoint I X v, futureEndpoint I X v), pastEndpoint_ne_futureEndpoint hK v⟩

/-- Definitional formula for `endpointMap`. -/
theorem endpointMap_def (hK : HasNonposSectionalCurvature I X) (v : UnitTangentBundle I X) :
    endpointMap hK v =
      ⟨(pastEndpoint I X v, futureEndpoint I X v),
        pastEndpoint_ne_futureEndpoint hK v⟩ := by rfl

/-- Continuity of `endpointMap hK`. -/
theorem continuous_endpointMap (hK : HasNonposSectionalCurvature I X) :
    Continuous (endpointMap hK) :=
  ((continuous_pastEndpoint I X).prodMk (continuous_futureEndpoint I X)).subtype_mk _

@[simp]
theorem endpointMap_unitGeodesicFlow (hK : HasNonposSectionalCurvature I X)
    (t : ℝ) (v : UnitTangentBundle I X) :
    endpointMap hK (unitGeodesicFlow I X t v) = endpointMap hK v :=
  Subtype.ext
    (Prod.ext (pastEndpoint_unitGeodesicFlow t v) (futureEndpoint_unitGeodesicFlow t v))

private theorem pos_geodesicFootParam_of_angle_lt (hK : HasNonposSectionalCurvature I X)
    {p a b : X} (hap : a ≠ p) (hab : a ≠ b) (hang : hadamardAngle hK a p b < Real.pi / 2) :
    0 < geodesicFootParam hK p a (norm_hadamardDir hK hab) := by
  set u := hadamardDir hK a b; have hu : ‖u‖ = 1 := norm_hadamardDir hK hab
  have hu0 : u ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hu)
  let s := geodesicFootParam hK p a hu; let q := geodesicFootProj hK p a hu
  have hL : 0 < dist a b := dist_pos.mpr hab
  have hqb : maximalGeodesic I X a u (dist a b) = b := maximalGeodesic_hadamardDir_dist hK a b
  by_contra hle; push Not at hle
  have hpq : p ≠ q := fun hp_eq ↦ by
    have hs0 : s ≠ 0 := fun hs ↦ hap (by
      dsimp only [q, s] at hp_eq hs
      rw [geodesicFootProj_def, hs, maximalGeodesic_zero] at hp_eq
      exact hp_eq.symm)
    have hpi := hadamardAngle_maximalGeodesic_eq_pi hK hu0 (lt_of_le_of_ne hle hs0) hL
    dsimp only [q] at hp_eq
    rw [← geodesicFootProj_def, ← hp_eq, hqb] at hpi
    linarith [Real.pi_pos]
  have hs0 : s ≠ 0 := fun hs ↦ by
    have hrt := hadamardAngle_geodesicFootProj_eq_pi_div_two hK p a hu hpq (s := dist a b)
      (by linarith)
    dsimp only [s] at hs; rw [geodesicFootProj_def, hs, maximalGeodesic_zero, hqb] at hrt
    linarith [Real.pi_pos]
  have hs_neg : s < 0 := lt_of_le_of_ne hle hs0
  have hqa : q ≠ a := fun hEq ↦ by
    have hd := isIsometricLine_maximalGeodesic_of_unit hK hu s 0; dsimp only [q] at hEq
    rw [← geodesicFootProj_def, maximalGeodesic_zero, hEq, dist_self, sub_zero,
      abs_of_neg hs_neg] at hd; linarith
  have hright : hadamardAngle hK q p a = Real.pi / 2 := by
    simpa only [maximalGeodesic_zero] using
      hadamardAngle_geodesicFootProj_eq_pi_div_two hK p a hu hpq (s := 0) hs0.symm
  have haqp : hadamardAngle hK a q p ≤ Real.pi / 2 := by
    linarith [hadamardAngle_sum_le_pi hK hpq.symm hap.symm hqa.symm,
      hadamardAngle_nonneg hK p a q, hadamardAngle_comm hK a p q]
  have hpi : hadamardAngle hK a q b = Real.pi := by
    dsimp only [q]; rw [geodesicFootProj_def, ← hqb]
    exact hadamardAngle_maximalGeodesic_eq_pi hK hu0 hs_neg hL
  linarith [hadamardAngle_triangle hK hqa hap.symm hab.symm]

private theorem maximalGeodesic_rev_hadamardDir (hK : HasNonposSectionalCurvature I X)
    (a b : X) (r : ℝ) : maximalGeodesic I X b (hadamardDir hK b a) r =
      maximalGeodesic I X a (hadamardDir hK a b) (dist a b - r) := by
  let u := hadamardDir hK a b; let L := dist a b; let γ := maximalGeodesic I X a u
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) a u
  have hadd := maximalGeodesic_add (I := I) (M := X) (p := a) (v := u)
    (hI ▸ mem_univ L) (hI ▸ mem_univ (L + -r))
  rw [hI, curveVelocityWithin_univ, ← sub_eq_add_neg] at hadd
  have htr : ∀ (q : X) (_ : q = b) (w : TangentSpace I q),
      hadamardDir hK b a = tangentSpaceCast I q b w →
      maximalGeodesic I X b (hadamardDir hK b a) r = maximalGeodesic I X q w r := by
    rintro q rfl w hw; rw [hw, eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w)]
  rw [hadd]; exact (htr (γ L) (maximalGeodesic_hadamardDir_dist hK a b) _
    (hadamardDir_neg_eq hK a b)).trans
    (congrFun (maximalGeodesic_neg (γ L) (curveVelocity I γ L)) r)

private theorem dist_footProj_le_of_angle {κ₁ θ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁) (hθ_pos : 0 < θ)
    (hsin_pos : 0 < Real.sin (θ / 2)) {p x q : X} (hx : x ≠ p) (hxq : x ≠ q) (hq : p ≠ q)
    (hright : hadamardAngle (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) q p x = Real.pi / 2)
    (hhalf : θ / 2 ≤ hadamardAngle (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) p x q) :
    dist p q ≤ κ₁⁻¹ * Real.arcosh (1 / Real.sin (θ / 2)) := by
  let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
  have hle_pi2 : hadamardAngle hK p x q ≤ Real.pi / 2 := by
    linarith [hadamardAngle_sum_le_pi hK hx.symm hxq hq.symm,
      hadamardAngle_nonneg hK x q p, hadamardAngle_comm hK q p x]
  have hsin_ge := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos, hadamardAngle_nonneg hK p x q], hle_pi2⟩ hhalf
  have hsin_le' := sin_hadamardAngle_le_sinh_div_sinh hK₁ hκ₁ hx.symm hxq hq.symm hright
  have hcos_ge := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ₁ p x q
  dsimp only at hcos_ge; rw [hright, Real.cos_pi_div_two, mul_zero, sub_zero] at hcos_ge
  set a := κ₁ * dist p q; set b := κ₁ * dist x q; set c := κ₁ * dist p x
  have hc_pos : 0 < Real.sinh c := Real.sinh_pos_iff.mpr (mul_pos hκ₁ (dist_pos.mpr hx.symm))
  have hsq_sh : (Real.cosh a * Real.sinh b) ^ 2 ≤ Real.sinh c ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le hcos_ge 2
    nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cosh_sq_sub_sinh_sq b,
      Real.cosh_sq_sub_sinh_sq c, sq_nonneg (Real.sinh a)]
  have hsin_sq : (Real.cosh a * Real.sin (θ / 2)) ^ 2 ≤ 1 := calc
    (Real.cosh a * Real.sin (θ / 2)) ^ 2
      ≤ (Real.cosh a * (Real.sinh b / Real.sinh c)) ^ 2 := pow_le_pow_left₀
          (mul_nonneg (Real.cosh_pos a).le hsin_pos.le)
          (mul_le_mul_of_nonneg_left (hsin_ge.trans hsin_le') (Real.cosh_pos a).le) 2
    _ = (Real.cosh a * Real.sinh b) ^ 2 / Real.sinh c ^ 2 := by ring
    _ ≤ 1 := (div_le_one (sq_pos_of_pos hc_pos)).mpr hsq_sh
  refine (le_inv_mul_iff₀ hκ₁).mpr ?_
  rw [← Real.arcosh_cosh (mul_nonneg hκ₁.le dist_nonneg)]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).mpr ((le_div_iff₀ hsin_pos).mpr
    (by nlinarith [mul_pos (Real.cosh_pos a) hsin_pos]))

private theorem dist_maximalGeodesic_ray_le_of_foot (hK : HasNonposSectionalCurvature I X)
    {p q : X} {w₀ : TangentSpace I q} {u : TangentSpace I p} (hu : ‖u‖ = 1)
    {B T R : ℝ} (hB : 0 < B) (hq_dist : dist p q ≤ R)
    (hT_dist : dist p (maximalGeodesic I X p u T) = T)
    (hB_dist : dist q (maximalGeodesic I X p u T) = B)
    (hwB : maximalGeodesic I X q w₀ B = maximalGeodesic I X p u T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T - R)) :
    dist (maximalGeodesic I X q w₀ t) (maximalGeodesic I X p u t) ≤ R := by
  have h1 := dist_triangle q p (maximalGeodesic I X p u T)
  have h2 := dist_triangle p q (maximalGeodesic I X p u T)
  rw [hT_dist, hB_dist] at h1 h2; rw [dist_comm q p] at h1
  refine dist_maximalGeodesic_le_of_endpoints hK w₀ u hB ⟨ht.1, by linarith [ht.2]⟩
    (by simpa only [dist_comm] using hq_dist) ?_
  rw [hwB, isIsometricLine_maximalGeodesic_of_unit hK hu, abs_le]; exact ⟨by linarith, by linarith⟩

private theorem exists_foot_ray_bound {κ₁ θ : ℝ} (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2)))
    (hκ₁ : 0 < κ₁) (p : X) {u₁ u₂ : TangentSpace I p} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hθ_pos : 0 < θ) (hlt_pi : θ < Real.pi) (hθ : InnerProductGeometry.angle u₁ u₂ = θ)
    {T : ℝ} (hT : 0 < T) :
    let R := κ₁⁻¹ * Real.arcosh (1 / Real.sin (θ / 2))
    ∃ z : TangentBundle I X, z.proj ∈ Metric.closedBall p R ∧ ‖z.2‖ = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) (T - R),
        dist (maximalGeodesic I X z.proj z.2 t) (maximalGeodesic I X p u₂ t) ≤ R) ∧
      (∀ t ∈ Icc (0 : ℝ) (T - R),
        dist (maximalGeodesic I X z.proj (-z.2) t) (maximalGeodesic I X p u₁ t) ≤ R) := by
  intro R; have hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ_pos) (by linarith [Real.pi_pos])
  let c₁ := maximalGeodesic I X p u₁; let c₂ := maximalGeodesic I X p u₂
  have hc_d (u : TangentSpace I p) (hu : ‖u‖ = 1) : dist p (maximalGeodesic I X p u T) = T := by
    simpa only [maximalGeodesic_zero, zero_sub, abs_neg, abs_of_pos hT] using
      isIsometricLine_maximalGeodesic_of_unit hK hu 0 T
  have hc₁_d : dist p (c₁ T) = T := hc_d u₁ hu₁
  have hc₂_d : dist p (c₂ T) = T := hc_d u₂ hu₂
  have hc₁_ne : c₁ T ≠ p := fun h ↦ by rw [h, dist_self] at hc₁_d; linarith
  have hc₂_ne : c₂ T ≠ p := fun h ↦ by rw [h, dist_self] at hc₂_d; linarith
  have hθ_c : hadamardAngle hK p (c₁ T) (c₂ T) = θ := by
    rw [hadamardAngle_eq_angle_hadamardDir hK hc₁_ne hc₂_ne]; dsimp only [c₁, c₂]
    rw [hadamardDir_maximalGeodesic hK hu₁ hT, hadamardDir_maximalGeodesic hK hu₂ hT, hθ]
  have hc12 : c₁ T ≠ c₂ T := fun h ↦ by rw [h, hadamardAngle_self hK hc₂_ne] at hθ_c; linarith
  let uT := hadamardDir hK (c₁ T) (c₂ T); have huT : ‖uT‖ = 1 := norm_hadamardDir hK hc12
  let L := dist (c₁ T) (c₂ T); let γT := maximalGeodesic I X (c₁ T) uT
  let sT := geodesicFootParam hK p (c₁ T) huT; let qT := geodesicFootProj hK p (c₁ T) huT
  have hqT_eq : qT = maximalGeodesic I X (c₁ T) uT sT := geodesicFootProj_def hK p (c₁ T) huT
  have hcos_lt : ∀ x y : X, dist p x = T → dist p y = T → x ≠ y →
      hadamardAngle hK x p y < Real.pi / 2 := fun x y hdx hdy hxy ↦ by_contra fun hge ↦ by
    push Not at hge
    have hcos_np := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((hadamardAngle_le_pi hK x p y).trans (by linarith [Real.pi_pos]))
    have hlaw := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ₁ p y x
    dsimp only at hlaw; rw [hdy, hdx, dist_comm y x] at hlaw
    have hsh_nn : 0 ≤ Real.sinh (κ₁ * dist x y) * Real.sinh (κ₁ * T) := mul_nonneg
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ₁.le dist_nonneg))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ₁.le hT.le))
    have hch1 : 1 < Real.cosh (κ₁ * dist x y) :=
      Real.one_lt_cosh.mpr (mul_ne_zero hκ₁.ne' (dist_ne_zero.mpr hxy))
    nlinarith [Real.cosh_pos (κ₁ * T)]
  have hs_pos : 0 < sT :=
    pos_geodesicFootParam_of_angle_lt hK hc₁_ne hc12 (hcos_lt _ _ hc₁_d hc₂_d hc12)
  have hs_rev : L - sT = geodesicFootParam hK p (c₂ T) (norm_hadamardDir hK hc12.symm) := by
    rw [geodesicFootParam_def]
    refine (existsUnique_geodesicFootParam hK p (c₂ T)
      (norm_hadamardDir hK hc12.symm)).choose_spec.2 (L - sT) fun r ↦ ?_
    rw [maximalGeodesic_rev_hadamardDir hK (c₁ T) (c₂ T) (L - sT),
      maximalGeodesic_rev_hadamardDir hK (c₁ T) (c₂ T) r,
      show dist (c₁ T) (c₂ T) = L from rfl, sub_sub_cancel]
    have hle := dist_geodesicFootProj_le hK p (c₁ T) huT (L - r); rwa [geodesicFootProj_def] at hle
  have hs_lt : sT < L := by
    have := pos_geodesicFootParam_of_angle_lt hK hc₂_ne hc12.symm
      (hcos_lt _ _ hc₂_d hc₁_d hc12.symm); linarith
  have hqT_ne : p ≠ qT := fun hEq ↦ by
    have hγ_on := (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_maximalGeodesic (c₁ T) uT)).mono
      (uniqueDiffOn_Icc (hs_pos.trans hs_lt)) (subset_univ _)
    have hpi := hadamardAngle_geodesic_eq_pi hK hγ_on hs_pos hs_lt
      (by rw [maximalGeodesic_zero, ← hqT_eq, ← hEq]; exact hc₁_ne)
    rw [← hqT_eq, ← hEq, maximalGeodesic_zero, maximalGeodesic_hadamardDir_dist] at hpi
    linarith [Real.pi_pos]
  have htri := hadamardAngle_triangle hK hc₁_ne hqT_ne.symm hc₂_ne
  have hqT_dist : dist p qT ≤ R := by
    rcases le_total (θ / 2) (hadamardAngle hK p (c₁ T) qT) with h1 | h1
    · exact dist_footProj_le_of_angle hK₁ hκ₁ hθ_pos hsin_pos hc₁_ne (fun h ↦ by
        have := isIsometricLine_maximalGeodesic_of_unit hK huT sT 0
        rw [← hqT_eq, ← h, maximalGeodesic_zero, dist_self, sub_zero, abs_of_pos hs_pos] at this
        linarith) hqT_ne (by
          rw [show c₁ T = maximalGeodesic I X (c₁ T) uT 0 from (maximalGeodesic_zero _ _).symm]
          exact hadamardAngle_geodesicFootProj_eq_pi_div_two hK p (c₁ T) huT hqT_ne hs_pos.ne) h1
    · have h2 : θ / 2 ≤ hadamardAngle hK p (c₂ T) qT := by
        rw [hadamardAngle_comm hK p (c₂ T) qT]; linarith [hθ_c]
      exact dist_footProj_le_of_angle hK₁ hκ₁ hθ_pos hsin_pos hc₂_ne (fun h ↦ by
        have := isIsometricLine_maximalGeodesic_of_unit hK huT sT L
        rw [← hqT_eq, maximalGeodesic_hadamardDir_dist, ← h, dist_self,
          abs_of_neg (sub_neg.mpr hs_lt)] at this; linarith) hqT_ne (by
          rw [show c₂ T = maximalGeodesic I X (c₁ T) uT L from
            (maximalGeodesic_hadamardDir_dist hK (c₁ T) (c₂ T)).symm]
          exact hadamardAngle_geodesicFootProj_eq_pi_div_two hK p (c₁ T) huT hqT_ne hs_lt.ne') h2
  let w : TangentBundle I X :=
    TotalSpace.mk' E qT (tangentSpaceCast I (γT sT) qT (curveVelocity I γT sT))
  have hw_cast : w = TotalSpace.mk' E (γT sT) (curveVelocity I γT sT) :=
    TotalSpace.ext hqT_eq (TauCeti.heq_tangentSpaceCast hqT_eq.symm _)
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) (c₁ T) uT
  have hadd_pos (t : ℝ) : maximalGeodesic I X w.proj w.2 t = γT (sT + t) := by
    have h := maximalGeodesic_add (I := I) (M := X) (p := c₁ T) (v := uT)
      (hI ▸ mem_univ sT) (hI ▸ mem_univ (sT + t))
    rw [hI, curveVelocityWithin_univ] at h
    have h' : maximalGeodesic I X (TotalSpace.mk' E (γT sT) (curveVelocity I γT sT)).proj
        (TotalSpace.mk' E (γT sT) (curveVelocity I γT sT)).2 t = γT (sT + t) := h.symm
    rw [hw_cast]; exact h'
  have hq2 : dist qT (c₂ T) = L - sT := by
    rw [hqT_eq, ← maximalGeodesic_hadamardDir_dist hK (c₁ T) (c₂ T),
      isIsometricLine_maximalGeodesic_of_unit hK huT, abs_of_neg (sub_neg.mpr hs_lt)]; ring
  have hq1 : dist qT (c₁ T) = sT := by
    rw [hqT_eq]; simpa only [maximalGeodesic_zero, sub_zero, abs_of_pos hs_pos] using
      isIsometricLine_maximalGeodesic_of_unit hK huT sT 0
  refine ⟨w, mem_closedBall_comm.mp hqT_dist,
    (by rw [hw_cast]; exact (norm_curveVelocity_maximalGeodesic (c₁ T) uT sT).trans huT),
    fun t ht ↦ dist_maximalGeodesic_ray_le_of_foot hK hu₂ (sub_pos.mpr hs_lt) hqT_dist hc₂_d hq2
      (by rw [hadd_pos, add_sub_cancel]; exact maximalGeodesic_hadamardDir_dist hK _ _) ht,
    fun t ht ↦ dist_maximalGeodesic_ray_le_of_foot hK hu₁ hs_pos hqT_dist hc₁_d hq1
      (by rw [maximalGeodesic_neg, Function.comp_apply, hadd_pos, add_neg_cancel]
          exact maximalGeodesic_zero _ _) ht⟩

/-- **Visibility of Hadamard manifolds with `K ≤ -κ₁² < 0`.** Every pair of distinct ideal
boundary points `ξ ≠ η` is joined by a unit-speed geodesic (`endpointMap hK` is surjective). -/
theorem surjective_endpointMap_of_hasSectionalCurvatureLe (hK : HasNonposSectionalCurvature I X)
    {κ₁ : ℝ} (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁) :
    Function.Surjective (endpointMap hK) := by
  rintro ⟨⟨ξ, η⟩, hne⟩; induction ξ using VisualBoundary.ind with
  | h v_ξ =>
    let p := v_ξ.1.proj; let ξ₀ := futureEndpoint I X v_ξ
    let u₁ := visualRayDir hK p ξ₀; let u₂ := visualRayDir hK p η
    have hu₁ : ‖u₁‖ = 1 := norm_visualRayDir hK p ξ₀
    have hu₂ : ‖u₂‖ = 1 := norm_visualRayDir hK p η
    let θ := InnerProductGeometry.angle u₁ u₂
    have hu₁₂ : u₁ ≠ u₂ := fun hEq ↦ hne (by
      change ξ₀ = η; rw [← futureEndpoint_visualRayUnitTangent hK p ξ₀,
        ← futureEndpoint_visualRayUnitTangent hK p η]
      congr 1; apply Subtype.ext; rw [visualRayUnitTangent_def, visualRayUnitTangent_def]
      exact TotalSpace.ext rfl (heq_of_eq hEq))
    have hθ_pos : 0 < θ := lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u₁ u₂) fun h0 ↦ by
      obtain ⟨_, r, hr, hru⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
      have hn := congrArg norm hru
      rw [hu₂, norm_smul, Real.norm_of_nonneg hr.le, hu₁, mul_one] at hn
      rw [← hn, one_smul] at hru; exact hu₁₂ hru.symm
    rcases eq_or_lt_of_le (InnerProductGeometry.angle_le_pi u₁ u₂) with hpi | hlt_pi
    · obtain ⟨_, r, hr, hru⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
      have hn := congrArg norm hru
      rw [hu₂, norm_smul, Real.norm_of_nonpos hr.le, hu₁, mul_one] at hn
      have hu_neg : -u₂ = u₁ := by rw [hru, show r = -1 by linarith, neg_one_smul, neg_neg]
      refine ⟨visualRayUnitTangent hK p η, Subtype.ext (Prod.ext ?_
        (futureEndpoint_visualRayUnitTangent hK p η))⟩
      change pastEndpoint I X (visualRayUnitTangent hK p η) = ξ₀
      rw [pastEndpoint_def, ← futureEndpoint_visualRayUnitTangent hK p ξ₀]
      congr 1; apply Subtype.ext; rw [flipUnitTangent_val, visualRayUnitTangent_def,
        visualRayUnitTangent_def]
      exact TotalSpace.ext rfl (heq_of_eq hu_neg)
    · let R := κ₁⁻¹ * Real.arcosh (1 / Real.sin (θ / 2))
      let wT : ℝ → TangentBundle I X := fun T ↦ if hT : 0 < T then
        (exists_foot_ray_bound hK₁ hκ₁ p hu₁ hu₂ hθ_pos hlt_pi rfl hT).choose
        else TotalSpace.mk' E p u₁
      have hwT_spec : ∀ {T : ℝ}, 0 < T → (wT T).proj ∈ Metric.closedBall p R ∧
          ‖(wT T).2‖ = 1 ∧ (∀ t ∈ Icc (0 : ℝ) (T - R),
            dist (maximalGeodesic I X (wT T).proj (wT T).2 t) (visualRay hK p η t) ≤ R) ∧
          (∀ t ∈ Icc (0 : ℝ) (T - R),
            dist (maximalGeodesic I X (wT T).proj (-(wT T).2) t) (visualRay hK p ξ₀ t) ≤ R) :=
        fun {T} hT ↦ by
          have hwT_eq : wT T =
              (exists_foot_ray_bound hK₁ hκ₁ p hu₁ hu₂ hθ_pos hlt_pi rfl hT).choose := by
            simp only [wT, hT, ↓reduceDIte]
          rw [hwT_eq]
          simpa only [R, visualRay_def, u₁, u₂] using
            (exists_foot_ray_bound hK₁ hκ₁ p hu₁ hu₂ hθ_pos hlt_pi rfl hT).choose_spec
      have _ : ProperSpace X := properSpace_of_completeSpace I
      have _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
          (V := fun x : X ↦ TangentSpace I x)
      obtain ⟨z₀, _, hz₀_cl⟩ := ((isCompact_closedBall p R).norm_le_bundle 1).exists_clusterPt
        (f := map wT atTop) (le_principal_iff.mpr (Filter.mem_map.mpr (eventually_atTop.mpr
          ⟨1, fun T hT ↦ ⟨(hwT_spec (by linarith)).1, (hwT_spec (by linarith)).2.1.le⟩⟩)))
      have hz₀_mem : z₀ ∈ unitTangentSet I X := by_contra fun hnot ↦ by
        obtain ⟨T, hT1, hT2⟩ := ((frequently_map.mp (clusterPt_iff_frequently.mp hz₀_cl _
          ((isClosed_unitTangentSet I X).isOpen_compl.mem_nhds hnot))).and_eventually
          (eventually_atTop.mpr ⟨1, fun T hT ↦
            (mem_unitTangentSet_iff I X).mpr (hwT_spec (by linarith)).2.1⟩)).exists
        exact hT1 hT2
      let v : UnitTangentBundle I X := ⟨z₀, hz₀_mem⟩
      have hv_norm : ‖z₀.2‖ = 1 := (mem_unitTangentSet_iff I X).mp hz₀_mem
      have hfut : futureEndpoint I X v = η := by
        rw [← futureEndpoint_visualRayUnitTangent hK p η, futureEndpoint_eq_iff]
        refine raysAsymptotic_of_clusterPt_dist_le hv_norm hz₀_cl (C := R)
          (eventually_atTop.mpr ⟨1, fun T hT t ht ↦ ?_⟩)
        rw [visualRayUnitTangent_proj, visualRayUnitTangent_snd, ← visualRay_def]
        exact (hwT_spec (by linarith)).2.2.1 t ht
      have hflip_cont : Continuous (fun z : TangentBundle I X ↦ TotalSpace.mk' E z.proj (-z.2)) :=
        ((contMDiff_const (I := I.tangent) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
          (c := (-1 : ℝ))).smul_totalSpace (contMDiff_id (I := I.tangent)
          (M := TangentBundle I X))).continuous.congr fun _ ↦ TotalSpace.ext rfl (by simp)
      have hflip_cl : ClusterPt (TotalSpace.mk' E z₀.proj (-z₀.2))
          (map (fun T ↦ TotalSpace.mk' E (wT T).proj (-(wT T).2)) atTop) := by
        simpa only [Filter.map_map, Function.comp_def] using
          hz₀_cl.map hflip_cont.continuousAt Filter.tendsto_map
      have hpast : pastEndpoint I X v = ξ₀ := by
        rw [pastEndpoint_def, ← futureEndpoint_visualRayUnitTangent hK p ξ₀,
          futureEndpoint_eq_iff, show flipUnitTangent I X v = ⟨TotalSpace.mk' E z₀.proj (-z₀.2),
            by rw [mem_unitTangentSet_iff, norm_neg]; exact hv_norm⟩ from
            Subtype.ext (flipUnitTangent_val v)]
        refine raysAsymptotic_of_clusterPt_dist_le (by rwa [norm_neg]) hflip_cl (C := R)
          (eventually_atTop.mpr ⟨1, fun T hT t ht ↦ ?_⟩)
        rw [visualRayUnitTangent_proj, visualRayUnitTangent_snd, ← visualRay_def]
        exact (hwT_spec (by linarith)).2.2.2 t ht
      exact ⟨v, Subtype.ext (Prod.ext hpast hfut)⟩

private theorem contMDiff_hadamardLog_totalSpace (hK : HasNonposSectionalCurvature I X) :
    ContMDiff (I.prod I) I.tangent ∞
      (fun q : X × X ↦ (TotalSpace.mk' E q.1 (hadamardLog hK q.1 q.2) :
        TangentBundle I X)) := by
  let F : TangentBundle I X → X × X := fun z ↦ (z.proj, riemannianExp I X z.proj z.2)
  let G : X × X → TangentBundle I X := fun q ↦ TotalSpace.mk' E q.1 (hadamardLog hK q.1 q.2)
  have hF_sm : ContMDiff I.tangent (I.prod I) ∞ F := by
    have hdom : {z : TangentBundle I X | z.2 ∈ expDomain I X z.proj} = Set.univ := by
      ext z; rw [Set.mem_ofPred_eq, expDomain_eq_univ_of_completeSpace z.proj]; simp
    have h := contMDiffOn_prodMk_proj_riemannianExp (I := I) (M := X)
    rwa [hdom, contMDiffOn_univ] at h
  have hF_bij : Function.Bijective F :=
    ⟨fun z₁ z₂ h ↦ by
      simpa only [G, F, riemannianExp_hadamardLog, hadamardLog_riemannianExp] using congrArg G h,
     fun q ↦ ⟨G q, Prod.ext rfl (riemannianExp_hadamardLog hK q.1 q.2)⟩⟩
  have hloc : IsLocalDiffeomorph I.tangent (I.prod I) ∞ F := fun z ↦ by
    have hFd : MDifferentiableAt I.tangent (I.prod I) F z :=
      (hF_sm z).mdifferentiableAt (by simp)
    have hinj : Function.Injective (mfderiv I.tangent (I.prod I) F z) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      let dπ := mfderiv I.tangent I (TotalSpace.proj : TangentBundle I X → X) z
      have hπ_w : dπ w = 0 := by
        have h := mfderiv_comp_apply z mdifferentiableAt_fst hFd w
        change dπ w = (mfderiv (I.prod I) I Prod.fst (F z)) _ at h; rw [h, hw, map_zero]
      let ι : TangentSpace I z.proj → TangentBundle I X := TotalSpace.mk z.proj
      let dι := mfderiv 𝓘(ℝ, TangentSpace I z.proj) I.tangent ι z.2
      have hι_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I z.proj) I.tangent ι z.2 :=
        (contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := ∞) z.proj z.2).mdifferentiableAt
          (by simp)
      have hπ_md : MDifferentiableAt I.tangent I (TotalSpace.proj : TangentBundle I X → X) z :=
        (Bundle.contMDiff_proj (TangentSpace I) : ContMDiff I.tangent I ∞ _).mdifferentiableAt
          (by simp)
      have hle : LinearMap.range dι.toLinearMap ≤ LinearMap.ker dπ.toLinearMap := by
        rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
        have hc := mfderiv_comp_apply z.2 hπ_md hι_md u; change dπ (dι u) = 0
        rw [← hc, show (TotalSpace.proj : TangentBundle I X → X) ∘ ι = fun _ ↦ z.proj from rfl,
          mfderiv_const]; rfl
      have hfin_ker : Module.finrank ℝ (LinearMap.ker dπ.toLinearMap) = Module.finrank ℝ E := by
        have hrk := LinearMap.finrank_range_add_finrank_ker dπ.toLinearMap
        rw [LinearMap.range_eq_top.mpr (Bundle.mfderiv_proj_surjective z), finrank_top,
          TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, Module.finrank_prod] at hrk
        linarith
      have hfin_rg : Module.finrank ℝ (LinearMap.range dι.toLinearMap) = Module.finrank ℝ E := by
        rw [LinearMap.finrank_range_of_inj
            (TauCeti.Manifold.injective_mfderiv_totalSpaceMk z.proj z.2),
          TauCeti.finrank_tangentSpace z.2, TauCeti.finrank_tangentSpace z.proj]
      obtain ⟨u, hu⟩ := (Submodule.eq_of_le_of_finrank_eq hle
        (hfin_rg.trans hfin_ker.symm) ▸ hπ_w : w ∈ LinearMap.range dι.toLinearMap)
      have hu0 :
          mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I X z.proj) z.2 u = 0 := by
        change mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (Prod.snd ∘ F ∘ ι) z.2 u = 0
        rw [mfderiv_comp_apply z.2 mdifferentiableAt_snd (hFd.comp z.2 hι_md) u,
          mfderiv_comp_apply z.2 hFd hι_md u, show ι z.2 = z from TotalSpace.eta z]
        change mfderiv (I.prod I) I Prod.snd (F z) (mfderiv I.tangent (I.prod I) F z (dι u)) = 0
        rw [show dι u = w from hu, hw, map_zero]
      have hinj_exp := (isNormalDomain_univ_of_hasNonposSectionalCurvature hK
        z.proj).injective_mfderiv_riemannianExp (mem_univ z.2)
      rw [← hu, hinj_exp (hu0.trans (map_zero _).symm), map_zero]
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hF_sm.contMDiffOn isOpen_univ
      (mem_univ z) BoundarylessManifold.isInteriorPoint (by simp) hinj rfl
  let Φ := hloc.diffeomorphOfBijective hF_bij
  have hG_eq : G = Φ.symm := funext fun q ↦ Φ.injective <| by
    change Φ (G q) = Φ (Φ.symm q)
    rw [Φ.apply_symm_apply, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
    exact Prod.ext rfl (riemannianExp_hadamardLog hK q.1 q.2)
  change ContMDiff (I.prod I) I.tangent ∞ G; rw [hG_eq]; exact Φ.symm.contMDiff

omit [SimplyConnectedSpace X] [IsRiemannianManifold I X] [CompleteSpace X] in
private theorem perp_zero_at_zero_of_index_nonpos {κ₁ r₀ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁) (hr₀_pos : 0 < r₀)
    {γ : ℝ → X} (hγ_on : IsGeodesicCurveOn I γ Set.univ)
    {J : ∀ u : ℝ, TangentSpace I (γ u)}
    (hJ_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun u ↦ TotalSpace.mk' E (γ u) (J u)))
    (hT_norm : ∀ u : ℝ, ‖curveVelocity I γ u‖ = r₀)
    (hDT : ∀ u : ℝ, alongCurve (leviCivitaConnection I X) γ (curveVelocity I γ) u = 0)
    (hidx0 : geodesicIndexForm I γ J J 0 1 = 0) :
    J 0 = (⟪J 0, curveVelocity I γ 0⟫_ℝ / r₀ ^ 2) • curveVelocity I γ 0 := by
  let cov := leviCivitaConnection I X; set T := curveVelocity I γ
  have hT_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun u ↦ TotalSpace.mk' E (γ u) (T u)) := by
    simpa only [contMDiffOn_univ, funext (curveVelocityLiftWithin_apply (I := I) γ Set.univ),
      curveVelocityWithin_univ] using hγ_on.contMDiffOn_curveVelocityLiftWithin_infty
  let a : ℝ → ℝ := fun u ↦ ⟪J u, T u⟫_ℝ / r₀ ^ 2
  let Jperp : ∀ u : ℝ, TangentSpace I (γ u) := fun u ↦ J u - a u • T u
  have ha_inner : ContDiff ℝ ∞ (fun u ↦ inner ℝ (J u) (T u)) :=
    contMDiff_iff_contDiff.mp
      (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : X ↦ TangentSpace I x) (b := γ)
        hJ_sm hT_sm)
  have ha_sm : ContDiff ℝ ∞ a := ha_inner.div_const _
  have haT_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun u ↦ TotalSpace.mk' E (γ u) (a u • T u)) := ha_sm.contMDiff.smul_totalSpace hT_sm
  have hJperp_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun u ↦ TotalSpace.mk' E (γ u) (Jperp u)) :=
    ContMDiff.sub_sectionAlong hJ_sm haT_sm
  have hJperp_orth (u : ℝ) : ⟪Jperp u, T u⟫_ℝ = 0 := by
    dsimp only [Jperp, a]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hT_norm u, div_mul_cancel₀ _ (pow_ne_zero 2 hr₀_pos.ne'), sub_self]
  have hcoord : ∀ (S : ∀ u : ℝ, TangentSpace I (γ u)),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun u ↦ TotalSpace.mk' E (γ u) (S u)) →
      ∀ u : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ S (γ u)) u := fun S hS u ↦
    differentiableAt_sectionCoord γ S ((hS u).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDJ_split (u : ℝ) : alongCurve cov γ J u = deriv a u • T u + alongCurve cov γ Jperp u := by
    have hadd := cov.alongCurve_add γ (fun r ↦ a r • T r) Jperp (hcoord _ haT_sm u)
      (hcoord _ hJperp_sm u)
    have hsm := cov.alongCurve_smul γ T a (ha_sm.differentiable (by simp) u) (hcoord _ hT_sm u)
    rw [hDT u, smul_zero, add_zero] at hsm; rw [← hsm, ← hadd]
    exact alongCurve_congr cov γ _ (Filter.Eventually.of_forall fun r ↦ by dsimp [Jperp]; abel)
  have hDJperp_orth (u : ℝ) : ⟪alongCurve cov γ Jperp u, T u⟫_ℝ = 0 := by
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := X)).hasDerivAt_inner_alongCurve
      (((hγ_on.contMDiffOn_infty u (mem_univ u)).contMDiffAt univ_mem).mdifferentiableAt
        (by simp)) (hcoord _ hJperp_sm u) (hcoord _ hT_sm u)
    rw [show (fun r ↦ ⟪Jperp r, T r⟫_ℝ) = fun _ ↦ 0 from funext hJperp_orth,
      hDT u, inner_zero_right, add_zero] at hd
    exact hd.unique (hasDerivAt_const u 0)
  have hDJ_norm (u : ℝ) : ‖alongCurve cov γ J u‖ ^ 2 =
      deriv a u ^ 2 * r₀ ^ 2 + ‖alongCurve cov γ Jperp u‖ ^ 2 := by
    rw [hDJ_split u, norm_add_sq_real, real_inner_smul_left, real_inner_comm, hDJperp_orth u,
      mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hT_norm u]
  have hgram (u : ℝ) : (Matrix.gram ℝ ![J u, T u]).det = r₀ ^ 2 * ‖Jperp u‖ ^ 2 := by
    have hJJ : ⟪J u, J u⟫_ℝ = a u ^ 2 * r₀ ^ 2 + ‖Jperp u‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, show J u = a u • T u + Jperp u from by dsimp [Jperp]; abel,
        norm_add_sq_real, real_inner_smul_left, real_inner_comm, hJperp_orth u, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hT_norm u]
    have hJT : ⟪J u, T u⟫_ℝ = a u * r₀ ^ 2 := by
      dsimp only [a]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr₀_pos.ne')]
    rw [Matrix.real_det_gram_fin_two, hJJ, hJT, real_inner_self_eq_norm_sq, hT_norm u]; ring
  have hidx_eq : geodesicIndexForm I γ J J 0 1 =
      ∫ u in (0 : ℝ)..1, (⟪alongCurve cov γ J u, alongCurve cov γ J u⟫_ℝ -
        ⟪cov.curvatureTensor (γ u) (J u) (T u) (T u), J u⟫_ℝ) :=
    geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ (uIcc 0 1))
      (hJ_sm.of_le (by simp)).contMDiffOn (hJ_sm.of_le (by simp)).contMDiffOn
  have hDJ_cont :
      ContinuousOn (fun u ↦ TotalSpace.mk' E (γ u) (alongCurve cov γ J u)) Set.univ :=
    (contMDiff_alongCurve_leviCivitaConnection (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) (hJ_sm.of_le (by simp))).continuous.continuousOn
  have hlhs_cont : Continuous (fun u ↦ ⟪alongCurve cov γ J u, alongCurve cov γ J u⟫_ℝ -
      ⟪cov.curvatureTensor (γ u) (J u) (T u) (T u), J u⟫_ℝ) := by
    rw [← continuousOn_univ]
    exact (continuousOn_inner_sectionAlong hDJ_cont hDJ_cont).sub (continuousOn_inner_sectionAlong
      (contMDiffOn_curvatureTensor_sectionAlong cov hJ_sm.contMDiffOn hT_sm.contMDiffOn
        hT_sm.contMDiffOn).continuousOn hJ_sm.continuous.continuousOn)
  have _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : X ↦ TangentSpace I x)
  have hrhs_cont : Continuous (fun u ↦ κ₁ ^ 2 * r₀ ^ 2 * ‖Jperp u‖ ^ 2) :=
    continuous_const.mul (((TauCeti.continuous_norm_bundle E
      (fun x : X ↦ TangentSpace I x)).comp hJperp_sm.continuous).pow 2)
  have hint_le := intervalIntegral.integral_mono_on zero_le_one
    (hrhs_cont.intervalIntegrable (μ := volume) 0 1)
    (hlhs_cont.intervalIntegrable (μ := volume) 0 1) fun u _ ↦ by
      have hcurv := (hasSectionalCurvatureLe_iff_curvatureTensor I X (-(κ₁ ^ 2))).mp hK₁
        (γ u) (J u) (T u)
      rw [hgram u] at hcurv; rw [real_inner_self_eq_norm_sq, hDJ_norm u]
      nlinarith [sq_nonneg (deriv a u * r₀), sq_nonneg (‖alongCurve cov γ Jperp u‖)]
  rw [← hidx_eq, hidx0] at hint_le
  have hJp0 : Jperp 0 = 0 := by_contra fun hne0 ↦ by
    have hpos : 0 < ∫ u in (0 : ℝ)..1, κ₁ ^ 2 * r₀ ^ 2 * ‖Jperp u‖ ^ 2 := by
      simpa only [intervalIntegral.integral_zero] using
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
          continuousOn_const hrhs_cont.continuousOn (fun u _ ↦ by positivity)
          ⟨0, left_mem_Icc.mpr zero_le_one, mul_pos (mul_pos (sq_pos_of_pos hκ₁)
            (sq_pos_of_pos hr₀_pos)) (sq_pos_of_pos (norm_pos_iff.mpr hne0))⟩
    linarith
  simpa only [a] using sub_eq_zero.mp hJp0

/-- **Uniqueness of connecting geodesics up to time shift** in `K ≤ -κ₁² < 0`. If
`endpointMap hK v = endpointMap hK w`, then `w = unitGeodesicFlow I X s v` for some `s : ℝ`. -/
theorem eq_unitGeodesicFlow_of_endpointMap_eq (hK : HasNonposSectionalCurvature I X)
    {κ₁ : ℝ} (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {v w : UnitTangentBundle I X} (heq : endpointMap hK v = endpointMap hK w) :
    ∃ s : ℝ, w = unitGeodesicFlow I X s v := by
  have hfut : futureEndpoint I X v = futureEndpoint I X w := congrArg (·.1.2) heq
  have hpast : pastEndpoint I X v = pastEndpoint I X w := congrArg (·.1.1) heq
  rw [pastEndpoint_def, pastEndpoint_def] at hpast
  set c₁ := maximalGeodesic I X v.1.proj v.1.2; set c₂ := maximalGeodesic I X w.1.proj w.1.2
  obtain ⟨M₁, hM₁⟩ := (raysAsymptotic_def _ _ _ _).mp (futureEndpoint_eq_iff.mp hfut)
  obtain ⟨M₂, hM₂⟩ := (raysAsymptotic_def _ _ _ _).mp (futureEndpoint_eq_iff.mp hpast)
  have hf_bdd : BddAbove (Set.range fun t : ℝ ↦ dist (c₁ t) (c₂ t)) := ⟨max M₁ M₂, by
    rintro _ ⟨t, rfl⟩; rcases le_total 0 t with ht | ht
    · exact (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · have h := hM₂ ⟨-t, neg_nonneg.mpr ht, rfl⟩; dsimp only at h
      rw [flipUnitTangent_val, flipUnitTangent_val, maximalGeodesic_neg, maximalGeodesic_neg] at h
      exact le_trans (by simpa only [Function.comp_apply, neg_neg] using h) (le_max_right _ _)⟩
  have hr₀ (t : ℝ) : dist (c₁ t) (c₂ t) = dist v.1.proj w.1.proj := by
    simpa only [maximalGeodesic_zero] using
      PaperLib.ConvexOn.eq_const_of_bddAbove_univ
        (convexOn_dist_maximalGeodesic hK v.1.proj w.1.proj v.1.2 w.1.2) hf_bdd t 0
  set r₀ := dist v.1.proj w.1.proj
  rcases eq_or_lt_of_le (dist_nonneg (x := v.1.proj) (y := w.1.proj)) with hr0 | hr₀_pos
  · exact ⟨0, by rw [unitGeodesicFlow_zero]; exact (eq_of_raysAsymptotic_proj_eq hK
      (dist_eq_zero.mp hr0.symm) (futureEndpoint_eq_iff.mp hfut)).symm⟩
  · let F : ℝ → ℝ → X := fun t u ↦ riemannianExp I X (c₁ t) (u • hadamardLog hK (c₁ t) (c₂ t))
    have hc₁_sm := (isGeodesicCurve_maximalGeodesic (I := I) v.1.proj v.1.2).contMDiff_infty
    have hc₂_sm := (isGeodesicCurve_maximalGeodesic (I := I) w.1.proj w.1.2).contMDiff_infty
    have hF_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := by
      have hdom : {z : TangentBundle I X | z.2 ∈ expDomain I X z.proj} = Set.univ := by
        ext z; rw [Set.mem_ofPred_eq, expDomain_eq_univ_of_completeSpace z.proj]; simp
      have hexp := contMDiffOn_riemannianExp_tangentBundle (I := I) (M := X)
      rw [hdom, contMDiffOn_univ] at hexp
      exact hexp.comp ((contMDiff_iff_contDiff.mpr contDiff_snd).smul_totalSpace
        (((contMDiff_hadamardLog_totalSpace hK).comp (hc₁_sm.prodMk hc₂_sm)).comp
          (contMDiff_iff_contDiff.mpr contDiff_fst)))
    have hF0_geod : F 0 = maximalGeodesic I X v.1.proj (hadamardLog hK v.1.proj w.1.proj) :=
      funext fun u ↦ by
        have hmk : ∀ p₁ p₂ : X, p₁ = v.1.proj → p₂ = w.1.proj →
            maximalGeodesic I X p₁ (hadamardLog hK p₁ p₂) u =
              maximalGeodesic I X v.1.proj (hadamardLog hK v.1.proj w.1.proj) u := by
          rintro p₁ p₂ rfl rfl; rfl
        dsimp only [F]; rw [riemannianExp_smul]
        exact hmk _ _ (maximalGeodesic_zero _ _) (maximalGeodesic_zero _ _)
    have hacc_l : acceleration (leviCivitaConnection I X) (fun s ↦ F s 0) 0 = 0 := by
      rw [show (fun s ↦ F s 0) = c₁ from funext fun s ↦ by
        dsimp only [F]; rw [zero_smul, riemannianExp_zero]]
      exact acceleration_maximalGeodesic_eq_zero
        (geodesicInterval_eq_univ_of_completeSpace (I := I) (M := X) _ _ ▸ mem_univ _)
    have hacc_r : acceleration (leviCivitaConnection I X) (fun s ↦ F s 1) 0 = 0 := by
      rw [show (fun s ↦ F s 1) = c₂ from funext fun s ↦ by
        dsimp only [F]; rw [one_smul, riemannianExp_hadamardLog]]
      exact acceleration_maximalGeodesic_eq_zero
        (geodesicInterval_eq_univ_of_completeSpace (I := I) (M := X) _ _ ▸ mem_univ _)
    have hE_const : (fun t ↦ energy I (F t) 0 1) = fun _ ↦ r₀ ^ 2 / 2 := funext fun t ↦ by
      have hFt : F t = maximalGeodesic I X (c₁ t) (hadamardLog hK (c₁ t) (c₂ t)) :=
        funext fun u ↦ riemannianExp_smul _ _ _
      have hI := geodesicInterval_eq_univ_of_completeSpace (I := I)
        (c₁ t) (hadamardLog hK (c₁ t) (c₂ t))
      rw [hFt, energy_maximalGeodesic (hI ▸ mem_univ 0) (hI ▸ mem_univ 1), sub_zero, one_mul,
        norm_hadamardLog, hr₀ t]
    have h2nd := hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero
      (fun t _ ↦ (hF_sm (0, t)).of_le (by simp))
      ((isGeodesicCurveOn_univ.mpr (hF0_geod ▸ isGeodesicCurve_maximalGeodesic _ _)).mono
        isOpen_Ioo.uniqueDiffOn (subset_univ _)) hacc_l hacc_r
    rw [hE_const] at h2nd
    have h0_d : HasDerivAt (deriv (fun _ : ℝ ↦ r₀ ^ 2 / 2)) 0 0 := by
      rw [show deriv (fun _ : ℝ ↦ r₀ ^ 2 / 2) = fun _ ↦ 0 from funext fun _ ↦ by simp]
      exact hasDerivAt_const 0 0
    have hidx0 : geodesicIndexForm I (F 0) (variationField I F) (variationField I F) 0 1 = 0 :=
      h2nd.unique h0_d
    set γ := F 0; set J := variationField I F; set T := curveVelocity I γ
    have hγ_on : IsGeodesicCurveOn I γ Set.univ :=
      isGeodesicCurveOn_univ.mpr (hF0_geod ▸ isGeodesicCurve_maximalGeodesic _ _)
    have hJ_sm :
        ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun u ↦ TotalSpace.mk' E (γ u) (J u)) := fun u ↦ by
      have hswap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × ℝ ↦ (z.2, z.1)) :=
        contMDiff_iff_contDiff.mpr (by fun_prop)
      have hcomp :=
        ((hF_sm.comp hswap).contMDiffAt (x := (u, (0 : ℝ)))).contMDiffAt_curveVelocity_snd
          (f := fun a b ↦ F b a) (m := ∞) (by simp)
      exact (hcomp.comp u (contMDiff_iff_contDiff.mpr
        (contDiff_prodMk_left (0 : ℝ))).contMDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by
          simp [J, γ, variationField_apply])
    have hgeod_props : ∀ {δ : ℝ → X},
        δ = maximalGeodesic I X v.1.proj (hadamardLog hK v.1.proj w.1.proj) →
        (∀ u : ℝ, ‖curveVelocity I δ u‖ = r₀) ∧
        (∀ u : ℝ, alongCurve (leviCivitaConnection I X) δ (curveVelocity I δ) u = 0) ∧
        TotalSpace.mk' E (δ 0) (curveVelocity I δ 0) =
          TotalSpace.mk' E v.1.proj (hadamardLog hK v.1.proj w.1.proj) := by
      rintro δ rfl; refine ⟨fun u ↦ ?_, fun u ↦ ?_, ?_⟩
      · rw [norm_curveVelocity_maximalGeodesic, norm_hadamardLog]
      · rw [← acceleration_def]; exact acceleration_maximalGeodesic_eq_zero
          (geodesicInterval_eq_univ_of_completeSpace (I := I) (M := X) _ _ ▸ mem_univ _)
      · exact TotalSpace.ext (maximalGeodesic_zero _ _) (by
          dsimp only; rw [curveVelocity_maximalGeodesic_zero]
          exact TauCeti.heq_tangentSpaceCast (maximalGeodesic_zero _ _).symm _)
    obtain ⟨hT_norm, hDT, hT0_tot⟩ := hgeod_props hF0_geod
    have hJ0_eq :=
      perp_zero_at_zero_of_index_nonpos hK₁ hκ₁ hr₀_pos hγ_on hJ_sm hT_norm hDT hidx0
    set a0 := ⟪J 0, T 0⟫_ℝ / r₀ ^ 2
    have hJ0_tot : TotalSpace.mk' E (γ 0) (J 0) = v.1 := by
      have hc : (fun t ↦ F t 0) = c₁ :=
        funext fun t ↦ by dsimp only [F]; rw [zero_smul, riemannianExp_zero]
      have hmk : ∀ {δ : ℝ → X}, δ = c₁ → TotalSpace.mk' E (δ 0) (curveVelocity I δ 0) = v.1 := by
        rintro δ rfl; exact TotalSpace.ext (maximalGeodesic_zero _ _) (by
          dsimp only; rw [curveVelocity_maximalGeodesic_zero]
          exact TauCeti.heq_tangentSpaceCast (maximalGeodesic_zero _ _).symm _)
      dsimp only [J, γ]; rw [variationField_apply]; exact hmk hc
    have hscale : v.1 = TotalSpace.mk' E v.1.proj (a0 • hadamardLog hK v.1.proj w.1.proj) := by
      have h1 : TotalSpace.mk' E (γ 0) (J 0) = TotalSpace.mk' E (γ 0) (a0 • T 0) :=
        TotalSpace.ext rfl (heq_of_eq hJ0_eq)
      have h2 : TotalSpace.mk' E (γ 0) (a0 • T 0) =
          TotalSpace.mk' E v.1.proj (a0 • hadamardLog hK v.1.proj w.1.proj) :=
        congrArg (fun z : TangentBundle I X ↦ TotalSpace.mk' E z.proj (a0 • z.2)) hT0_tot
      exact hJ0_tot.symm.trans (h1.trans h2)
    have hv_eq_sm : v.1.2 = a0 • hadamardLog hK v.1.proj w.1.proj := TotalSpace.mk_inj.mp hscale
    have ha0_sq : (a0 * r₀) ^ 2 = 1 := by
      have hn := congrArg norm hv_eq_sm
      rw [(mem_unitTangentSet_iff I X).mp v.2, norm_smul, Real.norm_eq_abs, norm_hadamardLog] at hn
      calc (a0 * r₀) ^ 2 = (|a0| * r₀) ^ 2 := by rw [mul_pow, ← sq_abs a0, ← mul_pow]
        _ = 1 := by rw [← hn, one_pow]
    let s := a0 * r₀ ^ 2
    have hproj_s : (unitGeodesicFlow I X s v).1.proj = w.1.proj := by
      rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, ← riemannianExp_smul, hv_eq_sm,
        smul_smul, show s * a0 = (a0 * r₀) ^ 2 from by dsimp only [s]; ring, ha0_sq, one_smul,
        riemannianExp_hadamardLog]
    refine ⟨s, (eq_of_raysAsymptotic_proj_eq hK hproj_s ?_).symm⟩
    rw [← futureEndpoint_eq_iff, futureEndpoint_unitGeodesicFlow]; exact hfut

end VisibilityAndUniqueness

/-! ### 4. Flat Euclidean Sharpness Witnesses -/

section Witnesses

private theorem euclidean_ray_mk (p u : EuclideanSpace ℝ (Fin 2))
    {z : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (hz : z = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p
      ((NormedSpace.fromTangentSpace p).symm u)) (t : ℝ) :
    maximalGeodesic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) z.proj z.2 t =
      p + t • u := by subst hz; exact maximalGeodesic_model_space p u t

/-- **Flat sharpness for uniqueness (`K ≡ 0`).** On `EuclideanSpace ℝ (Fin 2)`, the parallel
unit tangent vectors `(0, e₀)` and `(e₁, e₀)` share both ideal endpoints (`endpointMap`
coincides) yet lie on distinct orbits of `unitGeodesicFlow`. -/
theorem euclideanSpace_visualBoundary_parallel_nonunique_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I₂ := 𝓘(ℝ, E₂)
    let _ : SimplyConnectedSpace E₂ :=
      let _ : SimplyConnectedSpace (Set.univ : Set E₂) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set E₂)).contractibleSpace ⟨0, trivial⟩)
      (Homeomorph.Set.univ E₂).symm.toHomotopyEquiv.simplyConnectedSpace
    let hK : HasNonposSectionalCurvature I₂ E₂ := hasNonposSectionalCurvature_model_space
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let e₁ : E₂ := EuclideanSpace.single 1 1
    let v : UnitTangentBundle I₂ E₂ := ⟨TotalSpace.mk' E₂ 0
      ((NormedSpace.fromTangentSpace (0 : E₂)).symm e₀), by
        rw [mem_unitTangentSet_iff, norm_tangentSpace_vectorSpace,
          ContinuousLinearEquiv.apply_symm_apply]; exact EuclideanSpace.orthonormal_single.1 0⟩
    let w : UnitTangentBundle I₂ E₂ := ⟨TotalSpace.mk' E₂ e₁
      ((NormedSpace.fromTangentSpace e₁).symm e₀), by
        rw [mem_unitTangentSet_iff, norm_tangentSpace_vectorSpace,
          ContinuousLinearEquiv.apply_symm_apply]; exact EuclideanSpace.orthonormal_single.1 0⟩
    endpointMap hK v = endpointMap hK w ∧ ∀ s : ℝ, w ≠ unitGeodesicFlow I₂ E₂ s v := by
  intro E₂ I₂ instSC hK e₀ e₁ v w
  have he₁ : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have hgv (t : ℝ) : maximalGeodesic I₂ E₂ v.1.proj v.1.2 t = t • e₀ := by
    simpa only [zero_add] using euclidean_ray_mk 0 e₀ rfl t
  have hfut : futureEndpoint I₂ E₂ v = futureEndpoint I₂ E₂ w :=
    futureEndpoint_eq_iff.mpr ((raysAsymptotic_def _ _ _ _).mpr
      ⟨1, by rintro _ ⟨t, _, rfl⟩; dsimp only; rw [hgv t, euclidean_ray_mk e₁ e₀ rfl t,
        dist_eq_norm, sub_add_cancel_right, norm_neg, he₁]⟩)
  have hpast : pastEndpoint I₂ E₂ v = pastEndpoint I₂ E₂ w := by
    rw [pastEndpoint_def, pastEndpoint_def, futureEndpoint_eq_iff, raysAsymptotic_def]
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩; dsimp only
    rw [flipUnitTangent_val, flipUnitTangent_val, maximalGeodesic_neg, maximalGeodesic_neg,
      Function.comp_apply, Function.comp_apply, hgv (-t), euclidean_ray_mk e₁ e₀ rfl (-t),
      dist_eq_norm, sub_add_cancel_right, norm_neg, he₁]
  refine ⟨Subtype.ext (Prod.ext hpast hfut), fun s hs ↦ ?_⟩
  have hp := congrArg (fun z : UnitTangentBundle I₂ E₂ ↦ z.1.proj) hs
  rw [unitGeodesicFlow_val, completeGeodesicFlow_proj] at hp
  change e₁ = maximalGeodesic I₂ E₂ v.1.proj v.1.2 s at hp; rw [hgv s] at hp
  have h0 := congrArg (fun x : E₂ ↦ ⟪e₁, x⟫_ℝ) hp
  rw [real_inner_self_eq_norm_sq, he₁, one_pow, real_inner_smul_right,
    EuclideanSpace.orthonormal_single.2 (by decide : (1 : Fin 2) ≠ 0), mul_zero] at h0
  exact one_ne_zero h0

/-- **Flat sharpness for visibility (`K ≡ 0`).** On `EuclideanSpace ℝ (Fin 2)`, the ideal
boundary points `(0, e₀)⁺` and `(0, e₁)⁺` are distinct yet not joined by any geodesic
(`∉ Set.range (endpointMap hK)`). -/
theorem euclideanSpace_visualBoundary_not_surjective_endpointMap_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I₂ := 𝓘(ℝ, E₂)
    let _ : SimplyConnectedSpace E₂ :=
      let _ : SimplyConnectedSpace (Set.univ : Set E₂) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set E₂)).contractibleSpace ⟨0, trivial⟩)
      (Homeomorph.Set.univ E₂).symm.toHomotopyEquiv.simplyConnectedSpace
    let hK : HasNonposSectionalCurvature I₂ E₂ := hasNonposSectionalCurvature_model_space
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let e₁ : E₂ := EuclideanSpace.single 1 1
    let v₀ : UnitTangentBundle I₂ E₂ := ⟨TotalSpace.mk' E₂ 0
      ((NormedSpace.fromTangentSpace (0 : E₂)).symm e₀), by
        rw [mem_unitTangentSet_iff, norm_tangentSpace_vectorSpace,
          ContinuousLinearEquiv.apply_symm_apply]; exact EuclideanSpace.orthonormal_single.1 0⟩
    let v₁ : UnitTangentBundle I₂ E₂ := ⟨TotalSpace.mk' E₂ 0
      ((NormedSpace.fromTangentSpace (0 : E₂)).symm e₁), by
        rw [mem_unitTangentSet_iff, norm_tangentSpace_vectorSpace,
          ContinuousLinearEquiv.apply_symm_apply]; exact EuclideanSpace.orthonormal_single.1 1⟩
    ∃ hne : futureEndpoint I₂ E₂ v₀ ≠ futureEndpoint I₂ E₂ v₁,
      ⟨(futureEndpoint I₂ E₂ v₀, futureEndpoint I₂ E₂ v₁), hne⟩ ∉
        Set.range (endpointMap hK) := by
  intro E₂ I₂ instSC hK e₀ e₁ v₀ v₁
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₁ : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have hne : futureEndpoint I₂ E₂ v₀ ≠ futureEndpoint I₂ E₂ v₁ := fun h ↦ by
    have hvec : (NormedSpace.fromTangentSpace (0 : E₂)).symm e₀ =
        (NormedSpace.fromTangentSpace (0 : E₂)).symm e₁ := TotalSpace.mk_inj.mp
      (congrArg Subtype.val (eq_of_raysAsymptotic_proj_eq hK (v := v₀) (w := v₁) rfl
        (futureEndpoint_eq_iff.mp h)))
    have h0 := congrArg (fun x : TangentSpace I₂ (0 : E₂) ↦
      ⟪e₀, NormedSpace.fromTangentSpace (0 : E₂) x⟫_ℝ) hvec
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_self_eq_norm_sq, he₀, one_pow,
      EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)] at h0
    exact one_ne_zero h0
  refine ⟨hne, ?_⟩; rintro ⟨w, hw⟩
  set p := w.1.proj; let u : E₂ := NormedSpace.fromTangentSpace p w.1.2
  have hdir : ∀ {a : E₂} {va : UnitTangentBundle I₂ E₂},
      va.1 = TotalSpace.mk' E₂ 0 ((NormedSpace.fromTangentSpace (0 : E₂)).symm a) →
      ∀ {z : UnitTangentBundle I₂ E₂} {u' : E₂},
      z.1 = TotalSpace.mk' E₂ p ((NormedSpace.fromTangentSpace p).symm u') →
      futureEndpoint I₂ E₂ z = futureEndpoint I₂ E₂ va → u' = a :=
    fun {a va} hva {z u'} hz he ↦ by
      by_contra hne_v
      have hdp : 0 < ‖u' - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_v)
      let t := (2 * dist p 0 + 1) / ‖u' - a‖
      have hb := (raysAsymptotic_iff_le_dist_proj hK).mp
        (futureEndpoint_eq_iff.mp he) t (by positivity)
      rw [euclidean_ray_mk p u' hz t, euclidean_ray_mk 0 a hva t, zero_add,
        congrArg TotalSpace.proj hz, congrArg TotalSpace.proj hva, dist_eq_norm, dist_eq_norm,
        sub_zero, show p + t • u' - t • a = t • (u' - a) + p by module] at hb
      have htri := norm_sub_le (t • (u' - a) + p) p
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
        show t * ‖u' - a‖ = 2 * dist p 0 + 1 from by dsimp only [t]; field_simp [hdp.ne'],
        dist_eq_norm, sub_zero] at htri
      linarith [norm_nonneg p]
  have hu_eq : u = e₁ := hdir (va := v₁) rfl
    (TotalSpace.ext rfl (heq_of_eq ((NormedSpace.fromTangentSpace p).symm_apply_apply w.1.2).symm))
    (congrArg (·.1.2) hw)
  have hw_flip : (flipUnitTangent I₂ E₂ w).1 =
      TotalSpace.mk' E₂ p ((NormedSpace.fromTangentSpace p).symm (-u)) := by
    rw [flipUnitTangent_val]; dsimp only [u]
    rw [map_neg, (NormedSpace.fromTangentSpace p).symm_apply_apply]
  have h0 : ⟪e₀, e₁⟫_ℝ = ⟪-e₁, e₁⟫_ℝ := by
    rw [← hdir (va := v₀) rfl hw_flip (by rw [← pastEndpoint_def]; exact congrArg (·.1.1) hw),
      hu_eq]
  rw [EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1), inner_neg_left,
    real_inner_self_eq_norm_sq, he₁, one_pow] at h0
  linarith

end Witnesses

end Riemannian

end
