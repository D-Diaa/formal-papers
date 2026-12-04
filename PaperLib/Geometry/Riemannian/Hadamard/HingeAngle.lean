/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Hadamard.CartanHadamard
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Betweenness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Unit Geodesic Directions and Riemannian Hinge Angles on Hadamard Manifolds

This module develops unit geodesic directions (`Riemannian.hadamardDir`) and Riemannian hinge
angles (`Riemannian.hadamardAngle`) on Hadamard manifolds (`HasNonposSectionalCurvature I M` with
`CompleteSpace M` and `SimplyConnectedSpace M`), proving the direction reversal identity, cosine
inner-product identities, the angular triangle inequality, metric characterizations of angles `0`
and `π`, joint continuity on nondegenerate triples, invariance under `RiemannianIsometry`, and
concrete Euclidean and hyperbolic witnesses, under standard Lean axioms.

## Main declarations

* `Riemannian.hadamardDir`, `Riemannian.hadamardDir_def`, `Riemannian.hadamardDir_self`,
  `Riemannian.dist_smul_hadamardDir`, `Riemannian.norm_hadamardDir`,
  `Riemannian.maximalGeodesic_hadamardDir_dist`, `Riemannian.hadamardDir_maximalGeodesic`,
  `Riemannian.hadamardDir_neg_eq`, `Riemannian.totalSpace_mk_hadamardDir_neg_eq`:
  unit geodesic directions and terminal-velocity reversal identity.
* `Riemannian.hadamardAngle`, `Riemannian.hadamardAngle_def`, `Riemannian.hadamardAngle_comm`,
  `Riemannian.hadamardAngle_nonneg`, `Riemannian.hadamardAngle_le_pi`,
  `Riemannian.hadamardAngle_mem_Icc`, `Riemannian.hadamardAngle_eq_angle_hadamardDir`,
  `Riemannian.cos_hadamardAngle`, `Riemannian.inner_hadamardLog_eq_mul_cos_hadamardAngle`,
  `Riemannian.hadamardAngle_triangle`, `Riemannian.hadamardAngle_maximalGeodesic_eq_pi`,
  `Riemannian.hadamardAngle_geodesic_eq_pi`, `Riemannian.hadamardAngle_eq_pi_iff`,
  `Riemannian.hadamardAngle_eq_zero_of_same_ray`,
  `Riemannian.hadamardAngle_maximalGeodesic_eq_zero`, `Riemannian.hadamardAngle_eq_zero_iff_dist`,
  `Riemannian.continuous_hadamardLog_totalSpace`, `Riemannian.continuousAt_hadamardAngle`:
  Riemannian hinge angle, cosine laws, angular triangle inequality, collinearity criteria, and
  joint continuity.
* `Riemannian.mfderiv_hadamardDir`, `Riemannian.hadamardAngle_map`:
  equivariance of unit directions and invariance of hinge angles under `RiemannianIsometry`.
* `Riemannian.euclideanSpace_hingeAngle_witness`,
  `Riemannian.hyperbolicPlane_hingeAngle_witness`:
  nontrivial witnesses on `ℝ²` and `ℍ²`.
-/

public noncomputable section

open Bundle Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Unit Geodesic Directions (`hadamardDir`) -/

section HadamardDir

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- The **unit geodesic direction** from `p` to `q` in a Hadamard manifold, defined as
`(dist p q)⁻¹ • hadamardLog hK p q`. When `p = q`, this takes the value `0`. -/
def hadamardDir (hK : HasNonposSectionalCurvature I M) (p q : M) : TangentSpace I p :=
  (dist p q)⁻¹ • hadamardLog hK p q

/-- Definitional formula for `hadamardDir`. -/
theorem hadamardDir_def (hK : HasNonposSectionalCurvature I M) (p q : M) :
    hadamardDir hK p q = (dist p q)⁻¹ • hadamardLog hK p q := by rfl

@[simp]
theorem hadamardDir_self (hK : HasNonposSectionalCurvature I M) (p : M) :
    hadamardDir hK p p = 0 := by
  simp [hadamardDir_def]

/-- Scaling the unit geodesic direction `hadamardDir hK p q` by `dist p q` recovers
`hadamardLog hK p q`, including when `p = q`. -/
theorem dist_smul_hadamardDir (hK : HasNonposSectionalCurvature I M) (p q : M) :
    dist p q • hadamardDir hK p q = hadamardLog hK p q := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · rw [hadamardDir_def, smul_inv_smul₀ (dist_ne_zero.mpr hpq)]

/-- For distinct points `p ≠ q`, `hadamardDir hK p q` is a unit tangent vector at `p`. -/
theorem norm_hadamardDir (hK : HasNonposSectionalCurvature I M) {p q : M} (hpq : p ≠ q) :
    ‖hadamardDir hK p q‖ = 1 := by
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  rw [hadamardDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    norm_hadamardLog, inv_mul_cancel₀ hpos.ne']

/-- Evaluating the maximal geodesic in direction `hadamardDir hK p q` at time `dist p q` reaches
`q`, including when `p = q`. -/
theorem maximalGeodesic_hadamardDir_dist (hK : HasNonposSectionalCurvature I M) (p q : M) :
    maximalGeodesic I M p (hadamardDir hK p q) (dist p q) = q := by
  rw [← riemannianExp_smul, dist_smul_hadamardDir, riemannianExp_hadamardLog]

/-- Along any unit-speed radial geodesic ray `t > 0`, the unit geodesic direction recovers the
initial unit velocity `u`. -/
theorem hadamardDir_maximalGeodesic (hK : HasNonposSectionalCurvature I M)
    {p : M} {u : TangentSpace I p} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    hadamardDir hK p (maximalGeodesic I M p u t) = u := by
  rw [hadamardDir_def, ← riemannianExp_smul, dist_riemannianExp_eq_norm hK,
    hadamardLog_riemannianExp, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one,
    inv_smul_smul₀ ht.ne']

/-- **Direction reversal along the connecting geodesic.** The unit geodesic direction from `q` to
`p` equals the negated terminal velocity of the connecting geodesic from `p` to `q` at time
`dist p q`, transported along `maximalGeodesic_hadamardDir_dist`. -/
theorem hadamardDir_neg_eq (hK : HasNonposSectionalCurvature I M) (p q : M) :
    hadamardDir hK q p =
      tangentSpaceCast I (maximalGeodesic I M p (hadamardDir hK p q) (dist p q)) q
        (-curveVelocity I (maximalGeodesic I M p (hadamardDir hK p q)) (dist p q)) := by
  set d := dist p q
  set u := hadamardDir hK p q
  set γ := maximalGeodesic I M p u
  have hγd : γ d = q := maximalGeodesic_hadamardDir_dist hK p q
  rcases eq_or_ne p q with rfl | hpq
  · have hzero : u = 0 := hadamardDir_self hK p
    have hvel0 : curveVelocity I γ d = 0 := by
      rw [show γ = fun _ : ℝ ↦ p by simp [γ, hzero]]
      exact curveVelocity_const (I := I) p
    rw [hadamardDir_self, hvel0, neg_zero, map_zero]
  · have hI : geodesicInterval I M p u = Set.univ := geodesicInterval_eq_univ_of_completeSpace p u
    have hd_pos : 0 < d := dist_pos.mpr hpq
    have hadd := maximalGeodesic_add (I := I) (M := M) (p := p) (v := u)
      (hI ▸ mem_univ d) (hI ▸ mem_univ (d + (-d)))
    rw [add_neg_cancel, maximalGeodesic_zero, hI, curveVelocityWithin_univ] at hadd
    have hexp_back :
        riemannianExp I M (γ d) ((-d) • curveVelocity I γ d) = p := by
      rw [riemannianExp_smul, ← hadd]
    have hlog_back :
        hadamardLog hK (γ d) p = d • (-curveVelocity I γ d) := by
      have h := hadamardLog_riemannianExp hK (γ d) ((-d) • curveVelocity I γ d)
      rw [hexp_back, neg_smul, ← smul_neg] at h
      exact h
    have hdist_γd : dist (γ d) p = d := by rw [hγd, dist_comm]
    have hdir_γd :
        hadamardDir hK (γ d) p = -curveVelocity I γ d := by
      rw [hadamardDir_def, hdist_γd, hlog_back, inv_smul_smul₀ hd_pos.ne']
    have htr : ∀ (x : M) (hx : x = q) (w : TangentSpace I x),
        hadamardDir hK x p = w → hadamardDir hK q p = tangentSpaceCast I x q w := by
      intro x hx w h
      subst hx
      exact h
    exact htr (γ d) hγd (-curveVelocity I γ d) hdir_γd

/-- Total-space form of `hadamardDir_neg_eq`: `(q, hadamardDir hK q p)` equals the flipped
terminal velocity vector of the connecting geodesic in `TangentBundle I M`. -/
theorem totalSpace_mk_hadamardDir_neg_eq (hK : HasNonposSectionalCurvature I M) (p q : M) :
    (TotalSpace.mk' E q (hadamardDir hK q p) : TangentBundle I M) =
      TotalSpace.mk' E (maximalGeodesic I M p (hadamardDir hK p q) (dist p q))
        (-curveVelocity I (maximalGeodesic I M p (hadamardDir hK p q)) (dist p q)) := by
  rw [hadamardDir_neg_eq]
  exact TotalSpace.ext (maximalGeodesic_hadamardDir_dist hK p q).symm
    (TauCeti.heq_tangentSpaceCast (maximalGeodesic_hadamardDir_dist hK p q) _)

end HadamardDir

/-! ### 2. Riemannian Hinge Angle (`hadamardAngle`) -/

section HadamardAngle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- The **Riemannian hinge angle** at `p` between `x` and `y` in a Hadamard manifold, defined as
the unoriented inner-product angle in `T_p M` between `hadamardLog hK p x` and
`hadamardLog hK p y`. When `x = p` or `y = p`, it inherits Mathlib's totalized value `π / 2`. -/
def hadamardAngle (hK : HasNonposSectionalCurvature I M) (p x y : M) : ℝ :=
  InnerProductGeometry.angle (hadamardLog hK p x) (hadamardLog hK p y)

/-- Definitional formula for `hadamardAngle`. -/
theorem hadamardAngle_def (hK : HasNonposSectionalCurvature I M) (p x y : M) :
    hadamardAngle hK p x y =
      InnerProductGeometry.angle (hadamardLog hK p x) (hadamardLog hK p y) := by rfl

/-- Symmetry of the Riemannian hinge angle in its outer points. -/
theorem hadamardAngle_comm (hK : HasNonposSectionalCurvature I M) (p x y : M) :
    hadamardAngle hK p x y = hadamardAngle hK p y x :=
  InnerProductGeometry.angle_comm _ _

/-- The Riemannian hinge angle is nonnegative. -/
theorem hadamardAngle_nonneg (hK : HasNonposSectionalCurvature I M) (p x y : M) :
    0 ≤ hadamardAngle hK p x y :=
  InnerProductGeometry.angle_nonneg _ _

/-- The Riemannian hinge angle is at most `π`. -/
theorem hadamardAngle_le_pi (hK : HasNonposSectionalCurvature I M) (p x y : M) :
    hadamardAngle hK p x y ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- The Riemannian hinge angle lies in `[0, π]`. -/
theorem hadamardAngle_mem_Icc (hK : HasNonposSectionalCurvature I M) (p x y : M) :
    hadamardAngle hK p x y ∈ Icc 0 Real.pi :=
  ⟨hadamardAngle_nonneg hK p x y, hadamardAngle_le_pi hK p x y⟩

@[simp]
theorem hadamardAngle_left_self (hK : HasNonposSectionalCurvature I M) (p y : M) :
    hadamardAngle hK p p y = Real.pi / 2 := by
  simp [hadamardAngle_def]

@[simp]
theorem hadamardAngle_right_self (hK : HasNonposSectionalCurvature I M) (p x : M) :
    hadamardAngle hK p x p = Real.pi / 2 := by
  simp [hadamardAngle_def]

@[simp]
theorem hadamardAngle_self (hK : HasNonposSectionalCurvature I M) {p x : M} (hx : x ≠ p) :
    hadamardAngle hK p x x = 0 :=
  InnerProductGeometry.angle_self ((hadamardLog_eq_zero_iff hK).not.mpr hx)

/-- Away from the vertex `p`, `hadamardAngle` equals the inner-product angle between the unit
geodesic directions `hadamardDir hK p x` and `hadamardDir hK p y`. -/
theorem hadamardAngle_eq_angle_hadamardDir (hK : HasNonposSectionalCurvature I M)
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    hadamardAngle hK p x y =
      InnerProductGeometry.angle (hadamardDir hK p x) (hadamardDir hK p y) := by
  have hpx : 0 < dist p x := dist_pos.mpr hx.symm
  have hpy : 0 < dist p y := dist_pos.mpr hy.symm
  rw [hadamardAngle_def, ← dist_smul_hadamardDir hK p x, ← dist_smul_hadamardDir hK p y,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hpx,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hpy]

/-- Cosine of `hadamardAngle` away from the vertex equals the inner product of unit directions. -/
theorem cos_hadamardAngle (hK : HasNonposSectionalCurvature I M)
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Real.cos (hadamardAngle hK p x y) = inner ℝ (hadamardDir hK p x) (hadamardDir hK p y) := by
  rw [hadamardAngle_eq_angle_hadamardDir hK hx hy, InnerProductGeometry.cos_angle,
    norm_hadamardDir hK hx.symm, norm_hadamardDir hK hy.symm, mul_one, div_one]

/-- Inner product of global logarithms equals `dist p x * dist p y * cos (hadamardAngle hK p x y)`,
valid for all `p, x, y : M` (including `x = p` or `y = p`). -/
theorem inner_hadamardLog_eq_mul_cos_hadamardAngle (hK : HasNonposSectionalCurvature I M)
    (p x y : M) :
    inner ℝ (hadamardLog hK p x) (hadamardLog hK p y) =
      dist p x * dist p y * Real.cos (hadamardAngle hK p x y) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (hadamardLog hK p x) (hadamardLog hK p y)
  rw [norm_hadamardLog, norm_hadamardLog, ← hadamardAngle_def] at h
  linarith

/-- **Triangle inequality for Riemannian hinge angles.** For distinct outer points from the vertex
`p`, `hadamardAngle hK p x z ≤ hadamardAngle hK p x y + hadamardAngle hK p y z`. -/
theorem hadamardAngle_triangle (hK : HasNonposSectionalCurvature I M)
    {p x y z : M} (hx : x ≠ p) (hy : y ≠ p) (hz : z ≠ p) :
    hadamardAngle hK p x z ≤ hadamardAngle hK p x y + hadamardAngle hK p y z := by
  rw [hadamardAngle_eq_angle_hadamardDir hK hx hz,
    hadamardAngle_eq_angle_hadamardDir hK hx hy,
    hadamardAngle_eq_angle_hadamardDir hK hy hz]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- Along a maximal geodesic with nonzero velocity, points at opposite signs of the parameter
form an angle `π` at the base point. -/
theorem hadamardAngle_maximalGeodesic_eq_pi (hK : HasNonposSectionalCurvature I M)
    {p : M} {v : TangentSpace I p} (hv : v ≠ 0) {s t : ℝ} (hs : s < 0) (ht : 0 < t) :
    hadamardAngle hK p (maximalGeodesic I M p v s) (maximalGeodesic I M p v t) = Real.pi := by
  rw [hadamardAngle_def, ← riemannianExp_smul, ← riemannianExp_smul,
    hadamardLog_riemannianExp, hadamardLog_riemannianExp,
    InnerProductGeometry.angle_smul_left_of_neg _ _ hs,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht,
    InnerProductGeometry.angle_neg_self_of_ne_zero hv]

/-- **Geodesic straight-angle property.** If `γ` is a geodesic on `[a, b]` passing through `γ τ` at
an interior time `a < τ < b` with `γ a ≠ γ τ`, then the hinge angle at `γ τ` between `γ a` and
`γ b` equals `π`. -/
theorem hadamardAngle_geodesic_eq_pi (hK : HasNonposSectionalCurvature I M)
    {γ : ℝ → M} {a τ b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (haτ : a < τ) (hτb : τ < b) (hxp : γ a ≠ γ τ) :
    hadamardAngle hK (γ τ) (γ a) (γ b) = Real.pi := by
  let δ : ℝ → M := fun s ↦ γ (τ + s)
  let sIcc : Set ℝ := Icc (a - τ) (b - τ)
  have hs_lt : a - τ < b - τ := sub_lt_sub_right (haτ.trans hτb) τ
  have hmaps : MapsTo (fun s : ℝ ↦ (1 : ℝ) * s + τ) sIcc (Icc a b) := by
    intro s hs
    simp only [one_mul, mem_Icc] at hs ⊢
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hδ_geod : IsGeodesicCurveOn I δ sIcc := by
    simpa only [δ, Function.comp_def, one_mul, add_comm] using
      hγ.comp_affine 1 τ (uniqueDiffOn_Icc hs_lt) hmaps
  have h0_mem : (0 : ℝ) ∈ sIcc := ⟨sub_nonpos.mpr haτ.le, sub_nonneg.mpr hτb.le⟩
  let v : TangentSpace I (γ τ) :=
    tangentSpaceCast I (δ 0) (γ τ) (curveVelocityWithin I δ sIcc 0)
  have hδ0 : δ 0 = γ τ := by simp [δ]
  have hδ_from : IsGeodesicCurveOnFrom I δ sIcc (γ τ) v :=
    ⟨hδ_geod, h0_mem, TotalSpace.ext hδ0 (TauCeti.heq_tangentSpaceCast hδ0 _).symm⟩
  have heq : EqOn (maximalGeodesic I M (γ τ) v) δ sIcc :=
    hδ_from.eqOn_maximalGeodesic_of_subset isPreconnected_Icc
      ((geodesicInterval_eq_univ_of_completeSpace (γ τ) v).symm ▸ subset_univ _)
  have ha_mem : a - τ ∈ sIcc := left_mem_Icc.mpr hs_lt.le
  have hb_mem : b - τ ∈ sIcc := right_mem_Icc.mpr hs_lt.le
  have hxa : γ a = maximalGeodesic I M (γ τ) v (a - τ) := by
    rw [heq ha_mem]
    simp [δ]
  have hyb : γ b = maximalGeodesic I M (γ τ) v (b - τ) := by
    rw [heq hb_mem]
    simp [δ]
  have hv0 : v ≠ 0 := by
    intro hvz
    rw [hvz, maximalGeodesic_zero_velocity] at hxa
    exact hxp hxa
  rw [hxa, hyb]
  exact hadamardAngle_maximalGeodesic_eq_pi hK hv0 (sub_neg.mpr haτ) (sub_pos.mpr hτb)

/-- **Metric betweenness characterization of angle `π`.** For `x ≠ p` and `y ≠ p`, the hinge
angle at `p` equals `π` if and only if `dist x y = dist x p + dist p y`. -/
theorem hadamardAngle_eq_pi_iff (hK : HasNonposSectionalCurvature I M)
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    hadamardAngle hK p x y = Real.pi ↔ dist x y = dist x p + dist p y := by
  have hx0 : hadamardLog hK p x ≠ 0 := (hadamardLog_eq_zero_iff hK).not.mpr hx
  have hy0 : hadamardLog hK p y ≠ 0 := (hadamardLog_eq_zero_iff hK).not.mpr hy
  constructor
  · intro hpi
    rw [hadamardAngle_def, InnerProductGeometry.angle_eq_pi_iff] at hpi
    obtain ⟨_, r, hr, hlog⟩ := hpi
    let v := hadamardLog hK p x
    have hx_eq : x = maximalGeodesic I M p v 1 := by
      rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
    have hy_eq : y = maximalGeodesic I M p v r := by
      rw [← riemannianExp_smul, ← hlog, riemannianExp_hadamardLog]
    rw [dist_comm x p, ← norm_hadamardLog hK p x, ← norm_hadamardLog hK p y, hlog, norm_smul,
      Real.norm_eq_abs, abs_of_neg hr]
    conv_lhs => rw [hx_eq, hy_eq, dist_maximalGeodesic_eq_abs_mul_norm hK]
    rw [abs_of_pos (by linarith : 0 < 1 - r)]
    change (1 - r) * ‖v‖ = ‖v‖ + -r * ‖v‖
    ring
  · intro hdist
    have hray : SameRay ℝ (hadamardLog hK p x) (-hadamardLog hK p y) := by
      by_contra hnot
      have hlt := dist_riemannianExp_lt_norm_add_norm
        (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ (hadamardLog hK p x))
        (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ (hadamardLog hK p y))
        hnot
      rw [riemannianExp_hadamardLog, riemannianExp_hadamardLog, norm_hadamardLog, norm_hadamardLog,
        dist_comm p x] at hlt
      linarith
    have hunit := (sameRay_iff_inv_norm_smul_eq_of_ne hx0 (neg_ne_zero.mpr hy0)).mp hray
    rw [norm_neg, smul_neg] at hunit
    have hdir : hadamardDir hK p y = -hadamardDir hK p x := by
      rw [hadamardDir_def, hadamardDir_def, ← norm_hadamardLog hK p x, ← norm_hadamardLog hK p y,
        ← neg_eq_iff_eq_neg.mpr hunit]
    have hdir_ne : hadamardDir hK p x ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_hadamardDir hK hx.symm]
      exact one_ne_zero
    rw [hadamardAngle_eq_angle_hadamardDir hK hx hy, hdir,
      InnerProductGeometry.angle_self_neg_of_ne_zero hdir_ne]

/-- Points on the same ray in `T_p M` (away from `p`) have hinge angle `0`. -/
theorem hadamardAngle_eq_zero_of_same_ray (hK : HasNonposSectionalCurvature I M)
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p)
    (hray : SameRay ℝ (hadamardLog hK p x) (hadamardLog hK p y)) :
    hadamardAngle hK p x y = 0 := by
  have hx0 : hadamardLog hK p x ≠ 0 := (hadamardLog_eq_zero_iff hK).not.mpr hx
  have hy0 : hadamardLog hK p y ≠ 0 := (hadamardLog_eq_zero_iff hK).not.mpr hy
  have hunit := (sameRay_iff_inv_norm_smul_eq_of_ne hx0 hy0).mp hray
  have hdir : hadamardDir hK p x = hadamardDir hK p y := by
    rw [hadamardDir_def, hadamardDir_def, ← norm_hadamardLog hK p x, ← norm_hadamardLog hK p y,
      hunit]
  have hdir_ne : hadamardDir hK p y ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_hadamardDir hK hy.symm]
    exact one_ne_zero
  rw [hadamardAngle_eq_angle_hadamardDir hK hx hy, hdir,
    InnerProductGeometry.angle_self hdir_ne]

/-- Points at positive times on the same maximal geodesic ray from `p` have hinge angle `0`. -/
theorem hadamardAngle_maximalGeodesic_eq_zero (hK : HasNonposSectionalCurvature I M)
    {p : M} {v : TangentSpace I p} (hv : v ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    hadamardAngle hK p (maximalGeodesic I M p v s) (maximalGeodesic I M p v t) = 0 := by
  rw [hadamardAngle_def, ← riemannianExp_smul, ← riemannianExp_smul,
    hadamardLog_riemannianExp, hadamardLog_riemannianExp,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht,
    InnerProductGeometry.angle_self hv]

/-- **Characterization of angle `0`.** For `x ≠ p` and `y ≠ p`, `hadamardAngle hK p x y = 0` if
and only if `dist x y = |dist p x - dist p y|`. -/
theorem hadamardAngle_eq_zero_iff_dist (hK : HasNonposSectionalCurvature I M)
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    hadamardAngle hK p x y = 0 ↔ dist x y = |dist p x - dist p y| := by
  constructor
  · intro hzero
    rw [hadamardAngle_def, InnerProductGeometry.angle_eq_zero_iff] at hzero
    obtain ⟨_, r, hr, hlog⟩ := hzero
    let v := hadamardLog hK p x
    have hx_eq : x = maximalGeodesic I M p v 1 := by
      rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
    have hy_eq : y = maximalGeodesic I M p v r := by
      rw [← riemannianExp_smul, ← hlog, riemannianExp_hadamardLog]
    rw [← norm_hadamardLog hK p x, ← norm_hadamardLog hK p y, hlog, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    conv_lhs => rw [hx_eq, hy_eq, dist_maximalGeodesic_eq_abs_mul_norm hK]
    change |1 - r| * ‖v‖ = |‖v‖ - r * ‖v‖|
    rw [show ‖v‖ - r * ‖v‖ = (1 - r) * ‖v‖ by ring, abs_mul, abs_norm]
  · intro hdist
    have hbet : ∀ a b : M, a ≠ p → b ≠ p → dist p a ≤ dist p b →
        dist a b = |dist p a - dist p b| →
        SameRay ℝ (hadamardLog hK p a) (hadamardLog hK p b) := by
      intro a b ha hb hle hdeq
      have hsum : dist p a + dist a b ≤ ‖hadamardLog hK p b‖ := by
        rw [hdeq, abs_of_nonpos (sub_nonpos.mpr hle), norm_hadamardLog]
        linarith
      have hU := isNormalDomain_ball_of_hasNonposSectionalCurvature hK p
        (lt_add_of_le_of_pos (dist_nonneg (x := p) (y := b)) one_pos)
      have hb_ball : hadamardLog hK p b ∈ Metric.ball (0 : TangentSpace I p) (dist p b + 1) := by
        rw [mem_ball_zero_iff, norm_hadamardLog]
        linarith
      have hsum' : dist p a + dist a (riemannianExp I M p (hadamardLog hK p b)) ≤
          ‖hadamardLog hK p b‖ := by
        simpa only [riemannianExp_hadamardLog] using hsum
      have ha_eq := hU.eq_riemannianExp_smul_of_dist_add_dist_le Subset.rfl hb_ball hsum'
      have hlog_a : hadamardLog hK p a =
          (dist p a / ‖hadamardLog hK p b‖) • hadamardLog hK p b := by
        conv_lhs => rw [ha_eq]
        rw [hadamardLog_riemannianExp]
      rw [hlog_a, norm_hadamardLog]
      exact SameRay.sameRay_pos_smul_left _
        (div_pos (dist_pos.mpr ha.symm) (dist_pos.mpr hb.symm))
    rcases le_total (dist p x) (dist p y) with hxy | hyx
    · exact hadamardAngle_eq_zero_of_same_ray hK hx hy (hbet x y hx hy hxy hdist)
    · rw [hadamardAngle_comm]
      exact hadamardAngle_eq_zero_of_same_ray hK hy hx
        (hbet y x hy hx hyx (by rwa [dist_comm, abs_sub_comm]))

/-- Joint continuity of the lifted global logarithm `(p, x) ↦ (p, hadamardLog hK p x)` into the
tangent bundle `TangentBundle I M`. -/
theorem continuous_hadamardLog_totalSpace (hK : HasNonposSectionalCurvature I M) :
    Continuous (fun q : M × M ↦ (TotalSpace.mk' E q.1 (hadamardLog hK q.1 q.2) :
      TangentBundle I M)) := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have _ : ProperSpace M := properSpace_of_completeSpace I
  let F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.2)
  let G : M × M → TangentBundle I M := fun q ↦ TotalSpace.mk' E q.1 (hadamardLog hK q.1 q.2)
  have hF_cont : Continuous F := by
    refine (FiberBundle.continuous_proj E (TangentSpace I)).prodMk ?_
    rw [← continuousOn_univ]
    have hdom : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = Set.univ := by
      ext z
      rw [Set.mem_ofPred_eq, expDomain_eq_univ_of_completeSpace z.proj]
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _⟩
    simpa only [hdom] using continuousOn_riemannianExp_tangentBundle (I := I) (M := M)
  have hFG : ∀ q : M × M, F (G q) = q := fun q ↦ by
    ext
    · rfl
    · exact riemannianExp_hadamardLog hK q.1 q.2
  have hGF : ∀ z : TangentBundle I M, G (F z) = z := by
    rintro ⟨p, v⟩
    refine TotalSpace.ext rfl ?_
    simp [G, F]
  rw [continuous_iff_continuousAt]
  intro ⟨p, x⟩
  let N₀ : Set (M × M) := Metric.closedBall p 1 ×ˢ Metric.closedBall x 1
  have hN₀_compact : IsCompact N₀ :=
    (isCompact_closedBall p 1).prod (isCompact_closedBall x 1)
  have hN₀_nhds : N₀ ∈ 𝓝 (p, x) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds p zero_lt_one)
      (Metric.closedBall_mem_nhds x zero_lt_one)
  let K₀ : Set (TangentBundle I M) := F ⁻¹' N₀
  have hK₀_closed : IsClosed K₀ := hN₀_compact.isClosed.preimage hF_cont
  have hK₀_sub : K₀ ⊆ {z : TangentBundle I M |
      z.proj ∈ Metric.closedBall p 1 ∧ ‖z.2‖ ≤ dist p x + 2} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hz1 : dist z.proj p ≤ 1 := by
      simpa only [Metric.mem_closedBall] using hz.1
    have hz2 : dist (riemannianExp I M z.proj z.2) x ≤ 1 := by
      simpa only [Metric.mem_closedBall] using hz.2
    calc
      ‖z.2‖ = dist z.proj (riemannianExp I M z.proj z.2) :=
        (dist_riemannianExp_eq_norm hK z.proj z.2).symm
      _ ≤ dist z.proj p + dist p x + dist x (riemannianExp I M z.proj z.2) :=
        dist_triangle4 _ _ _ _
      _ ≤ 1 + dist p x + 1 := by
        rw [dist_comm x (riemannianExp I M z.proj z.2)]
        linarith
      _ = dist p x + 2 := by ring
  have hK₀_compact : IsCompact K₀ :=
    ((isCompact_closedBall p 1).norm_le_bundle (dist p x + 2)).of_isClosed_subset hK₀_closed hK₀_sub
  have _ : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_compact
  let e : K₀ ≃ N₀ :=
    { toFun := fun z ↦ ⟨F z.1, z.2⟩
      invFun := fun q ↦ ⟨G q.1, show F (G q.1) ∈ N₀ by rw [hFG]; exact q.2⟩
      left_inv := fun z ↦ Subtype.ext (hGF z.1)
      right_inv := fun q ↦ Subtype.ext (hFG q.1) }
  have he_cont : Continuous e :=
    Continuous.subtype_mk (hF_cont.comp continuous_subtype_val) _
  have he_symm_cont : Continuous e.symm :=
    he_cont.continuous_symm_of_equiv_compact_to_t2
  have hG_on : ContinuousOn G N₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp he_symm_cont
  exact hG_on.continuousAt hN₀_nhds

/-- **Joint continuity of the Riemannian hinge angle.** Away from degenerate triples (`x = p` or
`y = p`), `(p, x, y) ↦ hadamardAngle hK p x y` is jointly continuous at `(p, x, y)`. -/
theorem continuousAt_hadamardAngle (hK : HasNonposSectionalCurvature I M)
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    ContinuousAt (fun q : M × M × M ↦ hadamardAngle hK q.1 q.2.1 q.2.2) (p, x, y) := by
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun z : M ↦ TangentSpace I z)
  have hG := continuous_hadamardLog_totalSpace hK
  have hu₁ : Continuous (fun q : M × M × M ↦
      (TotalSpace.mk' E q.1 (hadamardLog hK q.1 q.2.1) : TangentBundle I M)) :=
    hG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hu₂ : Continuous (fun q : M × M × M ↦
      (TotalSpace.mk' E q.1 (hadamardLog hK q.1 q.2.2) : TangentBundle I M)) :=
    hG.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hinn : Continuous (fun q : M × M × M ↦
      inner ℝ (hadamardLog hK q.1 q.2.1) (hadamardLog hK q.1 q.2.2)) :=
    hu₁.inner_bundle hu₂
  have hden : Continuous (fun q : M × M × M ↦
      ‖hadamardLog hK q.1 q.2.1‖ * ‖hadamardLog hK q.1 q.2.2‖) :=
    (hu₁.norm_bundle).mul (hu₂.norm_bundle)
  have hden_ne : ‖hadamardLog hK p x‖ * ‖hadamardLog hK p y‖ ≠ 0 := by
    rw [norm_hadamardLog, norm_hadamardLog]
    exact mul_ne_zero (dist_ne_zero.mpr hx.symm) (dist_ne_zero.mpr hy.symm)
  have hfun : (fun q : M × M × M ↦ hadamardAngle hK q.1 q.2.1 q.2.2) =
      fun q ↦ Real.arccos
        (inner ℝ (hadamardLog hK q.1 q.2.1) (hadamardLog hK q.1 q.2.2) /
          (‖hadamardLog hK q.1 q.2.1‖ * ‖hadamardLog hK q.1 q.2.2‖)) := by
    funext q
    rfl
  rw [hfun]
  exact Real.continuous_arccos.continuousAt.comp
    (hinn.continuousAt.div hden.continuousAt hden_ne)

end HadamardAngle

/-! ### 3. Isometry Equivariance and Invariance -/

section IsometryInvariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [SimplyConnectedSpace N]
  [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N] [CompleteSpace N]

/-- **Equivariance of unit geodesic directions under smooth Riemannian isometries.** -/
theorem mfderiv_hadamardDir (Φ : RiemannianIsometry I J M N)
    (hKM : HasNonposSectionalCurvature I M) (hKN : HasNonposSectionalCurvature J N)
    (p q : M) :
    mfderiv I J Φ p (hadamardDir hKM p q) = hadamardDir hKN (Φ p) (Φ q) := by
  rw [hadamardDir_def, hadamardDir_def, map_smul, mfderiv_hadamardLog Φ hKM hKN p q,
    (IsometryClass.isometry Φ).dist_eq p q]

/-- **Invariance of Riemannian hinge angles under smooth Riemannian isometries.** -/
theorem hadamardAngle_map (Φ : RiemannianIsometry I J M N)
    (hKM : HasNonposSectionalCurvature I M) (hKN : HasNonposSectionalCurvature J N)
    (p x y : M) :
    hadamardAngle hKN (Φ p) (Φ x) (Φ y) = hadamardAngle hKM p x y := by
  rw [hadamardAngle_def, hadamardAngle_def,
    ← mfderiv_hadamardLog Φ hKM hKN p x, ← mfderiv_hadamardLog Φ hKM hKN p y,
    InnerProductGeometry.angle, InnerProductGeometry.angle,
    Φ.inner_mfderiv, Φ.norm_mfderiv, Φ.norm_mfderiv]

end IsometryInvariance

/-! ### 4. Euclidean and Hyperbolic Hinge Witnesses -/

section Witnesses

/-- **Positive witness on the Euclidean plane `ℝ²`.** Orthogonal and opposite unit vectors from `0`
realize hinge angles `π / 2` and `π`. -/
theorem euclideanSpace_hingeAngle_witness :
    let hK : HasNonposSectionalCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) := hasNonposSectionalCurvature_model_space
    let _ : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) :=
      let _ : SimplyConnectedSpace (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).contractibleSpace
            ⟨0, trivial⟩)
      (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).symm.toHomotopyEquiv.simplyConnectedSpace
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    hadamardAngle hK 0 e₀ e₁ = Real.pi / 2 ∧
      hadamardAngle hK 0 e₀ (-e₀) = Real.pi := by
  intro hK instSC e₀ e₁
  have hlog : ∀ y : EuclideanSpace ℝ (Fin 2),
      hadamardLog hK 0 y = (NormedSpace.fromTangentSpace 0).symm y := fun y ↦ by
    simpa [sub_zero] using (euclideanSpace_cartanHadamard_witness 0 y).2.1
  have he0_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg norm h
    simp [e₀] at h0
  refine ⟨?_, ?_⟩
  · rw [hadamardAngle_def, hlog, hlog,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      inner_tangentSpace_vectorSpace]
    change inner ℝ e₀ e₁ = 0
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  · rw [hadamardAngle_def, hlog, hlog, map_neg,
      InnerProductGeometry.angle_self_neg_of_ne_zero]
    intro h
    apply he0_ne
    have h0 := congrArg (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))) h
    rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h0

/-- **Positive witness on the hyperbolic plane `ℍ²`.** `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`
equipped with its complete hyperbolic metric realizes orthogonal unit directions with hinge angle
`π / 2` and opposite geodesic rays with hinge angle `π` and distance `2`. -/
theorem hyperbolicPlane_hingeAngle_witness :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let J := 𝓘(ℝ, WithLp 2 (E₁ × ℝ))
    let _ : MetricSpace (UpperHalfSpace E₁) :=
      MetricSpace.ofRiemannianMetric J (UpperHalfSpace E₁)
    let _ : CompleteSpace (UpperHalfSpace E₁) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    let hK : HasNonposSectionalCurvature J (UpperHalfSpace E₁) :=
      hasNonposSectionalCurvature_upperHalfSpace
    let p₀ : UpperHalfSpace E₁ := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    let v₀ : TangentSpace J p₀ :=
      (tangentSpaceCastModel J p₀).symm (WithLp.toLp 2 (0, 1))
    let w₀ : TangentSpace J p₀ :=
      (tangentSpaceCastModel J p₀).symm (WithLp.toLp 2 (EuclideanSpace.single 0 1, 0))
    let x := riemannianExp J (UpperHalfSpace E₁) p₀ v₀
    let y := riemannianExp J (UpperHalfSpace E₁) p₀ w₀
    let z := riemannianExp J (UpperHalfSpace E₁) p₀ (-v₀)
    Nontrivial (UpperHalfSpace E₁) ∧
      IsRiemannianManifold J (UpperHalfSpace E₁) ∧
      dist p₀ x = 1 ∧
      ‖hadamardLog hK p₀ x‖ = 1 ∧
      hadamardAngle hK p₀ x y = Real.pi / 2 ∧
      hadamardAngle hK p₀ x z = Real.pi ∧
      dist x z = 2 := by
  intro E₁ J instMS instCS hK p₀ v₀ w₀ x y z
  have hp₀_h : UpperHalfSpace.height p₀ = 1 := UpperHalfSpace.height_mk _ _
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [UpperHalfSpace.norm_def, hp₀_h, div_one]
    change ‖WithLp.toLp 2 ((0 : E₁), (1 : ℝ))‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hvw : inner ℝ v₀ w₀ = 0 := by
    rw [UpperHalfSpace.inner_def, hp₀_h, one_pow, div_one]
    change inner ℝ (WithLp.toLp 2 ((0 : E₁), (1 : ℝ)))
      (WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ))) = 0
    simp
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv₀_norm
    exact zero_ne_one hv₀_norm
  have hdx : dist p₀ x = 1 := by
    rw [dist_riemannianExp_eq_norm hK, hv₀_norm]
  have hnt : Nontrivial (UpperHalfSpace E₁) := ⟨p₀, x, fun h ↦ by
    rw [← h, dist_self] at hdx
    exact zero_ne_one hdx⟩
  refine ⟨hnt, inferInstance, hdx, ?_, ?_, ?_, ?_⟩
  · rw [norm_hadamardLog, hdx]
  · rw [hadamardAngle_def, hadamardLog_riemannianExp, hadamardLog_riemannianExp,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact hvw
  · rw [hadamardAngle_def, hadamardLog_riemannianExp, hadamardLog_riemannianExp,
      InnerProductGeometry.angle_self_neg_of_ne_zero hv₀_ne]
  · have hx_eq : x = maximalGeodesic J (UpperHalfSpace E₁) p₀ v₀ 1 := by
      simpa only [one_smul] using riemannianExp_smul p₀ v₀ 1
    have hz_eq : z = maximalGeodesic J (UpperHalfSpace E₁) p₀ v₀ (-1) := by
      have h1 := riemannianExp_smul p₀ v₀ (-1)
      rw [neg_one_smul] at h1
      exact h1
    rw [hx_eq, hz_eq, isIsometricLine_maximalGeodesic_of_unit hK hv₀_norm]
    norm_num

end Witnesses

end Riemannian

end
