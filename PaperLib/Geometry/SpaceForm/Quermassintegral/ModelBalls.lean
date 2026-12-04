module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import PaperLib.Geometry.SpaceForm.RadialArea.Hyperbolic
import PaperLib.Geometry.SpaceForm.RadialArea.Sphere
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Space-Form Quermassintegrals: Model Balls, Beltrami Boosts, Volumes, and Smooth Charts

Foundational theory (under standard Lean axioms) for geodesic balls and coordinate slabs in
`PaperLib.Geometry.SpaceForm.Quermassintegral.Defs`: algebraic properties of Beltrami boosts,
exact volumes and surface areas of geodesic balls in $\mathbb{R}^{n+1}$, $\mathbb{S}^{n+1}$, and
$\mathbb{H}^{n+1}$ and coordinate slabs in $\overline{\mathbb{S}_+^{n,1}}$, smooth boundary charts,
and constant principal curvatures on model balls and coordinate slices.

## Main declarations

* **Beltrami boosts**: `SpaceForm.hypReflect`, `SpaceForm.lorentzForm_beltramiBoost`,
  `SpaceForm.beltramiBoost_mem_deSitterSpace_iff`, `SpaceForm.beltramiBoost_mem_hyperboloid_iff`,
  `SpaceForm.beltramiBoost_comp_hypReflect`, `SpaceForm.beltramiBoost_origin`,
  `SpaceForm.beltramiBoostHyp`, `SpaceForm.beltramiBoostHyp_image_geodesicBall_origin`.
* **Volumes and areas of balls and slabs**: `SpaceForm.roundSphereVolume_eq_unitSphereArea`,
  `SpaceForm.toSphere_volume_univ_toReal`, `SpaceForm.euclideanVol_geodesicBall`,
  `SpaceForm.euclideanArea_geodesicBall`, `SpaceForm.sphereVol_geodesicBall`,
  `SpaceForm.sphereArea_geodesicBall`, `SpaceForm.hypVol_geodesicBall`,
  `SpaceForm.hypArea_geodesicBall`, `SpaceForm.deSitterRadialHeight_coordSlab`,
  `SpaceForm.deSitterVol_coordSlabConst`, `SpaceForm.deSitterArea_coordSlabConst`.
* **Smoothness and principal curvatures**: `SpaceForm.isSmoothEuclideanDomain_geodesicBall`,
  `SpaceForm.euclideanPrincipalCurvatures_geodesicBall`,
  `SpaceForm.isSmoothSphereDomain_geodesicBall`, `SpaceForm.spherePrincipalCurvatures_geodesicBall`,
  `SpaceForm.isSmoothHypDomain_geodesicBall`, `SpaceForm.hypPrincipalCurvatures_geodesicBall`,
  `SpaceForm.isSmoothDeSitterGraph_const`, `SpaceForm.isSmoothDeSitterDomain_coordSlabConst`,
  `SpaceForm.deSitterPrincipalCurvatures_coordSlabConst`.
-/

public section
open PaperLib.Geometry.Hyperbolic
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Beltrami Boosts and Hyperbolic Isometries -/

lemma hyp_time_sq {n : ℕ} (z : HypAmbient n) :
    (z.toHyperboloid : DeSitterAmbient n).1 ^ 2 =
      1 + ‖(z.toHyperboloid : DeSitterAmbient n).2‖ ^ 2 := by
  rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_sq

private lemma hyp_one_le_time {n : ℕ} (z : HypAmbient n) :
    1 ≤ (z.toHyperboloid : DeSitterAmbient n).1 := by
  have hsq := hyp_time_sq z
  have hpos : 0 < (z.toHyperboloid : DeSitterAmbient n).1 := by
    rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos
  nlinarith [sq_nonneg ‖(z.toHyperboloid : DeSitterAmbient n).2‖]

private lemma hyp_one_add_time_pos {n : ℕ} (z : HypAmbient n) :
    0 < 1 + (z.toHyperboloid : DeSitterAmbient n).1 := by
  linarith [hyp_one_le_time z]

/-- Converts a point `v` on the upper hyperboloid in `DeSitterAmbient n` into `HypAmbient n`. -/
def hypOfMem {n : ℕ} (v : DeSitterAmbient n)
    (_hv : v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1)))) : HypAmbient n :=
  (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm v.2

lemma coe_toHyperboloid_hypOfMem {n : ℕ} {v : DeSitterAmbient n}
    (hv : v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1)))) :
    ((hypOfMem v hv).toHyperboloid : DeSitterAmbient n) = v := by
  rw [hypOfMem, HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
  have hv' := TauCeti.mem_hyperboloid.mp hv
  have hsq : v.1 ^ 2 = 1 + ‖v.2‖ ^ 2 := by
    rw [TauCeti.minkowskiNormSq_def] at hv'; linarith
  exact Prod.ext (by rw [← hsq, Real.sqrt_sq hv'.1.le]) rfl

lemma hypAmbient_ext_toHyperboloid {n : ℕ} {p q : HypAmbient n}
    (h : (p.toHyperboloid : DeSitterAmbient n) = (q.toHyperboloid : DeSitterAmbient n)) :
    p = q := by
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  simpa [HyperbolicSpace.toHyperboloid_def] using h

/-- Spatial reflection $\tilde{z} = (z^0, -\bar{z}) \in \mathbb{H}^{n+1}$ associated with the
inverse Beltrami boost $L_z^{-1} = L_{\tilde{z}}$. -/
def hypReflect {n : ℕ} (z : HypAmbient n) : HypAmbient n :=
  hypOfMem ((z.toHyperboloid : DeSitterAmbient n).1, -(z.toHyperboloid : DeSitterAmbient n).2)
    (TauCeti.mem_hyperboloid.mpr
      ⟨by rw [HyperbolicSpace.toHyperboloid_def]; exact z.val.time_pos, by
        rw [TauCeti.minkowskiNormSq_def, norm_neg]; linarith [hyp_time_sq z]⟩)

@[simp, grind =] theorem coe_toHyperboloid_hypReflect {n : ℕ} (z : HypAmbient n) :
    ((hypReflect z).toHyperboloid : DeSitterAmbient n) =
      ((z.toHyperboloid : DeSitterAmbient n).1, -(z.toHyperboloid : DeSitterAmbient n).2) :=
  coe_toHyperboloid_hypOfMem _

@[simp, grind =] theorem hypReflect_involutive {n : ℕ} (z : HypAmbient n) :
    hypReflect (hypReflect z) = z :=
  hypAmbient_ext_toHyperboloid (by simp)

/-- Every Beltrami boost preserves the Minkowski bilinear form `TauCeti.lorentzForm`. -/
theorem lorentzForm_beltramiBoost {n : ℕ} (z : HypAmbient n) (u v : DeSitterAmbient n) :
    TauCeti.lorentzForm (beltramiBoost z u) (beltramiBoost z v) = TauCeti.lorentzForm u v := by
  set z0 := (z.toHyperboloid : DeSitterAmbient n).1
  set zb := (z.toHyperboloid : DeSitterAmbient n).2
  have hz1 : (0 : ℝ) < 1 + z0 := hyp_one_add_time_pos z
  have hzn : ‖zb‖ ^ 2 = z0 ^ 2 - 1 := by linarith [hyp_time_sq z]
  simp only [beltramiBoost_apply, TauCeti.lorentzForm_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [show ⟪u.2, zb⟫ = ⟪zb, u.2⟫ from real_inner_comm zb u.2]
  change ⟪u.2, v.2⟫ + (u.1 + ⟪zb, u.2⟫ / (1 + z0)) * ⟪zb, v.2⟫ +
      ((v.1 + ⟪zb, v.2⟫ / (1 + z0)) * ⟪zb, u.2⟫ +
        (v.1 + ⟪zb, v.2⟫ / (1 + z0)) * ((u.1 + ⟪zb, u.2⟫ / (1 + z0)) * ‖zb‖ ^ 2)) -
      (z0 * u.1 + ⟪zb, u.2⟫) * (z0 * v.1 + ⟪zb, v.2⟫) =
    ⟪u.2, v.2⟫ - u.1 * v.1
  rw [hzn]; field_simp [hz1.ne']; ring

/-- A Beltrami boost maps `v` into de Sitter space iff `v` lies in de Sitter space. -/
@[grind =] theorem beltramiBoost_mem_deSitterSpace_iff {n : ℕ} (z : HypAmbient n)
    (v : DeSitterAmbient n) :
    beltramiBoost z v ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ↔
      v ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [mem_deSitterSpace_iff, mem_deSitterSpace_iff,
    lorentzForm_beltramiBoost]

/-- Left inverse of `beltramiBoost z`: `beltramiBoost (hypReflect z) (beltramiBoost z v) = v`. -/
@[simp, grind =] theorem beltramiBoost_hypReflect_apply {n : ℕ} (z : HypAmbient n)
    (v : DeSitterAmbient n) :
    beltramiBoost (hypReflect z) (beltramiBoost z v) = v := by
  set z0 := (z.toHyperboloid : DeSitterAmbient n).1
  set zb := (z.toHyperboloid : DeSitterAmbient n).2
  have hz1 : (0 : ℝ) < 1 + z0 := hyp_one_add_time_pos z
  have hzn : ‖zb‖ ^ 2 = z0 ^ 2 - 1 := by linarith [hyp_time_sq z]
  apply Prod.ext
  · simp only [beltramiBoost_apply, coe_toHyperboloid_hypReflect, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    change z0 * (z0 * v.1 + ⟪zb, v.2⟫) +
        (-⟪zb, v.2⟫ + -((v.1 + ⟪zb, v.2⟫ / (1 + z0)) * ‖zb‖ ^ 2)) = v.1
    rw [hzn]; field_simp [hz1.ne']; ring
  · simp only [beltramiBoost_apply, coe_toHyperboloid_hypReflect, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, smul_neg]
    change v.2 + (v.1 + ⟪zb, v.2⟫ / (1 + z0)) • zb +
        -((z0 * v.1 + ⟪zb, v.2⟫ + (-⟪zb, v.2⟫ + -((v.1 + ⟪zb, v.2⟫ / (1 + z0)) * ‖zb‖ ^ 2)) /
          (1 + z0)) • zb) = v.2
    have hcoeff : (v.1 + ⟪zb, v.2⟫ / (1 + z0)) +
        -(z0 * v.1 + ⟪zb, v.2⟫ +
          (-⟪zb, v.2⟫ + -((v.1 + ⟪zb, v.2⟫ / (1 + z0)) * ‖zb‖ ^ 2)) / (1 + z0)) = 0 := by
      rw [hzn]; field_simp [hz1.ne']; ring
    rw [add_assoc, ← neg_smul, ← add_smul, hcoeff, zero_smul, add_zero]

/-- Right inverse of `beltramiBoost z`: `beltramiBoost z (beltramiBoost (hypReflect z) v) = v`. -/
@[simp, grind =] theorem beltramiBoost_apply_hypReflect {n : ℕ} (z : HypAmbient n)
    (v : DeSitterAmbient n) :
    beltramiBoost z (beltramiBoost (hypReflect z) v) = v := by
  simpa using beltramiBoost_hypReflect_apply (hypReflect z) v

/-- Composition law `beltramiBoost (hypReflect z) ∘L beltramiBoost z = id`. -/
theorem beltramiBoost_comp_hypReflect {n : ℕ} (z : HypAmbient n) :
    (beltramiBoost (hypReflect z)).comp (beltramiBoost z) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ beltramiBoost_hypReflect_apply z v

/-- At the hyperbolic origin `e_0 = (1, 0)`, the Beltrami boost is the identity map. -/
@[simp] theorem beltramiBoost_origin (n : ℕ) :
    beltramiBoost (HyperbolicSpace.origin : HypAmbient n) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ by
    apply Prod.ext <;> simp [beltramiBoost_apply]

private lemma beltramiBoost_mem_hyperboloid {n : ℕ} (z : HypAmbient n) {v : DeSitterAmbient n}
    (hv : v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1)))) :
    beltramiBoost z v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) := by
  have hv' := TauCeti.mem_hyperboloid.mp hv
  have hlor : TauCeti.lorentzForm v v = -1 := by
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
    rw [TauCeti.minkowskiNormSq_def] at hv'; linarith
  have hmink : TauCeti.minkowskiNormSq (beltramiBoost z v) = 1 := by
    have h1 := lorentzForm_beltramiBoost z v v
    rw [hlor, TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at h1
    rw [TauCeti.minkowskiNormSq_def]; linarith
  rw [TauCeti.mem_hyperboloid]; refine ⟨?_, hmink⟩
  set z0 := (z.toHyperboloid : DeSitterAmbient n).1
  set zb := (z.toHyperboloid : DeSitterAmbient n).2
  have hzpos : 0 < z0 := lt_of_lt_of_le zero_lt_one (hyp_one_le_time z)
  have hzn_lt : ‖zb‖ < z0 := by nlinarith [hyp_time_sq z, norm_nonneg zb]
  have hvn_lt : ‖v.2‖ < v.1 := by
    rw [TauCeti.minkowskiNormSq_def] at hv'; nlinarith [norm_nonneg v.2, hv'.1]
  have hneg : -(‖zb‖ * ‖v.2‖) ≤ ⟪zb, v.2⟫ := (abs_le.mp (abs_real_inner_le_norm zb v.2)).1
  have hmul : ‖zb‖ * ‖v.2‖ < z0 * v.1 := mul_lt_mul'' hzn_lt hvn_lt (norm_nonneg _) (norm_nonneg _)
  change 0 < z0 * v.1 + ⟪zb, v.2⟫
  linarith

/-- A Beltrami boost maps `v` into the upper hyperboloid iff `v` lies in the upper hyperboloid. -/
@[grind =] theorem beltramiBoost_mem_hyperboloid_iff {n : ℕ} (z : HypAmbient n)
    (v : DeSitterAmbient n) :
    beltramiBoost z v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) ↔
      v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨fun h ↦ by
      have h1 := beltramiBoost_mem_hyperboloid (hypReflect z) h
      rwa [beltramiBoost_hypReflect_apply] at h1,
    beltramiBoost_mem_hyperboloid z⟩

/-- The Beltrami boost induced as a hyperbolic isometry equivalence `HypAmbient n ≃ᵢ HypAmbient n`
sending `origin` to `z`. -/
def beltramiBoostHyp {n : ℕ} (z : HypAmbient n) : HypAmbient n ≃ᵢ HypAmbient n where
  toFun p := hypOfMem (beltramiBoost z p.toHyperboloid)
    (beltramiBoost_mem_hyperboloid z p.toHyperboloid.2)
  invFun p := hypOfMem (beltramiBoost (hypReflect z) p.toHyperboloid)
    (beltramiBoost_mem_hyperboloid (hypReflect z) p.toHyperboloid.2)
  left_inv p := hypAmbient_ext_toHyperboloid (by
    rw [coe_toHyperboloid_hypOfMem, coe_toHyperboloid_hypOfMem, beltramiBoost_hypReflect_apply])
  right_inv p := hypAmbient_ext_toHyperboloid (by
    rw [coe_toHyperboloid_hypOfMem, coe_toHyperboloid_hypOfMem, beltramiBoost_apply_hypReflect])
  isometry_toFun := by
    intro p q
    have hc : (-1 : ℝ) < 0 := by norm_num
    set p' : HypAmbient n := hypOfMem (beltramiBoost z p.toHyperboloid)
      (beltramiBoost_mem_hyperboloid z p.toHyperboloid.2)
    set q' : HypAmbient n := hypOfMem (beltramiBoost z q.toHyperboloid)
      (beltramiBoost_mem_hyperboloid z q.toHyperboloid.2)
    have h1 := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p q
    have h2 := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p' q'
    simp only [neg_neg, Real.sqrt_one, one_mul] at h1 h2
    rw [coe_toHyperboloid_hypOfMem, coe_toHyperboloid_hypOfMem, lorentzForm_beltramiBoost,
      ← h1] at h2
    have hdist : dist p' q' = dist p q := by
      have hle1 := Real.cosh_le_cosh.mp h2.le
      have hle2 := Real.cosh_le_cosh.mp h2.symm.le
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hle1 hle2
      exact le_antisymm hle1 hle2
    change edist p' q' = edist p q
    rw [edist_dist, edist_dist, hdist]

@[simp, grind =] theorem coe_toHyperboloid_beltramiBoostHyp {n : ℕ} (z p : HypAmbient n) :
    ((beltramiBoostHyp z p).toHyperboloid : DeSitterAmbient n) =
      beltramiBoost z p.toHyperboloid :=
  coe_toHyperboloid_hypOfMem (beltramiBoost_mem_hyperboloid z p.toHyperboloid.2)

@[simp, grind =] theorem beltramiBoostHyp_origin {n : ℕ} (z : HypAmbient n) :
    beltramiBoostHyp z HyperbolicSpace.origin = z :=
  hypAmbient_ext_toHyperboloid (by rw [coe_toHyperboloid_beltramiBoostHyp, beltramiBoost_origin_pt])

/-- The Beltrami boost isometry maps `hypGeodesicBall origin r` onto `hypGeodesicBall z r`. -/
theorem beltramiBoostHyp_image_geodesicBall_origin {n : ℕ} (z : HypAmbient n) (r : ℝ) :
    beltramiBoostHyp z '' hypGeodesicBall HyperbolicSpace.origin r = hypGeodesicBall z r := by
  rw [hypGeodesicBall_def, hypGeodesicBall_def, (beltramiBoostHyp z).image_closedBall,
    beltramiBoostHyp_origin]

/-! ### 2. Unit Sphere Area and Exact Volumes / Surface Areas of Balls and Slabs -/

/-- The TauCeti unit sphere area `TauCeti.roundSphereVolume n` agrees with
`unitSphereArea n`. -/
theorem roundSphereVolume_eq_unitSphereArea (n : ℕ) :
    TauCeti.roundSphereVolume n = unitSphereArea n := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, unitSphereArea_def]

/-- Total mass of Mathlib's spherical measure `toSphere` on `S^n ⊂ ℝ^{n+1}` equals
`TauCeti.roundSphereVolume n`. -/
theorem toSphere_volume_univ_toReal (n : ℕ) :
    ((volume : Measure (EuclideanAmbient n)).toSphere univ).toReal =
      TauCeti.roundSphereVolume n := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_add, Nat.cast_one, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos n).le]

/-- Exact volume of a Euclidean closed geodesic ball of radius `r ≥ 0` in `ℝ^{n+1}`. -/
theorem euclideanVol_geodesicBall {n : ℕ} (z : EuclideanAmbient n) {r : ℝ} (hr : 0 ≤ r) :
    euclideanVol (euclideanGeodesicBall z r) =
      TauCeti.roundSphereVolume n / ((n : ℝ) + 1) * r ^ (n + 1) := by
  rw [euclideanVol_def, euclideanGeodesicBall_def, Measure.addHaar_closedBall' _ z hr,
    finrank_euclideanSpace_fin, Measure.addHaar_closedBall_eq_addHaar_ball]
  have hω : (volume (Metric.ball (0 : EuclideanAmbient n) 1)).toReal =
      TauCeti.roundSphereVolume n / ((n : ℝ) + 1) := by
    have hsp := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanAmbient n)
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hsp
    have hto := congrArg ENNReal.toReal hsp
    rw [← TauCeti.roundSphereVolume_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      Nat.cast_add, Nat.cast_one] at hto
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hpos.ne']; linarith
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), hω, mul_comm]

/-- Exact surface area of a Euclidean geodesic sphere of radius `r > 0` in `ℝ^{n+1}`. -/
theorem euclideanArea_geodesicBall {n : ℕ} (z : EuclideanAmbient n) {r : ℝ} (hr : 0 < r) :
    euclideanArea (euclideanGeodesicBall z r) = TauCeti.roundSphereVolume n * r ^ n := by
  rw [euclideanArea_def, euclideanGeodesicBall_def, frontier_closedBall z hr.ne']
  have hsp := TauCeti.euclideanHausdorffMeasure_sphere (E := EuclideanAmbient n) z hr
  have h01 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanAmbient n)
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hsp h01
  rw [hsp, ← h01, ENNReal.toReal_mul, ← TauCeti.roundSphereVolume_def, ← ENNReal.ofReal_pow hr.le,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n)]

/-- Orthogonal isometry of `SphereAmbient n` mapping `SphereSpace.northPole` to any point `z`. -/
private lemma exists_sphereIsometry_northPole {n : ℕ} (z : SphereAmbient n) :
    ∃ f : SphereAmbient n ≃ᵢ SphereAmbient n, f SphereSpace.northPole = z := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let pN : E := (SphereSpace.northPole : SphereAmbient n).val
  have hpN : ‖pN‖ = 1 := SphereSpace.norm_val _
  have hz : ‖(z.val : E)‖ = 1 := z.norm_val
  have hdim1 : Module.finrank ℝ (ℝ ∙ pN)ᗮ = n + 1 := by
    have h := (ℝ ∙ pN).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (SphereSpace.val_ne_zero _), finrank_euclideanSpace_fin] at h
    omega
  have hdim2 : Module.finrank ℝ (ℝ ∙ (z.val : E))ᗮ = n + 1 := by
    have h := (ℝ ∙ (z.val : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (SphereSpace.val_ne_zero z), finrank_euclideanSpace_fin] at h
    omega
  let b1 := stdOrthonormalBasis ℝ (ℝ ∙ pN)ᗮ
  let b2 := stdOrthonormalBasis ℝ (ℝ ∙ (z.val : E))ᗮ
  let eIdx : Fin (Module.finrank ℝ (ℝ ∙ pN)ᗮ) ≃ Fin (Module.finrank ℝ (ℝ ∙ (z.val : E))ᗮ) :=
    finCongr (hdim1.trans hdim2.symm)
  let gOrth : (ℝ ∙ pN)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (z.val : E))ᗮ :=
    b1.repr.trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).trans b2.repr.symm)
  let proj1 (v : E) : (ℝ ∙ pN)ᗮ := ⟨v - ⟪v, pN⟫ • pN, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hpN, one_pow, mul_one, sub_self]⟩
  let proj2 (v : E) : (ℝ ∙ (z.val : E))ᗮ := ⟨v - ⟪v, (z.val : E)⟫ • (z.val : E), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hz, one_pow, mul_one, sub_self]⟩
  have hproj1_orth : ∀ v : E, ⟪pN, (proj1 v : E)⟫ = 0 := fun v ↦
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (proj1 v).2)
  have hproj2_orth : ∀ w : (ℝ ∙ (z.val : E))ᗮ, ⟪(z.val : E), (w : E)⟫ = 0 := fun w ↦
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2)
  have hproj1_orth' : ∀ w : (ℝ ∙ pN)ᗮ, ⟪pN, (w : E)⟫ = 0 := fun w ↦
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2)
  let T : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E)
      map_add' := fun u v ↦ by
        have hpa : proj1 (u + v) = proj1 u + proj1 v := Subtype.ext (by
          simp [proj1, inner_add_left, add_smul]; abel)
        rw [hpa, map_add, Submodule.coe_add, inner_add_left, add_smul]; abel
      map_smul' := fun c v ↦ by
        have hps : proj1 (c • v) = c • proj1 v := Subtype.ext (by
          simp [proj1, real_inner_smul_left, smul_sub, smul_smul])
        simp only [RingHom.id_apply, hps, map_smul, SetLike.val_smul, real_inner_smul_left,
          smul_add, smul_smul] }
  let S : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ ⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E)
      map_add' := fun u v ↦ by
        have hpa : proj2 (u + v) = proj2 u + proj2 v := Subtype.ext (by
          simp [proj2, inner_add_left, add_smul]; abel)
        rw [hpa, map_add, Submodule.coe_add, inner_add_left, add_smul]; abel
      map_smul' := fun c v ↦ by
        have hps : proj2 (c • v) = c • proj2 v := Subtype.ext (by
          simp [proj2, real_inner_smul_left, smul_sub, smul_smul])
        simp only [RingHom.id_apply, hps, map_smul, SetLike.val_smul, real_inner_smul_left,
          smul_add, smul_smul] }
  have hTnorm : ∀ v : E, ‖T v‖ = ‖v‖ := fun v ↦ by
    have hv_dec : v = ⟪v, pN⟫ • pN + (proj1 v : E) := by simp [proj1]
    have horth1 : ⟪⟪v, pN⟫ • pN, (proj1 v : E)⟫ = 0 := by
      rw [real_inner_smul_left, hproj1_orth v, mul_zero]
    have horth2 : ⟪⟪v, pN⟫ • (z.val : E), (gOrth (proj1 v) : E)⟫ = 0 := by
      rw [real_inner_smul_left, hproj2_orth (gOrth (proj1 v)), mul_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E)‖ ^ 2 = ‖v‖ ^ 2
    conv_rhs => rw [hv_dec]
    rw [@norm_add_sq_real, @norm_add_sq_real, horth1, horth2, norm_smul, norm_smul, hz, hpN]
    have hgn : ‖(gOrth (proj1 v) : E)‖ = ‖(proj1 v : E)‖ := by
      change ‖gOrth (proj1 v)‖ = ‖proj1 v‖; exact gOrth.norm_map _
    rw [hgn]
  have hST : S.comp T = LinearMap.id := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change ⟪⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E), (z.val : E)⟫ • pN +
        (gOrth.symm (proj2 (⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E))) : E) = v
    have h1 : ⟪⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E), (z.val : E)⟫ = ⟪v, pN⟫ := by
      have ho := hproj2_orth (gOrth (proj1 v))
      rw [real_inner_comm] at ho
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz, one_pow, mul_one,
        ho, add_zero]
    have h2 : proj2 (⟪v, pN⟫ • (z.val : E) + (gOrth (proj1 v) : E)) = gOrth (proj1 v) :=
      Subtype.ext (by simp [proj2, h1])
    rw [h1, h2, gOrth.symm_apply_apply]; simp [proj1]
  have hTS : T.comp S = LinearMap.id := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change ⟪⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E), pN⟫ • (z.val : E) +
        (gOrth (proj1 (⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E))) : E) = v
    have h1 : ⟪⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E), pN⟫ = ⟪v, (z.val : E)⟫ := by
      have ho := hproj1_orth' (gOrth.symm (proj2 v))
      rw [real_inner_comm] at ho
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hpN, one_pow, mul_one,
        ho, add_zero]
    have h2 : proj1 (⟪v, (z.val : E)⟫ • pN + (gOrth.symm (proj2 v) : E)) = gOrth.symm (proj2 v) :=
      Subtype.ext (by simp [proj1, h1])
    rw [h1, h2, gOrth.apply_symm_apply]; simp [proj2]
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofLinearIsometry ⟨T, hTnorm⟩ S hTS hST
  refine ⟨SphereSpace.ofLinearIsometryEquiv L, ?_⟩
  apply SphereSpace.ext; apply Subtype.ext
  rw [SphereSpace.coe_val_ofLinearIsometryEquiv]
  change ⟪pN, pN⟫ • (z.val : E) + (gOrth (proj1 pN) : E) = z.val
  have hproj0 : proj1 pN = 0 := Subtype.ext (by simp [proj1, hpN])
  rw [real_inner_self_eq_norm_sq, hpN, one_pow, one_smul, hproj0, map_zero, Submodule.coe_zero,
    add_zero]

private lemma sphereGnomonicNorth_closedBall {n : ℕ} {R : ℝ} (hR : 0 < R) (hRlt : R < Real.pi / 2) :
    sphereGnomonicNorth ''
        Metric.closedBall (SphereSpace.northPole : SphereAmbient n) R =
      Metric.closedBall (0 : EuclideanAmbient n) (Real.tan R) := by
  let F := EuclideanSpace ℝ (Fin (n + 2))
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR hRlt
  have hpyth : ∀ x : SphereAmbient n,
      ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (x.val : F) i.castSucc)‖ ^ 2 +
        ((x.val : F) (Fin.last (n + 1))) ^ 2 = 1 := fun x ↦ by
    have h1 := x.norm_val
    have h2 : ‖(x.val : F)‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h2
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using h2
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have hdx : dist x SphereSpace.northPole ≤ R := mem_closedBall.mp hx
    have hcos_le : Real.cos R ≤ (x.val : F) (Fin.last (n + 1)) := by
      have h := Real.strictAntiOn_cos.antitoneOn
        ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hR.le, by linarith [Real.pi_pos]⟩ hdx
      have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
      rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right, one_mul] at hdist
      simp only [starRingEnd_apply, star_trivial] at hdist
      rwa [hdist] at h
    have hx_pos : 0 < (x.val : F) (Fin.last (n + 1)) := hcosR.trans_le hcos_le
    rw [mem_closedBall_zero_iff, sphereGnomonicNorth_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    refine (sq_le_sq₀ (by positivity) htanR.le).mp ?_
    rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow,
      show Real.sin R ^ 2 = 1 - Real.cos R ^ 2 by linarith [Real.sin_sq_add_cos_sq R]]
    have hsq_le := pow_le_pow_left₀ hcosR.le hcos_le 2
    field_simp [hx_pos.ne', hcosR.ne']; nlinarith [hpyth x, hsq_le]
  · intro hy; rw [mem_closedBall_zero_iff] at hy
    refine ⟨sphereGnomonicNorthInv (c := 1) y, mem_closedBall.mpr ?_, sphereGnomonicNorth_inv y⟩
    have hlast : ((sphereGnomonicNorthInv (c := 1) y).val : F) (Fin.last (n + 1)) =
        (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
      rw [coe_sphereGnomonicNorthInv]; simp [sphereEquatorialLift_def]
    have hcos_ge : Real.cos R ≤
        ((sphereGnomonicNorthInv (c := 1) y).val : F) (Fin.last (n + 1)) := by
      rw [hlast]; have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [le_inv_comm₀ hcosR hs]; refine (sq_le_sq₀ hs.le (inv_nonneg.mpr hcosR.le)).mp ?_
      rw [Real.sq_sqrt (by positivity), inv_pow]
      have hy2 : ‖y‖ ^ 2 ≤ Real.tan R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [Real.tan_eq_sin_div_cos, div_pow] at hy2
      have h1 : 1 + Real.sin R ^ 2 / Real.cos R ^ 2 = (Real.cos R ^ 2)⁻¹ := by
        field_simp [hcosR.ne']; linarith [Real.sin_sq_add_cos_sq R]
      linarith
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one
      (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
    rw [Real.sqrt_one, one_mul, SphereSpace.coe_val_northPole,
      EuclideanSpace.inner_single_right, one_mul] at hdist
    simp only [starRingEnd_apply, star_trivial] at hdist
    have hle_pi : dist (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole ≤ Real.pi := by
      simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
        (sphereGnomonicNorthInv (c := 1) y) SphereSpace.northPole
    rw [← hdist] at hcos_ge
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hR.le, by linarith [Real.pi_pos]⟩
      ⟨dist_nonneg, hle_pi⟩).mp hcos_ge

private lemma sphereRadialCosAngle_closedBall {n : ℕ} {R : ℝ} (hR : 0 < R) (hRlt : R < Real.pi / 2)
    (u : Metric.sphere (0 : EuclideanAmbient n) 1) :
    sphereRadialCosAngle 1
      (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) R) u = 1 := by
  let E := EuclideanAmbient n
  have htanR : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two hR hRlt
  have hgnom := sphereGnomonicNorth_closedBall (n := n) hR hRlt
  have hune : (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
  have heq : Convex.radialExt (Metric.closedBall (0 : E) (Real.tan R)) =ᶠ[𝓝 (u : E)]
      fun _ ↦ Real.tan R := by
    filter_upwards [isOpen_ne.mem_nhds hune] with x hx
    rw [Convex.radialExt_def, Convex.radialFun_closedBall htanR.le
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])]
  have hderiv : HasFDerivAt (Convex.radialExt (Metric.closedBall (0 : E) (Real.tan R)))
      (0 : E →L[ℝ] ℝ) (u : E) :=
    (hasFDerivAt_const (Real.tan R) (u : E)).congr_of_eventuallyEq heq
  rw [sphereRadialCosAngle_of_differentiableAt (hgnom ▸ hderiv.differentiableAt)]
  simp only [hgnom, hderiv.fderiv, norm_zero, zero_pow two_ne_zero, add_zero,
    Convex.radialFun_closedBall htanR.le (norm_eq_of_mem_sphere u)]
  have hden : 0 < Real.sqrt (Real.tan R ^ 2 * (1 + Real.tan R ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_one_iff_eq hden.ne']
  refine (sq_eq_sq₀ (by positivity) hden.le).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

/-- Exact volume of a spherical geodesic ball of radius `0 < r < π / 2` in `𝕊^{n+1}` (`n ≥ 1`). -/
theorem sphereVol_geodesicBall {n : ℕ} (hn : 1 ≤ n) (z : SphereAmbient n) {r : ℝ}
    (hr0 : 0 < r) (hr : r < Real.pi / 2) :
    sphereVol (sphereGeodesicBall z r) =
      TauCeti.roundSphereVolume n * ∫ t in (0 : ℝ)..r, Real.sin t ^ n := by
  obtain ⟨f, hf⟩ := exists_sphereIsometry_northPole z
  have himg : f '' Metric.closedBall SphereSpace.northPole r = Metric.closedBall z r := by
    rw [f.image_closedBall, hf]
  rw [sphereVol_def, sphereGeodesicBall_def, ← himg, f.isometry.euclideanHausdorffMeasure_image]
  have hK := isSphereConvexBody_closedBall zero_lt_one hr0 (by simpa using hr)
    (SphereSpace.northPole : SphereAmbient n)
  have h0 : (SphereSpace.northPole : SphereAmbient n) ∈
      interior (Metric.closedBall SphereSpace.northPole r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr0)
  have hhemi : ∀ x ∈ Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r,
      0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    intro x hx
    have hdx : dist x SphereSpace.northPole ≤ r := mem_closedBall.mp hx
    have hcosR : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn
      ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hr0.le, by linarith [Real.pi_pos]⟩ hdx
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
    rw [Real.sqrt_one, one_mul] at hdist; linarith
  rw [euclideanHausdorffMeasure_sphere_eq_integral_radial (by omega : 2 ≤ n + 1) zero_lt_one
    hK h0 hhemi]
  have hgnom := sphereGnomonicNorth_closedBall (n := n) hr0 hr
  have htanR : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr0 hr
  have hfun : (fun u : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
      ∫ t in (0 : ℝ)..sphereRadialFun 1
        (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r) u,
        curvatureSine 1 t ^ (n + 1 - 1)) =
      fun _ ↦ ∫ t in (0 : ℝ)..r, Real.sin t ^ n := funext fun u ↦ by
    have hrad : sphereRadialFun 1
        (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r) u = r := by
      rw [sphereRadialFun_def, hgnom,
        Convex.radialFun_closedBall htanR.le (norm_eq_of_mem_sphere u),
        Real.arctan_tan (by linarith [Real.pi_pos]) hr, Real.sqrt_one, div_one]
    rw [hrad, Nat.add_sub_cancel]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [curvatureSine_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
  rw [hfun, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]

/-- Exact surface area of a spherical geodesic sphere of radius `0 < r < π / 2` in `𝕊^{n+1}`
(`n ≥ 1`). -/
theorem sphereArea_geodesicBall {n : ℕ} (hn : 1 ≤ n) (z : SphereAmbient n) {r : ℝ}
    (hr0 : 0 < r) (hr : r < Real.pi / 2) :
    sphereArea (sphereGeodesicBall z r) = TauCeti.roundSphereVolume n * Real.sin r ^ n := by
  obtain ⟨f, hf⟩ := exists_sphereIsometry_northPole z
  have himg : f '' frontier (Metric.closedBall SphereSpace.northPole r) =
      frontier (Metric.closedBall z r) := by
    have h := f.toHomeomorph.image_frontier (Metric.closedBall SphereSpace.northPole r)
    simpa [f.image_closedBall, hf] using h
  rw [sphereArea_def, sphereGeodesicBall_def, ← himg, f.isometry.euclideanHausdorffMeasure_image]
  have hK := isSphereConvexBody_closedBall zero_lt_one hr0 (by simpa using hr)
    (SphereSpace.northPole : SphereAmbient n)
  have h0 : (SphereSpace.northPole : SphereAmbient n) ∈
      interior (Metric.closedBall SphereSpace.northPole r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr0)
  have hhemi : ∀ x ∈ Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r,
      0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    intro x hx
    have hdx : dist x SphereSpace.northPole ≤ r := mem_closedBall.mp hx
    have hcosR : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn
      ⟨dist_nonneg, hdx.trans (by linarith [Real.pi_pos])⟩ ⟨hr0.le, by linarith [Real.pi_pos]⟩ hdx
    have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x SphereSpace.northPole
    rw [Real.sqrt_one, one_mul] at hdist; linarith
  have harea := euclideanHausdorffMeasure_frontier_sphere_eq_integral_radial
    (by omega : 2 ≤ n + 1) zero_lt_one hK h0 hhemi
  rw [Nat.add_sub_cancel] at harea; rw [harea]
  have hgnom := sphereGnomonicNorth_closedBall (n := n) hr0 hr
  have htanR : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr0 hr
  have hfun : (fun u : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
      curvatureSine 1 (sphereRadialFun 1
        (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r) u) ^ n /
      sphereRadialCosAngle 1
        (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r) u) =
      fun _ ↦ Real.sin r ^ n := funext fun u ↦ by
    rw [sphereRadialCosAngle_closedBall hr0 hr u, div_one, sphereRadialFun_def, hgnom,
      Convex.radialFun_closedBall htanR.le (norm_eq_of_mem_sphere u),
      Real.arctan_tan (by linarith [Real.pi_pos]) hr, Real.sqrt_one, div_one,
      curvatureSine_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
  rw [hfun, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]

private lemma hyperbolicKleinMap_closedBall_origin_unit {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    hyperbolicKleinMap '' Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) R =
      Metric.closedBall (0 : EuclideanAmbient n) (Real.tanh R) := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  have htanh_nn : 0 ≤ Real.tanh R := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hR) (Real.cosh_pos R).le
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hd : dist p HyperbolicSpace.origin ≤ R := mem_closedBall.mp hp
    have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p HyperbolicSpace.origin
    rw [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hcosh
    have htp : 0 < (p.toHyperboloid : DeSitterAmbient n).1 :=
      lt_of_lt_of_le zero_lt_one (hyp_one_le_time p)
    have hsq := hyp_time_sq p
    have hnp2 : ‖(p.toHyperboloid : DeSitterAmbient n).2‖ =
        Real.sinh (dist p HyperbolicSpace.origin) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr dist_nonneg)).mp ?_
      rw [← hcosh] at hsq
      linarith [hsq, Real.cosh_sq_sub_sinh_sq (dist p HyperbolicSpace.origin)]
    have hnorm_p : ‖hyperbolicKleinMap p‖ = Real.tanh (dist p HyperbolicSpace.origin) := by
      rw [hyperbolicKleinMap_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htp.le),
        hnp2, ← hcosh, Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]
    rw [hnorm_p]
    have hmono : Monotone Real.tanh := monotone_of_deriv_nonneg
      (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt)
      (fun x ↦ by rw [(Real.hasDerivAt_tanh x).deriv]; positivity)
    exact hmono hd
  · intro hy
    have hny : ‖y‖ ≤ Real.tanh R := mem_closedBall_zero_iff.mp hy
    have hny1 : ‖y‖ < 1 := hny.trans_lt (abs_lt.mp (Real.abs_tanh_lt_one R)).2
    have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    set s := Real.sqrt (1 - ‖y‖ ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr h1y
    have hmem : (s⁻¹, s⁻¹ • y) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
      TauCeti.mem_hyperboloid.mpr ⟨inv_pos.mpr hs, by
        rw [TauCeti.minkowskiNormSq_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
          mul_pow, inv_pow, Real.sq_sqrt h1y.le]
        field_simp [h1y.ne']⟩
    set p : HypAmbient n := hypOfMem (s⁻¹, s⁻¹ • y) hmem
    have hp_coe : (p.toHyperboloid : DeSitterAmbient n) = (s⁻¹, s⁻¹ • y) :=
      coe_toHyperboloid_hypOfMem hmem
    refine ⟨p, ?_, ?_⟩
    · rw [mem_closedBall]
      have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p HyperbolicSpace.origin
      rw [neg_neg, Real.sqrt_one, one_mul, hp_coe, HyperbolicSpace.coe_toHyperboloid_origin,
        TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hcosh
      have hcosh_le : s⁻¹ ≤ Real.cosh R := by
        have h1t : 0 < 1 - Real.tanh R ^ 2 := by
          have := (abs_lt.mp (Real.abs_tanh_lt_one R)).2; nlinarith [htanh_nn]
        have hch_eq : Real.cosh R = (Real.sqrt (1 - Real.tanh R ^ 2))⁻¹ := by
          rw [Real.tanh_eq_sinh_div_cosh, div_pow,
            show 1 - Real.sinh R ^ 2 / Real.cosh R ^ 2 = (Real.cosh R ^ 2)⁻¹ by
              field_simp [(Real.cosh_pos R).ne']; linarith [Real.cosh_sq_sub_sinh_sq R],
            Real.sqrt_inv, Real.sqrt_sq (Real.cosh_pos R).le, inv_inv]
        rw [hch_eq]
        exact (inv_le_inv₀ hs (Real.sqrt_pos.mpr h1t)).mpr
          (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y]))
      have hle := Real.cosh_le_cosh.mp (hcosh.trans_le hcosh_le)
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hR] at hle
    · rw [hyperbolicKleinMap_def, hp_coe, inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

private lemma hyperbolicRadialCosAngle_closedBall {n : ℕ} {R : ℝ} (hR : 0 < R)
    (u : Metric.sphere (0 : EuclideanAmbient n) 1) :
    hyperbolicRadialCosAngle (-1 : ℝ)
      (Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) R) u = 1 := by
  let E := EuclideanAmbient n
  have himg := hyperbolicKleinMap_closedBall_origin_unit (n := n) hR.le
  set t := Real.tanh R
  have ht_pos : 0 < t := by
    rw [show t = Real.sinh R / Real.cosh R from Real.tanh_eq_sinh_div_cosh R]
    exact div_pos (Real.sinh_pos_iff.mpr hR) (Real.cosh_pos R)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [(abs_lt.mp (Real.abs_tanh_lt_one R)).2]
  have hune : (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
  have heq : Convex.radialExt (Metric.closedBall (0 : E) t) =ᶠ[𝓝 (u : E)] fun _ ↦ t := by
    filter_upwards [isOpen_ne.mem_nhds hune] with x hx
    rw [Convex.radialExt_def, Convex.radialFun_closedBall ht_pos.le
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])]
  have hderiv := (hasFDerivAt_const (𝕜 := ℝ) t (u : E)).congr_of_eventuallyEq heq
  rw [hyperbolicRadialCosAngle_of_differentiableAt (himg ▸ hderiv.differentiableAt)]
  simp only [himg, hderiv.fderiv, norm_zero, zero_pow two_ne_zero, add_zero,
    Convex.radialFun_closedBall ht_pos.le (norm_eq_of_mem_sphere u)]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le,
    div_self (mul_pos ht_pos (Real.sqrt_pos.mpr h1t)).ne']

/-- Exact volume of a hyperbolic geodesic ball of radius `r > 0` in `ℍ^{n+1}` (`n ≥ 1`). -/
theorem hypVol_geodesicBall {n : ℕ} (hn : 1 ≤ n) (z : HypAmbient n) {r : ℝ} (hr : 0 < r) :
    hypVol (hypGeodesicBall z r) =
      TauCeti.roundSphereVolume n * ∫ t in (0 : ℝ)..r, Real.sinh t ^ n := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  rw [hypVol_def, ← beltramiBoostHyp_image_geodesicBall_origin z r,
    (beltramiBoostHyp z).isometry.euclideanHausdorffMeasure_image, hypGeodesicBall_def,
    euclideanHausdorffMeasure_hyperbolic_eq_integral_radial (by omega : 2 ≤ n + 1) hc
      (isHyperbolicConvexBody_closedBall hc hr _)
      (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr))]
  have himg := hyperbolicKleinMap_closedBall_origin_unit (n := n) hr.le
  have htanh_nn : 0 ≤ Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hr.le) (Real.cosh_pos r).le
  have hfun : (fun u : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
      ∫ t in (0 : ℝ)..hyperbolicRadialFun (-1 : ℝ)
        (Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) r) u,
        curvatureSine (-1 : ℝ) t ^ (n + 1 - 1)) =
      fun _ ↦ ∫ t in (0 : ℝ)..r, Real.sinh t ^ n := funext fun u ↦ by
    have hrad : hyperbolicRadialFun (-1 : ℝ)
        (Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) r) u = r := by
      rw [hyperbolicRadialFun_def, himg,
        Convex.radialFun_closedBall htanh_nn (norm_eq_of_mem_sphere u),
        Real.artanh_tanh, neg_neg, Real.sqrt_one, div_one]
    rw [hrad, Nat.add_sub_cancel]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [curvatureSine_of_neg hc, neg_neg, Real.sqrt_one, one_mul, div_one]
  rw [hfun, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]

/-- Exact surface area of a hyperbolic geodesic sphere of radius `r > 0` in `ℍ^{n+1}` (`n ≥ 1`). -/
theorem hypArea_geodesicBall {n : ℕ} (hn : 1 ≤ n) (z : HypAmbient n) {r : ℝ} (hr : 0 < r) :
    hypArea (hypGeodesicBall z r) = TauCeti.roundSphereVolume n * Real.sinh r ^ n := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hfr : beltramiBoostHyp z '' frontier (hypGeodesicBall HyperbolicSpace.origin r) =
      frontier (hypGeodesicBall z r) := by
    have h := (beltramiBoostHyp z).toHomeomorph.image_frontier
      (hypGeodesicBall HyperbolicSpace.origin r)
    simpa [beltramiBoostHyp_image_geodesicBall_origin] using h
  rw [hypArea_def, ← hfr, (beltramiBoostHyp z).isometry.euclideanHausdorffMeasure_image,
    hypGeodesicBall_def]
  have harea := euclideanHausdorffMeasure_frontier_hyperbolic_eq_integral_radial
    (by omega : 2 ≤ n + 1) hc (isHyperbolicConvexBody_closedBall hc hr _)
    (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr))
  rw [Nat.add_sub_cancel] at harea; rw [harea]
  have himg := hyperbolicKleinMap_closedBall_origin_unit (n := n) hr.le
  have htanh_nn : 0 ≤ Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hr.le) (Real.cosh_pos r).le
  have hfun : (fun u : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
      curvatureSine (-1 : ℝ) (hyperbolicRadialFun (-1 : ℝ)
        (Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) r) u) ^ n /
        hyperbolicRadialCosAngle (-1 : ℝ)
          (Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) r) u) =
      fun _ ↦ Real.sinh r ^ n := funext fun u ↦ by
    have hrad : hyperbolicRadialFun (-1 : ℝ)
        (Metric.closedBall (HyperbolicSpace.origin : HypAmbient n) r) u = r := by
      rw [hyperbolicRadialFun_def, himg,
        Convex.radialFun_closedBall htanh_nn (norm_eq_of_mem_sphere u),
        Real.artanh_tanh, neg_neg, Real.sqrt_one, div_one]
    rw [hrad, hyperbolicRadialCosAngle_closedBall hr u, div_one, curvatureSine_of_neg hc,
      neg_neg, Real.sqrt_one, one_mul, div_one]
  rw [hfun, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]

/-- The radial height of a coordinate slab `deSitterCoordSlab ρ` recovers `ρ` whenever `ρ ≥ 0`. -/
@[simp, grind =] theorem deSitterRadialHeight_coordSlab {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : ∀ θ, 0 ≤ ρ θ)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    deSitterRadialHeight (deSitterCoordSlab ρ) θ = ρ θ := by
  rw [deSitterRadialHeight_def]
  have hset : {r : ℝ | 0 ≤ r ∧ deSitterCoordPt r θ ∈ deSitterCoordSlab ρ} = Icc 0 (ρ θ) := by
    ext r; simp only [mem_ofPred_eq, deSitterCoordSlab_def, mem_Icc]
    refine ⟨fun ⟨hr0, θ', r', _, hr'le, heq⟩ ↦ ?_, fun ⟨hr0, hrle⟩ ↦ ⟨hr0, θ, r, hr0, hrle, rfl⟩⟩
    have hpair := deSitterCoordPt_injective (a₁ := (r, θ)) (a₂ := (r', θ')) heq
    have h1 : r = r' := congrArg Prod.fst hpair
    have h2 : θ = θ' := congrArg Prod.snd hpair
    exact ⟨hr0, h1 ▸ h2 ▸ hr'le⟩
  rw [hset, csSup_Icc (hρ θ)]

/-- Exact volume of a constant-height de Sitter coordinate slab `B_s^*` (`s ≥ 0`). -/
theorem deSitterVol_coordSlabConst (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    deSitterVol (deSitterCoordSlabConst n s) =
      TauCeti.roundSphereVolume n * ∫ r in (0 : ℝ)..s, Real.cosh r ^ n := by
  rw [deSitterVol_def]
  have hfun : (fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
      ∫ r in (0 : ℝ)..deSitterRadialHeight (deSitterCoordSlabConst n s) θ, Real.cosh r ^ n) =
      fun _ ↦ ∫ r in (0 : ℝ)..s, Real.cosh r ^ n := funext fun θ ↦ by
    rw [deSitterCoordSlabConst_def, deSitterRadialHeight_coordSlab (fun _ ↦ hs) θ]
  rw [hfun, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]

/-- Exact upper surface area of a constant-height de Sitter coordinate slab `B_s^*` (`s ≥ 0`). -/
theorem deSitterArea_coordSlabConst (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    deSitterArea (deSitterCoordSlabConst n s) = TauCeti.roundSphereVolume n * Real.cosh s ^ n := by
  rw [deSitterArea_def]
  have hheight : deSitterRadialHeight (deSitterCoordSlabConst n s) = fun _ ↦ s :=
    funext fun θ ↦ by rw [deSitterCoordSlabConst_def, deSitterRadialHeight_coordSlab (fun _ ↦ hs)]
  simp_rw [hheight, deSitterTilt_const, mul_one]
  rw [integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]

end SpaceForm
