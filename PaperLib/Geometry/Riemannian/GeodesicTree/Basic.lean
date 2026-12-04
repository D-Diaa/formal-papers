module

public import PaperLib.Geometry.SpaceForm.LambdaBall

import PaperLib.Geometry.Hyperbolic.TriangleExistence
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unified Space Forms, Tangent Inner Product Spaces, Geodesic Rays, and Convexity

Unified metric space `PaperLib.SpaceForm.Space n c` across positive (`SphereSpace n c`, $c > 0$),
zero (`EuclideanSpace ℝ (Fin n)`, $c = 0$), and negative (`HyperbolicSpace n c`, $c < 0$) constant
sectional curvatures, together with its canonical Riemannian tangent inner product space
`PaperLib.SpaceForm.Space.TangentAt`, unit-speed geodesic rays, unified
spherical/Euclidean/hyperbolic laws of cosines, intrinsic vertex angles, inverse logarithmic
unit-direction map, geodesic segments, geodesic convexity, and geodesic convex hulls.

## Main declarations

* `PaperLib.SpaceForm.Space`, `PaperLib.SpaceForm.Space.instMetricSpace`,
  `PaperLib.SpaceForm.Space.instProperSpace`, `PaperLib.SpaceForm.Space.instNontrivial`,
  `PaperLib.SpaceForm.Space.origin`, `PaperLib.SpaceForm.Space.sphereEquiv`,
  `PaperLib.SpaceForm.Space.euclideanEquiv`, `PaperLib.SpaceForm.Space.hyperbolicEquiv`: unified
  constant-curvature space form and isometric model equivalences.
* `PaperLib.SpaceForm.HyperbolicTangent`, `PaperLib.SpaceForm.Space.TangentAt`,
  `PaperLib.SpaceForm.Space.originTangentEquiv`, `PaperLib.SpaceForm.Space.exists_tangentEquiv`:
  canonical Riemannian tangent inner product spaces and linear-isometric trivializations.
* `PaperLib.SpaceForm.Space.geodesicRay`, `PaperLib.SpaceForm.Space.geodesicRay_zero`,
  `PaperLib.SpaceForm.Space.dist_geodesicRay_self`,
  `PaperLib.SpaceForm.Space.dist_geodesicRay_eq_of_zero`,
  `PaperLib.SpaceForm.Space.cos_sqrt_mul_dist_geodesicRay`,
  `PaperLib.SpaceForm.Space.cosh_sqrt_neg_mul_dist_geodesicRay`: unit-speed geodesic rays and
  unified laws of cosines.
* `PaperLib.SpaceForm.Space.angle`, `PaperLib.SpaceForm.Space.angle_nonneg`,
  `PaperLib.SpaceForm.Space.angle_le_pi`, `PaperLib.SpaceForm.Space.angle_comm`,
  `PaperLib.SpaceForm.Space.angle_geodesicRay`, `PaperLib.SpaceForm.Space.cos_angle_geodesicRay`,
  `PaperLib.SpaceForm.Space.unitDir`, `PaperLib.SpaceForm.Space.norm_unitDir`,
  `PaperLib.SpaceForm.Space.geodesicRay_unitDir_dist`,
  `PaperLib.SpaceForm.Space.cos_angle_eq_inner_unitDir`: intrinsic vertex angles and inverse
  unit-direction map.
* `PaperLib.SpaceForm.Space.geodesicSegment`, `PaperLib.SpaceForm.Space.IsGeodesicConvex`,
  `PaperLib.SpaceForm.Space.isGeodesicConvex_closedBall`,
  `PaperLib.SpaceForm.Space.geodesicConvexHull`,
  `PaperLib.SpaceForm.Space.subset_geodesicConvexHull`,
  `PaperLib.SpaceForm.Space.isGeodesicConvex_geodesicConvexHull`,
  `PaperLib.SpaceForm.Space.geodesicConvexHull_min`,
  `PaperLib.SpaceForm.Space.geodesicRay_mem_geodesicSegment`: geodesic segments, convexity, and
  hulls.
* `PaperLib.SpaceForm.Space.angle_eq_zero_or_pi_of_dim_one`: 1D angle dichotomy.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set SpaceForm
open scoped RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Unified Constant-Curvature Space Form `Space n c` -/

/-- The unified constant-curvature space form of dimension `n` and sectional curvature `c`,
combining `SphereSpace n c` (`0 < c`), `EuclideanSpace ℝ (Fin n)` (`c = 0`), and
`HyperbolicSpace n c` (`c < 0`). -/
inductive Space (n : ℕ) (c : ℝ) : Type where
  /-- Point of the spherical space form $\mathbb{S}^n(c)$ for $c > 0$. -/
  | sphere (hc : 0 < c) (x : SphereSpace n c)
  /-- Point of Euclidean space $\mathbb{R}^n$ for $c = 0$. -/
  | euclidean (hc : c = 0) (x : EuclideanSpace ℝ (Fin n))
  /-- Point of the hyperbolic space form $\mathbb{H}^n(c)$ for $c < 0$. -/
  | hyperbolic (hc : c < 0) (x : HyperbolicSpace n c)

namespace Space

section MetricAndEquivs

variable {n : ℕ} {c : ℝ}

/-- The intrinsic geodesic `MetricSpace` structure on `Space n c`. -/
instance instMetricSpace (n : ℕ) (c : ℝ) : MetricSpace (Space n c) where
  dist p q := match p, q with
    | .sphere _ x, .sphere _ y => dist x y
    | .euclidean _ x, .euclidean _ y => dist x y
    | .hyperbolic _ x, .hyperbolic _ y => dist x y
    | _, _ => 0
  dist_self p := by cases p <;> simp
  dist_comm p q := by cases p <;> cases q <;> first | exact dist_comm _ _ | linarith
  dist_triangle p q r := by
    cases p <;> cases q <;> cases r <;> first | exact dist_triangle _ _ _ | linarith
  eq_of_dist_eq_zero {p q} h := by
    cases p <;> cases q <;> first | exact congrArg _ (eq_of_dist_eq_zero h) | linarith

@[simp, grind =] theorem dist_sphere (hc₁ hc₂ : 0 < c) (x y : SphereSpace n c) :
    dist (Space.sphere hc₁ x) (Space.sphere hc₂ y) = dist x y := by rfl
@[simp, grind =] theorem dist_euclidean (hc₁ hc₂ : c = 0) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (Space.euclidean hc₁ x) (Space.euclidean hc₂ y) = dist x y := by rfl
@[simp, grind =] theorem dist_hyperbolic (hc₁ hc₂ : c < 0) (x y : HyperbolicSpace n c) :
    dist (Space.hyperbolic hc₁ x) (Space.hyperbolic hc₂ y) = dist x y := by rfl

/-- Canonical isometric equivalence `Space n c ≃ᵢ SphereSpace n c` for `0 < c`. -/
def sphereEquiv (hc : 0 < c) : Space n c ≃ᵢ SphereSpace n c where
  toFun p := match p with
    | .sphere _ x => x | .euclidean h0 _ => False.elim (hc.ne' h0)
    | .hyperbolic hn _ => False.elim (lt_asymm hc hn)
  invFun x := .sphere hc x
  left_inv p := by cases p <;> first | rfl | linarith
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by cases p <;> cases q <;> first | rfl | linarith

@[simp, grind =] theorem sphereEquiv_apply (hc hc' : 0 < c) (x : SphereSpace n c) :
    sphereEquiv hc (.sphere hc' x) = x := by rfl
@[simp, grind =] theorem sphereEquiv_symm_apply (hc : 0 < c) (x : SphereSpace n c) :
    (sphereEquiv hc).symm x = .sphere hc x := by rfl

/-- Canonical isometric equivalence `Space n c ≃ᵢ EuclideanSpace ℝ (Fin n)` for `c = 0`. -/
def euclideanEquiv (hc : c = 0) : Space n c ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun p := match p with
    | .sphere hp _ => False.elim (hp.ne' hc) | .euclidean _ x => x
    | .hyperbolic hn _ => False.elim (hn.ne hc)
  invFun x := .euclidean hc x
  left_inv p := by cases p <;> first | rfl | linarith
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by cases p <;> cases q <;> first | rfl | linarith

@[simp, grind =] theorem euclideanEquiv_apply (hc hc' : c = 0) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanEquiv hc (.euclidean hc' x) = x := by rfl
@[simp, grind =] theorem euclideanEquiv_symm_apply (hc : c = 0) (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanEquiv hc).symm x = .euclidean hc x := by rfl

/-- Canonical isometric equivalence `Space n c ≃ᵢ HyperbolicSpace n c` for `c < 0`. -/
def hyperbolicEquiv (hc : c < 0) : Space n c ≃ᵢ HyperbolicSpace n c where
  toFun p := match p with
    | .sphere hp _ => False.elim (lt_asymm hp hc) | .euclidean h0 _ => False.elim (hc.ne h0)
    | .hyperbolic _ x => x
  invFun x := .hyperbolic hc x
  left_inv p := by cases p <;> first | rfl | linarith
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by cases p <;> cases q <;> first | rfl | linarith

@[simp, grind =] theorem hyperbolicEquiv_apply (hc hc' : c < 0) (x : HyperbolicSpace n c) :
    hyperbolicEquiv hc (.hyperbolic hc' x) = x := by rfl
@[simp, grind =] theorem hyperbolicEquiv_symm_apply (hc : c < 0) (x : HyperbolicSpace n c) :
    (hyperbolicEquiv hc).symm x = .hyperbolic hc x := by rfl

private lemma exists_sphere (hc : 0 < c) (p : Space n c) :
    ∃ p' : SphereSpace n c, p = .sphere hc p' :=
  ⟨sphereEquiv hc p, ((sphereEquiv hc).symm_apply_apply p).symm⟩
private lemma exists_euclidean (hc : c = 0) (p : Space n c) :
    ∃ p' : EuclideanSpace ℝ (Fin n), p = .euclidean hc p' :=
  ⟨euclideanEquiv hc p, ((euclideanEquiv hc).symm_apply_apply p).symm⟩
private lemma exists_hyperbolic (hc : c < 0) (p : Space n c) :
    ∃ p' : HyperbolicSpace n c, p = .hyperbolic hc p' :=
  ⟨hyperbolicEquiv hc p, ((hyperbolicEquiv hc).symm_apply_apply p).symm⟩

private lemma properSpace_of_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace Y] (e : X ≃ᵢ Y) : ProperSpace X :=
  ⟨fun x r ↦ by
    have h : Metric.closedBall x r = e.symm '' Metric.closedBall (e x) r := by
      ext y; simp only [Metric.mem_closedBall, Set.mem_image]
      exact ⟨fun hy ↦ ⟨e y, by simpa [e.dist_eq] using hy, e.symm_apply_apply y⟩,
        fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, ← e.dist_eq, e.apply_symm_apply]; exact hz⟩
    rw [h]; exact (isCompact_closedBall (e x) r).image e.symm.continuous⟩

/-- Every `Space n c` is a proper metric space (hence second-countable). -/
instance instProperSpace (n : ℕ) (c : ℝ) : ProperSpace (Space n c) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact properSpace_of_isometryEquiv (hyperbolicEquiv hc)
  · exact properSpace_of_isometryEquiv (euclideanEquiv rfl)
  · exact properSpace_of_isometryEquiv (sphereEquiv hc)

/-- Every positive-dimensional `Space n c` is nontrivial. -/
instance instNontrivial (n : ℕ) (c : ℝ) [NeZero n] : Nontrivial (Space n c) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact (hyperbolicEquiv hc).symm.injective.nontrivial
  · exact (euclideanEquiv rfl).symm.injective.nontrivial
  · exact (sphereEquiv hc).symm.injective.nontrivial

/-- The canonical basepoint of `Space n c` (`northPole` for `0 < c`, `0` for `c = 0`, and
`HyperbolicSpace.origin` for `c < 0`). -/
def origin (n : ℕ) (c : ℝ) : Space n c :=
  if h : 0 < c then .sphere h SphereSpace.northPole
  else if h0 : c = 0 then .euclidean h0 0
  else .hyperbolic (lt_of_le_of_ne (not_lt.mp h) h0) HyperbolicSpace.origin

/-- Definitional unfolding of `PaperLib.SpaceForm.Space.origin`. -/
theorem origin_def (n : ℕ) (c : ℝ) : origin n c =
    if h : 0 < c then .sphere h SphereSpace.northPole
    else if h0 : c = 0 then .euclidean h0 0
    else .hyperbolic (lt_of_le_of_ne (not_lt.mp h) h0) HyperbolicSpace.origin := by rfl

@[simp, grind =] theorem origin_of_pos (hc : 0 < c) :
    origin n c = .sphere hc SphereSpace.northPole := by rw [origin_def, dite_eq_left hc]
@[simp, grind =] theorem origin_of_zero (hc : c = 0) :
    origin n c = .euclidean hc 0 := by rw [origin_def, dite_eq_right hc.not_gt, dite_eq_left hc]
@[simp, grind =] theorem origin_of_neg (hc : c < 0) :
    origin n c = .hyperbolic hc HyperbolicSpace.origin := by
  rw [origin_def, dite_eq_right hc.not_gt, dite_eq_right hc.ne]
@[grind =] theorem sphereEquiv_origin (hc : 0 < c) :
    sphereEquiv hc (origin n c) = SphereSpace.northPole := by rw [origin_of_pos hc]; rfl
@[grind =] theorem euclideanEquiv_origin (hc : c = 0) :
    euclideanEquiv hc (origin n c) = 0 := by rw [origin_of_zero hc]; rfl
@[grind =] theorem hyperbolicEquiv_origin (hc : c < 0) :
    hyperbolicEquiv hc (origin n c) = HyperbolicSpace.origin := by rw [origin_of_neg hc]; rfl

end MetricAndEquivs

end Space

/-! ### 2. Canonical Tangent Inner Product Spaces `HyperbolicTangent` and `Space.TangentAt` -/

/-- The Riemannian tangent space $T_p \mathbb{H}^n$ at `p : TauCeti.hyperboloid E`, wrapping
`TauCeti.Hyperboloid.tangent p` and equipped with the positive-definite inner product induced by
`TauCeti.lorentzForm`. -/
@[ext]
structure HyperbolicTangent {n : ℕ}
    (p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))) where
  /-- The underlying tangent vector in `TauCeti.Hyperboloid.tangent p`. -/
  val : TauCeti.Hyperboloid.tangent p

namespace HyperbolicTangent

section CoreInstances

variable {n : ℕ} {p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

instance instZero : Zero (HyperbolicTangent p) := ⟨⟨0⟩⟩
instance instAdd : Add (HyperbolicTangent p) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance instNeg : Neg (HyperbolicTangent p) := ⟨fun u ↦ ⟨-u.val⟩⟩
instance instSub : Sub (HyperbolicTangent p) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance instSMul : SMul ℝ (HyperbolicTangent p) := ⟨fun r u ↦ ⟨r • u.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : HyperbolicTangent p).val = 0 := by rfl
@[simp, grind =] theorem val_add (u v : HyperbolicTangent p) : (u + v).val = u.val + v.val := by rfl
@[simp, grind =] theorem val_neg (u : HyperbolicTangent p) : (-u).val = -u.val := by rfl
@[simp, grind =] theorem val_sub (u v : HyperbolicTangent p) : (u - v).val = u.val - v.val := by rfl
@[simp, grind =] theorem val_smul (r : ℝ) (u : HyperbolicTangent p) :
    (r • u).val = r • u.val := by rfl

instance instAddCommGroup : AddCommGroup (HyperbolicTangent p) where
  add_assoc u v w := by ext1; exact add_assoc u.val v.val w.val
  zero_add u := by ext1; exact zero_add u.val
  add_zero u := by ext1; exact add_zero u.val
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel u := by ext1; exact neg_add_cancel u.val
  add_comm u v := by ext1; exact add_comm u.val v.val
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg u.val v.val

instance instModule : Module ℝ (HyperbolicTangent p) where
  one_smul u := by ext1; exact one_smul ℝ u.val
  mul_smul c d u := by ext1; exact mul_smul c d u.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c u v := by ext1; exact smul_add c u.val v.val
  add_smul c d u := by ext1; exact add_smul c d u.val
  zero_smul u := by ext1; exact zero_smul ℝ u.val

/-- `InnerProductSpace.Core` on `HyperbolicTangent p` induced by `TauCeti.lorentzForm`. -/
@[instance_reducible]
def core (p : TauCeti.hyperboloid E) : InnerProductSpace.Core ℝ (HyperbolicTangent p) where
  inner u v := TauCeti.lorentzForm (u.val : M) (v.val : M)
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]; exact TauCeti.lorentzForm_comm _ _
  re_inner_nonneg u := by
    by_cases hu : u.val = 0
    · simp [hu]
    · exact (TauCeti.Hyperboloid.lorentzForm_self_pos p u.val hu).le
  add_left u v w := by
    change TauCeti.lorentzForm ((u.val : M) + (v.val : M)) (w.val : M) = _; simp
  smul_left u v r := by
    change TauCeti.lorentzForm (r • (u.val : M)) (v.val : M) = _; simp
  definite u hu := by
    ext1; by_contra hne; exact (TauCeti.Hyperboloid.lorentzForm_self_pos p u.val hne).ne' hu

/-- `NormedAddCommGroup` structure on `HyperbolicTangent p` induced by `TauCeti.lorentzForm`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HyperbolicTangent p) :=
  (core p).toNormedAddCommGroup

/-- `InnerProductSpace ℝ` structure on `HyperbolicTangent p` induced by `TauCeti.lorentzForm`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (HyperbolicTangent p) :=
  InnerProductSpace.ofCore (core p).toCore

/-- Unfolding of the Riemannian inner product on `HyperbolicTangent p`. -/
theorem inner_def (u v : HyperbolicTangent p) :
    ⟪u, v⟫ = TauCeti.lorentzForm (u.val : M) (v.val : M) := by rfl

/-- Squared Riemannian norm on `HyperbolicTangent p`. -/
theorem norm_sq_eq (u : HyperbolicTangent p) :
    ‖u‖ ^ 2 = TauCeti.lorentzForm (u.val : M) (u.val : M) := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

/-- Cast linear isometry equivalence along an equality `p = q` of basepoints. -/
def cast {p q : TauCeti.hyperboloid E} (h : p = q) :
    HyperbolicTangent p ≃ₗᵢ[ℝ] HyperbolicTangent q where
  toFun u := ⟨⟨u.val.1, h ▸ u.val.2⟩⟩; invFun w := ⟨⟨w.val.1, h.symm ▸ w.val.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' _ := by subst h; rfl

@[simp, grind =] theorem coe_cast {p q : TauCeti.hyperboloid E} (h : p = q)
    (u : HyperbolicTangent p) : ((cast h u).val : M) = (u.val : M) := by rfl

/-- Spatial projection identifies `HyperbolicTangent p` linearly with `EuclideanSpace ℝ (Fin n)`. -/
def toModelEquiv (p : TauCeti.hyperboloid E) : HyperbolicTangent p ≃ₗ[ℝ] E where
  toFun u := TauCeti.Hyperboloid.tangentEquiv p u.val
  invFun v := ⟨(TauCeti.Hyperboloid.tangentEquiv p).symm v⟩
  left_inv u := by ext1; exact (TauCeti.Hyperboloid.tangentEquiv p).symm_apply_apply u.val
  right_inv v := (TauCeti.Hyperboloid.tangentEquiv p).apply_symm_apply v
  map_add' u v := map_add (TauCeti.Hyperboloid.tangentEquiv p) u.val v.val
  map_smul' r u := map_smul (TauCeti.Hyperboloid.tangentEquiv p) r u.val

/-- Finite dimensionality of `HyperbolicTangent p`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (HyperbolicTangent p) :=
  (toModelEquiv p).symm.finiteDimensional

/-- `HyperbolicTangent p` has real dimension `n`. -/
theorem finrank_eq (p : TauCeti.hyperboloid E) : Module.finrank ℝ (HyperbolicTangent p) = n := by
  rw [(toModelEquiv p).finrank_eq, finrank_euclideanSpace_fin]

end CoreInstances

end HyperbolicTangent

namespace Space

section TangentSpace

/-- The canonical Riemannian tangent inner product space at `o : Space n c`:
`(Submodule.span ℝ {(p.val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ` on `sphere`,
`EuclideanSpace ℝ (Fin n)` on `euclidean`, and `HyperbolicTangent p.toHyperboloid` on
`hyperbolic`. -/
@[expose, reducible] def TangentAt {n : ℕ} {c : ℝ} (o : Space n c) : Type :=
  match o with
  | .sphere _ p => ↥(Submodule.span ℝ {(p.val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ
  | .euclidean _ _ => EuclideanSpace ℝ (Fin n)
  | .hyperbolic _ p => HyperbolicTangent p.toHyperboloid

/-- Canonical `NormedAddCommGroup` structure on `Space.TangentAt o`. -/
instance instNormedAddCommGroupTangentAt {n : ℕ} {c : ℝ} (o : Space n c) :
    NormedAddCommGroup (TangentAt o) :=
  match o with
  | .sphere _ p => (inferInstance : NormedAddCommGroup
      ↥(Submodule.span ℝ {(p.val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ)
  | .euclidean _ _ => (inferInstance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))
  | .hyperbolic _ p => (inferInstance : NormedAddCommGroup (HyperbolicTangent p.toHyperboloid))

/-- Canonical Riemannian `InnerProductSpace ℝ` structure on `Space.TangentAt o`. -/
instance instInnerProductSpaceTangentAt {n : ℕ} {c : ℝ} (o : Space n c) :
    InnerProductSpace ℝ (TangentAt o) :=
  match o with
  | .sphere _ p => (inferInstance : InnerProductSpace ℝ
      ↥(Submodule.span ℝ {(p.val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ)
  | .euclidean _ _ => (inferInstance : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin n)))
  | .hyperbolic _ p =>
      (inferInstance : InnerProductSpace ℝ (HyperbolicTangent p.toHyperboloid))

/-- Finite dimensionality of `Space.TangentAt o`. -/
instance instFiniteDimensionalTangentAt {n : ℕ} {c : ℝ} (o : Space n c) :
    FiniteDimensional ℝ (TangentAt o) :=
  match o with
  | .sphere _ p => (inferInstance : FiniteDimensional ℝ
      ↥(Submodule.span ℝ {(p.val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ)
  | .euclidean _ _ => (inferInstance : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  | .hyperbolic _ p => (inferInstance : FiniteDimensional ℝ (HyperbolicTangent p.toHyperboloid))

/-- Every tangent space `Space.TangentAt o` has real dimension `n`. -/
theorem finrank_tangentAt {n : ℕ} {c : ℝ} (o : Space n c) :
    Module.finrank ℝ (TangentAt o) = n := by
  cases o with
  | sphere _ p =>
      dsimp only [TangentAt]
      have hsum := (Submodule.span ℝ
        {(p.val : EuclideanSpace ℝ (Fin (n + 1)))}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton p.val_ne_zero, finrank_euclideanSpace_fin] at hsum; omega
  | euclidean _ _ => exact finrank_euclideanSpace_fin
  | hyperbolic _ p => exact HyperbolicTangent.finrank_eq p.toHyperboloid

/-- Transport linear isometry equivalence between tangent spaces at equal basepoints. -/
def tangentCast {n : ℕ} {c : ℝ} {o₁ o₂ : Space n c} (h : o₁ = o₂) :
    TangentAt o₁ ≃ₗᵢ[ℝ] TangentAt o₂ := by subst h; exact LinearIsometryEquiv.refl ℝ _

@[simp, grind =] theorem tangentCast_rfl {n : ℕ} {c : ℝ} (o : Space n c) :
    tangentCast (rfl : o = o) = LinearIsometryEquiv.refl ℝ (TangentAt o) := by rfl
@[simp, grind =] theorem tangentCast_apply_tangentCast {n : ℕ} {c : ℝ} {o₁ o₂ o₃ : Space n c}
    (h₁ : o₁ = o₂) (h₂ : o₂ = o₃) (v : TangentAt o₁) :
    tangentCast h₂ (tangentCast h₁ v) = tangentCast (h₁.trans h₂) v := by subst h₁ h₂; rfl
@[grind =] theorem tangentCast_self {n : ℕ} {c : ℝ} {o : Space n c} (h : o = o)
    (v : TangentAt o) : tangentCast h v = v := by rfl

private lemma mem_orth_northPole_sphereEquatorialLift {n : ℕ} {c : ℝ}
    (v : EuclideanSpace ℝ (Fin n)) : sphereEquatorialLift v ∈ (Submodule.span ℝ
      {((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_sphereEquatorialLift_northPole v)

private def sphereNorthTangentEquiv {n : ℕ} {c : ℝ} (hc : 0 < c) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      TangentAt (.sphere hc (SphereSpace.northPole : SphereSpace n c)) where
  toFun v := ⟨sphereEquatorialLift v, mem_orth_northPole_sphereEquatorialLift v⟩
  invFun w := WithLp.toLp 2 fun j : Fin n ↦ (w.1 : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc
  left_inv v := by ext j; simp [sphereEquatorialLift_def, Fin.snoc_castSucc]
  right_inv w := by
    apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hw : ⟪(w.1 : EuclideanSpace ℝ (Fin (n + 1))),
          EuclideanSpace.single (Fin.last n) 1⟫ = 0 := by
        rw [← SphereSpace.coe_val_northPole (n := n) (c := c)]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      rw [PiLp.inner_apply] at hw
      have hlast : (w.1 : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0 := by
        simpa [EuclideanSpace.single] using hw
      simp [sphereEquatorialLift_def, Fin.snoc_last, hlast]
    · simp [sphereEquatorialLift_def, Fin.snoc_castSucc]
  map_add' _ _ := by
    apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [sphereEquatorialLift_def, Fin.snoc_last, Fin.snoc_castSucc]
  map_smul' _ _ := by
    apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [sphereEquatorialLift_def, Fin.snoc_last, Fin.snoc_castSucc]
  norm_map' v := by change ‖sphereEquatorialLift v‖ = ‖v‖; exact norm_sphereEquatorialLift v

private lemma mem_tangent_hyperbolic_origin {n : ℕ} {c : ℝ} (v : EuclideanSpace ℝ (Fin n)) :
    ((0 : ℝ), v) ∈
      TauCeti.Hyperboloid.tangent (HyperbolicSpace.origin : HyperbolicSpace n c).toHyperboloid := by
  rw [TauCeti.Hyperboloid.mem_tangent, HyperbolicSpace.coe_toHyperboloid_origin]; simp

private def hyperbolicOriginTangentEquiv {n : ℕ} {c : ℝ} (hc : c < 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      TangentAt (.hyperbolic hc (HyperbolicSpace.origin : HyperbolicSpace n c)) where
  toFun v := ⟨⟨(0, v), mem_tangent_hyperbolic_origin v⟩⟩
  invFun w := (w.val : ℝ × EuclideanSpace ℝ (Fin n)).2
  left_inv _ := rfl
  right_inv w := by
    apply HyperbolicTangent.ext; apply Subtype.ext
    have hm := (TauCeti.Hyperboloid.mem_tangent _ _).mp w.val.2
    rw [HyperbolicSpace.coe_toHyperboloid_origin] at hm
    exact Prod.ext (by simpa using hm) rfl
  map_add' _ _ := by apply HyperbolicTangent.ext; apply Subtype.ext; simp
  map_smul' _ _ := by apply HyperbolicTangent.ext; apply Subtype.ext; simp
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖(⟨⟨(0, v), mem_tangent_hyperbolic_origin v⟩⟩ :
      HyperbolicTangent (HyperbolicSpace.origin : HyperbolicSpace n c).toHyperboloid)‖ ^ 2 =
      ‖v‖ ^ 2
    rw [HyperbolicTangent.norm_sq_eq, TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; ring

/-- Explicit linear isometric equivalence
`EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] Space.TangentAt (origin n c)`, given by `sphereEquatorialLift`
(`0 < c`), the identity (`c = 0`), and `v ↦ (0, v)` (`c < 0`). -/
def originTangentEquiv (n : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentAt (origin n c) :=
  if h : 0 < c then (sphereNorthTangentEquiv h).trans (tangentCast (origin_of_pos (n := n) h).symm)
  else if h0 : c = 0 then
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).trans
      (tangentCast (origin_of_zero (n := n) h0).symm)
  else
    let hn : c < 0 := lt_of_le_of_ne (not_lt.mp h) h0
    (hyperbolicOriginTangentEquiv hn).trans (tangentCast (origin_of_neg (n := n) hn).symm)

/-- Evaluation of `originTangentEquiv` for positive curvature (`0 < c`). -/
theorem originTangentEquiv_apply_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((tangentCast (origin_of_pos (n := n) hc) (originTangentEquiv n c v)).1 :
      EuclideanSpace ℝ (Fin (n + 1))) = sphereEquatorialLift v := by
  have heq : originTangentEquiv n c =
      (sphereNorthTangentEquiv hc).trans (tangentCast (origin_of_pos (n := n) hc).symm) := by
    rw [originTangentEquiv, dite_eq_left hc]
  rw [heq, LinearIsometryEquiv.trans_apply, tangentCast_apply_tangentCast, tangentCast_self]; rfl

/-- Evaluation of `originTangentEquiv` for zero curvature (`c = 0`). -/
theorem originTangentEquiv_apply_of_zero {n : ℕ} {c : ℝ} (hc : c = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    tangentCast (origin_of_zero (n := n) hc) (originTangentEquiv n c v) = v := by
  have heq : originTangentEquiv n c =
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).trans
        (tangentCast (origin_of_zero (n := n) hc).symm) := by
    rw [originTangentEquiv, dite_eq_right hc.not_gt, dite_eq_left hc]
  rw [heq, LinearIsometryEquiv.trans_apply, tangentCast_apply_tangentCast, tangentCast_self]; rfl

/-- Evaluation of `originTangentEquiv` for negative curvature (`c < 0`). -/
theorem originTangentEquiv_apply_of_neg {n : ℕ} {c : ℝ} (hc : c < 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((tangentCast (origin_of_neg (n := n) hc) (originTangentEquiv n c v)).val :
      ℝ × EuclideanSpace ℝ (Fin n)) = (0, v) := by
  have heq : originTangentEquiv n c =
      (hyperbolicOriginTangentEquiv hc).trans (tangentCast (origin_of_neg (n := n) hc).symm) := by
    rw [originTangentEquiv, dite_eq_right hc.not_gt, dite_eq_right hc.ne]
  rw [heq, LinearIsometryEquiv.trans_apply, tangentCast_apply_tangentCast, tangentCast_self]; rfl

/-- Every tangent space `Space.TangentAt o` is linearly isometric to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_tangentEquiv {n : ℕ} {c : ℝ} (o : Space n c) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentAt o) := by
  cases o with
  | sphere hc p =>
      obtain ⟨e, he⟩ := SphereSpace.exists_isometry_to_northPole p
      have he_val : e (p.val : EuclideanSpace ℝ (Fin (n + 1))) =
          ((SphereSpace.northPole : SphereSpace n c).val : EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [← SphereSpace.coe_val_ofLinearIsometryEquiv e p, he]
      have horth_iff : ∀ w,
          w ∈ (Submodule.span ℝ {(p.val : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ ↔
          e w ∈ (Submodule.span ℝ {((SphereSpace.northPole : SphereSpace n c).val :
            EuclideanSpace ℝ (Fin (n + 1)))})ᗮ := fun w ↦ by
        simp only [Submodule.mem_orthogonal_singleton_iff_inner_left, ← he_val, e.inner_map_map]
      exact ⟨(sphereNorthTangentEquiv hc).trans
        { toFun := fun w ↦ ⟨e.symm w.1, (horth_iff _).mpr (by simpa using w.2)⟩
          invFun := fun w ↦ ⟨e w.1, (horth_iff _).mp w.2⟩
          left_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
          right_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
          map_add' := fun u v ↦ Subtype.ext (map_add e.symm u.1 v.1)
          map_smul' := fun r u ↦ Subtype.ext (map_smul e.symm r u.1)
          norm_map' := fun w ↦ e.symm.norm_map w.1 }⟩
  | euclidean _ _ => exact ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))⟩
  | hyperbolic hc p =>
      obtain ⟨L, hq, hL, hp⟩ := HyperbolicSpace.exists_isometry_to_origin p
      have hp_val : L (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
          ((HyperbolicSpace.origin : HyperbolicSpace n c).toHyperboloid :
            ℝ × EuclideanSpace ℝ (Fin n)) := by
        rw [← HyperbolicSpace.coe_toHyperboloid_ofLorentz L hq hL p, hp]
      have hbil : ∀ u v : ℝ × EuclideanSpace ℝ (Fin n),
          TauCeti.lorentzForm (L u) (L v) = TauCeti.lorentzForm u v := fun u v ↦
        TauCeti.Hyperboloid.lorentzForm_map_eq (L := L.toContinuousLinearMap) hq u v
      have htan_iff : ∀ w, w ∈ TauCeti.Hyperboloid.tangent p.toHyperboloid ↔
          L w ∈ TauCeti.Hyperboloid.tangent
            (HyperbolicSpace.origin : HyperbolicSpace n c).toHyperboloid := fun w ↦ by
        simp only [TauCeti.Hyperboloid.mem_tangent, ← hp_val]
        have h := hbil (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w
        rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply] at h; constructor <;> intro <;>
          linarith
      exact ⟨(hyperbolicOriginTangentEquiv hc).trans
        { toFun := fun w ↦ ⟨⟨L.symm (w.val : ℝ × EuclideanSpace ℝ (Fin n)),
            (htan_iff _).mpr (by simp)⟩⟩
          invFun := fun w ↦ ⟨⟨L (w.val : ℝ × EuclideanSpace ℝ (Fin n)), (htan_iff _).mp w.val.2⟩⟩
          left_inv := fun w ↦ HyperbolicTangent.ext <| Subtype.ext <| L.apply_symm_apply _
          right_inv := fun w ↦ HyperbolicTangent.ext <| Subtype.ext <| L.symm_apply_apply _
          map_add' := fun u v ↦ HyperbolicTangent.ext <| Subtype.ext <| map_add L.symm _ _
          map_smul' := fun r u ↦ HyperbolicTangent.ext <| Subtype.ext <| map_smul L.symm r _
          norm_map' := fun w ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            change ‖(⟨⟨L.symm (w.val : ℝ × EuclideanSpace ℝ (Fin n)), _⟩⟩ :
              HyperbolicTangent p.toHyperboloid)‖ ^ 2 =
              ‖(w : HyperbolicTangent
                (HyperbolicSpace.origin : HyperbolicSpace n c).toHyperboloid)‖ ^ 2
            rw [HyperbolicTangent.norm_sq_eq, HyperbolicTangent.norm_sq_eq, ← hbil,
              L.apply_symm_apply] }⟩

end TangentSpace

/-! ### 3. Geodesic Rays and Unified Laws of Cosines -/

section GeodesicRays

variable {n : ℕ} {c : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

private lemma sphere_geodesic_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : Metric.sphere (0 : V) 1) (u : ↥(Submodule.span ℝ {(p : V)})ᗮ)
    (hu : u ∈ Metric.sphere (0 : ↥(Submodule.span ℝ {(p : V)})ᗮ) 1) (θ : ℝ) :
    Real.cos θ • (p : V) + Real.sin θ • (u : V) ∈ Metric.sphere (0 : V) 1 := by
  have hp : ‖(p : V)‖ = 1 := norm_eq_of_mem_sphere p
  have hu_norm : ‖(u : V)‖ = 1 := by simpa using norm_eq_of_mem_sphere ⟨u, hu⟩
  have horth : ⟪(p : V), (u : V)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hp, hu_norm,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma lorentzForm_unit_of_mem_sphere {p : HyperbolicSpace n c}
    (u : Metric.sphere (0 : HyperbolicTangent p.toHyperboloid) 1) :
    TauCeti.lorentzForm (u.1.val : M) (u.1.val : M) = 1 := by
  rw [← HyperbolicTangent.norm_sq_eq u.1, norm_eq_of_mem_sphere u, one_pow]

/-- Unit-speed geodesic ray starting at `o : Space n c` in unit tangent direction
`u : Metric.sphere (0 : Space.TangentAt o) 1`, parametrized by arc-length `t : ℝ`. -/
def geodesicRay (o : Space n c) (u : Metric.sphere (0 : TangentAt o) 1) (t : ℝ) : Space n c :=
  match o with
  | .sphere hc p =>
      .sphere hc ⟨⟨Real.cos (Real.sqrt c * t) • (p.val : E₁) +
        Real.sin (Real.sqrt c * t) • ((u : TangentAt (.sphere hc p)).1 : E₁),
        sphere_geodesic_norm p.val u.1 u.2 (Real.sqrt c * t)⟩⟩
  | .euclidean hc p => .euclidean hc (p + t • (u : TangentAt (.euclidean hc p)))
  | .hyperbolic hc p =>
      let u' := HyperbolicTangent.cast (HyperbolicSpace.toHyperboloid_def p) u.1
      have hu' : TauCeti.lorentzForm (u'.val : M) (u'.val : M) = 1 := by
        simpa [u'] using lorentzForm_unit_of_mem_sphere u
      .hyperbolic hc ⟨HyperboloidSpace.geodesicLine p.val u'.val hu' (Real.sqrt (-c) * t)⟩

@[simp, grind =] theorem coe_val_geodesicRay_sphere (hc : 0 < c) (p : SphereSpace n c)
    (u : Metric.sphere (0 : TangentAt (.sphere hc p)) 1) (t : ℝ) :
    ((sphereEquiv hc (geodesicRay (.sphere hc p) u t)).val : E₁) =
      Real.cos (Real.sqrt c * t) • (p.val : E₁) +
        Real.sin (Real.sqrt c * t) • ((u : TangentAt (.sphere hc p)).1 : E₁) := by rfl

@[simp, grind =] theorem euclideanEquiv_geodesicRay (hc : c = 0) (p : E)
    (u : Metric.sphere (0 : TangentAt (.euclidean hc p)) 1) (t : ℝ) :
    euclideanEquiv hc (geodesicRay (.euclidean hc p) u t) =
      p + t • (u : TangentAt (.euclidean hc p)) := by rfl

@[simp, grind =] theorem coe_toHyperboloid_geodesicRay_hyperbolic (hc : c < 0)
    (p : HyperbolicSpace n c) (u : Metric.sphere (0 : TangentAt (.hyperbolic hc p)) 1) (t : ℝ) :
    ((hyperbolicEquiv hc (geodesicRay (.hyperbolic hc p) u t)).toHyperboloid : M) =
      Real.cosh (Real.sqrt (-c) * t) • (p.toHyperboloid : M) +
        Real.sinh (Real.sqrt (-c) * t) • ((u : TangentAt (.hyperbolic hc p)).val : M) := by
  rw [geodesicRay, hyperbolicEquiv_apply, HyperbolicSpace.toHyperboloid_def,
    HyperboloidSpace.val_geodesicLine, HyperbolicTangent.coe_cast,
    ← HyperbolicSpace.toHyperboloid_def]

/-- Evaluating `Space.geodesicRay o u` at `0` recovers `o`. -/
@[simp, grind =] theorem geodesicRay_zero (o : Space n c) (u : Metric.sphere (0 : TangentAt o) 1) :
    geodesicRay o u 0 = o := by
  cases o with
  | sphere hc p => apply (sphereEquiv hc).injective; apply SphereSpace.ext; apply Subtype.ext; simp
  | euclidean hc p => apply (euclideanEquiv hc).injective; simp
  | hyperbolic hc p =>
      apply (hyperbolicEquiv hc).injective; apply HyperbolicSpace.ext
      apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
        coe_toHyperboloid_geodesicRay_hyperbolic]; simp

/-- Along `Space.geodesicRay o u`, the distance from `o` equals `t` for `0 ≤ t` (and
`t ≤ π / √c` when `0 < c`). -/
theorem dist_geodesicRay_self (o : Space n c) (u : Metric.sphere (0 : TangentAt o) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (htc : 0 < c → t ≤ Real.pi / Real.sqrt c) :
    dist o (geodesicRay o u t) = t := by
  cases o with
  | sphere hc p =>
      have hs := Real.sqrt_pos.mpr hc
      have horth : ⟪(p.val : E₁), ((u : TangentAt (.sphere hc p)).1 : E₁)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.1.2
      rw [← (sphereEquiv hc).dist_eq, sphereEquiv_apply, SphereSpace.dist_eq_of_pos hc,
        coe_val_geodesicRay_sphere, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, p.norm_val, horth, one_pow, mul_one, mul_zero, add_zero,
        Real.arccos_cos (mul_nonneg hs.le ht0) ((le_div_iff₀' hs).mp (htc hc)),
        mul_div_cancel_left₀ _ hs.ne']
  | euclidean hc p =>
      rw [← (euclideanEquiv hc).dist_eq, euclideanEquiv_apply, euclideanEquiv_geodesicRay,
        dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0,
        norm_eq_of_mem_sphere u, mul_one]
  | hyperbolic hc p =>
      have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
      rw [← (hyperbolicEquiv hc).dist_eq, hyperbolicEquiv_apply, HyperbolicSpace.dist_eq_of_neg hc,
        div_eq_iff hs.ne', mul_comm t (Real.sqrt (-c))]
      have hpp : TauCeti.lorentzForm (p.toHyperboloid : M) (p.toHyperboloid : M) = -1 := by
        rw [HyperbolicSpace.toHyperboloid_def]
        exact HyperboloidSpace.lorentzForm_self_eq_neg_one p.val
      have hpu : TauCeti.lorentzForm (p.toHyperboloid : M) (u.1.val : M) = 0 :=
        TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ u.1.val.2
      refine Real.cosh_injOn dist_nonneg (mul_nonneg hs.le ht0) ?_
      rw [HyperboloidSpace.cosh_dist, ← HyperbolicSpace.toHyperboloid_def,
        ← HyperbolicSpace.toHyperboloid_def, coe_toHyperboloid_geodesicRay_hyperbolic,
        map_add, map_smul, map_smul, hpp, hpu]; ring

/-- **Euclidean law of cosines** along geodesic rays in `Space n c` (`c = 0`). -/
theorem dist_geodesicRay_eq_of_zero (hc : c = 0) (o : Space n c)
    (u₁ u₂ : Metric.sphere (0 : TangentAt o) 1) (t₁ t₂ : ℝ) :
    dist (geodesicRay o u₁ t₁) (geodesicRay o u₂ t₂) = Real.sqrt (t₁ ^ 2 + t₂ ^ 2 -
      2 * t₁ * t₂ *
        Real.cos (InnerProductGeometry.angle (u₁ : TangentAt o) (u₂ : TangentAt o))) := by
  obtain ⟨p, rfl⟩ := exists_euclidean hc o
  have h1 : ‖u₁.1‖ = 1 := norm_eq_of_mem_sphere u₁
  have h2 : ‖u₂.1‖ = 1 := norm_eq_of_mem_sphere u₂
  rw [← (euclideanEquiv hc).dist_eq, euclideanEquiv_geodesicRay, euclideanEquiv_geodesicRay,
    dist_eq_norm, add_sub_add_left_eq_sub, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h1, h2, mul_one, mul_one,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one h1 h2]; ring_nf

/-- **Spherical law of cosines** along geodesic rays in `Space n c` (`0 < c`). -/
theorem cos_sqrt_mul_dist_geodesicRay (hc : 0 < c) (o : Space n c)
    (u₁ u₂ : Metric.sphere (0 : TangentAt o) 1) (t₁ t₂ : ℝ) :
    Real.cos (Real.sqrt c * dist (geodesicRay o u₁ t₁) (geodesicRay o u₂ t₂)) =
      Real.cos (Real.sqrt c * t₁) * Real.cos (Real.sqrt c * t₂) +
        Real.sin (Real.sqrt c * t₁) * Real.sin (Real.sqrt c * t₂) *
          Real.cos (InnerProductGeometry.angle (u₁ : TangentAt o) (u₂ : TangentAt o)) := by
  obtain ⟨p, rfl⟩ := exists_sphere hc o
  have horth₁ : ⟪(u₁.1.1 : E₁), (p.val : E₁)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp u₁.1.2
  have horth₂ : ⟪(p.val : E₁), (u₂.1.1 : E₁)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u₂.1.2
  have hin : ⟪(u₁.1.1 : E₁), (u₂.1.1 : E₁)⟫ = Real.cos (InnerProductGeometry.angle u₁.1 u₂.1) := by
    rw [← Submodule.coe_inner, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u₁) (norm_eq_of_mem_sphere u₂)]
  rw [← (sphereEquiv hc).dist_eq, SphereSpace.cos_sqrt_mul_dist hc,
    coe_val_geodesicRay_sphere, coe_val_geodesicRay_sphere]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, p.norm_val, horth₁, horth₂, hin, one_pow]; ring

/-- **Hyperbolic law of cosines** along geodesic rays in `Space n c` (`c < 0`). -/
theorem cosh_sqrt_neg_mul_dist_geodesicRay (hc : c < 0) (o : Space n c)
    (u₁ u₂ : Metric.sphere (0 : TangentAt o) 1) (t₁ t₂ : ℝ) :
    Real.cosh (Real.sqrt (-c) * dist (geodesicRay o u₁ t₁) (geodesicRay o u₂ t₂)) =
      Real.cosh (Real.sqrt (-c) * t₁) * Real.cosh (Real.sqrt (-c) * t₂) -
        Real.sinh (Real.sqrt (-c) * t₁) * Real.sinh (Real.sqrt (-c) * t₂) *
          Real.cos (InnerProductGeometry.angle (u₁ : TangentAt o) (u₂ : TangentAt o)) := by
  obtain ⟨p, rfl⟩ := exists_hyperbolic hc o
  have hp1 : TauCeti.lorentzForm (p.toHyperboloid : M) (u₁.1.val : M) = 0 :=
    TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ u₁.1.val.2
  have hp2 : TauCeti.lorentzForm (p.toHyperboloid : M) (u₂.1.val : M) = 0 :=
    TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ u₂.1.val.2
  have hpp : TauCeti.lorentzForm (p.toHyperboloid : M) (p.toHyperboloid : M) = -1 := by
    rw [HyperbolicSpace.toHyperboloid_def]
    exact HyperboloidSpace.lorentzForm_self_eq_neg_one p.val
  have hin : TauCeti.lorentzForm (u₁.1.val : M) (u₂.1.val : M) =
      Real.cos (InnerProductGeometry.angle u₁.1 u₂.1) := by
    rw [← HyperbolicTangent.inner_def]
    exact InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u₁) (norm_eq_of_mem_sphere u₂)
  rw [← (hyperbolicEquiv hc).dist_eq, HyperbolicSpace.cosh_sqrt_neg_mul_dist hc,
    coe_toHyperboloid_geodesicRay_hyperbolic, coe_toHyperboloid_geodesicRay_hyperbolic]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpp, hp1, hp2,
    TauCeti.lorentzForm_comm _ (p.toHyperboloid : M), hin]; ring

end GeodesicRays

/-! ### 4. Intrinsic Vertex Angles and Inverse Unit-Direction Map -/

section AnglesAndUnitDir

variable {n : ℕ} {c : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

/-- The intrinsic vertex angle at `o : Space n c` between `p` and `q`, given by
`InnerProductGeometry.sphericalAngle` (`0 < c`), `EuclideanGeometry.angle` (`c = 0`), and
`TauCeti.Hyperboloid.hyperboloidAngle` (`c < 0`). -/
def angle (o p q : Space n c) : ℝ :=
  match o, p, q with
  | .sphere _ o', .sphere _ p', .sphere _ q' =>
      InnerProductGeometry.sphericalAngle p'.val o'.val q'.val
  | .euclidean _ o', .euclidean _ p', .euclidean _ q' => EuclideanGeometry.angle p' o' q'
  | .hyperbolic _ o', .hyperbolic _ p', .hyperbolic _ q' =>
      TauCeti.Hyperboloid.hyperboloidAngle o'.toHyperboloid p'.toHyperboloid q'.toHyperboloid
  | _, _, _ => 0

private lemma angle_eq_sphere (hc : 0 < c) (o p q : Space n c) :
    angle o p q = InnerProductGeometry.sphericalAngle
      (sphereEquiv hc p).val (sphereEquiv hc o).val (sphereEquiv hc q).val := by
  obtain ⟨o', rfl⟩ := exists_sphere hc o; obtain ⟨p', rfl⟩ := exists_sphere hc p
  obtain ⟨q', rfl⟩ := exists_sphere hc q; rfl
private lemma angle_eq_euclidean (hc : c = 0) (o p q : Space n c) :
    angle o p q = EuclideanGeometry.angle
      (euclideanEquiv hc p) (euclideanEquiv hc o) (euclideanEquiv hc q) := by
  obtain ⟨o', rfl⟩ := exists_euclidean hc o; obtain ⟨p', rfl⟩ := exists_euclidean hc p
  obtain ⟨q', rfl⟩ := exists_euclidean hc q; rfl
private lemma angle_eq_hyperbolic (hc : c < 0) (o p q : Space n c) :
    angle o p q = TauCeti.Hyperboloid.hyperboloidAngle (hyperbolicEquiv hc o).toHyperboloid
      (hyperbolicEquiv hc p).toHyperboloid (hyperbolicEquiv hc q).toHyperboloid := by
  obtain ⟨o', rfl⟩ := exists_hyperbolic hc o; obtain ⟨p', rfl⟩ := exists_hyperbolic hc p
  obtain ⟨q', rfl⟩ := exists_hyperbolic hc q; rfl

/-- Nonnegativity of `Space.angle`. -/
theorem angle_nonneg (o p q : Space n c) : 0 ≤ angle o p q := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [angle_eq_hyperbolic hc]; exact TauCeti.Hyperboloid.hyperboloidAngle_nonneg _ _ _
  · rw [angle_eq_euclidean rfl]; exact EuclideanGeometry.angle_nonneg _ _ _
  · rw [angle_eq_sphere hc]; exact InnerProductGeometry.angle_nonneg _ _

/-- Upper bound `Space.angle o p q ≤ π`. -/
theorem angle_le_pi (o p q : Space n c) : angle o p q ≤ Real.pi := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [angle_eq_hyperbolic hc]; exact TauCeti.Hyperboloid.hyperboloidAngle_le_pi _ _ _
  · rw [angle_eq_euclidean rfl]; exact EuclideanGeometry.angle_le_pi _ _ _
  · rw [angle_eq_sphere hc]; exact InnerProductGeometry.angle_le_pi _ _

/-- Symmetry of `Space.angle` in its outer arguments. -/
theorem angle_comm (o p q : Space n c) : angle o p q = angle o q p := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [angle_eq_hyperbolic hc, angle_eq_hyperbolic hc]
    exact TauCeti.Hyperboloid.hyperboloidAngle_comm _ _ _
  · rw [angle_eq_euclidean rfl, angle_eq_euclidean rfl]; exact EuclideanGeometry.angle_comm _ _ _
  · rw [angle_eq_sphere hc, angle_eq_sphere hc]
    exact InnerProductGeometry.sphericalAngle_comm _ _ _

@[simp, grind =] theorem angle_self_left (o q : Space n c) : angle o o q = Real.pi / 2 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [angle_eq_hyperbolic hc]; exact TauCeti.Hyperboloid.hyperboloidAngle_self_left _ _
  · rw [angle_eq_euclidean rfl]; exact EuclideanGeometry.angle_self_left _ _
  · rw [angle_eq_sphere hc]; exact InnerProductGeometry.sphericalAngle_self_left _ _

@[simp, grind =] theorem angle_self_right (o p : Space n c) : angle o p o = Real.pi / 2 := by
  rw [angle_comm, angle_self_left]

/-- Intrinsic vertex angle between two geodesic rays issuing from `o` equals the tangent inner
product angle `InnerProductGeometry.angle u₁.1 u₂.1` for `0 < t₁, t₂` (and `< π / √c` when
`0 < c`). -/
theorem angle_geodesicRay (o : Space n c) (u₁ u₂ : Metric.sphere (0 : TangentAt o) 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₁c : 0 < c → t₁ < Real.pi / Real.sqrt c)
    (ht₂c : 0 < c → t₂ < Real.pi / Real.sqrt c) :
    angle o (geodesicRay o u₁ t₁) (geodesicRay o u₂ t₂) =
      InnerProductGeometry.angle (u₁ : TangentAt o) (u₂ : TangentAt o) := by
  cases o with
  | sphere hc p =>
      have hs := Real.sqrt_pos.mpr hc
      have hsin₁ := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht₁) ((lt_div_iff₀' hs).mp (ht₁c hc))
      have hsin₂ := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht₂) ((lt_div_iff₀' hs).mp (ht₂c hc))
      have hproj : ∀ (u : Metric.sphere (0 : TangentAt (.sphere hc p)) 1) (t : ℝ),
          ((sphereEquiv hc (geodesicRay (.sphere hc p) u t)).val : E₁) -
            ⟪(p.val : E₁), ((sphereEquiv hc (geodesicRay (.sphere hc p) u t)).val : E₁)⟫ •
              (p.val : E₁) = Real.sin (Real.sqrt c * t) • (u.1.1 : E₁) := fun u t ↦ by
        have horth : ⟪(p.val : E₁), (u.1.1 : E₁)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.1.2
        rw [coe_val_geodesicRay_sphere, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, p.norm_val, horth, one_pow,
          mul_one, mul_zero, add_zero]; abel
      rw [angle_eq_sphere hc, sphereEquiv_apply, InnerProductGeometry.sphericalAngle_def,
        hproj u₁ t₁, hproj u₂ t₂, InnerProductGeometry.angle_smul_left_of_pos _ _ hsin₁,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hsin₂]
      exact Submodule.angle_coe _ _
  | euclidean hc p =>
      rw [angle_eq_euclidean hc, euclideanEquiv_apply, euclideanEquiv_geodesicRay,
        euclideanEquiv_geodesicRay, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        add_sub_cancel_left, add_sub_cancel_left,
        InnerProductGeometry.angle_smul_left_of_pos _ _ ht₁,
        InnerProductGeometry.angle_smul_right_of_pos _ _ ht₂]
  | hyperbolic hc p =>
      have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
      have hsh₁ := Real.sinh_pos_iff.mpr (mul_pos hs ht₁)
      have hsh₂ := Real.sinh_pos_iff.mpr (mul_pos hs ht₂)
      let q₁ := (hyperbolicEquiv hc (geodesicRay (.hyperbolic hc p) u₁ t₁)).toHyperboloid
      let q₂ := (hyperbolicEquiv hc (geodesicRay (.hyperbolic hc p) u₂ t₂)).toHyperboloid
      have hd : ∀ (u : Metric.sphere (0 : TangentAt (.hyperbolic hc p)) 1) (t : ℝ), 0 < t →
          TauCeti.Hyperboloid.hyperboloidDist p.toHyperboloid
            (hyperbolicEquiv hc (geodesicRay (.hyperbolic hc p) u t)).toHyperboloid =
            Real.sqrt (-c) * t := fun u t ht ↦ by
        have h := dist_geodesicRay_self (.hyperbolic hc p) u ht.le (fun h ↦ absurd h hc.not_gt)
        rw [← (hyperbolicEquiv hc).dist_eq, hyperbolicEquiv_apply,
          HyperbolicSpace.dist_eq_of_neg hc, div_eq_iff hs.ne'] at h
        rw [HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.toHyperboloid_def,
          ← HyperboloidSpace.dist_eq]; linarith
      have htp : ∀ (u : Metric.sphere (0 : TangentAt (.hyperbolic hc p)) 1) (t : ℝ),
          TauCeti.Hyperboloid.tangentProjection p.toHyperboloid
            ((hyperbolicEquiv hc (geodesicRay (.hyperbolic hc p) u t)).toHyperboloid : M) =
          Real.sinh (Real.sqrt (-c) * t) • u.1.val := fun u t ↦ Subtype.ext <| by
        rw [coe_toHyperboloid_geodesicRay_hyperbolic, map_add, map_smul, map_smul,
          Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          TauCeti.Hyperboloid.tangentProjection_self, TauCeti.Hyperboloid.tangentProjection_coe,
          Submodule.coe_zero, smul_zero, zero_add]; rfl
      have hcos : TauCeti.Hyperboloid.hyperboloidCosAngle p.toHyperboloid q₁ q₂ =
          Real.cos (InnerProductGeometry.angle u₁.1 u₂.1) := by
        rw [TauCeti.Hyperboloid.hyperboloidCosAngle_def, hd u₁ t₁ ht₁, hd u₂ t₂ ht₂]
        dsimp only [q₁, q₂]
        simp only [htp, Submodule.coe_smul_of_tower, map_smul, smul_apply, smul_eq_mul,
          ← HyperbolicTangent.inner_def, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
            (norm_eq_of_mem_sphere u₁) (norm_eq_of_mem_sphere u₂)]
        field_simp [hsh₁.ne', hsh₂.ne']
      rw [angle_eq_hyperbolic hc, hyperbolicEquiv_apply, TauCeti.Hyperboloid.hyperboloidAngle_def]
      change Real.arccos (TauCeti.Hyperboloid.hyperboloidCosAngle p.toHyperboloid q₁ q₂) = _
      rw [hcos, Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)]

/-- Cosine of the intrinsic vertex angle between two geodesic rays equals the tangent inner
product `⟪u₁.1, u₂.1⟫`. -/
theorem cos_angle_geodesicRay (o : Space n c) (u₁ u₂ : Metric.sphere (0 : TangentAt o) 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₁c : 0 < c → t₁ < Real.pi / Real.sqrt c)
    (ht₂c : 0 < c → t₂ < Real.pi / Real.sqrt c) :
    Real.cos (angle o (geodesicRay o u₁ t₁) (geodesicRay o u₂ t₂)) =
      ⟪(u₁ : TangentAt o), (u₂ : TangentAt o)⟫ := by
  rw [angle_geodesicRay o u₁ u₂ ht₁ ht₂ ht₁c ht₂c,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      (norm_eq_of_mem_sphere u₁) (norm_eq_of_mem_sphere u₂)]

private lemma mem_orth_of_sphere_proj (o p : SphereSpace n c) :
    (p.val : E₁) - ⟪(o.val : E₁), (p.val : E₁)⟫ • (o.val : E₁) ∈
      (Submodule.span ℝ {(o.val : E₁)})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, o.norm_val, one_pow, mul_one, real_inner_comm, sub_self]

/-- Inverse logarithmic unit direction from `o : Space n c` to `p : Space n c` in
`Space.TangentAt o` (totalized to `0` at `p = o` and at antipodal points on the sphere). -/
def unitDir (o p : Space n c) : TangentAt o :=
  match o, p with
  | .sphere _hc o', .sphere _ p' =>
      (Real.sin (Real.sqrt c * dist o' p'))⁻¹ •
        ⟨(p'.val : E₁) - ⟪(o'.val : E₁), (p'.val : E₁)⟫ • (o'.val : E₁),
          mem_orth_of_sphere_proj o' p'⟩
  | .euclidean _ o', .euclidean _ p' => (dist o' p')⁻¹ • (p' - o')
  | .hyperbolic _hc o', .hyperbolic _ p' =>
      (Real.sinh (Real.sqrt (-c) * dist o' p'))⁻¹ •
        ⟨TauCeti.Hyperboloid.tangentProjection o'.toHyperboloid p'.toHyperboloid⟩
  | _, _ => 0

@[simp, grind =] theorem unitDir_self (o : Space n c) : unitDir o o = 0 := by
  cases o <;> simp [unitDir]

/-- `Space.unitDir` vanishes at antipodal points on the sphere. -/
theorem unitDir_sphere_neg (hc₁ hc₂ : 0 < c) (o : SphereSpace n c) :
    unitDir (.sphere hc₁ o) (.sphere hc₂ (-o)) = 0 := by
  have hin : ⟪(o.val : E₁), ((-o).val : E₁)⟫ = -1 := by
    rw [SphereSpace.coe_val_neg, inner_neg_right, real_inner_self_eq_norm_sq, o.norm_val, one_pow]
  have hsin : Real.sin (Real.sqrt c * dist o (-o)) = 0 := by
    rw [SphereSpace.dist_eq_of_pos hc₁, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hc₁).ne',
      hin, Real.arccos_neg_one, Real.sin_pi]
  simp [unitDir, hsin]

private lemma norm_sphere_proj_eq_sin {c : ℝ} (hc : 0 < c) (o p : SphereSpace n c) :
    ‖(p.val : E₁) - ⟪(o.val : E₁), (p.val : E₁)⟫ • (o.val : E₁)‖ =
      Real.sin (Real.sqrt c * dist o p) := by
  have hs := Real.sqrt_pos.mpr hc
  have hθpi : Real.sqrt c * dist o p ≤ Real.pi :=
    (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc o p) hs.le).trans_eq
      (mul_div_cancel₀ _ hs.ne')
  refine (sq_eq_sq₀ (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs.le dist_nonneg) hθpi)).mp ?_
  have h1 : ⟪(p.val : E₁), (o.val : E₁)⟫ = Real.cos (Real.sqrt c * dist o p) := by
    rw [real_inner_comm, SphereSpace.cos_sqrt_mul_dist hc]
  have h2 : ⟪(o.val : E₁), (p.val : E₁)⟫ = Real.cos (Real.sqrt c * dist o p) :=
    (SphereSpace.cos_sqrt_mul_dist hc o p).symm
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, p.norm_val, o.norm_val, mul_one, sq_abs,
    real_inner_smul_right, h1, h2]
  linarith [Real.sin_sq_add_cos_sq (Real.sqrt c * dist o p)]

private lemma norm_hyperbolic_proj_eq_sinh {c : ℝ} (hc : c < 0) (o p : HyperbolicSpace n c) :
    ‖(⟨TauCeti.Hyperboloid.tangentProjection o.toHyperboloid p.toHyperboloid⟩ :
        HyperbolicTangent o.toHyperboloid)‖ =
      Real.sinh (Real.sqrt (-c) * dist o p) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le dist_nonneg))).mp ?_
  rw [HyperbolicTangent.norm_sq_eq,
    TauCeti.Hyperboloid.lorentzForm_tangentProjection_self_eq_sinh_sq,
    HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.toHyperboloid_def,
    ← HyperboloidSpace.dist_eq, HyperbolicSpace.dist_eq_of_neg hc,
    mul_div_cancel₀ _ hs.ne']

/-- `Space.unitDir o p` is a unit vector whenever `p ≠ o` and (for `0 < c`) `dist o p < π / √c`. -/
theorem norm_unitDir {o p : Space n c} (hp : p ≠ o)
    (hpc : 0 < c → dist o p < Real.pi / Real.sqrt c) : ‖unitDir o p‖ = 1 := by
  cases o with
  | sphere hc o' =>
      obtain ⟨p', rfl⟩ := exists_sphere hc p
      have hs := Real.sqrt_pos.mpr hc
      have hdp : 0 < dist o' p' := dist_pos.mpr (fun h ↦ hp (by subst h; rfl))
      have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hdp) ((lt_div_iff₀' hs).mp (hpc hc))
      have hnorm : ‖(⟨(p'.val : E₁) - ⟪(o'.val : E₁), (p'.val : E₁)⟫ • (o'.val : E₁),
          mem_orth_of_sphere_proj o' p'⟩ : TangentAt (.sphere hc o'))‖ =
          Real.sin (Real.sqrt c * dist o' p') := norm_sphere_proj_eq_sin hc o' p'
      rw [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), hnorm,
        inv_mul_cancel₀ hsin.ne']
  | euclidean hc o' =>
      obtain ⟨p', rfl⟩ := exists_euclidean hc p
      have hdp : 0 < dist o' p' := dist_pos.mpr (fun h ↦ hp (by subst h; rfl))
      rw [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdp.le), ← dist_eq_norm,
        dist_comm p' o', inv_mul_cancel₀ hdp.ne']
  | hyperbolic hc o' =>
      obtain ⟨p', rfl⟩ := exists_hyperbolic hc p
      have hdp : 0 < dist o' p' := dist_pos.mpr (fun h ↦ hp (by subst h; rfl))
      have hsh := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hc)) hdp)
      rw [unitDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsh.le),
        norm_hyperbolic_proj_eq_sinh hc o' p', inv_mul_cancel₀ hsh.ne']

/-- Travelling distance `dist o p` along `Space.geodesicRay o` in direction `unitDir o p` recovers
`p` whenever `p ≠ o` and (for `0 < c`) `dist o p < π / √c`. -/
theorem geodesicRay_unitDir_dist {o p : Space n c} (hp : p ≠ o)
    (hpc : 0 < c → dist o p < Real.pi / Real.sqrt c) :
    geodesicRay o ⟨unitDir o p, mem_sphere_zero_iff_norm.mpr (norm_unitDir hp hpc)⟩
      (dist o p) = p := by
  cases o with
  | sphere hc o' =>
      obtain ⟨p', rfl⟩ := exists_sphere hc p
      have hs := Real.sqrt_pos.mpr hc
      have hdp : 0 < dist o' p' := dist_pos.mpr (fun h ↦ hp (by subst h; rfl))
      have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hdp) ((lt_div_iff₀' hs).mp (hpc hc))
      apply (sphereEquiv hc).injective; apply SphereSpace.ext; apply Subtype.ext
      rw [coe_val_geodesicRay_sphere, dist_sphere, sphereEquiv_apply,
        SphereSpace.cos_sqrt_mul_dist hc o' p']
      dsimp only [unitDir]
      rw [Submodule.coe_smul_of_tower, smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; module
  | euclidean hc o' =>
      obtain ⟨p', rfl⟩ := exists_euclidean hc p
      have hdp : 0 < dist o' p' := dist_pos.mpr (fun h ↦ hp (by subst h; rfl))
      apply (euclideanEquiv hc).injective
      rw [euclideanEquiv_geodesicRay, dist_euclidean, euclideanEquiv_apply]
      dsimp only [unitDir]; rw [smul_smul, mul_inv_cancel₀ hdp.ne', one_smul, add_sub_cancel]
  | hyperbolic hc o' =>
      obtain ⟨p', rfl⟩ := exists_hyperbolic hc p
      have hdp : 0 < dist o' p' := dist_pos.mpr (fun h ↦ hp (by subst h; rfl))
      have hsh := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hc)) hdp)
      apply (hyperbolicEquiv hc).injective; apply HyperbolicSpace.ext
      apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
        coe_toHyperboloid_geodesicRay_hyperbolic, dist_hyperbolic, hyperbolicEquiv_apply,
        HyperbolicSpace.cosh_sqrt_neg_mul_dist hc o' p']
      dsimp only [unitDir]
      rw [HyperbolicTangent.val_smul, Submodule.coe_smul_of_tower, smul_smul,
        mul_inv_cancel₀ hsh.ne', one_smul, TauCeti.Hyperboloid.coe_tangentProjection, neg_smul]
      abel

/-- Cosine of `Space.angle o p q` unconditionally equals `⟪unitDir o p, unitDir o q⟫`. -/
theorem cos_angle_eq_inner_unitDir (o p q : Space n c) :
    Real.cos (angle o p q) = ⟪unitDir o p, unitDir o q⟫ := by
  cases o with
  | sphere hc o' =>
      obtain ⟨p', rfl⟩ := exists_sphere hc p; obtain ⟨q', rfl⟩ := exists_sphere hc q
      rw [angle_eq_sphere hc, sphereEquiv_apply, sphereEquiv_apply, sphereEquiv_apply,
        InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.cos_angle,
        norm_sphere_proj_eq_sin hc o' p', norm_sphere_proj_eq_sin hc o' q']
      dsimp only [unitDir]; rw [real_inner_smul_left, real_inner_smul_right, Submodule.coe_inner]
      ring
  | euclidean hc o' =>
      obtain ⟨p', rfl⟩ := exists_euclidean hc p; obtain ⟨q', rfl⟩ := exists_euclidean hc q
      rw [angle_eq_euclidean hc, euclideanEquiv_apply, euclideanEquiv_apply, euclideanEquiv_apply,
        EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub]
      dsimp only [unitDir]
      rw [real_inner_smul_left, real_inner_smul_right, ← dist_eq_norm, ← dist_eq_norm,
        dist_comm p' o', dist_comm q' o']; ring
  | hyperbolic hc o' =>
      obtain ⟨p', rfl⟩ := exists_hyperbolic hc p; obtain ⟨q', rfl⟩ := exists_hyperbolic hc q
      have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
      rw [angle_eq_hyperbolic hc, hyperbolicEquiv_apply, hyperbolicEquiv_apply,
        hyperbolicEquiv_apply, TauCeti.Hyperboloid.cos_hyperboloidAngle,
        TauCeti.Hyperboloid.hyperboloidCosAngle_def]
      dsimp only [unitDir]
      rw [real_inner_smul_left, real_inner_smul_right, HyperbolicTangent.inner_def]
      simp_rw [HyperbolicSpace.toHyperboloid_def, ← HyperboloidSpace.dist_eq,
        HyperbolicSpace.dist_eq_of_neg hc, mul_div_cancel₀ _ hs.ne']; ring

/-- `Space.unitDir o` inverts `Space.geodesicRay o` on `(0, ∞)` (bounded above by `π / √c` when
`0 < c`). -/
theorem unitDir_geodesicRay (o : Space n c) (u : Metric.sphere (0 : TangentAt o) 1)
    {t : ℝ} (ht0 : 0 < t) (htc : 0 < c → t < Real.pi / Real.sqrt c) :
    unitDir o (geodesicRay o u t) = u.1 := by
  have hd : dist o (geodesicRay o u t) = t := dist_geodesicRay_self o u ht0.le fun h ↦ (htc h).le
  cases o with
  | sphere hc o' =>
      have hs := Real.sqrt_pos.mpr hc
      have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht0) ((lt_div_iff₀' hs).mp (htc hc))
      have horth : ⟪(o'.val : E₁), (u.1.1 : E₁)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.1.2
      have hd' : dist o' (sphereEquiv hc (geodesicRay (.sphere hc o') u t)) = t := by
        simpa [← (sphereEquiv hc).dist_eq] using hd
      apply Subtype.ext; dsimp only [geodesicRay, unitDir]
      change (Real.sin (Real.sqrt c * dist o'
          (sphereEquiv hc (geodesicRay (.sphere hc o') u t))))⁻¹ •
        (((sphereEquiv hc (geodesicRay (.sphere hc o') u t)).val : E₁) -
          ⟪(o'.val : E₁), ((sphereEquiv hc (geodesicRay (.sphere hc o') u t)).val : E₁)⟫ •
            (o'.val : E₁)) = u.1.1
      rw [hd', coe_val_geodesicRay_sphere, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, o'.norm_val, horth, one_pow,
        mul_one, mul_zero, add_zero, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsin.ne',
        one_smul]
  | euclidean hc o' =>
      dsimp only [geodesicRay, unitDir]
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
        norm_eq_of_mem_sphere u, mul_one, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  | hyperbolic hc o' =>
      have hsh := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hc)) ht0)
      have hd' : dist o' (hyperbolicEquiv hc (geodesicRay (.hyperbolic hc o') u t)) = t := by
        simpa [← (hyperbolicEquiv hc).dist_eq] using hd
      have hself : TauCeti.Hyperboloid.tangentProjection o'.toHyperboloid (o'.toHyperboloid : M) =
          0 := TauCeti.Hyperboloid.tangentProjection_self o'.toHyperboloid
      apply HyperbolicTangent.ext; apply Subtype.ext; dsimp only [unitDir]
      change (Real.sinh (Real.sqrt (-c) *
          dist o' (hyperbolicEquiv hc (geodesicRay (.hyperbolic hc o') u t))))⁻¹ •
          (TauCeti.Hyperboloid.tangentProjection o'.toHyperboloid
            ((hyperbolicEquiv hc (geodesicRay (.hyperbolic hc o') u t)).toHyperboloid : M) : M) =
        (u.1.val : M)
      rw [hd', coe_toHyperboloid_geodesicRay_hyperbolic, map_add, map_smul, map_smul,
        Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, hself,
        TauCeti.Hyperboloid.tangentProjection_coe, Submodule.coe_zero, smul_zero, zero_add,
        smul_smul, inv_mul_cancel₀ hsh.ne', one_smul]

end AnglesAndUnitDir

/-! ### 5. Geodesic Segments, Geodesic Convexity, and Convex Hulls -/

section GeodesicConvexity

variable {n : ℕ} {c : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "E₁" => EuclideanSpace ℝ (Fin (n + 1))
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

/-- The shortest geodesic segment joining `p` and `q` in `Space n c`, matching
`sphereGeodesicSegment` (`0 < c`), `segment ℝ p q` (`c = 0`), and
`hyperbolicGeodesicSegment` (`c < 0`). -/
def geodesicSegment (p q : Space n c) : Set (Space n c) :=
  match p, q with
  | .sphere hc p', .sphere _ q' => {z | ∃ z' ∈ sphereGeodesicSegment p' q', z = .sphere hc z'}
  | .euclidean hc p', .euclidean _ q' => {z | ∃ z' ∈ segment ℝ p' q', z = .euclidean hc z'}
  | .hyperbolic hc p', .hyperbolic _ q' =>
      {z | ∃ z' ∈ hyperbolicGeodesicSegment p' q', z = .hyperbolic hc z'}
  | _, _ => ∅

private lemma sphere_mem_geodesicSegment_iff (hc : 0 < c) (p q z : Space n c) :
    z ∈ geodesicSegment p q ↔
      sphereEquiv hc z ∈ sphereGeodesicSegment (sphereEquiv hc p) (sphereEquiv hc q) := by
  obtain ⟨p', rfl⟩ := exists_sphere hc p; obtain ⟨q', rfl⟩ := exists_sphere hc q
  obtain ⟨z', rfl⟩ := exists_sphere hc z; simp [geodesicSegment]
private lemma euclidean_mem_geodesicSegment_iff (hc : c = 0) (p q z : Space n c) :
    z ∈ geodesicSegment p q ↔
      euclideanEquiv hc z ∈ segment ℝ (euclideanEquiv hc p) (euclideanEquiv hc q) := by
  obtain ⟨p', rfl⟩ := exists_euclidean hc p; obtain ⟨q', rfl⟩ := exists_euclidean hc q
  obtain ⟨z', rfl⟩ := exists_euclidean hc z; simp [geodesicSegment]
private lemma hyperbolic_mem_geodesicSegment_iff (hc : c < 0) (p q z : Space n c) :
    z ∈ geodesicSegment p q ↔ hyperbolicEquiv hc z ∈
      hyperbolicGeodesicSegment (hyperbolicEquiv hc p) (hyperbolicEquiv hc q) := by
  obtain ⟨p', rfl⟩ := exists_hyperbolic hc p; obtain ⟨q', rfl⟩ := exists_hyperbolic hc q
  obtain ⟨z', rfl⟩ := exists_hyperbolic hc z; simp [geodesicSegment]

/-- Left endpoint membership `p ∈ geodesicSegment p q`. -/
theorem left_mem_geodesicSegment (p q : Space n c) : p ∈ geodesicSegment p q := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [hyperbolic_mem_geodesicSegment_iff hc, mem_hyperbolicGeodesicSegment]
    exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  · rw [euclidean_mem_geodesicSegment_iff rfl]; exact left_mem_segment ℝ _ _
  · rw [sphere_mem_geodesicSegment_iff hc, mem_sphereGeodesicSegment]
    exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩

/-- Right endpoint membership `q ∈ geodesicSegment p q`. -/
theorem right_mem_geodesicSegment (p q : Space n c) : q ∈ geodesicSegment p q := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [hyperbolic_mem_geodesicSegment_iff hc, mem_hyperbolicGeodesicSegment]
    exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  · rw [euclidean_mem_geodesicSegment_iff rfl]; exact right_mem_segment ℝ _ _
  · rw [sphere_mem_geodesicSegment_iff hc, mem_sphereGeodesicSegment]
    exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩

/-- Symmetry `geodesicSegment p q = geodesicSegment q p`. -/
theorem geodesicSegment_comm (p q : Space n c) : geodesicSegment p q = geodesicSegment q p := by
  ext z
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp only [hyperbolic_mem_geodesicSegment_iff hc, mem_hyperbolicGeodesicSegment]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.trans (add_comm _ _)⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.trans (add_comm _ _)⟩⟩
  · simp only [euclidean_mem_geodesicSegment_iff rfl, segment_symm]
  · simp only [sphere_mem_geodesicSegment_iff hc, mem_sphereGeodesicSegment]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.trans (add_comm _ _)⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.trans (add_comm _ _)⟩⟩

/-- A subset `K : Set (Space n c)` is geodesically convex if it contains `geodesicSegment p q`
for all `p, q ∈ K`. -/
def IsGeodesicConvex (K : Set (Space n c)) : Prop := ∀ p ∈ K, ∀ q ∈ K, geodesicSegment p q ⊆ K

@[grind =] theorem isGeodesicConvex_iff {K : Set (Space n c)} :
    IsGeodesicConvex K ↔ ∀ p ∈ K, ∀ q ∈ K, geodesicSegment p q ⊆ K := Iff.rfl

/-- Geodesic convexity in `Space n c` (`0 < c`) matches `IsSphereConvex` via `sphereEquiv`. -/
theorem isGeodesicConvex_iff_isSphereConvex (hc : 0 < c) {K : Set (Space n c)} :
    IsGeodesicConvex K ↔ IsSphereConvex (sphereEquiv hc '' K) := by
  rw [isGeodesicConvex_iff, isSphereConvex_iff]
  refine ⟨fun h x hx y hy z hz ↦ ?_, fun h p hp q hq z hz ↦ ?_⟩
  · rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
    exact ⟨(sphereEquiv hc).symm z,
      h p hp q hq ((sphere_mem_geodesicSegment_iff hc p q _).mpr (by simpa using hz)),
      (sphereEquiv hc).apply_symm_apply z⟩
  · rcases h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
      ((sphere_mem_geodesicSegment_iff hc p q z).mp hz) with ⟨w, hw, hwe⟩
    rwa [← (sphereEquiv hc).injective hwe]

/-- Geodesic convexity in `Space n c` (`c = 0`) matches Euclidean `Convex ℝ` via
`euclideanEquiv`. -/
theorem isGeodesicConvex_iff_convex_euclidean (hc : c = 0) {K : Set (Space n c)} :
    IsGeodesicConvex K ↔ Convex ℝ (euclideanEquiv hc '' K) := by
  rw [isGeodesicConvex_iff, convex_iff_segment_subset]
  refine ⟨fun h x hx y hy z hz ↦ ?_, fun h p hp q hq z hz ↦ ?_⟩
  · rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
    exact ⟨(euclideanEquiv hc).symm z,
      h p hp q hq ((euclidean_mem_geodesicSegment_iff hc p q _).mpr (by simpa using hz)),
      (euclideanEquiv hc).apply_symm_apply z⟩
  · rcases h (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      ((euclidean_mem_geodesicSegment_iff hc p q z).mp hz) with ⟨w, hw, hwe⟩
    rwa [← (euclideanEquiv hc).injective hwe]

/-- Geodesic convexity in `Space n c` (`c < 0`) matches `IsHyperbolicConvex` via
`hyperbolicEquiv`. -/
theorem isGeodesicConvex_iff_isHyperbolicConvex (hc : c < 0) {K : Set (Space n c)} :
    IsGeodesicConvex K ↔ IsHyperbolicConvex (hyperbolicEquiv hc '' K) := by
  rw [isGeodesicConvex_iff, isHyperbolicConvex_iff]
  refine ⟨fun h x hx y hy z hz ↦ ?_, fun h p hp q hq z hz ↦ ?_⟩
  · rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
    exact ⟨(hyperbolicEquiv hc).symm z,
      h p hp q hq ((hyperbolic_mem_geodesicSegment_iff hc p q _).mpr (by simpa using hz)),
      (hyperbolicEquiv hc).apply_symm_apply z⟩
  · rcases h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
      ((hyperbolic_mem_geodesicSegment_iff hc p q z).mp hz) with ⟨w, hw, hwe⟩
    rwa [← (hyperbolicEquiv hc).injective hwe]

private lemma isometryEquiv_image_closedBall {Y : Type*} [MetricSpace Y] (e : Space n c ≃ᵢ Y)
    (o : Space n c) (r : ℝ) : e '' Metric.closedBall o r = Metric.closedBall (e o) r := by
  ext x; simp only [mem_image, mem_closedBall]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, e.dist_eq] using hy,
    fun hx ↦ ⟨e.symm x, by simpa [← e.dist_eq, e.apply_symm_apply] using hx, e.apply_symm_apply x⟩⟩

/-- Closed metric balls in `Space n c` are geodesically convex (for `0 ≤ r`, and `r < π / (2 √c)`
when `0 < c`). -/
theorem isGeodesicConvex_closedBall (o : Space n c) {r : ℝ} (hr0 : 0 ≤ r)
    (hrc : 0 < c → r < Real.pi / (2 * Real.sqrt c)) :
    IsGeodesicConvex (Metric.closedBall o r) := by
  cases o with
  | sphere hc o' =>
      rw [isGeodesicConvex_iff_isSphereConvex hc, isometryEquiv_image_closedBall, sphereEquiv_apply]
      exact isSphereConvex_closedBall hc hr0 (hrc hc) o'
  | euclidean hc o' =>
      rw [isGeodesicConvex_iff_convex_euclidean hc, isometryEquiv_image_closedBall,
        euclideanEquiv_apply]
      exact convex_closedBall o' r
  | hyperbolic hc o' =>
      rw [isGeodesicConvex_iff_isHyperbolicConvex hc, isometryEquiv_image_closedBall,
        hyperbolicEquiv_apply]
      exact isHyperbolicConvex_closedBall hc hr0 o'

/-- The geodesic convex hull of `S : Set (Space n c)`: the intersection of all geodesically convex
sets containing `S`. -/
def geodesicConvexHull (S : Set (Space n c)) : Set (Space n c) :=
  ⋂₀ {K : Set (Space n c) | S ⊆ K ∧ IsGeodesicConvex K}

/-- Definitional unfolding of `Space.geodesicConvexHull`. -/
theorem geodesicConvexHull_def (S : Set (Space n c)) :
    geodesicConvexHull S = ⋂₀ {K : Set (Space n c) | S ⊆ K ∧ IsGeodesicConvex K} := by rfl

/-- `S` is a subset of `Space.geodesicConvexHull S`. -/
theorem subset_geodesicConvexHull (S : Set (Space n c)) : S ⊆ geodesicConvexHull S :=
  subset_sInter fun _ hK ↦ hK.1

/-- `Space.geodesicConvexHull S` is geodesically convex. -/
theorem isGeodesicConvex_geodesicConvexHull (S : Set (Space n c)) :
    IsGeodesicConvex (geodesicConvexHull S) := fun p hp q hq ↦ by
  rw [geodesicConvexHull_def] at hp hq ⊢
  exact subset_sInter fun K hK ↦ hK.2 p (mem_sInter.mp hp K hK) q (mem_sInter.mp hq K hK)

/-- `Space.geodesicConvexHull S` is the smallest geodesically convex set containing `S`. -/
theorem geodesicConvexHull_min {S K : Set (Space n c)} (hSK : S ⊆ K) (hK : IsGeodesicConvex K) :
    geodesicConvexHull S ⊆ K := sInter_subset_of_mem ⟨hSK, hK⟩

/-- Every point `geodesicRay o u t` (`0 ≤ t ≤ T`, with `T < π / √c` when `0 < c`) lies on the
geodesic segment from `o` to `geodesicRay o u T`. -/
theorem geodesicRay_mem_geodesicSegment (o : Space n c)
    (u : Metric.sphere (0 : TangentAt o) 1) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hTc : 0 < c → T < Real.pi / Real.sqrt c) :
    geodesicRay o u t ∈ geodesicSegment o (geodesicRay o u T) := by
  rcases eq_or_lt_of_le (ht0.trans htT) with hT0 | hT
  · obtain rfl : T = 0 := hT0.symm; obtain rfl : t = 0 := le_antisymm htT ht0
    rw [geodesicRay_zero]; exact left_mem_geodesicSegment o o
  · cases o with
    | sphere hc o' =>
        have hs := Real.sqrt_pos.mpr hc
        have hΘpi : Real.sqrt c * T < Real.pi := (lt_div_iff₀' hs).mp (hTc hc)
        have hsinΘ := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hT) hΘpi
        have hθ0 := mul_nonneg hs.le ht0
        have ha : 0 ≤ Real.sin (Real.sqrt c * T - Real.sqrt c * t) / Real.sin (Real.sqrt c * T) :=
          div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (sub_nonneg.mpr (mul_le_mul_of_nonneg_left htT hs.le)) (by linarith)) hsinΘ.le
        have hb : 0 ≤ Real.sin (Real.sqrt c * t) / Real.sin (Real.sqrt c * T) :=
          div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0
            ((mul_le_mul_of_nonneg_left htT hs.le).trans hΘpi.le)) hsinΘ.le
        rw [sphere_mem_geodesicSegment_iff hc, mem_sphereGeodesicSegment]
        refine ⟨_, _, ha, hb, ?_⟩
        rw [coe_val_geodesicRay_sphere, coe_val_geodesicRay_sphere, sphereEquiv_apply, smul_add,
          smul_smul, smul_smul, ← add_assoc, ← add_smul,
          Real.sin_sub (Real.sqrt c * T) (Real.sqrt c * t)]
        congr 1; · congr 1; field_simp [hsinΘ.ne']; ring
        · congr 1; field_simp [hsinΘ.ne']
    | euclidean hc o' =>
        rw [euclidean_mem_geodesicSegment_iff hc, euclideanEquiv_apply, euclideanEquiv_geodesicRay,
          euclideanEquiv_geodesicRay, segment_eq_image]
        refine ⟨t / T, ⟨div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩, ?_⟩
        dsimp only; rw [smul_add, smul_smul, ← add_assoc, ← add_smul, div_mul_cancel₀ _ hT.ne',
          sub_add_cancel, one_smul]
    | hyperbolic hc o' =>
        have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
        have hshS := Real.sinh_pos_iff.mpr (mul_pos hs hT)
        have ha : 0 ≤ Real.sinh (Real.sqrt (-c) * T - Real.sqrt (-c) * t) /
            Real.sinh (Real.sqrt (-c) * T) :=
          div_nonneg (Real.sinh_nonneg_iff.mpr
            (sub_nonneg.mpr (mul_le_mul_of_nonneg_left htT hs.le))) hshS.le
        have hb : 0 ≤ Real.sinh (Real.sqrt (-c) * t) / Real.sinh (Real.sqrt (-c) * T) :=
          div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le ht0)) hshS.le
        rw [hyperbolic_mem_geodesicSegment_iff hc, mem_hyperbolicGeodesicSegment]
        refine ⟨_, _, ha, hb, ?_⟩
        rw [coe_toHyperboloid_geodesicRay_hyperbolic, coe_toHyperboloid_geodesicRay_hyperbolic,
          hyperbolicEquiv_apply, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
          Real.sinh_sub (Real.sqrt (-c) * T) (Real.sqrt (-c) * t)]
        congr 1; · congr 1; field_simp [hshS.ne']; ring
        · congr 1; field_simp [hshS.ne']

/-- Every point on the geodesic ray from `o` along `unitDir o p` up to distance `dist o p` lies in
`geodesicSegment o p`. -/
theorem geodesicRay_unitDir_mem_geodesicSegment {o p : Space n c} (hp : p ≠ o)
    (hpc : 0 < c → dist o p < Real.pi / Real.sqrt c) {t : ℝ} (ht0 : 0 ≤ t) (htp : t ≤ dist o p) :
    geodesicRay o ⟨unitDir o p, mem_sphere_zero_iff_norm.mpr (norm_unitDir hp hpc)⟩ t ∈
      geodesicSegment o p := by
  have hmem := geodesicRay_mem_geodesicSegment o
    ⟨unitDir o p, mem_sphere_zero_iff_norm.mpr (norm_unitDir hp hpc)⟩ ht0 htp hpc
  rwa [geodesicRay_unitDir_dist hp hpc] at hmem

end GeodesicConvexity

/-! ### 6. Non-Vacuity and Dimension-1 Dichotomy Witnesses -/

section Witnesses

private lemma angle_orth_originTwo (c : ℝ) :
    InnerProductGeometry.angle
      (Space.originTangentEquiv 2 c (EuclideanSpace.single (0 : Fin 2) 1))
      (Space.originTangentEquiv 2 c (EuclideanSpace.single (1 : Fin 2) 1)) = Real.pi / 2 := by
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    (Space.originTangentEquiv 2 c).inner_map_map]
  simp [PiLp.inner_apply, EuclideanSpace.single]

private lemma pair_witness_of_pos (c : ℝ) {T : ℝ} (hT : 0 < T)
    (hTc : 0 < c → T < Real.pi / Real.sqrt c) :
    let o := Space.origin 2 c
    let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 c (EuclideanSpace.single (0 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 c).norm_map]; simp⟩
    let p := Space.geodesicRay o u T
    ¬ Space.IsGeodesicConvex ({o, p} : Set (Space 2 c)) ∧
      ∃ m ∈ Space.geodesicConvexHull ({o, p} : Set (Space 2 c)), m ≠ o ∧ m ≠ p := by
  intro o u p
  let m := Space.geodesicRay o u (T / 2)
  have hm_seg : m ∈ Space.geodesicSegment o p :=
    Space.geodesicRay_mem_geodesicSegment o u (by positivity) (by linarith) hTc
  have hdm : dist o m = T / 2 :=
    Space.dist_geodesicRay_self o u (by positivity) fun hc ↦ by linarith [hTc hc]
  have hdp : dist o p = T := Space.dist_geodesicRay_self o u hT.le fun hc ↦ (hTc hc).le
  have hmo : m ≠ o := fun h ↦ by have h0 : T / 2 = 0 := (by rw [← hdm, h, dist_self]); linarith
  have hmp : m ≠ p := fun h ↦ by have h0 : T / 2 = T := (by rw [← hdm, ← hdp, h]); linarith
  refine ⟨fun hconv ↦ ?_, m, ?_, hmo, hmp⟩
  · rcases hconv o (mem_insert o {p}) p (mem_insert_of_mem o rfl) hm_seg with h | h
    exacts [hmo h, hmp h]
  · exact Space.isGeodesicConvex_geodesicConvexHull {o, p}
      o (Space.subset_geodesicConvexHull {o, p} (mem_insert o {p}))
      p (Space.subset_geodesicConvexHull {o, p} (mem_insert_of_mem o rfl)) hm_seg

/-- **1D angle dichotomy witness**: in `Space 1 c` at any basepoint `o`, any two unit tangent
vectors form an angle of `0` or `π`. -/
theorem angle_eq_zero_or_pi_of_dim_one {c : ℝ} (o : Space 1 c) (u₁ u₂ : Space.TangentAt o)
    (hu : ‖u₁‖ = 1 ∧ ‖u₂‖ = 1) :
    InnerProductGeometry.angle u₁ u₂ = 0 ∨ InnerProductGeometry.angle u₁ u₂ = Real.pi := by
  obtain ⟨e⟩ := Space.exists_tangentEquiv o
  set v₁ := e.symm u₁; set v₂ := e.symm u₂
  have hcoord : ∀ (u : Space.TangentAt o), ‖u‖ = 1 → |(e.symm u) 0| = 1 := fun u h ↦ by
    have hn := e.symm.norm_map u
    rw [h, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at hn; exact hn
  have hv₁ := hcoord u₁ hu.1; have hv₂ := hcoord u₂ hu.2
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simp [v₁, h] at hv₁
  rw [← e.symm.toLinearIsometry.angle_map u₁ u₂]
  change InnerProductGeometry.angle v₁ v₂ = 0 ∨ InnerProductGeometry.angle v₁ v₂ = Real.pi
  rcases abs_eq zero_le_one |>.mp hv₁ with h1 | h1 <;>
    rcases abs_eq zero_le_one |>.mp hv₂ with h2 | h2
  · left; rw [show v₂ = v₁ by ext i; fin_cases i; simp [v₁, v₂, h1, h2],
      InnerProductGeometry.angle_self hv₁_ne]
  · right; rw [show v₂ = -v₁ by ext i; fin_cases i; simp [v₁, v₂, h1, h2],
      InnerProductGeometry.angle_self_neg_of_ne_zero hv₁_ne]
  · right; rw [show v₂ = -v₁ by ext i; fin_cases i; simp [v₁, v₂, h1, h2],
      InnerProductGeometry.angle_self_neg_of_ne_zero hv₁_ne]
  · left; rw [show v₂ = v₁ by ext i; fin_cases i; simp [v₁, v₂, h1, h2],
      InnerProductGeometry.angle_self hv₁_ne]

/-- Positive and negative non-vacuity witness in `Space 2 1` (`c = 1`): right-angled triangle of
legs `π / 4` with `dist p q = π / 3`, geodesic convexity of `closedBall (origin 2 1) (π / 4)`,
non-convexity of `{origin 2 1, p}`, nontriviality of `geodesicConvexHull {origin 2 1, p}`, and
vanishing of `unitDir` at the antipodal south pole. -/
private theorem space_sphere_two_one_witness :
    let o := Space.origin 2 1
    let u₀ : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 1 (EuclideanSpace.single (0 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 1).norm_map]; simp⟩
    let u₁ : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 1 (EuclideanSpace.single (1 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 1).norm_map]; simp⟩
    let p := Space.geodesicRay o u₀ (Real.pi / 4)
    let q := Space.geodesicRay o u₁ (Real.pi / 4)
    Space.angle o p q = Real.pi / 2 ∧ dist p q = Real.pi / 3 ∧
      Space.IsGeodesicConvex (Metric.closedBall o (Real.pi / 4)) ∧
      ¬ Space.IsGeodesicConvex ({o, p} : Set (Space 2 1)) ∧
      (∃ m ∈ Space.geodesicConvexHull ({o, p} : Set (Space 2 1)), m ≠ o ∧ m ≠ p) ∧
      ‖Space.unitDir (.sphere zero_lt_one (SphereSpace.northPole : SphereSpace 2 1))
        (.sphere zero_lt_one (-SphereSpace.northPole))‖ = 0 := by
  intro o u₀ u₁ p q
  have hpi4_pos : 0 < Real.pi / 4 := by positivity [Real.pi_pos]
  have hpi4_lt_half : Real.pi / 4 < Real.pi / (2 * Real.sqrt 1) := by
    rw [Real.sqrt_one, mul_one]; linarith [Real.pi_pos]
  have hpi4_lt : Real.pi / 4 < Real.pi / Real.sqrt 1 := by
    rw [Real.sqrt_one, div_one]; linarith [Real.pi_pos]
  have hang : Space.angle o p q = Real.pi / 2 := by
    rw [Space.angle_geodesicRay o u₀ u₁ hpi4_pos hpi4_pos (fun _ ↦ hpi4_lt) (fun _ ↦ hpi4_lt)]
    exact angle_orth_originTwo 1
  have hdist : dist p q = Real.pi / 3 := by
    have hcos := Space.cos_sqrt_mul_dist_geodesicRay zero_lt_one o u₀ u₁ (Real.pi / 4) (Real.pi / 4)
    simp only [Real.sqrt_one, one_mul] at hcos
    change Real.cos (dist p q) = Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) +
      Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) *
        Real.cos (InnerProductGeometry.angle u₀.1 u₁.1) at hcos
    rw [show InnerProductGeometry.angle u₀.1 u₁.1 = Real.pi / 2 from angle_orth_originTwo 1,
      Real.cos_pi_div_two, mul_zero, add_zero, Real.cos_pi_div_four] at hcos
    have hcos_eq : Real.cos (dist p q) = Real.cos (Real.pi / 3) := by
      rw [hcos, div_mul_div_comm, Real.mul_self_sqrt zero_le_two, Real.cos_pi_div_three]; norm_num
    have hle : dist p q ≤ Real.pi := by
      rw [← (Space.sphereEquiv zero_lt_one).dist_eq]
      simpa [Real.sqrt_one] using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
        (Space.sphereEquiv zero_lt_one p) (Space.sphereEquiv zero_lt_one q)
    exact Real.injOn_cos ⟨dist_nonneg, hle⟩ ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hcos_eq
  obtain ⟨hnot, hmem⟩ := pair_witness_of_pos 1 hpi4_pos (fun _ ↦ hpi4_lt)
  exact ⟨hang, hdist, Space.isGeodesicConvex_closedBall o hpi4_pos.le (fun _ ↦ hpi4_lt_half),
    hnot, hmem, by rw [Space.unitDir_sphere_neg, norm_zero]⟩

/-- Positive and negative non-vacuity witness in `Space 2 0` (`c = 0`): right-angled triangle of
legs `1` with `dist p q = √2`, geodesic convexity of `closedBall (origin 2 0) 1`, non-convexity of
`{origin 2 0, p}`, nontriviality of `geodesicConvexHull {origin 2 0, p}`, and vanishing of
`unitDir` at coinciding points. -/
private theorem space_euclidean_two_zero_witness :
    let o := Space.origin 2 0
    let u₀ : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 0 (EuclideanSpace.single (0 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 0).norm_map]; simp⟩
    let u₁ : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 0 (EuclideanSpace.single (1 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 0).norm_map]; simp⟩
    let p := Space.geodesicRay o u₀ 1
    let q := Space.geodesicRay o u₁ 1
    Space.angle o p q = Real.pi / 2 ∧ dist p q = Real.sqrt 2 ∧
      Space.IsGeodesicConvex (Metric.closedBall o 1) ∧
      ¬ Space.IsGeodesicConvex ({o, p} : Set (Space 2 0)) ∧
      (∃ m ∈ Space.geodesicConvexHull ({o, p} : Set (Space 2 0)), m ≠ o ∧ m ≠ p) ∧
      ‖Space.unitDir o o‖ = 0 := by
  intro o u₀ u₁ p q
  have hang : Space.angle o p q = Real.pi / 2 := by
    rw [Space.angle_geodesicRay o u₀ u₁ zero_lt_one zero_lt_one
      (fun h ↦ absurd h (lt_irrefl 0)) (fun h ↦ absurd h (lt_irrefl 0))]
    exact angle_orth_originTwo 0
  have hdist : dist p q = Real.sqrt 2 := by
    rw [Space.dist_geodesicRay_eq_of_zero rfl o u₀ u₁ 1 1,
      show InnerProductGeometry.angle u₀.1 u₁.1 = Real.pi / 2 from angle_orth_originTwo 0,
      Real.cos_pi_div_two]; norm_num
  obtain ⟨hnot, hmem⟩ := pair_witness_of_pos 0 zero_lt_one (fun h ↦ absurd h (lt_irrefl 0))
  exact ⟨hang, hdist,
    Space.isGeodesicConvex_closedBall o zero_le_one (fun h ↦ absurd h (lt_irrefl 0)),
    hnot, hmem, by simp⟩

/-- Positive and negative non-vacuity witness in `Space 2 (-1)` (`c = -1`): right-angled triangle
of legs `1` with `cosh (dist p q) = (cosh 1) ^ 2`, geodesic convexity of
`closedBall (origin 2 (-1)) 1`, non-convexity of `{origin 2 (-1), p}`, nontriviality of
`geodesicConvexHull {origin 2 (-1), p}`, and vanishing of `unitDir` at coinciding points. -/
private theorem space_hyperbolic_two_neg_one_witness :
    let o := Space.origin 2 (-1)
    let u₀ : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 (-1) (EuclideanSpace.single (0 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 (-1)).norm_map]; simp⟩
    let u₁ : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.originTangentEquiv 2 (-1) (EuclideanSpace.single (1 : Fin 2) 1), by
        rw [mem_sphere_zero_iff_norm, (Space.originTangentEquiv 2 (-1)).norm_map]; simp⟩
    let p := Space.geodesicRay o u₀ 1
    let q := Space.geodesicRay o u₁ 1
    Space.angle o p q = Real.pi / 2 ∧ Real.cosh (dist p q) = Real.cosh 1 ^ 2 ∧
      Space.IsGeodesicConvex (Metric.closedBall o 1) ∧
      ¬ Space.IsGeodesicConvex ({o, p} : Set (Space 2 (-1))) ∧
      (∃ m ∈ Space.geodesicConvexHull ({o, p} : Set (Space 2 (-1))), m ≠ o ∧ m ≠ p) ∧
      ‖Space.unitDir o o‖ = 0 := by
  intro o u₀ u₁ p q
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hang : Space.angle o p q = Real.pi / 2 := by
    rw [Space.angle_geodesicRay o u₀ u₁ zero_lt_one zero_lt_one
      (fun h ↦ absurd h (by norm_num)) (fun h ↦ absurd h (by norm_num))]
    exact angle_orth_originTwo (-1)
  have hcosh : Real.cosh (dist p q) = Real.cosh 1 ^ 2 := by
    have h := Space.cosh_sqrt_neg_mul_dist_geodesicRay hneg o u₀ u₁ 1 1
    simp only [neg_neg, Real.sqrt_one, one_mul] at h
    change Real.cosh (dist p q) = Real.cosh 1 * Real.cosh 1 -
      Real.sinh 1 * Real.sinh 1 * Real.cos (InnerProductGeometry.angle u₀.1 u₁.1) at h
    rw [show InnerProductGeometry.angle u₀.1 u₁.1 = Real.pi / 2 from angle_orth_originTwo (-1),
      Real.cos_pi_div_two] at h; linarith
  obtain ⟨hnot, hmem⟩ := pair_witness_of_pos (-1) zero_lt_one (fun h ↦ absurd h (by norm_num))
  exact ⟨hang, hcosh,
    Space.isGeodesicConvex_closedBall o zero_le_one (fun h ↦ absurd h (by norm_num)),
    hnot, hmem, by simp⟩

end Witnesses

end Space

end PaperLib.SpaceForm

end
