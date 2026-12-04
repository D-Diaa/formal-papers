/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SymmetricSpace.DamekRicci
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# Geodesics, Cayley Transform, and Distance Formula on Damek–Ricci Spaces

This module develops the Riemannian geodesic geometry, global Cayley ball model, exact
Anker–Damek–Yacoub distance formula, vertical fiber distances, logarithmic height Lipschitz
bounds, and downward geodesic region (together with its horizontal-geodesic frontier) on
Damek–Ricci solvable extensions `PaperLib.SymmetricSpace.DamekRicciHalfSpace` under standard Lean
axioms.

## Main definitions

* `PaperLib.SymmetricSpace.DamekRicci.IsHTypeBracket.adjointCLM`: bounded linear operator `z ↦ J_z`.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.riemannianMetricSpace`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.riemannianDist`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.riemannianBall`: Riemannian metric space and balls.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.geodesic`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.cayleyTransform`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.cayleyTransformInv`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.cayleyHomeomorph`: radial geodesics and Cayley map.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.downwardRegion`: the open downward geodesic region.

## Main results

* `PaperLib.SymmetricSpace.DamekRicci.IsHTypeBracket.adjoint_add`, `adjoint_smul`,
  `inner_adjoint_polar`, `bracket_adjoint_self`: linearity and polarization for `J_z`.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.cosh_sq_dist_one_half`, `dist_mul_left`,
  `dist_vertical`, `abs_logHeight_sub_le_dist`, `dist_one_lt_iff_cayleyTransform`: exact
  Anker–Damek–Yacoub distance formula and metric consequences.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.mem_downwardRegion_iff_cayleyTransform`,
  `mem_downwardRegion_iff`, `isOpen_downwardRegion`, `frontier_downwardRegion_eq`,
  `mem_frontier_downwardRegion_iff_horizontal_geodesic`: downward region and frontier.

## References

* M. Cowling, A. H. Dooley, A. Korányi, and F. Ricci, *Adv. Math.* **87** (1991), 1–41
  (DOI: `10.1016/0001-8708(91)90060-k`).
* E. Damek and F. Ricci, *Bull. Amer. Math. Soc.* **27** (1992), 139–142
  (DOI: `10.1090/s0273-0979-1992-00293-8`), and *J. Geom. Anal.* **2** (1992), 213–248
  (DOI: `10.1007/bf02921294`).
* J. Berndt, F. Tricerri, and L. Vanhecke, LNM 1598, Springer, 1995 (DOI: `10.1007/bfb0076902`).
* S. Helgason, GSM 34, American Mathematical Society, 2001 (DOI: `10.1090/gsm/034`).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti

namespace PaperLib.SymmetricSpace

/-! ### 1. Linearity and Polarization of Clifford Adjoint Operators -/

namespace DamekRicci.IsHTypeBracket

section AdjointLinearity

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {B : V →L[ℝ] V →L[ℝ] Z}

/-- At `z = 0`, the Clifford adjoint operator vanishes: `J_0 = 0`. -/
@[simp] theorem adjoint_zero (hB : IsHTypeBracket B) : hB.adjoint 0 = 0 := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [hB.inner_adjoint_left, inner_zero_left, zero_apply, inner_zero_left]

/-- Additivity `J_{z₁ + z₂} = J_{z₁} + J_{z₂}` of the Clifford adjoint operator in `z`. -/
theorem adjoint_add (hB : IsHTypeBracket B) (z₁ z₂ : Z) :
    hB.adjoint (z₁ + z₂) = hB.adjoint z₁ + hB.adjoint z₂ := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [hB.inner_adjoint_left, inner_add_left, add_apply, inner_add_left,
    hB.inner_adjoint_left, hB.inner_adjoint_left]

/-- Real-linearity `J_{c • z} = c • J_z` of the Clifford adjoint operator in `z`. -/
@[simp] theorem adjoint_smul (hB : IsHTypeBracket B) (c : ℝ) (z : Z) :
    hB.adjoint (c • z) = c • hB.adjoint z := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [hB.inner_adjoint_left, real_inner_smul_left, smul_apply,
    real_inner_smul_left, hB.inner_adjoint_left]

/-- Negation `J_{-z} = -J_z` of the Clifford adjoint operator. -/
@[simp] theorem adjoint_neg (hB : IsHTypeBracket B) (z : Z) :
    hB.adjoint (-z) = -hB.adjoint z := by simpa using hB.adjoint_smul (-1 : ℝ) z

/-- The Clifford adjoint map `z ↦ J_z` bundled as a continuous real-linear operator
`Z →L[ℝ] V →L[ℝ] V` of operator norm at most `1`. -/
noncomputable def adjointCLM (hB : IsHTypeBracket B) : Z →L[ℝ] V →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := hB.adjoint, map_add' := hB.adjoint_add, map_smul' := hB.adjoint_smul }
    1 fun z ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun x ↦ (hB.norm_adjoint z x).le

@[simp] theorem adjointCLM_apply (hB : IsHTypeBracket B) (z : Z) :
    hB.adjointCLM z = hB.adjoint z := by rfl

/-- Polarization identity `⟪J_{z₁} x, J_{z₂} x⟫_ℝ = ⟪z₁, z₂⟫_ℝ * ‖x‖ ^ 2` for Clifford adjoints
evaluated at a common horizontal vector `x : V`. -/
theorem inner_adjoint_polar (hB : IsHTypeBracket B) (z₁ z₂ : Z) (x : V) :
    ⟪hB.adjoint z₁ x, hB.adjoint z₂ x⟫_ℝ = ⟪z₁, z₂⟫_ℝ * ‖x‖ ^ 2 := by
  have h1 := congrArg (· ^ 2) (hB.norm_adjoint (z₁ + z₂) x)
  rw [hB.adjoint_add, add_apply, norm_add_sq_real, mul_pow, norm_add_sq_real,
    hB.norm_adjoint, hB.norm_adjoint, mul_pow, mul_pow] at h1
  linarith

/-- Exact bracket identity `B x (J_z x) = (‖x‖ ^ 2) • z` on every H-type algebra. -/
@[simp] theorem bracket_adjoint_self (hB : IsHTypeBracket B) (z : Z) (x : V) :
    B x (hB.adjoint z x) = (‖x‖ ^ 2) • z := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [← hB.inner_adjoint_left, hB.inner_adjoint_polar, real_inner_smul_right, mul_comm]

end AdjointLinearity

end DamekRicci.IsHTypeBracket

/-! ### 2. Riemannian Metric Wrapper, Radial Geodesics, and the Global Cayley Transform -/

namespace DamekRicciHalfSpace

section EuclidHelpers

variable {V Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Z]

private def euclidNormSq (w : (V × Z) × ℝ) : ℝ := ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2

private lemma euclidNormSq_nonneg (w : (V × Z) × ℝ) : 0 ≤ euclidNormSq w := by
  dsimp [euclidNormSq]; positivity

private lemma euclidNormSq_eq_zero_iff {w : (V × Z) × ℝ} : euclidNormSq w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [euclidNormSq]⟩
  dsimp [euclidNormSq] at h
  have h3 : w.2 = 0 := by nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.1.2‖, sq_nonneg w.2]
  exact Prod.ext (Prod.ext
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.1.2‖, sq_nonneg w.2]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.1.2‖, sq_nonneg w.2]))) h3

private lemma euclidNormSq_smul [NormedSpace ℝ V] [NormedSpace ℝ Z] (c : ℝ) (w : (V × Z) × ℝ) :
    euclidNormSq (c • w) = c ^ 2 * euclidNormSq w := by
  simp only [euclidNormSq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    smul_eq_mul, mul_pow, sq_abs]; ring

private lemma abs_snd_lt_one_of_euclidNormSq_lt_one {w : (V × Z) × ℝ}
    (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) : |w.2| < 1 := by
  have : w.2 ^ 2 < 1 := by nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.1.2‖]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma chi_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) (z : Z) :
    0 < (1 - t) ^ 2 + ‖z‖ ^ 2 := by
  have h1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  positivity

private lemma geodesic_chi_pos {v : (V × Z) × ℝ}
    (hv : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 ≤ 1) (τ : ℝ) :
    0 < (1 - v.2 * Real.tanh (τ / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2 := by
  have hθ : Real.tanh (τ / 2) ^ 2 < 1 := Real.tanh_sq_lt_one (τ / 2)
  have : v.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v.1.1‖, sq_nonneg ‖v.1.2‖]
  have hprod : (v.2 * Real.tanh (τ / 2)) ^ 2 < 1 := by
    rw [mul_pow]; nlinarith [sq_nonneg v.2, sq_nonneg (Real.tanh (τ / 2))]
  have h1 : 0 < 1 - v.2 * Real.tanh (τ / 2) := by nlinarith
  positivity

private noncomputable def distPotential (q : (V × Z) × ℝ) : ℝ :=
  ((1 + Real.exp q.2 + ‖q.1.1‖ ^ 2 / 4) ^ 2 + ‖q.1.2‖ ^ 2) / (4 * Real.exp q.2)

private lemma one_le_distPotential (q : (V × Z) × ℝ) : 1 ≤ distPotential q := by
  have ha : 0 < Real.exp q.2 := Real.exp_pos q.2
  rw [distPotential, one_le_div (by positivity)]
  nlinarith [sq_nonneg (Real.exp q.2 - 1 + ‖q.1.1‖ ^ 2 / 4),
    mul_nonneg ha.le (sq_nonneg ‖q.1.1‖), sq_nonneg ‖q.1.2‖]

end EuclidHelpers

section CayleyAndGeodesic

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Canonical `MetricSpace` structure on `DamekRicciHalfSpace V Z (fun x y ↦ B x y)` induced by its
left-invariant Riemannian metric via `MetricSpace.ofRiemannianMetric`. -/
@[instance_reducible]
noncomputable def riemannianMetricSpace (B : V →L[ℝ] V →L[ℝ] Z) :
    MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))

/-- Induced Riemannian distance on `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`. -/
noncomputable def riemannianDist (B : V →L[ℝ] V →L[ℝ] Z)
    (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : ℝ :=
  @dist _ (riemannianMetricSpace B).toDist p q

theorem riemannianDist_def (B : V →L[ℝ] V →L[ℝ] Z)
    (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    riemannianDist B p q =
      @dist _ (MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ)
        (DamekRicciHalfSpace V Z (fun x y ↦ B x y))).toDist p q := by rfl

@[simp] theorem riemannianDist_self (B : V →L[ℝ] V →L[ℝ] Z)
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : riemannianDist B p p = 0 := by
  let _ := riemannianMetricSpace B; exact dist_self p

theorem riemannianDist_comm (B : V →L[ℝ] V →L[ℝ] Z)
    (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    riemannianDist B p q = riemannianDist B q p := by
  let _ := riemannianMetricSpace B; exact dist_comm p q

theorem riemannianDist_nonneg (B : V →L[ℝ] V →L[ℝ] Z)
    (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : 0 ≤ riemannianDist B p q := by
  let _ := riemannianMetricSpace B; exact dist_nonneg

theorem riemannianDist_triangle (B : V →L[ℝ] V →L[ℝ] Z)
    (p q r : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    riemannianDist B p r ≤ riemannianDist B p q + riemannianDist B q r := by
  let _ := riemannianMetricSpace B; exact dist_triangle p q r

@[simp] theorem riemannianDist_eq_zero_iff (B : V →L[ℝ] V →L[ℝ] Z)
    {p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)} :
    riemannianDist B p q = 0 ↔ p = q := by
  let _ := riemannianMetricSpace B; exact dist_eq_zero

/-- Open Riemannian geodesic ball `{q | riemannianDist B p q < R}` centered at `p` of radius `R`. -/
noncomputable def riemannianBall (B : V →L[ℝ] V →L[ℝ] Z)
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) (R : ℝ) :
    Set (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  @Metric.ball _ (riemannianMetricSpace B).toPseudoMetricSpace p R

theorem riemannianBall_def (B : V →L[ℝ] V →L[ℝ] Z)
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) (R : ℝ) :
    riemannianBall B p R =
      @Metric.ball _ (MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ)
        (DamekRicciHalfSpace V Z (fun x y ↦ B x y))).toPseudoMetricSpace p R := by rfl

@[simp, grind =] theorem mem_riemannianBall_iff (B : V →L[ℝ] V →L[ℝ] Z)
    {p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)} {R : ℝ} :
    q ∈ riemannianBall B p R ↔ riemannianDist B q p < R := by
  let _ := riemannianMetricSpace B; exact Metric.mem_ball

theorem isOpen_riemannianBall (B : V →L[ℝ] V →L[ℝ] Z)
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) (R : ℝ) :
    IsOpen (riemannianBall B p R) :=
  @Metric.isOpen_ball _ (riemannianMetricSpace B).toPseudoMetricSpace p R

/-- Unit-speed radial geodesic from the identity `1` on `DamekRicciHalfSpace` with initial tangent
direction `v = ((X, Z₀), t) : (V × Z) × ℝ` at parameter `τ : ℝ`. -/
noncomputable def geodesic (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (v : (V × Z) × ℝ) (τ : ℝ) : DamekRicciHalfSpace V Z (fun x y ↦ B x y) :=
  let θ : ℝ := Real.tanh (τ / 2)
  let χ : ℝ := (1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2
  mk B (((2 * θ * (1 - v.2 * θ)) / χ) • v.1.1 + ((2 * θ ^ 2) / χ) • hB.adjoint v.1.2 v.1.1)
    (((2 * θ) / χ) • v.1.2) (Real.log ((1 - θ ^ 2) / χ))

theorem geodesic_def (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (v : (V × Z) × ℝ) (τ : ℝ) :
    geodesic B v τ =
      let θ : ℝ := Real.tanh (τ / 2)
      let χ : ℝ := (1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2
      mk B (((2 * θ * (1 - v.2 * θ)) / χ) • v.1.1 + ((2 * θ ^ 2) / χ) • hB.adjoint v.1.2 v.1.1)
        (((2 * θ) / χ) • v.1.2) (Real.log ((1 - θ ^ 2) / χ)) := by rfl

@[simp] theorem v_geodesic (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (v : (V × Z) × ℝ) (τ : ℝ) :
    (geodesic B v τ).v =
      ((2 * Real.tanh (τ / 2) * (1 - v.2 * Real.tanh (τ / 2))) /
          ((1 - v.2 * Real.tanh (τ / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2)) • v.1.1 +
        ((2 * Real.tanh (τ / 2) ^ 2) /
          ((1 - v.2 * Real.tanh (τ / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2)) •
          hB.adjoint v.1.2 v.1.1 := by rfl

@[simp] theorem z_geodesic (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (v : (V × Z) × ℝ) (τ : ℝ) :
    (geodesic B v τ).z =
      ((2 * Real.tanh (τ / 2)) /
        ((1 - v.2 * Real.tanh (τ / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2)) • v.1.2 := by rfl

@[simp] theorem logHeight_geodesic (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (v : (V × Z) × ℝ) (τ : ℝ) :
    (geodesic B v τ).logHeight =
      Real.log ((1 - Real.tanh (τ / 2) ^ 2) /
        ((1 - v.2 * Real.tanh (τ / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2)) := by rfl

/-- Multiplicative height `(1 - tanh(τ/2)^2) / χ` of `geodesic B v τ` when `‖v‖₂² ≤ 1`. -/
theorem height_geodesic (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    {v : (V × Z) × ℝ} (hv : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 ≤ 1) (τ : ℝ) :
    height (geodesic B v τ) =
      (1 - Real.tanh (τ / 2) ^ 2) /
        ((1 - v.2 * Real.tanh (τ / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2) := by
  rw [height_def, logHeight_geodesic, Real.exp_log
    (div_pos (sub_pos.mpr (Real.tanh_sq_lt_one (τ / 2))) (geodesic_chi_pos hv τ))]

@[simp] theorem geodesic_zero (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (v : (V × Z) × ℝ) : geodesic B v 0 = 1 := by
  apply DamekRicciHalfSpace.ext <;> simp [geodesic_def]

/-- Vertical upward geodesic `geodesic B ((0, 0), 1) τ = mk B 0 0 τ`. -/
@[simp] theorem geodesic_vertical (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] (τ : ℝ) :
    geodesic B ((0, 0), 1) τ = mk B 0 0 τ := by
  apply DamekRicciHalfSpace.ext
  · simp
  · simp
  · rw [logHeight_geodesic, logHeight_mk]
    have h1m : 0 < 1 - Real.tanh (τ / 2) := by nlinarith [Real.tanh_sq_lt_one (τ / 2)]
    have hch : 0 < Real.cosh (τ / 2) := Real.cosh_pos (τ / 2)
    have hquot : (1 - Real.tanh (τ / 2) ^ 2) /
        ((1 - (((0, 0), (1 : ℝ)) : (V × Z) × ℝ).2 * Real.tanh (τ / 2)) ^ 2 +
          ‖(((0, 0), (1 : ℝ)) : (V × Z) × ℝ).1.2‖ ^ 2 * Real.tanh (τ / 2) ^ 2) =
        Real.exp τ := by
      change (1 - Real.tanh (τ / 2) ^ 2) /
        ((1 - (1 : ℝ) * Real.tanh (τ / 2)) ^ 2 + ‖(0 : Z)‖ ^ 2 * Real.tanh (τ / 2) ^ 2) = Real.exp τ
      rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, _root_.one_mul,
        show (1 - Real.tanh (τ / 2) ^ 2) / (1 - Real.tanh (τ / 2)) ^ 2 =
          (1 + Real.tanh (τ / 2)) / (1 - Real.tanh (τ / 2)) by field_simp [h1m.ne']; ring,
        Real.tanh_eq_sinh_div_cosh,
        show (1 + Real.sinh (τ / 2) / Real.cosh (τ / 2)) /
            (1 - Real.sinh (τ / 2) / Real.cosh (τ / 2)) =
          (Real.cosh (τ / 2) + Real.sinh (τ / 2)) / (Real.cosh (τ / 2) - Real.sinh (τ / 2)) by
            field_simp [hch.ne'],
        Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_sub]
      ring_nf
    rw [hquot, Real.log_exp]

/-- Vertical downward geodesic `geodesic B ((0, 0), -1) τ = mk B 0 0 (-τ)`. -/
@[simp] theorem geodesic_vertical_down (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (τ : ℝ) : geodesic B ((0, 0), -1) τ = mk B 0 0 (-τ) := by
  have h := congrArg logHeight (geodesic_vertical B (-τ))
  rw [logHeight_geodesic, logHeight_mk] at h
  apply DamekRicciHalfSpace.ext
  · simp
  · simp
  · rw [logHeight_geodesic, logHeight_mk]; convert h using 3 <;> simp [neg_div, Real.tanh_neg]

/-- Global **Cayley transform** mapping `DamekRicciHalfSpace V Z (fun x y ↦ B x y)` onto the open
Euclidean unit ball `{w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1}`. -/
noncomputable def cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) : (V × Z) × ℝ :=
  let A : ℝ := 1 + height p + ‖p.v‖ ^ 2 / 4
  let D : ℝ := A ^ 2 + ‖p.z‖ ^ 2
  ((D⁻¹ • (A • p.v - hB.adjoint p.z p.v), (2 / D) • p.z), 1 - 2 * A / D)

theorem cayleyTransform_def (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    cayleyTransform B p =
      let A : ℝ := 1 + height p + ‖p.v‖ ^ 2 / 4
      let D : ℝ := A ^ 2 + ‖p.z‖ ^ 2
      ((D⁻¹ • (A • p.v - hB.adjoint p.z p.v), (2 / D) • p.z), 1 - 2 * A / D) := by rfl

@[simp] theorem cayleyTransform_one (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    cayleyTransform B 1 = 0 := by
  refine Prod.ext (Prod.ext (by simp [cayleyTransform_def]) (by simp [cayleyTransform_def])) ?_
  simp [cayleyTransform_def]; norm_num

/-- Explicit **inverse Cayley transform** from the open Euclidean unit ball in `(V × Z) × ℝ` onto
`DamekRicciHalfSpace V Z (fun x y ↦ B x y)`. -/
noncomputable def cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (w : (V × Z) × ℝ) : DamekRicciHalfSpace V Z (fun x y ↦ B x y) :=
  let χ : ℝ := (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2
  mk B (((2 * (1 - w.2)) / χ) • w.1.1 + (2 / χ) • hB.adjoint w.1.2 w.1.1)
    ((2 / χ) • w.1.2) (Real.log ((1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / χ))

theorem cayleyTransformInv_def (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (w : (V × Z) × ℝ) :
    cayleyTransformInv B w =
      let χ : ℝ := (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2
      mk B (((2 * (1 - w.2)) / χ) • w.1.1 + (2 / χ) • hB.adjoint w.1.2 w.1.1)
        ((2 / χ) • w.1.2) (Real.log ((1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / χ)) := by rfl

@[simp] theorem cayleyTransformInv_zero (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    cayleyTransformInv B 0 = 1 := by apply DamekRicciHalfSpace.ext <;> simp [cayleyTransformInv_def]

@[simp] theorem v_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (w : (V × Z) × ℝ) :
    (cayleyTransformInv B w).v =
      ((2 * (1 - w.2)) / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) • w.1.1 +
        (2 / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) • hB.adjoint w.1.2 w.1.1 := by rfl

@[simp] theorem z_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (w : (V × Z) × ℝ) :
    (cayleyTransformInv B w).z = (2 / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) • w.1.2 := by rfl

@[simp] theorem logHeight_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (w : (V × Z) × ℝ) :
    (cayleyTransformInv B w).logHeight =
      Real.log ((1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) := by
  rfl

/-- Multiplicative height `(1 - ‖w‖₂²) / ((1 - w.2)² + ‖w.1.2‖²)` of `cayleyTransformInv B w` on
the open unit ball. -/
theorem height_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    {w : (V × Z) × ℝ} (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) :
    height (cayleyTransformInv B w) =
      (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2) := by
  rw [height_def, logHeight_cayleyTransformInv, Real.exp_log (div_pos (sub_pos.mpr hw)
    (chi_pos_of_abs_lt_one (abs_snd_lt_one_of_euclidNormSq_lt_one hw) w.1.2))]

/-- Every radial geodesic from `1` with unit initial tangent vector `v` (`‖v‖₂² = 1`) is the image
of the straight diameter ray `τ ↦ tanh(τ/2) • v` under `cayleyTransformInv`. -/
theorem geodesic_eq_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    {v : (V × Z) × ℝ} (hv : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 = 1) (τ : ℝ) :
    geodesic B v τ = cayleyTransformInv B (Real.tanh (τ / 2) • v) := by
  let θ : ℝ := Real.tanh (τ / 2)
  have hχ : (1 - (θ • v).2) ^ 2 + ‖(θ • v).1.2‖ ^ 2 = (1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow,
      sq_abs]; ring
  have hr : ‖(θ • v).1.1‖ ^ 2 + ‖(θ • v).1.2‖ ^ 2 + (θ • v).2 ^ 2 = θ ^ 2 := by
    have h1 := euclidNormSq_smul θ v; dsimp only [euclidNormSq] at h1
    rwa [hv, _root_.mul_one] at h1
  apply DamekRicciHalfSpace.ext
  · rw [v_geodesic, v_cayleyTransformInv, hχ]
    change ((2 * θ * (1 - v.2 * θ)) / ((1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2)) • v.1.1 +
        ((2 * θ ^ 2) / ((1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2)) • hB.adjoint v.1.2 v.1.1 =
      ((2 * (1 - θ * v.2)) / ((1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2)) • (θ • v.1.1) +
        (2 / ((1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2)) • hB.adjoint (θ • v.1.2) (θ • v.1.1)
    rw [hB.adjoint_smul, smul_apply, map_smul, smul_smul, smul_smul, smul_smul]; congr 2 <;> ring
  · rw [z_geodesic, z_cayleyTransformInv, hχ]
    change ((2 * θ) / ((1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2)) • v.1.2 =
      (2 / ((1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2)) • (θ • v.1.2)
    rw [smul_smul]; congr 1; ring
  · rw [logHeight_geodesic, logHeight_cayleyTransformInv, hχ, hr]

private lemma norm_linComb_adjoint_sq {B : V →L[ℝ] V →L[ℝ] Z} [hB : DamekRicci.IsHTypeBracket B]
    (a b : ℝ) (z : Z) (x : V) :
    ‖a • x + b • hB.adjoint z x‖ ^ 2 = (a ^ 2 + b ^ 2 * ‖z‖ ^ 2) * ‖x‖ ^ 2 := by
  have horth : ⟪x, hB.adjoint z x⟫_ℝ = 0 :=
    (real_inner_comm (hB.adjoint z x) x).trans (hB.inner_adjoint_self z x)
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hB.norm_adjoint,
    real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero, add_zero,
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring

/-- Exact Euclidean norm-squared identity for `cayleyTransform`:
`‖C(p)‖₂² = 1 - 4 * height p / ((1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2)`. -/
theorem cayleyTransform_norm_sq (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    ‖(cayleyTransform B p).1.1‖ ^ 2 + ‖(cayleyTransform B p).1.2‖ ^ 2 +
      (cayleyTransform B p).2 ^ 2 =
      1 - 4 * height p / ((1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) := by
  let A : ℝ := 1 + height p + ‖p.v‖ ^ 2 / 4
  let D : ℝ := A ^ 2 + ‖p.z‖ ^ 2
  have hA : 0 < A := by dsimp [A]; linarith [height_pos p, sq_nonneg ‖p.v‖]
  have hD : 0 < D := by dsimp [D]; positivity
  have hX : ‖D⁻¹ • (A • p.v - hB.adjoint p.z p.v)‖ ^ 2 = ‖p.v‖ ^ 2 / D := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), mul_pow,
      show A • p.v - hB.adjoint p.z p.v = A • p.v + (-1 : ℝ) • hB.adjoint p.z p.v by
        rw [neg_one_smul, sub_eq_add_neg], norm_linComb_adjoint_sq,
      show A ^ 2 + (-1 : ℝ) ^ 2 * ‖p.z‖ ^ 2 = D by dsimp [D]; ring]
    field_simp [hD.ne']
  have hZ : ‖(2 / D) • p.z‖ ^ 2 = 4 * ‖p.z‖ ^ 2 / D ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow]; ring
  change ‖D⁻¹ • (A • p.v - hB.adjoint p.z p.v)‖ ^ 2 + ‖(2 / D) • p.z‖ ^ 2 +
    (1 - 2 * A / D) ^ 2 = 1 - 4 * height p / D
  rw [hX, hZ]
  have hrel : 4 * A - ‖p.v‖ ^ 2 - 4 = 4 * height p := by dsimp [A]; ring
  have hD_def : A ^ 2 + ‖p.z‖ ^ 2 = D := rfl
  field_simp [hD.ne']; linear_combination -D * hrel - 4 * hD_def

/-- `cayleyTransform B p` lies strictly inside the open Euclidean unit ball. -/
theorem cayleyTransform_mem_unitBall (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    ‖(cayleyTransform B p).1.1‖ ^ 2 + ‖(cayleyTransform B p).1.2‖ ^ 2 +
      (cayleyTransform B p).2 ^ 2 < 1 := by
  rw [cayleyTransform_norm_sq]
  have hA : 0 < 1 + height p + ‖p.v‖ ^ 2 / 4 := by linarith [height_pos p, sq_nonneg ‖p.v‖]
  linarith [div_pos (mul_pos (by positivity : (0 : ℝ) < 4) (height_pos p))
    (by positivity : 0 < (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2)]

/-- Explicit rational formula for the `ℝ`-component `(cayleyTransform B p).2`. -/
theorem cayleyTransform_snd_eq (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (cayleyTransform B p).2 =
      ((height p + ‖p.v‖ ^ 2 / 4) ^ 2 - 1 + ‖p.z‖ ^ 2) /
        ((1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) := by
  let A : ℝ := 1 + height p + ‖p.v‖ ^ 2 / 4; let D : ℝ := A ^ 2 + ‖p.z‖ ^ 2
  have hA : 0 < A := by dsimp [A]; linarith [height_pos p, sq_nonneg ‖p.v‖]
  have hD : 0 < D := by dsimp [D]; positivity
  change 1 - 2 * A / D = ((height p + ‖p.v‖ ^ 2 / 4) ^ 2 - 1 + ‖p.z‖ ^ 2) / D
  field_simp [hD.ne']; dsimp [D, A]; ring

/-- Negativity criterion
`(cayleyTransform B p).2 < 0 ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 < 1`. -/
theorem cayleyTransform_snd_neg_iff (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (cayleyTransform B p).2 < 0 ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 < 1 := by
  have hA : 0 < 1 + height p + ‖p.v‖ ^ 2 / 4 := by linarith [height_pos p, sq_nonneg ‖p.v‖]
  rw [cayleyTransform_snd_eq, div_lt_iff₀ (by positivity), zero_mul]
  constructor <;> intro h <;> linarith

/-- Vanishing criterion
`(cayleyTransform B p).2 = 0 ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = 1`. -/
theorem cayleyTransform_snd_eq_zero_iff (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    (cayleyTransform B p).2 = 0 ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = 1 := by
  have hA : 0 < 1 + height p + ‖p.v‖ ^ 2 / 4 := by linarith [height_pos p, sq_nonneg ‖p.v‖]
  have hD : 0 < (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 := by positivity
  rw [cayleyTransform_snd_eq, div_eq_zero_iff, or_iff_left hD.ne']
  constructor <;> intro h <;> linarith

/-- Left-inverse identity `cayleyTransformInv B (cayleyTransform B p) = p`. -/
@[simp] theorem cayleyTransformInv_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    cayleyTransformInv B (cayleyTransform B p) = p := by
  let A : ℝ := 1 + height p + ‖p.v‖ ^ 2 / 4
  let D : ℝ := A ^ 2 + ‖p.z‖ ^ 2
  have hA : 0 < A := by dsimp [A]; linarith [height_pos p, sq_nonneg ‖p.v‖]
  have hD : 0 < D := by dsimp [D]; positivity
  let w := cayleyTransform B p
  have hχ : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = 4 / D := by
    have hw2 : 1 - w.2 = 2 * A / D := by change 1 - (1 - 2 * A / D) = 2 * A / D; ring
    have hwz : ‖w.1.2‖ ^ 2 = 4 * ‖p.z‖ ^ 2 / D ^ 2 := by
      change ‖(2 / D) • p.z‖ ^ 2 = 4 * ‖p.z‖ ^ 2 / D ^ 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow]; ring
    rw [hw2, hwz]
    have hD_def : A ^ 2 + ‖p.z‖ ^ 2 = D := rfl
    field_simp [hD.ne']; linear_combination 4 * hD_def
  apply DamekRicciHalfSpace.ext
  · rw [v_cayleyTransformInv, hχ]
    have hc1 : 2 * (1 - w.2) / (4 / D) = A := by
      change 2 * (1 - (1 - 2 * A / D)) / (4 / D) = A; field_simp [hD.ne']; ring
    have hc2 : (2 / (4 / D)) * (2 / D) = 1 := by field_simp [hD.ne']; ring
    rw [hc1]
    change A • (D⁻¹ • (A • p.v - hB.adjoint p.z p.v)) +
      (2 / (4 / D)) • hB.adjoint ((2 / D) • p.z) (D⁻¹ • (A • p.v - hB.adjoint p.z p.v)) = p.v
    have hadj_w : (2 / (4 / D)) • hB.adjoint ((2 / D) • p.z)
        (D⁻¹ • (A • p.v - hB.adjoint p.z p.v)) =
        D⁻¹ • (A • hB.adjoint p.z p.v + ‖p.z‖ ^ 2 • p.v) := by
      rw [hB.adjoint_smul, smul_apply, smul_smul, hc2, one_smul, map_smul, map_sub, map_smul,
        hB.adjoint_adjoint, neg_smul, sub_neg_eq_add]
    have hinner : A • (A • p.v) - A • hB.adjoint p.z p.v +
        (A • hB.adjoint p.z p.v + ‖p.z‖ ^ 2 • p.v) = (A ^ 2 + ‖p.z‖ ^ 2) • p.v := by
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel_left, smul_smul, ← sq, ← add_smul]
    rw [hadj_w, smul_smul, mul_comm A D⁻¹, ← smul_smul, smul_sub, ← smul_add, hinner, smul_smul,
      show A ^ 2 + ‖p.z‖ ^ 2 = D from rfl, inv_mul_cancel₀ hD.ne', one_smul]
  · rw [z_cayleyTransformInv, hχ]
    change (2 / (4 / D)) • ((2 / D) • p.z) = p.z
    rw [smul_smul, show 2 / (4 / D) * (2 / D) = 1 by field_simp [hD.ne']; ring, one_smul]
  · rw [logHeight_cayleyTransformInv, hχ, cayleyTransform_norm_sq,
      show (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = D from rfl,
      show (1 - (1 - 4 * height p / D)) / (4 / D) = height p by field_simp [hD.ne']; ring,
      log_height]

/-- Right-inverse identity `cayleyTransform B (cayleyTransformInv B w) = w` on the open unit ball.
-/
theorem cayleyTransform_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] {w : (V × Z) × ℝ}
    (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) :
    cayleyTransform B (cayleyTransformInv B w) = w := by
  let χ : ℝ := (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2
  have hχ : 0 < χ := chi_pos_of_abs_lt_one (abs_snd_lt_one_of_euclidNormSq_lt_one hw) w.1.2
  let p := cayleyTransformInv B w
  have ha : height p = (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / χ :=
    height_cayleyTransformInv B hw
  have hpv_sq : ‖p.v‖ ^ 2 = 4 * ‖w.1.1‖ ^ 2 / χ := by
    rw [show p.v = ((2 * (1 - w.2)) / χ) • w.1.1 + (2 / χ) • hB.adjoint w.1.2 w.1.1 from rfl,
      norm_linComb_adjoint_sq]
    have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
    field_simp [hχ.ne']; linear_combination 4 * ‖w.1.1‖ ^ 2 * hχ_def
  have hA : 1 + height p + ‖p.v‖ ^ 2 / 4 = 2 * (1 - w.2) / χ := by
    rw [ha, hpv_sq]
    have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
    field_simp [hχ.ne']; linear_combination hχ_def
  have hpz_sq : ‖p.z‖ ^ 2 = 4 * ‖w.1.2‖ ^ 2 / χ ^ 2 := by
    rw [show p.z = (2 / χ) • w.1.2 from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, div_pow]; ring
  have hD : (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = 4 / χ := by
    rw [hA, hpz_sq]
    have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
    field_simp [hχ.ne']; linear_combination 4 * hχ_def
  let A₀ : ℝ := 1 + height p + ‖p.v‖ ^ 2 / 4; let D₀ : ℝ := A₀ ^ 2 + ‖p.z‖ ^ 2
  have hD₀ : D₀ = 4 / χ := hD; have hA₀ : A₀ = 2 * (1 - w.2) / χ := hA
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change D₀⁻¹ • (A₀ • p.v - hB.adjoint p.z p.v) = w.1.1
    rw [hD₀, hA₀, show p.z = (2 / χ) • w.1.2 from rfl, hB.adjoint_smul, smul_apply]
    change (4 / χ)⁻¹ • ((2 * (1 - w.2) / χ) •
        (((2 * (1 - w.2)) / χ) • w.1.1 + (2 / χ) • hB.adjoint w.1.2 w.1.1) -
      (2 / χ) • hB.adjoint w.1.2
        (((2 * (1 - w.2)) / χ) • w.1.1 + (2 / χ) • hB.adjoint w.1.2 w.1.1)) = w.1.1
    have hadj_part : (2 / χ) • hB.adjoint w.1.2
        (((2 * (1 - w.2)) / χ) • w.1.1 + (2 / χ) • hB.adjoint w.1.2 w.1.1) =
        (2 / χ * (2 * (1 - w.2) / χ)) • hB.adjoint w.1.2 w.1.1 -
          (2 / χ * (2 / χ) * ‖w.1.2‖ ^ 2) • w.1.1 := by
      rw [map_add, map_smul, map_smul, hB.adjoint_adjoint, neg_smul, smul_add, smul_smul,
        smul_neg, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg]
    rw [hadj_part, smul_add, smul_smul, smul_smul, sub_sub_eq_add_sub,
      show (2 * (1 - w.2) / χ * (2 / χ)) • hB.adjoint w.1.2 w.1.1 =
        (2 / χ * (2 * (1 - w.2) / χ)) • hB.adjoint w.1.2 w.1.1 by ring_nf,
      add_right_comm, add_sub_cancel_right, ← add_smul, smul_smul]
    have hcoeff : (4 / χ)⁻¹ * (2 * (1 - w.2) / χ * (2 * (1 - w.2) / χ) +
        2 / χ * (2 / χ) * ‖w.1.2‖ ^ 2) = 1 := by
      have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
      field_simp [hχ.ne']; linear_combination 4 * hχ_def
    rw [hcoeff, one_smul]
  · change (2 / D₀) • p.z = w.1.2
    rw [hD₀, show p.z = (2 / χ) • w.1.2 from rfl, smul_smul,
      show 2 / (4 / χ) * (2 / χ) = 1 by field_simp [hχ.ne']; ring, one_smul]
  · change 1 - 2 * A₀ / D₀ = w.2
    rw [hD₀, hA₀]; field_simp [hχ.ne']; ring

/-- Under `cayleyTransform`, every unit-speed radial geodesic `geodesic B v τ` (`‖v‖₂² = 1`) maps
to the Euclidean ray `tanh(τ / 2) • v`. -/
@[simp] theorem cayleyTransform_geodesic (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {v : (V × Z) × ℝ}
    (hv : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 = 1) (τ : ℝ) :
    cayleyTransform B (geodesic B v τ) = Real.tanh (τ / 2) • v := by
  rw [geodesic_eq_cayleyTransformInv B hv τ]
  refine cayleyTransform_cayleyTransformInv B ?_
  have h1 := euclidNormSq_smul (Real.tanh (τ / 2)) v; dsimp only [euclidNormSq] at h1
  rw [hv, _root_.mul_one] at h1; linarith [Real.tanh_sq_lt_one (τ / 2)]

/-- Polar decomposition of any non-identity point `p ≠ 1` along a unit-speed radial geodesic. -/
private lemma exists_geodesic_of_ne_one (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    {p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)} (hp : p ≠ 1) :
    ∃ (r : ℝ) (v₀ : (V × Z) × ℝ) (L : ℝ),
      0 < r ∧ r < 1 ∧ r ^ 2 = euclidNormSq (cayleyTransform B p) ∧
      v₀ = r⁻¹ • cayleyTransform B p ∧ ‖v₀.1.1‖ ^ 2 + ‖v₀.1.2‖ ^ 2 + v₀.2 ^ 2 = 1 ∧
      0 < L ∧ Real.tanh (L / 2) = r ∧ p = geodesic B v₀ L := by
  have hw_ne : cayleyTransform B p ≠ 0 := fun hw0 ↦ hp (by
    rw [← cayleyTransformInv_cayleyTransform B p, hw0, cayleyTransformInv_zero])
  have hr_sq_pos : 0 < euclidNormSq (cayleyTransform B p) :=
    lt_of_le_of_ne (euclidNormSq_nonneg _) (Ne.symm (euclidNormSq_eq_zero_iff.not.mpr hw_ne))
  let r : ℝ := √(euclidNormSq (cayleyTransform B p))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_lt : r < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (euclidNormSq_nonneg _) (cayleyTransform_mem_unitBall B p)
  let v₀ : (V × Z) × ℝ := r⁻¹ • cayleyTransform B p
  have hv₀ : ‖v₀.1.1‖ ^ 2 + ‖v₀.1.2‖ ^ 2 + v₀.2 ^ 2 = 1 := by
    change euclidNormSq v₀ = 1
    rw [euclidNormSq_smul, inv_pow, Real.sq_sqrt (euclidNormSq_nonneg _),
      inv_mul_cancel₀ hr_sq_pos.ne']
  let L : ℝ := 2 * Real.artanh r
  have hL_pos : 0 < L := mul_pos two_pos (Real.artanh_pos ⟨hr_pos, hr_lt⟩)
  have htanh_L : Real.tanh (L / 2) = r := by
    rw [show L / 2 = Real.artanh r by dsimp [L]; ring]; exact Real.tanh_artanh ⟨by linarith, hr_lt⟩
  refine ⟨r, v₀, L, hr_pos, hr_lt, Real.sq_sqrt (euclidNormSq_nonneg _), rfl, hv₀, hL_pos,
    htanh_L, ?_⟩
  rw [geodesic_eq_cayleyTransformInv B hv₀ L, htanh_L,
    show r • v₀ = cayleyTransform B p by
      dsimp [v₀]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul],
    cayleyTransformInv_cayleyTransform]

/-- Continuity of `cayleyTransform B`. -/
theorem continuous_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B] :
    Continuous (cayleyTransform B) := by
  have hv : Continuous (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ p.v) :=
    continuous_fst.comp continuous_fst
  have hz : Continuous (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ p.z) :=
    continuous_snd.comp continuous_fst
  have ha : Continuous (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦ height p) := by
    simp_rw [height_def]; exact Real.continuous_exp.comp continuous_snd
  have hA : Continuous (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦
      1 + height p + ‖p.v‖ ^ 2 / 4) := (continuous_const.add ha).add ((hv.norm.pow 2).div_const 4)
  have hD : Continuous (fun p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ↦
      (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) := (hA.pow 2).add (hz.norm.pow 2)
  have hD_ne : ∀ p : DamekRicciHalfSpace V Z (fun x y ↦ B x y),
      (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 ≠ 0 := fun p ↦ by
    have : 0 < 1 + height p + ‖p.v‖ ^ 2 / 4 := by linarith [height_pos p, sq_nonneg ‖p.v‖]
    positivity
  have hadj := (hB.adjointCLM.continuous.comp hz).clm_apply hv
  exact (((hD.inv₀ hD_ne).smul ((hA.smul hv).sub hadj)).prodMk
    ((continuous_const.div hD hD_ne).smul hz)).prodMk
    (continuous_const.sub ((continuous_const.mul hA).div hD hD_ne))

/-- Continuity of `cayleyTransformInv B` on the open Euclidean unit ball. -/
theorem continuousOn_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] :
    ContinuousOn (cayleyTransformInv B)
      {w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1} := by
  let U : Set ((V × Z) × ℝ) := {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1}
  have hX : ContinuousOn (fun w : (V × Z) × ℝ ↦ w.1.1) U :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hZ : ContinuousOn (fun w : (V × Z) × ℝ ↦ w.1.2) U :=
    (continuous_snd.comp continuous_fst).continuousOn
  have ht : ContinuousOn (fun w : (V × Z) × ℝ ↦ w.2) U := continuous_snd.continuousOn
  have hχ : ContinuousOn (fun w : (V × Z) × ℝ ↦ (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2) U :=
    ((continuousOn_const.sub ht).pow 2).add (hZ.norm.pow 2)
  have hχ_ne : ∀ w ∈ U, (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 ≠ 0 := fun w hw ↦
    (chi_pos_of_abs_lt_one (abs_snd_lt_one_of_euclidNormSq_lt_one hw) w.1.2).ne'
  have hr : ContinuousOn (fun w : (V × Z) × ℝ ↦
      1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) U :=
    continuousOn_const.sub (((hX.norm.pow 2).add (hZ.norm.pow 2)).add (ht.pow 2))
  have hadj := (hB.adjointCLM.continuous.comp_continuousOn hZ).clm_apply hX
  have hlog : ContinuousOn (fun w : (V × Z) × ℝ ↦
      Real.log ((1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2))) U :=
    Real.continuousOn_log.comp (hr.div hχ hχ_ne) fun w hw ↦
      (div_pos (sub_pos.mpr hw)
        (chi_pos_of_abs_lt_one (abs_snd_lt_one_of_euclidNormSq_lt_one hw) w.1.2)).ne'
  change ContinuousOn (fun w : (V × Z) × ℝ ↦
    (((2 * (1 - w.2) / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) • w.1.1 +
        (2 / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) • hB.adjoint w.1.2 w.1.1,
      (2 / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)) • w.1.2),
    Real.log ((1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) / ((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2)))) U
  exact (((((continuousOn_const.mul (continuousOn_const.sub ht)).div hχ hχ_ne).smul hX).add
    ((continuousOn_const.div hχ hχ_ne).smul hadj)).prodMk
    ((continuousOn_const.div hχ hχ_ne).smul hZ)).prodMk hlog

/-- Global homeomorphism from `DamekRicciHalfSpace V Z (fun x y ↦ B x y)` onto the open Euclidean
unit ball `{w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1}` given by `cayleyTransform`.
-/
noncomputable def cayleyHomeomorph (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    DamekRicciHalfSpace V Z (fun x y ↦ B x y) ≃ₜ
      {w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1} where
  toFun p := ⟨cayleyTransform B p, cayleyTransform_mem_unitBall B p⟩
  invFun w := cayleyTransformInv B w.1
  left_inv p := cayleyTransformInv_cayleyTransform B p
  right_inv w := Subtype.ext (cayleyTransform_cayleyTransformInv B w.2)
  continuous_toFun := (continuous_cayleyTransform B).subtype_mk _
  continuous_invFun := (continuousOn_cayleyTransformInv B).comp_continuous
    continuous_subtype_val fun w ↦ w.2

end CayleyAndGeodesic

/-! ### 3. Exact Anker–Damek–Yacoub Riemannian Distance Formula -/

section DistanceFormula

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Left multiplication `q ↦ p * q` preserves the induced Riemannian distance on every
Damek–Ricci half-space. -/
theorem dist_mul_left (B : V →L[ℝ] V →L[ℝ] Z)
    (p q₁ q₂ : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    dist (p * q₁) (p * q₂) = dist q₁ q₂ := by
  let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
  dsimp only
  simpa only [leftTranslationIsom_apply] using
    (IsometryClass.isometry (leftTranslationIsom B p)).dist_eq q₁ q₂

/-- Left-invariance of `riemannianDist B`. -/
@[simp] theorem riemannianDist_mul_left (B : V →L[ℝ] V →L[ℝ] Z)
    (p q₁ q₂ : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    riemannianDist B (p * q₁) (p * q₂) = riemannianDist B q₁ q₂ :=
  dist_mul_left B p q₁ q₂

private lemma tangentSpaceCastModel_mfderiv_curve {B : V →L[ℝ] V →L[ℝ] Z}
    {γ : ℝ → DamekRicciHalfSpace V Z (fun x y ↦ B x y)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ t) :
    tangentSpaceCastModel 𝓘(ℝ, (V × Z) × ℝ) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ t 1) = deriv (toProd B ∘ γ) t := by
  let c : ℝ → (V × Z) × ℝ := toProd B ∘ γ
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) c t := hγ
  have hcast := hc.tangentSpaceCastModel_mfderiv_apply (1 : TangentSpace 𝓘(ℝ, ℝ) t)
  rwa [show writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) t c = c by
    funext s; simp [writtenInExtChartAt]] at hcast

private lemma riemannian_norm_sq_mfderiv_curve {B : V →L[ℝ] V →L[ℝ] Z}
    {γ : ℝ → DamekRicciHalfSpace V Z (fun x y ↦ B x y)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ t) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ t 1‖ ^ 2 =
      Real.exp (-(γ t).logHeight) * ‖(deriv (toProd B ∘ γ) t).1.1‖ ^ 2 +
        Real.exp (-2 * (γ t).logHeight) *
          ‖(deriv (toProd B ∘ γ) t).1.2 -
            (1 / 2 : ℝ) • B (γ t).v (deriv (toProd B ∘ γ) t).1.1‖ ^ 2 +
        (deriv (toProd B ∘ γ) t).2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, tangentSpaceCastModel_mfderiv_curve hγ,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq]

private lemma contMDiff_geodesic_scaled (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] {v : (V × Z) × ℝ}
    (hv : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 = 1) (L : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) 1 (fun s : ℝ ↦ geodesic B v (s * L)) := by
  have hθ : ContDiff ℝ 1 (fun s : ℝ ↦ Real.tanh ((s * L) / 2)) :=
    Real.contDiff_tanh.comp ((contDiff_id.mul contDiff_const).div_const 2)
  have hχ : ContDiff ℝ 1 (fun s : ℝ ↦
      (1 - v.2 * Real.tanh ((s * L) / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh ((s * L) / 2) ^ 2) :=
    ((contDiff_const.sub (contDiff_const.mul hθ)).pow 2).add (contDiff_const.mul (hθ.pow 2))
  have hχ_ne : ∀ s : ℝ,
      (1 - v.2 * Real.tanh ((s * L) / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh ((s * L) / 2) ^ 2 ≠ 0 :=
    fun s ↦ (geodesic_chi_pos hv.le (s * L)).ne'
  have hnum : ContDiff ℝ 1 (fun s : ℝ ↦ 1 - Real.tanh ((s * L) / 2) ^ 2) :=
    contDiff_const.sub (hθ.pow 2)
  have hquot_ne : ∀ s : ℝ, (1 - Real.tanh ((s * L) / 2) ^ 2) /
      ((1 - v.2 * Real.tanh ((s * L) / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh ((s * L) / 2) ^ 2) ≠ 0 :=
    fun s ↦ (div_pos (sub_pos.mpr (Real.tanh_sq_lt_one _)) (geodesic_chi_pos hv.le (s * L))).ne'
  have hc1 : ContDiff ℝ 1 (fun s : ℝ ↦
      (2 * Real.tanh ((s * L) / 2) * (1 - v.2 * Real.tanh ((s * L) / 2))) /
        ((1 - v.2 * Real.tanh ((s * L) / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh ((s * L) / 2) ^ 2)) :=
    ((contDiff_const.mul hθ).mul (contDiff_const.sub (contDiff_const.mul hθ))).div hχ hχ_ne
  have hc2 : ContDiff ℝ 1 (fun s : ℝ ↦ (2 * Real.tanh ((s * L) / 2) ^ 2) /
      ((1 - v.2 * Real.tanh ((s * L) / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh ((s * L) / 2) ^ 2)) :=
    (contDiff_const.mul (hθ.pow 2)).div hχ hχ_ne
  have hc3 : ContDiff ℝ 1 (fun s : ℝ ↦ (2 * Real.tanh ((s * L) / 2)) /
      ((1 - v.2 * Real.tanh ((s * L) / 2)) ^ 2 + ‖v.1.2‖ ^ 2 * Real.tanh ((s * L) / 2) ^ 2)) :=
    (contDiff_const.mul hθ).div hχ hχ_ne
  have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ toProd B (geodesic B v (s * L))) :=
    (((hc1.smul contDiff_const).add (hc2.smul contDiff_const)).prodMk
      (hc3.smul contDiff_const)).prodMk ((hnum.div hχ hχ_ne).log hquot_ne)
  exact hcd.contMDiff

/-- Every rescaled radial geodesic `s ↦ geodesic B v (s * L)` (`‖v‖₂² = 1`) has constant
Riemannian speed `|L|` everywhere. -/
private lemma norm_mfderiv_geodesic_scaled (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] {v : (V × Z) × ℝ}
    (hv : ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 = 1) (L s : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) (fun τ ↦ geodesic B v (τ * L)) s 1‖ = |L| := by
  let γ : ℝ → DamekRicciHalfSpace V Z (fun x y ↦ B x y) := fun τ ↦ geodesic B v (τ * L)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ s :=
    ((contMDiff_geodesic_scaled B hv L).mdifferentiable one_ne_zero) s
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg L)).mp ?_
  rw [sq_abs, riemannian_norm_sq_mfderiv_curve hmd]
  let θf : ℝ → ℝ := fun τ ↦ Real.tanh ((τ * L) / 2)
  let θ : ℝ := θf s; let dθ : ℝ := (L / 2) * (1 - θ ^ 2)
  have hθ_lt : 0 < 1 - θ ^ 2 := sub_pos.mpr (Real.tanh_sq_lt_one _)
  have hdθ : HasDerivAt θf dθ s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (τ * L) / 2) (L / 2) s := by
      simpa [mul_div_assoc] using ((hasDerivAt_id s).mul_const L).div_const 2
    refine ((Real.hasDerivAt_tanh ((s * L) / 2)).comp s hlin).congr_deriv ?_
    rw [← Real.one_sub_tanh_sq]; dsimp [dθ, θ, θf]; ring
  have hdθ_sq : HasDerivAt (fun τ ↦ θf τ ^ 2) (2 * θ * dθ) s :=
    (hdθ.pow 2).congr_deriv (by dsimp [θ]; ring)
  let χf : ℝ → ℝ := fun τ ↦ (1 - v.2 * θf τ) ^ 2 + ‖v.1.2‖ ^ 2 * θf τ ^ 2
  let χ : ℝ := χf s
  have hχ_pos : 0 < χ := geodesic_chi_pos hv.le (s * L)
  let dχ : ℝ := (-2 * v.2 * (1 - v.2 * θ) + 2 * ‖v.1.2‖ ^ 2 * θ) * dθ
  have ha_sub : HasDerivAt (fun τ ↦ 1 - v.2 * θf τ) (-(v.2 * dθ)) s := by
    simpa using (hdθ.const_mul v.2).const_sub 1
  have hdχ : HasDerivAt χf dχ s :=
    ((ha_sub.pow 2).add (hdθ_sq.const_mul (‖v.1.2‖ ^ 2))).congr_deriv (by dsimp [dχ, θ]; ring)
  let pf : ℝ → ℝ := fun τ ↦ 2 * θf τ * (1 - v.2 * θf τ); let qf : ℝ → ℝ := fun τ ↦ 2 * θf τ ^ 2
  let dp : ℝ := (2 - 4 * v.2 * θ) * dθ; let dq : ℝ := 4 * θ * dθ
  have hdp : HasDerivAt pf dp s :=
    ((hdθ.const_mul 2).mul ha_sub).congr_deriv (by dsimp [dp, θ]; ring)
  have hdq : HasDerivAt qf dq s := (hdθ_sq.const_mul 2).congr_deriv (by dsimp [dq]; ring)
  let α' : ℝ := (dp * χ - pf s * dχ) / χ ^ 2; let β' : ℝ := (dq * χ - qf s * dχ) / χ ^ 2
  let ζ' : ℝ := (2 * dθ * χ - 2 * θ * dχ) / χ ^ 2
  let u' : ℝ := (-2 * θ * dθ) / (1 - θ ^ 2) - dχ / χ
  have hdv : HasDerivAt (fun τ ↦ (pf τ / χf τ) • v.1.1 + (qf τ / χf τ) • hB.adjoint v.1.2 v.1.1)
      (α' • v.1.1 + β' • hB.adjoint v.1.2 v.1.1) s :=
    ((hdp.div hdχ hχ_pos.ne').smul_const v.1.1).add
      ((hdq.div hdχ hχ_pos.ne').smul_const (hB.adjoint v.1.2 v.1.1))
  have hdz : HasDerivAt (fun τ ↦ ((2 * θf τ) / χf τ) • v.1.2) (ζ' • v.1.2) s :=
    ((hdθ.const_mul 2).div hdχ hχ_pos.ne').smul_const v.1.2
  have hdu : HasDerivAt (fun τ ↦ Real.log ((1 - θf τ ^ 2) / χf τ)) u' s := by
    rw [show (fun τ ↦ Real.log ((1 - θf τ ^ 2) / χf τ)) =
      fun τ ↦ Real.log (1 - θf τ ^ 2) - Real.log (χf τ) by
        ext τ; exact Real.log_div (sub_pos.mpr (Real.tanh_sq_lt_one _)).ne'
          (geodesic_chi_pos hv.le (τ * L)).ne']
    exact (((hdθ_sq.const_sub 1).congr_deriv (by ring)).log hθ_lt.ne').sub (hdχ.log hχ_pos.ne')
  have hdγ : HasDerivAt (toProd B ∘ γ)
      ((α' • v.1.1 + β' • hB.adjoint v.1.2 v.1.1, ζ' • v.1.2), u') s :=
    (hdv.prodMk hdz).prodMk hdu
  rw [hdγ.deriv]
  have hexp1 : Real.exp (-(γ s).logHeight) = χ / (1 - θ ^ 2) := by
    rw [Real.exp_neg, ← height_def, height_geodesic B hv.le (s * L), inv_div]
  have hexp2 : Real.exp (-2 * (γ s).logHeight) = (χ / (1 - θ ^ 2)) ^ 2 := by
    rw [show -2 * (γ s).logHeight = -(γ s).logHeight + -(γ s).logHeight by ring,
      Real.exp_add, hexp1, ← sq (χ / (1 - θ ^ 2))]
  have hbr : B (γ s).v (α' • v.1.1 + β' • hB.adjoint v.1.2 v.1.1) =
      (((pf s / χ) * β' - (qf s / χ) * α') * ‖v.1.1‖ ^ 2) • v.1.2 := by
    change B ((pf s / χ) • v.1.1 + (qf s / χ) • hB.adjoint v.1.2 v.1.1)
      (α' • v.1.1 + β' • hB.adjoint v.1.2 v.1.1) = _
    have hJX : B (hB.adjoint v.1.2 v.1.1) v.1.1 = -(‖v.1.1‖ ^ 2 • v.1.2) := by
      rw [hB.skew_symm, hB.bracket_adjoint_self]
    simp only [map_add, map_smul, add_apply, smul_apply, hB.skew, hB.bracket_adjoint_self,
      hJX, smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    rw [← neg_smul, ← add_smul]; congr 1; ring
  have hz_term : ‖ζ' • v.1.2 - (1 / 2 : ℝ) •
      B (γ s).v (α' • v.1.1 + β' • hB.adjoint v.1.2 v.1.1)‖ ^ 2 =
      (ζ' - (1 / 2 : ℝ) * (((pf s / χ) * β' - (qf s / χ) * α') * ‖v.1.1‖ ^ 2)) ^ 2 *
        ‖v.1.2‖ ^ 2 := by
    rw [hbr, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hexp1, hexp2, norm_linComb_adjoint_sq, hz_term,
    show ‖v.1.1‖ ^ 2 = 1 - ‖v.1.2‖ ^ 2 - v.2 ^ 2 by linarith [hv]]
  dsimp only [α', β', ζ', u', dp, dq, dχ, dθ, pf, qf]
  have hχ_def : (1 - v.2 * θ) ^ 2 + ‖v.1.2‖ ^ 2 * θ ^ 2 = χ := rfl
  field_simp [hχ_pos.ne', hθ_lt.ne']; rw [← hχ_def]; ring

private lemma distPotential_eq_cosh_form {B : V →L[ℝ] V →L[ℝ] Z}
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    distPotential (toProd B p) =
      (Real.cosh (p.logHeight / 2) + ‖p.v‖ ^ 2 / (8 * Real.exp (p.logHeight / 2))) ^ 2 +
        ‖p.z‖ ^ 2 / (4 * Real.exp p.logHeight) := by
  change ((1 + Real.exp p.logHeight + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) /
      (4 * Real.exp p.logHeight) = _
  have he1 : 0 < Real.exp (p.logHeight / 2) := Real.exp_pos _
  have he2 : Real.exp (p.logHeight / 2) ^ 2 = Real.exp p.logHeight := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hch : Real.cosh (p.logHeight / 2) =
      (1 + Real.exp p.logHeight) / (2 * Real.exp (p.logHeight / 2)) := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [he1.ne']; rw [he2]; ring
  rw [hch, ← he2]; field_simp [he1.ne']; ring

private lemma sq_sum_three_le (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) ^ 2 ≤
      (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) := by
  nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * y₃ - x₃ * y₁),
    sq_nonneg (x₂ * y₃ - x₃ * y₂)]

private noncomputable def distPotentialDeriv (q dq : (V × Z) × ℝ) : ℝ :=
  let A : ℝ := 1 + Real.exp q.2 + ‖q.1.1‖ ^ 2 / 4
  let D : ℝ := A ^ 2 + ‖q.1.2‖ ^ 2
  (2 * A * (Real.exp q.2 * dq.2 + ⟪q.1.1, dq.1.1⟫_ℝ / 2) + 2 * ⟪q.1.2, dq.1.2⟫_ℝ - D * dq.2) /
    (4 * Real.exp q.2)

private lemma hasDerivAt_distPotential_comp {vx : ℝ → V} {zx : ℝ → Z} {ux : ℝ → ℝ}
    {dv : V} {dz : Z} {du t : ℝ}
    (hdv : HasDerivAt vx dv t) (hdz : HasDerivAt zx dz t) (hdu : HasDerivAt ux du t) :
    HasDerivAt (fun s ↦ distPotential ((vx s, zx s), ux s))
      (distPotentialDeriv ((vx t, zx t), ux t) ((dv, dz), du)) t := by
  have hnv : HasDerivAt (fun s ↦ ‖vx s‖ ^ 2) (2 * ⟪vx t, dv⟫_ℝ) t := by
    have h := HasDerivAt.inner ℝ hdv hdv; simp only [real_inner_self_eq_norm_sq] at h
    exact h.congr_deriv (by rw [real_inner_comm dv (vx t)]; ring)
  have hnz : HasDerivAt (fun s ↦ ‖zx s‖ ^ 2) (2 * ⟪zx t, dz⟫_ℝ) t := by
    have h := HasDerivAt.inner ℝ hdz hdz; simp only [real_inner_self_eq_norm_sq] at h
    exact h.congr_deriv (by rw [real_inner_comm dz (zx t)]; ring)
  have ha_t : HasDerivAt (fun s ↦ Real.exp (ux s)) (Real.exp (ux t) * du) t := by
    simpa [mul_comm] using hdu.exp
  have hA_t : HasDerivAt (fun s ↦ 1 + Real.exp (ux s) + ‖vx s‖ ^ 2 / 4)
      (Real.exp (ux t) * du + ⟪vx t, dv⟫_ℝ / 2) t :=
    ((ha_t.const_add 1).add (hnv.div_const 4)).congr_deriv (by ring)
  have hD_t : HasDerivAt (fun s ↦ (1 + Real.exp (ux s) + ‖vx s‖ ^ 2 / 4) ^ 2 + ‖zx s‖ ^ 2)
      (2 * (1 + Real.exp (ux t) + ‖vx t‖ ^ 2 / 4) *
        (Real.exp (ux t) * du + ⟪vx t, dv⟫_ℝ / 2) + 2 * ⟪zx t, dz⟫_ℝ) t :=
    ((hA_t.pow 2).add hnz).congr_deriv (by ring)
  have hexp_pos : 0 < Real.exp (ux t) := Real.exp_pos _
  refine (hD_t.div (ha_t.const_mul 4) (by positivity)).congr_deriv ?_
  dsimp only [distPotentialDeriv]; field_simp [hexp_pos.ne']

/-- Pointwise Riemannian Cauchy–Schwarz bound on the directional derivative of `distPotential`. -/
private lemma sq_two_mul_distPotentialDeriv_le {B : V →L[ℝ] V →L[ℝ] Z}
    [hB : DamekRicci.IsHTypeBracket B] (q dq : (V × Z) × ℝ) :
    (2 * distPotentialDeriv q dq) ^ 2 ≤
      4 * distPotential q * (distPotential q - 1) *
        (Real.exp (-q.2) * ‖dq.1.1‖ ^ 2 +
          Real.exp (-2 * q.2) * ‖dq.1.2 - (1 / 2 : ℝ) • B q.1.1 dq.1.1‖ ^ 2 + dq.2 ^ 2) := by
  let a : ℝ := Real.exp q.2; have ha : 0 < a := Real.exp_pos q.2
  let ehalf : ℝ := Real.exp (q.2 / 2); have hehalf : 0 < ehalf := Real.exp_pos _
  have hehalf_sq : ehalf ^ 2 = a := by dsimp [ehalf, a]; rw [sq, ← Real.exp_add]; ring_nf
  let A : ℝ := 1 + a + ‖q.1.1‖ ^ 2 / 4; let D : ℝ := A ^ 2 + ‖q.1.2‖ ^ 2
  let ξ : V := Real.exp (-q.2 / 2) • dq.1.1
  let η : Z := Real.exp (-q.2) • (dq.1.2 - (1 / 2 : ℝ) • B q.1.1 dq.1.1)
  have hw_v : dq.1.1 = ehalf • ξ := by
    dsimp [ehalf, ξ]; rw [smul_smul, ← Real.exp_add, show q.2 / 2 + -q.2 / 2 = 0 by ring,
      Real.exp_zero, one_smul]
  have hw_z : dq.1.2 = a • η + ((1 / 2 : ℝ) * ehalf) • B q.1.1 ξ := by
    have hη : a • η = dq.1.2 - (1 / 2 : ℝ) • B q.1.1 dq.1.1 := by
      dsimp [a, η]; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [hη, show ((1 / 2 : ℝ) * ehalf) • B q.1.1 ξ = (1 / 2 : ℝ) • B q.1.1 dq.1.1 by
      rw [← smul_smul, ← map_smul, ← hw_v], sub_add_cancel]
  have hriem : Real.exp (-q.2) * ‖dq.1.1‖ ^ 2 +
      Real.exp (-2 * q.2) * ‖dq.1.2 - (1 / 2 : ℝ) • B q.1.1 dq.1.1‖ ^ 2 + dq.2 ^ 2 =
      ‖ξ‖ ^ 2 + ‖η‖ ^ 2 + dq.2 ^ 2 := by
    have hn1 : ‖ξ‖ ^ 2 = Real.exp (-q.2) * ‖dq.1.1‖ ^ 2 := by
      dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq,
        ← Real.exp_add]; congr 2; ring
    have hn2 : ‖η‖ ^ 2 = Real.exp (-2 * q.2) * ‖dq.1.2 - (1 / 2 : ℝ) • B q.1.1 dq.1.1‖ ^ 2 := by
      dsimp [η]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq,
        ← Real.exp_add]; congr 2; ring
    rw [hn1, hn2]
  rw [hriem]
  have hnum_eq : 4 * a * distPotentialDeriv q dq =
      ehalf * ⟪A • q.1.1 + hB.adjoint q.1.2 q.1.1, ξ⟫_ℝ +
        2 * a * ⟪q.1.2, η⟫_ℝ + (2 * A * a - D) * dq.2 := by
    have hexp_F : 4 * a * distPotentialDeriv q dq =
        2 * A * (a * dq.2 + ⟪q.1.1, dq.1.1⟫_ℝ / 2) + 2 * ⟪q.1.2, dq.1.2⟫_ℝ - D * dq.2 := by
      dsimp [distPotentialDeriv, A, D, a]; field_simp [ha.ne']
    have hv_in : ⟪q.1.1, dq.1.1⟫_ℝ = ehalf * ⟪q.1.1, ξ⟫_ℝ := by
      conv_lhs => rw [hw_v]; exact real_inner_smul_right _ _ _
    have hz1 : ⟪q.1.2, a • η⟫_ℝ = a * ⟪q.1.2, η⟫_ℝ := real_inner_smul_right _ _ _
    have hz2 : ⟪q.1.2, ((1 / 2 : ℝ) * ehalf) • B q.1.1 ξ⟫_ℝ =
        ((1 / 2 : ℝ) * ehalf) * ⟪hB.adjoint q.1.2 q.1.1, ξ⟫_ℝ := by
      rw [real_inner_smul_right, ← hB.inner_adjoint_left]
    have hz_in : ⟪q.1.2, dq.1.2⟫_ℝ =
        a * ⟪q.1.2, η⟫_ℝ + ((1 / 2 : ℝ) * ehalf) * ⟪hB.adjoint q.1.2 q.1.1, ξ⟫_ℝ := by
      conv_lhs => rw [hw_z, inner_add_right, hz1, hz2]
    rw [hexp_F, hv_in, hz_in, inner_add_left, real_inner_smul_left]; ring
  have hcs1 : |4 * a * distPotentialDeriv q dq| ≤
      ehalf * ‖A • q.1.1 + hB.adjoint q.1.2 q.1.1‖ * ‖ξ‖ +
        (2 * a * ‖q.1.2‖) * ‖η‖ + |2 * A * a - D| * |dq.2| := by
    rw [hnum_eq]
    have h1 : |ehalf * ⟪A • q.1.1 + hB.adjoint q.1.2 q.1.1, ξ⟫_ℝ| ≤
        ehalf * ‖A • q.1.1 + hB.adjoint q.1.2 q.1.1‖ * ‖ξ‖ := by
      rw [abs_mul, abs_of_pos hehalf, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hehalf.le
    have h2 : |2 * a * ⟪q.1.2, η⟫_ℝ| ≤ (2 * a * ‖q.1.2‖) * ‖η‖ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a), mul_assoc (2 * a)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    linarith [abs_mul (2 * A * a - D) dq.2, abs_add_le
      (ehalf * ⟪A • q.1.1 + hB.adjoint q.1.2 q.1.1, ξ⟫_ℝ + 2 * a * ⟪q.1.2, η⟫_ℝ)
      ((2 * A * a - D) * dq.2),
      abs_add_le (ehalf * ⟪A • q.1.1 + hB.adjoint q.1.2 q.1.1, ξ⟫_ℝ) (2 * a * ⟪q.1.2, η⟫_ℝ)]
  have hcs2 := sq_sum_three_le
    (ehalf * ‖A • q.1.1 + hB.adjoint q.1.2 q.1.1‖) (2 * a * ‖q.1.2‖) |2 * A * a - D| ‖ξ‖ ‖η‖ |dq.2|
  have hcoef_sum : (ehalf * ‖A • q.1.1 + hB.adjoint q.1.2 q.1.1‖) ^ 2 +
      (2 * a * ‖q.1.2‖) ^ 2 + |2 * A * a - D| ^ 2 =
      16 * a ^ 2 * distPotential q * (distPotential q - 1) := by
    rw [mul_pow, hehalf_sq, show ‖A • q.1.1 + hB.adjoint q.1.2 q.1.1‖ ^ 2 =
      (A ^ 2 + 1 ^ 2 * ‖q.1.2‖ ^ 2) * ‖q.1.1‖ ^ 2 from by
        simpa using norm_linComb_adjoint_sq (B := B) A 1 q.1.2 q.1.1, sq_abs]
    have hD_rel : A ^ 2 + ‖q.1.2‖ ^ 2 = D := rfl
    have hA_rel : 4 * A - ‖q.1.1‖ ^ 2 = 4 + 4 * a := by dsimp [A]; ring
    have hF_rel : 4 * a * distPotential q = D := by
      dsimp [distPotential, D, A, a]; field_simp [ha.ne']
    calc a * ((A ^ 2 + 1 ^ 2 * ‖q.1.2‖ ^ 2) * ‖q.1.1‖ ^ 2) + (2 * a * ‖q.1.2‖) ^ 2 +
          (2 * A * a - D) ^ 2 = D * (D - 4 * a) := by
          linear_combination (a * ‖q.1.1‖ ^ 2 + 4 * a ^ 2) * hD_rel - a * D * hA_rel
      _ = (4 * a * distPotential q) * (4 * a * distPotential q - 4 * a) := by rw [← hF_rel]
      _ = 16 * a ^ 2 * distPotential q * (distPotential q - 1) := by ring
  have h16 : (4 * a ^ 2) * (2 * distPotentialDeriv q dq) ^ 2 ≤
      (4 * a ^ 2) * (4 * distPotential q * (distPotential q - 1) *
        (‖ξ‖ ^ 2 + ‖η‖ ^ 2 + dq.2 ^ 2)) := by
    rw [show (4 * a ^ 2) * (2 * distPotentialDeriv q dq) ^ 2 =
        |4 * a * distPotentialDeriv q dq| ^ 2 by rw [sq_abs]; ring,
      show (4 * a ^ 2) * (4 * distPotential q * (distPotential q - 1) *
        (‖ξ‖ ^ 2 + ‖η‖ ^ 2 + dq.2 ^ 2)) =
        (16 * a ^ 2 * distPotential q * (distPotential q - 1)) *
          (‖ξ‖ ^ 2 + ‖η‖ ^ 2 + |dq.2| ^ 2) by rw [sq_abs]; ring, ← hcoef_sum]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs1 2).trans hcs2
  exact le_of_mul_le_mul_left h16 (by positivity)

/-- Regularized lower-bound potential `arcosh (2 * distPotential - 1 + ε)` along any `C¹` curve. -/
private lemma arcosh_eps_le_pathELength {B : V →L[ℝ] V →L[ℝ] Z} [DamekRicci.IsHTypeBracket B]
    {p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)}
    {γ : ℝ → DamekRicciHalfSpace V Z (fun x y ↦ B x y)}
    (h0 : γ 0 = 1) (h1 : γ 1 = p)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) 1 γ (Icc 0 1))
    (htop : Manifold.pathELength 𝓘(ℝ, (V × Z) × ℝ) γ 0 1 ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Real.arcosh (2 * distPotential (toProd B p) - 1 + ε) - Real.arcosh (1 + ε) ≤
      (Manifold.pathELength 𝓘(ℝ, (V × Z) × ℝ) γ 0 1).toReal := by
  let c : ℝ → (V × Z) × ℝ := toProd B ∘ γ
  have hc_cd : ContDiffOn ℝ 1 c (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) 1 c (Icc 0 1))
  let vx : ℝ → V := fun t ↦ (c t).1.1; let zx : ℝ → Z := fun t ↦ (c t).1.2
  let ux : ℝ → ℝ := fun t ↦ (c t).2
  have hv_cd : ContDiffOn ℝ 1 vx (Icc 0 1) := ((ContinuousLinearMap.fst ℝ V Z).comp
    (ContinuousLinearMap.fst ℝ (V × Z) ℝ)).contDiff.comp_contDiffOn hc_cd
  have hz_cd : ContDiffOn ℝ 1 zx (Icc 0 1) := ((ContinuousLinearMap.snd ℝ V Z).comp
    (ContinuousLinearMap.fst ℝ (V × Z) ℝ)).contDiff.comp_contDiffOn hc_cd
  have hu_cd : ContDiffOn ℝ 1 ux (Icc 0 1) :=
    (ContinuousLinearMap.snd ℝ (V × Z) ℝ).contDiff.comp_contDiffOn hc_cd
  let G : ℝ → ℝ := fun t ↦ 2 * distPotential (c t) - 1
  let g : ℝ → ℝ := fun t ↦ Real.arcosh (G t + ε)
  have hG_gt_one : ∀ t, 1 < G t + ε := fun t ↦ by dsimp [G]; linarith [one_le_distPotential (c t)]
  let dvec : ℝ → (V × Z) × ℝ := fun t ↦
    ((derivWithin vx (Icc 0 1) t, derivWithin zx (Icc 0 1) t), derivWithin ux (Icc 0 1) t)
  let g' : ℝ → ℝ := fun t ↦ (2 * distPotentialDeriv (c t) (dvec t)) / √((G t + ε) ^ 2 - 1)
  have ha_c : ContinuousOn (fun t ↦ Real.exp (ux t)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn hu_cd.continuousOn
  have hden_ne : ∀ t ∈ Icc (0 : ℝ) 1, 4 * Real.exp (ux t) ≠ 0 :=
    fun t _ ↦ mul_ne_zero four_ne_zero (Real.exp_pos (ux t)).ne'
  have hA_c : ContinuousOn (fun t ↦ 1 + Real.exp (ux t) + ‖vx t‖ ^ 2 / 4) (Icc 0 1) :=
    (continuousOn_const.add ha_c).add ((hv_cd.continuousOn.norm.pow 2).div_const 4)
  have hD_c : ContinuousOn (fun t ↦
      (1 + Real.exp (ux t) + ‖vx t‖ ^ 2 / 4) ^ 2 + ‖zx t‖ ^ 2) (Icc 0 1) :=
    (hA_c.pow 2).add (hz_cd.continuousOn.norm.pow 2)
  have hGc : ContinuousOn (fun t ↦ G t + ε) (Icc 0 1) :=
    ((continuousOn_const.mul (hD_c.div (continuousOn_const.mul ha_c) hden_ne)).sub
      continuousOn_const).add continuousOn_const
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    Real.continuousOn_arcosh.comp hGc fun t _ ↦ (hG_gt_one t).le
  have hg'_cont : ContinuousOn g' (Icc 0 1) := by
    have hdv_c := hv_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdz_c := hz_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdu_c := hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hF'_c : ContinuousOn (fun t ↦ distPotentialDeriv (c t) (dvec t)) (Icc 0 1) :=
      ((((continuousOn_const.mul hA_c).mul
          ((ha_c.mul hdu_c).add ((hv_cd.continuousOn.inner hdv_c).div_const 2))).add
        (continuousOn_const.mul (hz_cd.continuousOn.inner hdz_c))).sub
        (hD_c.mul hdu_c)).div (continuousOn_const.mul ha_c) hden_ne
    exact (continuousOn_const.mul hF'_c).div (((hGc.pow 2).sub continuousOn_const).sqrt)
      fun t _ ↦ (Real.sqrt_pos.mpr (by nlinarith [hG_gt_one t])).ne'
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdv_t := ((hv_cd.differentiableOn one_ne_zero t htIcc).differentiableAt
      hnhds).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hnhds).symm
    have hdz_t := ((hz_cd.differentiableOn one_ne_zero t htIcc).differentiableAt
      hnhds).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hnhds).symm
    have hdu_t := ((hu_cd.differentiableOn one_ne_zero t htIcc).differentiableAt
      hnhds).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hnhds).symm
    have hF_t := hasDerivAt_distPotential_comp hdv_t hdz_t hdu_t
    have hG_t : HasDerivAt (fun s ↦ G s + ε) (2 * distPotentialDeriv (c t) (dvec t)) t :=
      (((hF_t.const_mul 2).sub_const 1).add_const ε).congr_deriv (by ring)
    have harc := HasDerivAt.comp t (Real.hasDerivAt_arcosh (hG_gt_one t)) hG_t
    change HasDerivAt g _ t at harc
    exact harc.congr_deriv (by dsimp [g']; ring)
  have hpw : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖g' t‖ₑ ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ t 1‖ₑ := fun t ht ↦ by
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ t :=
      ((hγ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt hnhds
    have hc_diff : DifferentiableAt ℝ c t :=
      (hc_cd.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds
    have hdvec_eq : dvec t = deriv c t := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · dsimp [dvec]; rw [derivWithin_of_mem_nhds hnhds]
        exact (((ContinuousLinearMap.fst ℝ V Z).comp
          (ContinuousLinearMap.fst ℝ (V × Z) ℝ)).hasFDerivAt.comp_hasDerivAt
            t hc_diff.hasDerivAt).deriv
      · dsimp [dvec]; rw [derivWithin_of_mem_nhds hnhds]
        exact (((ContinuousLinearMap.snd ℝ V Z).comp
          (ContinuousLinearMap.fst ℝ (V × Z) ℝ)).hasFDerivAt.comp_hasDerivAt
            t hc_diff.hasDerivAt).deriv
      · dsimp [dvec]; rw [derivWithin_of_mem_nhds hnhds]
        exact ((ContinuousLinearMap.snd ℝ (V × Z) ℝ).hasFDerivAt.comp_hasDerivAt
          t hc_diff.hasDerivAt).deriv
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_)
    rw [sq_abs, riemannian_norm_sq_mfderiv_curve hmd]
    have hrad : 0 < (G t + ε) ^ 2 - 1 := by nlinarith [hG_gt_one t]
    dsimp only [g']; rw [hdvec_eq, div_pow, Real.sq_sqrt hrad.le, div_le_iff₀ hrad]
    refine (sq_two_mul_distPotentialDeriv_le (B := B) (c t) (deriv c t)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by dsimp only [G]; nlinarith [one_le_distPotential (c t)])
      (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv
    (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hg0 : g 0 = Real.arcosh (1 + ε) := by
    have hc0 : c 0 = ((0, 0), 0) := by
      change toProd B (γ 0) = ((0, 0), 0); rw [h0]
      exact Prod.ext (Prod.ext (v_one (B := B)) (z_one (B := B))) (logHeight_one (B := B))
    dsimp only [g, G, distPotential]; rw [hc0]; simp; norm_num
  have hg1 : g 1 = Real.arcosh (2 * distPotential (toProd B p) - 1 + ε) := by
    dsimp [g, G, c]; rw [h1]
  have hint_Ioo : IntegrableOn g' (Ioo 0 1) volume := by
    have h : IntegrableOn g' (Ioc 0 1) volume :=
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one).1
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at h
  have hle_enn : ENNReal.ofReal (g 1 - g 0) ≤ Manifold.pathELength 𝓘(ℝ, (V × Z) × ℝ) γ 0 1 := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    exact ((ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (norm_integral_le_integral_norm g'))).trans_eq
      (ofReal_integral_norm_eq_lintegral_eNorm hint_Ioo)).trans
      (setLIntegral_mono' measurableSet_Ioo hpw)
  rw [← hg1, ← hg0]; exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle_enn

private lemma arcosh_le_riemannianEDist_one {B : V →L[ℝ] V →L[ℝ] Z} [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    ENNReal.ofReal (Real.arcosh (2 * distPotential (toProd B p) - 1)) ≤
      Manifold.riemannianEDist 𝓘(ℝ, (V × Z) × ℝ) 1 p := by
  apply Manifold.le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  by_cases htop : Manifold.pathELength 𝓘(ℝ, (V × Z) × ℝ) γ 0 1 = ⊤
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hge1 : 1 ≤ 2 * distPotential (toProd B p) - 1 := by
    linarith [one_le_distPotential (toProd B p)]
  have hcont : ContinuousOn (fun ε : ℝ ↦
      Real.arcosh (2 * distPotential (toProd B p) - 1 + ε) - Real.arcosh (1 + ε)) (Ici 0) :=
    (Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
      fun ε hε ↦ show 1 ≤ _ + ε by linarith [hge1, mem_Ici.mp hε]).sub
      (Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
      fun ε hε ↦ show 1 ≤ 1 + ε by linarith [mem_Ici.mp hε])
  have htend : Tendsto (fun ε : ℝ ↦
      Real.arcosh (2 * distPotential (toProd B p) - 1 + ε) - Real.arcosh (1 + ε))
      (𝓝[>] 0) (𝓝 (Real.arcosh (2 * distPotential (toProd B p) - 1) - Real.arcosh 1)) := by
    simpa using (hcont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rw [Real.arcosh_zero, sub_zero] at htend
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun _ hε ↦
    arcosh_eps_le_pathELength h0 h1 hγ htop hε)

private lemma riemannianEDist_one_le_arcosh {B : V →L[ℝ] V →L[ℝ] Z} [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    Manifold.riemannianEDist 𝓘(ℝ, (V × Z) × ℝ) 1 p ≤
      ENNReal.ofReal (Real.arcosh (2 * distPotential (toProd B p) - 1)) := by
  by_cases hp1 : p = 1
  · subst hp1
    let v₁ : (V × Z) × ℝ := ((0, 0), 1)
    have hv₁ : ‖v₁.1.1‖ ^ 2 + ‖v₁.1.2‖ ^ 2 + v₁.2 ^ 2 = 1 := by simp [v₁]
    let γ : ℝ → DamekRicciHalfSpace V Z (fun x y ↦ B x y) := fun s ↦ geodesic B v₁ (s * 0)
    have h0 : γ 0 = 1 := by dsimp [γ]; rw [zero_mul, geodesic_zero]
    have h1 : γ 1 = 1 := by dsimp [γ]; rw [mul_zero, geodesic_zero]
    refine (Manifold.riemannianEDist_le_pathELength
      (contMDiff_geodesic_scaled B hv₁ 0).contMDiffOn h0 h1 zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hvel : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ s 1‖ₑ = 0 := fun s ↦ by
      rw [← ofReal_norm, norm_mfderiv_geodesic_scaled B hv₁ 0 s, abs_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ hvel s, lintegral_zero]
    exact zero_le
  · obtain ⟨r, v₀, L, _, _, hr2, _, hv₀, hL_pos, htanh_L, hp_eq⟩ :=
      exists_geodesic_of_ne_one B hp1
    let γ : ℝ → DamekRicciHalfSpace V Z (fun x y ↦ B x y) := fun s ↦ geodesic B v₀ (s * L)
    have h0 : γ 0 = 1 := by dsimp [γ]; rw [zero_mul, geodesic_zero]
    have h1 : γ 1 = p := by dsimp [γ]; rw [_root_.one_mul]; exact hp_eq.symm
    refine (Manifold.riemannianEDist_le_pathELength
      (contMDiff_geodesic_scaled B hv₀ L).contMDiffOn h0 h1 zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hvel : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (V × Z) × ℝ) γ s 1‖ₑ = ENNReal.ofReal L :=
      fun s ↦ by rw [← ofReal_norm, norm_mfderiv_geodesic_scaled B hv₀ L s, abs_of_pos hL_pos]
    rw [setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ hvel s, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, _root_.mul_one]
    have hFp : distPotential (toProd B p) = Real.cosh (L / 2) ^ 2 := by
      have h1mr2 : 1 - r ^ 2 = (distPotential (toProd B p))⁻¹ := by
        rw [hr2, show euclidNormSq (cayleyTransform B p) = ‖(cayleyTransform B p).1.1‖ ^ 2 +
          ‖(cayleyTransform B p).1.2‖ ^ 2 + (cayleyTransform B p).2 ^ 2 from rfl,
          cayleyTransform_norm_sq]
        have ha : 0 < height p := height_pos p
        have : 0 < 1 + height p + ‖p.v‖ ^ 2 / 4 := by linarith [ha, sq_nonneg ‖p.v‖]
        have hD : 0 < (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 := by positivity
        change 1 - (1 - 4 * height p / ((1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2)) =
          (((1 + Real.exp p.logHeight + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) /
            (4 * Real.exp p.logHeight))⁻¹
        rw [← height_def]; field_simp [ha.ne', hD.ne']; ring
      have hsech : 1 - r ^ 2 = (Real.cosh (L / 2) ^ 2)⁻¹ := by
        rw [← htanh_L, Real.one_sub_tanh_sq, one_div]
      exact inv_inj.mp (h1mr2.symm.trans hsech)
    have hcoshL : Real.cosh L = 2 * distPotential (toProd B p) - 1 := by
      have h1 := Real.cosh_two_mul (L / 2); rw [show 2 * (L / 2) = L by ring] at h1
      linarith [Real.cosh_sq_sub_sinh_sq (L / 2)]
    rw [← hcoshL, Real.arcosh_cosh hL_pos.le]

/-- **Anker–Damek–Yacoub exact Riemannian distance formula** (`cosh²(d(1, p) / 2)` form) for
`MetricSpace.ofRiemannianMetric` on `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`. -/
theorem cosh_sq_dist_one_half (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    Real.cosh (dist 1 p / 2) ^ 2 =
      (Real.cosh (p.logHeight / 2) + ‖p.v‖ ^ 2 / (8 * Real.exp (p.logHeight / 2))) ^ 2 +
        ‖p.z‖ ^ 2 / (4 * Real.exp p.logHeight) := by
  let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
  dsimp only
  have heq : Manifold.riemannianEDist 𝓘(ℝ, (V × Z) × ℝ) 1 p =
      ENNReal.ofReal (Real.arcosh (2 * distPotential (toProd B p) - 1)) :=
    le_antisymm (riemannianEDist_one_le_arcosh p) (arcosh_le_riemannianEDist_one p)
  have hge1 : 1 ≤ 2 * distPotential (toProd B p) - 1 := by
    linarith [one_le_distPotential (toProd B p)]
  have hdist : dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) p =
      Real.arcosh (2 * distPotential (toProd B p) - 1) := by
    change (Manifold.riemannianEDist 𝓘(ℝ, (V × Z) × ℝ) 1 p).toReal = _
    rw [heq, ENNReal.toReal_ofReal (Real.arcosh_nonneg hge1)]
  have hcosh : Real.cosh (dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) p) =
      2 * distPotential (toProd B p) - 1 := by rw [hdist, Real.cosh_arcosh hge1]
  set d := dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) p
  have h1 := Real.cosh_two_mul (d / 2); rw [show 2 * (d / 2) = d by ring] at h1
  rw [← distPotential_eq_cosh_form]; linarith [Real.cosh_sq_sub_sinh_sq (d / 2)]

/-- Exact Riemannian distance formula stated in terms of `riemannianDist B`. -/
theorem cosh_sq_riemannianDist_one_half (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    Real.cosh (riemannianDist B 1 p / 2) ^ 2 =
      (Real.cosh (p.logHeight / 2) + ‖p.v‖ ^ 2 / (8 * Real.exp (p.logHeight / 2))) ^ 2 +
        ‖p.z‖ ^ 2 / (4 * Real.exp p.logHeight) := cosh_sq_dist_one_half B p

/-- Exact Riemannian distance along any vertical fiber `(v, z, u₁) ↦ (v, z, u₂)` equals
`|u₁ - u₂|`. -/
theorem dist_vertical (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (v : V) (z : Z) (u₁ u₂ : ℝ) :
    let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    dist (mk B v z u₁) (mk B v z u₂) = |u₁ - u₂| := by
  let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
  dsimp only
  let p₁ := mk B v z u₁; let p₂ := mk B v z u₂
  have h2 : p₁⁻¹ * p₂ = mk B 0 0 (u₂ - u₁) := by
    apply DamekRicciHalfSpace.ext
    · simp only [p₁, p₂, v_mul, v_inv, logHeight_inv, v_mk, logHeight_mk]
      rw [show -u₁ / 2 = -(u₁ / 2) by ring, neg_add_cancel]
    · simp only [p₁, p₂, z_mul, z_inv, v_inv, logHeight_inv, v_mk, z_mk, logHeight_mk,
        map_neg, map_smul, neg_apply, smul_apply, hB.skew, smul_zero, neg_zero, add_zero,
        neg_add_cancel]
    · simp only [p₁, p₂, logHeight_mul, logHeight_inv, logHeight_mk]; ring
  rw [← dist_mul_left B p₁⁻¹ p₁ p₂, inv_mul_cancel_of_skew hB.skew p₁, h2]
  have hcsq := cosh_sq_dist_one_half B (mk B 0 0 (u₂ - u₁)); dsimp only at hcsq
  simp only [logHeight_mk, v_mk, z_mk, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
    add_zero] at hcsq
  have hsq : Real.cosh (dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y))
        (mk B 0 0 (u₂ - u₁)) / 2) ^ 2 = Real.cosh (|u₁ - u₂| / 2) ^ 2 := by
    rw [hcsq, show |u₁ - u₂| / 2 = |(u₂ - u₁) / 2| by rw [abs_sub_comm, abs_div, abs_two],
      Real.cosh_abs]
  have harc := congrArg Real.arcosh ((sq_eq_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le).mp hsq)
  rw [Real.arcosh_cosh (div_nonneg dist_nonneg zero_le_two),
    Real.arcosh_cosh (div_nonneg (abs_nonneg (u₁ - u₂)) zero_le_two)] at harc
  linarith

/-- Vertical fiber distance formula in terms of `riemannianDist B`. -/
@[simp] theorem riemannianDist_vertical (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (v : V) (z : Z) (u₁ u₂ : ℝ) :
    riemannianDist B (mk B v z u₁) (mk B v z u₂) = |u₁ - u₂| := dist_vertical B v z u₁ u₂

/-- Global 1-Lipschitz bound `|p.logHeight - q.logHeight| ≤ dist p q` on logarithmic height. -/
theorem abs_logHeight_sub_le_dist (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B]
    (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    |p.logHeight - q.logHeight| ≤ dist p q := by
  let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
  dsimp only; let r := p⁻¹ * q
  have hd : dist p q = dist 1 r := by
    rw [← dist_mul_left B p⁻¹ p q, inv_mul_cancel_of_skew hB.skew p]
  have hu : r.logHeight = q.logHeight - p.logHeight := by
    simp only [r, logHeight_mul, logHeight_inv]; ring
  have hcsq := cosh_sq_dist_one_half B r; dsimp only at hcsq
  have hge : Real.cosh (|p.logHeight - q.logHeight| / 2) ^ 2 ≤ Real.cosh (dist 1 r / 2) ^ 2 := by
    rw [hcsq, hu, show |p.logHeight - q.logHeight| / 2 = |(q.logHeight - p.logHeight) / 2| by
      rw [abs_sub_comm, abs_div, abs_two], Real.cosh_abs]
    have hnonneg1 : 0 ≤ ‖r.v‖ ^ 2 / (8 * Real.exp ((q.logHeight - p.logHeight) / 2)) := by
      positivity
    have hnonneg2 : 0 ≤ ‖r.z‖ ^ 2 / (4 * Real.exp (q.logHeight - p.logHeight)) := by positivity
    nlinarith [Real.cosh_pos ((q.logHeight - p.logHeight) / 2)]
  have hch_le := (sq_le_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le).mp hge
  have harc := (Real.arcosh_le_arcosh (Real.cosh_pos _) (Real.cosh_pos _)).mpr hch_le
  rw [Real.arcosh_cosh (by positivity), Real.arcosh_cosh (div_nonneg dist_nonneg zero_le_two),
    ← hd] at harc
  linarith

/-- Global 1-Lipschitz bound on logarithmic height in terms of `riemannianDist B`. -/
theorem abs_logHeight_sub_le_riemannianDist (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] (p q : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :
    |p.logHeight - q.logHeight| ≤ riemannianDist B p q := abs_logHeight_sub_le_dist B p q

/-- Exact Euclidean-ball characterization of open Riemannian geodesic balls centered at `1`:
for `R > 0`, `dist 1 p < R ↔ ‖C(p)‖₂² < tanh(R / 2) ^ 2`. -/
theorem dist_one_lt_iff_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) {R : ℝ} (hR : 0 < R) :
    let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    dist 1 p < R ↔
      ‖(cayleyTransform B p).1.1‖ ^ 2 + ‖(cayleyTransform B p).1.2‖ ^ 2 +
        (cayleyTransform B p).2 ^ 2 < Real.tanh (R / 2) ^ 2 := by
  let _ : MetricSpace (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (V × Z) × ℝ) (DamekRicciHalfSpace V Z (fun x y ↦ B x y))
  dsimp only
  have hcsq : Real.cosh (dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) p / 2) ^ 2 =
      distPotential (toProd B p) := by rw [distPotential_eq_cosh_form, cosh_sq_dist_one_half]
  have hnorm : ‖(cayleyTransform B p).1.1‖ ^ 2 + ‖(cayleyTransform B p).1.2‖ ^ 2 +
      (cayleyTransform B p).2 ^ 2 =
      Real.tanh (dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) p / 2) ^ 2 := by
    rw [cayleyTransform_norm_sq]
    have ha : 0 < height p := height_pos p
    have : 0 < 1 + height p + ‖p.v‖ ^ 2 / 4 := by linarith [ha, sq_nonneg ‖p.v‖]
    have hD : 0 < (1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 := by positivity
    have hinv : 4 * height p / ((1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) =
        1 / distPotential (toProd B p) := by
      change 4 * height p / ((1 + height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) =
        1 / (((1 + Real.exp p.logHeight + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2) /
          (4 * Real.exp p.logHeight))
      rw [← height_def]; field_simp [ha.ne', hD.ne']
    rw [hinv, ← hcsq, ← Real.one_sub_tanh_sq]; ring
  rw [hnorm]
  have ht_nonneg : 0 ≤ Real.tanh (dist (1 : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) p / 2) :=
    Real.tanh_nonneg (div_nonneg dist_nonneg zero_le_two)
  have htR_pos : 0 < Real.tanh (R / 2) := by simpa using Real.tanh_strictMono (half_pos hR)
  rw [sq_lt_sq₀ ht_nonneg htR_pos.le, Real.tanh_lt_tanh_iff]
  constructor <;> intro h <;> linarith

/-- Cayley-ball characterization of `riemannianDist B 1 p < R`. -/
theorem riemannianDist_one_lt_iff_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y))
    {R : ℝ} (hR : 0 < R) :
    riemannianDist B 1 p < R ↔
      ‖(cayleyTransform B p).1.1‖ ^ 2 + ‖(cayleyTransform B p).1.2‖ ^ 2 +
        (cayleyTransform B p).2 ^ 2 < Real.tanh (R / 2) ^ 2 :=
  dist_one_lt_iff_cayleyTransform B p hR

end DistanceFormula

/-! ### 4. The Downward Geodesic Region and Its Frontier -/

section DownwardRegion

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The **downward geodesic region** of `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`: points reached
along unit-speed radial geodesics from `1` with strictly negative vertical initial velocity
(`v.2 < 0`, `0 < τ`). -/
def downwardRegion (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    Set (DamekRicciHalfSpace V Z (fun x y ↦ B x y)) :=
  {p | ∃ (v : (V × Z) × ℝ) (τ : ℝ),
    ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 = 1 ∧ v.2 < 0 ∧ 0 < τ ∧ p = geodesic B v τ}

theorem downwardRegion_def (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    downwardRegion B =
      {p | ∃ (v : (V × Z) × ℝ) (τ : ℝ),
        ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + v.2 ^ 2 = 1 ∧ v.2 < 0 ∧ 0 < τ ∧ p = geodesic B v τ} := by rfl

/-- Exact Cayley characterization `p ∈ downwardRegion B ↔ (cayleyTransform B p).2 < 0`. -/
theorem mem_downwardRegion_iff_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)} :
    p ∈ downwardRegion B ↔ (cayleyTransform B p).2 < 0 := by
  constructor
  · rintro ⟨v, τ, hv, hv2, hτ, rfl⟩
    rw [cayleyTransform_geodesic B hv τ]
    exact mul_neg_of_pos_of_neg (by simpa using Real.tanh_strictMono (half_pos hτ)) hv2
  · intro hneg
    obtain ⟨r, v₀, L, hr_pos, _, _, hv₀_def, hv₀, hL_pos, _, hp_eq⟩ :=
      exists_geodesic_of_ne_one B (fun (h1 : p = 1) ↦ by
        rw [h1, cayleyTransform_one] at hneg; exact lt_irrefl 0 hneg)
    exact ⟨v₀, L, hv₀, hv₀_def ▸ mul_neg_of_pos_of_neg (inv_pos.mpr hr_pos) hneg, hL_pos, hp_eq⟩

/-- Coordinate characterization
`p ∈ downwardRegion B ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 < 1`. -/
theorem mem_downwardRegion_iff (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B]
    {p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)} :
    p ∈ downwardRegion B ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 < 1 :=
  (mem_downwardRegion_iff_cayleyTransform B).trans (cayleyTransform_snd_neg_iff B p)

/-- `downwardRegion B` is an open subset of `DamekRicciHalfSpace V Z (fun x y ↦ B x y)`. -/
theorem isOpen_downwardRegion (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    IsOpen (downwardRegion B) := by
  rw [show downwardRegion B = (fun p ↦ (cayleyTransform B p).2) ⁻¹' Iio 0 by
    ext p; exact mem_downwardRegion_iff_cayleyTransform B]
  exact isOpen_Iio.preimage (continuous_snd.comp (continuous_cayleyTransform B))

/-- Exact equation of the topological frontier `frontier (downwardRegion B)`:
`frontier (downwardRegion B) = {p | (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = 1}`. -/
theorem frontier_downwardRegion_eq (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    frontier (downwardRegion B) =
      {p : DamekRicciHalfSpace V Z (fun x y ↦ B x y) |
        (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = 1} := by
  let U := {w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1}
  let e := cayleyHomeomorph B; let D_ball : Set U := {w : U | (w : (V × Z) × ℝ).2 < 0}
  have hpre : downwardRegion B = e ⁻¹' D_ball := by
    ext p; exact mem_downwardRegion_iff_cayleyTransform B
  ext p; rw [hpre, ← e.preimage_frontier, mem_preimage]
  change e p ∈ frontier D_ball ↔ (height p + ‖p.v‖ ^ 2 / 4) ^ 2 + ‖p.z‖ ^ 2 = 1
  rw [← cayleyTransform_snd_eq_zero_iff B p]
  change e p ∈ frontier D_ball ↔ ((e p : U) : (V × Z) × ℝ).2 = 0
  set w : U := e p; let w₀ : (V × Z) × ℝ := w
  have hD_open : IsOpen D_ball := isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)
  rw [hD_open.frontier_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hcl, hnmem⟩
    have hle : w₀.2 ≤ 0 := closure_minimal (t := {u : U | (u : (V × Z) × ℝ).2 ≤ 0})
      (fun u hu ↦ by change (u : (V × Z) × ℝ).2 ≤ 0; exact le_of_lt hu)
      (isClosed_Iic.preimage (continuous_snd.comp continuous_subtype_val)) hcl
    have hnlt : ¬ w₀.2 < 0 := hnmem; linarith [not_lt.mp hnlt]
  · intro hw0
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun (hlt : w₀.2 < 0) ↦ by linarith⟩
    have hw_norm : ‖w₀.1.1‖ ^ 2 + ‖w₀.1.2‖ ^ 2 < 1 := by
      have h : ‖w₀.1.1‖ ^ 2 + ‖w₀.1.2‖ ^ 2 + w₀.2 ^ 2 < 1 := w.2; rw [hw0] at h; linarith
    let δ : ℝ := min (ε / 2) (√(1 - (‖w₀.1.1‖ ^ 2 + ‖w₀.1.2‖ ^ 2)) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε)
      (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw_norm)))
    have hδ_sq : δ ^ 2 < 1 - (‖w₀.1.1‖ ^ 2 + ‖w₀.1.2‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ hδ_pos.le (min_le_right (ε / 2)
        (√(1 - (‖w₀.1.1‖ ^ 2 + ‖w₀.1.2‖ ^ 2)) / 2)) 2
      rw [div_pow, Real.sq_sqrt (sub_pos.mpr hw_norm).le] at h1; linarith
    refine ⟨⟨(w₀.1, -δ), by dsimp; linarith⟩, by change -δ < 0; linarith, ?_⟩
    rw [Subtype.dist_eq, Prod.dist_eq]
    simp only [w₀, dist_self, Real.dist_eq, hw0, zero_sub, neg_neg, abs_of_pos hδ_pos]
    exact max_lt hε ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- When `V × Z` is nontrivial, the frontier of `downwardRegion B` coincides with the union of all
horizontal unit-speed radial geodesics `{geodesic B ((X, Z₀), 0) τ | ‖X‖² + ‖Z₀‖² = 1, τ ≥ 0}`. -/
theorem mem_frontier_downwardRegion_iff_horizontal_geodesic (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] [Nontrivial (V × Z)]
    {p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)} :
    p ∈ frontier (downwardRegion B) ↔
      ∃ (X : V) (Z₀ : Z) (τ : ℝ),
        ‖X‖ ^ 2 + ‖Z₀‖ ^ 2 = 1 ∧ 0 ≤ τ ∧ p = geodesic B ((X, Z₀), 0) τ := by
  rw [frontier_downwardRegion_eq, mem_ofPred_eq, ← cayleyTransform_snd_eq_zero_iff B]
  constructor
  · intro hw2
    by_cases hp1 : p = 1
    · obtain ⟨u, hu⟩ := exists_ne (0 : V × Z)
      have hnu_pos : 0 < ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
        by_contra hle
        exact hu (Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖]))
          (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖])))
      let s : ℝ := (√(‖u.1‖ ^ 2 + ‖u.2‖ ^ 2))⁻¹
      refine ⟨s • u.1, s • u.2, 0, ?_, le_rfl, by rw [hp1, geodesic_zero]⟩
      rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add,
        inv_pow, Real.sq_sqrt hnu_pos.le, inv_mul_cancel₀ hnu_pos.ne']
    · obtain ⟨_, v₀, L, _, _, _, hv₀_def, hv₀, hL_pos, _, hp_eq⟩ :=
        exists_geodesic_of_ne_one B hp1
      have hv₀2 : v₀.2 = 0 := by simp [hv₀_def, hw2]
      refine ⟨v₀.1.1, v₀.1.2, L, by rw [hv₀2] at hv₀; linarith, hL_pos.le, ?_⟩
      rwa [← (Prod.ext rfl hv₀2 : v₀ = ((v₀.1.1, v₀.1.2), 0))]
  · rintro ⟨X, Z₀, τ, hunit, _, rfl⟩
    rw [cayleyTransform_geodesic B (by linarith : ‖X‖ ^ 2 + ‖Z₀‖ ^ 2 + (0 : ℝ) ^ 2 = 1) τ]; simp

end DownwardRegion

end DamekRicciHalfSpace

end PaperLib.SymmetricSpace
