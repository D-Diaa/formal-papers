module

public import PaperLib.Geometry.Euclidean.PlanarTriangulation.PiecewiseAffineHomeo
public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import PaperLib.Geometry.Hyperbolic.KleinBall
import PaperLib.Analysis.Quasiconformal.PlaneDiskObstruction
import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw
import TauCeti.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Quasiconformal Bridge Between Planar and Hyperbolic Triangulations

This module formulates the open uniform-edge-length triangulation conjectures of Luo–Wu–Zhu in
the Euclidean plane and the Beltrami–Klein hyperbolic disk, and proves that any combinatorial
isomorphism `PlanarToHyperbolicIso T H` between triangulations with uniformly positive interior
angles induces a piecewise-$C^1$ quasiconformal homeomorphism `ℝ² → Metric.ball 0 1`, yielding
nonexistence of such combinatorial isomorphisms via the planar–disk quasiconformal obstruction.

## Main declarations

* `PaperLib.EuclideanGeometry.PlanarUniformEdgeConjecture`,
  `PaperLib.EuclideanGeometry.planarUniformEdgeConjecture_def`: open conjecture that for `k ≥ 7` no
  `k`-regular planar triangulation has edge lengths uniformly bounded above and away from zero.
* `PaperLib.HyperbolicGeometry.HyperbolicUniformEdgeConjecture`,
  `PaperLib.HyperbolicGeometry.hyperbolicUniformEdgeConjecture_def`: open conjecture that no
  `6`-regular hyperbolic triangulation has hyperbolic edge lengths uniformly bounded above and away
  from zero.
* `PaperLib.EuclideanGeometry.isQuasiconformalMapOn_of_planarToHyperbolicIso`: a combinatorial
  isomorphism between planar and hyperbolic triangulations with interior angles bounded below by
  `θ₀ > 0` induces a `K`-quasiconformal homeomorphism `ℝ² → Metric.ball 0 1`.
* `PaperLib.EuclideanGeometry.not_exists_planarToHyperbolicIso_of_angle_ge`: no combinatorial
  isomorphism exists between planar and hyperbolic triangulations with uniformly positive interior
  angles.
-/

public section

open scoped Real InnerProductSpace EuclideanGeometry Topology

namespace PaperLib.EuclideanGeometry

/-- Open conjecture (Luo–Wu–Zhu): for `k ≥ 7`, there exists no `k`-regular geometric
triangulation of the Euclidean plane whose edge lengths admit both a positive uniform lower
bound `c > 0` and a finite uniform upper bound `C > 0`. -/
def PlanarUniformEdgeConjecture : Prop :=
  ∀ (k : ℕ), 7 ≤ k → ∀ (T : PlanarTriangulation),
    (∀ p : T.vertices, Nat.card (T.oneSkeleton.neighborSet p) = k) →
    ∀ c C : ℝ, 0 < c → 0 < C →
      ¬ ((∀ u v : T.vertices, T.oneSkeleton.Adj u v →
            c ≤ dist (u : EuclideanSpace ℝ (Fin 2)) v) ∧
         (∀ u v : T.vertices, T.oneSkeleton.Adj u v →
            dist (u : EuclideanSpace ℝ (Fin 2)) v ≤ C))

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.PlanarUniformEdgeConjecture`. -/
theorem planarUniformEdgeConjecture_def :
    PlanarUniformEdgeConjecture ↔
      (∀ (k : ℕ), 7 ≤ k → ∀ (T : PlanarTriangulation),
        (∀ p : T.vertices, Nat.card (T.oneSkeleton.neighborSet p) = k) →
        ∀ c C : ℝ, 0 < c → 0 < C →
          ¬ ((∀ u v : T.vertices, T.oneSkeleton.Adj u v →
                c ≤ dist (u : EuclideanSpace ℝ (Fin 2)) v) ∧
             (∀ u v : T.vertices, T.oneSkeleton.Adj u v →
                dist (u : EuclideanSpace ℝ (Fin 2)) v ≤ C))) := by rfl

end PaperLib.EuclideanGeometry

namespace PaperLib.HyperbolicGeometry

open _root_.HyperbolicGeometry (HyperbolicTriangulation)

/-- Open conjecture (Luo–Wu–Zhu): there exists no `6`-regular geometric triangulation of the
hyperbolic plane whose hyperbolic edge lengths admit both a positive uniform lower bound `c > 0`
and a finite uniform upper bound `C > 0`. -/
def HyperbolicUniformEdgeConjecture : Prop :=
  ∀ (T : HyperbolicTriangulation),
    (∀ p : T.vertices, Nat.card (T.oneSkeleton.neighborSet p) = 6) →
    ∀ c C : ℝ, 0 < c → 0 < C →
      ¬ ((∀ u v : T.vertices, T.oneSkeleton.Adj u v → c ≤ T.hyperbolicEdgeLength u v) ∧
         (∀ u v : T.vertices, T.oneSkeleton.Adj u v → T.hyperbolicEdgeLength u v ≤ C))

/-- Definitional unfolding of `PaperLib.HyperbolicGeometry.HyperbolicUniformEdgeConjecture`. -/
theorem hyperbolicUniformEdgeConjecture_def :
    HyperbolicUniformEdgeConjecture ↔
      (∀ (T : HyperbolicTriangulation),
        (∀ p : T.vertices, Nat.card (T.oneSkeleton.neighborSet p) = 6) →
        ∀ c C : ℝ, 0 < c → 0 < C →
          ¬ ((∀ u v : T.vertices, T.oneSkeleton.Adj u v → c ≤ T.hyperbolicEdgeLength u v) ∧
             (∀ u v : T.vertices, T.oneSkeleton.Adj u v → T.hyperbolicEdgeLength u v ≤ C))) := by
  rfl

end PaperLib.HyperbolicGeometry

namespace PaperLib.EuclideanGeometry

open _root_.HyperbolicGeometry (HyperbolicTriangulation)
open TauCeti
open PaperLib.Geometry.Hyperbolic
open TauCeti.Hyperboloid (hyperboloidDist hyperboloidAngle hyperboloidAmplitude
  hyperboloidAmplitude_def tangent tangentProjection lorentzForm_tangentProjection_self
  lorentzForm_tangent_nonneg lorentzForm_self_eq_neg_one cosh_hyperboloidDist
  sinh_sq_mul_sin_sq_hyperboloidAngle)

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev mkE2 (x y : ℝ) : E₂ := WithLp.toLp 2 ![x, y]

private lemma e2_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma e2_inner (u v : E₂) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma e2_norm_sq (u : E₂) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner]; ring

private lemma abs_inner_rot90_eq_norm_mul_sin (u v : E₂) :
    |inner ℝ (rot90 u) v| = ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by
  have hcs := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
  have h2 : inner ℝ (rot90 u) v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [inner_rot90_eq_det, e2_inner, e2_norm_sq, e2_norm_sq]; ring
  have hsq := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
  have h1 : inner ℝ (rot90 u) v ^ 2 =
      (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 := by
    nlinarith [show Real.cos (InnerProductGeometry.angle u v) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) =
      inner ℝ u v ^ 2 by rw [← hcs]; ring]
  rw [← Real.sqrt_sq_eq_abs, h1, Real.sqrt_sq (mul_nonneg (mul_nonneg (norm_nonneg _)
    (norm_nonneg _)) (InnerProductGeometry.sin_angle_nonneg _ _))]

/-! ### Section 1: Klein-to-Poincaré Map, Regularity, and Exact Derivative Formulas -/

private noncomputable def kleinToPoincare (w : E₂) : E₂ :=
  (1 + Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ • w

private noncomputable def poincareToKleinMap (u : E₂) : E₂ :=
  (2 / (1 + ‖u‖ ^ 2)) • u

private lemma bijOn_kleinToPoincare :
    Set.BijOn kleinToPoincare (Metric.ball (0 : E₂) 1) (Metric.ball (0 : E₂) 1) ∧
    Set.LeftInvOn poincareToKleinMap kleinToPoincare (Metric.ball (0 : E₂) 1) ∧
    Set.RightInvOn poincareToKleinMap kleinToPoincare (Metric.ball (0 : E₂) 1) ∧
    Set.MapsTo poincareToKleinMap (Metric.ball (0 : E₂) 1) (Metric.ball (0 : E₂) 1) := by
  have hkp (w : E₂) (hw : w ∈ Metric.ball (0 : E₂) 1) :
      kleinToPoincare w = (poincareToKlein.symm (KleinBall.ofBall ⟨w, hw⟩)).1 := by
    rw [poincareToKlein_symm_apply_eq, KleinBall.val_toBall_ofBall]; rfl
  have hpk (u : E₂) (hu : u ∈ Metric.ball (0 : E₂) 1) :
      poincareToKleinMap u = (poincareToKlein (Metric.PoincareBall.ofBall ⟨u, hu⟩)).toBall.1 := by
    rw [poincareToKlein_apply_eq, Metric.PoincareBall.val_toBall]; rfl
  have hmaps_kp : Set.MapsTo kleinToPoincare (Metric.ball (0 : E₂) 1) (Metric.ball (0 : E₂) 1) :=
    fun w hw ↦ by
      rw [hkp w hw]; exact (poincareToKlein.symm (KleinBall.ofBall ⟨w, hw⟩)).toBall.2
  have hmaps_pk :
      Set.MapsTo poincareToKleinMap (Metric.ball (0 : E₂) 1) (Metric.ball (0 : E₂) 1) :=
    fun u hu ↦ by
      rw [hpk u hu]; exact (poincareToKlein (Metric.PoincareBall.ofBall ⟨u, hu⟩)).toBall.2
  have hleft : Set.LeftInvOn poincareToKleinMap kleinToPoincare (Metric.ball (0 : E₂) 1) :=
    fun w hw ↦ by
      rw [hkp w hw, hpk _ (hkp w hw ▸ hmaps_kp hw)]
      have heq : Metric.PoincareBall.ofBall
          ⟨(poincareToKlein.symm (KleinBall.ofBall ⟨w, hw⟩)).1, _⟩ =
          poincareToKlein.symm (KleinBall.ofBall ⟨w, hw⟩) :=
        Metric.PoincareBall.toBall.injective rfl
      rw [heq, poincareToKlein.apply_symm_apply, KleinBall.val_toBall_ofBall]
  have hright : Set.RightInvOn poincareToKleinMap kleinToPoincare (Metric.ball (0 : E₂) 1) :=
    fun u hu ↦ by
      rw [hpk u hu, hkp _ (hpk u hu ▸ hmaps_pk hu)]
      have heq : KleinBall.ofBall
          ⟨(poincareToKlein (Metric.PoincareBall.ofBall ⟨u, hu⟩)).toBall.1, _⟩ =
          poincareToKlein (Metric.PoincareBall.ofBall ⟨u, hu⟩) :=
        KleinBall.toBall.injective rfl
      rw [heq, poincareToKlein.symm_apply_apply]; rfl
  exact ⟨Set.InvOn.bijOn ⟨hleft, hright⟩ hmaps_kp hmaps_pk, hleft, hright, hmaps_pk⟩

private lemma contDiffOn_kleinToPoincare :
    ContDiffOn ℝ 1 kleinToPoincare (Metric.ball (0 : E₂) 1) := fun w hw ↦ by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
  have hcd_den : ContDiffAt ℝ 1 (fun y : E₂ ↦ 1 + Real.sqrt (1 - ‖y‖ ^ 2)) w :=
    contDiffAt_const.add ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h1w.ne')
  exact ((hcd_den.inv (by positivity)).smul contDiffAt_id).contDiffWithinAt

private lemma locallyLipschitzOn_poincareToKleinMap :
    LocallyLipschitzOn (Metric.ball (0 : E₂) 1) poincareToKleinMap :=
  ((contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun _ ↦ by positivity).smul
    contDiff_id).contDiffOn.locallyLipschitzOn (convex_ball 0 1)

private lemma locallyLipschitzOn_comp {U V : Set E₂} {f g : E₂ → E₂}
    (hg : LocallyLipschitzOn V g) (hf : LocallyLipschitzOn U f) (hmap : Set.MapsTo f U V) :
    LocallyLipschitzOn U (g ∘ f) := fun x hx ↦ by
  obtain ⟨Kg, tg, htg, hlip_g⟩ := hg (hmap hx)
  obtain ⟨Kf, tf, htf, hlip_f⟩ := hf hx
  exact ⟨Kg * Kf, tf ∩ f ⁻¹' tg,
    Filter.inter_mem htf ((hf.continuousOn.continuousWithinAt hx).tendsto_nhdsWithin hmap htg),
    hlip_g.comp (hlip_f.mono Set.inter_subset_left) fun _ h ↦ h.2⟩

private lemma locallyLipschitzOn_congr {U : Set E₂} {f g : E₂ → E₂}
    (hf : LocallyLipschitzOn U f) (hfg : Set.EqOn f g U) : LocallyLipschitzOn U g := fun x hx ↦ by
  obtain ⟨K, t, ht, hlip⟩ := hf hx
  exact ⟨K, t ∩ U, Filter.inter_mem ht self_mem_nhdsWithin, fun a ha b hb ↦ by
    simpa only [← hfg ha.2, ← hfg hb.2] using hlip ha.1 hb.1⟩

private noncomputable def kleinToPoincareFDeriv (w : E₂) : E₂ →L[ℝ] E₂ :=
  let s := Real.sqrt (1 - ‖w‖ ^ 2)
  (1 + s)⁻¹ • ContinuousLinearMap.id ℝ E₂ +
    ((1 + s)⁻¹ ^ 2 * s⁻¹) • ContinuousLinearMap.smulRight (innerSL ℝ w) w

private lemma hasFDerivAt_kleinToPoincare {w : E₂} (hw : w ∈ Metric.ball (0 : E₂) 1) :
    HasFDerivAt kleinToPoincare (kleinToPoincareFDeriv w) w := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
  let s := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1w
  have h1s : 0 < 1 + s := by positivity
  have hsqrt := TauCeti.hasFDerivAt_sqrt_sub_norm_sq (a := (1 : ℝ)) h1w.ne' (x := w)
  have hadd : HasFDerivAt (fun y : E₂ ↦ 1 + Real.sqrt (1 - ‖y‖ ^ 2)) (-s⁻¹ • innerSL ℝ w) w :=
    (hasFDerivAt_const (1 : ℝ) w).add hsqrt |>.congr_fderiv (by ext v; simp [s])
  refine (((hasFDerivAt_inv h1s.ne').comp w hadd).smul (hasFDerivAt_id w)).congr_fderiv ?_
  ext v; dsimp only [Function.comp_def, id_eq]
  simp only [kleinToPoincareFDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, PiLp.add_apply,
    PiLp.smul_apply]
  change (1 + s)⁻¹ * v _ + (-s⁻¹ * inner ℝ w v * -((1 + s) ^ 2)⁻¹) * w _ = _
  field_simp [h1s.ne', hs.ne']; ring

private lemma kleinToPoincareFDeriv_norm_sq {w : E₂} (hw : w ∈ Metric.ball (0 : E₂) 1) (v : E₂) :
    ‖kleinToPoincareFDeriv w v‖ ^ 2 =
      (1 + Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ ^ 2 *
        (‖v‖ ^ 2 + (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ ^ 2 * inner ℝ w v ^ 2) := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
  let s := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1w
  have h1s : 0 < 1 + s := by positivity
  have hw_sq : inner ℝ w w = 1 - s ^ 2 := by
    rw [real_inner_self_eq_norm_sq]; linarith [Real.sq_sqrt h1w.le]
  rw [← real_inner_self_eq_norm_sq]
  simp only [kleinToPoincareFDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq v, hw_sq, real_inner_comm w v]
  dsimp only [s]; field_simp [hs.ne', h1s.ne']; ring

private lemma kleinToPoincareFDeriv_det {w : E₂} (hw : w ∈ Metric.ball (0 : E₂) 1) :
    LinearMap.det (kleinToPoincareFDeriv w : E₂ →ₗ[ℝ] E₂) =
      (1 + Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ ^ 2 * (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
  let s := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1w
  have h1s : 0 < 1 + s := by positivity
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 - s ^ 2 := by
    rw [← e2_norm_sq]; linarith [Real.sq_sqrt h1w.le]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : b 0 = mkE2 1 0 := e2_ext (by simp [b]) (by simp [b])
  have hb1 : b 1 = mkE2 0 1 := e2_ext (by simp [b]) (by simp [b])
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, hb0, hb1]
  change (b.repr (kleinToPoincareFDeriv w (mkE2 1 0))) 0 *
      (b.repr (kleinToPoincareFDeriv w (mkE2 0 1))) 1 -
    (b.repr (kleinToPoincareFDeriv w (mkE2 0 1))) 0 *
      (b.repr (kleinToPoincareFDeriv w (mkE2 1 0))) 1 = _
  simp only [b, EuclideanSpace.basisFun_repr, kleinToPoincareFDeriv, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have he0 : inner ℝ w (mkE2 1 0) = w 0 := by rw [e2_inner]; simp
  have he1 : inner ℝ w (mkE2 0 1) = w 1 := by rw [e2_inner]; simp
  rw [he0, he1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((1 + s)⁻¹ * 1 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 0 * w 0)) *
      ((1 + s)⁻¹ * 1 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 1 * w 1)) -
    ((1 + s)⁻¹ * 0 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 1 * w 0)) *
      ((1 + s)⁻¹ * 0 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 0 * w 1)) = (1 + s)⁻¹ ^ 2 * s⁻¹
  have h1 : ((1 + s)⁻¹ * 1 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 0 * w 0)) *
        ((1 + s)⁻¹ * 1 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 1 * w 1)) -
      ((1 + s)⁻¹ * 0 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 1 * w 0)) *
        ((1 + s)⁻¹ * 0 + (1 + s)⁻¹ ^ 2 * s⁻¹ * (w 0 * w 1)) =
      (1 + s)⁻¹ ^ 2 + (1 + s)⁻¹ ^ 3 * s⁻¹ * (w 0 ^ 2 + w 1 ^ 2) := by ring
  rw [h1, hw_sq]; field_simp [hs.ne', h1s.ne']; ring

private noncomputable def kleinToPoincareEquiv (w : E₂) (hw : w ∈ Metric.ball (0 : E₂) 1) :
    E₂ ≃L[ℝ] E₂ :=
  have hinj : Function.Injective (kleinToPoincareFDeriv w : E₂ →ₗ[ℝ] E₂) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have h0 : ‖kleinToPoincareFDeriv w v‖ ^ 2 = 0 := by
      have : kleinToPoincareFDeriv w v = 0 := hv; rw [this, norm_zero, sq, mul_zero]
    rw [kleinToPoincareFDeriv_norm_sq hw v] at h0
    have hsum := (mul_eq_zero.mp h0).resolve_left (by positivity)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * inner ℝ w v)]))
  (LinearEquiv.ofBijective (kleinToPoincareFDeriv w : E₂ →ₗ[ℝ] E₂)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

private lemma kleinToPoincareEquiv_apply (w : E₂) (hw : w ∈ Metric.ball (0 : E₂) 1) (v : E₂) :
    kleinToPoincareEquiv w hw v = kleinToPoincareFDeriv w v := rfl

/-! ### Section 2: Minkowski Gram Cancellation and Quasiconformal Bridge Theorem -/

private lemma val_hyperboloidPoint (H : HyperbolicTriangulation) (q : H.vertices) :
    (H.hyperboloidPoint q : ℝ × E₂) =
      ((Real.sqrt (1 - ‖(q : E₂)‖ ^ 2))⁻¹,
       (Real.sqrt (1 - ‖(q : E₂)‖ ^ 2))⁻¹ • (q : E₂)) := by
  rw [H.hyperboloidPoint_def]; simp [H.val_kleinPoint]

private lemma sqrt_one_sub_klein_pos (H : HyperbolicTriangulation) (q : H.vertices) :
    0 < Real.sqrt (1 - ‖(q : E₂)‖ ^ 2) := by
  simpa [H.val_kleinPoint] using Real.sqrt_pos.mpr (H.kleinPoint q).one_sub_norm_sq_pos

private lemma time_ratio_bound_of_neg_lorentzForm_le {P W : hyperboloid E₂} {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) (hle : -lorentzForm (P : ℝ × E₂) W ≤ C₀) :
    (W : ℝ × E₂).1 ≤ (C₀ + Real.sqrt (C₀ ^ 2 - 1)) * (P : ℝ × E₂).1 := by
  let pt := (P : ℝ × E₂).1; let wt := (W : ℝ × E₂).1
  have hpt_pos : 0 < pt := TauCeti.Hyperboloid.time_pos P
  have hwt_pos : 0 < wt := TauCeti.Hyperboloid.time_pos W
  have hpt_sq : pt ^ 2 = 1 + ‖(P : ℝ × E₂).2‖ ^ 2 := TauCeti.Hyperboloid.time_sq P
  have hwt_sq : wt ^ 2 = 1 + ‖(W : ℝ × E₂).2‖ ^ 2 := TauCeti.Hyperboloid.time_sq W
  have hpt_ge : 1 ≤ pt := by nlinarith [sq_nonneg ‖(P : ℝ × E₂).2‖]
  by_cases hpw : pt * wt ≤ C₀
  · calc wt ≤ pt * wt := le_mul_of_one_le_left hwt_pos.le hpt_ge
      _ ≤ C₀ := hpw
      _ ≤ C₀ * pt := le_mul_of_one_le_right (by positivity) hpt_ge
      _ ≤ (C₀ + Real.sqrt (C₀ ^ 2 - 1)) * pt := by nlinarith [Real.sqrt_nonneg (C₀ ^ 2 - 1)]
  · have hcs := real_inner_le_norm (P : ℝ × E₂).2 (W : ℝ × E₂).2
    have hlor : pt * wt - inner ℝ (P : ℝ × E₂).2 (W : ℝ × E₂).2 ≤ C₀ := by
      rw [lorentzForm_apply] at hle; linarith
    have hsq_le : (pt * wt - C₀) ^ 2 ≤ ‖(P : ℝ × E₂).2‖ ^ 2 * ‖(W : ℝ × E₂).2‖ ^ 2 := by
      calc (pt * wt - C₀) ^ 2 ≤ (‖(P : ℝ × E₂).2‖ * ‖(W : ℝ × E₂).2‖) ^ 2 :=
            sq_le_sq' (by linarith [not_le.mp hpw]) (by linarith)
        _ = ‖(P : ℝ × E₂).2‖ ^ 2 * ‖(W : ℝ × E₂).2‖ ^ 2 := by ring
    have h_quad : (wt - C₀ * pt) ^ 2 ≤ (Real.sqrt (C₀ ^ 2 - 1) * pt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      have h1 : ‖(P : ℝ × E₂).2‖ ^ 2 * ‖(W : ℝ × E₂).2‖ ^ 2 = (pt ^ 2 - 1) * (wt ^ 2 - 1) := by
        rw [show ‖(P : ℝ × E₂).2‖ ^ 2 = pt ^ 2 - 1 by linarith,
          show ‖(W : ℝ × E₂).2‖ ^ 2 = wt ^ 2 - 1 by linarith]
      nlinarith [show (C₀ ^ 2 - 1) * (pt ^ 2 - 1) - (wt - C₀ * pt) ^ 2 =
        (pt ^ 2 - 1) * (wt ^ 2 - 1) - (pt * wt - C₀) ^ 2 by ring,
        show 0 ≤ C₀ ^ 2 - 1 by nlinarith]
    linarith [(abs_le_of_sq_le_sq' h_quad (mul_nonneg (Real.sqrt_nonneg _) hpt_pos.le)).2]

private lemma time_ratio_symm {P W : hyperboloid E₂} {C₀ s sw : ℝ} (hC₀ : 1 ≤ C₀)
    (hs : 0 < s) (hsw : 0 < sw) (hP1 : (P : ℝ × E₂).1 = s⁻¹) (hW1 : (W : ℝ × E₂).1 = sw⁻¹)
    (hPW : -lorentzForm (P : ℝ × E₂) W ≤ C₀) :
    let E₀ := C₀ + Real.sqrt (C₀ ^ 2 - 1)
    s / sw ≤ E₀ ∧ sw / s ≤ E₀ := by
  intro E₀
  have h1 := time_ratio_bound_of_neg_lorentzForm_le hC₀ hPW
  have h2 := time_ratio_bound_of_neg_lorentzForm_le hC₀ (by rw [lorentzForm_comm]; exact hPW)
  rw [hW1, hP1] at h1 h2
  refine ⟨(div_le_iff₀ hsw).mpr ?_, (div_le_iff₀ hs).mpr ?_⟩
  · calc s = sw⁻¹ * (s * sw) := by field_simp [hsw.ne']
      _ ≤ (E₀ * s⁻¹) * (s * sw) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = E₀ * sw := by field_simp [hs.ne']
  · calc sw = s⁻¹ * (sw * s) := by field_simp [hs.ne']
      _ ≤ (E₀ * sw⁻¹) * (sw * s) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = E₀ * s := by field_simp [hsw.ne']

private lemma angle_lt_pi_div_two_of_planar_faces (T : PlanarTriangulation) {θ₀ : ℝ}
    (hT_ang : ∀ t ∈ T.faces, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ ∠ u v w) : θ₀ < Real.pi / 2 := by
  obtain ⟨v₀, hv₀⟩ := T.nonempty_vertices; obtain ⟨t, ht, _⟩ := (T.mem_vertices_iff v₀).mp hv₀
  let p₀ := (T.faceVertex ⟨t, ht⟩ 0 : E₂)
  let p₁ := (T.faceVertex ⟨t, ht⟩ 1 : E₂)
  let p₂ := (T.faceVertex ⟨t, ht⟩ 2 : E₂)
  have ht_eq : t = {p₀, p₁, p₂} := T.face_eq_triple_faceVertex ⟨t, ht⟩
  have hinj := T.faceVertex_injective ⟨t, ht⟩
  have hp01' : p₀ ≠ p₁ := fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 1) (Subtype.ext h)
  have hp02' : p₀ ≠ p₂ := fun h ↦ hinj.ne (by decide : (0 : Fin 3) ≠ 2) (Subtype.ext h)
  have hp12' : p₁ ≠ p₂ := fun h ↦ hinj.ne (by decide : (1 : Fin 3) ≠ 2) (Subtype.ext h)
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi p₂ hp01'.symm
  have h1 := hT_ang t ht p₀ (ht_eq ▸ by simp) p₁ (ht_eq ▸ by simp) p₂
    (ht_eq ▸ by simp) hp01' hp12' hp02'.symm
  have h2 := hT_ang t ht p₁ (ht_eq ▸ by simp) p₂ (ht_eq ▸ by simp) p₀
    (ht_eq ▸ by simp) hp12' hp02'.symm hp01'
  have h3 := hT_ang t ht p₂ (ht_eq ▸ by simp) p₀ (ht_eq ▸ by simp) p₁
    (ht_eq ▸ by simp) hp02'.symm hp01' hp12'
  linarith [Real.pi_pos]

private lemma sin_ge_sin_of_le_pi_sub {θ₀ α : ℝ} (hθ₀ : 0 < θ₀) (hpi : θ₀ < Real.pi / 2)
    (h1 : θ₀ ≤ α) (h2 : α ≤ Real.pi - θ₀) : Real.sin θ₀ ≤ Real.sin α := by
  by_cases hh : α ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hpi.le⟩
      ⟨by linarith [Real.pi_pos], hh⟩ h1
  · rw [← Real.sin_pi_sub α]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hpi.le⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

private lemma hyperboloid_gram_det_eq (W₀ W₁ W₂ : hyperboloid E₂) :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![(W₀ : ℝ × E₂).1, (W₀ : ℝ × E₂).2 0, (W₀ : ℝ × E₂).2 1],
        ![(W₁ : ℝ × E₂).1, (W₁ : ℝ × E₂).2 0, (W₁ : ℝ × E₂).2 1],
        ![(W₂ : ℝ × E₂).1, (W₂ : ℝ × E₂).2 0, (W₂ : ℝ × E₂).2 1]]
    M.det ^ 2 = hyperboloidAmplitude W₀ W₁ W₂ := by
  intro M
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hdetG : (M * J * M.transpose).det = -(M.det ^ 2) := by
    have hdetJ : J.det = -1 := by simp [J, Fin.prod_univ_three]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetJ]; ring
  let W : Fin 3 → hyperboloid E₂ := ![W₀, W₁, W₂]
  have hG (i j : Fin 3) : (M * J * M.transpose) i j = lorentzForm (W i : ℝ × E₂) (W j) := by
    rw [lorentzForm_apply, e2_inner, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, J,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [M, W] <;> ring
  have hdist (A B : hyperboloid E₂) :
      lorentzForm (A : ℝ × E₂) B = -Real.cosh (hyperboloidDist A B) := by
    rw [cosh_hyperboloidDist, neg_neg]
  have hW0 : W 0 = W₀ := rfl
  have hW1 : W 1 = W₁ := rfl
  have hW2 : W 2 = W₂ := rfl
  have hdet_exp := Matrix.det_fin_three (M * J * M.transpose)
  rw [hG 0 0, hG 1 1, hG 2 2, hG 0 1, hG 1 0, hG 0 2, hG 2 0, hG 1 2, hG 2 1,
    hW0, hW1, hW2] at hdet_exp
  rw [lorentzForm_self_eq_neg_one W₀, lorentzForm_self_eq_neg_one W₁,
    lorentzForm_self_eq_neg_one W₂, lorentzForm_comm (W₁ : ℝ × E₂) W₀,
    lorentzForm_comm (W₂ : ℝ × E₂) W₀, lorentzForm_comm (W₂ : ℝ × E₂) W₁,
    hdist W₀ W₁, hdist W₀ W₂, hdist W₁ W₂, hdetG] at hdet_exp
  rw [hyperboloidAmplitude_def]; linarith

private lemma det_klein_sq_eq_amplitude {W₀ W₁ W₂ : hyperboloid E₂} {q₀ q₁ q₂ : E₂}
    {s₀ s₁ s₂ : ℝ} (hs0 : s₀ ≠ 0) (hs1 : s₁ ≠ 0) (hs2 : s₂ ≠ 0)
    (hW₀ : (W₀ : ℝ × E₂) = (s₀⁻¹, s₀⁻¹ • q₀))
    (hW₁ : (W₁ : ℝ × E₂) = (s₁⁻¹, s₁⁻¹ • q₁))
    (hW₂ : (W₂ : ℝ × E₂) = (s₂⁻¹, s₂⁻¹ • q₂)) :
    inner ℝ (rot90 (q₁ - q₀)) (q₂ - q₀) ^ 2 =
      (s₀ * s₁ * s₂) ^ 2 * hyperboloidAmplitude W₀ W₁ W₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![(W₀ : ℝ × E₂).1, (W₀ : ℝ × E₂).2 0, (W₀ : ℝ × E₂).2 1],
      ![(W₁ : ℝ × E₂).1, (W₁ : ℝ × E₂).2 0, (W₁ : ℝ × E₂).2 1],
      ![(W₂ : ℝ × E₂).1, (W₂ : ℝ × E₂).2 0, (W₂ : ℝ × E₂).2 1]]
  have hdet : inner ℝ (rot90 (q₁ - q₀)) (q₂ - q₀) = (s₀ * s₁ * s₂) * M.det := by
    rw [inner_rot90_eq_det, Matrix.det_fin_three M]
    simp [M, hW₀, hW₁, hW₂]; field_simp [hs0, hs1, hs2]; ring
  rw [hdet, mul_pow, hyperboloid_gram_det_eq]

private lemma lorentzForm_tangent_linear_bound {P : hyperboloid E₂} (a b : ℝ) (U V : tangent P) :
    lorentzForm ((a • U + b • V : tangent P) : ℝ × E₂)
      ((a • U + b • V : tangent P) : ℝ × E₂) ≤
      2 * a ^ 2 * lorentzForm (U : ℝ × E₂) U + 2 * b ^ 2 * lorentzForm (V : ℝ × E₂) V := by
  have hnn := lorentzForm_tangent_nonneg P (a • U - b • V)
  have heq1 : ((a • U + b • V : tangent P) : ℝ × E₂) = a • (U : ℝ × E₂) + b • (V : ℝ × E₂) := rfl
  have heq2 : ((a • U - b • V : tangent P) : ℝ × E₂) = a • (U : ℝ × E₂) - b • (V : ℝ × E₂) := rfl
  rw [heq2] at hnn; rw [heq1]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    lorentzForm_comm (V : ℝ × E₂) U] at hnn ⊢
  linarith

private lemma lorentzForm_tangent_diff_bound {P : hyperboloid E₂} (Y₀ Y₁ : tangent P)
    {c₀ c₁ E₀ B : ℝ} (hc0 : 0 ≤ c₀) (hc1 : 0 ≤ c₁) (h0 : c₀ ≤ E₀) (h1 : c₁ ≤ E₀)
    (hY0 : lorentzForm (Y₀ : ℝ × E₂) Y₀ ≤ B) (hY1 : lorentzForm (Y₁ : ℝ × E₂) Y₁ ≤ B) :
    lorentzForm ((c₁ • Y₁ - c₀ • Y₀ : tangent P) : ℝ × E₂)
      ((c₁ • Y₁ - c₀ • Y₀ : tangent P) : ℝ × E₂) ≤ 4 * E₀ ^ 2 * B := by
  have hlin := lorentzForm_tangent_linear_bound c₁ (-c₀) Y₁ Y₀
  have hsub : (c₁ • Y₁ - c₀ • Y₀ : tangent P) = c₁ • Y₁ + (-c₀) • Y₀ := by module
  rw [hsub]
  nlinarith [sq_le_sq' (by linarith) h0, sq_le_sq' (by linarith) h1,
    show (-c₀) ^ 2 = c₀ ^ 2 by ring,
    lorentzForm_tangent_nonneg P Y₀, lorentzForm_tangent_nonneg P Y₁]

private lemma coord_bound_step {a u D sθ x norm_u norm_b : ℝ} (hD : D ≠ 0) (hsθ : 0 < sθ)
    (ha_pos : 0 < a) (hnorm_b : 0 ≤ norm_b) (hx : |x| = |u| / |D|) (hdet : norm_b * a * sθ ≤ |D|)
    (hcs : |u| ≤ a * norm_u) : x ^ 2 * norm_b ^ 2 ≤ norm_u ^ 2 / sθ ^ 2 := by
  have hnu : 0 ≤ norm_u := by nlinarith [abs_nonneg u]
  have hnum : |x| * (norm_b * a * sθ) ≤ a * norm_u := calc
    |x| * (norm_b * a * sθ) ≤ |x| * |D| := mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
    _ = |u| := by rw [hx, div_mul_cancel₀ _ (abs_ne_zero.mpr hD)]
    _ ≤ a * norm_u := hcs
  have hmul : |x| * norm_b * sθ ≤ norm_u :=
    le_of_mul_le_mul_left (by linarith : a * (|x| * norm_b * sθ) ≤ a * norm_u) ha_pos
  simpa [mul_pow, sq_abs, div_pow] using
    (sq_le_sq₀ (mul_nonneg (abs_nonneg x) hnorm_b) (div_nonneg hnu hsθ.le)).mpr
      ((le_div_iff₀ hsθ).mpr hmul)

private lemma basisPairEquiv_coord_bound {e₁ e₂ u : E₂}
    (hDp : inner ℝ (rot90 e₁) e₂ ≠ 0) {sθ : ℝ} (hsθ : 0 < sθ)
    (he1 : 0 < ‖e₁‖) (he2 : 0 < ‖e₂‖) (hdet : ‖e₁‖ * ‖e₂‖ * sθ ≤ |inner ℝ (rot90 e₁) e₂|) :
    let α := (basisPairEquiv e₁ e₂ hDp).symm u
    α 0 ^ 2 * ‖e₁‖ ^ 2 ≤ ‖u‖ ^ 2 / sθ ^ 2 ∧ α 1 ^ 2 * ‖e₂‖ ^ 2 ≤ ‖u‖ ^ 2 / sθ ^ 2 := by
  intro α
  refine ⟨coord_bound_step hDp hsθ he2 (norm_nonneg e₁)
      (by dsimp only [α]; rw [basisPairEquiv_symm_apply_zero]; exact abs_div _ _)
      (by linarith)
      (by simpa [rot90.norm_map, abs_neg] using abs_real_inner_le_norm (rot90 e₂) u),
    coord_bound_step hDp hsθ he1 (norm_nonneg e₂)
      (by dsimp only [α]; rw [basisPairEquiv_symm_apply_one]; exact abs_div _ _)
      (by rw [mul_comm ‖e₂‖]; exact hdet)
      (by simpa [rot90.norm_map] using abs_real_inner_le_norm (rot90 e₁) u)⟩

private lemma hyperbolic_triangle_side_bounds (H : HyperbolicTriangulation)
    {t' : Finset E₂} (ht' : t' ∈ H.faces) {q₀ q₁ q₂ : H.vertices}
    (hq01 : q₀ ≠ q₁) (hq02 : q₀ ≠ q₂) (hq12 : q₁ ≠ q₂)
    (ht'_eq : t' = {(q₀ : E₂), (q₁ : E₂), (q₂ : E₂)}) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hH_ang : ∀ t ∈ H.faces, ∀ u v w : H.vertices, (u : E₂) ∈ t → (v : E₂) ∈ t →
      (w : E₂) ∈ t → u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ H.hyperbolicInteriorAngle u v w) :
    let d₀₁ := H.hyperbolicEdgeLength q₀ q₁; let d₀₂ := H.hyperbolicEdgeLength q₀ q₂
    let d₁₂ := H.hyperbolicEdgeLength q₁ q₂; let sθ := Real.sin θ₀
    0 < Real.sinh d₀₁ ∧ 0 < Real.sinh d₀₂ ∧ 0 < Real.sinh d₁₂ ∧
    Real.cosh d₀₁ ≤ 2 / sθ ^ 2 ∧ Real.cosh d₀₂ ≤ 2 / sθ ^ 2 ∧ Real.cosh d₁₂ ≤ 2 / sθ ^ 2 ∧
    Real.sinh d₀₂ ≤ sθ⁻¹ * Real.sinh d₀₁ ∧ Real.sinh d₁₂ ≤ sθ⁻¹ * Real.sinh d₀₁ ∧
    Real.sinh d₀₁ ≤ sθ⁻¹ * Real.sinh d₀₂ ∧ Real.sinh d₁₂ ≤ sθ⁻¹ * Real.sinh d₀₂ := by
  have hm0 : (q₀ : E₂) ∈ t' := ht'_eq ▸ by simp
  have hm1 : (q₁ : E₂) ∈ t' := ht'_eq ▸ by simp
  have hm2 : (q₂ : E₂) ∈ t' := ht'_eq ▸ by simp
  have hang {a b c : H.vertices} (ha : (a : E₂) ∈ t') (hb : (b : E₂) ∈ t') (hc : (c : E₂) ∈ t')
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) := hH_ang t' ht' a b c ha hb hc hab hbc hca
  have hB01 := H.cosh_hyperbolicEdgeLength_le_of_angle_ge hθ₀ hq01 hq12 hq02.symm
    (hang hm0 hm1 hm2 hq01 hq12 hq02.symm) (hang hm1 hm2 hm0 hq12 hq02.symm hq01)
    (hang hm2 hm0 hm1 hq02.symm hq01 hq12)
  have hB02 := H.cosh_hyperbolicEdgeLength_le_of_angle_ge hθ₀ hq02 hq12.symm hq01.symm
    (hang hm0 hm2 hm1 hq02 hq12.symm hq01.symm) (hang hm2 hm1 hm0 hq12.symm hq01.symm hq02)
    (hang hm1 hm0 hm2 hq01.symm hq02 hq12.symm)
  have hB12 := H.cosh_hyperbolicEdgeLength_le_of_angle_ge hθ₀ hq12 hq02.symm hq01
    (hang hm1 hm2 hm0 hq12 hq02.symm hq01) (hang hm2 hm0 hm1 hq02.symm hq01 hq12)
    (hang hm0 hm1 hm2 hq01 hq12 hq02.symm)
  have hB10 := H.cosh_hyperbolicEdgeLength_le_of_angle_ge hθ₀ hq01.symm hq02 hq12.symm
    (hang hm1 hm0 hm2 hq01.symm hq02 hq12.symm) (hang hm0 hm2 hm1 hq02 hq12.symm hq01.symm)
    (hang hm2 hm1 hm0 hq12.symm hq01.symm hq02)
  have hB20 := H.cosh_hyperbolicEdgeLength_le_of_angle_ge hθ₀ hq02.symm hq01 hq12
    (hang hm2 hm0 hm1 hq02.symm hq01 hq12) (hang hm0 hm1 hm2 hq01 hq12 hq02.symm)
    (hang hm1 hm2 hm0 hq12 hq02.symm hq01)
  have hd01 := Real.sinh_pos_iff.mpr hB01.2.2.1
  have hd02 := Real.sinh_pos_iff.mpr hB02.2.2.1
  have hr10 := hB10.2.1; rw [H.hyperbolicEdgeLength_comm q₁ q₀] at hr10
  have hr20 := hB20.2.1
  rw [H.hyperbolicEdgeLength_comm q₂ q₀, H.hyperbolicEdgeLength_comm q₂ q₁] at hr20
  exact ⟨hd01, hd02, Real.sinh_pos_iff.mpr hB12.2.2.1, hB01.1, hB02.1, hB12.1,
    (div_le_iff₀ hd01).mp hB01.2.1, (div_le_iff₀ hd01).mp hr10,
    (div_le_iff₀ hd02).mp hB02.2.1, (div_le_iff₀ hd02).mp hr20⟩

private lemma sum_le_one_of_hyperboloid_comb {P W₀ W₁ W₂ : hyperboloid E₂}
    {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁) (h2 : 0 < θ₂)
    (hcomb : (P : ℝ × E₂) = θ₀ • (W₀ : ℝ × E₂) + θ₁ • (W₁ : ℝ × E₂) + θ₂ • (W₂ : ℝ × E₂)) :
    θ₀ + θ₁ + θ₂ ≤ 1 := by
  have hself (A : hyperboloid E₂) : -lorentzForm (A : ℝ × E₂) A = 1 := by
    rw [lorentzForm_self_eq_neg_one]; ring
  have hpair (A B : hyperboloid E₂) : 1 ≤ -lorentzForm (A : ℝ × E₂) B := by
    rw [← cosh_hyperboloidDist]; exact Real.one_le_cosh _
  have hexp : -lorentzForm (P : ℝ × E₂) P =
      θ₀ ^ 2 * (-lorentzForm (W₀ : ℝ × E₂) W₀) + θ₁ ^ 2 * (-lorentzForm (W₁ : ℝ × E₂) W₁) +
      θ₂ ^ 2 * (-lorentzForm (W₂ : ℝ × E₂) W₂) + 2 * θ₀ * θ₁ * (-lorentzForm (W₀ : ℝ × E₂) W₁) +
      2 * θ₀ * θ₂ * (-lorentzForm (W₀ : ℝ × E₂) W₂) +
      2 * θ₁ * θ₂ * (-lorentzForm (W₁ : ℝ × E₂) W₂) := by
    conv_lhs => rw [hcomb]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_comm (W₁ : ℝ × E₂) W₀, lorentzForm_comm (W₂ : ℝ × E₂) W₀,
      lorentzForm_comm (W₂ : ℝ × E₂) W₁]; ring
  rw [hself W₀, hself W₁, hself W₂, hself P] at hexp
  have h01 := mul_le_mul_of_nonneg_left (hpair W₀ W₁) (mul_pos h0 h1).le
  have h02 := mul_le_mul_of_nonneg_left (hpair W₀ W₂) (mul_pos h0 h2).le
  have h12 := mul_le_mul_of_nonneg_left (hpair W₁ W₂) (mul_pos h1 h2).le
  nlinarith [show (θ₀ + θ₁ + θ₂) ^ 2 ≤ 1 by linarith [show (θ₀ + θ₁ + θ₂) ^ 2 =
    θ₀ ^ 2 * 1 + θ₁ ^ 2 * 1 + θ₂ ^ 2 * 1 + 2 * (θ₀ * θ₁) + 2 * (θ₀ * θ₂) + 2 * (θ₁ * θ₂) by ring]]

private lemma neg_lorentzForm_comb_le {P W₀ W₁ W₂ U : hyperboloid E₂}
    {θ₀ θ₁ θ₂ M : ℝ} (h0 : 0 ≤ θ₀) (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (hsum : θ₀ + θ₁ + θ₂ ≤ 1)
    (hM : 0 ≤ M)
    (hcomb : (P : ℝ × E₂) = θ₀ • (W₀ : ℝ × E₂) + θ₁ • (W₁ : ℝ × E₂) + θ₂ • (W₂ : ℝ × E₂))
    (a0 : -lorentzForm (W₀ : ℝ × E₂) U ≤ M) (a1 : -lorentzForm (W₁ : ℝ × E₂) U ≤ M)
    (a2 : -lorentzForm (W₂ : ℝ × E₂) U ≤ M) : -lorentzForm (P : ℝ × E₂) U ≤ M := by
  rw [hcomb]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left a0 h0, mul_le_mul_of_nonneg_left a1 h1,
    mul_le_mul_of_nonneg_left a2 h2]

private lemma euclidean_triangle_bounds (T : PlanarTriangulation) {t : Finset E₂}
    (ht : t ∈ T.faces) {p₀ p₁ p₂ : E₂} (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    (ht_eq : t = {p₀, p₁, p₂}) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀_pi2 : θ₀ < Real.pi / 2)
    (hT_ang : ∀ t ∈ T.faces, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ ∠ u v w) :
    let e₁ := p₁ - p₀; let e₂ := p₂ - p₀; let sθ := Real.sin θ₀
    0 < ‖e₁‖ ∧ 0 < ‖e₂‖ ∧ ‖e₁‖ ≤ sθ⁻¹ * ‖e₂‖ ∧ ‖e₂‖ ≤ sθ⁻¹ * ‖e₁‖ ∧
      ‖e₁‖ * ‖e₂‖ * sθ ≤ |inner ℝ (rot90 e₁) e₂| := by
  intro e₁ e₂ sθ
  have he1 : 0 < ‖e₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp01.symm)
  have he2 : 0 < ‖e₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp02.symm)
  have he12 : 0 < ‖p₂ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp12.symm)
  have hsθ_pos : 0 < sθ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hE_ang (a b c : E₂) (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : sθ ≤ Real.sin (∠ a b c) := by
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab.symm
    exact sin_ge_sin_of_le_pi_sub hθ₀ hθ₀_pi2 (hT_ang t ht a ha b hb c hc hab hbc hca)
      (by linarith [hT_ang t ht b hb c hc a ha hbc hca hab, hT_ang t ht c hc a ha b hb hca hab hbc])
  have hs0 := hE_ang p₁ p₀ p₂ (ht_eq ▸ by simp) (ht_eq ▸ by simp) (ht_eq ▸ by simp)
    hp01.symm hp02 hp12.symm
  have hs1 := hE_ang p₀ p₁ p₂ (ht_eq ▸ by simp) (ht_eq ▸ by simp) (ht_eq ▸ by simp)
    hp01 hp12 hp02.symm
  have hs2 := hE_ang p₀ p₂ p₁ (ht_eq ▸ by simp) (ht_eq ▸ by simp) (ht_eq ▸ by simp)
    hp02 hp12.symm hp01.symm
  have hE_sines : ‖e₁‖ * Real.sin (∠ p₀ p₁ p₂) = ‖e₂‖ * Real.sin (∠ p₀ p₂ p₁) := by
    have hdet1 : |inner ℝ (rot90 (p₀ - p₁)) (p₂ - p₁)| =
        ‖p₀ - p₁‖ * ‖p₂ - p₁‖ * Real.sin (∠ p₀ p₁ p₂) := by
      simpa [EuclideanGeometry.angle, vsub_eq_sub] using
        abs_inner_rot90_eq_norm_mul_sin (p₀ - p₁) (p₂ - p₁)
    have hdet2 : |inner ℝ (rot90 (p₀ - p₂)) (p₁ - p₂)| =
        ‖p₀ - p₂‖ * ‖p₁ - p₂‖ * Real.sin (∠ p₀ p₂ p₁) := by
      simpa [EuclideanGeometry.angle, vsub_eq_sub] using
        abs_inner_rot90_eq_norm_mul_sin (p₀ - p₂) (p₁ - p₂)
    have heq : inner ℝ (rot90 (p₀ - p₁)) (p₂ - p₁) = -inner ℝ (rot90 (p₀ - p₂)) (p₁ - p₂) := by
      simp only [inner_rot90_eq_det, PiLp.sub_apply]; ring
    rw [heq, abs_neg] at hdet1; have h12 := hdet1.symm.trans hdet2
    rw [norm_sub_rev p₀ p₁, norm_sub_rev p₀ p₂, norm_sub_rev p₁ p₂] at h12
    exact mul_right_cancel₀ he12.ne' (by linarith)
  refine ⟨he1, he2, (le_inv_mul_iff₀ hsθ_pos).mpr ?_, (le_inv_mul_iff₀ hsθ_pos).mpr ?_, ?_⟩
  · calc sθ * ‖e₁‖ = ‖e₁‖ * sθ := mul_comm _ _
      _ ≤ ‖e₁‖ * Real.sin (∠ p₀ p₁ p₂) := mul_le_mul_of_nonneg_left hs1 he1.le
      _ = ‖e₂‖ * Real.sin (∠ p₀ p₂ p₁) := hE_sines
      _ ≤ ‖e₂‖ * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) he2.le
      _ = ‖e₂‖ := mul_one _
  · calc sθ * ‖e₂‖ = ‖e₂‖ * sθ := mul_comm _ _
      _ ≤ ‖e₂‖ * Real.sin (∠ p₀ p₂ p₁) := mul_le_mul_of_nonneg_left hs2 he2.le
      _ = ‖e₁‖ * Real.sin (∠ p₀ p₁ p₂) := hE_sines.symm
      _ ≤ ‖e₁‖ * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) he1.le
      _ = ‖e₁‖ := mul_one _
  · rw [abs_inner_rot90_eq_norm_mul_sin]; exact mul_le_mul_of_nonneg_left hs0 (by positivity)

private lemma opNorm_term_bound {a lX n_e n_e' sh1 sh2 sθ E₀ nu : ℝ}
    (hsθ : 0 < sθ) (he : 0 < n_e) (he' : 0 < n_e') (hsh1 : 0 < sh1)
    (ha : a ^ 2 * n_e ^ 2 ≤ nu ^ 2 / sθ ^ 2) (hX : lX ≤ 4 * E₀ ^ 2 * (sθ⁻¹ * sh1) ^ 2)
    (hsh_r : sh1 ≤ sθ⁻¹ * sh2) (he_r : n_e' ≤ sθ⁻¹ * n_e) :
    a ^ 2 * lX ≤ (4 * E₀ ^ 2 / sθ ^ 6) * ((sh1 * sh2) / (n_e * n_e')) * nu ^ 2 := by
  have hsh2_nn : 0 ≤ sh2 :=
    nonneg_of_mul_nonneg_right (hsh1.le.trans hsh_r) (inv_pos.mpr hsθ)
  have hratio : sh1 ^ 2 / n_e ^ 2 ≤ sθ⁻¹ ^ 2 * ((sh1 * sh2) / (n_e * n_e')) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos he) (mul_pos he he')]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hsh_r he_r he'.le (by positivity))
      (mul_pos hsh1 he).le]
  have hA : a ^ 2 * lX ≤ (a ^ 2 * n_e ^ 2) * (4 * E₀ ^ 2 * sθ⁻¹ ^ 2) * (sh1 ^ 2 / n_e ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hX (sq_nonneg a)).trans (le_of_eq ?_); field_simp [he.ne']
  have hB : (a ^ 2 * n_e ^ 2) * (4 * E₀ ^ 2 * sθ⁻¹ ^ 2) * (sh1 ^ 2 / n_e ^ 2) ≤
      (nu ^ 2 / sθ ^ 2) * (4 * E₀ ^ 2 * sθ⁻¹ ^ 2) *
        (sθ⁻¹ ^ 2 * ((sh1 * sh2) / (n_e * n_e'))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hratio
      (by positivity) (by positivity)
  refine hA.trans (hB.trans (le_of_eq ?_)); field_simp [hsθ.ne']

private lemma tangentProjection_diff_eq {W₀ W₁ : hyperboloid E₂} {q₀ q₁ : E₂}
    {s s₀ s₁ : ℝ} (hs : s ≠ 0) (hs0 : s₀ ≠ 0) (hs1 : s₁ ≠ 0)
    (hW₀ : (W₀ : ℝ × E₂) = (s₀⁻¹, s₀⁻¹ • q₀)) (hW₁ : (W₁ : ℝ × E₂) = (s₁⁻¹, s₁⁻¹ • q₁)) :
    (0, s⁻¹ • (q₁ - q₀)) = (s₁ / s) • (W₁ : ℝ × E₂) - (s₀ / s) • (W₀ : ℝ × E₂) := by
  apply Prod.ext
  · change (0 : ℝ) = (s₁ / s) * (W₁ : ℝ × E₂).1 - (s₀ / s) * (W₀ : ℝ × E₂).1
    rw [hW₀, hW₁]; field_simp [hs, hs0, hs1]; ring
  · change s⁻¹ • (q₁ - q₀) = (s₁ / s) • (W₁ : ℝ × E₂).2 - (s₀ / s) • (W₀ : ℝ × E₂).2
    rw [hW₀, hW₁, smul_smul, smul_smul, smul_sub]
    congr 1 <;> congr 1 <;> field_simp [hs, hs0, hs1]

private lemma tangent_norm_sq_le_of_lorentz_le {P A : hyperboloid E₂} {M : ℝ}
    (hA : -lorentzForm (P : ℝ × E₂) A ≤ M) :
    lorentzForm (tangentProjection P (A : ℝ × E₂) : ℝ × E₂)
      (tangentProjection P (A : ℝ × E₂)) ≤ M ^ 2 - 1 := by
  rw [lorentzForm_tangentProjection_self, lorentzForm_self_eq_neg_one]
  have h1 : 1 ≤ -lorentzForm (P : ℝ × E₂) A := by
    rw [← cosh_hyperboloidDist]; exact Real.one_le_cosh _
  nlinarith [show lorentzForm (P : ℝ × E₂) A ^ 2 ≤ M ^ 2 by nlinarith]

private lemma max3_cosh_sq_sub_one_le {d0 d1 d2 sθ B : ℝ} (hsθ : 0 < sθ) (hB : 0 ≤ B)
    (h0 : Real.sinh d0 ≤ sθ⁻¹ * B) (h1 : Real.sinh d1 ≤ sθ⁻¹ * B) (h2 : Real.sinh d2 ≤ sθ⁻¹ * B)
    (hn0 : 0 ≤ Real.sinh d0) (hn1 : 0 ≤ Real.sinh d1) (hn2 : 0 ≤ Real.sinh d2) :
    max (Real.cosh d0) (max (Real.cosh d1) (Real.cosh d2)) ^ 2 - 1 ≤ (sθ⁻¹ * B) ^ 2 := by
  have hnn : 0 ≤ sθ⁻¹ * B := mul_nonneg (inv_nonneg.mpr hsθ.le) hB
  have hc (d : ℝ) (hn : 0 ≤ Real.sinh d) (h : Real.sinh d ≤ sθ⁻¹ * B) :
      Real.cosh d ^ 2 - 1 ≤ (sθ⁻¹ * B) ^ 2 := by
    rw [show Real.cosh d ^ 2 - 1 = Real.sinh d ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq d]]
    exact (sq_le_sq₀ hn hnn).mpr h
  rcases le_total (Real.cosh d0) (max (Real.cosh d1) (Real.cosh d2)) with hm | hm
  · rw [max_eq_right hm]; rcases le_total (Real.cosh d1) (Real.cosh d2) with hm' | hm'
    · rw [max_eq_right hm']; exact hc d2 hn2 h2
    · rw [max_eq_left hm']; exact hc d1 hn1 h1
  · rw [max_eq_left hm]; exact hc d0 hn0 h0

private lemma face_dilatation_le
    (T : PlanarTriangulation) (H : HyperbolicTriangulation) (iso : PlanarToHyperbolicIso T H)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀_pi2 : θ₀ < Real.pi / 2)
    (hT_ang : ∀ t ∈ T.faces, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ ∠ u v w)
    (hH_ang : ∀ t ∈ H.faces, ∀ u v w : H.vertices, (u : E₂) ∈ t → (v : E₂) ∈ t →
      (w : E₂) ∈ t → u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ H.hyperbolicInteriorAngle u v w)
    (t : {t : Finset E₂ // t ∈ T.faces})
    {x : E₂} (hx : x ∈ interior (convexHull ℝ (t.1 : Set E₂))) :
    let sθ := Real.sin θ₀; let C₀ := 2 / sθ ^ 2; let E₀ := C₀ + Real.sqrt (C₀ ^ 2 - 1)
    let K := 16 * E₀ ^ 5 / sθ ^ 7; let w := iso.piecewiseAffineMap x
    let hw : w ∈ Metric.ball (0 : E₂) 1 :=
      iso.bijOn_piecewiseAffineMap.mapsTo (Set.mem_univ x)
    let dfx := (iso.faceLinear t).trans (kleinToPoincareEquiv w hw)
    dfx.outerDilatation ≤ K ∧ dfx.innerDilatation ≤ K := by
  intro sθ C₀ E₀ K w hw dfx
  have hsθ_pos : 0 < sθ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsθ_le : sθ ≤ 1 := Real.sin_le_one θ₀
  have hC₀_ge : 1 ≤ C₀ := by
    have : sθ ^ 2 ≤ 1 := by nlinarith
    linarith [show 2 ≤ C₀ from (le_div_iff₀ (sq_pos_of_pos hsθ_pos)).mpr (by nlinarith)]
  let p₀ := T.faceVertex t 0; let p₁ := T.faceVertex t 1; let p₂ := T.faceVertex t 2
  let q₀ := iso.toEquiv p₀; let q₁ := iso.toEquiv p₁; let q₂ := iso.toEquiv p₂
  let s := Real.sqrt (1 - ‖w‖ ^ 2)
  let s₀ := Real.sqrt (1 - ‖(q₀ : E₂)‖ ^ 2); let s₁ := Real.sqrt (1 - ‖(q₁ : E₂)‖ ^ 2)
  let s₂ := Real.sqrt (1 - ‖(q₂ : E₂)‖ ^ 2)
  let e₁ := (p₁ : E₂) - p₀; let e₂ := (p₂ : E₂) - p₀
  let d₀₁ := H.hyperbolicEdgeLength q₀ q₁; let d₀₂ := H.hyperbolicEdgeLength q₀ q₂
  let d₁₂ := H.hyperbolicEdgeLength q₁ q₂
  have hinj := T.faceVertex_injective t
  have ht_eq := T.face_eq_triple_faceVertex t
  have hp01 : p₀ ≠ p₁ := hinj.ne (by decide : (0 : Fin 3) ≠ 1)
  have hp02 : p₀ ≠ p₂ := hinj.ne (by decide : (0 : Fin 3) ≠ 2)
  have hp12 : p₁ ≠ p₂ := hinj.ne (by decide : (1 : Fin 3) ≠ 2)
  have hq01 : q₀ ≠ q₁ := fun h ↦ hp01 (iso.toEquiv.injective h)
  have hq02 : q₀ ≠ q₂ := fun h ↦ hp02 (iso.toEquiv.injective h)
  have hq12 : q₁ ≠ q₂ := fun h ↦ hp12 (iso.toEquiv.injective h)
  have hDp := T.faceVertex_det_ne_zero t; have hDq := iso.mapFace_det_ne_zero t
  obtain ⟨b₀, b₁, b₂, hb₀_pos, hb₁_pos, hb₂_pos, hb_sum, hb_comb⟩ :=
    (mem_interior_convexHull_triple_iff hDp).mp (ht_eq ▸ hx)
  have hw_comb : w = b₀ • (q₀ : E₂) + b₁ • (q₁ : E₂) + b₂ • (q₂ : E₂) := by
    have hpa := iso.piecewiseAffineMap_eq_faceLinear t (interior_subset hx)
    have hx_sub : x - (p₀ : E₂) = b₁ • e₁ + b₂ • e₂ := by
      calc x - (p₀ : E₂) = (b₀ • (p₀ : E₂) + b₁ • (p₁ : E₂) +
            b₂ • (p₂ : E₂)) - (b₀ + b₁ + b₂) • (p₀ : E₂) := by
            rw [hb_comb, hb_sum, one_smul]
        _ = _ := by module
    dsimp only [w]; rw [hpa, hx_sub, map_add, map_smul, map_smul]
    change (q₀ : E₂) + (b₁ • iso.faceLinear t ((p₁ : E₂) - p₀) +
        b₂ • iso.faceLinear t ((p₂ : E₂) - p₀)) = _
    rw [iso.faceLinear_apply_sub_one, iso.faceLinear_apply_sub_two]
    calc (q₀ : E₂) + (b₁ • ((q₁ : E₂) - q₀) + b₂ • ((q₂ : E₂) - q₀))
        = (b₀ + b₁ + b₂) • (q₀ : E₂) + (b₁ • ((q₁ : E₂) - q₀) + b₂ • ((q₂ : E₂) - q₀)) := by
          rw [hb_sum, one_smul]
      _ = _ := by module
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1w
  have hs0_pos := sqrt_one_sub_klein_pos H q₀
  have hs1_pos := sqrt_one_sub_klein_pos H q₁
  have hs2_pos := sqrt_one_sub_klein_pos H q₂
  let W₀ := H.hyperboloidPoint q₀; let W₁ := H.hyperboloidPoint q₁; let W₂ := H.hyperboloidPoint q₂
  have hW₀_val := val_hyperboloidPoint H q₀; have hW₁_val := val_hyperboloidPoint H q₁
  have hW₂_val := val_hyperboloidPoint H q₂
  have hP_mem : (s⁻¹, s⁻¹ • w) ∈ hyperboloid E₂ := by
    rw [mem_hyperboloid, minkowskiNormSq_def]; refine ⟨inv_pos.mpr hs_pos, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow, inv_pow,
      Real.sq_sqrt h1w.le]; field_simp [h1w.ne']
  let P_hyp : hyperboloid E₂ := ⟨(s⁻¹, s⁻¹ • w), hP_mem⟩
  have hP_comb : (P_hyp : ℝ × E₂) =
      (b₀ * s₀ / s) • (W₀ : ℝ × E₂) + (b₁ * s₁ / s) • (W₁ : ℝ × E₂) +
        (b₂ * s₂ / s) • (W₂ : ℝ × E₂) := by
    apply Prod.ext
    · change s⁻¹ = (b₀ * s₀ / s) * (W₀ : ℝ × E₂).1 + (b₁ * s₁ / s) * (W₁ : ℝ × E₂).1 +
        (b₂ * s₂ / s) * (W₂ : ℝ × E₂).1
      rw [hW₀_val, hW₁_val, hW₂_val]; dsimp only [s₀, s₁, s₂]
      field_simp [hs_pos.ne', hs0_pos.ne', hs1_pos.ne', hs2_pos.ne']; nlinarith [hb_sum]
    · change s⁻¹ • w = (b₀ * s₀ / s) • (W₀ : ℝ × E₂).2 + (b₁ * s₁ / s) • (W₁ : ℝ × E₂).2 +
        (b₂ * s₂ / s) • (W₂ : ℝ × E₂).2
      rw [hW₀_val, hW₁_val, hW₂_val, hw_comb, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      simp only [smul_smul]; dsimp only [s₀, s₁, s₂]
      congr 1; · congr 1 <;> congr 1 <;> field_simp [hs_pos.ne', hs0_pos.ne', hs1_pos.ne']
      · congr 1; field_simp [hs_pos.ne', hs2_pos.ne']
  have hθ_sum := sum_le_one_of_hyperboloid_comb (div_pos (mul_pos hb₀_pos hs0_pos) hs_pos)
    (div_pos (mul_pos hb₁_pos hs1_pos) hs_pos) (div_pos (mul_pos hb₂_pos hs2_pos) hs_pos)
    hP_comb
  obtain ⟨hd₀₁, hd₀₂, hd₁₂, hC01, hC02, hC12, hr_02_01, hr_12_01, hr_01_02, hr_12_02⟩ :=
    hyperbolic_triangle_side_bounds H (iso.mapFace_mem t.2) hq01 hq02 hq12
      (iso.mapFace_eq_triple t) hθ₀ hH_ang
  let Mmax := max (Real.cosh d₀₁) (max (Real.cosh d₁₂) (Real.cosh d₀₂))
  have hMmax_le : Mmax ≤ C₀ := max_le hC01 (max_le hC12 hC02)
  have hM1 : 1 ≤ Mmax := le_trans (Real.one_le_cosh d₀₁) (le_max_left _ _)
  have hP_dot (j : Fin 3) : -lorentzForm (P_hyp : ℝ × E₂) (![W₀, W₁, W₂] j) ≤ Mmax := by
    have hself (A : hyperboloid E₂) : -lorentzForm (A : ℝ × E₂) A ≤ Mmax := by
      rw [lorentzForm_self_eq_neg_one]; linarith
    have h01 : -lorentzForm (W₀ : ℝ × E₂) W₁ ≤ Mmax := by
      rw [← cosh_hyperboloidDist, H.hyperboloidDist_hyperboloidPoint]; exact le_max_left _ _
    have h02 : -lorentzForm (W₀ : ℝ × E₂) W₂ ≤ Mmax := by
      rw [← cosh_hyperboloidDist, H.hyperboloidDist_hyperboloidPoint]
      exact le_max_of_le_right (le_max_right _ _)
    have h12 : -lorentzForm (W₁ : ℝ × E₂) W₂ ≤ Mmax := by
      rw [← cosh_hyperboloidDist, H.hyperboloidDist_hyperboloidPoint]
      exact le_max_of_le_right (le_max_left _ _)
    have hcomb := neg_lorentzForm_comb_le (U := ![W₀, W₁, W₂] j)
      (div_nonneg (mul_nonneg hb₀_pos.le hs0_pos.le) hs_pos.le)
      (div_nonneg (mul_nonneg hb₁_pos.le hs1_pos.le) hs_pos.le)
      (div_nonneg (mul_nonneg hb₂_pos.le hs2_pos.le) hs_pos.le)
      hθ_sum (zero_le_one.trans hM1) hP_comb
    fin_cases j
    · exact hcomb (hself W₀) (by rw [lorentzForm_comm]; exact h01)
        (by rw [lorentzForm_comm]; exact h02)
    · exact hcomb h01 (hself W₁) (by rw [lorentzForm_comm]; exact h12)
    · exact hcomb h02 h12 (hself W₂)
  have hsr0 := time_ratio_symm hC₀_ge hs_pos hs0_pos rfl (congrArg Prod.fst hW₀_val)
    ((hP_dot 0).trans hMmax_le)
  have hsr1 := time_ratio_symm hC₀_ge hs_pos hs1_pos rfl (congrArg Prod.fst hW₁_val)
    ((hP_dot 1).trans hMmax_le)
  have hsr2 := time_ratio_symm hC₀_ge hs_pos hs2_pos rfl (congrArg Prod.fst hW₂_val)
    ((hP_dot 2).trans hMmax_le)
  obtain ⟨he1, he2, hEr12, hEr21, hdet_E⟩ := euclidean_triangle_bounds T t.2
    (fun h ↦ hp01 (Subtype.ext h)) (fun h ↦ hp02 (Subtype.ext h)) (fun h ↦ hp12 (Subtype.ext h))
    ht_eq hθ₀ hθ₀_pi2 hT_ang
  have h_opNorm_sq : ‖(dfx : E₂ →L[ℝ] E₂)‖ ^ 2 ≤ s ^ 2 * (16 * E₀ ^ 2 / sθ ^ 6) *
      ((1 + s)⁻¹ ^ 2 * ((Real.sinh d₀₁ * Real.sinh d₀₂) / (‖e₁‖ * ‖e₂‖))) := by
    let Y₀ := tangentProjection P_hyp (W₀ : ℝ × E₂)
    let Y₁ := tangentProjection P_hyp (W₁ : ℝ × E₂)
    let Y₂ := tangentProjection P_hyp (W₂ : ℝ × E₂)
    have hinv1 : 1 ≤ sθ⁻¹ := (one_le_inv₀ hsθ_pos).mpr hsθ_le
    have hM_le_01 : Mmax ^ 2 - 1 ≤ (sθ⁻¹ * Real.sinh d₀₁) ^ 2 :=
      max3_cosh_sq_sub_one_le hsθ_pos hd₀₁.le (le_mul_of_one_le_left hd₀₁.le hinv1)
        hr_12_01 hr_02_01 hd₀₁.le hd₁₂.le hd₀₂.le
    have hM_le_02 : Mmax ^ 2 - 1 ≤ (sθ⁻¹ * Real.sinh d₀₂) ^ 2 :=
      max3_cosh_sq_sub_one_le hsθ_pos hd₀₂.le hr_01_02 hr_12_02
        (le_mul_of_one_le_left hd₀₂.le hinv1) hd₀₁.le hd₁₂.le hd₀₂.le
    let X₁ : tangent P_hyp := (s₁ / s) • Y₁ - (s₀ / s) • Y₀
    let X₂ : tangent P_hyp := (s₂ / s) • Y₂ - (s₀ / s) • Y₀
    have hX₁ := lorentzForm_tangent_diff_bound Y₀ Y₁ (by positivity) (by positivity) hsr0.2 hsr1.2
      ((tangent_norm_sq_le_of_lorentz_le (hP_dot 0)).trans hM_le_01)
      ((tangent_norm_sq_le_of_lorentz_le (hP_dot 1)).trans hM_le_01)
    have hX₂ := lorentzForm_tangent_diff_bound Y₀ Y₂ (by positivity) (by positivity) hsr0.2 hsr2.2
      ((tangent_norm_sq_le_of_lorentz_le (hP_dot 0)).trans hM_le_02)
      ((tangent_norm_sq_le_of_lorentz_le (hP_dot 2)).trans hM_le_02)
    let R := s ^ 2 * (16 * E₀ ^ 2 / sθ ^ 6) *
      ((1 + s)⁻¹ ^ 2 * ((Real.sinh d₀₁ * Real.sinh d₀₂) / (‖e₁‖ * ‖e₂‖)))
    refine ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg R)).mpr
      (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg R) fun u ↦ ?_)).trans_eq
      (Real.sq_sqrt (by positivity))
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg u))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    let α := (basisPairEquiv e₁ e₂ hDp).symm u
    have hu_eq : u = α 0 • e₁ + α 1 • e₂ :=
      ((basisPairEquiv_apply e₁ e₂ hDp α).symm.trans
        ((basisPairEquiv e₁ e₂ hDp).apply_symm_apply u)).symm
    have hLu_eq : iso.faceLinear t u = α 0 • ((q₁ : E₂) - q₀) + α 1 • ((q₂ : E₂) - q₀) := by
      rw [hu_eq, map_add, map_smul, map_smul, iso.faceLinear_apply_sub_one,
        iso.faceLinear_apply_sub_two]
    let N : ℝ × E₂ := (0, s⁻¹ • iso.faceLinear t u)
    have hN_eq : tangentProjection P_hyp N = α 0 • X₁ + α 1 • X₂ := by
      have hN_lin : N = α 0 • (0, s⁻¹ • ((q₁ : E₂) - q₀)) +
          α 1 • (0, s⁻¹ • ((q₂ : E₂) - q₀)) := by
        apply Prod.ext; · simp [N]
        · change s⁻¹ • iso.faceLinear t u = _
          rw [hLu_eq]; simp [smul_add, smul_smul, mul_comm s⁻¹]
      rw [hN_lin, tangentProjection_diff_eq hs_pos.ne' hs0_pos.ne' hs1_pos.ne' hW₀_val hW₁_val,
        tangentProjection_diff_eq hs_pos.ne' hs0_pos.ne' hs2_pos.ne' hW₀_val hW₂_val]
      simp only [map_add, map_smul, map_sub]; rfl
    have hDv_eq : ‖(dfx : E₂ →L[ℝ] E₂) u‖ ^ 2 = (1 + s)⁻¹ ^ 2 * s ^ 2 *
        lorentzForm (tangentProjection P_hyp N : ℝ × E₂) (tangentProjection P_hyp N) := by
      change ‖kleinToPoincareFDeriv w (iso.faceLinear t u)‖ ^ 2 = _
      rw [kleinToPoincareFDeriv_norm_sq hw, lorentzForm_tangentProjection_self]
      have hNN : lorentzForm N N = s⁻¹ ^ 2 * ‖iso.faceLinear t u‖ ^ 2 := by
        rw [lorentzForm_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hs_pos)]; simp [N]; ring
      have hPN : lorentzForm (P_hyp : ℝ × E₂) N =
          s⁻¹ ^ 2 * inner ℝ w (iso.faceLinear t u) := by
        rw [lorentzForm_apply, inner_smul_left, inner_smul_right]; simp [P_hyp, N]; ring
      rw [hNN, hPN]; field_simp [hs_pos.ne']; ring
    obtain ⟨hα0, hα1⟩ := basisPairEquiv_coord_bound hDp hsθ_pos he1 he2 hdet_E (u := u)
    have ht1 := opNorm_term_bound hsθ_pos he1 he2 hd₀₁ hα0 hX₁ hr_01_02 hEr21
    have ht2 := opNorm_term_bound hsθ_pos he2 he1 hd₀₂ hα1 hX₂ hr_02_01 hEr12
    rw [mul_comm (Real.sinh d₀₂), mul_comm ‖e₂‖] at ht2
    have h_tan : lorentzForm (tangentProjection P_hyp N : ℝ × E₂) (tangentProjection P_hyp N) ≤
        (16 * E₀ ^ 2 / sθ ^ 6) * ((Real.sinh d₀₁ * Real.sinh d₀₂) / (‖e₁‖ * ‖e₂‖)) * ‖u‖ ^ 2 := by
      rw [hN_eq]
      have hadd := add_le_add (mul_le_mul_of_nonneg_left ht1 zero_le_two)
        (mul_le_mul_of_nonneg_left ht2 zero_le_two)
      have hlin := lorentzForm_tangent_linear_bound (α 0) (α 1) X₁ X₂
      dsimp only [α, X₁, X₂, s₀, s₁, s₂, d₀₁, d₀₂, e₁, e₂, sθ, C₀, E₀, p₀, p₁, p₂] at hlin hadd ⊢
      simp only [← mul_assoc] at hadd
      exact hlin.trans (hadd.trans (le_of_eq (by ring)))
    rw [hDv_eq]
    refine (mul_le_mul_of_nonneg_left h_tan (by positivity)).trans (le_of_eq ?_)
    dsimp only [R]; ring
  have h_abs_det : (1 + s)⁻¹ ^ 2 * s⁻¹ *
      (s₀ * s₁ * s₂ * Real.sinh d₀₁ * Real.sinh d₀₂ * sθ / (‖e₁‖ * ‖e₂‖)) ≤
      |LinearMap.det (dfx : E₂ →ₗ[ℝ] E₂)| := by
    let Bp := basisPairEquiv e₁ e₂ hDp
    let Bq := basisPairEquiv ((q₁ : E₂) - q₀) ((q₂ : E₂) - q₀) hDq
    have hdet_comp : LinearMap.det (dfx : E₂ →ₗ[ℝ] E₂) = ((1 + s)⁻¹ ^ 2 * s⁻¹) *
        (inner ℝ (rot90 ((q₁ : E₂) - q₀)) ((q₂ : E₂) - q₀) * (inner ℝ (rot90 e₁) e₂)⁻¹) := by
      have hBp_inv : LinearMap.det (Bp.symm : E₂ →ₗ[ℝ] E₂) = (inner ℝ (rot90 e₁) e₂)⁻¹ := by
        have h1 : LinearMap.det (Bp.symm : E₂ →ₗ[ℝ] E₂) * LinearMap.det (Bp : E₂ →ₗ[ℝ] E₂) = 1 := by
          rw [← LinearMap.det_comp, show (Bp.symm : E₂ →ₗ[ℝ] E₂).comp (Bp : E₂ →ₗ[ℝ] E₂) =
            LinearMap.id by ext z; simp, LinearMap.det_id]
        rw [det_basisPairEquiv] at h1; exact eq_inv_of_mul_eq_one_left h1
      have hdfx_eq : (dfx : E₂ →ₗ[ℝ] E₂) =
          ((kleinToPoincareEquiv w hw : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).comp
            ((Bq : E₂ →ₗ[ℝ] E₂).comp (Bp.symm : E₂ →ₗ[ℝ] E₂)) := by
        ext z
        simp only [dfx, LinearMap.coe_comp, Function.comp_apply, iso.faceLinear_def t, Bq, Bp]
        rfl
      rw [hdfx_eq, LinearMap.det_comp, LinearMap.det_comp,
        show ((kleinToPoincareEquiv w hw : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂) =
          (kleinToPoincareFDeriv w : E₂ →ₗ[ℝ] E₂) from rfl,
        kleinToPoincareFDeriv_det hw, det_basisPairEquiv, hBp_inv]
    let α := H.hyperbolicInteriorAngle q₀ q₁ q₂
    have ha_def : α = hyperboloidAngle W₀ W₁ W₂ := H.hyperbolicInteriorAngle_def q₀ q₁ q₂
    have hamp_eq : inner ℝ (rot90 ((q₁ : E₂) - q₀)) ((q₂ : E₂) - q₀) ^ 2 =
        (s₀ * s₁ * s₂ * Real.sinh d₀₁ * Real.sinh d₀₂ * Real.sin α) ^ 2 := by
      rw [det_klein_sq_eq_amplitude hs0_pos.ne' hs1_pos.ne' hs2_pos.ne'
          hW₀_val hW₁_val hW₂_val, ← sinh_sq_mul_sin_sq_hyperboloidAngle W₀ W₁ W₂,
        H.hyperboloidDist_hyperboloidPoint, H.hyperboloidDist_hyperboloidPoint, ← ha_def]; ring
    have hsin_α_nn : 0 ≤ Real.sin α := by
      rw [ha_def]; exact TauCeti.Hyperboloid.sin_hyperboloidAngle_nonneg _ _ _
    have h_abs_q : |inner ℝ (rot90 ((q₁ : E₂) - q₀)) ((q₂ : E₂) - q₀)| =
        s₀ * s₁ * s₂ * Real.sinh d₀₁ * Real.sinh d₀₂ * Real.sin α := by
      rw [← Real.sqrt_sq_eq_abs, hamp_eq, Real.sqrt_sq (by positivity)]
    have hsin_α_pos : 0 < Real.sin α := lt_of_le_of_ne hsin_α_nn fun h0 ↦ by
      rw [← h0, mul_zero] at h_abs_q; exact hDq (abs_eq_zero.mp h_abs_q)
    have hnc : TauCeti.Hyperboloid.IsNoncollinearTriple W₀ W₁ W₂ :=
      (TauCeti.Hyperboloid.isNoncollinearTriple_iff_angle_mem_Ioo W₀ W₁ W₂).mpr
        ⟨fun h ↦ hq01.symm (H.hyperboloidPoint_injective h),
         fun h ↦ hq02.symm (H.hyperboloidPoint_injective h),
         lt_of_le_of_ne (TauCeti.Hyperboloid.hyperboloidAngle_nonneg _ _ _) fun h ↦ by
           have : Real.sin α = 0 := by rw [ha_def, ← h, Real.sin_zero]
           linarith,
         lt_of_le_of_ne (TauCeti.Hyperboloid.hyperboloidAngle_le_pi _ _ _) fun h ↦ by
           have : Real.sin α = 0 := by rw [ha_def, h, Real.sin_pi]
           linarith⟩
    have hsum_lt := TauCeti.Hyperboloid.hyperboloidAngle_sum_lt_pi hnc
    have ht'_mem := iso.mapFace_mem t.2; have ht'_eq := iso.mapFace_eq_triple t
    have hm0 : (q₀ : E₂) ∈ iso.mapFace t.1 := by dsimp only [q₀, p₀]; rw [ht'_eq]; simp
    have hm1 : (q₁ : E₂) ∈ iso.mapFace t.1 := by dsimp only [q₁, p₁]; rw [ht'_eq]; simp
    have hm2 : (q₂ : E₂) ∈ iso.mapFace t.1 := by dsimp only [q₂, p₂]; rw [ht'_eq]; simp
    have ha0 := hH_ang _ ht'_mem q₀ q₁ q₂ hm0 hm1 hm2 hq01 hq12 hq02.symm
    have ha1 := hH_ang _ ht'_mem q₁ q₂ q₀ hm1 hm2 hm0 hq12 hq02.symm hq01
    have ha2 := hH_ang _ ht'_mem q₂ q₀ q₁ hm2 hm0 hm1 hq02.symm hq01 hq12
    rw [H.hyperbolicInteriorAngle_def] at ha1 ha2
    have hsθ_ang : sθ ≤ Real.sin α :=
      sin_ge_sin_of_le_pi_sub hθ₀ hθ₀_pi2 ha0 (by rw [ha_def]; linarith)
    have h_abs_p : |inner ℝ (rot90 e₁) e₂| ≤ ‖e₁‖ * ‖e₂‖ := by
      simpa [rot90.norm_map] using abs_real_inner_le_norm (rot90 e₁) e₂
    rw [hdet_comp, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv,
      abs_of_pos (by positivity : 0 < (1 + s)⁻¹ ^ 2), abs_of_pos hs_pos, h_abs_q, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hsθ_ang (by positivity))
      ((inv_le_inv₀ (by positivity) (abs_pos.mpr hDp)).mpr h_abs_p)
      (by positivity) (by positivity)) (by positivity)
  have hdim : Module.finrank ℝ E₂ = 2 := finrank_euclideanSpace_fin
  rw [ContinuousLinearEquiv.outerDilatation_eq_linearDilatation_of_finrank_eq_two hdim,
    ContinuousLinearEquiv.innerDilatation_eq_linearDilatation_of_finrank_eq_two hdim, and_self,
    ← ContinuousLinearEquiv.outerDilatation_eq_linearDilatation_of_finrank_eq_two hdim,
    ContinuousLinearEquiv.outerDilatation_def, hdim, LinearMap.normDet_eq_abs_det]
  have hD_pos : 0 < (1 + s)⁻¹ ^ 2 * s⁻¹ *
      (s₀ * s₁ * s₂ * Real.sinh d₀₁ * Real.sinh d₀₂ * sθ / (‖e₁‖ * ‖e₂‖)) := by positivity
  have hdiv := div_le_div₀ (by positivity) h_opNorm_sq hD_pos h_abs_det
  have hcancel : (s ^ 2 * (16 * E₀ ^ 2 / sθ ^ 6) *
        ((1 + s)⁻¹ ^ 2 * ((Real.sinh d₀₁ * Real.sinh d₀₂) / (‖e₁‖ * ‖e₂‖)))) /
      ((1 + s)⁻¹ ^ 2 * s⁻¹ *
        (s₀ * s₁ * s₂ * Real.sinh d₀₁ * Real.sinh d₀₂ * sθ / (‖e₁‖ * ‖e₂‖))) =
      (16 * E₀ ^ 2 / sθ ^ 7) * ((s / s₀) * (s / s₁) * (s / s₂)) := by
    dsimp only [s, s₀, s₁, s₂, d₀₁, d₀₂, e₁, e₂]
    field_simp [hs_pos.ne', hs0_pos.ne', hs1_pos.ne', hs2_pos.ne', hsθ_pos.ne',
      hd₀₁.ne', hd₀₂.ne', he1.ne', he2.ne', show 1 + s ≠ 0 by positivity]
  have hE3 : (s / s₀) * (s / s₁) * (s / s₂) ≤ E₀ * E₀ * E₀ :=
    mul_le_mul (mul_le_mul hsr0.1 hsr1.1 (by positivity) (by positivity)) hsr2.1
      (by positivity) (by positivity)
  refine hdiv.trans (hcancel ▸ (mul_le_mul_of_nonneg_left hE3 (by positivity)).trans (le_of_eq ?_))
  dsimp only [K]; ring

/-- If `T` is a planar triangulation and `H` is a hyperbolic triangulation combinatorially
isomorphic via `iso : PlanarToHyperbolicIso T H` such that all Euclidean interior angles of `T`
and all hyperbolic interior angles of `H` are uniformly bounded below by `θ₀ > 0`, then the
Poincaré-pulled piecewise-affine bijection `f : ℝ² → ball 0 1` is `K`-quasiconformal for some
`K ≥ 1`. -/
theorem isQuasiconformalMapOn_of_planarToHyperbolicIso
    (T : PlanarTriangulation) (H : HyperbolicTriangulation) (iso : PlanarToHyperbolicIso T H)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hT_ang : ∀ t ∈ T.faces, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ ∠ u v w)
    (hH_ang : ∀ t ∈ H.faces, ∀ u v w : H.vertices,
      (u : EuclideanSpace ℝ (Fin 2)) ∈ t →
      (v : EuclideanSpace ℝ (Fin 2)) ∈ t →
      (w : EuclideanSpace ℝ (Fin 2)) ∈ t →
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ H.hyperbolicInteriorAngle u v w) :
    ∃ (K : ℝ) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      1 ≤ K ∧
      MeasureTheory.IsQuasiconformalMapOn K f Set.univ
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  have hθ₀_pi2 := angle_lt_pi_div_two_of_planar_faces T hT_ang
  let sθ := Real.sin θ₀; let C₀ := 2 / sθ ^ 2
  let E₀ := C₀ + Real.sqrt (C₀ ^ 2 - 1); let K := 16 * E₀ ^ 5 / sθ ^ 7
  have hsθ_pos : 0 < sθ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsθ_le : sθ ≤ 1 := Real.sin_le_one θ₀
  have hC₀_ge : 1 ≤ C₀ := by
    have : sθ ^ 2 ≤ 1 := by nlinarith
    linarith [show 2 ≤ C₀ from (le_div_iff₀ (sq_pos_of_pos hsθ_pos)).mpr (by nlinarith)]
  have hE₀_ge : 1 ≤ E₀ := by nlinarith [Real.sqrt_nonneg (C₀ ^ 2 - 1)]
  have hK_ge : 1 ≤ K :=
    (one_le_div (pow_pos hsθ_pos 7)).mpr
      ((pow_le_one₀ hsθ_pos.le hsθ_le).trans (by have := one_le_pow₀ hE₀_ge (n := 5); linarith))
  let f : E₂ → E₂ := kleinToPoincare ∘ iso.piecewiseAffineMap
  let ι := {t : Finset E₂ // t ∈ T.faces}
  have : Countable ι := T.countable_faces
  let P : ι → Set E₂ := fun t ↦ interior (convexHull ℝ (t.1 : Set E₂))
  let df : E₂ → E₂ ≃L[ℝ] E₂ := fun x ↦
    if hx : ∃ t : ι, x ∈ P t then
      (iso.faceLinear hx.choose).trans (kleinToPoincareEquiv (iso.piecewiseAffineMap x)
        (iso.bijOn_piecewiseAffineMap.mapsTo (Set.mem_univ x)))
    else ContinuousLinearEquiv.refl ℝ E₂
  have hbij : Set.BijOn f Set.univ (Metric.ball (0 : E₂) 1) :=
    bijOn_kleinToPoincare.1.comp iso.bijOn_piecewiseAffineMap
  have hf_lip : LocallyLipschitzOn Set.univ f :=
    locallyLipschitzOn_comp (contDiffOn_kleinToPoincare.locallyLipschitzOn (convex_ball 0 1))
      iso.locallyLipschitzOn_piecewiseAffineMap iso.bijOn_piecewiseAffineMap.mapsTo
  have hg_lip : LocallyLipschitzOn (Metric.ball (0 : E₂) 1) (Function.invFunOn f Set.univ) := by
    let gInv := Function.invFunOn iso.piecewiseAffineMap Set.univ
    refine locallyLipschitzOn_congr
      (locallyLipschitzOn_comp iso.locallyLipschitzOn_piecewiseAffineMap_inv
        locallyLipschitzOn_poincareToKleinMap bijOn_kleinToPoincare.2.2.2)
      fun u hu ↦ ?_
    have hy : poincareToKleinMap u ∈ Metric.ball (0 : E₂) 1 := bijOn_kleinToPoincare.2.2.2 hu
    let x := gInv (poincareToKleinMap u)
    have hfx : f x = u := by
      change kleinToPoincare (iso.piecewiseAffineMap (gInv (poincareToKleinMap u))) = u
      rw [iso.bijOn_piecewiseAffineMap.invOn_invFunOn.2 hy]; exact bijOn_kleinToPoincare.2.2.1 hu
    simp only [Function.comp_apply]
    conv_rhs => rw [← hfx]
    exact (hbij.invOn_invFunOn.1 (Set.mem_univ x)).symm
  have hP_disj : Pairwise fun t₁ t₂ ↦ Disjoint (P t₁) (P t₂) := fun t₁ t₂ hne ↦ by
    dsimp only [P]; rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter,
      T.inter_convexHull t₁.1 t₁.2 t₂.1 t₂.2]
    refine interior_convexHull_eq_empty_of_card_le_two ?_
    by_contra hlt; push Not at hlt
    have hc1 : t₁.1 ∩ t₂.1 = t₁.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [T.card_eq_three t₁.1 t₁.2]; omega)
    have hc2 : t₁.1 ∩ t₂.1 = t₂.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [T.card_eq_three t₂.1 t₂.2]; omega)
    exact hne (Subtype.ext (hc1.symm.trans hc2))
  have hP_null : MeasureTheory.volume (Set.univ \ ⋃ t : ι, P t) = 0 := by
    refine MeasureTheory.measure_mono_null (fun x ⟨_, hx⟩ ↦ ?_)
      (MeasureTheory.measure_iUnion_null fun t : ι ↦
        volume_convexHull_diff_interior_eq_zero (T.card_eq_three t.1 t.2)
          (T.affineIndependent t.1 t.2))
    have hxU : x ∈ ⋃ t ∈ T.faces, convexHull ℝ (t : Set E₂) := by
      rw [T.iUnion_convexHull]; trivial
    simp only [Set.mem_iUnion, exists_prop] at hxU; obtain ⟨t, ht, hxt⟩ := hxU
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hxt, fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hmem⟩)⟩
  have hA_eq (t : ι) : ∃ A : E₂ → E₂, ContDiff ℝ 1 A ∧
      (∀ x, HasFDerivAt A (iso.faceLinear t : E₂ →L[ℝ] E₂) x) ∧
      Set.EqOn iso.piecewiseAffineMap A (P t) := by
    let A : E₂ → E₂ := fun y ↦
      (iso.toEquiv (T.faceVertex t 0) : E₂) + iso.faceLinear t (y - T.faceVertex t 0)
    refine ⟨A, contDiff_const.add ((iso.faceLinear t : E₂ →L[ℝ] E₂).contDiff.comp
        (contDiff_id.sub contDiff_const)), fun x ↦ ?_,
      fun y hy ↦ iso.piecewiseAffineMap_eq_faceLinear t (interior_subset hy)⟩
    exact (((iso.faceLinear t : E₂ →L[ℝ] E₂).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (T.faceVertex t 0 : E₂))).const_add
      (iso.toEquiv (T.faceVertex t 0) : E₂)).congr_fderiv (by ext v; simp)
  have hf_cd : ∀ t : ι, ContDiffOn ℝ 1 f (P t) := fun t ↦ by
    obtain ⟨A, hA_cd, _, hA_eq⟩ := hA_eq t
    exact (contDiffOn_kleinToPoincare.comp hA_cd.contDiffOn fun y hy ↦
      hA_eq hy ▸ iso.bijOn_piecewiseAffineMap.mapsTo (Set.mem_univ y)).congr
      fun y hy ↦ by simp [f, hA_eq hy]
  have hchoose (t : ι) {x : E₂} (hx : x ∈ P t) :
      df x = (iso.faceLinear t).trans (kleinToPoincareEquiv (iso.piecewiseAffineMap x)
        (iso.bijOn_piecewiseAffineMap.mapsTo (Set.mem_univ x))) := by
    have hmem : ∃ t' : ι, x ∈ P t' := ⟨t, hx⟩
    have heq : hmem.choose = t := by_contra fun hne ↦
      (hP_disj hne).notMem_of_mem_left hmem.choose_spec hx
    simp only [df, dite_eq_left, hmem, heq]
  have hdf : ∀ t : ι, ∀ x ∈ P t, HasFDerivAt f (df x : E₂ →L[ℝ] E₂) x := fun t x hx ↦ by
    obtain ⟨A, _, hA_fd, hA_eq⟩ := hA_eq t
    have hcomp := ((hA_eq hx ▸ hasFDerivAt_kleinToPoincare
      (iso.bijOn_piecewiseAffineMap.mapsTo (Set.mem_univ x))).comp x (hA_fd x))
    refine (hcomp.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx)
      fun y hy ↦ by simp [f, hA_eq hy])).congr_fderiv ?_
    rw [hchoose t hx]
    exact ContinuousLinearMap.ext fun v ↦ by
      simp [ContinuousLinearEquiv.trans_apply, kleinToPoincareEquiv_apply, hA_eq hx]
  refine ⟨K, f, hK_ge, MeasureTheory.isQuasiconformalMapOn_of_piecewiseContDiffOn (by decide)
    isOpen_univ Metric.isOpen_ball hbij hf_lip hg_lip (fun _ ↦ isOpen_interior)
    (fun _ ↦ Set.subset_univ _) hP_disj hP_null hf_cd hdf hK_ge fun t x hx ↦ ?_⟩
  rw [hchoose t hx]; exact face_dilatation_le T H iso hθ₀ hθ₀_pi2 hT_ang hH_ang t hx

/-- There is no combinatorial isomorphism `PlanarToHyperbolicIso T H` between a planar
triangulation `T` and a hyperbolic triangulation `H` whose Euclidean and hyperbolic interior
angles are both uniformly bounded below by `θ₀ > 0`. -/
theorem not_exists_planarToHyperbolicIso_of_angle_ge
    (T : PlanarTriangulation) (H : HyperbolicTriangulation)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hT_ang : ∀ t ∈ T.faces, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ ∠ u v w)
    (hH_ang : ∀ t ∈ H.faces, ∀ u v w : H.vertices,
      (u : EuclideanSpace ℝ (Fin 2)) ∈ t →
      (v : EuclideanSpace ℝ (Fin 2)) ∈ t →
      (w : EuclideanSpace ℝ (Fin 2)) ∈ t →
      u ≠ v → v ≠ w → w ≠ u → θ₀ ≤ H.hyperbolicInteriorAngle u v w) :
    IsEmpty (PlanarToHyperbolicIso T H) :=
  ⟨fun iso ↦
    let ⟨K, f, _, hf⟩ := isQuasiconformalMapOn_of_planarToHyperbolicIso T H iso hθ₀ hT_ang hH_ang
    MeasureTheory.not_exists_isQuasiconformalMapOn_univ_ball K 0 zero_lt_one f hf⟩

end PaperLib.EuclideanGeometry
