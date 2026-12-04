module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel
public import PaperLib.Geometry.Riemannian.SpaceForm
public import PaperLib.Geometry.SpaceForm.ModelMetric
public import PaperLib.Geometry.Hyperbolic.UpperHalfSpace
public import PaperLib.Topology.UniformSpace.ExtendedRealCompression
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Equivalence of Hyperbolic Space-Form Models: Upper Half-Space, Hyperboloid, and Klein Ball

Connects `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` (`b < 0`),
`SpaceForm.HyperbolicSpace (d + 1) b`, and the Beltrami–Klein ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`: global isometry equivalence, `C^∞` Klein
partial diffeomorphism, exact volume density, Lorentz isometry lifting, hyperboloid geodesics,
convex Lorentz half-spaces, signed nesting, and a 2D witness.

## Formalization notes

None.
-/

public section
open PaperLib.Geometry.Hyperbolic

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace
open scoped PaperLib.Hyperbolic.UpperHalfSpace

namespace Geometry.Riemannian

private lemma snocLinearIsometryEquiv_castSucc (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (i : Fin d) :
    EuclideanSpace.snocLinearIsometryEquiv d p (Fin.castSucc i) = p.fst i := by
  simp [EuclideanSpace.snocLinearIsometryEquiv_apply]

private lemma snocLinearIsometryEquiv_last (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    EuclideanSpace.snocLinearIsometryEquiv d p (Fin.last d) = p.snd := by
  simp [EuclideanSpace.snocLinearIsometryEquiv_apply]

/-! ### 1. Rescaled upper half-space metric and hyperboloid isometry equivalence -/

/-- `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` is a `T₃` space. -/
theorem t3Space_hyperbolicModel (d : ℕ) {b : ℝ} (hb : b < 0) :
    T3Space (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :=
  (TauCeti.WithMetric.homeomorph (TauCeti.hyperbolicModelMetric d hb)).isEmbedding.t3Space

/-- `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` is preconnected. -/
theorem preconnectedSpace_hyperbolicModel (d : ℕ) {b : ℝ} (hb : b < 0) :
    PreconnectedSpace (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :=
  DenseRange.preconnectedSpace
    (TauCeti.WithMetric.homeomorph (TauCeti.hyperbolicModelMetric d hb)).symm.surjective.denseRange
    (TauCeti.WithMetric.homeomorph (TauCeti.hyperbolicModelMetric d hb)).symm.continuous

scoped instance instHyperbolicModelT3Space (d : ℕ) {b : ℝ} (hb : b < 0) :
    T3Space (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :=
  t3Space_hyperbolicModel d hb

scoped instance instHyperbolicModelPreconnectedSpace (d : ℕ) {b : ℝ} (hb : b < 0) :
    PreconnectedSpace (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :=
  preconnectedSpace_hyperbolicModel d hb

/-- Metric space instance induced by `TauCeti.hyperbolicModelMetric d hb`. -/
@[reducible]
scoped instance instHyperbolicModelMetricSpace (d : ℕ) {b : ℝ} (hb : b < 0) :
    MetricSpace (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))

section HyperbolicIsometry

private lemma hyperbolicModelMetric_inner (d : ℕ) {b : ℝ} (hb : b < 0)
    (p : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    (u v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) p) :
    (TauCeti.hyperbolicModelMetric d hb).inner p u v = (-b)⁻¹ * inner ℝ u v := by
  rw [TauCeti.hyperbolicModelMetric_def, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- Rescaled Riemannian extended distance on
`TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` equals `(√(-b))⁻¹` times the unit
upper half-space Riemannian extended distance. -/
theorem riemannianEDist_hyperbolicModel (d : ℕ) {b : ℝ} (hb : b < 0)
    (x y : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x y =
      ENNReal.ofReal (Real.sqrt (-b))⁻¹ *
        Manifold.riemannianEDist 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
          x.ofWithMetric y.ofWithMetric := by
  let E := EuclideanSpace ℝ (Fin d); let F := WithLp 2 (E × ℝ); let hs : ℝ := (Real.sqrt (-b))⁻¹
  have hsc_pos : 0 < hs := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hb))
  have hsc0 : ENNReal.ofReal hs ≠ 0 := (ENNReal.ofReal_pos.mpr hsc_pos).ne'
  have hnorm (p : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))
      (v : TangentSpace 𝓘(ℝ, F) p) :
      ‖v‖ = hs * ‖mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric p v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hsc_pos.le (norm_nonneg _))).mp <| by
      rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def, hyperbolicModelMetric_inner,
        real_inner_self_eq_norm_sq, mul_pow]
      dsimp only [hs]; rw [inv_pow, Real.sq_sqrt (neg_pos.mpr hb).le]
  have hpath (γ : ℝ → TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 γ (Icc 0 1)) :
      Manifold.pathELength 𝓘(ℝ, F) γ 0 1 = ENNReal.ofReal hs *
        Manifold.pathELength 𝓘(ℝ, F) (TauCeti.WithMetric.ofWithMetric ∘ γ) 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hγt := ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hof := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt
    rw [← ofReal_norm, ← ofReal_norm, hnorm (γ t), ENNReal.ofReal_mul hsc_pos.le,
      mfderiv_comp t hof hγt, ContinuousLinearMap.comp_apply]
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hsc0) (Or.inl ENNReal.ofReal_ne_top)]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength (I := 𝓘(ℝ, F))
      fun γ' h0 h1 hγ' ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hsc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    let γ := TauCeti.WithMetric.toWithMetric (TauCeti.hyperbolicModelMetric d hb) ∘ γ'
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 γ (Icc 0 1) :=
      (TauCeti.WithMetric.contMDiff_toWithMetric (k := 1)).comp_contMDiffOn hγ'
    have hle := Manifold.riemannianEDist_le_pathELength (x := x) (y := y) hγ
      (by simp [γ, h0]) (by simp [γ, h1]) zero_le_one
    rwa [hpath γ hγ, show TauCeti.WithMetric.ofWithMetric ∘ γ = γ' from rfl] at hle
  · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength (I := 𝓘(ℝ, F))
      fun γ h0 h1 hγ ↦ ?_
    rw [hpath γ hγ]
    exact mul_le_mul_right (Manifold.riemannianEDist_le_pathELength
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)).comp_contMDiffOn hγ)
      (by simp [h0]) (by simp [h1]) zero_le_one) _

/-- Exact Riemannian distance formula on
`TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` in terms of `hyperboloidDist`. -/
theorem dist_hyperbolicModel_eq (d : ℕ) {b : ℝ} (hb : b < 0)
    (x y : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    dist x y =
      TauCeti.Hyperboloid.hyperboloidDist (TauCeti.cayleyToHyperboloid x.ofWithMetric)
        (TauCeti.cayleyToHyperboloid y.ofWithMetric) / Real.sqrt (-b) := by
  rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)),
    riemannianEDist_hyperbolicModel, TauCeti.riemannianEDist_upperHalfSpace_eq_hyperboloidDist,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg (-b))),
    ENNReal.toReal_ofReal (TauCeti.Hyperboloid.hyperboloidDist_nonneg _ _), div_eq_inv_mul]

/-- Distance on `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` equals `(√(-b))⁻¹`
times the unit upper half-space distance. -/
theorem dist_hyperbolicModel_eq_upperHalfSpace_dist_div (d : ℕ) {b : ℝ} (hb : b < 0)
    (x y : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    dist x y = dist x.ofWithMetric y.ofWithMetric / Real.sqrt (-b) := by
  intro _
  rw [dist_hyperbolicModel_eq, TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x.ofWithMetric y.ofWithMetric,
    TauCeti.riemannianEDist_upperHalfSpace_eq_hyperboloidDist,
    ENNReal.toReal_ofReal (TauCeti.Hyperboloid.hyperboloidDist_nonneg _ _)]

private def hyperboloidSnocEquiv (d : ℕ) :
    TauCeti.hyperboloid (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) ≃
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (d + 1))) where
  toFun q := ⟨(q.1.1, EuclideanSpace.snocLinearIsometryEquiv d q.1.2), TauCeti.mem_hyperboloid.mpr
    ⟨TauCeti.Hyperboloid.time_pos q, by
      have hq := (TauCeti.mem_hyperboloid.mp q.2).2
      rw [TauCeti.minkowskiNormSq_def] at hq ⊢
      dsimp only
      rw [(EuclideanSpace.snocLinearIsometryEquiv d).norm_map]
      exact hq⟩⟩
  invFun q := ⟨(q.1.1, (EuclideanSpace.snocLinearIsometryEquiv d).symm q.1.2),
    TauCeti.mem_hyperboloid.mpr
    ⟨TauCeti.Hyperboloid.time_pos q, by
      have hq := (TauCeti.mem_hyperboloid.mp q.2).2
      rw [TauCeti.minkowskiNormSq_def] at hq ⊢
      dsimp only
      rw [(EuclideanSpace.snocLinearIsometryEquiv d).symm.norm_map]
      exact hq⟩⟩
  left_inv q :=
    Subtype.ext (Prod.ext rfl ((EuclideanSpace.snocLinearIsometryEquiv d).symm_apply_apply _))
  right_inv q :=
    Subtype.ext (Prod.ext rfl ((EuclideanSpace.snocLinearIsometryEquiv d).apply_symm_apply _))

private lemma upperHalfSpaceOrigin_eq_basePoint (d : ℕ) :
    TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)) = TauCeti.upperHalfSpaceBasePoint :=
  TauCeti.UpperHalfSpace.ext <| by
    have hcoe := TauCeti.coe_riemannianExp_upperHalfSpace (E := EuclideanSpace ℝ (Fin d)) 0
    rw [TauCeti.Manifold.riemannianExp_zero, map_zero] at hcoe
    simpa [TauCeti.coe_upperHalfSpaceBasePoint] using hcoe

/-- Global isometry equivalence from `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)`
(`b < 0`) to `SpaceForm.HyperbolicSpace (d + 1) b`. -/
def hyperbolicModelIsometryEquiv (d : ℕ) {b : ℝ} (hb : b < 0) :
    TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) ≃ᵢ
      SpaceForm.HyperbolicSpace (d + 1) b where
  toFun x := ⟨HyperboloidSpace.ofHyperboloid
    (hyperboloidSnocEquiv d (TauCeti.cayleyToHyperboloid x.ofWithMetric))⟩
  invFun p := TauCeti.WithMetric.toWithMetric (TauCeti.hyperbolicModelMetric d hb)
    (TauCeti.hyperboloidToUpperHalfSpace ((hyperboloidSnocEquiv d).symm p.toHyperboloid))
  left_inv x := TauCeti.WithMetric.ofWithMetric_injective <| by
    have h : (hyperboloidSnocEquiv d).symm
        (⟨HyperboloidSpace.ofHyperboloid
          (hyperboloidSnocEquiv d (TauCeti.cayleyToHyperboloid x.ofWithMetric))⟩ :
          SpaceForm.HyperbolicSpace (d + 1) b).toHyperboloid =
        TauCeti.cayleyToHyperboloid x.ofWithMetric := by
      rw [SpaceForm.HyperbolicSpace.toHyperboloid_def,
        HyperboloidSpace.toHyperboloid_ofHyperboloid]
      exact (hyperboloidSnocEquiv d).symm_apply_apply _
    exact (congrArg TauCeti.hyperboloidToUpperHalfSpace h).trans
      (TauCeti.hyperboloidToUpperHalfSpace_cayley x.ofWithMetric)
  right_inv p := SpaceForm.HyperbolicSpace.ext <| PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    <| by
    rw [← SpaceForm.HyperbolicSpace.toHyperboloid_def,
      ← SpaceForm.HyperbolicSpace.toHyperboloid_def,
      SpaceForm.HyperbolicSpace.toHyperboloid_def,
      HyperboloidSpace.toHyperboloid_ofHyperboloid,
      TauCeti.cayley_hyperboloidToUpperHalfSpace,
      (hyperboloidSnocEquiv d).apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hb, dist_hyperbolicModel_eq,
      HyperboloidSpace.dist_ofHyperboloid, TauCeti.Hyperboloid.hyperboloidDist_def,
      TauCeti.Hyperboloid.hyperboloidDist_def]
    congr 3
    rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply]
    dsimp only [hyperboloidSnocEquiv, Equiv.coe_fn_mk]
    rw [(EuclideanSpace.snocLinearIsometryEquiv d).inner_map_map]

@[simp, grind =]
theorem coe_toHyperboloid_hyperbolicModelIsometryEquiv (d : ℕ) {b : ℝ} (hb : b < 0)
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    ((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin (d + 1))) =
      ((TauCeti.cayleyToHyperboloid x.ofWithMetric :
          ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).1,
        EuclideanSpace.snocLinearIsometryEquiv d (TauCeti.cayleyToHyperboloid x.ofWithMetric :
          ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).2) := by
  rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]
  change ((HyperboloidSpace.ofHyperboloid
    (hyperboloidSnocEquiv d (TauCeti.cayleyToHyperboloid x.ofWithMetric))).toHyperboloid :
    ℝ × EuclideanSpace ℝ (Fin (d + 1))) = _
  rw [HyperboloidSpace.toHyperboloid_ofHyperboloid]; rfl

@[simp, grind =]
theorem ofWithMetric_hyperbolicModelIsometryEquiv_symm (d : ℕ) {b : ℝ} (hb : b < 0)
    (p : SpaceForm.HyperbolicSpace (d + 1) b) :
    ((hyperbolicModelIsometryEquiv d hb).symm p).ofWithMetric =
      TauCeti.hyperboloidToUpperHalfSpace
        ⟨(p.toHyperboloid.1.1, (EuclideanSpace.snocLinearIsometryEquiv d).symm p.toHyperboloid.1.2),
          TauCeti.mem_hyperboloid.mpr ⟨TauCeti.Hyperboloid.time_pos p.toHyperboloid, by
            have hp := (TauCeti.mem_hyperboloid.mp p.toHyperboloid.2).2
            rw [TauCeti.minkowskiNormSq_def] at hp ⊢
            dsimp only
            rw [(EuclideanSpace.snocLinearIsometryEquiv d).symm.norm_map]
            exact hp⟩⟩ := by rfl

/-- `hyperbolicModelIsometryEquiv` sends `(0, 1)` to `SpaceForm.HyperbolicSpace.origin`. -/
@[simp, grind =]
theorem hyperbolicModelIsometryEquiv_origin (d : ℕ) {b : ℝ} (hb : b < 0) :
    hyperbolicModelIsometryEquiv d hb
        (TauCeti.WithMetric.toWithMetric (TauCeti.hyperbolicModelMetric d hb)
          (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)))) =
      SpaceForm.HyperbolicSpace.origin := by
  apply SpaceForm.HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← SpaceForm.HyperbolicSpace.toHyperboloid_def,
    ← SpaceForm.HyperbolicSpace.toHyperboloid_def, coe_toHyperboloid_hyperbolicModelIsometryEquiv,
    SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin,
    TauCeti.WithMetric.ofWithMetric_toWithMetric, upperHalfSpaceOrigin_eq_basePoint,
    TauCeti.cayleyToHyperboloid_basePoint]
  exact Prod.ext rfl (map_zero (EuclideanSpace.snocLinearIsometryEquiv d))

end HyperbolicIsometry

/-! ### 3. Beltrami–Klein ball chart, smooth partial diffeomorphism, and Riemannian volume -/

section KleinBallChart

private lemma cayleyAmbient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : WithLp 2 (E × ℝ)) :
    TauCeti.cayleyAmbient p = ((1 + ‖p.fst‖ ^ 2 + p.snd ^ 2) / (2 * p.snd),
      WithLp.toLp 2 (p.snd⁻¹ • p.fst, (‖p.fst‖ ^ 2 + p.snd ^ 2 - 1) / (2 * p.snd))) := rfl

private lemma cayleyInvAmbient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℝ × WithLp 2 (E × ℝ)) :
    TauCeti.cayleyInvAmbient v =
      WithLp.toLp 2 ((v.1 - v.2.snd)⁻¹ • v.2.fst, (v.1 - v.2.snd)⁻¹) := rfl

private def upperHalfSpaceToKleinAmbient (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  let r2 := ‖p.fst‖ ^ 2 + p.snd ^ 2
  EuclideanSpace.snocLinearIsometryEquiv d (WithLp.toLp 2 ((2 / (1 + r2)) • p.fst, (r2 - 1) / (1 +
    r2)))

private def kleinToUpperHalfSpaceAmbient (d : ℕ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
  let p := (EuclideanSpace.snocLinearIsometryEquiv d).symm y
  WithLp.toLp 2 ((1 - p.snd)⁻¹ • p.fst, Real.sqrt (1 - ‖y‖ ^ 2) / (1 - p.snd))

private lemma one_sub_snoc_snd_pos {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 < 1 - ((EuclideanSpace.snocLinearIsometryEquiv d).symm y).snd := by
  have hlt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hsq : ‖((EuclideanSpace.snocLinearIsometryEquiv d).symm y).fst‖ ^ 2 +
      ((EuclideanSpace.snocLinearIsometryEquiv d).symm y).snd ^ 2 = ‖y‖ ^ 2 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 ((EuclideanSpace.snocLinearIsometryEquiv d).symm y)
    rw [(EuclideanSpace.snocLinearIsometryEquiv d).symm.norm_map] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  nlinarith [norm_nonneg y, sq_nonneg ‖((EuclideanSpace.snocLinearIsometryEquiv d).symm y).fst‖]

private lemma upperHalfSpaceToKleinAmbient_eq_klein {d : ℕ} {b : ℝ} (hb : b < 0)
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    (hyperboloidToKlein (hyperbolicModelIsometryEquiv d hb x).val).toBall.1 =
      upperHalfSpaceToKleinAmbient d
        (x.ofWithMetric : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) := by
  have ht : 0 < (x.ofWithMetric : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).snd :=
    TauCeti.UpperHalfSpace.snd_coe x.ofWithMetric ▸
      TauCeti.UpperHalfSpace.height_pos x.ofWithMetric
  rw [val_hyperboloidToKlein, ← SpaceForm.HyperbolicSpace.toHyperboloid_def,
    coe_toHyperboloid_hyperbolicModelIsometryEquiv, TauCeti.coe_cayleyToHyperboloid,
    cayleyAmbient_eq]
  simp only [upperHalfSpaceToKleinAmbient, ← map_smul]; congr 1; apply (WithLp.ext_iff 2).mpr
  simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_smul, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · congr 1; field_simp; ring
  · field_simp; ring

private lemma kleinToUpperHalfSpaceAmbient_eq_ofWithMetric {d : ℕ} {b : ℝ} (hb : b < 0)
    (y : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.UpperHalfSpace.coe ((hyperbolicModelIsometryEquiv d hb).symm
        ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩).ofWithMetric =
      kleinToUpperHalfSpaceAmbient d y.1 := by
  have hs : 0 < Real.sqrt (1 - ‖y.1‖ ^ 2) :=
    Real.sqrt_pos.mpr (by have := mem_ball_zero_iff.mp y.2; nlinarith [norm_nonneg y.1])
  have hv : 0 < 1 - ((EuclideanSpace.snocLinearIsometryEquiv d).symm y.1).snd :=
    one_sub_snoc_snd_pos y.2
  rw [ofWithMetric_hyperbolicModelIsometryEquiv_symm, TauCeti.coe_hyperboloidToUpperHalfSpace,
    cayleyInvAmbient_eq, kleinToUpperHalfSpaceAmbient]
  have hk : ((⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩ :
      SpaceForm.HyperbolicSpace (d + 1) b).toHyperboloid : ℝ × _) =
      ((Real.sqrt (1 - ‖y.1‖ ^ 2))⁻¹, (Real.sqrt (1 - ‖y.1‖ ^ 2))⁻¹ • y.1) := by
    rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; simp [val_hyperboloidToKlein_symm]
  simp only [hk, map_smul]
  have hfst : ∀ (c : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)),
      (c • p).fst = c • p.fst := fun _ _ ↦ rfl
  have hsnd : ∀ (c : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)),
      (c • p).snd = c * p.snd := fun _ _ ↦ rfl
  have hsub : (Real.sqrt (1 - ‖y.1‖ ^ 2))⁻¹ -
      (Real.sqrt (1 - ‖y.1‖ ^ 2))⁻¹ * ((EuclideanSpace.snocLinearIsometryEquiv d).symm y.1).snd =
      (Real.sqrt (1 - ‖y.1‖ ^ 2))⁻¹ * (1 -
        ((EuclideanSpace.snocLinearIsometryEquiv d).symm y.1).snd) := by ring
  apply (WithLp.ext_iff 2).mpr; refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [hfst, hsnd, hsub, smul_smul]; congr 1; field_simp
  · rw [hsnd, hsub]; field_simp

private lemma contDiffOn_kleinToUpperHalfSpace (d : ℕ) :
    ContDiffOn ℝ ∞ (kleinToUpperHalfSpaceAmbient d)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  intro y hy
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by have := mem_ball_zero_iff.mp hy; nlinarith [norm_nonneg y]
  have h1v : 1 - ((EuclideanSpace.snocLinearIsometryEquiv d).symm y).snd ≠ 0 :=
    (one_sub_snoc_snd_pos hy).ne'
  have hp := ((EuclideanSpace.snocLinearIsometryEquiv d).symm.toContinuousLinearEquiv.contDiff
    (n := ∞)).contDiffAt (x := y)
  have hu := ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).contDiff (n := ∞)).contDiffAt.comp y hp
  have hv := ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).contDiff (n := ∞)).contDiffAt.comp y hp
  have hden := (contDiffAt_const (c := (1 : ℝ))).sub hv
  have hnorm2 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖z‖ ^ 2) y := by
    rw [show (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫_ℝ from
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm]
    exact contDiffAt_id.inner ℝ contDiffAt_id
  exact (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
    ).symm.contDiff (n := ∞)).contDiffAt.comp y (((hden.inv h1v).smul hu).prodMk
      (((contDiffAt_const.sub hnorm2).sqrt h1.ne').div hden h1v))).contDiffWithinAt

private lemma contDiffOn_upperHalfSpaceToKlein (d : ℕ) :
    ContDiffOn ℝ ∞ (upperHalfSpaceToKleinAmbient d)
      {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) | 0 < p.snd} := by
  intro p _
  have hfst := ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).contDiff (n := ∞)).contDiffAt
    (x := p)
  have hsnd := ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).contDiff (n := ∞)).contDiffAt
    (x := p)
  have hnf : ContDiffAt ℝ ∞ (fun q : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ‖q.fst‖ ^ 2) p := by
    rw [show (fun q : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ‖q.fst‖ ^ 2) =
        fun q ↦ ⟪q.fst, q.fst⟫_ℝ from funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hfst.inner ℝ hfst
  have hr2 := hnf.add (hsnd.pow 2)
  have hden_ne : 1 + (‖p.fst‖ ^ 2 + p.snd ^ 2) ≠ 0 := by positivity
  exact (((EuclideanSpace.snocLinearIsometryEquiv d).toContinuousLinearEquiv.contDiff (n :=
    ∞)).contDiffAt.comp p
    (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
      ).symm.contDiff (n := ∞)).contDiffAt.comp p
        (((contDiffAt_const.div (contDiffAt_const.add hr2) hden_ne).smul hfst).prodMk
          ((hr2.sub contDiffAt_const).div (contDiffAt_const.add hr2) hden_ne)))).contDiffWithinAt

/-- Global homeomorphism from `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` onto
`Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` (the Beltrami–Klein ball chart). -/
def hyperbolicModelToKleinBall (d : ℕ) {b : ℝ} (hb : b < 0) :
    TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 where
  toFun x := (hyperboloidToKlein (hyperbolicModelIsometryEquiv d hb x).val).toBall
  invFun y := (hyperbolicModelIsometryEquiv d hb).symm
    ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩
  left_inv x := by
    dsimp only; rw [KleinBall.ofBall_toBall, hyperboloidToKlein.symm_apply_apply]
    exact (hyperbolicModelIsometryEquiv d hb).symm_apply_apply x
  right_inv y := Subtype.ext <| by simp
  continuous_toFun := by
    have hcont : Continuous (fun x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) ↦
        (hyperboloidToKlein (hyperbolicModelIsometryEquiv d hb x).val).toBall.1) := by
      rw [funext (upperHalfSpaceToKleinAmbient_eq_klein hb)]
      exact (contDiffOn_upperHalfSpaceToKlein d).continuousOn.comp_continuous
        (TauCeti.UpperHalfSpace.contMDiff_coe.continuous.comp
          TauCeti.WithMetric.continuous_ofWithMetric) fun x ↦
            show 0 < (x.ofWithMetric : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).snd from
              TauCeti.UpperHalfSpace.snd_coe x.ofWithMetric ▸
                TauCeti.UpperHalfSpace.height_pos x.ofWithMetric
    exact hcont.subtype_mk _
  continuous_invFun := by
    change Continuous (TauCeti.WithMetric.toWithMetric (TauCeti.hyperbolicModelMetric d hb) ∘
      fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ((hyperbolicModelIsometryEquiv d hb).symm
          ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩).ofWithMetric)
    refine TauCeti.WithMetric.continuous_toWithMetric.comp
      (TauCeti.continuous_upperHalfSpace_of_coe ?_)
    rw [show TauCeti.UpperHalfSpace.coe ∘ _ = fun y ↦ kleinToUpperHalfSpaceAmbient d y.1 from
      funext (kleinToUpperHalfSpaceAmbient_eq_ofWithMetric hb)]
    exact (contDiffOn_kleinToUpperHalfSpace d).continuousOn.comp_continuous
      continuous_subtype_val fun y ↦ y.2

@[simp, grind =]
theorem hyperbolicModelToKleinBall_apply_eq (d : ℕ) {b : ℝ} (hb : b < 0)
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    (hyperbolicModelToKleinBall d hb x).1 =
      (hyperboloidToKlein (hyperbolicModelIsometryEquiv d hb x).val).toBall.1 := by rfl

@[simp, grind =]
theorem hyperbolicModelToKleinBall_symm_apply (d : ℕ) {b : ℝ} (hb : b < 0)
    (y : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (hyperbolicModelToKleinBall d hb).symm y =
      (hyperbolicModelIsometryEquiv d hb).symm
        ⟨hyperboloidToKlein.symm (KleinBall.ofBall y)⟩ := by rfl

@[simp, grind =]
theorem hyperbolicModelToKleinBall_origin (d : ℕ) {b : ℝ} (hb : b < 0) :
    hyperbolicModelToKleinBall d hb (TauCeti.WithMetric.toWithMetric
      (TauCeti.hyperbolicModelMetric d hb)
      (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)))) = ⟨0, by simp⟩ := Subtype.ext <| by
  simp [hyperbolicModelToKleinBall_apply_eq, hyperbolicModelIsometryEquiv_origin,
    SpaceForm.HyperbolicSpace.origin_def]

/-- Beltrami–Klein ball chart as a `C^∞` `PartialDiffeomorph` from `Metric.ball 0 1` onto
`Set.univ` of `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)`. -/
def kleinBallToHyperbolicModelPartialDiffeomorph (d : ℕ) {b : ℝ} (hb : b < 0) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (EuclideanSpace ℝ (Fin (d + 1)))
      (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) ∞ :=
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let g₀ : B → TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ ((hyperbolicModelToKleinBall d hb).symm ⟨z.1, z.2⟩).ofWithMetric
  let g₁ : B → TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) :=
    fun z ↦ TauCeti.WithMetric.toWithMetric _ (g₀ z)
  let x₀ := TauCeti.WithMetric.toWithMetric (TauCeti.hyperbolicModelMetric d hb)
    (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d)))
  have hg₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) ∞ g₀ := by
    rw [← TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff]; intro z
    exact (((contDiffOn_kleinToUpperHalfSpace d z.1 z.2).contDiffAt
      (Metric.isOpen_ball.mem_nhds z.2)).contMDiffAt.comp z (contMDiff_subtype_val (U := B) z)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_apply, g₀]; rw [hyperbolicModelToKleinBall_symm_apply]
        exact kleinToUpperHalfSpaceAmbient_eq_ofWithMetric hb ⟨w.1, w.2⟩)
  { toFun := Subtype.val.extend g₁ (fun _ ↦ x₀)
    invFun := fun x ↦ (hyperbolicModelToKleinBall d hb x).1
    source := Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    target := Set.univ
    map_source' := fun _ _ ↦ Set.mem_univ _
    map_target' := fun x _ ↦ (hyperbolicModelToKleinBall d hb x).2
    left_inv' := fun y hy ↦ by
      rw [Subtype.val_injective.extend_apply g₁ _ ⟨y, hy⟩]
      exact congrArg Subtype.val ((hyperbolicModelToKleinBall d hb).apply_symm_apply ⟨y, hy⟩)
    right_inv' := fun x _ ↦ by
      rw [Subtype.val_injective.extend_apply g₁ _ ⟨_, (hyperbolicModelToKleinBall d hb x).2⟩]
      exact (hyperbolicModelToKleinBall d hb).symm_apply_apply x
    open_source := Metric.isOpen_ball
    open_target := isOpen_univ
    contMDiffOn_toFun := fun y hy ↦
      ((TauCeti.WithMetric.contMDiff_toWithMetric.comp hg₀) ⟨y, hy⟩).extend_subtypeVal
        (fun _ ↦ x₀) |>.contMDiffWithinAt
    contMDiffOn_invFun := fun x _ ↦ by
      have hpos : 0 < (x.ofWithMetric : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).snd :=
        TauCeti.UpperHalfSpace.snd_coe x.ofWithMetric ▸
          TauCeti.UpperHalfSpace.height_pos x.ofWithMetric
      have hcomp := (contDiffOn_upperHalfSpaceToKlein d _ hpos).contDiffAt
        ((isOpen_lt continuous_const
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).continuous).mem_nhds hpos)
      rw [show (fun z : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) ↦
          (hyperbolicModelToKleinBall d hb z).1) =
          upperHalfSpaceToKleinAmbient d ∘ TauCeti.UpperHalfSpace.coe ∘
            TauCeti.WithMetric.ofWithMetric from funext (upperHalfSpaceToKleinAmbient_eq_klein hb)]
      exact (hcomp.contMDiffAt.comp x ((TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top
        x.ofWithMetric).comp x (TauCeti.WithMetric.contMDiff_ofWithMetric x))).contMDiffWithinAt }

@[simp]
theorem kleinBallToHyperbolicModelPartialDiffeomorph_source (d : ℕ) {b : ℝ} (hb : b < 0) :
    (kleinBallToHyperbolicModelPartialDiffeomorph d hb).source =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by rfl

@[simp]
theorem kleinBallToHyperbolicModelPartialDiffeomorph_target (d : ℕ) {b : ℝ} (hb : b < 0) :
    (kleinBallToHyperbolicModelPartialDiffeomorph d hb).target = Set.univ := by rfl

@[simp]
theorem kleinBallToHyperbolicModelPartialDiffeomorph_apply_of_mem (d : ℕ) {b : ℝ} (hb : b < 0)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    kleinBallToHyperbolicModelPartialDiffeomorph d hb y =
      (hyperbolicModelToKleinBall d hb).symm ⟨y, hy⟩ := by
  dsimp only [kleinBallToHyperbolicModelPartialDiffeomorph]
  exact Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ :
    (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)))))

@[simp]
theorem kleinBallToHyperbolicModelPartialDiffeomorph_symm_apply (d : ℕ) {b : ℝ} (hb : b < 0)
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    (kleinBallToHyperbolicModelPartialDiffeomorph d hb).toPartialEquiv.symm x =
      (hyperbolicModelToKleinBall d hb x).1 := by rfl

/-- Exact Beltrami–Klein Euclidean volume density of the curvature-`b` hyperbolic metric:
`((√(-b))^(d + 1) * (√(1 - ‖y‖²))^(d + 2))⁻¹`. -/
def kleinVolumeDensity (d : ℕ) (b : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ((Real.sqrt (-b)) ^ (d + 1) * (Real.sqrt (1 - ‖y‖ ^ 2)) ^ (d + 2))⁻¹

theorem kleinVolumeDensity_def (d : ℕ) (b : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    kleinVolumeDensity d b y =
      ((Real.sqrt (-b)) ^ (d + 1) * (Real.sqrt (1 - ‖y‖ ^ 2)) ^ (d + 2))⁻¹ := by rfl

theorem kleinVolumeDensity_pos (d : ℕ) {b : ℝ} (hb : b < 0)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 < kleinVolumeDensity d b y := by
  have hb0 : 0 < Real.sqrt (-b) := Real.sqrt_pos.mpr (neg_pos.mpr hb)
  have hy0 : 0 < Real.sqrt (1 - ‖y‖ ^ 2) :=
    Real.sqrt_pos.mpr (by have := mem_ball_zero_iff.mp hy; nlinarith [norm_nonneg y])
  rw [kleinVolumeDensity_def]; positivity

theorem continuousOn_kleinVolumeDensity (d : ℕ) {b : ℝ} (hb : b < 0) :
    ContinuousOn (kleinVolumeDensity d b) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  intro y hy
  exact (((continuous_const.mul
      (((continuous_const.sub (continuous_norm.pow 2)).sqrt).pow (d + 2))).continuousAt.inv₀
    (fun h ↦ by
      change Real.sqrt (-b) ^ (d + 1) * Real.sqrt (1 - ‖y‖ ^ 2) ^ (d + 2) = 0 at h
      have hp := kleinVolumeDensity_pos d hb hy
      rw [kleinVolumeDensity_def, h, inv_zero] at hp; exact lt_irrefl 0 hp))).continuousWithinAt

private lemma hasFDerivAt_kleinHyperboloidLift {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let s : ℝ := (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹
    let η : EuclideanSpace ℝ (Fin (d + 1)) → ℝ × EuclideanSpace ℝ (Fin (d + 1)) :=
      fun z ↦ ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹, (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z)
    let L₁ : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := (s ^ 3) • innerSL ℝ y
    HasFDerivAt η
      (L₁.prod (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))) + L₁.smulRight y))
      y := by
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by have := mem_ball_zero_iff.mp hy; nlinarith [norm_nonneg y]
  set s : ℝ := (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹
  have hnorm2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ 1 - ‖z‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ y) y :=
    (((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_sub 1).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.sqrt (1 - ‖z‖ ^ 2))
      ((-s) • innerSL ℝ y) y :=
    ((Real.hasDerivAt_sqrt hy1.ne').comp_hasFDerivAt y hnorm2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [s]; ring)
  have hsinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)
      ((s ^ 3) • innerSL ℝ y) y :=
    ((hasDerivAt_inv (Real.sqrt_pos.mpr hy1).ne').comp_hasFDerivAt y hsqrt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        change -(Real.sqrt (1 - ‖y‖ ^ 2) ^ 2)⁻¹ * (-s * ⟪y, v⟫_ℝ) = s ^ 3 * ⟪y, v⟫_ℝ
        rw [show (Real.sqrt (1 - ‖y‖ ^ 2)) ^ 2 = s⁻¹ ^ 2 by simp [s], inv_inv]; ring)
  exact hsinv.prodMk (hsinv.smul (hasFDerivAt_id y))

private lemma orthonormalBasis_aligned {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ∃ b₁ : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))),
      (y = 0 ∨ (y ≠ 0 ∧ b₁ 0 = ‖y‖⁻¹ • y)) ∧ ∀ i : Fin (d + 1), i ≠ 0 → ⟪y, b₁ i⟫_ℝ = 0 := by
  let b₀ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  by_cases hy : y = 0
  · exact ⟨b₀, Or.inl hy, fun _ _ ↦ by simp [hy]⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hnorm : ‖b₀ 0‖ = ‖‖y‖⁻¹ • y‖ := by
      rw [b₀.orthonormal.1 0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']
    obtain ⟨R, hR⟩ := TauCeti.exists_linearIsometryEquiv_map_eq hnorm
    refine ⟨b₀.map R, Or.inr ⟨hy, by simp [hR]⟩, fun i hi ↦ ?_⟩
    have hy_eq : y = ‖y‖ • b₀.map R 0 := by
      simp only [OrthonormalBasis.map_apply] at hR ⊢
      rw [hR, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
    rw [hy_eq, real_inner_smul_left, (b₀.map R).orthonormal.2 hi.symm, mul_zero]

private lemma tangentSpaceCastModel_upperHalfSpace_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : TauCeti.UpperHalfSpace E)
    (w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) p) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (p : WithLp 2 (E × ℝ))
      (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) TauCeti.UpperHalfSpace.coe p w) =
      tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p w := by
  let F := WithLp 2 (E × ℝ)
  have hw := ((TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiable (by simp)) p
    ).tangentSpaceCastModel_mfderiv_apply w
  have hev : writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, F) p TauCeti.UpperHalfSpace.coe =ᶠ[𝓝
      (extChartAt 𝓘(ℝ, F) p p)] id := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
    change TauCeti.UpperHalfSpace.coe ((extChartAt 𝓘(ℝ, F) p).symm z) = z
    have hch : TauCeti.UpperHalfSpace.coe ((extChartAt 𝓘(ℝ, F) p).symm z) =
        extChartAt 𝓘(ℝ, F) p ((extChartAt 𝓘(ℝ, F) p).symm z) :=
      (TauCeti.UpperHalfSpace.chartAt_apply p _).symm
    rw [hch, (extChartAt 𝓘(ℝ, F) p).right_inv hz]
  rw [(hasFDerivAt_id _).congr_of_eventuallyEq hev |>.fderiv] at hw; exact hw

theorem riemannianJacobian_kleinBallToHyperbolicModel (d : ℕ) {b : ℝ} (hb : b < 0)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.riemannianJacobian (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
        (kleinBallToHyperbolicModelPartialDiffeomorph d hb) y =
      kleinVolumeDensity d b y := by
  let E := EuclideanSpace ℝ (Fin d); let F := WithLp 2 (E × ℝ)
  let G := EuclideanSpace ℝ (Fin (d + 1))
  let Φ := kleinBallToHyperbolicModelPartialDiffeomorph d hb
  let b₀ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  obtain ⟨b₁, hb₁0, hb₁i⟩ := orthonormalBasis_aligned y
  have hjac_eq : TauCeti.riemannianJacobian (I := 𝓘(ℝ, F)) b₀.toBasis Φ y =
      TauCeti.riemannianJacobian (I := 𝓘(ℝ, F)) b₁.toBasis Φ y := by
    rw [TauCeti.riemannianJacobian_eq_normDet, TauCeti.riemannianJacobian_eq_normDet]
  rw [hjac_eq, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by have := mem_ball_zero_iff.mp hy; nlinarith [norm_nonneg y]
  have hb_pos : 0 < -b := neg_pos.mpr hb; set s : ℝ := (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹
  have hs_sq : s ^ 2 * (1 - ‖y‖ ^ 2) = 1 := by
    simp only [s, inv_pow, Real.sq_sqrt hy1.le]; field_simp [hy1.ne']
  have hΦ_diff : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y := (Φ.contMDiffOn_toFun.contMDiffAt
    (kleinBallToHyperbolicModelPartialDiffeomorph_source d hb ▸
      Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hinner (v₁ v₂ : G) :
      inner ℝ (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y v₁) (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y v₂) =
        (-b)⁻¹ * (s ^ 2 * ⟪v₁, v₂⟫_ℝ + s ^ 4 * ⟪y, v₁⟫_ℝ * ⟪y, v₂⟫_ℝ) := by
    let p := (Φ y).ofWithMetric
    have hp_pos : 0 < (p : F).snd :=
      TauCeti.UpperHalfSpace.snd_coe p ▸ TauCeti.UpperHalfSpace.height_pos p
    have hcoe_m := (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiable (by simp)) p
    have hof_m := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (Φ y)).mdifferentiableAt
    have hcoe_diff : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, F)
        (TauCeti.UpperHalfSpace.coe ∘ TauCeti.WithMetric.ofWithMetric ∘ Φ) y :=
      hcoe_m.comp y (hof_m.comp y hΦ_diff)
    have hcast (v : TangentSpace 𝓘(ℝ, G) y) : tangentSpaceCastModel 𝓘(ℝ, F) p
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric (Φ y)
          (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y v)) =
        fderiv ℝ (TauCeti.UpperHalfSpace.coe ∘ TauCeti.WithMetric.ofWithMetric ∘ Φ) y
          (tangentSpaceCastModel 𝓘(ℝ, G) y v) := by
      have hA := hcoe_diff.tangentSpaceCastModel_mfderiv_apply v
      dsimp only [Function.comp_apply] at hA
      rw [mfderiv_comp_apply y hcoe_m (hof_m.comp y hΦ_diff) v,
        mfderiv_comp_apply y hof_m hΦ_diff v] at hA
      exact (tangentSpaceCastModel_upperHalfSpace_coe p _).symm.trans hA
    let η : G → ℝ × G := fun z ↦ ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹, (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z)
    let S : (ℝ × G) →L[ℝ] (ℝ × F) := (ContinuousLinearMap.id ℝ ℝ).prodMap
      (EuclideanSpace.snocLinearIsometryEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hη_comp : TauCeti.cayleyAmbient ∘
        (TauCeti.UpperHalfSpace.coe ∘ TauCeti.WithMetric.ofWithMetric ∘ Φ) =ᶠ[𝓝 y] S ∘ η := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      have hpair := congrArg (fun q : SpaceForm.HyperbolicSpace (d + 1) b ↦
          (q.toHyperboloid : ℝ × G))
        (show hyperbolicModelIsometryEquiv d hb (Φ z) =
            ⟨hyperboloidToKlein.symm (KleinBall.ofBall ⟨z, hz⟩)⟩ by
          rw [kleinBallToHyperbolicModelPartialDiffeomorph_apply_of_mem d hb hz,
            hyperbolicModelToKleinBall_symm_apply,
            (hyperbolicModelIsometryEquiv d hb).apply_symm_apply])
      have hηz : ((⟨hyperboloidToKlein.symm (KleinBall.ofBall ⟨z, hz⟩)⟩ :
          SpaceForm.HyperbolicSpace (d + 1) b).toHyperboloid : ℝ × G) = η z := by
        rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]
        exact val_hyperboloidToKlein_symm (KleinBall.ofBall ⟨z, hz⟩)
      rw [hηz, coe_toHyperboloid_hyperbolicModelIsometryEquiv] at hpair
      simp only [Function.comp_apply, ← TauCeti.coe_cayleyToHyperboloid]
      have h1 := congrArg (Prod.fst : ℝ × G → ℝ) hpair
      have h2 := congrArg (fun u : ℝ × G ↦ (EuclideanSpace.snocLinearIsometryEquiv d).symm u.2)
        hpair
      dsimp only at h1 h2
      rw [LinearIsometryEquiv.symm_apply_apply] at h2
      exact Prod.ext h1 h2
    have hchain := (((TauCeti.hasFDerivAt_cayleyAmbient hp_pos).comp y
        hcoe_diff.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hη_comp.symm).unique
      (S.hasFDerivAt.comp y (hasFDerivAt_kleinHyperboloidLift hy))
    have hD (v : G) : TauCeti.cayleyDeriv (p : F)
          (fderiv ℝ (TauCeti.UpperHalfSpace.coe ∘ TauCeti.WithMetric.ofWithMetric ∘ Φ) y v) =
        S (s ^ 3 * ⟪y, v⟫_ℝ, s • v + (s ^ 3 * ⟪y, v⟫_ℝ) • y) := by
      have hv := DFunLike.congr_fun hchain v
      dsimp only [s, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_eq_mul] at hv; exact hv
    have hS_lorentz (a₁ a₂ : ℝ × G) :
        TauCeti.lorentzForm (S a₁) (S a₂) = TauCeti.lorentzForm a₁ a₂ := by
      simp [S, TauCeti.lorentzForm_apply, LinearIsometryEquiv.inner_map_map]
    let v₁' : TangentSpace 𝓘(ℝ, G) y := (tangentSpaceCastModel 𝓘(ℝ, G) y).symm v₁
    let v₂' : TangentSpace 𝓘(ℝ, G) y := (tangentSpaceCastModel 𝓘(ℝ, G) y).symm v₂
    change inner ℝ (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y v₁') (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y v₂') = _
    rw [TauCeti.WithMetric.inner_def, hyperbolicModelMetric_inner,
      TauCeti.UpperHalfSpace.inner_def, hcast v₁', hcast v₂',
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ← TauCeti.UpperHalfSpace.snd_coe p, div_eq_mul_inv, mul_comm _ ((p : F).snd ^ 2)⁻¹,
      ← TauCeti.lorentzForm_cayleyDeriv hp_pos, hD v₁, hD v₂, hS_lorentz, TauCeti.lorentzForm_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm y v₁]
    congr 1; have hcoeff : 2 * s ^ 4 + s ^ 6 * ‖y‖ ^ 2 - s ^ 6 = s ^ 4 := by
      linear_combination -s ^ 4 * hs_sq
    linear_combination (⟪y, v₁⟫_ℝ * ⟪y, v₂⟫_ℝ) * hcoeff
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y (b₁.toBasis i)) =
      Matrix.diagonal (fun i : Fin (d + 1) ↦ if i = 0 then (-b)⁻¹ * s ^ 4 else (-b)⁻¹ * s ^ 2) := by
    ext i j; change inner ℝ (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y (b₁ i))
        (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) Φ y (b₁ j)) = _
    rw [hinner (b₁ i) (b₁ j), Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp only [↓reduceIte, real_inner_self_eq_norm_sq, b₁.orthonormal.1 0, one_pow]
        rcases hb₁0 with rfl | ⟨hy0, hb0⟩
        · simp [s]
        · rw [hb0, real_inner_smul_right, real_inner_self_eq_norm_sq,
            show ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ by field_simp [norm_ne_zero_iff.mpr hy0]]
          have halg : s ^ 2 + s ^ 4 * ‖y‖ ^ 2 = s ^ 4 := by nlinarith [hs_sq]
          congr 1; nlinarith
      · simp only [↓reduceIte, hi0, real_inner_self_eq_norm_sq, b₁.orthonormal.1 i, one_pow,
          hb₁i i hi0]; ring
    · simp only [hij, ↓reduceIte, b₁.orthonormal.2 hij, mul_zero, zero_add]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [hb₁i j (fun h ↦ hij h.symm), mul_zero, mul_zero]
      · rw [hb₁i i hi0, mul_zero, zero_mul, mul_zero]
  rw [hgram, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : ((-b)⁻¹ * s ^ 4) * ((-b)⁻¹ * s ^ 2) ^ d =
      ((Real.sqrt (-b)) ^ (d + 1) * (Real.sqrt (1 - ‖y‖ ^ 2)) ^ (d + 2))⁻¹ ^ 2 := by
    rw [show (-b)⁻¹ = (Real.sqrt (-b))⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt hb_pos.le]]
    simp only [inv_pow]; ring
  rw [hprod, Real.sqrt_sq (by positivity), kleinVolumeDensity_def]

private lemma finrank_uhs (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) =
      Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) := by
  rw [finrank_euclideanSpace_fin,
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

private lemma kleinBallPD1_props (d : ℕ) {b : ℝ} (hb : b < 0) :
    let Φ := (kleinBallToHyperbolicModelPartialDiffeomorph d hb).ofLE (m := 1) (by simp)
    Φ.source = Metric.ball 0 1 ∧ Φ.target = Set.univ ∧
      (Φ : EuclideanSpace ℝ (Fin (d + 1)) →
        TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) =
        kleinBallToHyperbolicModelPartialDiffeomorph d hb := by
  have hpe := PartialDiffeomorph.ofLE_toPartialEquiv
    (kleinBallToHyperbolicModelPartialDiffeomorph d hb) (m := 1) (by simp)
  exact ⟨(congrArg PartialEquiv.source hpe).trans
      (kleinBallToHyperbolicModelPartialDiffeomorph_source d hb),
    (congrArg PartialEquiv.target hpe).trans
      (kleinBallToHyperbolicModelPartialDiffeomorph_target d hb),
    congrArg (fun e : PartialEquiv _ _ ↦ (e : _ → _)) hpe⟩

/-- Riemannian volume on `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` equals the
pushforward of `volume` on `Metric.ball 0 1` weighted by `kleinVolumeDensity d b`. -/
theorem riemannianVolume_hyperbolicModel_eq_map_klein (d : ℕ) {b : ℝ} (hb : b < 0) :
    TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) =
      Measure.map (kleinBallToHyperbolicModelPartialDiffeomorph d hb)
        ((MeasureTheory.volume.restrict
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).withDensity
            (fun y ↦ ENNReal.ofReal (kleinVolumeDensity d b y))) := by
  let Φ := (kleinBallToHyperbolicModelPartialDiffeomorph d hb).ofLE (m := 1) (by simp)
  let b₀ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  obtain ⟨hsrc, htgt, hcoe⟩ := kleinBallPD1_props d hb
  have hmap := Φ.map_withDensity_riemannianJacobian one_ne_zero b₀.toBasis
  rw [b₀.addHaar_eq_volume, hsrc, htgt, hcoe, Measure.restrict_univ] at hmap
  rw [← hmap]; congr 1; refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact congrArg ENNReal.ofReal (riemannianJacobian_kleinBallToHyperbolicModel d hb hy)

/-- Every nonempty open subset of `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` has
strictly positive Riemannian volume. -/
theorem riemannianVolume_hyperbolicModel_pos_of_isOpen (d : ℕ) {b : ℝ} (hb : b < 0)
    {U : Set (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) U :=
  (TauCeti.isOpenPosMeasure_riemannianVolume.open_pos U hU hne).bot_lt

/-- Exact change-of-variables formula for Lebesgue integrals on
`TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` against the Beltrami–Klein ball. -/
theorem setLIntegral_riemannianVolume_hyperbolicModel_eq_klein (d : ℕ) {b : ℝ} (hb : b < 0)
    {φ : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) =
      ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ENNReal.ofReal (kleinVolumeDensity d b y) *
          φ (kleinBallToHyperbolicModelPartialDiffeomorph d hb y) := by
  let _ := hφ
  let Φ := (kleinBallToHyperbolicModelPartialDiffeomorph d hb).ofLE (m := 1) (by simp)
  let b₀ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  obtain ⟨hsrc, htgt, hcoe⟩ := kleinBallPD1_props d hb
  have hlin := Φ.setLIntegral_riemannianVolume_eq one_ne_zero b₀.toBasis φ
  rw [b₀.addHaar_eq_volume, hsrc, htgt, hcoe, Measure.restrict_univ] at hlin
  rw [hlin]; refine MeasureTheory.setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  exact congrArg (· * φ (kleinBallToHyperbolicModelPartialDiffeomorph d hb y))
    (congrArg ENNReal.ofReal (riemannianJacobian_kleinBallToHyperbolicModel d hb hy))

private lemma measurableSet_kleinImage (d : ℕ) {b : ℝ} (hb : b < 0)
    {S : Set (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))} (hS : MeasurableSet S) :
    MeasurableSet ((fun x ↦ (hyperbolicModelToKleinBall d hb x).1) '' S) := by
  rw [show (fun x ↦ (hyperbolicModelToKleinBall d hb x).1) '' S =
      Subtype.val '' (hyperbolicModelToKleinBall d hb '' S) by ext y; simp]
  exact (MeasurableEmbedding.subtype_coe measurableSet_ball).measurableSet_image.mpr
    ((hyperbolicModelToKleinBall d hb).toMeasurableEquiv.measurableSet_image.mpr hS)

/-- Riemannian volume of a measurable set `S` as the Beltrami–Klein weighted integral over its
image. -/
theorem riemannianVolume_hyperbolicModel_apply_eq_lintegral_klein (d : ℕ) {b : ℝ} (hb : b < 0)
    {S : Set (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))} (hS : MeasurableSet S) :
    TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) S =
      ∫⁻ y in (fun x ↦ (hyperbolicModelToKleinBall d hb x).1) '' S,
        ENNReal.ofReal (kleinVolumeDensity d b y) := by
  rw [← lintegral_indicator_one hS,
    setLIntegral_riemannianVolume_hyperbolicModel_eq_klein d hb (measurable_one.indicator hS),
    ← lintegral_indicator (measurableSet_kleinImage d hb hS),
    ← lintegral_indicator measurableSet_ball]
  refine MeasureTheory.lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  · have hmem : kleinBallToHyperbolicModelPartialDiffeomorph d hb y ∈ S ↔
        y ∈ (fun x ↦ (hyperbolicModelToKleinBall d hb x).1) '' S := by
      rw [kleinBallToHyperbolicModelPartialDiffeomorph_apply_of_mem d hb hy]
      refine ⟨fun hx ↦ ⟨_, hx, congrArg Subtype.val
          ((hyperbolicModelToKleinBall d hb).apply_symm_apply ⟨y, hy⟩)⟩, ?_⟩
      rintro ⟨x, hx, hxy⟩
      rwa [show (⟨y, hy⟩ : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
        hyperbolicModelToKleinBall d hb x from Subtype.ext hxy.symm,
        (hyperbolicModelToKleinBall d hb).symm_apply_apply]
    rw [Set.indicator_of_mem hy]
    by_cases hmem' : kleinBallToHyperbolicModelPartialDiffeomorph d hb y ∈ S
    · rw [Set.indicator_of_mem hmem', Set.indicator_of_mem (hmem.mp hmem'), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem (mt hmem.mpr hmem'), mul_zero]
  · have hnot : y ∉ (fun x ↦ (hyperbolicModelToKleinBall d hb x).1) '' S := by
      rintro ⟨x, _, rfl⟩; exact hy (hyperbolicModelToKleinBall d hb x).2
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot]

/-- `S` has Riemannian volume zero iff its Beltrami–Klein image has Lebesgue volume zero. -/
theorem riemannianVolume_hyperbolicModel_null_iff_klein_null (d : ℕ) {b : ℝ} (hb : b < 0)
    (S : Set (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))) :
    TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) S = 0 ↔
      MeasureTheory.volume ((fun x ↦ (hyperbolicModelToKleinBall d hb x).1) '' S) = 0 := by
  let K := fun x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb) ↦
    (hyperbolicModelToKleinBall d hb x).1
  let μ := TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))
  constructor
  · intro hS; let T := toMeasurable μ S; have hTm := measurableSet_toMeasurable μ S
    have hlint : ∫⁻ y in K '' T, ENNReal.ofReal (kleinVolumeDensity d b y) = 0 := by
      rw [← riemannianVolume_hyperbolicModel_apply_eq_lintegral_klein d hb hTm,
        measure_toMeasurable]; exact hS
    have hKTm := measurableSet_kleinImage d hb hTm
    have hae := (lintegral_eq_zero_iff'
      (((ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_kleinVolumeDensity d hb)).mono
        (by rintro y ⟨x, _, rfl⟩; exact (hyperbolicModelToKleinBall d hb x).2)).aemeasurable
          hKTm)).mp hlint
    have hfalse : ∀ᵐ y ∂MeasureTheory.volume.restrict (K '' T), False := by
      filter_upwards [ae_restrict_mem hKTm, hae] with y hy hzero
      rcases hy with ⟨x, _, rfl⟩
      exact (ENNReal.ofReal_pos.mpr
        (kleinVolumeDensity_pos d hb (hyperbolicModelToKleinBall d hb x).2)).ne' hzero
    have hKT0 : MeasureTheory.volume (K '' T) = 0 := by simpa using ae_iff.mp hfalse
    exact measure_mono_null (image_mono (subset_toMeasurable μ S)) hKT0
  · intro hKS
    let A := toMeasurable MeasureTheory.volume (K '' S) ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
    have hTm : MeasurableSet (hyperbolicModelToKleinBall d hb ⁻¹' (Subtype.val ⁻¹' A)) :=
      (((measurableSet_toMeasurable _ _).inter measurableSet_ball).preimage
        continuous_subtype_val.measurable).preimage
          (hyperbolicModelToKleinBall d hb).continuous.measurable
    have hKT0 : MeasureTheory.volume
        (K '' (hyperbolicModelToKleinBall d hb ⁻¹' (Subtype.val ⁻¹' A))) = 0 :=
      measure_mono_null (by rintro y ⟨x, hx, rfl⟩; exact hx)
        (measure_mono_null inter_subset_left (by rwa [measure_toMeasurable]))
    have hsub : S ⊆ hyperbolicModelToKleinBall d hb ⁻¹' (Subtype.val ⁻¹' A) := fun x hx ↦
      ⟨subset_toMeasurable _ (K '' S) (mem_image_of_mem K hx),
        (hyperbolicModelToKleinBall d hb x).2⟩
    refine measure_mono_null hsub ?_
    rw [riemannianVolume_hyperbolicModel_apply_eq_lintegral_klein d hb hTm,
      Measure.restrict_zero_set hKT0, lintegral_zero_measure]

/-- Every hyperplane preimage `{x | lorentzForm x.toHyperboloid w = 0}` (`w ≠ 0`) has zero
Riemannian volume. -/
theorem riemannianVolume_hyperbolicModel_hyperplane_eq_zero (d : ℕ) {b : ℝ} (hb : b < 0)
    {w : ℝ × EuclideanSpace ℝ (Fin (d + 1))} (hw : w ≠ 0) :
    TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))
        {x | TauCeti.lorentzForm
          ((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
            ℝ × EuclideanSpace ℝ (Fin (d + 1))) w = 0} = 0 := by
  rw [riemannianVolume_hyperbolicModel_null_iff_klein_null]
  have him_sub : (fun x ↦ (hyperbolicModelToKleinBall d hb x).1) ''
      {x | TauCeti.lorentzForm ((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin (d + 1))) w = 0} ⊆
      {y : EuclideanSpace ℝ (Fin (d + 1)) | ⟪y, w.2⟫_ℝ = w.1} := by
    rintro _ ⟨x, hx, rfl⟩
    change ⟪(hyperboloidToKlein (hyperbolicModelIsometryEquiv d hb x).val).toBall.1,
      w.2⟫_ℝ = w.1
    have htime : ((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin (d + 1))).1 ≠ 0 := by
      rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]
      exact (TauCeti.Hyperboloid.time_pos _).ne'
    have hl : ⟪((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin (d + 1))).2, w.2⟫_ℝ -
        ((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
          ℝ × EuclideanSpace ℝ (Fin (d + 1))).1 * w.1 = 0 := by
      simpa [TauCeti.lorentzForm_apply] using hx
    rw [val_hyperboloidToKlein, ← SpaceForm.HyperbolicSpace.toHyperboloid_def,
      real_inner_smul_left]; field_simp [htime]; linarith
  refine measure_mono_null him_sub ?_
  by_cases hw2 : w.2 = 0
  · have hw1 : w.1 ≠ 0 := fun h1 ↦ hw (Prod.ext h1 hw2)
    rw [show {y : EuclideanSpace ℝ (Fin (d + 1)) | ⟪y, w.2⟫_ℝ = w.1} = ∅ from
      Set.eq_empty_of_forall_notMem fun y hy ↦ hw1 (by simpa [hw2] using hy.symm), measure_empty]
  · let p₀ : EuclideanSpace ℝ (Fin (d + 1)) := (w.1 / ‖w.2‖ ^ 2) • w.2
    have hp₀ : ⟪w.2, p₀⟫_ℝ = w.1 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw2))]
    let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      AffineSubspace.mk' p₀ (LinearMap.ker (innerSL ℝ w.2).toLinearMap)
    have hs_coe : (s : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        {y : EuclideanSpace ℝ (Fin (d + 1)) | ⟪y, w.2⟫_ℝ = w.1} := by
      ext y; simp only [s, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, Set.mem_ofPred_eq]
      rw [inner_sub_right, hp₀, real_inner_comm w.2 y, sub_eq_zero]
    have hs_ne_top : s ≠ ⊤ := fun htop ↦ hw2 <| by
      have hmem : p₀ + w.2 ∈ s := by rw [htop]; trivial
      rw [← SetLike.mem_coe, hs_coe, Set.mem_ofPred_eq, inner_add_left, real_inner_comm w.2 p₀,
        hp₀, real_inner_self_eq_norm_sq] at hmem
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [← hs_coe]
    exact MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume s hs_ne_top

end KleinBallChart

/-! ### 4. Lifting `OrthochronousLorentz` and `HyperbolicSpace.ofLorentz` to `RiemannianIsometry` -/

section LorentzLift

private def prodSnocEquiv (d : ℕ) :
    (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) ≃L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (d + 1))) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (EuclideanSpace.snocLinearIsometryEquiv d).toContinuousLinearEquiv

private def conjOrthochronousLorentz {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (e : (ℝ × E₁) ≃L[ℝ] (ℝ × E₂)) (he_fst : e (1, 0) = (1, 0))
    (he_form : ∀ u v, TauCeti.lorentzForm (e u) (e v) = TauCeti.lorentzForm u v)
    (g : TauCeti.OrthochronousLorentz E₁) : TauCeti.OrthochronousLorentz E₂ where
  toEquiv := e.symm.trans (g.toEquiv.trans e)
  lorentzForm_map' u v := by
    simp only [ContinuousLinearEquiv.trans_apply, he_form]
    rw [g.lorentzForm_map, ← he_form]; simp
  future_pos' := by
    have h1 : e.symm (1, 0) = (1, 0) := e.symm_apply_eq.mpr he_fst.symm
    have hcon := he_form (g (1, 0)) (1, 0)
    simp only [he_fst, TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub,
      neg_inj] at hcon
    simp only [ContinuousLinearEquiv.trans_apply, h1]; linarith [g.future_pos]

private lemma prodSnocEquiv_fst (d : ℕ) : prodSnocEquiv d (1, 0) = (1, 0) :=
  Prod.ext rfl (EuclideanSpace.snocLinearIsometryEquiv d).map_zero

private lemma prodSnocEquiv_symm_fst (d : ℕ) : (prodSnocEquiv d).symm (1, 0) = (1, 0) :=
  Prod.ext rfl (EuclideanSpace.snocLinearIsometryEquiv d).symm.map_zero

private lemma prodSnocEquiv_lorentz (d : ℕ)
    (u v : ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    TauCeti.lorentzForm (prodSnocEquiv d u) (prodSnocEquiv d v) = TauCeti.lorentzForm u v := by
  simp only [prodSnocEquiv, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    TauCeti.lorentzForm_apply, LinearIsometryEquiv.inner_map_map]

private lemma prodSnocEquiv_symm_lorentz (d : ℕ) (u v : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    TauCeti.lorentzForm ((prodSnocEquiv d).symm u) ((prodSnocEquiv d).symm v) =
      TauCeti.lorentzForm u v := by
  rw [← prodSnocEquiv_lorentz d, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Group isomorphism between `TauCeti.OrthochronousLorentz` on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)` and `EuclideanSpace ℝ (Fin (d + 1))`. -/
def orthochronousLorentzEquiv (d : ℕ) :
    TauCeti.OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) ≃*
      TauCeti.OrthochronousLorentz (EuclideanSpace ℝ (Fin (d + 1))) where
  toFun := conjOrthochronousLorentz (prodSnocEquiv d) (prodSnocEquiv_fst d)
    (prodSnocEquiv_lorentz d)
  invFun := conjOrthochronousLorentz (prodSnocEquiv d).symm (prodSnocEquiv_symm_fst d)
    (prodSnocEquiv_symm_lorentz d)
  left_inv g := TauCeti.OrthochronousLorentz.ext fun v ↦ by
    simp [conjOrthochronousLorentz, ContinuousLinearEquiv.trans_apply]
  right_inv g := TauCeti.OrthochronousLorentz.ext fun v ↦ by
    simp [conjOrthochronousLorentz, ContinuousLinearEquiv.trans_apply]
  map_mul' g₁ g₂ := TauCeti.OrthochronousLorentz.ext fun v ↦ by
    simp [conjOrthochronousLorentz, ContinuousLinearEquiv.trans_apply]

@[simp]
theorem orthochronousLorentzEquiv_apply (d : ℕ)
    (g : TauCeti.OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
    (v : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    orthochronousLorentzEquiv d g v =
      ((g (v.1, (EuclideanSpace.snocLinearIsometryEquiv d).symm v.2)).1,
        EuclideanSpace.snocLinearIsometryEquiv d (g (v.1,
          (EuclideanSpace.snocLinearIsometryEquiv d).symm v.2)).2) := by rfl

@[simp]
theorem orthochronousLorentzEquiv_symm_apply (d : ℕ)
    (g : TauCeti.OrthochronousLorentz (EuclideanSpace ℝ (Fin (d + 1))))
    (v : ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (orthochronousLorentzEquiv d).symm g v =
      ((g (v.1, EuclideanSpace.snocLinearIsometryEquiv d v.2)).1,
        (EuclideanSpace.snocLinearIsometryEquiv d).symm (g (v.1,
          EuclideanSpace.snocLinearIsometryEquiv d v.2)).2) := by rfl

/-- Package a Minkowski-preserving future-cone-preserving continuous linear equivalence into
`TauCeti.OrthochronousLorentz E`. -/
def ofLorentzToOrthochronousLorentz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : (ℝ × E) ≃L[ℝ] ℝ × E)
    (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (hL : MapsTo L (TauCeti.futureCone E) (TauCeti.futureCone E)) :
    TauCeti.OrthochronousLorentz E where
  toEquiv := L
  lorentzForm_map' := TauCeti.lorentzForm_map_of_diag (L := L.toContinuousLinearMap) fun v ↦ by
    change TauCeti.lorentzForm (L v) (L v) = TauCeti.lorentzForm v v
    rw [TauCeti.lorentzForm_self, TauCeti.lorentzForm_self, hq v]
  future_pos' := (norm_nonneg _).trans_lt <| TauCeti.mem_futureCone.mp <|
    hL (by rw [TauCeti.mem_futureCone]; simp)

/-- Lift an orthochronous Lorentz transformation `g` to a `RiemannianIsometry` of
`TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)`. -/
def lorentzToHyperbolicModelIsom (d : ℕ) {b : ℝ} (hb : b < 0)
    (g : TauCeti.OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) :
    TauCeti.Isom 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :=
  let gH := TauCeti.hyperbolicModelMetric d hb
  let Φ := TauCeti.lorentzToUpperHalfSpaceIsom g
  { toDiffeomorph := (TauCeti.WithMetric.diffeomorph gH ∞).trans
      (Φ.toDiffeomorph.trans (TauCeti.WithMetric.diffeomorph gH ∞).symm)
    inner_mfderiv' := fun x v w ↦ by
      let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
      let ψ : TauCeti.WithMetric gH → TauCeti.WithMetric gH :=
        TauCeti.WithMetric.toWithMetric gH ∘ Φ ∘ TauCeti.WithMetric.ofWithMetric
      have hψ_coe : ⇑((TauCeti.WithMetric.diffeomorph gH ∞).trans
          (Φ.toDiffeomorph.trans (TauCeti.WithMetric.diffeomorph gH ∞).symm)) = ψ :=
        funext fun y ↦ by simp [ψ, Diffeomorph.coe_trans]
      rw [hψ_coe, TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def,
        hyperbolicModelMetric_inner, hyperbolicModelMetric_inner]
      have hψ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) ψ x :=
        (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (Φ x.ofWithMetric)).mdifferentiableAt.comp x
          ((Φ.mdifferentiableAt x.ofWithMetric).comp x
            (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt)
      have h1 := mfderiv_comp x
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (ψ x)).mdifferentiableAt hψ
      have h2 := mfderiv_comp x (Φ.mdifferentiableAt x.ofWithMetric)
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
      have hcomp : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric (ψ x) ∘L
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ x =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Φ x.ofWithMetric ∘L
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric x := by
        rw [← h1, show TauCeti.WithMetric.ofWithMetric ∘ ψ = Φ ∘ TauCeti.WithMetric.ofWithMetric
          from rfl, h2]
      have hv := DFunLike.congr_fun hcomp v; have hw := DFunLike.congr_fun hcomp w
      simp only [ContinuousLinearMap.comp_apply] at hv hw
      rw [hv, hw]; exact congrArg ((-b)⁻¹ * ·) (Φ.inner_mfderiv x.ofWithMetric _ _) }

@[simp, grind =]
theorem lorentzToHyperbolicModelIsom_apply (d : ℕ) {b : ℝ} (hb : b < 0)
    (g : TauCeti.OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    lorentzToHyperbolicModelIsom d hb g x =
      TauCeti.WithMetric.toWithMetric (TauCeti.hyperbolicModelMetric d hb)
        (TauCeti.lorentzToUpperHalfSpaceIsom g x.ofWithMetric) := by
  rw [← TauCeti.RiemannianIsometry.coe_toDiffeomorph]
  dsimp only [lorentzToHyperbolicModelIsom]
  simp [Diffeomorph.coe_trans, TauCeti.WithMetric.coe_diffeomorph,
    TauCeti.WithMetric.coe_diffeomorph_symm]

/-- `lorentzToHyperbolicModelIsom d hb g` preserves Riemannian volume. -/
theorem measurePreserving_lorentzToHyperbolicModelIsom (d : ℕ) {b : ℝ} (hb : b < 0)
    (g : TauCeti.OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) :
    MeasurePreserving (lorentzToHyperbolicModelIsom d hb g)
      (TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)))
      (TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))) :=
  (lorentzToHyperbolicModelIsom d hb g).measurePreserving_riemannianVolume

/-- `hyperbolicModelIsometryEquiv` intertwines `lorentzToHyperbolicModelIsom` with
`SpaceForm.HyperbolicSpace.ofLorentz`. -/
theorem hyperbolicModelIsometryEquiv_lorentzToHyperbolicModelIsom (d : ℕ) {b : ℝ} (hb : b < 0)
    (g : TauCeti.OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    hyperbolicModelIsometryEquiv d hb (lorentzToHyperbolicModelIsom d hb g x) =
      SpaceForm.HyperbolicSpace.ofLorentz
        (orthochronousLorentzEquiv d g).toEquiv
        (fun v ↦ (orthochronousLorentzEquiv d g).minkowskiNormSq_map v)
        (orthochronousLorentzEquiv d g).mapsTo_futureCone
        (hyperbolicModelIsometryEquiv d hb x) := by
  apply SpaceForm.HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← SpaceForm.HyperbolicSpace.toHyperboloid_def,
    ← SpaceForm.HyperbolicSpace.toHyperboloid_def,
    SpaceForm.HyperbolicSpace.coe_toHyperboloid_ofLorentz,
    coe_toHyperboloid_hyperbolicModelIsometryEquiv,
    coe_toHyperboloid_hyperbolicModelIsometryEquiv, lorentzToHyperbolicModelIsom_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
  simp only [TauCeti.OrthochronousLorentz.coe_smul_hyperboloid,
    orthochronousLorentzEquiv_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Every `SpaceForm.HyperbolicSpace.ofLorentz` conjugates via `hyperbolicModelIsometryEquiv`
to `lorentzToHyperbolicModelIsom`. -/
theorem hyperbolicSpaceOfLorentz_conj_hyperbolicModelIsometryEquiv (d : ℕ) {b : ℝ} (hb : b < 0)
    (L : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (d + 1)))
    (hq : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v)
    (hL : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin (d + 1))))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin (d + 1)))))
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)) :
    SpaceForm.HyperbolicSpace.ofLorentz L hq hL (hyperbolicModelIsometryEquiv d hb x) =
      hyperbolicModelIsometryEquiv d hb
        (lorentzToHyperbolicModelIsom d hb
          ((orthochronousLorentzEquiv d).symm (ofLorentzToOrthochronousLorentz L hq hL)) x) := by
  rw [hyperbolicModelIsometryEquiv_lorentzToHyperbolicModelIsom]
  apply SpaceForm.HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  simp [← SpaceForm.HyperbolicSpace.toHyperboloid_def,
    SpaceForm.HyperbolicSpace.coe_toHyperboloid_ofLorentz, ofLorentzToOrthochronousLorentz]

end LorentzLift

/-! ### 5. Hyperboloid geodesics, Lorentz half-spaces, and signed half-space nesting -/

section HalfSpaceAndGeodesic

/-- Unit-speed hyperboloid geodesic line `t ↦ cosh t • p + sinh t • w` in
`SpaceForm.HyperbolicSpace n b` through `p` with unit spacelike tangent `w`. -/
def hyperbolicSpaceGeodesicLine {n : ℕ} {b : ℝ} (p : SpaceForm.HyperbolicSpace n b)
    (w : ℝ × EuclideanSpace ℝ (Fin n))
    (hpw : TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w = 0)
    (hw : TauCeti.Hyperboloid.IsSpacelikeUnit w) (t : ℝ) : SpaceForm.HyperbolicSpace n b :=
  ⟨HyperboloidSpace.geodesicLine p.val
    ⟨w, (TauCeti.Hyperboloid.mem_tangent p.val.toHyperboloid w).mpr (by
      rw [SpaceForm.HyperbolicSpace.toHyperboloid_def, TauCeti.lorentzForm_apply] at hpw; linarith)⟩
    (TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hw) t⟩

@[simp, grind =]
theorem coe_toHyperboloid_hyperbolicSpaceGeodesicLine {n : ℕ} {b : ℝ}
    (p : SpaceForm.HyperbolicSpace n b) (w : ℝ × EuclideanSpace ℝ (Fin n))
    (hpw : TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w = 0)
    (hw : TauCeti.Hyperboloid.IsSpacelikeUnit w) (t : ℝ) :
    ((hyperbolicSpaceGeodesicLine p w hpw hw t).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      Real.cosh t • (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) + Real.sinh t • w := by
  rw [SpaceForm.HyperbolicSpace.toHyperboloid_def, SpaceForm.HyperbolicSpace.toHyperboloid_def]
  exact HyperboloidSpace.val_geodesicLine _ _ _ t

theorem lorentzForm_hyperbolicSpaceGeodesicLine {n : ℕ} {b : ℝ}
    (p : SpaceForm.HyperbolicSpace n b) (w : ℝ × EuclideanSpace ℝ (Fin n))
    (hpw : TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w = 0)
    (hw : TauCeti.Hyperboloid.IsSpacelikeUnit w) (t : ℝ) :
    TauCeti.lorentzForm ((hyperbolicSpaceGeodesicLine p w hpw hw t).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin n)) w = Real.sinh t := by
  rw [coe_toHyperboloid_hyperbolicSpaceGeodesicLine, map_add, map_smul, map_smul]
  simp [hpw, TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hw]

theorem dist_hyperbolicSpaceGeodesicLine {n : ℕ} {b : ℝ} (hb : b < 0)
    (p : SpaceForm.HyperbolicSpace n b) (w : ℝ × EuclideanSpace ℝ (Fin n))
    (hpw : TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w = 0)
    (hw : TauCeti.Hyperboloid.IsSpacelikeUnit w) (s t : ℝ) :
    dist (hyperbolicSpaceGeodesicLine p w hpw hw s) (hyperbolicSpaceGeodesicLine p w hpw hw t) =
      |s - t| / Real.sqrt (-b) := by
  rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hb]
  exact congrArg (· / Real.sqrt (-b)) (HyperboloidSpace.dist_geodesicLine _ _ _ s t)

/-- Every intermediate parameter `t ∈ [a, b']` along `hyperbolicSpaceGeodesicLine` lies in
`SpaceForm.hyperbolicGeodesicSegment`. -/
theorem hyperbolicSpaceGeodesicLine_mem_segment {n : ℕ} {b : ℝ}
    (p : SpaceForm.HyperbolicSpace n b) (w : ℝ × EuclideanSpace ℝ (Fin n))
    (hpw : TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w = 0)
    (hw : TauCeti.Hyperboloid.IsSpacelikeUnit w) {a b' t : ℝ} (hat : a ≤ t) (htb : t ≤ b') :
    hyperbolicSpaceGeodesicLine p w hpw hw t ∈
      SpaceForm.hyperbolicGeodesicSegment (hyperbolicSpaceGeodesicLine p w hpw hw a)
        (hyperbolicSpaceGeodesicLine p w hpw hw b') := by
  rw [SpaceForm.mem_hyperbolicGeodesicSegment]
  rcases eq_or_lt_of_le (hat.trans htb) with rfl | hab
  · obtain rfl : t = a := le_antisymm htb hat; exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  · have hden : 0 < Real.sinh (b' - a) := Real.sinh_pos_iff.mpr (sub_pos.mpr hab)
    refine ⟨Real.sinh (b' - t) / Real.sinh (b' - a), Real.sinh (t - a) / Real.sinh (b' - a),
      div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr htb)) hden.le,
      div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hat)) hden.le, ?_⟩
    simp only [coe_toHyperboloid_hyperbolicSpaceGeodesicLine, smul_add, smul_smul]
    have hsplit : ∀ f : ℝ → ℝ, (f t * Real.sinh (b' - a) =
        Real.sinh (b' - t) * f a + Real.sinh (t - a) * f b') →
        f t = (Real.sinh (b' - t) / Real.sinh (b' - a)) * f a +
          (Real.sinh (t - a) / Real.sinh (b' - a)) * f b' := fun f hf ↦ by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden.ne', hf]
    rw [hsplit Real.cosh (by rw [Real.sinh_sub b' t, Real.sinh_sub t a, Real.sinh_sub b' a]; ring),
      hsplit Real.sinh (by rw [Real.sinh_sub b' t, Real.sinh_sub t a, Real.sinh_sub b' a]; ring),
      add_smul, add_smul]; abel

/-- Lorentz half-space characterization in the Beltrami–Klein ball (`0 ≤ lorentzForm`). -/
theorem nonneg_lorentzForm_iff_klein {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : TauCeti.hyperboloid E) (w : ℝ × E) :
    0 ≤ TauCeti.lorentzForm (q : ℝ × E) w ↔
      w.1 ≤ ⟪(hyperboloidToKlein (HyperboloidSpace.ofHyperboloid q)).toBall.1,
        w.2⟫_ℝ := by
  have ht : 0 < (q : ℝ × E).1 := TauCeti.Hyperboloid.time_pos q
  rw [val_hyperboloidToKlein, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
    real_inner_smul_left, TauCeti.lorentzForm_apply]
  have hid : (q : ℝ × E).1 * (((q : ℝ × E).1)⁻¹ * ⟪(q : ℝ × E).2, w.2⟫_ℝ - w.1) =
      ⟪(q : ℝ × E).2, w.2⟫_ℝ - (q : ℝ × E).1 * w.1 := by field_simp [ht.ne']
  rw [← hid, mul_nonneg_iff_of_pos_left ht, sub_nonneg]

/-- Beltrami–Klein affine hyperplane characterization (`lorentzForm = 0`). -/
theorem lorentzForm_eq_zero_iff_klein {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : TauCeti.hyperboloid E) (w : ℝ × E) :
    TauCeti.lorentzForm (q : ℝ × E) w = 0 ↔
      ⟪(hyperboloidToKlein (HyperboloidSpace.ofHyperboloid q)).toBall.1,
        w.2⟫_ℝ = w.1 := by
  rw [le_antisymm_iff, ← neg_nonneg, ← map_neg, nonneg_lorentzForm_iff_klein,
    nonneg_lorentzForm_iff_klein]
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right, neg_le_neg_iff]
  exact le_antisymm_iff.symm

/-- Lorentz half-space characterization on
`TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb)` via `hyperbolicModelToKleinBall`. -/
theorem nonneg_lorentzForm_hyperbolicModel_iff_klein (d : ℕ) {b : ℝ} (hb : b < 0)
    (x : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d hb))
    (w : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ TauCeti.lorentzForm
        ((hyperbolicModelIsometryEquiv d hb x).toHyperboloid :
          ℝ × EuclideanSpace ℝ (Fin (d + 1))) w ↔
      w.1 ≤ ⟪(hyperbolicModelToKleinBall d hb x).1, w.2⟫_ℝ := by
  simpa [hyperbolicModelToKleinBall_apply_eq, SpaceForm.HyperbolicSpace.toHyperboloid_def] using
    nonneg_lorentzForm_iff_klein (hyperbolicModelIsometryEquiv d hb x).toHyperboloid w

/-- Every Lorentz half-space `{q | 0 ≤ lorentzForm q w}` is geodesically convex. -/
theorem isHyperbolicConvex_lorentzForm_nonneg {n : ℕ} {b : ℝ}
    (w : ℝ × EuclideanSpace ℝ (Fin n)) :
    SpaceForm.IsHyperbolicConvex
      {q : SpaceForm.HyperbolicSpace n b |
        0 ≤ TauCeti.lorentzForm (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w} := by
  rw [SpaceForm.isHyperbolicConvex_iff]; intro p hp q hq r hr
  rcases SpaceForm.mem_hyperbolicGeodesicSegment.mp hr with ⟨c₁, c₂, hc₁, hc₂, hreq⟩
  change 0 ≤ TauCeti.lorentzForm (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w
  rw [hreq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  exact add_nonneg (mul_nonneg hc₁ hp) (mul_nonneg hc₂ hq)

/-- Every complementary Lorentz half-space `{q | lorentzForm q w ≤ 0}` is geodesically convex. -/
theorem isHyperbolicConvex_lorentzForm_nonpos {n : ℕ} {b : ℝ}
    (w : ℝ × EuclideanSpace ℝ (Fin n)) :
    SpaceForm.IsHyperbolicConvex
      {q : SpaceForm.HyperbolicSpace n b |
        TauCeti.lorentzForm (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) w ≤ 0} := by
  simpa only [map_neg, neg_apply, neg_nonneg] using
    isHyperbolicConvex_lorentzForm_nonneg (b := b) (-w)

/-- **Signed Lorentz half-space nesting (positive side)**: for `s := lorentzForm x w₀ > 0`,
`w := (√(1 + s²))⁻¹ • (w₀ + s • x)` is unit spacelike, `lorentzForm x w = 0`, and
`0 ≤ lorentzForm q w` implies `s ≤ lorentzForm q w₀` (strictly for `q ≠ x`). -/
theorem hyperboloid_halfSpace_strict_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : TauCeti.hyperboloid E} {w₀ : ℝ × E}
    (hw₀ : TauCeti.Hyperboloid.IsSpacelikeUnit w₀)
    (hxw₀ : 0 < TauCeti.lorentzForm (x : ℝ × E) w₀) :
    let s := TauCeti.lorentzForm (x : ℝ × E) w₀
    let w := (Real.sqrt (1 + s ^ 2))⁻¹ • (w₀ + s • (x : ℝ × E))
    TauCeti.Hyperboloid.IsSpacelikeUnit w ∧
      TauCeti.lorentzForm (x : ℝ × E) w = 0 ∧
      ∀ q : TauCeti.hyperboloid E, 0 ≤ TauCeti.lorentzForm (q : ℝ × E) w →
        s ≤ TauCeti.lorentzForm (q : ℝ × E) w₀ ∧ 0 < TauCeti.lorentzForm (q : ℝ × E) w₀ ∧
          (q ≠ x → s < TauCeti.lorentzForm (q : ℝ × E) w₀) := by
  intro s w
  have hs_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hx_self := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one x
  have hw₀_self := TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hw₀
  have hw₀x : TauCeti.lorentzForm w₀ x = s := TauCeti.lorentzForm_comm w₀ x
  have hw_unit : TauCeti.Hyperboloid.IsSpacelikeUnit w := by
    rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff]
    dsimp only [w]
    simp only [map_smul, smul_apply, smul_eq_mul, map_add, add_apply, hw₀_self, hw₀x, hx_self,
      show TauCeti.lorentzForm (x : ℝ × E) w₀ = s from rfl]
    calc (Real.sqrt (1 + s ^ 2))⁻¹ * ((Real.sqrt (1 + s ^ 2))⁻¹ * (1 + s * s) +
        s * ((Real.sqrt (1 + s ^ 2))⁻¹ * (s + s * -1)))
      _ = (1 + s ^ 2) / Real.sqrt (1 + s ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt (by positivity), div_self (by positivity)]
  have hxw : TauCeti.lorentzForm (x : ℝ × E) w = 0 := by
    simp only [w, map_smul, smul_eq_mul, map_add, hx_self]
    change (Real.sqrt (1 + s ^ 2))⁻¹ * (s + s * -1) = 0; ring
  refine ⟨hw_unit, hxw, fun q hqw ↦ ?_⟩
  have hsum : 0 ≤ TauCeti.lorentzForm (q : ℝ × E) w₀ + s * TauCeti.lorentzForm (q : ℝ × E) x :=
    nonneg_of_mul_nonneg_right (by simpa only [w, map_smul, map_add, smul_eq_mul] using hqw)
      (inv_pos.mpr hs_pos)
  have hqx_le : TauCeti.lorentzForm (q : ℝ × E) x ≤ -1 := by
    linarith [TauCeti.Hyperboloid.one_le_neg_lorentzForm q x]
  have hs_le : s ≤ TauCeti.lorentzForm (q : ℝ × E) w₀ := by nlinarith
  refine ⟨hs_le, hxw₀.trans_le hs_le, fun hne ↦ ?_⟩
  have hlt : TauCeti.lorentzForm (q : ℝ × E) x < -1 := lt_of_le_of_ne hqx_le fun heq ↦
    hne ((TauCeti.Hyperboloid.lorentzForm_eq_neg_one_iff q x).mp heq)
  nlinarith

/-- **Signed Lorentz half-space nesting (negative side)**: for `s := lorentzForm x w₀ < 0`,
`w := (√(1 + s²))⁻¹ • (w₀ + s • x)` is unit spacelike, `lorentzForm x w = 0`, and
`lorentzForm q w ≤ 0` implies `lorentzForm q w₀ ≤ s` (strictly for `q ≠ x`). -/
theorem hyperboloid_halfSpace_strict_subset_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : TauCeti.hyperboloid E} {w₀ : ℝ × E}
    (hw₀ : TauCeti.Hyperboloid.IsSpacelikeUnit w₀)
    (hxw₀ : TauCeti.lorentzForm (x : ℝ × E) w₀ < 0) :
    let s := TauCeti.lorentzForm (x : ℝ × E) w₀
    let w := (Real.sqrt (1 + s ^ 2))⁻¹ • (w₀ + s • (x : ℝ × E))
    TauCeti.Hyperboloid.IsSpacelikeUnit w ∧
      TauCeti.lorentzForm (x : ℝ × E) w = 0 ∧
      ∀ q : TauCeti.hyperboloid E, TauCeti.lorentzForm (q : ℝ × E) w ≤ 0 →
        TauCeti.lorentzForm (q : ℝ × E) w₀ ≤ s ∧ TauCeti.lorentzForm (q : ℝ × E) w₀ < 0 ∧
          (q ≠ x → TauCeti.lorentzForm (q : ℝ × E) w₀ < s) := by
  intro s w
  obtain ⟨hw_u, hxw, hq⟩ := hyperboloid_halfSpace_strict_subset
    (TauCeti.Hyperboloid.isSpacelikeUnit_neg_iff.mpr hw₀) (by simpa using neg_pos.mpr hxw₀)
  have hw_neg : (Real.sqrt (1 + (TauCeti.lorentzForm (x : ℝ × E) (-w₀)) ^ 2))⁻¹ •
      (-w₀ + TauCeti.lorentzForm (x : ℝ × E) (-w₀) • (x : ℝ × E)) = -w := by
    rw [map_neg, neg_sq]; change (Real.sqrt (1 + s ^ 2))⁻¹ • (-w₀ + (-s) • (x : ℝ × E)) = -w
    simp [w, neg_smul, smul_add, add_comm]
  rw [hw_neg] at hw_u hxw
  refine ⟨TauCeti.Hyperboloid.isSpacelikeUnit_neg_iff.mp hw_u,
    by rw [map_neg, neg_eq_zero] at hxw; exact hxw, fun q hqw ↦ ?_⟩
  have hqw' : 0 ≤ TauCeti.lorentzForm (q : ℝ × E) (-w) := by rw [map_neg]; exact neg_nonneg.mpr hqw
  rw [← hw_neg] at hqw'; obtain ⟨h1, h2, h3⟩ := hq q hqw'; simp only [map_neg] at h1 h2 h3
  exact ⟨by linarith, by linarith, fun hne ↦ by linarith [h3 hne]⟩

end HalfSpaceAndGeodesic

/-! ### 6. Concrete two-dimensional witness (`d = 1`, `b = -1`) -/

section Witness

/-- Concrete witness on `SpaceForm.HyperbolicSpace 2 (-1)` at `(0, 1)` and `(0, 2)`. -/
theorem hyperbolicModelIsometryEquiv_fin1_witness :
    let hb : (-1 : ℝ) < 0 := by norm_num
    let x₀ : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric 1 hb) :=
      TauCeti.WithMetric.toWithMetric _ (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1)))
    let x₁ : TauCeti.WithMetric (TauCeti.hyperbolicModelMetric 1 hb) :=
      TauCeti.WithMetric.toWithMetric _
        (TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (2 : ℝ)))
          zero_lt_two)
    hyperbolicModelIsometryEquiv 1 hb x₀ = SpaceForm.HyperbolicSpace.origin ∧
      ((hyperbolicModelIsometryEquiv 1 hb x₁).toHyperboloid :
        ℝ × EuclideanSpace ℝ (Fin 2)) = ((5 / 4 : ℝ), WithLp.toLp 2 ![0, 3 / 4]) ∧
      (hyperbolicModelToKleinBall 1 hb x₁).1 = WithLp.toLp 2 ![0, 3 / 5] ∧
      dist (hyperbolicModelIsometryEquiv 1 hb x₀) (hyperbolicModelIsometryEquiv 1 hb x₁) =
        Real.log 2 := by
  intro hb x₀ x₁
  have h0 := hyperbolicModelIsometryEquiv_origin 1 hb
  have h1 : ((hyperbolicModelIsometryEquiv 1 hb x₁).toHyperboloid :
      ℝ × EuclideanSpace ℝ (Fin 2)) = ((5 / 4 : ℝ), WithLp.toLp 2 ![0, 3 / 4]) := by
    rw [coe_toHyperboloid_hyperbolicModelIsometryEquiv, TauCeti.coe_cayleyToHyperboloid,
      show (x₁.ofWithMetric : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) =
          WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (2 : ℝ)) from
        TauCeti.UpperHalfSpace.coe_mk _ _, cayleyAmbient_eq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, sq]
    refine Prod.ext (by norm_num)
      ((WithLp.ext_iff 2).mpr (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)))
    · rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, snocLinearIsometryEquiv_castSucc]; simp
    · rw [show (1 : Fin 2) = Fin.last 1 from rfl, snocLinearIsometryEquiv_last]
      simp [Fin.last]; norm_num
  have hk : (hyperbolicModelToKleinBall 1 hb x₁).1 = WithLp.toLp 2 ![0, 3 / 5] := by
    rw [hyperbolicModelToKleinBall_apply_eq, val_hyperboloidToKlein,
      ← SpaceForm.HyperbolicSpace.toHyperboloid_def, h1]
    exact (WithLp.ext_iff 2).mpr (funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩))
  have hdist : dist (hyperbolicModelIsometryEquiv 1 hb x₀)
      (hyperbolicModelIsometryEquiv 1 hb x₁) = Real.log 2 := by
    rw [h0, SpaceForm.HyperbolicSpace.dist_eq_of_neg hb, neg_neg, Real.sqrt_one, div_one,
      SpaceForm.HyperbolicSpace.origin_def, HyperboloidSpace.dist_origin_left,
      ← SpaceForm.HyperbolicSpace.toHyperboloid_def, h1, Real.arcosh,
      show (5 / 4 : ℝ) + Real.sqrt ((5 / 4) ^ 2 - 1) = 2 by
        rw [show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num]
  exact ⟨h0, h1, hk, hdist⟩

end Witness

end Geometry.Riemannian

end
