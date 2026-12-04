/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SubcriticalTrace.BallRobinMinimizer
public import PaperLib.Geometry.Riemannian.ClosedBallBoundary
public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

import PaperLib.Geometry.Riemannian.WangConjecture
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrated Radial Poisson Operator and Weak-to-Continuous Robin Fixed Point

On `E = EuclideanSpace ℝ (Fin (m + 1))` with unit sphere `S^m = Metric.sphere (0 : E) 1` and
surface measure `σ = (volume : Measure E).toSphere`, this module defines the integrated radial
Poisson operator `radialPoissonRobin m lam g x = ∫ t in Ioo (0 : ℝ) 1, t ^ (lam - 1) * P[g](t • x)`
for `0 < lam`, proves its continuity and boundedness on `closedBall 0 1`, orthogonal equivariance,
uniform positivity lower bound, and exact spherical harmonic spectral multiplier `(d + lam)⁻¹`.

Combining this with Green's first identity pairing ambient `C^2` harmonic functions against
`W^{1,2}(unitBallOpen m)` (`exists_w1p_and_inner_gradient_eq_boundary_of_harmonic`), we prove that
the essentially bounded nonnegative boundary trace of any nontrivial weak Robin solution agrees
almost everywhere with a strictly positive continuous fixed point `v = (T_lam (v^q))|_{S^m}`
everywhere on `S^m` (`exists_continuous_pos_fixedPoint_of_weak_robin`).

## Main declarations

* `PaperLib.PDE.radialPoissonRobin`: integrated radial Poisson operator `T_lam g`.
* `PaperLib.PDE.continuousOn_radialPoissonRobin`, `PaperLib.PDE.abs_radialPoissonRobin_le`:
  continuity and `L^\infty` bound on `closedBall 0 1`.
* `PaperLib.PDE.radialPoissonRobin_comp_linearIsometryEquiv`: `O(m + 1)`-equivariance.
* `PaperLib.PDE.exists_pos_lower_bound_radialPoissonRobin`: strict uniform positivity on
  `closedBall 0 1` for nontrivial nonnegative data.
* `PaperLib.PDE.sphereHarmonicCoeff_radialPoissonRobin`: spectral identity
  `(d + lam) * sphereHarmonicCoeff m ((T_lam g)|_{S^m}) idx = sphereHarmonicCoeff m g idx`.
* `PaperLib.PDE.ballSurfMeas_eq_map_toSphere`, `PaperLib.PDE.integral_ballSurfMeas_eq_toSphere`:
  measure-preserving bridge between `volume.toSphere` and `ballSurfMeas m`.
* `PaperLib.PDE.exists_w1p_and_inner_gradient_eq_boundary_of_harmonic`: harmonic Green pairing on
  `W^{1,2}(unitBallOpen m)`.
* `PaperLib.PDE.exists_continuous_pos_fixedPoint_of_weak_robin`: reduction of weak Robin solutions
  with `L^\infty` trace to strictly positive continuous fixed points on `S^m`.
-/

public section

noncomputable section

open Bundle Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient Manifold NNReal RealInnerProductSpace

namespace PaperLib.PDE

/-! ### 1. Radial Power Integrals and Surface Measure Bridge -/

/-- Integrability of `t ↦ t ^ a` on `Ioo (0 : ℝ) 1` for `-1 < a`. -/
theorem integrableOn_rpow_Ioo_zero_one {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' ha)

/-- Exact evaluation `∫ t in Ioo (0 : ℝ) 1, t ^ a = 1 / (a + 1)` for `-1 < a`. -/
theorem setIntegral_rpow_Ioo_zero_one {a : ℝ} (ha : -1 < a) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ a = 1 / (a + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl ha), Real.one_rpow, Real.zero_rpow ha1.ne', sub_zero]

/-- Pushforward of `volume.toSphere` along `Subtype.val : sphere 0 1 → ℝ^{m+1}` equals
`PaperLib.Sobolev.ballSurfMeas m`. -/
theorem ballSurfMeas_eq_map_toSphere (m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.map
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) =
      PaperLib.Sobolev.ballSurfMeas m := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hemb : MeasurableEmbedding (Subtype.val : sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin,
    Nat.add_sub_cancel, hemb.map_comap, Subtype.range_coe,
    PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere]

/-- `Subtype.val : sphere 0 1 → ℝ^{m+1}` is measure-preserving from `volume.toSphere` to
`PaperLib.Sobolev.ballSurfMeas m`. -/
theorem measurePreserving_coe_toSphere (m : ℕ) :
    MeasurePreserving
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1)))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
      (PaperLib.Sobolev.ballSurfMeas m) :=
  ⟨continuous_subtype_val.measurable, ballSurfMeas_eq_map_toSphere m⟩

/-- Integrating over `PaperLib.Sobolev.ballSurfMeas m` equals integrating the restriction to
`sphere 0 1` against `volume.toSphere`. -/
theorem integral_ballSurfMeas_eq_toSphere (m : ℕ)
    (h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    ∫ y, h y ∂PaperLib.Sobolev.ballSurfMeas m =
      ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, h z
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  have hemb : MeasurableEmbedding
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  rw [← ballSurfMeas_eq_map_toSphere m, hemb.integral_map]

/-- Almost-everywhere equivalence between `PaperLib.Sobolev.ballSurfMeas m` and
`volume.toSphere`. -/
theorem ae_ballSurfMeas_iff_toSphere (m : ℕ)
    {P : EuclideanSpace ℝ (Fin (m + 1)) → Prop} :
    (∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, P y) ↔
      ∀ᵐ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere, P z := by
  have hemb : MeasurableEmbedding
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  rw [← ballSurfMeas_eq_map_toSphere m, hemb.ae_map_iff]

/-- `MemLp` equivalence between `PaperLib.Sobolev.ballSurfMeas m` and `volume.toSphere`. -/
theorem memLp_toSphere_comp_coe_iff (m : ℕ) {p : ℝ≥0∞}
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} :
    MemLp (fun z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ h z) p
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ↔
      MemLp h p (PaperLib.Sobolev.ballSurfMeas m) := by
  have hemb : MeasurableEmbedding
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  rw [← ballSurfMeas_eq_map_toSphere m, hemb.memLp_map_measure_iff]
  rfl

/-! ### 2. Integrated Radial Poisson Operator `radialPoissonRobin` -/

/-- Integrated radial Poisson operator
`T_lam g (x) = ∫ t in Ioo (0 : ℝ) 1, t ^ (lam - 1) * ballPoissonIntegral g (t • x)`. -/
@[expose] def radialPoissonRobin (m : ℕ) (lam : ℝ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)

/-- Definitional unfolding of `radialPoissonRobin`. -/
theorem radialPoissonRobin_def (m : ℕ) (lam : ℝ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    radialPoissonRobin m lam g x =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x) := rfl

/-- Scalar multiplication commutes with `radialPoissonRobin`. -/
theorem radialPoissonRobin_smul (m : ℕ) (lam c : ℝ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    radialPoissonRobin m lam (c • g) x = c * radialPoissonRobin m lam g x := by
  simp only [radialPoissonRobin, TauCeti.ballPoissonIntegral_smul, smul_eq_mul,
    mul_left_comm _ c, integral_const_mul]

private lemma norm_smul_lt_one_of_mem_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    ‖t • x‖ < 1 := by
  rw [mem_closedBall_zero_iff] at hx
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_right ht.1.le hx).trans_lt ht.2

private lemma abs_ballPoissonIntegral_le {m : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ‖z‖ < 1) :
    |TauCeti.ballPoissonIntegral g z| ≤ M := by
  have hKi : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      TauCeti.ballPoissonKernel (m + 1) z y) volume.toSphere :=
    integrableOn_univ.mp (TauCeti.integrableOn_ballPoissonKernel z univ)
  rw [TauCeti.ballPoissonIntegral_def]
  calc |∫ y, TauCeti.ballPoissonKernel (m + 1) z y * g y ∂volume.toSphere|
      ≤ ∫ y, |TauCeti.ballPoissonKernel (m + 1) z y * g y| ∂volume.toSphere :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          TauCeti.ballPoissonKernel (m + 1) z y * M ∂volume.toSphere := by
        refine integral_mono (TauCeti.integrable_ballPoissonKernel_mul hg).abs
          (hKi.mul_const M) fun y ↦ ?_
        rw [abs_mul, abs_of_pos (TauCeti.ballPoissonKernel_pos_on_sphere z hz y)]
        exact mul_le_mul_of_nonneg_left (hM y)
          (TauCeti.ballPoissonKernel_pos_on_sphere z hz y).le
    _ = M := by
        rw [integral_mul_const,
          TauCeti.integral_ballPoissonKernel (n := m + 1) (Nat.succ_ne_zero m) hz, one_mul]

private lemma continuous_ballPoissonIntegral_on_ball {m : ℕ}
    (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) :
    ContinuousOn (TauCeti.ballPoissonIntegral g)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  have hharm : HarmonicOnNhd (TauCeti.ballPoissonIntegral g)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.harmonicOnNhd_ballPoissonIntegral.mono fun x hx hs ↦
      (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)
  exact fun x hx ↦ (hharm x hx).1.continuousAt.continuousWithinAt

/-- Continuity of `radialPoissonRobin m lam g` on `closedBall 0 1` for bounded integrable `g`
and `0 < lam`. -/
theorem continuousOn_radialPoissonRobin {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ContinuousOn (radialPoissonRobin m lam g)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  obtain ⟨y₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by simp⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y₀)
  have hdom : IntegrableOn (fun t : ℝ ↦ M * t ^ (lam - 1)) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_rpow_Ioo_zero_one (by linarith : -1 < lam - 1)).const_mul M
  refine continuousOn_of_dominated (bound := fun t ↦ M * t ^ (lam - 1))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hdom ?_
  · have hcont_tx : ContinuousOn (fun t : ℝ ↦
        t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)) (Ioo 0 1) :=
      (((continuous_id.continuousOn (s := Ioo (0 : ℝ) 1)).rpow_const fun t ht ↦ Or.inl ht.1.ne').mul
        ((continuous_ballPoissonIntegral_on_ball g).comp
          (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ mem_ball_zero_iff.mpr (norm_smul_lt_one_of_mem_closedBall ht hx)))
    exact hcont_tx.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_ballPoissonIntegral_le hg hM (norm_smul_lt_one_of_mem_closedBall ht hx))
      (Real.rpow_nonneg ht.1.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
    exact continuousOn_const.mul ((continuous_ballPoissonIntegral_on_ball g).comp
      (continuous_const.smul continuous_id).continuousOn
      (fun z hz ↦ mem_ball_zero_iff.mpr (norm_smul_lt_one_of_mem_closedBall ht hz))) x hx

/-- Uniform bound `|radialPoissonRobin m lam g x| ≤ M / lam` on `closedBall 0 1`. -/
theorem abs_radialPoissonRobin_le {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    |radialPoissonRobin m lam g x| ≤ M / lam := by
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (lam - 1)) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_Ioo_zero_one (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x))
      (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)) (Ioo 0 1) :=
      ((continuous_id.continuousOn (s := Ioo (0 : ℝ) 1)).rpow_const fun t ht ↦ Or.inl ht.1.ne').mul
        ((continuous_ballPoissonIntegral_on_ball g).comp
          (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ mem_ball_zero_iff.mpr (norm_smul_lt_one_of_mem_closedBall ht hx))
    refine (hrpow.const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_ballPoissonIntegral_le hg hM (norm_smul_lt_one_of_mem_closedBall ht hx))
      (Real.rpow_nonneg ht.1.le _)
  rw [radialPoissonRobin]
  calc |∫ t in Ioo (0 : ℝ) 1, t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)|
      ≤ ∫ t in Ioo (0 : ℝ) 1, |t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ (lam - 1) * M := by
        refine setIntegral_mono_on hint.abs (hrpow.mul_const M) measurableSet_Ioo fun t ht ↦ ?_
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
        exact mul_le_mul_of_nonneg_left
          (abs_ballPoissonIntegral_le hg hM (norm_smul_lt_one_of_mem_closedBall ht hx))
          (Real.rpow_nonneg ht.1.le _)
    _ = M / lam := by
        rw [integral_mul_const, setIntegral_rpow_Ioo_zero_one (by linarith), sub_add_cancel]
        ring

/-- Restriction of a linear isometric equivalence `Q : E ≃ₗᵢ[ℝ] E` to the unit sphere. -/
@[expose] def sphereIsometryMap {m : ℕ}
    (Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  Subtype.map Q fun y hy ↦ by simpa [mem_sphere_zero_iff_norm] using hy

@[simp] theorem coe_sphereIsometryMap {m : ℕ}
    (Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (sphereIsometryMap Q y : EuclideanSpace ℝ (Fin (m + 1))) = Q y := rfl

@[simp] theorem sphereIsometryMap_refl {m : ℕ}
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereIsometryMap (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1)))) y = y := by
  ext; rfl

/-- Orthogonal equivariance of `ballPoissonIntegral` under `Q : E ≃ₗᵢ[ℝ] E`. -/
theorem ballPoissonIntegral_comp_linearIsometryEquiv {m : ℕ}
    (Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    TauCeti.ballPoissonIntegral (g ∘ sphereIsometryMap Q) x =
      TauCeti.ballPoissonIntegral g (Q x) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let qMap := sphereIsometryMap Q
  have hmeas_pres : (volume : Measure E).toSphere.map qMap = (volume : Measure E).toSphere := by
    dsimp [qMap, sphereIsometryMap]
    rw [LinearIsometryEquiv.map_toSphere Q volume, Q.measurePreserving.map_eq]
  have hemb : MeasurableEmbedding qMap := by
    refine ⟨fun a b hab ↦ Subtype.ext (Q.injective (congrArg Subtype.val hab)),
      Q.continuous.measurable.subtype_map _, fun s hs ↦ ?_⟩
    have hinv : qMap '' s = sphereIsometryMap Q.symm ⁻¹' s := by
      ext y; simp only [mem_image, mem_preimage, qMap, sphereIsometryMap]
      refine ⟨?_, fun hy ↦ ⟨sphereIsometryMap Q.symm y, hy, Subtype.ext (Q.apply_symm_apply y)⟩⟩
      rintro ⟨z, hz, rfl⟩
      convert hz using 1; exact Subtype.ext (Q.symm_apply_apply z)
    rw [hinv]
    exact (Q.symm.continuous.measurable.subtype_map _) hs
  have hK : ∀ y : sphere (0 : E) 1,
      TauCeti.ballPoissonKernel (m + 1) x y =
        TauCeti.ballPoissonKernel (m + 1) (Q x) (qMap y) := fun y ↦ by
    have h1 : ‖Q x‖ = ‖x‖ := Q.norm_map x
    have h2 : ‖Q x - (qMap y : E)‖ = ‖x - (y : E)‖ := by
      change ‖Q x - Q y‖ = ‖x - y‖
      rw [← map_sub, Q.norm_map]
    simp only [TauCeti.ballPoissonKernel_def, h1, h2]
  rw [TauCeti.ballPoissonIntegral_def, TauCeti.ballPoissonIntegral_def]
  conv_rhs => rw [← hmeas_pres]
  rw [hemb.integral_map]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [Function.comp_apply]; rw [hK y])

/-- Orthogonal equivariance of `radialPoissonRobin` under `Q : E ≃ₗᵢ[ℝ] E`. -/
theorem radialPoissonRobin_comp_linearIsometryEquiv {m : ℕ} (lam : ℝ)
    (Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    radialPoissonRobin m lam (g ∘ sphereIsometryMap Q) x =
      radialPoissonRobin m lam g (Q x) := by
  simp only [radialPoissonRobin, ballPoissonIntegral_comp_linearIsometryEquiv, map_smul]

/-- Uniform strict positivity of `radialPoissonRobin m lam g` on `closedBall 0 1` when `g ≥ 0`
has strictly positive sphere integral and `0 < lam`. -/
theorem exists_pos_lower_bound_radialPoissonRobin {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_int : Integrable g volume.toSphere) (hg_nn : ∀ y, 0 ≤ g y)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (hg_pos : 0 < ∫ y, g y ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ε₀ ≤ radialPoissonRobin m lam g x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hω : 0 < volume.real (ball (0 : E) 1) := TauCeti.volume_real_unitBall_pos (m + 1)
  set c_kern : ℝ := ((1 / 2 : ℝ) / (3 / 2 : ℝ) ^ m) *
    (1 / (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1)))
  have hc_pos : 0 < c_kern := by dsimp [c_kern]; positivity
  set J_half : ℝ := ∫ t in Ioo (0 : ℝ) (1 / 2), t ^ (lam - 1)
  have hJ_eq : J_half = (1 / 2 : ℝ) ^ lam / lam := by
    dsimp [J_half]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_rpow (Or.inl (by linarith : -1 < lam - 1)), sub_add_cancel,
      Real.zero_rpow hlam.ne', sub_zero]
  have hJ_pos : 0 < J_half := by rw [hJ_eq]; positivity
  set Ig := ∫ y, g y ∂(volume : Measure E).toSphere
  refine ⟨J_half * (c_kern * Ig), mul_pos hJ_pos (mul_pos hc_pos hg_pos), fun x hx ↦ ?_⟩
  have hP_ge : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      c_kern * Ig ≤ TauCeti.ballPoissonIntegral g (t • x) := fun t ht ↦ by
    have htx_half : ‖t • x‖ ≤ 1 / 2 := by
      rw [mem_closedBall_zero_iff] at hx
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le hx).trans ht.2.le
    have htx_lt : ‖t • x‖ < 1 := htx_half.trans_lt (by norm_num)
    rw [TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
    refine integral_mono (hg_int.const_mul c_kern)
      (TauCeti.integrable_ballPoissonKernel_mul hg_int) fun y ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hg_nn y)
    have hk0 : TauCeti.ballPoissonKernel (m + 1) 0 y =
        1 / (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1)) := by
      rw [TauCeti.ballPoissonKernel_def]; simp [norm_eq_of_mem_sphere y]
    have hlow := TauCeti.mul_ballPoissonKernel_zero_le_ballPoissonKernel
      (n := m + 1) htx_lt (norm_eq_of_mem_sphere y)
    rw [Nat.add_sub_cancel, hk0] at hlow
    have hfrac : (1 / 2 : ℝ) / (3 / 2 : ℝ) ^ m ≤
        (1 - ‖t • x‖) / (1 + ‖t • x‖) ^ m := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - ‖t • x‖ := by linarith
      have h2 : (1 + ‖t • x‖) ^ m ≤ (3 / 2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      exact div_le_div₀ (by linarith) h1 (by positivity) h2
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans hlow
  have hint_full : IntegrableOn (fun t : ℝ ↦
      t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)) (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x)) (Ioo 0 1) :=
      ((continuous_id.continuousOn (s := Ioo (0 : ℝ) 1)).rpow_const fun t ht ↦ Or.inl ht.1.ne').mul
        ((continuous_ballPoissonIntegral_on_ball g).comp
          (continuous_id.smul continuous_const).continuousOn
          fun t ht ↦ mem_ball_zero_iff.mpr (norm_smul_lt_one_of_mem_closedBall ht hx))
    refine ((integrableOn_rpow_Ioo_zero_one (a := lam - 1) (by linarith)).const_mul M).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_ballPoissonIntegral_le hg_int hM (norm_smul_lt_one_of_mem_closedBall ht hx))
      (Real.rpow_nonneg ht.1.le _)
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hmono_set : ∫ t in Ioo (0 : ℝ) (1 / 2),
        t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x) ≤
      radialPoissonRobin m lam g x := by
    rw [radialPoissonRobin_def]
    refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (TauCeti.ballPoissonIntegral_nonneg hg_nn (norm_smul_lt_one_of_mem_closedBall ht hx))
  have hint_half : IntegrableOn (fun t : ℝ ↦ t ^ (lam - 1)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (integrableOn_rpow_Ioo_zero_one (by linarith)).mono_set hsub
  calc J_half * (c_kern * Ig)
      = ∫ t in Ioo (0 : ℝ) (1 / 2), t ^ (lam - 1) * (c_kern * Ig) := by
          rw [integral_mul_const]
    _ ≤ ∫ t in Ioo (0 : ℝ) (1 / 2),
          t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • x) :=
        setIntegral_mono_on (hint_half.mul_const _) (hint_full.mono_set hsub) measurableSet_Ioo
          fun t ht ↦ mul_le_mul_of_nonneg_left (hP_ge t ht) (Real.rpow_nonneg ht.1.le _)
    _ ≤ radialPoissonRobin m lam g x := hmono_set

/-! ### 3. Spectral Multiplier of `radialPoissonRobin` -/

private lemma ballPoissonKernel_symm_on_sphere {m : ℕ} {t : ℝ}
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    TauCeti.ballPoissonKernel (m + 1) (t • (x : EuclideanSpace ℝ (Fin (m + 1)))) y =
      TauCeti.ballPoissonKernel (m + 1) (t • (y : EuclideanSpace ℝ (Fin (m + 1)))) x := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere y
  have hdist : ‖t • (x : EuclideanSpace ℝ (Fin (m + 1))) - y‖ =
      ‖t • (y : EuclideanSpace ℝ (Fin (m + 1))) - x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_left, real_inner_comm, hx, hy]
  simp only [TauCeti.ballPoissonKernel_def, norm_smul, hx, hy, mul_one, hdist]

private lemma integral_sphere_mul_ballPoissonIntegral_harmonic {m d : ℕ}
    {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        MvPolynomial.sphereEval P x * TauCeti.ballPoissonIntegral g (t • (x : _))
        ∂volume.toSphere =
      t ^ d * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        MvPolynomial.sphereEval P y * g y ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := (volume : Measure E).toSphere
  let Y := MvPolynomial.sphereEval P
  have hK_cont : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      TauCeti.ballPoissonKernel (m + 1) (t • (p.1 : E)) p.2) := by
    refine (TauCeti.contDiffOn_ballPoissonKernel (n := m + 1) (k := 0)).continuousOn.comp_continuous
      (((continuous_const (y := t)).smul (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p h_eq ↦ ?_
    have h1 : ‖t • (p.1 : E)‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg ht.1.le]
    have h2 : ‖(p.2 : E)‖ = 1 := norm_eq_of_mem_sphere p.2
    have h3 : ‖t • (p.1 : E)‖ = ‖(p.2 : E)‖ := congrArg norm h_eq
    linarith [ht.2]
  obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hprod_int : Integrable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      Y p.1 * (TauCeti.ballPoissonKernel (m + 1) (t • (p.1 : E)) p.2 * g p.2)) (σ.prod σ) := by
    have hbase : Integrable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        (‖Y‖ * CK) * ‖g p.2‖) (σ.prod σ) :=
      (integrable_const (‖Y‖ * CK)).mul_prod hg.norm
    have hmeas : AEStronglyMeasurable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        Y p.1 * (TauCeti.ballPoissonKernel (m + 1) (t • (p.1 : E)) p.2 * g p.2)) (σ.prod σ) :=
      (Y.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (hK_cont.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_snd))
    refine hbase.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hY_le : |Y p.1| ≤ ‖Y‖ := ContinuousMap.norm_coe_le_norm Y p.1
    have hK_le : |TauCeti.ballPoissonKernel (m + 1) (t • (p.1 : E)) p.2| ≤ CK := by
      simpa [Real.norm_eq_abs] using hCK p (mem_univ p)
    have hCK_nn : 0 ≤ CK := (abs_nonneg _).trans hK_le
    calc |Y p.1| * (|TauCeti.ballPoissonKernel (m + 1) (t • (p.1 : E)) p.2| * |g p.2|)
        = (|Y p.1| * |TauCeti.ballPoissonKernel (m + 1) (t • (p.1 : E)) p.2|) * ‖g p.2‖ := by
          rw [Real.norm_eq_abs, mul_assoc]
      _ ≤ (‖Y‖ * CK) * ‖g p.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hY_le hK_le (abs_nonneg _) (norm_nonneg Y)) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun (x y : sphere (0 : E) 1) ↦
      Y x * (TauCeti.ballPoissonKernel (m + 1) (t • (x : E)) y * g y)) hprod_int
  have hLHS_eq : ∫ x : sphere (0 : E) 1,
        Y x * TauCeti.ballPoissonIntegral g (t • (x : E)) ∂σ =
      ∫ x : sphere (0 : E) 1,
        (∫ y : sphere (0 : E) 1,
          Y x * (TauCeti.ballPoissonKernel (m + 1) (t • (x : E)) y * g y) ∂σ) ∂σ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [TauCeti.ballPoissonIntegral_def, ← integral_const_mul])
  change ∫ x : sphere (0 : E) 1, Y x * TauCeti.ballPoissonIntegral g (t • (x : E)) ∂σ = _
  rw [hLHS_eq, hswap]
  obtain ⟨hPhom, hPΔ⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  have hPeval_harm : HarmonicOnNhd (fun z : E ↦ MvPolynomial.eval z P) (ball 0 1) :=
    ((MvPolynomial.harmonicOnNhd_eval_euclidean_iff P).mpr hPΔ).mono (subset_univ _)
  have hPeval_cont : ContinuousOn (fun z : E ↦ MvPolynomial.eval z P) (closedBall 0 1) :=
    ((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap P).contDiff
      (n := 0)).continuous.continuousOn
  have hrep := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (Nat.succ_ne_zero m)
    hPeval_cont hPeval_harm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hty_mem : t • (y : E) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere y, mul_one,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hinner : ∫ x : sphere (0 : E) 1,
        Y x * (TauCeti.ballPoissonKernel (m + 1) (t • (x : E)) y * g y) ∂σ =
      g y * TauCeti.ballPoissonIntegral (fun x : sphere (0 : E) 1 ↦ MvPolynomial.eval (x : E) P)
        (t • (y : E)) := by
    rw [TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Y]
    rw [ballPoissonKernel_symm_on_sphere x y, MvPolynomial.sphereEval_apply]
    ring
  rw [hinner, ← hrep hty_mem]
  have hhom : MvPolynomial.eval (t • (y : E)) P = t ^ d * MvPolynomial.sphereEval P y := by
    rw [MvPolynomial.sphereEval_apply]
    exact hPhom.eval_smul t (fun i ↦ (y : E) i)
  dsimp only
  rw [hhom]; ring

/-- **Spectral multiplier identity for `radialPoissonRobin`**: for `0 < lam` and bounded
measurable `g : S^m → ℝ`, each degree-`d` spherical harmonic coefficient of `(T_lam g)|_{S^m}` is
`(d + lam)⁻¹` times that of `g`. -/
theorem sphereHarmonicCoeff_radialPoissonRobin {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (idx : ConformalGeometry.SphereHarmonicIdx m) :
    ((idx.1 : ℝ) + lam) *
        ConformalGeometry.sphereHarmonicCoeff m
          (ContinuousMap.toLp 2
            (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
            ⟨fun x ↦ radialPoissonRobin m lam g x,
              (continuousOn_radialPoissonRobin hlam
                ((MemLp.of_bound hg_meas M
                  (ae_of_all _ fun y ↦ by
                    simpa [Real.norm_eq_abs] using hM y)).integrable one_le_two)
                hM).comp_continuous continuous_subtype_val
                fun x ↦ sphere_subset_closedBall x.2⟩) idx =
      ConformalGeometry.sphereHarmonicCoeff m
        ((MemLp.of_bound hg_meas M
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)).toLp g) idx := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let hg2 : MemLp g 2 σ := MemLp.of_bound hg_meas M
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
  have hg_int : Integrable g σ := hg2.integrable one_le_two
  let Tg_cont : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ℝ) :=
    ⟨fun x ↦ radialPoissonRobin m lam g x,
      (continuousOn_radialPoissonRobin hlam hg_int hM).comp_continuous
        continuous_subtype_val fun x ↦ sphere_subset_closedBall x.2⟩
  obtain ⟨Y, hY_mem, hY_lp⟩ :=
    MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY_mem
  let Y := MvPolynomial.sphereEval P
  have hcoeff_Tg : ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2 σ ℝ Tg_cont) idx =
      ∫ x, Y x * radialPoissonRobin m lam g x ∂σ := by
    rw [ConformalGeometry.sphereHarmonicCoeff_eq_inner, ← hY_lp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Y.coeFn_toLp (p := 2) (𝕜 := ℝ) σ,
      Tg_cont.coeFn_toLp (p := 2) (𝕜 := ℝ) σ] with x hx1 hx2
    change ⟪(ContinuousMap.toLp 2 σ ℝ Y) x, (ContinuousMap.toLp 2 σ ℝ Tg_cont) x⟫_ℝ = _
    rw [hx1, hx2]; simp [Tg_cont, mul_comm]
  have hcoeff_g : ConformalGeometry.sphereHarmonicCoeff m (hg2.toLp g) idx =
      ∫ y, Y y * g y ∂σ := by
    rw [ConformalGeometry.sphereHarmonicCoeff_eq_inner, ← hY_lp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Y.coeFn_toLp (p := 2) (𝕜 := ℝ) σ, hg2.coeFn_toLp] with y hy1 hy2
    change ⟪(ContinuousMap.toLp 2 σ ℝ Y) y, (hg2.toLp g) y⟫_ℝ = _
    rw [hy1, hy2]; simp [mul_comm]
  change ((idx.1 : ℝ) + lam) *
      ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2 σ ℝ Tg_cont) idx =
    ConformalGeometry.sphereHarmonicCoeff m (hg2.toLp g) idx
  rw [hcoeff_Tg, hcoeff_g]
  let μ_t := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by simp⟩)
  have hprod : Integrable (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      Y q.2 * (q.1 ^ (lam - 1) * TauCeti.ballPoissonIntegral g (q.1 • (q.2 : _))))
      (μ_t.prod σ) := by
    have hcont_on : ContinuousOn (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        Y q.2 * (q.1 ^ (lam - 1) * TauCeti.ballPoissonIntegral g (q.1 • (q.2 : _))))
        (Ioo (0 : ℝ) 1 ×ˢ univ) := by
      refine (Y.continuous.comp continuous_snd).continuousOn.mul
        (((continuous_fst.continuousOn (s := Ioo (0 : ℝ) 1 ×ˢ univ)).rpow_const
          fun q hq ↦ Or.inl hq.1.1.ne').mul ?_)
      refine (continuous_ballPoissonIntegral_on_ball g).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun q hq ↦ mem_ball_zero_iff.mpr
          (norm_smul_lt_one_of_mem_closedBall hq.1 (sphere_subset_closedBall q.2.2))
    have hmeas : AEStronglyMeasurable (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        Y q.2 * (q.1 ^ (lam - 1) * TauCeti.ballPoissonIntegral g (q.1 • (q.2 : _))))
        (μ_t.prod σ) := by
      rw [show μ_t.prod σ = (volume.prod σ).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) by
        dsimp [μ_t]; rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact hcont_on.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    have hrpow_t : Integrable (fun t : ℝ ↦ ‖Y‖ * M * t ^ (lam - 1)) μ_t :=
      (integrableOn_rpow_Ioo_zero_one (a := lam - 1) (by linarith)).const_mul (‖Y‖ * M)
    have hdom : Integrable (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (‖Y‖ * M * q.1 ^ (lam - 1)) * (1 : ℝ)) (μ_t.prod σ) :=
      hrpow_t.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hmeas ?_
    have hae_prod : ∀ᵐ q ∂μ_t.prod σ, q.1 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ_t) (ν := σ)).ae
        (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae_prod] with q hq
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq.1 _)]
    have hY_le : |Y q.2| ≤ ‖Y‖ := ContinuousMap.norm_coe_le_norm Y q.2
    have hP_le : |TauCeti.ballPoissonIntegral g (q.1 • (q.2 : _))| ≤ M :=
      abs_ballPoissonIntegral_le hg_int hM
        (norm_smul_lt_one_of_mem_closedBall hq (sphere_subset_closedBall q.2.2))
    calc |Y q.2| * (q.1 ^ (lam - 1) * |TauCeti.ballPoissonIntegral g (q.1 • (q.2 : _))|)
        = (|Y q.2| * |TauCeti.ballPoissonIntegral g (q.1 • (q.2 : _))|) * q.1 ^ (lam - 1) := by
          ring
      _ ≤ (‖Y‖ * M) * q.1 ^ (lam - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hY_le hP_le (abs_nonneg _) (norm_nonneg Y))
            (Real.rpow_nonneg hq.1.le _)
  have hswap := (MeasureTheory.integral_integral_swap
    (f := fun t x ↦ Y x * (t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : _))))
    hprod).symm
  have hint_eq : ∫ x, Y x * radialPoissonRobin m lam g x ∂σ =
      ∫ x, (∫ t in Ioo (0 : ℝ) 1,
        Y x * (t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : _)))) ∂σ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [radialPoissonRobin_def, ← integral_const_mul])
  change ((idx.1 : ℝ) + lam) * ∫ x, Y x * radialPoissonRobin m lam g x ∂σ = _
  rw [hint_eq, hswap]
  have hcongr : ∫ t in Ioo (0 : ℝ) 1,
        (∫ x, Y x * (t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : _))) ∂σ) =
      (∫ t in Ioo (0 : ℝ) 1, t ^ (lam + (idx.1 : ℝ) - 1)) * ∫ y, Y y * g y ∂σ := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpull : (fun x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        Y x * (t ^ (lam - 1) * TauCeti.ballPoissonIntegral g (t • (x : _)))) =
        fun x ↦ t ^ (lam - 1) * (Y x * TauCeti.ballPoissonIntegral g (t • (x : _))) :=
      funext fun x ↦ by ring
    rw [hpull, integral_const_mul, integral_sphere_mul_ballPoissonIntegral_harmonic hP hg_int ht]
    have hexp : t ^ (lam - 1) * t ^ idx.1 = t ^ (lam + (idx.1 : ℝ) - 1) := by
      rw [← Real.rpow_natCast t idx.1, ← Real.rpow_add ht.1]
      congr 1; ring
    rw [← mul_assoc, hexp]
  rw [hcongr, setIntegral_rpow_Ioo_zero_one (by linarith [Nat.cast_nonneg (α := ℝ) idx.1])]
  have hpos_dl : 0 < (idx.1 : ℝ) + lam := by linarith [Nat.cast_nonneg (α := ℝ) idx.1]
  have hsub_add : lam + (idx.1 : ℝ) - 1 + 1 = (idx.1 : ℝ) + lam := by ring
  rw [hsub_add, ← mul_assoc, mul_one_div_cancel hpos_dl.ne', one_mul]

/-! ### 4. Harmonic Green Pairing and Continuous Positive Fixed Point -/

private def unitBallSplitOpenR (m : ℕ) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1 - 1)))) :=
  ⟨(TauCeti.PDE.euclideanSplitEquiv (Nat.succ_pos m)) '' (PaperLib.Sobolev.unitBallOpen m : Set _),
    (TauCeti.PDE.euclideanSplitEquiv (Nat.succ_pos m)).toHomeomorph.isOpenMap _
      (PaperLib.Sobolev.unitBallOpen m).isOpen⟩

private lemma preimage_unitBallSplitOpenR (m : ℕ) :
    (PaperLib.Sobolev.unitBallOpen m : Set _) =
      (TauCeti.PDE.euclideanSplitEquiv (Nat.succ_pos m)).toAffineIsometryEquiv ⁻¹'
        (unitBallSplitOpenR m : Set _) := by
  ext x; simp [unitBallSplitOpenR]

private def unitBallPullBackLR (m : ℕ) :
    W1p volume (unitBallSplitOpenR m) 2 →L[ℝ] W1p volume (PaperLib.Sobolev.unitBallOpen m) 2 :=
  W1p.compAffineIsometryEquivL (p := 2)
    (TauCeti.PDE.euclideanSplitEquiv (Nat.succ_pos m)).toAffineIsometryEquiv
    (preimage_unitBallSplitOpenR m)

private lemma surjective_unitBallPullBackLR (m : ℕ) :
    Function.Surjective (unitBallPullBackLR m) := fun u ↦ by
  let hm0 := Nat.succ_pos m
  let e := (TauCeti.PDE.euclideanSplitEquiv hm0).toAffineIsometryEquiv
  let Ω := PaperLib.Sobolev.unitBallOpen m
  let Ω' := unitBallSplitOpenR m
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set _) :=
    (TauCeti.PDE.euclideanSplitEquiv hm0).toEquiv.image_eq_preimage_symm _
  refine ⟨W1p.compAffineIsometryEquivL (p := 2) e.symm hpre u, ?_⟩
  apply W1p.ext_value; apply Lp.ext
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) :=
    (preimage_unitBallSplitOpenR m) ▸
      (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hm0).restrict_preimage
        Ω'.isOpen.measurableSet
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e (preimage_unitBallSplitOpenR m)
      (W1p.compAffineIsometryEquivL (p := 2) e.symm hpre u),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_compAffineIsometryEquivL_ae e.symm hpre u)] with x hx1 hx2
  simpa [unitBallPullBackLR, Function.comp_apply, e.symm_apply_apply] using hx1.trans hx2

private lemma denseRange_pullBack_testFunction_unitBallR (m : ℕ) :
    DenseRange (fun ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1 - 1))))), ℝ) ↦
      unitBallPullBackLR m
        ((W1p.restrictL (le_top : unitBallSplitOpenR m ≤ ⊤))
          (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) := by
  have hLD := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image
    (PaperLib.Sobolev.isBoundedLipschitzDomain_unitBall m) (Nat.succ_pos m)
  have hd_split : DenseRange (fun ψ : 𝓓((⊤ : Opens _), ℝ) ↦
      (W1p.restrictL (le_top : unitBallSplitOpenR m ≤ ⊤)) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) :=
    W1p.denseRange_restrictL_ofTestFunctionₗ_top ENNReal.ofNat_ne_top
      hLD.choose_spec.1 hLD.choose_spec.2
  exact (surjective_unitBallPullBackLR m).denseRange.comp hd_split (unitBallPullBackLR m).continuous

private lemma integral_inner_gradient_ball_eq_sphere_of_harmonic (m : ℕ)
    {φ V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 2 V)
    (hΔ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ V x = 0) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ⟪∇ φ z, ∇ V z⟫_ℝ ∂volume =
      ∫ z in sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, φ z * ⟪∇ V z, z⟫_ℝ ∂μHE[m] := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  let u_M : TauCeti.Manifold.FlatClosedBall m → ℝ := φ ∘ TauCeti.Manifold.flatClosedBallVal m
  let v_M : TauCeti.Manifold.FlatClosedBall m → ℝ := V ∘ TauCeti.Manifold.flatClosedBallVal m
  have hu_M : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 u_M :=
    TauCeti.Manifold.contMDiff_comp_flatClosedBallVal hφ
  have hv_M : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 2 v_M :=
    TauCeti.Manifold.contMDiff_comp_flatClosedBallVal hV
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami_add_inner_mgradient_eq_boundary
    hu_M hv_M
  have hlap0 : ∀ x : TauCeti.Manifold.FlatClosedBall m,
      TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) v_M x = 0 := fun x ↦ by
    rw [TauCeti.Manifold.laplaceBeltrami_comp_flatClosedBallVal hV.contDiffAt]
    exact hΔ _ (mem_closedBall_zero_iff.mpr (TauCeti.Manifold.norm_flatClosedBallVal_le m x))
  have hiso := TauCeti.Manifold.isLocalRiemannianIsometry_flatClosedBallVal m
  have hint_eq : ∀ x : TauCeti.Manifold.FlatClosedBall m,
      u_M x * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) v_M x +
        inner ℝ (TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) u_M x)
          (TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) v_M x) =
      ⟪∇ φ (TauCeti.Manifold.flatClosedBallVal m x),
        ∇ V (TauCeti.Manifold.flatClosedBallVal m x)⟫_ℝ := fun x ↦ by
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    rw [hlap0 x, mul_zero, zero_add, ← hiso.inner_mfderiv x,
      hiso.mfderiv_mgradient_comp (hφ.contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero),
      hiso.mfderiv_mgradient_comp (hV1.contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      TauCeti.Manifold.mgradient_eq_gradient, TauCeti.Manifold.mgradient_eq_gradient]
    rfl
  have hbd_eq : ∀ y : ↥((𝓡∂ (m + 1)).boundary (TauCeti.Manifold.FlatClosedBall m)),
      u_M y.1 * inner ℝ (TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) v_M y.1)
        (TauCeti.Manifold.unitOutwardNormal y.2) =
      φ (TauCeti.Manifold.flatClosedBallVal m y.1) *
        ⟪∇ V (TauCeti.Manifold.flatClosedBallVal m y.1),
          TauCeti.Manifold.flatClosedBallVal m y.1⟫_ℝ := fun y ↦ by
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    congr 1
    rw [← hiso.inner_mfderiv y.1,
      hiso.mfderiv_mgradient_comp (hV1.contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      TauCeti.Manifold.mgradient_eq_gradient,
      PaperLib.Geometry.Riemannian.mfderiv_flatClosedBallVal_unitOutwardNormal y.2]
    rfl
  have hvol_eq : @TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (m + 1))
      (TauCeti.Manifold.FlatClosedBall m) _ _ _ _ _ _ _
      (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (m + 1)) (n := ∞)) =
      TauCeti.riemannianVolume (𝓡∂ (m + 1)) (TauCeti.Manifold.FlatClosedBall m) := by
    congr 1
  rw [hvol_eq, integral_congr_ae (Eventually.of_forall hint_eq),
    TauCeti.Manifold.integral_comp_flatClosedBallVal m (fun z ↦ ⟪∇ φ z, ∇ V z⟫_ℝ),
    integral_congr_ae (Eventually.of_forall hbd_eq),
    TauCeti.Manifold.integral_boundary_flatClosedBall_eq_setIntegral_sphere m
      (fun z ↦ φ z * ⟪∇ V z, z⟫_ℝ)] at hgreen
  exact hgreen

/-- **Harmonic Green pairing on `W^{1,2}(unitBallOpen m)`**: every `V ∈ C^2(ℝ^{m+1})` satisfying
`Δ V = 0` on `closedBall 0 1` restricts to `V_W ∈ W^{1,2}(unitBallOpen m)` with trace `V` and
`⟪W1p.gradient w, W1p.gradient V_W⟫_ℝ = ∫_{∂B} (ballTraceL2 m w y) * ⟪∇ V y, y⟫_ℝ dσ_∂` for all
`w ∈ W^{1,2}(unitBallOpen m)`. -/
theorem exists_w1p_and_inner_gradient_eq_boundary_of_harmonic (m : ℕ)
    {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hV : ContDiff ℝ 2 V)
    (hΔ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ V x = 0) :
    ∃ V_W : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
      W1p.value V_W =ᵐ[volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set _)] V ∧
      W1p.gradient V_W =ᵐ[volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set _)] ∇ V ∧
      (⇑(PaperLib.Sobolev.ballTraceL2 m V_W) =ᵐ[PaperLib.Sobolev.ballSurfMeas m] V) ∧
      ∀ w : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
        ⟪W1p.gradient w, W1p.gradient V_W⟫_ℝ =
          ∫ y, PaperLib.Sobolev.ballTraceL2 m w y * ⟪∇ V y, y⟫_ℝ
            ∂PaperLib.Sobolev.ballSurfMeas m := by
  have _ := PaperLib.Sobolev.isFiniteMeasure_ballSurfMeas m
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  refine Exists.elim (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := PaperLib.Sobolev.unitBallOpen m) (p := 2) isOpen_univ
    hV1.contDiffOn (isCompact_closedBall (0 : E) 1)
    (by rw [PaperLib.Sobolev.coe_unitBallOpen]; exact ball_subset_closedBall)
    (subset_univ _)) fun V_W hVW_pair ↦ ?_
  have hval := hVW_pair.1
  have hgrad := hVW_pair.2
  have htr_VW : ⇑(PaperLib.Sobolev.ballTraceL2 m V_W) =ᵐ[PaperLib.Sobolev.ballSurfMeas m] V :=
    PaperLib.Sobolev.ballTraceL2_ae_eq_of_continuousOn hV1.continuous.continuousOn hval
  refine ⟨V_W, hval, hgrad, htr_VW, ?_⟩
  let g_bd : E → ℝ := fun y ↦ ⟪∇ V y, y⟫_ℝ
  have hg_cont : Continuous g_bd :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hV1.continuous_fderiv one_ne_zero)).inner continuous_id
  obtain ⟨Mg, hMg⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_memLp : MemLp g_bd 2 (PaperLib.Sobolev.ballSurfMeas m) := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable Mg ?_
    rw [ae_ballSurfMeas_iff_toSphere]
    exact ae_of_all _ fun z ↦ hMg z z.2
  let L₁ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2 → ℝ :=
    fun w ↦ ⟪W1p.gradient w, W1p.gradient V_W⟫_ℝ
  let L₂ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2 → ℝ :=
    fun w ↦ ⟪PaperLib.Sobolev.ballTraceL2 m w, hg_memLp.toLp g_bd⟫_ℝ
  have hL₁_cont : Continuous L₁ :=
    ((innerSL ℝ (W1p.gradient V_W)).comp
      (W1p.gradientL (mu := volume) (Omega := PaperLib.Sobolev.unitBallOpen m) (p := 2))
      |>.continuous).congr fun w ↦ by
        dsimp [L₁]; rw [W1p.gradientL_apply]; exact real_inner_comm _ _
  have hL₂_cont : Continuous L₂ :=
    ((innerSL ℝ (hg_memLp.toLp g_bd)).comp (PaperLib.Sobolev.ballTraceL2 m)
      |>.continuous).congr fun w ↦ by dsimp [L₂]; exact real_inner_comm _ _
  have heq : L₁ = L₂ := by
    refine (denseRange_pullBack_testFunction_unitBallR m).equalizer hL₁_cont hL₂_cont
      (funext fun ψ ↦ ?_)
    let hm0 := Nat.succ_pos m
    let e := (TauCeti.PDE.euclideanSplitEquiv hm0).toAffineIsometryEquiv
    let φ : E → ℝ := ψ ∘ (TauCeti.PDE.euclideanSplitEquiv hm0)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      ψ.contDiff.comp (TauCeti.PDE.euclideanSplitEquiv hm0).contDiff
    let wφ := unitBallPullBackLR m
      ((W1p.restrictL (le_top : unitBallSplitOpenR m ≤ ⊤))
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
    have hmp : MeasurePreserving e
        (volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set E))
        (volume.restrict (unitBallSplitOpenR m : Set _)) :=
      (preimage_unitBallSplitOpenR m) ▸
        (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hm0).restrict_preimage
          (unitBallSplitOpenR m).isOpen.measurableSet
    have hw_val : ⇑(W1p.value wφ) =ᵐ[volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set E)] φ :=
      by
        filter_upwards [W1p.value_compAffineIsometryEquivL_ae (p := 2) e
            (preimage_unitBallSplitOpenR m)
            ((W1p.restrictL (le_top : unitBallSplitOpenR m ≤ ⊤))
              (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)),
          hmp.quasiMeasurePreserving.ae_eq_comp
            (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) le_top ψ)] with x hx1 hx2
        exact hx1.trans hx2
    have hw_grad : ⇑(W1p.gradient wφ) =ᵐ[volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set E)]
        ∇ φ :=
      W1p.gradient_ae_eq_of_contDiffOn wφ (hφ_cd.of_le (by simp)).contDiffOn hw_val
    have hw_tr : ⇑(PaperLib.Sobolev.ballTraceL2 m wφ) =ᵐ[PaperLib.Sobolev.ballSurfMeas m] φ :=
      PaperLib.Sobolev.ballTraceL2_ae_eq_of_continuousOn hφ_cd.continuous.continuousOn hw_val
    have hLHS : L₁ wφ = ∫ z in ball (0 : E) 1, ⟪∇ φ z, ∇ V z⟫_ℝ ∂volume := by
      refine (L2.inner_def (W1p.gradient wφ) (W1p.gradient V_W)).trans ?_
      have h0 : ∫ z, ⟪W1p.gradient wφ z, W1p.gradient V_W z⟫_ℝ
            ∂volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set E) =
          ∫ z, ⟪∇ φ z, ∇ V z⟫_ℝ
            ∂volume.restrict (PaperLib.Sobolev.unitBallOpen m : Set E) := by
        refine integral_congr_ae ?_
        filter_upwards [hw_grad, hgrad] with z hz1 hz2
        exact congrArg₂ (⟪·, ·⟫_ℝ) hz1 hz2
      rw [h0, PaperLib.Sobolev.coe_unitBallOpen]
    have hRHS : L₂ wφ = ∫ z in sphere (0 : E) 1, φ z * ⟪∇ V z, z⟫_ℝ ∂μHE[m] := by
      refine (L2.inner_def (PaperLib.Sobolev.ballTraceL2 m wφ) (hg_memLp.toLp g_bd)).trans ?_
      have h0 : ∫ y, ⟪PaperLib.Sobolev.ballTraceL2 m wφ y, (hg_memLp.toLp g_bd) y⟫_ℝ
            ∂PaperLib.Sobolev.ballSurfMeas m =
          ∫ y, φ y * ⟪∇ V y, y⟫_ℝ ∂PaperLib.Sobolev.ballSurfMeas m := by
        refine integral_congr_ae ?_
        filter_upwards [hw_tr, hg_memLp.coeFn_toLp] with y hy1 hy2
        exact (congrArg₂ (⟪·, ·⟫_ℝ) hy1 hy2).trans (mul_comm _ _)
      rw [h0, PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere]
    exact hLHS.trans ((integral_inner_gradient_ball_eq_sphere_of_harmonic m
      (hφ_cd.of_le (by simp)) hV hΔ).trans hRHS.symm)
  intro w
  have hw_eq := congrFun heq w
  exact hw_eq.trans ((L2.inner_def (PaperLib.Sobolev.ballTraceL2 m w)
    (hg_memLp.toLp g_bd)).trans (integral_congr_ae (hg_memLp.coeFn_toLp.mono fun y hy ↦
      (congrArg (⟪PaperLib.Sobolev.ballTraceL2 m w y, ·⟫_ℝ) hy).trans (mul_comm _ _))))

/-- **Continuous positive Robin fixed point on `S^m`**: if `u₁ ∈ W^{1,2}(unitBallOpen m)` has
essentially bounded nonnegative boundary trace `f = ballTraceL2 m u₁` (`0 ≤ f ≤ K_star` a.e.) with
`0 < ∫ f^{q+1}` and `ballRobinForm m lam u₁ φ = ∫ f^q (ballTraceL2 m φ)` for all `φ`, then there
exist `v : S^m → ℝ` continuous and `ε₀ > 0` with `ε₀ ≤ v`, `v z = radialPoissonRobin m lam (v^q) z`
for all `z : S^m`, and `f =ᵐ[ballSurfMeas m] radialPoissonRobin m lam (v^q)`. -/
theorem exists_continuous_pos_fixedPoint_of_weak_robin {m : ℕ} {q lam : ℝ}
    (hq1 : 1 < q) (hlam : 0 < lam)
    {u₁ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2} {K_star : ℝ} (hK_pos : 0 < K_star)
    (hf_nn : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, 0 ≤ PaperLib.Sobolev.ballTraceL2 m u₁ y)
    (hf_le : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, PaperLib.Sobolev.ballTraceL2 m u₁ y ≤ K_star)
    (hf_pos : 0 < ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ (q + 1)
      ∂PaperLib.Sobolev.ballSurfMeas m)
    (hel : ∀ φ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
      PaperLib.Sobolev.ballRobinForm m lam u₁ φ =
        ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ q *
          (PaperLib.Sobolev.ballTraceL2 m φ y) ∂PaperLib.Sobolev.ballSurfMeas m) :
    ∃ (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) (ε₀ : ℝ),
      0 < ε₀ ∧ Continuous v ∧ (∀ z, ε₀ ≤ v z) ∧
      (∀ z, v z ≤ K_star ^ q / lam) ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        v z = radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z) ∧
      (∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m,
        PaperLib.Sobolev.ballTraceL2 m u₁ y =
          radialPoissonRobin m lam (fun y ↦ (v y) ^ q) y) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := (volume : Measure E).toSphere
  let f_raw : E → ℝ := ⇑(PaperLib.Sobolev.ballTraceL2 m u₁)
  let f_cl : sphere (0 : E) 1 → ℝ := fun z ↦ min (max (f_raw z) 0) K_star
  have hf_ae_sph : (fun z : sphere (0 : E) 1 ↦ f_raw z) =ᵐ[σ] f_cl := by
    have h1 := (ae_ballSurfMeas_iff_toSphere m).mp hf_nn
    have h2 := (ae_ballSurfMeas_iff_toSphere m).mp hf_le
    filter_upwards [h1, h2] with z hz1 hz2
    dsimp [f_cl]
    rw [max_eq_left hz1, min_eq_left hz2]
  have hf_raw_mem2 : MemLp (fun z : sphere (0 : E) 1 ↦ f_raw z) 2 σ :=
    (memLp_toSphere_comp_coe_iff m).mpr (Lp.memLp (PaperLib.Sobolev.ballTraceL2 m u₁))
  have hf_cl_meas : AEStronglyMeasurable f_cl σ :=
    ((continuous_id.max continuous_const).min continuous_const).comp_aestronglyMeasurable
      hf_raw_mem2.aestronglyMeasurable
  let g₀ : sphere (0 : E) 1 → ℝ := fun z ↦ (f_cl z) ^ q
  have hg₀_nn : ∀ z, 0 ≤ g₀ z := fun z ↦ Real.rpow_nonneg (le_min (le_max_right _ _) hK_pos.le) _
  have hg₀_le : ∀ z, |g₀ z| ≤ K_star ^ q := fun z ↦ by
    rw [abs_of_nonneg (hg₀_nn z)]
    exact Real.rpow_le_rpow (le_min (le_max_right _ _) hK_pos.le) (min_le_right _ _)
      (zero_lt_one.trans hq1).le
  have hg₀_meas : AEStronglyMeasurable g₀ σ :=
    (hf_cl_meas.aemeasurable.pow_const q).aestronglyMeasurable
  have hg₀_mem2 : MemLp g₀ 2 σ := MemLp.of_bound hg₀_meas (K_star ^ q)
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hg₀_le z)
  have hg₀_int : Integrable g₀ σ := hg₀_mem2.integrable one_le_two
  have hg₀_pos : 0 < ∫ z, g₀ z ∂σ := by
    have hp1_int : 0 < ∫ z : sphere (0 : E) 1, (f_cl z) ^ (q + 1) ∂σ := by
      have heq_p1 : ∫ y, (f_raw y) ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m =
          ∫ z : sphere (0 : E) 1, (f_cl z) ^ (q + 1) ∂σ := by
        rw [integral_ballSurfMeas_eq_toSphere m (fun y ↦ (f_raw y) ^ (q + 1))]
        exact integral_congr_ae (hf_ae_sph.mono fun z hz ↦ congrArg (· ^ (q + 1)) hz)
      rwa [← heq_p1]
    have hle_mul : ∫ z, (f_cl z) ^ (q + 1) ∂σ ≤ K_star * ∫ z, g₀ z ∂σ := by
      rw [← integral_const_mul]
      have hf_cl_p1 : Integrable (fun z ↦ (f_cl z) ^ (q + 1)) σ :=
        (MemLp.of_bound (hf_cl_meas.aemeasurable.pow_const (q + 1)).aestronglyMeasurable
          (K_star ^ (q + 1)) (ae_of_all _ fun z ↦ by
            have h0 : 0 ≤ f_cl z := le_min (le_max_right _ _) hK_pos.le
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
            exact Real.rpow_le_rpow h0 (min_le_right _ _)
              (by linarith))).integrable one_le_two
      refine integral_mono hf_cl_p1 (hg₀_int.const_mul K_star) fun z ↦ ?_
      have h0 : 0 ≤ f_cl z := le_min (le_max_right _ _) hK_pos.le
      have hsplit : (f_cl z) ^ (q + 1) = f_cl z * g₀ z := by
        dsimp [g₀]
        rw [add_comm q 1, Real.rpow_one_add' h0 (by linarith)]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hg₀_nn z)
    have hprod_pos : 0 < K_star * ∫ z, g₀ z ∂σ := hp1_int.trans_le hle_mul
    exact (mul_pos_iff_of_pos_left hK_pos).mp hprod_pos
  refine Exists.elim
    (exists_pos_lower_bound_radialPoissonRobin hlam hg₀_int hg₀_nn hg₀_le hg₀_pos)
    fun ε₀ hε₀_pair ↦ ?_
  have hε₀_pos := hε₀_pair.1
  have hε₀_le := hε₀_pair.2
  let v_cont : C(sphere (0 : E) 1, ℝ) :=
    ⟨fun z ↦ radialPoissonRobin m lam g₀ z,
      (continuousOn_radialPoissonRobin hlam hg₀_int hg₀_le).comp_continuous
        continuous_subtype_val fun z ↦ sphere_subset_closedBall z.2⟩
  let v : sphere (0 : E) 1 → ℝ := v_cont
  have hf_cl_mem2 : MemLp f_cl 2 σ := hf_raw_mem2.ae_eq hf_ae_sph
  have hspec_f : ∀ idx : ConformalGeometry.SphereHarmonicIdx m,
      ((idx.1 : ℝ) + lam) * ConformalGeometry.sphereHarmonicCoeff m (hf_cl_mem2.toLp f_cl) idx =
        ConformalGeometry.sphereHarmonicCoeff m (hg₀_mem2.toLp g₀) idx := fun idx ↦ by
    refine Exists.elim
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx)
      fun Y hY_pair ↦ ?_
    have hY_mem := hY_pair.1
    have hY_lp := hY_pair.2
    refine Exists.elim (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY_mem)
      fun P hP_pair ↦ ?_
    have hP := hP_pair.1
    have hPY_eq := hP_pair.2
    have hP_iff := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
    have hPhom := hP_iff.1
    have hPΔ := hP_iff.2
    let VP : E → ℝ := fun x ↦ MvPolynomial.eval x P
    have hVP_cd : ContDiff ℝ 2 VP :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap P).contDiff
    have hVP_lap : ∀ x ∈ closedBall (0 : E) 1, Δ VP x = 0 := fun x _ ↦ by
      change Δ (fun z : E ↦ MvPolynomial.eval z P) x = 0
      rw [congrFun (MvPolynomial.laplacian_eval_euclidean P) x, hPΔ, map_zero]
    refine Exists.elim (exists_w1p_and_inner_gradient_eq_boundary_of_harmonic m hVP_cd hVP_lap)
      fun P_W hPW_rest ↦ ?_
    have htr_PW := hPW_rest.2.2.1
    have hgreen_PW := hPW_rest.2.2.2
    have heuler : ∀ z : sphere (0 : E) 1, ⟪∇ VP z, (z : E)⟫_ℝ = (idx.1 : ℝ) * VP z := fun z ↦ by
      rw [inner_gradient_left]
      refine TauCeti.fderiv_apply_self_of_homogeneous
        (hVP_cd.differentiable (by norm_num) (z : E)) fun t _ ↦ ?_
      exact hPhom.eval_smul t (fun i ↦ (z : E) i)
    have hel_P := hel P_W
    have hbd_l2 : ⟪PaperLib.Sobolev.ballTraceL2 m u₁, PaperLib.Sobolev.ballTraceL2 m P_W⟫_ℝ =
        ∫ z : sphere (0 : E) 1, f_cl z * MvPolynomial.sphereEval P z ∂σ := by
      refine (L2.inner_def (PaperLib.Sobolev.ballTraceL2 m u₁)
        (PaperLib.Sobolev.ballTraceL2 m P_W)).trans ?_
      have h0 : ∫ y, ⟪PaperLib.Sobolev.ballTraceL2 m u₁ y,
            PaperLib.Sobolev.ballTraceL2 m P_W y⟫_ℝ ∂PaperLib.Sobolev.ballSurfMeas m =
          ∫ y, f_raw y * VP y ∂PaperLib.Sobolev.ballSurfMeas m :=
        integral_congr_ae (htr_PW.mono fun y hy ↦
          (congrArg (⟪f_raw y, ·⟫_ℝ) hy).trans (mul_comm _ _))
      rw [h0, integral_ballSurfMeas_eq_toSphere]
      exact integral_congr_ae (hf_ae_sph.mono fun z hz ↦ by
        have hz' : f_raw z = f_cl z := hz
        dsimp [VP]; rw [hz', MvPolynomial.sphereEval_apply])
    have hgrad_sph : ∫ y, PaperLib.Sobolev.ballTraceL2 m u₁ y * ⟪∇ VP y, y⟫_ℝ
          ∂PaperLib.Sobolev.ballSurfMeas m =
        (idx.1 : ℝ) * ∫ z : sphere (0 : E) 1, f_cl z * MvPolynomial.sphereEval P z ∂σ := by
      rw [integral_ballSurfMeas_eq_toSphere, ← integral_const_mul]
      refine integral_congr_ae (hf_ae_sph.mono fun z hz ↦ ?_)
      have hz' : f_raw z = f_cl z := hz
      change f_raw z * ⟪∇ VP z, (z : E)⟫_ℝ = (idx.1 : ℝ) * (f_cl z * MvPolynomial.sphereEval P z)
      rw [hz', heuler z, MvPolynomial.sphereEval_apply]; ring
    have hrhs_sph : ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ q *
          PaperLib.Sobolev.ballTraceL2 m P_W y ∂PaperLib.Sobolev.ballSurfMeas m =
        ∫ z : sphere (0 : E) 1, g₀ z * MvPolynomial.sphereEval P z ∂σ := by
      have h0 : ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ q *
            PaperLib.Sobolev.ballTraceL2 m P_W y ∂PaperLib.Sobolev.ballSurfMeas m =
          ∫ y, (f_raw y) ^ q * VP y ∂PaperLib.Sobolev.ballSurfMeas m :=
        integral_congr_ae (htr_PW.mono fun y hy ↦ congrArg ((f_raw y) ^ q * ·) hy)
      rw [h0, integral_ballSurfMeas_eq_toSphere]
      exact integral_congr_ae (hf_ae_sph.mono fun z hz ↦ by
        have hz' : f_raw z = f_cl z := hz
        dsimp [g₀, VP]; rw [hz', MvPolynomial.sphereEval_apply])
    have hel_eq : ((idx.1 : ℝ) * ∫ z : sphere (0 : E) 1, f_cl z * MvPolynomial.sphereEval P z ∂σ) +
          lam * (∫ z : sphere (0 : E) 1, f_cl z * MvPolynomial.sphereEval P z ∂σ) =
        ∫ z : sphere (0 : E) 1, g₀ z * MvPolynomial.sphereEval P z ∂σ := by
      have h1 := ((PaperLib.Sobolev.ballRobinForm_apply m lam u₁ P_W).trans
        (congrArg (· + lam * ⟪PaperLib.Sobolev.ballTraceL2 m u₁,
          PaperLib.Sobolev.ballTraceL2 m P_W⟫_ℝ) (hgreen_PW u₁))).symm.trans hel_P
      exact (congrArg₂ (· + ·) hgrad_sph.symm (congrArg (lam * ·) hbd_l2.symm)).trans
        (h1.trans hrhs_sph)
    have hcf : ConformalGeometry.sphereHarmonicCoeff m (hf_cl_mem2.toLp f_cl) idx =
        ∫ z, f_cl z * MvPolynomial.sphereEval P z ∂σ := by
      rw [ConformalGeometry.sphereHarmonicCoeff_eq_inner, ← hY_lp, ← hPY_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(MvPolynomial.sphereEval P).coeFn_toLp (p := 2) (𝕜 := ℝ) σ,
        hf_cl_mem2.coeFn_toLp] with z hz1 hz2
      exact (congrArg₂ (⟪·, ·⟫_ℝ) hz1 hz2).trans (by simp only [RCLike.inner_apply, conj_trivial])
    have hcg : ConformalGeometry.sphereHarmonicCoeff m (hg₀_mem2.toLp g₀) idx =
        ∫ z, g₀ z * MvPolynomial.sphereEval P z ∂σ := by
      rw [ConformalGeometry.sphereHarmonicCoeff_eq_inner, ← hY_lp, ← hPY_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(MvPolynomial.sphereEval P).coeFn_toLp (p := 2) (𝕜 := ℝ) σ,
        hg₀_mem2.coeFn_toLp] with z hz1 hz2
      exact (congrArg₂ (⟪·, ·⟫_ℝ) hz1 hz2).trans (by simp only [RCLike.inner_apply, conj_trivial])
    rw [hcf, hcg]; linarith [hel_eq]
  have hLp_eq : ContinuousMap.toLp 2 σ ℝ v_cont = hf_cl_mem2.toLp f_cl := by
    refine ConformalGeometry.ext_sphereHarmonicCoeff fun idx ↦ ?_
    have h1 := sphereHarmonicCoeff_radialPoissonRobin hlam hg₀_meas hg₀_le idx
    have h2 := hspec_f idx
    have hpos_dl : 0 < (idx.1 : ℝ) + lam := by linarith [Nat.cast_nonneg (α := ℝ) idx.1]
    exact mul_left_cancel₀ hpos_dl.ne' (h1.trans h2.symm)
  have hv_ae_fcl : v =ᵐ[σ] f_cl := by
    have h1 := v_cont.coeFn_toLp (p := 2) (𝕜 := ℝ) σ
    rw [hLp_eq] at h1
    exact h1.symm.trans hf_cl_mem2.coeFn_toLp
  have hg₀_ae_vq : g₀ =ᵐ[σ] fun y ↦ (v y) ^ q :=
    hv_ae_fcl.symm.mono fun y hy ↦ by dsimp [g₀]; rw [hy]
  have hP_eq : ∀ z : E, TauCeti.ballPoissonIntegral g₀ z =
      TauCeti.ballPoissonIntegral (fun y ↦ (v y) ^ q) z := fun z ↦ by
    rw [TauCeti.ballPoissonIntegral_def, TauCeti.ballPoissonIntegral_def]
    exact integral_congr_ae (hg₀_ae_vq.mono fun y hy ↦
      congrArg (TauCeti.ballPoissonKernel (m + 1) z y * ·) hy)
  have hT_eq : ∀ x : E, radialPoissonRobin m lam g₀ x =
      radialPoissonRobin m lam (fun y ↦ (v y) ^ q) x := fun x ↦ by
    simp only [radialPoissonRobin, hP_eq]
  refine ⟨v, ε₀, hε₀_pos, v_cont.continuous,
    fun z ↦ hε₀_le z (sphere_subset_closedBall z.2),
    fun z ↦ (le_abs_self _).trans
      (abs_radialPoissonRobin_le hlam hg₀_int hg₀_le (sphere_subset_closedBall z.2)),
    fun z ↦ (hT_eq z), ?_⟩
  rw [ae_ballSurfMeas_iff_toSphere]
  filter_upwards [hf_ae_sph, hv_ae_fcl] with z hz1 hz2
  calc f_raw z = f_cl z := hz1
    _ = v z := hz2.symm
    _ = radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z := hT_eq z

end PaperLib.PDE

end
