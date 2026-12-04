/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.RadialGeodesicJacobi
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Sets.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Equality
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Covering.Clopen

/-!
# Obata's Spherical Rigidity Theorem

Pure-formalization in Lean under standard axioms of Obata's spherical rigidity theorem
characterizing round spheres among closed Riemannian manifolds admitting a nonconstant solution
to the Hessian eigenfunction equation `Hess u = -c u g` (`c > 0`), together with its Lichnerowicz
first-eigenvalue rigidity corollary and a concrete witness on the round unit `2`-sphere.

## Main declarations

* `Riemannian.exists_riemannianIsometry_unitSphere_of_hessian_eq_neg_inner`
  (global spherical rigidity from `Hess u = -u g` to the unit round `(d + 1)`-sphere),
* `Riemannian.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq_neg_mul_inner`
  and `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq_neg_mul`
  (global spherical rigidity from `Hess u = -c u g` and from `Δ u = -(d + 1) c u` under
  `Ric ≥ d c g`, `c > 0`),
* `Riemannian.unitTwoSphere_obataRigidity_witness`
  (concrete witness on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` for `d = 1`, `c = 1`).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  Riemannian TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold
  RealInnerProductSpace TauCeti Topology

namespace Riemannian

/-! ### 1. Spherical chart helpers and global isometry for `c = 1` -/

private theorem sphere_hasSectionalCurvatureAt_one {d : ℕ}
    (y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    (leviCivitaConnection (𝓡 (d + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection (𝓡 (d + 1))) y 1 :=
  (hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)).hasSectionalCurvatureAt y

private theorem sphere_mem_expDomain {d : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
    (v : TangentSpace (𝓡 (d + 1)) x) :
    v ∈ expDomain (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x := by
  rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private theorem contMDiff_riemannianExp_univ (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_compactSpace]; exact contMDiffOn_riemannianExp p

private theorem isConnected_ball_diff_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (Metric.ball (0 : V) δ \ {0}) := by
  set n : ℕ := Module.finrank ℝ V
  set e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ V).repr
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  set ψ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → V :=
    fun p ↦ e.symm (p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))
  have himg : ψ '' ((Ioo (0 : ℝ) δ) ×ˢ univ) = Metric.ball (0 : V) δ \ {0} := by
    ext w; simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists,
      Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, u, ⟨hr0, hrδ⟩, rfl⟩
      have hnorm : ‖ψ (r, u)‖ = r := by
        dsimp only [ψ]
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
          norm_eq_of_mem_sphere u, mul_one]
      exact ⟨by rwa [hnorm], fun h0 ↦ hr0.ne' (by rw [← hnorm, h0, norm_zero])⟩
    · rintro ⟨hwδ, hw0⟩; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine ⟨‖w‖, ⟨‖w‖⁻¹ • e w, mem_sphere_zero_iff_norm.mpr ?_⟩, ⟨hw_pos, hwδ⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos,
          LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hw_pos.ne']
      · dsimp only [ψ]; rw [smul_inv_smul₀ hw_pos.ne', LinearIsometryEquiv.symm_apply_apply]
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  rw [← himg]
  exact ((isConnected_Ioo hδ).prod isConnected_univ).image ψ hψ_cont.continuousOn

private theorem continuous_inner_mfderiv_riemannianExp (p : M) (u₁ u₂ : TangentSpace I p) :
    Continuous (fun z : TangentSpace I p ↦
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₁)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₂)) := by
  let g (w z : TangentSpace I p) : ℝ :=
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w)
  have hc (w : TangentSpace I p) : Continuous (g w) :=
    (contDiffOn_univ.mp (expDomain_eq_univ_of_compactSpace (I := I) p ▸
      contDiffOn_inner_angular_riemannianExp p w)).continuous
  have hpol : (fun z : TangentSpace I p ↦
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₁)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₂)) =
      fun z ↦ (1 / 2 : ℝ) * (g (u₁ + u₂) z - g u₁ z - g u₂ z) := by
    funext z; dsimp only [g]
    have hadd : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z (u₁ + u₂) =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₁ +
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₂ :=
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z).map_add u₁ u₂
    rw [hadd, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u₂)]
    ring
  rw [hpol]; exact continuous_const.mul (((hc (u₁ + u₂)).sub (hc u₁)).sub (hc u₂))

section SphereChart

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] {n : ℕ}
  [Fact (Module.finrank ℝ E₀ = n + 1)]

private abbrev sphereComplNeg (q₀ : sphere (0 : E₀) 1) : Opens (sphere (0 : E₀) 1) :=
  ⟨{-q₀}ᶜ, isOpen_compl_singleton⟩

private abbrev tangentBallPi (q₀ : sphere (0 : E₀) 1) : Opens (TangentSpace (𝓡 n) q₀) :=
  ⟨Metric.ball 0 Real.pi, Metric.isOpen_ball⟩

private def sphereAntipodalTangentEquiv (x : sphere (0 : E₀) 1) :
    TangentSpace (𝓡 n) (-x) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x :=
  (sphereTangentEquiv (-x)).trans ((LinearIsometryEquiv.ofEq _ _ (by
    ext y; simp [Submodule.mem_orthogonal_singleton_iff_inner_right])).trans
    (sphereTangentEquiv x).symm)

private theorem coe_mvfderiv_sphereAntipodalTangentEquiv (x : sphere (0 : E₀) 1)
    (w : TangentSpace (𝓡 n) (-x)) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E₀) 1 → E₀) x (sphereAntipodalTangentEquiv x w) =
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E₀) 1 → E₀) (-x) w := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
    mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply]
  dsimp only [sphereAntipodalTangentEquiv, LinearIsometryEquiv.trans_apply]
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private theorem inner_coe_riemannianExp_sphere (q₀ : sphere (0 : E₀) 1)
    (v : TangentSpace (𝓡 n) q₀) :
    inner ℝ (q₀ : E₀) (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v : E₀) = Real.cos ‖v‖ := by
  rw [coe_riemannianExp_sphere, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere q₀, one_pow, mul_one]

private theorem riemannianExp_sphere_ne_neg (q₀ : sphere (0 : E₀) 1)
    {v : TangentSpace (𝓡 n) q₀} (hv : ‖v‖ < Real.pi) :
    riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v ≠ -q₀ := by
  intro heq
  have hcoe := congrArg (fun x : sphere (0 : E₀) 1 ↦ inner ℝ (q₀ : E₀) (x : E₀)) heq
  rw [inner_coe_riemannianExp_sphere] at hcoe
  have hrhs : inner ℝ (q₀ : E₀) ((-q₀ : sphere (0 : E₀) 1) : E₀) = -1 := by
    change inner ℝ (q₀ : E₀) (-(q₀ : E₀)) = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q₀, one_pow]
  rw [hrhs] at hcoe
  have hlt := Real.strictAntiOn_cos ⟨norm_nonneg v, hv.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hv
  rw [Real.cos_pi, hcoe] at hlt; exact lt_irrefl (-1 : ℝ) hlt

private theorem riemannianExp_sphere_injOn_ball (q₀ : sphere (0 : E₀) 1) :
    InjOn (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) (Metric.ball 0 Real.pi) := by
  intro v₁ hv₁ v₂ hv₂ heq; rw [mem_ball_zero_iff] at hv₁ hv₂
  have hnorm : ‖v₁‖ = ‖v₂‖ := Real.injOn_cos ⟨norm_nonneg v₁, hv₁.le⟩
    ⟨norm_nonneg v₂, hv₂.le⟩ (by
      rw [← inner_coe_riemannianExp_sphere q₀ v₁, ← inner_coe_riemannianExp_sphere q₀ v₂, heq])
  rcases eq_or_lt_of_le (norm_nonneg v₁) with h0 | hpos
  · rw [norm_eq_zero.mp h0.symm, norm_eq_zero.mp (hnorm.symm.trans h0.symm)]
  · have hsin : 0 < Real.sin ‖v₁‖ := Real.sin_pos_of_pos_of_lt_pi hpos hv₁
    have hcoe := congrArg Subtype.val heq
    rw [coe_riemannianExp_sphere, coe_riemannianExp_sphere, ← hnorm] at hcoe
    exact injective_mvfderiv_subtypeVal_sphere q₀
      (smul_right_injective E₀ (div_ne_zero hsin.ne' hpos.ne') (add_left_cancel hcoe))

private theorem riemannianExp_sphere_surjOn_compl_neg (q₀ : sphere (0 : E₀) 1)
    {x : sphere (0 : E₀) 1} (hx : x ≠ -q₀) :
    ∃ v ∈ Metric.ball (0 : TangentSpace (𝓡 n) q₀) Real.pi,
      riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v = x := by
  set c : ℝ := inner ℝ (q₀ : E₀) (x : E₀) with hc_def
  have hq0 : ‖(q₀ : E₀)‖ = 1 := norm_eq_of_mem_sphere q₀
  have hx1 : ‖(x : E₀)‖ = 1 := norm_eq_of_mem_sphere x
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm (q₀ : E₀) (x : E₀); rwa [hq0, hx1, mul_one] at this
  have hc_le : c ≤ 1 := (abs_le.mp hc_abs).2
  have hc_gt : -1 < c := by
    refine lt_of_le_of_ne (abs_le.mp hc_abs).1 fun hneg ↦ hx ?_
    have hnsq : ‖(x : E₀) + (q₀ : E₀)‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx1, hq0, real_inner_comm (q₀ : E₀) (x : E₀), ← hc_def, ← hneg]; ring
    exact Subtype.ext (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
  let θ : ℝ := Real.arccos c
  have hθ_lt : θ < Real.pi := by
    rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos (by linarith) hc_gt hc_le
  have hcosθ : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 hc_le
  rcases eq_or_lt_of_le (Real.arccos_nonneg c) with hθ0 | hθpos
  · refine ⟨0, by simp [Real.pi_pos], ?_⟩; rw [riemannianExp_zero]
    have hnsq : ‖(q₀ : E₀) - (x : E₀)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hq0, hx1, ← hc_def, ← hcosθ, show θ = 0 from hθ0.symm,
        Real.cos_zero]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθ_lt
    let wE : E₀ := (x : E₀) - c • (q₀ : E₀)
    have hw_orth : wE ∈ (ℝ ∙ (q₀ : E₀))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [wE, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq0,
        one_pow, mul_one, c, sub_self]
    have hw_norm : ‖wE‖ = Real.sin θ := by
      refine (sq_eq_sq₀ (norm_nonneg wE) hsin_pos.le).mp ?_
      simp only [wE, norm_sub_sq_real, hx1, norm_smul, Real.norm_eq_abs, hq0, mul_one,
        real_inner_smul_right, sq_abs, one_pow]; rw [real_inner_comm (q₀ : E₀) (x : E₀), ← hc_def]
      have hsc := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at hsc; nlinarith [sq_abs c]
    let v : TangentSpace (𝓡 n) q₀ := (sphereTangentEquiv q₀).symm
      (⟨(θ / Real.sin θ) • wE, Submodule.smul_mem _ _ hw_orth⟩ : (ℝ ∙ (q₀ : E₀))ᗮ)
    have hv_norm : ‖v‖ = θ := by
      rw [LinearIsometryEquiv.norm_map]; change ‖(θ / Real.sin θ) • wE‖ = θ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hθpos hsin_pos), hw_norm,
        div_mul_cancel₀ _ hsin_pos.ne']
    refine ⟨v, by rwa [mem_ball_zero_iff, hv_norm], Subtype.ext ?_⟩
    rw [coe_riemannianExp_sphere, hv_norm, hcosθ]
    have hdv : mvfderiv (𝓡 n) ((↑) : sphere (0 : E₀) 1 → E₀) q₀ v = (θ / Real.sin θ) • wE := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply]
      simp only [v, LinearIsometryEquiv.apply_symm_apply]
    rw [hdv, smul_smul, show (Real.sin θ / θ) * (θ / Real.sin θ) = 1 by
      field_simp [hθpos.ne', hsin_pos.ne']; exact div_self hθpos.ne', one_smul]; simp [wE]

private theorem injective_mfderiv_riemannianExp_sphere (q₀ : sphere (0 : E₀) 1)
    {v : TangentSpace (𝓡 n) q₀} (hv : ‖v‖ < Real.pi) :
    Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n)
      (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) v) := by
  have hfin : FiniteDimensional ℝ E₀ := .of_fact_finrank_eq_succ n
  have hK : ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection (𝓡 n) (sphere (0 : E₀) 1)).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓡 n))
        (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ (t • v)) 1 :=
    fun _ _ ↦ (hasConstantSectionalCurvature_sphere (E := E₀) (n := n)).hasSectionalCurvatureAt _
  have hdom : v ∈ expDomain (𝓡 n) (sphere (0 : E₀) 1) q₀ := by
    rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _
  have hsin_pos : 0 < curvatureSine (1 * ‖v‖ ^ 2) 1 := by
    rw [one_mul]; rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
    · simp [← h0]
    · rw [curvatureSine_of_pos (sq_pos_of_pos hpos), Real.sqrt_sq (norm_nonneg _), mul_one]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hv) hpos
  rw [injective_iff_map_eq_zero]; intro (w : TangentSpace (𝓡 n) q₀) hw
  have hinner := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hdom hK w w
  rw [hw, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  have h1 : ‖(ℝ ∙ v).starProjection w‖ ^ 2 = 0 := by
    have : 0 ≤ curvatureSine (1 * ‖v‖ ^ 2) 1 ^ 2 *
        ‖w - (ℝ ∙ v).starProjection w‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖(ℝ ∙ v).starProjection w‖]
  have h2 : ‖w - (ℝ ∙ v).starProjection w‖ ^ 2 = 0 := by
    rw [h1, zero_add] at hinner
    exact (mul_eq_zero.mp hinner.symm).resolve_left (pow_ne_zero 2 hsin_pos.ne')
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)) |>.trans
    (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

private def sphereExpBallDiffeomorph (q₀ : sphere (0 : E₀) 1) :
    ↥(tangentBallPi (n := n) q₀) ≃ₘ^∞⟮𝓘(ℝ, TangentSpace (𝓡 n) q₀), 𝓡 n⟯ ↥(sphereComplNeg q₀) := by
  have hfin : FiniteDimensional ℝ E₀ := .of_fact_finrank_eq_succ n
  let expS := riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀
  let f : ↥(tangentBallPi q₀) → ↥(sphereComplNeg q₀) := fun v ↦
    ⟨expS v.1, riemannianExp_sphere_ne_neg q₀ (mem_ball_zero_iff.mp v.2)⟩
  have hexp : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) ∞ expS := by
    rw [← contMDiffOn_univ,
      ← expDomain_eq_univ_of_compactSpace (I := 𝓡 n) (M := sphere (0 : E₀) 1) q₀]
    exact contMDiffOn_riemannianExp q₀
  have hf_smooth : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) ∞ f :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (sphereComplNeg q₀) f).mp
      (hexp.comp contMDiff_subtype_val)
  have hf_inv : ∀ v : ↥(tangentBallPi q₀),
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) f v).IsInvertible := by
    intro v
    have hchain := mfderiv_comp v ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hf_smooth.of_le (by simp)).mdifferentiableAt one_ne_zero)
    change mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) (expS ∘ Subtype.val) v = _ at hchain
    rw [mfderiv_comp v ((hexp.of_le (by simp)).mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)] at hchain
    have hinj_exp := injective_mfderiv_riemannianExp_sphere (n := n) q₀
      (mem_ball_zero_iff.mp v.2)
    have hsub_inj := ((isLocalDiffeomorph_subtype_val
      (I := 𝓘(ℝ, TangentSpace (𝓡 n) q₀)) (n := ∞)
      (U := tangentBallPi q₀)).isInvertible_mfderiv (x := v) (by simp)).injective
    have hinj : Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) f v) := by
      intro w₁ w₂ hw
      have h1 := DFunLike.congr_fun hchain w₁
      have h2 := DFunLike.congr_fun hchain w₂
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [hw] at h1; exact hsub_inj (hinj_exp (h1.trans h2.symm))
    have heq_dim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace (𝓡 n) q₀) v) =
        Module.finrank ℝ (TangentSpace (𝓡 n) (f v)) := by
      rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq_dim).mp hinj⟩)
        |>.toContinuousLinearEquiv, rfl⟩
  exact (isLocalDiffeomorph_of_mfderiv_eq hf_smooth (WithTop.coe_le_coe.mpr le_top) hf_inv)
    |>.diffeomorphOfBijective ⟨fun v₁ v₂ h ↦ Subtype.ext
      (riemannianExp_sphere_injOn_ball q₀ v₁.2 v₂.2 (congrArg Subtype.val h)), fun x ↦ by
      obtain ⟨v, hv, hvx⟩ := riemannianExp_sphere_surjOn_compl_neg (n := n) q₀ x.2
      exact ⟨⟨v, hv⟩, Subtype.ext hvx⟩⟩

private theorem sphereExpBallDiffeomorph_apply (q₀ : sphere (0 : E₀) 1)
    (v : ↥(tangentBallPi (n := n) q₀)) :
    sphereExpBallDiffeomorph q₀ v =
      ⟨riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v.1,
        riemannianExp_sphere_ne_neg q₀ (mem_ball_zero_iff.mp v.2)⟩ := by
  dsimp only [sphereExpBallDiffeomorph]
  exact congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) v

end SphereChart

/-! ### 2. Main Obata rigidity theorems and unit two-sphere witness -/

private def obataNorthPole (d : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  ⟨EuclideanSpace.basisFun (Fin (d + 2)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (d + 2)) ℝ).orthonormal.1 0)⟩

private def obataSphereMap (d : ℕ)
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (p₀ q₀ : M)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M :=
  fun y ↦ if hy : y = -x_N then q₀
    else riemannianExp I M p₀
      (L ((sphereExpBallDiffeomorph (n := d + 1) x_N).symm ⟨y, hy⟩).1)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem obataSphereMap_expN {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (p₀ q₀ : M)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀)
    (v : TangentSpace (𝓡 (d + 1)) x_N) (hv : ‖v‖ < Real.pi) :
    obataSphereMap d x_N p₀ q₀ L
        (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N v) =
      riemannianExp I M p₀ (L v) := by
  have hne := riemannianExp_sphere_ne_neg (n := d + 1) x_N hv
  dsimp only [obataSphereMap]; split_ifs with h
  · exact absurd h hne
  · congr 2
    have hφ : sphereExpBallDiffeomorph (n := d + 1) x_N
        ⟨v, mem_ball_zero_iff.mpr hv⟩ =
        ⟨riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N v, hne⟩ :=
      sphereExpBallDiffeomorph_apply (n := d + 1) x_N _
    rw [← hφ, (sphereExpBallDiffeomorph (n := d + 1) x_N).symm_apply_apply]

private theorem obataSphereMap_compl_contMDiffOn {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (p₀ q₀ : M)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    ContMDiffOn (𝓡 (d + 1)) I ∞ (obataSphereMap d x_N p₀ q₀ L) {-x_N}ᶜ := by
  let φ_N := sphereExpBallDiffeomorph (n := d + 1) x_N
  have hcomp : ContMDiff (𝓡 (d + 1)) I ∞
      (fun y : sphereComplNeg x_N ↦ riemannianExp I M p₀ (L (φ_N.symm y).1)) :=
    (contMDiff_riemannianExp_univ (I := I) p₀).comp
      (L.toContinuousLinearMap.contMDiff.comp (contMDiff_subtype_val.comp φ_N.symm.contMDiff))
  intro y (hy : y ≠ -x_N)
  have h1 : ContMDiffAt (𝓡 (d + 1)) I ∞
      (obataSphereMap d x_N p₀ q₀ L ∘
        (Subtype.val : sphereComplNeg x_N →
          sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)) ⟨y, hy⟩ := by
    rw [show (obataSphereMap d x_N p₀ q₀ L ∘
          (Subtype.val : sphereComplNeg x_N →
            sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)) =
        (fun y : sphereComplNeg x_N ↦
          riemannianExp I M p₀ (L (φ_N.symm y).1)) from
      funext fun z ↦ by
        dsimp only [Function.comp_apply, obataSphereMap]
        split_ifs with h
        · exact absurd h z.2
        · rfl]
    exact hcomp.contMDiffAt
  exact ((contMDiffAt_subtype_iff (f := obataSphereMap d x_N p₀ q₀ L)
    (x := (⟨y, hy⟩ : sphereComplNeg x_N))).mp h1).contMDiffWithinAt

private theorem inner_mfderiv_expM_eq_inner_mfderiv_expS {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀)
    {v : TangentSpace (𝓡 (d + 1)) x_N} (hv : ‖v‖ < Real.pi)
    (u₁ u₂ : TangentSpace (𝓡 (d + 1)) x_N) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (L v) (L u₁))
        (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (L v) (L u₂)) =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) (𝓡 (d + 1))
          (riemannianExp (𝓡 (d + 1))
            (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N) v u₁)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) (𝓡 (d + 1))
          (riemannianExp (𝓡 (d + 1))
            (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N) v u₂) := by
  have hL_star : ∀ w : TangentSpace (𝓡 (d + 1)) x_N,
      (ℝ ∙ L v).starProjection (L w) = L ((ℝ ∙ v).starProjection w) := fun w ↦ by
    simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
      L.inner_map_map, L.norm_map, L.map_smul]
  have hLHS := inner_mfderiv_riemannianExp_eq_sphere hu hhess hp₀ hgrad0
    (by rwa [L.norm_map]) (L u₁) (L u₂)
  have hRHS := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    (sphere_mem_expDomain x_N v)
    (fun t _ ↦ sphere_hasSectionalCurvatureAt_one
      (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N (t • v)))
    u₁ u₂
  have h_alg :
      inner ℝ ((ℝ ∙ L v).starProjection (L u₁)) ((ℝ ∙ L v).starProjection (L u₂)) +
        curvatureSine (1 * ‖L v‖ ^ 2) 1 ^ 2 *
          inner ℝ (L u₁ - (ℝ ∙ L v).starProjection (L u₁))
            (L u₂ - (ℝ ∙ L v).starProjection (L u₂)) =
      inner ℝ ((ℝ ∙ v).starProjection u₁) ((ℝ ∙ v).starProjection u₂) +
        curvatureSine (1 * ‖v‖ ^ 2) 1 ^ 2 *
          inner ℝ (u₁ - (ℝ ∙ v).starProjection u₁) (u₂ - (ℝ ∙ v).starProjection u₂) := by
    simp only [L.norm_map, hL_star u₁, hL_star u₂, ← L.map_sub, L.inner_map_map]
  exact hLHS.trans (h_alg.trans hRHS.symm)

private theorem obataSphereMap_compl_inner_mfderiv {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0) (q₀ : M)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (hy : y ≠ -x_N)
    (ξ₁ ξ₂ : TangentSpace (𝓡 (d + 1)) y) :
    inner ℝ (mfderiv (𝓡 (d + 1)) I (obataSphereMap d x_N p₀ q₀ L) y ξ₁)
      (mfderiv (𝓡 (d + 1)) I (obataSphereMap d x_N p₀ q₀ L) y ξ₂) = inner ℝ ξ₁ ξ₂ := by
  let expSN := riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N
  let expM := riemannianExp I M p₀
  let Φ := obataSphereMap d x_N p₀ q₀ L
  obtain ⟨v, hv_mem, hvy⟩ := riemannianExp_sphere_surjOn_compl_neg (n := d + 1) x_N hy
  have hΦ_at : ContMDiffAt (𝓡 (d + 1)) I ∞ Φ y :=
    (obataSphereMap_compl_contMDiffOn x_N p₀ q₀ L y hy).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hy)
  have hinj_expS := injective_mfderiv_riemannianExp_sphere (n := d + 1) x_N
    (mem_ball_zero_iff.mp hv_mem)
  have heq_d : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) v) =
      Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) (expSN v)) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
  have hsurj_expS := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq_d).mp hinj_expS
  subst hvy
  obtain ⟨u₁, hu₁⟩ := hsurj_expS ξ₁
  obtain ⟨u₂, hu₂⟩ := hsurj_expS ξ₂; rw [← hu₁, ← hu₂]
  have hev : (Φ ∘ expSN) =ᶠ[𝓝 v] (expM ∘ L) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv_mem) fun w hw ↦
      obataSphereMap_expN x_N p₀ q₀ L w (mem_ball_zero_iff.mp hw)
  have heq_mf : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) I (Φ ∘ expSN) v =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) I (expM ∘ L) v := hev.mfderiv_eq
  have hΦ_diff : MDifferentiableAt (𝓡 (d + 1)) I Φ (expSN v) :=
    (hΦ_at.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hexpS_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) (𝓡 (d + 1)) expSN v :=
    ((contMDiff_riemannianExp_univ (I := 𝓡 (d + 1)) x_N).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  let Lc : TangentSpace (𝓡 (d + 1)) x_N →L[ℝ] TangentSpace I p₀ := L.toContinuousLinearMap
  have hexpM_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p₀) I expM (Lc v) :=
    ((contMDiff_riemannianExp_univ (I := I) p₀).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hL_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N)
      𝓘(ℝ, TangentSpace I p₀) Lc v :=
    (Lc.contMDiff (n := 1)).mdifferentiableAt one_ne_zero
  have hL_mf : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) 𝓘(ℝ, TangentSpace I p₀) Lc v = Lc := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.fderiv Lc
  have hcomp1 : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) I (Φ ∘ expSN) v =
      (mfderiv (𝓡 (d + 1)) I Φ (expSN v)).comp
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) (𝓡 (d + 1)) expSN v) :=
    mfderiv_comp v hΦ_diff hexpS_diff
  have hcomp2 : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) I (expM ∘ L) v =
      (mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (L v)).comp Lc := by
    have hfun : (expM ∘ (L : TangentSpace (𝓡 (d + 1)) x_N → TangentSpace I p₀)) =
        expM ∘ Lc := rfl
    rw [hfun]
    exact (mfderiv_comp v hexpM_diff hL_diff).trans (congrArg _ hL_mf)
  rw [hcomp1, hcomp2] at heq_mf
  have h1 := DFunLike.congr_fun heq_mf u₁; have h2 := DFunLike.congr_fun heq_mf u₂
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  have hΦv : Φ (expSN v) = expM (L v) :=
    obataSphereMap_expN x_N p₀ q₀ L v (mem_ball_zero_iff.mp hv_mem)
  have htr : ∀ (q : M) (hq : q = expM (L v)) (w₁ w₂ : TangentSpace I q),
      @inner ℝ (TangentSpace I q) _ w₁ w₂ =
        @inner ℝ (TangentSpace I (expM (L v))) _ w₁ w₂ := by
    rintro q rfl _ _; rfl
  have h12 : @inner ℝ (TangentSpace I (Φ (expSN v))) _
      ((mfderiv (𝓡 (d + 1)) I Φ (expSN v))
        ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) (𝓡 (d + 1)) expSN v) u₁))
      ((mfderiv (𝓡 (d + 1)) I Φ (expSN v))
        ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_N) (𝓡 (d + 1)) expSN v) u₂)) =
      @inner ℝ (TangentSpace I (expM (L v))) _
        ((mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (L v)) (Lc u₁))
        ((mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (L v)) (Lc u₂)) :=
    (congrArg₂ (inner ℝ) h1 h2).trans (htr _ hΦv _ _)
  exact h12.trans (inner_mfderiv_expM_eq_inner_mfderiv_expS x_N hu hhess hp₀ hgrad0 L
    (mem_ball_zero_iff.mp hv_mem) u₁ u₂)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem southChart_fderiv_scale {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (q₀ : M)
    {δ : ℝ} (Ψ_ext : TangentSpace (𝓡 (d + 1)) (-x_N) → TangentSpace I q₀)
    (hΨ_ext_sm : ContDiffOn ℝ 2 Ψ_ext
      (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}))
    (hΨ_ext_hom : ∀ (t : ℝ) (w : TangentSpace (𝓡 (d + 1)) (-x_N)), 0 < t →
      Ψ_ext (t • w) = t • Ψ_ext w)
    {w : TangentSpace (𝓡 (d + 1)) (-x_N)}
    (hw : w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0})
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ Ψ_ext (t • w) = fderiv ℝ Ψ_ext w := by
  have hW₀_open : IsOpen
      (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hw_δ : ‖w‖ < δ := mem_ball_zero_iff.mp hw.1
  have htw_mem : t • w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0} :=
    ⟨mem_ball_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < δ := hw_δ), smul_ne_zero ht.1.ne' hw.2⟩
  have h1 : HasFDerivAt (Ψ_ext ∘ fun x ↦ t • x)
      ((fderiv ℝ Ψ_ext (t • w)).comp (t • ContinuousLinearMap.id ℝ _)) w :=
    (((hΨ_ext_sm.differentiableOn (by norm_num)) _ htw_mem).differentiableAt
      (hW₀_open.mem_nhds htw_mem)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul t)
  have h2 : HasFDerivAt (fun x ↦ t • Ψ_ext x) (t • fderiv ℝ Ψ_ext w) w :=
    (((hΨ_ext_sm.differentiableOn (by norm_num)) w hw).differentiableAt
      (hW₀_open.mem_nhds hw)).hasFDerivAt.const_smul t
  rw [show (Ψ_ext ∘ fun x ↦ t • x) = (fun x ↦ t • Ψ_ext x) from
    funext fun x ↦ hΨ_ext_hom t x ht.1] at h1
  ext z; have hzu := DFunLike.congr_fun (h1.unique h2) z
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hzu
  exact smul_right_injective _ ht.1.ne' hzu

private theorem southChart_fderiv_isometry_eventuallyEq {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (q₀ : M)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M)
    (hΦ_compl_sm : ContMDiffOn (𝓡 (d + 1)) I ∞ Φ {-x_N}ᶜ)
    (hΦ_compl_inner : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      y ≠ -x_N → ∀ ξ₁ ξ₂ : TangentSpace (𝓡 (d + 1)) y,
        inner ℝ (mfderiv (𝓡 (d + 1)) I Φ y ξ₁) (mfderiv (𝓡 (d + 1)) I Φ y ξ₂) =
          inner ℝ ξ₁ ξ₂)
    {δ : ℝ} (hδ_le_pi : δ ≤ Real.pi)
    (Ψ_ext : TangentSpace (𝓡 (d + 1)) (-x_N) → TangentSpace I q₀)
    (hΨ_ext_exp : ∀ w : TangentSpace (𝓡 (d + 1)) (-x_N), ‖w‖ < Real.pi →
      riemannianExp I M q₀ (Ψ_ext w) =
        Φ (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
          (-x_N) w))
    (hΨ_ext_sm : ContDiffOn ℝ 2 Ψ_ext
      (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}))
    (hΨ_ext_hom : ∀ (t : ℝ) (w : TangentSpace (𝓡 (d + 1)) (-x_N)), 0 < t →
      Ψ_ext (t • w) = t • Ψ_ext w)
    {w : TangentSpace (𝓡 (d + 1)) (-x_N)}
    (hw : w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0})
    (u₁ u₂ : TangentSpace (𝓡 (d + 1)) (-x_N)) :
    (fun t : ℝ ↦ inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (riemannianExp I M q₀) (Ψ_ext (t • w))
        (fderiv ℝ Ψ_ext w u₁))
      (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (riemannianExp I M q₀) (Ψ_ext (t • w))
        (fderiv ℝ Ψ_ext w u₂))) =ᶠ[𝓝[>] 0]
    (fun t : ℝ ↦ inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
        (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
          (-x_N)) (t • w) u₁)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
        (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
          (-x_N)) (t • w) u₂)) := by
  have hW₀_open : IsOpen
      (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hw_δ : ‖w‖ < δ := mem_ball_zero_iff.mp hw.1
  have htw_mem : ∀ t ∈ Ioo (0 : ℝ) 1,
      t • w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0} :=
    fun t ht ↦ ⟨mem_ball_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < δ := hw_δ), smul_ne_zero ht.1.ne' hw.2⟩
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
  rw [← southChart_fderiv_scale x_N q₀ Ψ_ext hΨ_ext_sm hΨ_ext_hom hw ht]
  have htw_pi : ‖t • w‖ < Real.pi :=
    (mem_ball_zero_iff.mp (htw_mem t ht).1).trans_le hδ_le_pi
  have htw_ne_neg : riemannianExp (𝓡 (d + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) (t • w) ≠ -x_N := by
    have hne0 : riemannianExp (𝓡 (d + 1))
        (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) (t • w) ≠
        riemannianExp (𝓡 (d + 1))
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) 0 :=
      (riemannianExp_sphere_injOn_ball (n := d + 1) (-x_N)).ne
        (Metric.ball_subset_ball hδ_le_pi (htw_mem t ht).1)
        (Metric.mem_ball_self Real.pi_pos) (htw_mem t ht).2
    have h0 : riemannianExp (𝓡 (d + 1))
        (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) 0 =
        -x_N := riemannianExp_zero (-x_N)
    rwa [h0] at hne0
  have hev : (riemannianExp I M q₀ ∘ Ψ_ext) =ᶠ[𝓝 (t • w)]
      (Φ ∘ riemannianExp (𝓡 (d + 1))
        (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N)) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr htw_pi))
      fun z hz ↦ hΨ_ext_exp z (mem_ball_zero_iff.mp hz)
  have hΦ_at : ContMDiffAt (𝓡 (d + 1)) I ∞ Φ (riemannianExp (𝓡 (d + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) (t • w)) :=
    (hΦ_compl_sm _ htw_ne_neg).contMDiffAt (isOpen_compl_singleton.mem_nhds htw_ne_neg)
  have hexp_q0_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I q₀) I
      (riemannianExp I M q₀) (Ψ_ext (t • w)) :=
    ((contMDiff_riemannianExp_univ (I := I) q₀).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hexpS_S_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
      (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N))
      (t • w) :=
    ((contMDiff_riemannianExp_univ (I := 𝓡 (d + 1)) (-x_N)).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hΨ_mdiff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N))
      𝓘(ℝ, TangentSpace I q₀) Ψ_ext (t • w) :=
    (((hΨ_ext_sm.differentiableOn (by norm_num)) (t • w) (htw_mem t ht)).differentiableAt
      (hW₀_open.mem_nhds (htw_mem t ht))).mdifferentiableAt
  have hΦ_mdiff : MDifferentiableAt (𝓡 (d + 1)) I Φ (riemannianExp (𝓡 (d + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) (t • w)) :=
    hΦ_at.mdifferentiableAt (by simp)
  have heq_mf : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) I
      (riemannianExp I M q₀ ∘ Ψ_ext) (t • w) =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) I
      (Φ ∘ riemannianExp (𝓡 (d + 1))
        (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N)) (t • w) :=
    hev.mfderiv_eq
  rw [mfderiv_comp (t • w) hexp_q0_diff hΨ_mdiff,
    mfderiv_comp (t • w) hΦ_mdiff hexpS_S_diff,
    mfderiv_eq_fderiv] at heq_mf
  have h1 := DFunLike.congr_fun heq_mf u₁; have h2 := DFunLike.congr_fun heq_mf u₂
  dsimp only
  have htr : ∀ (q : M) (hq : q = Φ (riemannianExp (𝓡 (d + 1))
        (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) (t • w)))
      (w₁ w₂ : TangentSpace I q),
      @inner ℝ (TangentSpace I q) _ w₁ w₂ =
        @inner ℝ (TangentSpace I (Φ (riemannianExp (𝓡 (d + 1))
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N) (t • w)))) _ w₁ w₂ := by
    rintro q rfl _ _; rfl
  exact (congrArg₂ (inner ℝ) h1 h2).trans
    ((htr _ (hΨ_ext_exp (t • w) htw_pi) _ _).trans (hΦ_compl_inner _ htw_ne_neg _ _))

private theorem southChart_fderiv_isometry {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (q₀ : M)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M)
    (hΦ_compl_sm : ContMDiffOn (𝓡 (d + 1)) I ∞ Φ {-x_N}ᶜ)
    (hΦ_compl_inner : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      y ≠ -x_N → ∀ ξ₁ ξ₂ : TangentSpace (𝓡 (d + 1)) y,
        inner ℝ (mfderiv (𝓡 (d + 1)) I Φ y ξ₁) (mfderiv (𝓡 (d + 1)) I Φ y ξ₂) =
          inner ℝ ξ₁ ξ₂)
    {δ : ℝ} (hδ_le_pi : δ ≤ Real.pi)
    (Ψ_ext : TangentSpace (𝓡 (d + 1)) (-x_N) → TangentSpace I q₀)
    (hΨ_ext_norm : ∀ w : TangentSpace (𝓡 (d + 1)) (-x_N), ‖Ψ_ext w‖ = ‖w‖)
    (hΨ_ext_exp : ∀ w : TangentSpace (𝓡 (d + 1)) (-x_N), ‖w‖ < Real.pi →
      riemannianExp I M q₀ (Ψ_ext w) =
        Φ (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
          (-x_N) w))
    (hΨ_ext_sm : ContDiffOn ℝ 2 Ψ_ext
      (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}))
    (hΨ_ext_hom : ∀ (t : ℝ) (w : TangentSpace (𝓡 (d + 1)) (-x_N)), 0 < t →
      Ψ_ext (t • w) = t • Ψ_ext w)
    {w : TangentSpace (𝓡 (d + 1)) (-x_N)}
    (hw : w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0})
    (u₁ u₂ : TangentSpace (𝓡 (d + 1)) (-x_N)) :
    inner ℝ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂) = inner ℝ u₁ u₂ := by
  let f_lhs : ℝ → ℝ := fun t ↦ inner ℝ
    (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (riemannianExp I M q₀) (Ψ_ext (t • w))
      (fderiv ℝ Ψ_ext w u₁))
    (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (riemannianExp I M q₀) (Ψ_ext (t • w))
      (fderiv ℝ Ψ_ext w u₂))
  let f_rhs : ℝ → ℝ := fun t ↦ inner ℝ
    (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
      (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
        (-x_N)) (t • w) u₁)
    (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
      (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
        (-x_N)) (t • w) u₂)
  have hlim_lhs : Tendsto f_lhs (𝓝[>] 0)
      (𝓝 (inner ℝ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂))) := by
    have hΨ_tend : Tendsto (fun t : ℝ ↦ Ψ_ext (t • w)) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0_tend : Tendsto (fun t : ℝ ↦ ‖t • w‖) (𝓝[>] 0) (𝓝 0) := by
        have h := ((((continuous_id' (X := ℝ)).smul (continuous_const (y := w))).norm :
          Continuous fun t : ℝ ↦ ‖t • w‖).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        change Tendsto (fun t : ℝ ↦ ‖t • w‖) (𝓝[>] 0) (𝓝 ‖(0 : ℝ) • w‖) at h
        rwa [zero_smul, norm_zero] at h
      exact h0_tend.congr fun t ↦ (hΨ_ext_norm (t • w)).symm
    have h0_eq : inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (riemannianExp I M q₀) 0 (fderiv ℝ Ψ_ext w u₁))
        (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (riemannianExp I M q₀) 0 (fderiv ℝ Ψ_ext w u₂)) =
        inner ℝ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂) := by
      have hmf0 := mfderiv_riemannianExp_apply_zero (I := I) (M := M) q₀
      rw [hmf0, hmf0]
      have htr : ∀ (q : M) (hq : q = q₀),
          @inner ℝ (TangentSpace I q) _ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂) =
            inner ℝ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂) := by
        rintro q rfl; rfl
      exact htr _ (riemannianExp_zero (I := I) (M := M) q₀)
    rw [← h0_eq]
    exact ((continuous_inner_mfderiv_riemannianExp (I := I) q₀
      (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂)).tendsto 0).comp hΨ_tend
  have hlim_rhs : Tendsto f_rhs (𝓝[>] 0) (𝓝 (inner ℝ u₁ u₂)) := by
    have h0_eq : inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
          (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
            (-x_N)) 0 u₁)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (-x_N)) (𝓡 (d + 1))
          (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
            (-x_N)) 0 u₂) =
        inner ℝ u₁ u₂ := by
      have hmf0 := mfderiv_riemannianExp_apply_zero (I := 𝓡 (d + 1))
        (M := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N)
      rw [hmf0, hmf0]
      have htr : ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
          (hy : y = -x_N),
          @inner ℝ (TangentSpace (𝓡 (d + 1)) y) _ u₁ u₂ = inner ℝ u₁ u₂ := by
        rintro y rfl; rfl
      exact htr _ (riemannianExp_zero (I := 𝓡 (d + 1))
        (M := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (-x_N))
    rw [← h0_eq]
    have htw_tend : Tendsto (fun t : ℝ ↦ t • w) (𝓝[>] 0) (𝓝 0) := by
      have h := (((continuous_id' (X := ℝ)).smul (continuous_const (y := w)) :
        Continuous fun t : ℝ ↦ t • w).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      change Tendsto (fun t : ℝ ↦ t • w) (𝓝[>] 0) (𝓝 ((0 : ℝ) • w)) at h
      rwa [zero_smul] at h
    exact ((continuous_inner_mfderiv_riemannianExp (I := 𝓡 (d + 1))
      (-x_N) u₁ u₂).tendsto 0).comp htw_tend
  have hev_eq : f_lhs =ᶠ[𝓝[>] 0] f_rhs :=
    southChart_fderiv_isometry_eventuallyEq x_N q₀ Φ hΦ_compl_sm hΦ_compl_inner hδ_le_pi
      Ψ_ext hΨ_ext_exp hΨ_ext_sm hΨ_ext_hom hw u₁ u₂
  exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem southChart_linear_of_polar_isometry {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (q₀ : M)
    (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {δ : ℝ} (hδ : 0 < δ)
    (Ψ_ext : TangentSpace (𝓡 (d + 1)) (-x_N) → TangentSpace I q₀)
    (hΨ_ext_sm : ContDiffOn ℝ 2 Ψ_ext
      (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}))
    (hΨ_ext_hom : ∀ (t : ℝ) (w : TangentSpace (𝓡 (d + 1)) (-x_N)), 0 < t →
      Ψ_ext (t • w) = t • Ψ_ext w)
    (hΨ_ext_isom : ∀ w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0},
      ∀ u₁ u₂ : TangentSpace (𝓡 (d + 1)) (-x_N),
        inner ℝ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂) = inner ℝ u₁ u₂) :
    ∃ A : TangentSpace (𝓡 (d + 1)) (-x_N) →L[ℝ] TangentSpace I q₀,
      (∀ ξ₁ ξ₂ : TangentSpace (𝓡 (d + 1)) (-x_N), inner ℝ (A ξ₁) (A ξ₂) = inner ℝ ξ₁ ξ₂) ∧
      (∀ w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ, Ψ_ext w = A w) := by
  set W₀ : Set (TangentSpace (𝓡 (d + 1)) (-x_N)) := Metric.ball 0 δ \ {0}
  have hW₀_open : IsOpen W₀ := Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨eS⟩ : Nonempty (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) (-x_N)) :=
    ⟨((stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) (-x_N))).reindex
      (finCongr (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]))).repr.symm⟩
  let U₀ : Set (EuclideanSpace ℝ (Fin (d + 1))) := Metric.ball 0 δ \ {0}
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.sdiff isClosed_singleton
  have hU₀_conn : IsConnected U₀ := isConnected_ball_diff_zero (by
    rw [finrank_euclideanSpace_fin]; omega) hδ
  have heS_maps : MapsTo eS U₀ W₀ := fun x hx ↦
    ⟨mem_ball_zero_iff.mpr (by rw [eS.norm_map]; exact mem_ball_zero_iff.mp hx.1),
      fun h ↦ hx.2 (eS.injective (by rwa [eS.map_zero]))⟩
  have hfin_euc : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) =
      Module.finrank ℝ (TangentSpace I q₀) := by
    rw [finrank_euclideanSpace_fin, TauCeti.finrank_tangentSpace, hdim]
  have hΨ_ext_diff : ∀ w ∈ W₀, DifferentiableAt ℝ Ψ_ext w := fun w hw ↦
    ((hΨ_ext_sm.differentiableOn (by simp)) w hw).differentiableAt (hW₀_open.mem_nhds hw)
  let eSc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] TangentSpace (𝓡 (d + 1)) (-x_N) :=
    eS.toContinuousLinearEquiv.toContinuousLinearMap
  have hΨ_euc_sm : ContDiffOn ℝ 2 (Ψ_ext ∘ ⇑eS.toContinuousLinearEquiv) U₀ :=
    hΨ_ext_sm.comp (ContinuousLinearMap.contDiff eSc).contDiffOn heS_maps
  have hΨ_euc_isom : ∀ x ∈ U₀, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin (d + 1)),
      inner ℝ (fderiv ℝ (Ψ_ext ∘ ⇑eS.toContinuousLinearEquiv) x u₁)
        (fderiv ℝ (Ψ_ext ∘ ⇑eS.toContinuousLinearEquiv) x u₂) = inner ℝ u₁ u₂ :=
    fun x hx u₁ u₂ ↦ by
      have hdf : fderiv ℝ (Ψ_ext ∘ ⇑eS.toContinuousLinearEquiv) x =
          (fderiv ℝ Ψ_ext (eS x)).comp eSc :=
        ((hΨ_ext_diff (eS x) (heS_maps hx)).hasFDerivAt.comp x
          (ContinuousLinearMap.hasFDerivAt eSc)).fderiv
      have h1 : fderiv ℝ (Ψ_ext ∘ ⇑eS.toContinuousLinearEquiv) x u₁ =
          fderiv ℝ Ψ_ext (eS x) (eS u₁) := DFunLike.congr_fun hdf u₁
      have h2 : fderiv ℝ (Ψ_ext ∘ ⇑eS.toContinuousLinearEquiv) x u₂ =
          fderiv ℝ Ψ_ext (eS x) (eS u₂) := DFunLike.congr_fun hdf u₂
      exact (congrArg₂ (inner ℝ) h1 h2).trans
        ((hΨ_ext_isom (eS x) (heS_maps hx) (eS u₁) (eS u₂)).trans (eS.inner_map_map u₁ u₂))
  obtain ⟨A₀, b_aff, hA₀_isom, hΨ_euc_aff⟩ :=
    eq_linearMap_add_of_fderiv_isometry_on_connected hfin_euc hU₀_open hU₀_conn
      hΨ_euc_sm hΨ_euc_isom
  have hb_zero : b_aff = 0 := by
    obtain ⟨x₀, hx₀⟩ := hU₀_conn.nonempty; have hx₀_δ : ‖x₀‖ < δ := mem_ball_zero_iff.mp hx₀.1
    have hhalf_mem : ((1 / 2 : ℝ) • x₀) ∈ U₀ :=
      ⟨mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [norm_nonneg x₀]), smul_ne_zero (by norm_num) hx₀.2⟩
    have h1 := hΨ_euc_aff ((1 / 2 : ℝ) • x₀) hhalf_mem
    have h2 := hΨ_euc_aff x₀ hx₀
    change Ψ_ext (eS ((1 / 2 : ℝ) • x₀)) = A₀ ((1 / 2 : ℝ) • x₀) + b_aff at h1
    change Ψ_ext (eS x₀) = A₀ x₀ + b_aff at h2
    have h3 : Ψ_ext (eS ((1 / 2 : ℝ) • x₀)) = (1 / 2 : ℝ) • Ψ_ext (eS x₀) := by
      have he : eS ((1 / 2 : ℝ) • x₀) = (1 / 2 : ℝ) • eS x₀ := eS.map_smul (1 / 2 : ℝ) x₀
      rw [he]
      exact hΨ_ext_hom (1 / 2 : ℝ) (eS x₀) (by norm_num)
    rw [h3, h2, A₀.map_smul, smul_add] at h1
    have hb_eq : (1 / 2 : ℝ) • b_aff = b_aff := add_left_cancel h1
    have h4 : ((1 / 2 : ℝ) - 1) • b_aff = ((1 / 2 : ℝ) - 1) • (0 : TangentSpace I q₀) := by
      rw [sub_smul, one_smul, hb_eq, sub_self, smul_zero]
    exact smul_right_injective (TangentSpace I q₀) (by norm_num : ((1 / 2 : ℝ) - 1) ≠ 0) h4
  let A : TangentSpace (𝓡 (d + 1)) (-x_N) →L[ℝ] TangentSpace I q₀ :=
    A₀.comp eS.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΨ_zero : Ψ_ext 0 = 0 := by
    have h0 := hΨ_ext_hom (1 / 2 : ℝ) 0 (by norm_num)
    rw [smul_zero] at h0
    have h4 : ((1 / 2 : ℝ) - 1) • Ψ_ext 0 = ((1 / 2 : ℝ) - 1) • (0 : TangentSpace I q₀) := by
      rw [sub_smul, one_smul, ← h0, sub_self, smul_zero]
    exact smul_right_injective (TangentSpace I q₀) (by norm_num : ((1 / 2 : ℝ) - 1) ≠ 0) h4
  refine ⟨A, fun ξ₁ ξ₂ ↦ ?_, fun w hw ↦ ?_⟩
  · dsimp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact (hA₀_isom (eS.symm ξ₁) (eS.symm ξ₂)).trans (eS.symm.inner_map_map ξ₁ ξ₂)
  · rcases eq_or_ne w 0 with rfl | hw0
    · rw [hΨ_zero, A.map_zero]
    · have hx : eS.symm w ∈ U₀ :=
        ⟨mem_ball_zero_iff.mpr (by rw [eS.symm.norm_map]; exact mem_ball_zero_iff.mp hw),
          fun h ↦ hw0 (eS.symm.injective (by rwa [eS.symm.map_zero]))⟩
      have h1 := hΨ_euc_aff (eS.symm w) hx
      change Ψ_ext (eS (eS.symm w)) = A₀ (eS.symm w) + b_aff at h1
      change Ψ_ext w = A₀ (eS.symm w)
      rw [eS.apply_symm_apply, hb_zero, add_zero] at h1
      exact h1

private theorem contMDiffAt_sphere_of_eq_exp_ball {d : ℕ}
    (y_S : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (q₀ : M)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M)
    (A : TangentSpace (𝓡 (d + 1)) y_S →L[ℝ] TangentSpace I q₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hΦ_ball : ∀ w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) y_S) δ,
      Φ (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) y_S w) =
        riemannianExp I M q₀ (A w)) :
    ContMDiffAt (𝓡 (d + 1)) I ∞ Φ y_S := by
  let φ_S := sphereExpBallDiffeomorph (E₀ := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) y_S
  have hyS_ne : y_S ≠ -y_S := by
    intro h; have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      inner ℝ (y_S : EuclideanSpace ℝ (Fin (d + 2))) (z : EuclideanSpace ℝ (Fin (d + 2)))) h
    simp [inner_neg_right, norm_eq_of_mem_sphere y_S] at h1
    linarith
  have hψ_at : ContMDiffAt (𝓡 (d + 1)) I ∞
      (fun y : sphereComplNeg y_S ↦ riemannianExp I M q₀ (A (φ_S.symm y).1)) ⟨y_S, hyS_ne⟩ :=
    ((contMDiff_riemannianExp_univ (I := I) q₀).comp (A.contMDiff.comp
      (contMDiff_subtype_val.comp φ_S.symm.contMDiff))).contMDiffAt
  have hev : (fun y : sphereComplNeg y_S ↦ Φ y.1) =ᶠ[𝓝 ⟨y_S, hyS_ne⟩]
      fun y : sphereComplNeg y_S ↦ riemannianExp I M q₀ (A (φ_S.symm y).1) := by
    have h0_eq : φ_S ⟨0, Metric.mem_ball_self Real.pi_pos⟩ = ⟨y_S, hyS_ne⟩ :=
      Subtype.ext ((congrArg Subtype.val
        (sphereExpBallDiffeomorph_apply y_S ⟨0, Metric.mem_ball_self Real.pi_pos⟩)).trans
        (riemannianExp_zero y_S))
    have hsymm0 : φ_S.symm ⟨y_S, hyS_ne⟩ = ⟨0, Metric.mem_ball_self Real.pi_pos⟩ :=
      (congrArg φ_S.symm h0_eq).symm.trans (φ_S.symm_apply_apply _)
    have hsymm_cont : Continuous fun y : sphereComplNeg y_S ↦ (φ_S.symm y).1 :=
      continuous_subtype_val.comp φ_S.symm.continuous
    filter_upwards [(hsymm_cont.continuousAt).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [hsymm0]; exact Metric.mem_ball_self hδ))] with y hy
    exact ((congrArg (fun z : sphereComplNeg y_S ↦ Φ z.1) (φ_S.apply_symm_apply y).symm).trans
      (congrArg (fun z : sphereComplNeg y_S ↦ Φ z.1)
        (sphereExpBallDiffeomorph_apply y_S (φ_S.symm y)))).trans (hΦ_ball _ hy)
  exact (contMDiffAt_subtype_iff (f := Φ)
    (x := (⟨y_S, hyS_ne⟩ : sphereComplNeg y_S))).mp (hψ_at.congr_of_eventuallyEq hev)

private theorem exists_southChart_polar_extension {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (p₀ : M)
    {q₀ : M} (hq₀ : ∀ (v : TangentSpace I p₀), ‖v‖ = 1 → riemannianExp I M p₀ (Real.pi • v) = q₀)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    ∃ (δ : ℝ) (Ψ_ext : TangentSpace (𝓡 (d + 1)) (-x_N) → TangentSpace I q₀),
      0 < δ ∧ δ ≤ Real.pi ∧
      (∀ w : TangentSpace (𝓡 (d + 1)) (-x_N), ‖Ψ_ext w‖ = ‖w‖) ∧
      (∀ w : TangentSpace (𝓡 (d + 1)) (-x_N), ‖w‖ < Real.pi →
        riemannianExp I M q₀ (Ψ_ext w) =
          obataSphereMap d x_N p₀ q₀ L
            (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
              (-x_N) w)) ∧
      ContDiffOn ℝ 2 Ψ_ext
        (Metric.ball (0 : TangentSpace (𝓡 (d + 1)) (-x_N)) δ \ {0}) ∧
      (∀ (t : ℝ) (w : TangentSpace (𝓡 (d + 1)) (-x_N)), 0 < t →
        Ψ_ext (t • w) = t • Ψ_ext w) := by
  classical
  let x_S : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := -x_N
  let expM := riemannianExp I M p₀
  let expMq := riemannianExp I M q₀
  let expSN := riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_N
  let expSS := riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_S
  have hexpS_S_sm := contMDiff_riemannianExp_univ (I := 𝓡 (d + 1)) x_S
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M := obataSphereMap d x_N p₀ q₀ L
  have hΦ_expN := obataSphereMap_expN x_N p₀ q₀ L
  have hΦ_compl_sm := obataSphereMap_compl_contMDiffOn x_N p₀ q₀ L
  let M_N := sphereAntipodalTangentEquiv (E₀ := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) x_N
  have hexpS_bridge : ∀ w : TangentSpace (𝓡 (d + 1)) x_S, w ≠ 0 → ‖w‖ < Real.pi →
      expSS w = expSN (((Real.pi - ‖w‖) / ‖w‖) • M_N w) := by
    intro w hw0 hw_pi; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hsub_pos : 0 < Real.pi - ‖w‖ := sub_pos.mpr hw_pi
    set v' : TangentSpace (𝓡 (d + 1)) x_N := ((Real.pi - ‖w‖) / ‖w‖) • M_N w
    have hv'_norm : ‖v'‖ = Real.pi - ‖w‖ := by
      dsimp only [v']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsub_pos hw_pos),
        M_N.norm_map, div_mul_cancel₀ _ hw_pos.ne']
    apply Subtype.ext; dsimp only [expSS, expSN]
    rw [coe_riemannianExp_sphere, coe_riemannianExp_sphere, hv'_norm,
      Real.cos_pi_sub, Real.sin_pi_sub]; dsimp only [v']
    rw [map_smul, coe_mvfderiv_sphereAntipodalTangentEquiv, smul_smul,
      show (Real.sin ‖w‖ / (Real.pi - ‖w‖)) * ((Real.pi - ‖w‖) / ‖w‖) = Real.sin ‖w‖ / ‖w‖ by
        field_simp [hsub_pos.ne', hw_pos.ne']]
    change Real.cos ‖w‖ • -(x_N : EuclideanSpace ℝ (Fin (d + 2))) + _ =
      (-Real.cos ‖w‖) • (x_N : EuclideanSpace ℝ (Fin (d + 2))) + _
    rw [smul_neg, neg_smul]
  let Ψ : TangentSpace (𝓡 (d + 1)) x_S → TangentSpace I q₀ := fun û ↦
    -curveVelocity I (fun r ↦ expM (r • L (M_N û))) Real.pi
  have hΨ_exp : ∀ û : TangentSpace (𝓡 (d + 1)) x_S, ‖û‖ = 1 → ∀ s : ℝ,
      expMq (s • Ψ û) = expM ((Real.pi - s) • L (M_N û)) := by
    intro û hû s; have huM : ‖L (M_N û)‖ = 1 := by rw [L.norm_map, M_N.norm_map, hû]
    have hgeo := isGeodesicCurveOnFrom_comp_pi_sub (I := I)
      (isGeodesicCurve_riemannianExp_smul p₀ (L (M_N û)))
    rw [hq₀ (L (M_N û)) huM] at hgeo; dsimp only [Ψ, expMq, expM]
    have htr : ∀ (q : M) (hq : expM (Real.pi • L (M_N û)) = q)
        (z : TangentSpace I (expM (Real.pi • L (M_N û)))),
        maximalGeodesic I M q z s = expM ((Real.pi - s) • L (M_N û)) →
        riemannianExp I M q (s • z) = expM ((Real.pi - s) • L (M_N û)) := by
      rintro _ rfl z h; rwa [riemannianExp_smul]
    exact htr q₀ (hq₀ _ huM) _ (hgeo.eq_maximalGeodesic_of_univ s)
  obtain ⟨δ₀, hδ₀, hnorm_dom⟩ := exists_isNormalDomain_ball (I := I) (M := M) q₀
  set δ : ℝ := min δ₀ Real.pi; have hδ : 0 < δ := lt_min hδ₀ Real.pi_pos
  have hδ_le_pi : δ ≤ Real.pi := min_le_right _ _
  have hU_dom : IsNormalDomain I M q₀ (Metric.ball (0 : TangentSpace I q₀) δ) :=
    hnorm_dom.ball (Metric.ball_subset_ball (min_le_left _ _)) hδ
  have hunit_S : ∀ (y : TangentSpace (𝓡 (d + 1)) x_S), y ≠ 0 → ‖‖y‖⁻¹ • y‖ = 1 := fun y hy ↦ by
    have hp := norm_pos_iff.mpr hy
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  let Ψ_ext : TangentSpace (𝓡 (d + 1)) x_S → TangentSpace I q₀ := fun w ↦
    if w = 0 then 0 else ‖w‖ • Ψ (‖w‖⁻¹ • w)
  have hΨ_ext_norm : ∀ w : TangentSpace (𝓡 (d + 1)) x_S, ‖Ψ_ext w‖ = ‖w‖ := by
    intro w; dsimp only [Ψ_ext]; split_ifs with hw
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hΨ_norm : ‖Ψ (‖w‖⁻¹ • w)‖ = 1 := by
        dsimp only [Ψ]
        have huM : ‖L (M_N (‖w‖⁻¹ • w))‖ = 1 := by
          rw [L.norm_map, M_N.norm_map, hunit_S w hw]
        have htr : ∀ (q : M) (hq : q = expM (Real.pi • L (M_N (‖w‖⁻¹ • w))))
            (z : TangentSpace I q),
            @norm (TangentSpace I (expM (Real.pi • L (M_N (‖w‖⁻¹ • w))))) _ z = 1 →
            @norm (TangentSpace I q) _ z = 1 := by
          rintro q rfl z h; exact h
        refine htr q₀ (hq₀ _ huM).symm _ ?_
        rw [norm_neg,
          (isGeodesicCurve_riemannianExp_smul p₀ (L (M_N (‖w‖⁻¹ • w)))).norm_curveVelocity_eq
            Real.pi 0, curveVelocity_riemannianExp_smul_zero]
        have htr0 : ∀ (q : M) (hq : q = p₀) (z : TangentSpace I p₀),
            @norm (TangentSpace I q) _ z = @norm (TangentSpace I p₀) _ z := by
          rintro _ rfl z; rfl
        rw [htr0 _ (by rw [zero_smul, riemannianExp_zero])]
        exact huM
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hΨ_norm, mul_one]
  have hΨ_ext_exp : ∀ w : TangentSpace (𝓡 (d + 1)) x_S, ‖w‖ < Real.pi →
      expMq (Ψ_ext w) = Φ (expSS w) := by
    intro w hw_pi; rcases eq_or_ne w 0 with rfl | hw
    · have h0_ite : Ψ_ext 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have h0_phi : Φ (expSS 0) = q₀ :=
        dite_eq_left_iff.mpr fun h ↦ absurd (riemannianExp_zero x_S) h
      rw [h0_ite, h0_phi]; exact riemannianExp_zero q₀
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [show Ψ_ext w = ‖w‖ • Ψ (‖w‖⁻¹ • w) from ite_eq_right_iff.mpr fun h ↦ absurd h hw,
        hΨ_exp _ (hunit_S w hw) ‖w‖, hexpS_bridge w hw hw_pi]
      have hsub_lt : ‖((Real.pi - ‖w‖) / ‖w‖) • M_N w‖ < Real.pi := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (sub_pos.mpr hw_pi) hw_pos),
          M_N.norm_map, div_mul_cancel₀ _ hw_pos.ne']; linarith
      have hΦ_apply := hΦ_expN (((Real.pi - ‖w‖) / ‖w‖) • M_N w) hsub_lt
      change expM ((Real.pi - ‖w‖) • L (M_N (‖w‖⁻¹ • w))) =
        obataSphereMap d x_N p₀ q₀ L
          (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
            x_N (((Real.pi - ‖w‖) / ‖w‖) • M_N w))
      rw [hΦ_apply]; congr 1
      simp only [map_smul, smul_smul,
        show (Real.pi - ‖w‖) * ‖w‖⁻¹ = (Real.pi - ‖w‖) / ‖w‖ from (div_eq_mul_inv _ _).symm]
  set W₀ : Set (TangentSpace (𝓡 (d + 1)) x_S) := Metric.ball 0 δ \ {0}
  have hΨ_ext_sm : ContDiffOn ℝ 2 Ψ_ext W₀ := by
    have h1 : ContMDiffOn 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) I ∞ (Φ ∘ expSS) W₀ :=
      hΦ_compl_sm.comp hexpS_S_sm.contMDiffOn fun w hw ↦ by
        have hne0 : expSS w ≠ expSS 0 :=
          (riemannianExp_sphere_injOn_ball (n := d + 1) x_S).ne
            (Metric.ball_subset_ball hδ_le_pi hw.1) (Metric.mem_ball_self Real.pi_pos) hw.2
        have h0 : expSS 0 = -x_N := riemannianExp_zero x_S
        simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff, h0] using hne0
    have h1' : ContMDiffOn 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) I 2 (Φ ∘ expSS) W₀ :=
      h1.of_le (by simp)
    have hcomp : ContMDiffOn 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S)
        𝓘(ℝ, TangentSpace I q₀) 2 (riemannianLog I M q₀ (Metric.ball 0 δ) ∘ (Φ ∘ expSS)) W₀ :=
      ((hU_dom.contMDiffOn_riemannianLog).of_le (by simp)).comp h1'
        (fun w hw ↦ ⟨Ψ_ext w, mem_ball_zero_iff.mpr (by
          rw [hΨ_ext_norm]; exact mem_ball_zero_iff.mp hw.1),
          hΨ_ext_exp w ((mem_ball_zero_iff.mp hw.1).trans_le hδ_le_pi)⟩)
    rw [contMDiffOn_iff_contDiffOn] at hcomp
    refine hcomp.congr fun w hw ↦ ?_; dsimp only [Function.comp_apply]
    rw [← hΨ_ext_exp w ((mem_ball_zero_iff.mp hw.1).trans_le hδ_le_pi)]
    exact (hU_dom.riemannianLog_riemannianExp
      (mem_ball_zero_iff.mpr (by rw [hΨ_ext_norm]; exact mem_ball_zero_iff.mp hw.1))).symm
  have hΨ_ext_hom : ∀ (t : ℝ) (w : TangentSpace (𝓡 (d + 1)) x_S), 0 < t →
      Ψ_ext (t • w) = t • Ψ_ext w := fun t w ht ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · dsimp only [Ψ_ext]; rw [smul_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_zero]
    · dsimp only [Ψ_ext]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (smul_ne_zero ht.ne' hw),
        ite_eq_right_iff.mpr fun h ↦ absurd h hw, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht, mul_inv, smul_smul, smul_smul]
      have hs1 : t⁻¹ * ‖w‖⁻¹ * t = ‖w‖⁻¹ := by field_simp [ht.ne', norm_ne_zero_iff.mpr hw]
      rw [hs1]
  exact ⟨δ, Ψ_ext, hδ, hδ_le_pi, hΨ_ext_norm, hΨ_ext_exp, hΨ_ext_sm, hΨ_ext_hom⟩

private theorem obataSphereMap_neg_northPole_props {d : ℕ}
    (x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (hd : 1 ≤ d)
    (hdim : Module.finrank ℝ E = d + 1)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0)
    {q₀ : M} (hq₀ : ∀ (v : TangentSpace I p₀), ‖v‖ = 1 → riemannianExp I M p₀ (Real.pi • v) = q₀)
    (L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    ContMDiffAt (𝓡 (d + 1)) I ∞ (obataSphereMap d x_N p₀ q₀ L) (-x_N) ∧
      ∀ ξ₁ ξ₂ : TangentSpace (𝓡 (d + 1)) (-x_N),
        inner ℝ (mfderiv (𝓡 (d + 1)) I (obataSphereMap d x_N p₀ q₀ L) (-x_N) ξ₁)
          (mfderiv (𝓡 (d + 1)) I (obataSphereMap d x_N p₀ q₀ L) (-x_N) ξ₂) =
          inner ℝ ξ₁ ξ₂ := by
  let x_S : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := -x_N
  let expMq := riemannianExp I M q₀
  let expSS := riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_S
  have hexpS_S_sm := contMDiff_riemannianExp_univ (I := 𝓡 (d + 1)) x_S
  have hexpM_q0_sm := contMDiff_riemannianExp_univ (I := I) q₀
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M := obataSphereMap d x_N p₀ q₀ L
  have hΦ_compl_sm := obataSphereMap_compl_contMDiffOn x_N p₀ q₀ L
  have hΦ_compl_inner := obataSphereMap_compl_inner_mfderiv x_N hu hhess hp₀ hgrad0 q₀ L
  obtain ⟨δ, Ψ_ext, hδ, hδ_le_pi, hΨ_ext_norm, hΨ_ext_exp, hΨ_ext_sm, hΨ_ext_hom⟩ :=
    exists_southChart_polar_extension x_N p₀ hq₀ L
  have hΨ_ext_isom : ∀ w ∈ Metric.ball (0 : TangentSpace (𝓡 (d + 1)) x_S) δ \ {0},
      ∀ u₁ u₂ : TangentSpace (𝓡 (d + 1)) x_S,
        inner ℝ (fderiv ℝ Ψ_ext w u₁) (fderiv ℝ Ψ_ext w u₂) = inner ℝ u₁ u₂ :=
    fun _ hw u₁ u₂ ↦ southChart_fderiv_isometry x_N q₀ Φ hΦ_compl_sm hΦ_compl_inner hδ_le_pi
      Ψ_ext hΨ_ext_norm hΨ_ext_exp hΨ_ext_sm hΨ_ext_hom hw u₁ u₂
  obtain ⟨A, hA_isom, hΨ_lin⟩ := southChart_linear_of_polar_isometry x_N q₀ hd hdim hδ
    Ψ_ext hΨ_ext_sm hΨ_ext_hom hΨ_ext_isom
  have hΦ_xS_sm : ContMDiffAt (𝓡 (d + 1)) I ∞ Φ x_S :=
    contMDiffAt_sphere_of_eq_exp_ball x_S q₀ Φ A hδ fun w hw ↦ by
      rw [← hΨ_lin w hw]
      exact (hΨ_ext_exp w ((mem_ball_zero_iff.mp hw).trans_le hδ_le_pi)).symm
  refine ⟨hΦ_xS_sm, fun ξ₁ ξ₂ ↦ ?_⟩
  have hev : (Φ ∘ expSS) =ᶠ[𝓝 0] (expMq ∘ A) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) fun w hw ↦ by
      dsimp only [Function.comp_apply]
      rw [← hΨ_lin w hw]
      exact (hΨ_ext_exp w ((mem_ball_zero_iff.mp hw).trans_le hδ_le_pi)).symm
  have heq_mf : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) I (Φ ∘ expSS) 0 =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) I (expMq ∘ A) 0 := hev.mfderiv_eq
  have hA_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S)
      𝓘(ℝ, TangentSpace I q₀) A 0 := (A.contMDiff (n := 1)).mdifferentiableAt one_ne_zero
  have hexpM0_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I q₀) I expMq (A 0) :=
    (hexpM_q0_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hexpS0_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) (𝓡 (d + 1)) expSS 0 :=
    (hexpS_S_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hA_mf : mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) 𝓘(ℝ, TangentSpace I q₀) A 0 = A := by
    rw [mfderiv_eq_fderiv]; exact ContinuousLinearMap.fderiv A
  have hexpSS0 : expSS 0 = x_S := riemannianExp_zero x_S
  have hΦ_0_diff : MDifferentiableAt (𝓡 (d + 1)) I Φ (expSS 0) := by
    rw [hexpSS0]; exact hΦ_xS_sm.mdifferentiableAt (by simp)
  rw [mfderiv_comp (0 : TangentSpace (𝓡 (d + 1)) x_S) hΦ_0_diff hexpS0_diff,
    mfderiv_comp (0 : TangentSpace (𝓡 (d + 1)) x_S) hexpM0_diff hA_diff,
    hA_mf] at heq_mf
  have h1 := DFunLike.congr_fun heq_mf ξ₁; have h2 := DFunLike.congr_fun heq_mf ξ₂
  change (mfderiv (𝓡 (d + 1)) I Φ (expSS 0))
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) (𝓡 (d + 1)) expSS 0 ξ₁) =
    mfderiv 𝓘(ℝ, TangentSpace I q₀) I expMq (A 0) (A ξ₁) at h1
  change (mfderiv (𝓡 (d + 1)) I Φ (expSS 0))
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) (𝓡 (d + 1)) expSS 0 ξ₂) =
    mfderiv 𝓘(ℝ, TangentSpace I q₀) I expMq (A 0) (A ξ₂) at h2
  rw [hexpSS0, A.map_zero] at h1 h2
  dsimp only [expSS, expMq] at h1 h2
  rw [mfderiv_riemannianExp_apply_zero] at h1 h2
  have hm1 : (mfderiv (𝓡 (d + 1)) I Φ x_S)
      ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) (𝓡 (d + 1))
        (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_S) 0) ξ₁) =
      (mfderiv (𝓡 (d + 1)) I Φ x_S) ξ₁ :=
    congrArg (mfderiv (𝓡 (d + 1)) I Φ x_S)
      (mfderiv_riemannianExp_apply_zero (I := 𝓡 (d + 1))
        (M := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_S ξ₁)
  have hm2 : (mfderiv (𝓡 (d + 1)) I Φ x_S)
      ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x_S) (𝓡 (d + 1))
        (riemannianExp (𝓡 (d + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_S) 0) ξ₂) =
      (mfderiv (𝓡 (d + 1)) I Φ x_S) ξ₂ :=
    congrArg (mfderiv (𝓡 (d + 1)) I Φ x_S)
      (mfderiv_riemannianExp_apply_zero (I := 𝓡 (d + 1))
        (M := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) x_S ξ₂)
  have hΦ_xS : Φ x_S = q₀ := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have htr_q0 : ∀ (q : M) (hq : q = q₀) (w₁ w₂ : TangentSpace I q),
      @inner ℝ (TangentSpace I q) _ w₁ w₂ = @inner ℝ (TangentSpace I q₀) _ w₁ w₂ := by
    rintro q rfl _ _; rfl
  exact ((congrArg₂ (inner ℝ) (hm1.symm.trans h1) (hm2.symm.trans h2)).trans
    (htr_q0 _ hΦ_xS _ _)).trans (hA_isom ξ₁ ξ₂)

/-- **Normalized Obata spherical rigidity theorem (`c = 1`)**: a compact, connected,
boundaryless, Hausdorff smooth Riemannian `(d + 1)`-manifold (`1 ≤ d`) admitting a smooth
nonconstant function `u` solving `Hess u = -u g` is globally smoothly isometric to the unit
round `(d + 1)`-sphere. -/
theorem exists_riemannianIsometry_unitSphere_of_hessian_eq_neg_inner
    [ConnectedSpace M] {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hnc : ∃ x y : M, u x ≠ u y)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w) :
    Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) M) := by
  classical
  have hdim2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨p₀, hp₀, hgrad0⟩ := exists_globalMax_pos hdim2 hu hnc hhess
  obtain ⟨q₀, hq₀⟩ := exists_antipodal_focal_point_of_hessian_eq_neg_inner hdim2 hu hhess hp₀ hgrad0
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  let x_N : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := obataNorthPole d
  let x_S : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := -x_N
  have hfin_eq : ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (q : M),
      Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) y) = Module.finrank ℝ (TangentSpace I q) :=
    fun _ _ ↦ by rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin, hdim]
  let L : TangentSpace (𝓡 (d + 1)) x_N ≃ₗᵢ[ℝ] TangentSpace I p₀ :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) x_N)).reindex
      (finCongr (hfin_eq x_N p₀))).repr.trans (stdOrthonormalBasis ℝ (TangentSpace I p₀)).repr.symm
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → M := obataSphereMap d x_N p₀ q₀ L
  have hΦ_expN := obataSphereMap_expN x_N p₀ q₀ L
  have hΦ_compl_sm := obataSphereMap_compl_contMDiffOn x_N p₀ q₀ L
  have hΦ_compl_inner := obataSphereMap_compl_inner_mfderiv x_N hu hhess hp₀ hgrad0 q₀ L
  obtain ⟨hΦ_xS_sm, hΦ_xS_inner⟩ :=
    obataSphereMap_neg_northPole_props x_N hd hdim hu hhess hp₀ hgrad0 hq₀ L
  have hΦ_sm : ContMDiff (𝓡 (d + 1)) I ∞ Φ := fun y ↦ by
    rcases eq_or_ne y x_S with rfl | hy; · exact hΦ_xS_sm
    · exact (hΦ_compl_sm y hy).contMDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hΦ_inner : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      ∀ ξ₁ ξ₂ : TangentSpace (𝓡 (d + 1)) y,
        inner ℝ (mfderiv (𝓡 (d + 1)) I Φ y ξ₁) (mfderiv (𝓡 (d + 1)) I Φ y ξ₂) =
          inner ℝ ξ₁ ξ₂ := fun y ξ₁ ξ₂ ↦ by
    rcases eq_or_ne y x_S with rfl | hy; · exact hΦ_xS_inner ξ₁ ξ₂
    · exact hΦ_compl_inner y hy ξ₁ ξ₂
  have hΦ_inv : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      (mfderiv (𝓡 (d + 1)) I Φ y).IsInvertible := by
    intro y; have hinj : Injective (mfderiv (𝓡 (d + 1)) I Φ y).toLinearMap := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      change (mfderiv (𝓡 (d + 1)) I Φ y) ξ = 0 at hξ
      have h := hΦ_inner y ξ ξ; rw [hξ, inner_zero_left, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_eq y (Φ y))).mp hinj⟩)
        |>.toContinuousLinearEquiv, rfl⟩
  have hΦ_loc : IsLocalDiffeomorph (𝓡 (d + 1)) I ∞ Φ :=
    isLocalDiffeomorph_of_mfderiv_eq hΦ_sm (WithTop.coe_le_coe.mpr le_top) hΦ_inv
  have hcov : IsCoveringMap Φ := isLocalHomeomorph_iff_isCoveringMap.mp hΦ_loc.isLocalHomeomorph
  have hfiber_p0 : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      Φ y = p₀ → y = x_N := by
    intro y hy; rcases eq_or_ne y x_S with rfl | hne_S
    · dsimp only [Φ, obataSphereMap] at hy
      rw [dite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hy
      have _ : Nontrivial (TangentSpace I p₀) :=
        Module.nontrivial_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace, hdim]; omega)
      obtain ⟨v₀, hv₀⟩ := exists_norm_eq (E := TangentSpace I p₀) zero_le_one
      have hu_q0 : u q₀ = -u p₀ := by
        rw [← hq₀ v₀ hv₀, (u_and_mgradient_riemannianExp_smul_of_mgradient_eq_zero hu hhess hgrad0
          hv₀ Real.pi).1, Real.cos_pi, mul_neg_one]
      linarith [show u q₀ = u p₀ from congrArg u hy]
    · obtain ⟨v, hv_mem, hvy⟩ := riemannianExp_sphere_surjOn_compl_neg (n := d + 1) x_N hne_S
      rw [← hvy] at hy
      have hhy := (hΦ_expN v (mem_ball_zero_iff.mp hv_mem)).symm.trans hy
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [← hvy, riemannianExp_zero]
      · exfalso
        have hLv_pos : 0 < ‖L v‖ := by rw [L.norm_map]; exact norm_pos_iff.mpr hv0
        have hLv_lt : ‖L v‖ < Real.pi := by rw [L.norm_map]; exact mem_ball_zero_iff.mp hv_mem
        have hLv_unit : ‖‖L v‖⁻¹ • L v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLv_pos, inv_mul_cancel₀ hLv_pos.ne']
        have hu_val := (u_and_mgradient_riemannianExp_smul_of_mgradient_eq_zero hu hhess hgrad0
          hLv_unit ‖L v‖).1
        rw [smul_inv_smul₀ hLv_pos.ne', hhy] at hu_val
        have hcos_lt : Real.cos ‖L v‖ < 1 := by
          calc Real.cos ‖L v‖ < Real.cos 0 :=
                Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hLv_pos.le, hLv_lt.le⟩ hLv_pos
            _ = 1 := Real.cos_zero
        nlinarith
  have hΦ_inj : Injective Φ := fun y₁ y₂ heq ↦ by
    obtain ⟨ν⟩ := hcov.nonempty_fiber_equiv (Φ y₁) p₀
    have hsub : Subsingleton (Φ ⁻¹' {p₀}) :=
      ⟨fun a b ↦ Subtype.ext ((hfiber_p0 a.1 a.2).trans (hfiber_p0 b.1 b.2).symm)⟩
    have hsub_y : Subsingleton (Φ ⁻¹' {Φ y₁}) := ν.subsingleton
    exact congrArg Subtype.val (@Subsingleton.elim _ hsub_y ⟨y₁, rfl⟩ ⟨y₂, heq.symm⟩)
  have hΦ_bij : Bijective Φ := ⟨hΦ_inj, hcov.surjective⟩
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ≃ₘ^∞⟮𝓡 (d + 1), I⟯ M :=
    hΦ_loc.diffeomorphOfBijective hΦ_bij
  exact ⟨{ toDiffeomorph := ψ, inner_mfderiv' := fun y ξ₁ ξ₂ ↦ (by
    rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective hΦ_loc hΦ_bij]; exact hΦ_inner y ξ₁ ξ₂) }⟩

/-- **Obata's spherical rigidity theorem**: a compact, connected, boundaryless, Hausdorff smooth
Riemannian `(d + 1)`-manifold (`1 ≤ d`) admitting a smooth nonconstant function `u` solving
`Hess u = -c u g` for some `c > 0` is globally smoothly isometric to the round `(d + 1)`-sphere
of radius `1 / √c`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq_neg_mul_inner
    [ConnectedSpace M] {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {c : ℝ} (hc : 0 < c)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hnc : ∃ x y : M, u x ≠ u y)
    (hhess : ∀ (x : M) (v w : TangentSpace I x),
      hessian I u x v w = -c * u x * inner ℝ v w) :
    Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g₁ := gM.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let _ : T2Space (TauCeti.WithMetric g₁) := (TauCeti.WithMetric.homeomorph g₁).symm.t2Space
  let _ : ConnectedSpace (TauCeti.WithMetric g₁) :=
    (TauCeti.WithMetric.homeomorph g₁).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph g₁).symm.continuous
  let u₁ : TauCeti.WithMetric g₁ → ℝ := u ∘ TauCeti.WithMetric.ofWithMetric
  have hu₁ : ContMDiff I 𝓘(ℝ) ∞ u₁ := hu.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have hnc₁ : ∃ x y : TauCeti.WithMetric g₁, u₁ x ≠ u₁ y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨TauCeti.WithMetric.toWithMetric g₁ x, TauCeti.WithMetric.toWithMetric g₁ y, hxy⟩
  have hhess₁ : ∀ (z : TauCeti.WithMetric g₁) (v w : TangentSpace I z),
      hessian I u₁ z v w = -u₁ z * inner ℝ v w := by
    intro z v w
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I 2 (TauCeti.WithMetric g₁) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I 2 (TauCeti.WithMetric gM) := IsManifold.of_le (n := ∞) (by simp)
    let v' : TangentSpace I z.ofWithMetric := mfderiv I I TauCeti.WithMetric.ofWithMetric z v
    let w' : TangentSpace I z.ofWithMetric := mfderiv I I TauCeti.WithMetric.ofWithMetric z w
    have hresc := TauCeti.WithMetric.hessian_rescale (g := gM) (n := ∞)
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) contMDiff_const (fun _ ↦ hc)
      (hu.contMDiffAt.of_le (by simp)) v' w'
    rw [TauCeti.WithMetric.hessian_comp_ofWithMetric (g := gM) (n := ∞)
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) (hu.contMDiffAt.of_le (by simp))] at hresc
    have htv : mfderiv I I (TauCeti.WithMetric.toWithMetric g₁) z.ofWithMetric v' = v := by
      dsimp only [v']
      rw [TauCeti.WithMetric.mfderiv_toWithMetric, TauCeti.WithMetric.mfderiv_ofWithMetric]
      rfl
    have htw : mfderiv I I (TauCeti.WithMetric.toWithMetric g₁) z.ofWithMetric w' = w := by
      dsimp only [w']
      rw [TauCeti.WithMetric.mfderiv_toWithMetric, TauCeti.WithMetric.mfderiv_ofWithMetric]
      rfl
    have htz : TauCeti.WithMetric.toWithMetric g₁ z.ofWithMetric = z := rfl
    have hconst_d : mvfderiv I (fun _ : M ↦ c) z.ofWithMetric = 0 :=
      mvfderiv_const (I := I) (x := z.ofWithMetric) c
    have h_lhs : hessian I (u ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric g₁ z.ofWithMetric)
          (mfderiv I I (TauCeti.WithMetric.toWithMetric g₁) z.ofWithMetric v')
          (mfderiv I I (TauCeti.WithMetric.toWithMetric g₁) z.ofWithMetric w') =
        hessian I u₁ z v w := by
      rw [htz, htv, htw]
    rw [h_lhs, hconst_d] at hresc
    simp only [zero_apply, zero_mul, add_zero, mgradient_const, Pi.zero_apply] at hresc
    have h0_inner : (let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨gM.toRiemannianMetric⟩;
        @inner ℝ (TangentSpace I z.ofWithMetric) _ 0 (mgradient I u z.ofWithMetric)) = 0 := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
      exact inner_zero_left (𝕜 := ℝ) (mgradient I u z.ofWithMetric)
    have hhess_gM : (let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨gM.toRiemannianMetric⟩;
        let : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        hessian I u z.ofWithMetric v' w') = hessian I u z.ofWithMetric v' w' := by
      have hiso : TauCeti.IsLocalRiemannianIsometry I I
          (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gM → M) :=
        ⟨TauCeti.WithMetric.contMDiff_ofWithMetric,
          fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ _,
            (TauCeti.WithMetric.mfderiv_ofWithMetric y).symm⟩,
          fun y a b ↦ by
            rw [TauCeti.WithMetric.inner_def,
              ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
            rfl⟩
      have h1 := hiso.hessian_comp (x := TauCeti.WithMetric.toWithMetric gM z.ofWithMetric)
        (hu.contMDiffAt.of_le (by simp))
        (mfderiv I I (TauCeti.WithMetric.toWithMetric gM) z.ofWithMetric v')
        (mfderiv I I (TauCeti.WithMetric.toWithMetric gM) z.ofWithMetric w')
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric, TauCeti.WithMetric.mfderiv_toWithMetric] at h1
      change hessian I (u ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric gM z.ofWithMetric) v' w' =
        hessian I u z.ofWithMetric v' w' at h1
      have h2 := TauCeti.WithMetric.hessian_comp_ofWithMetric (g := gM) (n := ∞)
        (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) (hu.contMDiffAt.of_le (by simp)) v' w'
      rw [TauCeti.WithMetric.mfderiv_toWithMetric] at h2
      change hessian I (u ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric gM z.ofWithMetric) v' w' = _ at h2
      exact h2.symm.trans h1
    rw [h0_inner, zero_mul, sub_zero, mul_zero, sub_zero, hhess_gM, hhess z.ofWithMetric v' w']
      at hresc
    rw [hresc, TauCeti.WithMetric.inner_def, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    dsimp only [u₁, Function.comp_apply]
    change -c * u z.ofWithMetric * inner ℝ v' w' = -u z.ofWithMetric * (c * inner ℝ v' w')
    ring
  obtain ⟨Φ₁⟩ :=
    exists_riemannianIsometry_unitSphere_of_hessian_eq_neg_inner hd hdim hu₁ hnc₁ hhess₁
  set r : ℝ := 1 / Real.sqrt c; have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hc)
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    r hr
  let ψ : TauCeti.WithMetric gS ≃ₘ^∞⟮𝓡 (d + 1), I⟯ M :=
    ((TauCeti.WithMetric.diffeomorph gS ∞).trans Φ₁.toDiffeomorph).trans
      (TauCeti.WithMetric.diffeomorph g₁ ∞)
  refine ⟨{ toDiffeomorph := ψ, inner_mfderiv' := fun z v w ↦ ?_ }⟩
  have hψ_eq : ⇑ψ = TauCeti.WithMetric.ofWithMetric ∘ Φ₁ ∘ TauCeti.WithMetric.ofWithMetric := by
    change ⇑(TauCeti.WithMetric.diffeomorph g₁ ∞) ∘ ⇑Φ₁ ∘ ⇑(TauCeti.WithMetric.diffeomorph gS ∞) = _
    rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.coe_diffeomorph]
  let v₁ : TangentSpace (𝓡 (d + 1)) z.ofWithMetric :=
    mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric z v
  let w₁ : TangentSpace (𝓡 (d + 1)) z.ofWithMetric :=
    mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric z w
  let dv₁ := mfderiv I I TauCeti.WithMetric.ofWithMetric (Φ₁ z.ofWithMetric)
    (mfderiv (𝓡 (d + 1)) I Φ₁ z.ofWithMetric v₁)
  let dw₁ := mfderiv I I TauCeti.WithMetric.ofWithMetric (Φ₁ z.ofWithMetric)
    (mfderiv (𝓡 (d + 1)) I Φ₁ z.ofWithMetric w₁)
  have hΦ₁_inner : c * inner ℝ dv₁ dw₁ = inner ℝ v₁ w₁ := by
    have h1 := Φ₁.inner_mfderiv z.ofWithMetric v₁ w₁
    rwa [TauCeti.WithMetric.inner_def, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h1
  have hr_sq : r ^ 2 = c⁻¹ := by dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt hc.le, one_div]
  have hΦ₁_diff : MDifferentiableAt (𝓡 (d + 1)) I Φ₁ z.ofWithMetric :=
    Φ₁.contMDiff.mdifferentiableAt (by simp)
  have hcomp_mf : mfderiv (𝓡 (d + 1)) I (TauCeti.WithMetric.ofWithMetric ∘ Φ₁) z.ofWithMetric =
      (mfderiv I I TauCeti.WithMetric.ofWithMetric (Φ₁ z.ofWithMetric)).comp
        (mfderiv (𝓡 (d + 1)) I Φ₁ z.ofWithMetric) :=
    mfderiv_comp z.ofWithMetric
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (Φ₁ z.ofWithMetric)).mdifferentiableAt
      hΦ₁_diff
  change inner ℝ (mfderiv (𝓡 (d + 1)) I ψ z v) (mfderiv (𝓡 (d + 1)) I ψ z w) = inner ℝ v w
  rw [hψ_eq, ← Function.comp_assoc, TauCeti.WithMetric.mfderiv_comp_ofWithMetric _ z, hcomp_mf]
  change inner ℝ dv₁ dw₁ = inner ℝ v w
  rw [TauCeti.WithMetric.inner_def, TauCeti.sphereRoundMetricOfRadius_inner]
  change inner ℝ dv₁ dw₁ = r ^ 2 * inner ℝ v₁ w₁
  rw [hr_sq, ← hΦ₁_inner, inv_mul_cancel_left₀ hc.ne']

/-- **Obata's rigidity theorem for the first Laplace–Beltrami eigenvalue**: under the Ricci
curvature lower bound `Ric ≥ d c g` (`c > 0`), a compact, connected, boundaryless, Hausdorff smooth
Riemannian `(d + 1)`-manifold (`1 ≤ d`) admitting a smooth nonconstant eigenfunction
`Δ u = -(d + 1) c u` is globally smoothly isometric to the round `(d + 1)`-sphere of radius
`1 / √c`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq_neg_mul
    [ConnectedSpace M] {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {c : ℝ} (hc : 0 < c)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * c * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hnc : ∃ x y : M, u x ≠ u y)
    (heig : ∀ x : M, laplaceBeltrami I u x = -(Module.finrank ℝ E : ℝ) * c * u x) :
    Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc)))) M) := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq_neg_mul_inner
    hd hdim hc hu hnc (hessian_eq_neg_mul_inner_of_laplaceBeltrami_eq_neg_mul hu heig hRic)

/-- **Concrete witness on the round unit `2`-sphere**: on `Metric.sphere (0 : EuclideanSpace ℝ
(Fin 3)) 1` (`d = 1`, `c = 1`), the first coordinate function `u p = (p : EuclideanSpace ℝ
(Fin 3)) 0` is smooth, nonconstant, satisfies `Hess u = -1 · u · g` and `Δ u = -2 · 1 · u`, and
realizes the global spherical isometry to `WithMetric (sphereRoundMetricOfRadius (1 / √1) _)`. -/
theorem unitTwoSphere_obataRigidity_witness :
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun p ↦ (p : EuclideanSpace ℝ (Fin 3)) 0
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u ∧
    (∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u x ≠ u y) ∧
    (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) u x v w = -1 * u x * inner ℝ v w) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      laplaceBeltrami (𝓡 2) u x =
        -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * 1 * u x) ∧
    Nonempty (RiemannianIsometry (𝓡 2) (𝓡 2)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  let E₃ := EuclideanSpace ℝ (Fin 3); let S₂ := sphere (0 : E₃) 1
  let b := EuclideanSpace.basisFun (Fin 3) ℝ; let e₀ : E₃ := b 0
  let u : S₂ → ℝ := fun p ↦ (p : E₃) 0; let inner_fn : S₂ → ℝ := fun q ↦ inner ℝ e₀ (q : E₃)
  have hu_eq : u = inner_fn := funext fun p ↦ by
    dsimp only [u, inner_fn, e₀, b]; rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  have hinner_sm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ inner_fn :=
    ((innerSL ℝ e₀).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have hu_sm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u := hu_eq ▸ hinner_sm
  let p₀ : S₂ := ⟨e₀, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  have hnc : ∃ x y : S₂, u x ≠ u y := ⟨p₀, -p₀, by
    have hp1 : u p₀ = 1 := by simp [u, p₀, e₀, b]
    have hp2 : u (-p₀) = -1 := by change -(p₀ : E₃).ofLp 0 = -1; simp [p₀, e₀, b]
    rw [hp1, hp2]; norm_num⟩
  have hhess : ∀ (x : S₂) (v w : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) u x v w = -1 * u x * inner ℝ v w := by
    intro x v w; rw [hessian_def, hu_eq]
    have hgrad_sm : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y ↦ (⟨y, mgradient (𝓡 2) inner_fn y⟩ : TangentBundle (𝓡 2) S₂)) :=
      contMDiff_mgradient hinner_sm
    have hcov_eq : leviCivitaConnection (𝓡 2) S₂ (fun y : S₂ ↦ mgradient (𝓡 2) inner_fn y) x v =
        (-inner_fn x) • v := by
      refine ext_inner_right ℝ fun z ↦ ?_
      have heq_f : (fun y : S₂ ↦ mvfderiv (𝓡 2) ((↑) : S₂ → E₃) y (mgradient (𝓡 2) inner_fn y)) =
          fun y : S₂ ↦ e₀ - inner ℝ e₀ (y : E₃) • (y : E₃) :=
        funext fun y ↦ TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere e₀ y
      have hι_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E₃) ((↑) : S₂ → E₃) x :=
        (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
      have hh_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ) inner_fn x :=
        hinner_sm.mdifferentiableAt (by simp)
      have hd_amb : mvfderiv (𝓡 2)
          (fun y : S₂ ↦ mvfderiv (𝓡 2) ((↑) : S₂ → E₃) y (mgradient (𝓡 2) inner_fn y)) x v =
          -(inner ℝ (mgradient (𝓡 2) inner_fn x) v • (x : E₃) +
            inner ℝ e₀ (x : E₃) • mvfderiv (𝓡 2) ((↑) : S₂ → E₃) x v) := by
        rw [heq_f]
        change mvfderiv (𝓡 2) (fun y : S₂ ↦ e₀ - (inner_fn • Subtype.val) y) x v = _
        rw [mvfderiv_fun_sub mdifferentiableAt_const (hh_diff.smul hι_diff), mvfderiv_const]
        change (0 - mvfderiv (𝓡 2) (fun y : S₂ ↦ inner_fn y • (y : E₃)) x) v = _
        rw [mvfderiv_fun_smul hh_diff hι_diff]
        simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          inner_mgradient]; rw [add_comm]
      have hlc_eq := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)
        (M := S₂)).inner_apply_eq_inner_mvfderiv (contMDiff_coe_sphere (m := 2) x)
        inner_tangentSpace_sphere
        (FiberBundle.mdifferentiableAt_extend (𝓡 2) (EuclideanSpace ℝ (Fin 2)) v)
        (hgrad_sm.mdifferentiableAt (by simp)) (w := z)
      rw [FiberBundle.extend_apply_self] at hlc_eq
      rw [hlc_eq, hd_amb]
      simp only [inner_neg_left, inner_add_left, real_inner_smul_left]
      rw [TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, ← TauCeti.inner_tangentSpace_sphere]
      dsimp only [inner_fn]; ring
    rw [hcov_eq, real_inner_smul_left]; ring
  have heig : ∀ x : S₂, laplaceBeltrami (𝓡 2) u x =
      -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * 1 * u x := fun x ↦ by
    rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hhess x)]; ring
  have _ : ConnectedSpace S₂ := TauCeti.connectedSpace_euclideanSphere (by decide)
  exact ⟨hu_sm, hnc, hhess, heig,
    exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq_neg_mul_inner
      (d := 1) le_rfl (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) one_pos hu_sm hnc hhess⟩

end Riemannian

end
