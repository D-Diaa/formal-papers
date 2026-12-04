/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.LinearAlgebra.Matrix.BlockGershgorinExt
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hurwitz Openness, Nonlinear Exponential Stability Equivalence, and Riemannian Flows

This module establishes quantitative operator-norm openness of Hurwitz stability, the forward and
converse characterization of nonlinear local exponential stability on finite-dimensional real normed
spaces, and the intrinsic covariant linearization equivalence for local exponential stability of
autonomous vector fields on boundaryless Riemannian manifolds.

## Main declarations

* `ContinuousLinearMap.IsHurwitzStable.of_norm_sub_lt`,
  `ContinuousLinearMap.isOpen_setOf_isHurwitzStable`, `Matrix.isOpen_setOf_isHurwitzStable`.
* `ODE.IsLocallyExponentiallyStableAt`, `ODE.eventually_ne_zero_of_hasFDerivAt_bijective`,
  `ODE.isLocallyExponentiallyStableAt_of_isHurwitzStable`,
  `ODE.IsLocallyExponentiallyStableAt.isHurwitzStable`,
  `ODE.isLocallyExponentiallyStableAt_iff_isHurwitzStable`.
* `Dynamics.extChartVectorField`, `Dynamics.covariantDerivative_eq_conj_fderiv_extChartVectorField`,
  `Dynamics.leviCivitaConnection_eq_conj_fderiv_extChartVectorField`,
  `Dynamics.eventually_ne_zero_of_bijective_leviCivitaConnection`.
* `Dynamics.IsLocallyExponentiallyStableEquilibrium`,
  `Dynamics.exists_riemannianEDist_extChartAt_biLipschitz`,
  `Dynamics.isLocallyExponentiallyStableEquilibrium_iff_isHurwitzStable`,
  `Dynamics.withMetricVectorField`,
  `Dynamics.isLocallyExponentiallyStableEquilibrium_withMetric_iff_isHurwitzStable`.
* `Dynamics.nonlinearSpiralSinkField`, `Dynamics.nonlinearCenterCubicField`,
  `Dynamics.isLocallyExponentiallyStableEquilibrium_nonlinearSpiralSinkField`,
  `Dynamics.not_isLocallyExponentiallyStableEquilibrium_nonlinearCenterCubicField`.
-/

public section

open Bundle Filter Manifold NormedSpace Polynomial Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

/-! ### 1. Quantitative Hurwitz Perturbation Ball and Openness -/

namespace ContinuousLinearMap

section HurwitzPerturbationInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma lyapunovBilinForm_sub_right {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) (x y₁ y₂ : H) :
    B.lyapunovBilinForm x (y₁ - y₂) = B.lyapunovBilinForm x y₁ - B.lyapunovBilinForm x y₂ := by
  rw [sub_eq_add_neg, hB.lyapunovBilinForm_add_right, ← neg_one_smul ℝ y₂,
    lyapunovBilinForm_smul_right]; ring

/-- **Quantitative Lyapunov perturbation ball for Hurwitz stability**: on a finite-dimensional real
inner product space `H`, if `B : H →L[ℝ] H` is Hurwitz stable and `c₂ > 0` satisfies
`|B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖` for all `u, v : H`, then every operator
`A : H →L[ℝ] H` with `‖A - B‖ < 1 / (4 * c₂)` is Hurwitz stable. -/
theorem IsHurwitzStable.of_norm_sub_lt {B A : H →L[ℝ] H} (hB : B.IsHurwitzStable) {c₂ : ℝ}
    (hc₂ : 0 < c₂) (hub : ∀ u v : H, |B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖)
    (hAB : ‖A - B‖ < 1 / (4 * c₂)) : A.IsHurwitzStable := by
  rw [isHurwitzStable_iff]; intro s hs
  obtain ⟨w, hw_ne, hw_eq⟩ := (A.aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero s).mp hs
  set u : H := (WithLp.ofLp w).1; set v : H := (WithLp.ofLp w).2
  have hnorm_w : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  have hw_sq_pos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := hnorm_w ▸ pow_pos (norm_pos_iff.mpr hw_ne) 2
  have hw_prod := congrArg WithLp.ofLp hw_eq
  rw [ofLp_complexShift_apply] at hw_prod
  have hAu : A u = s.re • u - s.im • v := by
    have h1 : A u - s.re • u + s.im • v = 0 := congrArg Prod.fst hw_prod
    calc A u = (A u - s.re • u + s.im • v) + (s.re • u - s.im • v) := by abel
      _ = s.re • u - s.im • v := by rw [h1, zero_add]
  have hAv : A v = s.re • v + s.im • u := by
    have h2 : A v - s.re • v - s.im • u = 0 := congrArg Prod.snd hw_prod
    calc A v = (A v - s.re • v - s.im • u) + (s.re • v + s.im • u) := by abel
      _ = s.re • v + s.im • u := by rw [h2, zero_add]
  have hspec : 2 * B.lyapunovBilinForm u (A u) + 2 * B.lyapunovBilinForm v (A v) =
      2 * s.re * (B.lyapunovQuadratic u + B.lyapunovQuadratic v) := by
    rw [hAu, hAv, lyapunovBilinForm_sub_right hB, hB.lyapunovBilinForm_add_right,
      lyapunovBilinForm_smul_right, lyapunovBilinForm_smul_right, lyapunovBilinForm_smul_right,
      lyapunovBilinForm_smul_right, lyapunovBilinForm_symm B v u,
      ← lyapunovQuadratic_def, ← lyapunovQuadratic_def]; ring
  have hpert : ∀ x : H, 2 * B.lyapunovBilinForm x (A x) ≤ -(1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    rw [show A x = B x + (A - B) x by simp [sub_apply], hB.lyapunovBilinForm_add_right, mul_add,
      hB.two_mul_lyapunovBilinForm_apply]
    have h1 : B.lyapunovBilinForm x ((A - B) x) ≤ c₂ * ‖x‖ * ((1 / (4 * c₂)) * ‖x‖) :=
      ((le_abs_self _).trans (hub x _)).trans (mul_le_mul_of_nonneg_left
        (((A - B).le_opNorm x).trans (mul_le_mul_of_nonneg_right hAB.le (norm_nonneg x)))
        (by positivity))
    have h2 : c₂ * ‖x‖ * ((1 / (4 * c₂)) * ‖x‖) = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by field_simp [hc₂.ne']
    linarith
  have hsum_neg : 2 * s.re * (B.lyapunovQuadratic u + B.lyapunovQuadratic v) < 0 := by
    linarith [hpert u, hpert v]
  have hc₁ : 0 < (1 : ℝ) / (2 * (‖B‖ + 1)) := by positivity
  have hQ_pos : 0 < B.lyapunovQuadratic u + B.lyapunovQuadratic v := by
    nlinarith [hB.le_lyapunovQuadratic u, hB.le_lyapunovQuadratic v]
  nlinarith

end HurwitzPerturbationInner

section HurwitzOpenness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The set of Hurwitz-stable continuous linear operators on a finite-dimensional real normed space
is open in the operator-norm topology. -/
theorem isOpen_setOf_isHurwitzStable : IsOpen {A : E →L[ℝ] E | A.IsHurwitzStable} := by
  rw [Metric.isOpen_iff]; intro A hA
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
  let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
  have hB : B.IsHurwitzStable := (isHurwitzStable_conj_iff e A).mpr hA
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  let M : ℝ := ‖(e : E →L[ℝ] H)‖ * ‖(e.symm : H →L[ℝ] E)‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨1 / (4 * c₂ * M), by positivity, fun T hT ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hT
  let BT : H →L[ℝ] H := (e : E →L[ℝ] H).comp (T.comp (e.symm : H →L[ℝ] E))
  have hle : ‖BT - B‖ ≤ M * ‖T - A‖ := by
    rw [show BT - B = (e : E →L[ℝ] H).comp ((T - A).comp (e.symm : H →L[ℝ] E)) by
      ext x; simp [BT, B]]
    calc ‖(e : E →L[ℝ] H).comp ((T - A).comp (e.symm : H →L[ℝ] E))‖
        ≤ ‖(e : E →L[ℝ] H)‖ * (‖T - A‖ * ‖(e.symm : H →L[ℝ] E)‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ M * ‖T - A‖ := by dsimp [M]; nlinarith [norm_nonneg (T - A)]
  have hEq : M * (1 / (4 * c₂ * M)) = 1 / (4 * c₂) := by field_simp [hM.ne', hc₂.ne']
  have hBT_lt : ‖BT - B‖ < 1 / (4 * c₂) :=
    hle.trans_lt (by simpa only [hEq] using mul_lt_mul_of_pos_left hT hM)
  exact (isHurwitzStable_conj_iff e T).mp (hB.of_norm_sub_lt hc₂ hub hBT_lt)

/-- Hurwitz stability is stable under small operator-norm perturbations (`𝓝` filter form). -/
theorem IsHurwitzStable.eventually_nhds {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) :
    ∀ᶠ T in 𝓝 A, T.IsHurwitzStable :=
  isOpen_setOf_isHurwitzStable.mem_nhds hA

end HurwitzOpenness

end ContinuousLinearMap

namespace Matrix

section MatrixHurwitzOpenness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of Hurwitz-stable real square matrices is open in `Matrix ι ι ℝ`. -/
theorem isOpen_setOf_isHurwitzStable : IsOpen {M : Matrix ι ι ℝ | M.IsHurwitzStable} := by
  let φ : Matrix ι ι ℝ → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun M ↦
    LinearMap.toContinuousLinearMap M.mulVecLin
  have hpre : {M : Matrix ι ι ℝ | M.IsHurwitzStable} =
      φ ⁻¹' {A : (ι → ℝ) →L[ℝ] (ι → ℝ) | A.IsHurwitzStable} := by ext M; simp [φ]
  rw [hpre, isOpen_iff_mem_nhds]
  intro M hM
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOf_isHurwitzStable (E := ι → ℝ)) (φ M) (by simpa [φ] using hM)
  let n : ℕ := Fintype.card ι + 1
  have hn : 0 < (n : ℝ) := by positivity
  have hnhds : {N : Matrix ι ι ℝ | ∀ i j : ι, |N i j - M i j| < r / n} ∈ 𝓝 M := by
    have hset : {N : Matrix ι ι ℝ | ∀ i j : ι, |N i j - M i j| < r / n} =
        ⋂ i : ι, ⋂ j : ι, {N : Matrix ι ι ℝ | dist (N i j) (M i j) < r / n} := by
      ext N; simp [Real.dist_eq]
    rw [hset]
    refine Filter.iInter_mem.mpr fun i ↦ Filter.iInter_mem.mpr fun j ↦ ?_
    have hcont_ij : Continuous (fun N : Matrix ι ι ℝ ↦ N i j) :=
      (continuous_apply j).comp (continuous_apply i : Continuous (fun N : Matrix ι ι ℝ ↦ N i))
    exact hcont_ij.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (M i j) (div_pos hr hn))
  refine Filter.mem_of_superset hnhds fun N hN ↦ ?_
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : ‖φ N - φ M‖ ≤ (Fintype.card ι : ℝ) * (r / n) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hcomp : ((φ N - φ M) v) i = ∑ j : ι, (N i j - M i j) * v j := by
      simp [φ, Matrix.mulVec, dotProduct, sub_mul]
    rw [hcomp, Real.norm_eq_abs]
    calc |∑ j : ι, (N i j - M i j) * v j|
        ≤ ∑ j : ι, |(N i j - M i j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |N i j - M i j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : ι, (r / n) * ‖v‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hN i j).le (norm_le_pi_norm v j) (abs_nonneg _) (div_pos hr hn).le
      _ = (Fintype.card ι : ℝ) * (r / n) * ‖v‖ := by simp [Finset.sum_const, mul_assoc]
  refine hle.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ hn]
  have : (Fintype.card ι : ℝ) < n := by dsimp [n]; push_cast; linarith
  nlinarith

/-- Hurwitz stability of a real square matrix is stable under small entrywise perturbations. -/
theorem IsHurwitzStable.eventually_nhds {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    ∀ᶠ N in 𝓝 M, N.IsHurwitzStable :=
  isOpen_setOf_isHurwitzStable.mem_nhds hM

end MatrixHurwitzOpenness

end Matrix

/-! ### 2. Forward and Converse Nonlinear Local Exponential Stability on Normed Spaces -/

namespace ODE

section NormedSpaceStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous vector field `f : E → E` on a real normed space is **locally exponentially stable
at `x₀`** if `f x₀ = 0` and there exist `δ > 0`, `K ≥ 1`, and `α > 0` such that from every initial
state `y₀ ∈ Metric.ball x₀ δ`, at least one forward integral curve `y` on `[0, ∞)` exists and every
forward integral curve `y` on `[0, ∞)` starting at `y₀` satisfies
`‖y t - x₀‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x₀‖` for all `t ≥ 0`. -/
def IsLocallyExponentiallyStableAt (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ 1, ∃ α > 0, ∀ y₀ ∈ Metric.ball x₀ δ,
    (∃ y : ℝ → E, y 0 = y₀ ∧ IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0)) ∧
    ∀ y : ℝ → E, y 0 = y₀ → IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0) →
      ∀ t ≥ 0, ‖y t - x₀‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x₀‖

theorem isLocallyExponentiallyStableAt_def (f : E → E) (x₀ : E) :
    IsLocallyExponentiallyStableAt f x₀ =
      (f x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ 1, ∃ α > 0, ∀ y₀ ∈ Metric.ball x₀ δ,
        (∃ y : ℝ → E, y 0 = y₀ ∧ IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0)) ∧
        ∀ y : ℝ → E, y 0 = y₀ → IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0) →
          ∀ t ≥ 0, ‖y t - x₀‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x₀‖) := by rfl

@[grind =]
theorem isLocallyExponentiallyStableAt_iff {f : E → E} {x₀ : E} :
    IsLocallyExponentiallyStableAt f x₀ ↔
      f x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ 1, ∃ α > 0, ∀ y₀ ∈ Metric.ball x₀ δ,
        (∃ y : ℝ → E, y 0 = y₀ ∧ IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0)) ∧
        ∀ y : ℝ → E, y 0 = y₀ → IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0) →
          ∀ t ≥ 0, ‖y t - x₀‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x₀‖ := by rfl

private noncomputable def radialClampZero (r : ℝ) (u : E) : E :=
  if ‖u‖ ≤ r then u else (r / ‖u‖) • u

private lemma norm_radialClampZero_le {r : ℝ} (hr : 0 < r) (u : E) :
    ‖radialClampZero r u‖ ≤ r := by
  dsimp [radialClampZero]; split_ifs with hu
  · exact hu
  · have hpos : 0 < ‖u‖ := hr.trans (lt_of_not_ge hu)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpos), div_mul_cancel₀ _ hpos.ne']

private lemma norm_radialClampZero_sub_le_cross {r : ℝ} {u v : E} (hu : ‖u‖ ≤ r) (hv : r < ‖v‖) :
    ‖u - (r / ‖v‖) • v‖ ≤ 2 * ‖u - v‖ := by
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (norm_nonneg u) (hu.trans_lt hv)
  have hsplit : u - (r / ‖v‖) • v = (u - v) + ((‖v‖ - r) / ‖v‖) • v := by
    rw [show (‖v‖ - r) / ‖v‖ = (1 : ℝ) - r / ‖v‖ by field_simp [hv_pos.ne'], sub_smul, one_smul]
    abel
  have hterm : ‖((‖v‖ - r) / ‖v‖) • v‖ = ‖v‖ - r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (sub_pos.mpr hv) hv_pos),
      div_mul_cancel₀ _ hv_pos.ne']
  have htri : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by simpa only [norm_sub_rev] using norm_sub_norm_le v u
  linarith [hsplit ▸ norm_add_le (u - v) (((‖v‖ - r) / ‖v‖) • v)]

private lemma norm_radialClampZero_sub_le {r : ℝ} (hr : 0 < r) (u v : E) :
    ‖radialClampZero r u - radialClampZero r v‖ ≤ 2 * ‖u - v‖ := by
  dsimp [radialClampZero]; by_cases hu : ‖u‖ ≤ r <;> by_cases hv : ‖v‖ ≤ r
  · simp only [hu, hv, ↓reduceIte]; linarith [norm_nonneg (u - v)]
  · simp only [hu, hv, ↓reduceIte]; exact norm_radialClampZero_sub_le_cross hu (lt_of_not_ge hv)
  · simp only [hu, hv, ↓reduceIte]; rw [norm_sub_rev, norm_sub_rev u v]
    exact norm_radialClampZero_sub_le_cross hv (lt_of_not_ge hu)
  · simp only [hu, hv, ↓reduceIte]
    have hu_pos : 0 < ‖u‖ := hr.trans (lt_of_not_ge hu)
    have hv_pos : 0 < ‖v‖ := hr.trans (lt_of_not_ge hv)
    have hsplit : (r / ‖u‖) • u - (r / ‖v‖) • v =
        (r / ‖u‖) • (u - v) + (r / ‖u‖ - r / ‖v‖) • v := by rw [smul_sub, sub_smul]; abel
    have hle1 : r / ‖u‖ ≤ 1 := (div_le_one hu_pos).mpr (lt_of_not_ge hu).le
    have h1 : ‖(r / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hu_pos)]
      nlinarith [norm_nonneg (u - v)]
    have h2 : ‖(r / ‖u‖ - r / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [show r / ‖u‖ - r / ‖v‖ = r * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by
          field_simp [hu_pos.ne', hv_pos.ne'],
        norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr,
        abs_of_pos (mul_pos hu_pos hv_pos), div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
      have hle2 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
      calc r * |‖v‖ - ‖u‖| / ‖u‖ = (r / ‖u‖) * |‖v‖ - ‖u‖| := by ring
        _ ≤ 1 * ‖u - v‖ := mul_le_mul hle1 hle2 (abs_nonneg _) zero_le_one
        _ = ‖u - v‖ := one_mul _
    linarith [hsplit ▸ norm_add_le ((r / ‖u‖) • (u - v)) ((r / ‖u‖ - r / ‖v‖) • v)]

end NormedSpaceStability

section FiniteDimensionalStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Isolated equilibrium from bijective linearization**: if `f : E → E` on a finite-dimensional
real normed space vanishes at `x₀` and has a bijective Fréchet derivative `A` at `x₀`, then `x₀` is
an isolated zero of `f` (`∀ᶠ x in 𝓝[≠] x₀, f x ≠ 0`). -/
theorem eventually_ne_zero_of_hasFDerivAt_bijective {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hbij : Function.Bijective A) :
    ∀ᶠ x in 𝓝[≠] x₀, f x ≠ 0 := by
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
  let M : ℝ := ‖(e.symm : E →L[ℝ] E)‖ + 1
  have hM : 0 < M := by positivity
  have hrem := Asymptotics.isLittleO_iff.mp hfderiv.isLittleO
    (by positivity : (0 : ℝ) < 1 / (2 * M))
  filter_upwards [nhdsWithin_le_nhds hrem, self_mem_nhdsWithin] with x hx hx_ne hfx
  have hu_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have hv : ‖x - x₀‖ ≤ M * ‖A (x - x₀)‖ := by
    calc ‖x - x₀‖ = ‖(e.symm : E →L[ℝ] E) (A (x - x₀))‖ :=
          congrArg norm (e.symm_apply_apply (x - x₀)).symm
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖A (x - x₀)‖ := (e.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ M * ‖A (x - x₀)‖ := by dsimp [M]; nlinarith [norm_nonneg (A (x - x₀))]
  have hx' : ‖A (x - x₀)‖ ≤ (1 / (2 * M)) * ‖x - x₀‖ := by
    simpa only [hfx, hf0, sub_self, zero_sub, norm_neg] using hx
  have h2 : M * ‖A (x - x₀)‖ ≤ (1 / 2 : ℝ) * ‖x - x₀‖ := by
    calc M * ‖A (x - x₀)‖ ≤ M * ((1 / (2 * M)) * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left hx' hM.le
      _ = (1 / 2 : ℝ) * ‖x - x₀‖ := by field_simp [hM.ne']
  linarith

/-- Every equilibrium with Hurwitz-stable Fréchet derivative on a finite-dimensional real normed
space is an isolated zero of `f`. -/
theorem eventually_ne_zero_of_hasFDerivAt_isHurwitzStable {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    ∀ᶠ x in 𝓝[≠] x₀, f x ≠ 0 :=
  eventually_ne_zero_of_hasFDerivAt_bijective hf0 hfderiv hA.bijective

private lemma exists_clamped_global_flow {f : E → E} {x₀ : E} {r_max : ℝ} (hr_max : 0 < r_max)
    (hf : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0) (hA : (fderiv ℝ f x₀).IsHurwitzStable) :
    ∃ r ∈ Set.Ioo 0 r_max, ∃ L_mod : ℝ≥0, ∃ f_mod : E → E,
      (∀ x ∈ Metric.closedBall x₀ r, f_mod x = f x) ∧ LipschitzWith L_mod f_mod ∧
      ∃ δ ∈ Set.Ioo 0 (r / 2), ∃ K ≥ 1, ∃ α > 0, ∀ z₀ ∈ Metric.ball x₀ δ,
        ∃ z : ℝ → E, z 0 = z₀ ∧ (∀ t : ℝ, HasDerivAt z (f_mod (z t)) t) ∧
          ∀ t ≥ 0, ‖z t - x₀‖ < r / 2 ∧ ‖z t - x₀‖ ≤ K * Real.exp (-α * t) * ‖z₀ - x₀‖ := by
  have hfderiv : HasFDerivAt f (fderiv ℝ f x₀) x₀ := (hf.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨K_lip, s_lip, hs_nhds, hlip_s⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, hball_s⟩ := Metric.mem_nhds_iff.mp hs_nhds
  let r : ℝ := min (r_max / 2) (r₀ / 2)
  have hr : 0 < r := lt_min (half_pos hr_max) (half_pos hr₀)
  have hlip_cb : LipschitzOnWith K_lip f (Metric.closedBall x₀ r) :=
    hlip_s.mono ((Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hr₀))).trans hball_s)
  let clamp : E → E := fun x ↦ x₀ + radialClampZero r (x - x₀)
  have hclamp_mem : ∀ x : E, clamp x ∈ Metric.closedBall x₀ r := fun x ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact norm_radialClampZero_le hr (x - x₀)
  let f_mod : E → E := fun x ↦ f (clamp x)
  have hf_mod_eq : ∀ x ∈ Metric.closedBall x₀ r, f_mod x = f x := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx; simp [f_mod, clamp, radialClampZero, hx]
  have hf_mod_lip : LipschitzWith (K_lip * 2) f_mod := LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (f_mod x) (f_mod y) ≤ K_lip * dist (clamp x) (clamp y) :=
          hlip_cb.dist_le_mul _ (hclamp_mem x) _ (hclamp_mem y)
      _ ≤ K_lip * (2 * dist x y) := by
          gcongr; simp only [clamp, dist_eq_norm, add_sub_add_left_eq_sub]
          simpa only [sub_sub_sub_cancel_right] using
            norm_radialClampZero_sub_le hr (x - x₀) (y - x₀)
      _ = ↑(K_lip * 2) * dist x y := by push_cast; ring
  have hf_mod_bdd : ∃ M ≥ (0 : ℝ), ∀ x : E, ‖f_mod x‖ ≤ M := ⟨(K_lip : ℝ) * r, by positivity,
    fun x ↦ by
      have hd := hlip_cb.dist_le_mul (clamp x) (hclamp_mem x) x₀ (Metric.mem_closedBall_self hr.le)
      rw [hf0, dist_zero_right] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hclamp_mem x))
        K_lip.coe_nonneg)⟩
  have hf_mod0 : f_mod x₀ = 0 := (hf_mod_eq x₀ (Metric.mem_closedBall_self hr.le)).trans hf0
  have hf_mod_deriv : HasFDerivAt f_mod (fderiv ℝ f x₀) x₀ := hfderiv.congr_of_eventuallyEq <| by
    filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with x hx using hf_mod_eq x hx
  obtain ⟨δ, hδ_mem, K, hK, α, hα, hdecay⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable (half_pos hr) hf_mod0 hf_mod_deriv hA
  refine ⟨r, ⟨hr, (min_le_left _ _).trans_lt (half_lt_self hr_max)⟩, K_lip * 2, f_mod, hf_mod_eq,
    hf_mod_lip, δ, hδ_mem, K, hK, α, hα, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨z, ⟨hz0, hzd⟩, _⟩ := existsUnique_globalSolution_of_locallyLipschitz_bounded
    (fun _ ↦ ⟨1, one_pos, K_lip * 2, hf_mod_lip.lipschitzOnWith⟩) hf_mod_bdd z₀
  refine ⟨z, hz0, hzd, fun t ht ↦ ?_⟩
  have hz0_lt : ‖z 0 - x₀‖ < δ := by rwa [hz0, ← dist_eq_norm]
  simpa only [hz0] using hdecay z (fun s _ ↦ (hzd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hzd s).hasDerivWithinAt) hz0_lt t ht

/-- **Forward nonlinear local exponential stability theorem**: if `f : E → E` is `C¹` at `x₀`,
satisfies `f x₀ = 0`, and `(fderiv ℝ f x₀).IsHurwitzStable`, then `x₀` is locally exponentially
stable for `x' = f(x)` (`ODE.IsLocallyExponentiallyStableAt f x₀`). -/
theorem isLocallyExponentiallyStableAt_of_isHurwitzStable {f : E → E} {x₀ : E}
    (hf : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0) (hA : (fderiv ℝ f x₀).IsHurwitzStable) :
    IsLocallyExponentiallyStableAt f x₀ := by
  obtain ⟨r, ⟨hr, _⟩, _, f_mod, hf_mod_eq, _, δ₂, ⟨hδ₂, _⟩, _, _, _, _, hflow⟩ :=
    exists_clamped_global_flow one_pos hf hf0 hA
  obtain ⟨δ₁, ⟨hδ₁, _⟩, K₁, hK₁, α₁, hα₁, hdecay₁⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable (half_pos hr) hf0
      (hf.differentiableAt one_ne_zero).hasFDerivAt hA
  refine ⟨hf0, min δ₁ δ₂, lt_min hδ₁ hδ₂, K₁, hK₁, α₁, hα₁, fun y₀ hy₀ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy0, hyd, hy_dec⟩ := hflow y₀
      (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy₀).trans_le (min_le_right _ _)))
    refine ⟨y, hy0, fun t ht ↦ ?_⟩
    have hy_in : y t ∈ Metric.closedBall x₀ r := Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (hy_dec t ht).1.le.trans (half_le_self hr.le))
    dsimp only; rw [← hf_mod_eq (y t) hy_in]; exact (hyd t).hasDerivWithinAt
  · intro y hy0 hy_int t ht
    have hy0_lt : ‖y 0 - x₀‖ < δ₁ := by
      rw [hy0, ← dist_eq_norm]; exact (Metric.mem_ball.mp hy₀).trans_le (min_le_left _ _)
    simpa only [hy0] using (hdecay₁ y hy_int.continuousOn hy_int hy0_lt t ht).2

private lemma exp_smul_eq_of_complexShift_pair {A : E →L[ℝ] E} {a b : ℝ} {u v : E}
    (hAu : A u = a • u - b • v) (hAv : A v = a • v + b • u) (T : ℝ) :
    Real.exp (T * a) • (Real.cos (T * b) • u - Real.sin (T * b) • v) = exp (T • A) u := by
  let p : ℝ → E := fun t ↦ Real.exp (t * a) • (Real.cos (t * b) • u - Real.sin (t * b) • v)
  have hp_sol : IsLinearSol A 0 p := by
    rw [isLinearSol_iff]; intro t
    have hexp : HasDerivAt (fun τ ↦ Real.exp (τ * a)) (Real.exp (t * a) * a) t := by
      simpa using ((hasDerivAt_id t).mul_const a).exp
    have hcos : HasDerivAt (fun τ ↦ Real.cos (τ * b)) (-Real.sin (t * b) * b) t := by
      simpa using ((hasDerivAt_id t).mul_const b).cos
    have hsin : HasDerivAt (fun τ ↦ Real.sin (τ * b)) (Real.cos (t * b) * b) t := by
      simpa using ((hasDerivAt_id t).mul_const b).sin
    refine (hexp.smul ((hcos.smul_const u).sub (hsin.smul_const v))).congr_deriv ?_
    simp only [p, Pi.sub_apply, Pi.zero_apply, add_zero, map_smul, map_sub, hAu, hAv]; module
  simpa [p] using eq_exp_smul_of_isLinearSol_zero hp_sol T 0

private lemma norm_le_norm_exp_smul_add_of_complexShift_pair {A : E →L[ℝ] E} {a b T : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) {u v : E} (hAu : A u = a • u - b • v) (hAv : A v = a • v + b • u) :
    ‖u‖ ≤ ‖exp (T • A) u‖ + ‖exp (T • A) v‖ := by
  have hp := exp_smul_eq_of_complexShift_pair hAu hAv T
  have hq : Real.exp (T * a) • (Real.sin (T * b) • u + Real.cos (T * b) • v) = exp (T • A) v := by
    have h := exp_smul_eq_of_complexShift_pair (a := a) (b := b) (u := v) (v := -u)
      (by rw [hAv, smul_neg, sub_neg_eq_add])
      (by rw [map_neg, hAu, smul_neg, neg_sub, sub_eq_neg_add, add_comm]) T
    simpa [sub_neg_eq_add, add_comm] using h
  have hu_rec : Real.exp (T * a) • u =
      Real.cos (T * b) • exp (T • A) u + Real.sin (T * b) • exp (T • A) v := by
    rw [← hp, ← hq]
    calc Real.exp (T * a) • u
        = (Real.exp (T * a) * (Real.cos (T * b) ^ 2 + Real.sin (T * b) ^ 2)) • u := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = _ := by module
  calc ‖u‖ ≤ Real.exp (T * a) * ‖u‖ :=
        le_mul_of_one_le_left (norm_nonneg u) (Real.one_le_exp (mul_nonneg hT.le ha))
    _ = ‖Real.exp (T * a) • u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖Real.cos (T * b) • exp (T • A) u‖ + ‖Real.sin (T * b) • exp (T • A) v‖ :=
        hu_rec ▸ norm_add_le _ _
    _ ≤ 1 * ‖exp (T • A) u‖ + 1 * ‖exp (T • A) v‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _))
    _ = ‖exp (T • A) u‖ + ‖exp (T • A) v‖ := by ring

private lemma isHurwitzStable_of_norm_exp_smul_le_quarter {A : E →L[ℝ] E} {T : ℝ}
    (hbound : ∀ v : E, ‖exp (T • A) v‖ ≤ (1 / 4 : ℝ) * ‖v‖) (hT : 0 < T) :
    A.IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro s hs; by_contra hre_not_lt
  have hs_re : 0 ≤ s.re := not_lt.mp hre_not_lt
  obtain ⟨w, hw_ne, hw_eq⟩ := (A.aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero s).mp hs
  set u : E := (WithLp.ofLp w).1; set v : E := (WithLp.ofLp w).2
  have hw_prod := congrArg WithLp.ofLp hw_eq
  rw [ContinuousLinearMap.ofLp_complexShift_apply] at hw_prod
  have hAu : A u = s.re • u - s.im • v := by
    have h1 : A u - s.re • u + s.im • v = 0 := congrArg Prod.fst hw_prod
    calc A u = (A u - s.re • u + s.im • v) + (s.re • u - s.im • v) := by abel
      _ = s.re • u - s.im • v := by rw [h1, zero_add]
  have hAv : A v = s.re • v + s.im • u := by
    have h2 : A v - s.re • v - s.im • u = 0 := congrArg Prod.snd hw_prod
    calc A v = (A v - s.re • v - s.im • u) + (s.re • v + s.im • u) := by abel
      _ = s.re • v + s.im • u := by rw [h2, zero_add]
  have hu_norm := norm_le_norm_exp_smul_add_of_complexShift_pair hT hs_re hAu hAv
  have hv_norm : ‖v‖ ≤ ‖exp (T • A) u‖ + ‖exp (T • A) v‖ := by
    have h := norm_le_norm_exp_smul_add_of_complexShift_pair (a := s.re) (b := s.im)
      (u := v) (v := -u) hT hs_re (by rw [hAv, smul_neg, sub_neg_eq_add])
      (by rw [map_neg, hAu, smul_neg, neg_sub, sub_eq_neg_add, add_comm])
    simpa [map_neg, norm_neg, add_comm] using h
  have hzero : ‖u‖ = 0 ∧ ‖v‖ = 0 := by
    constructor <;> linarith [hbound u, hbound v, norm_nonneg u, norm_nonneg v]
  exact hw_ne (WithLp.ofLp_injective 2 (Prod.ext (norm_eq_zero.mp hzero.1)
    (norm_eq_zero.mp hzero.2)))

private lemma isHurwitzStable_of_exists_expDecay_curve {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) {δ K α : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hα : 0 < α)
    (hcurve : ∀ y₀ ∈ Metric.ball x₀ δ, ∃ y : ℝ → E, y 0 = y₀ ∧
      IsIntegralCurveOn y (fun _ z ↦ f z) (Set.Ici 0) ∧
      ∀ t ≥ 0, ‖y t - x₀‖ ≤ K * Real.exp (-α * t) * ‖y₀ - x₀‖) :
    A.IsHurwitzStable := by
  let T : ℝ := (Real.log (4 * K) + 1) / α
  have hT : 0 < T := div_pos (by linarith [Real.log_pos (by linarith : (1 : ℝ) < 4 * K)]) hα
  have hKT : K * Real.exp (-α * T) ≤ 1 / 4 := by
    have harg : -α * T ≤ Real.log ((4 * K)⁻¹) := by
      rw [Real.log_inv, show -α * T = -(Real.log (4 * K) + 1) by dsimp [T]; field_simp [hα.ne']]
      linarith
    calc K * Real.exp (-α * T)
        ≤ K * (4 * K)⁻¹ := mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by positivity))) (by positivity)
      _ = 1 / 4 := by field_simp [(by positivity : (0 : ℝ) < K).ne']
  refine isHurwitzStable_of_norm_exp_smul_le_quarter (T := T) (fun v ↦ ?_) hT
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let L : ℝ≥0 := ‖A‖₊ + 1
  have hL_pos : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hA_lip : LipschitzWith L A :=
    A.lipschitzWith.weaken (by dsimp [L]; exact le_add_of_nonneg_right zero_le_one)
  let ε_rem : ℝ := η / Real.exp ((L : ℝ) * T)
  have hε_rem : 0 < ε_rem := div_pos hη (Real.exp_pos _)
  let μ : ℝ := ε_rem / (K * ‖v‖)
  have hμ : 0 < μ := div_pos hε_rem (mul_pos (by positivity) hv_pos)
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO hμ)
  let ε : ℝ := min (δ / (2 * ‖v‖)) (ρ / (2 * K * ‖v‖))
  have hε : 0 < ε := lt_min (div_pos hδ (by positivity)) (div_pos hρ (by positivity))
  have hεv_lt_δ : ‖(x₀ + ε • v) - x₀‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_left (δ / (2 * ‖v‖)) (ρ / (2 * K * ‖v‖))) hv_pos.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne'] at h1; linarith
  obtain ⟨y, hy0, hy_int, hy_dec⟩ := hcurve (x₀ + ε • v) (by rwa [Metric.mem_ball, dist_eq_norm])
  let z : ℝ → E := fun t ↦ ε⁻¹ • (y t - x₀); let w : ℝ → E := fun t ↦ exp (t • A) v
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    ((hy_int.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const).const_smul ε⁻¹
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (A (w t)) t := fun t ↦ by
    simpa [w, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t v)
  have hz_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (ε⁻¹ • f (y t)) (Set.Ici t) t :=
    fun t ht ↦ (((hy_int t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)).sub_const x₀).const_smul ε⁻¹
  have hz_err : ∀ t ∈ Set.Ico 0 T, dist (ε⁻¹ • f (y t)) (A (z t)) ≤ ε_rem := fun t ht ↦ by
    have hyt_norm : ‖y t - x₀‖ ≤ K * ε * ‖v‖ := by
      have hd := hy_dec t ht.1
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hd
      have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      exact hd.trans (by calc K * Real.exp (-α * t) * (ε * ‖v‖) ≤ K * 1 * (ε * ‖v‖) := by gcongr
        _ = K * ε * ‖v‖ := by ring)
    have hyt_lt_ρ : dist (y t) x₀ < ρ := by
      rw [dist_eq_norm]; refine hyt_norm.trans_lt ?_
      have h3 : K * ε * ‖v‖ ≤ K * (ρ / (2 * K * ‖v‖)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hv_pos.le
      have hEq : K * (ρ / (2 * K * ‖v‖)) * ‖v‖ = ρ / 2 := by
        field_simp [(by positivity : (0 : ℝ) < K).ne', hv_pos.ne']
      linarith
    have hfy_rem : ‖f (y t) - A (y t - x₀)‖ ≤ μ * ‖y t - x₀‖ := by
      simpa only [hf0, sub_zero] using hrem hyt_lt_ρ
    rw [dist_eq_norm, show ε⁻¹ • f (y t) - A (z t) = ε⁻¹ • (f (y t) - A (y t - x₀)) by
      simp [z, map_smul, smul_sub], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * ‖f (y t) - A (y t - x₀)‖ ≤ ε⁻¹ * (μ * (K * ε * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (hfy_rem.trans (mul_le_mul_of_nonneg_left hyt_norm
            (by dsimp [μ]; positivity))) (inv_pos.mpr hε).le
      _ = ε_rem := by dsimp [μ]; field_simp [hε.ne', (by positivity : (0 : ℝ) < K).ne', hv_pos.ne']
  have hz0_eq : dist (z 0) (w 0) ≤ 0 := by simp [z, w, hy0, smul_smul, inv_mul_cancel₀ hε.ne']
  have hgron := dist_le_of_approx_trajectories_ODE (v := fun _ x ↦ A x) (εf := ε_rem) (εg := 0)
    (fun _ ↦ hA_lip) hz_cont hz_deriv hz_err
    (fun s _ ↦ (hw_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hw_deriv s).hasDerivWithinAt) (fun _ _ ↦ by simp) hz0_eq T ⟨hT.le, le_rfl⟩
  have hgb_le : gronwallBound 0 (L : ℝ) (ε_rem + 0) (T - 0) ≤ η := by
    rw [add_zero, sub_zero, gronwallBound_of_K_ne_0 hL_pos.ne']; dsimp only; rw [zero_mul, zero_add]
    have hdiv : ε_rem / (L : ℝ) ≤ ε_rem :=
      div_le_self hε_rem.le (by dsimp [L]; exact le_add_of_nonneg_left (norm_nonneg A))
    have hexp_nn : 0 ≤ Real.exp ((L : ℝ) * T) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL_pos.le hT.le))
    exact (mul_le_mul hdiv (by linarith) hexp_nn hε_rem.le).trans_eq
      (div_mul_cancel₀ η (Real.exp_pos _).ne')
  have hzT_le : ‖z T‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
    have hd := hy_dec T hT.le
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hd
    calc ‖z T‖ = ε⁻¹ * ‖y T - x₀‖ := by
          dsimp [z]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
      _ ≤ ε⁻¹ * (K * Real.exp (-α * T) * (ε * ‖v‖)) := by gcongr
      _ = (K * Real.exp (-α * T)) * ‖v‖ := by field_simp [hε.ne']
      _ ≤ (1 / 4 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hKT hv_pos.le
  have htri : ‖w T‖ ≤ ‖z T‖ + dist (z T) (w T) := by
    rw [dist_comm, dist_eq_norm]; simpa only [add_sub_cancel] using norm_add_le (z T) (w T - z T)
  linarith [hgron.trans hgb_le]

/-- **Converse nonlinear local exponential stability theorem**: if `x₀` is locally exponentially
stable for `x' = f(x)` (`ODE.IsLocallyExponentiallyStableAt f x₀`) on a finite-dimensional real
normed space and `HasFDerivAt f A x₀`, then `A` is Hurwitz stable (`A.IsHurwitzStable`). -/
theorem IsLocallyExponentiallyStableAt.isHurwitzStable {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hstab : IsLocallyExponentiallyStableAt f x₀) (hfderiv : HasFDerivAt f A x₀) :
    A.IsHurwitzStable := by
  obtain ⟨hf0, δ, hδ, K, hK, α, hα, hball⟩ := hstab
  exact isHurwitzStable_of_exists_expDecay_curve hf0 hfderiv hδ hK hα fun y₀ hy₀ ↦ by
    obtain ⟨⟨y, hy0, hy_int⟩, hdec⟩ := hball y₀ hy₀; exact ⟨y, hy0, hy_int, hdec y hy0 hy_int⟩

/-- **Linearization characterization of local exponential stability on normed spaces**: for a
vector field `f : E → E` that is `C¹` at an equilibrium `x₀` (`f x₀ = 0`) on a finite-dimensional
real normed space, `x₀` is locally exponentially stable if and only if `(fderiv ℝ f x₀)` is Hurwitz
stable. -/
theorem isLocallyExponentiallyStableAt_iff_isHurwitzStable {f : E → E} {x₀ : E}
    (hf : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0) :
    IsLocallyExponentiallyStableAt f x₀ ↔ (fderiv ℝ f x₀).IsHurwitzStable :=
  ⟨fun hstab ↦ hstab.isHurwitzStable (hf.differentiableAt one_ne_zero).hasFDerivAt,
   isLocallyExponentiallyStableAt_of_isHurwitzStable hf hf0⟩

end FiniteDimensionalStability

end ODE

/-! ### 3. Intrinsic Covariant Linearization and Riemannian Local Exponential Stability -/

namespace Dynamics

open scoped Bundle

section CovariantLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ChartField

variable [IsManifold I 1 M]

/-- Coordinate representation of a manifold vector field `V` in the preferred extended chart and
tangent-bundle trivialization centered at `x₀`. -/
noncomputable def extChartVectorField (V : (x : M) → TangentSpace I x) (x₀ : M) (z : E) : E :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀
    ⟨(extChartAt I x₀).symm z, V ((extChartAt I x₀).symm z)⟩).2

theorem extChartVectorField_def (V : (x : M) → TangentSpace I x) (x₀ : M) (z : E) :
    extChartVectorField I V x₀ z = (trivializationAt E (TangentSpace I : M → Type _) x₀
      ⟨(extChartAt I x₀).symm z, V ((extChartAt I x₀).symm z)⟩).2 := by rfl

@[simp]
theorem extChartVectorField_apply (V : (x : M) → TangentSpace I x) (x₀ : M) (z : E) :
    extChartVectorField I V x₀ z = (trivializationAt E (TangentSpace I : M → Type _) x₀
      ⟨(extChartAt I x₀).symm z, V ((extChartAt I x₀).symm z)⟩).2 := by rfl

private lemma extChartVectorField_eq_zero {V : (x : M) → TangentSpace I x} {x₀ : M}
    (hV0 : V x₀ = 0) : extChartVectorField I V x₀ (extChartAt I x₀ x₀) = 0 := by
  rw [extChartVectorField_apply, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀), hV0,
    ← (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt_apply_of_mem
      (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' x₀), map_zero]

private lemma differentiableAt_extChartVectorField [I.Boundaryless]
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV : MDiffAt (T% V) x₀) :
    DifferentiableAt ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀) :=
  ((mdifferentiableAt_section I V).mp hV).differentiableAt_comp_extChartAt_symm

private lemma contDiffAt_extChartVectorField [I.Boundaryless]
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV : ContMDiffAt I I.tangent 1 (T% V) x₀) :
    ContDiffAt ℝ 1 (extChartVectorField I V x₀) (extChartAt I x₀ x₀) := by
  have hc := (contMDiffAt_section_iff (x₀ := x₀)).mp hV
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hc
  simp only [Function.comp_def, I.range_eq_univ, contDiffWithinAt_univ] at hc
  exact hc

end ChartField

/-- **Intrinsic covariant linearization at an equilibrium**: at a zero `V x₀ = 0` of a
differentiable vector field `V` on a boundaryless `C²` manifold, every covariant derivative
`cov V x₀` is conjugate via the canonical chart trivialization equivalence at `x₀` to
`fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)`. -/
theorem covariantDerivative_eq_conj_fderiv_extChartVectorField [FiniteDimensional ℝ E]
    [I.Boundaryless] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV0 : V x₀ = 0) (hV : MDiffAt (T% V) x₀) :
    let Φ : TangentSpace I x₀ ≃L[ℝ] E :=
      (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x₀
        (FiberBundle.mem_baseSet_trivializationAt' x₀)
    cov V x₀ = (Φ.symm : E →L[ℝ] TangentSpace I x₀).comp
      ((fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)).comp
        (Φ : TangentSpace I x₀ →L[ℝ] E)) := by
  intro Φ
  have : IsManifold I (1 + 1) M := ‹IsManifold I 2 M›
  have : IsManifold I 1 M := IsManifold.of_le (n := (2 : ℕ∞ω)) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let b := Module.finBasis ℝ E
  have hcov : IsCovariantDerivativeOn E cov e.baseSet :=
    cov.isCovariantDerivativeOnUniv.mono (subset_univ _)
  rw [TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm b hcov hx₀ hV, hV0, map_zero,
    add_zero]
  let g : M → E := fun y ↦ (e ⟨y, V y⟩).2
  have hg : MDiffAt g x₀ := (mdifferentiableAt_section I V).mp hV
  have hcoeff : ∀ i, (fun z ↦ e.localFrameCoeff I b i z (V z)) =ᶠ[𝓝 x₀] fun z ↦ b.coord i (g z) :=
    fun i ↦ by
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with z hz
      rw [e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := V) hz]; rfl
  have hg_eq : g ∘ (extChartAt I x₀).symm = extChartVectorField I V x₀ := by
    ext z; rfl
  rw [TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp b hg.hasMFDerivAt hcoeff hx₀,
    TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source x₀)
      (differentiableAt_extChartVectorField I hV),
    ← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x₀), hg_eq]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Φ]
  rw [← e.symm_continuousLinearEquivAt_eq (R := ℝ) hx₀,
    ← e.coe_continuousLinearEquivAt_eq (R := ℝ) hx₀]

end CovariantLinearization

section LeviCivitaLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Levi-Civita linearization conjugacy at an equilibrium**: `leviCivitaConnection I M V x₀` at
`V x₀ = 0` is conjugate via the canonical chart trivialization equivalence at `x₀` to
`fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)`. -/
theorem leviCivitaConnection_eq_conj_fderiv_extChartVectorField
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV0 : V x₀ = 0) (hV : MDiffAt (T% V) x₀) :
    let Φ : TangentSpace I x₀ ≃L[ℝ] E :=
      (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x₀
        (FiberBundle.mem_baseSet_trivializationAt' x₀)
    CovariantDerivative.leviCivitaConnection I M V x₀ =
      (Φ.symm : E →L[ℝ] TangentSpace I x₀).comp
        ((fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)).comp
          (Φ : TangentSpace I x₀ →L[ℝ] E)) :=
  covariantDerivative_eq_conj_fderiv_extChartVectorField I
    (CovariantDerivative.leviCivitaConnection I M) hV0 hV

/-- At an equilibrium `V x₀ = 0`, the Levi-Civita covariant linearization is Hurwitz stable if and
only if `fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)` is Hurwitz stable. -/
theorem isHurwitzStable_leviCivitaConnection_iff
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV0 : V x₀ = 0) (hV : MDiffAt (T% V) x₀) :
    (CovariantDerivative.leviCivitaConnection I M V x₀).IsHurwitzStable ↔
      (fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)).IsHurwitzStable := by
  have : FiniteDimensional ℝ (TangentSpace I x₀) := ‹FiniteDimensional ℝ E›
  rw [leviCivitaConnection_eq_conj_fderiv_extChartVectorField I hV0 hV]
  exact ContinuousLinearMap.isHurwitzStable_conj_iff
    ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x₀
      (FiberBundle.mem_baseSet_trivializationAt' x₀)).symm _

/-- **Isolated equilibrium on Riemannian manifolds**: if `V x₀ = 0`, `MDiffAt (T% V) x₀`, and
`CovariantDerivative.leviCivitaConnection I M V x₀` is bijective, then
`∀ᶠ x in 𝓝[≠] x₀, V x ≠ 0`. -/
theorem eventually_ne_zero_of_bijective_leviCivitaConnection
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV0 : V x₀ = 0) (hV : MDiffAt (T% V) x₀)
    (hbij : Function.Bijective (CovariantDerivative.leviCivitaConnection I M V x₀)) :
    ∀ᶠ x in 𝓝[≠] x₀, V x ≠ 0 := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let Φ : TangentSpace I x₀ ≃L[ℝ] E :=
    e.continuousLinearEquivAt ℝ x₀ (FiberBundle.mem_baseSet_trivializationAt' x₀)
  let A := fderiv ℝ (extChartVectorField I V x₀) (extChartAt I x₀ x₀)
  have hA_eq :
      ⇑A = ⇑Φ ∘ ⇑(CovariantDerivative.leviCivitaConnection I M V x₀) ∘ ⇑Φ.symm := by
    ext u
    rw [Function.comp_apply, Function.comp_apply,
      leviCivitaConnection_eq_conj_fderiv_extChartVectorField I hV0 hV]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
  have hev := ODE.eventually_ne_zero_of_hasFDerivAt_bijective (extChartVectorField_eq_zero I hV0)
    (differentiableAt_extChartVectorField I hV).hasFDerivAt
    (hA_eq ▸ Φ.bijective.comp (hbij.comp Φ.symm.bijective))
  rw [eventually_nhdsWithin_iff] at hev ⊢
  filter_upwards [(continuousAt_extChartAt (I := I) x₀).eventually hev,
    extChartAt_source_mem_nhds (I := I) x₀] with x hx hx_src hx_ne hVx
  refine hx (fun hEq ↦ hx_ne ((extChartAt I x₀).injOn hx_src
    (mem_extChartAt_source (I := I) x₀) hEq)) ?_
  have hb : x ∈ e.baseSet := by simpa [e, extChartAt_source] using hx_src
  rw [extChartVectorField_apply, (extChartAt I x₀).left_inv hx_src, hVx,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb, map_zero]

/-- Every equilibrium with Hurwitz-stable Levi-Civita covariant Jacobian on a boundaryless `C²`
Riemannian manifold is an isolated zero of `V`. -/
theorem eventually_ne_zero_of_isHurwitzStable_leviCivitaConnection
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV0 : V x₀ = 0) (hV : MDiffAt (T% V) x₀)
    (hA : (CovariantDerivative.leviCivitaConnection I M V x₀).IsHurwitzStable) :
    ∀ᶠ x in 𝓝[≠] x₀, V x ≠ 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x₀) := ‹FiniteDimensional ℝ E›
  exact eventually_ne_zero_of_bijective_leviCivitaConnection I hV0 hV hA.bijective

end LeviCivitaLinearization

section RiemannianStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- An equilibrium `x₀` of a vector field `V` on a Riemannian manifold `(M, g)` is **locally
exponentially stable** if `V x₀ = 0` and there exist `δ > 0`, `K ≥ 1`, and `α > 0` such that from
every `x_init` with `Manifold.riemannianEDist I x_init x₀ < ENNReal.ofReal δ`, at least one forward
manifold integral curve on `[0, ∞)` exists and every forward manifold integral curve `γ` on `[0, ∞)`
with `γ 0 = x_init` decays exponentially in `riemannianEDist`. -/
def IsLocallyExponentiallyStableEquilibrium (V : (x : M) → TangentSpace I x) (x₀ : M) : Prop :=
  V x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ 1, ∃ α > 0, ∀ x_init : M,
    Manifold.riemannianEDist I x_init x₀ < ENNReal.ofReal δ →
      (∃ γ : ℝ → M, γ 0 = x_init ∧ IsMIntegralCurveOn γ V (Set.Ici 0)) ∧
      ∀ γ : ℝ → M, γ 0 = x_init → IsMIntegralCurveOn γ V (Set.Ici 0) →
        ∀ t ≥ 0, Manifold.riemannianEDist I (γ t) x₀ ≤
          ENNReal.ofReal (K * Real.exp (-α * t) * (Manifold.riemannianEDist I x_init x₀).toReal)

theorem isLocallyExponentiallyStableEquilibrium_def (V : (x : M) → TangentSpace I x) (x₀ : M) :
    IsLocallyExponentiallyStableEquilibrium I V x₀ =
      (V x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ 1, ∃ α > 0, ∀ x_init : M,
        Manifold.riemannianEDist I x_init x₀ < ENNReal.ofReal δ →
          (∃ γ : ℝ → M, γ 0 = x_init ∧ IsMIntegralCurveOn γ V (Set.Ici 0)) ∧
          ∀ γ : ℝ → M, γ 0 = x_init → IsMIntegralCurveOn γ V (Set.Ici 0) →
            ∀ t ≥ 0, Manifold.riemannianEDist I (γ t) x₀ ≤ ENNReal.ofReal
              (K * Real.exp (-α * t) * (Manifold.riemannianEDist I x_init x₀).toReal)) := by rfl

@[grind =]
theorem isLocallyExponentiallyStableEquilibrium_iff {V : (x : M) → TangentSpace I x} {x₀ : M} :
    IsLocallyExponentiallyStableEquilibrium I V x₀ ↔
      V x₀ = 0 ∧ ∃ δ > 0, ∃ K ≥ 1, ∃ α > 0, ∀ x_init : M,
        Manifold.riemannianEDist I x_init x₀ < ENNReal.ofReal δ →
          (∃ γ : ℝ → M, γ 0 = x_init ∧ IsMIntegralCurveOn γ V (Set.Ici 0)) ∧
          ∀ γ : ℝ → M, γ 0 = x_init → IsMIntegralCurveOn γ V (Set.Ici 0) →
            ∀ t ≥ 0, Manifold.riemannianEDist I (γ t) x₀ ≤ ENNReal.ofReal
              (K * Real.exp (-α * t) * (Manifold.riemannianEDist I x_init x₀).toReal) := by rfl

/-- **Local bi-Lipschitz comparison between `riemannianEDist` and extended-chart norm**: around any
point `x₀` of a finite-dimensional Hausdorff boundaryless `C¹` Riemannian manifold, there exist
`δ₀, r_chart, c₁, c₂ > 0` controlling `riemannianEDist` above and below by chart displacement. -/
theorem exists_riemannianEDist_extChartAt_biLipschitz
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (x₀ : M) :
    ∃ δ₀ > 0, ∃ r_chart > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      Metric.ball (extChartAt I x₀ x₀) r_chart ⊆ interior (extChartAt I x₀).target ∧
      (∀ z ∈ Metric.ball (extChartAt I x₀ x₀) r_chart,
        Manifold.riemannianEDist I ((extChartAt I x₀).symm z) x₀ ≤
          ENNReal.ofReal (c₂ * ‖z - extChartAt I x₀ x₀‖)) ∧
      (∀ y : M, Manifold.riemannianEDist I y x₀ < ENNReal.ofReal δ₀ →
        y ∈ (extChartAt I x₀).source ∧
        extChartAt I x₀ y ∈ Metric.ball (extChartAt I x₀ x₀) r_chart ∧
        ENNReal.ofReal (c₁ * ‖extChartAt I x₀ y - extChartAt I x₀ x₀‖) ≤
          Manifold.riemannianEDist I y x₀ ∧
        Manifold.riemannianEDist I y x₀ ≤
          ENNReal.ofReal (c₂ * ‖extChartAt I x₀ y - extChartAt I x₀ x₀‖)) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : LocallyCompactSpace H := I.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let φ := extChartAt I x₀; let z₀ := φ x₀
  obtain ⟨C_up, hC_up, h_up⟩ := eventually_riemannianEDist_le_edist_extChartAt (I := I) x₀
  let ℓ : TangentSpace I x₀ →L[ℝ] E :=
    (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ x₀
  have h_low_ev : ∀ᶠ y in 𝓝 x₀,
      ‖ℓ (φ y - z₀)‖ₑ ≤ ENNReal.ofReal 2 * ‖ℓ‖ₑ * Manifold.riemannianEDist I x₀ y := by
    let _ : PseudoEMetricSpace M := .ofRiemannianMetric I M
    filter_upwards [TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le
      (I := I) (F := E) x₀ one_lt_two] with y hy using hy ℓ
  let M_low : ℝ := 2 * (‖ℓ‖ + 1); have hM_low : 0 < M_low := by positivity
  let c₁ : ℝ := 1 / M_low; let c₂ : ℝ := (C_up : ℝ)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := C_up.coe_pos.mpr hC_up
  have h_both : ∀ᶠ y in 𝓝 x₀, y ∈ φ.source ∧
      ENNReal.ofReal (c₁ * ‖φ y - z₀‖) ≤ Manifold.riemannianEDist I y x₀ ∧
      Manifold.riemannianEDist I y x₀ ≤ ENNReal.ofReal (c₂ * ‖φ y - z₀‖) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀, h_low_ev, h_up] with
      y hy_src hy_low hy_up
    refine ⟨hy_src, ?_, ?_⟩
    · rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ (φ y - z₀)] at hy_low
      have hle_M : ENNReal.ofReal 2 * ‖ℓ‖ₑ ≤ ENNReal.ofReal M_low := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (by dsimp [M_low]; linarith)
      have hprod : ENNReal.ofReal ‖φ y - z₀‖ ≤
          ENNReal.ofReal M_low * Manifold.riemannianEDist I y x₀ := by
        rw [ofReal_norm, riemannianEDist_comm]; exact hy_low.trans (by gcongr)
      calc ENNReal.ofReal (c₁ * ‖φ y - z₀‖)
          = ENNReal.ofReal c₁ * ENNReal.ofReal ‖φ y - z₀‖ := ENNReal.ofReal_mul hc₁.le
        _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal M_low * Manifold.riemannianEDist I y x₀) := by
            gcongr
        _ = Manifold.riemannianEDist I y x₀ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le,
              show c₁ * M_low = 1 by dsimp [c₁]; exact one_div_mul_cancel hM_low.ne',
              ENNReal.ofReal_one, one_mul]
    · rw [edist_comm, eDist_eq_eNorm_sub, ← ofReal_norm] at hy_up
      rw [riemannianEDist_comm, ENNReal.ofReal_mul hc₂.le]
      dsimp only [c₂, φ, z₀]
      rw [ENNReal.ofReal_coe_nnreal]
      exact hy_up
  have htarget_open : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hcont_symm : ContinuousAt φ.symm z₀ :=
    (continuousOn_extChartAt_symm x₀).continuousAt
      (htarget_open.mem_nhds (mem_extChartAt_target x₀))
  have h_both_symm := h_both
  rw [← φ.left_inv (mem_extChartAt_source x₀)] at h_both_symm
  obtain ⟨r_chart, hr_chart, hball_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (htarget_open.mem_nhds (mem_extChartAt_target x₀))
      (hcont_symm.eventually h_both_symm))
  have h_ball_nhds : φ ⁻¹' Metric.ball z₀ r_chart ∈ 𝓝 x₀ :=
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (Metric.ball_mem_nhds z₀ hr_chart)
  let s_nhds : Set M := {y : M | y ∈ φ.source ∧
    ENNReal.ofReal (c₁ * ‖φ y - z₀‖) ≤ Manifold.riemannianEDist I y x₀ ∧
    Manifold.riemannianEDist I y x₀ ≤ ENNReal.ofReal (c₂ * ‖φ y - z₀‖)} ∩
    φ ⁻¹' Metric.ball z₀ r_chart
  have hs_nhds : s_nhds ∈ 𝓝 x₀ := Filter.inter_mem h_both h_ball_nhds
  obtain ⟨δ_nn, hδ_nn, hδ_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hs_nhds
  refine ⟨(δ_nn : ℝ), NNReal.coe_pos.mpr hδ_nn, r_chart, hr_chart, c₁, hc₁, c₂, hc₂,
    by rw [htarget_open.interior_eq]; exact fun z hz ↦ (hball_sub hz).1,
    fun z hz ↦ by
      obtain ⟨hz_t, -, -, h_up_z⟩ := hball_sub hz
      rw [φ.left_inv (mem_extChartAt_source x₀)] at h_up_z
      rwa [φ.right_inv hz_t] at h_up_z,
    fun y hy ↦ ?_⟩
  rw [riemannianEDist_comm, ENNReal.ofReal_coe_nnreal] at hy
  obtain ⟨⟨hy_src, hy_c₁, hy_c₂⟩, hy_ball⟩ := hδ_sub hy
  exact ⟨hy_src, hy_ball, hy_c₁, hy_c₂⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma hasDerivWithinAt_extChartAt_comp_of_isMIntegralCurveOn [IsManifold I 1 M]
    {V : (x : M) → TangentSpace I x} {x₀ : M} {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hsrc : γ t ∈ (extChartAt I x₀).source) :
    HasDerivWithinAt (extChartAt I x₀ ∘ γ)
      (extChartVectorField I V x₀ (extChartAt I x₀ (γ t))) (Set.Ici 0) t := by
  refine (_root_.HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp
    (I := I) (γ := γ) (s := Set.Ici 0) (t := t) (x := x₀) (w := V (γ t))
    (hγ t ht) hsrc).congr_deriv ?_
  rw [extChartVectorField_apply, (extChartAt I x₀).left_inv hsrc,
    TangentBundle.trivializationAt_apply_tangentCoordChange]

/-- **Forward nonlinear local exponential stability on Riemannian manifolds**: if `V` is `C¹` at an
equilibrium `x₀` (`V x₀ = 0`) on a boundaryless `C²` Hausdorff Riemannian manifold and
`CovariantDerivative.leviCivitaConnection I M V x₀` is Hurwitz stable, then `x₀` is a locally
exponentially stable equilibrium (`Dynamics.IsLocallyExponentiallyStableEquilibrium I V x₀`). -/
theorem isLocallyExponentiallyStableEquilibrium_of_isHurwitzStable
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {V : (x : M) → TangentSpace I x} {x₀ : M}
    (hV : ContMDiffAt I I.tangent 1 (T% V) x₀) (hV0 : V x₀ = 0)
    (hA : (CovariantDerivative.leviCivitaConnection I M V x₀).IsHurwitzStable) :
    IsLocallyExponentiallyStableEquilibrium I V x₀ := by
  let φ := extChartAt I x₀; let z₀ := φ x₀; let W := extChartVectorField I V x₀
  obtain ⟨δ₀, hδ₀, r_chart, hr_chart, c₁, hc₁, c₂, hc₂, hball_int, h_symm_up, h_bi⟩ :=
    exists_riemannianEDist_extChartAt_biLipschitz I x₀
  obtain ⟨r, ⟨hr, hr_lt_chart⟩, L_mod, W_mod, hW_mod_eq, hW_mod_lip, δ_mod, ⟨hδ_mod, _⟩,
      K₁, hK₁, α₁, hα₁, hflow⟩ := ODE.exists_clamped_global_flow hr_chart
    (contDiffAt_extChartVectorField I hV) (extChartVectorField_eq_zero I hV0)
    ((isHurwitzStable_leviCivitaConnection_iff I hV0 (hV.mdifferentiableAt one_ne_zero)).mp hA)
  have hcb_chart : Metric.closedBall z₀ r ⊆ Metric.ball z₀ r_chart :=
    Metric.closedBall_subset_ball hr_lt_chart
  let δ : ℝ := min (δ₀ / 2) (c₁ * min δ_mod (r / 2))
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (mul_pos hc₁ (lt_min hδ_mod (half_pos hr)))
  refine ⟨hV0, δ, hδ, max 1 (c₂ * K₁ / c₁), le_max_left _ _, α₁, hα₁, fun x_init hx_init ↦ ?_⟩
  have hx_δ₀ : Manifold.riemannianEDist I x_init x₀ < ENNReal.ofReal δ₀ :=
    hx_init.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (half_le_self hδ₀.le)))
  obtain ⟨hx_src, _, hx_low, _⟩ := h_bi x_init hx_δ₀
  have hz_init_lt : ‖φ x_init - z₀‖ < min δ_mod (r / 2) := by
    have hlt := hx_low.trans_lt (hx_init.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    exact lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff
      (mul_pos hc₁ (lt_min hδ_mod (half_pos hr)))).mp hlt) hc₁.le
  obtain ⟨z, hz0, hzd, hz_dec⟩ := hflow (φ x_init)
    (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz_init_lt.trans_le (min_le_left _ _)))
  have h_ex : ∃ γ : ℝ → M, γ 0 = x_init ∧ IsMIntegralCurveOn γ V (Set.Ici 0) := by
    have hz_at0 : z 0 ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, hz0]
      exact hz_init_lt.trans (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr))
    obtain ⟨τ, hτ, hτ_sub⟩ := Metric.mem_nhds_iff.mp
      ((hzd 0).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz_at0))
    have hz_in_Ioi : ∀ t ∈ Set.Ioi (-τ), z t ∈ Metric.closedBall z₀ r := fun t ht ↦ by
      by_cases ht0 : 0 ≤ t
      · exact Metric.mem_closedBall.mpr
          (by rw [dist_eq_norm]; exact (hz_dec t ht0).1.le.trans (half_le_self hr.le))
      · refine Metric.ball_subset_closedBall (hτ_sub ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨ht, (not_le.mp ht0).trans hτ⟩
    exact ⟨φ.symm ∘ z, by simp [hz0, φ.left_inv hx_src],
      (TauCeti.isMIntegralCurveOn_extChartAt_symm_comp V x₀ isOpen_Ioi
        (fun t ht ↦ hball_int (hcb_chart (hz_in_Ioi t ht)))
        (fun t ht ↦ by
          rw [← extChartVectorField_apply, ← hW_mod_eq _ (hz_in_Ioi t ht)]; exact hzd t)
      ).mono fun t (ht : 0 ≤ t) ↦ (neg_lt_zero.mpr hτ).trans_le ht⟩
  refine ⟨h_ex, fun γ hγ0 hγ_int t ht ↦ ?_⟩
  let U_in : Set M := φ.source ∩ φ ⁻¹' Metric.ball z₀ (3 * r / 4)
  have hU_open : IsOpen U_in := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) Metric.isOpen_ball
  let K_comp : Set M := φ.symm '' Metric.closedBall z₀ (3 * r / 4)
  have hcb_34 : Metric.closedBall z₀ (3 * r / 4) ⊆ Metric.closedBall z₀ r :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hcb_target : Metric.closedBall z₀ (3 * r / 4) ⊆ φ.target :=
    (hcb_34.trans hcb_chart).trans (hball_int.trans interior_subset)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK_closed : IsClosed K_comp := ((isCompact_closedBall z₀ (3 * r / 4)).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hcb_target)).isClosed
  have heq_on_Icc : ∀ {S : ℝ}, 0 ≤ S → (∀ s ∈ Set.Icc 0 S, γ s ∈ φ.source ∧
      φ (γ s) ∈ Metric.closedBall z₀ r) → ∀ s ∈ Set.Icc 0 S, φ (γ s) = z s := by
    intro S _ hmem s hs
    have hη_cont : ContinuousOn (φ ∘ γ) (Set.Icc 0 S) := fun u hu ↦
      (continuousAt_extChartAt' (hmem u hu).1).continuousWithinAt.comp
        ((hγ_int.continuousOn u hu.1).mono Set.Icc_subset_Ici_self) (mapsTo_image _ _)
    have hη_deriv : ∀ u ∈ Set.Ico 0 S,
        HasDerivWithinAt (φ ∘ γ) (W_mod ((φ ∘ γ) u)) (Set.Ici u) u := fun u hu ↦ by
      have hd := (hasDerivWithinAt_extChartAt_comp_of_isMIntegralCurveOn I hγ_int hu.1
        (hmem u ⟨hu.1, hu.2.le⟩).1).mono (Set.Ici_subset_Ici.mpr hu.1)
      rw [← hW_mod_eq _ (hmem u ⟨hu.1, hu.2.le⟩).2] at hd
      exact hd
    have hgron := dist_le_of_approx_trajectories_ODE (v := fun _ u ↦ W_mod u) (εf := 0) (εg := 0)
      (δ := 0) (fun _ ↦ hW_mod_lip) hη_cont hη_deriv (fun _ _ ↦ by simp)
      (fun u _ ↦ (hzd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hzd u).hasDerivWithinAt) (fun _ _ ↦ by simp) (by simp [hγ0, hz0]) s hs
    rw [add_zero, gronwallBound_ε0_δ0] at hgron; exact dist_le_zero.mp hgron
  have hγ_all : ∀ s ≥ (0 : ℝ), γ s ∈ U_in := by
    by_contra hnot; push Not at hnot; obtain ⟨s₁, hs₁, hs₁_out⟩ := hnot
    let γ_ext : ℝ → M := fun u ↦ γ (max u 0)
    have hγ_ext_cont : Continuous γ_ext :=
      hγ_int.continuousOn.comp_continuous (continuous_id.max continuous_const) (le_max_right · 0)
    let B : Set ℝ := Set.Ici 0 ∩ γ_ext ⁻¹' U_inᶜ
    have hB_closed : IsClosed B := isClosed_Ici.inter (hU_open.isClosed_compl.preimage hγ_ext_cont)
    have hB_ne : B.Nonempty := ⟨s₁, hs₁, by simpa [γ_ext, max_eq_left hs₁] using hs₁_out⟩
    let T := sInf B
    have hT_mem : T ∈ B := hB_closed.csInf_mem hB_ne ⟨0, fun u hu ↦ hu.1⟩
    have h0_in : γ 0 ∈ U_in := ⟨by rwa [hγ0], by
      simp only [hγ0, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      exact hz_init_lt.trans (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
      have := hT_mem.2; simp [← h0, γ_ext, h0_in] at this
    have hbefore : ∀ u ∈ Set.Ico 0 T, γ u ∈ K_comp := fun u hu ↦ by
      have hu_in : γ u ∈ U_in := by
        by_contra hu_out
        exact not_le_of_gt hu.2 (csInf_le ⟨0, fun v hv ↦ hv.1⟩
          ⟨hu.1, by simpa [γ_ext, max_eq_left hu.1] using hu_out⟩)
      exact ⟨φ (γ u), Metric.ball_subset_closedBall hu_in.2, φ.left_inv hu_in.1⟩
    have hT_K : γ T ∈ K_comp := by
      have hcl : closure (Set.Ico 0 T) ⊆ γ_ext ⁻¹' K_comp :=
        (hK_closed.preimage hγ_ext_cont).closure_subset_iff.mpr fun u hu ↦ by
          simp only [Set.mem_preimage, γ_ext, max_eq_left hu.1]
          exact hbefore u hu
      have hT_cl : T ∈ closure (Set.Ico 0 T) := by
        rw [closure_Ico hT_pos.ne]; exact ⟨hT_pos.le, le_rfl⟩
      simpa [γ_ext, max_eq_left hT_pos.le] using hcl hT_cl
    have hmem_Icc : ∀ u ∈ Set.Icc 0 T, γ u ∈ φ.source ∧ φ (γ u) ∈ Metric.closedBall z₀ r := by
      intro u hu
      obtain ⟨w, hw_cb, hw_eq⟩ : γ u ∈ K_comp :=
        hu.2.eq_or_lt.elim (· ▸ hT_K) (fun hlt ↦ hbefore u ⟨hu.1, hlt⟩)
      rw [← hw_eq]
      exact ⟨φ.map_target (hcb_target hw_cb),
        by rw [φ.right_inv (hcb_target hw_cb)]; exact hcb_34 hw_cb⟩
    have heqT := heq_on_Icc hT_pos.le hmem_Icc T ⟨hT_pos.le, le_rfl⟩
    have hT_in : γ T ∈ U_in := ⟨(hmem_Icc T ⟨hT_pos.le, le_rfl⟩).1, by
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, heqT]
      exact (hz_dec T hT_pos.le).1.trans (by linarith)⟩
    exact hT_mem.2 (by simpa [γ_ext, max_eq_left hT_pos.le] using hT_in)
  have hφ_eq : φ (γ t) = z t := heq_on_Icc ht
    (fun s hs ↦ ⟨(hγ_all s hs.1).1, hcb_34 (Metric.ball_subset_closedBall (hγ_all s hs.1).2)⟩)
    t ⟨ht, le_rfl⟩
  rw [show γ t = φ.symm (z t) by rw [← hφ_eq, φ.left_inv (hγ_all t ht).1]]
  have hzt_ball : z t ∈ Metric.ball z₀ r_chart := hcb_chart (Metric.mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact (hz_dec t ht).1.le.trans (half_le_self hr.le)))
  have hlow_real : c₁ * ‖φ x_init - z₀‖ ≤ (Manifold.riemannianEDist I x_init x₀).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (hx_δ₀.trans_le le_top).ne).mp hx_low
  have hnorm_init : ‖φ x_init - z₀‖ ≤ (Manifold.riemannianEDist I x_init x₀).toReal / c₁ := by
    rwa [le_div_iff₀ hc₁, mul_comm]
  refine (h_symm_up (z t) hzt_ball).trans (ENNReal.ofReal_le_ofReal ?_)
  calc c₂ * ‖z t - z₀‖ ≤ c₂ * (K₁ * Real.exp (-α₁ * t) * ‖φ x_init - z₀‖) :=
        mul_le_mul_of_nonneg_left (hz_dec t ht).2 hc₂.le
    _ ≤ c₂ * (K₁ * Real.exp (-α₁ * t) * ((Manifold.riemannianEDist I x_init x₀).toReal / c₁)) := by
        gcongr
    _ = (c₂ * K₁ / c₁) * Real.exp (-α₁ * t) * (Manifold.riemannianEDist I x_init x₀).toReal := by
        ring
    _ ≤ max 1 (c₂ * K₁ / c₁) * Real.exp (-α₁ * t) *
          (Manifold.riemannianEDist I x_init x₀).toReal := by gcongr; exact le_max_right _ _

/-- **Converse nonlinear local exponential stability on Riemannian manifolds**: if `x₀` is a
locally exponentially stable equilibrium of `V` and `MDiffAt (T% V) x₀`, then
`CovariantDerivative.leviCivitaConnection I M V x₀` is Hurwitz stable. -/
theorem IsLocallyExponentiallyStableEquilibrium.isHurwitzStable
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {V : (x : M) → TangentSpace I x} {x₀ : M}
    (hstab : IsLocallyExponentiallyStableEquilibrium I V x₀) (hV : MDiffAt (T% V) x₀) :
    (CovariantDerivative.leviCivitaConnection I M V x₀).IsHurwitzStable := by
  obtain ⟨hV0, δ_M, hδ_M, K_M, hK_M, α_M, hα_M, hball⟩ := hstab
  rw [isHurwitzStable_leviCivitaConnection_iff I hV0 hV]
  let φ := extChartAt I x₀; let z₀ := φ x₀
  obtain ⟨δ₀, hδ₀, r_chart, hr_chart, c₁, hc₁, c₂, hc₂, hball_int, h_symm_up, h_bi⟩ :=
    exists_riemannianEDist_extChartAt_biLipschitz I x₀
  let δ_E : ℝ := min (r_chart / 2) (min (δ_M / (2 * c₂)) (δ₀ / (2 * K_M * c₂)))
  have hδ_E : 0 < δ_E := lt_min (half_pos hr_chart)
    (lt_min (div_pos hδ_M (by positivity)) (div_pos hδ₀ (by positivity)))
  refine ODE.isHurwitzStable_of_exists_expDecay_curve (extChartVectorField_eq_zero I hV0)
    (differentiableAt_extChartVectorField I hV).hasFDerivAt hδ_E
    (le_max_left 1 (K_M * c₂ / c₁)) hα_M fun y₀ hy₀ ↦ ?_
  have hy₀_norm : ‖y₀ - z₀‖ < δ_E := by rwa [Metric.mem_ball, dist_eq_norm] at hy₀
  have hy₀_chart : y₀ ∈ Metric.ball z₀ r_chart := Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    exact hy₀_norm.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_chart)))
  let x_init := φ.symm y₀
  have hd_init_le := h_symm_up y₀ hy₀_chart
  have hc₂_lt_δM : c₂ * ‖y₀ - z₀‖ < δ_M := by
    have h2 := mul_lt_mul_of_pos_left
      (hy₀_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hc₂
    have hEq : c₂ * (δ_M / (2 * c₂)) = δ_M / 2 := by field_simp [hc₂.ne']
    linarith
  obtain ⟨⟨γ, hγ0, hγ_int⟩, hγ_dec⟩ := hball x_init
    (hd_init_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_M).mpr hc₂_lt_δM))
  have htoReal_le : (Manifold.riemannianEDist I x_init x₀).toReal ≤ c₂ * ‖y₀ - z₀‖ := by
    rw [← ENNReal.toReal_ofReal (mul_nonneg hc₂.le (norm_nonneg _))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hd_init_le
  have hγ_δ₀ : ∀ t ≥ (0 : ℝ), Manifold.riemannianEDist I (γ t) x₀ < ENNReal.ofReal δ₀ := by
    intro t ht
    refine (hγ_dec γ hγ0 hγ_int t ht).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr ?_)
    have hexp1 : Real.exp (-α_M * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : K_M * 1 * (c₂ * ‖y₀ - z₀‖) < K_M * 1 * (c₂ * (δ₀ / (2 * K_M * c₂))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        (hy₀_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hc₂) (by positivity)
    have hEq : K_M * 1 * (c₂ * (δ₀ / (2 * K_M * c₂))) = δ₀ / 2 := by
      field_simp [(by positivity : (0 : ℝ) < K_M).ne', hc₂.ne']
    have hle : K_M * Real.exp (-α_M * t) * (Manifold.riemannianEDist I x_init x₀).toReal ≤
        K_M * 1 * (c₂ * ‖y₀ - z₀‖) := by gcongr
    linarith
  refine ⟨φ ∘ γ, by simp [hγ0, x_init, φ.right_inv (interior_subset (hball_int hy₀_chart))],
    fun t ht ↦ hasDerivWithinAt_extChartAt_comp_of_isMIntegralCurveOn I hγ_int ht
      (h_bi (γ t) (hγ_δ₀ t ht)).1, fun t ht ↦ ?_⟩
  have hreal : c₁ * ‖φ (γ t) - z₀‖ ≤
      K_M * Real.exp (-α_M * t) * (Manifold.riemannianEDist I x_init x₀).toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((h_bi (γ t) (hγ_δ₀ t ht)).2.2.1.trans (hγ_dec γ hγ0 hγ_int t ht))
  have hdiv : ‖φ (γ t) - z₀‖ ≤ (K_M * c₂ / c₁) * Real.exp (-α_M * t) * ‖y₀ - z₀‖ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    have hstep : K_M * Real.exp (-α_M * t) * (Manifold.riemannianEDist I x_init x₀).toReal ≤
        K_M * Real.exp (-α_M * t) * (c₂ * ‖y₀ - z₀‖) := by gcongr
    linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _))

/-- **Riemannian linearization characterization of local exponential stability**: for a vector field
`V` that is `C¹` at an equilibrium `x₀` (`V x₀ = 0`) on a finite-dimensional Hausdorff boundaryless
`C²` Riemannian manifold, `x₀` is locally exponentially stable if and only if
`CovariantDerivative.leviCivitaConnection I M V x₀` is Hurwitz stable. -/
theorem isLocallyExponentiallyStableEquilibrium_iff_isHurwitzStable
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {V : (x : M) → TangentSpace I x} {x₀ : M}
    (hV : ContMDiffAt I I.tangent 1 (T% V) x₀) (hV0 : V x₀ = 0) :
    IsLocallyExponentiallyStableEquilibrium I V x₀ ↔
      (CovariantDerivative.leviCivitaConnection I M V x₀).IsHurwitzStable :=
  ⟨fun hstab ↦ hstab.isHurwitzStable I (hV.mdifferentiableAt one_ne_zero),
   isLocallyExponentiallyStableEquilibrium_of_isHurwitzStable I hV hV0⟩

end RiemannianStability

section WithMetricTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section WithMetricDef

variable [IsManifold I 1 M]

/-- Transport of a vector field `V` on `M` to the metric-equipped manifold copy
`TauCeti.WithMetric g`. -/
noncomputable def withMetricVectorField {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (V : (x : M) → TangentSpace I x) (p : TauCeti.WithMetric g) : TangentSpace I p :=
  mfderiv I I (TauCeti.WithMetric.toWithMetric g) p.ofWithMetric (V p.ofWithMetric)

theorem withMetricVectorField_def {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (V : (x : M) → TangentSpace I x) (p : TauCeti.WithMetric g) :
    withMetricVectorField g V p =
      mfderiv I I (TauCeti.WithMetric.toWithMetric g) p.ofWithMetric (V p.ofWithMetric) := by rfl

private lemma mdifferentiableAt_withMetricVectorField {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV : MDiffAt (T% V) x₀) :
    MDifferentiableAt I I.tangent (T% (withMetricVectorField g V))
      (TauCeti.WithMetric.toWithMetric g x₀) := by
  rw [mdifferentiableAt_section]
  refine (((mdifferentiableAt_section I V).mp hV).comp (TauCeti.WithMetric.toWithMetric g x₀)
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change (trivializationAt E (TangentSpace I) (TauCeti.WithMetric.toWithMetric g x₀)
    ⟨p, withMetricVectorField g V p⟩).2 =
    (trivializationAt E (TangentSpace I) x₀ ⟨p.ofWithMetric, V p.ofWithMetric⟩).2
  rw [withMetricVectorField_def, TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  exact TauCeti.WithMetric.trivializationAt_apply_snd (TauCeti.WithMetric.toWithMetric g x₀) p _

private lemma contMDiffAt_withMetricVectorField {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV : ContMDiffAt I I.tangent 1 (T% V) x₀) :
    ContMDiffAt I I.tangent 1 (T% (withMetricVectorField g V))
      (TauCeti.WithMetric.toWithMetric g x₀) := by
  rw [contMDiffAt_section_iff]
  refine (((contMDiffAt_section_iff (x₀ := x₀)).mp hV).comp (TauCeti.WithMetric.toWithMetric g x₀)
    (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g) (k := 1)).contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change (trivializationAt E (TangentSpace I) (TauCeti.WithMetric.toWithMetric g x₀)
    ⟨p, withMetricVectorField g V p⟩).2 =
    (trivializationAt E (TangentSpace I) x₀ ⟨p.ofWithMetric, V p.ofWithMetric⟩).2
  rw [withMetricVectorField_def, TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  exact TauCeti.WithMetric.trivializationAt_apply_snd (TauCeti.WithMetric.toWithMetric g x₀) p _

end WithMetricDef

/-- **Isolated equilibrium for an explicit smooth Riemannian metric `g` (`TauCeti.WithMetric g`)**:
if `V x₀ = 0`, `MDiffAt (T% V) x₀`, and the Levi-Civita covariant Jacobian on `TauCeti.WithMetric g`
is bijective at `toWithMetric g x₀`, then `∀ᶠ x in 𝓝[≠] x₀, V x ≠ 0`. -/
theorem eventually_ne_zero_of_bijective_leviCivitaConnection_withMetric
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 2 M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {V : (x : M) → TangentSpace I x} {x₀ : M} (hV0 : V x₀ = 0) (hV : MDiffAt (T% V) x₀)
    (hbij : Function.Bijective (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric g)
      (withMetricVectorField g V) (TauCeti.WithMetric.toWithMetric g x₀))) :
    ∀ᶠ x in 𝓝[≠] x₀, V x ≠ 0 := by
  have hWM0 : withMetricVectorField g V (TauCeti.WithMetric.toWithMetric g x₀) = 0 := by
    rw [withMetricVectorField_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_toWithMetric_apply, hV0]
    rfl
  have hev := eventually_ne_zero_of_bijective_leviCivitaConnection I hWM0
    (mdifferentiableAt_withMetricVectorField g hV) hbij
  rw [eventually_nhdsWithin_iff] at hev ⊢
  filter_upwards [(TauCeti.WithMetric.continuous_toWithMetric (g := g)).continuousAt.eventually hev]
    with x hx hx_ne hVx
  refine hx (fun hEq ↦ hx_ne (TauCeti.WithMetric.toWithMetric_injective g hEq)) ?_
  rw [withMetricVectorField_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply, hVx]
  rfl

/-- **Riemannian linearization stability equivalence for an explicit smooth metric `g`
(`TauCeti.WithMetric g`)**: for `V` `C¹` at `x₀` with `V x₀ = 0`, local exponential stability on
`TauCeti.WithMetric g` is equivalent to Hurwitz stability of the Levi-Civita covariant Jacobian at
`toWithMetric g x₀`. -/
theorem isLocallyExponentiallyStableEquilibrium_withMetric_iff_isHurwitzStable
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 2 M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {V : (x : M) → TangentSpace I x} {x₀ : M}
    (hV : ContMDiffAt I I.tangent 1 (T% V) x₀) (hV0 : V x₀ = 0) :
    IsLocallyExponentiallyStableEquilibrium I (withMetricVectorField g V)
        (TauCeti.WithMetric.toWithMetric g x₀) ↔
      (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric g)
        (withMetricVectorField g V) (TauCeti.WithMetric.toWithMetric g x₀)).IsHurwitzStable := by
  have : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  have hWM0 : withMetricVectorField g V (TauCeti.WithMetric.toWithMetric g x₀) = 0 := by
    rw [withMetricVectorField_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_toWithMetric_apply, hV0]
    rfl
  exact isLocallyExponentiallyStableEquilibrium_iff_isHurwitzStable I
    (contMDiffAt_withMetricVectorField g hV) hWM0

end WithMetricTransfer

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate 2D nonlinear spiral-sink vector field on `EuclideanSpace ℝ (Fin 2)`:
`V(x₀, x₁) = (-2 x₀ - x₁ + x₀², x₀ - 2 x₁ + x₁²)`. -/
noncomputable def nonlinearSpiralSinkField (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    if i = 0 then -2 * x.ofLp 0 - x.ofLp 1 + (x.ofLp 0) ^ 2
    else x.ofLp 0 - 2 * x.ofLp 1 + (x.ofLp 1) ^ 2

/-- Non-degenerate 2D nonlinear center-cubic vector field on `EuclideanSpace ℝ (Fin 2)`:
`W(x₀, x₁) = (-x₁ - x₀ (x₀² + x₁²), x₀ - x₁ (x₀² + x₁²))`, whose linearization at `0` has purely
imaginary eigenvalues `±i`. -/
noncomputable def nonlinearCenterCubicField (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    if i = 0 then -(x.ofLp 1) - x.ofLp 0 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)
    else x.ofLp 0 - x.ofLp 1 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)

private lemma euclidean_field_bridge {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hF0 : F 0 = 0)
    (hF : ContDiff ℝ 1 F) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hfd_F : HasFDerivAt F (LinearMap.toContinuousLinearMap M.mulVecLin) 0) :
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (F (EuclideanSpace.equiv (Fin 2) ℝ x))
    let V : (x : EuclideanSpace ℝ (Fin 2)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
      fun x ↦ G x
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      IsContMDiffRiemannianBundle.vectorSpace
    V 0 = 0 ∧ ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent 1 (T% V) 0 ∧
    HasFDerivAt G
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm :
          (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((LinearMap.toContinuousLinearMap M.mulVecLin).comp
          ((EuclideanSpace.equiv (Fin 2) ℝ) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))) 0 ∧
    ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) V 0).IsHurwitzStable ↔ M.IsHurwitzStable) := by
  intro G V _
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let eL : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) := e
  let eSymmL : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := e.symm
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have hV0 : V 0 = 0 := by change e.symm (F (e 0)) = 0; simp [hF0]
  have hcd : ContDiff ℝ 1 G := e.symm.contDiff.comp (hF.comp e.contDiff)
  have htriv : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 ⟨x, V x⟩).2) = G := by
    ext x i
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
    exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i)
      (tangentCoordChange_self (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (x := x)
        (mem_extChartAt_source _))
  have hV : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent 1 (T% V) 0 := by
    rw [contMDiffAt_section_iff, htriv, contMDiffAt_iff_contDiffAt]
    exact hcd.contDiffAt
  have hFe : HasFDerivAt (F ∘ eL) (L.comp eL) 0 := by
    simpa only [map_zero] using hfd_F.comp (0 : EuclideanSpace ℝ (Fin 2)) eL.hasFDerivAt
  have hfd : HasFDerivAt G (eSymmL.comp (L.comp eL)) 0 :=
    (eSymmL.hasFDerivAt (x := (F ∘ eL) 0)).comp (0 : EuclideanSpace ℝ (Fin 2)) hFe
  have hW_eq : extChartVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V 0 = G := by
    ext x i
    rw [extChartVectorField_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq]
    exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) (congrFun htriv x)
  refine ⟨hV0, hV, hfd, ?_⟩
  rw [isHurwitzStable_leviCivitaConnection_iff _ hV0 (hV.mdifferentiableAt one_ne_zero),
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hW_eq, hfd.fderiv]
  change ((e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (L.comp ((e.symm.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))))).IsHurwitzStable ↔
    M.IsHurwitzStable
  rw [ContinuousLinearMap.isHurwitzStable_conj_iff e.symm L,
    Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff]

/-- **Positive 2D nonlinear Riemannian stability witness**: `nonlinearSpiralSinkField` has `0` as an
isolated equilibrium and is locally exponentially stable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLocallyExponentiallyStableEquilibrium_nonlinearSpiralSinkField :
    IsLocallyExponentiallyStableEquilibrium 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      nonlinearSpiralSinkField 0 ∧
    (∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), nonlinearSpiralSinkField x ≠ 0) := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -2 else -1) else (if j = 0 then 1 else -2)
  have hM : M.IsHurwitzStable := Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ by
    rw [Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [M]
  have hfd_F : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
      if i = 0 then -2 * y 0 - y 1 + (y 0) ^ 2 else y 0 - 2 * y 1 + (y 1) ^ 2)
      (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
    let g' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) i).comp (LinearMap.toContinuousLinearMap M.mulVecLin)
    have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then -2 * y 0 - y 1 + (y 0) ^ 2 else y 0 - 2 * y 1 + (y 1) ^ 2)
        (ContinuousLinearMap.pi g') 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · refine ((((hasFDerivAt_apply (0 : Fin 2) (0 : Fin 2 → ℝ)).const_mul (-2)).sub
          (hasFDerivAt_apply (1 : Fin 2) _)).add ((hasFDerivAt_apply (0 : Fin 2) _).pow 2)
        ).congr_fderiv (by ext v; simp [g', M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
      · refine (((hasFDerivAt_apply (0 : Fin 2) (0 : Fin 2 → ℝ)).sub
          ((hasFDerivAt_apply (1 : Fin 2) _).const_mul 2)).add
          ((hasFDerivAt_apply (1 : Fin 2) _).pow 2)).congr_fderiv
          (by ext v; simp [g', M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
    exact hpi.congr_fderiv (by ext v i; rfl)
  have hcd_F : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
      if i = 0 then -2 * y 0 - y 1 + (y 0) ^ 2 else y 0 - 2 * y 1 + (y 1) ^ 2) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ -2 * y 0 - y 1 + (y 0) ^ 2
      fun_prop
    · change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ y 0 - 2 * y 1 + (y 1) ^ 2
      fun_prop
  obtain ⟨hV0, hV, _, hiff⟩ := euclidean_field_bridge (by ext i; fin_cases i <;> simp) hcd_F hfd_F
  exact ⟨isLocallyExponentiallyStableEquilibrium_of_isHurwitzStable _ hV hV0 (hiff.mpr hM),
    eventually_ne_zero_of_isHurwitzStable_leviCivitaConnection _ hV0
      (hV.mdifferentiableAt one_ne_zero) (hiff.mpr hM)⟩

/-- **Negative 2D non-Hurwitz sharpness witness**: `nonlinearCenterCubicField` vanishes at `0` and
is smooth, yet is neither locally exponentially stable as a normed-space ODE nor locally
exponentially stable with respect to `riemannianEDist`. -/
theorem not_isLocallyExponentiallyStableEquilibrium_nonlinearCenterCubicField :
    nonlinearCenterCubicField 0 = 0 ∧
    ¬ ODE.IsLocallyExponentiallyStableAt nonlinearCenterCubicField 0 ∧
    ¬ IsLocallyExponentiallyStableEquilibrium 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        nonlinearCenterCubicField 0 := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  have hM_not : ¬ M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]; push Not
    refine ⟨Complex.I, ?_, by simp⟩
    rw [Matrix.charpoly_fin_two]; simp [M, Matrix.trace, Matrix.det_fin_two]
  have hfd_F : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
      if i = 0 then -(y 1) - y 0 * ((y 0) ^ 2 + (y 1) ^ 2)
      else y 0 - y 1 * ((y 0) ^ 2 + (y 1) ^ 2))
      (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
    let g' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) i).comp (LinearMap.toContinuousLinearMap M.mulVecLin)
    have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then -(y 1) - y 0 * ((y 0) ^ 2 + (y 1) ^ 2)
        else y 0 - y 1 * ((y 0) ^ 2 + (y 1) ^ 2))
        (ContinuousLinearMap.pi g') 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · refine ((hasFDerivAt_apply (1 : Fin 2) (0 : Fin 2 → ℝ)).neg.sub
          ((hasFDerivAt_apply (0 : Fin 2) _).mul (((hasFDerivAt_apply (0 : Fin 2) _).pow 2).add
            ((hasFDerivAt_apply (1 : Fin 2) _).pow 2)))).congr_fderiv
          (by ext v; simp [g', M, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      · refine ((hasFDerivAt_apply (0 : Fin 2) (0 : Fin 2 → ℝ)).sub
          ((hasFDerivAt_apply (1 : Fin 2) _).mul (((hasFDerivAt_apply (0 : Fin 2) _).pow 2).add
            ((hasFDerivAt_apply (1 : Fin 2) _).pow 2)))).congr_fderiv
          (by ext v; simp [g', M, Matrix.mulVec, dotProduct])
    exact hpi.congr_fderiv (by ext v i; rfl)
  have hcd_F : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
      if i = 0 then -(y 1) - y 0 * ((y 0) ^ 2 + (y 1) ^ 2)
      else y 0 - y 1 * ((y 0) ^ 2 + (y 1) ^ 2)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ -(y 1) - y 0 * ((y 0) ^ 2 + (y 1) ^ 2)
      fun_prop
    · change ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ y 0 - y 1 * ((y 0) ^ 2 + (y 1) ^ 2)
      fun_prop
  obtain ⟨hW0, hV, hfd, hiff⟩ := euclidean_field_bridge (by ext i; fin_cases i <;> simp) hcd_F hfd_F
  refine ⟨hW0, fun hstab ↦ hM_not ?_,
    fun hstab ↦ hM_not (hiff.mp (hstab.isHurwitzStable _ (hV.mdifferentiableAt one_ne_zero)))⟩
  have hA := (ContinuousLinearMap.isHurwitzStable_conj_iff
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (LinearMap.toContinuousLinearMap M.mulVecLin)).mp (hstab.isHurwitzStable hfd)
  rwa [Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff] at hA

end Witnesses

end Dynamics

end
