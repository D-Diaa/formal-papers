/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.SpecificLimits.Normed
import PaperLib.Analysis.PDE.AvellanedaLin.ExcessDecay
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Avellaneda–Lin Uniform Interior Lipschitz Regularity

This module proves the Avellaneda–Lin (1987) uniform interior Lipschitz estimate for
divergence-form elliptic equations `-div (A (ε⁻¹ • x) ∇u) = 0` with `ℤᵈ`-periodic, symmetric,
uniformly elliptic, Hölder-continuous coefficients `A`.

## Main Result

* `PaperLib.AvellanedaLin.periodic_lipschitz_estimate`: for every `d ≥ 1` and every
  `ℤᵈ`-periodic, symmetric, uniformly elliptic, `C^{0,α}` matrix field `A : ℝᵈ → M_{d×d}(ℝ)`,
  there exists `C_lip > 0` independent of `ε > 0` and `u` such that every weak solution
  `u ∈ W^{1,2}(B(0, 1))` of `-div (A (ε⁻¹ • x) ∇u) = 0` admits a representative `u_rep =ᵐ u` on
  `B(0, 1)` satisfying `|u_rep x - u_rep y| ≤ C_lip * ‖W1p.value u‖ * dist x y` for all
  `x, y ∈ B(0, 1/2)`.

## Proof Architecture

1. **Multi-scale iteration** (`exists_iterated_excess_decay`): iterating `oneStep_excess_decay` down
   to the stopping scale `r = θ ^ k` (the first `k` with `ε / θ ^ k ≥ ε₀`) produces affine
   correctors `(a_k, p_k)` with uniformly bounded slope `‖p_k‖ ≤ C_step / (1 - √θ)` and
   `⨍_{B(0, r)} |u - w_k|² ≤ θ ^ (3 * k)`.
2. **Microscopic blow-up and Schauder regularity** (`exists_centered_gradient_bound`): rescaling
   `W(y) = r⁻¹ (u(r y) - a_k)` on `B(0, 1)` yields a solution with coefficients
   `A((r / ε) y + z)` whose `C^{0, α/2}` seminorm is uniformly bounded (since `r / ε ≤ ε₀⁻¹`).
   Combining interior Caccioppoli (`ball_caccioppoli`) with `TauCeti.PDE` divergence-form Schauder
   regularity
   (`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`)
   bounds `‖∇u‖ ≤ C_loc` a.e. on `B(0, r / 2)`.
3. **Covering and `W^{1,∞}` Lipschitz representative** (`periodic_lipschitz_estimate`):
   translating to every `x₀ ∈ closedBall 0 (1/2)`, taking a finite subcover, upgrading
   `u|_{B(0, 1/2)}` to `W^{1,∞}(B(0, 1/2))` via `TauCeti.PDE.continuousOn_preciseRepresentative`,
   and applying `W1p.lipschitzOnWith_preciseRepresentative_of_convex` yields the uniform interior
   Lipschitz estimate.

## References

* M. Avellaneda and F.-H. Lin, *Compactness methods in the theory of homogenization*,
  Comm. Pure Appl. Math. 40 (1987), no. 6, 803–847 (DOI: `10.1002/cpa.3160400607`).
* Z. Shen, *Periodic Homogenization of Elliptic Systems*, Operator Theory: Advances and
  Applications, Vol. 269, Birkhäuser, 2018 (DOI: `10.1007/978-3-319-91214-1`).
-/

public section

namespace PaperLib
namespace AvellanedaLin

noncomputable section

open Filter MeasureTheory TopologicalSpace TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff Distributions Topology

/-! ### 1. Coefficient Continuity, Rescaled Hölder Bounds, and Pointwise `C^{0,α} + L²` Bounds -/

/-- Rescaled continuous uniformly elliptic matrix fields define an `L^∞` energy integrand. -/
private theorem memLp_energyIntegrand_rescaled {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A (s • x + z)) 0 0) ⊤
      (volume.restrict (Ω : Set _)) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hA_ae : AEStronglyMeasurable (fun x ↦ A (s • x + z)) (volume.restrict (Ω : Set _)) :=
    (hA_cont.comp ((continuous_const_smul s).add continuous_const)).aestronglyMeasurable
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hEll.upper_nonneg
    hA_ae aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Linearity in the left argument of `energyFormH1` for rescaled continuous elliptic matrices. -/
private theorem energyFormH1_sub_left_rescaled {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (u v w : W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun x ↦ A (s • x + z)) 0 0 (u - v) w =
      TauCeti.PDE.energyFormH1 (fun x ↦ A (s • x + z)) 0 0 u w -
      TauCeti.PDE.energyFormH1 (fun x ↦ A (s • x + z)) 0 0 v w :=
  TauCeti.PDE.energyFormH1_sub_left (b := 0) (c := 0)
    (memLp_energyIntegrand_rescaled hA_cont hEll Ω s z) u w v

/-- Scaling `⨍_s |W1p.value (c • u)|²` by `c²`. -/
private theorem setAverage_sq_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ⊆ (Ω : Set _)) (c : ℝ) (u : W1p volume Ω 2) :
    (⨍ x in s, W1p.value (c • u) x ^ 2) = c ^ 2 * ⨍ x in s, W1p.value u x ^ 2 := by
  have hae : (fun x ↦ W1p.value (c • u) x ^ 2) =ᵐ[volume.restrict s]
      fun x ↦ c ^ 2 * W1p.value u x ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (W1p.value_smul_ae c u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [average_congr hae, setAverage_eq, integral_const_mul, setAverage_eq, smul_eq_mul, smul_eq_mul]
  ring

/-- Almost-everywhere value of `c • (u - v)`. -/
private theorem value_smul_sub_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u v : W1p volume Ω 2) :
    (W1p.value (c • (u - v)) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ c * (W1p.value u x - W1p.value v x) := by
  filter_upwards [W1p.value_smul_ae c (u - v), W1p.value_sub_ae u v] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply]

/-- Almost-everywhere gradient of `c • u`. -/
private theorem gradient_smul_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : W1p volume Ω 2) :
    (W1p.gradient (c • u) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ c • W1p.gradient u x := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  filter_upwards [Lp.coeFn_smul c (W1p.gradient u)] with x hx
  rw [hx, Pi.smul_apply]

/-- Almost-everywhere gradient of `u - v`. -/
private theorem gradient_sub_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p volume Ω 2) :
    (W1p.gradient (u - v) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.gradient u x - W1p.gradient v x := by
  rw [← W1p.gradientL_apply, map_sub]
  simp only [W1p.gradientL_apply]
  filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)] with x hx
  rw [hx, Pi.sub_apply]

/-- Pull back a Lebesgue almost-everywhere property along an invertible affine dilation
`x ↦ b + s • x` mapping an open set `S` into `T`. -/
private theorem ae_comp_affine_scale {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsOpen S) (b : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s)
    (hmaps : ∀ x ∈ S, b + s • x ∈ T) {P : EuclideanSpace ℝ (Fin d) → Prop}
    (hP : ∀ᵐ y ∂volume.restrict T, P y) :
    ∀ᵐ x ∂volume.restrict S, P (b + s • x) := by
  have hmap_ac : Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ b + s • x) (volume.restrict S) ≪
      volume.restrict T :=
    Measure.absolutelyContinuous_of_le_smul
      (MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (s := S) (t := T) (f := fun x ↦ b + s • x) (c := s ^ d) hS
        (fun x _ ↦ ((hasFDerivAt_const b x).add
          ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)).differentiableAt.differentiableWithinAt)
        (fun _ _ _ _ h ↦ smul_right_injective _ hs.ne' (add_left_cancel h))
        hmaps (pow_pos hs d)
        (fun x _ ↦ by
          have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ b + s • y) x =
              s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
            have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ b + s • y)
                (0 + s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
              (hasFDerivAt_const b x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)
            rw [h.fderiv, zero_add]
          have hlm : ((s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
                EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
              s • LinearMap.id := by ext; simp
          rw [hfd, ContinuousLinearMap.det, hlm, LinearMap.det_smul, LinearMap.det_id, mul_one,
            finrank_euclideanSpace_fin, abs_of_pos (pow_pos hs d)]))
  exact ae_comp_of_map_absolutelyContinuous
    (continuous_const.add (continuous_const_smul s)).aemeasurable hmap_ac hP

/-- Change-of-variables identity relating the `L²` average of `rescaleBallW1p r (u - w)` on
`B(0, θ)` to the `L²` average of `u - w` on `B(0, r * θ)`. -/
private theorem setAverage_sq_rescaleBallW1p_sub_ball {d : ℕ}
    {r θ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))))
    (u w : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2) :
    (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
      W1p.value (rescaleBallW1p hr hball (u - w)) y ^ 2) =
    ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r * θ),
      (W1p.value u x - W1p.value w x) ^ 2 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hθ_sub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆ (B₁ : Set _) :=
    Metric.ball_subset_ball hθ1.le
  have hvol_eq : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r * θ)) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) := by
    have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) (mul_pos hr hθ)
    have h2 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) hθ
    rw [Measure.real_def, Measure.real_def, h1, h2, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (mul_pos hr hθ).le d),
      ENNReal.toReal_ofReal (pow_nonneg hθ.le d), mul_pow]
    ring
  have himg : (fun y : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)) + r • y) ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r * θ) := by
    ext x
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, zero_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_of_pos_left hy hr
    · intro hx
      refine ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_lt_iff₀ hr).mpr (by linarith)
  have hcov : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r * θ),
        (W1p.value u x - W1p.value w x) ^ 2 =
      r ^ d * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
        (W1p.value u (0 + r • y) - W1p.value w (0 + r • y)) ^ 2 := by
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)) + r • y)
      Metric.isOpen_ball.measurableSet
      (fun y _ ↦ ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) y).add
        ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)).hasFDerivWithinAt)
      (fun _ _ _ _ h ↦ smul_right_injective _ hr.ne' (add_left_cancel h))
      (fun x ↦ (W1p.value u x - W1p.value w x) ^ 2)]
    have hdet : |((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
        r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).det| = r ^ d := by
      rw [zero_add]
      have hlm : ((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
          r • LinearMap.id := by ext; simp
      rw [ContinuousLinearMap.det, hlm, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d)]
    simp_rw [hdet, smul_eq_mul, integral_const_mul]
  have hsub_ae : (W1p.value (u - w) : _ → _) =ᵐ[volume.restrict (B₁ : Set _)]
      fun x ↦ W1p.value u x - W1p.value w x := by
    filter_upwards [W1p.value_sub_ae u w] with x hx
    rw [hx, Pi.sub_apply]
  have hpull := ae_comp_affine_scale (S := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    Metric.isOpen_ball (0 : EuclideanSpace ℝ (Fin d)) hr (fun y hy ↦ by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [zero_add, norm_smul, Real.norm_of_nonneg hr.le]
      linarith [mul_lt_mul_of_pos_left hy hr]) hsub_ae
  have hcongr_y : (fun y ↦ W1p.value (rescaleBallW1p hr hball (u - w)) y ^ 2)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)]
      fun y ↦ (W1p.value u (0 + r • y) - W1p.value w (0 + r • y)) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ_sub1
        (value_rescaleBallW1p_ae hr hball (u - w)),
      ae_restrict_of_ae_restrict_of_subset hθ_sub1 hpull] with y h1 h2
    rw [h1, h2]
  have hvolθ_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hθ).ne' measure_ball_lt_top.ne
  have _ := hr1
  rw [average_congr hcongr_y, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    hvol_eq, hcov]
  have hrd : r ^ d ≠ 0 := (pow_pos hr d).ne'
  field_simp [hrd, hvolθ_pos.ne']

/-- Algebraic combination identity for rescaled corrected affine functions across one iteration
step. -/
private theorem value_rescaleBallW1p_correctedAffine_comb_ae {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {r ε σ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (a_m a' : ℝ) (p_m p' p_next : EuclideanSpace ℝ (Fin d))
    (hp_eq : r • p_next = r • p_m + σ • p') :
    let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∀ᵐ y ∂volume.restrict (B₁ : Set _),
      W1p.value (rescaleBallW1p hr hball
          (correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a_m p_m)) y +
        σ * W1p.value (correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball
          (ε / r) (div_pos hε hr) z a' p') y =
      W1p.value (rescaleBallW1p hr hball
          (correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball
            ε hε z (a_m + σ * a') p_next)) y := by
  intro B₁
  have hεr : 0 < ε / r := div_pos hε hr
  filter_upwards [
    value_rescaleBallW1p_correctedAffineW1p_ae (Ω := B₁) hA_per hA_cont hEll
      Metric.isBounded_ball hr hball ε hε z a_m p_m,
    value_rescaleBallW1p_correctedAffineW1p_ae (Ω := B₁) hA_per hA_cont hEll
      Metric.isBounded_ball hr hball ε hε z (a_m + σ * a') p_next,
    value_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball
      (ε / r) hεr z a' p',
    value_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball
      (ε / r) hεr (ε⁻¹ • (0 : EuclideanSpace ℝ (Fin d)) + z) (a_m + ⟪p_m, 0⟫_ℝ) (r • p_m),
    value_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball
      (ε / r) hεr (ε⁻¹ • (0 : EuclideanSpace ℝ (Fin d)) + z)
      ((a_m + σ * a') + ⟪p_next, 0⟫_ℝ) (r • p_next)] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  simp only [smul_zero, zero_add, inner_zero_right, add_zero]
  rw [hp_eq]
  simp only [inner_add_left, inner_smul_left, conj_trivial]
  have hsum_eq : ∑ j : Fin d, (r • p_m + σ • p') j *
      (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z)) =
      (∑ j : Fin d, (r • p_m) j *
        (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z))) +
      σ * ∑ j : Fin d, p' j *
        (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsum_eq]; ring

/-- A matrix field with entrywise `α`-Hölder continuity (`0 < α`) is continuous. -/
private theorem continuous_of_matrix_holder {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {α M_hol : ℝ} (hα_pos : 0 < α) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α) :
    Continuous A := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦
    Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  refine ⟨(ε / (M_hol + 1)) ^ α⁻¹, by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |A y i j - A x i j| ≤ M_hol * dist y x ^ α := hA_hol y x i j
  have hpow : dist y x ^ α ≤ ((ε / (M_hol + 1)) ^ α⁻¹) ^ α :=
    Real.rpow_le_rpow dist_nonneg hy.le hα_pos.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
  have h2 : M_hol * dist y x ^ α ≤ M_hol * (ε / (M_hol + 1)) :=
    mul_le_mul_of_nonneg_left hpow hM_hol
  have h3 : M_hol * (ε / (M_hol + 1)) < (M_hol + 1) * (ε / (M_hol + 1)) :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  rw [mul_div_cancel₀ _ (by linarith)] at h3
  exact (h1.trans h2).trans_lt h3

/-- `thickening (1/4) (ball 0 (1/2))` is contained in `ball 0 (3/4)`. -/
private theorem thickening_ball_half_subset {d : ℕ} :
    Metric.thickening (1 / 4 : ℝ) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) := by
  intro y hy
  rw [Metric.mem_thickening_iff] at hy
  obtain ⟨w, hw, hdist⟩ := hy
  rw [Metric.mem_ball] at hw ⊢
  linarith [dist_triangle y w 0]

/-- Rescaled matrix bilinear form satisfies a uniform `α/2`-Hölder bound on
`thickening (1/4) (ball 0 (1/2))` whenever the scaling factor `s` satisfies `0 < s ≤ B`. -/
private theorem holderOnWith_matrixBilinearForm_rescaled {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {α M_hol : ℝ} (hα_pos : 0 < α) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α)
    {B : ℝ} (hB : 0 < B) {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ B)
    (z : EuclideanSpace ℝ (Fin d)) :
    HolderOnWith (((d : ℝ) ^ 2 * M_hol * B ^ α * (2 : ℝ) ^ (α / 2)).toNNReal)
      ⟨α / 2, by positivity⟩
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (A (s • y + z)))
      (Metric.thickening (1 / 4 : ℝ) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
  let Ka : ℝ≥0 := ((d : ℝ) ^ 2 * M_hol * B ^ α * (2 : ℝ) ^ (α / 2)).toNNReal
  let α' : ℝ≥0 := ⟨α / 2, by positivity⟩
  have hKa_val : (Ka : ℝ) = (d : ℝ) ^ 2 * M_hol * B ^ α * (2 : ℝ) ^ (α / 2) :=
    Real.coe_toNNReal _ (by positivity)
  intro y₁ hy₁ y₂ hy₂
  have hy₁' : y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) :=
    thickening_ball_half_subset hy₁
  have hy₂' : y₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) :=
    thickening_ball_half_subset hy₂
  have hdist_le2 : dist y₁ y₂ ≤ 2 := by
    rw [Metric.mem_ball] at hy₁' hy₂'
    linarith [dist_triangle_right y₁ y₂ 0]
  have hnorm_diff :
      ‖TauCeti.PDE.matrixBilinearForm (A (s • y₁ + z)) -
        TauCeti.PDE.matrixBilinearForm (A (s • y₂ + z))‖ ≤
        (Ka : ℝ) * dist y₁ y₂ ^ (α' : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    rw [sub_apply, sub_apply,
      TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.matrixBilinearForm_apply,
      Real.norm_eq_abs]
    have hdot : dotProduct η.ofLp ((A (s • y₁ + z)).mulVec ξ.ofLp) -
        dotProduct η.ofLp ((A (s • y₂ + z)).mulVec ξ.ofLp) =
        ∑ i : Fin d, ∑ j : Fin d,
          η i * ((A (s • y₁ + z) i j - A (s • y₂ + z) i j) * ξ j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot]
    have hdist_arg : dist (s • y₁ + z) (s • y₂ + z) = s * dist y₁ y₂ := by
      rw [dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
        dist_eq_norm]
    have hpow_le : (s * dist y₁ y₂) ^ α ≤ B ^ α * (2 : ℝ) ^ (α / 2) * dist y₁ y₂ ^ (α / 2) := by
      rw [Real.mul_rpow hs_pos.le dist_nonneg]
      have hsB : s ^ α ≤ B ^ α := Real.rpow_le_rpow hs_pos.le hs_le hα_pos.le
      have hd_split : dist y₁ y₂ ^ α = dist y₁ y₂ ^ (α / 2) * dist y₁ y₂ ^ (α / 2) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := y₁) (y := y₂)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα_pos.ne', Real.zero_rpow (by positivity), mul_zero]
        · rw [← Real.rpow_add hpos]; ring_nf
      have hd_half : dist y₁ y₂ ^ (α / 2) ≤ (2 : ℝ) ^ (α / 2) :=
        Real.rpow_le_rpow dist_nonneg hdist_le2 (by positivity)
      calc s ^ α * dist y₁ y₂ ^ α
          = s ^ α * (dist y₁ y₂ ^ (α / 2) * dist y₁ y₂ ^ (α / 2)) := by rw [hd_split]
        _ ≤ B ^ α * ((2 : ℝ) ^ (α / 2) * dist y₁ y₂ ^ (α / 2)) :=
            mul_le_mul hsB (mul_le_mul_of_nonneg_right hd_half (by positivity))
              (by positivity) (by positivity)
        _ = B ^ α * (2 : ℝ) ^ (α / 2) * dist y₁ y₂ ^ (α / 2) := by ring
    calc |∑ i : Fin d, ∑ j : Fin d,
            η i * ((A (s • y₁ + z) i j - A (s • y₂ + z) i j) * ξ j)|
        ≤ ∑ i : Fin d, |∑ j : Fin d,
            η i * ((A (s • y₁ + z) i j - A (s • y₂ + z) i j) * ξ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            |η i * ((A (s • y₁ + z) i j - A (s • y₂ + z) i j) * ξ j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d,
            ‖η‖ * (M_hol * (B ^ α * (2 : ℝ) ^ (α / 2) * dist y₁ y₂ ^ (α / 2)) * ‖ξ‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hηi : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
          have hξj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
          have hAij : |A (s • y₁ + z) i j - A (s • y₂ + z) i j| ≤
              M_hol * (B ^ α * (2 : ℝ) ^ (α / 2) * dist y₁ y₂ ^ (α / 2)) := by
            refine (hA_hol _ _ i j).trans ?_
            rw [hdist_arg]
            exact mul_le_mul_of_nonneg_left hpow_le hM_hol
          exact mul_le_mul hηi
            (mul_le_mul hAij hξj (abs_nonneg _) (by positivity))
            (by positivity) (norm_nonneg η)
      _ = (Ka : ℝ) * dist y₁ y₂ ^ (α' : ℝ) * ‖η‖ * ‖ξ‖ := by
          have hα'_val : (α' : ℝ) = α / 2 := rfl
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            hKa_val, hα'_val]
          ring
  rw [edist_dist, edist_dist]
  have hrhs : (Ka : ℝ≥0∞) * (ENNReal.ofReal (dist y₁ y₂)) ^ (α' : ℝ) =
      ENNReal.ofReal ((Ka : ℝ) * dist y₁ y₂ ^ (α' : ℝ)) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg Ka), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α')]
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hnorm_diff)

/-- Pointwise bound on `B(0, 1/2)` from an `α'`-Hölder bound on `B(0, 1/2)` and an `L²` bound on
`B(0, 3/4)`. -/
private theorem norm_le_of_holderOnWith_and_L2 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K α' : ℝ≥0} (hhol : HolderOnWith K α' f (Metric.ball 0 (1 / 2)))
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)))}
    (hfg : f =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))] g)
    {C_g : ℝ} (_hC_g : 0 ≤ C_g) (hg : ‖g‖ ≤ C_g) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ‖f x‖ ≤ Real.sqrt (2 * (K : ℝ) ^ 2 +
        2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))⁻¹ * C_g ^ 2) := by
  intro x hx
  have h12_34 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) := Metric.ball_subset_ball (by norm_num)
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  let μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpt : ∀ᵐ y ∂μ, ‖f x‖ ^ 2 ≤ 2 * (K : ℝ) ^ 2 + 2 * ‖g y‖ ^ 2 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hfg] with y hy hfy
    have hdist1 : dist x y ≤ 1 := by
      rw [Metric.mem_ball] at hx hy
      linarith [dist_triangle_right x y 0]
    have hhol_xy : ‖f x - f y‖ ≤ (K : ℝ) := by
      have h := hhol.dist_le hx hy
      rw [dist_eq_norm] at h
      have hpow : dist x y ^ (α' : ℝ) ≤ 1 :=
        Real.rpow_le_one dist_nonneg hdist1 (NNReal.coe_nonneg α')
      exact h.trans (mul_le_of_le_one_right (NNReal.coe_nonneg K) hpow)
    have htri : ‖f x‖ ≤ (K : ℝ) + ‖g y‖ := by
      calc ‖f x‖ = ‖(f x - f y) + f y‖ := by rw [sub_add_cancel]
        _ ≤ ‖f x - f y‖ + ‖f y‖ := norm_add_le _ _
        _ ≤ (K : ℝ) + ‖g y‖ := add_le_add hhol_xy (by rw [hfy])
    have hsq : ‖f x‖ ^ 2 ≤ ((K : ℝ) + ‖g y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg ((K : ℝ) - ‖g y‖)]
  have hint_g : Integrable (fun y ↦ ‖g y‖ ^ 2) μ :=
    ((Lp.memLp g).mono_measure (Measure.restrict_mono h12_34 le_rfl)).norm.integrable_sq
  have hpt_int : Integrable (fun y ↦ 2 * (K : ℝ) ^ 2 + 2 * ‖g y‖ ^ 2) μ :=
    (integrable_const _).add (hint_g.const_mul 2)
  have hint_le := integral_mono_ae (integrable_const _) hpt_int hpt
  rw [integral_const, smul_eq_mul, integral_add (integrable_const _) (hint_g.const_mul 2),
    integral_const, smul_eq_mul, integral_const_mul, Measure.real_def,
    Measure.restrict_apply_univ, ← Measure.real_def] at hint_le
  have hg_int : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖g y‖ ^ 2 ≤ C_g ^ 2 := by
    have hnorm_eq : ‖g‖ ^ 2 =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), ‖g y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
    have hmono := setIntegral_mono_set ((Lp.memLp g).norm.integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr h12_34, measure_empty]))
    exact hmono.trans (hnorm_eq.symm.trans_le (pow_le_pow_left₀ (norm_nonneg g) hg 2))
  have hsq_le : ‖f x‖ ^ 2 ≤ 2 * (K : ℝ) ^ 2 +
      2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))⁻¹ * C_g ^ 2 := by
    have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) * ‖f x‖ ^ 2 ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) * (2 * (K : ℝ) ^ 2) +
        2 * C_g ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hvol_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hvol_pos.ne', one_mul] at hmul
    linarith
  exact le_of_sq_le_sq
    (hsq_le.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)

/-! ### 2. Multi-Scale Excess Iteration and Stopping-Scale Schauder Bound -/

/-- Multi-scale Avellaneda–Lin excess iteration down to any `m` with `ε / θ ^ j < ε₀` for all
`j < m`. Produces `(a_m, p_m)` with `‖p_m‖ ≤ C_step * ∑_{j < m} (√θ)^j` and
`⨍_{B(0, θ^m)} |u - correctedAffineW1p ... a_m p_m|² ≤ θ ^ (3 * m)`. -/
private theorem exists_iterated_excess_decay {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {θ ε₀ C_step : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4) (_hC_step : 0 < C_step)
    (hstep : ∀ {ε' : ℝ} (hε' : 0 < ε'), ε' < ε₀ →
      ∀ (z : EuclideanSpace ℝ (Fin d))
        (v : W1p volume
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
        (∀ w : W1p0 volume
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
          TauCeti.PDE.energyFormH1 (fun x ↦ A (ε'⁻¹ • x + z)) 0 0 v w.1 = 0) →
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value v x ^ 2) ≤ 1 →
        ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
          |a| + ‖p‖ ≤ C_step ∧
          ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
            (W1p.value v x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
              Metric.isBounded_ball ε' hε' z a p) x) ^ 2 ≤ θ ^ 3)
    {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2)
    (hu_sol : ∀ v : W1p0 volume
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
      TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u v.1 = 0)
    (hu_avg : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value u x ^ 2) ≤ 1)
    (m : ℕ) (hm : ∀ j < m, ε / θ ^ j < ε₀) :
    ∃ (a : ℝ) (p : EuclideanSpace ℝ (Fin d)),
      ‖p‖ ≤ C_step * ∑ j ∈ Finset.range m, (Real.sqrt θ) ^ j ∧
      ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ m),
        (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
          Metric.isBounded_ball ε hε z a p) x) ^ 2 ≤ θ ^ (3 * m) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  induction m with
  | zero =>
    refine ⟨0, 0, by simp, ?_⟩
    simp only [pow_zero, mul_zero]
    have hw0 : (W1p.value (correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball
        ε hε z 0 0) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (B₁ : Set _)] fun _ ↦ 0 := by
      filter_upwards [value_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball
        ε hε z 0 0] with x hx
      rw [hx]; simp
    have hae : (fun x ↦ (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll B₁
        Metric.isBounded_ball ε hε z 0 0) x) ^ 2)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        fun x ↦ W1p.value u x ^ 2 := by
      filter_upwards [hw0] with x hx
      rw [hx, sub_zero]
    rw [average_congr hae]
    exact hu_avg
  | succ m ih =>
    obtain ⟨a_m, p_m, hp_m, havg_m⟩ := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hθ_lt1 : θ < 1 := by linarith
    have hrm_pos : 0 < θ ^ m := pow_pos hθ_pos m
    have hrm_le1 : θ ^ m ≤ 1 := pow_le_one₀ hθ_pos.le hθ_lt1.le
    have hball_m : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ m) ⊆ (B₁ : Set _) :=
      Metric.ball_subset_ball hrm_le1
    let ρ : ℝ := Real.sqrt θ
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hθ_pos
    let σ : ℝ := θ ^ m * ρ ^ m
    have hσ_pos : 0 < σ := by positivity
    have hσ_sq : σ ^ 2 = θ ^ (3 * m) := by
      dsimp only [σ, ρ]
      have hρ_sq : (Real.sqrt θ ^ m) ^ 2 = θ ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hθ_pos.le]
      rw [mul_pow, hρ_sq, ← pow_mul, ← pow_add, show m * 2 + m = 3 * m by ring]
    let w_m := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a_m p_m
    let v_m : W1p volume B₁ 2 := σ⁻¹ • rescaleBallW1p hrm_pos hball_m (u - w_m)
    have hεm_pos : 0 < ε / θ ^ m := div_pos hε hrm_pos
    have hεm_lt : ε / θ ^ m < ε₀ := hm m (Nat.lt_succ_self m)
    have hv_sol : ∀ w : W1p0 volume B₁ 2,
        TauCeti.PDE.energyFormH1 (fun y ↦ A ((ε / θ ^ m)⁻¹ • y + z)) 0 0 v_m w.1 = 0 := by
      intro w
      dsimp only [v_m]
      rw [TauCeti.PDE.energyFormH1_smul_left]
      have hdiff_sol : ∀ v : W1p0 volume B₁ 2,
          TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 (u - w_m) v.1 = 0 := fun v ↦ by
        rw [energyFormH1_sub_left_rescaled hA_cont hEll B₁ ε⁻¹ z, hu_sol v,
          energyFormH1_correctedAffineW1p_eq_zero hA_per hA_cont hEll B₁
            Metric.isBounded_ball ε hε z a_m p_m v, sub_zero]
      have hres := energyFormH1_rescaleBallW1p_eq_zero hA_cont hEll hrm_pos hball_m hε z
        hdiff_sol w
      simp only [smul_zero, zero_add] at hres
      rw [hres, mul_zero]
    have hv_avg : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        W1p.value v_m y ^ 2) ≤ 1 := by
      dsimp only [v_m]
      rw [setAverage_sq_smul (Ω := B₁) (s := Metric.ball 0 1) subset_rfl, inv_pow,
        setAverage_sq_rescaleBallW1p hrm_pos hball_m (u - w_m)]
      have hsub_ae : (fun x ↦ W1p.value (u - w_m) x ^ 2)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ m))]
          fun x ↦ (W1p.value u x - W1p.value w_m x) ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_m (W1p.value_sub_ae u w_m)]
          with x hx
        rw [hx, Pi.sub_apply]
      rw [average_congr hsub_ae]
      calc (σ ^ 2)⁻¹ * ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ m),
              (W1p.value u x - W1p.value w_m x) ^ 2
          ≤ (σ ^ 2)⁻¹ * θ ^ (3 * m) := mul_le_mul_of_nonneg_left havg_m (by positivity)
        _ = 1 := by rw [hσ_sq, inv_mul_cancel₀ (pow_pos hθ_pos _).ne']
    obtain ⟨a', p', hap', hv_est⟩ := hstep hεm_pos hεm_lt z v_m hv_sol hv_avg
    let a_next : ℝ := a_m + σ * a'
    let p_next : EuclideanSpace ℝ (Fin d) := p_m + ρ ^ m • p'
    refine ⟨a_next, p_next, ?_, ?_⟩
    · calc ‖p_next‖ ≤ ‖p_m‖ + ‖ρ ^ m • p'‖ := norm_add_le _ _
        _ = ‖p_m‖ + ρ ^ m * ‖p'‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ C_step * (∑ j ∈ Finset.range m, ρ ^ j) + ρ ^ m * C_step :=
            add_le_add hp_m (mul_le_mul_of_nonneg_left
              (le_trans (le_add_of_nonneg_left (abs_nonneg a')) hap') (by positivity))
        _ = C_step * ∑ j ∈ Finset.range (m + 1), ρ ^ j := by
            rw [Finset.sum_range_succ]; ring
    · -- Relate `v_m - w'` on `B(0, θ)` to `σ⁻¹ • rescaleBallW1p (θ^m) (u - w_{m+1})` on `B(0, θ)`.
      let w_next := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball
        ε hε z a_next p_next
      let w' := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball
        (ε / θ ^ m) hεm_pos z a' p'
      have hθ_sub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ ⊆ (B₁ : Set _) :=
        Metric.ball_subset_ball hθ_lt1.le
      have hball_succ : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ (m + 1)) ⊆ (B₁ : Set _) :=
        Metric.ball_subset_ball (pow_le_one₀ hθ_pos.le hθ_lt1.le)
      have hres_eq : (fun y ↦ (W1p.value v_m y - W1p.value w' y) ^ 2)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ)]
          fun y ↦ (σ ^ 2)⁻¹ * W1p.value (rescaleBallW1p hrm_pos hball_m (u - w_next)) y ^ 2 := by
        have hvm_ae : (W1p.value v_m : _ → _) =ᵐ[volume.restrict (B₁ : Set _)]
            fun y ↦ σ⁻¹ * (W1p.value (rescaleBallW1p hrm_pos hball_m u) y -
              W1p.value (rescaleBallW1p hrm_pos hball_m w_m) y) := by
          dsimp only [v_m]
          rw [map_sub]
          exact value_smul_sub_ae σ⁻¹ (rescaleBallW1p hrm_pos hball_m u)
            (rescaleBallW1p hrm_pos hball_m w_m)
        have hwn_sub : (W1p.value (rescaleBallW1p hrm_pos hball_m (u - w_next)) : _ → _)
            =ᵐ[volume.restrict (B₁ : Set _)]
            fun y ↦ W1p.value (rescaleBallW1p hrm_pos hball_m u) y -
              W1p.value (rescaleBallW1p hrm_pos hball_m w_next) y := by
          rw [map_sub]
          filter_upwards [W1p.value_sub_ae (rescaleBallW1p hrm_pos hball_m u)
            (rescaleBallW1p hrm_pos hball_m w_next)] with y hy
          rw [hy, Pi.sub_apply]
        have hp_eq : θ ^ m • p_next = θ ^ m • p_m + σ • p' := by
          dsimp only [p_next, σ]; rw [smul_add, smul_smul]
        have hcomb : ∀ᵐ y ∂volume.restrict (B₁ : Set _),
            W1p.value (rescaleBallW1p hrm_pos hball_m w_m) y + σ * W1p.value w' y =
              W1p.value (rescaleBallW1p hrm_pos hball_m w_next) y :=
          value_rescaleBallW1p_correctedAffine_comb_ae hA_per hA_cont hEll hrm_pos hε hball_m
            z a_m a' p_m p' p_next hp_eq
        have hlin : ∀ (a b c d : ℝ), b + σ * c = d →
            (σ⁻¹ * (a - b) - c) ^ 2 = (σ ^ 2)⁻¹ * (a - d) ^ 2 := fun a b c d h ↦ by
          have h1 : σ⁻¹ * (a - b) - c = σ⁻¹ * (a - d) := by
            field_simp [hσ_pos.ne']; linarith
          rw [h1, mul_pow, inv_pow]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hθ_sub1 hvm_ae,
          ae_restrict_of_ae_restrict_of_subset hθ_sub1 hwn_sub,
          ae_restrict_of_ae_restrict_of_subset hθ_sub1 hcomb] with y h1 h2 h3
        rw [h1, h2]
        exact hlin _ _ _ _ h3
      rw [average_congr hres_eq, setAverage_eq, integral_const_mul, smul_eq_mul] at hv_est
      -- Change variables `x = θ^m • y` from `B(0, θ)` to `B(0, θ^(m+1))`.
      have hcov_avg : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) θ,
          W1p.value (rescaleBallW1p hrm_pos hball_m (u - w_next)) y ^ 2) =
          ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ (m + 1)),
            (W1p.value u x - W1p.value w_next x) ^ 2 := by
        simpa only [← pow_succ] using
          setAverage_sq_rescaleBallW1p_sub_ball hrm_pos hrm_le1 hθ_pos hθ_lt1 hball_m u w_next
      have hv_est' : (σ ^ 2)⁻¹ *
          ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ (m + 1)),
            (W1p.value u x - W1p.value w_next x) ^ 2 ≤ θ ^ 3 := by
        rw [← hcov_avg, setAverage_eq, smul_eq_mul]; linarith
      calc ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ (m + 1)),
              (W1p.value u x - W1p.value w_next x) ^ 2
          = σ ^ 2 * ((σ ^ 2)⁻¹ *
              ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (θ ^ (m + 1)),
                (W1p.value u x - W1p.value w_next x) ^ 2) := by
            rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hσ_pos.ne')]
        _ ≤ σ ^ 2 * θ ^ 3 := mul_le_mul_of_nonneg_left hv_est' (by positivity)
        _ = θ ^ (3 * (m + 1)) := by rw [hσ_sq, ← pow_add]; ring_nf

/-- **Microscopic Blow-Up Gradient Bound**: Caccioppoli + divergence-form Schauder regularity gives
a uniform `L^∞` gradient bound on `B(0, 1/2)` for any weak solution `W ∈ W^{1,2}(B(0, 1))` of
`-div (A (s • y + z) ∇W) = 0` with `0 < s ≤ ε₀⁻¹` and `⨍_{B(0, 1)} |W|² ≤ L2_bound`. -/
private theorem exists_blowup_gradient_bound {d : ℕ} (hd : 1 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam : ℝ} (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {α M_hol : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α)
    {ε₀ L2_bound : ℝ} (hε₀_pos : 0 < ε₀) (hL2_pos : 0 < L2_bound) :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      ∀ {s : ℝ}, 0 < s → s ≤ ε₀⁻¹ → ∀ (z : EuclideanSpace ℝ (Fin d))
        (W : W1p volume
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
        (∀ v : W1p0 volume
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
          TauCeti.PDE.energyFormH1 (fun y ↦ A (s • y + z)) 0 0 W v.1 = 0) →
        (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value W y ^ 2) ≤
          L2_bound →
        ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)),
          ‖W1p.gradient W y‖ ≤ C_loc := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hA_cont : Continuous A := continuous_of_matrix_holder hα_pos hM_hol hA_hol
  obtain ⟨C_cacc, hC_cacc_pos, hcacc⟩ := ball_caccioppoli (d := n + 1) hEll.pos hEll.le
  let vol1 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C_grad : ℝ := Real.sqrt (16 * C_cacc * vol1 * L2_bound)
  have hC_grad_nn : 0 ≤ C_grad := Real.sqrt_nonneg _
  let α' : ℝ≥0 := ⟨α / 2, by positivity⟩
  have hα'_pos : 0 < α' := by change (0 : ℝ) < α / 2; positivity
  have hα'_lt1 : α' < 1 := by change (α / 2 : ℝ) < 1; linarith
  let Ka : ℝ≥0 := (((↑(n + 1) : ℝ) ^ 2 * M_hol * ε₀⁻¹ ^ α * (2 : ℝ) ^ (α / 2))).toNNReal
  obtain ⟨C_sch, hC_sch_nn, hsch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hα'_pos hα'_lt1 (lam := lam) (Lam := Lam) (M := (Ka : ℝ))
  let K_grad : ℝ≥0 := (C_sch * ((0 : ℝ≥0) +
    ((1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + (α' : ℝ))) * C_grad))).toNNReal
  let C_loc : ℝ := max 1 (Real.sqrt (2 * (K_grad : ℝ) ^ 2 +
    2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)))⁻¹ * C_grad ^ 2))
  refine ⟨C_loc, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro s hs_pos hs_le z W hW_sol hW_L2
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let B34 : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 (3 / 4), Metric.isOpen_ball⟩
  have h34_1 : B34 ≤ B₁ := Metric.ball_subset_ball (by norm_num)
  let W34 : W1p volume B34 2 := W1p.restrictL h34_1 W
  have hW34_grad : ‖W1p.gradient W34‖ ≤ C_grad := by
    let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (n + 1) → Fin (n + 1) → ℝ))
    have hEll_W : TauCeti.PDE.UniformlyEllipticOn (B₁ : Set _) (fun y ↦ A (s • y + z)) lam Lam :=
      TauCeti.PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le
        (fun _ _ ξ ↦ hEll.lower_bound (Set.mem_univ _) ξ)
        (fun _ _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
    have hae_W : AEStronglyMeasurable (fun y ↦ A (s • y + z)) (volume.restrict (B₁ : Set _)) :=
      (hA_cont.comp ((continuous_const_smul s).add continuous_const)).aestronglyMeasurable
    have hc := hcacc hEll_W hae_W hW_sol (x₀ := 0) (r := 3 / 4) (R := 1) (by norm_num) subset_rfl
    have hint1 : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value W y ^ 2 ≤
        vol1 * L2_bound := by
      have h := hW_L2
      rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol1_pos] at h
    have hsq : ‖W1p.gradient W34‖ ^ 2 ≤ 16 * C_cacc * vol1 * L2_bound := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      have heq : ∫ y in (B34 : Set _), ‖W1p.gradient W34 y‖ ^ 2 =
          ∫ y in (B34 : Set _), ‖W1p.gradient W y‖ ^ 2 :=
        integral_congr_ae ((W1p.gradient_restrictL_ae h34_1 W).mono fun _ hy ↦ by
          dsimp only; rw [hy])
      rw [heq]
      calc ∫ y in (B34 : Set _), ‖W1p.gradient W y‖ ^ 2
          ≤ C_cacc / (1 - 3 / 4) ^ 2 *
              ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value W y ^ 2 := hc
        _ = 16 * C_cacc *
              ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value W y ^ 2 := by
            ring
        _ ≤ 16 * C_cacc * (vol1 * L2_bound) := mul_le_mul_of_nonneg_left hint1 (by positivity)
        _ = 16 * C_cacc * vol1 * L2_bound := by ring
    exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) hC_grad_nn
  have hhol_W : HolderOnWith K_grad α'
      (preciseRepresentative volume (W1p.gradient W34 : _ → _))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) := by
    have hEll_S : TauCeti.PDE.UniformlyEllipticOn
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))
        (fun y ↦ A (s • y + z)) lam Lam :=
      TauCeti.PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le
        (fun _ _ ξ ↦ hEll.lower_bound (Set.mem_univ _) ξ)
        (fun _ _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
    have hhol_A : HolderOnWith Ka α'
        (fun y ↦ TauCeti.PDE.matrixBilinearForm (A (s • y + z)))
        (Metric.thickening (1 / 4 : ℝ)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))) :=
      holderOnWith_matrixBilinearForm_rescaled hα_pos hM_hol hA_hol
        (inv_pos.mpr hε₀_pos) hs_pos hs_le z
    have hhol_G : HolderOnWith (0 : ℝ≥0) α'
        (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))))
        (Metric.thickening (1 / 4 : ℝ)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))) := by
      intro x _ y _; simp
    have hKaR : (Ka : ℝ) * (1 / 4 : ℝ) ^ (α' : ℝ) ≤ (Ka : ℝ) :=
      mul_le_of_le_one_right (NNReal.coe_nonneg Ka)
        (Real.rpow_le_one (by norm_num) (by norm_num) (NNReal.coe_nonneg α'))
    have hW34_test : ∀ φ : 𝓓(B34, ℝ),
        TauCeti.PDE.energyFormH1 (fun y ↦ A (s • y + z)) 0 0 W34
          (W1p.ofTestFunctionₗ volume B34 2 φ) =
        ∫ y in B34, ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ := fun φ ↦ by
      simp only [inner_zero_left, integral_zero]
      let v : W1p0 volume B34 2 :=
        ⟨W1p.ofTestFunctionₗ volume B34 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      change TauCeti.PDE.energyFormH1 _ 0 0 (W1p.restrictL h34_1 W) v.1 = 0
      rw [TauCeti.PDE.energyFormH1_restrictL _ 0 0 h34_1 W v]
      exact hW_sol _
    have hsch_app := hsch hEll_S hhol_A hhol_G hKaR hW34_test (by norm_num)
      thickening_ball_half_subset
    have hK_le : (C_sch * ((0 : ℝ≥0) +
        (1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + (α' : ℝ))) * ‖W1p.gradient W34‖)).toNNReal ≤
        K_grad :=
      Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW34_grad (by positivity))) hC_sch_nn)
    intro x hx y hy
    exact (hsch_app x hx y hy).trans (mul_le_mul' (ENNReal.coe_le_coe.mpr hK_le) le_rfl)
  have h12_34 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ⊆ (B34 : Set _) :=
    Metric.ball_subset_ball (by norm_num)
  have hpr_ae : preciseRepresentative volume (W1p.gradient W34 : _ → _)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))]
      (W1p.gradient W34 : _ → _) :=
    ae_restrict_of_ae_restrict_of_subset h12_34
      (ae_eq_restrict_preciseRepresentative B34.isOpen (W1p.locallyIntegrableOn_gradient W34)).symm
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hpr_ae,
    ae_restrict_of_ae_restrict_of_subset h12_34 (W1p.gradient_restrictL_ae h34_1 W)]
    with y hy hpr hres
  rw [← hres, ← hpr]
  exact (norm_le_of_holderOnWith_and_L2 hhol_W hpr_ae hC_grad_nn hW34_grad y hy).trans
    (le_max_right _ _)

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Pointwise a.e. formula on `B(0, 1)` for the rescaled corrected affine function. -/
private lemma rescale_correctedAffine_val_ae {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {ε r : ℝ} (hε : 0 < ε) (hr_pos : 0 < r)
    (hball_r : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d)) (a_k : ℝ) (p_k : EuclideanSpace ℝ (Fin d)) :
    (W1p.value (rescaleBallW1p hr_pos hball_r (correctedAffineW1p hA_per hA_cont hEll
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
        Metric.isBounded_ball ε hε z a_k p_k)) : _ → _)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ a_k + r * ⟪p_k, y⟫_ℝ + ε * ∑ j : Fin d, p_k j *
        (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z)) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hεr_pos : 0 < ε / r := div_pos hε hr_pos
  have h1 := value_rescaleBallW1p_correctedAffineW1p_ae (Ω := B₁) hA_per hA_cont hEll
    Metric.isBounded_ball hr_pos hball_r ε hε z a_k p_k
  have h2 := value_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball
    (ε / r) hεr_pos (ε⁻¹ • (0 : EuclideanSpace ℝ (Fin d)) + z)
    (a_k + ⟪p_k, 0⟫_ℝ) (r • p_k)
  filter_upwards [h1, h2] with y hy1 hy2
  have h12 := hy1.trans hy2
  simp only [smul_zero, zero_add, inner_zero_right, add_zero] at h12
  rw [h12, inner_smul_left, conj_trivial]
  have hsum_r : ∑ j : Fin d, (r • p_k) j *
      (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z)) =
      r * ∑ j : Fin d, p_k j *
        (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum_r, ← mul_assoc, div_mul_cancel₀ _ hr_pos.ne']

/-- Pure `L²`-average bound on `B(0, 1)` from pointwise a.e. affine-corrector identities. -/
private lemma blowup_L2_bound_of_ae {d : ℕ} {ε r M_S P_max : ℝ}
    (hr_pos : 0 < r) (hP_max_pos : 0 < P_max)
    (a_k : ℝ) (p_k : EuclideanSpace ℝ (Fin d)) (hp_k_le : ‖p_k‖ ≤ P_max)
    (fW fD fu fwc fwk S : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint_W : Integrable (fun y ↦ fW y ^ 2)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (hint_D : Integrable (fun y ↦ fD y ^ 2)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (hS : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      |(ε / r) * S y| ≤ M_S)
    (hwc_val : fwc =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] fun _ ↦ a_k)
    (hwk_val : fwk =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ a_k + r * ⟪p_k, y⟫_ℝ + ε * S y)
    (hW1 : fW =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ r⁻¹ * (fu y - fwc y))
    (hW2 : fD =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ fu y - fwk y)
    (havg_D : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fD y ^ 2) ≤ r ^ 2) :
    (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fW y ^ 2) ≤
      3 * (1 + P_max ^ 2 + M_S ^ 2) := by
  let μ1 := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let : IsFiniteMeasure μ1 := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hpt : ∀ᵐ y ∂μ1, fW y ^ 2 ≤ 3 * (r ^ 2)⁻¹ * fD y ^ 2 + 3 * P_max ^ 2 + 3 * M_S ^ 2 := by
    filter_upwards [hW1, hW2, hwc_val, hwk_val, hS,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y h1 h2 hwc hwk hSy hy
    have hdiff_val : fW y = r⁻¹ * fD y + ⟪p_k, y⟫_ℝ + (ε / r) * S y := by
      have hrne : r ≠ 0 := hr_pos.ne'
      rw [h1, hwc, show fu y = fD y + fwk y by linarith only [h2], hwk]
      field_simp [hrne]; ring
    rw [hdiff_val]
    have hterm2 : ⟪p_k, y⟫_ℝ ^ 2 ≤ P_max ^ 2 := by
      have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have h1' : |⟪p_k, y⟫_ℝ| ≤ P_max := (abs_real_inner_le_norm p_k y).trans
        ((mul_le_mul hp_k_le hy1.le (norm_nonneg y) hP_max_pos.le).trans_eq (mul_one _))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have hterm3 : ((ε / r) * S y) ^ 2 ≤ M_S ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSy 2
    calc (r⁻¹ * fD y + ⟪p_k, y⟫_ℝ + (ε / r) * S y) ^ 2
        ≤ 3 * (r⁻¹ * fD y) ^ 2 + 3 * ⟪p_k, y⟫_ℝ ^ 2 + 3 * ((ε / r) * S y) ^ 2 :=
          sq_add_three_le _ _ _
      _ ≤ 3 * (r ^ 2)⁻¹ * fD y ^ 2 + 3 * P_max ^ 2 + 3 * M_S ^ 2 := by
          rw [mul_pow, inv_pow, ← mul_assoc]
          exact add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm2 (by norm_num)))
            (mul_le_mul_of_nonneg_left hterm3 (by norm_num))
  have h12 : Integrable (fun y ↦ 3 * (r ^ 2)⁻¹ * fD y ^ 2 + 3 * P_max ^ 2) μ1 :=
    (hint_D.const_mul _).add (integrable_const _)
  have h123 : Integrable (fun y ↦ 3 * (r ^ 2)⁻¹ * fD y ^ 2 + 3 * P_max ^ 2 + 3 * M_S ^ 2) μ1 :=
    h12.add (integrable_const _)
  have hint_le := integral_mono_ae hint_W h123 hpt
  rw [integral_add h12 (integrable_const _),
    integral_add (hint_D.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def] at hint_le
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol1_pos.le)
  rw [setAverage_eq, smul_eq_mul] at havg_D ⊢
  have hr2_bound : 3 * (r ^ 2)⁻¹ * ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fD y ^ 2) ≤ 3 := by
    calc 3 * (r ^ 2)⁻¹ * ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
            ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fD y ^ 2)
        ≤ 3 * (r ^ 2)⁻¹ * r ^ 2 := mul_le_mul_of_nonneg_left havg_D (by positivity)
      _ = 3 := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), mul_one]
  have hvol1_ne : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := hvol1_pos.ne'
  set I_res : ℝ := ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fD y ^ 2
  have hsim : (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
      (3 * (r ^ 2)⁻¹ * I_res +
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (3 * P_max ^ 2) +
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (3 * M_S ^ 2)) =
      3 * (r ^ 2)⁻¹ * ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * I_res) +
      3 * P_max ^ 2 + 3 * M_S ^ 2 := by
    field_simp [hvol1_ne]
  calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, fW y ^ 2
      ≤ 3 * (r ^ 2)⁻¹ * ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * I_res) +
        3 * P_max ^ 2 + 3 * M_S ^ 2 := by
        rw [← hsim]; exact hmul_le
    _ ≤ 3 + 3 * P_max ^ 2 + 3 * M_S ^ 2 := add_le_add (add_le_add hr2_bound le_rfl) le_rfl
    _ = 3 * (1 + P_max ^ 2 + M_S ^ 2) := by ring

/-- `L²`-average bound on `B(0, 1)` for the blown-up solution `W(y) = r⁻¹ * (u(r y) - a_k)`
derived from the iterated excess bound on `B(0, r)` and the uniform corrector bound `Mχ`. -/
private theorem blowup_L2_bound {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_cont : Continuous A) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {Mχ P_max C_corr ε r : ℝ} (hMχ_nn : 0 ≤ Mχ)
    (hMχ : ∀ j : Fin d, ∀ᵐ y ∂UnitAddTorus.periodicBoxMeasure d (1 : ℝ),
      |(cellCorrector hA_per hA_cont hEll j).1.val y| ≤ Mχ)
    (hP_max_pos : 0 < P_max) (hε : 0 < ε) (hr_pos : 0 < r)
    (hball_r : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d))
    (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2)
    (a_k : ℝ) (p_k : EuclideanSpace ℝ (Fin d))
    (hp_k_le : ‖p_k‖ ≤ P_max) (hεr_pk : (ε / r) * ‖p_k‖ ≤ C_corr)
    (havg_r : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
        Metric.isBounded_ball ε hε z a_k p_k) x) ^ 2) ≤ r ^ 2) :
    (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      W1p.value (r⁻¹ • rescaleBallW1p hr_pos hball_r
        (u - correctedAffineW1p hA_per hA_cont hEll
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
          Metric.isBounded_ball ε hε z a_k 0)) y ^ 2) ≤
      3 * (1 + P_max ^ 2 + (C_corr * ((d : ℝ) * Mχ)) ^ 2) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let w_const := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a_k 0
  let w_k := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a_k p_k
  have hεr_pos : 0 < ε / r := div_pos hε hr_pos
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ j : Fin d, p_k j *
    (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z))
  have hwc_val : (W1p.value (rescaleBallW1p hr_pos hball_r w_const) : _ → _)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] fun _ ↦ a_k := by
    filter_upwards [rescale_correctedAffine_val_ae hA_per hA_cont hEll hε hr_pos hball_r z a_k 0]
      with y hy
    simpa only [inner_zero_left, mul_zero, add_zero, PiLp.zero_apply, zero_mul,
      Finset.sum_const_zero] using hy
  have hwk_val := rescale_correctedAffine_val_ae hA_per hA_cont hEll hε hr_pos hball_r z a_k p_k
  have hS : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      |(ε / r) * S y| ≤ C_corr * ((d : ℝ) * Mχ) := by
    have hpb_all : ∀ᵐ y ∂volume.restrict (B₁ : Set _),
        ∀ j : Fin d, |(cellCorrector hA_per hA_cont hEll j).1.val
          (torusProj ((ε / r)⁻¹ • y + z))| ≤ Mχ :=
      ae_all_iff.mpr fun j ↦ by
        have hpb := ae_pullback_eq_of_ae_eq (Ω := B₁) Metric.isBounded_ball (ε / r) hεr_pos z
          (show (fun t ↦ |(cellCorrector hA_per hA_cont hEll j).1.val t| ≤ Mχ)
            =ᵐ[UnitAddTorus.periodicBoxMeasure d (1 : ℝ)] fun _ ↦ True from
            (hMχ j).mono fun _ hy ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hy⟩)
        exact hpb.mono fun _ hy ↦ by simpa using hy
    filter_upwards [hpb_all] with y hχ
    rw [abs_mul, abs_of_pos hεr_pos]
    calc (ε / r) * |S y|
        ≤ (ε / r) * ∑ j : Fin d, |p_k j *
            (cellCorrector hA_per hA_cont hEll j).1.val (torusProj ((ε / r)⁻¹ • y + z))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hεr_pos.le
      _ ≤ (ε / r) * ∑ _j : Fin d, ‖p_k‖ * Mχ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hεr_pos.le
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p_k j)
            (hχ j) (abs_nonneg _) (norm_nonneg p_k)
      _ = ((ε / r) * ‖p_k‖) * ((d : ℝ) * Mχ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ C_corr * ((d : ℝ) * Mχ) := mul_le_mul_of_nonneg_right hεr_pk (by positivity)
  have hW1 : (W1p.value (r⁻¹ • rescaleBallW1p hr_pos hball_r (u - w_const)) : _ → _)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ r⁻¹ * (W1p.value (rescaleBallW1p hr_pos hball_r u) y -
        W1p.value (rescaleBallW1p hr_pos hball_r w_const) y) := by
    rw [(rescaleBallW1p hr_pos hball_r).map_sub]
    exact value_smul_sub_ae r⁻¹ (rescaleBallW1p hr_pos hball_r u)
      (rescaleBallW1p hr_pos hball_r w_const)
  have hW2 : (W1p.value (rescaleBallW1p hr_pos hball_r (u - w_k)) : _ → _)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y ↦ W1p.value (rescaleBallW1p hr_pos hball_r u) y -
        W1p.value (rescaleBallW1p hr_pos hball_r w_k) y := by
    rw [(rescaleBallW1p hr_pos hball_r).map_sub]
    filter_upwards [W1p.value_sub_ae (rescaleBallW1p hr_pos hball_r u)
      (rescaleBallW1p hr_pos hball_r w_k)] with y hy
    rw [hy, Pi.sub_apply]
  have havg_D : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      W1p.value (rescaleBallW1p hr_pos hball_r (u - w_k)) y ^ 2) ≤ r ^ 2 := by
    rw [setAverage_sq_rescaleBallW1p hr_pos hball_r (u - w_k)]
    have hsub_ae : (fun x ↦ W1p.value (u - w_k) x ^ 2)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)]
        fun x ↦ (W1p.value u x - W1p.value w_k x) ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_r (W1p.value_sub_ae u w_k)]
        with x hx
      rw [hx, Pi.sub_apply]
    rw [average_congr hsub_ae]
    exact havg_r
  exact blowup_L2_bound_of_ae hr_pos hP_max_pos a_k p_k hp_k_le
    (W1p.value (r⁻¹ • rescaleBallW1p hr_pos hball_r (u - w_const)))
    (W1p.value (rescaleBallW1p hr_pos hball_r (u - w_k)))
    (W1p.value (rescaleBallW1p hr_pos hball_r u))
    (W1p.value (rescaleBallW1p hr_pos hball_r w_const))
    (W1p.value (rescaleBallW1p hr_pos hball_r w_k)) S
    (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq hS hwc_val hwk_val hW1 hW2 havg_D

/-- **Centered Uniform Gradient Bound**: for `d ≥ 1` and a `ℤᵈ`-periodic, symmetric,
uniformly elliptic, `C^{0,α}` matrix field `A`, there exists a universal constant `C_loc > 0`
(independent of `ε, z, u`) and a radius `r_loc(ε) > 0` (independent of `z, u`) such that any weak
solution `u ∈ W^{1,2}(B(0, 1))` of `-div (A (ε⁻¹ x + z) ∇u) = 0` with `⨍_{B(0, 1)} |u|² ≤ 1`
satisfies `‖∇u‖ ≤ C_loc` a.e. on `B(0, r_loc(ε))`. -/
private theorem exists_centered_gradient_bound {d : ℕ} (hd : 1 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {α M_hol : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α) :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      ∀ {ε : ℝ} (_hε : 0 < ε), ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ 1 / 2 ∧
        ∀ (z : EuclideanSpace ℝ (Fin d))
          (u : W1p volume
            (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
          (∀ v : W1p0 volume
            (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
            TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u v.1 = 0) →
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, W1p.value u x ^ 2) ≤ 1 →
          ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_loc),
            ‖W1p.gradient u x‖ ≤ C_loc := by
  have hA_cont : Continuous A := continuous_of_matrix_holder hα_pos hM_hol hA_hol
  obtain ⟨θ, ε₀, C_step, hθ_pos, hθ_le, hε₀_pos, hC_step_pos, hstep_rpow⟩ :=
    oneStep_excess_decay hA_per hA_symm hA_cont hEll (μ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hstep := @hstep_rpow
  simp_rw [show (2 + 2 * (1 / 2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hstep
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := exists_ae_abs_cellCorrector_le hA_per hA_cont hEll
  let ρ : ℝ := Real.sqrt θ
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hθ_pos
  have hρ_lt1 : ρ < 1 := by
    have : θ < 1 := by linarith
    nlinarith [Real.sq_sqrt hθ_pos.le, Real.sqrt_nonneg θ]
  let P_max : ℝ := C_step / (1 - ρ)
  have hP_max_pos : 0 < P_max := div_pos hC_step_pos (by linarith)
  let L2_bound : ℝ := 3 * (1 + P_max ^ 2 + (((ε₀ / θ) * P_max) * ((d : ℝ) * Mχ)) ^ 2)
  have hL2_pos : 0 < L2_bound := by positivity
  obtain ⟨C_loc, hC_loc_pos, hblow⟩ :=
    exists_blowup_gradient_bound hd hEll hα_pos hα_le hM_hol hA_hol hε₀_pos hL2_pos
  refine ⟨C_loc, hC_loc_pos, ?_⟩
  intro ε hε
  -- Choose the stopping index `k`: smallest `k : ℕ` with `ε₀ ≤ ε / θ ^ k`.
  have hex_k : ∃ k : ℕ, ε₀ ≤ ε / θ ^ k := by
    have hθ_lt1 : θ < 1 := by linarith
    have htend : Tendsto (fun k : ℕ ↦ θ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1
    have hev := htend.eventually (gt_mem_nhds (show 0 < ε / ε₀ by positivity))
    obtain ⟨k, hk⟩ := hev.exists
    refine ⟨k, ?_⟩
    rw [le_div_iff₀ (pow_pos hθ_pos k)]
    have := (lt_div_iff₀ hε₀_pos).mp hk
    linarith
  let k : ℕ := Nat.find hex_k
  have hk_gt : ε₀ ≤ ε / θ ^ k := Nat.find_spec hex_k
  have hk_min : ∀ j < k, ε / θ ^ j < ε₀ := fun j hj ↦ not_le.mp (Nat.find_min hex_k hj)
  let r : ℝ := θ ^ k
  have hr_pos : 0 < r := pow_pos hθ_pos k
  have hr_le1 : r ≤ 1 := pow_le_one₀ hθ_pos.le (by linarith)
  have hr_div_ε : r / ε ≤ ε₀⁻¹ := by
    have h1 : ε₀ * r ≤ ε := (le_div_iff₀ hr_pos).mp hk_gt
    rw [div_le_iff₀ hε, inv_mul_eq_div, le_div_iff₀ hε₀_pos]
    linarith
  refine ⟨r / 2, by positivity, by linarith, ?_⟩
  intro z u hu_sol hu_avg
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hball_r : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ (B₁ : Set _) :=
    Metric.ball_subset_ball hr_le1
  obtain ⟨a_k, p_k, hp_k_sum, havg_k⟩ := exists_iterated_excess_decay hA_per hA_cont hEll
    hθ_pos hθ_le hC_step_pos hstep hε z u hu_sol hu_avg k hk_min
  have hp_k_le : ‖p_k‖ ≤ P_max := by
    have hgeom : ∑ j ∈ Finset.range k, ρ ^ j ≤ (1 - ρ)⁻¹ := by
      rw [geom_sum_eq hρ_lt1.ne]
      have hdiv : (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) := by
        field_simp [show ρ - 1 ≠ 0 by linarith, show 1 - ρ ≠ 0 by linarith]; ring
      rw [hdiv, div_le_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
      linarith [pow_nonneg hρ_pos.le k]
    exact hp_k_sum.trans ((mul_le_mul_of_nonneg_left hgeom hC_step_pos.le).trans_eq
      (div_eq_mul_inv C_step (1 - ρ)).symm)
  have hεr_pk : (ε / r) * ‖p_k‖ ≤ (ε₀ / θ) * P_max := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hp0 : ‖p_k‖ = 0 := by
        have h0 : ∑ j ∈ Finset.range k, ρ ^ j = 0 := by simp [hk0]
        rw [h0, mul_zero] at hp_k_sum
        exact le_antisymm hp_k_sum (norm_nonneg _)
      rw [hp0, mul_zero]; positivity
    · have hprev : ε / θ ^ (k - 1) < ε₀ := hk_min (k - 1) (Nat.sub_lt hkpos zero_lt_one)
      have hεr_le : ε / r ≤ ε₀ / θ := by
        have hr_eq : r = θ ^ (k - 1) * θ := by
          dsimp only [r]; rw [← pow_succ, Nat.sub_add_cancel hkpos]
        rw [hr_eq, ← div_div]
        exact div_le_div_of_nonneg_right hprev.le hθ_pos.le
      exact mul_le_mul hεr_le hp_k_le (norm_nonneg _) (by positivity)
  -- Blow up at scale `r`: `W(y) = r⁻¹ * (u(r y) - a_k)`.
  let w_const := correctedAffineW1p hA_per hA_cont hEll B₁ Metric.isBounded_ball ε hε z a_k 0
  let W : W1p volume B₁ 2 := r⁻¹ • rescaleBallW1p hr_pos hball_r (u - w_const)
  have hW_sol : ∀ v : W1p0 volume B₁ 2,
      TauCeti.PDE.energyFormH1 (fun y ↦ A ((ε / r)⁻¹ • y + z)) 0 0 W v.1 = 0 := by
    intro v
    dsimp only [W]
    rw [TauCeti.PDE.energyFormH1_smul_left]
    have hdiff_sol : ∀ w : W1p0 volume B₁ 2,
        TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 (u - w_const) w.1 = 0 := fun w ↦ by
      have hsub := energyFormH1_sub_left_rescaled hA_cont hEll B₁ ε⁻¹ z u w_const w.1
      have hu0 : TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 u w.1 = 0 := hu_sol w
      have hw0 : TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + z)) 0 0 w_const w.1 = 0 :=
        energyFormH1_correctedAffineW1p_eq_zero hA_per hA_cont hEll B₁
          Metric.isBounded_ball ε hε z a_k 0 w
      linarith
    have hres := energyFormH1_rescaleBallW1p_eq_zero hA_cont hEll hr_pos hball_r hε z hdiff_sol v
    simp only [smul_zero, zero_add] at hres
    rw [hres, mul_zero]
  -- Bound `⨍_{B(0, 1)} |W|² ≤ L2_bound`.
  have havg_r : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll B₁
        Metric.isBounded_ball ε hε z a_k p_k) x) ^ 2) ≤ r ^ 2 := by
    calc ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
            (W1p.value u x - W1p.value (correctedAffineW1p hA_per hA_cont hEll B₁
              Metric.isBounded_ball ε hε z a_k p_k) x) ^ 2
        ≤ θ ^ (3 * k) := havg_k
      _ = (θ ^ k) ^ 2 * θ ^ k := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (θ ^ k) ^ 2 * 1 := mul_le_mul_of_nonneg_left hr_le1 (by positivity)
      _ = r ^ 2 := by rw [mul_one]
  have hW_L2 : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      W1p.value W y ^ 2) ≤ L2_bound :=
    blowup_L2_bound hA_per hA_cont hEll hMχ_nn hMχ hP_max_pos hε hr_pos hball_r z u a_k p_k
      hp_k_le hεr_pk havg_r
  -- Apply blow-up gradient bound (`hblow`) to `W` on `B(0, 1/2)`.
  have hW_sol' : ∀ v : W1p0 volume B₁ 2,
      TauCeti.PDE.energyFormH1 (fun y ↦ A ((r / ε) • y + z)) 0 0 W v.1 = 0 := by
    have hs_eq : (ε / r)⁻¹ = r / ε := inv_div ε r
    simpa only [hs_eq] using hW_sol
  have hW_grad_half : ∀ᵐ y ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)),
      ‖W1p.gradient W y‖ ≤ C_loc :=
    hblow (div_pos hr_pos hε) hr_div_ε z W hW_sol' hW_L2
  -- Transfer `‖W1p.gradient W y‖ ≤ C_loc` a.e. on `B(0, 1/2)` to `‖W1p.gradient u x‖ ≤ C_loc`
  -- a.e. on `B(0, r / 2)`.
  have hgrad_W_ae : ∀ᵐ y ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)),
      ‖W1p.gradient u (r • y)‖ ≤ C_loc := by
    have hgrad_wc0 : (W1p.gradient w_const : _ → _) =ᵐ[volume.restrict (B₁ : Set _)] fun _ ↦ 0 := by
      filter_upwards [gradient_correctedAffineW1p_ae hA_per hA_cont hEll B₁ Metric.isBounded_ball
        ε hε z a_k 0] with x hx
      rw [hx]; simp
    have hgrad_sub : (W1p.gradient (u - w_const) : _ → _) =ᵐ[volume.restrict (B₁ : Set _)]
        (W1p.gradient u : _ → _) := by
      filter_upwards [gradient_sub_ae u w_const, hgrad_wc0] with x h1 h2
      rw [h1, h2, sub_zero]
    have hpull_sub : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        W1p.gradient (u - w_const) ((0 : EuclideanSpace ℝ (Fin d)) + r • y) =
          W1p.gradient u ((0 : EuclideanSpace ℝ (Fin d)) + r • y) :=
      ae_comp_affine_scale (S := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        Metric.isOpen_ball 0 hr_pos (fun y hy ↦ by
          refine hball_r ?_
          rw [Metric.mem_ball, dist_zero_right] at hy ⊢
          rw [zero_add, norm_smul, Real.norm_of_nonneg hr_pos.le]
          linarith [mul_lt_mul_of_pos_left hy hr_pos]) hgrad_sub
    have hW_grad_ae : (W1p.gradient W : _ → _) =ᵐ[volume.restrict (B₁ : Set _)]
        fun y ↦ W1p.gradient u (r • y) := by
      dsimp only [W]
      filter_upwards [gradient_smul_ae r⁻¹ (rescaleBallW1p hr_pos hball_r (u - w_const)),
        gradient_rescaleBallW1p_ae hr_pos hball_r (u - w_const), hpull_sub] with y h1 h2 h3
      rw [h1, h2, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      simpa only [zero_add] using h3
    have h12_1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ (B₁ : Set _) :=
      Metric.ball_subset_ball (by norm_num)
    filter_upwards [hW_grad_half, ae_restrict_of_ae_restrict_of_subset h12_1 hW_grad_ae]
      with y h1 h2
    rwa [← h2]
  -- Pull back along `x ↦ 0 + r⁻¹ • x` from `B(0, 1/2)` to `B(0, r / 2)`.
  have hpull_final := ae_comp_affine_scale
    (S := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))
    Metric.isOpen_ball (0 : EuclideanSpace ℝ (Fin d))
    (inv_pos.mpr hr_pos) (fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_lt_iff₀ hr_pos]
      linarith) hgrad_W_ae
  filter_upwards [hpull_final] with x hx
  simpa only [zero_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] using hx

/-- Upgrade a `W^{1,2}(B(0, 1))` function whose precise representative is continuous on `B(0, 1)`
and whose gradient is bounded a.e. by `L ≥ 0` on `B(0, 1/2)` to a representative on `B(0, 1)` that
is `L`-Lipschitz on `B(0, 1/2)`. -/
private theorem exists_lipschitz_rep_of_ae_grad_bound {d : ℕ}
    (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2)
    (hcont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)),
      ‖W1p.gradient u x‖ ≤ L) :
    ∃ u_rep : EuclideanSpace ℝ (Fin d) → ℝ,
      (u_rep =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] W1p.value u) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |u_rep x - u_rep y| ≤ L * dist x y := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let B_half : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (1 / 2), Metric.isOpen_ball⟩
  have h_half_1 : B_half ≤ B₁ := Metric.ball_subset_ball (by norm_num)
  let u_half : W1p volume B_half 2 := W1p.restrictL h_half_1 u
  have hcl_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ (B₁ : Set _) :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M_u, hM_u⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)).exists_bound_of_continuousOn
      (hcont.mono hcl_sub)
  have hval_inf : MemLp (W1p.value u_half : _ → _) ∞ (volume.restrict (B_half : Set _)) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) M_u ?_
    filter_upwards [ae_restrict_mem B_half.isOpen.measurableSet,
      W1p.value_restrictL_ae h_half_1 u,
      ae_restrict_of_ae_restrict_of_subset h_half_1 (W1p.ae_eq_preciseRepresentative u)]
      with x hx hres hpr
    rw [hres, hpr]
    exact hM_u x (Metric.ball_subset_closedBall hx)
  have hgrad_inf : MemLp (W1p.gradient u_half : _ → _) ∞ (volume.restrict (B_half : Set _)) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) L ?_
    filter_upwards [W1p.gradient_restrictL_ae h_half_1 u, hgrad] with x hres hbd
    rwa [hres]
  have hweak_inf : HasWeakFDerivOn volume B_half (hval_inf.toLp _ : _ → _)
      (fun x ↦ innerSL ℝ ((hgrad_inf.toLp _ : _ → _) x)) :=
    ((W1p.hasWeakFDerivOn u_half).congr_ae hval_inf.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_inf.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  let u_inf : W1p volume B_half ∞ := W1p.mk (hval_inf.toLp _) (hgrad_inf.toLp _) hweak_inf
  have hgrad_inf_norm : ‖W1p.gradient u_inf‖ ≤ L := by
    rw [W1p.gradient_mk, Lp.norm_toLp]
    have hle : eLpNorm (W1p.gradient u_half : _ → _) ∞ (volume.restrict (B_half : Set _)) ≤
        ENNReal.ofReal L := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine eLpNormEssSup_le_of_ae_bound (C := L) ?_
      filter_upwards [W1p.gradient_restrictL_ae h_half_1 u, hgrad] with x hres hbd
      rwa [hres]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hL)
  have hlip := W1p.lipschitzOnWith_preciseRepresentative_of_convex u_inf
    (convex_ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) subset_rfl
  let : DecidablePred (fun x : EuclideanSpace ℝ (Fin d) ↦ x ∈ Metric.ball 0 (1 / 2)) :=
    Classical.decPred _
  let u_rep : EuclideanSpace ℝ (Fin d) → ℝ :=
    Set.piecewise (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      (preciseRepresentative volume (W1p.value u_inf)) (W1p.value u)
  refine ⟨u_rep, ?_, ?_⟩
  · have hval_eq : (W1p.value u_inf : _ → _) =ᵐ[volume.restrict (B_half : Set _)]
        (W1p.value u_half : _ → _) := by
      rw [W1p.value_mk]; exact hval_inf.coeFn_toLp
    have hhalf_ae : preciseRepresentative volume (W1p.value u_inf)
        =ᵐ[volume.restrict (B_half : Set _)] (W1p.value u : _ → _) :=
      ((W1p.ae_eq_preciseRepresentative u_inf).symm.trans hval_eq).trans
        (W1p.value_restrictL_ae h_half_1 u)
    rw [EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [(ae_restrict_iff' B_half.isOpen.measurableSet).mp hhalf_ae] with x hx _
    by_cases hxh : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
    · simp only [u_rep, Set.piecewise_eq_of_mem _ _ _ hxh]
      exact hx hxh
    · simp only [u_rep, Set.piecewise_eq_of_notMem _ _ _ hxh]
  · intro x hx y hy
    simp only [u_rep, Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy]
    have hdist := hlip.dist_le_mul x hx y hy
    rw [Real.dist_eq, coe_nnNorm] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right hgrad_inf_norm dist_nonneg)

/-! ### 3. Main Theorem: Avellaneda–Lin Uniform Interior Lipschitz Estimate -/

/-- **Avellaneda–Lin Uniform Interior Lipschitz Estimate** (Avellaneda & Lin, Comm. Pure Appl.
Math. 40 (1987), 803–847, Lemma 16 / Theorem 1): for any `d ≥ 1` and any `ℤᵈ`-periodic, symmetric,
uniformly elliptic, `C^{0,α}` matrix field `A : ℝᵈ → M_{d×d}(ℝ)`, there exists `C_lip > 0`
independent of `ε > 0` and `u` such that every weak solution `u ∈ W^{1,2}(B(0, 1))` of
`-div (A (ε⁻¹ • x) ∇u) = 0` admits a representative `u_rep =ᵐ u` on `B(0, 1)` satisfying
`|u_rep x - u_rep y| ≤ C_lip * ‖W1p.value u‖ * dist x y` for all `x, y ∈ B(0, 1/2)`. -/
theorem periodic_lipschitz_estimate
    {d : ℕ} (hd : 1 ≤ d) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ} (_hlam : 0 < lam)
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {α M_hol : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {ε : ℝ} (_hε : 0 < ε)
        (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
        (∀ v : W1p0 volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
          TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x)) 0 0 u v.1 = 0) →
        ∃ u_rep : EuclideanSpace ℝ (Fin d) → ℝ,
          (u_rep =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] W1p.value u) ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              |u_rep x - u_rep y| ≤ C_lip * ‖W1p.value u‖ * dist x y := by
  have hA_cont : Continuous A := continuous_of_matrix_holder hα_pos hM_hol hA_hol
  obtain ⟨C_loc, hC_loc_pos, hcentered⟩ :=
    exists_centered_gradient_bound hd hA_per hA_symm hEll hα_pos hα_le hM_hol hA_hol
  let vol14 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
  have hvol14_pos : 0 < vol14 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  let C_lip : ℝ := 4 * (Real.sqrt vol14)⁻¹ * C_loc
  refine ⟨C_lip, by positivity, ?_⟩
  intro ε hε u hu_sol
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  -- Degenerate case `‖W1p.value u‖ = 0`.
  by_cases hnorm0 : ‖W1p.value u‖ = 0
  · refine ⟨fun _ ↦ 0, ?_, fun x _ y _ ↦ by simp [hnorm0]⟩
    have hu0 : W1p.value u = 0 := norm_eq_zero.mp hnorm0
    rw [hu0]
    exact (Lp.coeFn_zero ℝ 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))).symm
  have hnorm_pos : 0 < ‖W1p.value u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm0)
  -- Non-degenerate case: cover `closedBall 0 (1/2)` with balls of uniform radius `r_loc / 4`.
  obtain ⟨r_loc, hr_loc_pos, hr_loc_le, hcent_eps⟩ := hcentered (ε := 4 * ε) (by positivity)
  have hloc_ae : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (r_loc / 4)),
        ‖W1p.gradient u x‖ ≤ C_lip * ‖W1p.value u‖ := by
    intro x₀ hx₀
    have hball_x0 : Metric.ball x₀ (1 / 4) ⊆ (B₁ : Set _) := by
      intro x hx
      change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
      rw [Metric.mem_closedBall] at hx₀
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x x₀ 0]
    let scale : ℝ := (Real.sqrt vol14)⁻¹ * ‖W1p.value u‖
    have hscale_pos : 0 < scale := by positivity
    let v : W1p volume B₁ 2 := scale⁻¹ • rescaleBallW1p (x₀ := x₀) (r := 1 / 4)
      (by norm_num) hball_x0 u
    have hv_sol : ∀ w : W1p0 volume B₁ 2,
        TauCeti.PDE.energyFormH1 (fun y ↦ A ((4 * ε)⁻¹ • y + ε⁻¹ • x₀)) 0 0 v w.1 = 0 := by
      intro w
      dsimp only [v]
      rw [TauCeti.PDE.energyFormH1_smul_left]
      have hu_z : ∀ w' : W1p0 volume B₁ 2,
          TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x + 0)) 0 0 u w'.1 = 0 := by
        simpa only [add_zero] using hu_sol
      have hres := energyFormH1_rescaleBallW1p_eq_zero hA_cont hEll (x₀ := x₀) (r := 1 / 4)
        (by norm_num) hball_x0 hε 0 hu_z w
      have hε4 : ε / (1 / 4 : ℝ) = 4 * ε := by ring
      rw [hε4, add_zero] at hres
      rw [hres, mul_zero]
    have hv_avg : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        W1p.value v y ^ 2) ≤ 1 := by
      dsimp only [v]
      rw [setAverage_sq_smul (Ω := B₁) (s := Metric.ball 0 1) subset_rfl, inv_pow,
        setAverage_sq_rescaleBallW1p (x₀ := x₀) (r := 1 / 4) (by norm_num) hball_x0 u,
        setAverage_eq, smul_eq_mul]
      have hvol_eq : volume.real (Metric.ball x₀ (1 / 4)) = vol14 := by
        simp only [vol14, Measure.real_def,
          Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀
            (by norm_num : (0 : ℝ) < 1 / 4),
          Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
            (0 : EuclideanSpace ℝ (Fin d)) (by norm_num : (0 : ℝ) < 1 / 4)]
      have hint_mono : ∫ x in Metric.ball x₀ (1 / 4), W1p.value u x ^ 2 ≤ ‖W1p.value u‖ ^ 2 := by
        rw [← W1p.integral_value_sq_eq_norm_value_sq]
        exact setIntegral_mono_set ((Lp.memLp (W1p.value u)).integrable_sq)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hball_x0, measure_empty]))
      rw [hvol_eq]
      calc (scale ^ 2)⁻¹ * (vol14⁻¹ * ∫ x in Metric.ball x₀ (1 / 4), W1p.value u x ^ 2)
          ≤ (scale ^ 2)⁻¹ * (vol14⁻¹ * ‖W1p.value u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_mono (by positivity))
              (by positivity)
        _ = 1 := by
            dsimp only [scale]
            rw [mul_pow, inv_pow, Real.sq_sqrt hvol14_pos.le]
            field_simp [hvol14_pos.ne', hnorm_pos.ne']
    have hv_grad := hcent_eps (ε⁻¹ • x₀) v hv_sol hv_avg
    -- Relate `W1p.gradient v y` to `(4 * scale)⁻¹ • W1p.gradient u (x₀ + (1/4) • y)`.
    have hv_grad_ae : ∀ᵐ y ∂volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_loc),
        ‖W1p.gradient u (x₀ + (1 / 4 : ℝ) • y)‖ ≤ C_lip * ‖W1p.value u‖ := by
      have hgrad_v : (W1p.gradient v : _ → _) =ᵐ[volume.restrict (B₁ : Set _)]
          fun y ↦ (scale⁻¹ * (1 / 4 : ℝ)) • W1p.gradient u (x₀ + (1 / 4 : ℝ) • y) := by
        dsimp only [v]
        filter_upwards [gradient_smul_ae scale⁻¹
            (rescaleBallW1p (x₀ := x₀) (r := 1 / 4) (by norm_num) hball_x0 u),
          gradient_rescaleBallW1p_ae (x₀ := x₀) (r := 1 / 4) (by norm_num) hball_x0 u] with y h1 h2
        rw [h1, h2, smul_smul]
      have hr1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_loc ⊆ (B₁ : Set _) :=
        Metric.ball_subset_ball (by linarith)
      filter_upwards [hv_grad, ae_restrict_of_ae_restrict_of_subset hr1 hgrad_v] with y h1 h2
      rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * scale by positivity)
      have hlhs : 4 * scale * (scale⁻¹ * (1 / 4 : ℝ) * ‖W1p.gradient u (x₀ + (1 / 4 : ℝ) • y)‖) =
          ‖W1p.gradient u (x₀ + (1 / 4 : ℝ) • y)‖ := by
        have hsne : scale ≠ 0 := hscale_pos.ne'
        field_simp [hsne]
      have hrhs : 4 * scale * C_loc = C_lip * ‖W1p.value u‖ := by
        dsimp only [C_lip, scale]; ring
      linarith
    -- Pull back along `x ↦ (-4 • x₀) + 4 • x` from `B(0, r_loc)` to `B(x₀, r_loc / 4)`.
    have hpull := ae_comp_affine_scale (S := Metric.ball x₀ (r_loc / 4))
      Metric.isOpen_ball (-(4 : ℝ) • x₀)
      (by norm_num : (0 : ℝ) < 4) (fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        rw [Metric.mem_ball, dist_zero_right]
        have heq : (-(4 : ℝ) • x₀) + (4 : ℝ) • x = (4 : ℝ) • (x - x₀) := by module
        rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith) hv_grad_ae
    filter_upwards [hpull] with x hx
    have harg : x₀ + (1 / 4 : ℝ) • ((-(4 : ℝ) • x₀) + (4 : ℝ) • x) = x := by module
    simpa only [harg] using hx
  -- Finite subcover of compact `closedBall 0 (1/2)`.
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)).elim_finite_subcover_image
      (c := fun x₀ ↦ Metric.ball x₀ (r_loc / 4))
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (by positivity)))
  have hgrad_half_ae : ∀ᵐ x ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)),
      ‖W1p.gradient u x‖ ≤ C_lip * ‖W1p.value u‖ := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∀ x₀ ∈ t, x ∈ Metric.ball x₀ (r_loc / 4) →
          ‖W1p.gradient u x‖ ≤ C_lip * ‖W1p.value u‖ :=
      (ae_ball_iff ht_fin.countable).mpr fun x₀ hx₀t ↦
        (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (hloc_ae x₀ (ht_sub hx₀t))
    filter_upwards [hall] with x hx hx_half
    obtain ⟨x₀, hx₀t, hxball⟩ := Set.mem_iUnion₂.mp (ht_cov (Metric.ball_subset_closedBall hx_half))
    exact hx x₀ hx₀t hxball
  -- Upgrade `u|_{B(0, 1/2)}` to `W^{1,∞}(B(0, 1/2))` and extract its Lipschitz representative.
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hEll_B1 : TauCeti.PDE.UniformlyEllipticOn (B₁ : Set _)
      (fun x ↦ A (ε⁻¹ • x)) lam Lam :=
    TauCeti.PDE.UniformlyEllipticOn.of_bounds hEll.pos hEll.le
      (fun _ _ ξ ↦ hEll.lower_bound (Set.mem_univ _) ξ)
      (fun _ _ η ξ ↦ hEll.upper_bound (Set.mem_univ _) η ξ)
  have hae_B1 : AEStronglyMeasurable (fun x ↦ A (ε⁻¹ • x)) (volume.restrict (B₁ : Set _)) :=
    (hA_cont.comp (continuous_const_smul ε⁻¹)).aestronglyMeasurable
  have hcont_u : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.PDE.continuousOn_preciseRepresentative hEll_B1 hae_B1 hu_sol
  exact exists_lipschitz_rep_of_ae_grad_bound u hcont_u (by positivity) hgrad_half_ae

end

end AvellanedaLin
end PaperLib
