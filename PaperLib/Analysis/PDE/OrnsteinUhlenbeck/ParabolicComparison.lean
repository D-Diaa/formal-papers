/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.GaussianIBP
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder

/-!
# Parabolic Maximum Principle and Duhamel Comparison for the Ornstein–Uhlenbeck Equation

Phragmén–Lindelöf maximum principle for bounded subsolutions of the Ornstein–Uhlenbeck drift
equation $\partial_s u \le \mathcal{L}_0 u = \Delta u - \frac{1}{2} \langle y, \nabla u \rangle$
on $\mathbb{R}^n \times [t_0, t_1]$, together with a pointwise Duhamel comparison theorem for
bounded classical solutions of the perturbed shifted Ornstein–Uhlenbeck equation
$\partial_s q = \mathcal{L} q + \alpha q + N$, proved under standard Lean axioms.

## Main definitions

* `PaperLib.OrnsteinUhlenbeck.ouDriftSemigroup`: the Ornstein–Uhlenbeck drift semigroup
  $(\mathcal{S}_0(\Delta) f)(y) = \int \rho(w)\, f(e^{-\Delta / 2} y - \sqrt{1 - e^{-\Delta}} w)
  \, dw$.

## Main results

* `PaperLib.OrnsteinUhlenbeck.ou_maximum_principle_of_subsol`: Phragmén–Lindelöf maximum
  principle for bounded subsolutions of $\partial_s u \le \mathcal{L}_0 u$ on
  $\mathbb{R}^n \times [t_0, t_1]$.
* `PaperLib.OrnsteinUhlenbeck.ou_duhamel_comparison`: pointwise Duhamel comparison bound for
  bounded classical solutions of $\partial_s q = \mathcal{L} q + \alpha q + N$ with
  $\alpha \le \Lambda$ and $|N| \le F + C_q (\|y\|^2 + 1)$.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §2.3, doi:10.1090/gsm/019.
* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations 17 (1992), no. 9–10, 1567–1596,
  doi:10.1080/03605309208820896.
* P. Quittner and P. Souplet, *Superlinear Parabolic Problems*, 2nd ed., Springer, 2019,
  doi:10.1007/978-3-030-18222-9.

## Tags

Ornstein-Uhlenbeck, parabolic maximum principle, Duhamel comparison, heat kernel
-/

public section

namespace PaperLib.OrnsteinUhlenbeck

open _root_.MeasureTheory Real Set Filter InnerProductSpace Laplacian
open scoped Topology Convolution Gradient RealInnerProductSpace NNReal

/-! ### Part 1: Ornstein–Uhlenbeck Drift Maximum Principle -/

private theorem deriv_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioc a b) (hdiff : DifferentiableAt ℝ f s₀)
    (hmax : IsMaxOn f (Icc a b) s₀) : 0 ≤ deriv f s₀ := by
  have hle : ∀ᶠ s in 𝓝[<] s₀, 0 ≤ slope f s₀ s := by
    filter_upwards [Ioo_mem_nhdsLT hs₀.1] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.2 (hmax ⟨hs.1.le, hs.2.le.trans hs₀.2⟩))
      (sub_neg.2 hs.2).le
  have hsub : Tendsto (fun s : ℝ ↦ s - s₀) (𝓝[<] s₀) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun s : ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
        simpa using (continuous_sub_right s₀).continuousAt (x := s₀) |>.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_neg.2 hs
  exact ge_of_tendsto ((hdiff.hasDerivAt.tendsto_slope_zero_left.comp hsub).congr fun s ↦ by
    simp [slope_def_field, div_eq_inv_mul]) hle

private theorem ouDrift_quad_eq {n : ℕ} (A B : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeckDriftOp (fun z ↦ A * ‖z‖ ^ 2 + B) y = A * (2 * (n : ℝ) - ‖y‖ ^ 2) := by
  have hnorm : ornsteinUhlenbeckDriftOp (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) y =
      2 * (n : ℝ) - ‖y‖ ^ 2 := by
    have hgrad : ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • y)) y := by
        have hinner := (hasFDerivAt_id y).inner (𝕜 := ℝ) (hasFDerivAt_id y)
        convert hinner using 1
        · funext z; exact (real_inner_self_eq_norm_sq z).symm
        · ext v; simp [two_mul, real_inner_comm]
      simpa using h1.hasGradientAt.gradient
    rw [ornsteinUhlenbeckDriftOp_apply, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin,
      hgrad, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ A * ‖z‖ ^ 2 + B) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ A * ‖z‖ ^ 2) + fun _ ↦ B := rfl
  rw [hfun, ornsteinUhlenbeckDriftOp_add (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
    contDiffAt_const, ornsteinUhlenbeckDriftOp_const_mul, ornsteinUhlenbeckDriftOp_const,
    hnorm, add_zero]

/-- **Phragmén–Lindelöf maximum principle for bounded Ornstein–Uhlenbeck subsolutions.**
If `u : ℝ^n × ℝ → ℝ` is jointly continuous on `ℝ^n × [t₀, t₁]`, uniformly bounded above, spatially
`C²` and time-differentiable on `(t₀, t₁]`, satisfies `u(·, t₀) ≤ 0`, and satisfies
`∂_s u(y, s) ≤ ℒ₀(u(·, s))(y)` whenever `s ∈ (t₀, t₁]` and `u(y, s) > 0`, then `u ≤ 0`
everywhere on `ℝ^n × [t₀, t₁]`. -/
theorem ou_maximum_principle_of_subsol {n : ℕ} {t₀ t₁ M : ℝ} (ht : t₀ < t₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hu_bdd : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, u y s ≤ M)
    (hu_c2 : ∀ s ∈ Set.Ioc t₀ t₁, ContDiff ℝ 2 (fun y ↦ u y s))
    (hu_diff : ∀ y, ∀ s ∈ Set.Ioc t₀ t₁, DifferentiableAt ℝ (u y) s)
    (hu_init : ∀ y, u y t₀ ≤ 0)
    (hu_sub : ∀ s ∈ Set.Ioc t₀ t₁, ∀ y, 0 < u y s →
      deriv (u y) s ≤ ornsteinUhlenbeckDriftOp (fun z ↦ u z s) y) :
    ∀ s ∈ Set.Icc t₀ t₁, ∀ y, u y s ≤ 0 := by
  intro s hs y
  suffices hε : ∀ ε > 0, u y s ≤ ε * ((‖y‖ ^ 2 + (2 * (n : ℝ) + 1)) * Real.exp (s - t₀)) by
    by_contra hlt; push Not at hlt
    set P := (‖y‖ ^ 2 + (2 * (n : ℝ) + 1)) * Real.exp (s - t₀)
    have hP : 0 < P := by positivity
    have h1 := hε (u y s / (2 * P)) (by positivity)
    have h2 : u y s / (2 * P) * P = u y s / 2 := by field_simp
    linarith
  intro ε hε
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun z σ ↦ (‖z‖ ^ 2 + (2 * (n : ℝ) + 1)) * Real.exp (σ - t₀)
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun z σ ↦ u z σ - ε * ψ z σ
  have hψ_ge : ∀ σ ∈ Set.Icc t₀ t₁, ∀ z, ‖z‖ ^ 2 + 1 ≤ ψ z σ := fun σ hσ z ↦ by
    have hexp : 1 ≤ Real.exp (σ - t₀) := Real.one_le_exp (sub_nonneg.2 hσ.1)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg ‖z‖]
  have hψ_pos : ∀ σ ∈ Set.Icc t₀ t₁, ∀ z, 0 < ψ z σ := fun σ hσ z ↦ by
    have := hψ_ge σ hσ z; nlinarith [sq_nonneg ‖z‖]
  let R : ℝ := max 1 (Real.sqrt (max 0 M / ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hv_outer : ∀ σ ∈ Set.Icc t₀ t₁, ∀ z, R ≤ ‖z‖ → v z σ ≤ 0 := fun σ hσ z hz ↦ by
    have hR1 : Real.sqrt (max 0 M / ε) < ‖z‖ :=
      lt_of_lt_of_le (by linarith [le_max_right 1 (Real.sqrt (max 0 M / ε) + 1)]) hz
    have hsq : max 0 M / ε < ‖z‖ ^ 2 := by
      have := Real.sq_sqrt (div_nonneg (le_max_left (0 : ℝ) M) hε.le)
      nlinarith [Real.sqrt_nonneg (max 0 M / ε)]
    have hmul : max 0 M < ε * ‖z‖ ^ 2 := (div_lt_iff₀' hε).1 hsq
    have huM : u z σ ≤ max 0 M := (hu_bdd σ hσ z).trans (le_max_right _ _)
    have hψz := hψ_ge σ hσ z; change u z σ - ε * ψ z σ ≤ 0; nlinarith
  have hv_le : ∀ σ ∈ Set.Icc t₀ t₁, ∀ z, v z σ ≤ 0 := by
    intro σ hσ z
    by_cases hzR : R ≤ ‖z‖
    · exact hv_outer σ hσ z hzR
    · have hK_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
          Set.Icc t₀ t₁) := (isCompact_closedBall 0 R).prod isCompact_Icc
      have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.Icc t₀ t₁).Nonempty :=
        ⟨(0, t₀), Metric.mem_closedBall_self hR_pos.le, left_mem_Icc.2 ht.le⟩
      have hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc t₀ t₁) :=
        hu_cont.sub (continuousOn_const.mul (by fun_prop : Continuous fun
          p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (‖p.1‖ ^ 2 + (2 * (n : ℝ) + 1)) *
            Real.exp (p.2 - t₀)).continuousOn)
      obtain ⟨⟨y₀, s₀⟩, ⟨hy₀, hs₀⟩, hmax⟩ := hK_comp.exists_isMaxOn hK_ne
        (hv_cont.mono (Set.prod_mono (Set.subset_univ _) subset_rfl))
      have hmax' : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          ∀ r ∈ Set.Icc t₀ t₁, v w r ≤ v y₀ s₀ := fun w hw r hr ↦ hmax (Set.mk_mem_prod hw hr)
      have hv_max_le : v y₀ s₀ ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hs₀_gt : t₀ < s₀ := by
          rcases eq_or_lt_of_le hs₀.1 with rfl | hgt
          · exfalso; have := hu_init y₀; have := hψ_pos t₀ (left_mem_Icc.2 ht.le) y₀
            change 0 < u y₀ t₀ - ε * ψ y₀ t₀ at hpos; nlinarith
          · exact hgt
        have hs₀_Ioc : s₀ ∈ Set.Ioc t₀ t₁ := ⟨hs₀_gt, hs₀.2⟩
        have hy₀_lt : ‖y₀‖ < R := by
          by_contra hge; push Not at hge; linarith [hv_outer s₀ hs₀ y₀ hge]
        have hlocMax : IsLocalMax (fun w ↦ v w s₀) y₀ := by
          filter_upwards [Metric.ball_mem_nhds y₀ (sub_pos.2 hy₀_lt)] with w hw
          have hwR : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hdist : ‖w - y₀‖ < R - ‖y₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            linarith [norm_sub_norm_le w y₀]
          exact hmax' w hwR s₀ hs₀
        have hψ_c2 : ContDiff ℝ 2 (fun w ↦ ψ w s₀) :=
          ((contDiff_norm_sq ℝ).add contDiff_const).mul contDiff_const
        have hv_c2 : ContDiff ℝ 2 (fun w ↦ v w s₀) :=
          (hu_c2 s₀ hs₀_Ioc).sub (contDiff_const.mul hψ_c2)
        have hdrift_v : ornsteinUhlenbeckDriftOp (fun w ↦ v w s₀) y₀ ≤ 0 := by
          rw [ornsteinUhlenbeckDriftOp_apply, gradient, hlocMax.fderiv_eq_zero, map_zero,
            inner_zero_right, mul_zero, sub_zero]
          exact TauCeti.laplacian_nonpos_of_isLocalMax hv_c2.contDiffAt hlocMax
        have hψ_time : HasDerivAt (ψ y₀) (ψ y₀ s₀) s₀ := by
          have h1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (σ - t₀)) (Real.exp (s₀ - t₀)) s₀ := by
            convert (Real.hasDerivAt_exp (s₀ - t₀)).comp s₀ ((hasDerivAt_id s₀).sub_const t₀)
              using 1
            · funext σ; simp
            · ring
          simpa [ψ] using h1.const_mul (‖y₀‖ ^ 2 + (2 * (n : ℝ) + 1))
        have hv_deriv_nn : 0 ≤ deriv (v y₀) s₀ :=
          deriv_nonneg_of_isMaxOn_Icc hs₀_Ioc
            ((hu_diff y₀ s₀ hs₀_Ioc).sub (hψ_time.differentiableAt.const_mul ε))
            (fun r hr ↦ hmax' y₀ hy₀ r hr)
        have hv_deriv_eq : deriv (v y₀) s₀ = deriv (u y₀) s₀ - ε * ψ y₀ s₀ :=
          ((hu_diff y₀ s₀ hs₀_Ioc).hasDerivAt.sub (hψ_time.const_mul ε)).deriv
        have hu_pos : 0 < u y₀ s₀ := by
          have : 0 < ε * ψ y₀ s₀ := mul_pos hε (hψ_pos s₀ hs₀ y₀)
          change 0 < u y₀ s₀ - ε * ψ y₀ s₀ at hpos; linarith
        have hu_sub_pt := hu_sub s₀ hs₀_Ioc y₀ hu_pos
        have hdrift_eq : ornsteinUhlenbeckDriftOp (fun w ↦ v w s₀) y₀ =
            ornsteinUhlenbeckDriftOp (fun w ↦ u w s₀) y₀ -
              ε * ornsteinUhlenbeckDriftOp (fun w ↦ ψ w s₀) y₀ := by
          have h2 : (fun w ↦ v w s₀) = (fun w ↦ u w s₀) - fun w ↦ ε * ψ w s₀ := rfl
          rw [h2, ornsteinUhlenbeckDriftOp_sub (hu_c2 s₀ hs₀_Ioc).contDiffAt
            (contDiff_const.mul hψ_c2).contDiffAt, ornsteinUhlenbeckDriftOp_const_mul]
        have hbar : ornsteinUhlenbeckDriftOp (fun w ↦ ψ w s₀) y₀ =
            (2 * (n : ℝ) - ‖y₀‖ ^ 2) * Real.exp (s₀ - t₀) := by
          have hEq : (fun w ↦ ψ w s₀) = fun w ↦ Real.exp (s₀ - t₀) * ‖w‖ ^ 2 +
              (2 * (n : ℝ) + 1) * Real.exp (s₀ - t₀) := by funext w; dsimp only [ψ]; ring
          rw [hEq, ouDrift_quad_eq]; ring
        have hgap : 0 < ε * ((2 * ‖y₀‖ ^ 2 + 1) * Real.exp (s₀ - t₀)) := by positivity
        have hbar_diff : ψ y₀ s₀ - ornsteinUhlenbeckDriftOp (fun w ↦ ψ w s₀) y₀ =
            (2 * ‖y₀‖ ^ 2 + 1) * Real.exp (s₀ - t₀) := by
          rw [hbar]; dsimp only [ψ]; ring
        nlinarith
      exact (hmax' z (Metric.mem_closedBall.2 (by rw [dist_zero_right]; linarith)) σ hσ).trans
        hv_max_le
  have := hv_le s hs y; change u y s - ε * ψ y s ≤ 0 at this; linarith

/-! ### Part 2: Ornstein–Uhlenbeck Drift Semigroup -/

/-- The Ornstein–Uhlenbeck drift semigroup
`(ouDriftSemigroup t f) y = ∫ w, ρ(w) f(e^{-t/2} y - √(1 - e^{-t}) w) dw`,
expressed via `TauCeti.heatCauchyPotential`. -/
noncomputable def ouDriftSemigroup {n : ℕ} (t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.heatCauchyPotential f (1 - Real.exp (-t)) (Real.exp (-t / 2) • y)

/-- Unapplied defining formula of `ouDriftSemigroup`. -/
theorem ouDriftSemigroup_def {n : ℕ} (t : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ouDriftSemigroup t f y =
      ∫ w : EuclideanSpace ℝ (Fin n),
        TauCeti.heatKernel 1 w *
          f (Real.exp (-t / 2) • y - Real.sqrt (1 - Real.exp (-t)) • w) := by
  simp only [ouDriftSemigroup, TauCeti.heatCauchyPotential_def, smul_eq_mul]

/-- At `t = 0`, `ouDriftSemigroup 0 f = f`. -/
@[simp]
theorem ouDriftSemigroup_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ouDriftSemigroup 0 f = f := by
  funext y; simp [ouDriftSemigroup]

/-- Integral representation of `ouDriftSemigroup t f` against the Euclidean heat kernel for
`t > 0`: `(ouDriftSemigroup t f) y = ∫ z, f z * heatKernel (1 - e^{-t}) (z - e^{-t/2} y) dz`. -/
theorem ouDriftSemigroup_eq_integral {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ouDriftSemigroup t f y =
      ∫ z : EuclideanSpace ℝ (Fin n),
        f z * TauCeti.heatKernel (1 - Real.exp (-t)) (z - Real.exp (-t / 2) • y) := by
  have hpos : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  rw [ouDriftSemigroup, TauCeti.heatCauchyPotential_eq_convolution f hpos, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun z : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel (1 - Real.exp (-t)) z * f (Real.exp (-t / 2) • y - z))
    volume (Real.exp (-t / 2) • y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have heven : TauCeti.heatKernel (1 - Real.exp (-t)) (Real.exp (-t / 2) • y - z) =
      TauCeti.heatKernel (1 - Real.exp (-t)) (z - Real.exp (-t / 2) • y) := by
    simpa [neg_sub] using
      TauCeti.heatKernel_neg (1 - Real.exp (-t)) (z - Real.exp (-t / 2) • y)
  dsimp only; rw [sub_sub_cancel, heven, mul_comm]

/-- Nonnegativity of `ouDriftSemigroup t f` when `0 ≤ f`. -/
theorem ouDriftSemigroup_nonneg {n : ℕ} (t : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ouDriftSemigroup t f y := by
  rw [ouDriftSemigroup_def]
  exact integral_nonneg fun w ↦ mul_nonneg (TauCeti.heatKernel_pos one_pos w).le (hf _)

private theorem integrable_heatKernel_one_mul_bdd {n : ℕ} {M : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφb : ∀ z, |φ z| ≤ M) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel 1 w * φ (x - c • w)) := by
  have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel 1 w * φ (x - c • w)) volume := by
    refine (TauCeti.contDiff_heatKernel (k := 0) 1).continuous.aestronglyMeasurable.mul ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, sub_zero]; exact aestronglyMeasurable_const
    · exact hφm.comp_quasiMeasurePreserving
        ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_smul volume hc))
  refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).mul_const
    M).mono' hmeas (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
  exact mul_le_mul_of_nonneg_left (hφb _) (TauCeti.heatKernel_pos one_pos w).le

/-- Pointwise monotonicity of `ouDriftSemigroup t` for bounded measurable functions. -/
theorem ouDriftSemigroup_mono {n : ℕ} (t : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (hg_bdd : ∀ z, |g z| ≤ M)
    (hfg : ∀ z, f z ≤ g z) (y : EuclideanSpace ℝ (Fin n)) :
    ouDriftSemigroup t f y ≤ ouDriftSemigroup t g y := by
  rw [ouDriftSemigroup_def, ouDriftSemigroup_def]
  exact integral_mono (integrable_heatKernel_one_mul_bdd hf_meas hf_bdd _ _)
    (integrable_heatKernel_one_mul_bdd hg_meas hg_bdd _ _) fun w ↦
    mul_le_mul_of_nonneg_left (hfg _) (TauCeti.heatKernel_pos one_pos w).le

/-! ### Part 3: Space-Time Chain Rule, Pullback, and Mollification Helpers -/

private theorem hasDerivAt_comp_spaceTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ → E → ℝ} {t : ℝ → ℝ} {x : ℝ → E} {s₀ dt wt : ℝ} {dx : E}
    (ht : HasDerivAt t dt s₀) (hx : HasDerivAt x dx s₀)
    (hWt : HasDerivAt (fun r ↦ W r (x s₀)) wt (t s₀))
    (hWdiff : ∀ᶠ r in 𝓝 (t s₀), Differentiable ℝ (W r))
    (hWgrad : ContinuousAt (fun p : ℝ × E ↦ fderiv ℝ (W p.1) p.2) (t s₀, x s₀)) :
    HasDerivAt (fun s ↦ W (t s) (x s)) (wt * dt + fderiv ℝ (W (t s₀)) (x s₀) dx) s₀ := by
  set L := fderiv ℝ (W (t s₀)) (x s₀)
  have h2 : HasDerivAt (fun s ↦ W (t s) (x s₀)) (wt * dt) s₀ := hWt.comp s₀ ht
  have h1 : HasDerivAt (fun s ↦ W (t s) (x s) - W (t s) (x s₀)) (L dx) s₀ := by
    have hL : HasDerivAt (fun s ↦ L (x s - x s₀)) (L dx) s₀ :=
      L.hasFDerivAt.comp_hasDerivAt s₀ (hx.sub_const (x s₀))
    rw [hasDerivAt_iff_isLittleO] at hL ⊢
    have hsub_o : (fun s ↦ W (t s) (x s) - W (t s) (x s₀) - L (x s - x s₀)) =o[𝓝 s₀]
        (fun s ↦ s - s₀) := by
      rw [Asymptotics.isLittleO_iff]; intro c hc
      obtain ⟨C₀, hC₀⟩ := hx.differentiableAt.isBigO_sub.bound
      set C := max C₀ 1
      have hC_pos : 0 < C := by positivity
      set ε := c / C
      have hε : 0 < ε := div_pos hc hC_pos
      have hcont_ball : ∀ᶠ p : ℝ × E in 𝓝 (t s₀, x s₀), ‖fderiv ℝ (W p.1) p.2 - L‖ ≤ ε := by
        filter_upwards [Metric.tendsto_nhds.1 hWgrad.tendsto ε hε] with p hp
        rw [dist_eq_norm] at hp; exact hp.le
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcont_ball
      obtain ⟨p_t, hp_t, p_x, hp_x, hpx⟩ := hcont_ball
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hp_x
      filter_upwards [ht.continuousAt.eventually hp_t, ht.continuousAt.eventually hWdiff,
        Metric.tendsto_nhds.1 hx.continuousAt.tendsto δ hδ, hC₀] with s hpt hdiff hxs hCb
      have hxs' : ‖x s - x s₀‖ < δ := by simpa [dist_eq_norm] using hxs
      have hseg : ∀ z ∈ segment ℝ (x s₀) (x s), ‖fderiv ℝ (W (t s)) z - L‖ ≤ ε := fun z hz ↦ by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have hdiff_z : a • x s₀ + b • x s - x s₀ = b • (x s - x s₀) := by
          calc a • x s₀ + b • x s - x s₀ = a • x s₀ + b • x s - (a + b) • x s₀ := by
                rw [hab, one_smul]
            _ = b • (x s - x s₀) := by rw [add_smul, smul_sub]; abel
        refine hpx hpt (hball (Metric.mem_ball.2 ?_))
        rw [dist_eq_norm, hdiff_z, norm_smul, Real.norm_of_nonneg hb]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt hxs'
      have hmvt := (convex_segment (x s₀) (x s)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z ↦ W (t s) z - L z) (f' := fun z ↦ fderiv ℝ (W (t s)) z - L)
        (fun z _ ↦ ((hdiff z).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt)
        hseg (left_mem_segment ℝ (x s₀) (x s)) (right_mem_segment ℝ (x s₀) (x s))
      have hEq : (W (t s) (x s) - L (x s)) - (W (t s) (x s₀) - L (x s₀)) =
          W (t s) (x s) - W (t s) (x s₀) - L (x s - x s₀) := by rw [map_sub]; ring
      rw [hEq] at hmvt
      have hCbound : ‖x s - x s₀‖ ≤ C * ‖s - s₀‖ :=
        hCb.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (norm_nonneg _))
      calc ‖W (t s) (x s) - W (t s) (x s₀) - L (x s - x s₀)‖
          ≤ ε * ‖x s - x s₀‖ := hmvt
        _ ≤ ε * (C * ‖s - s₀‖) := mul_le_mul_of_nonneg_left hCbound hε.le
        _ = c * ‖s - s₀‖ := by dsimp only [ε]; field_simp
    refine (hsub_o.add hL).congr' (Filter.Eventually.of_forall fun s ↦ by
      simp only [sub_self, map_zero, sub_zero]; ring) Filter.EventuallyEq.rfl
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
    |>.congr_deriv (add_comm _ _)

/-- Pullback of a solution `U(t, x)` of `∂_t U = Δ_x U + g` along `(p(s), e(s) • y)` solves
`∂_s V = ℒ₀ V + e^{-(s - t₀)} g`. -/
private theorem hasDerivAt_pullback_heat {n : ℕ} {t₀ s g_val : ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (y : EuclideanSpace ℝ (Fin n))
    (hUt : HasDerivAt (fun r ↦ U r (Real.exp (-(s - t₀) / 2) • y))
      (Δ (U (1 - Real.exp (-(s - t₀)))) (Real.exp (-(s - t₀) / 2) • y) + g_val)
      (1 - Real.exp (-(s - t₀))))
    (hUdiff : ∀ᶠ r in 𝓝 (1 - Real.exp (-(s - t₀))), Differentiable ℝ (U r))
    (hUgrad : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (U q.1) q.2)
      (1 - Real.exp (-(s - t₀)), Real.exp (-(s - t₀) / 2) • y)) :
    HasDerivAt (fun σ ↦ U (1 - Real.exp (-(σ - t₀))) (Real.exp (-(σ - t₀) / 2) • y))
      (ornsteinUhlenbeckDriftOp (fun z ↦ U (1 - Real.exp (-(s - t₀)))
        (Real.exp (-(s - t₀) / 2) • z)) y + Real.exp (-(s - t₀)) * g_val) s := by
  let ps := 1 - Real.exp (-(s - t₀))
  let es := Real.exp (-(s - t₀) / 2)
  have hp_d : HasDerivAt (fun σ : ℝ ↦ 1 - Real.exp (-(σ - t₀))) (Real.exp (-(s - t₀))) s := by
    have h1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (-(σ - t₀))) (-Real.exp (-(s - t₀))) s := by
      convert (Real.hasDerivAt_exp (-(s - t₀))).comp s
        (((hasDerivAt_id s).sub_const t₀).neg) using 1
      · funext σ; simp
      · ring
    convert (hasDerivAt_const s (1 : ℝ)).sub h1 using 1; ring
  have he_d : HasDerivAt (fun σ : ℝ ↦ Real.exp (-(σ - t₀) / 2)) (-(1 / 2 : ℝ) * es) s := by
    have h1 : HasDerivAt (fun σ : ℝ ↦ -(σ - t₀) / 2) (-(1 / 2 : ℝ)) s := by
      convert (((hasDerivAt_id s).sub_const t₀).neg).div_const 2 using 1
      · funext σ; simp
      · ring
    convert (Real.hasDerivAt_exp (-(s - t₀) / 2)).comp s h1 using 1
    · funext σ; simp
    · dsimp only [es]; ring
  have hes_sq : es ^ 2 = Real.exp (-(s - t₀)) := by
    dsimp only [es]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hchain := hasDerivAt_comp_spaceTime hp_d (he_d.smul_const y) hUt hUdiff hUgrad
  convert hchain using 1
  have hlap : Δ (fun z ↦ U ps (es • z)) y = Real.exp (-(s - t₀)) * Δ (U ps) (es • y) := by
    simpa [smul_eq_mul, hes_sq] using congrFun (TauCeti.laplacian_comp_smul_right es (U ps)) y
  have hgrad_inner : ⟪y, ∇ (fun z ↦ U ps (es • z)) y⟫_ℝ = fderiv ℝ (U ps) (es • y) (es • y) := by
    have hcomp := ((hUdiff.self_of_nhds (es • y)).hasFDerivAt).comp y
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt.const_smul es)
    rw [inner_gradient_right, RCLike.conj_to_real]
    change fderiv ℝ (U ps ∘ HSMul.hSMul es) y y = fderiv ℝ (U ps) (es • y) (es • y)
    rw [hcomp.fderiv]; simp [ps]
  rw [ornsteinUhlenbeckDriftOp_apply, hlap, hgrad_inner, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  ring

private theorem continuousOn_fderiv_heatCauchyPotential {n : ℕ} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgc : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (TauCeti.heatCauchyPotential g p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcont_int : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n),
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight
          (g (p.2 - Real.sqrt p.1 • y))) := by
    have hsmul_c :=
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin n))
        ℝ).continuous₂
    refine continuous_of_dominated
      (bound := fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * M)
      (fun p ↦ ?_)
      (fun p ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
      ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := EuclideanSpace ℝ (Fin n))
        one_pos 1).norm.mul_const M)
      (Filter.Eventually.of_forall fun y ↦ hsmul_c.comp (continuous_const.prodMk
        (hgc.comp (continuous_snd.sub ((Real.continuous_sqrt.comp continuous_fst).smul
          continuous_const)))))
    exact (hsmul_c.comp (((TauCeti.contDiff_heatKernel 1).continuous_iteratedFDeriv le_top).prodMk
      (hgc.comp (by fun_prop)))).aestronglyMeasurable
  have hcont_prod : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        ((Real.sqrt p.1)⁻¹ • ∫ y : EuclideanSpace ℝ (Fin n),
          (iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight
            (g (p.2 - Real.sqrt p.1 • y)))) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).continuous.comp_continuousOn
      ((ContinuousOn.inv₀
        (Real.continuous_sqrt.continuousOn.comp
          (continuousOn_fst (s := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
          (Set.mapsTo_univ _ _))
        fun p hp ↦ (Real.sqrt_pos.2 hp.1).ne').smul hcont_int.continuousOn)
  refine hcont_prod.congr fun p hp ↦ ?_
  have hcurry : fderiv ℝ (TauCeti.heatCauchyPotential g p.1) p.2 =
      continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (iteratedFDeriv ℝ 1 (TauCeti.heatCauchyPotential g p.1) p.2) := by ext v; simp
  rw [hcurry, TauCeti.heatCauchyPotential_eq_convolution_fun g hp.1,
    TauCeti.iteratedFDeriv_heatKernel_convolution_eq_smul_integral hp.1
      hgc.aestronglyMeasurable (Filter.Eventually.of_forall hM) 1 p.2, pow_one]

private theorem continuous_heatCauchyPotential_family {n : ℕ} {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {M_F : ℝ} {f₀ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {r t : α → ℝ} {x : α → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous (Function.uncurry f₀))
    (hf_nonneg : ∀ s z, 0 ≤ f₀ s z) (hf_bdd : ∀ s z, f₀ s z ≤ M_F)
    (hr : Continuous r) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun a : α ↦ TauCeti.heatCauchyPotential (f₀ (r a)) (t a) (x a)) := by
  have hdef : (fun a : α ↦ TauCeti.heatCauchyPotential (f₀ (r a)) (t a) (x a)) =
      fun a ↦ ∫ w : EuclideanSpace ℝ (Fin n),
        TauCeti.heatKernel 1 w * f₀ (r a) (x a - Real.sqrt (t a) • w) := by
    funext a; simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  rw [hdef]
  refine continuous_of_dominated
    (bound := fun w : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel 1 w * M_F)
    (fun a ↦ ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
      (hf_cont.comp (continuous_const.prodMk (by fun_prop)))).aestronglyMeasurable)
    (fun a ↦ Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le,
        abs_of_nonneg (hf_nonneg (r a) _)]
      exact mul_le_mul_of_nonneg_left (hf_bdd (r a) _) (TauCeti.heatKernel_pos one_pos w).le)
    ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).mul_const M_F)
    (Filter.Eventually.of_forall fun w ↦ continuous_const.mul
      (hf_cont.comp (hr.prodMk (hx.sub ((Real.continuous_sqrt.comp ht).smul continuous_const)))))

private noncomputable def radialSigmoidCutoff {n : ℕ} (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 / (1 + Real.exp (-(Real.sqrt (‖x‖ ^ 2 + 1) - R)))

private theorem radialSigmoidCutoff_nonneg {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialSigmoidCutoff R x := by
  dsimp only [radialSigmoidCutoff]; positivity

private theorem radialSigmoidCutoff_le_two {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialSigmoidCutoff R x ≤ 2 := by
  dsimp only [radialSigmoidCutoff]; rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-(Real.sqrt (‖x‖ ^ 2 + 1) - R))]

private theorem norm_le_sqrt_norm_sq_add_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + 1) :=
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)

private theorem one_le_radialSigmoidCutoff_of_ge {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : R ≤ ‖x‖) : 1 ≤ radialSigmoidCutoff R x := by
  dsimp only [radialSigmoidCutoff]; rw [one_le_div (by positivity)]
  have hsq := norm_le_sqrt_norm_sq_add_one x
  linarith [Real.exp_le_one_iff.2 (by linarith : -(Real.sqrt (‖x‖ ^ 2 + 1) - R) ≤ 0)]

private theorem lipschitzWith_radialSigmoidCutoff {n : ℕ} (R : ℝ) :
    LipschitzWith 1 (radialSigmoidCutoff (n := n) R) := by
  have hsig : LipschitzWith 1 (fun t : ℝ ↦ 2 / (1 + Real.exp (-(t - R)))) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (differentiableAt_const 2).div
      ((differentiableAt_const 1).add (Real.differentiableAt_exp.comp t
        ((differentiableAt_id.sub (differentiableAt_const R)).neg))) (by positivity)) fun t ↦ ?_
    set e := Real.exp (-(t - R))
    have hd : HasDerivAt (fun s : ℝ ↦ 2 / (1 + Real.exp (-(s - R))))
        (2 * e / (1 + e) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-(s - R))) (-e) t := by
        simpa [e] using ((Real.hasDerivAt_exp (-(t - R))).comp t
          ((hasDerivAt_id t).sub_const R).neg).const_add 1
      convert (h1.inv (by positivity)).const_mul 2 using 1
      · funext s; simp [div_eq_mul_inv]
      · ring
    rw [hd.deriv, Real.nnNorm_of_nonneg (by positivity)]
    exact_mod_cast ((div_le_one (by positivity)).2
      (by nlinarith [sq_nonneg (e - 1)]) : 2 * e / (1 + e) ^ 2 ≤ 1)
  have hrad : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖x‖ ^ 2 + 1)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    set S := Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt (‖y‖ ^ 2 + 1)
    have hS : 0 < S := by positivity
    have hdiff : Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt (‖y‖ ^ 2 + 1) =
        (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) / S := by
      rw [eq_div_iff hS.ne']
      nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ ‖x‖ ^ 2 + 1),
        Real.mul_self_sqrt (by positivity : 0 ≤ ‖y‖ ^ 2 + 1)]
    have hle1 := norm_le_sqrt_norm_sq_add_one x
    have hle2 := norm_le_sqrt_norm_sq_add_one y
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hS, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
    calc |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) / S ≤ |‖x‖ - ‖y‖| * S / S := by gcongr; linarith
      _ = |‖x‖ - ‖y‖| := mul_div_cancel_right₀ _ hS.ne'
      _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have hcomp : LipschitzWith 1 ((fun t ↦ 2 / (1 + Real.exp (-(t - R)))) ∘
      fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖x‖ ^ 2 + 1)) := by
    simpa only [one_mul] using hsig.comp hrad
  exact hcomp

private theorem tendsto_radialSigmoidCutoff_atTop {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R : ℝ ↦ radialSigmoidCutoff R x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦ -(Real.sqrt (‖x‖ ^ 2 + 1) - R)) atTop atTop := by
    have : (fun R : ℝ ↦ -(Real.sqrt (‖x‖ ^ 2 + 1) - R)) =
        fun R ↦ R + (-Real.sqrt (‖x‖ ^ 2 + 1)) := by funext R; ring
    rw [this]; exact tendsto_atTop_add_const_right atTop _ tendsto_id
  simpa [radialSigmoidCutoff] using tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp h1))

private theorem tendsto_heatCauchyPotential_radialSigmoidCutoff {n : ℕ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R : ℕ ↦ TauCeti.heatCauchyPotential (radialSigmoidCutoff (R : ℝ)) t x)
      atTop (𝓝 0) := by
  have hfun : (fun R : ℕ ↦ TauCeti.heatCauchyPotential (radialSigmoidCutoff (R : ℝ)) t x) =
      fun R : ℕ ↦ ∫ w : EuclideanSpace ℝ (Fin n),
        TauCeti.heatKernel 1 w * radialSigmoidCutoff (R : ℝ) (x - Real.sqrt t • w) := by
    funext R; simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
  rw [hfun]
  have h0E : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) := by simp
  conv_rhs => rw [h0E]
  refine tendsto_integral_of_dominated_convergence
    (fun w : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel 1 w * 2)
    (fun R ↦ (integrable_heatKernel_one_mul_bdd (M := 2)
      (lipschitzWith_radialSigmoidCutoff R).continuous.aestronglyMeasurable
      (fun z ↦ by
        rw [abs_of_nonneg (radialSigmoidCutoff_nonneg R z)]
        exact radialSigmoidCutoff_le_two R z) x (Real.sqrt t)).aestronglyMeasurable)
    ((TauCeti.integrable_heatKernel one_pos).mul_const 2)
    (fun R ↦ Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le,
        abs_of_nonneg (radialSigmoidCutoff_nonneg R _)]
      exact mul_le_mul_of_nonneg_left (radialSigmoidCutoff_le_two R _)
        (TauCeti.heatKernel_pos one_pos w).le)
    (Filter.Eventually.of_forall fun w ↦ by
      simpa using ((tendsto_radialSigmoidCutoff_atTop
        (x - Real.sqrt t • w)).comp tendsto_natCast_atTop_atTop).const_mul
        (TauCeti.heatKernel 1 w))

private theorem tendsto_integral_heatCauchyPotential_radialSigmoidCutoff {n : ℕ} (T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R : ℕ ↦ ∫ r in (0 : ℝ)..T,
      TauCeti.heatCauchyPotential (radialSigmoidCutoff (R : ℝ)) (T - r) x) atTop (𝓝 0) := by
  have h0I : (0 : ℝ) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by simp
  conv_rhs => rw [h0I]
  have hbdd : ∀ (R : ℕ) (z : EuclideanSpace ℝ (Fin n)), ‖radialSigmoidCutoff (R : ℝ) z‖ ≤ 2 :=
    fun R z ↦ by
      rw [Real.norm_of_nonneg (radialSigmoidCutoff_nonneg R z)]
      exact radialSigmoidCutoff_le_two R z
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ (2 : ℝ))
    (Filter.Eventually.of_forall fun R ↦
      ((TauCeti.continuous_heatCauchyPotential (lipschitzWith_radialSigmoidCutoff R).continuous
        (hbdd R)).comp ((continuous_const.sub continuous_id).prodMk
          continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun r _ ↦
      TauCeti.norm_heatCauchyPotential_le (hbdd R) _ _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun r _ ↦
      tendsto_heatCauchyPotential_radialSigmoidCutoff (T - r) x)

private theorem heatCauchyPotential_comp_heatCauchyPotential {n : ℕ} {M η s : ℝ}
    (hη : 0 < η) (hs : 0 < s) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgc : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential g η) s x =
      TauCeti.heatCauchyPotential g (s + η) x := by
  rw [TauCeti.heatCauchyPotential_eq_convolution _ hs,
    TauCeti.heatCauchyPotential_eq_convolution _ (add_pos hs hη),
    TauCeti.heatCauchyPotential_eq_convolution_fun g hη]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hstep : ∀ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel s w *
      ∫ z : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel η z * g (x - w - z) =
      ∫ u : EuclideanSpace ℝ (Fin n),
        TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * g (x - u)) := fun w ↦ by
    rw [← integral_const_mul, ← MeasureTheory.integral_sub_right_eq_self
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.heatKernel s w * (TauCeti.heatKernel η u * g (x - w - u))) w]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      dsimp only; rw [show x - w - (u - w) = x - u by abel])
  simp_rw [hstep]
  let E := EuclideanSpace ℝ (Fin n)
  have hmeas : AEStronglyMeasurable (fun p : E × E ↦
      TauCeti.heatKernel s p.1 * (TauCeti.heatKernel η (p.2 - p.1) * g (x - p.2)))
      (volume.prod volume) :=
    (((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp continuous_fst).mul
      (((TauCeti.contDiff_heatKernel (k := 0) η).continuous.comp
        (continuous_snd.sub continuous_fst)).mul
        (hgc.comp (continuous_const.sub continuous_snd)))).aestronglyMeasurable
  have hint_prod : Integrable (fun p : E × E ↦
      TauCeti.heatKernel s p.1 * (TauCeti.heatKernel η (p.2 - p.1) * g (x - p.2)))
      (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    have hnorm : ∀ w u : E, ‖TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * g (x - u))‖ ≤
        TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * M) := fun w u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs w).le,
        abs_of_nonneg (TauCeti.heatKernel_pos hη (u - w)).le]
      have hle := hM (x - u); rw [Real.norm_eq_abs] at hle
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
        (TauCeti.heatKernel_pos hη (u - w)).le) (TauCeti.heatKernel_pos hs w).le
    have hdom_u : ∀ w : E, Integrable (fun u : E ↦
        TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * M)) := fun w ↦
      (((TauCeti.integrable_heatKernel (E := E) hη).comp_sub_right w).mul_const M).const_mul _
    have hmeas_u : ∀ w : E, AEStronglyMeasurable (fun u : E ↦
        TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * g (x - u))) volume := fun w ↦
      (continuous_const.mul (((TauCeti.contDiff_heatKernel (k := 0) η).continuous.comp
        (continuous_id.sub continuous_const)).mul
        (hgc.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
    refine ⟨Filter.Eventually.of_forall fun w ↦ (hdom_u w).mono' (hmeas_u w)
        (Filter.Eventually.of_forall (hnorm w)),
      ((TauCeti.integrable_heatKernel (E := E) hs).mul_const M).mono'
        hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun w ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ u : E, ‖TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * g (x - u))‖
        ≤ ∫ u : E, TauCeti.heatKernel s w * (TauCeti.heatKernel η (u - w) * M) :=
          integral_mono ((hdom_u w).mono' (hmeas_u w).norm
            (Filter.Eventually.of_forall fun u ↦ by rw [norm_norm]; exact hnorm w u))
            (hdom_u w) (hnorm w)
      _ = TauCeti.heatKernel s w * M := by
          rw [integral_const_mul, integral_mul_const,
            integral_sub_right_eq_self (TauCeti.heatKernel (E := E) η) w,
            TauCeti.integral_heatKernel hη, one_mul]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := E) hs hη) u
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  dsimp only; rw [← hconv, ← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)

private theorem exists_eta_mollification_approx {n : ℕ} {T_hi M_F R δ : ℝ}
    (hM : 0 ≤ M_F) (hδ : 0 < δ) {f₀ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous (Function.uncurry f₀))
    (hf_nonneg : ∀ r x, 0 ≤ f₀ r x) (hf_bdd : ∀ r x, f₀ r x ≤ M_F) :
    ∃ η > 0, η ≤ δ ∧ ∀ r ∈ Set.Icc 0 T_hi, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R →
      f₀ r x ≤ TauCeti.heatCauchyPotential (f₀ r) η x + δ := by
  have hint_ind : ∀ m : ℝ, Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      if m < ‖w‖ then TauCeti.heatKernel 1 w else 0) := fun m ↦
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).mono'
      (((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.aestronglyMeasurable.indicator
        (s := {w : EuclideanSpace ℝ (Fin n) | m < ‖w‖})
        (measurableSet_lt measurable_const continuous_norm.measurable)).congr
        (Filter.Eventually.of_forall fun w ↦ by simp [Set.indicator]))
      (Filter.Eventually.of_forall fun w ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
        · rw [norm_zero]; exact (TauCeti.heatKernel_pos one_pos w).le)
  have htail : Tendsto (fun k : ℕ ↦ ∫ w : EuclideanSpace ℝ (Fin n),
      if (k : ℝ) < ‖w‖ then TauCeti.heatKernel 1 w else 0) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin n)) 1)
      (fun k ↦ (hint_ind k).aestronglyMeasurable) (TauCeti.integrable_heatKernel one_pos)
      (fun k ↦ Filter.Eventually.of_forall fun w ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
        · rw [norm_zero]; exact (TauCeti.heatKernel_pos one_pos w).le)
      (Filter.Eventually.of_forall fun w ↦ tendsto_const_nhds.congr' (by
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖w‖
        filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
        simp [not_lt.2 (hk₀.le.trans (by exact_mod_cast hk : (k₀ : ℝ) ≤ k))]))
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 htail (δ / (2 * (M_F + 1))) (by positivity)
  set M_w : ℝ := max 1 (k : ℝ)
  have hMw_pos : 0 < M_w := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hk_tail : ∫ w : E, (if M_w < ‖w‖ then TauCeti.heatKernel 1 w else 0) ≤
      δ / (2 * (M_F + 1)) := by
    have hk' := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w ↦ by
      split_ifs
      · exact (TauCeti.heatKernel_pos one_pos w).le
      · exact le_rfl)] at hk'
    refine (integral_mono (hint_ind M_w) (hint_ind k) fun w ↦ ?_).trans hk'.le
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (lt_of_le_of_lt (le_max_right 1 (k : ℝ)) h1)
    · exact (TauCeti.heatKernel_pos one_pos w).le
    · exact le_rfl
  have huc := (((isCompact_Icc (a := (0 : ℝ)) (b := T_hi)).prod
    (isCompact_closedBall (0 : E) (R + 1))).uniformContinuousOn_of_continuous hf_cont.continuousOn)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := huc (δ / 2) (by positivity)
  set ρ := min 1 (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min one_pos (by positivity)
  set η := min δ ((ρ / M_w) ^ 2)
  have hη_pos : 0 < η := lt_min hδ (by positivity)
  refine ⟨η, hη_pos, min_le_left _ _, fun r hr x hx ↦ ?_⟩
  have hsqrtη : Real.sqrt η * M_w ≤ ρ := by
    have h1 : Real.sqrt η ≤ ρ / M_w := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ / M_w)]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    calc Real.sqrt η * M_w ≤ (ρ / M_w) * M_w := mul_le_mul_of_nonneg_right h1 hMw_pos.le
      _ = ρ := div_mul_cancel₀ ρ hMw_pos.ne'
  have hint_const : Integrable (fun w : E ↦ TauCeti.heatKernel 1 w * f₀ r x) :=
    (TauCeti.integrable_heatKernel (E := E) one_pos).mul_const _
  have hint_shift : Integrable (fun w : E ↦ TauCeti.heatKernel 1 w * f₀ r (x - Real.sqrt η • w)) :=
    integrable_heatKernel_one_mul_bdd (M := M_F)
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (fun z ↦ by
        dsimp only [Function.comp_apply, Function.uncurry, id_eq]
        rw [abs_of_nonneg (hf_nonneg r z)]; exact hf_bdd r z) x (Real.sqrt η)
  have hdiff_eq : f₀ r x - TauCeti.heatCauchyPotential (f₀ r) η x =
      ∫ w : E, TauCeti.heatKernel 1 w * (f₀ r x - f₀ r (x - Real.sqrt η • w)) := by
    rw [TauCeti.heatCauchyPotential_def]; simp only [smul_eq_mul]
    conv_lhs => rw [show f₀ r x = ∫ w : E, TauCeti.heatKernel 1 w * f₀ r x by
      rw [integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]]
    rw [← integral_sub hint_const hint_shift]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
  have hdom : Integrable (fun w : E ↦
      TauCeti.heatKernel 1 w * (δ / 2) +
        (if M_w < ‖w‖ then TauCeti.heatKernel 1 w else 0) * M_F) :=
    ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const (δ / 2)).add
      ((hint_ind M_w).mul_const M_F)
  have hle : f₀ r x - TauCeti.heatCauchyPotential (f₀ r) η x ≤ δ := by
    rw [hdiff_eq]
    calc ∫ w : E, TauCeti.heatKernel 1 w * (f₀ r x - f₀ r (x - Real.sqrt η • w))
        ≤ ∫ w : E, (TauCeti.heatKernel 1 w * (δ / 2) +
            (if M_w < ‖w‖ then TauCeti.heatKernel 1 w else 0) * M_F) := by
          refine integral_mono ((hint_const.sub hint_shift).congr
            (Filter.Eventually.of_forall fun w ↦ by dsimp only [Pi.sub_apply]; ring))
            hdom fun w ↦ ?_
          by_cases hw : M_w < ‖w‖
          · simp only [hw, ↓reduceIte]
            nlinarith [hf_bdd r x, hf_nonneg r (x - Real.sqrt η • w),
              TauCeti.heatKernel_pos (E := E) one_pos w]
          · push Not at hw
            simp only [not_lt.2 hw, ↓reduceIte, zero_mul, add_zero]
            have hstep : ‖Real.sqrt η • w‖ ≤ ρ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η)]
              exact (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg η)).trans hsqrtη
            have hmem1 : (r, x) ∈ Set.Icc 0 T_hi ×ˢ Metric.closedBall (0 : E) (R + 1) :=
              ⟨hr, Metric.mem_closedBall.2 (by rw [dist_zero_right]; linarith)⟩
            have hmem2 : (r, x - Real.sqrt η • w) ∈
                Set.Icc 0 T_hi ×ˢ Metric.closedBall (0 : E) (R + 1) :=
              ⟨hr, Metric.mem_closedBall.2 (by
                rw [dist_zero_right]
                exact (norm_sub_le _ _).trans (by linarith [min_le_left 1 (ρ₀ / 2)]))⟩
            have hdist : dist (r, x) (r, x - Real.sqrt η • w) < ρ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
              simp only [sub_sub_cancel]
              exact lt_of_le_of_lt (hstep.trans (min_le_right _ _)) (by linarith)
            have hsmall := hρ₀ (r, x) hmem1 (r, x - Real.sqrt η • w) hmem2 hdist
            rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hsmall
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall.le)
              (TauCeti.heatKernel_pos one_pos w).le
      _ = δ / 2 + (∫ w : E, if M_w < ‖w‖ then TauCeti.heatKernel 1 w else 0) * M_F := by
          rw [integral_add ((TauCeti.integrable_heatKernel one_pos).mul_const _)
            ((hint_ind M_w).mul_const _), integral_mul_const,
            TauCeti.integral_heatKernel one_pos, one_mul, integral_mul_const]
      _ ≤ δ / 2 + (δ / (2 * (M_F + 1))) * M_F := by gcongr
      _ ≤ δ := by
          have hfrac : (δ / (2 * (M_F + 1))) * M_F ≤ δ / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
          linarith
  linarith

private noncomputable def quadBarrier {n : ℕ} (t₀ C_q : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  C_q * (s - t₀) * Real.exp (-(s - t₀)) * ‖y‖ ^ 2 +
    C_q * ((1 + 2 * (n : ℝ)) * (1 - Real.exp (-(s - t₀))) -
      2 * (n : ℝ) * (s - t₀) * Real.exp (-(s - t₀)))

private theorem quadBarrier_nonneg {n : ℕ} {t₀ C_q s : ℝ} (hCq : 0 ≤ C_q) (hs : t₀ ≤ s)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadBarrier t₀ C_q y s := by
  set u := s - t₀
  have hu : 0 ≤ u := sub_nonneg.2 hs
  have hB : 0 ≤ (1 + 2 * (n : ℝ)) * (1 - Real.exp (-u)) - 2 * (n : ℝ) * u * Real.exp (-u) := by
    have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h1 : (1 + 2 * (n : ℝ)) * (1 - Real.exp (-u)) - 2 * (n : ℝ) * u * Real.exp (-u) =
        Real.exp (-u) * ((Real.exp u - 1) + 2 * (n : ℝ) * (Real.exp u - 1 - u)) := by
      calc (1 + 2 * (n : ℝ)) * (1 - Real.exp (-u)) - 2 * (n : ℝ) * u * Real.exp (-u)
          = (1 + 2 * (n : ℝ)) * (Real.exp u * Real.exp (-u) - Real.exp (-u)) -
              2 * (n : ℝ) * u * Real.exp (-u) := by rw [hmul]
        _ = Real.exp (-u) * ((Real.exp u - 1) + 2 * (n : ℝ) * (Real.exp u - 1 - u)) := by ring
    rw [h1]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith [Real.add_one_le_exp u])
  dsimp only [quadBarrier]; exact add_nonneg (by positivity) (mul_nonneg hCq hB)

private theorem quadBarrier_pde {n : ℕ} (t₀ C_q s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (quadBarrier t₀ C_q y)
      (ornsteinUhlenbeckDriftOp (fun z ↦ quadBarrier t₀ C_q z s) y +
        C_q * Real.exp (-(s - t₀)) * (‖y‖ ^ 2 + 1)) s := by
  set u := s - t₀; set eu := Real.exp (-u)
  have hdu : HasDerivAt (fun σ : ℝ ↦ σ - t₀) 1 s := by simpa using (hasDerivAt_id s).sub_const t₀
  have hdeu : HasDerivAt (fun σ : ℝ ↦ Real.exp (-(σ - t₀))) (-eu) s := by
    convert (Real.hasDerivAt_exp (-u)).comp s hdu.neg using 1
    · funext σ; simp
    · dsimp only [eu, u]; ring
  have hprod : HasDerivAt (fun σ : ℝ ↦ (σ - t₀) * Real.exp (-(σ - t₀))) ((1 - u) * eu) s := by
    convert hdu.mul hdeu using 1; ring
  have hd1 : HasDerivAt (fun σ : ℝ ↦ C_q * (σ - t₀) * Real.exp (-(σ - t₀)) * ‖y‖ ^ 2)
      (C_q * (1 - u) * eu * ‖y‖ ^ 2) s := by
    convert (hprod.const_mul C_q).mul_const (‖y‖ ^ 2) using 1
    · funext σ; ring
    · ring
  have hd2 : HasDerivAt (fun σ : ℝ ↦ C_q * ((1 + 2 * (n : ℝ)) * (1 - Real.exp (-(σ - t₀))) -
      2 * (n : ℝ) * (σ - t₀) * Real.exp (-(σ - t₀)))) (C_q * (1 + 2 * (n : ℝ) * u) * eu) s := by
    have ha : HasDerivAt (fun σ : ℝ ↦ (1 + 2 * (n : ℝ)) * (1 - Real.exp (-(σ - t₀))))
        ((1 + 2 * (n : ℝ)) * eu) s := by
      convert ((hasDerivAt_const s (1 : ℝ)).sub hdeu).const_mul (1 + 2 * (n : ℝ)) using 1; ring
    have hb : HasDerivAt (fun σ : ℝ ↦ 2 * (n : ℝ) * (σ - t₀) * Real.exp (-(σ - t₀)))
        (2 * (n : ℝ) * (1 - u) * eu) s := by
      convert hprod.const_mul (2 * (n : ℝ)) using 1
      · funext σ; ring
      · ring
    convert (ha.sub hb).const_mul C_q using 1; ring
  convert hd1.add hd2 using 1
  · rfl
  · dsimp only [quadBarrier]; rw [ouDrift_quad_eq]; ring

private theorem quadBarrier_exp_le {n : ℕ} {t₀ τ Λ C_q : ℝ} (hCq : 0 ≤ C_q) (hτ : t₀ ≤ τ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    Real.exp ((1 + Λ) * (τ - t₀)) * quadBarrier t₀ C_q y₀ τ ≤
      C_q * Real.exp (Λ * (τ - t₀)) *
        ((τ - t₀) * ‖y₀‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp (τ - t₀)) := by
  have hB_le : (1 + 2 * (n : ℝ)) * (1 - Real.exp (-(τ - t₀))) -
      2 * (n : ℝ) * (τ - t₀) * Real.exp (-(τ - t₀)) ≤ 1 + 2 * (n : ℝ) := by
    have : 0 ≤ τ - t₀ := sub_nonneg.2 hτ
    have : 0 ≤ 2 * (n : ℝ) * (τ - t₀) * Real.exp (-(τ - t₀)) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.exp_pos (-(τ - t₀))]
  have hV_le : quadBarrier t₀ C_q y₀ τ ≤
      C_q * (τ - t₀) * Real.exp (-(τ - t₀)) * ‖y₀‖ ^ 2 + C_q * (1 + 2 * (n : ℝ)) := by
    dsimp only [quadBarrier]; linarith [mul_le_mul_of_nonneg_left hB_le hCq]
  have hE1 : Real.exp ((1 + Λ) * (τ - t₀)) * Real.exp (-(τ - t₀)) =
      Real.exp (Λ * (τ - t₀)) := by rw [← Real.exp_add]; congr 1; ring
  have hE2 : Real.exp ((1 + Λ) * (τ - t₀)) =
      Real.exp (Λ * (τ - t₀)) * Real.exp (τ - t₀) := by rw [← Real.exp_add]; congr 1; ring
  have hmulV := mul_le_mul_of_nonneg_left hV_le (Real.exp_pos ((1 + Λ) * (τ - t₀))).le
  calc Real.exp ((1 + Λ) * (τ - t₀)) * quadBarrier t₀ C_q y₀ τ
      ≤ C_q * (τ - t₀) * (Real.exp ((1 + Λ) * (τ - t₀)) * Real.exp (-(τ - t₀))) * ‖y₀‖ ^ 2 +
          C_q * (1 + 2 * (n : ℝ)) * Real.exp ((1 + Λ) * (τ - t₀)) := by linarith
    _ = C_q * Real.exp (Λ * (τ - t₀)) *
          ((τ - t₀) * ‖y₀‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp (τ - t₀)) := by
        rw [hE1, hE2]; ring

/-! ### Part 4: Pointwise Duhamel Comparison for Perturbed Ornstein–Uhlenbeck Equations -/

/-- **Pointwise Duhamel comparison for the perturbed shifted Ornstein–Uhlenbeck equation.**
If `q` is a uniformly bounded classical solution of
`∂_s q = ℒ q + α q + N` on `ℝ^n × [t₀, t₁]` with `α ≤ Λ` (`Λ ≥ 0`) and
`|N(y, s)| ≤ F(y, s) + C_q (‖y‖² + 1)` for a bounded nonnegative jointly continuous `F`, then for
every `τ ∈ [t₀, t₁)` and `y ∈ ℝ^n`,
```
|q(y, τ)| ≤ e^{(1 + Λ)(τ - t₀)} (S₀(τ - t₀) |q(·, t₀)|) y
          + ∫_{t₀}^τ e^{(1 + Λ)(τ - u)} (S₀(τ - u) F(·, u)) y du
          + C_q e^{Λ(τ - t₀)} ((τ - t₀) ‖y‖² + (1 + 2 n) e^{τ - t₀}).
``` -/
theorem ou_duhamel_comparison {n : ℕ} {t₀ t₁ Λ M₀ M_F C_q : ℝ}
    (ht : t₀ < t₁) (hΛ : 0 ≤ Λ) (hM₀ : 0 ≤ M₀) (hMF : 0 ≤ M_F) (hCq : 0 ≤ C_q)
    {q α N F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hq_c2 : ∀ s ∈ Set.Icc t₀ t₁, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y, ∀ s ∈ Set.Ioc t₀ t₁, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, |q y s| ≤ M₀)
    (hq_pde : ∀ s ∈ Set.Ioc t₀ t₁, ∀ y, deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α y s * q y s + N y s)
    (hα : ∀ s ∈ Set.Ioc t₀ t₁, ∀ y, α y s ≤ Λ)
    (hN : ∀ s ∈ Set.Ioc t₀ t₁, ∀ y, |N y s| ≤ F y s + C_q * (‖y‖ ^ 2 + 1))
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hF_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, 0 ≤ F y s)
    (hF_bdd : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, F y s ≤ M_F) :
    ∀ τ ∈ Set.Ico t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin n),
      |q y τ| ≤
        Real.exp ((1 + Λ) * (τ - t₀)) * ouDriftSemigroup (τ - t₀) (fun z ↦ |q z t₀|) y +
        (∫ u in t₀..τ, Real.exp ((1 + Λ) * (τ - u)) *
          ouDriftSemigroup (τ - u) (fun z ↦ F z u) y) +
        C_q * Real.exp (Λ * (τ - t₀)) *
          ((τ - t₀) * ‖y‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp (τ - t₀)) := by
  let E := EuclideanSpace ℝ (Fin n)
  intro τ hτ y₀
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_gt
  · simp only [sub_self, mul_zero, Real.exp_zero, one_mul, ouDriftSemigroup_zero,
      intervalIntegral.integral_same, add_zero, zero_mul, zero_add]
    have : 0 ≤ C_q * (1 + 2 * (n : ℝ)) := by positivity
    linarith
  set T : ℝ := 1 - Real.exp (-(τ - t₀))
  set T_hi : ℝ := 1 - Real.exp (-(t₁ - t₀))
  have hT_pos : 0 < T := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (sub_pos.2 hτ_gt)))
  have hT_lt : T < T_hi := by
    dsimp only [T, T_hi]
    linarith [Real.exp_lt_exp.2 (by linarith [hτ.2] : -(t₁ - t₀) < -(τ - t₀))]
  have hThi_lt : T_hi < 1 := by dsimp only [T_hi]; linarith [Real.exp_pos (-(t₁ - t₀))]
  have hThi_pos : 0 < T_hi := hT_pos.trans hT_lt
  set p : ℝ → ℝ := fun s ↦ 1 - Real.exp (-(s - t₀))
  set e : ℝ → ℝ := fun s ↦ Real.exp (-(s - t₀) / 2)
  -- Clamped conjugated forcing `f₀ : ℝ → E → ℝ`.
  set rc : ℝ → ℝ := fun r ↦ max 0 (min r T_hi)
  have hrc_mem : ∀ r, rc r ∈ Set.Icc 0 T_hi := fun r ↦
    ⟨le_max_left _ _, max_le hThi_pos.le (min_le_right _ _)⟩
  have hrc_eq : ∀ r ∈ Set.Icc 0 T_hi, rc r = r := fun r hr ↦ by
    dsimp only [rc]; rw [min_eq_left hr.2, max_eq_right hr.1]
  have h1_sub_rc_pos : ∀ r, 0 < 1 - rc r := fun r ↦ by linarith [(hrc_mem r).2]
  set sof : ℝ → ℝ := fun r ↦ t₀ - Real.log (1 - rc r)
  have hsof_mem : ∀ r, sof r ∈ Set.Icc t₀ t₁ := fun r ↦ by
    have hge : Real.exp (-(t₁ - t₀)) ≤ 1 - rc r := by
      have := (hrc_mem r).2; dsimp only [T_hi] at this; linarith
    refine ⟨by linarith [Real.log_nonpos (h1_sub_rc_pos r).le (by linarith [(hrc_mem r).1])], ?_⟩
    have hlog : -(t₁ - t₀) ≤ Real.log (1 - rc r) := by
      rw [← Real.log_exp (-(t₁ - t₀))]; exact Real.log_le_log (Real.exp_pos _) hge
    dsimp only [sof]; linarith
  set f₀ : ℝ → E → ℝ := fun r x ↦
    (1 - rc r) ^ Λ * F ((1 - rc r) ^ (-(1 / 2 : ℝ)) • x) (sof r)
  have hf₀_cont : Continuous (Function.uncurry f₀) := by
    have hrc_c : Continuous rc := continuous_const.max (continuous_id.min continuous_const)
    have h1_c : Continuous (fun r ↦ 1 - rc r) := continuous_const.sub hrc_c
    have hsof_c : Continuous sof :=
      continuous_const.sub (h1_c.log fun r ↦ (h1_sub_rc_pos r).ne')
    have hpow1 : Continuous (fun z : ℝ × E ↦ (1 - rc z.1) ^ Λ) :=
      (h1_c.comp continuous_fst).rpow_const fun z ↦ Or.inl (h1_sub_rc_pos z.1).ne'
    have hpow2 : Continuous (fun z : ℝ × E ↦ (1 - rc z.1) ^ (-(1 / 2 : ℝ))) :=
      (h1_c.comp continuous_fst).rpow_const fun z ↦ Or.inl (h1_sub_rc_pos z.1).ne'
    exact hpow1.mul (hF_cont.comp_continuous ((hpow2.smul continuous_snd).prodMk
      (hsof_c.comp continuous_fst)) fun z ↦ ⟨trivial, hsof_mem z.1⟩)
  have hf₀_nonneg : ∀ r x, 0 ≤ f₀ r x := fun r x ↦
    mul_nonneg (Real.rpow_nonneg (h1_sub_rc_pos r).le Λ) (hF_nonneg _ (hsof_mem r) _)
  have hf₀_bdd : ∀ r x, f₀ r x ≤ M_F := fun r x ↦ by
    have hpow : (1 - rc r) ^ Λ ≤ 1 :=
      Real.rpow_le_one (h1_sub_rc_pos r).le (by linarith [(hrc_mem r).1]) hΛ
    exact (mul_le_mul hpow (hF_bdd _ (hsof_mem r) _) (hF_nonneg _ (hsof_mem r) _)
      zero_le_one).trans_eq (one_mul M_F)
  have hf₀_pullback : ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E,
      f₀ (p s) (e s • y) = Real.exp (-Λ * (s - t₀)) * F y s := fun s hs y ↦ by
    have hps_mem : p s ∈ Set.Icc 0 T_hi :=
      ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hs.1])),
        by dsimp only [p, T_hi]
           linarith [Real.exp_le_exp.2 (by linarith [hs.2] : -(t₁ - t₀) ≤ -(s - t₀))]⟩
    have h1 : 1 - rc (p s) = Real.exp (-(s - t₀)) := by
      rw [hrc_eq (p s) hps_mem]; dsimp only [p]; ring
    have h2 : sof (p s) = s := by dsimp only [sof]; rw [h1, Real.log_exp]; ring
    have h3 : (1 - rc (p s)) ^ Λ = Real.exp (-Λ * (s - t₀)) := by
      rw [h1, ← Real.exp_mul]; congr 1; ring
    have h4 : (1 - rc (p s)) ^ (-(1 / 2 : ℝ)) • (e s • y) = y := by
      rw [h1, smul_smul, ← Real.exp_mul]; dsimp only [e]; rw [← Real.exp_add]
      rw [show -(s - t₀) * -(1 / 2 : ℝ) + -(s - t₀) / 2 = 0 by ring, Real.exp_zero, one_smul]
    dsimp only [f₀]; rw [h2, h3, h4]
  set g₀ : E → ℝ := fun z ↦ |q z t₀|
  have hg₀_cont : Continuous g₀ :=
    (hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, left_mem_Icc.2 ht.le⟩).abs
  have hg₀_bdd : ∀ z, ‖g₀ z‖ ≤ M₀ := fun z ↦ by
    rw [Real.norm_eq_abs, abs_abs]; exact hq_bdd t₀ (left_mem_Icc.2 ht.le) z
  -- Quadratic barrier `V_quad(y, s)`.
  set V_quad : E → ℝ → ℝ := quadBarrier t₀ C_q
  have hVq_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ y : E, 0 ≤ V_quad y s :=
    fun s hs y ↦ quadBarrier_nonneg hCq hs.1 y
  have hVq_pde : ∀ s, ∀ y : E,
      HasDerivAt (V_quad y) (ornsteinUhlenbeckDriftOp (fun z ↦ V_quad z s) y +
        C_q * Real.exp (-(s - t₀)) * (‖y‖ ^ 2 + 1)) s :=
    fun s y ↦ quadBarrier_pde t₀ C_q s y
  -- Mollified comparison for every `δ > 0` and `R > 0`.
  have hcomp_δR : ∀ δ > 0, ∀ R > 0, ∃ η > 0, η ≤ δ ∧
      Real.exp (-(1 + Λ) * (τ - t₀)) * |q y₀ τ| ≤
        TauCeti.heatCauchyPotential g₀ T (e τ • y₀) +
        (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r + η) (e τ • y₀)) +
        δ * T +
        M_F * (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (radialSigmoidCutoff R)
          (T - r) (e τ • y₀)) +
        V_quad y₀ τ := by
    intro δ hδ R hR
    obtain ⟨η, hη_pos, hη_le, hη⟩ := exists_eta_mollification_approx (T_hi := T_hi) (R := R)
      hMF hδ hf₀_cont hf₀_nonneg hf₀_bdd
    refine ⟨η, hη_pos, hη_le, ?_⟩
    set h : ℝ → E → ℝ := fun r x ↦
      TauCeti.heatCauchyPotential (f₀ r) η x + δ + M_F * radialSigmoidCutoff R x
    set M_h : ℝ := M_F + δ + 2 * M_F
    have hMh_nn : 0 ≤ M_h := by positivity
    have hfη_nn : ∀ r x, 0 ≤ TauCeti.heatCauchyPotential (f₀ r) η x := fun r x ↦ by
      rw [TauCeti.heatCauchyPotential_def]
      exact integral_nonneg fun w ↦ by
        rw [smul_eq_mul]; exact mul_nonneg (TauCeti.heatKernel_pos one_pos w).le (hf₀_nonneg r _)
    have hh_nonneg : ∀ r x, 0 ≤ h r x := fun r x ↦
      add_nonneg (add_nonneg (hfη_nn r x) hδ.le)
        (mul_nonneg hMF (radialSigmoidCutoff_nonneg R x))
    have hh_bdd : ∀ r x, ‖h r x‖ ≤ M_h := fun r x ↦ by
      rw [Real.norm_of_nonneg (hh_nonneg r x)]
      have h1 : TauCeti.heatCauchyPotential (f₀ r) η x ≤ M_F :=
        (le_abs_self _).trans (TauCeti.norm_heatCauchyPotential_le
          (fun z ↦ by rw [Real.norm_of_nonneg (hf₀_nonneg r z)]; exact hf₀_bdd r z) η x)
      dsimp only [M_h]; nlinarith [radialSigmoidCutoff_le_two R x]
    have hh_cont : Continuous (Function.uncurry h) :=
      ((continuous_heatCauchyPotential_family hf₀_cont hf₀_nonneg hf₀_bdd continuous_fst
        continuous_const continuous_snd).add continuous_const).add (continuous_const.mul
        ((lipschitzWith_radialSigmoidCutoff R).continuous.comp continuous_snd))
    have hh_ge : ∀ r ∈ Set.Icc 0 T_hi, ∀ x : E, f₀ r x ≤ h r x := fun r hr x ↦ by
      by_cases hx : ‖x‖ ≤ R
      · dsimp only [h]; linarith [hη r hr x hx, mul_nonneg hMF (radialSigmoidCutoff_nonneg R x)]
      · push Not at hx; dsimp only [h]
        nlinarith [hfη_nn r x, hf₀_bdd r x, one_le_radialSigmoidCutoff_of_ge hx.le]
    set L₁ : ℝ := (∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel η : E → ℝ) z‖) * M_F
    have hL₁_nn : 0 ≤ L₁ := mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hMF
    set H : ℝ≥0 := (L₁ + M_F).toNNReal
    have hh_holder : ∀ r, HolderWith H 1 (h r) := fun r ↦ by
      have hf_lip : LipschitzWith L₁.toNNReal (TauCeti.heatCauchyPotential (f₀ r) η) := by
        rw [TauCeti.heatCauchyPotential_eq_convolution_fun (f₀ r) hη_pos]
        have hM_ae : ∀ᵐ z : E, ‖f₀ r z‖ ≤ M_F := Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hf₀_nonneg r z)]; exact hf₀_bdd r z
        refine lipschitzWith_of_nnNorm_fderiv_le
          ((TauCeti.contDiff_heatKernel_convolution hη_pos hM_ae).differentiable (by simp))
          fun z ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL₁_nn, ← norm_iteratedFDeriv_one]
        exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hη_pos hM_ae 1 z
      have hsig_lip : LipschitzWith M_F.toNNReal (fun x : E ↦ M_F * radialSigmoidCutoff R x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.coe_toNNReal _ hMF, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hMF]
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using mul_le_mul_of_nonneg_left
            ((lipschitzWith_radialSigmoidCutoff R).dist_le_mul x y) hMF
      have hH_eq : L₁.toNNReal + M_F.toNNReal = H := by
        ext; simp [H, Real.coe_toNNReal _ hL₁_nn, Real.coe_toNNReal _ hMF,
          Real.coe_toNNReal _ (add_nonneg hL₁_nn hMF)]
      rw [← hH_eq]
      exact (by simpa [h, add_zero] using (hf_lip.add (LipschitzWith.const δ)).add hsig_lip :
        LipschitzWith (L₁.toNNReal + M_F.toNNReal) (h r)).holderWith
    -- Supersolution `V(y, s)`.
    set V₁ : E → ℝ → ℝ := fun y s ↦ TauCeti.heatCauchyPotential g₀ (p s) (e s • y)
    set V₂ : E → ℝ → ℝ := fun y s ↦ TauCeti.heatDuhamelPotential h (p s) (e s • y)
    set V : E → ℝ → ℝ := fun y s ↦ V₁ y s + V₂ y s + V_quad y s
    have hV_nn : ∀ s ∈ Set.Icc t₀ τ, ∀ y, 0 ≤ V y s := fun s hs y ↦ by
      have h1 : 0 ≤ V₁ y s := by
        dsimp only [V₁]; rw [TauCeti.heatCauchyPotential_def]
        exact integral_nonneg fun w ↦ by
          rw [smul_eq_mul]; exact mul_nonneg (TauCeti.heatKernel_pos one_pos w).le (abs_nonneg _)
      have h2 : 0 ≤ V₂ y s := by
        have hp_nn : 0 ≤ p s := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hs.1]))
        dsimp only [V₂]; rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hp_nn]
        exact intervalIntegral.integral_nonneg hp_nn fun r _ ↦ by
          rw [TauCeti.heatCauchyPotential_def]
          exact integral_nonneg fun w ↦ by
            rw [smul_eq_mul]
            exact mul_nonneg (TauCeti.heatKernel_pos one_pos w).le (hh_nonneg r _)
      exact add_nonneg (add_nonneg h1 h2) (hVq_nonneg s ⟨hs.1, hs.2.trans hτ.2.le⟩ y)
    have hV_init : ∀ y, V y t₀ = |q y t₀| := fun y ↦ by
      dsimp only [V, V₁, V₂, V_quad, quadBarrier]; simp [p, e, g₀]
    have hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Icc t₀ τ) := by
      have hV₁_c : Continuous (Function.uncurry V₁) :=
        (TauCeti.continuous_heatCauchyPotential hg₀_cont hg₀_bdd).comp
          (by fun_prop : Continuous fun z : E × ℝ ↦ (p z.2, e z.2 • z.1))
      have hV₂_c : ContinuousOn (Function.uncurry V₂) (Set.univ ×ˢ Set.Icc t₀ τ) := by
        set T_nn : ℝ≥0 := T.toNNReal
        have hT_nn : (T_nn : ℝ) = T := Real.coe_toNNReal T hT_pos.le
        have hhol := TauCeti.holderWith_heatDuhamelPotential (T := T_nn) (M := M_h.toNNReal)
          hh_cont.stronglyMeasurable
          (fun r _ z ↦ by rw [Real.coe_toNNReal _ hMh_nn]; exact hh_bdd r z)
          (fun r _ ↦ hh_holder r) one_pos (by norm_num)
        have hmap_c : ContinuousOn (fun z : E × ℝ ↦
            TauCeti.ParabolicSpaceTime.ofCoords (e z.2 • z.1) (p z.2))
            (Set.univ ×ˢ Set.Icc t₀ τ) :=
          (TauCeti.ParabolicSpaceTime.continuous_ofCoords.comp
            (by fun_prop : Continuous fun z : E × ℝ ↦ (e z.2 • z.1, p z.2))).continuousOn
        have hmem_slab : Set.MapsTo (fun z : E × ℝ ↦
            TauCeti.ParabolicSpaceTime.ofCoords (e z.2 • z.1) (p z.2))
            (Set.univ ×ˢ Set.Icc t₀ τ)
            (TauCeti.ParabolicSpaceTime.slab (E := E) 0 T_nn) := fun z hz ↦ by
          rw [TauCeti.ParabolicSpaceTime.mem_slab, TauCeti.ParabolicSpaceTime.time_ofCoords, hT_nn]
          dsimp only [p, T]
          exact ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hz.2.1])),
            by linarith [Real.exp_le_exp.2 (by linarith [hz.2.2] : -(τ - t₀) ≤ -(z.2 - t₀))]⟩
        refine continuousOn_iff_continuous_domRestrict.2
          (((hhol.continuous one_pos).comp ((continuousOn_iff_continuous_domRestrict.1
            hmap_c).codRestrict fun z ↦ hmem_slab z.2)).congr fun z ↦ by
            simp [Set.MapsTo.restrict, TauCeti.ParabolicSpaceTime.time_ofCoords,
              TauCeti.ParabolicSpaceTime.space_ofCoords, V₂]; rfl)
      have hVq_c : Continuous (Function.uncurry V_quad) := by
        change Continuous fun z : E × ℝ ↦
          C_q * (z.2 - t₀) * Real.exp (-(z.2 - t₀)) * ‖z.1‖ ^ 2 +
            C_q * ((1 + 2 * (n : ℝ)) * (1 - Real.exp (-(z.2 - t₀))) -
              2 * (n : ℝ) * (z.2 - t₀) * Real.exp (-(z.2 - t₀)))
        fun_prop
      exact (hV₁_c.continuousOn.add hV₂_c).add hVq_c.continuousOn
    have hV123_c2 : ∀ s ∈ Set.Ioc t₀ τ,
        ContDiff ℝ 2 (fun y ↦ V₁ y s) ∧ ContDiff ℝ 2 (fun y ↦ V₂ y s) ∧
        ContDiff ℝ 2 (fun y ↦ V_quad y s) := fun s hs ↦ by
      have hp_pos : 0 < p s := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [hs.1]))
      refine ⟨?_, ?_, (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const⟩
      · have hEq : (fun y ↦ V₁ y s) = (TauCeti.heatKernel (p s) ⋆ g₀) ∘ fun y : E ↦ e s • y := by
          funext y; simp [V₁, TauCeti.heatCauchyPotential_eq_convolution g₀ hp_pos]
        rw [hEq]
        exact ((TauCeti.contDiff_heatKernel_convolution hp_pos
          (Filter.Eventually.of_forall hg₀_bdd)).of_le (by simp)).comp
          (contDiff_id.const_smul (e s) : ContDiff ℝ 2 fun y : E ↦ e s • y)
      · exact (TauCeti.contDiff_heatDuhamelPotential_of_holderWith (f := h) (M := M_h)
          hh_cont.stronglyMeasurable
          (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun z ↦ hh_bdd r z)
          (Filter.Eventually.of_forall fun r ↦ hh_holder r) one_pos hp_pos).comp
          (contDiff_id.const_smul (e s) : ContDiff ℝ 2 fun y : E ↦ e s • y)
    have hV_c2 : ∀ s ∈ Set.Ioc t₀ τ, ContDiff ℝ 2 (fun y ↦ V y s) := fun s hs ↦
      ((hV123_c2 s hs).1.add (hV123_c2 s hs).2.1).add (hV123_c2 s hs).2.2
    have hV_pde : ∀ s ∈ Set.Ioc t₀ τ, ∀ y : E,
        HasDerivAt (V y) (ornsteinUhlenbeckDriftOp (fun z ↦ V z s) y +
          Real.exp (-(s - t₀)) * h (p s) (e s • y) +
          C_q * Real.exp (-(s - t₀)) * (‖y‖ ^ 2 + 1)) s := fun s hs y ↦ by
      have hp_pos : 0 < p s := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [hs.1]))
      have hp_lt_Thi : p s < T_hi := by
        dsimp only [p, T_hi]
        linarith [Real.exp_lt_exp.2 (by linarith [hs.2, hτ.2] : -(t₁ - t₀) < -(s - t₀))]
      have hV₁_time : HasDerivAt (V₁ y) (ornsteinUhlenbeckDriftOp (fun z ↦ V₁ z s) y) s := by
        have h1 := hasDerivAt_pullback_heat (U := TauCeti.heatCauchyPotential g₀) (t₀ := t₀)
          (g_val := 0) y
          (by
            simpa only [add_zero] using TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
              (Filter.Eventually.of_forall hg₀_bdd) hp_pos (e s • y))
          (by
            filter_upwards [Ioi_mem_nhds hp_pos] with r hr
            rw [TauCeti.heatCauchyPotential_eq_convolution_fun g₀ hr]
            exact (TauCeti.contDiff_heatKernel_convolution hr
              (Filter.Eventually.of_forall hg₀_bdd)).differentiable (by simp))
          ((continuousOn_fderiv_heatCauchyPotential hg₀_cont hg₀_bdd).continuousAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp_pos, trivial⟩))
        simpa [V₁, p, e] using h1
      have hV₂_time : HasDerivAt (V₂ y) (ornsteinUhlenbeckDriftOp (fun z ↦ V₂ z s) y +
          Real.exp (-(s - t₀)) * h (p s) (e s • y)) s :=
        hasDerivAt_pullback_heat (t₀ := t₀) (g_val := h (p s) (e s • y)) y
          (TauCeti.hasDerivAt_heatDuhamelPotential (T := T_hi) (M := M_h) (H := H) (α := 1)
            hh_cont.stronglyMeasurable
            (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun z ↦ hh_bdd r z)
            (Filter.Eventually.of_forall fun r ↦ hh_holder r) one_pos (by norm_num)
            ⟨hp_pos, hp_lt_Thi⟩ (hh_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
          (by filter_upwards [Ioi_mem_nhds hp_pos] with r hr
              exact (TauCeti.contDiff_heatDuhamelPotential_of_holderWith (f := h) (M := M_h)
                hh_cont.stronglyMeasurable
                (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun z ↦ hh_bdd u z)
                (Filter.Eventually.of_forall fun u ↦ hh_holder u) one_pos hr).differentiable
                (by decide))
          ((TauCeti.continuousOn_fderiv_heatDuhamelPotential hh_cont hh_bdd).continuousAt
            (Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp_pos, trivial⟩)
              (Set.prod_mono Ioi_subset_Ici_self subset_rfl)))
      convert (hV₁_time.add hV₂_time).add (hVq_pde s y) using 1
      obtain ⟨h1, h2, h3⟩ := hV123_c2 s hs
      have hVadd : (fun z ↦ V z s) = (fun x ↦ V₁ x s + V₂ x s) + (fun z ↦ V_quad z s) := rfl
      have hV12 : (fun x ↦ V₁ x s + V₂ x s) = (fun z ↦ V₁ z s) + (fun z ↦ V₂ z s) := rfl
      rw [hVadd, ornsteinUhlenbeckDriftOp_add (h1.add h2).contDiffAt h3.contDiffAt,
        hV12, ornsteinUhlenbeckDriftOp_add h1.contDiffAt h2.contDiffAt]
      ring
    -- Apply maximum principle to `±q`.
    have hsign_le : ∀ (σ_sign : ℝ), |σ_sign| = 1 →
        Real.exp (-(1 + Λ) * (τ - t₀)) * (σ_sign * q y₀ τ) ≤ V y₀ τ := fun σ_sign hσ ↦ by
      set u : E → ℝ → ℝ := fun y s ↦ Real.exp (-(1 + Λ) * (s - t₀)) * (σ_sign * q y s) - V y s
      have hu_le : ∀ s ∈ Set.Icc t₀ τ, ∀ y, u y s ≤ 0 := by
        refine ou_maximum_principle_of_subsol hτ_gt (M := M₀) ?_ ?_ ?_ ?_ ?_ ?_
        · exact ((by fun_prop : Continuous fun z : E × ℝ ↦
            Real.exp (-(1 + Λ) * (z.2 - t₀))).continuousOn.mul
            (continuousOn_const.mul (hq_cont.mono
              (Set.prod_mono subset_rfl (Set.Icc_subset_Icc_right hτ.2.le))))).sub hV_cont
        · intro s hs y
          have hexp_le : Real.exp (-(1 + Λ) * (s - t₀)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [hs.1])
          have hq_le : σ_sign * q y s ≤ M₀ :=
            (le_abs_self _).trans (by
              rw [abs_mul, hσ, one_mul]; exact hq_bdd s ⟨hs.1, hs.2.trans hτ.2.le⟩ y)
          have hprod : Real.exp (-(1 + Λ) * (s - t₀)) * (σ_sign * q y s) ≤ M₀ := by
            by_cases hnn : 0 ≤ σ_sign * q y s
            · exact (mul_le_mul hexp_le hq_le hnn zero_le_one).trans_eq (one_mul M₀)
            · exact le_trans (by nlinarith [Real.exp_pos (-(1 + Λ) * (s - t₀))]) hM₀
          dsimp only [u]; linarith [hV_nn s hs y]
        · intro s hs
          exact (contDiff_const.mul (contDiff_const.mul
            (hq_c2 s ⟨hs.1.le, hs.2.trans hτ.2.le⟩))).sub (hV_c2 s hs)
        · intro y s hs
          exact ((by fun_prop : DifferentiableAt ℝ
            (fun r : ℝ ↦ Real.exp (-(1 + Λ) * (r - t₀))) s).mul
            ((hq_diff y s ⟨hs.1, hs.2.trans hτ.2.le⟩).const_mul σ_sign)).sub
            (hV_pde s hs y).differentiableAt
        · intro y; dsimp only [u]; rw [sub_self, mul_zero, Real.exp_zero, one_mul, hV_init y]
          have : σ_sign * q y t₀ ≤ |q y t₀| :=
            (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul])
          linarith
        · intro s hs y hu_pos
          set Efac := Real.exp (-(1 + Λ) * (s - t₀))
          have hsq_pos : 0 < σ_sign * q y s := by
            have := hV_nn s ⟨hs.1.le, hs.2⟩ y; dsimp only [u] at hu_pos
            nlinarith [Real.exp_pos (-(1 + Λ) * (s - t₀))]
          have hs_Ioc : s ∈ Set.Ioc t₀ t₁ := ⟨hs.1, hs.2.trans hτ.2.le⟩
          have hs_Icc : s ∈ Set.Icc t₀ t₁ := ⟨hs.1.le, hs.2.trans hτ.2.le⟩
          have hE_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 + Λ) * (r - t₀)))
              (-(1 + Λ) * Efac) s := by
            convert (Real.hasDerivAt_exp (-(1 + Λ) * (s - t₀))).comp s
              (((hasDerivAt_id s).sub_const t₀).const_mul (-(1 + Λ))) using 1
            · funext r; simp
            · dsimp only [Efac]; ring
          have hu_d : HasDerivAt (u y)
              (Efac * (σ_sign * deriv (q y) s - (1 + Λ) * (σ_sign * q y s)) -
                (ornsteinUhlenbeckDriftOp (fun z ↦ V z s) y +
                  Real.exp (-(s - t₀)) * h (p s) (e s • y) +
                  C_q * Real.exp (-(s - t₀)) * (‖y‖ ^ 2 + 1))) s := by
            convert (hE_d.mul ((hq_diff y s hs_Ioc).hasDerivAt.const_mul σ_sign)).sub
              (hV_pde s hs y) using 1; ring
          have hu_drift : ornsteinUhlenbeckDriftOp (fun z ↦ u z s) y =
              Efac * (σ_sign * ornsteinUhlenbeckDriftOp (fun z ↦ q z s) y) -
                ornsteinUhlenbeckDriftOp (fun z ↦ V z s) y := by
            have hEq : (fun z ↦ u z s) =
                (fun z ↦ (Efac * σ_sign) * q z s) - fun z ↦ V z s := by
              funext z; simp [u, Efac, mul_assoc]
            rw [hEq, ornsteinUhlenbeckDriftOp_sub
              (contDiff_const.mul (hq_c2 s hs_Icc)).contDiffAt (hV_c2 s hs).contDiffAt,
              ornsteinUhlenbeckDriftOp_const_mul]
            ring
          rw [hu_d.deriv, hu_drift, hq_pde s hs_Ioc y, ornsteinUhlenbeckShiftOp_apply]
          have hα_term : (α y s - Λ) * (σ_sign * q y s) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hα s hs_Ioc y)) hsq_pos.le
          have hN_term : σ_sign * N y s ≤ F y s + C_q * (‖y‖ ^ 2 + 1) :=
            (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hN s hs_Ioc y)
          have hh_bound : Efac * F y s ≤ Real.exp (-(s - t₀)) * h (p s) (e s • y) := by
            have hps_mem : p s ∈ Set.Icc 0 T_hi :=
              ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hs.1])),
                by dsimp only [p, T_hi]
                   linarith [Real.exp_le_exp.2 (by linarith [hs_Icc.2] : -(t₁ - t₀) ≤ -(s - t₀))]⟩
            have h1 := hh_ge (p s) hps_mem (e s • y)
            rw [hf₀_pullback s hs_Icc y] at h1
            have hexp_eq : Efac = Real.exp (-(s - t₀)) * Real.exp (-Λ * (s - t₀)) := by
              dsimp only [Efac]; rw [← Real.exp_add]; congr 1; ring
            rw [hexp_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          have hCq_bound : Efac * (C_q * (‖y‖ ^ 2 + 1)) ≤
              C_q * Real.exp (-(s - t₀)) * (‖y‖ ^ 2 + 1) := by
            have hexp_le : Efac ≤ Real.exp (-(s - t₀)) :=
              Real.exp_le_exp.2 (by nlinarith [hs.1])
            calc Efac * (C_q * (‖y‖ ^ 2 + 1))
                ≤ Real.exp (-(s - t₀)) * (C_q * (‖y‖ ^ 2 + 1)) :=
                  mul_le_mul_of_nonneg_right hexp_le (by positivity)
              _ = C_q * Real.exp (-(s - t₀)) * (‖y‖ ^ 2 + 1) := by ring
          have hcomb : Efac * (σ_sign * (ornsteinUhlenbeckDriftOp (fun z ↦ q z s) y + q y s +
              α y s * q y s + N y s) - (1 + Λ) * (σ_sign * q y s)) =
              Efac * (σ_sign * ornsteinUhlenbeckDriftOp (fun z ↦ q z s) y) +
                Efac * ((α y s - Λ) * (σ_sign * q y s)) + Efac * (σ_sign * N y s) := by ring
          rw [hcomb]; nlinarith [Real.exp_pos (-(1 + Λ) * (s - t₀))]
      have := hu_le τ (right_mem_Icc.2 hτ_gt.le) y₀; dsimp only [u] at this; linarith
    have habs_le : Real.exp (-(1 + Λ) * (τ - t₀)) * |q y₀ τ| ≤ V y₀ τ := by
      have hp1 : Real.exp (-(1 + Λ) * (τ - t₀)) * q y₀ τ ≤ V y₀ τ := by
        simpa using hsign_le 1 (by norm_num)
      have hn1 : -(Real.exp (-(1 + Λ) * (τ - t₀)) * q y₀ τ) ≤ V y₀ τ := by
        simpa [mul_neg, neg_mul] using hsign_le (-1) (by norm_num)
      have h2 := abs_le.2 ⟨by linarith, hp1⟩
      rwa [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
    -- Split `V₂ y₀ τ` linearly.
    have hV₂_split : V₂ y₀ τ =
        (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r + η) (e τ • y₀)) +
        δ * T +
        M_F * (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (radialSigmoidCutoff R)
          (T - r) (e τ • y₀)) := by
      have hχ_c := (lipschitzWith_radialSigmoidCutoff (n := n) R).continuous
      change TauCeti.heatDuhamelPotential h T (e τ • y₀) = _
      rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hT_pos.le]
      have hint1 : IntervalIntegrable
          (fun r ↦ TauCeti.heatCauchyPotential (f₀ r) (T - r + η) (e τ • y₀)) volume 0 T :=
        (continuous_heatCauchyPotential_family hf₀_cont hf₀_nonneg hf₀_bdd continuous_id
          ((continuous_const.sub continuous_id).add continuous_const)
          continuous_const).intervalIntegrable 0 T
      have hint3 : IntervalIntegrable
          (fun r ↦ TauCeti.heatCauchyPotential (radialSigmoidCutoff R) (T - r) (e τ • y₀))
          volume 0 T :=
        ((TauCeti.continuous_heatCauchyPotential hχ_c (fun z ↦ by
            rw [Real.norm_of_nonneg (radialSigmoidCutoff_nonneg R z)]
            exact radialSigmoidCutoff_le_two R z)).comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)).intervalIntegrable 0 T
      have hcongr : ∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (h r) (T - r) (e τ • y₀) =
          ∫ r in (0 : ℝ)..T, (TauCeti.heatCauchyPotential (f₀ r) (T - r + η) (e τ • y₀) +
            δ + M_F * TauCeti.heatCauchyPotential (radialSigmoidCutoff R) (T - r) (e τ • y₀)) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hT_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hTr : 0 < T - r := sub_pos.2 hr.2
        have hfr_c : Continuous (f₀ r) := hf₀_cont.comp (continuous_const.prodMk continuous_id)
        have hfr_b : ∀ z, ‖f₀ r z‖ ≤ M_F := fun z ↦ by
          rw [Real.norm_of_nonneg (hf₀_nonneg r z)]; exact hf₀_bdd r z
        have hint_a := integrable_heatKernel_one_mul_bdd (M := M_F)
          (φ := TauCeti.heatCauchyPotential (f₀ r) η)
          ((TauCeti.continuous_heatCauchyPotential hfr_c hfr_b).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (fun z ↦ TauCeti.norm_heatCauchyPotential_le hfr_b η z) (e τ • y₀) (Real.sqrt (T - r))
        have hint_b : Integrable (fun w : E ↦ TauCeti.heatKernel 1 w * δ) :=
          (TauCeti.integrable_heatKernel (E := E) one_pos).mul_const δ
        have hint_c := integrable_heatKernel_one_mul_bdd (M := 2 * M_F)
          (φ := fun z ↦ M_F * radialSigmoidCutoff R z)
          (continuous_const.mul hχ_c).aestronglyMeasurable
          (fun z ↦ by
            rw [abs_mul, abs_of_nonneg hMF, abs_of_nonneg (radialSigmoidCutoff_nonneg R z)]
            nlinarith [radialSigmoidCutoff_le_two R z]) (e τ • y₀) (Real.sqrt (T - r))
        rw [TauCeti.heatCauchyPotential_def]; simp only [smul_eq_mul, h]
        have hrew : (fun w : E ↦ TauCeti.heatKernel 1 w *
            (TauCeti.heatCauchyPotential (f₀ r) η (e τ • y₀ - Real.sqrt (T - r) • w) + δ +
              M_F * radialSigmoidCutoff R (e τ • y₀ - Real.sqrt (T - r) • w))) =
            fun w ↦ (TauCeti.heatKernel 1 w *
              TauCeti.heatCauchyPotential (f₀ r) η (e τ • y₀ - Real.sqrt (T - r) • w) +
              TauCeti.heatKernel 1 w * δ) + TauCeti.heatKernel 1 w *
                (M_F * radialSigmoidCutoff R (e τ • y₀ - Real.sqrt (T - r) • w)) := by
          funext w; ring
        have hint_ab : Integrable (fun w : E ↦ TauCeti.heatKernel 1 w *
            TauCeti.heatCauchyPotential (f₀ r) η (e τ • y₀ - Real.sqrt (T - r) • w) +
            TauCeti.heatKernel 1 w * δ) := hint_a.add hint_b
        rw [hrew, integral_add hint_ab hint_c, integral_add hint_a hint_b,
          integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]
        have hc1 : ∫ w : E, TauCeti.heatKernel 1 w *
            TauCeti.heatCauchyPotential (f₀ r) η (e τ • y₀ - Real.sqrt (T - r) • w) =
            TauCeti.heatCauchyPotential (f₀ r) (T - r + η) (e τ • y₀) := by
          rw [← heatCauchyPotential_comp_heatCauchyPotential hη_pos hTr hfr_c hfr_b,
            TauCeti.heatCauchyPotential_def]; simp only [smul_eq_mul]; rfl
        have hc3 : ∫ w : E, TauCeti.heatKernel 1 w *
            (M_F * radialSigmoidCutoff R (e τ • y₀ - Real.sqrt (T - r) • w)) =
            M_F * TauCeti.heatCauchyPotential (radialSigmoidCutoff R) (T - r) (e τ • y₀) := by
          rw [TauCeti.heatCauchyPotential_def, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
            simp only [smul_eq_mul]; ring)
        rw [hc1, hc3]
      rw [hcongr, intervalIntegral.integral_add (hint1.add intervalIntegrable_const)
        (hint3.const_mul M_F), intervalIntegral.integral_add hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T δ,
        intervalIntegral.integral_const_mul]
    have hVeq : V y₀ τ = TauCeti.heatCauchyPotential g₀ T (e τ • y₀) +
        (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r + η) (e τ • y₀)) +
        δ * T + M_F * (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (radialSigmoidCutoff R)
          (T - r) (e τ • y₀)) + V_quad y₀ τ := by
      dsimp only [V, V₁]; rw [hV₂_split]; ring
    linarith
  -- Step 1 of limit passage: let `δ → 0⁺` (and hence `η → 0⁺`) at fixed `R > 0`.
  have hcomp_R : ∀ R > 0, Real.exp (-(1 + Λ) * (τ - t₀)) * |q y₀ τ| ≤
      TauCeti.heatCauchyPotential g₀ T (e τ • y₀) +
      (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀)) +
      M_F * (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (radialSigmoidCutoff R)
        (T - r) (e τ • y₀)) + V_quad y₀ τ := by
    intro R hR
    choose ηseq hη_pos hη_le hbound using fun k : ℕ ↦
      hcomp_δR (1 / ((k : ℝ) + 1)) (by positivity) R hR
    have hδ_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hη_zero : Tendsto ηseq atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hη_pos k).le) hη_le hδ_zero
    have hint_lim : Tendsto (fun k : ℕ ↦
        ∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r + ηseq k) (e τ • y₀))
        atTop (𝓝 (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ M_F) (Filter.Eventually.of_forall fun k ↦
          (continuous_heatCauchyPotential_family hf₀_cont hf₀_nonneg hf₀_bdd continuous_id
            ((continuous_const.sub continuous_id).add continuous_const)
            continuous_const).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun r _ ↦
          TauCeti.norm_heatCauchyPotential_le
            (fun z ↦ by rw [Real.norm_of_nonneg (hf₀_nonneg r z)]; exact hf₀_bdd r z) _ _)
        intervalIntegrable_const (Filter.Eventually.of_forall fun r _ ↦ ?_)
      have hfr_b : ∀ z, ‖f₀ r z‖ ≤ M_F := fun z ↦ by
        rw [Real.norm_of_nonneg (hf₀_nonneg r z)]; exact hf₀_bdd r z
      have hc := (TauCeti.continuous_heatCauchyPotential
        (hf₀_cont.comp (continuous_const.prodMk continuous_id)) hfr_b).continuousAt
        (x := (T - r, e τ • y₀))
      have harg1 : Tendsto (fun k : ℕ ↦ T - r + ηseq k) atTop (𝓝 (T - r)) := by
        simpa using tendsto_const_nhds.add hη_zero
      exact hc.tendsto.comp (harg1.prodMk_nhds tendsto_const_nhds)
    have hrhs_lim := ((((tendsto_const_nhds (x := TauCeti.heatCauchyPotential g₀ T (e τ • y₀))).add
      hint_lim).add (hδ_zero.mul_const T)).add
      (tendsto_const_nhds (x := M_F * (∫ r in (0 : ℝ)..T,
        TauCeti.heatCauchyPotential (radialSigmoidCutoff R) (T - r) (e τ • y₀))))).add
      (tendsto_const_nhds (x := V_quad y₀ τ))
    exact ge_of_tendsto (by simpa only [zero_mul, add_zero] using hrhs_lim)
      (Filter.Eventually.of_forall hbound)
  -- Step 2 of limit passage: let `R → +∞`.
  have htail_R := tendsto_integral_heatCauchyPotential_radialSigmoidCutoff T (e τ • y₀)
  have hcomp_clean : Real.exp (-(1 + Λ) * (τ - t₀)) * |q y₀ τ| ≤
      TauCeti.heatCauchyPotential g₀ T (e τ • y₀) +
      (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀)) +
      V_quad y₀ τ := by
    have hlim := ((tendsto_const_nhds (x := TauCeti.heatCauchyPotential g₀ T (e τ • y₀) +
      (∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀)))).add
      (htail_R.const_mul M_F)).add (tendsto_const_nhds (x := V_quad y₀ τ))
    refine ge_of_tendsto (by simpa only [mul_zero, add_zero] using hlim) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    exact hcomp_R R (by positivity)
  -- Step 3: Change variables `r = 1 - e^{-(u - t₀)}` in the Duhamel integral.
  have hsub_int : ∫ r in (0 : ℝ)..T, TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀) =
      ∫ u in t₀..τ, Real.exp (-(1 + Λ) * (u - t₀)) *
        ouDriftSemigroup (τ - u) (fun z ↦ F z u) y₀ := by
    have hp_cont_f : ContinuousOn (fun r ↦
        TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀)) (p '' Set.uIcc t₀ τ) :=
      (continuous_heatCauchyPotential_family hf₀_cont hf₀_nonneg hf₀_bdd continuous_id
        (continuous_const.sub continuous_id) continuous_const).continuousOn
    have hp_d : ∀ u ∈ Set.uIcc t₀ τ, HasDerivAt p (Real.exp (-(u - t₀))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (-(σ - t₀))) (-Real.exp (-(u - t₀))) u := by
        convert (Real.hasDerivAt_exp (-(u - t₀))).comp u (((hasDerivAt_id u).sub_const t₀).neg)
          using 1
        · funext σ; simp
        · ring
      convert (hasDerivAt_const u (1 : ℝ)).sub h1 using 1; ring
    have hcov := intervalIntegral.integral_comp_mul_deriv' (a := t₀) (b := τ) (f := p)
      (f' := fun u ↦ Real.exp (-(u - t₀)))
      (g := fun r ↦ TauCeti.heatCauchyPotential (f₀ r) (T - r) (e τ • y₀))
      hp_d (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u - t₀))).continuousOn hp_cont_f
    rw [show p t₀ = 0 by simp [p], show p τ = T from rfl] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hτ_gt.le] at hu
    have hpu_mem : p u ∈ Set.Icc 0 T_hi :=
      ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hu.1])),
        by dsimp only [p, T_hi]
           linarith [Real.exp_le_exp.2 (by linarith [hu.2, hτ.2] : -(t₁ - t₀) ≤ -(u - t₀))]⟩
    have h1 : 1 - rc (p u) = Real.exp (-(u - t₀)) := by
      rw [hrc_eq (p u) hpu_mem]; dsimp only [p]; ring
    have h2 : sof (p u) = u := by dsimp only [sof]; rw [h1, Real.log_exp]; ring
    have h3 : (1 - rc (p u)) ^ Λ = Real.exp (-Λ * (u - t₀)) := by
      rw [h1, ← Real.exp_mul]; congr 1; ring
    have hTr : T - p u = Real.exp (-(u - t₀)) * (1 - Real.exp (-(τ - u))) := by
      dsimp only [T, p]
      have : Real.exp (-(u - t₀)) * Real.exp (-(τ - u)) = Real.exp (-(τ - t₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsqrt : Real.sqrt (T - p u) =
        Real.exp (-(u - t₀) / 2) * Real.sqrt (1 - Real.exp (-(τ - u))) := by
      rw [hTr, Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
    have hscale : (1 - rc (p u)) ^ (-(1 / 2 : ℝ)) = Real.exp ((u - t₀) / 2) := by
      rw [h1, ← Real.exp_mul]; congr 1; ring
    dsimp only [Function.comp_apply]
    rw [mul_comm, TauCeti.heatCauchyPotential_def, ouDriftSemigroup_def, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [smul_eq_mul, f₀, h2, h3, hscale, hsqrt]
    have harg : Real.exp ((u - t₀) / 2) •
        (e τ • y₀ - (Real.exp (-(u - t₀) / 2) * Real.sqrt (1 - Real.exp (-(τ - u)))) • w) =
        Real.exp (-(τ - u) / 2) • y₀ - Real.sqrt (1 - Real.exp (-(τ - u))) • w := by
      rw [smul_sub, smul_smul, smul_smul]; dsimp only [e]
      rw [← Real.exp_add, show (u - t₀) / 2 + -(τ - t₀) / 2 = -(τ - u) / 2 by ring,
        ← mul_assoc, ← Real.exp_add, show (u - t₀) / 2 + -(u - t₀) / 2 = 0 by ring,
        Real.exp_zero, one_mul]
    rw [harg]
    have hexp_mul : Real.exp (-(u - t₀)) * Real.exp (-Λ * (u - t₀)) =
        Real.exp (-(1 + Λ) * (u - t₀)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_mul]; ring
  -- Step 4: Multiply through by `e^{(1 + Λ)(τ - t₀)}` and simplify `V_quad`.
  have hmul_le := mul_le_mul_of_nonneg_left hcomp_clean (Real.exp_pos ((1 + Λ) * (τ - t₀))).le
  have hlhs : Real.exp ((1 + Λ) * (τ - t₀)) * (Real.exp (-(1 + Λ) * (τ - t₀)) * |q y₀ τ|) =
      |q y₀ τ| := by
    rw [← mul_assoc, ← Real.exp_add,
      show (1 + Λ) * (τ - t₀) + -(1 + Λ) * (τ - t₀) = 0 by ring, Real.exp_zero, one_mul]
  rw [hlhs, hsub_int, mul_add, mul_add, ← intervalIntegral.integral_const_mul] at hmul_le
  have hint_eq : (∫ u in t₀..τ, Real.exp ((1 + Λ) * (τ - t₀)) *
      (Real.exp (-(1 + Λ) * (u - t₀)) * ouDriftSemigroup (τ - u) (fun z ↦ F z u) y₀)) =
      ∫ u in t₀..τ, Real.exp ((1 + Λ) * (τ - u)) *
        ouDriftSemigroup (τ - u) (fun z ↦ F z u) y₀ :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hVq_bound := quadBarrier_exp_le (Λ := Λ) hCq hτ_gt.le y₀
  rw [hint_eq] at hmul_le
  have hcauchy_eq : TauCeti.heatCauchyPotential g₀ T (e τ • y₀) =
      ouDriftSemigroup (τ - t₀) (fun z ↦ |q z t₀|) y₀ := rfl
  rw [hcauchy_eq] at hmul_le; linarith

end PaperLib.OrnsteinUhlenbeck
