/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Parabolic Hopf Boundary-Point Lemma and Strong Maximum Principle

In Lean with standard axioms, this module develops the interior positivity propagation and
boundary-point derivative estimates for classical parabolic supersolutions of `∂ₜv - Δv ≥ 0`
(and the zeroth-order variant `∂ₜv - Δv + c v ≥ 0`) on Euclidean domains `EuclideanSpace ℝ (Fin n)`.

Starting from the weak parabolic maximum principle
(`TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary`), we construct explicit Gaussian barriers
on balls and expanding annuli to prove the parabolic strong maximum principle on arbitrary open
connected sets and the parabolic Hopf boundary-point lemma on balls.

## Main declarations

* `ParabolicPDE.parabolic_pos_ball_of_init_pos`: forward ball positivity barrier for a parabolic
  supersolution that is strictly positive at initial time and nonnegative on the lateral sphere.
* `ParabolicPDE.parabolic_pos_annulus_step`: expanding-annulus parabolic positivity step from an
  inner sphere over `[a, b]` to the annulus at time `b`.
* `ParabolicPDE.parabolic_pos_of_nonneg_of_super_heat`: parabolic strong maximum principle on an
  open connected set `Ω` for `∂ₜv - Δv ≥ 0`.
* `ParabolicPDE.parabolic_pos_of_nonneg_of_super_heat_add_mul`: parabolic strong maximum principle
  on `Ω` for `∂ₜv - Δv + c v ≥ 0`.
* `ParabolicPDE.parabolic_hopf_ball_boundary_neg`: parabolic Hopf boundary-point lemma on a ball for
  `∂ₜv - Δv ≥ 0`, giving strictly negative outward normal derivative at a boundary zero.
* `ParabolicPDE.parabolic_hopf_ball_boundary_neg_add_mul`: parabolic Hopf boundary-point lemma on a
  ball for `∂ₜv - Δv + c v ≥ 0`.
* `ParabolicPDE.parabolic_pos_quadratic_heat_ball_witness`,
  `ParabolicPDE.parabolic_hopf_damped_quadratic_witness`,
  `ParabolicPDE.parabolic_pos_disconnected_counterexample`: base-case and connectedness-sharpness
  witnesses on `ℝ²` and `ℝ¹`.

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.3.3 and Section 7.1.4
  (strong maximum principle for the heat equation and parabolic Hopf lemma).
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Chapter 2 (Nirenberg-type
  expanding-ball barrier and parabolic boundary-point lemma).
-/

public section

noncomputable section

namespace ParabolicPDE

open Filter InnerProductSpace Laplacian Metric Set TauCeti Topology

section Barriers

/-- Laplacian of the shifted Gaussian `y ↦ exp (-k * ‖y - x₀‖ ^ 2)` on `ℝⁿ`. -/
private lemma laplacian_exp_neg_mul_norm_sub_sq {n : ℕ} (k : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ Real.exp (-k * ‖y - x₀‖ ^ 2)) x =
      (4 * k ^ 2 * ‖x - x₀‖ ^ 2 - 2 * k * (n : ℝ)) * Real.exp (-k * ‖x - x₀‖ ^ 2) := by
  let ρ : ℝ → ℝ := fun s ↦ Real.exp (-k * s)
  have hρ : ContDiff ℝ 2 ρ := (contDiff_const.mul contDiff_id).exp
  have hd1 : ∀ s, deriv ρ s = -k * Real.exp (-k * s) := fun s ↦ by
    have h : HasDerivAt ρ (-k * Real.exp (-k * s)) s := by
      simpa [ρ, mul_comm] using ((hasDerivAt_id s).const_mul (-k)).exp
    exact h.deriv
  have hd2 : ∀ s, deriv (deriv ρ) s = k ^ 2 * Real.exp (-k * s) := fun s ↦ by
    rw [funext hd1]
    have h : HasDerivAt (fun r ↦ -k * Real.exp (-k * r)) (-k * (-k * Real.exp (-k * s))) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-k)).exp.const_mul (-k)
    simpa [pow_two, mul_assoc] using h.deriv
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-k * ‖y - x₀‖ ^ 2)) =
      fun y ↦ (fun z ↦ ρ (‖z‖ ^ 2)) (y + -x₀) :=
    funext fun y ↦ by simp [ρ, sub_eq_add_neg]
  have htrans : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-k * ‖y - x₀‖ ^ 2)) x =
      Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2)) (x + -x₀) := by
    rw [hfun]
    exact congrFun (laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2))
      (-x₀)) x
  rw [htrans, hρ.laplacian_comp_norm_sq, hd1, hd2, finrank_euclideanSpace_fin, ← sub_eq_add_neg]
  ring

/-- Exponential rescaling `w(x, t) = exp (c * t) * v x t` turns `0 ≤ ∂ₜv - Δv + c * v` into
`0 ≤ ∂ₜw - Δw`. -/
private lemma exp_mul_super_heat_of_add_mul {n : ℕ} {c : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hcd : ContDiffAt ℝ 2 (fun y ↦ v y t) x) (hdiff : DifferentiableAt ℝ (v x) t)
    (hpde : 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x + c * v x t) :
    0 ≤ deriv (fun s ↦ Real.exp (c * s) * v x s) t -
      Δ (fun y ↦ Real.exp (c * t) * v y t) x := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
  have hdt : deriv (fun s ↦ Real.exp (c * s) * v x s) t =
      c * Real.exp (c * t) * v x t + Real.exp (c * t) * deriv (v x) t :=
    (hexp.fun_mul hdiff.hasDerivAt).deriv
  have hΔ : Δ (fun y ↦ Real.exp (c * t) * v y t) x =
      Real.exp (c * t) * Δ (fun y ↦ v y t) x := by
    rw [show (fun y ↦ Real.exp (c * t) * v y t) = (Real.exp (c * t)) • fun y ↦ v y t from rfl,
      laplacian_smul _ hcd, smul_eq_mul]
  rw [hdt, hΔ]
  nlinarith [Real.exp_pos (c * t)]

/-- Parameter selection for the forward ball positivity barrier. -/
private lemma exists_parabolic_ball_params {r : ℝ} (n : ℕ) (hr : 0 < r) :
    ∃ k δ μ : ℝ, 0 < k ∧ 0 < δ ∧ 0 < μ ∧
      k * r ^ 2 = 2 * (n : ℝ) + 1 ∧
      δ = Real.exp (-k * r ^ 2 / 4) - Real.exp (-k * r ^ 2) ∧
      2 * k * (n : ℝ) ≤ μ * δ := by
  let k : ℝ := (2 * (n : ℝ) + 1) / r ^ 2
  have hkr : k * r ^ 2 = 2 * (n : ℝ) + 1 := div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'
  have hkr_pos : 0 < k * r ^ 2 := by positivity
  let δ : ℝ := Real.exp (-k * r ^ 2 / 4) - Real.exp (-k * r ^ 2)
  have hδ : 0 < δ := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨k, δ, 2 * k * (n : ℝ) / δ + 1, by positivity, hδ, by positivity, hkr, rfl, ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
  linarith

/-- Forward ball comparison barrier against `c₀ * exp (-μ t) * (exp (-k ‖x - x₀‖²) - exp (-k r²))`.
-/
private lemma parabolic_ball_barrier_le {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {r τ c₀ k δ μ : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀) (hk : 0 < k) (hμ : 0 < μ)
    (hkr : k * r ^ 2 = 2 * (n : ℝ) + 1)
    (hδ : δ = Real.exp (-k * r ^ 2 / 4) - Real.exp (-k * r ^ 2))
    (hμδ : 2 * k * (n : ℝ) ≤ μ * δ) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (closedBall x₀ r ×ˢ Icc 0 τ))
    (hcd : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc 0 τ, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hdiff : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc 0 τ, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc 0 τ, 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x)
    (hsph : ∀ x ∈ sphere x₀ r, ∀ t ∈ Icc 0 τ, 0 ≤ v x t)
    (hinit : ∀ x ∈ closedBall x₀ r, c₀ ≤ v x 0) :
    ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc 0 τ,
      c₀ * Real.exp (-μ * t) * (Real.exp (-k * ‖x - x₀‖ ^ 2) - Real.exp (-k * r ^ 2)) ≤ v x t := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Real.exp (-k * ‖x - x₀‖ ^ 2) - Real.exp (-k * r ^ 2)
  let φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ c₀ * Real.exp (-μ * t) * ψ x
  have hgauss : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-k * ‖y - x₀‖ ^ 2)) :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).of_le le_top
  have hψ_cd : ContDiff ℝ 2 ψ := hgauss.sub contDiff_const
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ φ t x - v x t
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ closedBall x₀ r) := by
    have hφ_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ p.1 p.2 := by
      dsimp only [φ, ψ]; fun_prop
    exact hφ_cont.continuousOn.sub
      (hcont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩)
  have hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ ⦃x⦄, x ∈ interior (closedBall x₀ r) →
      ContDiffAt ℝ 2 (u t) x := fun t ht x hx ↦ by
    rw [interior_closedBall x₀ hr.ne'] at hx
    exact (contDiffAt_const.mul hψ_cd.contDiffAt).sub (hcd x hx t (Ioo_subset_Ioc_self ht))
  have hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ ⦃x⦄, x ∈ interior (closedBall x₀ r) →
      DifferentiableAt ℝ (fun s ↦ u s x) t := fun t ht x hx ↦ by
    rw [interior_closedBall x₀ hr.ne'] at hx
    exact (by dsimp only [φ]; fun_prop : DifferentiableAt ℝ (fun s ↦ φ s x) t).sub
      (hdiff x hx t (Ioo_subset_Ioc_self ht))
  have hu_sub : ∀ ⦃t⦄, t ∈ Ioo 0 τ → ∀ ⦃x⦄, x ∈ interior (closedBall x₀ r) →
      deriv (fun s ↦ u s x) t ≤ Δ (u t) x := by
    intro t ht x hx
    rw [interior_closedBall x₀ hr.ne'] at hx
    have hφ_dt : HasDerivAt (fun s ↦ φ s x) (-μ * φ t x) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
      exact ((hexp.const_mul c₀).mul_const (ψ x)).congr_deriv (by dsimp only [φ]; ring)
    have hφ_Δ : Δ (φ t) x = c₀ * Real.exp (-μ * t) *
        ((4 * k ^ 2 * ‖x - x₀‖ ^ 2 - 2 * k * (n : ℝ)) * Real.exp (-k * ‖x - x₀‖ ^ 2)) := by
      have hfun : φ t = (c₀ * Real.exp (-μ * t)) • ψ :=
        funext fun y ↦ by simp [φ, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hψ_sub : Δ ψ x =
          (4 * k ^ 2 * ‖x - x₀‖ ^ 2 - 2 * k * (n : ℝ)) * Real.exp (-k * ‖x - x₀‖ ^ 2) := by
        rw [show ψ = (fun y ↦ Real.exp (-k * ‖y - x₀‖ ^ 2)) - fun _ ↦ Real.exp (-k * r ^ 2)
            from rfl,
          hgauss.contDiffAt.laplacian_sub contDiffAt_const, laplacian_const, Pi.zero_apply,
          sub_zero, laplacian_exp_neg_mul_norm_sub_sq]
      rw [hfun, laplacian_smul _ hψ_cd.contDiffAt, hψ_sub, smul_eq_mul]
    have hφ_ineq : deriv (fun s ↦ φ s x) t - Δ (φ t) x ≤ 0 := by
      rw [hφ_dt.deriv, hφ_Δ]
      have hdist : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
      have hψ_nonneg : 0 ≤ ψ x := sub_nonneg.mpr <| Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2) (by linarith)
      have hcore : -μ * ψ x +
          (2 * k * (n : ℝ) - 4 * k ^ 2 * ‖x - x₀‖ ^ 2) * Real.exp (-k * ‖x - x₀‖ ^ 2) ≤ 0 := by
        rcases le_or_gt (r / 2) ‖x - x₀‖ with hfar | hnear
        · have hk_sq : 2 * k * (n : ℝ) ≤ 4 * k ^ 2 * ‖x - x₀‖ ^ 2 := by
            have h1 : r ^ 2 / 4 ≤ ‖x - x₀‖ ^ 2 := by nlinarith
            nlinarith [sq_nonneg k]
          have hterm2 : (2 * k * (n : ℝ) - 4 * k ^ 2 * ‖x - x₀‖ ^ 2) *
              Real.exp (-k * ‖x - x₀‖ ^ 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
          nlinarith
        · have hψ_ge : δ ≤ ψ x := by
            have hsq : ‖x - x₀‖ ^ 2 ≤ r ^ 2 / 4 := by nlinarith [norm_nonneg (x - x₀)]
            have h2 : Real.exp (-k * r ^ 2 / 4) ≤ Real.exp (-k * ‖x - x₀‖ ^ 2) :=
              Real.exp_le_exp.mpr (by nlinarith [hk])
            dsimp only [ψ]; linarith
          have hexp_le : Real.exp (-k * ‖x - x₀‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
          have hterm2 : (2 * k * (n : ℝ) - 4 * k ^ 2 * ‖x - x₀‖ ^ 2) *
              Real.exp (-k * ‖x - x₀‖ ^ 2) ≤ 2 * k * (n : ℝ) := by
            have hkn : 0 ≤ 2 * k * (n : ℝ) := by positivity
            have h4 : 0 ≤ 4 * k ^ 2 * ‖x - x₀‖ ^ 2 := by positivity
            calc (2 * k * (n : ℝ) - 4 * k ^ 2 * ‖x - x₀‖ ^ 2) * Real.exp (-k * ‖x - x₀‖ ^ 2)
                ≤ (2 * k * (n : ℝ)) * Real.exp (-k * ‖x - x₀‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              _ ≤ (2 * k * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp_le hkn
              _ = 2 * k * (n : ℝ) := mul_one _
          nlinarith [mul_le_mul_of_nonneg_left hψ_ge hμ.le]
      calc -μ * φ t x - c₀ * Real.exp (-μ * t) *
              ((4 * k ^ 2 * ‖x - x₀‖ ^ 2 - 2 * k * (n : ℝ)) * Real.exp (-k * ‖x - x₀‖ ^ 2))
          = (c₀ * Real.exp (-μ * t)) * (-μ * ψ x + (2 * k * (n : ℝ) - 4 * k ^ 2 * ‖x - x₀‖ ^ 2) *
              Real.exp (-k * ‖x - x₀‖ ^ 2)) := by dsimp only [φ]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcore
    have hΔu : Δ (u t) x = Δ (φ t) x - Δ (fun y ↦ v y t) x :=
      (contDiffAt_const.mul hψ_cd.contDiffAt).laplacian_sub (hcd x hx t (Ioo_subset_Ioc_self ht))
    have hdu : deriv (fun s ↦ u s x) t = deriv (fun s ↦ φ s x) t - deriv (v x) t :=
      deriv_fun_sub hφ_dt.differentiableAt (hdiff x hx t (Ioo_subset_Ioc_self ht))
    linarith [hpde x hx t (Ioo_subset_Ioc_self ht)]
  have hu_init : ∀ ⦃x⦄, x ∈ closedBall x₀ r → u 0 x ≤ 0 := fun x hx ↦ by
    have hexp_le : Real.exp (-k * ‖x - x₀‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hψ_le : ψ x ≤ 1 := by dsimp only [ψ]; linarith [Real.exp_pos (-k * r ^ 2)]
    have hφ_le : φ 0 x ≤ c₀ := by
      dsimp only [φ]; rw [mul_zero, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right hc₀.le hψ_le
    dsimp only [u]; linarith [hinit x hx]
  have hu_lat : ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ ⦃x⦄, x ∈ frontier (closedBall x₀ r) → u t x ≤ 0 :=
    fun t ht x hx ↦ by
      have hxs : x ∈ sphere x₀ r := frontier_closedBall_subset_sphere hx
      have hψ0 : ψ x = 0 := by dsimp only [ψ]; rw [mem_sphere_iff_norm.mp hxs, sub_self]
      dsimp only [u, φ]; rw [hψ0, mul_zero, zero_sub, neg_nonpos]
      exact hsph x hxs t ht
  have hle := le_of_deriv_le_laplacian_le_parabolicBoundary (isCompact_closedBall x₀ r)
    hu_cont hu_cd hu_diff hu_sub hu_init hu_lat
  intro x hx t ht
  have hres := hle ht hx
  dsimp only [u, φ, ψ] at hres
  linarith

/-- **Ball forward positivity barrier.** If `v` is continuous on `closedBall x₀ r ×ˢ Icc 0 τ`, is
a classical supersolution `0 ≤ ∂ₜv - Δv` on `ball x₀ r ×ˢ Ioc 0 τ`, is nonnegative on the lateral
boundary `sphere x₀ r ×ˢ Icc 0 τ`, and is strictly positive on the initial slice `closedBall x₀ r`
at `t = 0`, then `0 < v x t` throughout `ball x₀ r ×ˢ Icc 0 τ`. -/
theorem parabolic_pos_ball_of_init_pos {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (closedBall x₀ r ×ˢ Icc 0 τ))
    (hcd : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc 0 τ, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hdiff : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc 0 τ, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ ball x₀ r, ∀ t ∈ Ioc 0 τ, 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x)
    (hsph : ∀ x ∈ sphere x₀ r, ∀ t ∈ Icc 0 τ, 0 ≤ v x t)
    (hinit : ∀ x ∈ closedBall x₀ r, 0 < v x 0) :
    ∀ x ∈ ball x₀ r, ∀ t ∈ Icc 0 τ, 0 < v x t := by
  have hv0_cont : ContinuousOn (fun x ↦ v x 0) (closedBall x₀ r) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, left_mem_Icc.mpr hτ.le⟩
  obtain ⟨z, hz, hzmin⟩ :=
    (isCompact_closedBall x₀ r).exists_isMinOn (nonempty_closedBall.mpr hr.le) hv0_cont
  obtain ⟨k, δ, μ, hk, -, hμ, hkr, hδ, hμδ⟩ := exists_parabolic_ball_params n hr
  have hbar := parabolic_ball_barrier_le hr (hinit z hz) hk hμ hkr hδ hμδ
    hcont hcd hdiff hpde hsph (fun x hx ↦ hzmin hx)
  intro x hx t ht
  have hdist : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
  have hψ_pos : 0 < Real.exp (-k * ‖x - x₀‖ ^ 2) - Real.exp (-k * r ^ 2) := by
    refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
    exact mul_lt_mul_of_neg_left
      (sq_lt_sq' (by linarith [norm_nonneg (x - x₀)]) hdist) (by linarith)
  exact (mul_pos (mul_pos (hinit z hz) (Real.exp_pos _)) hψ_pos).trans_le
    (hbar x (ball_subset_closedBall hx) t ht)

/-- Parameter selection for the expanding-annulus parabolic barrier. -/
private lemma exists_parabolic_annulus_params {R ρ dt : ℝ} (n : ℕ)
    (hρ : 0 < ρ) (hdt : 0 < dt) :
    ∃ c α : ℝ, 0 ≤ c ∧ R ^ 2 ≤ c * dt ^ 2 ∧ 0 < α ∧ c * dt + (n : ℝ) ≤ 2 * α * ρ ^ 2 := by
  refine ⟨R ^ 2 / dt ^ 2 + 1, ((R ^ 2 / dt ^ 2 + 1) * dt + (n : ℝ)) / (2 * ρ ^ 2) + 1,
    by positivity, by field_simp; linarith [sq_nonneg dt], by positivity,
    by field_simp; nlinarith [mul_pos hdt (sq_pos_of_pos hρ)]⟩

/-- Explicit point on `sphere z r` for `0 ≤ r` when `0 < n`. -/
private lemma sphere_nonempty_of_pos {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) : (sphere z r).Nonempty := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  exact ⟨z + r • e, by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, he,
      mul_one]⟩

/-- Positive uniform lower bound on `sphere z ρ ×ˢ Icc a b` for a continuous function strictly
positive there. -/
private lemma exists_pos_forall_sphere_Icc_le {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {z : E} {ρ a b : ℝ} (hsph_ne : (sphere z ρ).Nonempty) (hab : a ≤ b)
    {v : E → ℝ → ℝ} (hcont : ContinuousOn (Function.uncurry v) (sphere z ρ ×ˢ Icc a b))
    (hpos : ∀ x ∈ sphere z ρ, ∀ t ∈ Icc a b, 0 < v x t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ sphere z ρ, ∀ t ∈ Icc a b, ε ≤ v x t := by
  obtain ⟨⟨w₀, s₀⟩, hw₀, hmin⟩ :=
    ((isCompact_sphere z ρ).prod isCompact_Icc).exists_isMinOn
      (hsph_ne.prod ⟨a, left_mem_Icc.mpr hab⟩) hcont
  exact ⟨v w₀ s₀, hpos w₀ hw₀.1 s₀ hw₀.2, fun x hx t ht ↦ isMinOn_iff.mp hmin (x, t) ⟨hx, ht⟩⟩

/-- Quantitative Gaussian barrier estimate on a space-time annulus
`(closedBall z R \ ball z ρ) ×ˢ Icc a b`. -/
private lemma parabolic_annulus_barrier_le {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    {ρ R a b c α ε : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hc0 : 0 ≤ c) (hc : R ^ 2 ≤ c * (b - a) ^ 2)
    (hα0 : 0 < α) (hα : c * (b - a) + (n : ℝ) ≤ 2 * α * ρ ^ 2) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) ((closedBall z R \ ball z ρ) ×ˢ Icc a b))
    (hcd : ∀ x ∈ ball z R \ closedBall z ρ, ∀ t ∈ Ioc a b, ContDiffAt ℝ 2 (fun w ↦ v w t) x)
    (hdiff : ∀ x ∈ ball z R \ closedBall z ρ, ∀ t ∈ Ioc a b, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ ball z R \ closedBall z ρ, ∀ t ∈ Ioc a b,
      0 ≤ deriv (v x) t - Δ (fun w ↦ v w t) x)
    (houter : ∀ x ∈ sphere z R, ∀ t ∈ Icc a b, 0 ≤ v x t)
    (hinit : ∀ x ∈ closedBall z R \ ball z ρ, 0 ≤ v x a)
    (hinner : ∀ x ∈ sphere z ρ, ∀ t ∈ Icc a b, ε ≤ v x t) :
    ∀ x ∈ closedBall z R \ ball z ρ, ∀ t ∈ Icc a b,
      ε * (Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2)) - Real.exp (-α * R ^ 2)) ≤ v x t := by
  have hR : 0 < R := hρ.trans hρR
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall z R \ ball z ρ
  have hK : IsCompact K := (isCompact_closedBall z R).diff isOpen_ball
  have hint : interior K = ball z R \ closedBall z ρ := by
    rw [show K = closedBall z R ∩ (ball z ρ)ᶜ from sdiff_eq _ _, interior_inter,
      interior_closedBall z hR.ne', interior_compl, closure_ball z hρ.ne', ← sdiff_eq]
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2)) - Real.exp (-α * R ^ 2)
  have hw_split : ∀ t x, w t x =
      Real.exp (-α * c * (t - b) ^ 2) * Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * R ^ 2) :=
    fun t x ↦ by
      dsimp only [w]
      rw [← Real.exp_add, show -α * c * (t - b) ^ 2 + -α * ‖x - z‖ ^ 2 =
        -α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2) by ring]
  have hgauss_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-α * ‖x - z‖ ^ 2)) :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).of_le le_top
  have hw_cd : ∀ t, ContDiff ℝ 2 (w t) := fun t ↦ by
    rw [funext (hw_split t)]
    exact (contDiff_const.mul hgauss_cd).sub contDiff_const
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ε * w (a + s) x - v x (a + s)
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 (b - a) ×ˢ K) := by
    have hw_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ε * w (a + p.1) p.2 := by
      dsimp only [w]; fun_prop
    have hp_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.2, a + p.1) := by fun_prop
    exact hw_cont.continuousOn.sub
      (hcont.comp hp_cont.continuousOn
        fun p hp ↦ ⟨hp.2, by linarith [hp.1.1], by linarith [hp.1.2]⟩)
  have hu_cd : ∀ ⦃s⦄, s ∈ Ioo 0 (b - a) → ∀ ⦃x⦄, x ∈ interior K →
      ContDiffAt ℝ 2 (u s) x := fun s hs x hx ↦ by
    rw [hint] at hx
    exact ((hw_cd (a + s)).contDiffAt.const_smul ε).sub
      (hcd x hx (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hu_diff : ∀ ⦃s⦄, s ∈ Ioo 0 (b - a) → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun r ↦ u r x) s := fun s hs x hx ↦ by
    rw [hint] at hx
    have hts : a + s ∈ Ioc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (by dsimp only [w]; fun_prop : DifferentiableAt ℝ (fun r ↦ ε * w (a + r) x) s).sub
      (((hdiff x hx (a + s) hts).hasDerivAt.comp_of_eq s
        ((hasDerivAt_id s).const_add a) rfl).differentiableAt)
  have hu_sub : ∀ ⦃s⦄, s ∈ Ioo 0 (b - a) → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun r ↦ u r x) s ≤ Δ (u s) x := by
    intro s hs x hx
    rw [hint] at hx
    have hts : a + s ∈ Ioc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let t := a + s
    have hw_dt : HasDerivAt (fun r ↦ w (a + r) x)
        (2 * α * c * (b - t) * Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2))) s := by
      have hlin : HasDerivAt (fun r ↦ a + r - b) 1 s := by
        simpa using ((hasDerivAt_id s).const_add a).sub_const b
      have harg : HasDerivAt (fun r ↦ -α * (‖x - z‖ ^ 2 + c * (a + r - b) ^ 2))
          (-α * (c * (2 * (t - b) * 1))) s :=
        ((((hlin.fun_pow 2).const_mul c).const_add (‖x - z‖ ^ 2)).const_mul (-α)).congr_deriv
          (by dsimp only [t]; ring)
      exact (harg.exp.sub_const (Real.exp (-α * R ^ 2))).congr_deriv (by dsimp only [t]; ring)
    have hw_Δ : Δ (w t) x =
        (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * α * (n : ℝ)) *
          Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2)) := by
      have hfun : w t = (Real.exp (-α * c * (t - b) ^ 2)) •
          (fun y ↦ Real.exp (-α * ‖y - z‖ ^ 2)) - fun _ ↦ Real.exp (-α * R ^ 2) :=
        funext fun y ↦ by simp [hw_split t y, smul_eq_mul]
      have hcd1 : ContDiffAt ℝ 2 (Real.exp (-α * c * (t - b) ^ 2) •
          fun y ↦ Real.exp (-α * ‖y - z‖ ^ 2)) x :=
        (hgauss_cd.const_smul (Real.exp (-α * c * (t - b) ^ 2))).contDiffAt
      rw [hfun, hcd1.laplacian_sub contDiffAt_const, laplacian_const, Pi.zero_apply, sub_zero,
        laplacian_smul _ hgauss_cd.contDiffAt, laplacian_exp_neg_mul_norm_sub_sq, smul_eq_mul]
      have hexp_eq : Real.exp (-α * c * (t - b) ^ 2) * Real.exp (-α * ‖x - z‖ ^ 2) =
          Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-α * c * (t - b) ^ 2) *
            ((4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * α * (n : ℝ)) * Real.exp (-α * ‖x - z‖ ^ 2))
          = (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * α * (n : ℝ)) *
              (Real.exp (-α * c * (t - b) ^ 2) * Real.exp (-α * ‖x - z‖ ^ 2)) := by ring
        _ = (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * α * (n : ℝ)) *
              Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2)) := by rw [hexp_eq]
    have hw_ineq : deriv (fun r ↦ w (a + r) x) s - Δ (w t) x ≤ 0 := by
      rw [hw_dt.deriv, hw_Δ]
      have hρ_le : ρ ≤ ‖x - z‖ := by
        have hx2 := hx.2; rw [mem_closedBall, dist_eq_norm, not_le] at hx2; exact hx2.le
      have hρ_sq : ρ ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ hρ.le hρ_le 2
      have hbt : b - t ≤ b - a := by dsimp only [t]; linarith [hs.1]
      have hcore : c * (b - t) + (n : ℝ) - 2 * α * ‖x - z‖ ^ 2 ≤ 0 := by
        have h1 : c * (b - t) ≤ c * (b - a) := mul_le_mul_of_nonneg_left hbt hc0
        have h2 : 2 * α * ρ ^ 2 ≤ 2 * α * ‖x - z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hρ_sq (by positivity)
        linarith
      calc 2 * α * c * (b - t) * Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2)) -
            (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * α * (n : ℝ)) *
              Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2))
          = (2 * α * Real.exp (-α * (‖x - z‖ ^ 2 + c * (t - b) ^ 2))) *
              (c * (b - t) + (n : ℝ) - 2 * α * ‖x - z‖ ^ 2) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcore
    have hv_dt : HasDerivAt (fun r ↦ v x (a + r)) (deriv (v x) t) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ a + r) 1 s := by
        simpa using (hasDerivAt_const s a).fun_add (hasDerivAt_id s)
      exact ((hdiff x hx t hts).hasDerivAt.comp s hlin).congr_deriv (mul_one _)
    have hdu : deriv (fun r ↦ u r x) s =
        ε * deriv (fun r ↦ w (a + r) x) s - deriv (v x) t := by
      rw [show (fun r ↦ u r x) = (fun r ↦ ε * w (a + r) x - v x (a + r)) from rfl,
        ((hw_dt.const_mul ε).fun_sub hv_dt).deriv, hw_dt.deriv]
    have hΔu : Δ (u s) x = ε * Δ (w t) x - Δ (fun y ↦ v y t) x := by
      have hcd_w : ContDiffAt ℝ 2 (ε • w t) x := (hw_cd t).contDiffAt.const_smul ε
      rw [show u s = ε • w t - (fun y ↦ v y t) from funext fun y ↦ by simp [u, t, smul_eq_mul],
        hcd_w.laplacian_sub (hcd x hx t hts), laplacian_smul _ (hw_cd t).contDiffAt, smul_eq_mul]
    rw [hdu, hΔu]
    nlinarith [mul_le_mul_of_nonneg_left hw_ineq hε.le, hpde x hx t hts]
  have hu_init : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ 0 := fun x hx ↦ by
    have hw_le : w a x ≤ 0 := by
      dsimp only [w]; rw [sub_nonpos]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
      have hsq : (a - b) ^ 2 = (b - a) ^ 2 := by ring
      nlinarith [sq_nonneg ‖x - z‖]
    dsimp only [u]; rw [add_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le hw_le, hinit x hx]
  have hu_lat : ∀ ⦃s⦄, s ∈ Icc 0 (b - a) → ∀ ⦃x⦄, x ∈ frontier K → u s x ≤ 0 :=
    fun s hs x hx ↦ by
      have hts : a + s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rcases frontier_closedBall_sdiff_ball_subset z ρ R hx with hout | hin
      · have hw_le : w (a + s) x ≤ 0 := by
          dsimp only [w]; rw [mem_sphere_iff_norm.mp hout, sub_nonpos]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
          nlinarith [sq_nonneg (a + s - b)]
        dsimp only [u]
        linarith [mul_nonpos_of_nonneg_of_nonpos hε.le hw_le, houter x hout (a + s) hts]
      · have hw_le : w (a + s) x ≤ 1 := by
          dsimp only [w]
          have hexp_le : Real.exp (-α * (‖x - z‖ ^ 2 + c * (a + s - b) ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (add_nonneg (sq_nonneg _) (mul_nonneg hc0 (sq_nonneg _))))
          linarith [Real.exp_pos (-α * R ^ 2)]
        dsimp only [u]
        linarith [mul_le_of_le_one_right hε.le hw_le, hinner x hin (a + s) hts]
  have hle := le_of_deriv_le_laplacian_le_parabolicBoundary hK hu_cont hu_cd hu_diff hu_sub
    hu_init hu_lat
  intro x hx t ht
  have hres := hle ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩ hx
  dsimp only [u, w] at hres
  rw [add_sub_cancel] at hres
  linarith

/-- **Expanding-annulus parabolic positivity barrier.** If `v` is continuous on
`closedBall y (3 * r / 2) ×ˢ Icc a b`, satisfies `0 ≤ ∂ₜv - Δv` on the open annulus over
`Ioc a b`, is nonnegative on the outer sphere and at the initial slice `t = a`, and is strictly
positive on the inner sphere `sphere y (r / 2)` throughout `Icc a b`, then `0 < v x b` on the
open annulus `ball y (3 * r / 2) \ closedBall y (r / 2)`. -/
theorem parabolic_pos_annulus_step {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {r a b : ℝ}
    (hr : 0 < r) (hab : a < b) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (closedBall y (3 * r / 2) ×ˢ Icc a b))
    (hcd : ∀ x ∈ ball y (3 * r / 2) \ closedBall y (r / 2), ∀ t ∈ Ioc a b,
      ContDiffAt ℝ 2 (fun z ↦ v z t) x)
    (hdiff : ∀ x ∈ ball y (3 * r / 2) \ closedBall y (r / 2), ∀ t ∈ Ioc a b,
      DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ ball y (3 * r / 2) \ closedBall y (r / 2), ∀ t ∈ Ioc a b,
      0 ≤ deriv (v x) t - Δ (fun z ↦ v z t) x)
    (houter : ∀ x ∈ sphere y (3 * r / 2), ∀ t ∈ Icc a b, 0 ≤ v x t)
    (hinit : ∀ x ∈ closedBall y (3 * r / 2) \ ball y (r / 2), 0 ≤ v x a)
    (hinner : ∀ x ∈ sphere y (r / 2), ∀ t ∈ Icc a b, 0 < v x t) :
    ∀ x ∈ ball y (3 * r / 2) \ closedBall y (r / 2), 0 < v x b := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    exfalso
    rw [Set.mem_sdiff, mem_closedBall, dist_eq_norm, Subsingleton.elim x y, sub_self, norm_zero]
      at hx
    exact hx.2 (by positivity)
  have hρ : 0 < r / 2 := by positivity
  have hρR : r / 2 < 3 * r / 2 := by linarith
  have hsph_sub : sphere y (r / 2) ×ˢ Icc a b ⊆ closedBall y (3 * r / 2) ×ˢ Icc a b :=
    prod_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hρR.le)) le_rfl
  obtain ⟨ε, hε, hmin⟩ := exists_pos_forall_sphere_Icc_le
    (sphere_nonempty_of_pos (Nat.pos_of_ne_zero hn) y hρ.le) hab.le (hcont.mono hsph_sub) hinner
  obtain ⟨c, α, hc0, hc, hα0, hα⟩ :=
    exists_parabolic_annulus_params (R := 3 * r / 2) n hρ (sub_pos.mpr hab)
  have hbar := parabolic_annulus_barrier_le hρ hρR hc0 hc hα0 hα hε
    (hcont.mono (prod_mono sdiff_subset le_rfl)) hcd hdiff hpde houter hinit hmin
  intro x hx
  have hxK : x ∈ closedBall y (3 * r / 2) \ ball y (r / 2) :=
    ⟨ball_subset_closedBall hx.1, fun h ↦ hx.2 (ball_subset_closedBall h)⟩
  have hbx := hbar x hxK b (right_mem_Icc.mpr hab.le)
  have hdist : ‖x - y‖ < 3 * r / 2 := by simpa [mem_ball, dist_eq_norm] using hx.1
  have hpos : 0 < Real.exp (-α * (‖x - y‖ ^ 2 + c * (b - b) ^ 2)) -
      Real.exp (-α * (3 * r / 2) ^ 2) := by
    rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero, sub_pos]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
      (sq_lt_sq' (by linarith [norm_nonneg (x - y)]) hdist) (by linarith))
  exact (mul_pos hε hpos).trans_le hbx

end Barriers

section StrongMaximumPrinciple

/-- **Parabolic strong maximum principle** for `∂ₜv - Δv ≥ 0`. Let `Ω ⊆ ℝⁿ` be open and
connected, and `0 < T`. If `v` is continuous and nonnegative on `Ω ×ˢ Ico 0 T`, is a classical
supersolution `0 ≤ ∂ₜv - Δv` on `Ω ×ˢ Ioo 0 T`, and `0 < v x₀ 0` at some `x₀ ∈ Ω`, then
`0 < v x t` for all `x ∈ Ω` and `t ∈ Ioo 0 T`. -/
theorem parabolic_pos_of_nonneg_of_super_heat {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} (hΩopen : IsOpen Ω) (hΩconn : IsConnected Ω) (hT : 0 < T)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Ω ×ˢ Ico 0 T))
    (hnonneg : ∀ x ∈ Ω, ∀ t ∈ Ico 0 T, 0 ≤ v x t)
    (hcd : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hdiff : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x)
    (hinit : ∃ x₀ ∈ Ω, 0 < v x₀ 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, 0 < v x t := by
  intro x hx t ht
  let τ : ℝ := (t + T) / 2
  have hτ0 : 0 < τ := by dsimp only [τ]; linarith [ht.1, hT]
  have hτT : τ < T := by dsimp only [τ]; linarith [ht.2]
  have htτ : t ∈ Ioo 0 τ := ⟨ht.1, by dsimp only [τ]; linarith [ht.2]⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Ω | ∃ r > 0, ∀ z ∈ ball y r, ∀ s ∈ Ioo 0 τ, 0 < v z s}
  obtain ⟨x₀, hx₀Ω, hx₀_pos⟩ := hinit
  have hx₀_mem : x₀ ∈ S := by
    have hv0_cont : ContinuousAt (fun z ↦ v z 0) x₀ :=
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, left_mem_Ico.mpr hT⟩).continuousAt (hΩopen.mem_nhds hx₀Ω)
    obtain ⟨r₁, hr₁, hr₁_pos⟩ := Metric.eventually_nhds_iff_ball.mp
      (continuousAt_const.eventually_lt hv0_cont hx₀_pos)
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hΩopen x₀ hx₀Ω
    let r : ℝ := min r₁ r₂ / 2
    have hr : 0 < r := by positivity
    have hball_Ω : closedBall x₀ r ⊆ Ω :=
      (closedBall_subset_ball (by dsimp only [r]; linarith [min_le_right r₁ r₂])).trans hr₂_sub
    have hball_pos : ∀ z ∈ closedBall x₀ r, 0 < v z 0 := fun z hz ↦
      hr₁_pos z (closedBall_subset_ball (by dsimp only [r]; linarith [min_le_left r₁ r₂]) hz)
    have hpos_ball := parabolic_pos_ball_of_init_pos hr hτ0
      (hcont.mono (prod_mono hball_Ω (Icc_subset_Ico_right hτT)))
      (fun z hz s hs ↦ hcd z (hball_Ω (ball_subset_closedBall hz)) s ⟨hs.1, hs.2.trans_lt hτT⟩)
      (fun z hz s hs ↦ hdiff z (hball_Ω (ball_subset_closedBall hz)) s ⟨hs.1, hs.2.trans_lt hτT⟩)
      (fun z hz s hs ↦ hpde z (hball_Ω (ball_subset_closedBall hz)) s ⟨hs.1, hs.2.trans_lt hτT⟩)
      (fun z hz s hs ↦
        hnonneg z (hball_Ω (sphere_subset_closedBall hz)) s ⟨hs.1, hs.2.trans_lt hτT⟩)
      hball_pos
    exact ⟨hx₀Ω, r, hr, fun z hz s hs ↦ hpos_ball z hz s (Ioo_subset_Icc_self hs)⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyΩ, r, hr, hy_pos⟩
    obtain ⟨r', hr', hr'_sub⟩ := Metric.isOpen_iff.mp hΩopen y hyΩ
    refine ⟨min r r' / 2, by positivity, fun y' hy' ↦ ⟨hr'_sub ?_, min r r' / 2, by positivity, ?_⟩⟩
    · exact ball_subset_ball (by linarith [min_le_right r r']) hy'
    · intro z hz s hs
      refine hy_pos z ?_ s hs
      calc dist z y ≤ dist z y' + dist y' y := dist_triangle z y' y
        _ < min r r' / 2 + min r r' / 2 := add_lt_add hz hy'
        _ = min r r' := add_halves _
        _ ≤ r := min_le_left r r'
  have hS_closed : Ω ∩ closure S ⊆ S := by
    rintro y ⟨hyΩ, hy_cl⟩
    obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hΩopen y hyΩ
    obtain ⟨z, ⟨_, r₀, hr₀, hz_pos⟩, hyz⟩ :=
      Metric.mem_closure_iff.mp hy_cl (R / 4) (by positivity)
    let A : Set ℝ := {r | 0 < r ∧ r ≤ R / 2 ∧ ∀ w ∈ ball z r, ∀ s ∈ Ioo 0 τ, 0 < v w s}
    have hA_mem : min r₀ (R / 2) ∈ A := ⟨lt_min hr₀ (by positivity), min_le_right _ _,
      fun w hw s hs ↦ hz_pos w (ball_subset_ball (min_le_left _ _) hw) s hs⟩
    have hA_ne : A.Nonempty := ⟨min r₀ (R / 2), hA_mem⟩
    have hA_bdd : BddAbove A := ⟨R / 2, fun r hr ↦ hr.2.1⟩
    set r_star : ℝ := sSup A
    have hr_star_pos : 0 < r_star :=
      lt_of_lt_of_le (lt_min hr₀ (by positivity)) (le_csSup hA_bdd hA_mem)
    have hr_star_le : r_star ≤ R / 2 := csSup_le hA_ne fun r hr ↦ hr.2.1
    have hr_star_pos_ball : ∀ w ∈ ball z r_star, ∀ s ∈ Ioo 0 τ, 0 < v w s := fun w hw s hs ↦ by
      obtain ⟨r, hrA, hwr⟩ := exists_lt_of_lt_csSup hA_ne (mem_ball.mp hw)
      exact hrA.2.2 w hwr s hs
    have hr_star_eq : r_star = R / 2 := by
      by_contra hne
      have hr_star_lt : r_star < R / 2 := lt_of_le_of_ne hr_star_le hne
      have hcb_sub : closedBall z (3 * r_star / 2) ⊆ Ω := fun w hw ↦ hR_sub <| mem_ball.mpr <| by
        rw [mem_closedBall] at hw
        calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
          _ ≤ 3 * r_star / 2 + dist y z := by rw [dist_comm z y]; linarith
          _ < 3 * (R / 2) / 2 + R / 4 := by linarith
          _ = R := by ring
      have hexp_pos : ∀ w ∈ ball z (3 * r_star / 2), ∀ s ∈ Ioo 0 τ, 0 < v w s := by
        intro w hw s hs
        by_cases hinner_w : dist w z < r_star
        · exact hr_star_pos_ball w hinner_w s hs
        · have hw_ann : w ∈ ball z (3 * r_star / 2) \ closedBall z (r_star / 2) :=
            ⟨hw, by rw [mem_closedBall, not_le]; linarith [not_lt.mp hinner_w]⟩
          have hs2 : s / 2 < s := by linarith [hs.1]
          have hIcc_sub : Icc (s / 2) s ⊆ Ico 0 T := fun q hq ↦
            ⟨by linarith [hs.1, hq.1], by linarith [hq.2, hs.2, hτT]⟩
          have hIoc_sub : Ioc (s / 2) s ⊆ Ioo 0 T := fun q hq ↦
            ⟨by linarith [hs.1, hq.1], by linarith [hq.2, hs.2, hτT]⟩
          exact parabolic_pos_annulus_step hr_star_pos hs2
            (hcont.mono (prod_mono hcb_sub hIcc_sub))
            (fun u hu q hq ↦ hcd u (hcb_sub (ball_subset_closedBall hu.1)) q (hIoc_sub hq))
            (fun u hu q hq ↦ hdiff u (hcb_sub (ball_subset_closedBall hu.1)) q (hIoc_sub hq))
            (fun u hu q hq ↦ hpde u (hcb_sub (ball_subset_closedBall hu.1)) q (hIoc_sub hq))
            (fun u hu q hq ↦ hnonneg u (hcb_sub (sphere_subset_closedBall hu)) q (hIcc_sub hq))
            (fun u hu ↦ hnonneg u (hcb_sub hu.1) (s / 2) (hIcc_sub (left_mem_Icc.mpr hs2.le)))
            (fun u hu q hq ↦ hr_star_pos_ball u
              (by rw [mem_ball, mem_sphere.mp hu]; linarith) q
              ⟨by linarith [hs.1, hq.1], by linarith [hq.2, hs.2]⟩)
            w hw_ann
      let r' : ℝ := min (3 * r_star / 2) (R / 2)
      have hr'A : r' ∈ A := ⟨lt_min (by positivity) (by positivity), min_le_right _ _,
        fun w hw s hs ↦ hexp_pos w (ball_subset_ball (min_le_left _ _) hw) s hs⟩
      linarith [le_csSup hA_bdd hr'A, (lt_min (by linarith) hr_star_lt : r_star < r')]
    refine ⟨hyΩ, R / 4, by positivity, fun w hw s hs ↦ hr_star_pos_ball w ?_ s hs⟩
    calc dist w z ≤ dist w y + dist y z := dist_triangle w y z
      _ < R / 4 + R / 4 := add_lt_add hw hyz
      _ = R / 2 := by ring
      _ = r_star := hr_star_eq.symm
  have hΩ_sub_S : Ω ⊆ S := by
    refine hΩconn.isPreconnected.subset_left_of_subset_union hS_open isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.mpr subset_closure))
      (fun y hy ↦ ?_) ⟨x₀, hx₀Ω, hx₀_mem⟩
    by_cases hcl : y ∈ closure S
    · exact Or.inl (hS_closed ⟨hy, hcl⟩)
    · exact Or.inr hcl
  obtain ⟨_, r, hr, hx_pos⟩ := hΩ_sub_S hx
  exact hx_pos x (mem_ball_self hr) t htτ

/-- **Parabolic strong maximum principle with zeroth-order term** `∂ₜv - Δv + c v ≥ 0`.
Let `Ω ⊆ ℝⁿ` be open and connected, `0 < T`, and `c : ℝ`. If `v` is continuous and nonnegative on
`Ω ×ˢ Ico 0 T`, satisfies `0 ≤ ∂ₜv - Δv + c v` on `Ω ×ˢ Ioo 0 T`, and `0 < v x₀ 0` at some
`x₀ ∈ Ω`, then `0 < v x t` for all `x ∈ Ω` and `t ∈ Ioo 0 T`. -/
theorem parabolic_pos_of_nonneg_of_super_heat_add_mul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T c : ℝ} (hΩopen : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hT : 0 < T) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Ω ×ˢ Ico 0 T))
    (hnonneg : ∀ x ∈ Ω, ∀ t ∈ Ico 0 T, 0 ≤ v x t)
    (hcd : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hdiff : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x + c * v x t)
    (hinit : ∃ x₀ ∈ Ω, 0 < v x₀ 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, 0 < v x t := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ Real.exp (c * t) * v x t
  have hw_cont : ContinuousOn (Function.uncurry w) (Ω ×ˢ Ico 0 T) :=
    ((continuous_const.mul continuous_snd).rexp.continuousOn.mono (subset_univ _)).mul hcont
  have hw_nonneg : ∀ x ∈ Ω, ∀ t ∈ Ico 0 T, 0 ≤ w x t := fun x hx t ht ↦
    mul_nonneg (Real.exp_pos _).le (hnonneg x hx t ht)
  have hw_cd : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ w y t) x :=
    fun x hx t ht ↦ contDiffAt_const.mul (hcd x hx t ht)
  have hw_diff : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (w x) t := fun x hx t ht ↦
    ((hasDerivAt_id t).const_mul c).exp.differentiableAt.mul (hdiff x hx t ht)
  have hw_pde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, 0 ≤ deriv (w x) t - Δ (fun y ↦ w y t) x :=
    fun x hx t ht ↦ exp_mul_super_heat_of_add_mul (hcd x hx t ht) (hdiff x hx t ht)
      (hpde x hx t ht)
  obtain ⟨x₀, hx₀, hpos⟩ := hinit
  have hres := parabolic_pos_of_nonneg_of_super_heat hΩopen hΩconn hT hw_cont hw_nonneg hw_cd
    hw_diff hw_pde ⟨x₀, hx₀, by simpa [w] using hpos⟩
  intro x hx t ht
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hres x hx t ht)

end StrongMaximumPrinciple

section ParabolicHopf

/-- Inward-ray one-sided derivative step for the parabolic Hopf lemma: if a Gaussian radial
barrier bounds `u` from below near `x₀` along `h ↦ x₀ - h • ν`, and `u x₀ = 0`, then
`fderivWithin ℝ u (closedBall y R) x₀ ν < 0`. -/
private lemma fderivWithin_neg_of_gaussian_inward_ray {n : ℕ}
    {y x₀ ν : EuclideanSpace ℝ (Fin n)} {R r ρ α ε : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : 0 < r) (hρr : ρ < r) (hα : 0 < α) (hε : 0 < ε) (hu0 : u x₀ = 0)
    (hderiv : DifferentiableWithinAt ℝ u (closedBall y R) x₀)
    (hmaps : MapsTo (fun h : ℝ ↦ x₀ - h • ν) (Icc 0 (r - ρ)) (closedBall y R))
    (hray : ∀ h ∈ Icc 0 (r - ρ),
      ε * (Real.exp (-α * (r - h) ^ 2) - Real.exp (-α * r ^ 2)) ≤ u (x₀ - h • ν)) :
    fderivWithin ℝ u (closedBall y R) x₀ ν < 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ x₀ - h • ν
  let g : ℝ → ℝ := fun h ↦ ε * (Real.exp (-α * (r - h) ^ 2) - Real.exp (-α * r ^ 2))
  let f : ℝ → ℝ := fun h ↦ u (γ h)
  have hloc_min : IsLocalMinOn (fun h ↦ f h - g h) (Ici 0) 0 := by
    filter_upwards [Icc_mem_nhdsGE (sub_pos.mpr hρr)] with h hh
    rw [show f 0 = 0 by simp [f, γ, hu0], show g 0 = 0 by simp [g], sub_zero]
    exact sub_nonneg.mpr (hray h hh)
  have hg_deriv : HasDerivWithinAt g (ε * (2 * α * r * Real.exp (-α * r ^ 2))) (Ici 0) 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ r - h) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) r).fun_sub (hasDerivAt_id (0 : ℝ))
    have hpow : HasDerivAt (fun h : ℝ ↦ -α * (r - h) ^ 2) (2 * α * r) 0 :=
      ((hlin.fun_pow 2).const_mul (-α)).congr_deriv (by ring)
    exact (((hpow.exp.sub_const (Real.exp (-α * r ^ 2))).const_mul ε).congr_deriv
      (by rw [sub_zero]; ring)).hasDerivWithinAt
  have hf_deriv : HasDerivWithinAt f (-(fderivWithin ℝ u (closedBall y R) x₀ ν)) (Ici 0) 0 := by
    have hγ_deriv : HasDerivWithinAt γ (-ν) (Icc 0 (r - ρ)) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_sub x₀ :
        HasDerivAt γ (-ν) 0).hasDerivWithinAt
    have hcomp := hderiv.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hγ_deriv hmaps
      (by simp [γ])
    rw [map_neg] at hcomp
    exact hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (sub_pos.mpr hρr))
  have hnonneg_deriv := hloc_min.hasDerivWithinAt_Ici_nonneg (hf_deriv.sub hg_deriv)
  have hκ : 0 < ε * (2 * α * r * Real.exp (-α * r ^ 2)) := by positivity
  linarith

/-- **Parabolic Hopf boundary-point lemma on a ball.** Let `x₀ ∈ sphere y R` with `0 < R` and
`a < t₀`. Suppose `v` is continuous on `closedBall y R ×ˢ Icc a t₀`, strictly positive on
`ball y R ×ˢ Icc a t₀`, and satisfies `0 ≤ ∂ₜv - Δv` on `ball y R ×ˢ Ioc a t₀`. If `v x₀ t₀ = 0`
and `v (·, t₀)` is differentiable within `closedBall y R` at `x₀`, then its outward normal
derivative along `ν_out = R⁻¹ • (x₀ - y)` is strictly negative. -/
theorem parabolic_hopf_ball_boundary_neg {n : ℕ} {y x₀ : EuclideanSpace ℝ (Fin n)}
    {R a t₀ : ℝ} (hR : 0 < R) (ha : a < t₀) (hx₀ : x₀ ∈ sphere y R)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (closedBall y R ×ˢ Icc a t₀))
    (hpos : ∀ x ∈ ball y R, ∀ t ∈ Icc a t₀, 0 < v x t)
    (hcd : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, ContDiffAt ℝ 2 (fun z ↦ v z t) x)
    (hdiff : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, 0 ≤ deriv (v x) t - Δ (fun z ↦ v z t) x)
    (hzero : v x₀ t₀ = 0)
    (hderiv : DifferentiableWithinAt ℝ (fun z ↦ v z t₀) (closedBall y R) x₀) :
    fderivWithin ℝ (fun z ↦ v z t₀) (closedBall y R) x₀ (R⁻¹ • (x₀ - y)) < 0 := by
  have hx₀_norm : ‖x₀ - y‖ = R := mem_sphere_iff_norm.mp hx₀
  let ν : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x₀ - y)
  have hν : ‖ν‖ = 1 := by
    dsimp only [ν]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx₀_norm, inv_mul_cancel₀ hR.ne']
  let z : EuclideanSpace ℝ (Fin n) := y + (R / 2) • ν
  have hρ : 0 < R / 4 := by positivity
  have hr : 0 < R / 2 := by positivity
  have hρr : R / 4 < R / 2 := by linarith
  have hzy : dist z y = R / 2 := by
    rw [dist_eq_norm, show z - y = (R / 2) • ν by dsimp only [z]; abel, norm_smul,
      Real.norm_of_nonneg hr.le, hν, mul_one]
  have hx₀z : x₀ - z = (R / 2) • ν := by
    have hx₀y : x₀ - y = R • ν := by
      dsimp only [ν]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    dsimp only [z]
    rw [show x₀ - (y + (R / 2) • ν) = (x₀ - y) - (R / 2) • ν by abel, hx₀y, ← sub_smul]
    congr 1; ring
  have hball_sub : ball z (R / 2) ⊆ ball y R := fun w hw ↦ by
    rw [mem_ball] at hw ⊢; linarith [dist_triangle w z y]
  have hcb_sub : closedBall z (R / 2) ⊆ closedBall y R := fun w hw ↦ by
    rw [mem_closedBall] at hw ⊢; linarith [dist_triangle w z y]
  have hsph_sub : sphere z (R / 4) ⊆ ball y R := fun w hw ↦ by
    rw [mem_ball]; rw [mem_sphere] at hw; linarith [dist_triangle w z y]
  have hv_nonneg : ∀ x ∈ closedBall y R, ∀ t ∈ Icc a t₀, 0 ≤ v x t := fun x hx t ht ↦ by
    have hcw : ContinuousWithinAt (fun w ↦ v w t) (ball y R) x :=
      ((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun w hw ↦ ⟨hw, ht⟩) x hx).mono ball_subset_closedBall
    have hxcl : x ∈ closure (ball y R) := by rw [closure_ball y hR.ne']; exact hx
    exact continuousWithinAt_const.closure_le hxcl hcw fun w hw ↦ (hpos w hw t ht).le
  have hsph_ne : (sphere z (R / 4)).Nonempty :=
    ⟨z + (R / 4) • ν, by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, hν,
        mul_one]⟩
  obtain ⟨ε, hε, hmin⟩ := exists_pos_forall_sphere_Icc_le hsph_ne ha.le
    (hcont.mono (prod_mono (hsph_sub.trans ball_subset_closedBall) le_rfl))
    (fun w hw t ht ↦ hpos w (hsph_sub hw) t ht)
  obtain ⟨c, α, hc0, hc, hα0, hα⟩ :=
    exists_parabolic_annulus_params (R := R / 2) n hρ (sub_pos.mpr ha)
  have hbar := parabolic_annulus_barrier_le hρ hρr hc0 hc hα0 hα hε
    (hcont.mono (prod_mono (sdiff_subset.trans hcb_sub) le_rfl))
    (fun w hw t ht ↦ hcd w (hball_sub hw.1) t ht)
    (fun w hw t ht ↦ hdiff w (hball_sub hw.1) t ht)
    (fun w hw t ht ↦ hpde w (hball_sub hw.1) t ht)
    (fun w hw t ht ↦ hv_nonneg w (hcb_sub (sphere_subset_closedBall hw)) t ht)
    (fun w hw ↦ hv_nonneg w (hcb_sub hw.1) a (left_mem_Icc.mpr ha.le)) hmin
  have hγ_norm : ∀ h ∈ Icc 0 (R / 2 - R / 4), ‖(x₀ - h • ν) - z‖ = R / 2 - h := fun h hh ↦ by
    rw [show x₀ - h • ν - z = (x₀ - z) - h • ν by abel, hx₀z, ← sub_smul, norm_smul,
      Real.norm_of_nonneg (by linarith [hh.2]), hν, mul_one]
  refine fderivWithin_neg_of_gaussian_inward_ray hr hρr hα0 hε hzero hderiv (fun h hh ↦ ?_)
    fun h hh ↦ ?_
  · exact hcb_sub (mem_closedBall.mpr (by rw [dist_eq_norm, hγ_norm h hh]; linarith [hh.1]))
  · have hnorm := hγ_norm h hh
    have hmem : x₀ - h • ν ∈ closedBall z (R / 2) \ ball z (R / 4) := by
      rw [Set.mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm, hnorm]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hres := hbar (x₀ - h • ν) hmem t₀ (right_mem_Icc.mpr ha.le)
    rwa [show ‖(x₀ - h • ν) - z‖ ^ 2 + c * (t₀ - t₀) ^ 2 = (R / 2 - h) ^ 2 by
      rw [hnorm, sub_self]; ring] at hres

/-- **Parabolic Hopf boundary-point lemma on a ball with zeroth-order term**
`0 ≤ ∂ₜv - Δv + c v`. Under the hypotheses of `parabolic_hopf_ball_boundary_neg` with
`0 ≤ ∂ₜv - Δv + c v` on `ball y R ×ˢ Ioc a t₀`, the outward normal derivative at `x₀` at time `t₀`
is strictly negative. -/
theorem parabolic_hopf_ball_boundary_neg_add_mul {n : ℕ} {y x₀ : EuclideanSpace ℝ (Fin n)}
    {R a t₀ c : ℝ} (hR : 0 < R) (ha : a < t₀) (hx₀ : x₀ ∈ sphere y R)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (closedBall y R ×ˢ Icc a t₀))
    (hpos : ∀ x ∈ ball y R, ∀ t ∈ Icc a t₀, 0 < v x t)
    (hcd : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, ContDiffAt ℝ 2 (fun z ↦ v z t) x)
    (hdiff : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, DifferentiableAt ℝ (v x) t)
    (hpde : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, 0 ≤ deriv (v x) t - Δ (fun z ↦ v z t) x + c * v x t)
    (hzero : v x₀ t₀ = 0)
    (hderiv : DifferentiableWithinAt ℝ (fun z ↦ v z t₀) (closedBall y R) x₀) :
    fderivWithin ℝ (fun z ↦ v z t₀) (closedBall y R) x₀ (R⁻¹ • (x₀ - y)) < 0 := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ Real.exp (c * t) * v x t
  have hw_cont : ContinuousOn (Function.uncurry w) (closedBall y R ×ˢ Icc a t₀) :=
    ((continuous_const.mul continuous_snd).rexp.continuousOn.mono (subset_univ _)).mul hcont
  have hw_pos : ∀ x ∈ ball y R, ∀ t ∈ Icc a t₀, 0 < w x t := fun x hx t ht ↦
    mul_pos (Real.exp_pos _) (hpos x hx t ht)
  have hw_cd : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, ContDiffAt ℝ 2 (fun z ↦ w z t) x :=
    fun x hx t ht ↦ contDiffAt_const.mul (hcd x hx t ht)
  have hw_diff : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, DifferentiableAt ℝ (w x) t := fun x hx t ht ↦
    ((hasDerivAt_id t).const_mul c).exp.differentiableAt.mul (hdiff x hx t ht)
  have hw_pde : ∀ x ∈ ball y R, ∀ t ∈ Ioc a t₀, 0 ≤ deriv (w x) t - Δ (fun z ↦ w z t) x :=
    fun x hx t ht ↦ exp_mul_super_heat_of_add_mul (hcd x hx t ht) (hdiff x hx t ht)
      (hpde x hx t ht)
  have hneg := parabolic_hopf_ball_boundary_neg hR ha hx₀ hw_cont hw_pos hw_cd hw_diff hw_pde
    (by simp [w, hzero]) (hderiv.const_smul (Real.exp (c * t₀)))
  have huniq : UniqueDiffWithinAt ℝ (closedBall y R) x₀ :=
    (uniqueDiffOn_convex (convex_closedBall y R)
      ⟨y, ball_subset_interior_closedBall (mem_ball_self hR)⟩) x₀ (sphere_subset_closedBall hx₀)
  have hfderiv : fderivWithin ℝ (fun z ↦ w z t₀) (closedBall y R) x₀ =
      Real.exp (c * t₀) • fderivWithin ℝ (fun z ↦ v z t₀) (closedBall y R) x₀ :=
    fderivWithin_const_smul huniq hderiv (Real.exp (c * t₀))
  rw [hfderiv, smul_apply, smul_eq_mul] at hneg
  nlinarith [Real.exp_pos (c * t₀)]

end ParabolicHopf

section Witnesses

/-- **Base-case witness (heat equation on the unit disk in `ℝ²`).** The exact caloric polynomial
`v(x, t) = ‖x‖ ^ 2 + 4 * t + 1` solves `∂ₜv - Δv = 0` on `ball 0 1 ⊂ ℝ²` and is strictly
positive on `ball 0 1 ×ˢ Ioo 0 1` by `parabolic_pos_of_nonneg_of_super_heat`. -/
theorem parabolic_pos_quadratic_heat_ball_witness :
    let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ 2 + 4 * t + 1
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < v x t := by
  intro v x hx t ht
  refine parabolic_pos_of_nonneg_of_super_heat isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected (nonempty_ball.mpr zero_lt_one))
    zero_lt_one ?_ ?_ ?_ ?_ ?_ ⟨0, mem_ball_self zero_lt_one, by simp [v]⟩ x hx t ht
  · exact (by dsimp only [v, Function.uncurry_def]; fun_prop :
      Continuous (Function.uncurry v)).continuousOn
  · intro y _ s hs
    have : 0 ≤ s := hs.1
    dsimp only [v]; positivity
  · intro y _ s _
    exact (((contDiff_norm_sq ℝ).add contDiff_const).add contDiff_const).of_le le_top |>.contDiffAt
  · intro y _ s _
    dsimp only [v]; fun_prop
  · intro y _ s _
    have hdt : HasDerivAt (v y) 4 s :=
      (((hasDerivAt_const s (‖y‖ ^ 2)).fun_add ((hasDerivAt_id s).const_mul 4)).add_const 1
        ).congr_deriv (by ring)
    have hΔ : Δ (fun z ↦ v z s) y = 4 := by
      have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) y :=
        (contDiff_norm_sq ℝ).of_le le_top |>.contDiffAt
      rw [show (fun z ↦ v z s) = (fun z ↦ ‖z‖ ^ 2) + fun _ ↦ (4 * s + 1) from
          funext fun z ↦ by simp [v, add_assoc],
        hcd.laplacian_add contDiffAt_const, laplacian_const, Pi.zero_apply, add_zero,
        laplacian_norm_sq, finrank_euclideanSpace_fin]
      norm_num
    rw [hdt.deriv, hΔ, sub_self]

/-- **Base-case witness (parabolic Hopf lemma on the unit disk in `ℝ²`).** The function
`v(x, t) = (1 - ‖x‖ ^ 2) * exp (-4 * t)` satisfies `0 ≤ ∂ₜv - Δv` on `ball 0 1 ×ˢ Ioc 0 1`, is
strictly positive inside the disk, vanishes at `x₀ = EuclideanSpace.single 0 1` at `t₀ = 1`, and has
strictly negative outward normal derivative at `(x₀, 1)`. -/
theorem parabolic_hopf_damped_quadratic_witness :
    let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ (1 - ‖x‖ ^ 2) * Real.exp (-4 * t)
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    fderivWithin ℝ (fun z ↦ v z 1) (closedBall 0 1) x₀ ((1 : ℝ)⁻¹ • (x₀ - 0)) < 0 := by
  intro v x₀
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀ : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_sphere_zero_iff_norm.mpr hx₀_norm
  refine parabolic_hopf_ball_boundary_neg zero_lt_one zero_lt_one hx₀ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (by dsimp only [v, Function.uncurry_def]; fun_prop :
      Continuous (Function.uncurry v)).continuousOn
  · intro x hx t _
    have hnorm : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
    exact mul_pos (by nlinarith [norm_nonneg x]) (Real.exp_pos _)
  · intro x _ t _
    rw [show (fun z ↦ v z t) = (Real.exp (-4 * t)) • fun z ↦ 1 - ‖z‖ ^ 2 from
      funext fun z ↦ by simp [v, smul_eq_mul, mul_comm]]
    exact ((contDiff_const.sub (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2)))).const_smul
      (Real.exp (-4 * t))).of_le le_top |>.contDiffAt
  · intro x _ t _
    dsimp only [v]; fun_prop
  · intro x _ t _
    have hdt : HasDerivAt (v x) (-4 * (1 - ‖x‖ ^ 2) * Real.exp (-4 * t)) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-4)).exp
      exact (hexp.const_mul (1 - ‖x‖ ^ 2)).congr_deriv (by ring)
    have hΔ : Δ (fun z ↦ v z t) x = -4 * Real.exp (-4 * t) := by
      have hcd_sq : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) x :=
        (contDiff_norm_sq ℝ).of_le le_top |>.contDiffAt
      rw [show (fun z ↦ v z t) = (Real.exp (-4 * t)) • fun z ↦ 1 - ‖z‖ ^ 2 from
          funext fun z ↦ by simp [v, smul_eq_mul, mul_comm],
        laplacian_smul _ (contDiffAt_const.sub hcd_sq),
        show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖z‖ ^ 2) = (fun _ ↦ 1) - (fun z ↦ ‖z‖ ^ 2)
          from rfl,
        contDiffAt_const.laplacian_sub hcd_sq, laplacian_const, Pi.zero_apply, zero_sub,
        laplacian_norm_sq, finrank_euclideanSpace_fin, smul_eq_mul]
      norm_num; ring
    rw [hdt.deriv, hΔ]
    linarith [show 0 ≤ 4 * ‖x‖ ^ 2 * Real.exp (-4 * t) by positivity]
  · simp [v, hx₀_norm]
  · exact (((contDiff_const.sub (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2)))).mul
      contDiff_const).differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x₀).differentiableWithinAt

/-- **Connectedness-sharpness counterexample.** On the disconnected open union
`Ω = ball 0 1 ∪ ball c 1 ⊂ ℝ¹` with `c = EuclideanSpace.single 0 4`, the locally constant heat
solution `v(x, t) = 1` on `ball 0 1` and `0` on `ball c 1` satisfies every hypothesis of
`parabolic_pos_of_nonneg_of_super_heat` except connectedness of `Ω`, yet vanishes on `ball c 1`. -/
theorem parabolic_pos_disconnected_counterexample :
    let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 4
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1 ∪ ball c 1
    let v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x _ ↦ if ‖x‖ < 1 then 1 else 0
    IsOpen Ω ∧
      ContinuousOn (Function.uncurry v) (Ω ×ˢ Ico 0 1) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ico 0 1, 0 ≤ v x t) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 1, ContDiffAt ℝ 2 (fun y ↦ v y t) x ∧
        DifferentiableAt ℝ (v x) t ∧ 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x) ∧
      (∃ x₀ ∈ Ω, 0 < v x₀ 0) ∧
      (∃ x ∈ Ω, ∃ t ∈ Ioo 0 1, v x t = 0) ∧
      ¬IsConnected Ω := by
  intro c Ω v
  have hc_norm : ‖c‖ = 4 := by simp [c]
  have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (ball c 1) := by
    rw [disjoint_left]
    intro x hx0 hxc
    have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 1)) x c
    rw [dist_zero_left, dist_zero_left, hc_norm] at htri
    rw [mem_ball_zero_iff] at hx0; rw [mem_ball] at hxc; linarith
  have hΩopen : IsOpen Ω := isOpen_ball.union isOpen_ball
  have hv_on_left : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ t : ℝ, v x t = 1 :=
    fun x hx _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mp hx) h
  have hv_on_right : ∀ x ∈ ball c 1, ∀ t : ℝ, v x t = 0 := fun x hx _ ↦
    ite_eq_right_iff.mpr fun h ↦ (disjoint_right.mp hdisj hx (mem_ball_zero_iff.mpr h)).elim
  have hcont : ContinuousOn (Function.uncurry v) (Ω ×ˢ Ico 0 1) := by
    intro ⟨x, t⟩ ⟨hxΩ, _⟩
    rcases hxΩ with hx0 | hxc
    · have hev : Function.uncurry v =ᶠ[𝓝 (x, t)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx0, mem_univ t⟩] with p hp
        exact hv_on_left p.1 hp.1 p.2
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hev : Function.uncurry v =ᶠ[𝓝 (x, t)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_ball.prod isOpen_univ).mem_nhds ⟨hxc, mem_univ t⟩] with p hp
        exact hv_on_right p.1 hp.1 p.2
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hnonneg : ∀ x ∈ Ω, ∀ t ∈ Ico 0 1, 0 ≤ v x t := fun x _ _ _ ↦ by
    dsimp only [v]; split_ifs <;> norm_num
  have hpde : ∀ x ∈ Ω, ∀ t ∈ Ioo 0 1, ContDiffAt ℝ 2 (fun y ↦ v y t) x ∧
      DifferentiableAt ℝ (v x) t ∧ 0 ≤ deriv (v x) t - Δ (fun y ↦ v y t) x := by
    intro x hx t _
    have hconst_time : DifferentiableAt ℝ (v x) t ∧ deriv (v x) t = 0 :=
      ⟨differentiableAt_const _, by simp [v]⟩
    rcases hx with hx0 | hxc
    · have hev : (fun y ↦ v y t) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hx0] with y hy using hv_on_left y hy t
      have hΔ : Δ (fun y ↦ v y t) x = 0 := by
        rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq hev, hconst_time.1,
        by rw [hconst_time.2, hΔ, sub_zero]⟩
    · have hev : (fun y ↦ v y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hxc] with y hy using hv_on_right y hy t
      have hΔ : Δ (fun y ↦ v y t) x = 0 := by
        rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq hev, hconst_time.1,
        by rw [hconst_time.2, hΔ, sub_zero]⟩
  have hnotconn : ¬IsConnected Ω := fun hconn ↦ by
    obtain ⟨x, -, hx0, hxc⟩ := hconn.isPreconnected (ball 0 1) (ball c 1) isOpen_ball isOpen_ball
      subset_rfl ⟨0, Or.inl (mem_ball_self zero_lt_one), mem_ball_self zero_lt_one⟩
      ⟨c, Or.inr (mem_ball_self zero_lt_one), mem_ball_self zero_lt_one⟩
    exact disjoint_left.mp hdisj hx0 hxc
  exact ⟨hΩopen, hcont, hnonneg, hpde,
    ⟨0, Or.inl (mem_ball_self zero_lt_one), by simp [v]⟩,
    ⟨c, Or.inr (mem_ball_self zero_lt_one), 1 / 2, ⟨by norm_num, by norm_num⟩,
      hv_on_right c (mem_ball_self zero_lt_one) (1 / 2)⟩,
    hnotconn⟩

end Witnesses

end ParabolicPDE

end

end
