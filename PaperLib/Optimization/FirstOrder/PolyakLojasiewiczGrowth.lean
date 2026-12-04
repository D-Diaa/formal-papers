/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Polyak–Łojasiewicz Modulus Bounds, Bounded-Gradient Rigidity, and Quadratic Growth

Coordinate-free geometric and regularity consequences of the Polyak–Łojasiewicz gradient dominance
inequality (`TauCeti.IsPolyakLojasiewicz`) for `L`-smooth potentials (`TauCeti.HasLipschitzGrad`)
on real inner product spaces, proved under standard Lean axioms:

1. **Stationarity equivalence and modulus bound (`μ ≤ L`)**: critical points coincide with global
   minimizers attaining `fStar` (`grad_eq_zero_iff_eq_of_isPolyakLojasiewicz`), and any nonconstant
   `L`-smooth Polyak–Łojasiewicz potential attaining `fStar` satisfies `μ ≤ L`
   (`le_of_isPolyakLojasiewicz_of_ne`).
2. **Zero-smoothness and bounded-gradient rigidity**: if `L = 0` or `‖g x‖ ≤ B` uniformly on `E`,
   any `L`-smooth Polyak–Łojasiewicz function is identically equal to `fStar`
   (`eq_of_isPolyakLojasiewicz_of_lipschitz_zero`, `eq_of_isPolyakLojasiewicz_of_norm_grad_le`).
3. **Hilbert quadratic distance growth and error bound (`Karimi–Nutini–Schmidt`)**: on complete
   inner product spaces, discrete Łojasiewicz desingularization along explicit gradient descent
   `u_{n+1} = u_n - η • g(u_n)` and the step-size limit `η → 0⁺` yield `{z | f z = fStar}.Nonempty`,
   `(μ / 2) * Metric.infDist x {z | f z = fStar} ^ 2 ≤ f x - fStar`, and
   `Metric.infDist x {z | f z = fStar} ≤ ‖g x‖ / μ`. On proper spaces this gives
   `HasQuadraticGrowthOn f Set.univ μ`, with convex converse modulus `μ / 4`.
4. **Non-vacuity and sharpness witnesses**: `TauCeti.plNonconvexWitness` is `8`-smooth, nonconvex,
   and `(1 / 32)`-quadratically growing on `ℝ`, whereas `x ↦ x ^ 4 / 4` fails
   `IsPolyakLojasiewicz μ fStar` for all `μ, fStar : ℝ`.

## Main declarations

* `Optimization.grad_eq_zero_iff_eq_of_isPolyakLojasiewicz`,
  `Optimization.le_of_isPolyakLojasiewicz_of_ne`,
  `Optimization.eq_of_isPolyakLojasiewicz_of_lipschitz_zero`,
  `Optimization.eq_of_isPolyakLojasiewicz_of_norm_grad_le`.
* `Optimization.half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz`,
  `Optimization.infDist_minimizers_le_of_isPolyakLojasiewicz`,
  `Optimization.exists_isMinOn_norm_sub_sq_le_of_isPolyakLojasiewicz`,
  `Optimization.hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz`,
  `Optimization.isPolyakLojasiewicz_of_convexOn_of_hasQuadraticGrowthOn`.
* `Optimization.hasLipschitzGrad_plNonconvexWitness`,
  `Optimization.plNonconvexQuadraticGrowth_witness`,
  `Optimization.not_isPolyakLojasiewicz_quartic`.
-/

public section

open Filter Finset Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn)

/-! ### Stationarity, `μ ≤ L` modulus bound, and bounded-gradient rigidity -/

section ModulusAndRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an `L`-smooth function satisfying `IsPolyakLojasiewicz μ fStar f g`, a point `x : E` has
vanishing gradient `g x = 0` if and only if it attains the optimal value `f x = fStar`. -/
theorem grad_eq_zero_iff_eq_of_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : g x = 0 ↔ f x = fStar :=
  ⟨hpl.apply_eq_of_eq_zero, fun hx ↦ hs.grad_eq_zero_of_isMin fun y _ ↦ hx ▸ hpl.le_apply y⟩

/-- **Polyak–Łojasiewicz modulus bound (`μ ≤ L`).** If `(f, g)` is `L`-smooth, satisfies
`IsPolyakLojasiewicz μ fStar f g`, attains `fStar` at some `xStar : E`, and is not identically
equal to `fStar`, then `μ ≤ L`. -/
theorem le_of_isPolyakLojasiewicz_of_ne {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {xStar : E} (hmin : f xStar = fStar) (hne : ∃ x : E, f x ≠ fStar) :
    μ ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hmin_on : IsMinOn f univ xStar := fun y _ ↦ hmin ▸ hpl.le_apply y
  have hpos : 0 < f x - fStar := sub_pos.2 (lt_of_le_of_ne (hpl.le_apply x) hx.symm)
  have hlow : 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
  have hupp : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
    simpa only [hmin] using hs.norm_grad_sq_le_two_mul_sub_of_isMin hmin_on x
  linarith [le_of_mul_le_mul_right (hlow.trans hupp) hpos]

/-- **Zero-smoothness rigidity under Polyak–Łojasiewicz.** If `(f, g)` is `0`-smooth (`L = 0`) and
satisfies `IsPolyakLojasiewicz μ fStar f g`, then `f x = fStar` for all `x : E`. -/
theorem eq_of_isPolyakLojasiewicz_of_lipschitz_zero {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad 0 f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    ∀ x : E, f x = fStar := by
  have hg_const : ∀ y : E, g y = g 0 := fun y ↦ by
    have hlip := hs.lipschitz y 0
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hgnorm : 0 < ‖g 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
    let t : ℝ := -((f 0 - fStar + 1) / ‖g 0‖ ^ 2)
    have hsand := hs.abs_sub_sub_inner_le 0 (t • g 0)
    rw [zero_div, zero_mul] at hsand
    have h1 : f (t • g 0) - f 0 = ⟪g 0, t • g 0 - 0⟫ :=
      sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hsand (abs_nonneg _)))
    rw [sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have ht_mul : t * ‖g 0‖ ^ 2 = -(f 0 - fStar + 1) := by
      dsimp only [t]; rw [neg_mul, div_mul_cancel₀ _ hgnorm.ne']
    linarith [hpl.le_apply (t • g 0)]
  exact fun x ↦ hpl.apply_eq_of_eq_zero ((hg_const x).trans hg0)

/-- **Bounded-gradient rigidity under Polyak–Łojasiewicz.** If `(f, g)` is `L`-smooth (`0 < L`),
satisfies `IsPolyakLojasiewicz μ fStar f g`, and has uniformly bounded gradient norm
`∀ x, ‖g x‖ ≤ B`, then `f` is identically equal to `fStar`. -/
theorem eq_of_isPolyakLojasiewicz_of_norm_grad_le {L μ fStar B : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hL : 0 < L) (hB : ∀ x : E, ‖g x‖ ≤ B) :
    ∀ x : E, f x = fStar := by
  intro x
  have hB_nonneg : 0 ≤ B := (norm_nonneg (g x)).trans (hB x)
  have hLne : L ≠ 0 := hL.ne'
  have hcoef : L⁻¹ * (2 - L⁻¹ * L) / 2 = (2 * L)⁻¹ := by field_simp; ring
  let u : ℕ → E := fun n ↦ (fun z ↦ z + L⁻¹ • g z)^[n] x
  have hu_succ : ∀ k : ℕ, u (k + 1) = u k + L⁻¹ • g (u k) := fun k ↦
    Function.iterate_succ_apply' (fun z ↦ z + L⁻¹ • g z) k x
  have hmono : ∀ k : ℕ, f x ≤ f (u k) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hasc := exact_ascent_step_ge hs L⁻¹ (u k)
      rw [← hu_succ k, hcoef] at hasc
      linarith [show 0 ≤ (2 * L)⁻¹ * ‖g (u k)‖ ^ 2 by positivity]
  by_contra hne
  have hgap_pos : 0 < f x - fStar := sub_pos.2 (lt_of_le_of_ne (hpl.le_apply x) (Ne.symm hne))
  have hc_pos : 0 < μ / L * (f x - fStar) := by have := hpl.pos; positivity
  have hbound : ∀ N : ℕ, (N : ℝ) * (μ / L * (f x - fStar)) ≤ B ^ 2 / (2 * μ) := fun N ↦ by
    have hsum := sum_norm_grad_sq_le_of_ascent hs L⁻¹ (u := u) (T := N) (fun k _ ↦ hu_succ k)
    rw [hcoef] at hsum
    have hsum_low : (N : ℝ) * (2 * μ * (f x - fStar)) ≤ ∑ k ∈ range N, ‖g (u k)‖ ^ 2 := by
      calc (N : ℝ) * (2 * μ * (f x - fStar))
          = ∑ _k ∈ range N, 2 * μ * (f x - fStar) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ range N, ‖g (u k)‖ ^ 2 := sum_le_sum fun k _ ↦
              (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono k) fStar)
                (by linarith [hpl.pos])).trans (hpl.two_mul_sub_le_norm_sq (u k))
    have hf_upp : f (u N) - fStar ≤ B ^ 2 / (2 * μ) := by
      have hBsq : ‖g (u N)‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB (u N)) 2
      exact (le_div_iff₀ (mul_pos two_pos hpl.pos)).2
        (by linarith [hpl.two_mul_sub_le_norm_sq (u N)])
    have h1 : (2 * L)⁻¹ * ((N : ℝ) * (2 * μ * (f x - fStar))) ≤ f (u N) - f x :=
      (mul_le_mul_of_nonneg_left hsum_low (by positivity)).trans hsum
    have h2 : (2 * L)⁻¹ * ((N : ℝ) * (2 * μ * (f x - fStar))) =
        (N : ℝ) * (μ / L * (f x - fStar)) := by field_simp
    linarith [sub_le_sub_left (hpl.le_apply x) (f (u N))]
  obtain ⟨N, hN⟩ := exists_nat_gt ((B ^ 2 / (2 * μ)) / (μ / L * (f x - fStar)))
  linarith [hbound N, (div_lt_iff₀ hc_pos).1 hN]

end ModulusAndRigidity

/-! ### Discrete Łojasiewicz trajectory length and Hilbert quadratic growth -/

section HilbertErrorBound

/-- One-step discrete Łojasiewicz square-root desingularization inequality along an explicit
gradient descent step `u - η • g u` for `η ∈ (0, 2 / L)`. -/
private lemma lojasiewicz_sqrt_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ fStar η : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hL : 0 < L) (hη : η ∈ Ioo 0 (2 / L)) (u : E) :
    (1 - η * L / 2) * Real.sqrt (μ / 2) * ‖(u - η • g u) - u‖ ≤
      Real.sqrt (f u - fStar) - Real.sqrt (f (u - η • g u) - fStar) := by
  have hη_pos : 0 < η := hη.1
  have hηL : η * L < 2 := (lt_div_iff₀ hL).1 hη.2
  have hfac : 0 < 1 - η * L / 2 := by linarith
  have hμ : 0 < μ := hpl.pos
  set uNext := u - η • g u
  set a := f u - fStar
  set b := f uNext - fStar
  have ha_nonneg : 0 ≤ a := hpl.sub_nonneg u
  have hb_nonneg : 0 ≤ b := hpl.sub_nonneg uNext
  by_cases hg0 : g u = 0
  · have hu_eq : uNext = u := by simp [uNext, hg0]
    simp [hu_eq, a, b]
  · have hgnorm : 0 < ‖g u‖ := norm_pos_iff.2 hg0
    have hdesc : b ≤ a - η * (1 - η * L / 2) * ‖g u‖ ^ 2 := by
      have hstep := exact_descent_step_le hs η u
      rw [show η * (2 - η * L) / 2 = η * (1 - η * L / 2) by ring] at hstep
      dsimp only [a, b, uNext]; linarith
    have hdrop_pos : 0 < η * (1 - η * L / 2) * ‖g u‖ ^ 2 := by positivity
    have ha_pos : 0 < a := by linarith
    have hsqrt_le : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
    have hdiff_ident : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha_nonneg, Real.sq_sqrt hb_nonneg]
    have hpl_sqrt : Real.sqrt (2 * μ) * Real.sqrt a ≤ ‖g u‖ := by
      have h2 := Real.sqrt_le_sqrt (hpl.two_mul_sub_le_norm_sq u)
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h2
    have hdisp : ‖uNext - u‖ = η * ‖g u‖ := by
      dsimp only [uNext]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hprod_sqrt : 2 * Real.sqrt (μ / 2) = Real.sqrt (2 * μ) := by
      have hsq : (2 * Real.sqrt (μ / 2)) ^ 2 = 2 * μ := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hmul_pl : (2 * Real.sqrt a) * ((1 - η * L / 2) * Real.sqrt (μ / 2) * (η * ‖g u‖)) ≤
        η * (1 - η * L / 2) * ‖g u‖ ^ 2 := by
      have heq1 : (2 * Real.sqrt a) * ((1 - η * L / 2) * Real.sqrt (μ / 2) * (η * ‖g u‖)) =
          η * (1 - η * L / 2) * ‖g u‖ * (Real.sqrt (2 * μ) * Real.sqrt a) := by
        rw [← hprod_sqrt]; ring
      rw [heq1, show η * (1 - η * L / 2) * ‖g u‖ ^ 2 =
        η * (1 - η * L / 2) * ‖g u‖ * ‖g u‖ by ring]
      exact mul_le_mul_of_nonneg_left hpl_sqrt (by positivity)
    rw [hdisp]
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha_pos
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * Real.sqrt a)
    calc (2 * Real.sqrt a) * ((1 - η * L / 2) * Real.sqrt (μ / 2) * (η * ‖g u‖))
        ≤ η * (1 - η * L / 2) * ‖g u‖ ^ 2 := hmul_pl
      _ ≤ a - b := by linarith
      _ = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := hdiff_ident.symm
      _ ≤ (Real.sqrt a - Real.sqrt b) * (2 * Real.sqrt a) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hsqrt_le)
      _ = (2 * Real.sqrt a) * (Real.sqrt a - Real.sqrt b) := mul_comm _ _

/-- Finite-step trajectory length bound and convergence to a global minimizer along explicit
gradient descent `u n = (fun z ↦ z - η • g z)^[n] x` on a complete inner product space. -/
private lemma exists_minimizer_norm_sub_le_of_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L μ fStar η : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hL : 0 < L) (hη : η ∈ Ioo 0 (2 / L)) (x : E) :
    ∃ xStar : E, f xStar = fStar ∧
      ‖x - xStar‖ ≤ (1 - η * L / 2)⁻¹ * Real.sqrt (2 / μ * (f x - fStar)) := by
  have hηL : η * L < 2 := (lt_div_iff₀ hL).1 hη.2
  have hfac : 0 < 1 - η * L / 2 := by linarith
  have hμ : 0 < μ := hpl.pos
  have hc_pos : 0 < (1 - η * L / 2) * Real.sqrt (μ / 2) :=
    mul_pos hfac (Real.sqrt_pos.2 (by positivity))
  let u : ℕ → E := fun n ↦ (fun z ↦ z - η • g z)^[n] x
  have hu0 : u 0 = x := rfl
  have hu_succ : ∀ k : ℕ, u (k + 1) = u k - η • g (u k) := fun k ↦
    Function.iterate_succ_apply' (fun z ↦ z - η • g z) k x
  set B : ℝ := (1 - η * L / 2)⁻¹ * Real.sqrt (2 / μ * (f x - fStar))
  have hB_eq : Real.sqrt (f x - fStar) / ((1 - η * L / 2) * Real.sqrt (μ / 2)) = B := by
    have hsqrt_div : Real.sqrt (f x - fStar) / Real.sqrt (μ / 2) =
        Real.sqrt (2 / μ * (f x - fStar)) := by
      rw [← Real.sqrt_div (hpl.sub_nonneg x), show (f x - fStar) / (μ / 2) =
        2 / μ * (f x - fStar) by ring]
    rw [mul_comm (1 - η * L / 2), div_mul_eq_div_div, hsqrt_div, div_eq_inv_mul]
  have hsum_bound : ∀ N : ℕ, ∑ k ∈ range N, dist (u k) (u (k + 1)) ≤ B := fun N ↦ by
    have htel : ((1 - η * L / 2) * Real.sqrt (μ / 2)) *
        ∑ k ∈ range N, dist (u k) (u (k + 1)) ≤ Real.sqrt (f x - fStar) := by
      rw [mul_sum]
      calc ∑ k ∈ range N, (1 - η * L / 2) * Real.sqrt (μ / 2) * dist (u k) (u (k + 1))
          ≤ ∑ k ∈ range N,
              (Real.sqrt (f (u k) - fStar) - Real.sqrt (f (u (k + 1)) - fStar)) := by
                refine sum_le_sum fun k _ ↦ ?_
                rw [dist_comm, dist_eq_norm, hu_succ k]
                exact lojasiewicz_sqrt_step_le hs hpl hL hη (u k)
        _ = Real.sqrt (f (u 0) - fStar) - Real.sqrt (f (u N) - fStar) :=
              sum_range_sub' (fun k ↦ Real.sqrt (f (u k) - fStar)) N
        _ ≤ Real.sqrt (f x - fStar) := by
              rw [hu0]; linarith [Real.sqrt_nonneg (f (u N) - fStar)]
    rwa [← hB_eq, le_div_iff₀ hc_pos, mul_comm]
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_bound))
  have hdist_N : ∀ N : ℕ, dist x (u N) ≤ B := fun N ↦
    (dist_le_range_sum_dist u N).trans (hsum_bound N)
  have hnorm_le : ‖x - xStar‖ ≤ B := by
    rw [← dist_eq_norm]
    exact le_of_tendsto (tendsto_const_nhds.dist hxStar_lim) (Filter.Eventually.of_forall hdist_N)
  have hrate := fun k ↦ TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hL
    hs.apply_le_add_inner_add_div_norm_sq hpl hη x k
  set r := 1 - 2 * μ * η * (1 - η * L / 2)
  have hr_lt_one : r < 1 := by dsimp only [r]; linarith [(hrate 0).1]
  have hf_lim : Tendsto (fun k ↦ f (u k) - fStar) atTop (𝓝 (f xStar - fStar)) :=
    ((hs.continuous.tendsto xStar).comp hxStar_lim).sub_const fStar
  have hf_zero : f xStar = fStar := by
    rcases (hpl.sub_nonneg x).eq_or_lt with hx0 | hx_pos
    · have h0 : ∀ k : ℕ, f (u k) - fStar = 0 := fun k ↦ by
        have hle := (hrate k).2.2
        rw [← hx0, mul_zero] at hle
        exact le_antisymm hle (hrate k).2.1
      exact sub_eq_zero.1 (tendsto_nhds_unique hf_lim (by simpa only [h0] using tendsto_const_nhds))
    · have hr_nonneg : 0 ≤ r := by
        have h1 := (hrate 1).2.2
        rw [pow_one] at h1
        exact nonneg_of_mul_nonneg_left ((hrate 1).2.1.trans h1) hx_pos
      have hpow0 : Tendsto (fun k : ℕ ↦ r ^ k * (f x - fStar)) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const (f x - fStar)
      have hsqz : Tendsto (fun k ↦ f (u k) - fStar) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
          (fun k ↦ (hrate k).2.1) (fun k ↦ (hrate k).2.2)
      exact sub_eq_zero.1 (tendsto_nhds_unique hf_lim hsqz)
  exact ⟨xStar, hf_zero, hnorm_le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minimizer existence and quadratic distance growth under Polyak–Łojasiewicz**
(`Karimi–Nutini–Schmidt`). On a complete real inner product space `E`, if `(f, g)` is `L`-smooth
and satisfies `IsPolyakLojasiewicz μ fStar f g`, then `{z : E | f z = fStar}` is nonempty and every
`x : E` satisfies `(μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar`. -/
theorem half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz [CompleteSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    ({z : E | f z = fStar}).Nonempty ∧
      ∀ x : E, (μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar := by
  set S : Set E := {z : E | f z = fStar}
  rcases hs.nonneg.eq_or_lt with hL0 | hL
  · have hall : ∀ z : E, f z = fStar := eq_of_isPolyakLojasiewicz_of_lipschitz_zero (hL0 ▸ hs) hpl
    refine ⟨⟨0, hall 0⟩, fun x ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem (hall x : x ∈ S), zero_pow two_ne_zero, mul_zero]
    exact hpl.sub_nonneg x
  · have hη_mid : 1 / L ∈ Ioo 0 (2 / L) := ⟨by positivity, div_lt_div_of_pos_right one_lt_two hL⟩
    obtain ⟨x₀, hx₀, -⟩ := exists_minimizer_norm_sub_le_of_step hs hpl hL hη_mid 0
    refine ⟨⟨x₀, hx₀⟩, fun x ↦ ?_⟩
    set R := Real.sqrt (2 / μ * (f x - fStar))
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, Metric.infDist x S ≤ (1 - η * L / 2)⁻¹ * R := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos two_pos hL)] with η hη
      obtain ⟨xStar, hxStar, hnorm⟩ := exists_minimizer_norm_sub_le_of_step hs hpl hL hη x
      exact (Metric.infDist_le_dist_of_mem (hxStar : xStar ∈ S)).trans (by rwa [dist_eq_norm])
    have hcont : ContinuousAt (fun η : ℝ ↦ (1 - η * L / 2)⁻¹ * R) 0 :=
      (ContinuousAt.inv₀
        (continuousAt_const.sub ((continuousAt_id.mul continuousAt_const).div_const 2))
        (by norm_num)).mul continuousAt_const
    have hlim : Tendsto (fun η : ℝ ↦ (1 - η * L / 2)⁻¹ * R) (𝓝[>] 0) (𝓝 R) := by
      have hw : ContinuousWithinAt (fun η : ℝ ↦ (1 - η * L / 2)⁻¹ * R) (Ioi 0) 0 :=
        hcont.continuousWithinAt
      simpa using hw.tendsto
    have hinf_le : Metric.infDist x S ≤ R := ge_of_tendsto hlim hev
    have hμ : 0 < μ := hpl.pos
    have hsq : Metric.infDist x S ^ 2 ≤ 2 / μ * (f x - fStar) := by
      have h := pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
      rwa [Real.sq_sqrt (mul_nonneg (by positivity) (hpl.sub_nonneg x))] at h
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ μ / 2)
    have hrhs : (μ / 2) * (2 / μ * (f x - fStar)) = f x - fStar := by
      have hμne : μ ≠ 0 := hμ.ne'; field_simp
    rwa [hrhs] at hmul

/-- **Polyak–Łojasiewicz metric error bound.** On a complete real inner product space `E`, every
`L`-smooth pair `(f, g)` satisfying `IsPolyakLojasiewicz μ fStar f g` obeys the gradient error
bound `Metric.infDist x {z | f z = fStar} ≤ ‖g x‖ / μ` for all `x : E`. -/
theorem infDist_minimizers_le_of_isPolyakLojasiewicz [CompleteSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) :
    Metric.infDist x {z : E | f z = fStar} ≤ ‖g x‖ / μ := by
  have hμ : 0 < μ := hpl.pos
  have hqg := (half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz hs hpl).2 x
  have hsq : μ ^ 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ ‖g x‖ ^ 2 := by
    nlinarith [hpl.two_mul_sub_le_norm_sq x]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le,
    Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact (le_div_iff₀ hμ).2 (by linarith)

/-- **Attained nearest-minimizer quadratic growth on proper inner product spaces.** When `E` is a
proper real inner product space, every `L`-smooth function satisfying
`IsPolyakLojasiewicz μ fStar f g` admits for each `x : E` a global minimizer `xStar : E` with
`f xStar = fStar` and `(μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - fStar`. -/
theorem exists_isMinOn_norm_sub_sq_le_of_isPolyakLojasiewicz [ProperSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) :
    ∃ xStar : E, f xStar = fStar ∧ IsMinOn f univ xStar ∧
      (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - fStar := by
  set S : Set E := {z : E | f z = fStar}
  obtain ⟨hne, hqg⟩ := half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz hs hpl
  obtain ⟨xStar, hxStarS, hdist⟩ :=
    (isClosed_eq hs.continuous continuous_const).exists_infDist_eq_dist hne x
  refine ⟨xStar, hxStarS, fun y _ ↦ hxStarS ▸ hpl.le_apply y, ?_⟩
  rw [← dist_eq_norm, ← hdist]
  exact hqg x

/-- **Polyak–Łojasiewicz implies global `μ`-quadratic growth on proper inner product spaces.** If
`E` is a proper real inner product space, `(f, g)` is `L`-smooth, and
`IsPolyakLojasiewicz μ fStar f g` holds, then `HasQuadraticGrowthOn f Set.univ μ`. -/
theorem hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz [ProperSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    HasQuadraticGrowthOn f univ μ := by
  refine ⟨hpl.pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
  obtain ⟨xStar, hxStar_eq, hmin, hgrowth⟩ :=
    exists_isMinOn_norm_sub_sq_le_of_isPolyakLojasiewicz hs hpl x
  exact ⟨xStar, mem_univ xStar, fun y hy ↦ hmin hy, hxStar_eq.symm ▸ hgrowth⟩

/-- **Convex converse (`HasQuadraticGrowthOn` implies `IsPolyakLojasiewicz`).** For a globally
convex differentiable function `f : E → ℝ` with gradient field `g` and `μ`-quadratic growth on
`Set.univ`, choosing any global minimizer `xStar` (`∀ y, f xStar ≤ f y`) yields
`IsPolyakLojasiewicz (μ / 4) (f xStar) f g`. -/
theorem isPolyakLojasiewicz_of_convexOn_of_hasQuadraticGrowthOn {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hQG : HasQuadraticGrowthOn f univ μ) {xStar : E} (hmin : ∀ y : E, f xStar ≤ f y) :
    TauCeti.IsPolyakLojasiewicz (μ / 4) (f xStar) f g := by
  have hμ : 0 < μ := hQG.pos
  refine ⟨by positivity, fun x ↦ ⟨hmin x, ?_⟩⟩
  obtain ⟨xBar, -, hmin_bar, hgrowth⟩ := hQG.exists_isMinOn (mem_univ x)
  have hf_eq : f xBar = f xStar := le_antisymm (hmin_bar xStar (mem_univ xStar)) (hmin xBar)
  have hsupp : f x - f xBar ≤ ⟪g x, x - xBar⟫ := by
    have h := hconv.add_inner_le_of_hasFDerivAt (hd x) xBar
    rw [show xBar - x = -(x - xBar) by abel, inner_neg_right] at h; linarith
  have hcs : f x - f xBar ≤ ‖g x‖ * ‖x - xBar‖ :=
    hsupp.trans (real_inner_le_norm (g x) (x - xBar))
  have hsq : 0 ≤ (μ / 2 * ‖x - xBar‖ - ‖g x‖) ^ 2 := sq_nonneg _
  have hmul_qg : μ ^ 2 / 4 * ‖x - xBar‖ ^ 2 ≤ μ / 2 * (f x - f xBar) := by
    nlinarith [mul_le_mul_of_nonneg_left hgrowth (by positivity : 0 ≤ μ / 2)]
  have h_ineq : μ * (f x - f xBar) ≤ μ * (‖g x‖ * ‖x - xBar‖) :=
    mul_le_mul_of_nonneg_left hcs hμ.le
  rw [← hf_eq]
  nlinarith

end HilbertErrorBound

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Helper converting a scalar `HasDerivAt` on `ℝ` into `HasFDerivAt` with `innerSL ℝ`. -/
private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasFDerivAt f (innerSL ℝ d) x :=
  h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply, mul_comm])

/-- The nonconvex Polyak–Łojasiewicz potential `TauCeti.plNonconvexWitness`
(`t ↦ t ^ 2 + 3 * Real.sin t ^ 2`) has `8`-Lipschitz gradient `t ↦ 2 * t + 3 * Real.sin (2 * t)`. -/
theorem hasLipschitzGrad_plNonconvexWitness :
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness
      (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) := by
  refine ⟨by norm_num,
    fun t ↦ hasFDerivAt_innerSL_of_hasDerivAt (TauCeti.hasDerivAt_plNonconvexWitness t),
    fun x y ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show (2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y)) =
      2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) by ring]
  have htri := abs_add_le (2 * (x - y)) (3 * (Real.sin (2 * x) - Real.sin (2 * y)))
  have h1 : |2 * (x - y)| = 2 * |x - y| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
  have h2 : |3 * (Real.sin (2 * x) - Real.sin (2 * y))| ≤ 6 * |x - y| := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hsin := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
    have h2xy : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    rw [h2xy] at hsin
    linarith
  linarith

/-- **Nonconvex quadratic-growth witness.** `TauCeti.plNonconvexWitness`
(`t ↦ t ^ 2 + 3 * Real.sin t ^ 2`) satisfies `(1 / 32)`-quadratic growth on `Set.univ` yet is not
convex on `Set.univ`. -/
theorem plNonconvexQuadraticGrowth_witness :
    HasQuadraticGrowthOn TauCeti.plNonconvexWitness univ (1 / 32) ∧
      ¬ ConvexOn ℝ univ TauCeti.plNonconvexWitness :=
  ⟨hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz hasLipschitzGrad_plNonconvexWitness
    TauCeti.isPolyakLojasiewicz_plNonconvexWitness, TauCeti.not_convexOn_plNonconvexWitness⟩

/-- **Quartic sharpness counterexample.** The smooth convex potential `x ↦ x ^ 4 / 4` on `ℝ` with
gradient `x ↦ x ^ 3` fails `IsPolyakLojasiewicz μ fStar` for every `μ, fStar : ℝ`. -/
theorem not_isPolyakLojasiewicz_quartic (μ fStar : ℝ) :
    ¬ TauCeti.IsPolyakLojasiewicz μ fStar (fun x : ℝ ↦ x ^ 4 / 4) (fun x : ℝ ↦ x ^ 3) := by
  intro hpl
  have hμ : 0 < μ := hpl.pos
  have hf0 : fStar = 0 := by
    have h0 := hpl.apply_eq_of_eq_zero (x := 0) (by norm_num)
    linarith [show (0 : ℝ) ^ 4 / 4 = 0 by norm_num]
  let x : ℝ := Real.sqrt (μ / 4)
  have hx_sq : x ^ 2 = μ / 4 := Real.sq_sqrt (by positivity)
  have hle := hpl.two_mul_sub_le_norm_sq x
  rw [hf0, sub_zero, Real.norm_eq_abs, sq_abs,
    show x ^ 4 = (x ^ 2) ^ 2 by ring, show (x ^ 3) ^ 2 = (x ^ 2) ^ 3 by ring, hx_sq] at hle
  nlinarith [pow_pos hμ 3]

end Witnesses

end Optimization

end
