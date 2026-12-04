/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KrylovDirectionDecomp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Krylov Boundary $C^{1,\gamma}$ Regularity on the Unit Ball

Self-contained pure-proof under standard Lean axioms of Krylov's boundary Hölder gradient estimate
(boundary Harnack
oscillation decay of $w / d$, where $d(x) = (1 - \|x\|^2) / 2$) for linear uniformly elliptic
non-divergence equations on the unit ball $B_1(0) \subseteq \mathbb{R}^{n+1}$, with no boundary
flattening:

1. **Quadratic defining function** (`ballDist`): $d(x) = (1 - \|x\|^2)/2$ satisfies
   $L d = -\mathrm{tr}(a)$ and $L(d^2) = 2 x^\top a x - 2 d\,\mathrm{tr}(a) \ge \lambda / 2$ near
   $\partial B_1$.
2. **Global linear barrier** (`abs_div_ballDist_le_of_ball_pde`): $|w(x)| \le (K / \lambda) d(x)$
   when $w = 0$ on $\partial B_1$ and $|L w| \le K$ on $B_1$.
3. **Two-step boundary Harnack** (`exists_boundary_harnack_ball`): combines the Krylov–Safonov
   density-to-infimum lemma (`exists_density_inf_bound_ball`) on an interior ball with the Hopf
   Gaussian barrier (`sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq`) plus the $O(r)$
   quadratic barrier $d^2 - r d$ on tangent annuli.
4. **Boundary $C^{1,\gamma}$ oscillation decay** (`exists_ball_boundary_limit_holder`):
   iterates the oscillation decay of $w / d$ near every $q \in \partial B_1$ to construct the
   boundary normal-derivative limit $\ell(q)$ with uniform $C^{\gamma_b}$ control.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Defining Function `ballDist` and Its Elliptic Operators -/

/-- Smooth quadratic defining function `d(x) = (1 - ‖x‖²) / 2` of the unit ball `B₁(0)`. -/
def ballDist (x : E) : ℝ := (1 - ‖x‖ ^ 2) / 2

theorem ballDist_def (x : E) : ballDist x = (1 - ‖x‖ ^ 2) / 2 := by rfl

theorem ballDist_eq_zero_of_mem_sphere {x : E} (hx : x ∈ sphere (0 : E) 1) :
    ballDist x = 0 := by
  rw [mem_sphere_zero_iff_norm] at hx
  simp [ballDist, hx]

theorem ballDist_pos_of_mem_ball {x : E} (hx : x ∈ ball (0 : E) 1) :
    0 < ballDist x := by
  rw [mem_ball_zero_iff] at hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  simp only [ballDist]; linarith

theorem ballDist_nonneg_of_mem_closedBall {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    0 ≤ ballDist x := by
  rw [mem_closedBall_zero_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  simp only [ballDist]; linarith

theorem ballDist_le_one_sub_norm {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    ballDist x ≤ 1 - ‖x‖ := by
  rw [mem_closedBall_zero_iff] at hx
  simp only [ballDist]
  nlinarith [norm_nonneg x]

theorem half_one_sub_norm_le_ballDist {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    (1 - ‖x‖) / 2 ≤ ballDist x := by
  rw [mem_closedBall_zero_iff] at hx
  simp only [ballDist]
  nlinarith [norm_nonneg x]

theorem contDiff_ballDist : ContDiff ℝ 2 (ballDist (n := n)) := by
  have hsq : ContDiff ℝ 2 (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact (contDiff_const.sub hsq).div_const 2

theorem hasFDerivAt_ballDist (x : E) :
    HasFDerivAt (ballDist (n := n)) (-(innerSL ℝ x)) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (h1.const_sub (1 : ℝ)).mul_const ((2 : ℝ)⁻¹)
  have hfun : (fun z : E => (1 - ‖z‖ ^ 2) * (2 : ℝ)⁻¹) = ballDist := by
    funext z; simp [ballDist, div_eq_mul_inv]
  rw [hfun] at h2
  convert h2 using 1
  ext v
  simp [innerSL_apply_apply]

private theorem fderiv_ballDist_eq :
    _root_.fderiv ℝ (ballDist (n := n)) = fun x => -(innerSL ℝ x) :=
  funext fun x => (hasFDerivAt_ballDist x).fderiv

private theorem fderiv_fderiv_ballDist_apply (x v w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (ballDist (n := n))) x v w = -⟪v, w⟫ := by
  rw [fderiv_ballDist_eq]
  have hlin : HasFDerivAt (fun z : E => -(innerSL ℝ z))
      (-(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x :=
    (-(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt
  rw [hlin.fderiv]
  rfl

private theorem sum_mul_fderiv_fderiv_ballDist (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : E) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      A i j * _root_.fderiv ℝ (_root_.fderiv ℝ (ballDist (n := n))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = -A.trace := by
  simp only [fderiv_fderiv_ballDist_apply, EuclideanSpace.inner_single_right,
    PiLp.ofLp_single, Pi.single_apply, mul_neg, Finset.sum_neg_distrib, Matrix.trace, Matrix.diag]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_mul_fderiv_fderiv_ballDist_sq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : E) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      A i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z : E => (ballDist z) ^ 2)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * A.toQuadraticForm' x - 2 * ballDist x * A.trace := by
  have hd1 : _root_.fderiv ℝ (fun z : E => (ballDist z) ^ 2) =
      fun z => (-2 * ballDist z) • innerSL ℝ z := by
    funext z
    have h := (hasFDerivAt_ballDist z).pow 2
    rw [h.fderiv]
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_neg, Pi.neg_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have hd2 : ∀ i j : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z : E => (ballDist z) ^ 2)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * (x i * x j) - 2 * ballDist x * (if i = j then 1 else 0) := fun i j => by
    rw [hd1]
    have hscalar : HasFDerivAt (fun z : E => -2 * ballDist z)
        ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasFDerivAt_ballDist x).const_mul (-2 : ℝ)
      convert h using 1
      ext v; simp [innerSL_apply_apply]
    have hvec : HasFDerivAt (fun z : E => innerSL ℝ z) (innerSL ℝ) x :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
    have hprod : HasFDerivAt (fun z : E => (-2 * ballDist z) • innerSL ℝ z) _ x :=
      hscalar.smul hvec
    rw [hprod.fderiv]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right]
    have h_inner :
        innerSL ℝ (EuclideanSpace.single i (1 : ℝ) : E) (EuclideanSpace.single j 1) =
          if i = j then 1 else 0 := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_right, PiLp.ofLp_single,
        Pi.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [h_inner]
    simp only [starRingEnd_apply, star_trivial, one_mul]
    ring
  simp_rw [hd2, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem fderiv_fderiv_linear_comb {f g : E → ℝ} {x : E} {c d : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (fun t => c * f t + d * g t)) x u v =
      c * _root_.fderiv ℝ (_root_.fderiv ℝ f) x u v +
      d * _root_.fderiv ℝ (_root_.fderiv ℝ g) x u v := by
  have hd1 : _root_.fderiv ℝ (fun t => c * f t + d * g t) =ᶠ[𝓝 x]
      fun t => c • _root_.fderiv ℝ f t + d • _root_.fderiv ℝ g t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t hft hgt
    have h1 := hft.differentiableAt (by norm_num)
    have h2 := hgt.differentiableAt (by norm_num)
    exact ((h1.hasFDerivAt.const_mul c).fun_add (h2.hasFDerivAt.const_mul d)).fderiv
  have hf2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg2 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd2 : HasFDerivAt (fun t => c • _root_.fderiv ℝ f t + d • _root_.fderiv ℝ g t)
      (c • _root_.fderiv ℝ (_root_.fderiv ℝ f) x + d • _root_.fderiv ℝ (_root_.fderiv ℝ g) x) x :=
    (hf2.hasFDerivAt.const_smul c).add (hg2.hasFDerivAt.const_smul d)
  rw [hd1.fderiv_eq, hd2.fderiv]
  simp [smul_eq_mul]

private theorem sum_mul_fderiv_fderiv_linear_comb (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {f g : E → ℝ} {x : E} {c d : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      A i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun t => c * f t + d * g t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    c * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      A i j * _root_.fderiv ℝ (_root_.fderiv ℝ f) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    d * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      A i j * _root_.fderiv ℝ (_root_.fderiv ℝ g) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  simp_rw [fderiv_fderiv_linear_comb hf hg, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem trace_bounds_of_elliptic {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hlow : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hup : ∀ η ξ : E, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    (n + 1 : ℝ) * lam ≤ A.trace ∧ A.trace ≤ (n + 1 : ℝ) * Lam := by
  have hdiag : ∀ i : Fin (n + 1), lam ≤ A i i ∧ A i i ≤ Lam := fun i => by
    set e : E := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hqf : A.toQuadraticForm' e = A i i := by
      simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, e, PiLp.ofLp_single,
        Pi.single_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 := hlow e
    have h2 := hup e e
    rw [he, one_pow, mul_one, hqf] at h1
    rw [he, mul_one, mul_one] at h2
    have h2' : A i i ≤ Lam := by
      rw [← Matrix.toQuadraticForm'_apply, hqf] at h2
      exact (le_abs_self _).trans h2
    exact ⟨h1, h2'⟩
  constructor
  · calc (n + 1 : ℝ) * lam = ∑ _i : Fin (n + 1), lam := by simp
      _ ≤ ∑ i : Fin (n + 1), A i i := Finset.sum_le_sum fun i _ => (hdiag i).1
      _ = A.trace := rfl
  · calc A.trace = ∑ i : Fin (n + 1), A i i := rfl
      _ ≤ ∑ _i : Fin (n + 1), Lam := Finset.sum_le_sum fun i _ => (hdiag i).2
      _ = (n + 1 : ℝ) * Lam := by simp

private theorem sum_mul_fderiv_fderiv_quadBarrier_ge {κ lam Lam r K : ℝ} {q z : E}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hLam : Lam ≤ κ * lam)
    (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hrκ : r ≤ 1 / (4 * (n + 1 : ℝ) * κ)) (hK : 0 ≤ K)
    (hq : q ∈ sphere (0 : E) 1) (hz_ball : z ∈ ball (0 : E) 1) (hz_q : z ∈ ball q r)
    (hlow : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hup : ∀ η ξ : E, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    K ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      A i j * _root_.fderiv ℝ (_root_.fderiv ℝ
        (fun t : E => (2 * K / lam) * ((ballDist t) ^ 2 - r * ballDist t))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hfun : (fun t : E => (2 * K / lam) * ((ballDist t) ^ 2 - r * ballDist t)) =
      (fun t : E => (2 * K / lam) * (ballDist t) ^ 2 + (-(2 * K / lam * r)) * ballDist t) := by
    funext t; ring
  rw [hfun, sum_mul_fderiv_fderiv_linear_comb A (contDiff_ballDist.pow 2).contDiffAt
    contDiff_ballDist.contDiffAt, sum_mul_fderiv_fderiv_ballDist_sq, sum_mul_fderiv_fderiv_ballDist]
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hzq' : ‖z - q‖ < r := by simpa [mem_ball, dist_eq_norm] using hz_q
  have hz_norm_ge : 3 / 4 ≤ ‖z‖ := by
    have htri := norm_sub_norm_le q z
    rw [hq_norm, norm_sub_rev] at htri
    linarith
  have hqf_ge : lam * (1 / 2) ≤ A.toQuadraticForm' z := by
    have hsq : (1 / 2 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsq hlam.le).trans (hlow z)
  have htr_bounds := trace_bounds_of_elliptic hlow hup
  have htr_nn : 0 ≤ A.trace := by
    have : 0 ≤ (n + 1 : ℝ) * lam := by positivity
    linarith [htr_bounds.1]
  have htr_up : A.trace ≤ (n + 1 : ℝ) * (κ * lam) :=
    htr_bounds.2.trans (mul_le_mul_of_nonneg_left hLam (by positivity))
  have hd_le_r : ballDist z ≤ r := by
    have h1 := ballDist_le_one_sub_norm (ball_subset_closedBall hz_ball)
    have h2 := norm_sub_norm_le q z
    rw [hq_norm, norm_sub_rev] at h2
    linarith
  have h2dtr : 2 * ballDist z * A.trace ≤ lam / 2 := by
    have h1 : 2 * r * ((n + 1 : ℝ) * (κ * lam)) ≤ lam / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hrκ
        (by positivity : (0 : ℝ) ≤ 2 * (n + 1 : ℝ) * κ * lam)
      have hsimp : 1 / (4 * (n + 1 : ℝ) * κ) * (2 * (n + 1 : ℝ) * κ * lam) = lam / 2 := by
        field_simp [(by positivity : (n + 1 : ℝ) ≠ 0), hκ.ne']
        ring
      linarith
    calc 2 * ballDist z * A.trace
        ≤ 2 * r * A.trace :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_r (by norm_num)) htr_nn
      _ ≤ 2 * r * ((n + 1 : ℝ) * (κ * lam)) := mul_le_mul_of_nonneg_left htr_up (by positivity)
      _ ≤ lam / 2 := h1
  have hbracket : lam / 2 ≤ 2 * A.toQuadraticForm' z - 2 * ballDist z * A.trace + r * A.trace := by
    have hrtr : 0 ≤ r * A.trace := mul_nonneg hr.le htr_nn
    linarith
  have heq : (2 * K / lam) * (2 * A.toQuadraticForm' z - 2 * ballDist z * A.trace) +
      -(2 * K / lam * r) * -A.trace =
      (2 * K / lam) * (2 * A.toQuadraticForm' z - 2 * ballDist z * A.trace + r * A.trace) := by
    ring
  rw [heq]
  calc K = (2 * K / lam) * (lam / 2) := by field_simp [hlam.ne']
    _ ≤ (2 * K / lam) * (2 * A.toQuadraticForm' z - 2 * ballDist z * A.trace + r * A.trace) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)

/-! ### 2. Global Linear Barrier on `B₁(0)` -/

/-- If `w = 0` on `∂B₁(0)` and `|∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ w| ≤ K` on `B₁(0)` for a uniformly elliptic matrix
`a` with lower constant `lam`, then `|w(x)| ≤ (K / lam) * ballDist x` on `closedBall 0 1`. -/
theorem abs_le_div_mul_ballDist_of_ball_pde {lam Lam K : ℝ} (hK : 0 ≤ K)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {w : E → ℝ}
    (ha : UniformlyEllipticOn (ball (0 : E) 1) a lam Lam)
    (hcont : ContinuousOn w (closedBall (0 : E) 1)) (hw : ContDiffOn ℝ 2 w (ball (0 : E) 1))
    (hbdry : ∀ q ∈ sphere (0 : E) 1, w q = 0)
    (hpde : ∀ x ∈ ball (0 : E) 1, |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K) :
    ∀ x ∈ closedBall (0 : E) 1, |w x| ≤ (K / lam) * ballDist x := by
  have ha' := uniformlyEllipticOn_iff.1 ha
  have hlam : 0 < lam := ha.pos
  have hint_eq : interior (closedBall (0 : E) 1) = ball (0 : E) 1 :=
    interior_closedBall 0 one_ne_zero
  have hfr_eq : frontier (closedBall (0 : E) 1) = sphere (0 : E) 1 :=
    frontier_closedBall 0 one_ne_zero
  have hside : ∀ (s : ℝ), |s| = 1 →
      ∀ x ∈ closedBall (0 : E) 1, 0 ≤ s * w x + (K / lam) * ballDist x := by
    intro s hs
    let f : E → ℝ := fun z => s * w z + (K / lam) * ballDist z
    refine ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier
      (K := closedBall (0 : E) 1) (a := a) (b := fun _ => (0 : E)) (c := fun _ => (0 : ℝ))
      (f := f) (lam := lam) (β := 0) (m := 0) (isCompact_closedBall 0 1) hlam
      (fun x hx ξ => by rw [hint_eq] at hx; exact (ha'.2.2 hx).1 ξ)
      (fun _ _ => by simp) (fun _ _ => le_rfl) le_rfl
      ((continuousOn_const.mul hcont).add
        (continuousOn_const.mul contDiff_ballDist.continuous.continuousOn))
      (fun x hx => by
        rw [hint_eq] at hx
        exact (contDiffAt_const.mul (hw.contDiffAt (isOpen_ball.mem_nhds hx))).add
          (contDiffAt_const.mul contDiff_ballDist.contDiffAt))
      (fun x hx => by
        rw [hint_eq] at hx
        simp only [map_zero, add_zero, zero_mul]
        rw [sum_mul_fderiv_fderiv_linear_comb (a x) (hw.contDiffAt (isOpen_ball.mem_nhds hx))
          contDiff_ballDist.contDiffAt, sum_mul_fderiv_fderiv_ballDist]
        have htr := (trace_bounds_of_elliptic (ha'.2.2 hx).1 (ha'.2.2 hx).2).1
        have htr_ge : lam ≤ (a x).trace := by
          have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        have hsw : s * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ w) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ K := by
          calc s * _ ≤ |s * _| := le_abs_self _
            _ = |s| * |_| := abs_mul _ _
            _ = |_| := by rw [hs, one_mul]
            _ ≤ K := hpde x hx
        have hK_le : K ≤ (K / lam) * (a x).trace := by
          calc K = (K / lam) * lam := (div_mul_cancel₀ K hlam.ne').symm
            _ ≤ (K / lam) * (a x).trace := mul_le_mul_of_nonneg_left htr_ge (by positivity)
        linarith)
      (fun q hq => by
        rw [hfr_eq] at hq
        simp [f, hbdry q hq, ballDist_eq_zero_of_mem_sphere hq])
  intro x hx
  have h1 := hside 1 (by norm_num) x hx
  have h2 := hside (-1) (by norm_num) x hx
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### 3. Two-Step Boundary Harnack Inequality on `B₁(0)` -/

/-- **Two-step Krylov boundary Harnack inequality on the unit ball**:
Given `κ > 0`, there exist `r₀ ∈ (0, 1/4]` and constants `c₂, C₂ > 0` depending only on `n, κ`
such that for any `q ∈ ∂B₁(0)`, `r ∈ (0, r₀]`, and `u ∈ C(closedBall 0 1) ∩ C²(ball 0 1)`
nonnegative on `ball 0 1 ∩ ball q r` solving `L u ≤ K` there:
if `u ≥ δ r` on at least half of `ball ((1 - r/2) q) (r / (16 √(n + 1)))`, then
`u x / ballDist x ≥ c₂ δ - C₂ (r K / lam)` for all `x ∈ ball 0 1 ∩ ball q (r / 32)`. -/
theorem exists_boundary_harnack_ball {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r₀ c₂ C₂ : ℝ), 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ ⦃lam Lam r K δ : ℝ⦄ ⦃q : E⦄
        ⦃a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ⦄ ⦃u : E → ℝ⦄,
        q ∈ sphere (0 : E) 1 → 0 < r → r ≤ r₀ → 0 ≤ K → 0 ≤ δ →
        UniformlyEllipticOn (ball (0 : E) 1) a lam Lam → Lam ≤ κ * lam →
        ContinuousOn u (closedBall (0 : E) 1) → ContDiffOn ℝ 2 u (ball (0 : E) 1) →
        (∀ x ∈ ball (0 : E) 1 ∩ ball q r, 0 ≤ u x) →
        (∀ x ∈ ball (0 : E) 1 ∩ ball q r,
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ u) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K) →
        ENNReal.ofReal (1 / 2) * volume (ball ((1 - r / 2) • q) (r / (16 * √(n + 1 : ℝ)))) ≤
          volume ({x | δ * r ≤ u x} ∩ ball ((1 - r / 2) • q) (r / (16 * √(n + 1 : ℝ)))) →
        ∀ x ∈ ball (0 : E) 1 ∩ ball q (r / 32),
          c₂ * δ - C₂ * (r * K / lam) ≤ u x / ballDist x := by
  obtain ⟨cDens, cRhs, hcDens, hcRhs, hKS⟩ :=
    exists_density_inf_bound_ball (n := n) hκ (by norm_num : (0 : ℝ) < 1 / 2)
  set r₀ : ℝ := min (1 / 4) (1 / (4 * (n + 1 : ℝ) * κ))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr₀_κ : r₀ ≤ 1 / (4 * (n + 1 : ℝ) * κ) := min_le_right _ _
  set β : ℝ := 72 * ((n + 1 : ℝ) * κ + 1)
  have hβ_pos : 0 < β := by positivity
  set expDiff : ℝ := Real.exp (-β / 144) - Real.exp (-β)
  have hexpDiff_pos : 0 < expDiff := by
    simp only [expDiff]
    have hlt : -β < -β / 144 := by linarith
    linarith [Real.exp_lt_exp.2 hlt]
  set cHopf : ℝ := (β * Real.exp (-β)) / (6 * (3 / 8) * expDiff)
  have hcHopf_pos : 0 < cHopf := by positivity
  set c₂ : ℝ := cHopf * cDens
  set C₂ : ℝ := cHopf * (cRhs / 4) + 2
  refine ⟨r₀, c₂, C₂, hr₀_pos, hr₀_le, by positivity, by positivity, ?_⟩
  intro lam Lam r K δ q a u hq hr hr_le hK hδ ha hLam hcont hu hu_nn hu_super hdens x hx
  have ha' := uniformlyEllipticOn_iff.1 ha
  have hlam : 0 < lam := ha.pos
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  -- Step 1: Interior density-to-infimum on `ball y_r (r / 2) ⊆ ball 0 1 ∩ ball q r`.
  set y_r : E := (1 - r / 2) • q
  have hyr_norm : ‖y_r‖ = 1 - r / 2 := by
    rw [show y_r = (1 - r / 2) • q from rfl, norm_smul, hq_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hyr_q : ‖y_r - q‖ = r / 2 := by
    have h1 : y_r - q = (-(r / 2)) • q := by simp only [y_r, sub_smul, one_smul]; module
    rw [h1, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
  have hball_yr_sub : ball y_r (r / 2) ⊆ ball (0 : E) 1 ∩ ball q r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖z - y_r‖ + ‖y_r‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - y_r) y_r
      linarith
    · rw [mem_ball, dist_eq_norm]
      have htri : ‖z - q‖ ≤ ‖z - y_r‖ + ‖y_r - q‖ := by
        simpa [dist_eq_norm] using dist_triangle z y_r q
      linarith
  have hcl_yr_sub : closedBall y_r (r / 2) ⊆ closedBall (0 : E) 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have htri : ‖z‖ ≤ ‖z - y_r‖ + ‖y_r‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - y_r) y_r
    linarith
  have hu_nn_cl : ∀ z ∈ closedBall y_r (r / 2), 0 ≤ u z := by
    have hcl_eq : closedBall y_r (r / 2) = closure (ball y_r (r / 2)) :=
      (closure_ball y_r (half_pos hr).ne').symm
    intro z hz
    rw [hcl_eq] at hz
    have hcont_cl : ContinuousOn u (closedBall y_r (r / 2)) := hcont.mono hcl_yr_sub
    have hge_ball : ∀ t ∈ ball y_r (r / 2), (0 : ℝ) ≤ u t := fun t ht => hu_nn t (hball_yr_sub ht)
    rw [← hcl_eq] at hz
    have hmem_cl : z ∈ closure (ball y_r (r / 2)) := by rwa [← hcl_eq]
    have hseq := mem_closure_iff_seq_limit.1 hmem_cl
    obtain ⟨zn, hzn_ball, hzn_lim⟩ := hseq
    have hlim_u : Tendsto (fun k => u (zn k)) atTop (𝓝 (u z)) :=
      (hcont_cl z hz).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzn_lim
          (Eventually.of_forall fun k => ball_subset_closedBall (hzn_ball k)))
    exact ge_of_tendsto' hlim_u fun k => hge_ball (zn k) (hzn_ball k)
  have ha_yr : UniformlyEllipticOn (ball y_r (r / 2)) a lam Lam := by
    rw [uniformlyEllipticOn_iff]
    exact ⟨ha'.1, ha'.2.1, fun z hz => ha'.2.2 (hball_yr_sub hz).1⟩
  have hrad_eq : (r / 2) / (8 * √(n + 1 : ℝ)) = r / (16 * √(n + 1 : ℝ)) := by ring
  have hinf_yr := hKS (half_pos hr) hK (mul_nonneg hδ hr.le) ha_yr hLam
    (hcont.mono hcl_yr_sub)
    (hu.mono fun z hz => (hball_yr_sub hz).1)
    hu_nn_cl
    (fun z hz => hu_super z (hball_yr_sub hz))
    (by rwa [hrad_eq])
  set m₁ : ℝ := max (cDens * (δ * r) - cRhs * ((r / 2) ^ 2 * K / lam)) 0
  have hm₁_nn : 0 ≤ m₁ := le_max_right _ _
  have hu_ge_m₁ : ∀ z ∈ ball y_r (r / 4), m₁ ≤ u z := fun z hz => by
    have h1 := hinf_yr z (by simpa [show (r / 2) / 2 = r / 4 by ring] using hz)
    have h2 : 0 ≤ u z := hu_nn z (hball_yr_sub (ball_subset_ball (by linarith) hz))
    exact max_le h1 h2
  -- Step 2: Hopf Gaussian barrier + quadratic `d² - r d` barrier on tangent annulus at `p = x/‖x‖`.
  have hx_ball : x ∈ ball (0 : E) 1 := hx.1
  have hx_q : ‖x - q‖ < r / 32 := by simpa [mem_ball, dist_eq_norm] using hx.2
  have hx_norm_lt : ‖x‖ < 1 := mem_ball_zero_iff.1 hx_ball
  have hx_norm_gt : 1 - r / 32 < ‖x‖ := by
    have htri : ‖q‖ - ‖x‖ ≤ ‖q - x‖ := norm_sub_norm_le q x
    rw [hq_norm, norm_sub_rev] at htri
    linarith
  have hx_norm_pos : 0 < ‖x‖ := by linarith
  set p : E := ‖x‖⁻¹ • x
  have hp_norm : ‖p‖ = 1 := by
    simp [p, norm_smul, Real.norm_of_nonneg (inv_pos.2 hx_norm_pos).le,
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hxp : ‖x - p‖ = 1 - ‖x‖ := by
    have h1 : x - p = (‖x‖ - 1) • p := by
      rw [sub_smul, one_smul]
      simp only [p, smul_smul, mul_inv_cancel₀ hx_norm_pos.ne', one_smul]
    rw [h1, norm_smul, hp_norm, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hpq : ‖p - q‖ < r / 16 := by
    have htri : ‖p - q‖ ≤ ‖p - x‖ + ‖x - q‖ := by
      simpa [dist_eq_norm] using dist_triangle p x q
    rw [norm_sub_rev p x, hxp] at htri
    linarith
  set ρ : ℝ := 3 * r / 8
  set ρ₀ : ℝ := r / 32
  have hρ_eq : ρ = 3 * r / 8 := rfl
  have hρ₀_eq : ρ₀ = r / 32 := rfl
  have hρ_pos : 0 < ρ := by positivity
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ₀_lt_ρ : ρ₀ < ρ := by linarith
  have hρ_ratio : ρ₀ = ρ / 12 := by linarith
  set y_p : E := (1 - ρ) • p
  have hyp_norm : ‖y_p‖ = 1 - ρ := by
    rw [show y_p = (1 - ρ) • p from rfl, norm_smul, hp_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hyp_p : ‖y_p - p‖ = ρ := by
    have h1 : y_p - p = (-ρ) • p := by simp only [y_p, sub_smul, one_smul]; module
    rw [h1, norm_smul, hp_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ_pos.le]
  -- Tangent ball `ball y_p ρ` lies inside `ball 0 1 ∩ ball q r`.
  have hball_yp_sub : ball y_p ρ ⊆ ball (0 : E) 1 ∩ ball q r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖z - y_p‖ + ‖y_p‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - y_p) y_p
      linarith
    · rw [mem_ball, dist_eq_norm]
      have htri1 : ‖z - q‖ ≤ ‖z - y_p‖ + ‖y_p - q‖ := by
        simpa [dist_eq_norm] using dist_triangle z y_p q
      have htri2 : ‖y_p - q‖ ≤ ‖y_p - p‖ + ‖p - q‖ := by
        simpa [dist_eq_norm] using dist_triangle y_p p q
      linarith
  have hcl_yp_sub : closedBall y_p ρ ⊆ closedBall (0 : E) 1 ∩ closedBall q r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have htri : ‖z‖ ≤ ‖z - y_p‖ + ‖y_p‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - y_p) y_p
      linarith
    · rw [mem_closedBall, dist_eq_norm]
      have htri1 : ‖z - q‖ ≤ ‖z - y_p‖ + ‖y_p - q‖ := by
        simpa [dist_eq_norm] using dist_triangle z y_p q
      have htri2 : ‖y_p - q‖ ≤ ‖y_p - p‖ + ‖p - q‖ := by
        simpa [dist_eq_norm] using dist_triangle y_p p q
      linarith
  -- Inner sphere `closedBall y_p ρ₀` lies inside `ball y_r (r / 4)` where `u ≥ m₁`.
  have hinner_sub : closedBall y_p ρ₀ ⊆ ball y_r (r / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    have hyp_yr : ‖y_p - y_r‖ < 3 * r / 16 := by
      have hsplit : y_p - y_r = (1 - ρ) • (p - q) + (r / 8) • q := by
        simp only [y_p, y_r, ρ, smul_sub, sub_smul, one_smul]
        module
      have htri := norm_add_le ((1 - ρ) • (p - q)) ((r / 8) • q)
      rw [← hsplit, norm_smul, norm_smul, hq_norm, mul_one,
        Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by positivity)] at htri
      have h1 : (1 - ρ) * ‖p - q‖ < 1 * (r / 16) := by
        have hlt1 : 1 - ρ ≤ 1 := by linarith
        calc (1 - ρ) * ‖p - q‖ ≤ 1 * ‖p - q‖ := mul_le_mul_of_nonneg_right hlt1 (norm_nonneg _)
          _ < 1 * (r / 16) := by linarith
      linarith
    have htri : ‖z - y_r‖ ≤ ‖z - y_p‖ + ‖y_p - y_r‖ := by
      simpa [dist_eq_norm] using dist_triangle z y_p y_r
    linarith
  -- Construct the compact annulus `Kann = closedBall y_p ρ \ ball y_p ρ₀` containing `x`.
  set Kann : Set E := closedBall y_p ρ \ ball y_p ρ₀
  have hKann_comp : IsCompact Kann := (isCompact_closedBall y_p ρ).diff isOpen_ball
  have hKann_int : interior Kann ⊆ ball y_p ρ \ closedBall y_p ρ₀ := by
    intro z hz
    have hsub1 : interior Kann ⊆ interior (closedBall y_p ρ) := interior_mono Set.sdiff_subset
    rw [interior_closedBall y_p hρ_pos.ne'] at hsub1
    refine ⟨hsub1 hz, ?_⟩
    intro hcl
    have hmem_k : z ∈ Kann := interior_subset hz
    have hge : ρ₀ ≤ dist z y_p := by
      have hnot := hmem_k.2
      rw [mem_ball] at hnot
      exact not_lt.1 hnot
    have heq : dist z y_p = ρ₀ := le_antisymm (mem_closedBall.1 hcl) hge
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    let t : ℝ := min (ε / 2) (ρ₀ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hρ₀_pos)
    have ht_lt_ρ₀ : t < ρ₀ := (min_le_right _ _).trans_lt (by linarith)
    let z' : E := y_p + ((ρ₀ - t) / ρ₀) • (z - y_p)
    have hz'_dist_z : dist z' z < ε := by
      rw [dist_eq_norm]
      have hsub_z : z' - z = (-(t / ρ₀)) • (z - y_p) := by
        simp only [z']
        have h1 : (ρ₀ - t) / ρ₀ - 1 = -(t / ρ₀) := by field_simp [hρ₀_pos.ne']; ring
        have h2 : y_p + ((ρ₀ - t) / ρ₀) • (z - y_p) - z =
            ((ρ₀ - t) / ρ₀ - 1) • (z - y_p) := by
          rw [sub_smul, one_smul]; abel
        rw [h2, h1]
      rw [hsub_z, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
        show ‖z - y_p‖ = ρ₀ from by simpa [dist_eq_norm] using heq,
        div_mul_cancel₀ _ hρ₀_pos.ne']
      exact (min_le_left _ _).trans_lt (by linarith)
    have hz'_in_k : z' ∈ Kann := interior_subset (hball_sub hz'_dist_z)
    have hz'_in_ball : z' ∈ ball y_p ρ₀ := by
      rw [mem_ball, dist_eq_norm]
      have hz'_eq : z' - y_p = ((ρ₀ - t) / ρ₀) • (z - y_p) := by
        simp only [z', add_sub_cancel_left]
      rw [hz'_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hρ₀_pos.le),
        show ‖z - y_p‖ = ρ₀ from by simpa [dist_eq_norm] using heq,
        div_mul_cancel₀ _ hρ₀_pos.ne']
      linarith
    exact hz'_in_k.2 hz'_in_ball
  have hKann_fr : frontier Kann ⊆ sphere y_p ρ ∪ sphere y_p ρ₀ := by
    intro z hz
    have hcl_k : IsClosed Kann := isClosed_closedBall.sdiff isOpen_ball
    have hz_k : z ∈ Kann := (by rwa [frontier, hcl_k.closure_eq] at hz : z ∈ Kann \ interior Kann).1
    have hopen_sub : ball y_p ρ \ closedBall y_p ρ₀ ⊆ interior Kann :=
      interior_maximal (fun w hw =>
        ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩)
        (isOpen_ball.sdiff isClosed_closedBall)
    have hz_not_int : z ∉ ball y_p ρ \ closedBall y_p ρ₀ := fun h => hz.2 (hopen_sub h)
    have hle : dist z y_p ≤ ρ := mem_closedBall.1 hz_k.1
    have hge : ρ₀ ≤ dist z y_p := not_lt.1 (by simpa [mem_ball] using hz_k.2)
    by_cases hlt : dist z y_p < ρ
    · right
      rw [mem_sphere]
      by_contra hne
      have hgt : ρ₀ < dist z y_p := lt_of_le_of_ne hge (Ne.symm hne)
      exact hz_not_int ⟨hlt, fun hcl => not_lt_of_ge (mem_closedBall.1 hcl) hgt⟩
    · left
      rw [mem_sphere]
      exact le_antisymm hle (not_lt.1 hlt)
  have hx_dist_yp : ‖x - y_p‖ = ρ - (1 - ‖x‖) := by
    have h1 : x - y_p = (ρ - (1 - ‖x‖)) • p := by
      have hx_eq : x = ‖x‖ • p := by
        simp only [p, smul_smul, mul_inv_cancel₀ hx_norm_pos.ne', one_smul]
      conv_lhs => rw [hx_eq]
      simp only [y_p]
      rw [← sub_smul]
      congr 1; ring
    rw [h1, norm_smul, hp_norm, mul_one, Real.norm_of_nonneg (by linarith)]
  have hx_mem_Kann : x ∈ Kann := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, hx_dist_yp]; linarith
    · rw [mem_ball, dist_eq_norm, hx_dist_yp, not_lt]; linarith
  -- Define Hopf + quadratic barrier `φ(z) = γ₀ h(z) + (2 K / lam) (d(z)² - r d(z))` on `Kann`.
  set α : ℝ := β / ρ ^ 2
  have hα_pos : 0 < α := by positivity
  set γ₀ : ℝ := m₁ / expDiff
  have hγ₀_nn : 0 ≤ γ₀ := div_nonneg hm₁_nn hexpDiff_pos.le
  let h : E → ℝ := fun z => Real.exp (-α * ‖z - y_p‖ ^ 2) - Real.exp (-α * ρ ^ 2)
  let ψ : E → ℝ := fun z => (2 * K / lam) * ((ballDist z) ^ 2 - r * ballDist z)
  let φ : E → ℝ := fun z => γ₀ * h z + ψ z
  have hψ_nonpos : ∀ z ∈ closedBall y_p ρ, ψ z ≤ 0 := fun z hz => by
    have hz1 := (hcl_yp_sub hz).1
    have hzq := (hcl_yp_sub hz).2
    have hd_nn : 0 ≤ ballDist z := ballDist_nonneg_of_mem_closedBall hz1
    have hd_le_r : ballDist z ≤ r := by
      have h1 : ballDist z ≤ 1 - ‖z‖ := ballDist_le_one_sub_norm hz1
      have h2 : 1 - ‖z‖ ≤ ‖z - q‖ := by
        have htri := norm_sub_norm_le q z
        rw [hq_norm, norm_sub_rev] at htri
        exact htri
      have h3 : ‖z - q‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hzq
      linarith
    have hfac : (ballDist z) ^ 2 - r * ballDist z ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
  have hLh_nn : ∀ z ∈ ball y_p ρ \ closedBall y_p ρ₀,
      0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a z i j * _root_.fderiv ℝ (_root_.fderiv ℝ h) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro z hz
    have hD_h : _root_.fderiv ℝ h = _root_.fderiv ℝ (fun t : E => Real.exp (-α * ‖t - y_p‖ ^ 2)) :=
      funext fun _ => fderiv_sub_const _
    rw [hD_h]
    have hhopf := sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq (a z) α y_p z 0
    simp only [map_zero, add_zero, inner_zero_right, mul_zero, sub_zero] at hhopf
    rw [hhopf]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hz_ball : z ∈ ball (0 : E) 1 := (hball_yp_sub hz.1).1
    have hqf : lam * ρ₀ ^ 2 ≤ (a z).toQuadraticForm' (z - y_p) := by
      have hge : ρ₀ ≤ ‖z - y_p‖ := by
        have hnot := hz.2; rw [mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot.le
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀_pos.le hge 2) hlam.le).trans
        ((ha'.2.2 hz_ball).1 (z - y_p))
    have htr_up : (a z).trace ≤ (n + 1 : ℝ) * (κ * lam) :=
      (trace_bounds_of_elliptic (ha'.2.2 hz_ball).1 (ha'.2.2 hz_ball).2).2.trans
        (mul_le_mul_of_nonneg_left hLam (by positivity))
    have hterm1 : 4 * α ^ 2 * (lam * ρ₀ ^ 2) = 2 * α * lam * (β / 72) := by
      simp only [α, hρ_ratio]
      field_simp [hρ_pos.ne']
      ring
    have hterm2 : 2 * α * ((n + 1 : ℝ) * (κ * lam)) = 2 * α * lam * ((n + 1 : ℝ) * κ) := by ring
    have hβ_ge : (n + 1 : ℝ) * κ ≤ β / 72 := by simp only [β]; linarith
    have h4 : 4 * α ^ 2 * (lam * ρ₀ ^ 2) ≤ 4 * α ^ 2 * (a z).toQuadraticForm' (z - y_p) :=
      mul_le_mul_of_nonneg_left hqf (by positivity)
    have h2 : 2 * α * (a z).trace ≤ 2 * α * ((n + 1 : ℝ) * (κ * lam)) :=
      mul_le_mul_of_nonneg_left htr_up (by positivity)
    have hdiff : 2 * α * lam * ((n + 1 : ℝ) * κ) ≤ 2 * α * lam * (β / 72) :=
      mul_le_mul_of_nonneg_left hβ_ge (by positivity)
    linarith
  have hLψ_ge : ∀ z ∈ ball y_p ρ \ closedBall y_p ρ₀,
      K ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a z i j * _root_.fderiv ℝ (_root_.fderiv ℝ ψ) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun z hz =>
    sum_mul_fderiv_fderiv_quadBarrier_ge hκ hlam hLam hr (hr_le.trans hr₀_le) (hr_le.trans hr₀_κ)
      hK hq (hball_yp_sub hz.1).1 (hball_yp_sub hz.1).2
      (ha'.2.2 (hball_yp_sub hz.1).1).1 (ha'.2.2 (hball_yp_sub hz.1).1).2
  -- Apply weak maximum principle to `φ - u` on compact annulus `Kann`.
  have hh_c2 : ContDiff ℝ 2 h :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    contDiff_const.mul ((contDiff_ballDist.pow 2).sub (contDiff_const.mul contDiff_ballDist))
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_const.mul hh_c2).add hψ_c2
  have hmax : ∀ z ∈ Kann, φ z - u z ≤ 0 := by
    refine le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
      (K := Kann) (a := a) (b := fun _ => (0 : E)) (c := fun _ => (0 : ℝ))
      (f := fun z => φ z - u z) (lam := lam) (β := 0) (m := 0) hKann_comp hlam
      (fun z hz ξ => (ha'.2.2 (hball_yp_sub (hKann_int hz).1).1).1 ξ)
      (fun _ _ => by simp) (fun _ _ => le_rfl) le_rfl
      (hφ_c2.continuous.continuousOn.sub (hcont.mono fun z hz => (hcl_yp_sub hz.1).1))
      (fun z hz => hφ_c2.contDiffAt.sub
        (hu.contDiffAt (isOpen_ball.mem_nhds (hball_yp_sub (hKann_int hz).1).1)))
      (fun z hz => by
        simp only [map_zero, add_zero, zero_mul]
        have hz_ann := hKann_int hz
        have hz_in := hball_yp_sub hz_ann.1
        have hfun1 : (fun t => φ t - u t) = (fun t => (1 : ℝ) * φ t + (-1 : ℝ) * u t) := by
          funext t; ring
        have hfun2 : φ = (fun t => γ₀ * h t + (1 : ℝ) * ψ t) := by funext t; simp [φ]
        rw [hfun1, sum_mul_fderiv_fderiv_linear_comb (a z) hφ_c2.contDiffAt
          (hu.contDiffAt (isOpen_ball.mem_nhds hz_in.1)), hfun2,
          sum_mul_fderiv_fderiv_linear_comb (a z) hh_c2.contDiffAt hψ_c2.contDiffAt]
        have h1 := mul_nonneg hγ₀_nn (hLh_nn z hz_ann)
        have h2 := hLψ_ge z hz_ann
        have h3 := hu_super z hz_in
        linarith)
      (fun z hz => by
        have hfr := hKann_fr hz
        have hcl_z : z ∈ closedBall y_p ρ := by
          rcases hfr with h1 | h2
          · exact sphere_subset_closedBall h1
          · exact closedBall_subset_closedBall hρ₀_lt_ρ.le (sphere_subset_closedBall h2)
        have hψz := hψ_nonpos z hcl_z
        rcases hfr with houter | hinner
        · have hdist : ‖z - y_p‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using houter
          have hhz : h z = 0 := by simp [h, hdist]
          have huz_nn : 0 ≤ u z := by
            have hcl_eq : closedBall y_p ρ = closure (ball y_p ρ) :=
              (closure_ball y_p hρ_pos.ne').symm
            obtain ⟨zn, hzn_b, hzn_lim⟩ := mem_closure_iff_seq_limit.1 (hcl_eq ▸ hcl_z)
            have hlim := (hcont.mono (fun t ht => (hcl_yp_sub ht).1) z hcl_z).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzn_lim
                (Eventually.of_forall fun k => ball_subset_closedBall (hzn_b k)))
            exact ge_of_tendsto' hlim fun k => hu_nn (zn k) (hball_yp_sub (hzn_b k))
          simp only [φ, hhz, mul_zero, zero_add]
          linarith
        · have hdist : ‖z - y_p‖ = ρ₀ := by simpa [mem_sphere, dist_eq_norm] using hinner
          have hhz : h z = expDiff := by
            simp only [h, expDiff, hdist, α, hρ_ratio]
            rw [show -(β / ρ ^ 2) * (ρ / 12) ^ 2 = -β / 144 by field_simp [hρ_pos.ne']; ring,
              show -(β / ρ ^ 2) * ρ ^ 2 = -β by field_simp [hρ_pos.ne']]
          have hγh : γ₀ * h z = m₁ := by
            rw [hhz]; simp only [γ₀]; exact div_mul_cancel₀ m₁ hexpDiff_pos.ne'
          have huz_ge : m₁ ≤ u z := hu_ge_m₁ z (hinner_sub (sphere_subset_closedBall hinner))
          simp only [φ, hγh]
          linarith)
  -- Evaluate `φ x ≤ u x` and extract lower bound on `u x / ballDist x`.
  have hux_ge : φ x ≤ u x := by linarith [hmax x hx_mem_Kann]
  have hhx_ge : (β * Real.exp (-β) / (6 * ρ)) * ballDist x ≤ h x := by
    let g : ℝ → ℝ := fun t => Real.exp (-α * t ^ 2)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-2 * α * t * Real.exp (-α * t ^ 2)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -α * s ^ 2) (-2 * α * t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hsq.const_mul (-α) using 1; ring
      have h2 := h1.exp
      convert h2 using 1; ring
    have ha_lt_b : ‖x - y_p‖ < ρ := by rw [hx_dist_yp]; linarith
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t => -2 * α * t * Real.exp (-α * t ^ 2)) ha_lt_b
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => hg_deriv s)
    have ht_ge_ρ₀ : ρ₀ ≤ t := by
      have h1 : ρ₀ ≤ ‖x - y_p‖ := by rw [hx_dist_yp]; linarith
      linarith [ht.1]
    have ht_pos : 0 < t := lt_of_lt_of_le hρ₀_pos ht_ge_ρ₀
    have ht_le_ρ : t ≤ ρ := ht.2.le
    have hderiv_bd : β * Real.exp (-β) / (6 * ρ) ≤ 2 * α * t * Real.exp (-α * t ^ 2) := by
      have hexp_ge : Real.exp (-β) ≤ Real.exp (-α * t ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have htsq : t ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_ρ 2
        have h1 : α * t ^ 2 ≤ α * ρ ^ 2 := mul_le_mul_of_nonneg_left htsq hα_pos.le
        have h2 : α * ρ ^ 2 = β := by simp only [α]; exact div_mul_cancel₀ β (by positivity)
        linarith
      have hlin_ge : β / (6 * ρ) ≤ 2 * α * t := by
        have h1 : 2 * α * ρ₀ = β / (6 * ρ) := by
          simp only [α, hρ_ratio]; field_simp [hρ_pos.ne']; ring
        rw [← h1]
        exact mul_le_mul_of_nonneg_left ht_ge_ρ₀ (by positivity)
      calc β * Real.exp (-β) / (6 * ρ) = (β / (6 * ρ)) * Real.exp (-β) := by ring
        _ ≤ (2 * α * t) * Real.exp (-α * t ^ 2) :=
            mul_le_mul hlin_ge hexp_ge (Real.exp_pos _).le (by positivity)
    have hdiff_eq : h x = (2 * α * t * Real.exp (-α * t ^ 2)) * (ρ - ‖x - y_p‖) := by
      have h1 : g ρ - g ‖x - y_p‖ = (-2 * α * t * Real.exp (-α * t ^ 2)) * (ρ - ‖x - y_p‖) := by
        have h2 := (eq_div_iff (sub_ne_zero.2 ha_lt_b.ne')).1 hslope
        linarith
      change g ‖x - y_p‖ - g ρ = _
      linarith
    rw [hdiff_eq, hx_dist_yp, sub_sub_cancel]
    calc (β * Real.exp (-β) / (6 * ρ)) * ballDist x
        ≤ (β * Real.exp (-β) / (6 * ρ)) * (1 - ‖x‖) :=
          mul_le_mul_of_nonneg_left (ballDist_le_one_sub_norm (ball_subset_closedBall hx_ball))
            (by positivity)
      _ ≤ (2 * α * t * Real.exp (-α * t ^ 2)) * (1 - ‖x‖) :=
          mul_le_mul_of_nonneg_right hderiv_bd (by linarith)
  have hψx_ge : -(2 * r * K / lam) * ballDist x ≤ ψ x := by
    simp only [ψ]
    have h1 : 0 ≤ (2 * K / lam) * (ballDist x) ^ 2 := by positivity
    have h2 : (2 * K / lam) * (- (r * ballDist x)) = -(2 * r * K / lam) * ballDist x := by ring
    linarith
  have hd_pos : 0 < ballDist x := ballDist_pos_of_mem_ball hx_ball
  have hγ_coeff : γ₀ * (β * Real.exp (-β) / (6 * ρ)) = cHopf * (m₁ / r) := by
    simp only [γ₀, cHopf, ρ]
    field_simp [hexpDiff_pos.ne', hr.ne']
  have hm₁_ge : cDens * δ - (cRhs / 4) * (r * K / lam) ≤ m₁ / r := by
    have h1 : cDens * (δ * r) - cRhs * ((r / 2) ^ 2 * K / lam) ≤ m₁ := le_max_left _ _
    rw [le_div_iff₀ hr]
    calc (cDens * δ - (cRhs / 4) * (r * K / lam)) * r
        = cDens * (δ * r) - cRhs * ((r / 2) ^ 2 * K / lam) := by ring
      _ ≤ m₁ := h1
  have hfinal_mul : (c₂ * δ - C₂ * (r * K / lam)) * ballDist x ≤ u x := by
    have h1 : (cHopf * (m₁ / r) - 2 * r * K / lam) * ballDist x ≤ φ x := by
      have h2 := mul_le_mul_of_nonneg_left hhx_ge hγ₀_nn
      rw [← mul_assoc, hγ_coeff] at h2
      simp only [φ]; linarith
    have h2 : c₂ * δ - C₂ * (r * K / lam) ≤ cHopf * (m₁ / r) - 2 * r * K / lam := by
      have h3 := mul_le_mul_of_nonneg_left hm₁_ge hcHopf_pos.le
      have h4 : c₂ * δ - C₂ * (r * K / lam) =
          cHopf * (cDens * δ - (cRhs / 4) * (r * K / lam)) - 2 * r * K / lam := by
        simp only [c₂, C₂]; ring
      linarith
    exact (mul_le_mul_of_nonneg_right h2 hd_pos.le).trans (h1.trans hux_ge)
  exact (le_div_iff₀ hd_pos).2 hfinal_mul

/-! ### 4. Boundary $C^{1,\gamma}$ Oscillation Decay and Normal-Derivative Limit -/

private theorem osc_iter_decay_bdry {τ θ γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hθ0 : 0 < θ) (hθτ : θ < τ ^ γ) (hγ1 : γ ≤ 1)
    {R₀ B : ℝ} (hR₀ : 0 < R₀) (hB : 0 ≤ B)
    {ω : ℝ → ℝ} (hω_nn : ∀ r, 0 < r → r ≤ R₀ → 0 ≤ ω r)
    (hstep : ∀ r, 0 < r → r ≤ R₀ → ω (τ * r) ≤ θ * ω r + B * (r / R₀)) :
    ∀ k : ℕ, ω (τ ^ k * R₀) ≤ (ω R₀ + B / (τ ^ γ - θ)) * (τ ^ γ) ^ k := by
  have hden : 0 < τ ^ γ - θ := sub_pos.2 hθτ
  have hτ_le : τ ≤ τ ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1.le hγ1
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    linarith [div_nonneg hB hden.le]
  | succ k ih =>
    have hr_pos : 0 < τ ^ k * R₀ := by positivity
    have hr_le : τ ^ k * R₀ ≤ R₀ :=
      mul_le_of_le_one_left hR₀.le (pow_le_one₀ hτ0.le hτ1.le)
    have h1 := hstep (τ ^ k * R₀) hr_pos hr_le
    rw [show τ * (τ ^ k * R₀) = τ ^ (k + 1) * R₀ by rw [pow_succ']; ring,
      mul_div_cancel_right₀ _ hR₀.ne'] at h1
    have hτk_le : τ ^ k ≤ (τ ^ γ) ^ k := pow_le_pow_left₀ hτ0.le hτ_le k
    have hω0_nn : 0 ≤ ω R₀ := hω_nn R₀ hR₀ le_rfl
    have halg : θ * (ω R₀ + B / (τ ^ γ - θ)) + B ≤ τ ^ γ * (ω R₀ + B / (τ ^ γ - θ)) := by
      have heq : θ * (B / (τ ^ γ - θ)) + B = τ ^ γ * (B / (τ ^ γ - θ)) := by
        field_simp [hden.ne']; ring
      nlinarith
    calc ω (τ ^ (k + 1) * R₀)
        ≤ θ * ω (τ ^ k * R₀) + B * τ ^ k := h1
      _ ≤ θ * ((ω R₀ + B / (τ ^ γ - θ)) * (τ ^ γ) ^ k) + B * (τ ^ γ) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hθ0.le)
            (mul_le_mul_of_nonneg_left hτk_le hB)
      _ = (θ * (ω R₀ + B / (τ ^ γ - θ)) + B) * (τ ^ γ) ^ k := by ring
      _ ≤ (τ ^ γ * (ω R₀ + B / (τ ^ γ - θ))) * (τ ^ γ) ^ k :=
          mul_le_mul_of_nonneg_right halg (by positivity)
      _ = (ω R₀ + B / (τ ^ γ - θ)) * (τ ^ γ) ^ (k + 1) := by rw [pow_succ']; ring

/-- **Krylov boundary $C^{1,\gamma}$ estimate on the unit ball**:
For every ellipticity ratio `κ > 0`, there exist `γ_b ∈ (0, 1)` and `C_b > 0` depending only on
`n, κ` such that if `w ∈ C(closedBall 0 1) ∩ C²(ball 0 1)` vanishes on `∂B₁(0)` and satisfies
`|∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ w| ≤ K` on `B₁(0)` (`Λ ≤ κ λ`), then `w / ballDist` extends to a boundary function
`ℓ : E → ℝ` on `∂B₁(0)` with:
1. `|ℓ q| ≤ K / lam` for all `q ∈ ∂B₁(0)`,
2. `|w x / ballDist x - ℓ q| ≤ C_b * (K / lam) * ‖x - q‖ ^ γ_b` for all `q ∈ ∂B₁(0)`, `x ∈ B₁(0)`,
3. `|ℓ q₁ - ℓ q₂| ≤ 3 * C_b * (K / lam) * ‖q₁ - q₂‖ ^ γ_b` for all `q₁, q₂ ∈ ∂B₁(0)`. -/
theorem exists_ball_boundary_limit_holder {κ : ℝ} (hκ : 0 < κ) :
    ∃ (γb Cb : ℝ), 0 < γb ∧ γb < 1 ∧ 0 < Cb ∧
      ∀ ⦃lam Lam K : ℝ⦄ ⦃a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ⦄ ⦃w : E → ℝ⦄,
        0 ≤ K → UniformlyEllipticOn (ball (0 : E) 1) a lam Lam → Lam ≤ κ * lam →
        ContinuousOn w (closedBall (0 : E) 1) → ContDiffOn ℝ 2 w (ball (0 : E) 1) →
        (∀ q ∈ sphere (0 : E) 1, w q = 0) →
        (∀ x ∈ ball (0 : E) 1, |∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a x i j * _root_.fderiv ℝ (_root_.fderiv ℝ w) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K) →
        ∃ ℓ : E → ℝ,
          (∀ q ∈ sphere (0 : E) 1, |ℓ q| ≤ K / lam) ∧
          (∀ q ∈ sphere (0 : E) 1, ∀ x ∈ ball (0 : E) 1,
            |w x / ballDist x - ℓ q| ≤ Cb * (K / lam) * ‖x - q‖ ^ γb) ∧
          (∀ q₁ ∈ sphere (0 : E) 1, ∀ q₂ ∈ sphere (0 : E) 1,
            |ℓ q₁ - ℓ q₂| ≤ 3 * Cb * (K / lam) * ‖q₁ - q₂‖ ^ γb) := by
  obtain ⟨r₀, c₂, C₂, hr₀_pos, hr₀_le, hc₂_pos, hC₂_pos, hBH⟩ :=
    exists_boundary_harnack_ball (n := n) hκ
  set τ : ℝ := 1 / 32
  have hτ_pos : 0 < τ := by norm_num
  have hτ_lt1 : τ < 1 := by norm_num
  set cstep : ℝ := min (c₂ / 16) (1 / 2)
  have hcstep_pos : 0 < cstep := lt_min (by positivity) (by norm_num)
  have hcstep_le : cstep ≤ 1 / 2 := min_le_right _ _
  have hcstep_le_c2 : cstep ≤ c₂ / 16 := min_le_left _ _
  set θ : ℝ := 1 - cstep
  have hθ_pos : 0 < θ := by simp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by simp only [θ]; linarith
  have hlogτ : Real.log τ < 0 := Real.log_neg hτ_pos hτ_lt1
  set γ₁ : ℝ := Real.log ((1 + θ) / 2) / Real.log τ
  have hγ₁_pos : 0 < γ₁ := div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hlogτ
  set γb : ℝ := min γ₁ (1 / 2)
  have hγb_pos : 0 < γb := lt_min hγ₁_pos (by norm_num)
  have hγb_lt1 : γb < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hθ_lt_τγ : θ < τ ^ γb := by
    have h1 : τ ^ γ₁ = (1 + θ) / 2 := by
      rw [Real.rpow_def_of_pos hτ_pos, mul_div_cancel₀ _ hlogτ.ne, Real.exp_log (by linarith)]
    have h2 : τ ^ γ₁ ≤ τ ^ γb :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_lt1.le (min_le_left _ _)
    linarith
  have hden_pos : 0 < τ ^ γb - θ := sub_pos.2 hθ_lt_τγ
  set Bconst : ℝ := C₂ * r₀ * ((n + 1 : ℝ) * κ + 1)
  have hBconst_pos : 0 < Bconst := by positivity
  set Csmall : ℝ := (2 + Bconst / (τ ^ γb - θ)) * τ ^ (-γb) / r₀ ^ γb
  set Cbig : ℝ := 2 / r₀ ^ γb
  set Cb : ℝ := max Csmall Cbig
  have hCb_pos : 0 < Cb := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨γb, Cb, hγb_pos, hγb_lt1, hCb_pos, ?_⟩
  intro lam Lam K a w hK ha hLam hcont hw hbdry hpde
  have ha' := uniformlyEllipticOn_iff.1 ha
  have hlam : 0 < lam := ha.pos
  have hglob : ∀ x ∈ ball (0 : E) 1, |w x / ballDist x| ≤ K / lam := fun x hx => by
    have hd := ballDist_pos_of_mem_ball hx
    have h1 := abs_le_div_mul_ballDist_of_ball_pde hK ha hcont hw hbdry hpde x
      (ball_subset_closedBall hx)
    rw [abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).2 h1
  -- Construct `ℓ q` for `q ∈ sphere 0 1` via nested intervals on `D_r(q) = ball 0 1 ∩ ball q r`.
  have hex_q : ∀ q ∈ sphere (0 : E) 1,
      ∃ lq : ℝ, |lq| ≤ K / lam ∧
        ∀ x ∈ ball (0 : E) 1, |w x / ballDist x - lq| ≤ Cb * (K / lam) * ‖x - q‖ ^ γb := by
    intro q hq
    have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    let D : ℝ → Set E := fun r => ball (0 : E) 1 ∩ ball q r
    let Msup : ℝ → ℝ := fun r => sSup ((fun x => w x / ballDist x) '' D r)
    let minf : ℝ → ℝ := fun r => sInf ((fun x => w x / ballDist x) '' D r)
    let ω : ℝ → ℝ := fun r => Msup r - minf r
    have hD_ne : ∀ r, 0 < r → (D r).Nonempty := fun r hr => by
      set t : ℝ := min (r / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
      have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
      refine ⟨(1 - t) • q, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [mem_ball, dist_eq_norm]
        have h1 : (1 - t) • q - q = (-t) • q := by rw [sub_smul, one_smul]; module
        rw [h1, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (by linarith)
    have hbdd_ab : ∀ r, BddAbove ((fun x => w x / ballDist x) '' D r) := fun r =>
      ⟨K / lam, fun _ ⟨x, hx, hxe⟩ => hxe ▸ (abs_le.1 (hglob x hx.1)).2⟩
    have hbdd_be : ∀ r, BddBelow ((fun x => w x / ballDist x) '' D r) := fun r =>
      ⟨-(K / lam), fun _ ⟨x, hx, hxe⟩ => hxe ▸ (abs_le.1 (hglob x hx.1)).1⟩
    have hM_le : ∀ r, 0 < r → Msup r ≤ K / lam := fun r hr =>
      csSup_le ((hD_ne r hr).image _) fun _ ⟨x, hx, hxe⟩ => hxe ▸ (abs_le.1 (hglob x hx.1)).2
    have hm_ge : ∀ r, 0 < r → -(K / lam) ≤ minf r := fun r hr =>
      le_csInf ((hD_ne r hr).image _) fun _ ⟨x, hx, hxe⟩ => hxe ▸ (abs_le.1 (hglob x hx.1)).1
    have hm_le_M : ∀ r, 0 < r → minf r ≤ Msup r := fun r hr => by
      obtain ⟨x₀, hx₀⟩ := hD_ne r hr
      exact (csInf_le (hbdd_be r) ⟨x₀, hx₀, rfl⟩).trans (le_csSup (hbdd_ab r) ⟨x₀, hx₀, rfl⟩)
    have hM_abs : ∀ r, 0 < r → |Msup r| ≤ K / lam := fun r hr =>
      abs_le.2 ⟨(hm_ge r hr).trans (hm_le_M r hr), hM_le r hr⟩
    have hm_abs : ∀ r, 0 < r → |minf r| ≤ K / lam := fun r hr =>
      abs_le.2 ⟨hm_ge r hr, (hm_le_M r hr).trans (hM_le r hr)⟩
    have hM_mono : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → Msup r₁ ≤ Msup r₂ := fun r₁ r₂ hr₁ hle =>
      csSup_le_csSup (hbdd_ab r₂) ((hD_ne r₁ hr₁).image _)
        (Set.image_mono (Set.inter_subset_inter_right _ (ball_subset_ball hle)))
    have hm_mono : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → minf r₂ ≤ minf r₁ := fun r₁ r₂ hr₁ hle =>
      csInf_le_csInf (hbdd_be r₂) ((hD_ne r₁ hr₁).image _)
        (Set.image_mono (Set.inter_subset_inter_right _ (ball_subset_ball hle)))
    -- One-step oscillation decay on `D r` for `0 < r ≤ r₀`.
    have hstep : ∀ r, 0 < r → r ≤ r₀ →
        ω (τ * r) ≤ θ * ω r + (Bconst * (K / lam)) * (r / r₀) := by
      intro r hr hr_le
      set mid : ℝ := (Msup r + minf r) / 2
      set y_r : E := (1 - r / 2) • q
      set rstar : ℝ := r / (16 * √(n + 1 : ℝ))
      set Bstar : Set E := ball y_r rstar
      have hyr_norm : ‖y_r‖ = 1 - r / 2 := by
        rw [show y_r = (1 - r / 2) • q from rfl, norm_smul, hq_norm, mul_one,
          Real.norm_of_nonneg (by linarith)]
      have hyr_q : ‖y_r - q‖ = r / 2 := by
        have h1 : y_r - q = (-(r / 2)) • q := by simp only [y_r, sub_smul, one_smul]; module
        rw [h1, norm_smul, hq_norm, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by linarith)]
      have hBstar_sub_D : Bstar ⊆ D r := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        have hsq : (1 : ℝ) ≤ √(n + 1 : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos n
        have hrstar_le : rstar ≤ r / 16 := by
          simp only [rstar]
          exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff]
          have htri : ‖z‖ ≤ ‖z - y_r‖ + ‖y_r‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - y_r) y_r
          linarith
        · rw [mem_ball, dist_eq_norm]
          have htri : ‖z - q‖ ≤ ‖z - y_r‖ + ‖y_r - q‖ := by
            simpa [dist_eq_norm] using dist_triangle z y_r q
          linarith
      have hBstar_dist : ∀ z ∈ Bstar, r / 8 ≤ ballDist z := fun z hz => by
        rw [mem_ball, dist_eq_norm] at hz
        have hsq : (1 : ℝ) ≤ √(n + 1 : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos n
        have hrstar_le : rstar ≤ r / 16 := by
          simp only [rstar]
          exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
        have hz_norm : ‖z‖ ≤ 1 - r / 4 := by
          have htri : ‖z‖ ≤ ‖z - y_r‖ + ‖y_r‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - y_r) y_r
          linarith
        have hhalf := half_one_sub_norm_le_ballDist (ball_subset_closedBall (hBstar_sub_D hz).1)
        linarith
      set A1 : Set E := {z | w z / ballDist z ≤ mid} ∩ Bstar
      set A2 : Set E := {z | mid ≤ w z / ballDist z} ∩ Bstar
      have hcov : Bstar ⊆ A1 ∪ A2 := fun z hz => by
        rcases le_total (w z / ballDist z) mid with h1 | h2
        · exact Or.inl ⟨h1, hz⟩
        · exact Or.inr ⟨h2, hz⟩
      have hdich : ENNReal.ofReal (1 / 2) * volume Bstar ≤ volume A1 ∨
          ENNReal.ofReal (1 / 2) * volume Bstar ≤ volume A2 := by
        by_contra hboth
        rw [not_or, not_le, not_le] at hboth
        have hsum_lt : volume A1 + volume A2 <
            ENNReal.ofReal (1 / 2) * volume Bstar + ENNReal.ofReal (1 / 2) * volume Bstar :=
          ENNReal.add_lt_add hboth.1 hboth.2
        have hrhs_eq : ENNReal.ofReal (1 / 2) * volume Bstar +
            ENNReal.ofReal (1 / 2) * volume Bstar = volume Bstar := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        rw [hrhs_eq] at hsum_lt
        have hvol_le : volume Bstar ≤ volume A1 + volume A2 :=
          (measure_mono hcov).trans (measure_union_le A1 A2)
        exact not_le_of_gt hsum_lt hvol_le
      set Ktil : ℝ := ((n + 1 : ℝ) * κ + 1) * K
      have hKtil_nn : 0 ≤ Ktil := by positivity
      have hRHS_eq : C₂ * (r * Ktil / lam) = (Bconst * (K / lam)) * (r / r₀) := by
        simp only [Ktil, Bconst]
        field_simp [hr₀_pos.ne', hlam.ne']
      have hτr_eq : τ * r = r / 32 := by simp only [τ]; ring
      have hsuper_lin : ∀ c s : ℝ, |c| ≤ K / lam → |s| = 1 → ∀ z ∈ D r,
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a z i j * _root_.fderiv ℝ (_root_.fderiv ℝ (fun t => c * ballDist t + s * w t)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ Ktil :=
        fun c s hc hs z hz => by
        rw [sum_mul_fderiv_fderiv_linear_comb (a z) contDiff_ballDist.contDiffAt
          (hw.contDiffAt (isOpen_ball.mem_nhds hz.1)), sum_mul_fderiv_fderiv_ballDist]
        have htr_b := trace_bounds_of_elliptic (ha'.2.2 hz.1).1 (ha'.2.2 hz.1).2
        have htr_nn : 0 ≤ (a z).trace := by
          have : 0 ≤ (n + 1 : ℝ) * lam := by positivity
          linarith [htr_b.1]
        have htr_up : (a z).trace ≤ (n + 1 : ℝ) * (κ * lam) :=
          htr_b.2.trans (mul_le_mul_of_nonneg_left hLam (by positivity))
        have hterm1 : c * -(a z).trace ≤ (n + 1 : ℝ) * κ * K := by
          calc c * -(a z).trace ≤ |c * -(a z).trace| := le_abs_self _
            _ = |c| * (a z).trace := by rw [abs_mul, abs_neg, abs_of_nonneg htr_nn]
            _ ≤ (K / lam) * ((n + 1 : ℝ) * (κ * lam)) :=
                mul_le_mul hc htr_up htr_nn (by positivity)
            _ = (n + 1 : ℝ) * κ * K := by field_simp [hlam.ne']
        have hterm2 : s * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a z i j * _root_.fderiv ℝ (_root_.fderiv ℝ w) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K := by
          calc s * _ ≤ |s * _| := le_abs_self _
            _ = |s| * |_| := abs_mul _ _
            _ = |_| := by rw [hs, one_mul]
            _ ≤ K := hpde z hz.1
        simp only [Ktil]; linarith
      have hω_nn : 0 ≤ ω r := sub_nonneg.2 (hm_le_M r hr)
      have hstep_le : cstep * ω r ≤ (c₂ / 16) * ω r :=
        mul_le_mul_of_nonneg_right hcstep_le_c2 hω_nn
      rcases hdich with hA1 | hA2
      · -- Case 1: apply boundary Harnack to `u₁ = Msup r * ballDist + (-1) * w`.
        let u₁ : E → ℝ := fun z => Msup r * ballDist z + (-1) * w z
        have hu₁_nn : ∀ z ∈ D r, 0 ≤ u₁ z := fun z hz => by
          have hd := ballDist_pos_of_mem_ball hz.1
          have hle := le_csSup (hbdd_ab r) ⟨z, hz, rfl⟩
          simp only [u₁]; linarith [(div_le_iff₀ hd).1 hle]
        have hdens₁ : ENNReal.ofReal (1 / 2) * volume Bstar ≤
            volume ({z | (ω r / 16) * r ≤ u₁ z} ∩ Bstar) := by
          refine hA1.trans (measure_mono ?_)
          rintro z ⟨hz_le, hz_B⟩
          refine ⟨?_, hz_B⟩
          have hz_le' : w z / ballDist z ≤ mid := hz_le
          have hd_pos := ballDist_pos_of_mem_ball (hBstar_sub_D hz_B).1
          have h1 : (ω r / 2) * ballDist z ≤ u₁ z := by
            have h2 : ω r / 2 ≤ Msup r - w z / ballDist z := by
              have hmid : mid = (Msup r + minf r) / 2 := rfl
              have hω : ω r = Msup r - minf r := rfl
              linarith
            have h3 := mul_le_mul_of_nonneg_right h2 hd_pos.le
            rw [sub_mul, div_mul_cancel₀ _ hd_pos.ne'] at h3
            simp only [u₁]; linarith
          calc (ω r / 16) * r = (ω r / 2) * (r / 8) := by ring
            _ ≤ (ω r / 2) * ballDist z :=
              mul_le_mul_of_nonneg_left (hBstar_dist z hz_B) (by positivity)
            _ ≤ u₁ z := h1
        have hbh₁ := hBH (u := u₁) hq hr hr_le hKtil_nn (div_nonneg hω_nn (by norm_num))
          ha hLam
          (show ContinuousOn u₁ (closedBall (0 : E) 1) from
            (continuousOn_const.mul contDiff_ballDist.continuous.continuousOn).add
              (continuousOn_const.mul hcont))
          (show ContDiffOn ℝ 2 u₁ (ball (0 : E) 1) from
            (contDiffOn_const.mul contDiff_ballDist.contDiffOn).add (contDiffOn_const.mul hw))
          hu₁_nn (hsuper_lin (Msup r) (-1) (hM_abs r hr) (by norm_num)) hdens₁
        have hM_drop : Msup (τ * r) ≤ Msup r - (c₂ / 16) * ω r + C₂ * (r * Ktil / lam) := by
          rw [hτr_eq]
          refine csSup_le ((hD_ne (r / 32) (by positivity)).image _) ?_
          rintro _ ⟨z, hz, rfl⟩
          have h1 := hbh₁ z hz
          have hd_pos := ballDist_pos_of_mem_ball hz.1
          have hdiv : u₁ z / ballDist z = Msup r - w z / ballDist z := by
            simp only [u₁]; field_simp [hd_pos.ne']; ring
          rw [hdiv] at h1; linarith
        have hm_up : minf r ≤ minf (τ * r) :=
          hm_mono (τ * r) r (mul_pos hτ_pos hr) (by simp only [τ]; linarith)
        rw [← hRHS_eq]; simp only [ω, θ] at hM_drop hstep_le ⊢; linarith
      · -- Case 2: apply boundary Harnack to `u₂ = (-minf r) * ballDist + 1 * w`.
        let u₂ : E → ℝ := fun z => (-minf r) * ballDist z + 1 * w z
        have hu₂_nn : ∀ z ∈ D r, 0 ≤ u₂ z := fun z hz => by
          have hd := ballDist_pos_of_mem_ball hz.1
          have hge := csInf_le (hbdd_be r) ⟨z, hz, rfl⟩
          simp only [u₂]; linarith [(le_div_iff₀ hd).1 hge]
        have hdens₂ : ENNReal.ofReal (1 / 2) * volume Bstar ≤
            volume ({z | (ω r / 16) * r ≤ u₂ z} ∩ Bstar) := by
          refine hA2.trans (measure_mono ?_)
          rintro z ⟨hz_ge, hz_B⟩
          refine ⟨?_, hz_B⟩
          have hz_ge' : mid ≤ w z / ballDist z := hz_ge
          have hd_pos := ballDist_pos_of_mem_ball (hBstar_sub_D hz_B).1
          have h1 : (ω r / 2) * ballDist z ≤ u₂ z := by
            have h2 : ω r / 2 ≤ w z / ballDist z - minf r := by
              have hmid : mid = (Msup r + minf r) / 2 := rfl
              have hω : ω r = Msup r - minf r := rfl
              linarith
            have h3 := mul_le_mul_of_nonneg_right h2 hd_pos.le
            rw [sub_mul, div_mul_cancel₀ _ hd_pos.ne'] at h3
            simp only [u₂]; linarith
          calc (ω r / 16) * r = (ω r / 2) * (r / 8) := by ring
            _ ≤ (ω r / 2) * ballDist z :=
              mul_le_mul_of_nonneg_left (hBstar_dist z hz_B) (by positivity)
            _ ≤ u₂ z := h1
        have hbh₂ := hBH (u := u₂) hq hr hr_le hKtil_nn (div_nonneg hω_nn (by norm_num))
          ha hLam
          (show ContinuousOn u₂ (closedBall (0 : E) 1) from
            (continuousOn_const.mul contDiff_ballDist.continuous.continuousOn).add
              (continuousOn_const.mul hcont))
          (show ContDiffOn ℝ 2 u₂ (ball (0 : E) 1) from
            (contDiffOn_const.mul contDiff_ballDist.contDiffOn).add (contDiffOn_const.mul hw))
          hu₂_nn (hsuper_lin (-minf r) 1 (by simpa [abs_neg] using hm_abs r hr) (by norm_num))
          hdens₂
        have hm_rise : minf r + (c₂ / 16) * ω r - C₂ * (r * Ktil / lam) ≤ minf (τ * r) := by
          rw [hτr_eq]
          refine le_csInf ((hD_ne (r / 32) (by positivity)).image _) ?_
          rintro _ ⟨z, hz, rfl⟩
          have h1 := hbh₂ z hz
          have hd_pos := ballDist_pos_of_mem_ball hz.1
          have hdiv : u₂ z / ballDist z = w z / ballDist z - minf r := by
            simp only [u₂]; field_simp [hd_pos.ne']; ring
          rw [hdiv] at h1; linarith
        have hM_dn : Msup (τ * r) ≤ Msup r :=
          hM_mono (τ * r) r (mul_pos hτ_pos hr) (by simp only [τ]; linarith)
        rw [← hRHS_eq]; simp only [ω, θ] at hm_rise hstep_le ⊢; linarith
    -- Construct the nested-interval limit `lq := sInf (range fun k => Msup (τ ^ k * r₀))`.
    have hiter := osc_iter_decay_bdry hτ_pos hτ_lt1 hθ_pos hθ_lt_τγ hγb_lt1.le hr₀_pos
      (by positivity : 0 ≤ Bconst * (K / lam))
      (fun r hr _ => sub_nonneg.2 (hm_le_M r hr)) hstep
    set lq : ℝ := sInf (Set.range (fun k : ℕ => Msup (τ ^ k * r₀)))
    have hbdd_M : BddBelow (Set.range (fun k : ℕ => Msup (τ ^ k * r₀))) :=
      ⟨-(K / lam), by
        rintro _ ⟨k, rfl⟩
        exact (hm_ge _ (by positivity)).trans (hm_le_M _ (by positivity))⟩
    have hlq_le_M : ∀ k : ℕ, lq ≤ Msup (τ ^ k * r₀) := fun k =>
      csInf_le hbdd_M ⟨k, rfl⟩
    have hm_le_lq : ∀ k : ℕ, minf (τ ^ k * r₀) ≤ lq := fun k => by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨j, rfl⟩
      have hmax_pos : 0 < τ ^ max k j * r₀ := by positivity
      have h1 : τ ^ max k j * r₀ ≤ τ ^ k * r₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le (le_max_left k j))
          hr₀_pos.le
      have h2 : τ ^ max k j * r₀ ≤ τ ^ j * r₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le (le_max_right k j))
          hr₀_pos.le
      exact (hm_mono _ _ hmax_pos h1).trans
        ((hm_le_M _ hmax_pos).trans (hM_mono _ _ hmax_pos h2))
    have hlq_abs : |lq| ≤ K / lam := by
      have h1 := hm_le_lq 0
      have h2 := hlq_le_M 0
      simp only [pow_zero, one_mul] at h1 h2
      exact abs_le.2 ⟨(hm_ge r₀ hr₀_pos).trans h1, h2.trans (hM_le r₀ hr₀_pos)⟩
    refine ⟨lq, hlq_abs, fun x hx => ?_⟩
    have hxq_pos : 0 < ‖x - q‖ := by
      have hne : x ≠ q := by
        intro heq; subst heq
        have h1 := mem_ball_zero_iff.1 hx
        linarith
      exact norm_pos_iff.2 (sub_ne_zero.2 hne)
    by_cases hbig : r₀ ≤ ‖x - q‖
    · have h1 : |w x / ballDist x - lq| ≤ 2 * (K / lam) := by
        have ha1 := hglob x hx
        calc |w x / ballDist x - lq| ≤ |w x / ballDist x| + |lq| := abs_sub _ _
          _ ≤ K / lam + K / lam := add_le_add ha1 hlq_abs
          _ = 2 * (K / lam) := by ring
      have hrpow_ge : r₀ ^ γb ≤ ‖x - q‖ ^ γb :=
        Real.rpow_le_rpow hr₀_pos.le hbig hγb_pos.le
      have hCbig_le : Cbig ≤ Cb := le_max_right _ _
      calc |w x / ballDist x - lq| ≤ 2 * (K / lam) := h1
        _ = Cbig * (K / lam) * r₀ ^ γb := by
            simp only [Cbig]; field_simp [(Real.rpow_pos_of_pos hr₀_pos γb).ne']
        _ ≤ Cb * (K / lam) * ‖x - q‖ ^ γb :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCbig_le (by positivity)) hrpow_ge
              (by positivity) (by positivity)
    · rw [not_le] at hbig
      set s : ℝ := ‖x - q‖ / r₀
      have hs_pos : 0 < s := div_pos hxq_pos hr₀_pos
      have hs_lt1 : s < 1 := (div_lt_one hr₀_pos).2 hbig
      have hlogs_neg : Real.log s < 0 := Real.log_neg hs_pos hs_lt1
      have hratio_nn : 0 ≤ Real.log s / Real.log τ := div_nonneg_of_nonpos hlogs_neg.le hlogτ.le
      set k : ℕ := ⌊Real.log s / Real.log τ⌋₊
      have hk_le : (k : ℝ) ≤ Real.log s / Real.log τ := Nat.floor_le hratio_nn
      have hk_lt : Real.log s / Real.log τ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hs_le_τk : s ≤ τ ^ k := by
        have h1 : Real.log s ≤ (k : ℝ) * Real.log τ := (le_div_iff_of_neg hlogτ).1 hk_le
        have h2 : Real.log s ≤ Real.log (τ ^ k) := by rw [Real.log_pow]; exact h1
        exact (Real.log_le_log_iff hs_pos (by positivity)).1 h2
      have hτk1_lt_s : τ ^ (k + 1) < s := by
        have h1 : ((k : ℝ) + 1) * Real.log τ < Real.log s := (div_lt_iff_of_neg hlogτ).1 hk_lt
        have h2 : Real.log (τ ^ (k + 1)) < Real.log s := by
          rw [Real.log_pow]; simpa [Nat.cast_add, Nat.cast_one] using h1
        exact (Real.log_lt_log_iff (by positivity) hs_pos).1 h2
      have hex_k₀ : ∃ k₀ : ℕ, τ ^ (k₀ + 1) * r₀ ≤ ‖x - q‖ ∧ ‖x - q‖ < τ ^ k₀ * r₀ := by
        by_cases hstrict : ‖x - q‖ < τ ^ k * r₀
        · exact ⟨k, ((le_div_iff₀ hr₀_pos).1 hτk1_lt_s.le), hstrict⟩
        · rw [not_lt] at hstrict
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0'] at hstrict; simp at hstrict; linarith
          refine ⟨k - 1, ?_, ?_⟩
          · rwa [Nat.sub_add_cancel hk_pos]
          · have hlt_pow : τ ^ k < τ ^ (k - 1) := by
              have : τ ^ k = τ * τ ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
              rw [this]
              exact mul_lt_of_lt_one_left (by positivity) hτ_lt1
            have hle_k : ‖x - q‖ ≤ τ ^ k * r₀ := (div_le_iff₀ hr₀_pos).1 hs_le_τk
            calc ‖x - q‖ ≤ τ ^ k * r₀ := hle_k
              _ < τ ^ (k - 1) * r₀ := mul_lt_mul_of_pos_right hlt_pow hr₀_pos
      obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ := hex_k₀
      have hx_in_D : x ∈ D (τ ^ k₀ * r₀) := ⟨hx, by simpa [mem_ball, dist_eq_norm] using hk₀_hi⟩
      have hx_le_M : w x / ballDist x ≤ Msup (τ ^ k₀ * r₀) :=
        le_csSup (hbdd_ab _) ⟨x, hx_in_D, rfl⟩
      have hm_le_x : minf (τ ^ k₀ * r₀) ≤ w x / ballDist x :=
        csInf_le (hbdd_be _) ⟨x, hx_in_D, rfl⟩
      have hdiff_le : |w x / ballDist x - lq| ≤ ω (τ ^ k₀ * r₀) :=
        abs_le.2 ⟨by linarith [hm_le_lq k₀, hlq_le_M k₀], by linarith [hm_le_lq k₀, hlq_le_M k₀]⟩
      have hω0_le : ω r₀ ≤ 2 * (K / lam) := by
        have h1 := hM_le r₀ hr₀_pos
        have h2 := hm_ge r₀ hr₀_pos
        simp only [ω]; linarith
      have hpow_le : (τ ^ γb) ^ k₀ ≤ τ ^ (-γb) * (‖x - q‖ / r₀) ^ γb := by
        have h1 : τ ^ (k₀ + 1) ≤ ‖x - q‖ / r₀ := (le_div_iff₀ hr₀_pos).2 hk₀_lo
        have h2 : (τ ^ (k₀ + 1)) ^ γb ≤ (‖x - q‖ / r₀) ^ γb :=
          Real.rpow_le_rpow (by positivity) h1 hγb_pos.le
        have h3 : (τ ^ (k₀ + 1)) ^ γb = τ ^ γb * (τ ^ γb) ^ k₀ := by
          rw [pow_succ', Real.mul_rpow hτ_pos.le (by positivity), ← Real.rpow_natCast τ k₀,
            ← Real.rpow_mul hτ_pos.le, mul_comm (k₀ : ℝ) γb, Real.rpow_mul hτ_pos.le,
            Real.rpow_natCast]
        rw [h3] at h2
        have h4 : (τ ^ γb) ^ k₀ = τ ^ (-γb) * (τ ^ γb * (τ ^ γb) ^ k₀) := by
          rw [← mul_assoc, Real.rpow_neg hτ_pos.le,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hτ_pos γb).ne', one_mul]
        rw [h4]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hdiv_rpow : (‖x - q‖ / r₀) ^ γb = ‖x - q‖ ^ γb / r₀ ^ γb :=
        Real.div_rpow hxq_pos.le hr₀_pos.le γb
      have hCsmall_le : Csmall ≤ Cb := le_max_left _ _
      calc |w x / ballDist x - lq| ≤ ω (τ ^ k₀ * r₀) := hdiff_le
        _ ≤ (ω r₀ + Bconst * (K / lam) / (τ ^ γb - θ)) * (τ ^ γb) ^ k₀ := hiter k₀
        _ ≤ ((2 + Bconst / (τ ^ γb - θ)) * (K / lam)) * (τ ^ (-γb) * (‖x - q‖ / r₀) ^ γb) := by
            refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
            have : Bconst * (K / lam) / (τ ^ γb - θ) =
                (Bconst / (τ ^ γb - θ)) * (K / lam) := by ring
            linarith
        _ = Csmall * (K / lam) * ‖x - q‖ ^ γb := by
            rw [hdiv_rpow]; simp only [Csmall]; ring
        _ ≤ Cb * (K / lam) * ‖x - q‖ ^ γb :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCsmall_le (by positivity)) (by positivity)
  classical
  let ℓ : E → ℝ := fun q => if hq : q ∈ sphere (0 : E) 1 then (hex_q q hq).choose else 0
  have hℓ_abs : ∀ q ∈ sphere (0 : E) 1, |ℓ q| ≤ K / lam := fun q hq => by
    simp only [ℓ, hq, ↓reduceDIte]
    exact (hex_q q hq).choose_spec.1
  have hℓ_hol : ∀ q ∈ sphere (0 : E) 1, ∀ x ∈ ball (0 : E) 1,
      |w x / ballDist x - ℓ q| ≤ Cb * (K / lam) * ‖x - q‖ ^ γb := fun q hq x hx => by
    simp only [ℓ, hq, ↓reduceDIte]
    exact (hex_q q hq).choose_spec.2 x hx
  refine ⟨ℓ, hℓ_abs, hℓ_hol, fun q₁ hq₁ q₂ hq₂ => ?_⟩
  by_cases h12 : q₁ = q₂
  · subst h12; simp [Real.zero_rpow hγb_pos.ne']
  have hd_pos : 0 < ‖q₁ - q₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h12)
  set t : ℝ := min (‖q₁ - q₂‖ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hd_pos) (by norm_num)
  have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hq₁_norm : ‖q₁‖ = 1 := mem_sphere_zero_iff_norm.1 hq₁
  set x : E := (1 - t) • q₁
  have hx_ball : x ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, show x = (1 - t) • q₁ from rfl, norm_smul, hq₁_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hx_q₁ : ‖x - q₁‖ ≤ ‖q₁ - q₂‖ := by
    have h1 : x - q₁ = (-t) • q₁ := by simp only [x, sub_smul, one_smul]; module
    rw [h1, norm_smul, hq₁_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht_pos.le]
    exact (min_le_left _ _).trans (by linarith)
  have hx_q₂ : ‖x - q₂‖ ≤ 2 * ‖q₁ - q₂‖ := by
    have htri : ‖x - q₂‖ ≤ ‖x - q₁‖ + ‖q₁ - q₂‖ := by
      simpa [dist_eq_norm] using dist_triangle x q₁ q₂
    linarith
  have h2pow : (2 : ℝ) ^ γb ≤ 2 := by
    have h1 : (2 : ℝ) ^ γb ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hγb_lt1.le
    simpa using h1
  have h1 := hℓ_hol q₁ hq₁ x hx_ball
  have h2 := hℓ_hol q₂ hq₂ x hx_ball
  have hpow1 : ‖x - q₁‖ ^ γb ≤ ‖q₁ - q₂‖ ^ γb :=
    Real.rpow_le_rpow (norm_nonneg _) hx_q₁ hγb_pos.le
  have hpow2 : ‖x - q₂‖ ^ γb ≤ 2 * ‖q₁ - q₂‖ ^ γb := by
    calc ‖x - q₂‖ ^ γb ≤ (2 * ‖q₁ - q₂‖) ^ γb :=
          Real.rpow_le_rpow (norm_nonneg _) hx_q₂ hγb_pos.le
      _ = (2 : ℝ) ^ γb * ‖q₁ - q₂‖ ^ γb := Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ 2 * ‖q₁ - q₂‖ ^ γb := mul_le_mul_of_nonneg_right h2pow (by positivity)
  have htri_l : |ℓ q₁ - ℓ q₂| ≤ |w x / ballDist x - ℓ q₁| + |w x / ballDist x - ℓ q₂| := by
    have : ℓ q₁ - ℓ q₂ = (w x / ballDist x - ℓ q₂) - (w x / ballDist x - ℓ q₁) := by ring
    rw [this]
    linarith [abs_sub (w x / ballDist x - ℓ q₂) (w x / ballDist x - ℓ q₁)]
  calc |ℓ q₁ - ℓ q₂|
      ≤ Cb * (K / lam) * ‖x - q₁‖ ^ γb + Cb * (K / lam) * ‖x - q₂‖ ^ γb :=
        htri_l.trans (add_le_add h1 h2)
    _ ≤ Cb * (K / lam) * ‖q₁ - q₂‖ ^ γb + Cb * (K / lam) * (2 * ‖q₁ - q₂‖ ^ γb) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow1 (by positivity))
          (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    _ = 3 * Cb * (K / lam) * ‖q₁ - q₂‖ ^ γb := by ring

end TauCeti.PDE
