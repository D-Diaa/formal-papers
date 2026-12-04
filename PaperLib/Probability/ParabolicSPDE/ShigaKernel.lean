module

public import PaperLib.Probability.ParabolicSPDE.DalangRegularity
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
public import TauCeti.Analysis.PDE.HeatKernel.Smoothing

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Heat Kernel Estimates, Tempered Heat Flow, and Duhamel Taylor Bounds for Shiga's SPDE

This module provides (under standard Lean axioms) one-dimensional heat-kernel estimates supporting
Shiga's
non-Lipschitz tempered 1D parabolic SPDE weak-existence proof:

1. Exact exponential-weight heat-kernel integrals (`integral_heatKernel_mul_exp`,
   `integral_heatKernel_mul_exp_abs_le`, `integral_heatKernel_sq_mul_exp_abs_le`).
2. Spatial and temporal $L^2$ and $L^1$ heat-kernel increment bounds
   (`integral_sq_heatKernel_sub_spatial_le`, `integral_sq_heatKernel_sub_temporal_le`,
   `integral_abs_heatKernel_sub_spatial_le`, `integral_abs_heatKernel_sub_temporal_le`).
3. Tempered heat flow (`shigaHeatFlow`): nonnegativity, tempered growth, semigroup property,
   joint space-time continuity, and uniform compact convergence of cutoff/piecewise-linear
   approximations.
4. Second-order exponentially weighted Duhamel Taylor estimate for $C_c^\infty(\mathbb{R})$
   test functions (`shigaHeatFlow_taylor_bound`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti Topology
open scoped Convolution ENNReal NNReal Laplacian

namespace ProbabilityTheory.Shiga

/-! ### Section 1: 1D Heat Kernel Identities and Exponential Weight Integrals -/

section ExponentialWeights

/-- Explicit 1D formula for `TauCeti.heatKernel t x` at `t > 0`. -/
lemma heatKernel1D_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x = 1 / √(4 * π * t) * exp (-x ^ 2 / (4 * t)) := by
  rw [heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < 4 * π * t := by positivity
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, rpow_neg hpos.le, ← sqrt_eq_rpow, one_div]

/-- Exact squaring identity: `K_t(x)² = (8πt)^(-1/2) K_{t/2}(x)` in 1D. -/
lemma heatKernel1D_sq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ^ 2 = (1 / √(8 * π * t)) * heatKernel (t / 2) x := by
  have ht2 : 0 < t / 2 := half_pos ht
  rw [heatKernel1D_eq ht, heatKernel1D_eq ht2, mul_pow, ← exp_nat_mul]
  have hsq : (1 / √(4 * π * t)) ^ 2 = 1 / √(8 * π * t) * (1 / √(4 * π * (t / 2))) := by
    rw [one_div, inv_pow, sq_sqrt (by positivity), one_div, one_div, ← mul_inv,
      ← sqrt_mul (by positivity)]
    congr 1
    rw [show 8 * π * t * (4 * π * (t / 2)) = (4 * π * t) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [hsq, mul_assoc]
  congr 2
  push_cast
  field_simp [ht.ne']

/-- Completing-the-square identity for `K_t(z) e^{a z}`. -/
lemma heatKernel1D_mul_exp {t : ℝ} (ht : 0 < t) (a z : ℝ) :
    heatKernel t z * exp (a * z) = exp (a ^ 2 * t) * heatKernel t (z - 2 * a * t) := by
  rw [heatKernel1D_eq ht, heatKernel1D_eq ht]
  have hexp : exp (-z ^ 2 / (4 * t)) * exp (a * z) =
      exp (a ^ 2 * t) * exp (-(z - 2 * a * t) ^ 2 / (4 * t)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp [ht.ne']
    ring
  calc 1 / √(4 * π * t) * exp (-z ^ 2 / (4 * t)) * exp (a * z)
      = 1 / √(4 * π * t) * (exp (-z ^ 2 / (4 * t)) * exp (a * z)) := by ring
    _ = 1 / √(4 * π * t) * (exp (a ^ 2 * t) * exp (-(z - 2 * a * t) ^ 2 / (4 * t))) := by
        rw [hexp]
    _ = exp (a ^ 2 * t) * (1 / √(4 * π * t) * exp (-(z - 2 * a * t) ^ 2 / (4 * t))) := by ring

/-- `z ↦ K_t(z) e^{a z}` is integrable for all `t > 0` and `a : ℝ`. -/
lemma integrable_heatKernel_mul_exp {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Integrable (fun z : ℝ ↦ heatKernel t z * exp (a * z)) := by
  have hfun : (fun z : ℝ ↦ heatKernel t z * exp (a * z)) =
      fun z : ℝ ↦ exp (a ^ 2 * t) * heatKernel t (z - 2 * a * t) :=
    funext (heatKernel1D_mul_exp ht a)
  rw [hfun]
  exact ((integrable_heatKernel (E := ℝ) ht).comp_sub_right (2 * a * t)).const_mul _

/-- Exact Gaussian MGF identity: `∫ K_t(z) e^{a z} dz = e^{a² t}`. -/
theorem integral_heatKernel_mul_exp {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ z : ℝ, heatKernel t z * exp (a * z) = exp (a ^ 2 * t) := by
  have hfun : (fun z : ℝ ↦ heatKernel t z * exp (a * z)) =
      fun z : ℝ ↦ exp (a ^ 2 * t) * heatKernel t (z - 2 * a * t) :=
    funext (heatKernel1D_mul_exp ht a)
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun z : ℝ ↦ heatKernel t z),
    integral_heatKernel ht, mul_one]

/-- Integrability of `y ↦ K_t(x - y) e^{a |y|}`. -/
lemma integrable_heatKernel_mul_exp_abs {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel t (x - y) * exp (a * |y|)) := by
  have hdom : Integrable (fun y : ℝ ↦
      exp (|a| * |x|) * (heatKernel t (x - y) * exp (|a| * (x - y)) +
        heatKernel t (x - y) * exp (-|a| * (x - y)))) := by
    have h1 := (integrable_heatKernel_mul_exp ht |a|).comp_sub_left x
    have h2 := (integrable_heatKernel_mul_exp ht (-|a|)).comp_sub_left x
    exact (h1.add h2).const_mul _
  refine hdom.mono' ?_ (.of_forall fun y ↦ ?_)
  · exact ((contDiff_heatKernel t (k := 0)).continuous.comp (continuous_const.sub continuous_id)
      |>.mul (continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (exp_pos _).le)]
    have h1 : a * |y| ≤ |a| * |x| + |a| * |x - y| := by
      have htri : |y| ≤ |x| + |x - y| := by
        have := abs_sub_abs_le_abs_sub y x
        linarith [abs_sub_comm y x]
      calc a * |y| ≤ |a| * |y| := mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg y)
        _ ≤ |a| * (|x| + |x - y|) := mul_le_mul_of_nonneg_left htri (abs_nonneg a)
        _ = |a| * |x| + |a| * |x - y| := by ring
    have h2 : exp (|a| * |x - y|) ≤ exp (|a| * (x - y)) + exp (-|a| * (x - y)) := by
      rcases le_total 0 (x - y) with h | h
      · rw [abs_of_nonneg h]; linarith [exp_pos (-|a| * (x - y))]
      · rw [abs_of_nonpos h, show |a| * -(x - y) = -|a| * (x - y) by ring]
        linarith [exp_pos (|a| * (x - y))]
    have hK := (heatKernel_pos ht (x - y)).le
    calc heatKernel t (x - y) * exp (a * |y|)
        ≤ heatKernel t (x - y) * exp (|a| * |x| + |a| * |x - y|) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 h1) hK
      _ = exp (|a| * |x|) * (heatKernel t (x - y) * exp (|a| * |x - y|)) := by rw [exp_add]; ring
      _ ≤ exp (|a| * |x|) * (heatKernel t (x - y) *
            (exp (|a| * (x - y)) + exp (-|a| * (x - y)))) := by
          gcongr
      _ = exp (|a| * |x|) * (heatKernel t (x - y) * exp (|a| * (x - y)) +
            heatKernel t (x - y) * exp (-|a| * (x - y))) := by ring

/-- Weighted Gaussian integral bound:
`∫ K_t(x - y) e^{a |y|} dy ≤ 2 e^{a² t} e^{a |x|}` for `t > 0, a ≥ 0`. -/
theorem integral_heatKernel_mul_exp_abs_le {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ∫ y : ℝ, heatKernel t (x - y) * exp (a * |y|) ≤ 2 * exp (a ^ 2 * t) * exp (a * |x|) := by
  have h1 := (integrable_heatKernel_mul_exp ht a).comp_sub_left x
  have h2 := (integrable_heatKernel_mul_exp ht (-a)).comp_sub_left x
  have hpt : ∀ y : ℝ, heatKernel t (x - y) * exp (a * |y|) ≤
      exp (a * |x|) * (heatKernel t (x - y) * exp (a * (x - y)) +
        heatKernel t (x - y) * exp (-a * (x - y))) := fun y ↦ by
    have htri : |y| ≤ |x| + |x - y| := by
      have := abs_sub_abs_le_abs_sub y x
      linarith [abs_sub_comm y x]
    have h2' : exp (a * |x - y|) ≤ exp (a * (x - y)) + exp (-a * (x - y)) := by
      rcases le_total 0 (x - y) with h | h
      · rw [abs_of_nonneg h]; linarith [exp_pos (-a * (x - y))]
      · rw [abs_of_nonpos h, show a * -(x - y) = -a * (x - y) by ring]
        linarith [exp_pos (a * (x - y))]
    have hK := (heatKernel_pos ht (x - y)).le
    calc heatKernel t (x - y) * exp (a * |y|)
        ≤ heatKernel t (x - y) * exp (a * |x| + a * |x - y|) := by
          gcongr; nlinarith
      _ = exp (a * |x|) * (heatKernel t (x - y) * exp (a * |x - y|)) := by rw [exp_add]; ring
      _ ≤ exp (a * |x|) * (heatKernel t (x - y) *
            (exp (a * (x - y)) + exp (-a * (x - y)))) := by gcongr
      _ = exp (a * |x|) * (heatKernel t (x - y) * exp (a * (x - y)) +
            heatKernel t (x - y) * exp (-a * (x - y))) := by ring
  calc ∫ y : ℝ, heatKernel t (x - y) * exp (a * |y|)
      ≤ ∫ y : ℝ, exp (a * |x|) * (heatKernel t (x - y) * exp (a * (x - y)) +
          heatKernel t (x - y) * exp (-a * (x - y))) :=
        integral_mono (integrable_heatKernel_mul_exp_abs ht a x) ((h1.add h2).const_mul _) hpt
    _ = exp (a * |x|) * ((∫ y : ℝ, heatKernel t (x - y) * exp (a * (x - y))) +
          ∫ y : ℝ, heatKernel t (x - y) * exp (-a * (x - y))) := by
        rw [integral_const_mul, integral_add h1 h2]
    _ = exp (a * |x|) * ((∫ z : ℝ, heatKernel t z * exp (a * z)) +
          ∫ z : ℝ, heatKernel t z * exp (-a * z)) := by
        rw [integral_sub_left_eq_self (fun z : ℝ ↦ heatKernel t z * exp (a * z)),
          integral_sub_left_eq_self (fun z : ℝ ↦ heatKernel t z * exp (-a * z))]
    _ = 2 * exp (a ^ 2 * t) * exp (a * |x|) := by
        rw [integral_heatKernel_mul_exp ht a, integral_heatKernel_mul_exp ht (-a), neg_sq]
        ring

/-- Weighted squared heat-kernel integral bound:
`∫ K_t(x - y)² e^{a |y|} dy ≤ (2 / √(8πt)) e^{a² t / 2} e^{a |x|}`. -/
theorem integral_heatKernel_sq_mul_exp_abs_le {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ∫ y : ℝ, heatKernel t (x - y) ^ 2 * exp (a * |y|) ≤
      (2 / √(8 * π * t)) * exp (a ^ 2 * t / 2) * exp (a * |x|) := by
  have hfun : (fun y : ℝ ↦ heatKernel t (x - y) ^ 2 * exp (a * |y|)) =
      fun y : ℝ ↦ (1 / √(8 * π * t)) * (heatKernel (t / 2) (x - y) * exp (a * |y|)) := by
    ext y; rw [heatKernel1D_sq ht]; ring
  rw [hfun, integral_const_mul]
  calc (1 / √(8 * π * t)) * ∫ y : ℝ, heatKernel (t / 2) (x - y) * exp (a * |y|)
      ≤ (1 / √(8 * π * t)) * (2 * exp (a ^ 2 * (t / 2)) * exp (a * |x|)) :=
        mul_le_mul_of_nonneg_left (integral_heatKernel_mul_exp_abs_le (half_pos ht) ha x)
          (by positivity)
    _ = (2 / √(8 * π * t)) * exp (a ^ 2 * t / 2) * exp (a * |x|) := by ring_nf

/-- Integrability of `y ↦ K_t(x - y)² e^{a |y|}`. -/
lemma integrable_heatKernel_sq_mul_exp_abs {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel t (x - y) ^ 2 * exp (a * |y|)) := by
  have hfun : (fun y : ℝ ↦ heatKernel t (x - y) ^ 2 * exp (a * |y|)) =
      fun y : ℝ ↦ (1 / √(8 * π * t)) * (heatKernel (t / 2) (x - y) * exp (a * |y|)) := by
    ext y; rw [heatKernel1D_sq ht]; ring
  rw [hfun]
  exact (integrable_heatKernel_mul_exp_abs (half_pos ht) a x).const_mul _

end ExponentialWeights

/-! ### Section 2: Spatial and Temporal $L^2$ and $L^1$ Heat Kernel Increment Bounds -/

section IncrementBounds

/-- Elementary interpolation: `min 1 a ≤ a ^ α` for `a ≥ 0` and `0 ≤ α ≤ 1`. -/
lemma min_one_le_rpow {a α : ℝ} (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min 1 a ≤ a ^ α := by
  by_cases ha1 : a ≤ 1
  · rw [min_eq_right ha1]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · rcases eq_or_lt_of_le hα0 with rfl | hαpos
      · simp
      · rw [zero_rpow hαpos.ne']
    · calc a = a ^ (1 : ℝ) := (rpow_one a).symm
        _ ≤ a ^ α := rpow_le_rpow_of_exponent_ge hapos ha1 hα1
  · push Not at ha1
    rw [min_eq_left ha1.le]
    exact one_le_rpow ha1.le hα0

/-- Elementary interpolation: `min 2 a ≤ 2 * a ^ α` for `a ≥ 0` and `0 ≤ α ≤ 1`. -/
lemma min_two_le_two_mul_rpow {a α : ℝ} (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min 2 a ≤ 2 * a ^ α := by
  have h : min 2 a = 2 * min 1 (a / 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [h]
  calc 2 * min 1 (a / 2) ≤ 2 * (a / 2) ^ α :=
        mul_le_mul_of_nonneg_left (min_one_le_rpow (by positivity) hα0 hα1) (by norm_num)
    _ ≤ 2 * a ^ α := by
        gcongr; linarith

/-- Exact `L²` difference formula for two 1D heat kernels. -/
lemma integral_heatKernel_sub_sq_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    ∫ z : ℝ, (heatKernel u (x - z) - heatKernel v (y - z)) ^ 2 =
      1 / √(8 * π * u) + 1 / √(8 * π * v) - 2 * heatKernel (u + v) (x - y) := by
  have hint_mul : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ p q : ℝ,
      Integrable (fun z : ℝ ↦ heatKernel a (p - z) * heatKernel b (q - z)) := fun ha hb p q ↦
    ((memLp_heatKernel (E := ℝ) ha (q := 2)).comp_measurePreserving
      (volume.measurePreserving_sub_left p)).integrable_mul
      ((memLp_heatKernel (E := ℝ) hb (q := 2)).comp_measurePreserving
        (volume.measurePreserving_sub_left q))
  have hint_u : Integrable (fun z : ℝ ↦ heatKernel u (x - z) ^ 2) := by
    simpa only [sq] using hint_mul hu hu x x
  have hint_v : Integrable (fun z : ℝ ↦ heatKernel v (y - z) ^ 2) := by
    simpa only [sq] using hint_mul hv hv y y
  have hint_uv := hint_mul hu hv x y
  calc ∫ z : ℝ, (heatKernel u (x - z) - heatKernel v (y - z)) ^ 2
      = ∫ z : ℝ, ((heatKernel u (x - z) ^ 2 + heatKernel v (y - z) ^ 2) -
          2 * (heatKernel u (x - z) * heatKernel v (y - z))) := by congr 1 with z; ring
    _ = (∫ z : ℝ, (heatKernel u (x - z) ^ 2 + heatKernel v (y - z) ^ 2)) -
          ∫ z : ℝ, 2 * (heatKernel u (x - z) * heatKernel v (y - z)) :=
        integral_sub (hint_u.add hint_v) (hint_uv.const_mul 2)
    _ = 1 / √(8 * π * u) + 1 / √(8 * π * v) - 2 * heatKernel (u + v) (x - y) := by
        rw [integral_add hint_u hint_v, integral_const_mul, integral_heatKernel_sq hu x,
          integral_heatKernel_sq hv y, integral_heatKernel_mul_heatKernel hu hv x y]

/-- Spatial `L²` increment bound for the 1D heat kernel:
`∫ (K_u(x - z) - K_u(x' - z))² dz ≤ (1 / √(2π)) |x - x'|^(1/2) u^(-3/4)`. -/
theorem integral_sq_heatKernel_sub_spatial_le {u : ℝ} (hu : 0 < u) (x x' : ℝ) :
    ∫ z : ℝ, (heatKernel u (x - z) - heatKernel u (x' - z)) ^ 2 ≤
      (1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 4) := by
  rw [integral_heatKernel_sub_sq_eq hu hu x x', heatKernel1D_eq (by positivity)]
  have h1 : 1 / √(8 * π * u) + 1 / √(8 * π * u) -
      2 * (1 / √(4 * π * (u + u)) * exp (-(x - x') ^ 2 / (4 * (u + u)))) =
      (1 / √(2 * π * u)) * (1 - exp (-(x - x') ^ 2 / (8 * u))) := by
    have h8 : √(8 * π * u) = 2 * √(2 * π * u) := by
      rw [show (8 : ℝ) * π * u = 4 * (2 * π * u) by ring, sqrt_mul (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    have h4 : 4 * π * (u + u) = 8 * π * u := by ring
    have h8u : 4 * (u + u) = 8 * u := by ring
    rw [h4, h8u, h8]
    field_simp [sqrt_ne_zero'.2 (by positivity : 0 < 2 * π * u)]
    ring
  rw [h1]
  have hmin : 1 - exp (-(x - x') ^ 2 / (8 * u)) ≤ min 1 ((x - x') ^ 2 / (8 * u)) := by
    refine le_min ?_ ?_
    · linarith [exp_pos (-(x - x') ^ 2 / (8 * u))]
    · have := add_one_le_exp (-(x - x') ^ 2 / (8 * u))
      linarith [show -(x - x') ^ 2 / (8 * u) = -((x - x') ^ 2 / (8 * u)) by ring]
  have hpow : min 1 ((x - x') ^ 2 / (8 * u)) ≤ |x - x'| ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 4) := by
    calc min 1 ((x - x') ^ 2 / (8 * u))
        ≤ ((x - x') ^ 2 / (8 * u)) ^ ((1 : ℝ) / 4) :=
          min_one_le_rpow (by positivity) (by norm_num) (by norm_num)
      _ ≤ (|x - x'| ^ 2 / u) ^ ((1 : ℝ) / 4) := by
          rw [← sq_abs (x - x')]
          gcongr
          linarith
      _ = |x - x'| ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 4) := by
          rw [div_rpow (sq_nonneg _) hu.le, ← rpow_natCast |x - x'| 2,
            ← rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
            div_eq_mul_inv, ← rpow_neg hu.le, show -((1 : ℝ) / 4) = -(1 : ℝ) / 4 by ring]
  calc (1 / √(2 * π * u)) * (1 - exp (-(x - x') ^ 2 / (8 * u)))
      ≤ (1 / √(2 * π * u)) * (|x - x'| ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (hmin.trans hpow) (by positivity)
    _ = (1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 4) := by
        rw [sqrt_mul (by positivity : 0 ≤ 2 * π), one_div, mul_inv,
          show (√u)⁻¹ = u ^ (-(1 : ℝ) / 2) by
            rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, rpow_neg hu.le, ← sqrt_eq_rpow]]
        rw [show (√(2 * π))⁻¹ * u ^ (-(1 : ℝ) / 2) *
              (|x - x'| ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 4)) =
            (1 / √(2 * π)) * |x - x'| ^ ((1 : ℝ) / 2) *
              (u ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 4)) by rw [one_div]; ring, ← rpow_add hu]
        congr 2; ring

/-- Temporal `L²` increment bound for the 1D heat kernel:
`∫ (K_{v+h}(x - z) - K_v(x - z))² dz ≤ (2 / √(8π)) h^(1/4) v^(-3/4)` for `v > 0, h ≥ 0`. -/
theorem integral_sq_heatKernel_sub_temporal_le {v h : ℝ} (hv : 0 < v) (hh : 0 ≤ h) (x : ℝ) :
    ∫ z : ℝ, (heatKernel (v + h) (x - z) - heatKernel v (x - z)) ^ 2 ≤
      (2 / √(8 * π)) * h ^ ((1 : ℝ) / 4) * v ^ (-(3 : ℝ) / 4) := by
  have hvh : 0 < v + h := by linarith
  rw [integral_heatKernel_sub_sq_eq hvh hv x x, heatKernel1D_eq (by positivity)]
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, exp_zero, mul_one]
  have hfactor : 1 / √(8 * π * (v + h)) + 1 / √(8 * π * v) - 2 * (1 / √(4 * π * (v + h + v))) =
      (1 / √(8 * π)) * (1 / √(v + h) + 1 / √v - 2 / √(v + h / 2)) := by
    have h4 : 4 * π * (v + h + v) = 8 * π * (v + h / 2) := by ring
    rw [h4, sqrt_mul (by positivity : 0 ≤ 8 * π), sqrt_mul (by positivity : 0 ≤ 8 * π),
      sqrt_mul (by positivity : 0 ≤ 8 * π)]
    field_simp [sqrt_ne_zero'.2 (by positivity : 0 < 8 * π),
      sqrt_ne_zero'.2 hv, sqrt_ne_zero'.2 hvh, sqrt_ne_zero'.2 (by linarith : 0 < v + h / 2)]
  rw [hfactor]
  have hvh2 : 0 < v + h / 2 := by linarith
  have hle1 : 1 / √(v + h) + 1 / √v - 2 / √(v + h / 2) ≤ 2 / √v := by
    have h1 : 1 / √(v + h) ≤ 1 / √v :=
      one_div_le_one_div_of_le (sqrt_pos.2 hv) (sqrt_le_sqrt (by linarith))
    have h2 : 0 ≤ 2 / √(v + h / 2) := by positivity
    have h2v : 2 / √v = 1 / √v + 1 / √v := by ring
    linarith
  have hle2 : 1 / √(v + h) + 1 / √v - 2 / √(v + h / 2) ≤ (2 / √v) * (h / v) := by
    have h1 : 1 / √(v + h) ≤ 1 / √(v + h / 2) :=
      one_div_le_one_div_of_le (sqrt_pos.2 hvh2) (sqrt_le_sqrt (by linarith))
    have hdiff : 1 / √v - 1 / √(v + h / 2) ≤ h / (2 * v * √v) := by
      have hnum : √(v + h / 2) - √v = (h / 2) / (√(v + h / 2) + √v) := by
        have hpos : 0 < √(v + h / 2) + √v := by positivity
        rw [eq_div_iff hpos.ne']
        nlinarith [sq_sqrt hvh2.le, sq_sqrt hv.le]
      have h1' : 1 / √v - 1 / √(v + h / 2) = (√(v + h / 2) - √v) / (√v * √(v + h / 2)) := by
        field_simp [sqrt_ne_zero'.2 hv, sqrt_ne_zero'.2 hvh2]
      rw [h1', hnum, div_div]
      have hden : 2 * v * √v ≤ (√(v + h / 2) + √v) * (√v * √(v + h / 2)) := by
        have hle_sq : √v ≤ √(v + h / 2) := sqrt_le_sqrt (by linarith)
        have h2v : 2 * √v ≤ √(v + h / 2) + √v := by linarith
        have hv_le : v ≤ √v * √(v + h / 2) := by
          calc v = √v * √v := (mul_self_sqrt hv.le).symm
            _ ≤ √v * √(v + h / 2) := mul_le_mul_of_nonneg_left hle_sq (sqrt_nonneg _)
        calc 2 * v * √v = (2 * √v) * v := by ring
          _ ≤ (√(v + h / 2) + √v) * (√v * √(v + h / 2)) :=
              mul_le_mul h2v hv_le hv.le (by positivity)
      calc h / 2 / ((√(v + h / 2) + √v) * (√v * √(v + h / 2)))
          ≤ h / ((√(v + h / 2) + √v) * (√v * √(v + h / 2))) := by
            gcongr; linarith
        _ ≤ h / (2 * v * √v) := div_le_div_of_nonneg_left hh (by positivity) hden
    have h2' : h / (2 * v * √v) ≤ (2 / √v) * (h / v) := by
      have : (2 / √v) * (h / v) - h / (2 * v * √v) = (3 * h) / (2 * v * √v) := by
        field_simp [hv.ne', sqrt_ne_zero'.2 hv]; ring
      linarith [show 0 ≤ (3 * h) / (2 * v * √v) by positivity]
    have h2m : 2 / √(v + h / 2) = 1 / √(v + h / 2) + 1 / √(v + h / 2) := by ring
    linarith
  have hmin : 1 / √(v + h) + 1 / √v - 2 / √(v + h / 2) ≤ (2 / √v) * min 1 (h / v) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    exact le_min hle1 hle2
  have hpow : min 1 (h / v) ≤ h ^ ((1 : ℝ) / 4) * v ^ (-(1 : ℝ) / 4) := by
    calc min 1 (h / v) ≤ (h / v) ^ ((1 : ℝ) / 4) :=
          min_one_le_rpow (by positivity) (by norm_num) (by norm_num)
      _ = h ^ ((1 : ℝ) / 4) * v ^ (-(1 : ℝ) / 4) := by
          rw [div_rpow hh hv.le, div_eq_mul_inv, ← rpow_neg hv.le,
            show -((1 : ℝ) / 4) = -(1 : ℝ) / 4 by ring]
  calc (1 / √(8 * π)) * (1 / √(v + h) + 1 / √v - 2 / √(v + h / 2))
      ≤ (1 / √(8 * π)) * ((2 / √v) * (h ^ ((1 : ℝ) / 4) * v ^ (-(1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left (hmin.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
          (by positivity)
    _ = (2 / √(8 * π)) * h ^ ((1 : ℝ) / 4) * v ^ (-(3 : ℝ) / 4) := by
        rw [show (2 : ℝ) / √v = 2 * v ^ (-(1 : ℝ) / 2) by
          rw [div_eq_mul_inv, show -(1 : ℝ) / 2 = -(1 / 2) by ring, rpow_neg hv.le, ← sqrt_eq_rpow]]
        rw [show (1 / √(8 * π)) * (2 * v ^ (-(1 : ℝ) / 2) *
              (h ^ ((1 : ℝ) / 4) * v ^ (-(1 : ℝ) / 4))) =
            (2 / √(8 * π)) * h ^ ((1 : ℝ) / 4) *
              (v ^ (-(1 : ℝ) / 2) * v ^ (-(1 : ℝ) / 4)) by ring, ← rpow_add hv]
        congr 2; ring

/-- Exact `L¹` norm of the spatial derivative of the 1D heat kernel:
`∫ |-(w / (2u)) K_u(w)| dw = 1 / √(π u)`. -/
lemma integral_abs_deriv_heatKernel1D {u : ℝ} (hu : 0 < u) :
    ∫ w : ℝ, |-(w / (2 * u)) * heatKernel u w| = 1 / √(π * u) := by
  have hint_pos :
      IntegrableOn (fun w : ℝ ↦ (w / (2 * u)) * exp (-w ^ 2 / (4 * u))) (Ioi 0) volume := by
    have hdom : Integrable (fun w : ℝ ↦ (1 + |w|) * heatKernel u w) := by
      obtain ⟨C, -, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) hu 1
      refine ((integrable_heatKernel (E := ℝ) (by positivity : 0 < 2 * u)).const_mul C).mono'
        (((continuous_const.add continuous_abs).mul
          (contDiff_heatKernel u (k := 0)).continuous).aestronglyMeasurable) (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos hu w).le)]
      simpa only [pow_one, Real.norm_eq_abs] using hC w
    have hle : ∀ w ∈ Ioi (0 : ℝ),
        ‖(w / (2 * u)) * exp (-w ^ 2 / (4 * u))‖ ≤
          (√(4 * π * u) / (2 * u)) * ((1 + |w|) * heatKernel u w) := fun w hw ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hw.le (by positivity)) (exp_pos _).le),
        heatKernel1D_eq hu, abs_of_pos hw]
      have hcancel : (√(4 * π * u) / (2 * u)) *
            ((1 + w) * (1 / √(4 * π * u) * exp (-w ^ 2 / (4 * u)))) =
          ((1 + w) / (2 * u)) * exp (-w ^ 2 / (4 * u)) := by
        field_simp [sqrt_ne_zero'.2 (by positivity : 0 < 4 * π * u), hu.ne']
      rw [hcancel]
      gcongr; linarith
    refine (hdom.const_mul (√(4 * π * u) / (2 * u))).integrableOn.mono' ?_ ?_
    · exact ((continuous_id.div_const _).mul
        (continuous_exp.comp ((continuous_pow 2).neg.div_const _))).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact hle w hw
  have hhalf : ∫ w in Ioi (0 : ℝ), (w / (2 * u)) * exp (-w ^ 2 / (4 * u)) = 1 := by
    have hderiv : ∀ w : ℝ, HasDerivAt (fun t : ℝ ↦ -exp (-t ^ 2 / (4 * u)))
        ((w / (2 * u)) * exp (-w ^ 2 / (4 * u))) w := fun w ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (4 * u)) (-(2 * w) / (4 * u)) w := by
        simpa [neg_div] using ((hasDerivAt_pow 2 w).neg).div_const (4 * u)
      refine h1.exp.neg.congr_deriv ?_
      field_simp [hu.ne']; ring
    have htend : Tendsto (fun t : ℝ ↦ -exp (-t ^ 2 / (4 * u))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -t ^ 2 / (4 * u)) atTop atBot := by
        have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hmul : Tendsto (fun t : ℝ ↦ (4 * u)⁻¹ * t ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (inv_pos.2 (by positivity)) hsq
        exact (tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ by
          simp only [Function.comp_apply]; ring
      simpa using (tendsto_exp_atBot.comp h1).neg
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun w _ ↦ hderiv w) hint_pos htend
    simpa using hint
  have heven : ∫ w : ℝ, |-(w / (2 * u)) * heatKernel u w| =
      (2 / √(4 * π * u)) * ∫ w in Ioi (0 : ℝ), (w / (2 * u)) * exp (-w ^ 2 / (4 * u)) := by
    have hfun : (fun w : ℝ ↦ |-(w / (2 * u)) * heatKernel u w|) =
        fun w : ℝ ↦ (1 / √(4 * π * u)) * ((|w| / (2 * u)) * exp (-w ^ 2 / (4 * u))) := by
      ext w
      rw [heatKernel1D_eq hu, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * u),
        abs_of_pos (mul_pos (by positivity) (exp_pos _))]
      ring
    rw [hfun, integral_const_mul]
    have hpos_int :
        IntegrableOn (fun w : ℝ ↦ (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u))) (Ioi 0) volume :=
      hint_pos.congr_fun (fun w hw ↦ by rw [abs_of_pos hw]) measurableSet_Ioi
    have hneg_int :
        IntegrableOn (fun w : ℝ ↦ (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u))) (Iic 0) volume := by
      open scoped Pointwise in
      have h := hpos_int.comp_neg
      open scoped Pointwise in
      have hsub : -(Ioi (0 : ℝ)) = Iio 0 := by ext w; simp
      rw [hsub] at h
      have hEq : Iio (0 : ℝ) =ᵐ[volume] Iic 0 := Iio_ae_eq_Iic
      refine (h.congr_set_ae hEq.symm).congr_fun
        (fun w _ ↦ by simp [abs_neg]) measurableSet_Iic
    have hsplit : ∫ w : ℝ, (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u)) =
        (∫ w in Iic (0 : ℝ), (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u))) +
          ∫ w in Ioi (0 : ℝ), (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u)) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg_int hpos_int]
    have hsymm : ∫ w in Iic (0 : ℝ), (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u)) =
        ∫ w in Ioi (0 : ℝ), (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u)) := by
      have h := integral_comp_neg_Ioi (f := fun w : ℝ ↦ (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u))) 0
      simpa [abs_neg, neg_sq] using h.symm
    have hcongr : ∫ w in Ioi (0 : ℝ), (|w| / (2 * u)) * exp (-w ^ 2 / (4 * u)) =
        ∫ w in Ioi (0 : ℝ), (w / (2 * u)) * exp (-w ^ 2 / (4 * u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by rw [abs_of_pos hw]
    rw [hsplit, hsymm, hcongr]; ring
  rw [heven, hhalf, mul_one, show 4 * π * u = 4 * (π * u) by ring, sqrt_mul (by norm_num),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  field_simp [sqrt_ne_zero'.2 (by positivity : 0 < π * u)]

/-- Spatial `L¹` increment bound for the 1D heat kernel:
`∫ |K_u(x - z) - K_u(x' - z)| dz ≤ min 2 (|x - x'| / √(π u))`. -/
theorem integral_abs_heatKernel_sub_spatial_le {u : ℝ} (hu : 0 < u) (x x' : ℝ) :
    ∫ z : ℝ, |heatKernel u (x - z) - heatKernel u (x' - z)| ≤
      min 2 (|x - x'| / √(π * u)) := by
  have hint_sub : Integrable (fun z : ℝ ↦ |heatKernel u (x - z) - heatKernel u (x' - z)|) :=
    (((integrable_heatKernel (E := ℝ) hu).comp_sub_left x).sub
      ((integrable_heatKernel (E := ℝ) hu).comp_sub_left x')).abs
  refine le_min ?_ ?_
  · calc ∫ z : ℝ, |heatKernel u (x - z) - heatKernel u (x' - z)|
        ≤ ∫ z : ℝ, (heatKernel u (x - z) + heatKernel u (x' - z)) := by
          refine integral_mono hint_sub
            (((integrable_heatKernel (E := ℝ) hu).comp_sub_left x).add
              ((integrable_heatKernel (E := ℝ) hu).comp_sub_left x')) fun z ↦ ?_
          exact (abs_sub _ _).trans (by
            rw [abs_of_pos (heatKernel_pos hu _), abs_of_pos (heatKernel_pos hu _)])
      _ = 2 := by
          rw [integral_add ((integrable_heatKernel (E := ℝ) hu).comp_sub_left x)
            ((integrable_heatKernel (E := ℝ) hu).comp_sub_left x'),
            integral_sub_left_eq_self, integral_sub_left_eq_self, integral_heatKernel hu]
          norm_num
  · -- Change of variable `w = x' - z`, let `d = x - x'`
    let d : ℝ := x - x'
    have hshift : ∫ z : ℝ, |heatKernel u (x - z) - heatKernel u (x' - z)| =
        ∫ w : ℝ, |heatKernel u (w + d) - heatKernel u w| := by
      have h := integral_sub_left_eq_self
        (fun w : ℝ ↦ |heatKernel u (w + d) - heatKernel u w|) (μ := volume) x'
      rw [← h]
      congr 1 with z; congr 1
      have h1 : x - z = x' - z + d := by simp only [d]; ring
      rw [h1]
    rw [hshift]
    let g : ℝ → ℝ := fun w ↦ -(w / (2 * u)) * heatKernel u w
    have hg_deriv : ∀ w : ℝ, HasDerivAt (heatKernel u : ℝ → ℝ) (g w) w := fun w ↦ by
      have hfun : (heatKernel u : ℝ → ℝ) = fun t ↦ 1 / √(4 * π * u) * exp (-t ^ 2 / (4 * u)) :=
        funext (heatKernel1D_eq hu)
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (4 * u)) (-(2 * w) / (4 * u)) w := by
        simpa [neg_div] using ((hasDerivAt_pow 2 w).neg).div_const (4 * u)
      refine (h1.exp.const_mul (1 / √(4 * π * u))).congr_deriv ?_
      simp only [g, heatKernel1D_eq hu]; field_simp [hu.ne']; ring
    have hg_cont : Continuous g :=
      ((continuous_id.div_const _).neg).mul (contDiff_heatKernel u (k := 0)).continuous
    have hg_int : Integrable (fun w : ℝ ↦ |g w|) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [integral_abs_deriv_heatKernel1D hu]
      exact (div_pos one_pos (sqrt_pos.2 (by positivity))).ne'
    let a : ℝ := min 0 d
    let b : ℝ := max 0 d
    have hab : a ≤ b := min_le_max
    have hba : b - a = |d| := by
      simp only [a, b]
      rcases le_total 0 d with h | h
      · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
      · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]
    have hpt : ∀ w : ℝ, |heatKernel u (w + d) - heatKernel u w| ≤
        ∫ s in Ioc a b, |g (w + s)| := fun w ↦ by
      have hftc : heatKernel u (w + d) - heatKernel u w = ∫ s in (0 : ℝ)..d, g (w + s) := by
        have hcomp : ∀ s ∈ uIcc (0 : ℝ) d,
            HasDerivAt (fun s : ℝ ↦ heatKernel u (w + s)) (g (w + s)) s := fun s _ ↦
          (hg_deriv (w + s)).comp_const_add w
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
          ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 d)).symm
      rw [hftc]
      have h1 : |∫ s in (0 : ℝ)..d, g (w + s)| ≤ ∫ s in a..b, |g (w + s)| := by
        rcases le_total 0 d with h | h
        · have ha0 : a = 0 := min_eq_left h
          have hb0 : b = d := max_eq_right h
          rw [ha0, hb0]
          exact intervalIntegral.abs_integral_le_integral_abs h
        · have ha0 : a = d := min_eq_right h
          have hb0 : b = 0 := max_eq_left h
          rw [ha0, hb0, intervalIntegral.integral_symm d 0, abs_neg]
          exact intervalIntegral.abs_integral_le_integral_abs h
      rwa [intervalIntegral.integral_of_le hab] at h1
    have hprod_int : Integrable (Function.uncurry fun (w s : ℝ) ↦ |g (w + s)|)
        (volume.prod (volume.restrict (Ioc a b))) := by
      have haesm : AEStronglyMeasurable (Function.uncurry fun (w s : ℝ) ↦ |g (w + s)|)
          (volume.prod (volume.restrict (Ioc a b))) :=
        (continuous_abs.comp (hg_cont.comp continuous_add)).aestronglyMeasurable
      rw [integrable_prod_iff' haesm]
      refine ⟨.of_forall fun s ↦ hg_int.comp_add_right s, ?_⟩
      simp_rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (abs_nonneg _),
        integral_add_right_eq_self (fun w ↦ |g w|)]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hint_rhs : Integrable (fun w : ℝ ↦ ∫ s in Ioc a b, |g (w + s)|) :=
      hprod_int.integral_prod_left
    have hint_w : Integrable (fun w : ℝ ↦ |heatKernel u (w + d) - heatKernel u w|) := by
      refine (hint_sub.comp_sub_left x').congr (.of_forall fun w ↦ ?_)
      have h1 : x - (x' - w) = w + d := by dsimp only [d]; ring
      have h2 : x' - (x' - w) = w := by ring
      change |heatKernel u (x - (x' - w)) - heatKernel u (x' - (x' - w))| = _
      rw [h1, h2]
    calc ∫ w : ℝ, |heatKernel u (w + d) - heatKernel u w|
        ≤ ∫ w : ℝ, ∫ s in Ioc a b, |g (w + s)| := integral_mono hint_w hint_rhs hpt
      _ = ∫ s in Ioc a b, ∫ w : ℝ, |g (w + s)| := integral_integral_swap hprod_int
      _ = ∫ _s in Ioc a b, (1 / √(π * u)) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [integral_add_right_eq_self (fun w ↦ |g w|), integral_abs_deriv_heatKernel1D hu]
      _ = |x - x'| / √(π * u) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, hba,
            one_div, div_eq_mul_inv]

/-- Integrability of `|Δ K_r|` in 1D for `r > 0`. -/
lemma integrable_abs_laplacian_heatKernel1D {r : ℝ} (hr : 0 < r) :
    Integrable (fun w : ℝ ↦ |Δ (heatKernel r : ℝ → ℝ) w|) := by
  have hformula : ∀ w : ℝ, Δ (heatKernel r : ℝ → ℝ) w =
      (w ^ 2 / (4 * r ^ 2) - 1 / (2 * r)) * heatKernel r w := fun w ↦ by
    rw [laplacian_heatKernel, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  obtain ⟨C, -, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) hr 2
  have hdom : Integrable (fun w : ℝ ↦ (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w) := by
    have hcont : Continuous (fun w : ℝ ↦ (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w) :=
      (((continuous_pow 2).div_const _).add continuous_const).mul
        (contDiff_heatKernel r (k := 0)).continuous
    refine (((integrable_heatKernel (E := ℝ) (by positivity : 0 < 2 * r)).const_mul
        (C * (1 / (4 * r ^ 2) + 1 / (2 * r))))).mono' hcont.aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos hr w).le)]
    have hw2 : w ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg w, sq_abs w]
    have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have hcoeff : w ^ 2 / (4 * r ^ 2) + 1 / (2 * r) ≤
        (1 / (4 * r ^ 2) + 1 / (2 * r)) * (1 + ‖w‖) ^ 2 := by
      have : w ^ 2 / (4 * r ^ 2) ≤ (1 / (4 * r ^ 2)) * (1 + ‖w‖) ^ 2 := by
        rw [one_div, ← div_eq_inv_mul]; exact div_le_div_of_nonneg_right hw2 (by positivity)
      have : 1 / (2 * r) ≤ (1 / (2 * r)) * (1 + ‖w‖) ^ 2 :=
        le_mul_of_one_le_right (by positivity) h1
      linarith
    calc (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w
        ≤ (1 / (4 * r ^ 2) + 1 / (2 * r)) * ((1 + ‖w‖) ^ 2 * heatKernel r w) := by
          have := mul_le_mul_of_nonneg_right hcoeff (heatKernel_pos hr w).le
          linarith
      _ ≤ (1 / (4 * r ^ 2) + 1 / (2 * r)) * (C * heatKernel (2 * r) w) :=
          mul_le_mul_of_nonneg_left (hC w) (by positivity)
      _ = C * (1 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel (2 * r) w := by ring
  refine hdom.mono' ?_ (.of_forall fun w ↦ ?_)
  · have hcont : Continuous (fun w : ℝ ↦ |Δ (heatKernel r : ℝ → ℝ) w|) := by
      simp_rw [hformula]
      exact continuous_abs.comp ((((continuous_pow 2).div_const _).sub continuous_const).mul
        (contDiff_heatKernel r (k := 0)).continuous)
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (abs_nonneg _), hformula, abs_mul,
      abs_of_pos (heatKernel_pos hr w)]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]))
      (heatKernel_pos hr w).le

/-- Exact `L¹` bound for the Laplacian of the 1D heat kernel:
`∫ |Δ K_r(w)| dw ≤ 1 / r` for `r > 0`. -/
lemma integral_abs_laplacian_heatKernel1D_le {r : ℝ} (hr : 0 < r) :
    ∫ w : ℝ, |Δ (heatKernel r : ℝ → ℝ) w| ≤ 1 / r := by
  have hformula : ∀ w : ℝ, Δ (heatKernel r : ℝ → ℝ) w =
      (w ^ 2 / (4 * r ^ 2) - 1 / (2 * r)) * heatKernel r w := fun w ↦ by
    rw [laplacian_heatKernel, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hdom : Integrable (fun w : ℝ ↦ (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w) := by
    obtain ⟨C, -, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) hr 2
    have hcont : Continuous (fun w : ℝ ↦ (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w) :=
      (((continuous_pow 2).div_const _).add continuous_const).mul
        (contDiff_heatKernel r (k := 0)).continuous
    refine (((integrable_heatKernel (E := ℝ) (by positivity : 0 < 2 * r)).const_mul
        (C * (1 / (4 * r ^ 2) + 1 / (2 * r))))).mono' hcont.aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos hr w).le)]
    have hw2 : w ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg w, sq_abs w]
    have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have hcoeff : w ^ 2 / (4 * r ^ 2) + 1 / (2 * r) ≤
        (1 / (4 * r ^ 2) + 1 / (2 * r)) * (1 + ‖w‖) ^ 2 := by
      have : w ^ 2 / (4 * r ^ 2) ≤ (1 / (4 * r ^ 2)) * (1 + ‖w‖) ^ 2 := by
        rw [one_div, ← div_eq_inv_mul]; exact div_le_div_of_nonneg_right hw2 (by positivity)
      have : 1 / (2 * r) ≤ (1 / (2 * r)) * (1 + ‖w‖) ^ 2 :=
        le_mul_of_one_le_right (by positivity) h1
      linarith
    calc (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w
        ≤ (1 / (4 * r ^ 2) + 1 / (2 * r)) * ((1 + ‖w‖) ^ 2 * heatKernel r w) := by
          have := mul_le_mul_of_nonneg_right hcoeff (heatKernel_pos hr w).le
          linarith
      _ ≤ (1 / (4 * r ^ 2) + 1 / (2 * r)) * (C * heatKernel (2 * r) w) :=
          mul_le_mul_of_nonneg_left (hC w) (by positivity)
      _ = C * (1 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel (2 * r) w := by ring
  have hint_sq : Integrable (fun w : ℝ ↦ (w ^ 2 / (2 * r)) * heatKernel r w) := by
    have h0 : Integrable (fun w : ℝ ↦ (1 / (2 * r)) * heatKernel r w) :=
      (integrable_heatKernel (E := ℝ) hr).const_mul _
    have h1 : (fun w : ℝ ↦ (w ^ 2 / (2 * r)) * heatKernel r w) =
        fun w : ℝ ↦ (2 * r) * ((w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w -
          (1 / (2 * r)) * heatKernel r w) := by
      ext w; field_simp [hr.ne']; ring
    rw [h1]; exact (hdom.sub h0).const_mul _
  -- Integration by parts: `∫ (w²/(2r) - 1) K_r(w) dw = 0`, so `∫ (w²/(2r)) K_r = 1`.
  have hmoment : ∫ w : ℝ, (w ^ 2 / (2 * r)) * heatKernel r w = 1 := by
    have hderiv : ∀ w : ℝ, HasDerivAt (fun t : ℝ ↦ -t * heatKernel r t)
        ((w ^ 2 / (2 * r) - 1) * heatKernel r w) w := fun w ↦ by
      have hK : HasDerivAt (heatKernel r : ℝ → ℝ) (-(w / (2 * r)) * heatKernel r w) w := by
        have hfun : (heatKernel r : ℝ → ℝ) = fun t ↦ 1 / √(4 * π * r) * exp (-t ^ 2 / (4 * r)) :=
          funext (heatKernel1D_eq hr)
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (4 * r)) (-(2 * w) / (4 * r)) w := by
          simpa [neg_div] using ((hasDerivAt_pow 2 w).neg).div_const (4 * r)
        refine (h1.exp.const_mul _).congr_deriv ?_
        dsimp only; field_simp [hr.ne']; ring
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) w := (hasDerivAt_id w).neg
      refine (hneg.mul hK).congr_deriv ?_
      field_simp [hr.ne']; ring
    have hzero : Tendsto (fun t : ℝ ↦ -t * heatKernel r t) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ -t * heatKernel r t) atBot (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ |t| ^ (1 : ℝ) * exp (-(4 * r)⁻¹ * t ^ 2))
          (cocompact ℝ) (𝓝 0) :=
        tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (inv_pos.2 (by positivity)) 1
      have habs : Tendsto (fun t : ℝ ↦ |-t * heatKernel r t|) (cocompact ℝ) (𝓝 0) := by
        refine (hc.const_mul (1 / √(4 * π * r))).congr (fun t ↦ ?_) |>.trans (by simp)
        rw [heatKernel1D_eq hr, abs_mul, abs_neg, rpow_one,
          abs_of_pos (mul_pos (by positivity) (exp_pos _))]
        ring_nf
      have hcoc : Tendsto (fun t : ℝ ↦ -t * heatKernel r t) (cocompact ℝ) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using habs)
      exact ⟨hcoc.mono_left atTop_le_cocompact, hcoc.mono_left atBot_le_cocompact⟩
    have hint_diff : Integrable (fun w : ℝ ↦ (w ^ 2 / (2 * r) - 1) * heatKernel r w) := by
      have : (fun w : ℝ ↦ (w ^ 2 / (2 * r) - 1) * heatKernel r w) =
          fun w ↦ (w ^ 2 / (2 * r)) * heatKernel r w - heatKernel r w := by ext w; ring
      rw [this]; exact hint_sq.sub (integrable_heatKernel hr)
    have h0 := integral_of_hasDerivAt_of_tendsto hderiv hint_diff hzero.2 hzero.1
    rw [sub_self] at h0
    have hsub : ∫ w : ℝ, (w ^ 2 / (2 * r) - 1) * heatKernel r w =
        (∫ w : ℝ, (w ^ 2 / (2 * r)) * heatKernel r w) - ∫ w : ℝ, heatKernel r w := by
      have : (fun w : ℝ ↦ (w ^ 2 / (2 * r) - 1) * heatKernel r w) =
          fun w ↦ (w ^ 2 / (2 * r)) * heatKernel r w - heatKernel r w := by ext w; ring
      rw [this, integral_sub hint_sq (integrable_heatKernel hr)]
    rw [hsub, integral_heatKernel hr] at h0
    linarith
  calc ∫ w : ℝ, |Δ (heatKernel r : ℝ → ℝ) w|
      ≤ ∫ w : ℝ, (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w := by
        refine integral_mono (integrable_abs_laplacian_heatKernel1D hr) hdom fun w ↦ ?_
        rw [hformula, abs_mul, abs_of_pos (heatKernel_pos hr w)]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]))
          (heatKernel_pos hr w).le
    _ = (1 / (2 * r)) * (∫ w : ℝ, (w ^ 2 / (2 * r)) * heatKernel r w) +
          (1 / (2 * r)) * (∫ w : ℝ, heatKernel r w) := by
        have hsplit : (fun w : ℝ ↦ (w ^ 2 / (4 * r ^ 2) + 1 / (2 * r)) * heatKernel r w) =
            fun w ↦ (1 / (2 * r)) * ((w ^ 2 / (2 * r)) * heatKernel r w) +
              (1 / (2 * r)) * heatKernel r w := by
          ext w; field_simp [hr.ne']; ring
        rw [hsplit, integral_add (hint_sq.const_mul _) ((integrable_heatKernel hr).const_mul _),
          integral_const_mul, integral_const_mul]
    _ = 1 / r := by
        rw [hmoment, integral_heatKernel hr]; field_simp [hr.ne']; ring

/-- Temporal `L¹` increment bound for the 1D heat kernel:
`∫ |K_{v+h}(x - z) - K_v(x - z)| dz ≤ min 2 (h / v)` for `v > 0, h ≥ 0`. -/
theorem integral_abs_heatKernel_sub_temporal_le {v h : ℝ} (hv : 0 < v) (hh : 0 ≤ h) (x : ℝ) :
    ∫ z : ℝ, |heatKernel (v + h) (x - z) - heatKernel v (x - z)| ≤ min 2 (h / v) := by
  have hvh : 0 < v + h := by linarith
  have hint_sub : Integrable (fun z : ℝ ↦ |heatKernel (v + h) (x - z) - heatKernel v (x - z)|) :=
    (((integrable_heatKernel (E := ℝ) hvh).comp_sub_left x).sub
      ((integrable_heatKernel (E := ℝ) hv).comp_sub_left x)).abs
  refine le_min ?_ ?_
  · calc ∫ z : ℝ, |heatKernel (v + h) (x - z) - heatKernel v (x - z)|
        ≤ ∫ z : ℝ, (heatKernel (v + h) (x - z) + heatKernel v (x - z)) := by
          refine integral_mono hint_sub
            (((integrable_heatKernel (E := ℝ) hvh).comp_sub_left x).add
              ((integrable_heatKernel (E := ℝ) hv).comp_sub_left x)) fun z ↦ ?_
          exact (abs_sub _ _).trans (by
            rw [abs_of_pos (heatKernel_pos hvh _), abs_of_pos (heatKernel_pos hv _)])
      _ = 2 := by
          rw [integral_add ((integrable_heatKernel (E := ℝ) hvh).comp_sub_left x)
            ((integrable_heatKernel (E := ℝ) hv).comp_sub_left x),
            integral_sub_left_eq_self, integral_sub_left_eq_self,
            integral_heatKernel hvh, integral_heatKernel hv]
          norm_num
  · rw [integral_sub_left_eq_self
      (fun w : ℝ ↦ |heatKernel (v + h) w - heatKernel v w|) (μ := volume) x]
    have hcont_Δ : ContinuousOn (fun p : ℝ × ℝ ↦ |Δ (heatKernel p.2 : ℝ → ℝ) p.1|)
        ((univ : Set ℝ) ×ˢ Icc v (v + h)) := by
      have h1 : ∀ p : ℝ × ℝ, |Δ (heatKernel p.2 : ℝ → ℝ) p.1| =
          |(p.1 ^ 2 / (4 * p.2 ^ 2) - 1 / (2 * p.2)) *
            ((4 * π * p.2) ^ (-(1 : ℝ) / 2) * exp (-p.1 ^ 2 / (4 * p.2)))| := fun p ↦ by
        rw [laplacian_heatKernel, heatKernel_apply, Module.finrank_self, Nat.cast_one,
          Real.norm_eq_abs, sq_abs]
      simp_rw [h1]
      refine continuous_abs.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact (continuousOn_fst.pow 2).div (continuousOn_const.mul (continuousOn_snd.pow 2))
            fun p hp ↦ by have : 0 < p.2 := lt_of_lt_of_le hv hp.2.1; positivity
        · exact continuousOn_const.div (continuousOn_const.mul continuousOn_snd)
            fun p hp ↦ by have : 0 < p.2 := lt_of_lt_of_le hv hp.2.1; positivity
      · refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_snd) fun p hp ↦
            Or.inl (ne_of_gt (by have : 0 < p.2 := lt_of_lt_of_le hv hp.2.1; positivity))
        · refine continuous_exp.comp_continuousOn ?_
          exact (continuousOn_fst.pow 2).neg.div (continuousOn_const.mul continuousOn_snd)
            fun p hp ↦ by have : 0 < p.2 := lt_of_lt_of_le hv hp.2.1; positivity
    have hpt : ∀ w : ℝ, |heatKernel (v + h) w - heatKernel v w| ≤
        ∫ r in Ioc v (v + h), |Δ (heatKernel r : ℝ → ℝ) w| := fun w ↦ by
      have hftc : heatKernel (v + h) w - heatKernel v w =
          ∫ r in v..(v + h), Δ (heatKernel r : ℝ → ℝ) w := by
        have hd : ∀ r ∈ uIcc v (v + h),
            HasDerivAt (fun s : ℝ ↦ heatKernel s w) (Δ (heatKernel r : ℝ → ℝ) w) r := fun r hr ↦ by
          rw [uIcc_of_le (by linarith)] at hr
          exact hasDerivAt_heatKernel (lt_of_lt_of_le hv hr.1) w
        have hint :
            IntervalIntegrable (fun r : ℝ ↦ Δ (heatKernel r : ℝ → ℝ) w) volume v (v + h) := by
          have hc : ContinuousOn (fun r : ℝ ↦ Δ (heatKernel r : ℝ → ℝ) w) (Icc v (v + h)) := by
            have h1 : ∀ r : ℝ, Δ (heatKernel r : ℝ → ℝ) w =
                (w ^ 2 / (4 * r ^ 2) - 1 / (2 * r)) *
                  ((4 * π * r) ^ (-(1 : ℝ) / 2) * exp (-w ^ 2 / (4 * r))) := fun r ↦ by
              rw [laplacian_heatKernel, heatKernel_apply, Module.finrank_self, Nat.cast_one,
                Real.norm_eq_abs, sq_abs]
            simp_rw [h1]
            refine ContinuousOn.mul ?_ ?_
            · refine ContinuousOn.sub ?_ ?_
              · exact (continuousOn_const (c := w ^ 2)).div
                  (continuousOn_const.mul (continuousOn_id.pow 2))
                  fun r hr ↦ by have : 0 < r := lt_of_lt_of_le hv hr.1; positivity
              · exact (continuousOn_const (c := (1 : ℝ))).div
                  (continuousOn_const.mul continuousOn_id)
                  fun r hr ↦ by have : 0 < r := lt_of_lt_of_le hv hr.1; positivity
            · refine ContinuousOn.mul ?_ ?_
              · refine ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun r hr ↦
                  Or.inl (ne_of_gt (by have : 0 < r := lt_of_lt_of_le hv hr.1; positivity))
              · exact continuous_exp.comp_continuousOn
                  ((continuousOn_const (c := -w ^ 2)).div
                    (continuousOn_const.mul continuousOn_id)
                    fun r hr ↦ by have : 0 < r := lt_of_lt_of_le hv hr.1; positivity)
          exact hc.intervalIntegrable_of_Icc (by linarith)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
      rw [hftc]
      exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans_eq
        (intervalIntegral.integral_of_le (by linarith))
    have hprod_int : Integrable (Function.uncurry fun (w r : ℝ) ↦ |Δ (heatKernel r : ℝ → ℝ) w|)
        (volume.prod (volume.restrict (Ioc v (v + h)))) := by
      have haesm : AEStronglyMeasurable
          (Function.uncurry fun (w r : ℝ) ↦ |Δ (heatKernel r : ℝ → ℝ) w|)
          (volume.prod (volume.restrict (Ioc v (v + h)))) := by
        have hsub : (univ : Set ℝ) ×ˢ Ioc v (v + h) ⊆ (univ : Set ℝ) ×ˢ Icc v (v + h) :=
          prod_mono Subset.rfl Ioc_subset_Icc_self
        have hm := (hcont_Δ.mono hsub).aestronglyMeasurable
          (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
          (MeasurableSet.univ.prod measurableSet_Ioc)
        rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm
      rw [integrable_prod_iff' haesm]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact integrable_abs_laplacian_heatKernel1D (lt_trans hv hr.1)
      · refine (integrableOn_const (C := 1 / v) measure_Ioc_lt_top.ne).mono' ?_ ?_
        · have hswap := haesm.comp_quasiMeasurePreserving
            (Measure.measurePreserving_swap (μ := volume.restrict (Ioc v (v + h)))
              (ν := (volume : Measure ℝ))).quasiMeasurePreserving
          exact hswap.norm.integral_prod_right'
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr_pos : 0 < r := lt_trans hv hr.1
          simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (abs_nonneg _),
            Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
          exact (integral_abs_laplacian_heatKernel1D_le hr_pos).trans
            (one_div_le_one_div_of_le hv hr.1.le)
    calc ∫ w : ℝ, |heatKernel (v + h) w - heatKernel v w|
        ≤ ∫ w : ℝ, ∫ r in Ioc v (v + h), |Δ (heatKernel r : ℝ → ℝ) w| :=
          integral_mono (hint_sub.comp_sub_left x |>.congr (.of_forall fun w ↦ by
            dsimp only [Function.comp_apply]; rw [sub_sub_cancel]))
            hprod_int.integral_prod_left hpt
      _ = ∫ r in Ioc v (v + h), ∫ w : ℝ, |Δ (heatKernel r : ℝ → ℝ) w| :=
          integral_integral_swap hprod_int
      _ ≤ ∫ _r in Ioc v (v + h), (1 / v) := by
          refine setIntegral_mono_on hprod_int.integral_prod_right
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr ↦ ?_
          exact (integral_abs_laplacian_heatKernel1D_le (lt_trans hv hr.1)).trans
            (one_div_le_one_div_of_le hv hr.1.le)
      _ = h / v := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
          ring

end IncrementBounds

end ProbabilityTheory.Shiga
