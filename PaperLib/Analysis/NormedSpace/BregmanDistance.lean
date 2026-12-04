module

public import PaperLib.Analysis.NormedSpace.DualityMap
public import PaperLib.Analysis.NormedSpace.KadecKlee

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Bregman Distances and Bregman Balls on Smooth Normed Spaces

This module develops the Bregman distance $D_p(x, y)$ associated with the convex potential
$\varphi_p(x) = \frac{1}{p} \|x\|^p$ ($p > 1$) on smooth real seminormed and normed spaces,
together with Bregman closed balls, convergence equivalences under local uniform convexity,
characterizations of $p$-convex spaces, star-convexity of Bregman balls, Hilbert-space
specializations, and an explicit non-convexity counterexample for $p = 4$ in $\mathbb{R}^2$.

## Main declarations

* `NormedSpace.bregmanDist`: the Bregman distance
  $D_p(x, y) = \frac{1}{p}\|x\|^p - \frac{1}{p}\|y\|^p - J_p(y)(x - y)$ on smooth spaces.
* `NormedSpace.bregmanDist_three_point`, `NormedSpace.dualityMapP_sub_apply_sub`:
  the three-point identity and symmetric Bregman pairing identity.
* `NormedSpace.bregmanDist_ge_young`, `NormedSpace.bregmanDist_nonneg`,
  `NormedSpace.isBounded_sublevel_bregmanDist_left`: Young lower bound, nonnegativity, and
  left-sublevel coercivity for $p > 1$.
* `NormedSpace.convexOn_bregmanDist_left`, `NormedSpace.strictConvexOn_bregmanDist_left`,
  `NormedSpace.continuous_bregmanDist_left`, `NormedSpace.continuous_bregmanDist_right`,
  `NormedSpace.hasDerivAt_bregmanDist_left_add_smul`, `NormedSpace.bregmanDist_line_le`:
  convexity, strict convexity, separate continuity, Gâteaux differentiability in the left
  argument, and monotonicity along segments toward the first argument.
* `NormedSpace.bregmanDist_eq_zero_iff`, `NormedSpace.bregmanDist_pos_iff`:
  definiteness on smooth strictly convex normed spaces.
* `NormedSpace.tendsto_iff_bregmanDist_tendsto_zero`,
  `NormedSpace.tendsto_nat_iff_bregmanDist_tendsto_zero`: filter and sequential convergence
  equivalences on smooth locally uniformly convex (in particular uniformly convex) normed spaces.
* `NormedSpace.isPConvexWith_iff_forall_bregmanDist_ge`,
  `NormedSpace.IsPConvexWith.bregmanDist_ge`,
  `NormedSpace.IsPConvexWith.dualityMapP_sub_apply_sub_ge`: characterization of $p$-convexity
  via quadratic-type Bregman lower bounds and strong monotonicity of $J_p$.
* `NormedSpace.bregmanClosedBall`, `NormedSpace.add_smul_sub_mem_bregmanClosedBall`,
  `NormedSpace.exists_closedBall_subset_bregmanClosedBall`,
  `NormedSpace.bregmanClosedBall_subset_closedBall_of_isPConvexWith`:
  Bregman closed balls, star-convexity about the center, and two-sided metric-ball comparisons.
* `InnerProductSpace.dualityMapP_apply`, `InnerProductSpace.bregmanDist_two_eq`,
  `InnerProductSpace.bregmanClosedBall_two_eq_closedBall`, `NormedSpace.bregmanDist_real_two`,
  `NormedSpace.convex_bregmanClosedBall_two_euclidean_fin_two`,
  `NormedSpace.not_convex_bregmanClosedBall_four_euclidean_fin_two`:
  inner product specializations and convexity/non-convexity witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace NormedSpace

/-! ### Bregman distance on smooth seminormed spaces -/

section BregmanDist

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- The **$p$-Bregman distance** on a smooth real seminormed space, associated with the convex
potential `x ↦ ‖x‖ ^ p / p`:
`bregmanDist p x y = ‖x‖ ^ p / p - ‖y‖ ^ p / p - dualityMapP p y (x - y)`. -/
noncomputable def bregmanDist (p : ℝ) (x y : E) : ℝ :=
  ‖x‖ ^ p / p - ‖y‖ ^ p / p - dualityMapP p y (x - y)

/-- Defining formula for `NormedSpace.bregmanDist`. -/
theorem bregmanDist_def (p : ℝ) (x y : E) :
    bregmanDist p x y = ‖x‖ ^ p / p - ‖y‖ ^ p / p - dualityMapP p y (x - y) := by
  rfl

@[simp, grind =]
theorem bregmanDist_self (p : ℝ) (x : E) : bregmanDist p x x = 0 := by
  simp [bregmanDist_def]

/-- For `1 < p`, the Bregman distance to `0` equals `‖x‖ ^ p / p`. -/
theorem bregmanDist_zero_right {p : ℝ} (hp : 1 < p) (x : E) :
    bregmanDist p x 0 = ‖x‖ ^ p / p := by
  rw [bregmanDist_def, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), zero_div, sub_zero,
    dualityMapP_zero, zero_apply, sub_zero]

/-- For `1 < p`, the Bregman distance from `0` to `y` equals `(p - 1) / p * ‖y‖ ^ p`. -/
theorem bregmanDist_zero_left {p : ℝ} (hp : 1 < p) (y : E) :
    bregmanDist p 0 y = (p - 1) / p * ‖y‖ ^ p := by
  rw [bregmanDist_def, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), zero_div, zero_sub,
    zero_sub, map_neg, dualityMapP_apply_self hp]
  have hp0 : p ≠ 0 := by linarith
  field_simp [hp0]
  ring

/-- For `1 < p`, `bregmanDist p x y` expands as
`‖x‖ ^ p / p + (p - 1) / p * ‖y‖ ^ p - dualityMapP p y x`. -/
theorem bregmanDist_eq_add_sub {p : ℝ} (hp : 1 < p) (x y : E) :
    bregmanDist p x y = ‖x‖ ^ p / p + (p - 1) / p * ‖y‖ ^ p - dualityMapP p y x := by
  rw [bregmanDist_def, map_sub, dualityMapP_apply_self hp]
  have hp0 : p ≠ 0 := by linarith
  field_simp [hp0]
  ring

/-- **Three-point identity** for the Bregman distance on a smooth real seminormed space. -/
theorem bregmanDist_three_point (p : ℝ) (w u v : E) :
    bregmanDist p w u - bregmanDist p w v =
      -bregmanDist p u v + (dualityMapP p u - dualityMapP p v) (u - w) := by
  simp only [bregmanDist_def, sub_apply, map_sub]
  ring

/-- **Symmetric Bregman pairing identity**: `(dualityMapP p x - dualityMapP p y) (x - y)` equals
the symmetrized Bregman divergence `bregmanDist p x y + bregmanDist p y x`. -/
theorem dualityMapP_sub_apply_sub (p : ℝ) (x y : E) :
    (dualityMapP p x - dualityMapP p y) (x - y) = bregmanDist p x y + bregmanDist p y x := by
  simp only [bregmanDist_def, sub_apply, map_sub]
  ring

/-- **Young lower bound** for the Bregman distance: for `1 < p`,
`‖x‖ ^ p / p + (p - 1) / p * ‖y‖ ^ p - ‖x‖ * ‖y‖ ^ (p - 1) ≤ bregmanDist p x y`. -/
theorem bregmanDist_ge_young {p : ℝ} (hp : 1 < p) (x y : E) :
    ‖x‖ ^ p / p + (p - 1) / p * ‖y‖ ^ p - ‖x‖ * ‖y‖ ^ (p - 1) ≤ bregmanDist p x y := by
  rw [bregmanDist_eq_add_sub hp]
  have hle := dualityMapP_apply_le hp y x
  linarith

private lemma young_gap_nonneg {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a ^ p / p + (p - 1) / p * b ^ p - a * b ^ (p - 1) := by
  have hp_pos : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ (p - 1) / p := by
    have : 0 ≤ p - 1 := by linarith
    positivity
  have hw : 1 / p + (p - 1) / p = 1 := by
    field_simp [hp_pos.ne']
    ring
  have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p) hw
  have ha_pow : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hb_pow : (b ^ p) ^ ((p - 1) / p) = b ^ (p - 1) := by
    rw [← Real.rpow_mul hb, mul_div_cancel₀ (p - 1) hp_pos.ne']
  rw [ha_pow, hb_pow, one_div_mul_eq_div] at hy
  linarith

/-- For `1 < p`, the Bregman distance `bregmanDist p x y` is nonnegative. -/
theorem bregmanDist_nonneg {p : ℝ} (hp : 1 < p) (x y : E) : 0 ≤ bregmanDist p x y :=
  (young_gap_nonneg hp (norm_nonneg x) (norm_nonneg y)).trans (bregmanDist_ge_young hp x y)

/-- **Left-sublevel coercivity**: for `1 < p`, every sublevel set
`{x : E | bregmanDist p x y ≤ c}` is bounded. -/
theorem isBounded_sublevel_bregmanDist_left {p : ℝ} (hp : 1 < p) (y : E) (c : ℝ) :
    Bornology.IsBounded {x : E | bregmanDist p x y ≤ c} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set R₁ : ℝ := (2 * p) ^ (1 / (p - 1)) * ‖y‖
  set R₂ : ℝ := (2 * p * max c 0) ^ (1 / p)
  refine ⟨max R₁ R₂, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hle : ‖x‖ ≤ R₁
  · exact hle.trans (le_max_left R₁ R₂)
  · push Not at hle
    have hR1_nonneg : 0 ≤ R₁ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg y)
    have hpow1 : R₁ ^ (p - 1) ≤ ‖x‖ ^ (p - 1) :=
      Real.rpow_le_rpow hR1_nonneg hle.le hp1_pos.le
    have hR1_pow : R₁ ^ (p - 1) = 2 * p * ‖y‖ ^ (p - 1) := by
      dsimp only [R₁]
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (norm_nonneg y),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    rw [hR1_pow] at hpow1
    have hx_pos : 0 < ‖x‖ := hR1_nonneg.trans_lt hle
    have hnorm_prod : ‖x‖ * ‖x‖ ^ (p - 1) = ‖x‖ ^ p := by
      calc
        ‖x‖ * ‖x‖ ^ (p - 1) = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (p - 1) := by rw [Real.rpow_one]
        _ = ‖x‖ ^ (1 + (p - 1)) := (Real.rpow_add hx_pos 1 (p - 1)).symm
        _ = ‖x‖ ^ p := by ring_nf
    have hcross : ‖x‖ * ‖y‖ ^ (p - 1) ≤ ‖x‖ ^ p / (2 * p) := by
      have hmul := mul_le_mul_of_nonneg_left hpow1 (by positivity : (0 : ℝ) ≤ ‖x‖ / (2 * p))
      have h1 : ‖x‖ / (2 * p) * (2 * p * ‖y‖ ^ (p - 1)) = ‖x‖ * ‖y‖ ^ (p - 1) := by
        field_simp [hp_pos.ne']
      have h2 : ‖x‖ / (2 * p) * ‖x‖ ^ (p - 1) = ‖x‖ ^ p / (2 * p) := by
        rw [div_mul_eq_mul_div, hnorm_prod]
      linarith
    have hy_nonneg : 0 ≤ (p - 1) / p * ‖y‖ ^ p := by
      exact mul_nonneg (div_nonneg hp1_pos.le hp_pos.le) (Real.rpow_nonneg (norm_nonneg y) p)
    have hyoung := bregmanDist_ge_young hp x y
    have hx_mem : bregmanDist p x y ≤ c := hx
    have hhalf : ‖x‖ ^ p / (2 * p) ≤ max c 0 := by
      have hsplit : ‖x‖ ^ p / p - ‖x‖ ^ p / (2 * p) = ‖x‖ ^ p / (2 * p) := by
        field_simp [hp_pos.ne']
        ring
      have hc_le : c ≤ max c 0 := le_max_left c 0
      linarith
    have hxp_le : ‖x‖ ^ p ≤ 2 * p * max c 0 := by
      have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * p)
      have h1 : 2 * p * (‖x‖ ^ p / (2 * p)) = ‖x‖ ^ p := by field_simp [hp_pos.ne']
      linarith
    have hx_le_R2 : ‖x‖ ≤ R₂ := by
      have hpow2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) p) hxp_le
        (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow2
      exact hpow2
    exact hx_le_R2.trans (le_max_right R₁ R₂)

/-! ### Convexity, continuity, Gâteaux differentiability, and star-convexity -/

/-- For `1 < p`, `x ↦ bregmanDist p x y` is convex on `Set.univ`. -/
theorem convexOn_bregmanDist_left {p : ℝ} (hp : 1 < p) (y : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ bregmanDist p x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hrpow := (TauCeti.convexOn_norm_rpow (E := E) hp.le).2
    (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hrpow ⊢
  have hdiv : ‖a • x₁ + b • x₂‖ ^ p / p ≤ a * (‖x₁‖ ^ p / p) + b * (‖x₂‖ ^ p / p) := by
    have h := div_le_div_of_nonneg_right hrpow hp_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at h
    exact h
  have hcomb : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc
      a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  simp only [bregmanDist_def, hcomb, map_add, map_smul, smul_eq_mul]
  have hconst : ‖y‖ ^ p / p = a * (‖y‖ ^ p / p) + b * (‖y‖ ^ p / p) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- For `1 < p`, `x ↦ bregmanDist p x y` is continuous. -/
theorem continuous_bregmanDist_left {p : ℝ} (hp : 1 < p) (y : E) :
    Continuous (fun x : E ↦ bregmanDist p x y) := by
  have h1 : Continuous (fun x : E ↦ ‖x‖ ^ p / p) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).div_const p
  have h2 : Continuous (fun x : E ↦ dualityMapP p y (x - y)) :=
    (dualityMapP p y).continuous.comp (continuous_id.sub continuous_const)
  have hfun : (fun x : E ↦ bregmanDist p x y) =
      fun x : E ↦ ‖x‖ ^ p / p - ‖y‖ ^ p / p - dualityMapP p y (x - y) := by
    ext x
    exact bregmanDist_def p x y
  rw [hfun]
  exact (h1.sub continuous_const).sub h2

/-- For `1 < p`, `y ↦ bregmanDist p x y` is continuous (via demicontinuity of `dualityMapP p`). -/
theorem continuous_bregmanDist_right {p : ℝ} (hp : 1 < p) (x : E) :
    Continuous (fun y : E ↦ bregmanDist p x y) := by
  have h1 : Continuous (fun y : E ↦ ‖x‖ ^ p / p + (p - 1) / p * ‖y‖ ^ p) :=
    continuous_const.add
      (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)))
  have hfun : (fun y : E ↦ bregmanDist p x y) =
      fun y : E ↦ ‖x‖ ^ p / p + (p - 1) / p * ‖y‖ ^ p - dualityMapP p y x := by
    ext y
    exact bregmanDist_eq_add_sub hp x y
  rw [hfun]
  exact h1.sub (continuous_dualityMapP_eval hp x)

/-- For `1 < p`, `x ↦ bregmanDist p x y` is Gâteaux differentiable everywhere with directional
derivative `(dualityMapP p x - dualityMapP p y) h`. -/
theorem hasDerivAt_bregmanDist_left_add_smul {p : ℝ} (hp : 1 < p) (x y h : E) :
    HasDerivAt (fun t : ℝ ↦ bregmanDist p (x + t • h) y)
      ((dualityMapP p x - dualityMapP p y) h) 0 := by
  have h1 := hasDerivAt_norm_rpow_div_add_smul hp x h
  have h3 : HasDerivAt (fun t : ℝ ↦ dualityMapP p y (x - y) + t * dualityMapP p y h)
      (dualityMapP p y h) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t * dualityMapP p y h) (dualityMapP p y h) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dualityMapP p y h)
    exact hid.const_add (dualityMapP p y (x - y))
  have hcomb : HasDerivAt
      (fun t : ℝ ↦
        ‖x + t • h‖ ^ p / p - ‖y‖ ^ p / p - (dualityMapP p y (x - y) + t * dualityMapP p y h))
      (dualityMapP p x h - dualityMapP p y h) 0 :=
    (h1.sub_const (‖y‖ ^ p / p)).sub h3
  have hfun : (fun t : ℝ ↦ bregmanDist p (x + t • h) y) =
      fun t : ℝ ↦
        ‖x + t • h‖ ^ p / p - ‖y‖ ^ p / p - (dualityMapP p y (x - y) + t * dualityMapP p y h) := by
    ext t
    rw [bregmanDist_def]
    have hsub : x + t • h - y = (x - y) + t • h := by abel
    rw [hsub, map_add, map_smul, smul_eq_mul]
  rw [hfun, sub_apply]
  exact hcomb

/-- **Monotonicity along segments toward the left argument**: for `1 < p`, `x, y : E`, and
`t ∈ [0, 1]`, moving `x` along the line segment toward `y` does not increase `bregmanDist p y ·`. -/
theorem bregmanDist_line_le {p : ℝ} (hp : 1 < p) (x y : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bregmanDist p y (x + t • (y - x)) ≤ bregmanDist p y x := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · set z : E := x + t • (y - x)
    have h3 := bregmanDist_three_point p y z x
    have hyz : y - z = ((1 - t) / t) • (z - x) := by
      have hz_sub : z - x = t • (y - x) := by
        dsimp only [z]
        abel
      have hy_sub : y - z = (1 - t) • (y - x) := by
        dsimp only [z]
        rw [sub_smul, one_smul]
        abel
      rw [hz_sub, hy_sub, smul_smul, div_mul_cancel₀ (1 - t) ht_pos.ne']
    have hpair : (dualityMapP p z - dualityMapP p x) (z - y) =
        -((1 - t) / t) * (bregmanDist p z x + bregmanDist p x z) := by
      have hneg : z - y = -(y - z) := by abel
      rw [hneg, map_neg, hyz, map_smul, smul_eq_mul, dualityMapP_sub_apply_sub]
      ring
    have hratio : 0 ≤ (1 - t) / t := div_nonneg (sub_nonneg.mpr ht.2) ht_pos.le
    have hzx : 0 ≤ bregmanDist p z x := bregmanDist_nonneg hp z x
    have hxz : 0 ≤ bregmanDist p x z := bregmanDist_nonneg hp x z
    have hprod : 0 ≤ (1 - t) / t * (bregmanDist p z x + bregmanDist p x z) :=
      mul_nonneg hratio (add_nonneg hzx hxz)
    linarith

/-! ### $p$-convexity characterization via Bregman distance -/

/-- For `1 < p` on a smooth real seminormed space, `IsPConvexWith E p C` holds if and only if
`0 < C` and `C / p * ‖x - y‖ ^ p ≤ bregmanDist p x y` for all `x, y : E`. -/
theorem isPConvexWith_iff_forall_bregmanDist_ge {p C : ℝ} (hp : 1 < p) :
    IsPConvexWith E p C ↔ 0 < C ∧ ∀ x y : E, C / p * ‖x - y‖ ^ p ≤ bregmanDist p x y := by
  rw [isPConvexWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h x y j hj ↦ ?_⟩
  · have hspec := h y (y - x) (dualityMapP p y) (dualityMapP_mem_dualitySetP hp y)
    have hsub : y - (y - x) = x := sub_sub_cancel y x
    have hneg : dualityMapP p y (y - x) = -dualityMapP p y (x - y) := by
      rw [← map_neg, neg_sub]
    rw [hsub, norm_sub_rev, hneg] at hspec
    rw [bregmanDist_def]
    linarith
  · rw [eq_dualityMapP_of_mem_dualitySetP hp hj]
    have hspec := h (x - y) x
    have hsub : x - y - x = -y := by abel
    rw [bregmanDist_def, hsub, norm_neg, map_neg] at hspec
    linarith

/-- If a smooth real seminormed space satisfies `IsPConvexWith E p C` (`1 < p`), then
`C / p * ‖x - y‖ ^ p ≤ bregmanDist p x y` for all `x, y : E`. -/
theorem IsPConvexWith.bregmanDist_ge {p C : ℝ} (hp : 1 < p) (h : IsPConvexWith E p C) (x y : E) :
    C / p * ‖x - y‖ ^ p ≤ bregmanDist p x y :=
  ((isPConvexWith_iff_forall_bregmanDist_ge hp).mp h).2 x y

/-- If a smooth real seminormed space satisfies `IsPConvexWith E p C` (`1 < p`), then the
$p$-duality map satisfies the strong monotonicity estimate
`2 * C / p * ‖x - y‖ ^ p ≤ (dualityMapP p x - dualityMapP p y) (x - y)`. -/
theorem IsPConvexWith.dualityMapP_sub_apply_sub_ge {p C : ℝ} (hp : 1 < p)
    (h : IsPConvexWith E p C) (x y : E) :
    2 * C / p * ‖x - y‖ ^ p ≤ (dualityMapP p x - dualityMapP p y) (x - y) := by
  rw [dualityMapP_sub_apply_sub]
  have h1 := h.bregmanDist_ge hp x y
  have h2 := h.bregmanDist_ge hp y x
  rw [norm_sub_rev] at h2
  have hsum : 2 * C / p * ‖x - y‖ ^ p = C / p * ‖x - y‖ ^ p + C / p * ‖x - y‖ ^ p := by ring
  linarith

end BregmanDist

/-! ### Strict convexity and definiteness -/

section StrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- On a smooth and strictly convex real normed space, `x ↦ bregmanDist p x y` is strictly convex
on `Set.univ` for `1 < p`. -/
theorem strictConvexOn_bregmanDist_left {p : ℝ} (hp : 1 < p) (y : E) :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ bregmanDist p x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hrpow := (TauCeti.strictConvexOn_norm_rpow (E := E) hp).2
    (mem_univ x₁) (mem_univ x₂) hne ha hb hab
  simp only [smul_eq_mul] at hrpow ⊢
  have hdiv : ‖a • x₁ + b • x₂‖ ^ p / p < a * (‖x₁‖ ^ p / p) + b * (‖x₂‖ ^ p / p) := by
    have h := div_lt_div_of_pos_right hrpow hp_pos
    rw [add_div, mul_div_assoc, mul_div_assoc] at h
    exact h
  have hcomb : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc
      a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  simp only [bregmanDist_def, hcomb, map_add, map_smul, smul_eq_mul]
  have hconst : ‖y‖ ^ p / p = a * (‖y‖ ^ p / p) + b * (‖y‖ ^ p / p) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- On a smooth and strictly convex real normed space, for `1 < p`, `bregmanDist p x y = 0` if and
only if `x = y`. -/
theorem bregmanDist_eq_zero_iff {p : ℝ} (hp : 1 < p) {x y : E} :
    bregmanDist p x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bregmanDist_self p y⟩
  by_contra hne
  have hlt := (strictConvexOn_bregmanDist_left hp y).2 (mem_univ x) (mem_univ y) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, h, bregmanDist_self, mul_zero, add_zero] at hlt
  exact (bregmanDist_nonneg hp _ y).not_gt hlt

/-- On a smooth and strictly convex real normed space, for `1 < p`, `0 < bregmanDist p x y` if and
only if `x ≠ y`. -/
theorem bregmanDist_pos_iff {p : ℝ} (hp : 1 < p) {x y : E} :
    0 < bregmanDist p x y ↔ x ≠ y := by
  rw [ne_eq, ← bregmanDist_eq_zero_iff hp]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (bregmanDist_nonneg hp x y) (Ne.symm h)⟩

end StrictConvex

/-! ### Convergence equivalence on locally uniformly convex smooth spaces -/

section LocallyUniformConvex

private lemma exists_young_gap_pos {p a ε : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
      t ^ p / p + (p - 1) / p * a ^ p - t * a ^ (p - 1) < δ → |t - a| < ε := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let φ : ℝ → ℝ := fun t ↦ t ^ p / p + (p - 1) / p * a ^ p - t * a ^ (p - 1)
  have hφ_cont : Continuous φ :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).div_const p).add continuous_const
      |>.sub (continuous_id.mul continuous_const)
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (t ^ (p - 1) - a ^ (p - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ p / p) (t ^ (p - 1)) t := by
      have hr := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).div_const p
      have heq : p * t ^ (p - 1) / p = t ^ (p - 1) := by field_simp [hp_pos.ne']
      exact heq ▸ hr
    have h3 : HasDerivAt (fun s : ℝ ↦ s * a ^ (p - 1)) (a ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).mul_const (a ^ (p - 1))
    exact (h1.add_const ((p - 1) / p * a ^ p)).sub h3
  have hφ_a : φ a = 0 := by
    dsimp only [φ]
    have ha_mul : a * a ^ (p - 1) = a ^ p := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_mul, Real.zero_rpow hp_pos.ne']
      · calc
          a * a ^ (p - 1) = a ^ (1 : ℝ) * a ^ (p - 1) := by rw [Real.rpow_one]
          _ = a ^ (1 + (p - 1)) := (Real.rpow_add ha_pos 1 (p - 1)).symm
          _ = a ^ p := by ring_nf
    rw [ha_mul]
    field_simp [hp_pos.ne']
    ring
  have hmono : StrictMonoOn φ (Ici a) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ t ^ (p - 1) - a ^ (p - 1))
      (convex_Ici a) hφ_cont.continuousOn (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hφ_deriv t (ha.trans_lt ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact sub_pos.mpr (Real.rpow_lt_rpow ha ht hp1_pos)
  have hanti : StrictAntiOn φ (Icc 0 a) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ t ^ (p - 1) - a ^ (p - 1))
      (convex_Icc 0 a) hφ_cont.continuousOn (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hφ_deriv t ht.1).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact sub_neg.mpr (Real.rpow_lt_rpow ht.1.le ht.2 hp1_pos)
  have hpos_right : 0 < φ (a + ε) := by
    rw [← hφ_a]
    exact hmono self_mem_Ici (mem_Ici.mpr (by linarith)) (by linarith)
  by_cases hεa : ε ≤ a
  · have hpos_left : 0 < φ (a - ε) := by
      rw [← hφ_a]
      exact hanti ⟨by linarith, by linarith⟩ ⟨ha, le_rfl⟩ (by linarith)
    refine ⟨min (φ (a - ε)) (φ (a + ε)), lt_min hpos_left hpos_right, fun t ht hφt ↦ ?_⟩
    by_contra hge
    push Not at hge
    rcases le_or_gt a t with hat | hat
    · rw [abs_of_nonneg (sub_nonneg.mpr hat)] at hge
      have hle : φ (a + ε) ≤ φ t :=
        hmono.monotoneOn (mem_Ici.mpr (by linarith)) hat (by linarith)
      exact hφt.not_ge ((min_le_right _ _).trans hle)
    · rw [abs_of_neg (sub_neg.mpr hat)] at hge
      have hle : φ (a - ε) ≤ φ t :=
        hanti.antitoneOn ⟨ht, hat.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact hφt.not_ge ((min_le_left _ _).trans hle)
  · push Not at hεa
    refine ⟨φ (a + ε), hpos_right, fun t ht hφt ↦ ?_⟩
    by_contra hge
    push Not at hge
    rcases le_or_gt a t with hat | hat
    · rw [abs_of_nonneg (sub_nonneg.mpr hat)] at hge
      have hle : φ (a + ε) ≤ φ t :=
        hmono.monotoneOn (mem_Ici.mpr (by linarith)) hat (by linarith)
      exact hφt.not_ge hle
    · rw [abs_of_neg (sub_neg.mpr hat)] at hge
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
  [IsLocallyUniformlyConvex E]

/-- **Bregman convergence equivalence (general filter)**: on a smooth locally uniformly convex
real normed space (in particular, any smooth uniformly convex space via
`UniformConvexSpace.toIsLocallyUniformlyConvex`), for `1 < p`, a function `f` converges to `x`
along a filter `l` if and only if `bregmanDist p (f i) x` converges to `0` along `l`. -/
theorem tendsto_iff_bregmanDist_tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → E} {x : E}
    {p : ℝ} (hp : 1 < p) :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i ↦ bregmanDist p (f i) x) l (𝓝 0) := by
  constructor
  · intro hf
    simpa only [Function.comp_def, bregmanDist_self] using
      ((continuous_bregmanDist_left hp x).tendsto x).comp hf
  · intro hD
    have hnorm : Tendsto (fun i ↦ ‖f i‖) l (𝓝 ‖x‖) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hgap⟩ := exists_young_gap_pos hp (norm_nonneg x) hε
      filter_upwards [hD.eventually (Iio_mem_nhds hδ)] with i hi
      rw [Real.dist_eq]
      exact hgap ‖f i‖ (norm_nonneg (f i)) ((bregmanDist_ge_young hp (f i) x).trans_lt hi)
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [norm_zero] at hnorm
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    · have hp_pos : 0 < p := by linarith
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hpair : Tendsto (fun i ↦ dualityMapP p x (f i)) l (𝓝 (‖x‖ ^ p)) := by
        have h1 : Tendsto (fun i ↦ ‖f i‖ ^ p / p + (p - 1) / p * ‖x‖ ^ p - bregmanDist p (f i) x)
            l (𝓝 (‖x‖ ^ p / p + (p - 1) / p * ‖x‖ ^ p - 0)) := by
          have hr : Tendsto (fun i ↦ ‖f i‖ ^ p / p) l (𝓝 (‖x‖ ^ p / p)) :=
            (((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).div_const p).tendsto ‖x‖).comp
              hnorm
          exact (hr.add tendsto_const_nhds).sub hD
        have hlim : ‖x‖ ^ p / p + (p - 1) / p * ‖x‖ ^ p - 0 = ‖x‖ ^ p := by
          field_simp [hp_pos.ne']
          ring
        rw [hlim] at h1
        refine h1.congr fun i ↦ ?_
        linarith [bregmanDist_eq_add_sub hp (f i) x]
      set w : E := ‖x‖⁻¹ • x
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hev_pos : ∀ᶠ i in l, 0 < ‖f i‖ := hnorm.eventually (Ioi_mem_nhds hx_pos)
      have hinv : Tendsto (fun i ↦ ‖f i‖⁻¹) l (𝓝 ‖x‖⁻¹) := hnorm.inv₀ hx_pos.ne'
      have hnorm_prod : ‖x‖⁻¹ * ‖x‖ ^ p = ‖x‖ ^ (p - 1) := by
        calc
          ‖x‖⁻¹ * ‖x‖ ^ p = ‖x‖ ^ (-1 : ℝ) * ‖x‖ ^ p := by rw [Real.rpow_neg_one]
          _ = ‖x‖ ^ (-1 + p) := (Real.rpow_add hx_pos (-1) p).symm
          _ = ‖x‖ ^ (p - 1) := by ring_nf
      have hxp1_pos : 0 < ‖x‖ ^ (p - 1) := Real.rpow_pos_of_pos hx_pos (p - 1)
      have hsum_pair :
          Tendsto (fun i ↦ (‖x‖ ^ (p - 1))⁻¹ * dualityMapP p x (w + ‖f i‖⁻¹ • f i)) l (𝓝 2) := by
        have hinner :
            Tendsto (fun i ↦ ‖x‖⁻¹ * ‖x‖ ^ p + ‖f i‖⁻¹ * dualityMapP p x (f i)) l
              (𝓝 (‖x‖⁻¹ * ‖x‖ ^ p + ‖x‖⁻¹ * ‖x‖ ^ p)) :=
          tendsto_const_nhds.add (hinv.mul hpair)
        have hscaled := hinner.const_mul (‖x‖ ^ (p - 1))⁻¹
        have hlim2 : (‖x‖ ^ (p - 1))⁻¹ * (‖x‖⁻¹ * ‖x‖ ^ p + ‖x‖⁻¹ * ‖x‖ ^ p) = 2 := by
          rw [hnorm_prod]
          field_simp [hxp1_pos.ne']
          ring
        rw [hlim2] at hscaled
        refine hscaled.congr fun i ↦ ?_
        simp only [w, map_add, map_smul, smul_eq_mul, dualityMapP_apply_self hp]
      have hu_tendsto : Tendsto (fun i ↦ ‖f i‖⁻¹ • f i) l (𝓝 w) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hluc⟩ := exists_forall_sphere_norm_add_le_two_sub hw_norm hε
        have hev_gt : ∀ᶠ i in l,
            2 - δ < (‖x‖ ^ (p - 1))⁻¹ * dualityMapP p x (w + ‖f i‖⁻¹ • f i) :=
          hsum_pair.eventually (Ioi_mem_nhds (sub_lt_self 2 hδ))
        filter_upwards [hev_pos, hev_gt] with i hi_pos hi_gt
        rw [dist_eq_norm, norm_sub_rev]
        have hu_norm : ‖‖f i‖⁻¹ • f i‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi_pos.le), inv_mul_cancel₀ hi_pos.ne']
        have hle_add : (‖x‖ ^ (p - 1))⁻¹ * dualityMapP p x (w + ‖f i‖⁻¹ • f i) ≤
            ‖w + ‖f i‖⁻¹ • f i‖ := by
          have h := mul_le_mul_of_nonneg_left (dualityMapP_apply_le hp x (w + ‖f i‖⁻¹ • f i))
            (inv_nonneg.mpr hxp1_pos.le)
          simpa only [inv_mul_cancel_left₀ hxp1_pos.ne'] using h
        by_contra hge
        push Not at hge
        have hbound := hluc hu_norm hge
        linarith
      have hsmul : Tendsto (fun i ↦ ‖f i‖ • (‖f i‖⁻¹ • f i)) l (𝓝 (‖x‖ • w)) :=
        hnorm.smul hu_tendsto
      have hw_back : ‖x‖ • w = x := by
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      rw [hw_back] at hsmul
      refine hsmul.congr' (hev_pos.mono fun i hi ↦ ?_)
      rw [smul_smul, mul_inv_cancel₀ hi.ne', one_smul]

/-- **Bregman convergence equivalence (sequential)**: on a smooth locally uniformly convex real
normed space (in particular, any smooth uniformly convex space), for `1 < p`, a sequence `u`
converges to `x` if and only if `bregmanDist p (u n) x` converges to `0`. -/
theorem tendsto_nat_iff_bregmanDist_tendsto_zero {u : ℕ → E} {x : E} {p : ℝ} (hp : 1 < p) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n ↦ bregmanDist p (u n) x) atTop (𝓝 0) :=
  tendsto_iff_bregmanDist_tendsto_zero hp

end LocallyUniformConvex

/-! ### Bregman closed balls -/

section BregmanClosedBall

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- The **Bregman closed ball** of exponent `p`, center `x₀`, and radius `ρ`, consisting of all
`x : E` satisfying `bregmanDist p x₀ x ≤ ρ`. -/
def bregmanClosedBall (p : ℝ) (x₀ : E) (ρ : ℝ) : Set E :=
  {x | bregmanDist p x₀ x ≤ ρ}

/-- Defining set-comprehension formula for `NormedSpace.bregmanClosedBall`. -/
theorem bregmanClosedBall_def (p : ℝ) (x₀ : E) (ρ : ℝ) :
    bregmanClosedBall p x₀ ρ = {x | bregmanDist p x₀ x ≤ ρ} := by
  rfl

@[simp, grind =]
theorem mem_bregmanClosedBall_iff {p : ℝ} {x₀ x : E} {ρ : ℝ} :
    x ∈ bregmanClosedBall p x₀ ρ ↔ bregmanDist p x₀ x ≤ ρ := by
  rfl

/-- For `0 ≤ ρ`, the center `x₀` lies in `bregmanClosedBall p x₀ ρ`. -/
theorem self_mem_bregmanClosedBall {p : ℝ} {x₀ : E} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x₀ ∈ bregmanClosedBall p x₀ ρ := by
  simpa [mem_bregmanClosedBall_iff] using hρ

/-- **Star-convexity of Bregman closed balls**: for `1 < p`, if `x ∈ bregmanClosedBall p x₀ ρ` and
`t ∈ [0, 1]`, then `x + t • (x₀ - x) ∈ bregmanClosedBall p x₀ ρ`. -/
theorem add_smul_sub_mem_bregmanClosedBall {p : ℝ} (hp : 1 < p) {x₀ x : E} {ρ : ℝ}
    (hx : x ∈ bregmanClosedBall p x₀ ρ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (x₀ - x) ∈ bregmanClosedBall p x₀ ρ :=
  (bregmanDist_line_le hp x x₀ ht).trans hx

/-- For `1 < p` and `0 < ρ`, `bregmanClosedBall p x₀ ρ` contains a metric closed ball centered at
`x₀` of positive radius. -/
theorem exists_closedBall_subset_bregmanClosedBall {p : ℝ} (hp : 1 < p) (x₀ : E) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ r > 0, Metric.closedBall x₀ r ⊆ bregmanClosedBall p x₀ ρ := by
  have hnhds : {x : E | bregmanDist p x₀ x < ρ} ∈ 𝓝 x₀ := by
    have hcont := (continuous_bregmanDist_right hp x₀).tendsto x₀
    rw [bregmanDist_self] at hcont
    exact hcont (Iio_mem_nhds hρ)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  exact ⟨r, hr_pos, fun x hx ↦ mem_bregmanClosedBall_iff.mpr (hr_sub hx).le⟩

/-- On a smooth $p$-convex space (`1 < p`, constant `C`), every point `x` in
`bregmanClosedBall p x₀ ρ` (`0 ≤ ρ`) satisfies `‖x₀ - x‖ ≤ (p * ρ / C) ^ (1 / p)`. -/
theorem IsPConvexWith.norm_sub_le_of_mem_bregmanClosedBall {p C : ℝ} (hp : 1 < p)
    (h : IsPConvexWith E p C) {x₀ x : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : x ∈ bregmanClosedBall p x₀ ρ) :
    ‖x₀ - x‖ ≤ (p * ρ / C) ^ (1 / p) := by
  have hC : 0 < C := (isPConvexWith_iff.mp h).1
  have hp_pos : 0 < p := by linarith
  have hbase : 0 ≤ p * ρ / C := div_nonneg (mul_nonneg hp_pos.le hρ) hC.le
  have hge : C / p * ‖x₀ - x‖ ^ p ≤ ρ := (h.bregmanDist_ge hp x₀ x).trans hx
  have hpow : ‖x₀ - x‖ ^ p ≤ p * ρ / C := by
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ p / C)
    have h1 : p / C * (C / p * ‖x₀ - x‖ ^ p) = ‖x₀ - x‖ ^ p := by
      field_simp [hp_pos.ne', hC.ne']
    have h2 : p / C * ρ = p * ρ / C := by ring
    linarith
  rw [← Real.rpow_le_rpow_iff (norm_nonneg (x₀ - x)) (Real.rpow_nonneg hbase _) hp_pos,
    ← Real.rpow_mul hbase, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact hpow

/-- On a smooth $p$-convex space (`1 < p`, constant `C`), `bregmanClosedBall p x₀ ρ` (`0 ≤ ρ`) is
contained in the metric closed ball of radius `(p * ρ / C) ^ (1 / p)` around `x₀`. -/
theorem bregmanClosedBall_subset_closedBall_of_isPConvexWith {p C : ℝ} (hp : 1 < p)
    (h : IsPConvexWith E p C) (x₀ : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    bregmanClosedBall p x₀ ρ ⊆ Metric.closedBall x₀ ((p * ρ / C) ^ (1 / p)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact h.norm_sub_le_of_mem_bregmanClosedBall hp hρ hx

end BregmanClosedBall

end NormedSpace

/-! ### Inner product space specializations -/

namespace InnerProductSpace

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, evaluating `NormedSpace.dualityMapP p x` at `y` yields
`‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ`. -/
theorem dualityMapP_apply (p : ℝ) (x y : H) :
    NormedSpace.dualityMapP p x y = ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ := by
  rw [NormedSpace.dualityMapP_def, smul_apply, smul_eq_mul,
    ← NormedSpace.dualityMapP_two, dualityMapP_two_eq_toDualMap, toDualMap_apply_apply]

/-- In a real inner product space, the $2$-Bregman distance equals half the squared norm distance:
`NormedSpace.bregmanDist 2 x y = ‖x - y‖ ^ 2 / 2`. -/
theorem bregmanDist_two_eq (x y : H) :
    NormedSpace.bregmanDist 2 x y = ‖x - y‖ ^ 2 / 2 := by
  rw [NormedSpace.bregmanDist_def, dualityMapP_two_eq_toDualMap, toDualMap_apply_apply,
    Real.rpow_two, Real.rpow_two, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm]
  ring

/-- In a real inner product space, for `0 ≤ ρ`, the $2$-Bregman closed ball coincides with the
metric closed ball of radius `Real.sqrt (2 * ρ)`. -/
theorem bregmanClosedBall_two_eq_closedBall (x₀ : H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    NormedSpace.bregmanClosedBall 2 x₀ ρ = Metric.closedBall x₀ (Real.sqrt (2 * ρ)) := by
  ext x
  rw [NormedSpace.mem_bregmanClosedBall_iff, bregmanDist_two_eq, Metric.mem_closedBall,
    dist_eq_norm, norm_sub_rev]
  constructor
  · intro h
    have hsq : ‖x - x₀‖ ^ 2 ≤ 2 * ρ := by linarith
    calc
      ‖x - x₀‖ = Real.sqrt (‖x - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * ρ) := Real.sqrt_le_sqrt hsq
  · intro h
    have hsq : ‖x - x₀‖ ^ 2 ≤ (Real.sqrt (2 * ρ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith

end Seminormed

end InnerProductSpace

/-! ### Concrete evaluations and convexity witnesses -/

namespace NormedSpace

/-- On `ℝ`, the $2$-Bregman distance equals `(x - y) ^ 2 / 2`. -/
theorem bregmanDist_real_two (x y : ℝ) : bregmanDist 2 x y = (x - y) ^ 2 / 2 := by
  rw [InnerProductSpace.bregmanDist_two_eq, Real.norm_eq_abs, sq_abs]

/-- Positive convexity witness: on `EuclideanSpace ℝ (Fin 2)`, every $2$-Bregman closed ball of
nonnegative radius is convex. -/
theorem convex_bregmanClosedBall_two_euclidean_fin_two
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Convex ℝ (bregmanClosedBall 2 x₀ ρ) := by
  rw [InnerProductSpace.bregmanClosedBall_two_eq_closedBall x₀ hρ]
  exact convex_closedBall x₀ (Real.sqrt (2 * ρ))

private lemma bregmanDist_four_innerProduct {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    bregmanDist 4 x y = ‖x‖ ^ 4 / 4 + 3 / 4 * ‖y‖ ^ 4 - ‖y‖ ^ 2 * ⟪y, x⟫_ℝ := by
  rw [bregmanDist_eq_add_sub (by norm_num : (1 : ℝ) < 4), InnerProductSpace.dualityMapP_apply]
  have h4x : ‖x‖ ^ (4 : ℝ) = ‖x‖ ^ 4 := by norm_cast
  have h4y : ‖y‖ ^ (4 : ℝ) = ‖y‖ ^ 4 := by norm_cast
  have h2y : ‖y‖ ^ ((4 : ℝ) - 2) = ‖y‖ ^ 2 := by
    have : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
    rw [this, Real.rpow_two]
  rw [h4x, h4y, h2y]
  ring

/-- **Non-convexity witness for Bregman balls when `p ≠ 2`**: on `EuclideanSpace ℝ (Fin 2)` with
`x₀ = e₀ = (1, 0)` and `ρ = 171 / 1024`, the $4$-Bregman closed ball `bregmanClosedBall 4 x₀ ρ`
is not convex (it contains `(1/2, 1/4)` and `(1/2, -1/4)` at distance `171 / 1024`, while their
midpoint `(1/2, 0)` has $4$-Bregman distance `176 / 1024 > 171 / 1024`). -/
theorem not_convex_bregmanClosedBall_four_euclidean_fin_two :
    ¬ Convex ℝ
      (bregmanClosedBall 4 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (171 / 1024)) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have h_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let x₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • e₁
  let x₂ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (-1 / 4 : ℝ) • e₁
  have hnorm_combo : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₀_norm, he₁_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, h_orth]
    ring
  have hinner_combo : ∀ a b : ℝ, ⟪a • e₀ + b • e₁, e₀⟫_ℝ = a := fun a b ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he₀_norm, real_inner_comm, h_orth]
    ring
  have hD_combo : ∀ a b : ℝ,
      bregmanDist 4 e₀ (a • e₀ + b • e₁) =
        1 / 4 + 3 / 4 * (a ^ 2 + b ^ 2) ^ 2 - (a ^ 2 + b ^ 2) * a := fun a b ↦ by
    rw [bregmanDist_four_innerProduct, he₀_norm, hinner_combo]
    have h4 : ‖a • e₀ + b • e₁‖ ^ 4 = (‖a • e₀ + b • e₁‖ ^ 2) ^ 2 := by ring
    rw [h4, hnorm_combo]
    ring
  have hx₁ : x₁ ∈ bregmanClosedBall 4 e₀ (171 / 1024) := by
    rw [mem_bregmanClosedBall_iff]
    dsimp only [x₁]
    rw [hD_combo]
    norm_num
  have hx₂ : x₂ ∈ bregmanClosedBall 4 e₀ (171 / 1024) := by
    rw [mem_bregmanClosedBall_iff]
    dsimp only [x₂]
    rw [hD_combo]
    norm_num
  have hmid := hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = (1 / 2 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
    dsimp only [x₁, x₂]
    module
  rw [hmid_eq, mem_bregmanClosedBall_iff, hD_combo] at hmid
  norm_num at hmid

end NormedSpace
