module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $L^p$ Convex-Hull Approximation Rates (Donahue–Gurvits–Darken–Sontag)

Establishes unconditional dimension-free $L^p(\mu)$ convex-hull approximation rates for
$1 < p < \infty$ (the Donahue–Gurvits–Darken–Sontag theorem) using elementary scalar Taylor/power
estimates and greedy convex-combination induction on $L^p(\mu)$:

* For $1 < p \le 2$ with conjugate $q = p / (p - 1)$ ($1 / p + 1 / q = 1$), approximating $f$ in
  the $L^p$-closure of the convex hull of an $L^p$-bounded set $A$ ($\forall g \in A,\ \|g - f\|_p
  \le B$) achieves $O(m^{-1/q})$ error with $m$-term convex combinations.
* For $2 \le p < \infty$, the 2-uniform smoothness bound $\|u + v\|_p^2 \le \|u\|_p^2 + C_p
  \|v\|_p^2$ on negatively paired increments yields $O(m^{-1/2})$ error.

## Main declarations

* Scalar power estimates (`Real`):
  `Real.donahueQuadConst`, `Real.abs_one_add_rpow_le_of_le_two`,
  `Real.abs_add_rpow_le_of_le_two`, `Real.abs_one_add_rpow_le_of_two_le`,
  `Real.abs_add_rpow_le_of_two_le`.
* $L^p(\mu)$ increment & duality pairing bounds (`MeasureTheory.Lp`):
  `MeasureTheory.Lp.integrable_abs_rpow_sub_two_mul`,
  `MeasureTheory.Lp.abs_integral_abs_rpow_sub_two_mul_le`,
  `MeasureTheory.Lp.integrable_abs_rpow_sub_two_mul_sq`,
  `MeasureTheory.Lp.integral_abs_rpow_sub_two_mul_sq_le`,
  `MeasureTheory.Lp.norm_add_rpow_le_of_le_two`,
  `MeasureTheory.Lp.norm_add_rpow_le_of_two_le`,
  `MeasureTheory.Lp.norm_add_sq_le_of_two_le`.
* Convex-hull & closure approximation rates (`MeasureTheory`):
  `MeasureTheory.donahueExponent`, `MeasureTheory.donahueConst`,
  `MeasureTheory.exists_seq_avg_dist_le_of_mem_convexHull_Lp`,
  `MeasureTheory.exists_seq_avg_dist_le_of_mem_convexHull_Lp_of_le_two`,
  `MeasureTheory.exists_seq_avg_dist_le_of_mem_convexHull_Lp_of_two_le`,
  `MeasureTheory.exists_avg_dist_le_add_of_mem_closure_convexHull_Lp`,
  `MeasureTheory.exists_convexComb_dist_le_of_mem_closure_convexHull_Lp`,
  `MeasureTheory.exists_seq_convexComb_dist_le_of_mem_closure_convexHull_Lp`,
  `MeasureTheory.exists_convexComb_dist_le_of_mem_closure_convexHull_Lp_of_le_two`,
  `MeasureTheory.exists_convexComb_dist_le_of_mem_closure_convexHull_Lp_of_two_le`,
  `MeasureTheory.exists_seq_convexComb_dist_le_of_mem_closure_convexHull_Lp_pieces`,
  `MeasureTheory.exists_convexComb_dist_le_of_norm_le_Lp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Elementary Scalar Taylor and Power Inequalities -/

namespace Real

/-- Auxiliary quadratic constant `(3 : ℝ) ^ p + p * (p - 1) * (2 : ℝ) ^ (p - 2) + 2 * p`
appearing in the scalar `p`-th power Taylor bound for `2 ≤ p`. -/
def donahueQuadConst (p : ℝ) : ℝ :=
  (3 : ℝ) ^ p + p * (p - 1) * (2 : ℝ) ^ (p - 2) + 2 * p

/-- Unfolding lemma for `Real.donahueQuadConst`. -/
theorem donahueQuadConst_def (p : ℝ) :
    donahueQuadConst p = (3 : ℝ) ^ p + p * (p - 1) * (2 : ℝ) ^ (p - 2) + 2 * p := rfl

/-- `Real.donahueQuadConst p` is at least `2 * p` and strictly positive for `1 ≤ p`. -/
theorem two_mul_le_donahueQuadConst {p : ℝ} (hp : 1 ≤ p) : 2 * p ≤ donahueQuadConst p := by
  rw [donahueQuadConst_def]
  have h1 : 0 ≤ (3 : ℝ) ^ p := by positivity
  have h2 : 0 ≤ p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- `Real.donahueQuadConst p` is strictly positive for `1 ≤ p`. -/
theorem donahueQuadConst_pos {p : ℝ} (hp : 1 ≤ p) : 0 < donahueQuadConst p :=
  (by linarith : 0 < 2 * p).trans_le (two_mul_le_donahueQuadConst hp)

private lemma nonpos_sub_half_mul_sq_of_abs_deriv_le {f f' : ℝ → ℝ} {C R : ℝ}
    (hR : 0 < R) (hf0 : f 0 = 0)
    (hf : ∀ x ∈ Set.Icc (-R) R, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Set.Icc (-R) R, |f' x| ≤ C * |x|) :
    ∀ t ∈ Set.Icc (-R) R, f t ≤ (C / 2) * t ^ 2 := by
  have nonpos_on_pos : ∀ {g g' : ℝ → ℝ} {b : ℝ}, 0 ≤ b → g 0 = 0 →
      (∀ x ∈ Set.Icc 0 b, HasDerivAt g (g' x) x) →
      (∀ x ∈ Set.Icc 0 b, g' x ≤ 0) → g b ≤ 0 := by
    intro g g' b hb hg0 hg hg'
    refine image_le_of_deriv_right_le_deriv_boundary
      (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
      hg0.le continuousOn_const (fun x _ ↦ hasDerivWithinAt_const x (Ici x) 0)
      (fun x hx ↦ hg' x ⟨hx.1, hx.2.le⟩) (right_mem_Icc.2 hb)
  have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ (C / 2) * s ^ 2) (C * x) x := fun x ↦ by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (C / 2) using 1
    · ext s; simp [sq]
    · simp only [id_eq]; ring
  intro t ht
  rcases le_or_gt 0 t with ht0 | ht0
  · let F : ℝ → ℝ := fun s ↦ f s - (C / 2) * s ^ 2
    have hF : ∀ x ∈ Set.Icc 0 t, HasDerivAt F (f' x - C * x) x := fun x hx ↦
      (hf x ⟨by linarith [hx.1, hR], hx.2.trans ht.2⟩).sub (hsq_deriv x)
    have hF' : ∀ x ∈ Set.Icc 0 t, f' x - C * x ≤ 0 := fun x hx ↦ by
      have h1 := hbd x ⟨by linarith [hx.1, hR], hx.2.trans ht.2⟩
      rw [abs_of_nonneg hx.1] at h1
      linarith [(le_abs_self (f' x)).trans h1]
    have hres := nonpos_on_pos ht0 (by simp [F, hf0]) hF hF'
    dsimp [F] at hres; linarith
  · let G : ℝ → ℝ := fun s ↦ f (-s) - (C / 2) * s ^ 2
    have hG : ∀ x ∈ Set.Icc 0 (-t), HasDerivAt G (-f' (-x) - C * x) x := fun x hx ↦ by
      have hcomp : HasDerivAt (fun s ↦ f (-s)) (-f' (-x)) x :=
        ((hf (-x) ⟨by linarith [hx.2, ht.1], by linarith [hx.1, hR]⟩).comp x
          (hasDerivAt_neg x)).congr_deriv (by ring)
      exact hcomp.sub (hsq_deriv x)
    have hG' : ∀ x ∈ Set.Icc 0 (-t), -f' (-x) - C * x ≤ 0 := fun x hx ↦ by
      have h1 := hbd (-x) ⟨by linarith [hx.2, ht.1], by linarith [hx.1, hR]⟩
      rw [abs_neg, abs_of_nonneg hx.1] at h1
      linarith [(neg_le_abs (f' (-x))).trans h1]
    have hres := nonpos_on_pos (by linarith : 0 ≤ -t) (by simp [G, hf0]) hG hG'
    dsimp [G] at hres; rw [neg_neg, neg_sq] at hres; linarith

private lemma one_add_rpow_sub_one_sub_mul_le_on_half {p M : ℝ} (hp : 1 ≤ p)
    (hderiv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (p - 1) * (1 + s) ^ (p - 2) ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    (1 + t) ^ p ≤ 1 + p * t + (p * M / 2) * t ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ (p - 1)
  let g' : ℝ → ℝ := fun s ↦ (p - 1) * (1 + s) ^ (p - 2)
  have hg : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivWithinAt g (g' s) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) s := fun s hs ↦ by
    have hd := (hasStrictDerivAt_rpow_const_of_ne (by simp only [id_eq]; linarith [hs.1])
      (p - 1)).hasDerivAt.comp s ((hasDerivAt_id s).const_add 1)
    exact (hd.congr_deriv (by simp only [id_eq, g', mul_one, show p - 1 - 1 = p - 2 by ring]))
      |>.hasDerivWithinAt
  have hgbd : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖g' s‖ ≤ M := fun s hs ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (rpow_nonneg (by linarith [hs.1]) _))]
    exact hderiv s hs
  have hlip : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |(1 + s) ^ (p - 1) - 1| ≤ M * |s| :=
    fun s hs ↦ by
      simpa [g, Real.norm_eq_abs] using
        (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hg hgbd
          (by norm_num : (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) hs
  let f : ℝ → ℝ := fun s ↦ (1 + s) ^ p - 1 - p * s
  let f' : ℝ → ℝ := fun s ↦ p * ((1 + s) ^ (p - 1) - 1)
  have hf : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt f (f' s) s := fun s hs ↦ by
    have hd := (((hasStrictDerivAt_rpow_const_of_ne (by simp only [id_eq]; linarith [hs.1])
      p).hasDerivAt.comp s ((hasDerivAt_id s).const_add 1)).sub (hasDerivAt_const s 1)).sub
      ((hasDerivAt_id s).const_mul p)
    exact hd.congr_deriv (by simp only [id_eq, f', mul_one, sub_zero]; ring)
  have hbd : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |f' s| ≤ (p * M) * |s| := fun s hs ↦ by
    rw [show f' s = p * ((1 + s) ^ (p - 1) - 1) from rfl, abs_mul, abs_of_nonneg (by linarith),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip s hs) (by linarith)
  have hmain := nonpos_sub_half_mul_sq_of_abs_deriv_le
    (by norm_num : (0 : ℝ) < 1 / 2) (by simp [f]) hf hbd t ht
  dsimp [f] at hmain; linarith

/-- **Scalar Taylor inequality for `1 ≤ p ≤ 2`**: for every `t : ℝ`,
`|1 + t| ^ p ≤ 1 + p * t + 13 * |t| ^ p`. -/
theorem abs_one_add_rpow_le_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (t : ℝ) :
    |1 + t| ^ p ≤ 1 + p * t + 13 * |t| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  by_cases ht : |t| ≤ 1 / 2
  · have htIcc : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have hderiv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (p - 1) * (1 + s) ^ (p - 2) ≤ 2 :=
      fun s hs ↦ by
        have h1 : (1 + s) ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (p - 2) :=
          rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.1]) (by linarith)
        have h2 : (1 / 2 : ℝ) ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have h3 : (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 := by norm_num
        have hpow : (1 + s) ^ (p - 2) ≤ 2 := h1.trans (h2.trans_eq h3)
        nlinarith [rpow_nonneg (by linarith [hs.1] : 0 ≤ 1 + s) (p - 2)]
    have hq := one_add_rpow_sub_one_sub_mul_le_on_half hp1 hderiv htIcc
    have hsq : t ^ 2 ≤ |t| ^ p := by
      rw [← sq_abs, ← rpow_natCast |t| 2]
      exact rpow_le_rpow_of_exponent_ge' (abs_nonneg t) (by linarith) hp0 hp2
    have hp_mul : p * 2 / 2 * t ^ 2 ≤ 13 * |t| ^ p := by nlinarith [rpow_nonneg (abs_nonneg t) p]
    rw [abs_of_nonneg (by linarith [htIcc.1])]; linarith
  · push Not at ht
    have h1 : 1 ≤ 2 * |t| := by linarith
    have h1t : |1 + t| ≤ 3 * |t| := (abs_add_le 1 t).trans (by rw [abs_one]; linarith)
    have hpow1 : |1 + t| ^ p ≤ 9 * |t| ^ p := by
      calc |1 + t| ^ p ≤ (3 * |t|) ^ p := rpow_le_rpow (abs_nonneg _) h1t hp0
        _ = (3 : ℝ) ^ p * |t| ^ p := mul_rpow (by norm_num) (abs_nonneg t)
        _ ≤ (3 : ℝ) ^ (2 : ℝ) * |t| ^ p :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hp2)
              (rpow_nonneg (abs_nonneg t) p)
        _ = 9 * |t| ^ p := by norm_num
    have hpow2 : p * |t| ≤ 4 * |t| ^ p := by
      have hmul : |t| ≤ 2 * |t| ^ p := by
        calc |t| = |t| * 1 := (mul_one _).symm
          _ ≤ |t| * (2 * |t|) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left (one_le_rpow h1 (by linarith)) (abs_nonneg t)
          _ = (2 : ℝ) ^ (p - 1) * |t| ^ p := by
              rw [mul_rpow (by norm_num) (abs_nonneg t), mul_left_comm,
                ← rpow_one_add' (abs_nonneg t) (by linarith), add_sub_cancel]
          _ ≤ (2 : ℝ) ^ (1 : ℝ) * |t| ^ p :=
              mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                (rpow_nonneg (abs_nonneg t) p)
          _ = 2 * |t| ^ p := by norm_num
      nlinarith
    have hpt : -p * t ≤ p * |t| := by nlinarith [neg_le_abs t]
    linarith

private lemma abs_rpow_div_self {p a : ℝ} (ha : a ≠ 0) :
    |a| ^ p / a = |a| ^ (p - 2) * a := by
  rw [div_eq_iff ha, mul_assoc, ← sq, ← sq_abs, ← rpow_natCast |a| 2,
    ← rpow_add (abs_pos.mpr ha)]
  simp

/-- **Homogeneous scalar `p`-th power inequality for `1 ≤ p ≤ 2`**: for all `a b : ℝ`,
`|a + b| ^ p ≤ |a| ^ p + p * (|a| ^ (p - 2) * a) * b + 13 * |b| ^ p`. -/
theorem abs_add_rpow_le_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + p * (|a| ^ (p - 2) * a) * b + 13 * |b| ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, abs_zero, zero_rpow hp0.ne', zero_mul, mul_zero, add_zero]
    linarith [rpow_nonneg (abs_nonneg b) p]
  · have h := mul_le_mul_of_nonneg_left (abs_one_add_rpow_le_of_le_two hp1 hp2 (b / a))
      (rpow_nonneg (abs_nonneg a) p)
    have hL : |a| ^ p * |1 + b / a| ^ p = |a + b| ^ p := by
      rw [← mul_rpow (abs_nonneg a) (abs_nonneg _), ← abs_mul, mul_add, mul_one,
        mul_div_cancel₀ _ ha]
    have hR1 : |a| ^ p * (p * (b / a)) = p * (|a| ^ (p - 2) * a) * b := by
      rw [← abs_rpow_div_self ha]; ring
    have hR2 : |a| ^ p * (13 * |b / a| ^ p) = 13 * |b| ^ p := by
      rw [mul_left_comm, ← mul_rpow (abs_nonneg a) (abs_nonneg _), ← abs_mul, mul_div_cancel₀ _ ha]
    rw [hL, mul_add, mul_add, mul_one, hR1, hR2] at h
    exact h

/-- **Scalar Taylor inequality for `2 ≤ p`**: for every `t : ℝ`,
`|1 + t| ^ p ≤ 1 + p * t + donahueQuadConst p * (t ^ 2 + |t| ^ p)`. -/
theorem abs_one_add_rpow_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    |1 + t| ^ p ≤ 1 + p * t + donahueQuadConst p * (t ^ 2 + |t| ^ p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  by_cases ht : |t| ≤ 1 / 2
  · have htIcc : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    set M : ℝ := (p - 1) * (2 : ℝ) ^ (p - 2)
    have hM : 0 ≤ M := mul_nonneg (by linarith) (by positivity)
    have hderiv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (p - 1) * (1 + s) ^ (p - 2) ≤ M :=
      fun s hs ↦ mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) (by linarith)) (by linarith)
    have hq := one_add_rpow_sub_one_sub_mul_le_on_half hp1 hderiv htIcc
    have hcoef : p * M / 2 ≤ donahueQuadConst p := by
      rw [donahueQuadConst_def]
      have h1 : 0 ≤ (3 : ℝ) ^ p := by positivity
      have h2 : 0 ≤ 2 * p := by linarith
      have h3 : p * M / 2 ≤ p * M := by linarith [mul_nonneg (by linarith : 0 ≤ p) hM]
      dsimp only [M] at h3; linarith
    have hbd : p * M / 2 * t ^ 2 ≤ donahueQuadConst p * (t ^ 2 + |t| ^ p) :=
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg t) p))
          (donahueQuadConst_pos hp1).le)
    rw [abs_of_nonneg (by linarith [htIcc.1])]; linarith
  · push Not at ht
    have h1 : 1 ≤ 2 * |t| := by linarith
    have h1t : |1 + t| ≤ 3 * |t| := (abs_add_le 1 t).trans (by rw [abs_one]; linarith)
    have hpow1 : |1 + t| ^ p ≤ (3 : ℝ) ^ p * |t| ^ p :=
      (rpow_le_rpow (abs_nonneg _) h1t hp0).trans_eq (mul_rpow (by norm_num) (abs_nonneg t))
    have hpt : -p * t ≤ (2 * p) * t ^ 2 := by
      have ht2 : |t| ≤ 2 * t ^ 2 := by
        calc |t| = 1 * |t| := (one_mul _).symm
          _ ≤ (2 * |t|) * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
          _ = 2 * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      nlinarith [neg_le_abs t]
    have hK1 : (3 : ℝ) ^ p ≤ donahueQuadConst p := by
      rw [donahueQuadConst_def]
      linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ p - 1))
        (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 2)), (by linarith : 0 ≤ 2 * p)]
    have hK2 : 2 * p ≤ donahueQuadConst p := two_mul_le_donahueQuadConst hp1
    nlinarith [rpow_nonneg (abs_nonneg t) p, sq_nonneg t]

/-- **Homogeneous scalar `p`-th power inequality for `2 ≤ p`**: for all `a b : ℝ`,
`|a + b| ^ p ≤ |a| ^ p + p * (|a| ^ (p - 2) * a) * b +
donahueQuadConst p * (|a| ^ (p - 2) * b ^ 2 + |b| ^ p)`. -/
theorem abs_add_rpow_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + p * (|a| ^ (p - 2) * a) * b +
      donahueQuadConst p * (|a| ^ (p - 2) * b ^ 2 + |b| ^ p) := by
  have hp0 : 0 < p := by linarith
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, abs_zero, zero_rpow hp0.ne', zero_mul, mul_zero, add_zero]
    have hK : 1 ≤ donahueQuadConst p :=
      (by linarith : (1 : ℝ) ≤ 2 * p).trans (two_mul_le_donahueQuadConst (by linarith))
    have h1 : |b| ^ p ≤ donahueQuadConst p * |b| ^ p :=
      le_mul_of_one_le_left (rpow_nonneg (abs_nonneg b) p) hK
    have h2 : 0 ≤ donahueQuadConst p * ((0 : ℝ) ^ (p - 2) * b ^ 2) :=
      mul_nonneg (donahueQuadConst_pos (by linarith)).le
        (mul_nonneg (rpow_nonneg le_rfl _) (sq_nonneg b))
    linarith
  · have h := mul_le_mul_of_nonneg_left (abs_one_add_rpow_le_of_two_le hp (b / a))
      (rpow_nonneg (abs_nonneg a) p)
    have hL : |a| ^ p * |1 + b / a| ^ p = |a + b| ^ p := by
      rw [← mul_rpow (abs_nonneg a) (abs_nonneg _), ← abs_mul, mul_add, mul_one,
        mul_div_cancel₀ _ ha]
    have hR1 : |a| ^ p * (p * (b / a)) = p * (|a| ^ (p - 2) * a) * b := by
      rw [← abs_rpow_div_self ha]; ring
    have hR2 : |a| ^ p * ((b / a) ^ 2 + |b / a| ^ p) = |a| ^ (p - 2) * b ^ 2 + |b| ^ p := by
      have ha_pos : 0 < |a| := abs_pos.mpr ha
      have hsq : |a| ^ p * (b / a) ^ 2 = |a| ^ (p - 2) * b ^ 2 := by
        rw [div_pow, ← sq_abs a, ← rpow_natCast |a| 2, mul_div_left_comm, ← rpow_sub ha_pos,
          Nat.cast_ofNat, mul_comm]
      have hpow : |a| ^ p * |b / a| ^ p = |b| ^ p := by
        rw [← mul_rpow (abs_nonneg a) (abs_nonneg _), ← abs_mul, mul_div_cancel₀ _ ha]
      rw [mul_add, hsq, hpow]
    rw [hL, mul_add, mul_add, mul_one, hR1, mul_left_comm (|a| ^ p) (donahueQuadConst p), hR2] at h
    exact h

end Real

/-! ### 2. `L^p(\mu)` Duality Pairing Bounds and Power-Potential Increments -/

namespace MeasureTheory.Lp

section LpIncrement
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

private lemma abs_abs_rpow_sub_two_mul {q x : ℝ} (hq : 1 < q) :
    |(|x| ^ (q - 2) * x)| = |x| ^ (q - 1) := by
  by_cases hx : x = 0
  · subst hx; simp [show q - 1 ≠ 0 by linarith]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      ← Real.rpow_add_one' (abs_nonneg x) (by linarith)]
    congr 1; ring

private lemma integrable_and_abs_integral_abs_rpow_sub_two_mul_le [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (u v : Lp ℝ p μ) :
    Integrable (fun x ↦ (|u x| ^ (p.toReal - 2) * u x) * v x) μ ∧
      |∫ x, (|u x| ^ (p.toReal - 2) * u x) * v x ∂μ| ≤ ‖u‖ ^ (p.toReal - 1) * ‖v‖ := by
  set q : ℝ := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < q := by simpa [q] using ENNReal.toReal_strict_mono hp_top hp
  have hmeas : AEStronglyMeasurable (fun x ↦ (|u x| ^ (q - 2) * u x) * v x) μ :=
    (((Lp.aestronglyMeasurable u).aemeasurable.norm.pow_const (q - 2)).mul
      (Lp.aestronglyMeasurable u).aemeasurable).mul
      (Lp.aestronglyMeasurable v).aemeasurable |>.aestronglyMeasurable
  by_cases hu0 : ‖u‖ = 0
  · have hu_ae : u =ᵐ[μ] 0 := Lp.eq_zero_iff_ae_eq_zero.mp ((Lp.norm_eq_zero_iff hp0.bot_lt).mp hu0)
    have hzero : (fun x ↦ (|u x| ^ (q - 2) * u x) * v x) =ᵐ[μ] 0 := by
      filter_upwards [hu_ae] with x hx; simp [hx]
    refine ⟨(integrable_zero α ℝ μ).congr hzero.symm, ?_⟩
    have h0 : ∫ x, (|u x| ^ (q - 2) * u x) * v x ∂μ = 0 := by rw [integral_congr_ae hzero]; simp
    rw [h0, abs_zero, hu0, Real.zero_rpow (by linarith), zero_mul]
  by_cases hv0 : ‖v‖ = 0
  · have hv_ae : v =ᵐ[μ] 0 := Lp.eq_zero_iff_ae_eq_zero.mp ((Lp.norm_eq_zero_iff hp0.bot_lt).mp hv0)
    have hzero : (fun x ↦ (|u x| ^ (q - 2) * u x) * v x) =ᵐ[μ] 0 := by
      filter_upwards [hv_ae] with x hx; simp [hx]
    refine ⟨(integrable_zero α ℝ μ).congr hzero.symm, ?_⟩
    have h0 : ∫ x, (|u x| ^ (q - 2) * u x) * v x ∂μ = 0 := by rw [integral_congr_ae hzero]; simp
    rw [h0, abs_zero, hv0, mul_zero]
  have hAu : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
  have hBv : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  set q' : ℝ := Real.conjExponent q
  have hqq' : q'.HolderConjugate q := (Real.holderConjugate_iff.mpr
    ⟨hq, by simp only [q', Real.conjExponent]; field_simp; ring⟩).symm
  have hint_u : Integrable (fun x ↦ |u x| ^ q) μ := by
    simpa [Real.norm_eq_abs, q] using (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  have hint_v : Integrable (fun x ↦ |v x| ^ q) μ := by
    simpa [Real.norm_eq_abs, q] using (Lp.memLp v).integrable_norm_rpow hp0 hp_top
  have hint_maj : Integrable (fun x ↦ (‖u‖ ^ (q - 1) * ‖v‖) *
      ((|u x| ^ q) / (q' * ‖u‖ ^ q) + (|v x| ^ q) / (q * ‖v‖ ^ q))) μ :=
    ((hint_u.div_const _).add (hint_v.div_const _)).const_mul _
  have hmaj : ∀ x, ‖(|u x| ^ (q - 2) * u x) * v x‖ ≤ (‖u‖ ^ (q - 1) * ‖v‖) *
      ((|u x| ^ q) / (q' * ‖u‖ ^ q) + (|v x| ^ q) / (q * ‖v‖ ^ q)) := fun x ↦ by
    have hnorm : ‖(|u x| ^ (q - 2) * u x) * v x‖ = |u x| ^ (q - 1) * |v x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_abs_rpow_sub_two_mul hq]
    have hy := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (div_nonneg (abs_nonneg (u x)) hAu.le) (q - 1))
      (div_nonneg (abs_nonneg (v x)) hBv.le) hqq'
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg (u x)) hAu.le), hqq'.symm.sub_one_mul_conj,
      Real.div_rpow (abs_nonneg (u x)) hAu.le q,
      Real.div_rpow (abs_nonneg (u x)) hAu.le (q - 1),
      Real.div_rpow (abs_nonneg (v x)) hBv.le q] at hy
    have hscale : |u x| ^ (q - 1) * |v x| =
        (‖u‖ ^ (q - 1) * ‖v‖) * ((|u x| ^ (q - 1) / ‖u‖ ^ (q - 1)) * (|v x| / ‖v‖)) := by
      field_simp [(Real.rpow_pos_of_pos hAu (q - 1)).ne', hBv.ne']
    rw [hnorm, hscale]
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hint : Integrable (fun x ↦ (|u x| ^ (q - 2) * u x) * v x) μ :=
    hint_maj.mono' hmeas (Eventually.of_forall hmaj)
  refine ⟨hint, ?_⟩
  have hInt_u : ∫ x, |u x| ^ q ∂μ = ‖u‖ ^ q := by
    simpa [Real.norm_eq_abs, q] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u
  have hInt_v : ∫ x, |v x| ^ q ∂μ = ‖v‖ ^ q := by
    simpa [Real.norm_eq_abs, q] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top v
  calc |∫ x, (|u x| ^ (q - 2) * u x) * v x ∂μ|
      ≤ ∫ x, ‖(|u x| ^ (q - 2) * u x) * v x‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ (|u x| ^ (q - 2) * u x) * v x)
    _ ≤ ∫ x, (‖u‖ ^ (q - 1) * ‖v‖) *
          ((|u x| ^ q) / (q' * ‖u‖ ^ q) + (|v x| ^ q) / (q * ‖v‖ ^ q)) ∂μ :=
          integral_mono hint.norm hint_maj hmaj
    _ = (‖u‖ ^ (q - 1) * ‖v‖) *
          ((∫ x, |u x| ^ q ∂μ) / (q' * ‖u‖ ^ q) + (∫ x, |v x| ^ q ∂μ) / (q * ‖v‖ ^ q)) := by
          rw [integral_const_mul, integral_add (hint_u.div_const _) (hint_v.div_const _),
            integral_div, integral_div]
    _ = (‖u‖ ^ (q - 1) * ‖v‖) * (q'⁻¹ + q⁻¹) := by
          rw [hInt_u, hInt_v, mul_comm q' _, div_mul_eq_div_div,
            div_self (Real.rpow_pos_of_pos hAu q).ne', one_div,
            mul_comm q _, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hBv q).ne', one_div]
    _ = ‖u‖ ^ (q - 1) * ‖v‖ := by rw [hqq'.inv_add_inv_eq_one, mul_one]

/-- Integrability of the `L^p`-`L^q` extremal pairing `x ↦ (|u x| ^ (p - 2) * u x) * v x` for
`1 < p < ∞` and `u, v : Lp ℝ p μ`. -/
theorem integrable_abs_rpow_sub_two_mul [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u v : Lp ℝ p μ) : Integrable (fun x ↦ (|u x| ^ (p.toReal - 2) * u x) * v x) μ :=
  (integrable_and_abs_integral_abs_rpow_sub_two_mul_le hp hp_top u v).1

/-- Hölder bound for the `L^p` extremal pairing:
`|∫ x, (|u x| ^ (p - 2) * u x) * v x ∂μ| ≤ ‖u‖ ^ (p - 1) * ‖v‖` for `1 < p < ∞`. -/
theorem abs_integral_abs_rpow_sub_two_mul_le [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u v : Lp ℝ p μ) :
    |∫ x, (|u x| ^ (p.toReal - 2) * u x) * v x ∂μ| ≤ ‖u‖ ^ (p.toReal - 1) * ‖v‖ :=
  (integrable_and_abs_integral_abs_rpow_sub_two_mul_le hp hp_top u v).2

private lemma integrable_and_integral_abs_rpow_sub_two_mul_sq_le [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ∞) (u v : Lp ℝ p μ) :
    Integrable (fun x ↦ |u x| ^ (p.toReal - 2) * (v x) ^ 2) μ ∧
      ∫ x, |u x| ^ (p.toReal - 2) * (v x) ^ 2 ∂μ ≤ ‖u‖ ^ (p.toReal - 2) * ‖v‖ ^ 2 := by
  set q : ℝ := p.toReal
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have hq : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp
  rcases hq.eq_or_lt with hq2 | hq2
  · have hp_eq : p.toReal = 2 := hq2.symm
    have hint : Integrable (fun x ↦ |u x| ^ (q - 2) * (v x) ^ 2) μ := by
      have heq : (fun x ↦ |u x| ^ (q - 2) * (v x) ^ 2) = fun x ↦ ‖v x‖ ^ p.toReal := by
        ext x; simp [q, hp_eq, Real.norm_eq_abs, sq_abs]
      rw [heq]; exact (Lp.memLp v).integrable_norm_rpow hp0 hp_top
    refine ⟨hint, ?_⟩
    have hint_eq : ∫ x, |u x| ^ (q - 2) * (v x) ^ 2 ∂μ = ∫ x, ‖v x‖ ^ p.toReal ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by simp [q, hp_eq, Real.norm_eq_abs, sq_abs])
    rw [hint_eq, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top v]
    simp [q, hp_eq]
  have hmeas : AEStronglyMeasurable (fun x ↦ |u x| ^ (q - 2) * (v x) ^ 2) μ :=
    ((Lp.aestronglyMeasurable u).aemeasurable.norm.pow_const (q - 2)).mul
      ((Lp.aestronglyMeasurable v).aemeasurable.pow_const 2) |>.aestronglyMeasurable
  by_cases hu0 : ‖u‖ = 0
  · have hu_ae : u =ᵐ[μ] 0 := Lp.eq_zero_iff_ae_eq_zero.mp ((Lp.norm_eq_zero_iff hp0.bot_lt).mp hu0)
    have hzero : (fun x ↦ |u x| ^ (q - 2) * (v x) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hu_ae] with x hx; simp [hx, show q - 2 ≠ 0 by linarith]
    refine ⟨(integrable_zero α ℝ μ).congr hzero.symm, ?_⟩
    have h0 : ∫ x, |u x| ^ (q - 2) * (v x) ^ 2 ∂μ = 0 := by rw [integral_congr_ae hzero]; simp
    rw [h0, hu0, Real.zero_rpow (by linarith), zero_mul]
  by_cases hv0 : ‖v‖ = 0
  · have hv_ae : v =ᵐ[μ] 0 := Lp.eq_zero_iff_ae_eq_zero.mp ((Lp.norm_eq_zero_iff hp0.bot_lt).mp hv0)
    have hzero : (fun x ↦ |u x| ^ (q - 2) * (v x) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hv_ae] with x hx; simp [hx]
    refine ⟨(integrable_zero α ℝ μ).congr hzero.symm, ?_⟩
    have h0 : ∫ x, |u x| ^ (q - 2) * (v x) ^ 2 ∂μ = 0 := by rw [integral_congr_ae hzero]; simp
    rw [h0, hv0]; norm_num
  have hAu : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
  have hBv : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  set r₁ : ℝ := q / (q - 2)
  set r₂ : ℝ := q / 2
  have hr₁_gt : 1 < r₁ := (one_lt_div (by linarith)).mpr (by linarith)
  have hr_conj : r₁.HolderConjugate r₂ := Real.holderConjugate_iff.mpr
    ⟨hr₁_gt, by simp only [r₁, r₂, inv_div]; field_simp; ring⟩
  have hint_u : Integrable (fun x ↦ |u x| ^ q) μ := by
    simpa [Real.norm_eq_abs, q] using (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  have hint_v : Integrable (fun x ↦ |v x| ^ q) μ := by
    simpa [Real.norm_eq_abs, q] using (Lp.memLp v).integrable_norm_rpow hp0 hp_top
  have hint_maj : Integrable (fun x ↦ (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) *
      ((|u x| ^ q) / (r₁ * ‖u‖ ^ q) + (|v x| ^ q) / (r₂ * ‖v‖ ^ q))) μ :=
    ((hint_u.div_const _).add (hint_v.div_const _)).const_mul _
  have hmaj : ∀ x, ‖|u x| ^ (q - 2) * (v x) ^ 2‖ ≤ (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) *
      ((|u x| ^ q) / (r₁ * ‖u‖ ^ q) + (|v x| ^ q) / (r₂ * ‖v‖ ^ q)) := fun x ↦ by
    have hnn : 0 ≤ |u x| ^ (q - 2) * (v x) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    have hy := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (div_nonneg (abs_nonneg (u x)) hAu.le) (q - 2))
      (Real.rpow_nonneg (div_nonneg (abs_nonneg (v x)) hBv.le) 2) hr_conj
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg (u x)) hAu.le),
      show (q - 2) * r₁ = q by simp only [r₁]; field_simp [show q - 2 ≠ 0 by linarith],
      Real.div_rpow (abs_nonneg (u x)) hAu.le q,
      Real.div_rpow (abs_nonneg (u x)) hAu.le (q - 2),
      ← Real.rpow_mul (div_nonneg (abs_nonneg (v x)) hBv.le),
      show (2 : ℝ) * r₂ = q by simp only [r₂]; ring,
      Real.div_rpow (abs_nonneg (v x)) hBv.le q,
      Real.div_rpow (abs_nonneg (v x)) hBv.le 2] at hy
    have hscale : |u x| ^ (q - 2) * (v x) ^ 2 =
        (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) *
          ((|u x| ^ (q - 2) / ‖u‖ ^ (q - 2)) * (|v x| ^ (2 : ℝ) / ‖v‖ ^ (2 : ℝ))) := by
      rw [Real.rpow_two, Real.rpow_two, sq_abs]
      field_simp [(Real.rpow_pos_of_pos hAu (q - 2)).ne', hBv.ne']
    rw [Real.norm_of_nonneg hnn, hscale]
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hint : Integrable (fun x ↦ |u x| ^ (q - 2) * (v x) ^ 2) μ :=
    hint_maj.mono' hmeas (Eventually.of_forall hmaj)
  refine ⟨hint, ?_⟩
  have hInt_u : ∫ x, |u x| ^ q ∂μ = ‖u‖ ^ q := by
    simpa [Real.norm_eq_abs, q] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u
  have hInt_v : ∫ x, |v x| ^ q ∂μ = ‖v‖ ^ q := by
    simpa [Real.norm_eq_abs, q] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top v
  calc ∫ x, |u x| ^ (q - 2) * (v x) ^ 2 ∂μ
      ≤ ∫ x, (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) *
          ((|u x| ^ q) / (r₁ * ‖u‖ ^ q) + (|v x| ^ q) / (r₂ * ‖v‖ ^ q)) ∂μ :=
          integral_mono hint hint_maj fun x ↦ by
            have h := hmaj x
            rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (sq_nonneg _))] at h
    _ = (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) *
          ((∫ x, |u x| ^ q ∂μ) / (r₁ * ‖u‖ ^ q) + (∫ x, |v x| ^ q ∂μ) / (r₂ * ‖v‖ ^ q)) := by
          rw [integral_const_mul, integral_add (hint_u.div_const _) (hint_v.div_const _),
            integral_div, integral_div]
    _ = (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) * (r₁⁻¹ + r₂⁻¹) := by
          rw [hInt_u, hInt_v, mul_comm r₁ _, div_mul_eq_div_div,
            div_self (Real.rpow_pos_of_pos hAu q).ne', one_div,
            mul_comm r₂ _, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hBv q).ne', one_div]
    _ = ‖u‖ ^ (q - 2) * ‖v‖ ^ 2 := by rw [hr_conj.inv_add_inv_eq_one, mul_one]

/-- Integrability of `x ↦ |u x| ^ (p - 2) * (v x) ^ 2` for `2 ≤ p < ∞` and `u, v : Lp ℝ p μ`. -/
theorem integrable_abs_rpow_sub_two_mul_sq [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞)
    (u v : Lp ℝ p μ) : Integrable (fun x ↦ |u x| ^ (p.toReal - 2) * (v x) ^ 2) μ :=
  (integrable_and_integral_abs_rpow_sub_two_mul_sq_le hp hp_top u v).1

/-- Hölder bound `∫ x, |u x| ^ (p - 2) * (v x) ^ 2 ∂μ ≤ ‖u‖ ^ (p - 2) * ‖v‖ ^ 2` for
`2 ≤ p < ∞` and `u, v : Lp ℝ p μ`. -/
theorem integral_abs_rpow_sub_two_mul_sq_le [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞)
    (u v : Lp ℝ p μ) :
    ∫ x, |u x| ^ (p.toReal - 2) * (v x) ^ 2 ∂μ ≤ ‖u‖ ^ (p.toReal - 2) * ‖v‖ ^ 2 :=
  (integrable_and_integral_abs_rpow_sub_two_mul_sq_le hp hp_top u v).2

private lemma integrable_abs_add_rpow (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (u v : Lp ℝ p μ) : Integrable (fun x ↦ |u x + v x| ^ p.toReal) μ := by
  refine ((Lp.memLp (u + v)).integrable_norm_rpow hp0 hp_top).congr ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply, Real.norm_eq_abs]

private lemma norm_add_rpow_eq_integral_abs (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (u v : Lp ℝ p μ) : ‖u + v‖ ^ p.toReal = ∫ x, |u x + v x| ^ p.toReal ∂μ := by
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (u + v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply, Real.norm_eq_abs]

/-- **`L^p` power-increment bound for `1 < p ≤ 2`**:
`‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ∫ x, (|u x| ^ (p - 2) * u x) * v x ∂μ + 13 * ‖v‖ ^ p`. -/
theorem norm_add_rpow_le_of_le_two [Fact (1 ≤ p)] (hp : 1 < p) (hp2 : p ≤ 2) (u v : Lp ℝ p μ) :
    ‖u + v‖ ^ p.toReal ≤
      ‖u‖ ^ p.toReal + p.toReal * ∫ x, (|u x| ^ (p.toReal - 2) * u x) * v x ∂μ +
        13 * ‖v‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp.le
  have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have hint_u : Integrable (fun x ↦ |u x| ^ p.toReal) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  have hint_v : Integrable (fun x ↦ |v x| ^ p.toReal) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp v).integrable_norm_rpow hp0 hp_top
  have hint_lin := integrable_abs_rpow_sub_two_mul hp hp_top u v
  have hint_12 : Integrable (fun x ↦ |u x| ^ p.toReal +
      p.toReal * ((|u x| ^ (p.toReal - 2) * u x) * v x)) μ := hint_u.add (hint_lin.const_mul _)
  have hint_3 : Integrable (fun x ↦ 13 * |v x| ^ p.toReal) μ := hint_v.const_mul _
  have hle : ∫ x, |u x + v x| ^ p.toReal ∂μ ≤ ∫ x, (|u x| ^ p.toReal +
      p.toReal * ((|u x| ^ (p.toReal - 2) * u x) * v x)) + 13 * |v x| ^ p.toReal ∂μ :=
    integral_mono (integrable_abs_add_rpow hp0 hp_top u v) (hint_12.add hint_3) fun x ↦ by
      linarith [Real.abs_add_rpow_le_of_le_two hq1 hq2 (u x) (v x)]
  have hRu : ‖u‖ ^ p.toReal = ∫ x, |u x| ^ p.toReal ∂μ := by
    simpa [Real.norm_eq_abs] using (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u).symm
  have hRv : ‖v‖ ^ p.toReal = ∫ x, |v x| ^ p.toReal ∂μ := by
    simpa [Real.norm_eq_abs] using (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top v).symm
  rw [norm_add_rpow_eq_integral_abs hp0 hp_top, hRu, hRv]
  refine hle.trans_eq ?_
  rw [integral_add hint_12 hint_3, integral_add hint_u (hint_lin.const_mul _),
    integral_const_mul, integral_const_mul]

/-- **`L^p` power-increment bound for `2 ≤ p < ∞`**:
`‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ∫ x, (|u x| ^ (p - 2) * u x) * v x ∂μ +
donahueQuadConst p * (‖u‖ ^ (p - 2) * ‖v‖ ^ 2 + ‖v‖ ^ p)`. -/
theorem norm_add_rpow_le_of_two_le [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) (u v : Lp ℝ p μ) :
    ‖u + v‖ ^ p.toReal ≤
      ‖u‖ ^ p.toReal + p.toReal * ∫ x, (|u x| ^ (p.toReal - 2) * u x) * v x ∂μ +
        Real.donahueQuadConst p.toReal * (‖u‖ ^ (p.toReal - 2) * ‖v‖ ^ 2 + ‖v‖ ^ p.toReal) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hint_u : Integrable (fun x ↦ |u x| ^ p.toReal) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  have hint_v : Integrable (fun x ↦ |v x| ^ p.toReal) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp v).integrable_norm_rpow hp0 hp_top
  have hint_lin := integrable_abs_rpow_sub_two_mul hp1 hp_top u v
  have hint_quad := integrable_abs_rpow_sub_two_mul_sq hp hp_top u v
  have hint_12 : Integrable (fun x ↦ |u x| ^ p.toReal +
      p.toReal * ((|u x| ^ (p.toReal - 2) * u x) * v x)) μ := hint_u.add (hint_lin.const_mul _)
  have hint_34 : Integrable (fun x ↦ Real.donahueQuadConst p.toReal *
      (|u x| ^ (p.toReal - 2) * (v x) ^ 2 + |v x| ^ p.toReal)) μ :=
    (hint_quad.add hint_v).const_mul _
  have hle : ∫ x, |u x + v x| ^ p.toReal ∂μ ≤ ∫ x, (|u x| ^ p.toReal +
      p.toReal * ((|u x| ^ (p.toReal - 2) * u x) * v x)) +
      Real.donahueQuadConst p.toReal * (|u x| ^ (p.toReal - 2) * (v x) ^ 2 + |v x| ^ p.toReal) ∂μ :=
    integral_mono (integrable_abs_add_rpow hp0 hp_top u v) (hint_12.add hint_34) fun x ↦ by
      linarith [Real.abs_add_rpow_le_of_two_le hq2 (u x) (v x)]
  have hRu : ‖u‖ ^ p.toReal = ∫ x, |u x| ^ p.toReal ∂μ := by
    simpa [Real.norm_eq_abs] using (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u).symm
  have hRv : ‖v‖ ^ p.toReal = ∫ x, |v x| ^ p.toReal ∂μ := by
    simpa [Real.norm_eq_abs] using (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top v).symm
  have hsplit : ∫ x, (|u x| ^ p.toReal + p.toReal * ((|u x| ^ (p.toReal - 2) * u x) * v x)) +
      Real.donahueQuadConst p.toReal * (|u x| ^ (p.toReal - 2) * (v x) ^ 2 + |v x| ^ p.toReal) ∂μ =
      ‖u‖ ^ p.toReal + p.toReal * ∫ x, (|u x| ^ (p.toReal - 2) * u x) * v x ∂μ +
        Real.donahueQuadConst p.toReal *
          (∫ x, |u x| ^ (p.toReal - 2) * (v x) ^ 2 ∂μ + ‖v‖ ^ p.toReal) := by
    rw [integral_add hint_12 hint_34, integral_add hint_u (hint_lin.const_mul _),
      integral_const_mul, integral_const_mul, integral_add hint_quad hint_v, ← hRu, ← hRv]
  have hquad := integral_abs_rpow_sub_two_mul_sq_le hp hp_top u v
  have hK : 0 ≤ Real.donahueQuadConst p.toReal := (Real.donahueQuadConst_pos (by linarith)).le
  rw [norm_add_rpow_eq_integral_abs hp0 hp_top]
  exact (hle.trans_eq hsplit).trans (by gcongr)

private lemma one_add_rpow_le_one_add_mul {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 + x) ^ θ ≤ 1 + θ * x := by
  have hbern := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow (one_le_inv₀ hθ0 |>.mpr hθ1)
    (by positivity : 0 ≤ 1 + θ * x) zero_le_one
  simp only [Real.one_rpow, mul_one, add_sub_cancel_left] at hbern
  rw [show θ⁻¹ * (θ * x) = x by field_simp [hθ0.ne']] at hbern
  calc (1 + x) ^ θ ≤ ((1 + θ * x) ^ θ⁻¹) ^ θ := Real.rpow_le_rpow (by linarith) hbern hθ0.le
    _ = 1 + θ * x := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ0.ne', Real.rpow_one]

/-- **2-uniform smoothness step in `L^p(\mu)` for `2 ≤ p < ∞`**: whenever the extremal pairing
`∫ x, (|u x| ^ (p - 2) * u x) * v x ∂μ ≤ 0`, one has
`‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + (4 * donahueQuadConst p / p) * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_of_two_le [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞)
    {u v : Lp ℝ p μ} (hpair : ∫ x, (|u x| ^ (p.toReal - 2) * u x) * v x ∂μ ≤ 0) :
    ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + (4 * Real.donahueQuadConst p.toReal / p.toReal) * ‖v‖ ^ 2 := by
  set q : ℝ := p.toReal
  have hq2 : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp
  have hq_pos : 0 < q := by linarith
  have hK8 : 8 ≤ 4 * Real.donahueQuadConst q / q := by
    rw [le_div_iff₀ hq_pos]; linarith [Real.two_mul_le_donahueQuadConst (by linarith : 1 ≤ q)]
  rcases lt_or_ge ‖u‖ ‖v‖ with hlt | hle
  · have htri : ‖u + v‖ ≤ 2 * ‖v‖ := (norm_add_le u v).trans (by linarith)
    have hsq : ‖u + v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg (u + v), htri]
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  · by_cases hu0 : ‖u‖ = 0
    · have hv0 : ‖v‖ = 0 := le_antisymm (hle.trans_eq hu0) (norm_nonneg v)
      have huv0 : ‖u + v‖ = 0 := le_antisymm ((norm_add_le u v).trans (by linarith)) (norm_nonneg _)
      simp [hu0, hv0, huv0]
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hpow_le := norm_add_rpow_le_of_two_le hp hp_top u v
    have hlin : q * ∫ x, (|u x| ^ (q - 2) * u x) * v x ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq_pos.le hpair
    have hvs : ‖v‖ ^ q ≤ ‖u‖ ^ (q - 2) * ‖v‖ ^ 2 := by
      have hsub := Real.rpow_le_rpow (norm_nonneg v) hle (by linarith : 0 ≤ q - 2)
      calc ‖v‖ ^ q = ‖v‖ ^ (q - 2) * ‖v‖ ^ 2 := by
            rw [← Real.rpow_two ‖v‖, ← Real.rpow_add' (norm_nonneg v) (by linarith), sub_add_cancel]
        _ ≤ ‖u‖ ^ (q - 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
    have hKpos : 0 ≤ Real.donahueQuadConst q := (Real.donahueQuadConst_pos (by linarith)).le
    have hstep1 : ‖u + v‖ ^ q ≤
        ‖u‖ ^ q + 2 * Real.donahueQuadConst q * (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) := by nlinarith
    have hfactor : ‖u‖ ^ q + 2 * Real.donahueQuadConst q * (‖u‖ ^ (q - 2) * ‖v‖ ^ 2) =
        ‖u‖ ^ q * (1 + 2 * Real.donahueQuadConst q * (‖v‖ / ‖u‖) ^ 2) := by
      have hqsub : ‖u‖ ^ q = ‖u‖ ^ (q - 2) * ‖u‖ ^ 2 := by
        rw [← Real.rpow_two ‖u‖, ← Real.rpow_add hu_pos, sub_add_cancel]
      rw [hqsub, div_pow]; field_simp [hu_pos.ne']
    rw [hfactor] at hstep1
    have hbern := one_add_rpow_le_one_add_mul
      (mul_nonneg (mul_nonneg zero_le_two hKpos) (sq_nonneg (‖v‖ / ‖u‖)))
      (div_pos zero_lt_two hq_pos) (div_le_one hq_pos |>.mpr hq2)
    have hroot : (‖u + v‖ ^ q) ^ (2 / q) ≤
        (‖u‖ ^ q * (1 + 2 * Real.donahueQuadConst q * (‖v‖ / ‖u‖) ^ 2)) ^ (2 / q) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) hstep1 (by positivity)
    rw [← Real.rpow_mul (norm_nonneg _), show q * (2 / q) = 2 by field_simp [hq_pos.ne'],
      Real.rpow_two, Real.mul_rpow (Real.rpow_nonneg hu_pos.le q) (by positivity),
      ← Real.rpow_mul hu_pos.le, show q * (2 / q) = 2 by field_simp [hq_pos.ne'],
      Real.rpow_two] at hroot
    calc ‖u + v‖ ^ 2
        ≤ ‖u‖ ^ 2 * (1 + 2 * Real.donahueQuadConst q * (‖v‖ / ‖u‖) ^ 2) ^ (2 / q) := hroot
      _ ≤ ‖u‖ ^ 2 * (1 + (2 / q) * (2 * Real.donahueQuadConst q * (‖v‖ / ‖u‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbern (sq_nonneg _)
      _ = ‖u‖ ^ 2 + (4 * Real.donahueQuadConst q / q) * ‖v‖ ^ 2 := by
          rw [div_pow]; field_simp [hu_pos.ne']; ring

end LpIncrement
end MeasureTheory.Lp

/-! ### 3. Donahue–Gurvits–Darken–Sontag $L^p$ Convex-Hull Approximation Rates -/

namespace MeasureTheory

/-- Optimal polynomial decay exponent in the Donahue–Gurvits–Darken–Sontag $L^p$ convex-hull
approximation theorem: `1 - p⁻¹` (`= 1 / q` where `1 / p + 1 / q = 1`) for `1 < p ≤ 2`, and
`1 / 2` for `2 ≤ p`. -/
def donahueExponent (p : ℝ) : ℝ := if p ≤ 2 then 1 - p⁻¹ else 1 / 2

/-- Unfolding lemma for `MeasureTheory.donahueExponent`. -/
theorem donahueExponent_def (p : ℝ) :
    donahueExponent p = if p ≤ 2 then 1 - p⁻¹ else 1 / 2 := rfl

/-- For `p ≤ 2`, `donahueExponent p = 1 - p⁻¹`. -/
@[simp] theorem donahueExponent_of_le_two {p : ℝ} (hp : p ≤ 2) :
    donahueExponent p = 1 - p⁻¹ := by dsimp [donahueExponent]; split_ifs <;> linarith

/-- For `2 ≤ p`, `donahueExponent p = 1 / 2`. -/
@[simp] theorem donahueExponent_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    donahueExponent p = 1 / 2 := by
  rw [donahueExponent_def]
  split_ifs with h
  · obtain rfl : p = 2 := le_antisymm h hp
    norm_num
  · rfl

/-- For `1 < p`, `0 < donahueExponent p`. -/
theorem donahueExponent_pos {p : ℝ} (hp : 1 < p) : 0 < donahueExponent p := by
  rw [donahueExponent_def]
  split_ifs
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  · norm_num

/-- Explicit $p$-dependent constant in the Donahue–Gurvits–Darken–Sontag $L^p$ convex-hull rate:
`13 ^ p⁻¹` for `1 < p ≤ 2` and `Real.sqrt (4 * Real.donahueQuadConst p / p)` for `2 < p`. -/
def donahueConst (p : ℝ) : ℝ :=
  if p ≤ 2 then (13 : ℝ) ^ p⁻¹ else Real.sqrt (4 * Real.donahueQuadConst p / p)

/-- Unfolding lemma for `MeasureTheory.donahueConst`. -/
theorem donahueConst_def (p : ℝ) :
    donahueConst p =
      if p ≤ 2 then (13 : ℝ) ^ p⁻¹ else Real.sqrt (4 * Real.donahueQuadConst p / p) := rfl

/-- For `p ≤ 2`, `donahueConst p = 13 ^ p⁻¹`. -/
@[simp] theorem donahueConst_of_le_two {p : ℝ} (hp : p ≤ 2) :
    donahueConst p = (13 : ℝ) ^ p⁻¹ := by dsimp [donahueConst]; split_ifs <;> linarith

/-- For `2 < p`, `donahueConst p = Real.sqrt (4 * Real.donahueQuadConst p / p)`. -/
@[simp] theorem donahueConst_of_two_lt {p : ℝ} (hp : 2 < p) :
    donahueConst p = Real.sqrt (4 * Real.donahueQuadConst p / p) := by
  dsimp [donahueConst]; split_ifs <;> linarith

/-- For `1 < p`, `1 ≤ donahueConst p`. -/
theorem one_le_donahueConst {p : ℝ} (hp : 1 < p) : 1 ≤ donahueConst p := by
  rw [donahueConst_def]
  split_ifs with h
  · exact Real.one_le_rpow (by norm_num) (inv_nonneg.mpr (by linarith))
  · have hp2 : 2 ≤ p := le_of_not_ge h
    have hK8 : 8 ≤ 4 * Real.donahueQuadConst p / p := by
      have hK := Real.two_mul_le_donahueQuadConst (by linarith : 1 ≤ p)
      rw [le_div_iff₀ (by linarith)]; linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (4 * Real.donahueQuadConst p / p) := Real.sqrt_le_sqrt (by linarith)

/-- For `1 < p`, `0 < donahueConst p`. -/
theorem donahueConst_pos {p : ℝ} (hp : 1 < p) : 0 < donahueConst p :=
  zero_lt_one.trans_le (one_le_donahueConst hp)

section ConvexHullRates
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

private lemma exists_le_of_weighted_sum_le {ι : Type*} [Fintype ι] {w c : ι → ℝ} {M : ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hsum : ∑ i, w i * c i ≤ M) : ∃ i, c i ≤ M := by
  by_contra h; push Not at h
  have hpos : ∃ i₀, 0 < w i₀ := by
    by_contra h0; push Not at h0
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (hw₀ i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos
  have hlt := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).le (hw₀ i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
  linarith [show ∑ i, w i * M = M by rw [← Finset.sum_mul, hw₁, one_mul]]

private lemma exists_mem_integral_nonpos_of_mem_convexHull [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {A : Set (Lp ℝ p μ)} {h : Lp ℝ p μ} (hh : h ∈ convexHull ℝ A)
    (u : Lp ℝ p μ) :
    ∃ g ∈ A, ∫ x, (|u x| ^ (p.toReal - 2) * u x) * (g - h) x ∂μ ≤ 0 := by
  classical
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := (mem_convexHull_iff_exists_fintype).mp hh
  have hzero : (∑ i : ι, w i • (z i - h) : Lp ℝ p μ) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul, hsum, sub_self]
  have hzero_ae : ∀ᵐ x ∂μ, ∑ i : ι, w i * (z i - h) x = 0 := by
    have hsmul : ∀ i : ι, (w i • (z i - h) : Lp ℝ p μ) =ᵐ[μ] fun x ↦ w i * (z i - h) x :=
      fun i ↦ Lp.coeFn_smul (w i) (z i - h)
    have hsum_ae : ⇑(∑ i : ι, w i • (z i - h) : Lp ℝ p μ) =ᵐ[μ]
        fun x ↦ ∑ i : ι, (w i • (z i - h) : Lp ℝ p μ) x := Lp.coeFn_fun_finsetSum Finset.univ _
    have hcomb : (fun x ↦ ∑ i : ι, (w i • (z i - h) : Lp ℝ p μ) x) =ᵐ[μ]
        fun x ↦ ∑ i : ι, w i * (z i - h) x := by
      filter_upwards [eventually_all.mpr hsmul] with x hx
      exact Finset.sum_congr rfl fun i _ ↦ hx i
    have hz0 : ⇑(0 : Lp ℝ p μ) =ᵐ[μ] 0 := Lp.coeFn_zero ℝ p μ
    filter_upwards [hsum_ae, hcomb, hz0] with x hx1 hx2 hx3
    rw [← hx2, ← hx1, hzero, hx3, Pi.zero_apply]
  have hint : ∀ i : ι, Integrable (fun x ↦ w i * ((|u x| ^ (p.toReal - 2) * u x) *
      (z i - h) x)) μ :=
    fun i ↦ (Lp.integrable_abs_rpow_sub_two_mul hp hp_top u (z i - h)).const_mul (w i)
  have hweighted : ∑ i : ι, w i * ∫ x, (|u x| ^ (p.toReal - 2) * u x) * (z i - h) x ∂μ = 0 := by
    calc ∑ i : ι, w i * ∫ x, (|u x| ^ (p.toReal - 2) * u x) * (z i - h) x ∂μ
        = ∑ i : ι, ∫ x, w i * ((|u x| ^ (p.toReal - 2) * u x) * (z i - h) x) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
      _ = ∫ x, ∑ i : ι, w i * ((|u x| ^ (p.toReal - 2) * u x) * (z i - h) x) ∂μ :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
      _ = ∫ x, (0 : ℝ) ∂μ := integral_congr_ae (by
          filter_upwards [hzero_ae] with x hx
          calc ∑ i : ι, w i * ((|u x| ^ (p.toReal - 2) * u x) * (z i - h) x)
              = (|u x| ^ (p.toReal - 2) * u x) * ∑ i : ι, w i * (z i - h) x := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 0 := by rw [hx, mul_zero])
      _ = 0 := by simp
  obtain ⟨i₀, hi₀⟩ := exists_le_of_weighted_sum_le hw₀ hw₁ hweighted.le
  exact ⟨z i₀, hz i₀, hi₀⟩

private lemma nonneg_bound_of_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {B : ℝ} {f : E} (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ convexHull ℝ A) :
    0 ≤ B := by
  have hne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hf
  obtain ⟨g₀, hg₀⟩ := hne
  exact (norm_nonneg (g₀ - f)).trans (hB g₀ hg₀)

private lemma exists_seq_avg_step_bound [Fact (1 ≤ p)] {A : Set (Lp ℝ p μ)} {f : Lp ℝ p μ}
    {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hstep : ∀ u : Lp ℝ p μ, ∃ a ∈ A, ‖u + (a - f)‖ ^ r ≤ ‖u‖ ^ r + c) :
    ∃ g : ℕ → Lp ℝ p μ, (∀ i, g i ∈ A) ∧ ∀ {m : ℕ}, 0 < m →
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, g i - f‖ ≤ c ^ r⁻¹ * (m : ℝ) ^ (r⁻¹ - 1) := by
  classical
  let stepAtom : Lp ℝ p μ → Lp ℝ p μ := fun u ↦ Classical.choose (hstep u)
  have hmem : ∀ u, stepAtom u ∈ A := fun u ↦ (Classical.choose_spec (hstep u)).1
  have hbd : ∀ u, ‖u + (stepAtom u - f)‖ ^ r ≤ ‖u‖ ^ r + c :=
    fun u ↦ (Classical.choose_spec (hstep u)).2
  let S : ℕ → Lp ℝ p μ := Nat.rec 0 fun _ s ↦ s + (stepAtom s - f)
  let g : ℕ → Lp ℝ p μ := fun k ↦ stepAtom (S k)
  have hS_sum : ∀ k : ℕ, S k = ∑ i : Fin k, (g i - f) := fun k ↦ by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, g]
      change S k + (stepAtom (S k) - f) =
        (∑ i : Fin k, (stepAtom (S ↑i) - f)) + (stepAtom (S k) - f)
      rw [ih]
  have hS_bd : ∀ k : ℕ, ‖S k‖ ^ r ≤ (k : ℝ) * c := fun k ↦ by
    induction k with
    | zero => simp [S, Real.zero_rpow hr.ne']
    | succ k ih =>
      have hst := hbd (S k)
      push_cast
      change ‖S k + (stepAtom (S k) - f)‖ ^ r ≤ ((k : ℝ) + 1) * c
      linarith
  refine ⟨g, fun i ↦ hmem (S i), fun {m} hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : (m : ℝ)⁻¹ • ∑ i : Fin m, g i - f = (m : ℝ)⁻¹ • S m := by
    rw [hS_sum m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ m f, smul_sub, ← mul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
  have hSm : ‖S m‖ ≤ c ^ r⁻¹ * (m : ℝ) ^ r⁻¹ := by
    calc ‖S m‖ = (‖S m‖ ^ r) ^ r⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hr.ne').symm
      _ ≤ ((m : ℝ) * c) ^ r⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hS_bd m) (by positivity)
      _ = c ^ r⁻¹ * (m : ℝ) ^ r⁻¹ := by rw [Real.mul_rpow hm_pos.le hc]; ring
  calc (m : ℝ)⁻¹ * ‖S m‖
      ≤ (m : ℝ)⁻¹ * (c ^ r⁻¹ * (m : ℝ) ^ r⁻¹) := by gcongr
    _ = c ^ r⁻¹ * ((m : ℝ) ^ r⁻¹ * (m : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
    _ = c ^ r⁻¹ * (m : ℝ) ^ (r⁻¹ - 1) := by
          rw [← Real.rpow_add hm_pos]; congr 1

/-- **Donahue–Gurvits–Darken–Sontag `L^p` convex-hull approximation theorem** (exact single-sequence
form on `convexHull ℝ A`): if `1 < p < ∞`, `∀ g ∈ A, ‖g - f‖ ≤ B`, and `f ∈ convexHull ℝ A`,
then there is a sequence `g : ℕ → Lp ℝ p μ` in `A` whose uniform `m`-term averages satisfy
`‖m⁻¹ • ∑ i : Fin m, g i - f‖ ≤ donahueConst p.toReal * B * m ^ (-donahueExponent p.toReal)`. -/
theorem exists_seq_avg_dist_le_of_mem_convexHull_Lp [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {A : Set (Lp ℝ p μ)} {B : ℝ} {f : Lp ℝ p μ} (hB : ∀ g ∈ A, ‖g - f‖ ≤ B)
    (hf : f ∈ convexHull ℝ A) :
    ∃ g : ℕ → Lp ℝ p μ, (∀ i, g i ∈ A) ∧ ∀ {m : ℕ}, 0 < m →
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, g i - f‖ ≤
        donahueConst p.toReal * B * (m : ℝ) ^ (-donahueExponent p.toReal) := by
  have hB0 : 0 ≤ B := nonneg_bound_of_mem_convexHull hB hf
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  by_cases hp2 : p ≤ 2
  · have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
    have hstep : ∀ u : Lp ℝ p μ, ∃ a ∈ A,
        ‖u + (a - f)‖ ^ p.toReal ≤ ‖u‖ ^ p.toReal + 13 * B ^ p.toReal := fun u ↦ by
      obtain ⟨a, haA, hpair⟩ := exists_mem_integral_nonpos_of_mem_convexHull hp hp_top hf u
      have hinc := Lp.norm_add_rpow_le_of_le_two hp hp2 u (a - f)
      have hlin : p.toReal * ∫ x, (|u x| ^ (p.toReal - 2) * u x) * (a - f) x ∂μ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hpair
      have hnormB : ‖a - f‖ ^ p.toReal ≤ B ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) (hB a haA) (by linarith)
      exact ⟨a, haA, by nlinarith⟩
    obtain ⟨g, hgA, hbd⟩ := exists_seq_avg_step_bound (by linarith) (by positivity) hstep
    refine ⟨g, hgA, fun {m} hm ↦ (hbd hm).trans_eq ?_⟩
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_rpow_inv hB0 (by linarith),
      donahueConst_of_le_two hq2, donahueExponent_of_le_two hq2, neg_sub]
  · have hp2' : 2 ≤ p := le_of_not_ge hp2
    have hq2 : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top (lt_of_not_ge hp2)
    set C2 : ℝ := 4 * Real.donahueQuadConst p.toReal / p.toReal
    have hC2 : 0 ≤ C2 := div_nonneg
      (mul_nonneg (by norm_num) (Real.donahueQuadConst_pos (by linarith)).le) (by linarith)
    have hstep : ∀ u : Lp ℝ p μ, ∃ a ∈ A, ‖u + (a - f)‖ ^ 2 ≤ ‖u‖ ^ 2 + C2 * B ^ 2 := fun u ↦ by
      obtain ⟨a, haA, hpair⟩ := exists_mem_integral_nonpos_of_mem_convexHull hp hp_top hf u
      have hinc := Lp.norm_add_sq_le_of_two_le hp2' hp_top hpair
      have hsq : ‖a - f‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB a haA) 2
      exact ⟨a, haA, hinc.trans (by gcongr)⟩
    obtain ⟨g, hgA, hbd⟩ := exists_seq_avg_step_bound (r := 2) (c := C2 * B ^ 2)
      (by norm_num) (by positivity) (fun u ↦ by simpa only [Real.rpow_two] using hstep u)
    refine ⟨g, hgA, fun {m} hm ↦ (hbd hm).trans_eq ?_⟩
    simp only [donahueConst_of_two_lt hq2, donahueExponent_of_two_le hq2.le, Real.sqrt_eq_rpow]
    rw [one_div, Real.mul_rpow hC2 (sq_nonneg B), ← Real.rpow_natCast B 2, Nat.cast_ofNat,
      Real.rpow_rpow_inv hB0 (by norm_num)]
    congr 1; norm_num

/-- **Donahue–Gurvits–Darken–Sontag theorem on `convexHull ℝ A` for `1 < p ≤ 2`**: with
conjugate exponent `q` satisfying `1 / p.toReal + 1 / q = 1`, uniform averages of a single greedy
sequence achieve `donahueConst p.toReal * B * m ^ (-(1 / q))`. -/
theorem exists_seq_avg_dist_le_of_mem_convexHull_Lp_of_le_two [Fact (1 ≤ p)] (hp : 1 < p)
    (hp2 : p ≤ 2) {q : ℝ} (hq : 1 / p.toReal + 1 / q = 1) {A : Set (Lp ℝ p μ)} {B : ℝ}
    {f : Lp ℝ p μ} (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ convexHull ℝ A) :
    ∃ g : ℕ → Lp ℝ p μ, (∀ i, g i ∈ A) ∧ ∀ {m : ℕ}, 0 < m →
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, g i - f‖ ≤ donahueConst p.toReal * B * (m : ℝ) ^ (-(1 / q)) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hp2r : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have hexp : donahueExponent p.toReal = 1 / q := by
    rw [donahueExponent_of_le_two hp2r, one_div]; linarith [one_div p.toReal, one_div q, hq]
  simpa only [hexp] using exists_seq_avg_dist_le_of_mem_convexHull_Lp hp hp_top hB hf

/-- **Donahue–Gurvits–Darken–Sontag theorem on `convexHull ℝ A` for `2 ≤ p < ∞`**: uniform averages
of a single greedy sequence achieve `donahueConst p.toReal * B * m ^ (-(1 / 2 : ℝ))`. -/
theorem exists_seq_avg_dist_le_of_mem_convexHull_Lp_of_two_le [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (hp_top : p ≠ ∞) {A : Set (Lp ℝ p μ)} {B : ℝ} {f : Lp ℝ p μ} (hB : ∀ g ∈ A, ‖g - f‖ ≤ B)
    (hf : f ∈ convexHull ℝ A) :
    ∃ g : ℕ → Lp ℝ p μ, (∀ i, g i ∈ A) ∧ ∀ {m : ℕ}, 0 < m →
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, g i - f‖ ≤
        donahueConst p.toReal * B * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hp2r : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  simpa only [donahueExponent_of_two_le hp2r] using
    exists_seq_avg_dist_le_of_mem_convexHull_Lp hp1 hp_top hB hf

/-- **Donahue–Gurvits–Darken–Sontag rate on `closure (convexHull ℝ A)`** (additive-slack uniform
average form): for every `m ≥ 1` and `ε > 0`, there exist `g : Fin m → Lp ℝ p μ` in `A` such that
`‖m⁻¹ • ∑ i, g i - f‖ ≤ donahueConst p.toReal * B * m ^ (-donahueExponent p.toReal) + ε`. -/
theorem exists_avg_dist_le_add_of_mem_closure_convexHull_Lp [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {A : Set (Lp ℝ p μ)} {B : ℝ} {f : Lp ℝ p μ} {m : ℕ} {ε : ℝ}
    (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ closure (convexHull ℝ A)) (hm : 0 < m)
    (hε : 0 < ε) :
    ∃ g : Fin m → Lp ℝ p μ, (∀ i, g i ∈ A) ∧
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, g i - f‖ ≤
        donahueConst p.toReal * B * (m : ℝ) ^ (-donahueExponent p.toReal) + ε := by
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set K : ℝ := donahueConst p.toReal * (m : ℝ) ^ (-donahueExponent p.toReal)
  have hK : 0 < K := mul_pos (donahueConst_pos hq1) (Real.rpow_pos_of_pos hm_pos _)
  set δ : ℝ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨h, hh_mem, hdist⟩ := Metric.mem_closure_iff.mp hf δ hδ
  rw [dist_eq_norm] at hdist
  have hBh : ∀ g ∈ A, ‖g - h‖ ≤ B + δ := fun g hgA ↦ by
    have htri := norm_sub_le_norm_sub_add_norm_sub g f h
    linarith [hB g hgA]
  obtain ⟨seq, hseqA, hseq_bd⟩ := exists_seq_avg_dist_le_of_mem_convexHull_Lp hp hp_top hBh hh_mem
  refine ⟨fun i ↦ seq i, fun i ↦ hseqA i, ?_⟩
  have h1 := hseq_bd hm
  have htri : ‖(m : ℝ)⁻¹ • ∑ i : Fin m, seq i - f‖ ≤
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, seq i - h‖ + ‖h - f‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ h f
  have hKδ : K * δ + δ = ε := by
    simp only [δ]
    field_simp [show K + 1 ≠ 0 by linarith]
  have h2 : donahueConst p.toReal * (B + δ) * (m : ℝ) ^ (-donahueExponent p.toReal) + δ =
      donahueConst p.toReal * B * (m : ℝ) ^ (-donahueExponent p.toReal) + ε := by
    rw [← hKδ]; simp only [K]; ring
  linarith [norm_sub_rev f h ▸ hdist.le]

/-- **Donahue–Gurvits–Darken–Sontag convex-hull approximation theorem** (multiplicative `(B + ε)`
convex-combination form on `closure (convexHull ℝ A)`): for every `m ≥ 1` and `ε > 0`, there exist
nonnegative weights `w : Fin m → ℝ` summing to `1` and elements `g : Fin m → Lp ℝ p μ` in `A`
such that
`‖(∑ i, w i • g i) - f‖ ≤ (B + ε) * donahueConst p.toReal * m ^ (-donahueExponent p.toReal)`. -/
theorem exists_convexComb_dist_le_of_mem_closure_convexHull_Lp [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {A : Set (Lp ℝ p μ)} {B : ℝ} {f : Lp ℝ p μ}
    (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ closure (convexHull ℝ A)) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Fin m → ℝ) (g : Fin m → Lp ℝ p μ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, g i ∈ A) ∧
        ‖(∑ i, w i • g i) - f‖ ≤
          (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-donahueExponent p.toReal) := by
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε' : 0 < ε * donahueConst p.toReal * (m : ℝ) ^ (-donahueExponent p.toReal) :=
    mul_pos (mul_pos hε (donahueConst_pos hq1)) (Real.rpow_pos_of_pos hm_pos _)
  obtain ⟨g, hgA, hbd⟩ := exists_avg_dist_le_add_of_mem_closure_convexHull_Lp hp hp_top hB hf hm hε'
  refine ⟨fun _ ↦ (m : ℝ)⁻¹, g, fun _ ↦ inv_nonneg.mpr hm_pos.le, ?_, hgA, ?_⟩
  · simp [hm_pos.ne']
  · rw [← Finset.smul_sum]
    exact hbd.trans_eq (by ring)

/-- **Donahue–Gurvits–Darken–Sontag sequence theorem** on `closure (convexHull ℝ A)`: for each
`ε > 0`, there exists a sequence of `m`-term convex combinations in `A` achieving the unified rate
`(B + ε) * donahueConst p.toReal * m ^ (-donahueExponent p.toReal)` for all `m ≥ 1`. -/
theorem exists_seq_convexComb_dist_le_of_mem_closure_convexHull_Lp [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {A : Set (Lp ℝ p μ)} {B : ℝ} {f : Lp ℝ p μ}
    (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ closure (convexHull ℝ A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : (m : ℕ) → Fin m → ℝ) (g : (m : ℕ) → Fin m → Lp ℝ p μ), ∀ m, 0 < m →
      (∀ i, 0 ≤ w m i) ∧ ∑ i, w m i = 1 ∧ (∀ i, g m i ∈ A) ∧
        ‖(∑ i, w m i • g m i) - f‖ ≤
          (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-donahueExponent p.toReal) := by
  classical
  have hex : ∀ m : ℕ, 0 < m → ∃ (w : Fin m → ℝ) (g : Fin m → Lp ℝ p μ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, g i ∈ A) ∧
        ‖(∑ i, w i • g i) - f‖ ≤
          (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-donahueExponent p.toReal) :=
    fun m hm ↦ exists_convexComb_dist_le_of_mem_closure_convexHull_Lp hp hp_top hB hf hm hε
  refine ⟨fun m ↦ if hm : 0 < m then Classical.choose (hex m hm) else fun _ ↦ 0,
    fun m ↦ if hm : 0 < m then Classical.choose (Classical.choose_spec (hex m hm)) else fun _ ↦ f,
    fun m hm ↦ ?_⟩
  simpa only [hm, ↓reduceDIte] using Classical.choose_spec (Classical.choose_spec (hex m hm))

/-- **Donahue–Gurvits–Darken–Sontag theorem on `closure (convexHull ℝ A)` for `1 < p ≤ 2`** with
explicit Hölder conjugate `q` (`1 / p.toReal + 1 / q = 1`). -/
theorem exists_convexComb_dist_le_of_mem_closure_convexHull_Lp_of_le_two [Fact (1 ≤ p)] (hp : 1 < p)
    (hp2 : p ≤ 2) {q : ℝ} (hq : 1 / p.toReal + 1 / q = 1) {A : Set (Lp ℝ p μ)} {B : ℝ}
    {f : Lp ℝ p μ} (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ closure (convexHull ℝ A)) {m : ℕ}
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Fin m → ℝ) (g : Fin m → Lp ℝ p μ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, g i ∈ A) ∧
        ‖(∑ i, w i • g i) - f‖ ≤ (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-(1 / q)) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hp2r : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have hexp : donahueExponent p.toReal = 1 / q := by
    rw [donahueExponent_of_le_two hp2r, one_div]; linarith [one_div p.toReal, one_div q, hq]
  simpa only [hexp] using
    exists_convexComb_dist_le_of_mem_closure_convexHull_Lp hp hp_top hB hf hm hε

/-- **Donahue–Gurvits–Darken–Sontag theorem on `closure (convexHull ℝ A)` for `2 ≤ p < ∞`**: rate
`(B + ε) * donahueConst p.toReal * m ^ (-(1 / 2 : ℝ))`. -/
theorem exists_convexComb_dist_le_of_mem_closure_convexHull_Lp_of_two_le [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (hp_top : p ≠ ∞) {A : Set (Lp ℝ p μ)} {B : ℝ} {f : Lp ℝ p μ}
    (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ closure (convexHull ℝ A)) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Fin m → ℝ) (g : Fin m → Lp ℝ p μ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, g i ∈ A) ∧
        ‖(∑ i, w i • g i) - f‖ ≤
          (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hp2r : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  simpa only [donahueExponent_of_two_le hp2r] using
    exists_convexComb_dist_le_of_mem_closure_convexHull_Lp hp1 hp_top hB hf hm hε

/-- **Piecewise Donahue–Gurvits–Darken–Sontag sequence theorem** in `L^p(\mu)`: for `1 < p < ∞`,
`1 / p + 1 / q = 1`, `f ∈ closure (convexHull ℝ A)`, `∀ g ∈ A, ‖g - f‖ ≤ B`, and `ε > 0`, there
is a sequence `(u_m)_m` of `m`-term convex combinations of `A` satisfying the piecewise
`m ^ (-(1 / q))` (`1 < p < 2`) and `m ^ (-(1 / 2 : ℝ))` (`2 ≤ p < ∞`) rate for all `m ≥ 1`. -/
theorem exists_seq_convexComb_dist_le_of_mem_closure_convexHull_Lp_pieces [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {q : ℝ} (hq : 1 / p.toReal + 1 / q = 1) {A : Set (Lp ℝ p μ)}
    {B : ℝ} {f : Lp ℝ p μ} (hB : ∀ g ∈ A, ‖g - f‖ ≤ B) (hf : f ∈ closure (convexHull ℝ A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ → Lp ℝ p μ, ∀ m : ℕ, 0 < m →
      (∃ (w : Fin m → ℝ) (g : Fin m → Lp ℝ p μ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, g i ∈ A) ∧ u m = ∑ i, w i • g i) ∧
      ‖u m - f‖ ≤ if p.toReal < 2
        then (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-(1 / q))
        else (B + ε) * donahueConst p.toReal * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨w, g, hspec⟩ := exists_seq_convexComb_dist_le_of_mem_closure_convexHull_Lp
    hp hp_top hB hf hε
  refine ⟨fun m ↦ ∑ i : Fin m, w m i • g m i, fun m hm ↦ ?_⟩
  obtain ⟨hw0, hw1, hgA, hbd⟩ := hspec m hm
  refine ⟨⟨w m, g m, hw0, hw1, hgA, rfl⟩, hbd.trans_eq ?_⟩
  split_ifs with hlt
  · have hexp : donahueExponent p.toReal = 1 / q := by
      rw [donahueExponent_of_le_two hlt.le, one_div]; linarith [one_div p.toReal, one_div q, hq]
    rw [hexp]
  · rw [donahueExponent_of_two_le (le_of_not_gt hlt)]

/-- **Norm-bounded dictionary corollary**: if `∀ g ∈ A, ‖g‖ ≤ R` and
`f ∈ closure (convexHull ℝ A)`, then `‖g - f‖ ≤ 2 * R` for all `g ∈ A`, yielding the convex-hull
rate with `B = 2 * R`. -/
theorem exists_convexComb_dist_le_of_norm_le_Lp [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {A : Set (Lp ℝ p μ)} {R : ℝ} {f : Lp ℝ p μ} (hR : ∀ g ∈ A, ‖g‖ ≤ R)
    (hf : f ∈ closure (convexHull ℝ A)) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Fin m → ℝ) (g : Fin m → Lp ℝ p μ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, g i ∈ A) ∧
        ‖(∑ i, w i • g i) - f‖ ≤
          (2 * R + ε) * donahueConst p.toReal * (m : ℝ) ^ (-donahueExponent p.toReal) := by
  have hsub : closure (convexHull ℝ A) ⊆ Metric.closedBall (0 : Lp ℝ p μ) R := closure_minimal
    (convexHull_min (fun g hg ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR g hg)
      (convex_closedBall 0 R)) Metric.isClosed_closedBall
  have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hf
  have hB : ∀ g ∈ A, ‖g - f‖ ≤ 2 * R := fun g hgA ↦ (norm_sub_le g f).trans (by linarith [hR g hgA])
  exact exists_convexComb_dist_le_of_mem_closure_convexHull_Lp hp hp_top hB hf hm hε

end ConvexHullRates

end MeasureTheory
