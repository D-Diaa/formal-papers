module

public import PaperLib.Probability.JumpDirichletHeatKernel.CaloricWeakForm
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelScale

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Algebraic Pair Inequalities and Time-Ramp Combination Lemmas

Pointwise algebraic pair lower bounds for nonlocal pure-jump Dirichlet forms (De Giorgi
truncations, sub-linear powers $q \in (0, 1/2]$, negative powers $-2p$, and logarithms), the
ball-averaged exterior jump tail functional `ujsTail`, and forward/backward piecewise-linear
time-ramp combination lemmas.

## Main declarations

* `ProbabilityTheory.ujsTail`: ball-averaged exterior jump tail functional.
* `ProbabilityTheory.degiorgi_pair_lower`, `ProbabilityTheory.sublinear_power_pair_lower`,
  `ProbabilityTheory.tail_half_pair_lower`, `ProbabilityTheory.neg_power_pair_lower`,
  `ProbabilityTheory.log_pair_lower`: exact algebraic pair lower bounds.
* `ProbabilityTheory.forward_ramp_combine`, `ProbabilityTheory.backward_ramp_combine`:
  piecewise-linear time-cutoff integration combination lemmas.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Ball-averaged exterior jump tail functional
$\mathrm{Tail}(x_0, r_{\mathrm{in}}, R; w) = |B(x_0, r_{\mathrm{in}})|^{-1}
\iint_{B(x_0, r_{\mathrm{in}}) \times B(x_0, R)^c} w(y)\,J(x, y)\,dx\,dy$. -/
noncomputable def ujsTail {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r_in R : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (volume.real (Metric.ball x₀ r_in))⁻¹ *
    ∫ q in Metric.ball x₀ r_in ×ˢ (Metric.ball x₀ R)ᶜ,
      w q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)

lemma ujsTail_def {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r_in R : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    ujsTail β α ψ κ x₀ r_in R w =
      (volume.real (Metric.ball x₀ r_in))⁻¹ *
        ∫ q in Metric.ball x₀ r_in ×ˢ (Metric.ball x₀ R)ᶜ,
          w q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := rfl

/-! ### 1. Algebraic Pair Inequalities -/

section AlgebraicPairInequalities

/-- Algebraic pair lower bound for De Giorgi truncations $v(a) = (a - k)_+$. -/
lemma degiorgi_pair_lower (a b k u v : ℝ) :
    (u * max (a - k) 0 - v * max (b - k) 0) ^ 2 -
      (1 / 2 : ℝ) * (max (a - k) 0 ^ 2 + max (b - k) 0 ^ 2) * (u - v) ^ 2 ≤
    (a - b) * (u ^ 2 * max (a - k) 0 - v ^ 2 * max (b - k) 0) := by
  set va : ℝ := max (a - k) 0
  set vb : ℝ := max (b - k) 0
  have hstep : (va - vb) * (u ^ 2 * va - v ^ 2 * vb) ≤ (a - b) * (u ^ 2 * va - v ^ 2 * vb) := by
    rcases le_or_gt (a - k) 0 with ha | ha <;> rcases le_or_gt (b - k) 0 with hb | hb
    · have hva : va = 0 := max_eq_right ha
      have hvb : vb = 0 := max_eq_right hb
      simp [hva, hvb]
    · have hva : va = 0 := max_eq_right ha
      have hvb : vb = b - k := max_eq_left hb.le
      rw [hva, hvb]
      nlinarith [mul_nonneg (sq_nonneg v) hb.le]
    · have hva : va = a - k := max_eq_left ha.le
      have hvb : vb = 0 := max_eq_right hb
      rw [hva, hvb]
      nlinarith [mul_nonneg (sq_nonneg u) ha.le]
    · have hva : va = a - k := max_eq_left ha.le
      have hvb : vb = b - k := max_eq_left hb.le
      rw [hva, hvb]
      have : (a - k) - (b - k) = a - b := by ring
      rw [this]
  have hid : (va - vb) * (u ^ 2 * va - v ^ 2 * vb) =
      (u * va - v * vb) ^ 2 - va * vb * (u - v) ^ 2 := by ring
  nlinarith [sq_nonneg (va - vb), sq_nonneg (u - v)]

private lemma sublinear_base_aux {m x : ℝ} (hm : 4 ≤ m) (hx : 1 ≤ x) :
    m * (x - 1) ^ 2 ≤ x ^ m + x ^ (2 - m) - x ^ 2 - 1 := by
  let g : ℝ → ℝ := fun t ↦ t ^ m + t ^ (2 - m) - t ^ 2 - 1 - m * (t - 1) ^ 2
  let g' : ℝ → ℝ := fun t ↦ m * t ^ (m - 1) + (2 - m) * t ^ (1 - m) - 2 * t - 2 * m * (t - 1)
  let g'' : ℝ → ℝ := fun t ↦
    m * (m - 1) * t ^ (m - 2) + (2 - m) * (1 - m) * t ^ (-m) - 2 - 2 * m
  have hg_deriv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ m) (m * t ^ (m - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (2 - m)) ((2 - m) * t ^ (2 - m - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h4 : HasDerivAt (fun s : ℝ ↦ m * (s - 1) ^ 2) (m * (2 * (t - 1) ^ 1 * 1)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact ((hasDerivAt_pow 2 (t - 1)).comp t hs).const_mul m
    have hcomb := (((h1.add h2).sub h3).sub_const 1).sub h4
    convert hcomb using 1
    have hexp : 2 - m - 1 = 1 - m := by ring
    rw [hexp]; dsimp only [g']; ring
  have hg'_deriv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ m * s ^ (m - 1)) (m * ((m - 1) * t ^ (m - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul m
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 - m) * s ^ (1 - m))
        ((2 - m) * ((1 - m) * t ^ (1 - m - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul (2 - m)
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h4 : HasDerivAt (fun s : ℝ ↦ 2 * m * (s - 1)) (2 * m * 1) t :=
      ((hasDerivAt_id t).sub_const 1).const_mul (2 * m)
    have hcomb := ((h1.add h2).sub h3).sub h4
    convert hcomb using 1
    have he1 : m - 1 - 1 = m - 2 := by ring
    have he2 : 1 - m - 1 = -m := by ring
    rw [he1, he2]; dsimp only [g'']; ring
  have hg''_nn : ∀ t ∈ interior (Ici (1 : ℝ)), 0 ≤ deriv g' t := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [(hg'_deriv t ht1).deriv]
    have hp1 : 1 ≤ t ^ (m - 2) := Real.one_le_rpow ht1 (by linarith)
    have hp2 : 0 ≤ t ^ (-m) := Real.rpow_nonneg ht0.le _
    dsimp only [g'']
    have h1 : m * (m - 1) ≤ m * (m - 1) * t ^ (m - 2) :=
      le_mul_of_one_le_right (by nlinarith) hp1
    nlinarith [mul_nonneg (show 0 ≤ (2 - m) * (1 - m) by nlinarith) hp2]
  have hg'_mono : MonotoneOn g' (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      hg''_nn
  have hg'_nn : ∀ t ∈ interior (Ici (1 : ℝ)), 0 ≤ deriv g t := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := interior_subset ht
    rw [(hg_deriv t ht1).deriv]
    have hg'1 : g' 1 = 0 := by simp [g']
    linarith [hg'_mono (le_rfl : (1 : ℝ) ∈ Ici 1) ht1 ht1]
  have hg_mono : MonotoneOn g (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      hg'_nn
  have hg1 : g 1 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by linarith [hg_mono (le_rfl : (1 : ℝ) ∈ Ici 1) hx hx]
  dsimp only [g] at hgx
  linarith

private lemma sublinear_power_pair_lower_of_le {q a b u v : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    (1 / 2 : ℝ) * (u * a ^ (q / 2) - v * b ^ (q / 2)) ^ 2 -
      4 * (a ^ q + b ^ q) * (u - v) ^ 2 ≤
    q * ((a - b) * (v ^ 2 * b ^ (q - 1) - u ^ 2 * a ^ (q - 1))) := by
  have hab_nn : 0 ≤ a - b := sub_nonneg.mpr hba
  have hbase : 2 / q * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
      (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by
    let x : ℝ := (a / b) ^ (q / 2)
    let m : ℝ := 2 / q
    have hab_ge1 : 1 ≤ a / b := (one_le_div hb).mpr hba
    have hx_ge1 : 1 ≤ x := Real.one_le_rpow hab_ge1 (by positivity)
    have hm_ge4 : 4 ≤ m := by
      dsimp only [m]; rw [le_div_iff₀ hq0]; linarith
    have hxm : x ^ m = a / b := by
      dsimp only [x, m]
      rw [← Real.rpow_mul (div_nonneg ha.le hb.le),
        show q / 2 * (2 / q) = 1 by field_simp [hq0.ne'], Real.rpow_one]
    have hx2 : x ^ 2 = (a / b) ^ q := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ha.le hb.le)]
      congr 1; push_cast; ring
    have hx2m : x ^ (2 - m) = (a / b) ^ (q - 1) := by
      dsimp only [x, m]
      rw [← Real.rpow_mul (div_nonneg ha.le hb.le)]
      congr 1; field_simp [hq0.ne']
    have haux := sublinear_base_aux hm_ge4 hx_ge1
    have hrew1 : x ^ m + x ^ (2 - m) - x ^ 2 - 1 = (x ^ m - 1) * (1 - x ^ (2 - m)) := by
      have hprod : x ^ m * x ^ (2 - m) = x ^ 2 := by
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx_ge1), show m + (2 - m) = (2 : ℝ) by ring,
          Real.rpow_two]
      linarith
    rw [hrew1, hxm, hx2m] at haux
    have hmul := mul_le_mul_of_nonneg_right haux (Real.rpow_nonneg hb.le q)
    have hL : m * (x - 1) ^ 2 * b ^ q = 2 / q * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
      have hbq : b ^ q = (b ^ (q / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
      have hxb : x * b ^ (q / 2) = a ^ (q / 2) := by
        dsimp only [x]
        rw [Real.div_rpow ha.le hb.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne']
      calc m * (x - 1) ^ 2 * b ^ q
          = 2 / q * ((x - 1) * b ^ (q / 2)) ^ 2 := by rw [hbq]; dsimp only [m]; ring
        _ = 2 / q * (x * b ^ (q / 2) - b ^ (q / 2)) ^ 2 := by ring
        _ = 2 / q * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by rw [hxb]
    have hR : (a / b - 1) * (1 - (a / b) ^ (q - 1)) * b ^ q =
        (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by
      have hbq : b ^ q = b * b ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by ring]
        rw [Real.rpow_add hb, Real.rpow_one]
      have hrp : (a / b) ^ (q - 1) * b ^ (q - 1) = a ^ (q - 1) := by
        rw [Real.div_rpow ha.le hb.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne']
      calc (a / b - 1) * (1 - (a / b) ^ (q - 1)) * b ^ q
          = ((a / b - 1) * b) * ((1 - (a / b) ^ (q - 1)) * b ^ (q - 1)) := by rw [hbq]; ring
        _ = (a - b) * (b ^ (q - 1) - (a / b) ^ (q - 1) * b ^ (q - 1)) := by
            rw [sub_mul (a / b) 1 b, div_mul_cancel₀ _ hb.ne', one_mul,
              sub_mul 1 ((a / b) ^ (q - 1)) (b ^ (q - 1)), one_mul]
        _ = (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by rw [hrp]
    rwa [hL, hR] at hmul
  have hslope : (a - b) ^ 2 * a ^ (q - 2) ≤ 2 * (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by
    let t : ℝ := b / a
    have ht0 : 0 < t := div_pos hb ha
    have ht1 : t ≤ 1 := (div_le_one ha).mpr hba
    have htr : (1 - t) / 2 ≤ t ^ (q - 1) - 1 := by
      have h1 : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (q - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      let s : ℝ := Real.sqrt t
      have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
      have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ht1
      have hs2 : s ^ 2 = t := Real.sq_sqrt ht0.le
      have hsinv : t ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
        rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      have h2 : (1 - t) / 2 ≤ s⁻¹ - 1 := by
        rw [← hs2, le_sub_iff_add_le]
        have : (1 - s ^ 2) / 2 + 1 = (3 - s ^ 2) / 2 := by ring
        rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hmul_s : s * (3 - s ^ 2) ≤ 2 := by nlinarith [sq_nonneg (1 - s)]
        have := mul_le_mul_of_nonneg_left hmul_s (inv_nonneg.mpr hs0.le)
        rw [← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul] at this
        linarith
      linarith
    have hfac : 0 ≤ 2 * (a - b) * a ^ (q - 1) :=
      mul_nonneg (mul_nonneg zero_le_two hab_nn) (Real.rpow_nonneg ha.le _)
    have hmul := mul_le_mul_of_nonneg_right htr hfac
    have hL : (1 - t) / 2 * (2 * (a - b) * a ^ (q - 1)) = (a - b) ^ 2 * a ^ (q - 2) := by
      have ha1 : a ^ (q - 1) = a * a ^ (q - 2) := by
        conv_lhs => rw [show q - 1 = 1 + (q - 2) by ring]
        rw [Real.rpow_add ha, Real.rpow_one]
      have ht_eq : (1 - t) * a = a - b := by
        dsimp only [t]; rw [sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
      calc (1 - t) / 2 * (2 * (a - b) * a ^ (q - 1))
          = ((1 - t) * a) * (a - b) * a ^ (q - 2) := by rw [ha1]; ring
        _ = (a - b) ^ 2 * a ^ (q - 2) := by rw [ht_eq]; ring
    have hR : (t ^ (q - 1) - 1) * (2 * (a - b) * a ^ (q - 1)) =
        2 * (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by
      have hta : t ^ (q - 1) * a ^ (q - 1) = b ^ (q - 1) := by
        dsimp only [t]
        rw [Real.div_rpow hb.le ha.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']
      calc (t ^ (q - 1) - 1) * (2 * (a - b) * a ^ (q - 1))
          = 2 * (a - b) * (t ^ (q - 1) * a ^ (q - 1) - a ^ (q - 1)) := by ring
        _ = 2 * (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by rw [hta]
    rwa [hL, hR] at hmul
  have hsplit : (a - b) * (v ^ 2 * b ^ (q - 1) - u ^ 2 * a ^ (q - 1)) =
      v ^ 2 * (a - b) * (b ^ (q - 1) - a ^ (q - 1)) +
      2 * v * (v - u) * (a - b) * a ^ (q - 1) -
      (u - v) ^ 2 * (a - b) * a ^ (q - 1) := by ring
  have hamgm : -((1 / 4 : ℝ) * v ^ 2 * (a - b) ^ 2 * a ^ (q - 2) +
      4 * (u - v) ^ 2 * a ^ q) ≤ 2 * v * (v - u) * (a - b) * a ^ (q - 1) := by
    have hsq := sq_nonneg ((1 / 2 : ℝ) * v * (a - b) * a ^ (q / 2 - 1) +
      2 * (v - u) * a ^ (q / 2))
    have ha_p1 : (a ^ (q / 2 - 1)) ^ 2 = a ^ (q - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have ha_p2 : (a ^ (q / 2)) ^ 2 = a ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have ha_p3 : a ^ (q / 2 - 1) * a ^ (q / 2) = a ^ (q - 1) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have hexp : ((1 / 2 : ℝ) * v * (a - b) * a ^ (q / 2 - 1) + 2 * (v - u) * a ^ (q / 2)) ^ 2 =
        (1 / 4 : ℝ) * v ^ 2 * (a - b) ^ 2 * (a ^ (q / 2 - 1)) ^ 2 +
        4 * (u - v) ^ 2 * (a ^ (q / 2)) ^ 2 +
        2 * v * (v - u) * (a - b) * (a ^ (q / 2 - 1) * a ^ (q / 2)) := by ring
    rw [hexp, ha_p1, ha_p2, ha_p3] at hsq
    linarith
  have hlast : (u - v) ^ 2 * (a - b) * a ^ (q - 1) ≤ (u - v) ^ 2 * a ^ q := by
    have haq : a * a ^ (q - 1) = a ^ q := by
      conv_rhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add ha, Real.rpow_one]
    calc (u - v) ^ 2 * (a - b) * a ^ (q - 1)
        ≤ (u - v) ^ 2 * a * a ^ (q - 1) := by
          gcongr; linarith
      _ = (u - v) ^ 2 * (a * a ^ (q - 1)) := by ring
      _ = (u - v) ^ 2 * a ^ q := by rw [haq]
  have hmid : (1 / 2 : ℝ) * v ^ 2 * (a - b) * (b ^ (q - 1) - a ^ (q - 1)) -
      5 * a ^ q * (u - v) ^ 2 ≤ (a - b) * (v ^ 2 * b ^ (q - 1) - u ^ 2 * a ^ (q - 1)) := by
    have h1 : (1 / 4 : ℝ) * v ^ 2 * (a - b) ^ 2 * a ^ (q - 2) ≤
        (1 / 2 : ℝ) * v ^ 2 * (a - b) * (b ^ (q - 1) - a ^ (q - 1)) := by
      have := mul_le_mul_of_nonneg_left hslope (by positivity : 0 ≤ (1 / 4 : ℝ) * v ^ 2)
      linarith
    linarith
  have hmid_q : v ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 - 5 * q * a ^ q * (u - v) ^ 2 ≤
      q * ((a - b) * (v ^ 2 * b ^ (q - 1) - u ^ 2 * a ^ (q - 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hmid hq0.le
    have hbase_v := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ q / 2 * v ^ 2)
    have hcancel : q / 2 * v ^ 2 * (2 / q * (a ^ (q / 2) - b ^ (q / 2)) ^ 2) =
        v ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by field_simp [hq0.ne']
    rw [hcancel] at hbase_v
    linarith
  have htri : (1 / 2 : ℝ) * (u * a ^ (q / 2) - v * b ^ (q / 2)) ^ 2 - a ^ q * (u - v) ^ 2 ≤
      v ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
    have ha_p2 : (a ^ (q / 2)) ^ 2 = a ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have hsq := sq_nonneg ((u - v) * a ^ (q / 2) - v * (a ^ (q / 2) - b ^ (q / 2)))
    have hrew : (u * a ^ (q / 2) - v * b ^ (q / 2)) ^ 2 +
        ((u - v) * a ^ (q / 2) - v * (a ^ (q / 2) - b ^ (q / 2))) ^ 2 =
        2 * (u - v) ^ 2 * (a ^ (q / 2)) ^ 2 + 2 * v ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
      ring
    rw [ha_p2] at hrew
    linarith
  have haq_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha.le q
  have hbq_nn : 0 ≤ b ^ q := Real.rpow_nonneg hb.le q
  have h1 : 0 ≤ a ^ q * (u - v) ^ 2 := mul_nonneg haq_nn (sq_nonneg (u - v))
  have h2 : 0 ≤ b ^ q * (u - v) ^ 2 := mul_nonneg hbq_nn (sq_nonneg (u - v))
  have h3 : 5 * q * a ^ q * (u - v) ^ 2 ≤ 3 * a ^ q * (u - v) ^ 2 := by nlinarith
  linarith

/-- Algebraic pair lower bound for sub-linear powers $q \in (0, 1/2]$. -/
lemma sublinear_power_pair_lower {q a b u v : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * (u * a ^ (q / 2) - v * b ^ (q / 2)) ^ 2 -
      4 * (a ^ q + b ^ q) * (u - v) ^ 2 ≤
    q * ((a - b) * (v ^ 2 * b ^ (q - 1) - u ^ 2 * a ^ (q - 1))) := by
  rcases le_total b a with hba | hab
  · exact sublinear_power_pair_lower_of_le hq0 hq1 ha hb hba
  · have h := sublinear_power_pair_lower_of_le (u := v) (v := u) hq0 hq1 hb ha hab
    have hL1 : (v * b ^ (q / 2) - u * a ^ (q / 2)) ^ 2 =
        (u * a ^ (q / 2) - v * b ^ (q / 2)) ^ 2 := by ring
    have hL2 : (v - u) ^ 2 = (u - v) ^ 2 := by ring
    have hR : (b - a) * (u ^ 2 * a ^ (q - 1) - v ^ 2 * b ^ (q - 1)) =
        (a - b) * (v ^ 2 * b ^ (q - 1) - u ^ 2 * a ^ (q - 1)) := by ring
    rw [hL1, hL2, add_comm (b ^ q) (a ^ q), hR] at h
    exact h

/-- Algebraic pair lower bound for the $q = 1/2$ integrated tail test function. -/
lemma tail_half_pair_lower {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -8 * (Real.sqrt a + Real.sqrt b) * (u - v) ^ 2 ≤
    (a - b) * (v ^ 2 / Real.sqrt b - u ^ 2 / Real.sqrt a) := by
  have h := sublinear_power_pair_lower (q := 1 / 2) (u := u) (v := v)
    (by norm_num) le_rfl ha hb
  have ha1 : a ^ (1 / 2 : ℝ) = Real.sqrt a := (Real.sqrt_eq_rpow a).symm
  have hb1 : b ^ (1 / 2 : ℝ) = Real.sqrt b := (Real.sqrt_eq_rpow b).symm
  have ha2 : a ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt a)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le, ha1]
  have hb2 : b ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt b)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hb.le, hb1]
  rw [ha1, hb1, ha2, hb2] at h
  simp_rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (u * a ^ ((1 / 2 : ℝ) / 2) - v * b ^ ((1 / 2 : ℝ) / 2))]

private lemma neg_power_base_aux {m y : ℝ} (hm : 0 < m) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    m * y ≤ (1 - y) ^ (-m) - 1 := by
  let g : ℝ → ℝ := fun s ↦ (1 - s) ^ (-m) - 1 - m * s
  let g' : ℝ → ℝ := fun s ↦ m * ((1 - s) ^ (-m - 1) - 1)
  have hg_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
    have h1s : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      (hasDerivAt_id s).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-m)) ((-m) * (1 - s) ^ (-m - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1s)).comp s hsub
    have hlin : HasDerivAt (fun t : ℝ ↦ m * t) m s := by simpa using (hasDerivAt_id s).const_mul m
    convert (hpow.sub_const 1).sub hlin using 1
    dsimp only [g']; ring
  have hg'_nn : ∀ s ∈ interior (Ico (0 : ℝ) 1), 0 ≤ deriv g s := fun s hs ↦ by
    have hmem : s ∈ Ico (0 : ℝ) 1 := interior_subset hs
    rw [(hg_deriv s hmem).deriv]
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hmem.2
    have h1s_le1 : 1 - s ≤ 1 := by linarith [hmem.1]
    have hge1 : 1 ≤ (1 - s) ^ (-m - 1) := by
      rw [show -m - 1 = -(m + 1) by ring, Real.rpow_neg h1s_pos.le, one_le_inv₀
        (Real.rpow_pos_of_pos h1s_pos _)]
      exact Real.rpow_le_one h1s_pos.le h1s_le1 (by linarith)
    dsimp only [g']
    exact mul_nonneg hm.le (sub_nonneg.mpr hge1)
  have hmono : MonotoneOn g (Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      hg'_nn
  have hg0 : g 0 = 0 := by simp [g]
  have hgy : 0 ≤ g y := by linarith [hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy0, hy1⟩ hy0]
  dsimp only [g] at hgy
  linarith

private lemma neg_power_pair_lower_of_le {p a b u v : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    (1 / 2 : ℝ) * (u * a ^ (-p) - v * b ^ (-p)) ^ 2 -
      (1 + 6 * p) * (a ^ (-2 * p) + b ^ (-2 * p)) * (u - v) ^ 2 ≤
    2 * p * ((a - b) * (v ^ 2 * b ^ (-2 * p - 1) - u ^ 2 * a ^ (-2 * p - 1))) := by
  have hab_nn : 0 ≤ a - b := sub_nonneg.mpr hba
  have hbase : (1 / p) * (b ^ (-p) - a ^ (-p)) ^ 2 ≤
      (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by
    let x : ℝ := (a / b) ^ p
    let m : ℝ := 1 / p
    have hab_ge1 : 1 ≤ a / b := (one_le_div hb).mpr hba
    have hx_ge1 : 1 ≤ x := Real.one_le_rpow hab_ge1 hp.le
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hm_pos : 0 < m := div_pos zero_lt_one hp
    let y : ℝ := 1 - x⁻¹
    have hy0 : 0 ≤ y := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx_ge1)
    have hy1 : y < 1 := by dsimp only [y]; linarith [inv_pos.mpr hx_pos]
    have h1my : 1 - y = x⁻¹ := by dsimp only [y]; ring
    have hxm_ge : m * y ≤ x ^ m - 1 := by
      have haux := neg_power_base_aux hm_pos hy0 hy1
      rw [h1my, Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le, inv_inv] at haux
      exact haux
    have hx2m_le : x ^ (-2 - m) ≤ x⁻¹ := by
      calc x ^ (-2 - m) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
    have hfac2 : y ≤ 1 - x ^ (-2 - m) := by dsimp only [y]; linarith
    have hprod_ge : m * y ^ 2 ≤ (x ^ m - 1) * (1 - x ^ (-2 - m)) := by
      have := mul_le_mul hxm_ge hfac2 hy0 (le_trans (mul_nonneg hm_pos.le hy0) hxm_ge)
      linarith
    have hxm : x ^ m = a / b := by
      dsimp only [x, m]
      rw [← Real.rpow_mul (div_nonneg ha.le hb.le), mul_one_div_cancel hp.ne', Real.rpow_one]
    have hx2m : x ^ (-2 - m) = (a / b) ^ (-2 * p - 1) := by
      dsimp only [x, m]
      rw [← Real.rpow_mul (div_nonneg ha.le hb.le)]
      congr 1; field_simp [hp.ne']
    have hxinv : x⁻¹ = (a / b) ^ (-p) := by
      dsimp only [x]; rw [← Real.rpow_neg (div_nonneg ha.le hb.le)]
    rw [hxm, hx2m] at hprod_ge
    have hmul := mul_le_mul_of_nonneg_right hprod_ge (Real.rpow_nonneg hb.le (-2 * p))
    have hL : m * y ^ 2 * b ^ (-2 * p) = (1 / p) * (b ^ (-p) - a ^ (-p)) ^ 2 := by
      have hb2 : b ^ (-2 * p) = (b ^ (-p)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; push_cast; ring
      have hyb : y * b ^ (-p) = b ^ (-p) - a ^ (-p) := by
        dsimp only [y]
        rw [hxinv, sub_mul, one_mul, Real.div_rpow ha.le hb.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne']
      calc m * y ^ 2 * b ^ (-2 * p)
          = (1 / p) * (y * b ^ (-p)) ^ 2 := by rw [hb2]; dsimp only [m]; ring
        _ = (1 / p) * (b ^ (-p) - a ^ (-p)) ^ 2 := by rw [hyb]
    have hR : (a / b - 1) * (1 - (a / b) ^ (-2 * p - 1)) * b ^ (-2 * p) =
        (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by
      have hb2 : b ^ (-2 * p) = b * b ^ (-2 * p - 1) := by
        conv_lhs => rw [show -2 * p = 1 + (-2 * p - 1) by ring]
        rw [Real.rpow_add hb, Real.rpow_one]
      have hrp : (a / b) ^ (-2 * p - 1) * b ^ (-2 * p - 1) = a ^ (-2 * p - 1) := by
        rw [Real.div_rpow ha.le hb.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne']
      calc (a / b - 1) * (1 - (a / b) ^ (-2 * p - 1)) * b ^ (-2 * p)
          = ((a / b - 1) * b) * ((1 - (a / b) ^ (-2 * p - 1)) * b ^ (-2 * p - 1)) := by
              rw [hb2]; ring
        _ = (a - b) * (b ^ (-2 * p - 1) - (a / b) ^ (-2 * p - 1) * b ^ (-2 * p - 1)) := by
              rw [sub_mul (a / b) 1 b, div_mul_cancel₀ _ hb.ne', one_mul,
                sub_mul 1 ((a / b) ^ (-2 * p - 1)) (b ^ (-2 * p - 1)), one_mul]
        _ = (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by rw [hrp]
    rwa [hL, hR] at hmul
  have hslope : (a - b) ^ 2 * a ^ (-2 * p - 2) ≤
      (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by
    let t : ℝ := b / a
    have ht0 : 0 < t := div_pos hb ha
    have ht1 : t ≤ 1 := (div_le_one ha).mpr hba
    have htr : 1 - t ≤ t ^ (-2 * p - 1) - 1 := by
      have h1 : t⁻¹ ≤ t ^ (-2 * p - 1) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have h2 : 1 - t ≤ t⁻¹ - 1 := by
        have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
        have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr ht0.le)
        rw [mul_zero] at hmul
        have : t⁻¹ * (1 - t) ^ 2 = (t⁻¹ - 1) - (1 - t) := by field_simp [ht0.ne']
        linarith
      linarith
    have hfac : 0 ≤ (a - b) * a ^ (-2 * p - 1) :=
      mul_nonneg hab_nn (Real.rpow_nonneg ha.le _)
    have hmul := mul_le_mul_of_nonneg_right htr hfac
    have hL : (1 - t) * ((a - b) * a ^ (-2 * p - 1)) = (a - b) ^ 2 * a ^ (-2 * p - 2) := by
      have ha1 : a ^ (-2 * p - 1) = a * a ^ (-2 * p - 2) := by
        conv_lhs => rw [show -2 * p - 1 = 1 + (-2 * p - 2) by ring]
        rw [Real.rpow_add ha, Real.rpow_one]
      have ht_eq : (1 - t) * a = a - b := by
        dsimp only [t]; rw [sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
      calc (1 - t) * ((a - b) * a ^ (-2 * p - 1))
          = ((1 - t) * a) * (a - b) * a ^ (-2 * p - 2) := by rw [ha1]; ring
        _ = (a - b) ^ 2 * a ^ (-2 * p - 2) := by rw [ht_eq]; ring
    have hR : (t ^ (-2 * p - 1) - 1) * ((a - b) * a ^ (-2 * p - 1)) =
        (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by
      have hta : t ^ (-2 * p - 1) * a ^ (-2 * p - 1) = b ^ (-2 * p - 1) := by
        dsimp only [t]
        rw [Real.div_rpow hb.le ha.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']
      calc (t ^ (-2 * p - 1) - 1) * ((a - b) * a ^ (-2 * p - 1))
          = (a - b) * (t ^ (-2 * p - 1) * a ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by ring
        _ = (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) := by rw [hta]
    rwa [hL, hR] at hmul
  have hsplit : (a - b) * (v ^ 2 * b ^ (-2 * p - 1) - u ^ 2 * a ^ (-2 * p - 1)) =
      v ^ 2 * (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) +
      2 * v * (v - u) * (a - b) * a ^ (-2 * p - 1) -
      (u - v) ^ 2 * (a - b) * a ^ (-2 * p - 1) := by ring
  have hamgm : -((1 / 2 : ℝ) * v ^ 2 * (a - b) ^ 2 * a ^ (-2 * p - 2) +
      2 * (u - v) ^ 2 * a ^ (-2 * p)) ≤ 2 * v * (v - u) * (a - b) * a ^ (-2 * p - 1) := by
    have hsq := sq_nonneg (v * (a - b) * a ^ (-p - 1) + 2 * (v - u) * a ^ (-p))
    have ha_p1 : (a ^ (-p - 1)) ^ 2 = a ^ (-2 * p - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have ha_p2 : (a ^ (-p)) ^ 2 = a ^ (-2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have ha_p3 : a ^ (-p - 1) * a ^ (-p) = a ^ (-2 * p - 1) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have hexp : (v * (a - b) * a ^ (-p - 1) + 2 * (v - u) * a ^ (-p)) ^ 2 =
        v ^ 2 * (a - b) ^ 2 * (a ^ (-p - 1)) ^ 2 +
        4 * (u - v) ^ 2 * (a ^ (-p)) ^ 2 +
        4 * v * (v - u) * (a - b) * (a ^ (-p - 1) * a ^ (-p)) := by ring
    rw [hexp, ha_p1, ha_p2, ha_p3] at hsq
    linarith
  have hlast : (u - v) ^ 2 * (a - b) * a ^ (-2 * p - 1) ≤ (u - v) ^ 2 * a ^ (-2 * p) := by
    have ha2p : a * a ^ (-2 * p - 1) = a ^ (-2 * p) := by
      conv_rhs => rw [show -2 * p = 1 + (-2 * p - 1) by ring]
      rw [Real.rpow_add ha, Real.rpow_one]
    calc (u - v) ^ 2 * (a - b) * a ^ (-2 * p - 1)
        ≤ (u - v) ^ 2 * a * a ^ (-2 * p - 1) := by gcongr; linarith
      _ = (u - v) ^ 2 * (a * a ^ (-2 * p - 1)) := by ring
      _ = (u - v) ^ 2 * a ^ (-2 * p) := by rw [ha2p]
  have hmid : (1 / 2 : ℝ) * v ^ 2 * (a - b) * (b ^ (-2 * p - 1) - a ^ (-2 * p - 1)) -
      3 * a ^ (-2 * p) * (u - v) ^ 2 ≤
      (a - b) * (v ^ 2 * b ^ (-2 * p - 1) - u ^ 2 * a ^ (-2 * p - 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hslope (by positivity : 0 ≤ (1 / 2 : ℝ) * v ^ 2)
    linarith
  have hmid_p : v ^ 2 * (b ^ (-p) - a ^ (-p)) ^ 2 - 6 * p * a ^ (-2 * p) * (u - v) ^ 2 ≤
      2 * p * ((a - b) * (v ^ 2 * b ^ (-2 * p - 1) - u ^ 2 * a ^ (-2 * p - 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 2 * p)
    have hbase_v := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ p * v ^ 2)
    have hcancel : p * v ^ 2 * (1 / p * (b ^ (-p) - a ^ (-p)) ^ 2) =
        v ^ 2 * (b ^ (-p) - a ^ (-p)) ^ 2 := by field_simp [hp.ne']
    rw [hcancel] at hbase_v
    linarith
  have htri : (1 / 2 : ℝ) * (u * a ^ (-p) - v * b ^ (-p)) ^ 2 - a ^ (-2 * p) * (u - v) ^ 2 ≤
      v ^ 2 * (b ^ (-p) - a ^ (-p)) ^ 2 := by
    have ha_p2 : (a ^ (-p)) ^ 2 = a ^ (-2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have hsq := sq_nonneg ((u - v) * a ^ (-p) + v * (b ^ (-p) - a ^ (-p)))
    have hrew : (u * a ^ (-p) - v * b ^ (-p)) ^ 2 +
        ((u - v) * a ^ (-p) + v * (b ^ (-p) - a ^ (-p))) ^ 2 =
        2 * (u - v) ^ 2 * (a ^ (-p)) ^ 2 + 2 * v ^ 2 * (b ^ (-p) - a ^ (-p)) ^ 2 := by ring
    rw [ha_p2] at hrew
    linarith
  have hb_nn : 0 ≤ b ^ (-2 * p) := Real.rpow_nonneg hb.le _
  nlinarith [mul_nonneg hb_nn (sq_nonneg (u - v)),
    mul_nonneg (mul_nonneg hp.le hb_nn) (sq_nonneg (u - v))]

/-- Algebraic pair lower bound for negative powers $-2p$ ($p > 0$). -/
lemma neg_power_pair_lower {p a b u v : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * (u * a ^ (-p) - v * b ^ (-p)) ^ 2 -
      (1 + 6 * p) * (a ^ (-2 * p) + b ^ (-2 * p)) * (u - v) ^ 2 ≤
    2 * p * ((a - b) * (v ^ 2 * b ^ (-2 * p - 1) - u ^ 2 * a ^ (-2 * p - 1))) := by
  rcases le_total b a with hba | hab
  · exact neg_power_pair_lower_of_le hp ha hb hba
  · have h := neg_power_pair_lower_of_le (u := v) (v := u) hp hb ha hab
    have hL1 : (v * b ^ (-p) - u * a ^ (-p)) ^ 2 = (u * a ^ (-p) - v * b ^ (-p)) ^ 2 := by ring
    have hL2 : (v - u) ^ 2 = (u - v) ^ 2 := by ring
    have hR : (b - a) * (u ^ 2 * a ^ (-2 * p - 1) - v ^ 2 * b ^ (-2 * p - 1)) =
        (a - b) * (v ^ 2 * b ^ (-2 * p - 1) - u ^ 2 * a ^ (-2 * p - 1)) := by ring
    rw [hL1, hL2, add_comm (b ^ (-2 * p)) (a ^ (-2 * p)), hR] at h
    exact h

private lemma log_pair_lower_of_le {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v) :
    (1 / 16 : ℝ) * min (u ^ 2) (v ^ 2) * (Real.log a - Real.log b) ^ 2 - 2 * (u - v) ^ 2 ≤
    (a - b) * (v ^ 2 / b - u ^ 2 / a) := by
  have hid : (a - b) * (v ^ 2 / b - u ^ 2 / a) =
      (u * Real.sqrt (b / a) - v * Real.sqrt (a / b)) ^ 2 - (u - v) ^ 2 := by
    have h1 : Real.sqrt (b / a) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
    have h2 : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
    have h3 : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hb.le ha.le),
        show b / a * (a / b) = 1 by field_simp [ha.ne', hb.ne'], Real.sqrt_one]
    calc (a - b) * (v ^ 2 / b - u ^ 2 / a)
        = u ^ 2 * (b / a) + v ^ 2 * (a / b) - u ^ 2 - v ^ 2 := by field_simp [ha.ne', hb.ne']; ring
      _ = u ^ 2 * Real.sqrt (b / a) ^ 2 + v ^ 2 * Real.sqrt (a / b) ^ 2 -
          2 * u * v * (Real.sqrt (b / a) * Real.sqrt (a / b)) - (u - v) ^ 2 := by
            rw [h1, h2, h3]; ring
      _ = (u * Real.sqrt (b / a) - v * Real.sqrt (a / b)) ^ 2 - (u - v) ^ 2 := by ring
  rw [hid]
  have hmin : min (u ^ 2) (v ^ 2) = u ^ 2 :=
    min_eq_left (pow_le_pow_left₀ hu huv 2)
  rw [hmin]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_sub]
    nlinarith [sq_nonneg v, sq_nonneg (v * Real.sqrt (a / b))]
  · let r : ℝ := v / u
    let t : ℝ := (Real.log b - Real.log a) / 2
    have hr1 : 1 ≤ r := (one_le_div hu_pos).mpr huv
    have hexp_t : Real.exp t = Real.sqrt (b / a) := by
      have hsq : Real.exp t ^ 2 = b / a := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * t = Real.log b - Real.log a by
            dsimp only [t]; push_cast; ring,
          Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
      exact ((Real.sqrt_eq_iff_eq_sq (div_nonneg hb.le ha.le)
        (Real.exp_pos t).le).mpr hsq.symm).symm
    have hexp_nt : Real.exp (-t) = Real.sqrt (a / b) := by
      have hsq : Real.exp (-t) ^ 2 = a / b := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-t) = Real.log a - Real.log b by
            dsimp only [t]; push_cast; ring,
          Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
      exact (Real.sqrt_eq_iff_eq_sq (div_nonneg ha.le hb.le) (Real.exp_pos (-t)).le).mpr
        hsq.symm |>.symm
    have hcore : t ^ 2 ≤ 4 * (Real.exp t - r * Real.exp (-t)) ^ 2 + 4 * (r - 1) ^ 2 := by
      rcases le_or_gt t 0 with ht | ht
      · let s : ℝ := -t
        have hs0 : 0 ≤ s := neg_nonneg.mpr ht
        have he1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
        have he2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hdiff : s ≤ r * Real.exp s - Real.exp (-s) := by
          have : 1 + s ≤ r * Real.exp s :=
            (le_trans he1 (le_mul_of_one_le_left (Real.exp_pos s).le hr1))
          linarith
        have hsq : s ^ 2 ≤ (r * Real.exp s - Real.exp (-s)) ^ 2 :=
          pow_le_pow_left₀ hs0 hdiff 2
        have hrew : (Real.exp t - r * Real.exp (-t)) ^ 2 =
            (r * Real.exp s - Real.exp (-s)) ^ 2 := by
          dsimp only [s]; rw [neg_neg]; ring
        have hst : s ^ 2 = t ^ 2 := by dsimp only [s]; ring
        nlinarith [sq_nonneg (r - 1)]
      · rcases le_or_gt (t / 2) (r - 1) with hr_big | hr_small
        · have hsq : (t / 2) ^ 2 ≤ (r - 1) ^ 2 := pow_le_pow_left₀ (by linarith) hr_big 2
          nlinarith [sq_nonneg (Real.exp t - r * Real.exp (-t))]
        · have he1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have he2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hdiff : t / 2 ≤ Real.exp t - r * Real.exp (-t) := by
            have : r * Real.exp (-t) ≤ r := mul_le_of_le_one_right (by linarith) he2
            linarith
          have hsq : (t / 2) ^ 2 ≤ (Real.exp t - r * Real.exp (-t)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdiff 2
          nlinarith [sq_nonneg (r - 1)]
    have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ (1 / 4 : ℝ) * u ^ 2)
    have hlog : (1 / 4 : ℝ) * u ^ 2 * t ^ 2 =
        (1 / 16 : ℝ) * u ^ 2 * (Real.log a - Real.log b) ^ 2 := by
      dsimp only [t]; ring
    have hrhs : (1 / 4 : ℝ) * u ^ 2 *
        (4 * (Real.exp t - r * Real.exp (-t)) ^ 2 + 4 * (r - 1) ^ 2) =
        (u * Real.sqrt (b / a) - v * Real.sqrt (a / b)) ^ 2 + (u - v) ^ 2 := by
      rw [hexp_t, hexp_nt]
      have hru : u * r = v := mul_div_cancel₀ v hu_pos.ne'
      calc (1 / 4 : ℝ) * u ^ 2 *
            (4 * (Real.sqrt (b / a) - r * Real.sqrt (a / b)) ^ 2 + 4 * (r - 1) ^ 2)
          = (u * Real.sqrt (b / a) - (u * r) * Real.sqrt (a / b)) ^ 2 + (u * r - u) ^ 2 := by ring
        _ = (u * Real.sqrt (b / a) - v * Real.sqrt (a / b)) ^ 2 + (u - v) ^ 2 := by rw [hru]; ring
    rw [hlog, hrhs] at hmul
    linarith

/-- Algebraic pair lower bound for the logarithmic test function $-\log w$. -/
lemma log_pair_lower {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 / 16 : ℝ) * min (u ^ 2) (v ^ 2) * (Real.log a - Real.log b) ^ 2 - 2 * (u - v) ^ 2 ≤
    (a - b) * (v ^ 2 / b - u ^ 2 / a) := by
  rcases le_total u v with huv | hvu
  · exact log_pair_lower_of_le ha hb hu huv
  · have h := log_pair_lower_of_le hb ha hv hvu
    have h1 : (Real.log b - Real.log a) ^ 2 = (Real.log a - Real.log b) ^ 2 := by ring
    have h2 : (v - u) ^ 2 = (u - v) ^ 2 := by ring
    have h3 : (b - a) * (u ^ 2 / a - v ^ 2 / b) = (a - b) * (v ^ 2 / b - u ^ 2 / a) := by ring
    rw [min_comm, h1, h2, h3] at h
    exact h

end AlgebraicPairInequalities


section TimeRampCombine

lemma forward_ramp_combine {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    {L E R : ℝ → ℝ}
    (hpt : ∀ t ∈ Icc a c, L t + E t ≤ R t)
    (hE_nn : ∀ t ∈ Icc a c, 0 ≤ E t) (hR_nn : ∀ t ∈ Icc a c, 0 ≤ R t)
    (hL_int : IntegrableOn L (Icc a c) volume)
    (hE_int : IntegrableOn E (Icc a c) volume)
    (hR_int : IntegrableOn R (Icc a c) volume) :
    (∫ t in Icc a b, ((t - a) / (b - a)) * L t) + (∫ t in Icc b c, L t) +
      ∫ t in Icc b c, E t ≤ ∫ t in Icc a c, R t := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hχ_bd : ∀ t ∈ Icc a b, 0 ≤ (t - a) / (b - a) ∧ (t - a) / (b - a) ≤ 1 := fun t ht ↦
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le, (div_le_one hba_pos).mpr (by linarith [ht.2])⟩
  have hχ_m : Measurable (fun t : ℝ ↦ (t - a) / (b - a)) :=
    (measurable_id.sub measurable_const).div_const _
  have hmul_int : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc a b) volume →
      IntegrableOn (fun t ↦ ((t - a) / (b - a)) * f t) (Icc a b) volume := fun {f} hf ↦
    hf.norm.mono' (hχ_m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hχ_bd t ht).1]
        exact mul_le_of_le_one_left (norm_nonneg (f t)) (hχ_bd t ht).2)
  have hsub1 : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hsub2 : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab.le
  have h1 : (∫ t in Icc a b, ((t - a) / (b - a)) * L t) +
        (∫ t in Icc a b, ((t - a) / (b - a)) * E t) ≤ ∫ t in Icc a b, R t := by
    rw [← integral_add (hmul_int (hL_int.mono_set hsub1)) (hmul_int (hE_int.mono_set hsub1))]
    refine setIntegral_mono_on
      ((hmul_int (hL_int.mono_set hsub1)).add (hmul_int (hE_int.mono_set hsub1)))
      (hR_int.mono_set hsub1) measurableSet_Icc fun t ht ↦ ?_
    have hbd := hχ_bd t ht
    calc ((t - a) / (b - a)) * L t + ((t - a) / (b - a)) * E t
        = ((t - a) / (b - a)) * (L t + E t) := by ring
      _ ≤ ((t - a) / (b - a)) * R t := mul_le_mul_of_nonneg_left (hpt t (hsub1 ht)) hbd.1
      _ ≤ R t := mul_le_of_le_one_left (hR_nn t (hsub1 ht)) hbd.2
  have hE1_nn : 0 ≤ ∫ t in Icc a b, ((t - a) / (b - a)) * E t :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      mul_nonneg (hχ_bd t ht).1 (hE_nn t (hsub1 ht))
  have h2 : (∫ t in Icc b c, L t) + (∫ t in Icc b c, E t) ≤ ∫ t in Icc b c, R t := by
    rw [← integral_add (hL_int.mono_set hsub2) (hE_int.mono_set hsub2)]
    exact setIntegral_mono_on ((hL_int.mono_set hsub2).add (hE_int.mono_set hsub2))
      (hR_int.mono_set hsub2) measurableSet_Icc fun t ht ↦ hpt t (hsub2 ht)
  have hR_split : (∫ t in Icc a b, R t) + (∫ t in Icc b c, R t) = ∫ t in Icc a c, R t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc ((hR_int.mono_set hsub1).mono_set Ioc_subset_Icc_self)
        ((hR_int.mono_set hsub2).mono_set Ioc_subset_Icc_self),
      Ioc_union_Ioc_eq_Ioc hab.le hbc]
  linarith

lemma backward_ramp_combine {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    {L E R : ℝ → ℝ}
    (hpt : ∀ t ∈ Icc a c, L t + E t ≤ R t)
    (hE_nn : ∀ t ∈ Icc a c, 0 ≤ E t) (hR_nn : ∀ t ∈ Icc a c, 0 ≤ R t)
    (hL_int : IntegrableOn L (Icc a c) volume)
    (hE_int : IntegrableOn E (Icc a c) volume)
    (hR_int : IntegrableOn R (Icc a c) volume) :
    (∫ t in Icc a b, L t) + (∫ t in Icc b c, ((c - t) / (c - b)) * L t) +
      ∫ t in Icc a b, E t ≤ ∫ t in Icc a c, R t := by
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hχ_bd : ∀ t ∈ Icc b c, 0 ≤ (c - t) / (c - b) ∧ (c - t) / (c - b) ≤ 1 := fun t ht ↦
    ⟨div_nonneg (sub_nonneg.mpr ht.2) hcb_pos.le, (div_le_one hcb_pos).mpr (by linarith [ht.1])⟩
  have hχ_m : Measurable (fun t : ℝ ↦ (c - t) / (c - b)) :=
    (measurable_const.sub measurable_id).div_const _
  have hmul_int : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc b c) volume →
      IntegrableOn (fun t ↦ ((c - t) / (c - b)) * f t) (Icc b c) volume := fun {f} hf ↦
    hf.norm.mono' (hχ_m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hχ_bd t ht).1]
        exact mul_le_of_le_one_left (norm_nonneg (f t)) (hχ_bd t ht).2)
  have hsub1 : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc.le
  have hsub2 : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  have h1 : (∫ t in Icc a b, L t) + (∫ t in Icc a b, E t) ≤ ∫ t in Icc a b, R t := by
    rw [← integral_add (hL_int.mono_set hsub1) (hE_int.mono_set hsub1)]
    exact setIntegral_mono_on ((hL_int.mono_set hsub1).add (hE_int.mono_set hsub1))
      (hR_int.mono_set hsub1) measurableSet_Icc fun t ht ↦ hpt t (hsub1 ht)
  have h2 : (∫ t in Icc b c, ((c - t) / (c - b)) * L t) +
        (∫ t in Icc b c, ((c - t) / (c - b)) * E t) ≤ ∫ t in Icc b c, R t := by
    rw [← integral_add (hmul_int (hL_int.mono_set hsub2)) (hmul_int (hE_int.mono_set hsub2))]
    refine setIntegral_mono_on
      ((hmul_int (hL_int.mono_set hsub2)).add (hmul_int (hE_int.mono_set hsub2)))
      (hR_int.mono_set hsub2) measurableSet_Icc fun t ht ↦ ?_
    have hbd := hχ_bd t ht
    calc ((c - t) / (c - b)) * L t + ((c - t) / (c - b)) * E t
        = ((c - t) / (c - b)) * (L t + E t) := by ring
      _ ≤ ((c - t) / (c - b)) * R t := mul_le_mul_of_nonneg_left (hpt t (hsub2 ht)) hbd.1
      _ ≤ R t := mul_le_of_le_one_left (hR_nn t (hsub2 ht)) hbd.2
  have hE2_nn : 0 ≤ ∫ t in Icc b c, ((c - t) / (c - b)) * E t :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      mul_nonneg (hχ_bd t ht).1 (hE_nn t (hsub2 ht))
  have hR_split : (∫ t in Icc a b, R t) + (∫ t in Icc b c, R t) = ∫ t in Icc a c, R t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc ((hR_int.mono_set hsub1).mono_set Ioc_subset_Icc_self)
        ((hR_int.mono_set hsub2).mono_set Ioc_subset_Icc_self),
      Ioc_union_Ioc_eq_Ioc hab hbc.le]
  linarith

end TimeRampCombine

end ProbabilityTheory
