module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.NevanlinnaStrip
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Asymptotics.GevreyBorel.StripBorel
import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Nevanlinna–Sokal Borel Summability Theorem

This module proves the Nevanlinna–Sokal theorem characterizing Borel summability of formal power
series on reciprocal right half-planes (tangent disks $C_R = \{z \in \mathbb{C} \setminus \{0\}
\mid R^{-1} < \mathrm{Re}(z^{-1})\}$) in terms of analytic continuation and exponential bounds of
the formal Borel transform on rounded Borel strips (`Asymptotics.nevanlinnaStrip`), following
F. Nevanlinna, *Zur Theorie der asymptotischen Potenzreihen*, Ann. Acad. Sci. Fenn. Ser. A **12**
(1919), no. 3, 1–81, and A. D. Sokal, *An improvement of Watson's theorem on Borel summability*,
J. Math. Phys. **21** (1980), 261–263.

## Main declarations

- `Asymptotics.nevanlinnaSokal_forward`: forward Nevanlinna–Sokal theorem constructing the unique
  holomorphic Borel transform on `nevanlinnaStrip σ⁻¹` via Bromwich Laplace inversion, Lerch
  uniqueness, and glued real-axis Taylor series, with uniform $O(\mathrm{e}^{\|t\| / R})$ growth on
  every shrunken rounded strip and exact Borel–Laplace recovery on `laplaceHalfPlane R⁻¹`.
- `Asymptotics.nevanlinnaSokal_unique`: Nevanlinna–Carleman uniqueness on `laplaceHalfPlane R⁻¹`
  for functions sharing a Nevanlinna–Sokal asymptotic expansion.
- `Asymptotics.nevanlinnaSokal_converse`: converse Nevanlinna–Sokal theorem deriving holomorphy on
  `laplaceHalfPlane R⁻¹` and `HasNevanlinnaRemainder` on every smaller disk `laplaceHalfPlane R'⁻¹`
  ($0 < R' < R$) from rounded-strip analyticity and exponential growth.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ContDiff

namespace Asymptotics

/-! ### Private Helpers for Bromwich Inversion, Taylor Gluing, and Laplace Integration by Parts -/

section PrivateHelpers

private lemma pow_le_exp_div {r : ℝ} (hr : 0 < r) (k : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ ^ k ≤ ((k.factorial : ℝ) / r ^ k) * Real.exp (r * ξ) := by
  have hterm : (r * ξ) ^ k / (k.factorial : ℝ) ≤ Real.exp (r * ξ) :=
    Real.pow_div_factorial_le_exp (r * ξ) (mul_nonneg hr.le hξ) k
  rw [mul_pow] at hterm
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr k)]
  calc ξ ^ k * r ^ k = (k.factorial : ℝ) * (r ^ k * ξ ^ k / (k.factorial : ℝ)) := by
        field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    _ ≤ (k.factorial : ℝ) * Real.exp (r * ξ) :=
        mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)

private lemma integral_cexp_neg_mul_pow_div_factorial {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    (∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * ((ξ : ℂ) ^ k / (k.factorial : ℂ))) =
      w⁻¹ ^ (k + 1) := by
  have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  induction k with
  | zero =>
    have ha : (-w).re < 0 := by simpa using hw
    simpa using integral_exp_mul_complex_Ioi ha 0
  | succ k ih =>
    set r : ℝ := w.re / 2
    have hr : 0 < r := half_pos hw
    let g : ℂ → ℂ := fun u ↦ u ^ (k + 1) / ((k + 1).factorial : ℂ)
    have hg_deriv : ∀ u : ℂ, deriv g u = u ^ k / (k.factorial : ℂ) := fun u ↦ by
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hd := ((hasDerivAt_pow (k + 1) u).div_const ((k + 1).factorial : ℂ)).deriv
      dsimp only [g]
      rw [hd, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp [hk1, hkfac]
    have hibp := integral_cexp_neg_mul_deriv_of_zero (g := g) (w := w) zero_lt_one
      ((differentiable_id.pow (k + 1)).div_const _).differentiableOn
      (by simp [g])
      (fun ξ hξ ↦ by
        rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hξ]
        calc ξ ^ (k + 1) / ((k + 1).factorial : ℝ)
            ≤ (((k + 1).factorial : ℝ) / r ^ (k + 1) * Real.exp (r * ξ)) /
                ((k + 1).factorial : ℝ) := by
              gcongr; exact pow_le_exp_div hr (k + 1) hξ
          _ = (1 / r ^ (k + 1)) * Real.exp (r * ξ) := by
              field_simp [Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero])
      (fun ξ hξ ↦ by
        rw [hg_deriv, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hξ]
        calc ξ ^ k / (k.factorial : ℝ)
            ≤ ((k.factorial : ℝ) / r ^ k * Real.exp (r * ξ)) / (k.factorial : ℝ) := by
              gcongr; exact pow_le_exp_div hr k hξ
          _ = (1 / r ^ k) * Real.exp (r * ξ) := by
              field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero])
      (by dsimp [r]; linarith)
    simp_rw [hg_deriv] at hibp
    rw [ih] at hibp
    calc (∫ ξ in Ioi (0 : ℝ),
            Complex.exp (-w * ξ) * ((ξ : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)))
        = w⁻¹ * (w * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-w * ξ) * g (ξ : ℂ)) := by
          dsimp [g]; field_simp [hw0]
      _ = w⁻¹ * w⁻¹ ^ (k + 1) := by rw [← hibp]
      _ = w⁻¹ ^ (k + 2) := by ring

private lemma integrableOn_cexp_neg_mul_polyTerm {s : ℝ} (hs : 0 < s) (c : ℂ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * ((c / (k.factorial : ℂ)) * (t : ℂ) ^ k)) (Ioi 0) := by
  set r : ℝ := s / 2
  have hr : 0 < r := half_pos hs
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul (‖c‖ / r ^ k)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : ‖Complex.exp (-(s : ℂ) * (t : ℂ))‖ = Real.exp (-s * t) := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul, hexp, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  calc Real.exp (-s * t) * ((‖c‖ / (k.factorial : ℝ)) * t ^ k)
      ≤ Real.exp (-s * t) *
          ((‖c‖ / (k.factorial : ℝ)) * (((k.factorial : ℝ) / r ^ k) * Real.exp (r * t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_exp_div hr k ht.le) (by positivity))
          (Real.exp_pos _).le
    _ = (‖c‖ / r ^ k) * Real.exp (-r * t) := by
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hexp_prod : Real.exp (-s * t) * Real.exp (r * t) = Real.exp (-r * t) := by
          rw [← Real.exp_add]; congr 1; dsimp [r]; ring
        calc Real.exp (-s * t) *
              ((‖c‖ / (k.factorial : ℝ)) * (((k.factorial : ℝ) / r ^ k) * Real.exp (r * t)))
            = (‖c‖ / (k.factorial : ℝ) * ((k.factorial : ℝ) / r ^ k)) *
                (Real.exp (-s * t) * Real.exp (r * t)) := by ring
          _ = (‖c‖ / r ^ k) * Real.exp (-r * t) := by
              rw [hexp_prod]; congr 1; field_simp [hfac]

private lemma summable_linear_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A B : ℝ) :
    Summable (fun n : ℕ ↦ (A + B * (n + 1 : ℝ)) * r ^ n) := by
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 := (summable_geometric_of_lt_one hr0 hr1).mul_left (A + B)
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 hnr).mul_left B
  refine (h1.add h2).congr fun n ↦ ?_
  simp only [pow_one]
  ring

private lemma differentiableOn_powerSeries_ball {c : ℕ → ℂ} {x₀ : ℂ} {σ C₁ C₂ : ℝ}
    (hσ : 0 < σ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (C₁ + C₂ * (n + 1 : ℝ)) * σ ^ n) :
    DifferentiableOn ℂ (fun t : ℂ ↦ ∑' n : ℕ, c n * (t - x₀) ^ n) (Metric.ball x₀ σ⁻¹) ∧
      ∀ t ∈ Metric.ball x₀ σ⁻¹,
        HasSum (fun n : ℕ ↦ c n * (t - x₀) ^ n) (∑' n : ℕ, c n * (t - x₀) ^ n) := by
  have hball_diff : ∀ ρ : ℝ, 0 < ρ → ρ < σ⁻¹ →
      DifferentiableOn ℂ (fun t : ℂ ↦ ∑' n : ℕ, c n * (t - x₀) ^ n) (Metric.ball x₀ ρ) ∧
        ∀ t ∈ Metric.ball x₀ ρ, Summable (fun n : ℕ ↦ c n * (t - x₀) ^ n) := by
    intro ρ hρ0 hρ
    have hq : σ * ρ < 1 := (mul_lt_mul_of_pos_left hρ hσ).trans_eq (mul_inv_cancel₀ hσ.ne')
    have hu : Summable (fun n : ℕ ↦ (max C₁ 0 + max C₂ 0 * (n + 1 : ℝ)) * (σ * ρ) ^ n) :=
      summable_linear_geometric (by positivity) hq (max C₁ 0) (max C₂ 0)
    have hle : ∀ (n : ℕ) (t : ℂ), t ∈ Metric.ball x₀ ρ →
        ‖c n * (t - x₀) ^ n‖ ≤ (max C₁ 0 + max C₂ 0 * (n + 1 : ℝ)) * (σ * ρ) ^ n := by
      intro n t ht
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have hcoef : C₁ + C₂ * (n + 1 : ℝ) ≤ max C₁ 0 + max C₂ 0 * (n + 1 : ℝ) :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      rw [norm_mul, norm_pow]
      calc ‖c n‖ * ‖t - x₀‖ ^ n
          ≤ ((C₁ + C₂ * (n + 1 : ℝ)) * σ ^ n) * ρ ^ n :=
            mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg _) ht.le n) (by positivity)
              ((norm_nonneg (c n)).trans (hc n))
        _ ≤ ((max C₁ 0 + max C₂ 0 * (n + 1 : ℝ)) * σ ^ n) * ρ ^ n := by gcongr
        _ = (max C₁ 0 + max C₂ 0 * (n + 1 : ℝ)) * (σ * ρ) ^ n := by rw [mul_pow]; ring
    refine ⟨Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (((differentiable_id.sub_const x₀).pow n).const_mul (c n)).differentiableOn)
      Metric.isOpen_ball hle, fun t ht ↦ .of_norm_bounded hu fun n ↦ hle n t ht⟩
  have hmem : ∀ t ∈ Metric.ball x₀ σ⁻¹,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < σ⁻¹ ∧ t ∈ Metric.ball x₀ ρ := fun t ht ↦ by
    have ht_lt : ‖t - x₀‖ < σ⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using ht
    refine ⟨(‖t - x₀‖ + σ⁻¹) / 2, by linarith [norm_nonneg (t - x₀)], by linarith, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨ρ, hρ0, hρ, htρ⟩ := hmem t ht
    exact ((hball_diff ρ hρ0 hρ).1.differentiableAt
      (Metric.isOpen_ball.mem_nhds htρ)).differentiableWithinAt
  · obtain ⟨ρ, hρ0, hρ, htρ⟩ := hmem t ht
    exact ((hball_diff ρ hρ0 hρ).2 t htρ).hasSum

private noncomputable def nevanlinnaAuxG (f : ℂ → ℂ) (a : ℕ → ℂ) (m : ℕ) (w : ℂ) : ℂ :=
  w⁻¹ * (f w⁻¹ - ∑ k ∈ Finset.range m, a k * w⁻¹ ^ k)

private lemma norm_nevanlinnaAuxG_le {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) {w : ℂ} (hw : R⁻¹ < w.re) :
    ‖nevanlinnaAuxG f a (n + 1) w‖ ≤
      A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) / ‖w‖ ^ (n + 2) := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, _, _, _, hrem_fn⟩
  have hw_pos : 0 < w.re := (inv_pos.mpr hR).trans hw
  have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw_pos; exact lt_irrefl 0 hw_pos
  have hz : w⁻¹ ∈ laplaceHalfPlane R⁻¹ := ⟨inv_ne_zero hw0, by simpa using hw⟩
  have hrem := hrem_fn (n + 1) w⁻¹ hz
  rw [nevanlinnaAuxG, norm_mul, norm_inv]
  rw [norm_inv] at hrem
  calc ‖w‖⁻¹ * ‖f w⁻¹ - ∑ k ∈ Finset.range (n + 1), a k * w⁻¹ ^ k‖
      ≤ ‖w‖⁻¹ * (A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) * ‖w‖⁻¹ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) / ‖w‖ ^ (n + 2) := by
        rw [inv_pow, div_eq_mul_inv, pow_succ']; ring

private lemma hasHalfPlaneDecay_nevanlinnaAuxG {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) :
    HasHalfPlaneDecay R⁻¹ n (nevanlinnaAuxG f a (n + 1)) := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, hA, hσ, hf_diff, _⟩
  refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
  · intro w (hw : R⁻¹ < w.re)
    have hw_pos : 0 < w.re := (inv_pos.mpr hR).trans hw
    have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw_pos; exact lt_irrefl 0 hw_pos
    have hinv : DifferentiableWithinAt ℂ Inv.inv {z : ℂ | R⁻¹ < z.re} w :=
      (differentiableAt_inv hw0).differentiableWithinAt
    have hfw : DifferentiableWithinAt ℂ (fun z : ℂ ↦ f z⁻¹) {z : ℂ | R⁻¹ < z.re} w :=
      DifferentiableWithinAt.comp w (hf_diff w⁻¹ ⟨inv_ne_zero hw0, by simpa using hw⟩) hinv
        (fun z (hz : R⁻¹ < z.re) ↦ by
          have hz0 : z ≠ 0 := by
            intro h0; rw [h0, Complex.zero_re] at hz; linarith [inv_pos.mpr hR]
          exact ⟨inv_ne_zero hz0, by simpa using hz⟩)
    have hsum_diff : DifferentiableWithinAt ℂ
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), a k * z⁻¹ ^ k) {z : ℂ | R⁻¹ < z.re} w :=
      DifferentiableWithinAt.fun_sum fun k _ ↦ (hinv.pow k).const_mul (a k)
    exact hinv.mul (hfw.sub hsum_diff)
  · have hσ₁_pos : 0 < σ₁ := (inv_pos.mpr hR).trans hσ₁
    refine ⟨A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) * (σ₁⁻¹ + 1) ^ (n + 2), by positivity,
      fun w hw ↦ ?_⟩
    have hw_gt : R⁻¹ < w.re := hσ₁.trans_le hw
    have hnw : σ₁ ≤ ‖w‖ := hw.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
    have h1w : 1 + ‖w‖ ≤ (σ₁⁻¹ + 1) * ‖w‖ := by
      have : 1 ≤ σ₁⁻¹ * ‖w‖ := (le_inv_mul_iff₀ hσ₁_pos).mpr (by linarith)
      linarith
    have hpow : (1 + ‖w‖) ^ (n + 2) ≤ (σ₁⁻¹ + 1) ^ (n + 2) * ‖w‖ ^ (n + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1w (n + 2)
    have hnw_pos : 0 < ‖w‖ ^ (n + 2) := pow_pos (hσ₁_pos.trans_le hnw) (n + 2)
    calc ‖nevanlinnaAuxG f a (n + 1) w‖
        ≤ A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) / ‖w‖ ^ (n + 2) :=
          norm_nevanlinnaAuxG_le hf n hw_gt
      _ ≤ (A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) * (σ₁⁻¹ + 1) ^ (n + 2)) /
            (1 + ‖w‖) ^ (n + 2) := by
          rw [div_le_div_iff₀ hnw_pos (by positivity)]
          calc A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) * (1 + ‖w‖) ^ (n + 2)
              ≤ A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) *
                  ((σ₁⁻¹ + 1) ^ (n + 2) * ‖w‖ ^ (n + 2)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) * (σ₁⁻¹ + 1) ^ (n + 2) *
                  ‖w‖ ^ (n + 2) := by ring

private lemma norm_iteratedDeriv_bromwich_nevanlinnaAuxG_le {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 1))) x‖ ≤
      (A * R * σ ^ (n + 1) * ((n + 1).factorial : ℝ) / 2) * Real.exp (x / R) := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, hA, hσ, _, _⟩
  have hG : HasHalfPlaneDecay R⁻¹ n (nevanlinnaAuxG f a (n + 1)) :=
    hasHalfPlaneDecay_nevanlinnaAuxG hf n
  have hGw : HasHalfPlaneDecay R⁻¹ 0 (fun w : ℂ ↦ w ^ n * nevanlinnaAuxG f a (n + 1) w) :=
    (show HasHalfPlaneDecay R⁻¹ (0 + n) (nevanlinnaAuxG f a (n + 1)) by simpa using hG).pow_mul
  have hγ₀ : R⁻¹ < R⁻¹ + 1 := lt_add_one R⁻¹
  rw [iteratedDeriv_bromwichHalfPlane hG hγ₀ le_rfl x]
  set M : ℝ := A * σ ^ (n + 1) * ((n + 1).factorial : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hgamma : ∀ γ : ℝ, R⁻¹ < γ →
      ‖bromwichHalfPlane (R⁻¹ + 1) (fun w : ℂ ↦ w ^ n * nevanlinnaAuxG f a (n + 1) w) x‖ ≤
        (M / (2 * γ)) * Real.exp (γ * x) := by
    intro γ hγ
    have hγ_pos : 0 < γ := (inv_pos.mpr hR).trans hγ
    rw [bromwichHalfPlane_abscissa_eq hGw hγ₀ hγ x, bromwichHalfPlane_def, verticalLineIntegral_def,
      norm_mul]
    have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
      rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hdom : Integrable
        (fun y : ℝ ↦ (Real.exp (γ * x) * (M / γ ^ 2)) * (1 + (γ⁻¹ * y) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_mul_sq (inv_ne_zero hγ_pos.ne')).const_mul _
    have hint_le : ‖∫ y : ℝ, Complex.exp (((γ : ℂ) + (y : ℂ) * Complex.I) * x) *
          (((γ : ℂ) + (y : ℂ) * Complex.I) ^ n *
            nevanlinnaAuxG f a (n + 1) ((γ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        Real.exp (γ * x) * M * Real.pi / γ := by
      calc _ ≤ ∫ y : ℝ, (Real.exp (γ * x) * (M / γ ^ 2)) * (1 + (γ⁻¹ * y) ^ 2)⁻¹ := by
            refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun y ↦ ?_)
            set w : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
            have hexp : ‖Complex.exp (w * x)‖ = Real.exp (γ * x) := by
              rw [Complex.norm_exp]; simp [w]
            have hw_re : R⁻¹ < w.re := by simpa [w] using hγ
            have hnw_sq : ‖w‖ ^ 2 = γ ^ 2 + y ^ 2 := by
              simpa [w, sq, Complex.normSq_apply] using (Complex.normSq_eq_norm_sq w).symm
            have hnw0 : ‖w‖ ≠ 0 := by
              intro h0
              have : 0 < γ ^ 2 + y ^ 2 := by positivity
              rw [← hnw_sq, h0] at this; norm_num at this
            have hF_le : ‖w ^ n * nevanlinnaAuxG f a (n + 1) w‖ ≤
                (M / γ ^ 2) * (1 + (γ⁻¹ * y) ^ 2)⁻¹ := by
              rw [norm_mul, norm_pow]
              calc ‖w‖ ^ n * ‖nevanlinnaAuxG f a (n + 1) w‖
                  ≤ ‖w‖ ^ n * (M / ‖w‖ ^ (n + 2)) :=
                    mul_le_mul_of_nonneg_left (norm_nevanlinnaAuxG_le hf n hw_re) (by positivity)
                _ = M / (γ ^ 2 + y ^ 2) := by
                    rw [← hnw_sq, pow_add]; field_simp [hnw0]
                _ = (M / γ ^ 2) * (1 + (γ⁻¹ * y) ^ 2)⁻¹ := by
                    have hpos : γ ^ 2 + y ^ 2 ≠ 0 := by positivity
                    field_simp [hγ_pos.ne', hpos]
            rw [norm_mul, hexp, mul_assoc]
            exact mul_le_mul_of_nonneg_left hF_le (Real.exp_pos _).le
        _ = Real.exp (γ * x) * M * Real.pi / γ := by
            rw [integral_const_mul, integral_univ_inv_one_add_mul_sq,
              abs_of_pos (inv_pos.mpr hγ_pos)]
            field_simp [hγ_pos.ne']
    rw [hpi]
    calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, Complex.exp (((γ : ℂ) + (y : ℂ) * Complex.I) * x) *
            (((γ : ℂ) + (y : ℂ) * Complex.I) ^ n *
              nevanlinnaAuxG f a (n + 1) ((γ : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ (2 * Real.pi)⁻¹ * (Real.exp (γ * x) * M * Real.pi / γ) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (M / (2 * γ)) * Real.exp (γ * x) := by field_simp [Real.pi_ne_zero]
  have hcont : ContinuousAt (fun γ : ℝ ↦ (M / (2 * γ)) * Real.exp (γ * x)) R⁻¹ := by
    refine ContinuousAt.mul (continuousAt_const.div (continuousAt_const.mul continuousAt_id) ?_)
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const))
    exact mul_ne_zero two_ne_zero (inv_ne_zero hR.ne')
  have htend : Tendsto (fun γ : ℝ ↦ (M / (2 * γ)) * Real.exp (γ * x)) (𝓝[>] R⁻¹)
      (𝓝 ((M / (2 * R⁻¹)) * Real.exp (R⁻¹ * x))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle_lim :
      ‖bromwichHalfPlane (R⁻¹ + 1) (fun w : ℂ ↦ w ^ n * nevanlinnaAuxG f a (n + 1) w) x‖ ≤
        (M / (2 * R⁻¹)) * Real.exp (R⁻¹ * x) :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun γ hγ ↦ hgamma γ hγ)
  refine hle_lim.trans_eq ?_
  dsimp [M]
  rw [show R⁻¹ * x = x / R by ring]
  field_simp [hR.ne']

private noncomputable def nevanlinnaRealBorel (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℝ) (x : ℝ) : ℂ :=
  a 0 + bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a 1) x

private noncomputable def nevanlinnaSmoothApprox (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℝ)
    (m : ℕ) (x : ℝ) : ℂ :=
  (∑ k ∈ Finset.range m, (a k / (k.factorial : ℂ)) * (x : ℂ) ^ k) +
    bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a m) x

private lemma nevanlinnaRealBorel_eq_smoothApprox {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    nevanlinnaRealBorel f a R x = nevanlinnaSmoothApprox f a R (n + 1) x := by
  have hR : 0 < R := (hasNevanlinnaRemainder_iff.mp hf).1
  set γ₀ : ℝ := R⁻¹ + 1
  have hγ₀ : R⁻¹ < γ₀ := lt_add_one R⁻¹
  have hγ₀_pos : 0 < γ₀ := by dsimp [γ₀]; positivity
  have hG1 : HasHalfPlaneDecay R⁻¹ 0 (nevanlinnaAuxG f a 1) := hasHalfPlaneDecay_nevanlinnaAuxG hf 0
  have hGn : HasHalfPlaneDecay R⁻¹ 0 (nevanlinnaAuxG f a (n + 1)) :=
    (hasHalfPlaneDecay_nevanlinnaAuxG hf n).mono_order (Nat.zero_le n)
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [nevanlinnaRealBorel, nevanlinnaSmoothApprox, Complex.ofReal_zero]
    rw [bromwichHalfPlane_eq_zero_of_nonpos hG1 (lt_add_one R⁻¹) le_rfl,
      bromwichHalfPlane_eq_zero_of_nonpos hGn (lt_add_one R⁻¹) le_rfl,
      Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk]) (by simp)]
    simp
  · let H : ℝ → ℂ := fun t ↦ nevanlinnaRealBorel f a R t - nevanlinnaSmoothApprox f a R (n + 1) t
    have hH_cont : Continuous H := by
      refine (continuous_const.add (continuous_bromwichHalfPlane hG1 hγ₀)).sub
        (Continuous.add ?_ (continuous_bromwichHalfPlane hGn hγ₀))
      fun_prop
    have hint_pow : ∀ (s : ℝ), γ₀ ≤ s → ∀ k : ℕ,
        IntegrableOn (fun t : ℝ ↦
          Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ((a k / (k.factorial : ℂ)) * (t : ℂ) ^ k)) (Ioi 0) :=
      fun _ hs k ↦ integrableOn_cexp_neg_mul_polyTerm (hγ₀_pos.trans_le hs) (a k) k
    have hi0 : ∀ s ≥ γ₀, IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * a 0) (Ioi 0) := fun s hs ↦ by
      simpa [pow_zero, Nat.factorial_zero] using hint_pow s hs 0
    have hi1 (s : ℝ) (hs : γ₀ ≤ s) :=
      (integrableOn_cexp_neg_mul_bromwichHalfPlane hG1 hγ₀
        (by simpa using hγ₀.trans_le hs : R⁻¹ < ((s : ℂ)).re)).mono_set Ioi_subset_Ici_self
    have hin (s : ℝ) (hs : γ₀ ≤ s) :=
      (integrableOn_cexp_neg_mul_bromwichHalfPlane hGn hγ₀
        (by simpa using hγ₀.trans_le hs : R⁻¹ < ((s : ℂ)).re)).mono_set Ioi_subset_Ici_self
    have hisum : ∀ s ≥ γ₀, IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ∑ k ∈ Finset.range (n + 1), (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) (Ioi 0) :=
      fun s hs ↦ by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun k _ ↦ hint_pow s hs k
    have hint_H : ∀ s ≥ γ₀,
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * H t) (Ioi 0) := by
      intro s hs
      refine (((hi0 s hs).add (hi1 s hs)).sub ((hisum s hs).add (hin s hs))).congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp [H, nevanlinnaRealBorel, nevanlinnaSmoothApprox]
      ring
    have hlap_H : ∀ s ≥ γ₀,
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * H t) = 0 := by
      intro s hs
      have hs_pos : 0 < s := hγ₀_pos.trans_le hs
      have hsR : R⁻¹ < ((s : ℂ)).re := by simpa using hγ₀.trans_le hs
      have hs_re : 0 < ((s : ℂ)).re := by simpa using hs_pos
      have hsplit : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * H t) =
          fun t : ℝ ↦ (Complex.exp (-(s : ℂ) * (t : ℂ)) * a 0 +
              Complex.exp (-(s : ℂ) * (t : ℂ)) *
                bromwichHalfPlane γ₀ (nevanlinnaAuxG f a 1) t) -
            (Complex.exp (-(s : ℂ) * (t : ℂ)) *
                (∑ k ∈ Finset.range (n + 1), (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) +
              Complex.exp (-(s : ℂ) * (t : ℂ)) *
                bromwichHalfPlane γ₀ (nevanlinnaAuxG f a (n + 1)) t) := by
        ext t; dsimp [H, nevanlinnaRealBorel, nevanlinnaSmoothApprox]; ring
      rw [hsplit, integral_sub (by exact (hi0 s hs).add (hi1 s hs))
          (by exact (hisum s hs).add (hin s hs)),
        integral_add (hi0 s hs) (hi1 s hs), integral_add (hisum s hs) (hin s hs),
        integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hG1 hγ₀ hsR,
        integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hGn hγ₀ hsR]
      have ha0 : (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * a 0) =
          a 0 * (s : ℂ)⁻¹ := by
        rw [integral_mul_const]
        have := integral_cexp_neg_mul_pow_div_factorial hs_re 0
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          Nat.zero_add, pow_one] at this
        rw [this, mul_comm]
      have hsum_val : (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k ∈ Finset.range (n + 1), (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) =
          ∑ k ∈ Finset.range (n + 1), a k * (s : ℂ)⁻¹ ^ (k + 1) := by
        simp_rw [Finset.mul_sum]
        rw [integral_finsetSum _ fun k _ ↦ hint_pow s hs k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrew : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
              ((a k / (k.factorial : ℂ)) * (t : ℂ) ^ k)) =
            fun t : ℝ ↦ a k *
              (Complex.exp (-(s : ℂ) * (t : ℂ)) * ((t : ℂ) ^ k / (k.factorial : ℂ))) := by
          ext t; ring
        rw [hrew, integral_const_mul, integral_cexp_neg_mul_pow_div_factorial hs_re k]
      rw [ha0, hsum_val]
      simp only [nevanlinnaAuxG, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        mul_sub, Finset.mul_sum]
      have hmul : ∑ k ∈ Finset.range (n + 1), a k * (s : ℂ)⁻¹ ^ (k + 1) =
          ∑ k ∈ Finset.range (n + 1), (s : ℂ)⁻¹ * (a k * (s : ℂ)⁻¹ ^ k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      rw [hmul]
      ring
    have hexp_real : ∀ (s t : ℝ),
        Complex.exp (-(s : ℂ) * (t : ℂ)) = ((Real.exp (-(s * t)) : ℝ) : ℂ) := fun s t ↦ by
      rw [show (-(s : ℂ) * (t : ℂ)) = ((-(s * t) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    have hre_zero : (H x).re = 0 := by
      refine eq_zero_of_laplace_eq_zero_of_continuousOn (s₀ := γ₀)
        (Complex.continuous_re.comp hH_cont).continuousOn
        ((Complex.reCLM.integrableOn_comp (hint_H γ₀ le_rfl)).congr_fun
          (fun t _ ↦ by dsimp; rw [hexp_real, Complex.re_ofReal_mul]) measurableSet_Ioi)
        (fun s hs ↦ ?_) x hx_pos
      have hc := congrArg Complex.re (hlap_H s hs)
      rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_H s hs)]
        at hc
      refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hc
      dsimp; rw [hexp_real, Complex.re_ofReal_mul]
    have him_zero : (H x).im = 0 := by
      refine eq_zero_of_laplace_eq_zero_of_continuousOn (s₀ := γ₀)
        (Complex.continuous_im.comp hH_cont).continuousOn
        ((Complex.imCLM.integrableOn_comp (hint_H γ₀ le_rfl)).congr_fun
          (fun t _ ↦ by dsimp; rw [hexp_real, Complex.im_ofReal_mul]) measurableSet_Ioi)
        (fun s hs ↦ ?_) x hx_pos
      have hc := congrArg Complex.im (hlap_H s hs)
      rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_H s hs)]
        at hc
      refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hc
      dsimp; rw [hexp_real, Complex.im_ofReal_mul]
    exact sub_eq_zero.mp (Complex.ext hre_zero him_zero)

private lemma contDiff_nevanlinnaSmoothApprox {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) :
    ContDiff ℝ n (nevanlinnaSmoothApprox f a R (n + 1)) := by
  refine (ContDiff.sum fun k _ ↦ ?_).add
    (contDiff_bromwichHalfPlane (hasHalfPlaneDecay_nevanlinnaAuxG hf n) (lt_add_one R⁻¹))
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)

private lemma iteratedDeriv_polyTerm (a : ℕ → ℂ) (k j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) x =
      ((k.descFactorial j : ℝ) * x ^ (k - j)) • (a k / (k.factorial : ℂ)) := by
  have hrew : (fun t : ℝ ↦ (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) =
      fun t : ℝ ↦ (t ^ k) • (a k / (k.factorial : ℂ)) := by
    ext t; rw [Complex.real_smul, Complex.ofReal_pow]; ring
  rw [hrew, iteratedDeriv_smul_const ((contDiff_id.pow k).contDiffAt) _, iteratedDeriv_pow]

private lemma iteratedDeriv_sum_polyTerm (a : ℕ → ℂ) (m j : ℕ) (x : ℝ) :
    iteratedDeriv j
      (fun t : ℝ ↦ ∑ k ∈ Finset.range m, (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) x =
      ∑ k ∈ Finset.range m,
        iteratedDeriv j (fun t : ℝ ↦ (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp1 : ContDiff ℝ j
        (fun t : ℝ ↦ ∑ k ∈ Finset.range m, (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) :=
      ContDiff.sum fun k _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)
    have hp2 : ContDiff ℝ j (fun t : ℝ ↦ (a m / (m.factorial : ℂ)) * (t : ℂ) ^ m) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.pow m)
    simp_rw [Finset.sum_range_succ]
    change iteratedDeriv j
      ((fun t : ℝ ↦ ∑ k ∈ Finset.range m, (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) +
        fun t : ℝ ↦ (a m / (m.factorial : ℂ)) * (t : ℂ) ^ m) x = _
    rw [iteratedDeriv_add hp1.contDiffAt hp2.contDiffAt, ih]

private lemma iteratedDeriv_sum_polyTerm_self (a : ℕ → ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) x =
      a n := by
  rw [iteratedDeriv_sum_polyTerm a (n + 1) n x, Finset.sum_eq_single n]
  · rw [iteratedDeriv_polyTerm, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      Complex.real_smul, Complex.ofReal_natCast]
    exact mul_div_cancel₀ (a n) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [iteratedDeriv_polyTerm, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero,
      zero_mul, zero_smul]
  · simp

private lemma iteratedDeriv_sum_polyTerm_zero_of_le (a : ℕ → ℂ) {m j : ℕ} (hj : j < m) :
    iteratedDeriv j
      (fun t : ℝ ↦ ∑ k ∈ Finset.range m, (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) 0 = a j := by
  rw [iteratedDeriv_sum_polyTerm a m j 0, Finset.sum_eq_single j]
  · rw [iteratedDeriv_polyTerm, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      Complex.real_smul, Complex.ofReal_natCast]
    exact mul_div_cancel₀ (a j) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  · intro k _ hkj
    rw [iteratedDeriv_polyTerm]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, zero_smul]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero, zero_smul]
  · exact fun hj_mem ↦ absurd (Finset.mem_range.mpr hj) hj_mem

private lemma iteratedDeriv_nevanlinnaSmoothApprox_self {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (nevanlinnaSmoothApprox f a R (n + 1)) x =
      a n + iteratedDeriv n (bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 1))) x := by
  have hp : ContDiff ℝ n
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)
  have hb : ContDiff ℝ n (bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 1))) :=
    contDiff_bromwichHalfPlane (hasHalfPlaneDecay_nevanlinnaAuxG hf n) (lt_add_one R⁻¹)
  change iteratedDeriv n ((fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (a k / (k.factorial : ℂ)) * (t : ℂ) ^ k) +
    bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 1))) x = _
  rw [iteratedDeriv_add hp.contDiffAt hb.contDiffAt, iteratedDeriv_sum_polyTerm_self]

private lemma norm_iteratedDeriv_nevanlinnaSmoothApprox_le {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖iteratedDeriv n (nevanlinnaSmoothApprox f a R (n + 1)) x‖ ≤
      (n.factorial : ℝ) * A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) * Real.exp (x / R) := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, hA, hσ, _, _⟩
  rw [iteratedDeriv_nevanlinnaSmoothApprox_self hf n x]
  have ha_le : ‖a n‖ ≤ (n.factorial : ℝ) * A * σ ^ n * Real.exp (x / R) := by
    calc ‖a n‖ ≤ A * σ ^ n * (n.factorial : ℝ) := hf.norm_coeff_le n
      _ = (n.factorial : ℝ) * A * σ ^ n * 1 := by ring
      _ ≤ (n.factorial : ℝ) * A * σ ^ n * Real.exp (x / R) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (div_nonneg hx hR.le)) (by positivity)
  have hb_le := norm_iteratedDeriv_bromwich_nevanlinnaAuxG_le hf n x
  calc ‖a n + iteratedDeriv n (bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 1))) x‖
      ≤ ‖a n‖ + ‖iteratedDeriv n (bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 1))) x‖ :=
        norm_add_le _ _
    _ ≤ (n.factorial : ℝ) * A * σ ^ n * Real.exp (x / R) +
          (A * R * σ ^ (n + 1) * ((n + 1).factorial : ℝ) / 2) * Real.exp (x / R) :=
        add_le_add ha_le hb_le
    _ = (n.factorial : ℝ) * A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) * Real.exp (x / R) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

private noncomputable def nevanlinnaCoeff (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℝ)
    (c : ℝ) (n : ℕ) : ℂ :=
  if c ≤ 0 then a n / (n.factorial : ℂ)
  else iteratedDeriv n (nevanlinnaRealBorel f a R) c / (n.factorial : ℂ)

private noncomputable def nevanlinnaLocalSeries (f : ℂ → ℂ) (a : ℕ → ℂ) (R : ℝ)
    (c : ℝ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, nevanlinnaCoeff f a R c n * (t - (c : ℂ)) ^ n

private lemma iteratedDeriv_nevanlinnaSmoothApprox_eq_coeff {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) {c : ℝ} (hc : 0 ≤ c) {n k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (nevanlinnaSmoothApprox f a R (n + 2)) c =
      (k.factorial : ℂ) * nevanlinnaCoeff f a R c k := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hp : ContDiff ℝ k
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 2), (a j / (j.factorial : ℂ)) * (t : ℂ) ^ j) :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow j)
    have hG : HasHalfPlaneDecay R⁻¹ (n + 1) (nevanlinnaAuxG f a (n + 2)) :=
      hasHalfPlaneDecay_nevanlinnaAuxG hf (n + 1)
    have hb : ContDiff ℝ k (bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 2))) :=
      (contDiff_bromwichHalfPlane hG (lt_add_one R⁻¹)).of_le
        (by exact_mod_cast (by omega : k ≤ n + 1))
    change iteratedDeriv k ((fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 2),
        (a j / (j.factorial : ℂ)) * (t : ℂ) ^ j) +
      bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a (n + 2))) 0 = _
    rw [iteratedDeriv_add hp.contDiffAt hb.contDiffAt,
      iteratedDeriv_sum_polyTerm_zero_of_le a (by omega),
      iteratedDeriv_bromwichHalfPlane hG (lt_add_one R⁻¹) (by omega) 0,
      bromwichHalfPlane_eq_zero_of_nonpos
        ((show HasHalfPlaneDecay R⁻¹ ((n + 1 - k) + k) (nevanlinnaAuxG f a (n + 2)) by
          simpa [Nat.sub_add_cancel (by omega : k ≤ n + 1)] using hG).pow_mul.mono_order
          (Nat.zero_le _))
        (lt_add_one R⁻¹) le_rfl,
      add_zero]
    simp [nevanlinnaCoeff, mul_div_cancel₀ _ hfac]
  · have hev : nevanlinnaRealBorel f a R =ᶠ[𝓝 c] nevanlinnaSmoothApprox f a R (n + 2) :=
      Eventually.mono (Ioi_mem_nhds hc_pos) fun u (hu : 0 < u) ↦
        nevanlinnaRealBorel_eq_smoothApprox hf (n + 1) hu.le
    rw [← hev.iteratedDeriv_eq k]
    simp [nevanlinnaCoeff, not_le.mpr hc_pos, mul_div_cancel₀ _ hfac]

private lemma norm_nevanlinnaCoeff_le {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ‖nevanlinnaCoeff f a R c n‖ ≤
      A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) * Real.exp (c / R) := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, hA, hσ, _, _⟩
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [nevanlinnaCoeff, le_rfl, ↓reduceIte, zero_div, Real.exp_zero, mul_one]
    rw [norm_div, Complex.norm_natCast]
    calc ‖a n‖ / (n.factorial : ℝ)
        ≤ (A * σ ^ n * (n.factorial : ℝ)) / (n.factorial : ℝ) := by
          gcongr; exact hf.norm_coeff_le n
      _ = A * σ ^ n * 1 := by field_simp [hfac]
      _ ≤ A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith [show 0 ≤ R * σ * (n + 1 : ℝ) / 2 by positivity]) (by positivity)
  · have hev : nevanlinnaRealBorel f a R =ᶠ[𝓝 c] nevanlinnaSmoothApprox f a R (n + 1) :=
      Eventually.mono (Ioi_mem_nhds hc_pos) fun u (hu : 0 < u) ↦
        nevanlinnaRealBorel_eq_smoothApprox hf n hu.le
    simp only [nevanlinnaCoeff, not_le.mpr hc_pos, ↓reduceIte]
    rw [hev.iteratedDeriv_eq n, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    calc ‖iteratedDeriv n (nevanlinnaSmoothApprox f a R (n + 1)) c‖
        ≤ (n.factorial : ℝ) * A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) * Real.exp (c / R) :=
          norm_iteratedDeriv_nevanlinnaSmoothApprox_le hf n hc
      _ = A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) * Real.exp (c / R) * (n.factorial : ℝ) := by
          ring

private lemma nevanlinnaLocalSeries_ofReal_eq {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hcy : |y - c| < σ⁻¹) :
    nevanlinnaLocalSeries f a R c (y : ℂ) = nevanlinnaRealBorel f a R y := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, hA, hσ, _, _⟩
  have hball_mem : (y : ℂ) ∈ Metric.ball (c : ℂ) σ⁻¹ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hcy
  have hser := differentiableOn_powerSeries_ball (c := nevanlinnaCoeff f a R c) (x₀ := (c : ℂ))
    (C₁ := A * Real.exp (c / R)) (C₂ := A * Real.exp (c / R) * (R * σ / 2)) hσ
    (fun n ↦ (norm_nevanlinnaCoeff_le hf hc n).trans_eq (by ring))
  have hhasSum : HasSum (fun n : ℕ ↦ nevanlinnaCoeff f a R c n * ((y : ℂ) - (c : ℂ)) ^ n)
      (nevanlinnaLocalSeries f a R c (y : ℂ)) := hser.2 (y : ℂ) hball_mem
  rcases eq_or_ne c y with rfl | hne
  · have h0 : HasSum (fun n : ℕ ↦ nevanlinnaCoeff f a R c n * ((c : ℂ) - (c : ℂ)) ^ n)
        (nevanlinnaCoeff f a R c 0) := by
      convert hasSum_ite_eq (0 : ℕ) (nevanlinnaCoeff f a R c 0) using 1
      ext k; cases k <;> simp
    rw [hhasSum.unique h0]
    have hcoeff0 := iteratedDeriv_nevanlinnaSmoothApprox_eq_coeff hf hc (n := 0) (k := 0) le_rfl
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at hcoeff0
    rw [← hcoeff0, ← nevanlinnaRealBorel_eq_smoothApprox hf 1 hc]
  · have hu : UniqueDiffOn ℝ (uIcc c y) := uniqueDiffOn_uIcc hne
    set M : ℝ := A * Real.exp (max c y / R)
    set q : ℝ := σ * |y - c|
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq1 : q < 1 := (mul_lt_mul_of_pos_left hcy hσ).trans_eq (mul_inv_cancel₀ hσ.ne')
    have htend0 : Tendsto
        (fun n : ℕ ↦ (M * (n + 1 : ℝ) + M * (R * σ / 2) * ((n + 1 : ℝ) * (n + 2 : ℝ))) *
          q ^ (n + 1)) atTop (𝓝 0) := by
      have hnr : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
      have hsq : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2) * q ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 hnr
      have hlin : Summable (fun m : ℕ ↦ (m : ℝ) * q ^ m) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnr
      have hcomb : Summable (fun m : ℕ ↦
          (M * (m : ℝ) + M * (R * σ / 2) * ((m : ℝ) * ((m : ℝ) + 1))) * q ^ m) := by
        refine ((hlin.mul_left (M + M * (R * σ / 2))).add
          (hsq.mul_left (M * (R * σ / 2)))).congr fun m ↦ ?_
        ring
      exact (hcomb.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp; push_cast; ring
    have htend_part : Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
          nevanlinnaCoeff f a R c k * ((y : ℂ) - (c : ℂ)) ^ k)
        atTop (𝓝 (nevanlinnaRealBorel f a R y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend0
      let F : ℝ → ℂ := nevanlinnaSmoothApprox f a R (n + 2)
      have hF_cd : ContDiff ℝ (n + 1 : ℕ) F := contDiff_nevanlinnaSmoothApprox hf (n + 1)
      have hFy : F y = nevanlinnaRealBorel f a R y :=
        (nevanlinnaRealBorel_eq_smoothApprox hf (n + 1) hy).symm
      have htaylor_eq : taylorWithinEval F n (uIcc c y) c y =
          ∑ k ∈ Finset.range (n + 1),
            nevanlinnaCoeff f a R c k * ((y : ℂ) - (c : ℂ)) ^ k := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcd_at : ContDiffAt ℝ k F c :=
          (hF_cd.of_le (by exact_mod_cast Nat.le_succ_of_le hkn)).contDiffAt
        rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd_at left_mem_uIcc,
          iteratedDeriv_nevanlinnaSmoothApprox_eq_coeff hf hc hkn, Complex.real_smul]
        push_cast
        have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        field_simp [hfac]
      have hrem_int := taylor_integral_remainder (x₀ := c) (x := y) (n := n) hF_cd.contDiffOn
      rw [hFy, htaylor_eq] at hrem_int
      rw [norm_sub_rev, hrem_int]
      have hconst_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := y)
        (f := fun t : ℝ ↦ ((y - t) ^ n / (n.factorial : ℝ)) •
          iteratedDerivWithin (n + 1) F (uIcc c y) t)
        (C := (|y - c| ^ n / (n.factorial : ℝ)) *
          (((n + 1).factorial : ℝ) * A * σ ^ (n + 1) *
            (1 + R * σ * ((n + 1 : ℕ) + 1 : ℝ) / 2) * Real.exp (max c y / R)))
        fun t ht ↦ by
          have ht_mem : t ∈ uIcc c y := uIoc_subset_uIcc ht
          have ht_nn : 0 ≤ t := (le_min hc hy).trans ht_mem.1
          have ht_le : t ≤ max c y := ht_mem.2
          rw [iteratedDerivWithin_eq_iteratedDeriv hu hF_cd.contDiffAt ht_mem, norm_smul,
            Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
          have hyt : |y - t| ≤ |y - c| := by
            rw [Set.uIcc] at ht_mem
            cases le_total c y with
            | inl hcy_le =>
              rw [min_eq_left hcy_le, max_eq_right hcy_le] at ht_mem
              rw [abs_of_nonneg (sub_nonneg.mpr ht_mem.2), abs_of_nonneg (sub_nonneg.mpr hcy_le)]
              linarith [ht_mem.1]
            | inr hyc_le =>
              rw [min_eq_right hyc_le, max_eq_left hyc_le] at ht_mem
              rw [abs_of_nonpos (sub_nonpos.mpr ht_mem.1), abs_of_nonpos (sub_nonpos.mpr hyc_le)]
              linarith [ht_mem.2]
          have hcoef_nn : 0 ≤ ((n + 1).factorial : ℝ) * A * σ ^ (n + 1) *
              (1 + R * σ * ((n + 1 : ℕ) + 1 : ℝ) / 2) := by positivity
          refine mul_le_mul (by gcongr) ?_ (norm_nonneg _) (by positivity)
          exact (norm_iteratedDeriv_nevanlinnaSmoothApprox_le hf (n + 1) ht_nn).trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht_le hR.le)) hcoef_nn)
      refine hconst_int.trans_eq ?_
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      dsimp [M, q]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
      field_simp [hfac]
      ring
    exact tendsto_nhds_unique
      (hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) htend_part

private lemma nevanlinnaLocalSeries_eqOn_inter {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    EqOn (nevanlinnaLocalSeries f a R x₁) (nevanlinnaLocalSeries f a R x₂)
      (Metric.ball (x₁ : ℂ) σ⁻¹ ∩ Metric.ball (x₂ : ℂ) σ⁻¹) := by
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · exact fun _ _ ↦ rfl
  intro t ht
  have hσ : 0 < σ := (hasNevanlinnaRemainder_iff.mp hf).2.2.1
  let U : Set ℂ := Metric.ball (x₁ : ℂ) σ⁻¹ ∩ Metric.ball (x₂ : ℂ) σ⁻¹
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hU_pre : IsPreconnected U :=
    ((convex_ball (x₁ : ℂ) σ⁻¹).inter (convex_ball (x₂ : ℂ) σ⁻¹)).isPreconnected
  have hdiff₁ : DifferentiableOn ℂ (nevanlinnaLocalSeries f a R x₁) U :=
    (differentiableOn_powerSeries_ball (c := nevanlinnaCoeff f a R x₁) (x₀ := (x₁ : ℂ))
      (C₁ := A * Real.exp (x₁ / R)) (C₂ := A * Real.exp (x₁ / R) * (R * σ / 2)) hσ
      (fun n ↦ (norm_nevanlinnaCoeff_le hf hx₁ n).trans_eq (by ring))).1.mono inter_subset_left
  have hdiff₂ : DifferentiableOn ℂ (nevanlinnaLocalSeries f a R x₂) U :=
    (differentiableOn_powerSeries_ball (c := nevanlinnaCoeff f a R x₂) (x₀ := (x₂ : ℂ))
      (C₁ := A * Real.exp (x₂ / R)) (C₂ := A * Real.exp (x₂ / R) * (R * σ / 2)) hσ
      (fun n ↦ (norm_nevanlinnaCoeff_le hf hx₂ n).trans_eq (by ring))).1.mono inter_subset_right
  set m : ℝ := (x₁ + x₂) / 2
  have hm_pos : 0 < m := by
    dsimp [m]
    rcases hx₁.eq_or_lt with rfl | hx₁_pos
    · have : 0 < x₂ := hx₂.lt_of_ne hne; linarith
    · linarith
  have hdist_lt : |x₁ - x₂| < 2 * σ⁻¹ := by
    have h1 : ‖t - (x₁ : ℂ)‖ < σ⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using ht.1
    have h2 : ‖t - (x₂ : ℂ)‖ < σ⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using ht.2
    calc |x₁ - x₂| = ‖((x₁ : ℂ) - (x₂ : ℂ))‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖(t - (x₂ : ℂ)) - (t - (x₁ : ℂ))‖ := by abel_nf
      _ ≤ ‖t - (x₂ : ℂ)‖ + ‖t - (x₁ : ℂ)‖ := norm_sub_le _ _
      _ < σ⁻¹ + σ⁻¹ := add_lt_add h2 h1
      _ = 2 * σ⁻¹ := (two_mul _).symm
  have hm1 : |m - x₁| < σ⁻¹ := by
    have : m - x₁ = -(x₁ - x₂) / 2 := by dsimp [m]; ring
    rw [this, abs_div, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  have hm2 : |m - x₂| < σ⁻¹ := by
    have : m - x₂ = (x₁ - x₂) / 2 := by dsimp [m]; ring
    rw [this, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  have hmU : (m : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;>
      simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ),
      nevanlinnaLocalSeries f a R x₁ z = nevanlinnaLocalSeries f a R x₂ z := by
    let seq : ℕ → ℂ := fun k ↦ ((m + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
    have hseq_ne : ∀ k : ℕ, seq k ≠ (m : ℂ) := fun k h ↦ by
      have hr := Complex.ofReal_injective h
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (m : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_ne⟩
      have hreal : Tendsto (fun k : ℕ ↦ m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    set ε : ℝ := min (σ⁻¹ - |m - x₁|) (σ⁻¹ - |m - x₂|)
    have hε : 0 < ε := lt_min (sub_pos.mpr hm1) (sub_pos.mpr hm2)
    have hev : ∀ᶠ k : ℕ in atTop,
        nevanlinnaLocalSeries f a R x₁ (seq k) = nevanlinnaLocalSeries f a R x₂ (seq k) := by
      have hlt_ev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
      filter_upwards [hlt_ev] with k hk
      set y : ℝ := m + 1 / ((k : ℝ) + 1)
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hy0 : 0 ≤ y := by dsimp [y]; positivity
      have hy1 : |y - x₁| < σ⁻¹ := by
        have hstep : |y - x₁| ≤ |m - x₁| + 1 / ((k : ℝ) + 1) := by
          have : y - x₁ = (m - x₁) + 1 / ((k : ℝ) + 1) := by dsimp [y]; ring
          rw [this]
          exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hk_pos])
        linarith [hk.trans_le (min_le_left _ _)]
      have hy2 : |y - x₂| < σ⁻¹ := by
        have hstep : |y - x₂| ≤ |m - x₂| + 1 / ((k : ℝ) + 1) := by
          have : y - x₂ = (m - x₂) + 1 / ((k : ℝ) + 1) := by dsimp [y]; ring
          rw [this]
          exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hk_pos])
        linarith [hk.trans_le (min_le_right _ _)]
      dsimp only [seq]
      rw [nevanlinnaLocalSeries_ofReal_eq hf hx₁ hy0 hy1,
        nevanlinnaLocalSeries_ofReal_eq hf hx₂ hy0 hy2]
    exact hseq_tend.frequently hev.frequently
  exact (hdiff₁.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hdiff₂.analyticOnNhd hU_open) hU_pre hmU hfreq ht

private lemma borelLaplaceSumℂ_eq_add_mul_deriv {g : ℂ → ℂ} {δ M₀ M₁ σ : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hg : DifferentiableOn ℂ g (borelStrip δ))
    (hg_exp : ∀ ξ ≥ (0 : ℝ), ‖g (ξ : ℂ)‖ ≤ M₀ * Real.exp (σ * ξ))
    (hg'_exp : ∀ ξ ≥ (0 : ℝ), ‖deriv g (ξ : ℂ)‖ ≤ M₁ * Real.exp (σ * ξ))
    (hz : z ∈ laplaceHalfPlane σ) :
    borelLaplaceSumℂ g z = g 0 + z * borelLaplaceSumℂ (deriv g) z := by
  let h : ℂ → ℂ := fun u ↦ g u - g 0
  have hh_deriv : ∀ u ∈ borelStrip δ, deriv h u = deriv g u := fun u hu ↦ by
    have ha := hg.differentiableAt ((isOpen_borelStrip δ).mem_nhds hu)
    simp [h, (ha.hasDerivAt.sub_const (g 0)).deriv]
  have hibp := integral_cexp_neg_mul_deriv_of_zero (w := z⁻¹) hδ
    (hg.sub_const (g 0)) (sub_self (g 0))
    (fun ξ hξ ↦ by
      calc ‖h (ξ : ℂ)‖ ≤ ‖g (ξ : ℂ)‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M₀ * Real.exp (σ * ξ) + ‖g 0‖ * Real.exp (σ * ξ) :=
            add_le_add (hg_exp ξ hξ)
              (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hσ hξ)))
        _ = (M₀ + ‖g 0‖) * Real.exp (σ * ξ) := by ring)
    (fun ξ hξ ↦ by rw [hh_deriv (ξ : ℂ) (ofReal_mem_borelStrip hδ hξ)]; exact hg'_exp ξ hξ)
    hz.2
  have hg_cont : ContinuousOn (fun ξ : ℝ ↦ g (ξ : ℂ)) (Ioi 0) :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn fun ξ hξ ↦
      ofReal_mem_borelStrip hδ hξ.le
  have hsub := borelLaplaceSumℂ_sub (B₂ := fun _ ↦ g 0) (M₂ := ‖g 0‖)
    (hg_cont.aestronglyMeasurable measurableSet_Ioi) (fun ξ hξ ↦ hg_exp ξ hξ.le)
    continuous_const.aestronglyMeasurable
    (fun ξ hξ ↦ le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hσ hξ.le)))
    hz
  rw [borelLaplaceSumℂ_const (g 0) (laplaceHalfPlane_mono hσ hz)] at hsub
  have hL : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * h (ξ : ℂ)) =
      z * (borelLaplaceSumℂ g z - g 0) := by
    have heq : (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * h (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * (g - fun _ : ℂ ↦ g 0) (ξ : ℂ) := by
      ext ξ; simp [h, div_eq_mul_inv, mul_comm]
    rw [heq, ← hsub, borelLaplaceSumℂ_apply]; field_simp [hz.1]
  have hR : (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z⁻¹ * ξ) * deriv h (ξ : ℂ)) =
      z * borelLaplaceSumℂ (deriv g) z := by
    rw [borelLaplaceSumℂ_apply]
    have hset : EqOn (fun ξ : ℝ ↦ Complex.exp (-z⁻¹ * ξ) * deriv h (ξ : ℂ))
        (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * deriv g (ξ : ℂ)) (Ioi 0) := by
      intro ξ hξ; dsimp only
      rw [hh_deriv (ξ : ℂ) (ofReal_mem_borelStrip hδ hξ.le)]
      simp [div_eq_mul_inv, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hset]; field_simp [hz.1]
  rw [hR, hL] at hibp
  have hmul : borelLaplaceSumℂ g z - g 0 = z * borelLaplaceSumℂ (deriv g) z := by
    calc borelLaplaceSumℂ g z - g 0 = z⁻¹ * (z * (borelLaplaceSumℂ g z - g 0)) := by
          field_simp [hz.1]
      _ = z * borelLaplaceSumℂ (deriv g) z := hibp.symm
  linear_combination hmul

private lemma borelLaplaceSumℂ_sub_sum_iteratedDeriv_zero {B : ℂ → ℂ} {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hB : DifferentiableOn ℂ B (borelStrip δ))
    (hB_exp : ∀ (m : ℕ), ∃ M ≥ 0, ∀ ξ ≥ (0 : ℝ), ‖iteratedDeriv m B (ξ : ℂ)‖ ≤ M * Real.exp (σ * ξ))
    (N : ℕ) {z : ℂ} (hz : z ∈ laplaceHalfPlane σ) :
    borelLaplaceSumℂ B z - ∑ k ∈ Finset.range N, iteratedDeriv k B 0 * z ^ k =
      z ^ N * borelLaplaceSumℂ (iteratedDeriv N B) z := by
  have hdiff_iter : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m B) (borelStrip δ) := by
    intro m
    induction m with
    | zero => simpa using hB
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv (isOpen_borelStrip δ)
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨M₀, _, h0⟩ := hB_exp N
    obtain ⟨M₁, _, h1⟩ := hB_exp (N + 1)
    have hstep := borelLaplaceSumℂ_eq_add_mul_deriv hδ hσ (hdiff_iter N) h0
      (fun ξ hξ ↦ by rw [← iteratedDeriv_succ]; exact h1 ξ hξ) hz
    rw [← iteratedDeriv_succ] at hstep
    rw [Finset.sum_range_succ, ← sub_sub, ih, hstep]
    ring

private lemma add_one_mul_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (N + 1 : ℝ) * q ^ N ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [inv_eq_one_div, le_div_iff₀ h1q]
  have hle_sum : (N + 1 : ℝ) * q ^ N ≤ ∑ k ∈ Finset.range (N + 1), q ^ k := by
    rw [show (N + 1 : ℝ) * q ^ N = ∑ _ ∈ Finset.range (N + 1), q ^ N by simp]
    exact Finset.sum_le_sum fun k hk ↦
      pow_le_pow_of_le_one hq0 hq1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  calc ((N + 1 : ℝ) * q ^ N) * (1 - q)
      ≤ (∑ k ∈ Finset.range (N + 1), q ^ k) * (1 - q) :=
        mul_le_mul_of_nonneg_right hle_sum h1q.le
    _ = 1 - q ^ (N + 1) := geom_sum_mul_neg q (N + 1)
    _ ≤ 1 := by linarith [pow_nonneg hq0 (N + 1)]

private lemma norm_iteratedDeriv_le_of_nevanlinnaStrip_exp {B : ℂ → ℂ} {R σ'' σ₁ K : ℝ}
    (hR : 0 < R) (hσ'' : 0 < σ'') (hσ''₁ : σ'' < σ₁) (hK : 0 ≤ K)
    (hB_diff : DifferentiableOn ℂ B (nevanlinnaStrip σ''⁻¹))
    (hB_bound : ∀ t ∈ nevanlinnaStrip σ''⁻¹, ‖B t‖ ≤ K * Real.exp (‖t‖ / R))
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖iteratedDeriv m B (x : ℂ)‖ ≤
      (K * Real.exp ((σ₁ * R)⁻¹)) * σ₁ ^ m * (m.factorial : ℝ) * Real.exp (R⁻¹ * x) := by
  have hσ₁ : 0 < σ₁ := hσ''.trans hσ''₁
  set M₀ : ℝ := K * Real.exp ((σ₁ * R)⁻¹)
  have hsub_cl : Metric.closedBall (x : ℂ) σ₁⁻¹ ⊆ nevanlinnaStrip σ''⁻¹ := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    exact mem_nevanlinnaStrip_iff.mpr ⟨x, hx, hu.trans_lt (inv_strictAnti₀ hσ'' hσ''₁)⟩
  have hdcc : DiffContOnCl ℂ B (Metric.ball (x : ℂ) σ₁⁻¹) :=
    ⟨hB_diff.mono (Metric.ball_subset_closedBall.trans hsub_cl),
      hB_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub_cl)⟩
  have hsph : ∀ z ∈ Metric.sphere (x : ℂ) σ₁⁻¹, ‖B z‖ ≤ M₀ * Real.exp (R⁻¹ * x) := by
    intro z hz
    have hzn : ‖z‖ ≤ x + σ₁⁻¹ := by
      have hzx : ‖z - (x : ℂ)‖ = σ₁⁻¹ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      calc ‖z‖ = ‖(x : ℂ) + (z - (x : ℂ))‖ := by abel_nf
        _ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := norm_add_le _ _
        _ = x + σ₁⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hx, hzx]
    calc ‖B z‖ ≤ K * Real.exp (‖z‖ / R) :=
          hB_bound z (hsub_cl (Metric.sphere_subset_closedBall hz))
      _ ≤ K * Real.exp ((x + σ₁⁻¹) / R) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hzn hR.le)) hK
      _ = M₀ * Real.exp (R⁻¹ * x) := by
          dsimp [M₀]
          rw [add_div, Real.exp_add, show x / R = R⁻¹ * x by ring,
            show σ₁⁻¹ / R = (σ₁ * R)⁻¹ by rw [div_eq_mul_inv, mul_inv_rev, mul_comm]]
          ring
  calc ‖iteratedDeriv m B (x : ℂ)‖
      ≤ (m.factorial : ℝ) * (M₀ * Real.exp (R⁻¹ * x)) / (σ₁⁻¹) ^ m :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (inv_pos.mpr hσ₁) hdcc hsph
    _ = M₀ * σ₁ ^ m * (m.factorial : ℝ) * Real.exp (R⁻¹ * x) := by
        rw [inv_pow, div_inv_eq_mul]; ring

end PrivateHelpers

/-! ### Forward Theorem, Uniqueness, and Converse -/

section MainTheorems

/-- **Nevanlinna–Sokal Forward Theorem**: if $f$ satisfies `HasNevanlinnaRemainder f a R A σ`,
there exists a holomorphic function $B$ on the rounded strip `nevanlinnaStrip σ⁻¹` that sums the
formal Borel series on $B(0, \sigma^{-1})$, obeys uniform $O(\mathrm{e}^{\|t\| / R})$ growth on
every shrunken rounded strip `nevanlinnaStrip σ'⁻¹` ($\sigma' > \sigma$), and recovers $f$ on
`laplaceHalfPlane R⁻¹` via an absolutely convergent Borel–Laplace integral. -/
theorem nevanlinnaSokal_forward {f : ℂ → ℂ} {a : ℕ → ℂ} {R A σ : ℝ}
    (hf : HasNevanlinnaRemainder f a R A σ) :
    ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B (nevanlinnaStrip σ⁻¹) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) σ⁻¹,
        HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * a n) (B t)) ∧
      (∀ σ' : ℝ, σ < σ' → ∃ K ≥ 0,
        ∀ t ∈ nevanlinnaStrip σ'⁻¹, ‖B t‖ ≤ K * Real.exp (‖t‖ / R)) ∧
      (∀ z ∈ laplaceHalfPlane R⁻¹,
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-((t : ℂ) / z)) * B (t : ℂ)) (Ioi 0) ∧
          borelLaplaceSumℂ B z = f z) := by
  rcases hasNevanlinnaRemainder_iff.mp hf with ⟨hR, hA, hσ, _, _⟩
  let B : ℂ → ℂ := fun t ↦ nevanlinnaLocalSeries f a R (max t.re 0) t
  have hB_eq_local : ∀ {x : ℝ} (hx : 0 ≤ x) {t : ℂ} (ht : t ∈ Metric.ball (x : ℂ) σ⁻¹),
      B t = nevanlinnaLocalSeries f a R x t := by
    intro x hx t ht
    have ht_max : t ∈ Metric.ball ((max t.re 0 : ℝ) : ℂ) σ⁻¹ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact mem_nevanlinnaStrip_iff_norm_sub_max_re_zero_lt.mp
        (ball_ofReal_subset_nevanlinnaStrip hx ht)
    exact nevanlinnaLocalSeries_eqOn_inter hf (le_max_right _ _) hx ⟨ht_max, ht⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases mem_nevanlinnaStrip_iff.mp ht with ⟨x, hx, htx⟩
    have ht_ball : t ∈ Metric.ball (x : ℂ) σ⁻¹ := by
      simpa [Metric.mem_ball, dist_eq_norm] using htx
    have hloc_diff : DifferentiableAt ℂ (nevanlinnaLocalSeries f a R x) t :=
      (differentiableOn_powerSeries_ball (c := nevanlinnaCoeff f a R x) (x₀ := (x : ℂ))
        (C₁ := A * Real.exp (x / R)) (C₂ := A * Real.exp (x / R) * (R * σ / 2)) hσ
        (fun n ↦ (norm_nevanlinnaCoeff_le hf hx n).trans_eq (by ring))).1.differentiableAt
        (Metric.isOpen_ball.mem_nhds ht_ball)
    have hev : B =ᶠ[𝓝 t] nevanlinnaLocalSeries f a R x :=
      Eventually.mono (Metric.isOpen_ball.mem_nhds ht_ball) fun u hu ↦ hB_eq_local hx hu
    exact (hev.differentiableAt_iff.mpr hloc_diff).differentiableWithinAt
  · intro t ht
    have h0 : B t = borelTransformℂ a t := by
      rw [hB_eq_local (x := 0) le_rfl (by simpa using ht)]
      simp only [nevanlinnaLocalSeries, nevanlinnaCoeff, le_rfl, ↓reduceIte, Complex.ofReal_zero,
        sub_zero, borelTransformℂ_apply]
      congr 1 with n
      ring
    rw [h0]
    exact hf.hasSum_borelTransformℂ ht
  · intro σ' hσσ'
    have hσ' : 0 < σ' := hσ.trans hσσ'
    set r : ℝ := σ / σ'
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := (div_lt_one hσ').mpr hσσ'
    let u : ℕ → ℝ := fun n ↦ A * (1 + R * σ * (n + 1 : ℝ) / 2) * r ^ n
    have hu_sum : Summable u :=
      (summable_linear_geometric hr0 hr1 A (A * (R * σ / 2))).congr fun n ↦ by dsimp [u]; ring
    have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by dsimp [u]; positivity
    refine ⟨∑' n : ℕ, u n, tsum_nonneg hu_nn, fun t ht ↦ ?_⟩
    obtain ⟨hx0, hx_norm, htx⟩ := max_re_zero_spec_of_mem_nevanlinnaStrip ht
    set x : ℝ := max t.re 0
    have hterm_le : ∀ n : ℕ,
        ‖nevanlinnaCoeff f a R x n * (t - (x : ℂ)) ^ n‖ ≤ u n * Real.exp (x / R) := by
      intro n
      rw [norm_mul, norm_pow]
      calc ‖nevanlinnaCoeff f a R x n‖ * ‖t - (x : ℂ)‖ ^ n
          ≤ (A * σ ^ n * (1 + R * σ * (n + 1 : ℝ) / 2) * Real.exp (x / R)) * (σ'⁻¹) ^ n :=
            mul_le_mul (norm_nevanlinnaCoeff_le hf hx0 n)
              (pow_le_pow_left₀ (norm_nonneg _) htx.le n) (by positivity) (by positivity)
        _ = u n * Real.exp (x / R) := by
            dsimp [u, r]
            rw [div_eq_mul_inv σ σ', mul_pow]
            ring
    calc ‖B t‖ = ‖∑' n : ℕ, nevanlinnaCoeff f a R x n * (t - (x : ℂ)) ^ n‖ := rfl
      _ ≤ ∑' n : ℕ, ‖nevanlinnaCoeff f a R x n * (t - (x : ℂ)) ^ n‖ :=
          norm_tsum_le_tsum_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
            (hu_sum.mul_right _))
      _ ≤ ∑' n : ℕ, u n * Real.exp (x / R) :=
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
            (hu_sum.mul_right _)).tsum_le_tsum hterm_le (hu_sum.mul_right _)
      _ = (∑' n : ℕ, u n) * Real.exp (x / R) := tsum_mul_right
      _ ≤ (∑' n : ℕ, u n) * Real.exp (‖t‖ / R) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx_norm hR.le))
            (tsum_nonneg hu_nn)
  · intro z hz
    have hB_real : ∀ ξ ≥ (0 : ℝ), B (ξ : ℂ) = nevanlinnaRealBorel f a R ξ := by
      intro ξ hξ
      have hξ_mem : (ξ : ℂ) ∈ Metric.ball (ξ : ℂ) σ⁻¹ := Metric.mem_ball_self (inv_pos.mpr hσ)
      rw [hB_eq_local hξ hξ_mem]
      exact nevanlinnaLocalSeries_ofReal_eq hf hξ hξ (by simp [inv_pos.mpr hσ])
    set w : ℂ := z⁻¹
    have hw : R⁻¹ < w.re := hz.2
    have hw_pos : 0 < w.re := (inv_pos.mpr hR).trans hw
    have hG1 : HasHalfPlaneDecay R⁻¹ 0 (nevanlinnaAuxG f a 1) :=
      hasHalfPlaneDecay_nevanlinnaAuxG hf 0
    have hγ₀ : R⁻¹ < R⁻¹ + 1 := lt_add_one R⁻¹
    have hi_a0 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * a 0) (Ioi 0) := by
      have ha : (-w).re < 0 := by simpa using hw_pos
      exact (integrableOn_exp_mul_complex_Ioi ha 0).mul_const (a 0)
    have hi_b1 : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) *
          bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a 1) t) (Ioi 0) :=
      (integrableOn_cexp_neg_mul_bromwichHalfPlane hG1 hγ₀ hw).mono_set Ioi_subset_Ici_self
    have hcongr_int : EqOn
        (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * a 0 +
          Complex.exp (-w * (t : ℂ)) * bromwichHalfPlane (R⁻¹ + 1) (nevanlinnaAuxG f a 1) t)
        (fun t : ℝ ↦ Complex.exp (-((t : ℂ) / z)) * B (t : ℂ)) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [hB_real t ht.le, show -((t : ℂ) / z) = -w * (t : ℂ) by dsimp [w]; ring]
      dsimp [nevanlinnaRealBorel]
      ring
    refine ⟨(hi_a0.add hi_b1).congr_fun hcongr_int measurableSet_Ioi, ?_⟩
    rw [borelLaplaceSumℂ_apply, ← setIntegral_congr_fun measurableSet_Ioi hcongr_int,
      integral_add hi_a0 hi_b1, integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hG1 hγ₀ hw]
    have ha0_val : (∫ t in Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * a 0) = a 0 * w⁻¹ := by
      rw [integral_mul_const]
      have := integral_cexp_neg_mul_pow_div_factorial hw_pos 0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        Nat.zero_add, pow_one] at this
      rw [this, mul_comm]
    rw [ha0_val]
    dsimp [nevanlinnaAuxG, w]
    simp only [Finset.sum_singleton, pow_zero, mul_one, inv_inv]
    field_simp [hz.1]
    ring

/-- **Nevanlinna–Sokal Uniqueness Theorem**: any two functions satisfying
`HasNevanlinnaRemainder` on `laplaceHalfPlane R⁻¹` with the same formal coefficient sequence $a$
coincide throughout `laplaceHalfPlane R⁻¹`. -/
theorem nevanlinnaSokal_unique {f₁ f₂ : ℂ → ℂ} {a : ℕ → ℂ} {R A₁ σ₁ A₂ σ₂ : ℝ}
    (hf₁ : HasNevanlinnaRemainder f₁ a R A₁ σ₁)
    (hf₂ : HasNevanlinnaRemainder f₂ a R A₂ σ₂) :
    EqOn f₁ f₂ (laplaceHalfPlane R⁻¹) := by
  obtain ⟨B₁, hB₁_diff, hB₁_sum, _, hB₁_rec⟩ := nevanlinnaSokal_forward hf₁
  obtain ⟨B₂, hB₂_diff, hB₂_sum, _, hB₂_rec⟩ := nevanlinnaSokal_forward hf₂
  set δ : ℝ := min σ₁⁻¹ σ₂⁻¹
  have hδ : 0 < δ := lt_min
    (inv_pos.mpr (hasNevanlinnaRemainder_iff.mp hf₁).2.2.1)
    (inv_pos.mpr (hasNevanlinnaRemainder_iff.mp hf₂).2.2.1)
  have hev : B₁ =ᶠ[𝓝 (0 : ℂ)] B₂ :=
    Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) fun w hw ↦
      (hB₁_sum w (Metric.ball_subset_ball (min_le_left _ _) hw)).unique
        (hB₂_sum w (Metric.ball_subset_ball (min_le_right _ _) hw))
  have hB_eq : EqOn B₁ B₂ (nevanlinnaStrip δ) :=
    ((hB₁_diff.mono (nevanlinnaStrip_mono (min_le_left _ _))).analyticOnNhd
      (isOpen_nevanlinnaStrip δ)).eqOn_of_preconnected_of_eventuallyEq
      ((hB₂_diff.mono (nevanlinnaStrip_mono (min_le_right _ _))).analyticOnNhd
        (isOpen_nevanlinnaStrip δ))
      (isPreconnected_nevanlinnaStrip δ) (zero_mem_nevanlinnaStrip hδ) hev
  intro z hz
  rw [← (hB₁_rec z hz).2, ← (hB₂_rec z hz).2, borelLaplaceSumℂ_apply, borelLaplaceSumℂ_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
  rw [hB_eq (ofReal_mem_nevanlinnaStrip hδ hξ.le)]

/-- **Nevanlinna–Sokal Converse Theorem**: if $B$ is holomorphic on `nevanlinnaStrip σ''⁻¹`
($0 < \sigma'' < \sigma$) and satisfies $\|B(t)\| \le K \mathrm{e}^{\|t\| / R}$ ($R > 0$,
$K \ge 0$), then `borelLaplaceSumℂ B` is holomorphic on `laplaceHalfPlane R⁻¹` and satisfies
`HasNevanlinnaRemainder` with coefficients $a_n = B^{(n)}(0)$ and Gevrey constant $\sigma$ on
every smaller tangent disk `laplaceHalfPlane R'⁻¹` ($0 < R' < R$). -/
theorem nevanlinnaSokal_converse {B : ℂ → ℂ} {R σ'' σ K : ℝ}
    (hR : 0 < R) (hσ'' : 0 < σ'') (hσσ : σ'' < σ) (hK : 0 ≤ K)
    (hB_diff : DifferentiableOn ℂ B (nevanlinnaStrip σ''⁻¹))
    (hB_bound : ∀ t ∈ nevanlinnaStrip σ''⁻¹, ‖B t‖ ≤ K * Real.exp (‖t‖ / R)) :
    DifferentiableOn ℂ (borelLaplaceSumℂ B) (laplaceHalfPlane R⁻¹) ∧
      ∀ R' : ℝ, 0 < R' → R' < R → ∃ A ≥ 0,
        HasNevanlinnaRemainder (borelLaplaceSumℂ B) (fun n ↦ iteratedDeriv n B 0) R' A σ := by
  have hσ : 0 < σ := hσ''.trans hσσ
  have hB_cont : ContinuousOn (fun ξ : ℝ ↦ B (ξ : ℂ)) (Ioi 0) :=
    hB_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun ξ hξ ↦
      ofReal_mem_nevanlinnaStrip (inv_pos.mpr hσ'') hξ.le
  have hB_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ B (ξ : ℂ)) (volume.restrict (Ioi 0)) :=
    hB_cont.aestronglyMeasurable measurableSet_Ioi
  have hB_real_exp : ∀ ξ > (0 : ℝ), ‖B (ξ : ℂ)‖ ≤ K * Real.exp (R⁻¹ * ξ) := by
    intro ξ hξ
    simpa [Complex.norm_real, Real.norm_of_nonneg hξ.le, div_eq_inv_mul] using
      hB_bound (ξ : ℂ) (ofReal_mem_nevanlinnaStrip (inv_pos.mpr hσ'') hξ.le)
  have hsum_diff : DifferentiableOn ℂ (borelLaplaceSumℂ B) (laplaceHalfPlane R⁻¹) :=
    differentiableOn_borelLaplaceSumℂ hB_meas hB_real_exp
  refine ⟨hsum_diff, fun R' hR'0 hR'R ↦ ?_⟩
  set σ₁ : ℝ := (σ'' + σ) / 2
  have hσ''₁ : σ'' < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁σ : σ₁ < σ := by dsimp [σ₁]; linarith
  have hσ₁ : 0 < σ₁ := hσ''.trans hσ''₁
  set M₀ : ℝ := K * Real.exp ((σ₁ * R)⁻¹)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hcauchy : ∀ (m : ℕ) (x : ℝ), 0 ≤ x →
      ‖iteratedDeriv m B (x : ℂ)‖ ≤ M₀ * σ₁ ^ m * (m.factorial : ℝ) * Real.exp (R⁻¹ * x) :=
    fun m _ hx ↦ norm_iteratedDeriv_le_of_nevanlinnaStrip_exp hR hσ'' hσ''₁ hK hB_diff hB_bound m hx
  set δ : ℝ := σ''⁻¹ / 2
  have hδ : 0 < δ := half_pos (inv_pos.mpr hσ'')
  have hB_strip : DifferentiableOn ℂ B (borelStrip δ) :=
    hB_diff.mono (borelStrip_half_subset_nevanlinnaStrip σ''⁻¹)
  have hdiff_iter : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m B) (borelStrip δ) := by
    intro m
    induction m with
    | zero => simpa using hB_strip
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv (isOpen_borelStrip δ)
  have hB_exp_all : ∀ m : ℕ, ∃ M ≥ 0, ∀ ξ ≥ (0 : ℝ),
      ‖iteratedDeriv m B (ξ : ℂ)‖ ≤ M * Real.exp (R⁻¹ * ξ) :=
    fun m ↦ ⟨M₀ * σ₁ ^ m * (m.factorial : ℝ), by positivity, hcauchy m⟩
  set α : ℝ := R'⁻¹ - R⁻¹
  have hα : 0 < α := sub_pos.mpr (inv_strictAnti₀ hR'0 hR'R)
  set q : ℝ := σ₁ / σ
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hσ).mpr hσ₁σ
  set A : ℝ := M₀ * (1 + α⁻¹ * σ₁) * (1 - q)⁻¹
  have hA0 : 0 ≤ A := by dsimp [A]; have : 0 < 1 - q := sub_pos.mpr hq1; positivity
  refine ⟨A, hA0, hasNevanlinnaRemainder_iff.mpr ⟨hR'0, hA0, hσ,
    hsum_diff.mono (laplaceHalfPlane_mono (inv_strictAnti₀ hR'0 hR'R).le), fun N z hz ↦ ?_⟩⟩
  have hzR : z ∈ laplaceHalfPlane R⁻¹ := laplaceHalfPlane_mono (inv_strictAnti₀ hR'0 hR'R).le hz
  have hrem_id := borelLaplaceSumℂ_sub_sum_iteratedDeriv_zero hδ (inv_pos.mpr hR).le hB_strip
    hB_exp_all N hzR
  have hstep := borelLaplaceSumℂ_eq_add_mul_deriv hδ (inv_pos.mpr hR).le (hdiff_iter N)
    (hcauchy N) (fun ξ hξ ↦ by rw [← iteratedDeriv_succ]; exact hcauchy (N + 1) ξ hξ) hzR
  rw [← iteratedDeriv_succ] at hstep
  have hz_cancel : z * borelLaplaceSumℂ (iteratedDeriv (N + 1) B) z =
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ) := by
    rw [borelLaplaceSumℂ_apply]; field_simp [hz.1]
  rw [hz_cancel] at hstep
  rw [hrem_id, hstep, norm_mul, norm_pow]
  have hint_norm : ‖∫ ξ in Ioi (0 : ℝ),
        Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ)‖ ≤
      α⁻¹ * M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ) := by
    have hdom : IntegrableOn
        (fun ξ : ℝ ↦ (M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ)) * Real.exp (-α * ξ))
        (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0).const_mul _
    calc ‖∫ ξ in Ioi (0 : ℝ),
            Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ)‖
        ≤ ∫ ξ in Ioi (0 : ℝ),
            (M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ)) * Real.exp (-α * ξ) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
          have hre : (-((ξ : ℂ) / z)).re = -(z⁻¹).re * ξ := by
            rw [div_eq_mul_inv, neg_mul, Complex.neg_re, mul_comm (ξ : ℂ), Complex.re_mul_ofReal]
          rw [norm_mul, Complex.norm_exp, hre]
          calc Real.exp (-(z⁻¹).re * ξ) * ‖iteratedDeriv (N + 1) B (ξ : ℂ)‖
              ≤ Real.exp (-R'⁻¹ * ξ) *
                  (M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ) * Real.exp (R⁻¹ * ξ)) :=
                mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hz.2]))
                  (hcauchy (N + 1) ξ hξ.le) (norm_nonneg _) (Real.exp_pos _).le
            _ = (M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ)) * Real.exp (-α * ξ) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [α]; ring
      _ = α⁻¹ * M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hα) 0]
          simp only [mul_zero, Real.exp_zero]
          field_simp [hα.ne']
  have h0_le : ‖iteratedDeriv N B 0‖ ≤ M₀ * σ₁ ^ N * (N.factorial : ℝ) := by
    simpa using hcauchy N 0 le_rfl
  have hsum_le :
      ‖iteratedDeriv N B 0 +
          ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ)‖ ≤
        A * σ ^ N * (N.factorial : ℝ) := by
    have hq_pow : σ₁ ^ N = q ^ N * σ ^ N := by
      rw [show q = σ₁ / σ from rfl, div_pow σ₁ σ, div_mul_cancel₀ _ (pow_ne_zero N hσ.ne')]
    calc ‖iteratedDeriv N B 0 +
            ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ)‖
        ≤ ‖iteratedDeriv N B 0‖ +
            ‖∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ M₀ * σ₁ ^ N * (N.factorial : ℝ) +
            α⁻¹ * M₀ * σ₁ ^ (N + 1) * ((N + 1).factorial : ℝ) := add_le_add h0_le hint_norm
      _ = M₀ * (1 + α⁻¹ * σ₁ * (N + 1 : ℝ)) * q ^ N * σ ^ N * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, hq_pow]
          ring
      _ ≤ M₀ * ((1 + α⁻¹ * σ₁) * (N + 1 : ℝ)) * q ^ N * σ ^ N * (N.factorial : ℝ) := by
          gcongr
          have : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
          nlinarith [show 0 ≤ α⁻¹ * σ₁ by positivity]
      _ = M₀ * (1 + α⁻¹ * σ₁) * ((N + 1 : ℝ) * q ^ N) * σ ^ N * (N.factorial : ℝ) := by ring
      _ ≤ M₀ * (1 + α⁻¹ * σ₁) * (1 - q)⁻¹ * σ ^ N * (N.factorial : ℝ) := by
          gcongr; exact add_one_mul_pow_le_inv_one_sub hq0 hq1 N
      _ = A * σ ^ N * (N.factorial : ℝ) := by dsimp [A]
  calc ‖z‖ ^ N *
        ‖iteratedDeriv N B 0 +
          ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * iteratedDeriv (N + 1) B (ξ : ℂ)‖
      ≤ ‖z‖ ^ N * (A * σ ^ N * (N.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = A * σ ^ N * (N.factorial : ℝ) * ‖z‖ ^ N := by ring

end MainTheorems

end Asymptotics
