module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regularized Minkowski Polar Gauge on the Complex Plane

Develops smooth `2p`-norm regularized Minkowski gauges for smooth convex domain exhaustion.

## Main declarations

- `Real.exists_arclength_inverse`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Real

/-- General 1D $C^2$ arclength inversion theorem: if $\vartheta : \mathbb{R} \to \mathbb{R}$ is
$C^1$, $2\pi$-periodic, and bounded below by $c > 0$, then $S(\theta) = \int_0^\theta
\vartheta(\tau)\,d\tau$ is a $C^2$ order-isomorphism $\mathbb{R} \simeq \mathbb{R}$ whose inverse
$\Theta = S^{-1}$ is $C^2$ with $\Theta(s + S(2\pi)) = \Theta(s) + 2\pi$ and
$\Theta'(s) = \vartheta(\Theta(s))^{-1}$. -/
theorem exists_arclength_inverse {ϑ : ℝ → ℝ} (hϑ_c1 : ContDiff ℝ 1 ϑ)
    (hϑ_per : Function.Periodic ϑ (2 * Real.pi)) {c : ℝ} (hc_pos : 0 < c)
    (hϑ_ge : ∀ θ : ℝ, c ≤ ϑ θ) :
    ∃ (L : ℝ) (S Θ : ℝ → ℝ),
      0 < L ∧ ContDiff ℝ 2 Θ ∧ StrictMono Θ ∧
      (∀ θ, Θ (S θ) = θ) ∧ (∀ s, S (Θ s) = s) ∧
      Θ 0 = 0 ∧ Θ L = 2 * Real.pi ∧
      (∀ s, Θ (s + L) = Θ s + 2 * Real.pi) ∧
      (∀ s, HasDerivAt Θ ((ϑ (Θ s))⁻¹) s) := by
  let S : ℝ → ℝ := fun θ ↦ ∫ τ in (0 : ℝ)..θ, ϑ τ
  have hS_deriv : ∀ θ : ℝ, HasDerivAt S (ϑ θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hϑ_c1.continuous.intervalIntegrable 0 θ)
      (hϑ_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 θ))
      hϑ_c1.continuous.continuousAt
  have hS_diff : Differentiable ℝ S := fun θ ↦ (hS_deriv θ).differentiableAt
  have hS_deriv_eq : deriv S = ϑ := funext fun θ ↦ (hS_deriv θ).deriv
  have hS_c2 : ContDiff ℝ 2 S := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hS_diff, by simp, hS_deriv_eq ▸ hϑ_c1⟩
  have hS_strict : StrictMono S :=
    strictMono_of_deriv_pos fun θ ↦ hS_deriv_eq ▸ lt_of_lt_of_le hc_pos (hϑ_ge θ)
  have hS_zero : S 0 = 0 := intervalIntegral.integral_same
  let L : ℝ := S (2 * Real.pi)
  have hL_pos : 0 < L := hS_zero ▸ hS_strict (by positivity)
  have hS_per_add : ∀ θ : ℝ, S (θ + 2 * Real.pi) = S θ + L := by
    intro θ
    dsimp only [S, L]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hϑ_c1.continuous.intervalIntegrable (μ := volume) 0 θ)
      (hϑ_c1.continuous.intervalIntegrable (μ := volume) θ (θ + 2 * Real.pi))
    have hp := hϑ_per.intervalIntegral_add_eq θ 0
    rw [zero_add] at hp
    linarith
  have hS_surj : Function.Surjective S := by
    intro y
    let k : ℕ := ⌈(|y| + 1) / L⌉₊
    have hkL : |y| + 1 ≤ (k : ℝ) * L := (div_le_iff₀ hL_pos).mp (Nat.le_ceil _)
    have hneg_k : ∀ n : ℕ, S (-(n : ℝ) * (2 * Real.pi)) = -(n : ℝ) * L := by
      intro n
      induction n with
      | zero => simp [hS_zero]
      | succ m ih =>
        have hstep := hS_per_add (-((m + 1 : ℕ) : ℝ) * (2 * Real.pi))
        have harg : -((m + 1 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            -(m : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [harg, ih] at hstep
        push_cast at hstep ⊢
        linarith
    have hpos_k : ∀ n : ℕ, S ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) * L := by
      intro n
      induction n with
      | zero => simp [hS_zero]
      | succ m ih =>
        have hstep := hS_per_add ((m : ℝ) * (2 * Real.pi))
        have harg : (m : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [← harg, hstep, ih]; push_cast; ring
    have ha : S (-(k : ℝ) * (2 * Real.pi)) ≤ y := by rw [hneg_k k]; linarith [neg_abs_le y]
    have hb : y ≤ S ((k : ℝ) * (2 * Real.pi)) := by rw [hpos_k k]; linarith [le_abs_self y]
    have hab : -(k : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by
      by_contra hlt
      exact absurd (ha.trans hb) (not_le.mpr (hS_strict (lt_of_not_ge hlt)))
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hab hS_diff.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨θ, hθ⟩
  let e : ℝ ≃o ℝ := hS_strict.orderIsoOfSurjective S hS_surj
  let Θ : ℝ → ℝ := e.symm
  have hΘ_left : ∀ θ, Θ (S θ) = θ := e.left_inv
  have hΘ_right : ∀ s, S (Θ s) = s := e.right_inv
  have hΘ_strict : StrictMono Θ := e.symm.strictMono
  have hΘ_deriv : ∀ s : ℝ, HasDerivAt Θ ((ϑ (Θ s))⁻¹) s := by
    intro s
    have hs := hS_c2.hasStrictDerivAt (x := Θ s) (by decide)
    rw [hS_deriv_eq] at hs
    have hne : ϑ (Θ s) ≠ 0 := (lt_of_lt_of_le hc_pos (hϑ_ge (Θ s))).ne'
    have hinv := hs.to_local_left_inverse hne (Eventually.of_forall hΘ_left)
    rw [hΘ_right s] at hinv
    exact hinv.hasDerivAt
  have hΘ_diff : Differentiable ℝ Θ := fun s ↦ (hΘ_deriv s).differentiableAt
  have hΘ_deriv_eq : deriv Θ = fun s ↦ (ϑ (Θ s))⁻¹ := funext fun s ↦ (hΘ_deriv s).deriv
  have hΘ_c1 : ContDiff ℝ 1 Θ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hΘ_diff, ?_⟩
    rw [hΘ_deriv_eq]
    exact (hϑ_c1.continuous.comp hΘ_diff.continuous).inv₀
      fun s ↦ (lt_of_lt_of_le hc_pos (hϑ_ge (Θ s))).ne'
  have hΘ_c2 : ContDiff ℝ 2 Θ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hΘ_diff, by simp, ?_⟩
    rw [hΘ_deriv_eq]
    exact (hϑ_c1.comp hΘ_c1).inv fun s ↦ (lt_of_lt_of_le hc_pos (hϑ_ge (Θ s))).ne'
  have hΘ_zero : Θ 0 = 0 := by conv_lhs => rw [← hS_zero]; exact hΘ_left 0
  have hΘ_L : Θ L = 2 * Real.pi := by dsimp only [L]; exact hΘ_left _
  have hΘ_per : ∀ s : ℝ, Θ (s + L) = Θ s + 2 * Real.pi := by
    intro s
    apply hS_strict.injective
    rw [hΘ_right, hS_per_add, hΘ_right]
  exact ⟨L, S, Θ, hL_pos, hΘ_c2, hΘ_strict, hΘ_left, hΘ_right, hΘ_zero, hΘ_L, hΘ_per, hΘ_deriv⟩

end Real

namespace Complex

section PosPartPow

/-- Truncated positive-part power $\psi_m(t) = \max(t, 0)^m$. -/
private def posPartPow (m : ℕ) (t : ℝ) : ℝ :=
  (max t 0) ^ m

private theorem posPartPow_nonneg (m : ℕ) (t : ℝ) : 0 ≤ posPartPow m t :=
  pow_nonneg (le_max_right t 0) m

private theorem posPartPow_of_nonpos {m : ℕ} (hm : m ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    posPartPow m t = 0 := by
  rw [posPartPow, max_eq_right ht, zero_pow hm]

private theorem posPartPow_of_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    posPartPow m t = t ^ m := by
  rw [posPartPow, max_eq_left ht]

private theorem posPartPow_mul_nonneg (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    posPartPow m (c * t) = c ^ m * posPartPow m t := by
  have hmax : max (c * t) 0 = c * max t 0 := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_left (mul_nonneg hc ht)]
    · rw [max_eq_right ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc ht), mul_zero]
  rw [posPartPow, posPartPow, hmax, mul_pow]

private theorem monotone_posPartPow (m : ℕ) : Monotone (posPartPow m) :=
  fun _ _ hxy ↦ pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hxy) m

private theorem continuous_posPartPow (m : ℕ) : Continuous (posPartPow m) :=
  (continuous_id.max continuous_const).pow m

private theorem hasDerivAt_posPartPow {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (posPartPow m) ((m : ℝ) * posPartPow (m - 1) t) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hm1 : m - 1 ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    have hev : posPartPow m =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with u hu
      exact posPartPow_of_nonpos hm0 (le_of_lt hu)
    rw [posPartPow_of_nonpos hm1 ht_neg.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hm1 : m - 1 ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    rw [posPartPow_of_nonpos hm1 le_rfl, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhc : |h| < c := hh.trans_le (min_le_right _ _)
    simp only [zero_add, posPartPow_of_nonpos hm0 le_rfl, sub_zero, smul_zero, Real.norm_eq_abs,
      abs_of_nonneg (posPartPow_nonneg m h)]
    rcases le_or_gt h 0 with hh_np | hh_pos
    · rw [posPartPow_of_nonpos hm0 hh_np]; positivity
    · rw [posPartPow_of_nonneg m hh_pos.le, abs_of_pos hh_pos]
      have hh1_le : h ≤ 1 := le_of_lt (by rwa [abs_of_pos hh_pos] at hh1)
      have hhc_le : h ≤ c := le_of_lt (by rwa [abs_of_pos hh_pos] at hhc)
      calc h ^ m ≤ h ^ 2 := pow_le_pow_of_le_one hh_pos.le hh1_le hm
        _ = h * h := sq h
        _ ≤ c * h := mul_le_mul_of_nonneg_right hhc_le hh_pos.le
  · have hev : posPartPow m =ᶠ[𝓝 t] fun u ↦ u ^ m := by
      filter_upwards [Ioi_mem_nhds ht_pos] with u hu
      exact posPartPow_of_nonneg m (le_of_lt hu)
    rw [posPartPow_of_nonneg (m - 1) ht_pos.le]
    exact (hasDerivAt_pow m t).congr_of_eventuallyEq hev

private theorem contDiff_two_posPartPow {m : ℕ} (hm : 3 ≤ m) :
    ContDiff ℝ 2 (posPartPow m) := by
  have hm1 : 2 ≤ m - 1 := by omega
  have hdiff_m1 : Differentiable ℝ (posPartPow (m - 1)) :=
    fun t ↦ (hasDerivAt_posPartPow hm1 t).differentiableAt
  have hderiv_m1 : deriv (posPartPow (m - 1)) =
      fun t ↦ ((m - 1 : ℕ) : ℝ) * posPartPow (m - 2) t :=
    funext fun t ↦ (hasDerivAt_posPartPow hm1 t).deriv
  have hc1_m1 : ContDiff ℝ 1 (posPartPow (m - 1)) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hdiff_m1, hderiv_m1 ▸ continuous_const.mul (continuous_posPartPow (m - 2))⟩
  have hdiff_m : Differentiable ℝ (posPartPow m) :=
    fun t ↦ (hasDerivAt_posPartPow (by omega) t).differentiableAt
  have hderiv_m : deriv (posPartPow m) = fun t ↦ (m : ℝ) * posPartPow (m - 1) t :=
    funext fun t ↦ (hasDerivAt_posPartPow (by omega) t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff_m, by simp, hderiv_m ▸ contDiff_const.mul hc1_m1⟩

private theorem convexOn_posPartPow {m : ℕ} (hm : 2 ≤ m) :
    ConvexOn ℝ Set.univ (posPartPow m) := by
  have hdiff : Differentiable ℝ (posPartPow m) :=
    fun t ↦ (hasDerivAt_posPartPow hm t).differentiableAt
  have hderiv : deriv (posPartPow m) = fun t ↦ (m : ℝ) * posPartPow (m - 1) t :=
    funext fun t ↦ (hasDerivAt_posPartPow hm t).deriv
  have hmono : Monotone (deriv (posPartPow m)) := by
    rw [hderiv]
    exact (monotone_posPartPow (m - 1)).const_mul (Nat.cast_nonneg m)
  exact hmono.convexOn_univ_of_deriv hdiff

end PosPartPow

section GaugeAndCurve

/-- Smooth $(2p + 4)$-homogeneous convex polar gauge
$G(w) = \sum_{\ell \in F} \max(\ell(w), 0)^{2p + 4} + \varepsilon_0 (w_{\mathrm{re}}^2 +
w_{\mathrm{im}}^2)^{p + 2}$. -/
def polarGauge (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) (w : ℂ) : ℝ :=
  (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w)) + ε₀ * (w.re ^ 2 + w.im ^ 2) ^ (p + 2)

private theorem polarGauge_eq_norm_pow (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) (w : ℂ) :
    polarGauge p F ε₀ w =
      (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w)) + ε₀ * ‖w‖ ^ (2 * p + 4) := by
  dsimp only [polarGauge]
  have hnorm : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hexp : 2 * (p + 2) = 2 * p + 4 := by ring
  rw [hnorm, ← pow_mul, hexp]

/-- `polarGauge` is $C^2$-smooth on $\mathbb{C} \simeq \mathbb{R}^2$. -/
theorem contDiff_polarGauge (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) :
    ContDiff ℝ 2 (polarGauge p F ε₀) := by
  change ContDiff ℝ 2 (fun w : ℂ ↦
    (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w)) + ε₀ * (w.re ^ 2 + w.im ^ 2) ^ (p + 2))
  refine (ContDiff.sum fun ℓ _ ↦ ?_).add ?_
  · exact (contDiff_two_posPartPow (by omega)).comp ℓ.contDiff
  · have hre : ContDiff ℝ 2 (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
    have him : ContDiff ℝ 2 (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
    exact contDiff_const.mul (((hre.pow 2).add (him.pow 2)).pow (p + 2))

/-- The polar gauge `polarGauge` vanishes at the origin. -/
theorem polarGauge_zero (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) :
    polarGauge p F ε₀ 0 = 0 := by
  rw [polarGauge_eq_norm_pow]
  simp [posPartPow_of_nonpos (by omega : 2 * p + 4 ≠ 0) le_rfl]

/-- Positive `(2 * p + 4)`-homogeneity of `polarGauge` under nonnegative real scaling. -/
theorem polarGauge_smul_nonneg (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    polarGauge p F ε₀ (c • w) = c ^ (2 * p + 4) * polarGauge p F ε₀ w := by
  rw [polarGauge_eq_norm_pow, polarGauge_eq_norm_pow]
  have hsum : (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ (c • w))) =
      c ^ (2 * p + 4) * ∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_smul, smul_eq_mul, posPartPow_mul_nonneg _ hc]
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
  ring

/-- Coercivity lower bound `ε₀ * ‖w‖ ^ (2 * p + 4) ≤ polarGauge p F ε₀ w`. -/
theorem polarGauge_ge_eps_norm_pow (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    (ε₀ : ℝ) (w : ℂ) :
    ε₀ * ‖w‖ ^ (2 * p + 4) ≤ polarGauge p F ε₀ w := by
  rw [polarGauge_eq_norm_pow]
  have hsum_nn : 0 ≤ ∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w) :=
    Finset.sum_nonneg fun ℓ _ ↦ posPartPow_nonneg _ _
  linarith

/-- Upper sublevel estimate for `polarGauge` when every functional in `F` is bounded by `θ_max`. -/
theorem polarGauge_lt_one_of_forall_le {p : ℕ} {F : Finset (StrongDual ℝ ℂ)} {ε₀ θ_max : ℝ}
    {w : ℂ} (hθ_nn : 0 ≤ θ_max) (hp_pow : (F.card : ℝ) * θ_max ^ (2 * p + 4) < 1 / 2)
    (heps_le : ε₀ * ‖w‖ ^ (2 * p + 4) ≤ 1 / 4) (hF : ∀ ℓ ∈ F, ℓ w ≤ θ_max) :
    polarGauge p F ε₀ w < 1 := by
  rw [polarGauge_eq_norm_pow]
  have hsum_le : (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w)) ≤
      (F.card : ℝ) * θ_max ^ (2 * p + 4) := by
    calc (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ w))
        ≤ ∑ _ℓ ∈ F, θ_max ^ (2 * p + 4) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have h1 := monotone_posPartPow (2 * p + 4) (hF ℓ hℓ)
          rwa [posPartPow_of_nonneg _ hθ_nn] at h1
      _ = (F.card : ℝ) * θ_max ^ (2 * p + 4) := by simp
  linarith

/-- Lower superlevel estimate for `polarGauge` when at least one functional in `F` exceeds `1`. -/
theorem one_lt_polarGauge_of_exists_one_lt {p : ℕ} {F : Finset (StrongDual ℝ ℂ)} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {w : ℂ} (hex : ∃ ℓ ∈ F, 1 < ℓ w) :
    1 < polarGauge p F ε₀ w := by
  obtain ⟨ℓ, hℓ_in, hℓ_gt⟩ := hex
  rw [polarGauge_eq_norm_pow]
  have hterm_gt : 1 < posPartPow (2 * p + 4) (ℓ w) := by
    rw [posPartPow_of_nonneg _ (by linarith)]
    exact one_lt_pow₀ hℓ_gt (by omega)
  have hsum_ge : posPartPow (2 * p + 4) (ℓ w) ≤ ∑ l ∈ F, posPartPow (2 * p + 4) (l w) :=
    Finset.single_le_sum (f := fun l ↦ posPartPow (2 * p + 4) (l w))
      (fun _ _ ↦ posPartPow_nonneg _ _) hℓ_in
  have heps_nn : 0 ≤ ε₀ * ‖w‖ ^ (2 * p + 4) := by positivity
  linarith

/-- `polarGauge` is convex on $\mathbb{C}$. -/
theorem convexOn_polarGauge (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ConvexOn ℝ Set.univ (polarGauge p F ε₀) := by
  have hm : 2 ≤ 2 * p + 4 := by omega
  have hconv_pos := convexOn_posPartPow hm
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [polarGauge_eq_norm_pow, polarGauge_eq_norm_pow, polarGauge_eq_norm_pow]
  have hsum_le : (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ (a • x + b • y))) ≤
      a * (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ x)) +
        b * (∑ ℓ ∈ F, posPartPow (2 * p + 4) (ℓ y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact hconv_pos.2 (mem_univ _) (mem_univ _) ha hb hab
  have hnorm_le : ‖a • x + b • y‖ ^ (2 * p + 4) ≤
      a * ‖x‖ ^ (2 * p + 4) + b * ‖y‖ ^ (2 * p + 4) := by
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : posPartPow (2 * p + 4) ‖a • x + b • y‖ ≤
        posPartPow (2 * p + 4) (a * ‖x‖ + b * ‖y‖) :=
      monotone_posPartPow _ htri
    have h2 : posPartPow (2 * p + 4) (a * ‖x‖ + b * ‖y‖) ≤
        a * posPartPow (2 * p + 4) ‖x‖ + b * posPartPow (2 * p + 4) ‖y‖ :=
      hconv_pos.2 (mem_univ _) (mem_univ _) ha hb hab
    simpa [posPartPow_of_nonneg _ (norm_nonneg _),
      posPartPow_of_nonneg _ (add_nonneg (mul_nonneg ha (norm_nonneg _))
        (mul_nonneg hb (norm_nonneg _)))] using h1.trans h2
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hnorm_le hε₀.le]

/-- Euler's homogeneous theorem for `polarGauge`: $\langle DG(w), w \rangle = (2p + 4) G(w)$. -/
theorem fderiv_polarGauge_self (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) (w : ℂ) :
    (fderiv ℝ (polarGauge p F ε₀) w) w = ((2 * p + 4 : ℕ) : ℝ) * polarGauge p F ε₀ w := by
  have hg_diff : Differentiable ℝ (polarGauge p F ε₀) :=
    (contDiff_polarGauge p F ε₀).differentiable (by decide)
  have hd_chain : HasDerivAt (fun t : ℝ ↦ polarGauge p F ε₀ (t • w))
      ((fderiv ℝ (polarGauge p F ε₀) w) w) 1 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • w) w (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
    exact (hg_diff w).hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hsmul (one_smul ℝ w).symm
  have hd_hom : HasDerivAt (fun t : ℝ ↦ polarGauge p F ε₀ (t • w))
      (((2 * p + 4 : ℕ) : ℝ) * polarGauge p F ε₀ w) 1 := by
    have hev : (fun t : ℝ ↦ polarGauge p F ε₀ (t • w)) =ᶠ[𝓝 1]
        fun t : ℝ ↦ t ^ (2 * p + 4) * polarGauge p F ε₀ w := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact polarGauge_smul_nonneg p F ε₀ (le_of_lt ht) w
    have hp := (hasDerivAt_pow (2 * p + 4) (1 : ℝ)).mul_const (polarGauge p F ε₀ w)
    rw [one_pow, mul_one] at hp
    exact hp.congr_of_eventuallyEq hev
  exact hd_chain.unique hd_hom

/-- First-order convex subgradient inequality: $DG(w)(v - w) \le G(v) - G(w)$. -/
theorem fderiv_polarGauge_le_sub (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (w v : ℂ) :
    (fderiv ℝ (polarGauge p F ε₀) w) (v - w) ≤ polarGauge p F ε₀ v - polarGauge p F ε₀ w := by
  have hg_diff : Differentiable ℝ (polarGauge p F ε₀) :=
    (contDiff_polarGauge p F ε₀).differentiable (by decide)
  have hconv := convexOn_polarGauge p F hε₀
  let φ : ℝ → ℝ := fun t ↦ polarGauge p F ε₀ (w + t • (v - w))
  have hd0 : HasDerivAt φ ((fderiv ℝ (polarGauge p F ε₀) w) (v - w)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ w + t • (v - w)) (v - w) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - w)).const_add w
    exact (hg_diff w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp)
  refine le_of_tendsto hd0.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simp only [zero_add, smul_eq_mul]
  have hcombo : w + t • (v - w) = (1 - t) • w + t • v := by
    simp only [Complex.real_smul]; push_cast; ring
  have hle := hconv.2 (mem_univ w) (mem_univ v) (sub_nonneg.mpr ht.2.le) ht.1.le
    (sub_add_cancel 1 t)
  rw [← hcombo] at hle
  have hdiff_le : φ t - φ 0 ≤ t * (polarGauge p F ε₀ v - polarGauge p F ε₀ w) := by
    dsimp only [φ]; simp only [zero_smul, add_zero, smul_eq_mul] at hle ⊢; linarith
  exact (inv_mul_le_iff₀ ht.1).mpr (by linarith)

private noncomputable def unitCircleExp (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

private theorem contDiff_unitCircleExp : ContDiff ℝ 2 unitCircleExp := by
  change ContDiff ℝ 2 (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem norm_unitCircleExp (θ : ℝ) : ‖unitCircleExp θ‖ = 1 := by
  dsimp only [unitCircleExp]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem hasDerivAt_unitCircleExp (θ : ℝ) :
    HasDerivAt unitCircleExp (Complex.I * unitCircleExp θ) θ := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) (Complex.I * 1) θ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)).const_mul Complex.I
  have hd2 : HasDerivAt unitCircleExp
      (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)) θ := by
    change HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) _ θ
    exact hd.cexp
  exact hd2.congr_deriv (by dsimp only [unitCircleExp]; ring)

/-- Smooth polar radius $r(\theta) = G(e^{i\theta})^{-1/(2p + 4)} > 0$. -/
noncomputable def polarRadius (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ θ : ℝ) : ℝ :=
  (polarGauge p F ε₀ (Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(1 / ((2 * p + 4 : ℕ) : ℝ)))

/-- Uniform positive lower bound `ε₀ ≤ polarGauge p F ε₀ (exp (I * θ))` on the unit circle. -/
theorem polarGauge_exp_I_mul_ge (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    (ε₀ : ℝ) (θ : ℝ) :
    ε₀ ≤ polarGauge p F ε₀ (Complex.exp (Complex.I * (θ : ℂ))) := by
  have h := polarGauge_ge_eps_norm_pow p F ε₀ (unitCircleExp θ)
  rwa [norm_unitCircleExp, one_pow, mul_one] at h

/-- Strict positivity of the radial profile `polarRadius` for `0 < ε₀`. -/
theorem polarRadius_pos (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (θ : ℝ) :
    0 < polarRadius p F ε₀ θ :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le hε₀ (polarGauge_exp_I_mul_ge p F ε₀ θ)) _

/-- $C^2$ smoothness of the radial profile `polarRadius`. -/
theorem contDiff_polarRadius (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContDiff ℝ 2 (polarRadius p F ε₀) := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  have hq : ContDiffAt ℝ 2 (fun t ↦ polarGauge p F ε₀ (unitCircleExp t)) θ :=
    ((contDiff_polarGauge p F ε₀).comp contDiff_unitCircleExp).contDiffAt
  have hne : polarGauge p F ε₀ (unitCircleExp θ) ≠ 0 :=
    (lt_of_lt_of_le hε₀ (polarGauge_exp_I_mul_ge p F ε₀ θ)).ne'
  exact (Real.contDiffAt_rpow_const_of_ne hne).comp θ hq

/-- `2π`-periodicity of `polarRadius`. -/
theorem periodic_polarRadius (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) :
    Function.Periodic (polarRadius p F ε₀) (2 * Real.pi) := by
  intro θ
  have hu : Complex.exp (Complex.I * (((θ + 2 * Real.pi : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [polarRadius, hu]

/-- Unit level-set normalization `polarGauge (polarRadius θ • exp (I * θ)) = 1`. -/
theorem polarGauge_polarRadius_exp_I_mul (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (θ : ℝ) :
    polarGauge p F ε₀ (polarRadius p F ε₀ θ • Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  have hq_pos : 0 < polarGauge p F ε₀ (Complex.exp (Complex.I * (θ : ℂ))) :=
    lt_of_lt_of_le hε₀ (polarGauge_exp_I_mul_ge p F ε₀ θ)
  have hr_pos := polarRadius_pos p F hε₀ θ
  rw [polarGauge_smul_nonneg p F ε₀ hr_pos.le]
  dsimp only [polarRadius]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
  have hm0 : ((2 * p + 4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * p + 4 ≠ 0)
  have hexp : -(1 / ((2 * p + 4 : ℕ) : ℝ)) * ((2 * p + 4 : ℕ) : ℝ) = -1 := by
    field_simp [hm0]
  rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hq_pos.ne']

/-- Smooth polar level curve $\gamma(\theta) = z_0 + r(\theta) e^{i\theta}$ parameterizing the unit
sphere of `polarGauge` around `z₀`. -/
noncomputable def polarCurve (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    (ε₀ θ : ℝ) : ℂ :=
  z₀ + (polarRadius p F ε₀ θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

@[simp]
theorem polarCurve_apply (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ θ : ℝ) :
    polarCurve z₀ p F ε₀ θ =
      z₀ + (polarRadius p F ε₀ θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [polarCurve]

/-- $C^2$ smoothness of the polar boundary curve `polarCurve`. -/
theorem contDiff_polarCurve (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContDiff ℝ 2 (polarCurve z₀ p F ε₀) :=
  contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_polarRadius p F hε₀)).mul contDiff_unitCircleExp)

/-- `2π`-periodicity of `polarCurve`. -/
theorem periodic_polarCurve (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ)) (ε₀ : ℝ) :
    Function.Periodic (polarCurve z₀ p F ε₀) (2 * Real.pi) := by
  intro θ
  have hu : Complex.exp (Complex.I * (((θ + 2 * Real.pi : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [polarCurve, periodic_polarRadius p F ε₀ θ, hu]

/-- Explicit derivative formula for `polarCurve`. -/
theorem hasDerivAt_polarCurve (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (θ : ℝ) :
    HasDerivAt (polarCurve z₀ p F ε₀)
      ((((deriv (polarRadius p F ε₀) θ : ℝ) : ℂ) +
        Complex.I * ((polarRadius p F ε₀ θ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ : ℂ))) θ := by
  let dr : ℝ := deriv (polarRadius p F ε₀) θ
  have hdr : HasDerivAt (fun t : ℝ ↦ ((polarRadius p F ε₀ t : ℝ) : ℂ)) (dr : ℂ) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
      (((contDiff_polarRadius p F hε₀).differentiable (by decide) θ).hasDerivAt)
  have hmul : HasDerivAt (polarCurve z₀ p F ε₀)
      ((dr : ℂ) * unitCircleExp θ +
        ((polarRadius p F ε₀ θ : ℝ) : ℂ) * (Complex.I * unitCircleExp θ)) θ := by
    change HasDerivAt (fun t : ℝ ↦ z₀ + ((polarRadius p F ε₀ t : ℝ) : ℂ) * unitCircleExp t) _ θ
    exact (hdr.mul (hasDerivAt_unitCircleExp θ)).const_add z₀
  exact hmul.congr_deriv (by dsimp only [dr, unitCircleExp]; ring)

/-- Euclidean speed `‖deriv polarCurve θ‖` in terms of `polarRadius` and its derivative. -/
theorem norm_deriv_polarCurve_eq (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (θ : ℝ) :
    ‖deriv (polarCurve z₀ p F ε₀) θ‖ =
      Real.sqrt (deriv (polarRadius p F ε₀) θ ^ 2 + polarRadius p F ε₀ θ ^ 2) := by
  let dr : ℝ := deriv (polarRadius p F ε₀) θ
  let r : ℝ := polarRadius p F ε₀ θ
  rw [(hasDerivAt_polarCurve z₀ p F hε₀ θ).deriv, norm_mul,
    show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 from norm_unitCircleExp θ, mul_one]
  change ‖(dr : ℂ) + Complex.I * (r : ℂ)‖ = Real.sqrt (dr ^ 2 + r ^ 2)
  have hsq : ‖(dr : ℂ) + Complex.I * (r : ℂ)‖ ^ 2 = dr ^ 2 + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Positive speed lower bound `polarRadius θ ≤ ‖deriv polarCurve θ‖`. -/
theorem radius_le_norm_deriv_polarCurve (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (θ : ℝ) :
    polarRadius p F ε₀ θ ≤ ‖deriv (polarCurve z₀ p F ε₀) θ‖ := by
  have hr_pos := polarRadius_pos p F hε₀ θ
  calc polarRadius p F ε₀ θ
      = Real.sqrt (polarRadius p F ε₀ θ ^ 2) := (Real.sqrt_sq hr_pos.le).symm
    _ ≤ Real.sqrt (deriv (polarRadius p F ε₀) θ ^ 2 + polarRadius p F ε₀ θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = ‖deriv (polarCurve z₀ p F ε₀) θ‖ := (norm_deriv_polarCurve_eq z₀ p F hε₀ θ).symm

/-- $C^1$ smoothness of the Euclidean speed `θ ↦ ‖deriv polarCurve θ‖`. -/
theorem contDiff_one_polarSpeed (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContDiff ℝ 1 (fun θ ↦ ‖deriv (polarCurve z₀ p F ε₀) θ‖) := by
  have heq : (fun θ ↦ ‖deriv (polarCurve z₀ p F ε₀) θ‖) =
      fun θ ↦ (deriv (polarRadius p F ε₀) θ ^ 2 + polarRadius p F ε₀ θ ^ 2) ^ ((1 / 2 : ℝ)) := by
    ext θ
    rw [norm_deriv_polarCurve_eq z₀ p F hε₀ θ, Real.sqrt_eq_rpow]
  rw [heq, contDiff_iff_contDiffAt]
  intro θ
  have hc2_r := contDiff_polarRadius p F hε₀
  have hc1_dr : ContDiff ℝ 1 (deriv (polarRadius p F ε₀)) := by
    have hc2' : ContDiff ℝ (1 + 1) (polarRadius p F ε₀) := hc2_r
    exact (contDiff_succ_iff_deriv.mp hc2').2.2
  have hinner : ContDiff ℝ 1
      (fun t ↦ deriv (polarRadius p F ε₀) t ^ 2 + polarRadius p F ε₀ t ^ 2) :=
    (hc1_dr.pow 2).add ((hc2_r.of_le (m := 1) (by decide)).pow 2)
  have hpos : 0 < deriv (polarRadius p F ε₀) θ ^ 2 + polarRadius p F ε₀ θ ^ 2 := by
    have hr_pos := polarRadius_pos p F hε₀ θ
    positivity
  exact (Real.contDiffAt_rpow_const_of_ne hpos.ne').comp θ hinner.contDiffAt

end GaugeAndCurve

end Complex
