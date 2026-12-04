module

public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceSubexp
import Mathlib.Analysis.MeanInequalities

/-!
# Whole-Space Small-Time Heat-Kernel Upper Bounds Across All Four Tempering Regimes

This module completes the sharp small-time whole-space upper bound for every Euclidean symmetric
pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD` across all tempering
regimes $\beta \in [0, \infty]$:

1. **Superexponential regime ($1 < \beta < \infty$)**: Young's inequality converts the Davies
   exponential tilt $2\lambda\|h\|$ into $\gamma_1\|h\|^\beta + A_1\lambda^q$ ($q = \beta /
   (\beta - 1)$), yielding the optimal $\min(R L^{(\beta-1)/\beta}, R^\beta)$ exponent in
   `exists_wholeSpace_superexp_upper`.
2. **Truncated regime ($\beta = \infty$)**: zero jump kernel beyond radius $1$ lets us run the
   Davies-Meyer estimate at $\rho = 1$ with $M_{\mathrm{tail}} = 0$, yielding
   $(t / (T R))^{a R}$ in `exists_wholeSpace_truncated_upper`.
3. **Radial rescaling & unified bound**: `stableLikeSmallTimeProfile_le_div_of_one_le` and
   `exists_wholeSpace_smallTime_upper` establish the unified bound
   $$p(t, x, y) \le c\,\Psi^1_{C_2^{-1}, \gamma^{-1}, T}(t, \|x - y\| / k)$$
   uniformly for all $k \ge 1$, $t \in (0, T]$, and $x, y \in \mathbb{R}^d$, with a global
   tempering rate $\gamma \ge 1$ independent of $T$.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Superexponential Regime $1 < \beta < \infty$ -/

section SuperexpRegime

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma rpow_le_eight_exp_half {α x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hx : 0 < x) :
    x ^ α ≤ 8 * Real.exp (x / 2) := by
  have h1 : x ^ α ≤ 1 + x ^ 2 := by
    by_cases hx1 : x ≤ 1
    · linarith [Real.rpow_le_one hx.le hx1 hα₀.le, sq_nonneg x]
    · push Not at hx1
      have hle := Real.rpow_le_rpow_of_exponent_le hx1.le hα₂.le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
      linarith
  have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ x / 2) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h2
  nlinarith [sq_nonneg x]

private lemma rpow_compl_ball_bound_canon {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ) - α))
        (Metric.ball 0 r)ᶜ volume ∧
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ‖h‖ ^ (-(d : ℝ) - α) ≤
        C * r ^ (-α) := by
  have hadm0 := isAdmissibleJumpKernel_canonical hd hα₀ hα₂ 0 zero_lt_one
  obtain ⟨C₀, hC₀_nn, hcompl⟩ := radialProfile_compl_ball_bound hadm0
  refine ⟨Real.exp 1 * (C₀ + 1), by positivity, fun {r} hr ↦ ?_⟩
  obtain ⟨hint0, hbd0⟩ := hcompl hr
  have hdom : ∀ h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      ‖h‖ ^ (-(d : ℝ) - α) ≤
        Real.exp 1 * stableLikeRadialProfile 0 d α (canonicalTemperingProfile 0 1) ‖h‖ := by
    intro h hh
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hh
    have hh_pos : 0 < ‖h‖ := hr.trans_le hh
    rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α _ hh_pos]
    by_cases h1 : ‖h‖ ≤ 1
    · rw [canonicalTemperingProfile_of_le_one 0 1 h1, inv_one, mul_one]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hh_pos.le _) (Real.one_le_exp zero_le_one)
    · push Not at h1
      rw [canonicalTemperingProfile_of_one_lt_of_ne_top ENNReal.zero_ne_top 1 h1,
        ENNReal.toReal_zero, Real.rpow_zero, mul_one, ← mul_assoc, mul_comm (Real.exp 1),
        mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
  have hmeas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ) - α)) :=
    continuous_norm.measurable.pow_const _
  have hint : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 r)ᶜ volume := by
    refine (hint0.const_mul (Real.exp 1)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    exact hdom h hh
  refine ⟨hint, ?_⟩
  calc ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ‖h‖ ^ (-(d : ℝ) - α)
      ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          Real.exp 1 * stableLikeRadialProfile 0 d α (canonicalTemperingProfile 0 1) ‖h‖ :=
        setIntegral_mono_on hint (hint0.const_mul _)
          Metric.isOpen_ball.measurableSet.compl hdom
    _ = Real.exp 1 * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          stableLikeRadialProfile 0 d α (canonicalTemperingProfile 0 1) ‖h‖ :=
        integral_const_mul _ _
    _ ≤ Real.exp 1 * (C₀ * r ^ (-α)) := mul_le_mul_of_nonneg_left hbd0 (Real.exp_nonneg 1)
    _ ≤ Real.exp 1 * (C₀ + 1) * r ^ (-α) := by
        have hrp : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr.le _
        have h1 : C₀ * r ^ (-α) ≤ (C₀ + 1) * r ^ (-α) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp
        calc Real.exp 1 * (C₀ * r ^ (-α))
            ≤ Real.exp 1 * ((C₀ + 1) * r ^ (-α)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg 1)
          _ = Real.exp 1 * (C₀ + 1) * r ^ (-α) := by ring

private lemma young_exp_superexp_shell_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₁ L₂ γ₁ γ₂ : ℝ} (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) :
    let q : ℝ := β.toReal / (β.toReal - 1)
    ∃ A₀ > 0, ∃ A_exp > 1, ∀ {ρ lam R : ℝ}, 1 ≤ ρ → 1 ≤ lam → 1 ≤ R →
      ∃ M_out ≥ 0,
        (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
              Metric.ball 0 (min 1 (min lam⁻¹ R)),
            Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) ∧
        (min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out ≤
          A₀ * Real.exp (A_exp * lam ^ q) := by
  have hα_pos : 0 < α := hadm.alpha_pos
  have hα_lt : α < 2 := hadm.alpha_lt_two
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hψ_has := hψ.hasTemperingProfile
  have hp_gt1 : 1 < β.toReal :=
    ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hp_pos : 0 < β.toReal := zero_lt_one.trans hp_gt1
  let p_β : ℝ := β.toReal
  let q_β : ℝ := p_β / (p_β - 1)
  have hq_gt1 : 1 < q_β := (one_lt_div (by linarith)).mpr (by linarith)
  have hq_pos : 0 < q_β := zero_lt_one.trans hq_gt1
  have hpq : p_β.HolderConjugate q_β := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
    dsimp only [q_β]
    simp only [inv_div]
    rw [← one_div, ← add_div, add_sub_cancel, div_self hp_pos.ne']⟩
  let A₁ : ℝ := (2 * (γ₁ * p_β) ^ (-(1 / p_β))) ^ q_β / q_β
  have hA₁_pos : 0 < A₁ := by positivity
  have hyoung : ∀ {lam r : ℝ}, 0 ≤ lam → 0 ≤ r →
      2 * lam * r ≤ γ₁ * r ^ p_β + A₁ * lam ^ q_β := fun {lam r} hlam hr ↦ by
    let a : ℝ := (γ₁ * p_β) ^ (1 / p_β) * r
    let b : ℝ := 2 * lam * (γ₁ * p_β) ^ (-(1 / p_β))
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hmul : a * b = 2 * lam * r := by
      dsimp only [a, b]
      calc (γ₁ * p_β) ^ (1 / p_β) * r * (2 * lam * (γ₁ * p_β) ^ (-(1 / p_β)))
          = 2 * lam * r * ((γ₁ * p_β) ^ (1 / p_β) * (γ₁ * p_β) ^ (-(1 / p_β))) := by ring
        _ = 2 * lam * r * 1 := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        _ = 2 * lam * r := mul_one _
    have ha_p : a ^ p_β / p_β = γ₁ * r ^ p_β := by
      dsimp only [a]
      rw [Real.mul_rpow (by positivity) hr, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_assoc, mul_comm p_β, ← mul_assoc,
        mul_div_cancel_right₀ _ hp_pos.ne']
    have hb_q : b ^ q_β / q_β = A₁ * lam ^ q_β := by
      dsimp only [b, A₁]
      rw [show 2 * lam * (γ₁ * p_β) ^ (-(1 / p_β)) =
          (2 * (γ₁ * p_β) ^ (-(1 / p_β))) * lam by ring,
        Real.mul_rpow (by positivity) hlam]; ring
    simpa only [hmul, ha_p, hb_q] using Real.young_inequality_of_nonneg ha hb hpq
  obtain ⟨C_c, hCc_pos, hcomp⟩ := rpow_compl_ball_bound_canon hadm.one_le_dim hα_pos hα_lt
  let K₃ : ℝ := max 1 L₁⁻¹
  have hK₃_pos : 0 < K₃ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A_mid : ℝ := max 2 A₁
  let A_exp : ℝ := A_mid + 1
  have hAexp_gt1 : 1 < A_exp := by
    have : 2 ≤ A_mid := le_max_left _ _; dsimp only [A_exp]; linarith
  let A₀ : ℝ := 9 + 8 * K₃ * C_c
  refine ⟨A₀, by positivity, A_exp, hAexp_gt1, fun {ρ lam R} hρ hlam hR ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hr₀_eq : min 1 (min lam⁻¹ R) = lam⁻¹ := by
    have hinv_le1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
    rw [min_eq_left (hinv_le1.trans hR), min_eq_right hinv_le1]
  have hr₀_pos : 0 < min 1 (min lam⁻¹ R) := by rw [hr₀_eq]; exact inv_pos.mpr hlam_pos
  have hlam_le_q : lam ≤ lam ^ q_β := by
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ q_β := Real.rpow_le_rpow_of_exponent_le hlam hq_gt1.le
  have hlam_α : lam ^ α ≤ 8 * Real.exp (lam ^ q_β) := by
    calc lam ^ α ≤ 8 * Real.exp (lam / 2) := rpow_le_eight_exp_half hα_pos hα_lt hlam_pos
      _ ≤ 8 * Real.exp (lam ^ q_β) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  let M_out : ℝ := K₃ * Real.exp (A_mid * lam ^ q_β) * (C_c * lam ^ α)
  refine ⟨M_out, by positivity, ?_, ?_⟩
  · have hS_m : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
        Metric.ball 0 (min 1 (min lam⁻¹ R))) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hint_j := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam_pos hr₀_pos
    have hcomp_bd := hcomp hr₀_pos
    have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
        Metric.ball 0 (min 1 (min lam⁻¹ R))) ⊆ (Metric.ball 0 (min 1 (min lam⁻¹ R)))ᶜ :=
      fun _ hh ↦ hh.2
    have hpt : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
          Metric.ball 0 (min 1 (min lam⁻¹ R)),
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
          (K₃ * Real.exp (A_mid * lam ^ q_β)) * ‖h‖ ^ (-(d : ℝ) - α) := by
      intro h hh
      have hh_ger₀ : min 1 (min lam⁻¹ R) ≤ ‖h‖ :=
        not_lt.mp (by simpa only [Metric.mem_ball, dist_zero_right] using hh.2)
      have hh_pos : 0 < ‖h‖ := hr₀_pos.trans_le hh_ger₀
      by_cases hh1 : ‖h‖ ≤ 1
      · have h1 : Real.exp (2 * lam * ‖h‖) ≤ K₃ * Real.exp (A_mid * lam ^ q_β) := by
          have hexp : 2 * lam * ‖h‖ ≤ A_mid * lam ^ q_β := by
            have h2A : 2 ≤ A_mid := le_max_left _ _
            nlinarith [hlam_le_q, hlam_pos, hh1]
          calc Real.exp (2 * lam * ‖h‖)
              ≤ 1 * Real.exp (A_mid * lam ^ q_β) := by
                rw [one_mul]; exact Real.exp_le_exp.mpr hexp
            _ ≤ K₃ * Real.exp (A_mid * lam ^ q_β) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
        exact mul_le_mul h1 (stableLikeRadialProfile_le_rpow d α hψ_has hh_pos)
          (stableLikeRadialProfile_nonneg d α hψ_has ‖h‖) (by positivity)
      · push Not at hh1
        rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hh_pos]
        have hψ_lb := (hψ.bounds_of_ne_top hβtop hh1).1
        have hψ_inv : (ψ ‖h‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-γ₁ * ‖h‖ ^ p_β) := by
          rw [show L₁⁻¹ * Real.exp (-γ₁ * ‖h‖ ^ p_β) =
              (L₁ * Real.exp (γ₁ * ‖h‖ ^ p_β))⁻¹ by
            rw [mul_inv, ← Real.exp_neg]; congr 2; ring]
          exact (inv_le_inv₀ (hψ.pos_of_pos hh_pos) (by positivity)).mpr hψ_lb
        have hy := hyoung hlam_pos.le (norm_nonneg h)
        have hprod : Real.exp (2 * lam * ‖h‖) * (ψ ‖h‖)⁻¹ ≤
            K₃ * Real.exp (A_mid * lam ^ q_β) := by
          calc Real.exp (2 * lam * ‖h‖) * (ψ ‖h‖)⁻¹
              ≤ Real.exp (γ₁ * ‖h‖ ^ p_β + A₁ * lam ^ q_β) *
                  (L₁⁻¹ * Real.exp (-γ₁ * ‖h‖ ^ p_β)) :=
                mul_le_mul (Real.exp_le_exp.mpr hy) hψ_inv
                  (inv_nonneg.mpr (hψ.pos_of_pos hh_pos).le) (Real.exp_nonneg _)
            _ = L₁⁻¹ * Real.exp (A₁ * lam ^ q_β) *
                  (Real.exp (γ₁ * ‖h‖ ^ p_β) * Real.exp (-(γ₁ * ‖h‖ ^ p_β))) := by
                rw [Real.exp_add]; ring_nf
            _ = L₁⁻¹ * Real.exp (A₁ * lam ^ q_β) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ ≤ K₃ * Real.exp (A_mid * lam ^ q_β) :=
                mul_le_mul (le_max_right _ _)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _)
                    (by positivity))) (Real.exp_nonneg _) hK₃_pos.le
        calc Real.exp (2 * lam * ‖h‖) * (‖h‖ ^ (-(d : ℝ) - α) * (ψ ‖h‖)⁻¹)
            = (Real.exp (2 * lam * ‖h‖) * (ψ ‖h‖)⁻¹) *
                ‖h‖ ^ (-(d : ℝ) - α) := by ring
          _ ≤ (K₃ * Real.exp (A_mid * lam ^ q_β)) * ‖h‖ ^ (-(d : ℝ) - α) :=
              mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hh_pos.le _)
    have hmono := setIntegral_mono_on hint_j
      ((hcomp_bd.1.mono_set hsub).const_mul (K₃ * Real.exp (A_mid * lam ^ q_β))) hS_m hpt
    rw [integral_const_mul] at hmono
    have hset := setIntegral_mono_set hcomp_bd.1 (ae_of_all _ fun h ↦
      Real.rpow_nonneg (norm_nonneg h) _) (Eventually.of_forall hsub)
    have hr₀_pow : (min 1 (min lam⁻¹ R)) ^ (-α) = lam ^ α := by
      rw [hr₀_eq, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, neg_neg]
    calc ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
            Metric.ball 0 (min 1 (min lam⁻¹ R)),
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖
        ≤ (K₃ * Real.exp (A_mid * lam ^ q_β)) * (C_c * (min 1 (min lam⁻¹ R)) ^ (-α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left (hset.trans hcomp_bd.2) (by positivity))
      _ = M_out := by rw [hr₀_pow]
  · rw [min_eq_left hρ, Real.one_rpow, hr₀_eq, Real.inv_rpow hlam_pos.le,
      ← Real.rpow_neg hlam_pos.le, neg_neg]
    have hexp_ge1 : 1 ≤ Real.exp (A_exp * lam ^ q_β) := Real.one_le_exp (by positivity)
    have hlam_exp : lam ^ α ≤ 8 * Real.exp (A_exp * lam ^ q_β) :=
      hlam_α.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [hAexp_gt1, show (0 : ℝ) ≤ lam ^ q_β by positivity])) (by norm_num))
    have hMout_le : M_out ≤ 8 * K₃ * C_c * Real.exp (A_exp * lam ^ q_β) := by
      calc M_out = K₃ * C_c * (Real.exp (A_mid * lam ^ q_β) * lam ^ α) := by
            dsimp only [M_out]; ring
        _ ≤ K₃ * C_c * (Real.exp (A_mid * lam ^ q_β) * (8 * Real.exp (lam ^ q_β))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_α (Real.exp_nonneg _))
              (by positivity)
        _ = 8 * K₃ * C_c * Real.exp (A_exp * lam ^ q_β) := by
            rw [show Real.exp (A_mid * lam ^ q_β) * (8 * Real.exp (lam ^ q_β)) =
                8 * Real.exp (A_mid * lam ^ q_β + lam ^ q_β) by rw [Real.exp_add]; ring]
            dsimp only [A_exp]; ring_nf
    dsimp only [A₀]; linarith

private lemma superexp_tail_bound {L₁ L₂ γ₁ γ₂ L₃ L₄ ρκ : ℝ}
    (hd : 1 ≤ d) (hα : 0 < α) (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ) (hβ1 : 1 < β) (hβtop : β ≠ ⊤)
    {s R a M_min : ℝ} (hs : 0 < s) (hR : 0 < R) (hρ_gt1 : 1 < s * R)
    (ha_pos : 0 < a) (ha_le : a ≤ γ₁ * s ^ β.toReal) (hM_le : M_min ≤ R ^ β.toReal)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : s * R < ‖u - v‖) :
    stableLikeJumpKernel β α ψ κ u v ≤ L₃ * L₁⁻¹ * Real.exp (-a * M_min) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp_gt1 : 1 < β.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hp_pos : 0 < β.toReal := zero_lt_one.trans hp_gt1
  have hψ_has := hψ.hasTemperingProfile
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  let ρ : ℝ := s * R
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have huv1 : 1 < ‖u - v‖ := hρ_gt1.trans huv
  have h1 := (stableLikeJumpKernel_bounds hψ_has hκ u v).2
  rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ (hρ_pos.trans huv)] at h1
  have hrpow1 : ‖u - v‖ ^ (-(d : ℝ) - α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos huv1.le (by linarith)
  have hψ_inv : (ψ ‖u - v‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-γ₁ * ρ ^ β.toReal) := by
    have hlb := (hψ.bounds_of_ne_top hβtop huv1).1
    have hmono := Real.rpow_le_rpow hρ_pos.le huv.le hp_pos.le
    have hlb' : L₁ * Real.exp (γ₁ * ρ ^ β.toReal) ≤ ψ ‖u - v‖ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hmono hγ₁.le)) hL₁.le).trans hlb
    rw [show L₁⁻¹ * Real.exp (-γ₁ * ρ ^ β.toReal) =
        (L₁ * Real.exp (γ₁ * ρ ^ β.toReal))⁻¹ by
      rw [mul_inv, ← Real.exp_neg]; congr 2; ring]
    exact (inv_le_inv₀ (hψ.pos_of_pos (hρ_pos.trans huv)) (by positivity)).mpr hlb'
  have hexp_a : Real.exp (-γ₁ * ρ ^ β.toReal) ≤ Real.exp (-a * M_min) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show ρ ^ β.toReal = s ^ β.toReal * R ^ β.toReal from Real.mul_rpow hs.le hR.le]
    have hle1 : a * R ^ β.toReal ≤ γ₁ * (s ^ β.toReal * R ^ β.toReal) := by
      have := mul_le_mul_of_nonneg_right ha_le (Real.rpow_nonneg hR.le β.toReal)
      linarith
    have hle2 : a * M_min ≤ a * R ^ β.toReal := mul_le_mul_of_nonneg_left hM_le ha_pos.le
    linarith
  calc stableLikeJumpKernel β α ψ κ u v
      ≤ L₃ * (1 * (L₁⁻¹ * Real.exp (-γ₁ * ρ ^ β.toReal))) :=
        h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hrpow1 hψ_inv
          (inv_nonneg.mpr (hψ.pos_of_pos (hρ_pos.trans huv)).le) zero_le_one) hL₃.le)
    _ ≤ L₃ * (1 * (L₁⁻¹ * Real.exp (-a * M_min))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_a (inv_nonneg.mpr hL₁.le)) zero_le_one) hL₃.le
    _ = L₃ * L₁⁻¹ * Real.exp (-a * M_min) := by ring

private lemma superexp_case_large_L (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {L₁ L₂ γ₁ γ₂ L₃ L₄ ρκ : ℝ}
    (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ) (hβ1 : 1 < β) (hβtop : β ≠ ⊤)
    {T C_u2 t δ₁ a M_min : ℝ} (hT : 0 < T) (hCu2 : 0 < C_u2) (ht : t ∈ Ioc 0 T)
    (hpoly2 : ∀ {t' M_tail : ℝ}, t' ∈ Ioc 0 T → 0 ≤ M_tail →
      ∀ {x₀ y₀ : EuclideanSpace ℝ (Fin d)}, x₀ ≠ y₀ →
      (∀ u v : EuclideanSpace ℝ (Fin d),
        1 / (32 * ((d : ℝ) / α + 2)) * ‖x₀ - y₀‖ < ‖u - v‖ →
        stableLikeJumpKernel β α ψ κ u v ≤ M_tail) →
      p t' x₀ y₀ ≤ C_u2 * t' * ‖x₀ - y₀‖ ^ (-(d : ℝ) - α) *
        (t' / (1 / (32 * ((d : ℝ) / α + 2)) * ‖x₀ - y₀‖) ^ α) ^ (2 - 1 : ℝ) +
        t' * M_tail)
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hxy : x₀ ≠ y₀) (hR1 : 1 ≤ ‖x₀ - y₀‖)
    (hρ_gt1 : 1 < 1 / (32 * ((d : ℝ) / α + 2)) * ‖x₀ - y₀‖)
    (ha_pos : 0 < a) (ha_tail : a ≤ γ₁ * (1 / (32 * ((d : ℝ) / α + 2))) ^ β.toReal)
    (ha_δ₁ : a ≤ δ₁) (hM_le : M_min ≤ ‖x₀ - y₀‖ ^ β.toReal)
    (hL_big : δ₁ * ‖x₀ - y₀‖ ^ β.toReal ≤ Real.log (T * ‖x₀ - y₀‖ / t)) :
    let c₀₂ : ℝ := 1 / (32 * ((d : ℝ) / α + 2))
    p t x₀ y₀ ≤
      (C_u2 * T * c₀₂ ^ (-α) + L₃ * L₁⁻¹) * (t * Real.exp (-a * M_min)) := by
  have hadm := hsys.admissible
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have ht_pos : 0 < t := ht.1
  let R : ℝ := ‖x₀ - y₀‖
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let c₀₂ : ℝ := 1 / (32 * ((d : ℝ) / α + 2))
  have hc₀₂_pos : 0 < c₀₂ := by positivity
  let ρ : ℝ := c₀₂ * R
  let L : ℝ := Real.log (T * R / t)
  have hTRt_pos : 0 < T * R / t := by positivity
  have ht_expL : t = T * R * Real.exp (-L) := by
    dsimp only [L]; rw [Real.exp_neg, Real.exp_log hTRt_pos]
    field_simp [ht_pos.ne', hT.ne', hR_pos.ne']
  let M_tail : ℝ := L₃ * L₁⁻¹ * Real.exp (-a * M_min)
  have htail : ∀ u v : EuclideanSpace ℝ (Fin d), c₀₂ * R < ‖u - v‖ →
      stableLikeJumpKernel β α ψ κ u v ≤ M_tail := fun _ _ huv ↦
    superexp_tail_bound hadm.one_le_dim hα_pos hψ hκ hβ1 hβtop hc₀₂_pos hR_pos hρ_gt1
      ha_pos ha_tail hM_le huv
  have h2 := hpoly2 ht (by positivity) hxy htail
  rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
  have hgain : R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ≤
      T * c₀₂ ^ (-α) * Real.exp (-a * M_min) := by
    have hRexp : R ^ (-(d : ℝ) - α) * (R / ρ ^ α) =
        c₀₂ ^ (-α) * R ^ (1 - (d : ℝ) - 2 * α) := by
      dsimp only [ρ]
      rw [Real.mul_rpow hc₀₂_pos.le hR_pos.le, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hc₀₂_pos.le, ← Real.rpow_neg hR_pos.le]
      calc R ^ (-(d : ℝ) - α) * (R * (c₀₂ ^ (-α) * R ^ (-α)))
          = c₀₂ ^ (-α) * (R ^ (-(d : ℝ) - α) * R * R ^ (-α)) := by ring
        _ = c₀₂ ^ (-α) * R ^ (1 - (d : ℝ) - 2 * α) := by
            rw [← Real.rpow_add_one hR_pos.ne', ← Real.rpow_add hR_pos]; congr 2; ring
    have hRpow_le1 : R ^ (1 - (d : ℝ) - 2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    have hexp_le : Real.exp (-L) ≤ Real.exp (-a * M_min) := by
      refine Real.exp_le_exp.mpr ?_
      have hle1 : a * R ^ β.toReal ≤ δ₁ * R ^ β.toReal :=
        mul_le_mul_of_nonneg_right ha_δ₁ (Real.rpow_nonneg hR_pos.le β.toReal)
      have hle2 : a * M_min ≤ a * R ^ β.toReal := mul_le_mul_of_nonneg_left hM_le ha_pos.le
      linarith
    calc R ^ (-(d : ℝ) - α) * (t / ρ ^ α)
        = T * (R ^ (-(d : ℝ) - α) * (R / ρ ^ α)) * Real.exp (-L) := by
          rw [ht_expL]; ring
      _ = T * (c₀₂ ^ (-α) * R ^ (1 - (d : ℝ) - 2 * α)) * Real.exp (-L) := by rw [hRexp]
      _ ≤ T * (c₀₂ ^ (-α) * 1) * Real.exp (-a * M_min) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hRpow_le1 (by positivity)) hT.le)
            hexp_le (Real.exp_nonneg _) (by positivity)
      _ = T * c₀₂ ^ (-α) * Real.exp (-a * M_min) := by ring
  calc p t x₀ y₀
      ≤ C_u2 * t * (T * c₀₂ ^ (-α) * Real.exp (-a * M_min)) + t * M_tail := by
        have hmul := mul_le_mul_of_nonneg_left hgain (show 0 ≤ C_u2 * t by positivity)
        linarith
    _ = (C_u2 * T * c₀₂ ^ (-α) + L₃ * L₁⁻¹) * (t * Real.exp (-a * M_min)) := by
        dsimp only [M_tail]; ring

private lemma superexp_case_davies (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {L₁ L₂ γ₁ γ₂ L₃ L₄ ρκ : ℝ}
    (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ) (hβ1 : 1 < β) (hβtop : β ≠ ⊤)
    {T C_m C_exp A₀ A_exp t a M_min : ℝ} (hT : 0 < T) (hCm : 0 < C_m) (hCexp : 0 < C_exp)
    (_hA₀ : 0 < A₀) (hAexp : 1 < A_exp) (ht : t ∈ Ioc 0 T)
    (hmaster : ∀ {t' ρ lam M_out M_tail : ℝ},
      0 < t' → 0 < ρ → 0 < lam → 0 ≤ M_out → 0 ≤ M_tail →
      ∀ {x₀ y₀ : EuclideanSpace ℝ (Fin d)}, x₀ ≠ y₀ →
      (∀ u v : EuclideanSpace ℝ (Fin d), ρ < ‖u - v‖ →
        stableLikeJumpKernel β α ψ κ u v ≤ M_tail) →
      (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
            Metric.ball 0 (min 1 (min lam⁻¹ ‖x₀ - y₀‖)),
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) →
      p t' x₀ y₀ ≤ C_m * t' ^ (-(d : ℝ) / α) *
        Real.exp (C_exp * ((min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ ‖x₀ - y₀‖)) ^ (-α) +
          M_out) * t' - lam * ‖x₀ - y₀‖ / 16) + t' * M_tail)
    (hshell : ∀ {ρ lam R : ℝ}, 1 ≤ ρ → 1 ≤ lam → 1 ≤ R →
      ∃ M_out ≥ 0,
        (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
              Metric.ball 0 (min 1 (min lam⁻¹ R)),
            Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) ∧
        (min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out ≤
          A₀ * Real.exp (A_exp * lam ^ (β.toReal / (β.toReal - 1))))
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hxy : x₀ ≠ y₀)
    (hR_gt2 : 2 < ‖x₀ - y₀‖) (ha_pos : 0 < a)
    (ha_dav : a ≤ 1 / (64 * (2 * A_exp) ^ ((β.toReal - 1) / β.toReal)))
    (ha_tail2 : a ≤ γ₁ * (2 : ℝ) ^ (-β.toReal))
    (hM_le_Rp : M_min ≤ ‖x₀ - y₀‖ ^ β.toReal)
    (hM_le_RL : M_min ≤
      ‖x₀ - y₀‖ * (Real.log (T * ‖x₀ - y₀‖ / t)) ^ ((β.toReal - 1) / β.toReal))
    (hL_ge_2A : 2 * A_exp ≤ Real.log (T * ‖x₀ - y₀‖ / t))
    (hL_log : 2 * Real.log (max 1 (32 * C_exp * A₀ * T)) ≤ Real.log (T * ‖x₀ - y₀‖ / t))
    (hL_lt : Real.log (T * ‖x₀ - y₀‖ / t) <
      (64 * ((d : ℝ) / α + 1) * (2 * A_exp) ^ ((β.toReal - 1) / β.toReal)) ^ (-β.toReal) *
        ‖x₀ - y₀‖ ^ β.toReal) :
    p t x₀ y₀ ≤
      (C_m * T ^ (-(d : ℝ) / α - 1) + L₃ * L₁⁻¹) * (t * Real.exp (-a * M_min)) := by
  have hadm := hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have ht_pos : 0 < t := ht.1
  let p_β : ℝ := β.toReal
  have hp_gt1 : 1 < p_β := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hp_pos : 0 < p_β := zero_lt_one.trans hp_gt1
  let q_β : ℝ := p_β / (p_β - 1)
  let p₀ : ℝ := (p_β - 1) / p_β
  have hp₀_pos : 0 < p₀ := div_pos (by linarith) hp_pos
  have hp₀q : p₀ * q_β = 1 := by
    dsimp only [p₀, q_β]; field_simp [hp_pos.ne', (show p_β - 1 ≠ 0 by linarith)]
  let R : ℝ := ‖x₀ - y₀‖
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let L : ℝ := Real.log (T * R / t)
  have hTRt_pos : 0 < T * R / t := by positivity
  have ht_expL : t = T * R * Real.exp (-L) := by
    dsimp only [L]; rw [Real.exp_neg, Real.exp_log hTRt_pos]
    field_simp [ht_pos.ne', hT.ne', hR_pos.ne']
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge_2A
  let ρ : ℝ := (2 : ℝ)⁻¹ * R
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  let lam : ℝ := (L / (2 * A_exp)) ^ p₀
  have hlam_ge1 : 1 ≤ lam :=
    Real.one_le_rpow ((one_le_div (by positivity)).mpr hL_ge_2A) hp₀_pos.le
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  obtain ⟨M_out, hM_out_nn, hM_out_bd, hshell_bd⟩ := hshell hρ_gt1.le hlam_ge1 hR1
  have hAlamq : A_exp * lam ^ q_β = L / 2 := by
    dsimp only [lam]
    rw [← Real.rpow_mul (by positivity), hp₀q, Real.rpow_one]
    field_simp [(show (0 : ℝ) < A_exp by linarith).ne']
  have hCexp_term : C_exp * ((min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out) * t ≤
      lam * R / 32 := by
    have hconst_le : 32 * C_exp * A₀ * T ≤ Real.exp (L / 2) := by
      calc 32 * C_exp * A₀ * T ≤ max 1 (32 * C_exp * A₀ * T) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (32 * C_exp * A₀ * T))) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
    have hexp_t : C_exp * A₀ * Real.exp (L / 2) * t ≤ R / 32 := by
      calc C_exp * A₀ * Real.exp (L / 2) * t
          = (32 * C_exp * A₀ * T) * (Real.exp (L / 2) * Real.exp (-L)) * (R / 32) := by
            rw [ht_expL]; ring
        _ = (32 * C_exp * A₀ * T) * Real.exp (-(L / 2)) * (R / 32) := by
            rw [← Real.exp_add, show L / 2 + -L = -(L / 2) by ring]
        _ ≤ Real.exp (L / 2) * Real.exp (-(L / 2)) * (R / 32) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconst_le (Real.exp_nonneg _)) (by positivity)
        _ = R / 32 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    calc C_exp * ((min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out) * t
        ≤ C_exp * (A₀ * Real.exp (A_exp * lam ^ q_β)) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshell_bd hCexp.le) ht_pos.le
      _ = C_exp * A₀ * Real.exp (L / 2) * t := by rw [hAlamq]; ring
      _ ≤ R / 32 := hexp_t
      _ ≤ lam * R / 32 := by nlinarith [hlam_ge1, hR_pos]
  have hdαL_le : ((d : ℝ) / α + 1) * L ≤ lam * R / 64 := by
    have hinv_p : 1 - p₀ = p_β⁻¹ := by dsimp only [p₀]; field_simp [hp_pos.ne']; ring
    let δ₁ : ℝ := (64 * ((d : ℝ) / α + 1) * (2 * A_exp) ^ p₀) ^ (-p_β)
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hL_rpow : L ^ p_β⁻¹ ≤ (64 * ((d : ℝ) / α + 1) * (2 * A_exp) ^ p₀)⁻¹ * R := by
      have h1 := Real.rpow_le_rpow hL_pos.le hL_lt.le (inv_nonneg.mpr hp_pos.le)
      rw [Real.mul_rpow hδ₁_pos.le (Real.rpow_nonneg hR_pos.le p_β),
        ← Real.rpow_mul hR_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h1
      have hδp : δ₁ ^ p_β⁻¹ = (64 * ((d : ℝ) / α + 1) * (2 * A_exp) ^ p₀)⁻¹ := by
        dsimp only [δ₁]
        rw [← Real.rpow_mul (by positivity), neg_mul, mul_inv_cancel₀ hp_pos.ne',
          Real.rpow_neg_one]
      rwa [hδp] at h1
    have hL_split : L = L ^ p₀ * L ^ p_β⁻¹ := by
      rw [← Real.rpow_add hL_pos, ← hinv_p, add_sub_cancel, Real.rpow_one]
    have hlam_eq : lam = L ^ p₀ / (2 * A_exp) ^ p₀ :=
      Real.div_rpow hL_pos.le (by positivity) p₀
    have hmul := mul_le_mul_of_nonneg_left hL_rpow
      (show 0 ≤ ((d : ℝ) / α + 1) * L ^ p₀ by positivity)
    calc ((d : ℝ) / α + 1) * L
        = ((d : ℝ) / α + 1) * L ^ p₀ * L ^ p_β⁻¹ := by
          conv_lhs => rw [hL_split]
          ring
      _ ≤ ((d : ℝ) / α + 1) * L ^ p₀ *
            ((64 * ((d : ℝ) / α + 1) * (2 * A_exp) ^ p₀)⁻¹ * R) := hmul
      _ = lam * R / 64 := by
          rw [hlam_eq]
          have hdα1 : (d : ℝ) / α + 1 ≠ 0 := by positivity
          have h2Ap : (2 * A_exp) ^ p₀ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          field_simp [hdα1, h2Ap]
  have ha_lamR : a * M_min ≤ lam * R / 64 := by
    have hlam_eq : lam * R / 64 = (1 / (64 * (2 * A_exp) ^ p₀)) * (R * L ^ p₀) := by
      dsimp only [lam]; rw [Real.div_rpow hL_pos.le (by positivity)]; ring
    rw [hlam_eq]
    exact (mul_le_mul_of_nonneg_left hM_le_RL ha_pos.le).trans
      (mul_le_mul_of_nonneg_right ha_dav (by positivity))
  let M_tail : ℝ := L₃ * L₁⁻¹ * Real.exp (-a * M_min)
  have ha_inv2 : a ≤ γ₁ * ((2 : ℝ)⁻¹) ^ p_β := by
    rwa [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have htail : ∀ u v : EuclideanSpace ℝ (Fin d), ρ < ‖u - v‖ →
      stableLikeJumpKernel β α ψ κ u v ≤ M_tail := fun _ _ huv ↦
    superexp_tail_bound hadm.one_le_dim hα_pos hψ hκ hβ1 hβtop (by positivity) hR_pos hρ_gt1
      ha_pos ha_inv2 hM_le_Rp huv
  have hdavies := hmaster ht_pos hρ_pos hlam_pos hM_out_nn (by positivity) hxy htail hM_out_bd
  have ht_pow : t ^ (-(d : ℝ) / α) ≤
      T ^ (-(d : ℝ) / α - 1) * t * Real.exp (((d : ℝ) / α + 1) * L) := by
    have hid : t ^ (-(d : ℝ) / α) = t * (t⁻¹) ^ ((d : ℝ) / α + 1) := by
      rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le,
        show t ^ (-(d : ℝ) / α) = t ^ (1 + -((d : ℝ) / α + 1)) by congr 1; ring,
        Real.rpow_add ht_pos, Real.rpow_one]
    have htinv_le : t⁻¹ ≤ T⁻¹ * Real.exp L := by
      rw [ht_expL, mul_inv, mul_inv, Real.exp_neg, inv_inv]
      have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
      calc T⁻¹ * R⁻¹ * Real.exp L ≤ T⁻¹ * 1 * Real.exp L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRinv (inv_nonneg.mpr hT.le)) (Real.exp_nonneg _)
        _ = T⁻¹ * Real.exp L := by ring
    have hpow := Real.rpow_le_rpow (inv_nonneg.mpr ht_pos.le) htinv_le
      (by positivity : (0 : ℝ) ≤ (d : ℝ) / α + 1)
    rw [Real.mul_rpow (inv_nonneg.mpr hT.le) (Real.exp_nonneg _),
      Real.inv_rpow hT.le, ← Real.rpow_neg hT.le, ← Real.exp_mul,
      show -((d : ℝ) / α + 1) = -(d : ℝ) / α - 1 by ring, mul_comm L] at hpow
    rw [hid]
    calc t * (t⁻¹) ^ ((d : ℝ) / α + 1)
        ≤ t * (T ^ (-(d : ℝ) / α - 1) * Real.exp (((d : ℝ) / α + 1) * L)) :=
          mul_le_mul_of_nonneg_left hpow ht_pos.le
      _ = T ^ (-(d : ℝ) / α - 1) * t * Real.exp (((d : ℝ) / α + 1) * L) := by ring
  have hterm1 : C_m * t ^ (-(d : ℝ) / α) *
      Real.exp (C_exp * ((min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out) * t -
        lam * R / 16) ≤
      C_m * T ^ (-(d : ℝ) / α - 1) * (t * Real.exp (-a * M_min)) := by
    calc C_m * t ^ (-(d : ℝ) / α) *
          Real.exp (C_exp * ((min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out) * t -
            lam * R / 16)
        ≤ C_m * (T ^ (-(d : ℝ) / α - 1) * t * Real.exp (((d : ℝ) / α + 1) * L)) *
            Real.exp (-(lam * R / 32)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_pow hCm.le)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
      _ = C_m * T ^ (-(d : ℝ) / α - 1) * t *
            Real.exp (((d : ℝ) / α + 1) * L - lam * R / 32) := by
          rw [show ((d : ℝ) / α + 1) * L - lam * R / 32 =
                ((d : ℝ) / α + 1) * L + -(lam * R / 32) by ring, Real.exp_add]; ring
      _ ≤ C_m * T ^ (-(d : ℝ) / α - 1) * t * Real.exp (-a * M_min) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = C_m * T ^ (-(d : ℝ) / α - 1) * (t * Real.exp (-a * M_min)) := by ring
  calc p t x₀ y₀
      ≤ C_m * T ^ (-(d : ℝ) / α - 1) * (t * Real.exp (-a * M_min)) + t * M_tail :=
        hdavies.trans (add_le_add hterm1 le_rfl)
    _ = (C_m * T ^ (-(d : ℝ) / α - 1) + L₃ * L₁⁻¹) * (t * Real.exp (-a * M_min)) := by
        dsimp only [M_tail]; ring

private lemma exists_wholeSpace_superexp_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) {T : ℝ} (hT : 0 < T) :
    ∃ C₂ ≥ 1, ∃ c ≥ 1, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ c * stableLikeSmallTimeProfile β d α C₂⁻¹ 1 T t ‖x - y‖ := by
  have hadm := hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρκ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  let p_β : ℝ := β.toReal
  have hp_gt1 : 1 < p_β := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hp_pos : 0 < p_β := zero_lt_one.trans hp_gt1
  let p₀ : ℝ := (p_β - 1) / p_β
  have hp₀_pos : 0 < p₀ := div_pos (by linarith) hp_pos
  obtain ⟨C_poly, hCpoly_ge1, hpoly⟩ := exists_wholeSpace_poly_upper hsys hT
  have hCpoly_pos : 0 < C_poly := zero_lt_one.trans_le hCpoly_ge1
  obtain ⟨C_u2, hCu2_pos, hpoly2⟩ :=
    exists_wholeSpace_poly_tail_upper hsys (m := 2) (by norm_num) hT
  obtain ⟨C_m, hCm_pos, C_exp, hCexp_pos, hmaster⟩ :=
    exists_wholeSpace_master_annulus_bound hsys
  obtain ⟨A₀, hA₀_pos, A_exp, hAexp_gt1, hshell⟩ :=
    young_exp_superexp_shell_bound hadm hψ hβ1 hβtop
  let c₀₂ : ℝ := 1 / (32 * ((d : ℝ) / α + 2))
  have hc₀₂_pos : 0 < c₀₂ := by positivity
  let R₀ : ℝ := max 2 (2 / c₀₂)
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left _ _
  let δ₁ : ℝ := (64 * ((d : ℝ) / α + 1) * (2 * A_exp) ^ p₀) ^ (-p_β)
  have hδ₁_pos : 0 < δ₁ := by positivity
  let K₁ : ℝ := max (2 * A_exp) (2 * Real.log (max 1 (32 * C_exp * A₀ * T)))
  let a : ℝ := min 1 (min (1 / (64 * (2 * A_exp) ^ p₀))
    (min (γ₁ * (2 : ℝ) ^ (-p_β)) (min (γ₁ * c₀₂ ^ p_β) δ₁)))
  have ha_pos : 0 < a := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) hδ₁_pos)))
  have ha_le1 : a ≤ 1 := min_le_left _ _
  have ha_le_dav : a ≤ 1 / (64 * (2 * A_exp) ^ p₀) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ha_le_tail2 : a ≤ γ₁ * (2 : ℝ) ^ (-p_β) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha_le_tailc : a ≤ γ₁ * c₀₂ ^ p_β :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have ha_le_δ₁ : a ≤ δ₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  let C₂ : ℝ := a⁻¹
  have hC₂_ge1 : 1 ≤ C₂ := (one_le_inv₀ ha_pos).mpr ha_le1
  have hC₂_inv : C₂⁻¹ = a := inv_inv a
  let C_bdd : ℝ := C_poly * Real.exp ((max R₀ (Real.exp K₁)) ^ p_β)
  let C_hi : ℝ := C_u2 * T * c₀₂ ^ (-α) + L₃ * L₁⁻¹
  let C_mid : ℝ := C_m * T ^ (-(d : ℝ) / α - 1) + L₃ * L₁⁻¹
  let c : ℝ := max C_poly (max C_bdd (max C_hi C_mid))
  have hc_ge1 : 1 ≤ c := hCpoly_ge1.trans (le_max_left _ _)
  refine ⟨C₂, hC₂_ge1, c, hc_ge1, fun t ht x₀ y₀ ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  rw [hC₂_inv]
  by_cases hxy : x₀ = y₀
  · subst hxy
    rw [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right ht_pos hT]
    exact (hpoly t ht x₀ x₀).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _))
  · let R : ℝ := ‖x₀ - y₀‖
    have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    by_cases hR1 : R < 1
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hR_pos hR1]
      exact ((hpoly t ht x₀ y₀).2 hxy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (le_min (Real.rpow_nonneg ht_pos.le _) (by positivity)))
    · push Not at hR1
      rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht_pos hT hR1]
      have hTRt_ge1 : 1 ≤ T * R / t := by rw [one_le_div ht_pos]; nlinarith [ht.2, hT, hR1]
      have hTRt_pos : 0 < T * R / t := zero_lt_one.trans_le hTRt_ge1
      let L : ℝ := Real.log (T * R / t)
      have hL_eq : truncatedPosLog (T * R / t) = L := truncatedPosLog_of_one_le hTRt_ge1
      have hL_nn : 0 ≤ L := Real.log_nonneg hTRt_ge1
      rw [hL_eq]
      let M_min : ℝ := min (R * L ^ p₀) (R ^ p_β)
      have hM_le_Rp : M_min ≤ R ^ p_β := min_le_right _ _
      have hM_le_RL : M_min ≤ R * L ^ p₀ := min_le_left _ _
      by_cases hsmall : R ≤ R₀ ∨ L < K₁
      · have hpoly_t : p t x₀ y₀ ≤ C_poly * t := by
          have h1 := ((hpoly t ht x₀ y₀).2 hxy).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpoly_pos.le)
          have hRp_le1 : R ^ (-(d : ℝ) - α) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
          calc p t x₀ y₀ ≤ C_poly * (t * 1) :=
                h1.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hRp_le1 ht_pos.le) hCpoly_pos.le)
            _ = C_poly * t := by rw [mul_one]
        have hR_bd : R ≤ max R₀ (Real.exp K₁) := by
          rcases hsmall with h1 | h2
          · exact h1.trans (le_max_left _ _)
          · have hTR_lt : T * R / t < Real.exp K₁ := by
              rw [← Real.exp_log hTRt_pos]; exact Real.exp_lt_exp.mpr h2
            have hR_lt : R ≤ T * R / t := by rw [le_div_iff₀ ht_pos]; nlinarith [ht.2, hR_pos]
            exact (hR_lt.trans hTR_lt.le).trans (le_max_right _ _)
        have hexp_abs :
            1 ≤ Real.exp ((max R₀ (Real.exp K₁)) ^ p_β) * Real.exp (-a * M_min) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have h1 : R ^ p_β ≤ (max R₀ (Real.exp K₁)) ^ p_β :=
            Real.rpow_le_rpow hR_pos.le hR_bd hp_pos.le
          have hM_nn : 0 ≤ M_min := le_min (by positivity) (by positivity)
          have h2 : a * M_min ≤ R ^ p_β := by
            calc a * M_min ≤ 1 * R ^ p_β := mul_le_mul ha_le1 hM_le_Rp hM_nn zero_le_one
              _ = R ^ p_β := one_mul _
          linarith
        have hCbdd_le : C_bdd ≤ c := (le_max_left _ _).trans (le_max_right _ _)
        calc p t x₀ y₀ ≤ C_poly * t * 1 := by rwa [mul_one]
          _ ≤ C_poly * t *
                (Real.exp ((max R₀ (Real.exp K₁)) ^ p_β) * Real.exp (-a * M_min)) :=
              mul_le_mul_of_nonneg_left hexp_abs (by positivity)
          _ = C_bdd * (t * Real.exp (-a * M_min)) := by dsimp only [C_bdd]; ring
          _ ≤ c * (t * Real.exp (-a * M_min)) :=
              mul_le_mul_of_nonneg_right hCbdd_le (by positivity)
      · push Not at hsmall
        have hR_gt_R₀ : R₀ < R := hsmall.1
        have hL_ge_K₁ : K₁ ≤ L := hsmall.2
        by_cases hL_big : δ₁ * R ^ p_β ≤ L
        · have hρ_gt1 : 1 < c₀₂ * R := by
            have h1 : 2 / c₀₂ < R := (le_max_right _ _).trans_lt hR_gt_R₀
            have h2 := mul_lt_mul_of_pos_left h1 hc₀₂_pos
            rw [mul_div_cancel₀ _ hc₀₂_pos.ne'] at h2; linarith
          have hbd := superexp_case_large_L hsys hψ hκ hβ1 hβtop hT hCu2_pos ht hpoly2
            hxy hR1 hρ_gt1 ha_pos ha_le_tailc ha_le_δ₁ hM_le_Rp hL_big
          have hChi_le : C_hi ≤ c :=
            (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          exact hbd.trans (mul_le_mul_of_nonneg_right hChi_le (by positivity))
        · push Not at hL_big
          have hR_gt2 : 2 < R := hR₀_ge2.trans_lt hR_gt_R₀
          have hbd := superexp_case_davies hsys hψ hκ hβ1 hβtop hT hCm_pos hCexp_pos
            hA₀_pos hAexp_gt1 ht hmaster hshell hxy hR_gt2 ha_pos ha_le_dav ha_le_tail2
            hM_le_Rp hM_le_RL ((le_max_left _ _).trans hL_ge_K₁)
            ((le_max_right _ _).trans hL_ge_K₁) hL_big
          have hCmid_le : C_mid ≤ c :=
            (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          exact hbd.trans (mul_le_mul_of_nonneg_right hCmid_le (by positivity))

end SuperexpRegime

/-! ### 2. Truncated Regime $\beta = \infty$ -/

section TruncatedRegime

variable {d : ℕ} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma truncated_unit_shell_bound (hadm : IsAdmissibleJumpKernel ⊤ α ψ κ) :
    ∃ B₀ > 0, ∀ {lam R : ℝ}, 1 ≤ lam → 1 ≤ R →
      ∃ M_out ≥ 0,
        (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
              Metric.ball 0 (min 1 (min lam⁻¹ R)),
            Real.exp (2 * lam * ‖h‖) *
              stableLikeRadialProfile ⊤ d α ψ ‖h‖ ≤ M_out) ∧
        (min (1 : ℝ) 1) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out ≤
          B₀ * Real.exp (4 * lam) := by
  have hα_pos : 0 < α := hadm.alpha_pos
  have hα_lt : α < 2 := hadm.alpha_lt_two
  have hψ_has := hadm.hasTemperingProfile
  obtain ⟨C_c, hCc_pos, hcomp⟩ := rpow_compl_ball_bound_canon hadm.one_le_dim hα_pos hα_lt
  refine ⟨9 + 8 * C_c, by positivity, fun {lam R} hlam hR ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hr₀_eq : min 1 (min lam⁻¹ R) = lam⁻¹ := by
    have hinv_le1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
    rw [min_eq_left (hinv_le1.trans hR), min_eq_right hinv_le1]
  have hr₀_pos : 0 < min 1 (min lam⁻¹ R) := by rw [hr₀_eq]; exact inv_pos.mpr hlam_pos
  have hlam_α : lam ^ α ≤ 8 * Real.exp (lam / 2) :=
    rpow_le_eight_exp_half hα_pos hα_lt hlam_pos
  let M_out : ℝ := Real.exp (2 * lam) * (C_c * lam ^ α)
  refine ⟨M_out, by positivity, ?_, ?_⟩
  · have hS_m : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
        Metric.ball 0 (min 1 (min lam⁻¹ R))) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hint_j := integrableOn_exp_radial_outer hadm (ρ := 1) hlam_pos hr₀_pos
    have hcomp_bd := hcomp hr₀_pos
    have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
        Metric.ball 0 (min 1 (min lam⁻¹ R))) ⊆ (Metric.ball 0 (min 1 (min lam⁻¹ R)))ᶜ :=
      fun _ hh ↦ hh.2
    have hpt : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
          Metric.ball 0 (min 1 (min lam⁻¹ R)),
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile ⊤ d α ψ ‖h‖ ≤
          Real.exp (2 * lam) * ‖h‖ ^ (-(d : ℝ) - α) := by
      intro h hh
      have hh_le1 : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
      have hh_ger₀ : min 1 (min lam⁻¹ R) ≤ ‖h‖ :=
        not_lt.mp (by simpa only [Metric.mem_ball, dist_zero_right] using hh.2)
      have hh_pos : 0 < ‖h‖ := hr₀_pos.trans_le hh_ger₀
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hlam_pos, hh_le1]))
        (stableLikeRadialProfile_le_rpow d α hψ_has hh_pos)
        (stableLikeRadialProfile_nonneg d α hψ_has ‖h‖) (Real.exp_nonneg _)
    have hmono := setIntegral_mono_on hint_j
      ((hcomp_bd.1.mono_set hsub).const_mul (Real.exp (2 * lam))) hS_m hpt
    rw [integral_const_mul] at hmono
    have hset := setIntegral_mono_set hcomp_bd.1 (ae_of_all _ fun h ↦
      Real.rpow_nonneg (norm_nonneg h) _) (Eventually.of_forall hsub)
    have hr₀_pow : (min 1 (min lam⁻¹ R)) ^ (-α) = lam ^ α := by
      rw [hr₀_eq, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, neg_neg]
    calc ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
            Metric.ball 0 (min 1 (min lam⁻¹ R)),
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile ⊤ d α ψ ‖h‖
        ≤ Real.exp (2 * lam) * (C_c * (min 1 (min lam⁻¹ R)) ^ (-α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left (hset.trans hcomp_bd.2) (Real.exp_nonneg _))
      _ = M_out := by rw [hr₀_pow]
  · rw [min_self, Real.one_rpow, hr₀_eq, Real.inv_rpow hlam_pos.le,
      ← Real.rpow_neg hlam_pos.le, neg_neg]
    have h1 : (1 : ℝ) ≤ Real.exp (4 * lam) := Real.one_le_exp (by positivity)
    have h2 : lam ^ α ≤ 8 * Real.exp (4 * lam) :=
      hlam_α.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have h3 : M_out ≤ 8 * C_c * Real.exp (4 * lam) := by
      calc M_out = C_c * (Real.exp (2 * lam) * lam ^ α) := by dsimp only [M_out]; ring
        _ ≤ C_c * (Real.exp (2 * lam) * (8 * Real.exp (lam / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_α (Real.exp_nonneg _))
              hCc_pos.le
        _ = 8 * C_c * Real.exp (2 * lam + lam / 2) := by rw [Real.exp_add]; ring
        _ ≤ 8 * C_c * Real.exp (4 * lam) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    linarith

private lemma exists_wholeSpace_truncated_upper (hsys : IsJumpHuntHeatKernel ⊤ α ψ κ p pD)
    {T : ℝ} (hT : 0 < T) :
    ∃ C₂ ≥ 1, ∃ c ≥ 1, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ c * stableLikeSmallTimeProfile ⊤ d α C₂⁻¹ 1 T t ‖x - y‖ := by
  have hadm := hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  obtain ⟨C_poly, hCpoly_ge1, hpoly⟩ := exists_wholeSpace_poly_upper hsys hT
  have hCpoly_pos : 0 < C_poly := zero_lt_one.trans_le hCpoly_ge1
  obtain ⟨C_m, hCm_pos, C_exp, hCexp_pos, hmaster⟩ :=
    exists_wholeSpace_master_annulus_bound hsys
  obtain ⟨B₀, hB₀_pos, hshell⟩ := truncated_unit_shell_bound hadm
  let R₁ : ℝ := max 1 (512 * ((d : ℝ) / α))
  have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le hR₁_ge1
  let K₂ : ℝ := max 8 (2 * Real.log (max 1 (32 * C_exp * B₀ * T)))
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a : ℝ := min (1 / 512) R₁⁻¹
  have ha_pos : 0 < a := lt_min (by norm_num) (inv_pos.mpr hR₁_pos)
  have ha_le_512 : a ≤ 1 / 512 := min_le_left _ _
  have ha_le_invR₁ : a ≤ R₁⁻¹ := min_le_right _ _
  have ha_le1 : a ≤ 1 := ha_le_512.trans (by norm_num)
  let C₂ : ℝ := a⁻¹
  have hC₂_ge1 : 1 ≤ C₂ := (one_le_inv₀ ha_pos).mpr ha_le1
  have hC₂_inv : C₂⁻¹ = a := inv_inv a
  let C_near : ℝ := C_poly * T * R₁
  let C_mod : ℝ := C_poly * T * Real.exp (a * Real.exp K₂ * K₂)
  let C_far : ℝ := C_m * T ^ (-(d : ℝ) / α)
  let c : ℝ := max C_poly (max C_near (max C_mod C_far))
  have hc_ge1 : 1 ≤ c := hCpoly_ge1.trans (le_max_left _ _)
  refine ⟨C₂, hC₂_ge1, c, hc_ge1, fun t ht x₀ y₀ ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  rw [hC₂_inv]
  by_cases hxy : x₀ = y₀
  · subst hxy
    rw [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right ht_pos hT]
    exact (hpoly t ht x₀ x₀).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _))
  · let R : ℝ := ‖x₀ - y₀‖
    have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    by_cases hR1 : R < 1
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one ENNReal.one_lt_top ht_pos hT hR_pos hR1]
      exact ((hpoly t ht x₀ y₀).2 hxy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (le_min (Real.rpow_nonneg ht_pos.le _) (by positivity)))
    · push Not at hR1
      rw [stableLikeSmallTimeProfile_of_top ht_pos hT hR1]
      have hTRt_ge1 : 1 ≤ T * R / t := by rw [one_le_div ht_pos]; nlinarith [ht.2, hT, hR1]
      have hTRt_pos : 0 < T * R / t := zero_lt_one.trans_le hTRt_ge1
      have hratio_pos : 0 < t / (T * R) := div_pos ht_pos (mul_pos hT hR_pos)
      have hratio_le1 : t / (T * R) ≤ 1 :=
        (div_le_one (mul_pos hT hR_pos)).mpr (by nlinarith [ht.2, hT, hR1])
      let L : ℝ := Real.log (T * R / t)
      have hL_nn : 0 ≤ L := Real.log_nonneg hTRt_ge1
      have ht_expL : t = T * R * Real.exp (-L) := by
        dsimp only [L]; rw [Real.exp_neg, Real.exp_log hTRt_pos]
        field_simp [ht_pos.ne', hT.ne', hR_pos.ne']
      have hprof_eq : (t / (T * R)) ^ (a * R) = Real.exp (-a * R * L) := by
        have h1 : t / (T * R) = Real.exp (-L) := by
          dsimp only [L]; rw [Real.exp_neg, Real.exp_log hTRt_pos, inv_div]
        rw [h1, ← Real.exp_mul]; congr 1; ring
      have hpoly_t : p t x₀ y₀ ≤ C_poly * t := by
        have h1 := ((hpoly t ht x₀ y₀).2 hxy).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpoly_pos.le)
        have hRp_le1 : R ^ (-(d : ℝ) - α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
        calc p t x₀ y₀ ≤ C_poly * (t * 1) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hRp_le1 ht_pos.le) hCpoly_pos.le)
          _ = C_poly * t := by rw [mul_one]
      by_cases hR_lt : R < R₁
      · have haR_le1 : a * R ≤ 1 := by
          calc a * R ≤ R₁⁻¹ * R₁ :=
                mul_le_mul ha_le_invR₁ hR_lt.le hR_pos.le (by positivity)
            _ = 1 := inv_mul_cancel₀ hR₁_pos.ne'
        have hpow_le : t / (T * R) ≤ (t / (T * R)) ^ (a * R) := by
          calc t / (T * R) = (t / (T * R)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (t / (T * R)) ^ (a * R) :=
                Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 haR_le1
        have ht_le : t ≤ T * R₁ * (t / (T * R)) ^ (a * R) := by
          calc t = (T * R) * (t / (T * R)) := by field_simp [hT.ne', hR_pos.ne']
            _ ≤ (T * R₁) * (t / (T * R)) ^ (a * R) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hR_lt.le hT.le) hpow_le hratio_pos.le
                  (by positivity)
        have hCnear_le : C_near ≤ c := (le_max_left _ _).trans (le_max_right _ _)
        calc p t x₀ y₀ ≤ C_poly * (T * R₁ * (t / (T * R)) ^ (a * R)) :=
              hpoly_t.trans (mul_le_mul_of_nonneg_left ht_le hCpoly_pos.le)
          _ = C_near * (t / (T * R)) ^ (a * R) := by dsimp only [C_near]; ring
          _ ≤ c * (t / (T * R)) ^ (a * R) :=
              mul_le_mul_of_nonneg_right hCnear_le (by positivity)
      · push Not at hR_lt
        by_cases hL_lt : L < K₂
        · have hR_lt_eK : R ≤ Real.exp K₂ := by
            have hTR_lt : T * R / t < Real.exp K₂ := by
              rw [← Real.exp_log hTRt_pos]; exact Real.exp_lt_exp.mpr hL_lt
            have hR_le : R ≤ T * R / t := by rw [le_div_iff₀ ht_pos]; nlinarith [ht.2, hR_pos]
            exact hR_le.trans hTR_lt.le
          have hexp_abs : 1 ≤ Real.exp (a * Real.exp K₂ * K₂) * Real.exp (-a * R * L) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            have h1 : a * R * L ≤ a * Real.exp K₂ * K₂ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hR_lt_eK ha_pos.le) hL_lt.le hL_nn
                (by positivity)
            linarith
          have hCmod_le : C_mod ≤ c :=
            (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          rw [hprof_eq]
          calc p t x₀ y₀ ≤ C_poly * T * 1 := by
                rw [mul_one]
                exact hpoly_t.trans (mul_le_mul_of_nonneg_left ht.2 hCpoly_pos.le)
            _ ≤ C_poly * T * (Real.exp (a * Real.exp K₂ * K₂) * Real.exp (-a * R * L)) :=
                mul_le_mul_of_nonneg_left hexp_abs (by positivity)
            _ = C_mod * Real.exp (-a * R * L) := by dsimp only [C_mod]; ring
            _ ≤ c * Real.exp (-a * R * L) :=
                mul_le_mul_of_nonneg_right hCmod_le (Real.exp_nonneg _)
        · push Not at hL_lt
          let lam : ℝ := L / 8
          have hlam_ge1 : 1 ≤ lam := by
            have h8 : 8 ≤ L := (le_max_left _ _).trans hL_lt
            dsimp only [lam]; linarith
          have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
          obtain ⟨M_out, hM_out_nn, hM_out_bd, hshell_bd⟩ := hshell hlam_ge1 hR1
          have htail : ∀ u v : EuclideanSpace ℝ (Fin d), 1 < ‖u - v‖ →
              stableLikeJumpKernel ⊤ α ψ κ u v ≤ 0 := fun u v huv ↦ by
            rw [stableLikeJumpKernel_apply, stableLikeRadialProfile_top_of_one_lt d α ψ huv,
              mul_zero]
          have hdavies :=
            hmaster ht_pos zero_lt_one hlam_pos hM_out_nn le_rfl hxy htail hM_out_bd
          rw [mul_zero, add_zero] at hdavies
          have hCexp_term : C_exp * ((min (1 : ℝ) 1) ^ (-α) +
              (min 1 (min lam⁻¹ R)) ^ (-α) + M_out) * t ≤ lam * R / 32 := by
            have hL_log : 2 * Real.log (max 1 (32 * C_exp * B₀ * T)) ≤ L :=
              (le_max_right _ _).trans hL_lt
            have hconst_le : 32 * C_exp * B₀ * T ≤ Real.exp (L / 2) := by
              calc 32 * C_exp * B₀ * T ≤ max 1 (32 * C_exp * B₀ * T) := le_max_right _ _
                _ = Real.exp (Real.log (max 1 (32 * C_exp * B₀ * T))) :=
                    (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
                _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
            have hexp_t : C_exp * B₀ * Real.exp (L / 2) * t ≤ R / 32 := by
              calc C_exp * B₀ * Real.exp (L / 2) * t
                  = (32 * C_exp * B₀ * T) * (Real.exp (L / 2) * Real.exp (-L)) * (R / 32) := by
                    rw [ht_expL]; ring
                _ = (32 * C_exp * B₀ * T) * Real.exp (-(L / 2)) * (R / 32) := by
                    rw [← Real.exp_add, show L / 2 + -L = -(L / 2) by ring]
                _ ≤ Real.exp (L / 2) * Real.exp (-(L / 2)) * (R / 32) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hconst_le (Real.exp_nonneg _)) (by positivity)
                _ = R / 32 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            calc C_exp * ((min (1 : ℝ) 1) ^ (-α) + (min 1 (min lam⁻¹ R)) ^ (-α) + M_out) * t
                ≤ C_exp * (B₀ * Real.exp (4 * lam)) * t :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hshell_bd hCexp_pos.le) ht_pos.le
              _ = C_exp * B₀ * Real.exp (L / 2) * t := by
                  rw [show (4 : ℝ) * lam = L / 2 by dsimp only [lam]; ring]; ring
              _ ≤ R / 32 := hexp_t
              _ ≤ lam * R / 32 := by nlinarith [hlam_ge1, hR_pos]
          have ht_pow : t ^ (-(d : ℝ) / α) ≤
              T ^ (-(d : ℝ) / α) * Real.exp (((d : ℝ) / α) * L) := by
            have htinv_le : t⁻¹ ≤ T⁻¹ * Real.exp L := by
              rw [ht_expL, mul_inv, mul_inv, Real.exp_neg, inv_inv]
              have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
              calc T⁻¹ * R⁻¹ * Real.exp L ≤ T⁻¹ * 1 * Real.exp L :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hRinv (inv_nonneg.mpr hT.le))
                      (Real.exp_nonneg _)
                _ = T⁻¹ * Real.exp L := by ring
            have hpow := Real.rpow_le_rpow (inv_nonneg.mpr ht_pos.le) htinv_le
              (by positivity : (0 : ℝ) ≤ (d : ℝ) / α)
            rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le,
              Real.mul_rpow (inv_nonneg.mpr hT.le) (Real.exp_nonneg _),
              Real.inv_rpow hT.le, ← Real.rpow_neg hT.le, ← Real.exp_mul,
              show -((d : ℝ) / α) = -(d : ℝ) / α by ring, mul_comm L] at hpow
            exact hpow
          have hdαL_le : ((d : ℝ) / α) * L ≤ R * L / 512 := by
            have h512 : 512 * ((d : ℝ) / α) ≤ R := (le_max_right _ _).trans hR_lt
            have hmul := mul_le_mul_of_nonneg_right h512 hL_nn
            linarith
          have haRL_le : a * R * L ≤ R * L / 512 := by
            have hmul := mul_le_mul_of_nonneg_right ha_le_512 (mul_nonneg hR_pos.le hL_nn)
            linarith
          have hCfar_le : C_far ≤ c :=
            (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          rw [hprof_eq]
          calc p t x₀ y₀
              ≤ C_m * (T ^ (-(d : ℝ) / α) * Real.exp (((d : ℝ) / α) * L)) *
                  Real.exp (-(lam * R / 32)) :=
                hdavies.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht_pow hCm_pos.le)
                  (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity))
            _ = C_far * Real.exp (((d : ℝ) / α) * L - R * L / 256) := by
                dsimp only [C_far, lam]; rw [sub_eq_add_neg, Real.exp_add]; ring_nf
            _ ≤ C_far * Real.exp (-a * R * L) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
            _ ≤ c * Real.exp (-a * R * L) :=
                mul_le_mul_of_nonneg_right hCfar_le (Real.exp_nonneg _)

end TruncatedRegime

/-! ### 3. Rescaling Comparison and Unified Four-Regime Upper Bound -/

section UnifiedWholeSpaceUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Radial rescaling monotonicity of `stableLikeSmallTimeProfile`: shrinking $r$ to $r / k$
($k \ge 1$) increases $\Psi^1_{a, b, T}(t, r)$ whenever $\beta \le 1$, $r < 1$, or $k \le r$. -/
theorem stableLikeSmallTimeProfile_le_div_of_one_le (β : ℝ≥0∞) (d : ℕ)
    {α a b T t r k : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (htT : t ≤ T) (hr : 0 < r)
    (hk : 1 ≤ k) (hcase : β ≤ 1 ∨ r < 1 ∨ k ≤ r) :
    stableLikeSmallTimeProfile β d α a b T t r ≤
      stableLikeSmallTimeProfile β d α a b T t (r / k) := by
  have hT : 0 < T := ht.trans_le htT
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hrk_pos : 0 < r / k := div_pos hr hk_pos
  have hrk_le : r / k ≤ r := div_le_self hr.le hk
  have hrpow_anti : r ^ (-(d : ℝ) - α) ≤ (r / k) ^ (-(d : ℝ) - α) :=
    Real.rpow_le_rpow_of_nonpos hrk_pos hrk_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
  by_cases hβ1 : β ≤ 1
  · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht hT hr,
      stableLikeSmallTimeProfile_of_le_one hβ1 ht hT hrk_pos]
    refine min_le_min le_rfl ?_
    have hexp : Real.exp (-b * r ^ β.toReal) ≤ Real.exp (-b * (r / k) ^ β.toReal) := by
      refine Real.exp_le_exp.mpr ?_
      have hrp := Real.rpow_le_rpow hrk_pos.le hrk_le (ENNReal.toReal_nonneg (a := β))
      have hmul := mul_le_mul_of_nonneg_left hrp hb
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_anti ht.le) hexp (Real.exp_nonneg _)
      (by positivity)
  · push Not at hβ1
    rcases hcase with hle | hr1 | hkr
    · exact (not_le.mpr hβ1 hle).elim
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht hT hr hr1,
        stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht hT hrk_pos (hrk_le.trans_lt hr1)]
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hrpow_anti ht.le)
    · have hrk_ge1 : 1 ≤ r / k := (one_le_div hk_pos).mpr hkr
      have hr_ge1 : 1 ≤ r := hrk_ge1.trans hrk_le
      by_cases hβtop : β ≠ ⊤
      · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht hT hr_ge1,
          stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht hT hrk_ge1]
        have hp_gt1 : 1 < β.toReal :=
          ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
        have hp₀_nn : 0 ≤ (β.toReal - 1) / β.toReal := div_nonneg (by linarith) (by linarith)
        have hlog_le : truncatedPosLog (T * (r / k) / t) ≤ truncatedPosLog (T * r / t) :=
          monotone_truncatedPosLog (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrk_le hT.le) ht.le)
        have hmin_le : min ((r / k) * (truncatedPosLog (T * (r / k) / t)) ^
              ((β.toReal - 1) / β.toReal)) ((r / k) ^ β.toReal) ≤
            min (r * (truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal))
              (r ^ β.toReal) :=
          min_le_min
            (mul_le_mul hrk_le (Real.rpow_le_rpow (truncatedPosLog_nonneg _) hlog_le hp₀_nn)
              (Real.rpow_nonneg (truncatedPosLog_nonneg _) _) hr.le)
            (Real.rpow_le_rpow hrk_pos.le hrk_le (by linarith))
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht.le
        have hmul := mul_le_mul_of_nonneg_left hmin_le ha
        linarith
      · push Not at hβtop; subst hβtop
        rw [stableLikeSmallTimeProfile_of_top ht hT hr_ge1,
          stableLikeSmallTimeProfile_of_top ht hT hrk_ge1]
        have hq1_pos : 0 < t / (T * r) := div_pos ht (mul_pos hT hr)
        have hq2_pos : 0 < t / (T * (r / k)) := div_pos ht (mul_pos hT hrk_pos)
        have hq2_le1 : t / (T * (r / k)) ≤ 1 :=
          (div_le_one (mul_pos hT hrk_pos)).mpr (htT.trans (le_mul_of_one_le_right hT.le hrk_ge1))
        have hq_le : t / (T * r) ≤ t / (T * (r / k)) :=
          div_le_div_of_nonneg_left ht.le (mul_pos hT hrk_pos)
            (mul_le_mul_of_nonneg_left hrk_le hT.le)
        calc (t / (T * r)) ^ (a * r)
            ≤ (t / (T * (r / k))) ^ (a * r) :=
              Real.rpow_le_rpow hq1_pos.le hq_le (mul_nonneg ha hr.le)
          _ ≤ (t / (T * (r / k))) ^ (a * (r / k)) :=
              Real.rpow_le_rpow_of_exponent_ge hq2_pos hq2_le1
                (mul_le_mul_of_nonneg_left hrk_le ha)

/-- **Unified Four-Regime Whole-Space Small-Time Heat-Kernel Upper Bound**: for every Euclidean
symmetric pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD`, there exists a
global tempering rate $\gamma \ge 1$ (independent of $T$) such that for every $T > 0$, there exist
$C_2 \ge 1$ and $c \ge 1$ satisfying
$$p(t, x, y) \le c\,\Psi^1_{C_2^{-1}, \gamma^{-1}, T}(t, \|x - y\| / k)$$
uniformly for all $k \ge 1$, $t \in (0, T]$, and $x, y \in \mathbb{R}^d$. -/
theorem exists_wholeSpace_smallTime_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ 1, ∀ {T : ℝ}, 0 < T →
      ∃ C₂ ≥ 1, ∃ c ≥ 1, ∀ {k : ℝ}, 1 ≤ k → ∀ t ∈ Ioc 0 T,
        ∀ x y : EuclideanSpace ℝ (Fin d),
          p t x y ≤
            c * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / k) := by
  have hadm := hsys.admissible
  have hα_pos : 0 < α := hadm.alpha_pos
  have hlift : ∀ {γ : ℝ}, 1 ≤ γ →
      (∀ {T : ℝ}, 0 < T → ∃ C₂ ≥ 1, ∃ c₀ ≥ 1, ∀ t ∈ Ioc 0 T,
        ∀ x y : EuclideanSpace ℝ (Fin d),
          p t x y ≤
            c₀ * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t ‖x - y‖) →
      ∃ γ' ≥ 1, ∀ {T : ℝ}, 0 < T → ∃ C₂ ≥ 1, ∃ c ≥ 1,
        ∀ {k : ℝ}, 1 ≤ k → ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
          p t x y ≤
            c * stableLikeSmallTimeProfile β d α C₂⁻¹ γ'⁻¹ T t (‖x - y‖ / k) := by
    intro γ hγ hbase
    refine ⟨γ, hγ, fun {T} hT ↦ ?_⟩
    obtain ⟨C₂, hC₂_ge1, c₀, hc₀_ge1, h0⟩ := hbase hT
    obtain ⟨C_poly, hCpoly_ge1, hpoly⟩ := exists_wholeSpace_poly_upper hsys hT
    refine ⟨C₂, hC₂_ge1, max c₀ C_poly, hc₀_ge1.trans (le_max_left _ _),
      fun {k} hk t ht x y ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have hc_nn : 0 ≤ max c₀ C_poly := zero_le_one.trans (hc₀_ge1.trans (le_max_left _ _))
    by_cases hxy : x = y
    · subst hxy
      have h1 := h0 t ht x x
      rw [sub_self, norm_zero] at h1 ⊢
      rw [zero_div]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _))
    · have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hk_pos : 0 < k := zero_lt_one.trans_le hk
      by_cases hmid : β ≤ 1 ∨ ‖x - y‖ < 1 ∨ k ≤ ‖x - y‖
      · have hscale := stableLikeSmallTimeProfile_le_div_of_one_le β d hα_pos
          (inv_nonneg.mpr (zero_le_one.trans hC₂_ge1)) (inv_nonneg.mpr (zero_le_one.trans hγ))
          ht_pos ht.2 hR_pos hk hmid
        calc p t x y
            ≤ c₀ * stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t ‖x - y‖ :=
              h0 t ht x y
          _ ≤ max c₀ C_poly *
                stableLikeSmallTimeProfile β d α C₂⁻¹ γ⁻¹ T t (‖x - y‖ / k) :=
              mul_le_mul (le_max_left _ _) hscale
                (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _) hc_nn
      · push Not at hmid
        have hβ1 : 1 < β := hmid.1
        have hRk_lt1 : ‖x - y‖ / k < 1 := (div_lt_one hk_pos).mpr hmid.2.2
        have hrk_pos : 0 < ‖x - y‖ / k := div_pos hR_pos hk_pos
        rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht_pos hT hrk_pos hRk_lt1]
        have hrpow_anti :
            ‖x - y‖ ^ (-(d : ℝ) - α) ≤ (‖x - y‖ / k) ^ (-(d : ℝ) - α) :=
          Real.rpow_le_rpow_of_nonpos hrk_pos (div_le_self hR_pos.le hk)
            (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hmin_le : min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) ≤
            min (t ^ (-(d : ℝ) / α)) (t * (‖x - y‖ / k) ^ (-(d : ℝ) - α)) :=
          min_le_min le_rfl (mul_le_mul_of_nonneg_left hrpow_anti ht_pos.le)
        calc p t x y
            ≤ C_poly * min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
              (hpoly t ht x y).2 hxy
          _ ≤ max c₀ C_poly *
                min (t ^ (-(d : ℝ) / α)) (t * (‖x - y‖ / k) ^ (-(d : ℝ) - α)) :=
              mul_le_mul (le_max_right _ _) hmin_le
                (le_min (Real.rpow_nonneg ht_pos.le _)
                  (mul_nonneg ht_pos.le (Real.rpow_nonneg hR_pos.le _))) hc_nn
  by_cases hβ0 : β = 0
  · subst hβ0
    refine hlift le_rfl fun {T} hT ↦ ?_
    obtain ⟨C_poly, hCpoly_ge1, hpoly⟩ := exists_wholeSpace_poly_upper hsys hT
    refine ⟨1, le_rfl, C_poly * Real.exp 1, by
      have := Real.one_le_exp zero_le_one; nlinarith [hCpoly_ge1], fun t ht x y ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right ht_pos hT]
      exact (hpoly t ht x x).1.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (zero_le_one.trans hCpoly_ge1) (Real.one_le_exp zero_le_one))
        (Real.rpow_nonneg ht_pos.le _))
    · have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [stableLikeSmallTimeProfile_of_le_one zero_le_one ht_pos hT hR_pos,
        ENNReal.toReal_zero, Real.rpow_zero, mul_one, inv_one]
      have hmin : min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) ≤
          Real.exp 1 * min (t ^ (-(d : ℝ) / α))
            (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1)) := by
        rw [mul_min_of_nonneg _ _ (Real.exp_nonneg 1)]
        refine min_le_min
          (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _) (Real.one_le_exp zero_le_one)) ?_
        rw [show Real.exp 1 * (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1)) =
            t * ‖x - y‖ ^ (-(d : ℝ) - α) * (Real.exp 1 * Real.exp (-1)) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      calc p t x y ≤ C_poly * min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
            (hpoly t ht x y).2 hxy
        _ ≤ C_poly * (Real.exp 1 * min (t ^ (-(d : ℝ) / α))
              (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1))) :=
            mul_le_mul_of_nonneg_left hmin (zero_le_one.trans hCpoly_ge1)
        _ = C_poly * Real.exp 1 * min (t ^ (-(d : ℝ) / α))
              (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1)) := by ring
  · by_cases hβ1 : β ≤ 1
    · obtain ⟨γ, hγ_ge1, hsub⟩ := exists_wholeSpace_subexp_upper hsys hβ0 hβ1
      refine hlift hγ_ge1 fun {T} hT ↦ ?_
      obtain ⟨c, hc_ge1, hbd⟩ := hsub hT
      exact ⟨1, le_rfl, c, hc_ge1, fun t ht x y ↦ by simpa only [inv_one] using hbd t ht x y⟩
    · push Not at hβ1
      by_cases hβtop : β ≠ ⊤
      · refine hlift le_rfl fun {T} hT ↦ ?_
        obtain ⟨C₂, hC₂_ge1, c, hc_ge1, hbd⟩ :=
          exists_wholeSpace_superexp_upper hsys hβ1 hβtop hT
        exact ⟨C₂, hC₂_ge1, c, hc_ge1,
          fun t ht x y ↦ by simpa only [inv_one] using hbd t ht x y⟩
      · push Not at hβtop; subst hβtop
        refine hlift le_rfl fun {T} hT ↦ ?_
        obtain ⟨C₂, hC₂_ge1, c, hc_ge1, hbd⟩ := exists_wholeSpace_truncated_upper hsys hT
        exact ⟨C₂, hC₂_ge1, c, hc_ge1,
          fun t ht x y ↦ by simpa only [inv_one] using hbd t ht x y⟩

end UnifiedWholeSpaceUpper

end ProbabilityTheory
