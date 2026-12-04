module

public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceAnnulus

/-!
# Whole-Space Small-Time Polynomial and Subexponential Heat-Kernel Upper Bounds

This module proves the universal polynomial-plus-tail upper bound with arbitrary
$(t / \rho^\alpha)^{m - 1}$ gain (`exists_wholeSpace_poly_tail_upper`), the universal
small-time polynomial bound (`exists_wholeSpace_poly_upper`), and the complete subexponential
upper bound for $0 < \beta \le 1$ (`exists_wholeSpace_subexp_upper`) with a global tempering
rate $\gamma \ge 1$ independent of $T > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary Helpers and Universal Polynomial-Plus-Tail Upper Bound -/

section PolyRegime

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma rpow_le_eight_mul_exp_half' {α x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hx : 0 < x) : x ^ α ≤ 8 * Real.exp (x / 2) := by
  have h1 : x ^ α ≤ 1 + x ^ (2 : ℕ) := by
    by_cases hx1 : x ≤ 1
    · have hle : x ^ α ≤ 1 := Real.rpow_le_one hx.le hx1 hα₀.le
      linarith [sq_nonneg x]
    · push Not at hx1
      have hle : x ^ α ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hα₂.le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
      linarith
  have h2 : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ x / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    linarith
  nlinarith [sq_nonneg x]

private lemma min_rpow_neg_le_add {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b) ^ (-α) ≤ a ^ (-α) + b ^ (-α) := by
  rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)
  · rw [h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)

private lemma rpow_neg_min3_le {lam R α : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    (min 1 (min lam⁻¹ R)) ^ (-α) ≤ 1 + lam ^ α + R ^ (-α) := by
  have h1 := min_rpow_neg_le_add (α := α) zero_lt_one (lt_min (inv_pos.mpr hlam) hR)
  have h2 := min_rpow_neg_le_add (α := α) (inv_pos.mpr hlam) hR
  rw [Real.one_rpow] at h1
  rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, neg_neg] at h2
  linarith

private lemma lam_rpow_mul_t_le_eight {α lam ρ t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hlam : 0 < lam) (hρ : 0 < ρ) (ht : 0 < t)
    (hρ_exp_eq : ρ ^ (-α) * Real.exp (2 * lam * ρ) = t⁻¹) :
    lam ^ α * t ≤ 8 := by
  have hlam_eq : lam = (2 * lam * ρ) * (2 * ρ)⁻¹ := by field_simp [hρ.ne']
  have h2ρ_le : (2 * ρ) ^ (-α) ≤ ρ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hρ (by linarith) (by linarith)
  have hlam_le : lam ^ α ≤ 8 * t⁻¹ := by
    calc lam ^ α = (2 * lam * ρ) ^ α * (2 * ρ) ^ (-α) := by
          conv_lhs => rw [hlam_eq]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      _ ≤ (8 * Real.exp ((2 * lam * ρ) / 2)) * ρ ^ (-α) :=
          mul_le_mul (rpow_le_eight_mul_exp_half' hα₀ hα₂ (by positivity)) h2ρ_le
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ ≤ (8 * Real.exp (2 * lam * ρ)) * ρ ^ (-α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hlam, hρ])) (by norm_num))
            (Real.rpow_nonneg hρ.le _)
      _ = 8 * (ρ ^ (-α) * Real.exp (2 * lam * ρ)) := by ring
      _ = 8 * t⁻¹ := by rw [hρ_exp_eq]
  calc lam ^ α * t ≤ (8 * t⁻¹) * t := mul_le_mul_of_nonneg_right hlam_le ht.le
    _ = 8 := by field_simp [ht.ne']

/-- **Universal Small-Time Polynomial-Plus-Tail Upper Bound**: for any extra power $m \ge 1$ and
time horizon $T > 0$, setting $c_0 := (32 (d / \alpha + m))^{-1}$, there exists $C_u > 0$ such
that for every $t \in (0, T]$, $x_0 \neq y_0$, and tail bound $M_{\mathrm{tail}} \ge 0$ on
$J(u, v)$ for $\|u - v\| > c_0 \|x_0 - y_0\|$,
$$p(t, x_0, y_0) \le C_u\,t\,\|x_0 - y_0\|^{-d-\alpha}\,
  \bigl(t / (c_0 \|x_0 - y_0\|)^\alpha\bigr)^{m - 1} + t\,M_{\mathrm{tail}}.$$ -/
theorem exists_wholeSpace_poly_tail_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {m T : ℝ} (hm : 1 ≤ m) (_hT : 0 < T) :
    let c₀ : ℝ := 1 / (32 * ((d : ℝ) / α + m))
    ∃ C_u > 0, ∀ {t M_tail : ℝ}, t ∈ Ioc 0 T → 0 ≤ M_tail →
      ∀ {x₀ y₀ : EuclideanSpace ℝ (Fin d)}, x₀ ≠ y₀ →
      (∀ x y : EuclideanSpace ℝ (Fin d), c₀ * ‖x₀ - y₀‖ < ‖x - y‖ →
        stableLikeJumpKernel β α ψ κ x y ≤ M_tail) →
      p t x₀ y₀ ≤
        C_u * t * ‖x₀ - y₀‖ ^ (-(d : ℝ) - α) *
          (t / (c₀ * ‖x₀ - y₀‖) ^ α) ^ (m - 1) + t * M_tail := by
  have hadm := hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  have hα_lt : α < 2 := hadm.alpha_lt_two
  have hψ := hadm.hasTemperingProfile
  obtain ⟨C_diag, hCdiag_pos, hdiag⟩ := exists_wholeSpace_diag_upper hsys
  obtain ⟨C_m, hCm_pos, C_exp, hCexp_pos, hmaster⟩ :=
    exists_wholeSpace_master_annulus_bound hsys
  obtain ⟨C_an, hCan_pos, hann⟩ :=
    integral_exp_mul_norm_rpow_annulus_le hadm.one_le_dim hα_pos hα_lt
  let c₀ : ℝ := 1 / (32 * ((d : ℝ) / α + m))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    have hdαm : 1 ≤ 32 * ((d : ℝ) / α + m) := by
      have : 0 ≤ (d : ℝ) / α := by positivity
      linarith
    exact (div_le_one (by positivity)).mpr hdαm
  let K_poly : ℝ := (T + 1) + (T + 9) + C_an * (Real.exp 1 * (T + 9) + 12)
  let C₁ : ℝ := C_diag * Real.exp T * Real.exp ((d : ℝ) / α + m) * c₀ ^ (-(d : ℝ) - α)
  let C₂ : ℝ := C_m * Real.exp (C_exp * K_poly) * c₀ ^ (-(d : ℝ) - α)
  refine ⟨max C₁ C₂, by positivity, fun {t M_tail} ht hMtail {x₀ y₀} hne htail ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  let R : ℝ := ‖x₀ - y₀‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ρ : ℝ := c₀ * R
  have hρ_pos : 0 < ρ := mul_pos hc₀_pos hR_pos
  have hρ_le_R : ρ ≤ R := mul_le_of_le_one_left hR_pos.le hc₀_le1
  have hρα_pos : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ_pos α
  by_cases hcase : ρ ^ α ≤ Real.exp 1 * t
  · -- Near-diagonal case `ρ^α ≤ e * t`: use `exists_wholeSpace_diag_upper`.
    have hp_le := hdiag ht_pos x₀ y₀
    have hexp_t : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
    have htinv : t⁻¹ ≤ Real.exp 1 * ρ ^ (-α) := by
      rw [Real.rpow_neg hρ_pos.le]
      have h1 : t⁻¹ * ρ ^ α ≤ Real.exp 1 := by
        rw [inv_mul_le_iff₀ ht_pos]; linarith
      calc t⁻¹ = (t⁻¹ * ρ ^ α) * (ρ ^ α)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hρα_pos.ne', mul_one]
        _ ≤ Real.exp 1 * (ρ ^ α)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hρα_pos.le)
    have htpow : t ^ (-(d : ℝ) / α) ≤
        Real.exp ((d : ℝ) / α + 1) * c₀ ^ (-(d : ℝ) - α) * (t * R ^ (-(d : ℝ) - α)) := by
      have hid1 : t ^ (-(d : ℝ) / α) = t * (t⁻¹) ^ ((d : ℝ) / α + 1) := by
        rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le,
          show t ^ (-(d : ℝ) / α) = t ^ (1 + -((d : ℝ) / α + 1)) by congr 1; ring,
          Real.rpow_add ht_pos, Real.rpow_one]
      have hpow1 :
          (t⁻¹) ^ ((d : ℝ) / α + 1) ≤ (Real.exp 1 * ρ ^ (-α)) ^ ((d : ℝ) / α + 1) :=
        Real.rpow_le_rpow (inv_nonneg.mpr ht_pos.le) htinv (by positivity)
      have hpow2 : (Real.exp 1 * ρ ^ (-α)) ^ ((d : ℝ) / α + 1) =
          Real.exp ((d : ℝ) / α + 1) * c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) := by
        rw [Real.mul_rpow (Real.exp_nonneg 1) (Real.rpow_nonneg hρ_pos.le _),
          ← Real.exp_mul, one_mul, ← Real.rpow_mul hρ_pos.le,
          show -α * ((d : ℝ) / α + 1) = -(d : ℝ) - α by field_simp [hα_pos.ne']; ring,
          Real.mul_rpow hc₀_pos.le hR_pos.le]; ring
      rw [hid1]
      calc t * (t⁻¹) ^ ((d : ℝ) / α + 1)
          ≤ t * (Real.exp ((d : ℝ) / α + 1) * c₀ ^ (-(d : ℝ) - α) *
              R ^ (-(d : ℝ) - α)) :=
            mul_le_mul_of_nonneg_left (hpow1.trans_eq hpow2) ht_pos.le
        _ = Real.exp ((d : ℝ) / α + 1) * c₀ ^ (-(d : ℝ) - α) *
              (t * R ^ (-(d : ℝ) - α)) := by ring
    have hgain : Real.exp (-(m - 1)) ≤ (t / ρ ^ α) ^ (m - 1) := by
      have hge : (Real.exp 1)⁻¹ ≤ t / ρ ^ α := by
        rw [le_div_iff₀ hρα_pos, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos 1)]; linarith
      calc Real.exp (-(m - 1)) = ((Real.exp 1)⁻¹) ^ (m - 1) := by
            rw [← Real.exp_neg, ← Real.exp_mul]; congr 1; ring
        _ ≤ (t / ρ ^ α) ^ (m - 1) :=
            Real.rpow_le_rpow (inv_nonneg.mpr (Real.exp_nonneg 1)) hge (by linarith)
    have h1 : Real.exp ((d : ℝ) / α + 1) ≤
        Real.exp ((d : ℝ) / α + m) * (t / ρ ^ α) ^ (m - 1) := by
      calc Real.exp ((d : ℝ) / α + 1)
          = Real.exp ((d : ℝ) / α + m) * Real.exp (-(m - 1)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((d : ℝ) / α + m) * (t / ρ ^ α) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left hgain (Real.exp_nonneg _)
    have htM_nn : 0 ≤ t * M_tail := mul_nonneg ht_pos.le hMtail
    have hC1_le : C₁ ≤ max C₁ C₂ := le_max_left _ _
    calc p t x₀ y₀
        ≤ C_diag * Real.exp T * t ^ (-(d : ℝ) / α) :=
          hp_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_t hCdiag_pos.le) (Real.rpow_nonneg ht_pos.le _))
      _ ≤ C_diag * Real.exp T *
            (Real.exp ((d : ℝ) / α + 1) * c₀ ^ (-(d : ℝ) - α) *
              (t * R ^ (-(d : ℝ) - α))) :=
          mul_le_mul_of_nonneg_left htpow (by positivity)
      _ ≤ C_diag * Real.exp T *
            ((Real.exp ((d : ℝ) / α + m) * (t / ρ ^ α) ^ (m - 1)) *
              c₀ ^ (-(d : ℝ) - α) * (t * R ^ (-(d : ℝ) - α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc₀_pos.le _)) (by positivity))
            (by positivity)
      _ = C₁ * t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1) := by dsimp only [C₁]; ring
      _ ≤ max C₁ C₂ * t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1) + t * M_tail := by
          have hfac : 0 ≤ t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hC1_le hfac
          linarith
  · -- Off-diagonal Davies case `e * t < ρ^α`.
    push Not at hcase
    let u : ℝ := ρ ^ α / t
    have hu_gt_e : Real.exp 1 < u := (lt_div_iff₀ ht_pos).mpr hcase
    have hu_pos : 0 < u := (Real.exp_pos 1).trans hu_gt_e
    have hlogu_gt1 : 1 < Real.log u := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hu_gt_e
    have hlogu_pos : 0 < Real.log u := zero_lt_one.trans hlogu_gt1
    let lam : ℝ := Real.log u / (2 * ρ)
    have hlam_pos : 0 < lam := div_pos hlogu_pos (by positivity)
    have h2lamρ : 2 * lam * ρ = Real.log u := by dsimp only [lam]; field_simp [hρ_pos.ne']
    have hexp_2lamρ : Real.exp (2 * lam * ρ) = u := by rw [h2lamρ, Real.exp_log hu_pos]
    have hρ_exp_eq : ρ ^ (-α) * Real.exp (2 * lam * ρ) = t⁻¹ := by
      rw [hexp_2lamρ, Real.rpow_neg hρ_pos.le]
      dsimp only [u]; field_simp [hρα_pos.ne', ht_pos.ne']
    let r₀ : ℝ := min 1 (min lam⁻¹ R)
    have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min (inv_pos.mpr hlam_pos) hR_pos)
    have hρt_le1 : ρ ^ (-α) * t ≤ 1 := by
      rw [Real.rpow_neg hρ_pos.le, inv_mul_le_iff₀ hρα_pos, mul_one]
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [ht_pos]
    have hRt_le1 : R ^ (-α) * t ≤ 1 := by
      have hle : R ^ (-α) ≤ ρ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hρ_pos hρ_le_R (by linarith)
      exact (mul_le_mul_of_nonneg_right hle ht_pos.le).trans hρt_le1
    have hlam_pow_t : lam ^ α * t ≤ 8 :=
      lam_rpow_mul_t_le_eight hα_pos hα_lt hlam_pos hρ_pos ht_pos hρ_exp_eq
    have hr₀t_le : r₀ ^ (-α) * t ≤ T + 9 := by
      have h1 := rpow_neg_min3_le (α := α) hlam_pos hR_pos
      have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
      linarith [ht.2, hlam_pow_t, hRt_le1]
    have hminρt_le : (min 1 ρ) ^ (-α) * t ≤ T + 1 := by
      have h1 := min_rpow_neg_le_add (α := α) zero_lt_one hρ_pos
      rw [Real.one_rpow] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
      linarith [ht.2, hρt_le1]
    let M_out : ℝ :=
      C_an * (Real.exp 1 * r₀ ^ (-α) + 12 * ρ ^ (-α) * Real.exp (2 * lam * ρ))
    have hM_out_nn : 0 ≤ M_out := by positivity
    have hM_out_bd :
        ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out := by
      have hann_bd := hann (show 0 < 2 * lam by positivity) hρ_pos hr₀_pos
      have hS_m : MeasurableSet
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀) :=
        Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hint_j := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam_pos hr₀_pos
      have hmono :
          ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
              Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
            ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
              Real.exp (2 * lam * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α) := by
        refine setIntegral_mono_on hint_j hann_bd.1 hS_m fun h hh ↦ ?_
        have hge : r₀ ≤ ‖h‖ := by simpa [Metric.mem_ball, dist_zero_right] using hh.2
        exact mul_le_mul_of_nonneg_left
          (stableLikeRadialProfile_le_rpow d α hψ (hr₀_pos.trans_le hge)) (Real.exp_nonneg _)
      exact hmono.trans hann_bd.2
    have hMout_t : M_out * t ≤ C_an * (Real.exp 1 * (T + 9) + 12) := by
      have h1 : M_out * t = C_an * (Real.exp 1 * (r₀ ^ (-α) * t) + 12) := by
        dsimp only [M_out]
        rw [mul_assoc, mul_add, mul_assoc (12 : ℝ), hρ_exp_eq]
        field_simp [ht_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hr₀t_le (Real.exp_nonneg 1)) le_rfl) hCan_pos.le
    have hsum_t : ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t ≤ K_poly := by
      dsimp only [K_poly]; linarith
    have hdavies := hmaster ht_pos hρ_pos hlam_pos hM_out_nn hMtail hne htail hM_out_bd
    have hlamR_eq : lam * R / 16 = ((d : ℝ) / α + m) * Real.log u := by
      have hdm : (d : ℝ) / α + m ≠ 0 := by positivity
      dsimp only [lam, ρ, c₀]
      field_simp [hR_pos.ne', hα_pos.ne', hdm]; ring
    have hexp_bound : t ^ (-(d : ℝ) / α) *
        Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16) ≤
        Real.exp (C_exp * K_poly) * c₀ ^ (-(d : ℝ) - α) *
          (t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1)) := by
      have hexp1 : C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16 ≤
          C_exp * K_poly - ((d : ℝ) / α + m) * Real.log u := by
        rw [hlamR_eq, mul_assoc C_exp]
        linarith [mul_le_mul_of_nonneg_left hsum_t hCexp_pos.le]
      have hpow_u : t ^ (-(d : ℝ) / α) * Real.exp (-(((d : ℝ) / α + m) * Real.log u)) =
          c₀ ^ (-(d : ℝ) - α) * (t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1)) := by
        rw [show -(((d : ℝ) / α + m) * Real.log u) =
              Real.log u * (-((d : ℝ) / α + m)) by ring,
          ← Real.rpow_def_of_pos hu_pos]
        dsimp only [u]
        rw [Real.div_rpow hρα_pos.le ht_pos.le, Real.div_rpow ht_pos.le hρα_pos.le,
          ← Real.rpow_mul hρ_pos.le,
          show α * -((d : ℝ) / α + m) = -(d : ℝ) - α - α * (m - 1) by
            field_simp [hα_pos.ne']; ring,
          show -(d : ℝ) - α - α * (m - 1) = (-(d : ℝ) - α) + (-(α * (m - 1))) by ring,
          Real.rpow_add hρ_pos, Real.rpow_neg hρ_pos.le, Real.rpow_mul hρ_pos.le,
          Real.mul_rpow hc₀_pos.le hR_pos.le]
        have ht_cancel : t ^ (-(d : ℝ) / α) / t ^ (-((d : ℝ) / α + m)) =
            t * t ^ (m - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, neg_neg, ← Real.rpow_add ht_pos,
            show -(d : ℝ) / α + ((d : ℝ) / α + m) = 1 + (m - 1) by ring,
            Real.rpow_add ht_pos, Real.rpow_one]
        rw [div_eq_mul_inv
              (c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) * ((ρ ^ α) ^ (m - 1))⁻¹),
          ← mul_assoc (t ^ (-(d : ℝ) / α)), mul_comm (t ^ (-(d : ℝ) / α)), mul_assoc,
          ← div_eq_mul_inv (t ^ (-(d : ℝ) / α)), ht_cancel]
        ring
      calc t ^ (-(d : ℝ) / α) *
            Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16)
          ≤ t ^ (-(d : ℝ) / α) *
              Real.exp (C_exp * K_poly - ((d : ℝ) / α + m) * Real.log u) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) (Real.rpow_nonneg ht_pos.le _)
        _ = Real.exp (C_exp * K_poly) *
              (t ^ (-(d : ℝ) / α) * Real.exp (-(((d : ℝ) / α + m) * Real.log u))) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ = Real.exp (C_exp * K_poly) * c₀ ^ (-(d : ℝ) - α) *
              (t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1)) := by
            rw [hpow_u]; ring
    have hC2_le : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hfac_nn : 0 ≤ t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1) := by positivity
    calc p t x₀ y₀
        ≤ C_m * (t ^ (-(d : ℝ) / α) *
            Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16)) +
            t * M_tail := by
          simpa [r₀, R, mul_assoc] using hdavies
      _ ≤ C_m * (Real.exp (C_exp * K_poly) * c₀ ^ (-(d : ℝ) - α) *
            (t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1))) + t * M_tail :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_bound hCm_pos.le) le_rfl
      _ = C₂ * (t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1)) + t * M_tail := by
          dsimp only [C₂]; ring
      _ ≤ max C₁ C₂ * t * R ^ (-(d : ℝ) - α) * (t / ρ ^ α) ^ (m - 1) + t * M_tail := by
          have := mul_le_mul_of_nonneg_right hC2_le hfac_nn
          linarith

/-- **Universal Small-Time Polynomial Upper Bound**: across all tempering exponents
$\beta \in [0, \infty]$ and every $T > 0$, there exists $C \ge 1$ such that for all
$t \in (0, T]$ and $x, y \in \mathbb{R}^d$, $p(t, x, y) \le C\,t^{-d/\alpha}$ and for
$x \neq y$, $p(t, x, y) \le C\,\min(t^{-d/\alpha}, t\,\|x - y\|^{-d-\alpha})$. -/
theorem exists_wholeSpace_poly_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {T : ℝ} (hT : 0 < T) :
    ∃ C ≥ 1, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C * t ^ (-(d : ℝ) / α) ∧
      (x ≠ y →
        p t x y ≤ C * min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
  have hadm := hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  have hψ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρκ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  obtain ⟨C_diag, hCdiag_pos, hdiag⟩ := exists_wholeSpace_diag_upper hsys
  obtain ⟨C_u, hCu_pos, hpoly⟩ := exists_wholeSpace_poly_tail_upper hsys le_rfl hT
  let c₀ : ℝ := 1 / (32 * ((d : ℝ) / α + 1))
  have hc₀_pos : 0 < c₀ := by positivity
  let C : ℝ := max 1 (max (C_diag * Real.exp T) (C_u + L₃ * c₀ ^ (-(d : ℝ) - α)))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC_ge1, fun t ht x y ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have hC_diag_le : C_diag * Real.exp T ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hdiag_t : p t x y ≤ C * t ^ (-(d : ℝ) / α) := by
    have h1 := hdiag ht_pos x y
    have hexp : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
    calc p t x y ≤ (C_diag * Real.exp T) * t ^ (-(d : ℝ) / α) :=
          h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hCdiag_pos.le) (Real.rpow_nonneg ht_pos.le _))
      _ ≤ C * t ^ (-(d : ℝ) / α) :=
          mul_le_mul_of_nonneg_right hC_diag_le (Real.rpow_nonneg ht_pos.le _)
  refine ⟨hdiag_t, fun hne ↦ ?_⟩
  have hR_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hρ_pos : 0 < c₀ * ‖x - y‖ := mul_pos hc₀_pos hR_pos
  let M_tail : ℝ := L₃ * c₀ ^ (-(d : ℝ) - α) * ‖x - y‖ ^ (-(d : ℝ) - α)
  have hMtail_nn : 0 ≤ M_tail := by positivity
  have htail : ∀ u v : EuclideanSpace ℝ (Fin d), c₀ * ‖x - y‖ < ‖u - v‖ →
      stableLikeJumpKernel β α ψ κ u v ≤ M_tail := by
    intro u v huv
    have h1 := (stableLikeJumpKernel_bounds hψ hκ u v).2
    have h2 := stableLikeRadialProfile_le_rpow d α hψ (hρ_pos.trans huv)
    have h3 : ‖u - v‖ ^ (-(d : ℝ) - α) ≤ (c₀ * ‖x - y‖) ^ (-(d : ℝ) - α) :=
      Real.rpow_le_rpow_of_nonpos hρ_pos huv.le (by linarith)
    calc stableLikeJumpKernel β α ψ κ u v
        ≤ L₃ * ‖u - v‖ ^ (-(d : ℝ) - α) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hL₃.le)
      _ ≤ L₃ * (c₀ * ‖x - y‖) ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_left h3 hL₃.le
      _ = M_tail := by
          dsimp only [M_tail]; rw [Real.mul_rpow hc₀_pos.le hR_pos.le]; ring
  have hoff := hpoly ht hMtail_nn hne htail
  rw [sub_self, Real.rpow_zero, mul_one] at hoff
  have hoff_C : p t x y ≤ C * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
    have hle : C_u + L₃ * c₀ ^ (-(d : ℝ) - α) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc p t x y
        ≤ (C_u + L₃ * c₀ ^ (-(d : ℝ) - α)) * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
          dsimp only [M_tail] at hoff; linarith
      _ ≤ C * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC_ge1)]
  exact le_min hdiag_t hoff_C

end PolyRegime

/-! ### 2. Subexponential Regime $0 < \beta \le 1$ -/

section SubexpRegime

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma subexp_annulus_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₁ L₂ γ₁ γ₂ : ℝ} (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hβ1 : β ≤ 1)
    {C_an ρ r₀ lam₁ : ℝ}
    (hann : ∀ {Λ ρ' r₀' : ℝ}, 0 < Λ → 0 < ρ' → 0 < r₀' →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (Λ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall 0 ρ' \ Metric.ball 0 r₀') ∧
      ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ' \ Metric.ball 0 r₀',
          Real.exp (Λ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α) ≤
        C_an * (Real.exp 1 * r₀' ^ (-α) + 12 * ρ' ^ (-α) * Real.exp (Λ * ρ')))
    (hρ_gt1 : 1 < ρ) (hr₀_pos : 0 < r₀) (hlam₁_pos : 0 < lam₁) :
    let lam₀ : ℝ := (γ₁ / 4) * ρ ^ (β.toReal - 1)
    let K_ψ : ℝ := max (Real.exp (γ₁ / 2)) L₁⁻¹
    ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * (lam₀ + lam₁) * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
      K_ψ * C_an * (Real.exp 1 * r₀ ^ (-α) + 12 * ρ ^ (-α) * Real.exp (2 * lam₁ * ρ)) := by
  have hβtop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hβr_le1 : β.toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top hβ1
  have hψ_has := hψ.hasTemperingProfile
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  let lam₀ : ℝ := (γ₁ / 4) * ρ ^ (β.toReal - 1)
  let K_ψ : ℝ := max (Real.exp (γ₁ / 2)) L₁⁻¹
  have hKψ_pos : 0 < K_ψ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hlam₀_pos : 0 < lam₀ := by positivity
  have hlam₀_le : lam₀ ≤ γ₁ / 4 :=
    mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hρ_gt1.le (by linarith))
  have hlam_pos : 0 < lam₀ + lam₁ := add_pos hlam₀_pos hlam₁_pos
  have hann_bd := hann (show 0 < 2 * lam₁ by positivity) hρ_pos hr₀_pos
  have hS_m : MeasurableSet
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀) :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hint_j := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam_pos hr₀_pos
  have hpt : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
      Real.exp (2 * (lam₀ + lam₁) * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
        K_ψ * (Real.exp (2 * lam₁ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α)) := by
    intro h hh
    have hh_leρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
    have hh_ger₀ : r₀ ≤ ‖h‖ := by simpa [Metric.mem_ball, dist_zero_right] using hh.2
    have hh_pos : 0 < ‖h‖ := hr₀_pos.trans_le hh_ger₀
    have hexp_split : Real.exp (2 * (lam₀ + lam₁) * ‖h‖) =
        Real.exp (2 * lam₀ * ‖h‖) * Real.exp (2 * lam₁ * ‖h‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    by_cases hh1 : ‖h‖ ≤ 1
    · have h2l0 : Real.exp (2 * lam₀ * ‖h‖) ≤ K_ψ :=
        (Real.exp_le_exp.mpr (by nlinarith [hlam₀_le, hlam₀_pos, hh1])).trans (le_max_left _ _)
      have hj_le := stableLikeRadialProfile_le_rpow d α hψ_has hh_pos
      calc Real.exp (2 * lam₀ * ‖h‖) * Real.exp (2 * lam₁ * ‖h‖) *
            stableLikeRadialProfile β d α ψ ‖h‖
          ≤ K_ψ * Real.exp (2 * lam₁ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2l0 (Real.exp_nonneg _)) hj_le
              (stableLikeRadialProfile_nonneg d α hψ_has ‖h‖) (by positivity)
        _ = K_ψ * (Real.exp (2 * lam₁ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α)) := by ring
    · push Not at hh1
      rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hh_pos]
      have hψ_lb := (hψ.bounds_of_ne_top hβtop hh1).1
      have hψ_inv : (ψ ‖h‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-γ₁ * ‖h‖ ^ β.toReal) := by
        rw [show L₁⁻¹ * Real.exp (-γ₁ * ‖h‖ ^ β.toReal) =
            (L₁ * Real.exp (γ₁ * ‖h‖ ^ β.toReal))⁻¹ by
          rw [mul_inv, ← Real.exp_neg]; congr 2; ring]
        exact (inv_le_inv₀ (hψ.pos_of_pos hh_pos) (by positivity)).mpr hψ_lb
      have hratio : (ρ / ‖h‖) ^ (β.toReal - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hh_pos).mpr hh_leρ) (by linarith)
      have hexp_cancel : 2 * lam₀ * ‖h‖ ≤ γ₁ * ‖h‖ ^ β.toReal := by
        have hid : 2 * lam₀ * ‖h‖ =
            (γ₁ / 2) * (ρ / ‖h‖) ^ (β.toReal - 1) * ‖h‖ ^ β.toReal := by
          dsimp only [lam₀]
          rw [Real.div_rpow hρ_pos.le hh_pos.le, div_eq_mul_inv (ρ ^ (β.toReal - 1)),
            ← Real.rpow_neg hh_pos.le,
            show (γ₁ / 2) * (ρ ^ (β.toReal - 1) * ‖h‖ ^ (-(β.toReal - 1))) *
                ‖h‖ ^ β.toReal =
              (γ₁ / 2) * ρ ^ (β.toReal - 1) *
                (‖h‖ ^ (-(β.toReal - 1)) * ‖h‖ ^ β.toReal) by ring,
            ← Real.rpow_add hh_pos, show -(β.toReal - 1) + β.toReal = 1 by ring,
            Real.rpow_one]
          ring
        rw [hid]
        have hle1 : (γ₁ / 2) * (ρ / ‖h‖) ^ (β.toReal - 1) ≤ γ₁ := by
          nlinarith [hratio, hγ₁]
        exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hh_pos.le _)
      have hprod : Real.exp (2 * lam₀ * ‖h‖) * (ψ ‖h‖)⁻¹ ≤ K_ψ := by
        calc Real.exp (2 * lam₀ * ‖h‖) * (ψ ‖h‖)⁻¹
            ≤ Real.exp (γ₁ * ‖h‖ ^ β.toReal) *
                (L₁⁻¹ * Real.exp (-γ₁ * ‖h‖ ^ β.toReal)) :=
              mul_le_mul (Real.exp_le_exp.mpr hexp_cancel) hψ_inv
                (inv_nonneg.mpr (hψ.pos_of_pos hh_pos).le) (Real.exp_nonneg _)
          _ = L₁⁻¹ * (Real.exp (γ₁ * ‖h‖ ^ β.toReal) *
                Real.exp (-(γ₁ * ‖h‖ ^ β.toReal))) := by ring_nf
          _ = L₁⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ K_ψ := le_max_right _ _
      calc Real.exp (2 * lam₀ * ‖h‖) * Real.exp (2 * lam₁ * ‖h‖) *
            (‖h‖ ^ (-(d : ℝ) - α) * (ψ ‖h‖)⁻¹)
          = (Real.exp (2 * lam₀ * ‖h‖) * (ψ ‖h‖)⁻¹) *
              (Real.exp (2 * lam₁ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α)) := by ring
        _ ≤ K_ψ * (Real.exp (2 * lam₁ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α)) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
  have hmono := setIntegral_mono_on hint_j (hann_bd.1.const_mul K_ψ) hS_m hpt
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hann_bd.2 hKψ_pos.le |>.trans_eq (by ring))

private lemma subexp_tail_bound {L₁ L₂ γ₁ γ₂ L₃ L₄ ρκ : ℝ}
    (hd : 1 ≤ d) (hα : 0 < α) (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ) (hβ0 : β ≠ 0) (hβ1 : β ≤ 1)
    {c₀ R γ : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) (hρ_gt1 : 1 < c₀ * R)
    (hγinv_le2 : γ⁻¹ ≤ γ₁ * c₀ ^ β.toReal)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : c₀ * R < ‖u - v‖) :
    stableLikeJumpKernel β α ψ κ u v ≤
      L₃ * L₁⁻¹ * c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) *
        Real.exp (-γ⁻¹ * R ^ β.toReal) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hβtop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hβr_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβtop
  have hψ_has := hψ.hasTemperingProfile
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  let ρ : ℝ := c₀ * R
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have huv1 : 1 < ‖u - v‖ := hρ_gt1.trans huv
  have h1 := (stableLikeJumpKernel_bounds hψ_has hκ u v).2
  rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ (hρ_pos.trans huv)] at h1
  have hψ_inv : (ψ ‖u - v‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-γ₁ * ρ ^ β.toReal) := by
    have hlb := (hψ.bounds_of_ne_top hβtop huv1).1
    have hmono := Real.rpow_le_rpow hρ_pos.le huv.le hβr_pos.le
    have hlb' : L₁ * Real.exp (γ₁ * ρ ^ β.toReal) ≤ ψ ‖u - v‖ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hmono hγ₁.le)) hL₁.le).trans hlb
    rw [show L₁⁻¹ * Real.exp (-γ₁ * ρ ^ β.toReal) =
        (L₁ * Real.exp (γ₁ * ρ ^ β.toReal))⁻¹ by
      rw [mul_inv, ← Real.exp_neg]; congr 2; ring]
    exact (inv_le_inv₀ (hψ.pos_of_pos (hρ_pos.trans huv)) (by positivity)).mpr hlb'
  have hrpow_le : ‖u - v‖ ^ (-(d : ℝ) - α) ≤ ρ ^ (-(d : ℝ) - α) :=
    Real.rpow_le_rpow_of_nonpos hρ_pos huv.le (by linarith)
  have hexp_γ : Real.exp (-γ₁ * ρ ^ β.toReal) ≤ Real.exp (-γ⁻¹ * R ^ β.toReal) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show ρ ^ β.toReal = c₀ ^ β.toReal * R ^ β.toReal from Real.mul_rpow hc₀.le hR.le]
    have hmul := mul_le_mul_of_nonneg_right hγinv_le2 (Real.rpow_nonneg hR.le β.toReal)
    linarith
  calc stableLikeJumpKernel β α ψ κ u v
      ≤ L₃ * (ρ ^ (-(d : ℝ) - α) * (L₁⁻¹ * Real.exp (-γ₁ * ρ ^ β.toReal))) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hrpow_le hψ_inv (inv_nonneg.mpr (hψ.pos_of_pos (hρ_pos.trans huv)).le)
            (Real.rpow_nonneg hρ_pos.le _)) hL₃.le)
    _ ≤ L₃ * (ρ ^ (-(d : ℝ) - α) * (L₁⁻¹ * Real.exp (-γ⁻¹ * R ^ β.toReal))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_γ (inv_nonneg.mpr hL₁.le))
          (Real.rpow_nonneg hρ_pos.le _)) hL₃.le
    _ = L₃ * L₁⁻¹ * c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) *
          Real.exp (-γ⁻¹ * R ^ β.toReal) := by
        dsimp only [ρ]; rw [Real.mul_rpow hc₀.le hR.le]; ring

/-- **Subexponential Small-Time Whole-Space Upper Bound ($0 < \beta \le 1$)**: there exists a
global tempering rate $\gamma \ge 1$ independent of $T > 0$ such that for every $T > 0$, there
exists $c \ge 1$ with $p(t, x, y) \le c\,\Psi^1_{1, \gamma^{-1}, T}(t, \|x - y\|)$ for all
$t \in (0, T]$ and $x, y \in \mathbb{R}^d$. -/
theorem exists_wholeSpace_subexp_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) :
    ∃ γ ≥ 1, ∀ {T : ℝ}, 0 < T →
      ∃ c ≥ 1, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeSmallTimeProfile β d α 1 γ⁻¹ T t ‖x - y‖ := by
  have hadm := hsys.admissible
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  have hα_pos : 0 < α := hadm.alpha_pos
  have hα_lt : α < 2 := hadm.alpha_lt_two
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρκ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hβtop : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ1
  have hβr_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβtop
  have hβr_le1 : β.toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top hβ1
  obtain ⟨C_m, hCm_pos, C_exp, hCexp_pos, hmaster⟩ :=
    exists_wholeSpace_master_annulus_bound hsys
  obtain ⟨C_an, hCan_pos, hann⟩ :=
    integral_exp_mul_norm_rpow_annulus_le hadm.one_le_dim hα_pos hα_lt
  let c₀ : ℝ := 1 / (32 * ((d : ℝ) / α + 1))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    have hdα : 1 ≤ 32 * ((d : ℝ) / α + 1) := by
      have : 0 ≤ (d : ℝ) / α := by positivity
      linarith
    exact (div_le_one (by positivity)).mpr hdα
  let γ : ℝ := max 1 (max (64 / γ₁) (1 / (γ₁ * c₀ ^ β.toReal)))
  have hγ_ge1 : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ_ge1
  have hγinv_le1 : γ⁻¹ ≤ γ₁ / 64 := by
    have h1 : 64 / γ₁ ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
    rw [inv_le_iff_one_le_mul₀ hγ_pos, div_mul_eq_mul_div,
      one_le_div (by norm_num : (0 : ℝ) < 64)]
    have h2 := mul_le_mul_of_nonneg_left h1 hγ₁.le
    rw [mul_div_cancel₀ _ hγ₁.ne'] at h2; linarith
  have hγinv_le2 : γ⁻¹ ≤ γ₁ * c₀ ^ β.toReal := by
    have h1 : 1 / (γ₁ * c₀ ^ β.toReal) ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
    rw [one_div] at h1
    exact (inv_le_inv₀ hγ_pos (inv_pos.mpr (by positivity))).mpr h1 |>.trans_eq (inv_inv _)
  refine ⟨γ, hγ_ge1, fun {T} hT ↦ ?_⟩
  obtain ⟨C_poly, hCpoly_ge1, hpoly⟩ := exists_wholeSpace_poly_upper hsys hT
  have hCpoly_pos : 0 < C_poly := zero_lt_one.trans_le hCpoly_ge1
  let R₀ : ℝ := max 2 (2 / c₀)
  let R_T : ℝ := max R₀ (c₀⁻¹ * (Real.exp 1 * T) ^ α⁻¹)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRT_pos : 0 < R_T := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
  let K_ψ : ℝ := max (Real.exp (γ₁ / 2)) L₁⁻¹
  have hKψ_pos : 0 < K_ψ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let K_r₀ : ℝ := T + 4 * (γ₁ / 4) ^ α * T + 33
  let K_sub : ℝ := T + K_r₀ + K_ψ * C_an * (Real.exp 1 * K_r₀ + 12)
  let C_bdd : ℝ := C_poly * Real.exp (γ⁻¹ * R_T ^ β.toReal)
  let C_far : ℝ := (C_m * Real.exp (C_exp * K_sub) + L₃ * L₁⁻¹) * c₀ ^ (-(d : ℝ) - α)
  let c : ℝ := max C_bdd C_far
  have hc_ge1 : 1 ≤ c := by
    have h1 : 1 ≤ C_bdd := by
      have he : 1 ≤ Real.exp (γ⁻¹ * R_T ^ β.toReal) := Real.one_le_exp (by positivity)
      nlinarith [hCpoly_ge1]
    exact h1.trans (le_max_left _ _)
  refine ⟨c, hc_ge1, fun t ht x₀ y₀ ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  by_cases hxy : x₀ = y₀
  · subst hxy
    rw [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right ht_pos hT]
    have h1 := (hpoly t ht x₀ x₀).1
    have hCp_le : C_poly ≤ c := by
      have he : 1 ≤ Real.exp (γ⁻¹ * R_T ^ β.toReal) := Real.one_le_exp (by positivity)
      exact (le_mul_of_one_le_right hCpoly_pos.le he).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hCp_le (Real.rpow_nonneg ht_pos.le _))
  · let R : ℝ := ‖x₀ - y₀‖
    have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht_pos hT hR_pos,
      mul_min_of_nonneg _ _ (zero_le_one.trans hc_ge1)]
    have hCp_le : C_poly ≤ c := by
      have he : 1 ≤ Real.exp (γ⁻¹ * R_T ^ β.toReal) := Real.one_le_exp (by positivity)
      exact (le_mul_of_one_le_right hCpoly_pos.le he).trans (le_max_left _ _)
    have hdiag_bd : p t x₀ y₀ ≤ c * t ^ (-(d : ℝ) / α) :=
      (hpoly t ht x₀ y₀).1.trans
        (mul_le_mul_of_nonneg_right hCp_le (Real.rpow_nonneg ht_pos.le _))
    refine le_min hdiag_bd ?_
    by_cases hR_le : R ≤ R_T
    · -- Bounded-distance case `R ≤ R_T`: absorb `exp(-γ⁻¹ R^β)` into `C_bdd`.
      have hpoly_off : p t x₀ y₀ ≤ C_poly * (t * R ^ (-(d : ℝ) - α)) :=
        ((hpoly t ht x₀ y₀).2 hxy).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpoly_pos.le)
      have hexp_le :
          1 ≤ Real.exp (γ⁻¹ * R_T ^ β.toReal) * Real.exp (-γ⁻¹ * R ^ β.toReal) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hrpow := Real.rpow_le_rpow hR_pos.le hR_le hβr_pos.le
        have hmul := mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hγ_pos.le)
        linarith
      calc p t x₀ y₀
          ≤ C_poly * (t * R ^ (-(d : ℝ) - α)) * 1 := by rwa [mul_one]
        _ ≤ C_poly * (t * R ^ (-(d : ℝ) - α)) *
              (Real.exp (γ⁻¹ * R_T ^ β.toReal) * Real.exp (-γ⁻¹ * R ^ β.toReal)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C_bdd * (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) := by
            dsimp only [C_bdd]; ring
        _ ≤ c * (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · -- Far-field Davies case `R > R_T` (so `ρ = c₀ R ≥ 2 > 1` and `e * t < ρ ^ α`).
      push Not at hR_le
      let ρ : ℝ := c₀ * R
      have hR_gt_R₀ : R₀ < R := (le_max_left _ _).trans_lt hR_le
      have hρ_gt2 : 2 < ρ := by
        have h1 : 2 / c₀ < R := (le_max_right _ _).trans_lt hR_gt_R₀
        have h2 := mul_lt_mul_of_pos_left h1 hc₀_pos
        rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at h2
      have hρ_gt1 : 1 < ρ := by linarith
      have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
      have hρ_le_R : ρ ≤ R := mul_le_of_le_one_left hR_pos.le hc₀_le1
      have hρα_pos : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ_pos α
      have het_lt : Real.exp 1 * t < ρ ^ α := by
        have h1 : c₀⁻¹ * (Real.exp 1 * T) ^ α⁻¹ < R := (le_max_right _ _).trans_lt hR_le
        have h2 : (Real.exp 1 * T) ^ α⁻¹ < ρ := by
          have h3 := mul_lt_mul_of_pos_left h1 hc₀_pos
          rwa [← mul_assoc, mul_inv_cancel₀ hc₀_pos.ne', one_mul] at h3
        have h3 : Real.exp 1 * T < ρ ^ α := by
          calc Real.exp 1 * T = ((Real.exp 1 * T) ^ α⁻¹) ^ α := by
                rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
            _ < ρ ^ α := Real.rpow_lt_rpow (by positivity) h2 hα_pos
        have h4 : Real.exp 1 * t ≤ Real.exp 1 * T :=
          mul_le_mul_of_nonneg_left ht.2 (Real.exp_nonneg 1)
        exact h4.trans_lt h3
      let u : ℝ := ρ ^ α / t
      have hu_gt_e : Real.exp 1 < u := (lt_div_iff₀ ht_pos).mpr het_lt
      have hu_pos : 0 < u := (Real.exp_pos 1).trans hu_gt_e
      have hlogu_pos : 0 < Real.log u := by
        have h1 : 1 < Real.log u := by
          rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hu_gt_e
        linarith
      let lam₀ : ℝ := (γ₁ / 4) * ρ ^ (β.toReal - 1)
      let lam₁ : ℝ := Real.log u / (2 * ρ)
      let lam : ℝ := lam₀ + lam₁
      have hlam₀_pos : 0 < lam₀ := by positivity
      have hlam₁_pos : 0 < lam₁ := div_pos hlogu_pos (by positivity)
      have hlam_pos : 0 < lam := add_pos hlam₀_pos hlam₁_pos
      have hlam₀_le : lam₀ ≤ γ₁ / 4 := by
        have hr : ρ ^ (β.toReal - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hρ_gt1.le (by linarith)
        exact mul_le_of_le_one_right (by positivity) hr
      have h2lam₁ρ : 2 * lam₁ * ρ = Real.log u := by
        dsimp only [lam₁]; field_simp [hρ_pos.ne']
      have hρ_exp_eq : ρ ^ (-α) * Real.exp (2 * lam₁ * ρ) = t⁻¹ := by
        rw [h2lam₁ρ, Real.exp_log hu_pos, Real.rpow_neg hρ_pos.le]
        dsimp only [u]; field_simp [hρα_pos.ne', ht_pos.ne']
      have hρt_le1 : ρ ^ (-α) * t ≤ 1 := by
        rw [Real.rpow_neg hρ_pos.le, inv_mul_le_iff₀ hρα_pos, mul_one]
        nlinarith [Real.one_le_exp zero_le_one, ht_pos]
      have hRt_le1 : R ^ (-α) * t ≤ 1 :=
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hρ_pos hρ_le_R (by linarith)) ht_pos.le).trans hρt_le1
      have hlam₁_pow_t : lam₁ ^ α * t ≤ 8 :=
        lam_rpow_mul_t_le_eight hα_pos hα_lt hlam₁_pos hρ_pos ht_pos hρ_exp_eq
      have hlam_pow : lam ^ α ≤ 4 * lam₀ ^ α + 4 * lam₁ ^ α := by
        have h2α : (2 : ℝ) ^ α ≤ 4 := by
          calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_lt.le
            _ = 4 := by norm_num
        have hmax : (max lam₀ lam₁) ^ α ≤ lam₀ ^ α + lam₁ ^ α := by
          rcases max_cases lam₀ lam₁ with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact le_add_of_nonneg_right (by positivity)
          · rw [h]; exact le_add_of_nonneg_left (by positivity)
        have hsum_le : lam ≤ 2 * max lam₀ lam₁ := by
          dsimp only [lam]; linarith [le_max_left lam₀ lam₁, le_max_right lam₀ lam₁]
        calc lam ^ α ≤ (2 * max lam₀ lam₁) ^ α :=
              Real.rpow_le_rpow hlam_pos.le hsum_le hα_pos.le
          _ = (2 : ℝ) ^ α * (max lam₀ lam₁) ^ α :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 4 * (lam₀ ^ α + lam₁ ^ α) :=
              mul_le_mul h2α hmax (by positivity) (by norm_num)
          _ = 4 * lam₀ ^ α + 4 * lam₁ ^ α := by ring
      let r₀ : ℝ := min 1 (min lam⁻¹ R)
      have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min (inv_pos.mpr hlam_pos) hR_pos)
      have hr₀t_le : r₀ ^ (-α) * t ≤ K_r₀ := by
        have h1 := rpow_neg_min3_le (α := α) hlam_pos hR_pos
        have hlam₀_pow : lam₀ ^ α * t ≤ (γ₁ / 4) ^ α * T :=
          mul_le_mul (Real.rpow_le_rpow hlam₀_pos.le hlam₀_le hα_pos.le) ht.2 ht_pos.le
            (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
        have h3 := mul_le_mul_of_nonneg_right hlam_pow ht_pos.le
        dsimp only [K_r₀]; linarith [ht.2, hRt_le1, hlam₀_pow, hlam₁_pow_t]
      let M_out : ℝ :=
        K_ψ * C_an * (Real.exp 1 * r₀ ^ (-α) + 12 * ρ ^ (-α) * Real.exp (2 * lam₁ * ρ))
      have hM_out_nn : 0 ≤ M_out := by positivity
      have hM_out_bd :
          ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
            Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out :=
        subexp_annulus_bound hadm hψ hβ1 hann hρ_gt1 hr₀_pos hlam₁_pos
      let M_tail : ℝ := L₃ * L₁⁻¹ * c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) *
          Real.exp (-γ⁻¹ * R ^ β.toReal)
      have hM_tail_nn : 0 ≤ M_tail := by positivity
      have htail : ∀ u v : EuclideanSpace ℝ (Fin d), ρ < ‖u - v‖ →
          stableLikeJumpKernel β α ψ κ u v ≤ M_tail := fun _ _ huv ↦
        subexp_tail_bound hadm.one_le_dim hα_pos hψ hκ hβ0 hβ1 hc₀_pos hR_pos hρ_gt1
          hγinv_le2 huv
      have hMout_t : M_out * t ≤ K_ψ * C_an * (Real.exp 1 * K_r₀ + 12) := by
        have h1 : M_out * t = K_ψ * C_an * (Real.exp 1 * (r₀ ^ (-α) * t) + 12) := by
          dsimp only [M_out]
          rw [mul_assoc, mul_add, mul_assoc (12 : ℝ), hρ_exp_eq]
          field_simp [ht_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hr₀t_le (Real.exp_nonneg 1)) le_rfl)
          (by positivity)
      have hminρ_eq : (min 1 ρ) ^ (-α) * t ≤ T := by
        rw [min_eq_left hρ_gt1.le, Real.one_rpow, one_mul]; exact ht.2
      have hsum_t : ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t ≤ K_sub := by
        dsimp only [K_sub]; linarith
      have hdavies := hmaster ht_pos hρ_pos hlam_pos hM_out_nn hM_tail_nn hxy htail hM_out_bd
      have hlam₁R_eq : lam₁ * R / 16 = ((d : ℝ) / α + 1) * Real.log u := by
        have hdm : (d : ℝ) / α + 1 ≠ 0 := by positivity
        dsimp only [lam₁, ρ, c₀]
        field_simp [hR_pos.ne', hα_pos.ne', hdm]; ring
      have hlam₀R_ge : γ⁻¹ * R ^ β.toReal ≤ lam₀ * R / 16 := by
        have hc₀_ge1 : 1 ≤ c₀ ^ (β.toReal - 1) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc₀_pos hc₀_le1 (by linarith)
        have hid : lam₀ * R / 16 = (γ₁ / 64) * c₀ ^ (β.toReal - 1) * R ^ β.toReal := by
          dsimp only [lam₀, ρ]
          rw [Real.mul_rpow hc₀_pos.le hR_pos.le,
            show (γ₁ / 4) * (c₀ ^ (β.toReal - 1) * R ^ (β.toReal - 1)) * R / 16 =
              (γ₁ / 64) * c₀ ^ (β.toReal - 1) * (R ^ (β.toReal - 1) * R) by ring,
            ← Real.rpow_add_one hR_pos.ne', sub_add_cancel]
        rw [hid]
        have h1 : γ⁻¹ ≤ (γ₁ / 64) * c₀ ^ (β.toReal - 1) :=
          hγinv_le1.trans (le_mul_of_one_le_right (by positivity) hc₀_ge1)
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR_pos.le _)
      have hpow_u : t ^ (-(d : ℝ) / α) * Real.exp (-(((d : ℝ) / α + 1) * Real.log u)) =
          c₀ ^ (-(d : ℝ) - α) * (t * R ^ (-(d : ℝ) - α)) := by
        rw [show -(((d : ℝ) / α + 1) * Real.log u) =
              Real.log u * (-((d : ℝ) / α + 1)) by ring,
          ← Real.rpow_def_of_pos hu_pos]
        dsimp only [u]
        rw [Real.div_rpow hρα_pos.le ht_pos.le, ← Real.rpow_mul hρ_pos.le,
          show α * -((d : ℝ) / α + 1) = -(d : ℝ) - α by field_simp [hα_pos.ne']; ring,
          Real.mul_rpow hc₀_pos.le hR_pos.le,
          div_eq_mul_inv (c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α)),
          ← Real.rpow_neg ht_pos.le, neg_neg]
        have ht1 : t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α + 1) = t := by
          rw [← Real.rpow_add ht_pos, show -(d : ℝ) / α + ((d : ℝ) / α + 1) = 1 by ring,
            Real.rpow_one]
        calc t ^ (-(d : ℝ) / α) * (c₀ ^ (-(d : ℝ) - α) * R ^ (-(d : ℝ) - α) *
                t ^ ((d : ℝ) / α + 1))
            = c₀ ^ (-(d : ℝ) - α) * ((t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α + 1)) *
                R ^ (-(d : ℝ) - α)) := by ring
          _ = c₀ ^ (-(d : ℝ) - α) * (t * R ^ (-(d : ℝ) - α)) := by rw [ht1]
      have hexp_ineq : C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16 ≤
          C_exp * K_sub - ((d : ℝ) / α + 1) * Real.log u - γ⁻¹ * R ^ β.toReal := by
        have hlam_split : lam * R / 16 = lam₀ * R / 16 + lam₁ * R / 16 := by
          dsimp only [lam]; ring
        rw [hlam_split, hlam₁R_eq, mul_assoc C_exp]
        linarith [mul_le_mul_of_nonneg_left hsum_t hCexp_pos.le]
      have hterm1 : C_m * t ^ (-(d : ℝ) / α) *
          Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16) ≤
          C_m * Real.exp (C_exp * K_sub) * c₀ ^ (-(d : ℝ) - α) *
            (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) := by
        calc C_m * t ^ (-(d : ℝ) / α) *
              Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16)
            ≤ C_m * t ^ (-(d : ℝ) / α) *
                Real.exp (C_exp * K_sub - ((d : ℝ) / α + 1) * Real.log u -
                  γ⁻¹ * R ^ β.toReal) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ineq) (by positivity)
          _ = C_m * Real.exp (C_exp * K_sub) *
                (t ^ (-(d : ℝ) / α) * Real.exp (-(((d : ℝ) / α + 1) * Real.log u))) *
                Real.exp (-γ⁻¹ * R ^ β.toReal) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring_nf
          _ = C_m * Real.exp (C_exp * K_sub) * c₀ ^ (-(d : ℝ) - α) *
                (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) := by
              rw [hpow_u]; ring
      calc p t x₀ y₀
          ≤ C_m * Real.exp (C_exp * K_sub) * c₀ ^ (-(d : ℝ) - α) *
              (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) + t * M_tail := by
            have h1 : p t x₀ y₀ ≤ C_m * t ^ (-(d : ℝ) / α) *
                Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16) +
                t * M_tail := by simpa [r₀, R] using hdavies
            exact h1.trans (add_le_add hterm1 le_rfl)
        _ = C_far * (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) := by
            dsimp only [C_far, M_tail]; ring
        _ ≤ c * (t * R ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹ * R ^ β.toReal)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SubexpRegime


end ProbabilityTheory
