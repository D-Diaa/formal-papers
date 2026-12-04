module

public import PaperLib.Probability.JumpDirichletHeatKernel.ParabolicOscillation

/-!
# Near-Diagonal Killed-Ball Lower Bounds and Unified Interior Single-Jump Estimates

Establishes the (under standard Lean axioms) near-diagonal and off-diagonal interior lower bounds
for
every Euclidean
symmetric pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD`:

1. **Near-diagonal killed-ball lower bound** (`exists_killed_ball_nearDiagonal_lower`): combines
   parabolic oscillation decay (`exists_parabolic_oscillation_decay`), uniform ball survival
   (`exists_uniform_ball_survival_lower`), and on-diagonal upper bounds
   (`exists_wholeSpace_diag_upper`) to prove $c_{\mathrm{lo}}\,t^{-d/\alpha} \le
   p_{B(x_0, R)}(t, x, y)$ for $R \in (0, 1]$, $t \in (0, c_{\mathrm{time}} R^\alpha]$, and
   $\|x - y\| < \delta\,t^{1/\alpha}$.
2. **Unified small-time interior lower bound** (`exists_open_interior_lower`): combines the
   near-diagonal bound with single-jump Ikeda–Watanabe estimates with zero gap.
3. **Fixed-threshold killed-ball and interior lower bounds** (`exists_killed_ball_lower_Icc`,
   `exists_open_interior_lower_Ioc`): extends interior lower bounds to all $t \in (0, T]$ by
   Chapman–Kolmogorov ball chaining without distance inflation.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 1. Near-Diagonal Killed-Ball Heat-Kernel Lower Bound -/

section NearDiagonalLower

private lemma radialProfile_eq_rpow_of_le_one (hψ : HasTemperingProfile β ψ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    stableLikeRadialProfile β d α ψ s = s ^ (-(d : ℝ) - α) := by
  by_cases hβ : β = ⊤
  · subst hβ
    exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hs0, hs1⟩
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hs0,
      hψ.eq_one_of_mem_Ioc ⟨hs0, hs1⟩, inv_one, mul_one]

/-- **Near-diagonal killed-ball heat-kernel lower bound**: there exist $c_{\mathrm{time}} > 0$,
$\delta > 0$, and $c_{\mathrm{lo}} > 0$ depending only on the jump kernel such that for every
$x_0 \in \mathbb{R}^d$, every $R \in (0, 1]$, every $t \in (0, c_{\mathrm{time}} R^\alpha]$, and
every $x, y \in B(x_0, R/4)$ with $\|x - y\| < \delta\,t^{1/\alpha}$,
$$c_{\mathrm{lo}}\,t^{-d/\alpha} \le p_{B(x_0, R)}(t, x, y).$$ -/
theorem exists_killed_ball_nearDiagonal_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c_time > 0, ∃ δ > 0, ∃ c_lo > 0,
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R → R ≤ 1 →
        ∀ {t : ℝ}, t ∈ Ioc 0 (c_time * R ^ α) →
          ∀ x ∈ Metric.ball x₀ (R / 4), ∀ y ∈ Metric.ball x₀ (R / 4),
            ‖x - y‖ < δ * t ^ α⁻¹ →
            c_lo * t ^ (-(d : ℝ) / α) ≤ pD (Metric.ball x₀ R) t x y := by
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨c_s, hc_s_pos, hsurv⟩ := exists_uniform_ball_survival_lower hsys
  obtain ⟨C_diag, hC_diag_pos, hdiag⟩ := exists_wholeSpace_diag_upper hsys
  obtain ⟨c₁, hc₁_pos, κ_s, hκ_ge8, θ, ⟨hθ_pos, hθ_lt1⟩, hosc⟩ :=
    exists_parabolic_oscillation_decay hsys
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  -- Choose `c_R > 0` so that `c₁ * c_R^α ≤ 1/2` and `c_R ≤ 1/2`.
  set c_R : ℝ := min (1 / 2) ((2 * c₁) ^ (-α⁻¹))
  have hc_R_pos : 0 < c_R := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc_R_pow : c₁ * c_R ^ α ≤ 1 / 2 := by
    have h1 : c_R ≤ (2 * c₁) ^ (-α⁻¹) := min_le_right _ _
    have h2 : c_R ^ α ≤ ((2 * c₁) ^ (-α⁻¹)) ^ α :=
      Real.rpow_le_rpow hc_R_pos.le h1 hα_pos.le
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * c₁), neg_mul,
      inv_mul_cancel₀ hα_pos.ne', Real.rpow_neg_one] at h2
    calc c₁ * c_R ^ α ≤ c₁ * (2 * c₁)⁻¹ := mul_le_mul_of_nonneg_left h2 hc₁_pos.le
      _ = 1 / 2 := by field_simp [hc₁_pos.ne']
  -- Choose `c_time ≤ min 1 (c_s * (1/4)^α)` so that `t ≤ 1`, `c_R * t^{1/α} ≤ R/2`,
  -- and `(t / (2 * c_s))^{1/α} ≤ R/4`.
  set c_time : ℝ := min 1 (min (c_s * (1 / 4 : ℝ) ^ α) ((1 / (2 * c_R)) ^ α))
  have hc_time_pos : 0 < c_time := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  -- Diagonal lower constant `c_diag_lo`: `p_B(t, x, x) ≥ c_diag_lo * t^(-d/α)`.
  set c_diag_lo : ℝ := (1 / 4 : ℝ) / (ω_d * (2 * c_s) ^ (-(d : ℝ) / α))
  have hc_diag_lo_pos : 0 < c_diag_lo := by positivity
  -- Global upper bound `M_up * t^(-d/α)` for `p_B(t/2 + s, x, z)` when `t ∈ (0, 1]`.
  set M_up : ℝ := C_diag * Real.exp 1 * (2 : ℝ) ^ ((d : ℝ) / α)
  have hM_up_pos : 0 < M_up := by positivity
  set μ₀ : ℝ := c_diag_lo / M_up
  have hμ₀_pos : 0 < μ₀ := div_pos hc_diag_lo_pos hM_up_pos
  -- Pick `k₀ : ℕ` with `θ ^ k₀ ≤ μ₀ / 2`.
  have hθ_tend : Tendsto (fun k : ℕ ↦ θ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1
  obtain ⟨k₀, hk₀⟩ := (hθ_tend.eventually (gt_mem_nhds (half_pos hμ₀_pos))).exists
  set δ : ℝ := c_R / κ_s ^ k₀
  have hκ_pos : 0 < κ_s := by linarith
  have hδ_pos : 0 < δ := div_pos hc_R_pos (pow_pos hκ_pos k₀)
  refine ⟨c_time, hc_time_pos, δ, hδ_pos, c_diag_lo / 2, half_pos hc_diag_lo_pos,
    fun x₀ {R} hR hR1 {t} ht x hx y _hy hxy ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ R
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := ht.2.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Real.rpow_pos_of_pos hR α).le).trans (by
      rw [one_mul]; exact Real.rpow_le_one hR.le hR1 hα_pos.le))
  -- Step 1: On-diagonal lower bound `c_diag_lo * t^(-d/α) ≤ pD B t x x`.
  set ρ_d : ℝ := (t / (2 * c_s)) ^ α⁻¹
  have hρ_d_pos : 0 < ρ_d := Real.rpow_pos_of_pos (by positivity) _
  have hρ_d_le : ρ_d ≤ R / 4 := by
    have h1 : t / (2 * c_s) ≤ (R / 4) ^ α := by
      have ht_cs : t ≤ c_s * (1 / 4 : ℝ) ^ α * R ^ α :=
        ht.2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (Real.rpow_pos_of_pos hR α).le)
      rw [div_le_iff₀ (by positivity), show (R / 4) ^ α * (2 * c_s) =
          2 * (c_s * (1 / 4 : ℝ) ^ α * R ^ α) by
        rw [show R / 4 = (1 / 4 : ℝ) * R by ring,
          Real.mul_rpow (by norm_num) hR.le]; ring]
      linarith
    calc ρ_d = (t / (2 * c_s)) ^ α⁻¹ := rfl
      _ ≤ ((R / 4) ^ α) ^ α⁻¹ :=
          Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.mpr hα_pos.le)
      _ = R / 4 := by
          rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα_pos.ne', Real.rpow_one]
  have hρ_d_le1 : ρ_d ≤ 1 := hρ_d_le.trans (by linarith)
  have hBρ_sub : Metric.ball x ρ_d ⊆ B := fun q hq ↦ by
    rw [Metric.mem_ball] at hq hx ⊢; exact (dist_triangle q x x₀).trans_lt (by linarith)
  have hsurv_x : (1 / 2 : ℝ) ≤ survivalProb (pD (Metric.ball x ρ_d)) (Metric.ball x ρ_d)
      (t / 2) x volume := by
    have htime : t / 2 ≤ c_s * (min ρ_d 1) ^ α := by
      rw [min_eq_left hρ_d_le1]
      dsimp only [ρ_d]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
      field_simp [hc_s_pos.ne']; exact le_rfl
    exact hsurv x hρ_d_pos ⟨half_pos ht_pos, htime⟩ x
      (Metric.mem_ball_self (half_pos hρ_d_pos))
  have hdiag_lo : c_diag_lo * t ^ (-(d : ℝ) / α) ≤ pD B t x x := by
    have hpρ := hsys.killedFamily.isSymmetricSubMarkovDensity (D := Metric.ball x ρ_d)
      Metric.isOpen_ball
    have hcs := hpρ.sq_survivalProb_le_measureReal_mul_diag (half_pos ht_pos)
      measure_ball_lt_top.ne x
    rw [show 2 * (t / 2) = t by ring, volume_real_ball_eq d x hρ_d_pos] at hcs
    have hvol_pos : 0 < ρ_d ^ d * ω_d := mul_pos (pow_pos hρ_d_pos d) hω_pos
    have hmono := hsys.killedFamily.le_of_subset Metric.isOpen_ball Metric.isOpen_ball
      hBρ_sub ht_pos x x
    have hρ_pow : ρ_d ^ d = (2 * c_s) ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α) := by
      rw [← Real.rpow_natCast ρ_d d]
      dsimp only [ρ_d]
      rw [← Real.rpow_mul (by positivity), Real.div_rpow ht_pos.le (by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_comm]
      congr 2 <;> ring
    have hinv_t : (t ^ ((d : ℝ) / α))⁻¹ = t ^ (-(d : ℝ) / α) := by
      rw [← Real.rpow_neg ht_pos.le]; congr 1; ring
    have h1 : (1 / 4 : ℝ) ≤ (ρ_d ^ d * ω_d) * pD B t x x := by
      have hsq := pow_le_pow_left₀ (by norm_num) hsurv_x 2
      norm_num at hsq
      exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hmono hvol_pos.le))
    have h2 : (1 / 4 : ℝ) / (ρ_d ^ d * ω_d) ≤ pD B t x x :=
      (div_le_iff₀ hvol_pos).mpr (by linarith)
    refine le_trans (le_of_eq ?_) h2
    rw [hρ_pow]
    dsimp only [c_diag_lo]
    rw [← hinv_t]
    have hne1 : ω_d ≠ 0 := hω_pos.ne'
    have hne2 : (2 * c_s) ^ (-(d : ℝ) / α) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hne3 : t ^ ((d : ℝ) / α) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp [hne1, hne2, hne3]
  -- Step 2: Apply `exists_parabolic_oscillation_decay` to the rescaled heat kernel.
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s z ↦
    (t ^ ((d : ℝ) / α) / M_up) * pD B (t / 2 + s) x z
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (D := B) Metric.isOpen_ball
  set r₀ : ℝ := c_R * t ^ α⁻¹
  have hr₀_pos : 0 < r₀ := mul_pos hc_R_pos (Real.rpow_pos_of_pos ht_pos _)
  have hr₀_half : r₀ ≤ 1 / 2 := by
    have ht1 : t ^ α⁻¹ ≤ 1 := Real.rpow_le_one ht_pos.le ht_le1 (inv_nonneg.mpr hα_pos.le)
    calc r₀ = c_R * t ^ α⁻¹ := rfl
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul (min_le_left _ _) ht1 (Real.rpow_pos_of_pos ht_pos _).le
          (by norm_num)
      _ = 1 / 2 := mul_one _
  have hr₀_le_R2 : r₀ ≤ R / 2 := by
    have ht_R : t ≤ (1 / (2 * c_R)) ^ α * R ^ α :=
      ht.2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (Real.rpow_pos_of_pos hR α).le)
    rw [← Real.mul_rpow (by positivity) hR.le] at ht_R
    have hpow := Real.rpow_le_rpow ht_pos.le ht_R (inv_nonneg.mpr hα_pos.le)
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
    calc r₀ = c_R * t ^ α⁻¹ := rfl
      _ ≤ c_R * (1 / (2 * c_R) * R) := mul_le_mul_of_nonneg_left hpow hc_R_pos.le
      _ = R / 2 := by field_simp [hc_R_pos.ne']
  have hBr₀ : Metric.ball x r₀ ⊆ B := fun q hq ↦ by
    rw [Metric.mem_ball] at hq hx ⊢; exact (dist_triangle q x x₀).trans_lt (by linarith)
  have hc₁_r₀ : c₁ * r₀ ^ α ≤ t / 2 := by
    dsimp only [r₀]
    rw [Real.mul_rpow hc_R_pos.le (Real.rpow_pos_of_pos ht_pos _).le,
      ← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    nlinarith [hc_R_pow]
  have hu_meas : ∀ s ∈ Icc (0 : ℝ) (t / 2), Measurable (u s) := fun s _ ↦
    measurable_const.mul (hpB.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hu_bds : ∀ s ∈ Icc (0 : ℝ) (t / 2), ∀ w ∈ B, 0 ≤ u s w ∧ u s w ≤ 1 :=
    fun s hs w _ ↦ by
    have hts_pos : 0 < t / 2 + s := by linarith [hs.1]
    have hts_le1 : t / 2 + s ≤ 1 := by linarith [hs.2]
    refine ⟨mul_nonneg (by positivity) (hpB.nonneg hts_pos x w), ?_⟩
    have hle_p : pD B (t / 2 + s) x w ≤ C_diag * Real.exp 1 * (t / 2) ^ (-(d : ℝ) / α) := by
      calc pD B (t / 2 + s) x w
          ≤ p (t / 2 + s) x w := hsys.killedFamily.le_ambient Metric.isOpen_ball hts_pos x w
        _ ≤ C_diag * Real.exp (t / 2 + s) * (t / 2 + s) ^ (-(d : ℝ) / α) := hdiag hts_pos x w
        _ ≤ C_diag * Real.exp 1 * (t / 2) ^ (-(d : ℝ) / α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hts_le1) hC_diag_pos.le)
              (Real.rpow_le_rpow_of_nonpos (half_pos ht_pos) (by linarith [hs.1])
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα_pos.le))
              (Real.rpow_pos_of_pos hts_pos _).le (by positivity)
    have h2pow : (t / 2) ^ (-(d : ℝ) / α) =
        (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
      rw [Real.div_rpow ht_pos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(-(d : ℝ) / α) = (d : ℝ) / α by ring, mul_comm]
    rw [h2pow] at hle_p
    have hcancel : t ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) = 1 := by
      rw [← Real.rpow_add ht_pos, show (d : ℝ) / α + -(d : ℝ) / α = 0 by ring,
        Real.rpow_zero]
    calc u s w ≤ (t ^ ((d : ℝ) / α) / M_up) *
            (C_diag * Real.exp 1 * ((2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α))) :=
          mul_le_mul_of_nonneg_left hle_p (by positivity)
      _ = (C_diag * Real.exp 1 * (2 : ℝ) ^ ((d : ℝ) / α) / M_up) *
            (t ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) := by ring
      _ = 1 := by rw [hcancel, mul_one, div_self hM_up_pos.ne']
  have hu_rep :
      ∀ s₁ ∈ Icc (0 : ℝ) (t / 2), ∀ s₂ ∈ Icc (0 : ℝ) (t / 2), s₁ < s₂ →
        ∀ z ∈ B, u s₂ z = ∫ w in B, pD B (s₂ - s₁) z w * u s₁ w :=
    fun s₁ hs₁ s₂ hs₂ h12 z _ ↦ by
    have hts₁ : 0 < t / 2 + s₁ := by linarith [hs₁.1]
    have hsub : 0 < s₂ - s₁ := sub_pos.mpr h12
    have hck := hpB.chapmanKolmogorov hts₁ hsub x z
    rw [show t / 2 + s₁ + (s₂ - s₁) = t / 2 + s₂ by ring] at hck
    dsimp only [u]
    rw [hck, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [hpB.symm hsub w z]; ring
  have hQ_x : (t / 2, x) ∈
      Icc (t / 2 - c₁ * (r₀ / κ_s ^ k₀) ^ α) (t / 2) ×ˢ
        Metric.ball x (r₀ / κ_s ^ k₀) :=
    ⟨⟨by linarith [mul_pos hc₁_pos
          (Real.rpow_pos_of_pos (div_pos hr₀_pos (pow_pos hκ_pos k₀)) α)], le_rfl⟩,
      Metric.mem_ball_self (div_pos hr₀_pos (pow_pos hκ_pos k₀))⟩
  have hQ_y : (t / 2, y) ∈
      Icc (t / 2 - c₁ * (r₀ / κ_s ^ k₀) ^ α) (t / 2) ×ˢ
        Metric.ball x (r₀ / κ_s ^ k₀) := by
    refine ⟨hQ_x.1, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have hrad : r₀ / κ_s ^ k₀ = δ * t ^ α⁻¹ := by dsimp only [r₀, δ]; ring
    rwa [hrad]
  have hdiff :=
    hosc Metric.isOpen_ball x hr₀_pos hr₀_half hBr₀ hc₁_r₀ hu_meas hu_bds hu_rep
      k₀ (t / 2, x) (t / 2, y) hQ_x hQ_y
  have hux_ge : μ₀ ≤ u (t / 2) x := by
    dsimp only [u, μ₀]
    rw [add_halves]
    have hcancel : t ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) = 1 := by
      rw [← Real.rpow_add ht_pos, show (d : ℝ) / α + -(d : ℝ) / α = 0 by ring,
        Real.rpow_zero]
    calc c_diag_lo / M_up
        = (t ^ ((d : ℝ) / α) / M_up) * (c_diag_lo * t ^ (-(d : ℝ) / α)) := by
          rw [show (t ^ ((d : ℝ) / α) / M_up) * (c_diag_lo * t ^ (-(d : ℝ) / α)) =
            (c_diag_lo / M_up) * (t ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α)) by ring,
            hcancel, mul_one]
      _ ≤ (t ^ ((d : ℝ) / α) / M_up) * pD B t x x :=
          mul_le_mul_of_nonneg_left hdiag_lo (by positivity)
  have huy_ge : μ₀ / 2 ≤ u (t / 2) y := by
    have h1 : u (t / 2) x - u (t / 2) y ≤ θ ^ k₀ := (le_abs_self _).trans hdiff
    linarith
  dsimp only [u, μ₀] at huy_ge
  rw [add_halves] at huy_ge
  have hmul := mul_le_mul_of_nonneg_left huy_ge
    (mul_nonneg hM_up_pos.le (Real.rpow_pos_of_pos ht_pos (-(d : ℝ) / α)).le)
  have hcancel : t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α) = 1 := by
    rw [← Real.rpow_add ht_pos, show -(d : ℝ) / α + (d : ℝ) / α = 0 by ring, Real.rpow_zero]
  have hL : M_up * t ^ (-(d : ℝ) / α) * (c_diag_lo / M_up / 2) =
      (c_diag_lo / 2) * t ^ (-(d : ℝ) / α) := by field_simp [hM_up_pos.ne']
  have hR : M_up * t ^ (-(d : ℝ) / α) * (t ^ ((d : ℝ) / α) / M_up * pD B t x y) =
      pD B t x y := by
    calc M_up * t ^ (-(d : ℝ) / α) * (t ^ ((d : ℝ) / α) / M_up * pD B t x y)
        = (M_up / M_up) * (t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α)) * pD B t x y := by ring
      _ = pD B t x y := by rw [div_self hM_up_pos.ne', hcancel, one_mul, one_mul]
  linarith

end NearDiagonalLower

/-! ### 2. Unified Interior Lower Bounds and Fixed-Threshold Ball Chaining -/

section InteriorAndChainingLower

/-- **Unified small-time interior lower bound** (near-diagonal + single-jump with zero gap):
there exist $c_{\mathrm{time}} > 0$ and $c_{\mathrm{lo}} > 0$ depending only on the jump kernel
such that for every open set $D \subseteq \mathbb{R}^d$, every $r \in (0, 1]$, every
$t \in (0, c_{\mathrm{time}} r^\alpha]$, and every $x, y \in D$ with $B(x, r) \subseteq D$ and
$B(y, r) \subseteq D$,
$$c_{\mathrm{lo}}\,\Bigl(\mathbf{1}_{x = y}\,t^{-d/\alpha} + \mathbf{1}_{x \ne y}
\min\bigl(t^{-d/\alpha},\,t\,j_{\beta, d, \alpha, \psi}(\|x - y\|)\bigr)\Bigr) \le
p_D(t, x, y).$$ -/
theorem exists_open_interior_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c_time > 0, ∃ c_lo > 0,
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {r : ℝ}, 0 < r → r ≤ 1 →
          ∀ {t : ℝ}, t ∈ Ioc 0 (c_time * r ^ α) →
            ∀ {x y : EuclideanSpace ℝ (Fin d)},
              Metric.ball x r ⊆ D → Metric.ball y r ⊆ D →
              c_lo * (if x = y then t ^ (-(d : ℝ) / α)
                else min (t ^ (-(d : ℝ) / α))
                  (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) ≤ pD D t x y := by
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨c_s, hc_s_pos, hsurv⟩ := exists_uniform_ball_survival_lower hsys
  obtain ⟨c_t0, hc_t0_pos, δ, hδ_pos, c_nd, hc_nd_pos, hnd⟩ :=
    exists_killed_ball_nearDiagonal_lower hsys
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  -- Choose `c_time ≤ c_t0` so that `δ * (c_time * r^α)^(1/α) ≤ r / 4`.
  set c_time : ℝ := min c_t0 ((1 / (4 * δ)) ^ α)
  have hc_time_pos : 0 < c_time := lt_min hc_t0_pos (by positivity)
  -- Time split fraction `c_f ∈ (0, 1/2]` for the single-jump phase so `s₁ ≤ c_s * ρ^α`.
  set c_f : ℝ := min (1 / 2) (c_s * (δ / 16) ^ α / 2)
  have hc_f_pos : 0 < c_f := lt_min (by norm_num) (by positivity)
  have hc_f_le : c_f ≤ 1 / 2 := min_le_left _ _
  -- Single-jump lower constant `c_sj`.
  set c_sj : ℝ := c_nd * c_f * (1 / 4 : ℝ) * L₃⁻¹ * (δ / 16) ^ d *
    (2 : ℝ) ^ (-(d : ℝ) / α) * ω_d
  have hc_sj_pos : 0 < c_sj := by have hL₃ := hκ.L₃_pos; positivity
  set c_lo : ℝ := min c_nd c_sj
  refine ⟨c_time, hc_time_pos, c_lo, lt_min hc_nd_pos hc_sj_pos,
    fun {D} hD {r} hr hr1 {t} ht {x y} hxD hyD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_c0 : t ∈ Ioc 0 (c_t0 * r ^ α) :=
    ⟨ht_pos, ht.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_pos_of_pos hr α).le)⟩
  have hδt_le : δ * t ^ α⁻¹ ≤ r / 4 := by
    have ht_b : t ≤ (1 / (4 * δ)) ^ α * r ^ α :=
      ht.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hr α).le)
    rw [← Real.mul_rpow (by positivity) hr.le] at ht_b
    have hpow := Real.rpow_le_rpow ht_pos.le ht_b (inv_nonneg.mpr hα_pos.le)
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
    calc δ * t ^ α⁻¹ ≤ δ * (1 / (4 * δ) * r) := mul_le_mul_of_nonneg_left hpow hδ_pos.le
      _ = r / 4 := by field_simp [hδ_pos.ne']
  by_cases hnear : ‖x - y‖ < δ * t ^ α⁻¹
  · -- Near-diagonal case: `y ∈ B(x, r / 4)`, apply `hnd` on `B(x, r) ⊆ D`.
    have hy_mem : y ∈ Metric.ball x (r / 4) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hnear.trans_le hδt_le
    have hx_mem : x ∈ Metric.ball x (r / 4) := Metric.mem_ball_self (div_pos hr (by norm_num))
    have h1 := (hnd x hr hr1 ht_c0 x hx_mem y hy_mem hnear).trans
      (hsys.killedFamily.le_of_subset Metric.isOpen_ball hD hxD ht_pos x y)
    have hprof_le : (if x = y then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α))
        (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) ≤ t ^ (-(d : ℝ) / α) := by
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hprof_nn : 0 ≤ (if x = y then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α))
        (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) := by
      split_ifs
      · exact (Real.rpow_pos_of_pos ht_pos _).le
      · exact le_min (Real.rpow_pos_of_pos ht_pos _).le
          (mul_nonneg ht_pos.le (stableLikeRadialProfile_nonneg d α hψ _))
    exact (mul_le_mul (min_le_left _ _) hprof_le hprof_nn hc_nd_pos.le).trans h1
  · -- Off-diagonal single-jump case: `δ * t ^ α⁻¹ ≤ ‖x - y‖`.
    push Not at hnear
    have hxy_pos : 0 < ‖x - y‖ :=
      lt_of_lt_of_le (mul_pos hδ_pos (Real.rpow_pos_of_pos ht_pos _)) hnear
    have hxy_ne : x ≠ y := fun h ↦ by subst h; simp at hxy_pos
    simp only [hxy_ne, ↓reduceIte]
    set s₁ : ℝ := c_f * t
    set s₂ : ℝ := t - s₁
    have hs₁_pos : 0 < s₁ := mul_pos hc_f_pos ht_pos
    have hs₂_ge : t / 2 ≤ s₂ := by dsimp only [s₁, s₂]; nlinarith
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le (half_pos ht_pos) hs₂_ge
    have hs₂_lt : s₂ < t := by dsimp only [s₂]; linarith
    set ρ : ℝ := (δ / 16) * (t / 2) ^ α⁻¹
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le : ρ ≤ r / 64 := by
      have hhalf : (t / 2) ^ α⁻¹ ≤ t ^ α⁻¹ :=
        Real.rpow_le_rpow (half_pos ht_pos).le (by linarith) (inv_nonneg.mpr hα_pos.le)
      calc ρ = (δ / 16) * (t / 2) ^ α⁻¹ := rfl
        _ ≤ (δ / 16) * t ^ α⁻¹ := mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ = (δ * t ^ α⁻¹) / 16 := by ring
        _ ≤ (r / 4) / 16 := div_le_div_of_nonneg_right hδt_le (by norm_num)
        _ = r / 64 := by ring
    have hρ_le1 : ρ ≤ 1 := hρ_le.trans (by linarith)
    have h8ρ_le : 8 * ρ ≤ ‖x - y‖ := by
      have hhalf : (t / 2) ^ α⁻¹ ≤ t ^ α⁻¹ :=
        Real.rpow_le_rpow (half_pos ht_pos).le (by linarith) (inv_nonneg.mpr hα_pos.le)
      have ht_half_pos : 0 < (t / 2) ^ α⁻¹ := Real.rpow_pos_of_pos (half_pos ht_pos) α⁻¹
      calc 8 * ρ = (δ / 2) * (t / 2) ^ α⁻¹ := by dsimp only [ρ]; ring
        _ ≤ δ * t ^ α⁻¹ := mul_le_mul (by linarith) hhalf ht_half_pos.le hδ_pos.le
        _ ≤ ‖x - y‖ := hnear
    -- Shift target center `y'` toward `x` by `2 * ρ` so
    -- `‖z' - w‖ ≤ ‖x - y‖` on `U × V'`.
    have hyx_pos : 0 < ‖y - x‖ := by rwa [norm_sub_rev]
    let u_dir : EuclideanSpace ℝ (Fin d) := ‖y - x‖⁻¹ • (y - x)
    have hu_norm : ‖u_dir‖ = 1 := by
      simp only [u_dir, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hyx_pos.ne']
    let y' : EuclideanSpace ℝ (Fin d) := y - (2 * ρ) • u_dir
    let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x ρ
    let V' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y' ρ
    let V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y (4 * ρ)
    have hU_sub : U ⊆ D := (Metric.ball_subset_ball (by linarith)).trans hxD
    have hV_sub : V ⊆ D := (Metric.ball_subset_ball (by linarith)).trans hyD
    have hy'y : ‖y' - y‖ = 2 * ρ := by
      simp only [y', sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * ρ)]
    have hV'_sub_V : V' ⊆ V := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      linarith [norm_sub_le_norm_sub_add_norm_sub w y' y]
    have hdist_bds : ∀ z' ∈ U, ∀ w ∈ V',
        4 * ρ ≤ ‖z' - w‖ ∧ ‖z' - w‖ ≤ ‖x - y‖ := by
      intro z' hz' w hw
      rw [Metric.mem_ball, dist_eq_norm] at hz' hw
      have h1 : ‖y - x‖ • u_dir = y - x := by
        simp only [u_dir, smul_smul, mul_inv_cancel₀ hyx_pos.ne', one_smul]
      have hxy'_eq : x - y' = -((‖y - x‖ - 2 * ρ) • u_dir) := by
        calc x - y' = -(y - x) + (2 * ρ) • u_dir := by simp only [y']; abel
          _ = -(‖y - x‖ • u_dir) + (2 * ρ) • u_dir := by rw [h1]
          _ = -((‖y - x‖ - 2 * ρ) • u_dir) := by module
      have hnorm_xy' : ‖x - y'‖ = ‖x - y‖ - 2 * ρ := by
        rw [hxy'_eq, norm_neg, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by rw [norm_sub_rev]; linarith), norm_sub_rev]
      have hpert : ‖(z' - x) - (w - y')‖ < 2 * ρ :=
        (norm_sub_le _ _).trans_lt (by linarith [add_lt_add hz' hw])
      refine ⟨?_, ?_⟩
      · have hrev := norm_sub_norm_le (x - y') ((w - y') - (z' - x))
        rw [show (x - y') - ((w - y') - (z' - x)) = z' - w by abel,
          norm_sub_rev (w - y') (z' - x), hnorm_xy'] at hrev; linarith
      · rw [show z' - w = (x - y') + ((z' - x) - (w - y')) by abel]
        linarith [norm_add_le (x - y') ((z' - x) - (w - y')), hnorm_xy']
    have hdisj : Disjoint U V' := Set.disjoint_left.mpr fun q hqU hqV' ↦ by
      have h4 := (hdist_bds q hqU q hqV').1; simp only [sub_self, norm_zero] at h4; linarith
    -- Ikeda–Watanabe transition probability bound `transitionProb (pD D) s₁ x V`.
    have hs₁_le_cs : s₁ ≤ c_s * (min ρ 1) ^ α := by
      rw [min_eq_left hρ_le1]
      have hcf : c_f ≤ c_s * (δ / 16) ^ α / 2 := min_le_right _ _
      have hρa : c_s * ρ ^ α = (c_s * (δ / 16) ^ α / 2) * t := by
        dsimp only [ρ]
        rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos (half_pos ht_pos) _).le,
          ← Real.rpow_mul (half_pos ht_pos).le, inv_mul_cancel₀ hα_pos.ne',
          Real.rpow_one]; ring
      rw [hρa]; exact mul_le_mul_of_nonneg_right hcf ht_pos.le
    have hanti := stableLikeRadialProfile_antitoneOn (β := β) d hα_pos.le hψ
    set j_min : ℝ := L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖x - y‖
    set j_max : ℝ := L₃ * (4 * ρ) ^ (-(d : ℝ) - α)
    have hL₃_pos : 0 < L₃ := hκ.L₃_pos
    have h4ρ_pos : 0 < 4 * ρ := mul_pos (by norm_num) hρ_pos
    have hJ_bds : ∀ z' ∈ U, ∀ w ∈ V',
        j_min ≤ stableLikeJumpKernel β α ψ κ z' w ∧
        stableLikeJumpKernel β α ψ κ z' w ≤ j_max := by
      intro z' hz' w hw
      obtain ⟨h4, hle⟩ := hdist_bds z' hz' w hw
      have hzw_pos : 0 < ‖z' - w‖ := by linarith
      obtain ⟨h1, h2⟩ := stableLikeJumpKernel_bounds hψ hκ z' w
      exact ⟨(mul_le_mul_of_nonneg_left (hanti hzw_pos (hzw_pos.trans_le hle) hle)
          (inv_nonneg.mpr hL₃_pos.le)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_left
          ((hanti h4ρ_pos hzw_pos h4).trans
            (stableLikeRadialProfile_le_rpow d α hψ h4ρ_pos)) hL₃_pos.le)⟩
    have hU_surv : ∀ s ∈ Ioo 0 s₁, (1 / 2 : ℝ) ≤ survivalProb (pD U) U s x volume :=
      fun s hs ↦
      hsurv x hρ_pos ⟨hs.1, hs.2.le.trans hs₁_le_cs⟩ x
        (Metric.mem_ball_self (half_pos hρ_pos))
    have hV_trans : ∀ s ∈ Ioo 0 s₁, ∀ w ∈ V',
        (1 / 2 : ℝ) ≤ transitionProb (pD D) (s₁ - s) w V volume := by
      intro s hs w hw
      have hW_sub_V : Metric.ball w ρ ⊆ V := fun q hq ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hw hq ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub q w y,
          norm_sub_le_norm_sub_add_norm_sub w y' y]
      have hs_pos : 0 < s₁ - s := sub_pos.mpr hs.2
      have hW_surv := hsurv w hρ_pos
        ⟨hs_pos, (by linarith [hs.1] : s₁ - s ≤ s₁).trans hs₁_le_cs⟩
        w (Metric.mem_ball_self (half_pos hρ_pos))
      rw [survivalProb_eq_transitionProb] at hW_surv
      exact hW_surv.trans ((hsys.killedFamily.isKilledSubMarkovFamily.transitionProb_mono_domain
        (Set.mem_ofPred.mpr Metric.isOpen_ball) (Set.mem_ofPred.mpr hD)
        (hW_sub_V.trans hV_sub) hs_pos w (Metric.ball w ρ)).trans
        ((hsys.killedFamily.isSymmetricSubMarkovDensity hD).transitionProb_mono_set hs_pos w
          hW_sub_V))
    have hIW_lo := hsys.ikedaWatanabe_lower_of_const_bounds hD Metric.isOpen_ball hU_sub
      measurableSet_ball measurableSet_ball hV'_sub_V hV_sub hdisj
      measure_ball_lt_top.ne hs₁_pos (Metric.mem_ball_self hρ_pos)
      (by norm_num) (mul_nonneg (inv_nonneg.mpr hL₃_pos.le)
        (stableLikeRadialProfile_nonneg d α hψ _))
      (by norm_num) hJ_bds hU_surv hV_trans
    -- Near-diagonal lower bound on `pD D s₂ z y` for all `z ∈ V`.
    have hy_mem_r4 : y ∈ Metric.ball y (r / 4) := Metric.mem_ball_self (div_pos hr (by norm_num))
    have hnd_V : ∀ z ∈ V, c_nd * t ^ (-(d : ℝ) / α) ≤ pD D s₂ z y := by
      intro z hz
      have hz_mem : z ∈ Metric.ball y (r / 4) := Metric.ball_subset_ball (by linarith) hz
      have hzy_lt : ‖z - y‖ < δ * s₂ ^ α⁻¹ := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have h1 : (t / 2) ^ α⁻¹ ≤ s₂ ^ α⁻¹ :=
          Real.rpow_le_rpow (half_pos ht_pos).le hs₂_ge (inv_nonneg.mpr hα_pos.le)
        calc ‖z - y‖ < 4 * ρ := hz
          _ = (δ / 4) * (t / 2) ^ α⁻¹ := by dsimp only [ρ]; ring
          _ < δ * (t / 2) ^ α⁻¹ := by
              nlinarith [Real.rpow_pos_of_pos (half_pos ht_pos) α⁻¹]
          _ ≤ δ * s₂ ^ α⁻¹ := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      have h2 :=
        (hnd y hr hr1 ⟨hs₂_pos, hs₂_lt.le.trans ht_c0.2⟩ z hz_mem y hy_mem_r4 hzy_lt).trans
        (hsys.killedFamily.le_of_subset Metric.isOpen_ball hD hyD hs₂_pos z y)
      have ht_pow : t ^ (-(d : ℝ) / α) ≤ s₂ ^ (-(d : ℝ) / α) :=
        Real.rpow_le_rpow_of_nonpos hs₂_pos hs₂_lt.le
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα_pos.le)
      exact (mul_le_mul_of_nonneg_left ht_pow hc_nd_pos.le).trans h2
    -- Combine via Chapman–Kolmogorov `t = s₁ + s₂`.
    have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
    have hck : pD D t x y = ∫ z in D, pD D s₁ x z * pD D s₂ z y := by
      simpa [s₂, add_sub_cancel] using hpD.chapmanKolmogorov hs₁_pos hs₂_pos x y
    have hstep1 :
        c_nd * t ^ (-(d : ℝ) / α) * transitionProb (pD D) s₁ x V volume ≤ pD D t x y := by
      rw [hck, transitionProb_apply, ← integral_const_mul]
      have hmono1 : ∫ z in V, c_nd * t ^ (-(d : ℝ) / α) * pD D s₁ x z ≤
          ∫ z in V, pD D s₁ x z * pD D s₂ z y :=
        setIntegral_mono_on ((hpD.integrableOn_set hs₁_pos x V).const_mul _)
          ((hpD.integrableOn_mul hs₁_pos hs₂_pos x y).mono_set hV_sub)
          Metric.isOpen_ball.measurableSet fun z hz ↦ by
            rw [mul_comm (c_nd * t ^ (-(d : ℝ) / α))]
            exact mul_le_mul_of_nonneg_left (hnd_V z hz) (hpD.nonneg hs₁_pos x z)
      have hmono2 : ∫ z in V, pD D s₁ x z * pD D s₂ z y ≤
          ∫ z in D, pD D s₁ x z * pD D s₂ z y :=
        setIntegral_mono_set (hpD.integrableOn_mul hs₁_pos hs₂_pos x y)
          (ae_of_all _ fun z ↦ mul_nonneg (hpD.nonneg hs₁_pos x z) (hpD.nonneg hs₂_pos z y))
          hV_sub.eventuallySubset
      exact hmono1.trans hmono2
    have hvol_V' : volume.real V' = (δ / 16) ^ d * (2 : ℝ) ^ (-(d : ℝ) / α) *
        t ^ ((d : ℝ) / α) * ω_d := by
      rw [volume_real_ball_eq d y' hρ_pos]
      have hρd : ρ ^ d =
          (δ / 16) ^ d * (2 : ℝ) ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α) := by
        dsimp only [ρ]
        rw [mul_pow, ← Real.rpow_natCast ((t / 2) ^ α⁻¹) d,
          ← Real.rpow_mul (half_pos ht_pos).le,
          Real.div_rpow ht_pos.le (by norm_num),
          div_eq_mul_inv (t ^ (α⁻¹ * (d : ℝ))),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : α⁻¹ * (d : ℝ) = (d : ℝ) / α := by ring
        rw [hexp, show -((d : ℝ) / α) = -(d : ℝ) / α by ring]; ring
      rw [hρd]
    have hcancel : t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α) = 1 := by
      rw [← Real.rpow_add ht_pos, show -(d : ℝ) / α + (d : ℝ) / α = 0 by ring,
        Real.rpow_zero]
    have hcomb : c_sj * (t * stableLikeRadialProfile β d α ψ ‖x - y‖) ≤
        c_nd * t ^ (-(d : ℝ) / α) * (s₁ * (1 / 2) * j_min * (1 / 2) * volume.real V') := by
      rw [hvol_V']; dsimp only [c_sj, s₁, j_min]
      exact le_of_eq <| by
        calc c_nd * c_f * (1 / 4 : ℝ) * L₃⁻¹ * (δ / 16) ^ d *
              (2 : ℝ) ^ (-(d : ℝ) / α) * ω_d *
              (t * stableLikeRadialProfile β d α ψ ‖x - y‖)
            = (c_nd * c_f * (1 / 4 : ℝ) * L₃⁻¹ * (δ / 16) ^ d *
                (2 : ℝ) ^ (-(d : ℝ) / α) * ω_d *
                (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) *
                (t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α)) := by rw [hcancel, mul_one]
          _ = c_nd * t ^ (-(d : ℝ) / α) *
                (c_f * t * (1 / 2) *
                  (L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖x - y‖) * (1 / 2) *
                  ((δ / 16) ^ d * (2 : ℝ) ^ (-(d : ℝ) / α) *
                    t ^ ((d : ℝ) / α) * ω_d)) := by ring
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min (Real.rpow_pos_of_pos ht_pos _).le
        (mul_nonneg ht_pos.le (stableLikeRadialProfile_nonneg d α hψ _)))
      hc_sj_pos.le).trans (hcomb.trans ((mul_le_mul_of_nonneg_left hIW_lo (by positivity)).trans
      hstep1))

/-- **Fixed-radius killed-ball lower bound on compact time intervals**: for every $r \in (0, 1]$ and
$0 < t_0 \le T$, there exists $c > 0$ depending only on the jump kernel, $r$, $t_0$, and $T$ such
that for every $x_0 \in \mathbb{R}^d$, every $t \in [t_0, T]$, and all $x, y \in B(x_0, r/2)$,
$c \le p_{B(x_0, r)}(t, x, y)$. -/
theorem exists_killed_ball_lower_Icc (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {r t₀ T : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    ∃ c > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Icc t₀ T,
      ∀ x ∈ Metric.ball x₀ (r / 2), ∀ y ∈ Metric.ball x₀ (r / 2),
        c ≤ pD (Metric.ball x₀ r) t x y := by
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨c_time, hc_time_pos, c_lo, hc_lo_pos, hint⟩ := exists_open_interior_lower hsys
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  -- Choose `K : ℕ` (`K ≥ 1`) so that `T / K ≤ c_time * (r / 2) ^ α`.
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (T / (c_time * (r / 2) ^ α))
  set K : ℕ := K₀ + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  have hTK_le : T / K ≤ c_time * (r / 2) ^ α := by
    rw [div_le_iff₀ hK_pos]
    have hK_gt : (K₀ : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
    have h1 : T / (c_time * (r / 2) ^ α) < (K : ℝ) := hK₀.trans hK_gt
    have h2 :=
      (div_lt_iff₀ (mul_pos hc_time_pos (Real.rpow_pos_of_pos (half_pos hr) α))).mp h1
    linarith
  -- Uniform single-step lower bound for `s ∈ [t₀ / K, T / K]` and `u, v ∈ B(x₀, r / 2)`.
  set s_lo : ℝ := t₀ / K
  set s_hi : ℝ := T / K
  have hs_lo_pos : 0 < s_lo := div_pos ht₀ hK_pos
  have hs_hi_pos : 0 < s_hi := div_pos (ht₀.trans_le hT) hK_pos
  set c_step : ℝ := c_lo * min (s_hi ^ (-(d : ℝ) / α)) (s_lo * r ^ (-(d : ℝ) - α))
  have hc_step_pos : 0 < c_step := mul_pos hc_lo_pos (lt_min (Real.rpow_pos_of_pos hs_hi_pos _)
    (mul_pos hs_lo_pos (Real.rpow_pos_of_pos hr _)))
  have hstep_bd : ∀ (x₀ : EuclideanSpace ℝ (Fin d)), ∀ s ∈ Icc s_lo s_hi,
      ∀ u ∈ Metric.ball x₀ (r / 2), ∀ v ∈ Metric.ball x₀ (r / 2),
        c_step ≤ pD (Metric.ball x₀ r) s u v := by
    intro x₀ s hs u hu v hv
    have hs_pos : 0 < s := lt_of_lt_of_le hs_lo_pos hs.1
    have hu_sub : Metric.ball u (r / 2) ⊆ Metric.ball x₀ r := fun q hq ↦ by
      rw [Metric.mem_ball] at hq hu ⊢; exact (dist_triangle q u x₀).trans_lt (by linarith)
    have hv_sub : Metric.ball v (r / 2) ⊆ Metric.ball x₀ r := fun q hq ↦ by
      rw [Metric.mem_ball] at hq hv ⊢; exact (dist_triangle q v x₀).trans_lt (by linarith)
    have h1 := hint Metric.isOpen_ball (half_pos hr) (by linarith) ⟨hs_pos, hs.2.trans hTK_le⟩
      hu_sub hv_sub
    have hpow_s : s_hi ^ (-(d : ℝ) / α) ≤ s ^ (-(d : ℝ) / α) :=
      Real.rpow_le_rpow_of_nonpos hs_pos hs.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα_pos.le)
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ hc_lo_pos.le
    split_ifs with huv
    · exact (min_le_left _ _).trans hpow_s
    · have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      have huv_le : ‖u - v‖ ≤ r := by
        rw [Metric.mem_ball, dist_eq_norm] at hu hv
        have htri := norm_sub_le_norm_sub_add_norm_sub u x₀ v
        rw [norm_sub_rev x₀ v] at htri; linarith
      have hrad : stableLikeRadialProfile β d α ψ ‖u - v‖ =
          ‖u - v‖ ^ (-(d : ℝ) - α) :=
        radialProfile_eq_rpow_of_le_one hψ huv_pos (huv_le.trans hr1)
      rw [hrad]
      have h2 : s_lo * r ^ (-(d : ℝ) - α) ≤ s * ‖u - v‖ ^ (-(d : ℝ) - α) :=
        mul_le_mul hs.1 (Real.rpow_le_rpow_of_nonpos huv_pos huv_le
          (by linarith [Nat.cast_nonneg (α := ℝ) d]))
          (Real.rpow_pos_of_pos hr _).le hs_pos.le
      exact min_le_min hpow_s h2
  -- Iterate `K` times via Chapman–Kolmogorov on `Metric.ball x₀ (r / 2)`.
  set V_half : ℝ := (r / 2) ^ d * ω_d
  have hV_pos : 0 < V_half := mul_pos (pow_pos (half_pos hr) d) hω_pos
  have hiter : ∀ (m : ℕ), 1 ≤ m → ∀ (x₀ : EuclideanSpace ℝ (Fin d)),
      ∀ s ∈ Icc s_lo s_hi,
      ∀ u ∈ Metric.ball x₀ (r / 2), ∀ v ∈ Metric.ball x₀ (r / 2),
        c_step ^ m * V_half ^ (m - 1) ≤ pD (Metric.ball x₀ r) ((m : ℝ) * s) u v := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
        intro x₀ s hs u hu v hv
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · simpa using hstep_bd x₀ s hs u hu v hv
        · have hs_pos : 0 < s := lt_of_lt_of_le hs_lo_pos hs.1
          have hns_pos : 0 < (n : ℝ) * s := mul_pos (Nat.cast_pos.mpr hn_pos) hs_pos
          have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (D := Metric.ball x₀ r)
            Metric.isOpen_ball
          have hck : pD (Metric.ball x₀ r) (((n + 1 : ℕ) : ℝ) * s) u v =
              ∫ z in Metric.ball x₀ r,
                pD (Metric.ball x₀ r) ((n : ℝ) * s) u z * pD (Metric.ball x₀ r) s z v := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            exact hpB.chapmanKolmogorov hns_pos hs_pos u v
          rw [hck]
          have hsub : Metric.ball x₀ (r / 2) ⊆ Metric.ball x₀ r :=
            Metric.ball_subset_ball (by linarith)
          have hlo1 : ∫ _z in Metric.ball x₀ (r / 2),
                (c_step ^ n * V_half ^ (n - 1)) * c_step ≤
              ∫ z in Metric.ball x₀ (r / 2),
                pD (Metric.ball x₀ r) ((n : ℝ) * s) u z * pD (Metric.ball x₀ r) s z v :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              ((hpB.integrableOn_mul hns_pos hs_pos u v).mono_set hsub)
              Metric.isOpen_ball.measurableSet fun z hz ↦
                mul_le_mul (ih hn_pos x₀ s hs u hu z hz) (hstep_bd x₀ s hs z hz v hv)
                  hc_step_pos.le (hpB.nonneg hns_pos u z)
          have hlo2 : ∫ z in Metric.ball x₀ (r / 2),
                pD (Metric.ball x₀ r) ((n : ℝ) * s) u z * pD (Metric.ball x₀ r) s z v ≤
              ∫ z in Metric.ball x₀ r,
                pD (Metric.ball x₀ r) ((n : ℝ) * s) u z * pD (Metric.ball x₀ r) s z v :=
            setIntegral_mono_set (hpB.integrableOn_mul hns_pos hs_pos u v)
              (ae_of_all _ fun z ↦
                mul_nonneg (hpB.nonneg hns_pos u z) (hpB.nonneg hs_pos z v))
              hsub.eventuallySubset
          rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d x₀ (half_pos hr)] at hlo1
          refine le_trans ?_ (hlo1.trans hlo2)
          have hpowV : V_half ^ (n + 1 - 1) = V_half * V_half ^ (n - 1) := by
            rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hn_pos, pow_succ',
              Nat.add_sub_cancel]
          exact le_of_eq <| by
            rw [pow_succ c_step n, hpowV]; dsimp only [V_half, ω_d]; ring
  refine ⟨c_step ^ K * V_half ^ (K - 1), by positivity, fun x₀ t ht x hx y hy ↦ ?_⟩
  have hs_mem : t / K ∈ Icc s_lo s_hi :=
    ⟨div_le_div_of_nonneg_right ht.1 hK_pos.le, div_le_div_of_nonneg_right ht.2 hK_pos.le⟩
  simpa [mul_div_cancel₀ t hK_pos.ne'] using
    hiter K (Nat.succ_pos K₀) x₀ (t / K) hs_mem x hx y hy

/-- **Fixed-threshold interior lower bound for all $t \in (0, T]$**: for every $r \in (0, 1]$ and
$T > 0$, there exists $c > 0$ depending only on the jump kernel, $r$, and $T$ such that for every
open set $D \subseteq \mathbb{R}^d$, every $t \in (0, T]$, and all $x, y \in D$ with
$B(x, r) \subseteq D$ and $B(y, r) \subseteq D$,
$$c\,\Bigl(\mathbf{1}_{x = y}\,t^{-d/\alpha} + \mathbf{1}_{x \ne y}
\min\bigl(t^{-d/\alpha},\,t\,j_{\beta, d, \alpha, \psi}(\|x - y\|)\bigr)\Bigr) \le
p_D(t, x, y).$$ -/
theorem exists_open_interior_lower_Ioc (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {r T : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hT : 0 < T) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, t ∈ Ioc 0 T →
        ∀ {x y : EuclideanSpace ℝ (Fin d)},
          Metric.ball x r ⊆ D → Metric.ball y r ⊆ D →
          c * (if x = y then t ^ (-(d : ℝ) / α)
            else min (t ^ (-(d : ℝ) / α))
              (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) ≤ pD D t x y := by
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨c_time, hc_time_pos, c_lo, hc_lo_pos, hint⟩ := exists_open_interior_lower hsys
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  set t₁ : ℝ := min T (c_time * (r / 2) ^ α)
  have ht₁_pos : 0 < t₁ :=
    lt_min hT (mul_pos hc_time_pos (Real.rpow_pos_of_pos (half_pos hr) α))
  set s₀ : ℝ := t₁ / 2
  have hs₀_pos : 0 < s₀ := half_pos ht₁_pos
  have hs₀_le_T : s₀ ≤ T := (half_le_self ht₁_pos.le).trans (min_le_left T _)
  obtain ⟨c_ball, hc_ball_pos, hball⟩ :=
    exists_killed_ball_lower_Icc hsys hr hr1 hs₀_pos hs₀_le_T
  set V₁₆ : ℝ := (r / 16) ^ d * ω_d
  have hV₁₆_pos : 0 < V₁₆ := mul_pos (pow_pos (by positivity) d) hω_pos
  -- Constant for `t ∈ (t₁, T]`.
  set c_mid1 : ℝ := c_ball * t₁ ^ ((d : ℝ) / α)
  set c_mid2 : ℝ := c_ball * c_lo * V₁₆ * (s₀ / T)
  set c_mid3 : ℝ := c_ball * c_lo * V₁₆ * (s₀ ^ (-(d : ℝ) / α) * t₁ ^ ((d : ℝ) / α))
  set c_final : ℝ := min c_lo (min c_mid1 (min c_mid2 c_mid3))
  have hc_final_pos : 0 < c_final :=
    lt_min hc_lo_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨c_final, hc_final_pos, fun {D} hD {t} ht {x y} hxD hyD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  by_cases ht_sm : t ≤ c_time * r ^ α
  · have h1 := hint hD hr hr1 ⟨ht_pos, ht_sm⟩ hxD hyD
    have hprof_nn : 0 ≤ (if x = y then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α))
        (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) := by
      split_ifs
      · exact (Real.rpow_pos_of_pos ht_pos _).le
      · exact le_min (Real.rpow_pos_of_pos ht_pos _).le
          (mul_nonneg ht_pos.le (stableLikeRadialProfile_nonneg d α hψ _))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hprof_nn).trans h1
  · -- Large small-time case: `t₁ ≤ c_time * (r/2)^α < c_time * r^α < t ≤ T`.
    push Not at ht_sm
    have ht_ge_t1 : t₁ ≤ t := by
      have hpow : (r / 2) ^ α ≤ r ^ α :=
        Real.rpow_le_rpow (half_pos hr).le (by linarith) hα_pos.le
      exact (min_le_right T _).trans
        ((mul_le_mul_of_nonneg_left hpow hc_time_pos.le).trans ht_sm.le)
    by_cases hclose : ‖x - y‖ < r / 2
    · -- `y ∈ B(x, r / 2)`: apply `hball` directly on `B(x, r) ⊆ D`.
      have hy_mem : y ∈ Metric.ball x (r / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hclose
      have h1 := (hball x t ⟨(half_le_self ht₁_pos.le).trans ht_ge_t1, ht.2⟩ x
        (Metric.mem_ball_self (half_pos hr)) y hy_mem).trans
        (hsys.killedFamily.le_of_subset Metric.isOpen_ball hD hxD ht_pos x y)
      have hprof_le : (if x = y then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α))
          (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) ≤ t₁ ^ (-(d : ℝ) / α) := by
        have htpow : t ^ (-(d : ℝ) / α) ≤ t₁ ^ (-(d : ℝ) / α) :=
          Real.rpow_le_rpow_of_nonpos ht₁_pos ht_ge_t1
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα_pos.le)
        split_ifs
        · exact htpow
        · exact (min_le_left _ _).trans htpow
      have hprof_nn : 0 ≤ (if x = y then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α))
          (t * stableLikeRadialProfile β d α ψ ‖x - y‖)) := by
        split_ifs
        · exact (Real.rpow_pos_of_pos ht_pos _).le
        · exact le_min (Real.rpow_pos_of_pos ht_pos _).le
            (mul_nonneg ht_pos.le (stableLikeRadialProfile_nonneg d α hψ _))
      have hcancel : t₁ ^ ((d : ℝ) / α) * t₁ ^ (-(d : ℝ) / α) = 1 := by
        rw [← Real.rpow_add ht₁_pos, show (d : ℝ) / α + -(d : ℝ) / α = 0 by ring,
          Real.rpow_zero]
      have hmid : c_mid1 * t₁ ^ (-(d : ℝ) / α) = c_ball := by
        dsimp only [c_mid1]; rw [mul_assoc, hcancel, mul_one]
      exact (mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hprof_le hprof_nn
        (by positivity)).trans (hmid.le.trans h1)
    · -- `r / 2 ≤ ‖x - y‖`: split `t = (t - s₀) + s₀` over shifted ball
      -- `W ⊂ B(x, r / 2)`.
      push Not at hclose
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hr) hclose
      have hxy_ne : x ≠ y := fun h ↦ by subst h; simp at hxy_pos
      simp only [hxy_ne, ↓reduceIte]
      have hyx_pos : 0 < ‖y - x‖ := by rwa [norm_sub_rev]
      let u_dir : EuclideanSpace ℝ (Fin d) := ‖y - x‖⁻¹ • (y - x)
      have hu_norm : ‖u_dir‖ = 1 := by
        simp only [u_dir, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hyx_pos.ne']
      let z₀ : EuclideanSpace ℝ (Fin d) := x + (r / 8) • u_dir
      let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball z₀ (r / 16)
      have hW_sub_half : W ⊆ Metric.ball x (r / 2) := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have hz₀x : ‖z₀ - x‖ = r / 8 := by
          simp only [z₀, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
            Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 8)]
        linarith [norm_sub_le_norm_sub_add_norm_sub z z₀ x]
      have hW_sub_D : W ⊆ D :=
        (hW_sub_half.trans (Metric.ball_subset_ball (by linarith))).trans hxD
      have hts_ge : s₀ ≤ t - s₀ := by dsimp only [s₀]; linarith
      have hts_pos : 0 < t - s₀ := lt_of_lt_of_le hs₀_pos hts_ge
      have hts_le_T : t - s₀ ≤ T := by linarith [ht.2]
      have h1_ball : ∀ z ∈ W, c_ball ≤ pD D (t - s₀) x z := fun z hz ↦
        (hball x (t - s₀) ⟨hts_ge, hts_le_T⟩ x (Metric.mem_ball_self (half_pos hr)) z
          (hW_sub_half hz)).trans
          (hsys.killedFamily.le_of_subset Metric.isOpen_ball hD hxD hts_pos x z)
      have h2_int : ∀ z ∈ W, c_lo * min (s₀ ^ (-(d : ℝ) / α))
            (s₀ * stableLikeRadialProfile β d α ψ ‖x - y‖) ≤ pD D s₀ z y := by
        intro z hz
        have hz_sub_x : Metric.ball z (r / 2) ⊆ Metric.ball x r := fun q hq ↦ by
          have hzB := hW_sub_half hz
          rw [Metric.mem_ball] at hq hzB ⊢
          exact (dist_triangle q z x).trans_lt (by linarith)
        have hz_half : Metric.ball z (r / 2) ⊆ D := hz_sub_x.trans hxD
        have hy_half : Metric.ball y (r / 2) ⊆ D :=
          (Metric.ball_subset_ball (by linarith)).trans hyD
        have hs₀_mem : s₀ ∈ Ioc 0 (c_time * (r / 2) ^ α) :=
          ⟨hs₀_pos, (half_le_self ht₁_pos.le).trans (min_le_right T _)⟩
        have hstep := hint hD (half_pos hr) (by linarith) hs₀_mem hz_half hy_half
        refine le_trans ?_ hstep
        refine mul_le_mul_of_nonneg_left ?_ hc_lo_pos.le
        split_ifs with hzy
        · exact min_le_left _ _
        · have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
          have hzy_le : ‖z - y‖ ≤ ‖x - y‖ := by
            rw [Metric.mem_ball, dist_eq_norm] at hz
            have h1 : ‖y - x‖ • u_dir = y - x := by
              simp only [u_dir, smul_smul, mul_inv_cancel₀ hyx_pos.ne', one_smul]
            have hz₀y_eq : z₀ - y = -((‖y - x‖ - r / 8) • u_dir) := by
              calc z₀ - y = -(y - x) + (r / 8) • u_dir := by simp only [z₀]; abel
                _ = -(‖y - x‖ • u_dir) + (r / 8) • u_dir := by rw [h1]
                _ = -((‖y - x‖ - r / 8) • u_dir) := by module
            have hz₀y : ‖z₀ - y‖ = ‖x - y‖ - r / 8 := by
              rw [hz₀y_eq, norm_neg, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
                abs_of_nonneg (by rw [norm_sub_rev]; linarith), norm_sub_rev]
            linarith [norm_sub_le_norm_sub_add_norm_sub z z₀ y]
          have hanti := stableLikeRadialProfile_antitoneOn (β := β) d hα_pos.le hψ
          exact min_le_min le_rfl
            (mul_le_mul_of_nonneg_left (hanti hzy_pos hxy_pos hzy_le) hs₀_pos.le)
      have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
      have hck : pD D t x y = ∫ z in D, pD D (t - s₀) x z * pD D s₀ z y := by
        simpa [sub_add_cancel] using hpD.chapmanKolmogorov hts_pos hs₀_pos x y
      have hck_lo : c_ball * (c_lo * min (s₀ ^ (-(d : ℝ) / α))
            (s₀ * stableLikeRadialProfile β d α ψ ‖x - y‖)) * V₁₆ ≤ pD D t x y := by
        rw [hck]
        have hlo1 := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne
          (C := c_ball * (c_lo * min (s₀ ^ (-(d : ℝ) / α))
            (s₀ * stableLikeRadialProfile β d α ψ ‖x - y‖))))
          ((hpD.integrableOn_mul hts_pos hs₀_pos x y).mono_set hW_sub_D)
          Metric.isOpen_ball.measurableSet fun z hz ↦
            mul_le_mul (h1_ball z hz) (h2_int z hz) (by
              exact mul_nonneg hc_lo_pos.le (le_min (Real.rpow_pos_of_pos hs₀_pos _).le
                (mul_nonneg hs₀_pos.le (stableLikeRadialProfile_nonneg d α hψ _))))
              (hpD.nonneg hts_pos x z)
        have hlo2 : ∫ z in W, pD D (t - s₀) x z * pD D s₀ z y ≤
            ∫ z in D, pD D (t - s₀) x z * pD D s₀ z y :=
          setIntegral_mono_set (hpD.integrableOn_mul hts_pos hs₀_pos x y)
            (ae_of_all _ fun z ↦
              mul_nonneg (hpD.nonneg hts_pos x z) (hpD.nonneg hs₀_pos z y))
            hW_sub_D.eventuallySubset
        rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d z₀ (by positivity)] at hlo1
        exact (le_of_eq (by dsimp only [V₁₆]; ring)).trans (hlo1.trans hlo2)
      -- Compare the `min` with `c_final * min (t^(-d/α)) (t * j(‖x-y‖))`.
      refine le_trans ?_ hck_lo
      rw [← mul_assoc c_ball c_lo, mul_min_of_nonneg _ _ hc_final_pos.le,
        mul_min_of_nonneg _ _ (mul_nonneg hc_ball_pos.le hc_lo_pos.le),
        min_mul_of_nonneg _ _ hV₁₆_pos.le]
      have hleft : c_final * t ^ (-(d : ℝ) / α) ≤
          c_ball * c_lo * s₀ ^ (-(d : ℝ) / α) * V₁₆ := by
        have htpow : t ^ (-(d : ℝ) / α) ≤ t₁ ^ (-(d : ℝ) / α) :=
          Real.rpow_le_rpow_of_nonpos ht₁_pos ht_ge_t1
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα_pos.le)
        have hcancel : t₁ ^ ((d : ℝ) / α) * t₁ ^ (-(d : ℝ) / α) = 1 := by
          rw [← Real.rpow_add ht₁_pos, show (d : ℝ) / α + -(d : ℝ) / α = 0 by ring,
            Real.rpow_zero]
        calc c_final * t ^ (-(d : ℝ) / α)
            ≤ c_mid3 * t₁ ^ (-(d : ℝ) / α) :=
              mul_le_mul ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                htpow (Real.rpow_pos_of_pos ht_pos _).le (by positivity)
          _ = c_ball * c_lo * s₀ ^ (-(d : ℝ) / α) * V₁₆ *
                (t₁ ^ ((d : ℝ) / α) * t₁ ^ (-(d : ℝ) / α)) := by dsimp only [c_mid3]; ring
          _ = c_ball * c_lo * s₀ ^ (-(d : ℝ) / α) * V₁₆ := by rw [hcancel, mul_one]
      have hright : c_final * (t * stableLikeRadialProfile β d α ψ ‖x - y‖) ≤
          c_ball * c_lo * (s₀ * stableLikeRadialProfile β d α ψ ‖x - y‖) * V₁₆ := by
        have hj_nn : 0 ≤ stableLikeRadialProfile β d α ψ ‖x - y‖ :=
          stableLikeRadialProfile_nonneg d α hψ _
        calc c_final * (t * stableLikeRadialProfile β d α ψ ‖x - y‖)
            ≤ c_mid2 * (T * stableLikeRadialProfile β d α ψ ‖x - y‖) :=
              mul_le_mul ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                (mul_le_mul_of_nonneg_right ht.2 hj_nn) (mul_nonneg ht_pos.le hj_nn)
                (by positivity)
          _ = c_ball * c_lo *
              (s₀ * stableLikeRadialProfile β d α ψ ‖x - y‖) * V₁₆ := by
              dsimp only [c_mid2]; field_simp [hT.ne']
      refine le_min ?_ ?_
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)

end InteriorAndChainingLower

end ProbabilityTheory
