module

public import PaperLib.Probability.JumpDirichletHeatKernel.BombieriGiusti
public import PaperLib.Probability.JumpDirichletHeatKernel.DeGiorgiIteration
public import PaperLib.Probability.JumpDirichletHeatKernel.DeGiorgiStep
public import PaperLib.Probability.JumpDirichletHeatKernel.PowerCaccioppoli

/-!
# Backward and Forward Moser $L^q \to L^\infty$ Iteration

Proves the two reverse Hölder / Moser $L^q \to L^\infty$ bounds on `harnackCylinderMinus gp` and
`harnackCylinderPlus gp` required as inputs to the Bombieri–Giusti lemma:
* `ProbabilityTheory.steklov_sup_le_lq_backward`: for $q \in (0, 1/2]$ and $1/2 \le s < s' \le 1$,
  $$\sup_{Q_-(s)} w \le \left(\frac{C_B}{(s' - s)^{\kappa_B}}\right)^{1/q}
  \left(\fint_{Q_-(s')} w^q\right)^{1/q}.$$
* `ProbabilityTheory.steklov_inv_sup_le_lq_forward`: for $q \in (0, 1]$ and $1/2 \le s < s' \le 1$,
  $$\sup_{Q_+(s)} w^{-1} \le \left(\frac{C_F}{(s' - s)^{\kappa_F}}\right)^{1/q}
  \left(\fint_{Q_+(s')} w^{-q}\right)^{1/q}.$$
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Algebraic Power Helpers for Moser Iteration -/

section MoserHelpers

private lemma rpow_step_from_theta {I_next I_curr C_step B_step δ q θ : ℝ} {k : ℕ}
    (hIn : 0 ≤ I_next) (hIc : 0 ≤ I_curr) (hC : 1 ≤ C_step) (hB : 1 ≤ B_step)
    (hδ : 0 < δ) (hq : 0 < q) (hθ : 1 < θ)
    (hstep : I_next ^ (q * θ ^ (k + 1)) ≤
      C_step * δ ^ (-2 * θ) * (B_step ^ θ) ^ k * I_curr ^ (q * θ ^ (k + 1))) :
    I_next ≤ (C_step ^ (1 / θ) * δ ^ (-2 : ℝ) * B_step ^ k) ^ (1 / (q * θ ^ k)) * I_curr := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hqk_pos : 0 < q * θ ^ k := mul_pos hq (pow_pos hθ_pos k)
  have hqk1_pos : 0 < q * θ ^ (k + 1) := mul_pos hq (pow_pos hθ_pos (k + 1))
  have hC_pos : 0 < C_step := zero_lt_one.trans_le hC
  have hB_pos : 0 < B_step := zero_lt_one.trans_le hB
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIn _) hstep
    (one_div_nonneg.mpr hqk1_pos.le)
  rw [← Real.rpow_mul hIn, mul_one_div_cancel hqk1_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hIc _),
    ← Real.rpow_mul hIc, mul_one_div_cancel hqk1_pos.ne', Real.rpow_one] at hpow
  refine hpow.trans_eq ?_
  congr 1
  have hbase : C_step * δ ^ (-2 * θ) * (B_step ^ θ) ^ k =
      (C_step ^ (1 / θ) * δ ^ (-2 : ℝ) * B_step ^ k) ^ θ := by
    rw [Real.mul_rpow (by positivity) (pow_nonneg hB_pos.le k),
      Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hC_pos.le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hδ.le, ← Real.rpow_natCast B_step k, ← Real.rpow_mul hB_pos.le,
      mul_comm (k : ℝ) θ, Real.rpow_mul hB_pos.le, Real.rpow_natCast]
  rw [hbase, ← Real.rpow_mul (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp [hq.ne', (pow_pos hθ_pos k).ne', hθ_pos.ne']

private lemma rpow_inv_delta_le_neg_two {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ⁻¹ ≤ δ ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hδ.le, Real.rpow_two, inv_le_inv₀ hδ (sq_pos_of_pos hδ)]
  simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hδ1 hδ.le

private lemma one_le_delta_rpow_neg_two {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ δ ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hδ.le, Real.rpow_two, one_le_inv₀ (sq_pos_of_pos hδ)]
  simpa only [one_pow] using pow_le_pow_left₀ hδ.le hδ1 2

end MoserHelpers

/-! ### 2. Backward Sub-Linear Moser Iteration ($L^q \to L^\infty$ on $Q_-$) -/

section BackwardMoser

/-- **Backward Moser $L^q \to L^\infty$ estimate**: for $q \in (0, 1/2]$ and
$1/2 \le s < s' \le 1$,
$$\sup_{Q_-(s)} (u_h + \varepsilon) \le \left(\frac{C_B}{(s' - s)^{\kappa_B}}\right)^{1/q}
\left(\fint_{Q_-(s')} (u_h + \varepsilon)^q\right)^{1/q}.$$ -/
theorem steklov_sup_le_lq_backward {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams) :
    ∃ C_B ≥ (1 : ℝ), ∃ κ_B > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ},
          0 < R → Metric.ball x₀ R ⊆ D → 0 ≤ s₀ → 0 < h → 0 < ε →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          ∀ {s s' : ℝ}, (1 / 2 : ℝ) ≤ s → s < s' → s' ≤ 1 →
          ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 →
          let Q := harnackCylinderMinus gp β α x₀ R
          let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            steklovHeatKernel pD D s₀ x_star h t x + ε
          ∀ z ∈ Q s,
            w z.1 z.2 ≤ (C_B / (s' - s) ^ κ_B) ^ (1 / q) *
              (((volume.prod volume).real (Q s'))⁻¹ *
                ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)) ^ (1 / q) := by
  have hadm := hsys.admissible
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have h1mδ : 0 < 1 - gp.δ := sub_pos.mpr gp.hδ₁
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    have := hadm.nontrivial_space; subst h0
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  obtain ⟨C_half, hC_half, κ_half, hκ_half, hDG_half⟩ := steklov_sup_le_lhalf hsys gp
  obtain ⟨C_sub, hC_sub, hSub⟩ := caccioppoli_sublinear_backward hsys
  obtain ⟨C_PS, hC_PS, hPS⟩ := exists_parabolic_sobolev hadm
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let γ : ℝ := (α / 2) / (d : ℝ)
  have hγ_pos : 0 < γ := div_pos (half_pos hα₀) (by linarith)
  let θ : ℝ := 1 + γ
  have hθ_gt1 : 1 < θ := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt1
  let C_1 : ℝ := C_sub * (2 / gp.γt + (8 / (1 - gp.δ)) ^ 2)
  have hC_1_pos : 0 < C_1 := mul_pos hC_sub (add_pos (div_pos zero_lt_two gp.γt_pos)
    (sq_pos_of_pos (div_pos (by norm_num) h1mδ)))
  let C_step : ℝ := max 1 ((1 + gp.bPlus) * C_PS * ((gp.rHi / gp.δ) ^ d * C_1) ^ θ)
  have hC_step_ge1 : 1 ≤ C_step := le_max_left _ _
  have hC_step_pos : 0 < C_step := zero_lt_one.trans_le hC_step_ge1
  let C_0 : ℝ := C_step ^ (1 / θ)
  have hC_0_ge1 : 1 ≤ C_0 := Real.one_le_rpow hC_step_ge1 (one_div_nonneg.mpr hθ_pos.le)
  have hC_0_pos : 0 < C_0 := zero_lt_one.trans_le hC_0_ge1
  let C_lo : ℝ := max 1 (gp.cVolLo d)⁻¹
  have hC_lo_ge1 : 1 ≤ C_lo := le_max_left _ _
  let C_hi : ℝ := max 1 gp.bPlus
  have hC_hi_ge1 : 1 ≤ C_hi := le_max_left _ _
  let C_B : ℝ := (2 : ℝ) ^ κ_half * C_half * C_lo * C_hi *
    C_0 ^ (θ / (θ - 1)) * (4 : ℝ) ^ (θ / (θ - 1) ^ 2)
  let κ_B : ℝ := κ_half + 2 * θ / (θ - 1)
  have hC_B_ge1 : 1 ≤ C_B := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ κ_half := Real.one_le_rpow one_le_two hκ_half.le
    have h3 : (1 : ℝ) ≤ C_0 ^ (θ / (θ - 1)) :=
      Real.one_le_rpow hC_0_ge1 (div_nonneg hθ_pos.le (sub_pos.mpr hθ_gt1).le)
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (θ / (θ - 1) ^ 2) :=
      Real.one_le_rpow (by norm_num) (div_nonneg hθ_pos.le (sq_nonneg _))
    dsimp only [C_B]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hC_half) hC_lo_ge1)
          hC_hi_ge1) h3) h4
  have hκ_B_pos : 0 < κ_B := by
    dsimp only [κ_B]; have : 0 < 2 * θ / (θ - 1) := div_pos (by positivity) (sub_pos.mpr hθ_gt1)
    linarith
  refine ⟨C_B, hC_B_ge1, κ_B, hκ_B_pos,
    fun {D} hD {x₀} {R s₀ h ε} hR hball hs₀ hh hε {x_star} hx_star
      {s s'} hs hss' hs' {q} hq0 hq1 ↦ ?_⟩
  dsimp only
  let Q := harnackCylinderMinus gp β α x₀ R
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let τ : ℝ := stableLikeScale β α R
  let R₀ : ℝ := gp.rHi * R
  let δ : ℝ := s' - s
  let s_mid : ℝ := (s + s') / 2
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hR₀_pos : 0 < R₀ := mul_pos gp.rHi_pos hR
  have hR₀_lt_R : R₀ < R := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right gp.rHi_lt_one hR
  have hδ_pos : 0 < δ := sub_pos.mpr hss'
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hs_lt_mid : s < s_mid := by dsimp only [s_mid]; linarith
  have hmid_lt_s' : s_mid < s' := by dsimp only [s_mid]; linarith
  have hmid_ge : (1 / 2 : ℝ) ≤ s_mid := hs.trans hs_lt_mid.le
  have hmid_le1 : s_mid ≤ 1 := hmid_lt_s'.le.trans hs'
  have hs'_ge : (1 / 2 : ℝ) ≤ s' := hs.trans hss'.le
  have hvol_R₀_pos : 0 < volume.real (Metric.ball x₀ R₀) := by
    rw [volume_real_ball_eq d x₀ hR₀_pos]
    exact mul_pos (pow_pos hR₀_pos d) (volume_real_unitBall_pos d)
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have ht_lb : 0 < gp.aMinus 1 * τ := mul_pos gp.aMinus_one_pos hτ_pos
  let M_glob : ℝ := C_diag * (min (s₀ + gp.aMinus 1 * τ) 1) ^ (-(d : ℝ) / α) + ε
  have hM_glob_pos : 0 < M_glob := by
    dsimp only [M_glob]
    have : 0 < C_diag * (min (s₀ + gp.aMinus 1 * τ) 1) ^ (-(d : ℝ) / α) :=
      mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
    linarith
  have hw_bounds_Q1 : ∀ t ∈ Icc (gp.aMinus 1 * τ) (gp.bMinus 1 * τ),
      ∀ x, ε ≤ w t x ∧ w t x ≤ M_glob := fun t ht' x ↦ by
    have htz : 0 < t := ht_lb.trans_le ht'.1
    have hnn := steklovHeatKernel_nonneg hpD hs₀ hh htz x_star x
    have h1 := steklovHeatKernel_le_global hsys hD hC_diag (fun hu y₁ y₂ ↦ (hglob hu y₁ y₂).2 hD)
      hs₀ hh htz x_star x
    have h2 : C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α) ≤
        C_diag * (min (s₀ + gp.aMinus 1 * τ) 1) ^ (-(d : ℝ) / α) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith [ht'.1]))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα₀.le))
        hC_diag.le
    exact ⟨by dsimp only [w]; linarith, by dsimp only [w, M_glob]; linarith⟩
  have hw_nn_Q : ∀ {u : ℝ}, u ≤ 1 → ∀ y ∈ Q u, 0 ≤ w y.1 y.2 := fun hu1 y hy ↦ by
    have hy1 := harnackCylinderMinus_mono gp β α x₀ hR hu1 hy
    linarith [(hw_bounds_Q1 y.1 hy1.1 y.2).1]
  have hex_m : ∃ n : ℕ, (1 / 2 : ℝ) ≤ q * θ ^ n := by
    have htend : Tendsto (fun n : ℕ ↦ q * θ ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hθ_gt1).const_mul_atTop hq0
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (1 / 2 : ℝ)).exists
    exact ⟨n, hn⟩
  let m : ℕ := Nat.find hex_m
  have hm_ge : (1 / 2 : ℝ) ≤ q * θ ^ m := Nat.find_spec hex_m
  have hm_lt : ∀ k < m, q * θ ^ k < 1 / 2 := fun k hk ↦ by
    have hnot := Nat.find_min hex_m hk
    linarith
  let σ : ℕ → ℝ := fun k ↦ s_mid + (δ / 2) * (1 / 2 : ℝ) ^ k
  have hσ_le1 : ∀ k, σ k ≤ 1 := fun k ↦ by
    have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul : (δ / 2) * (1 / 2 : ℝ) ^ k ≤ δ / 2 := mul_le_of_le_one_right (by linarith) hle1
    dsimp only [σ, s_mid, δ]; linarith
  have hσ_gt_mid : ∀ k, s_mid < σ k := fun k ↦ by
    dsimp only [σ]
    linarith [mul_pos (half_pos hδ_pos) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)]
  let q_seq : ℕ → ℝ := fun k ↦ q * θ ^ k
  let I : ℕ → ℝ := fun k ↦ ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
    ∫ y in Q (σ k), w y.1 y.2 ^ q_seq k ∂(volume.prod volume)) ^ (1 / q_seq k)
  have hI_nn : ∀ k, 0 ≤ I k := fun k ↦ Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
      (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R (σ k)) fun y hy ↦
        Real.rpow_nonneg (hw_nn_Q (hσ_le1 k) y hy) _)) _
  have hI_step : ∀ k < m,
      I (k + 1) ≤ (C_0 * δ ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (1 / (q * θ ^ k)) * I k := fun k hk ↦ by
    have hqk_pos : 0 < q_seq k := mul_pos hq0 (pow_pos hθ_pos k)
    have hqk_le : q_seq k ≤ 1 / 2 := (hm_lt k hk).le
    have hqk1_pos : 0 < q_seq (k + 1) := mul_pos hq0 (pow_pos hθ_pos (k + 1))
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hσ_step : σ k - σ (k + 1) = (δ / 4) * (1 / 2 : ℝ) ^ k := by
      dsimp only [σ]; rw [pow_succ]; ring
    have hσ_lt : σ (k + 1) < σ k := by linarith [mul_pos (by linarith : 0 < δ / 4) hpow_pos]
    have hσ1_ge : (1 / 2 : ℝ) ≤ σ (k + 1) := hmid_ge.trans (hσ_gt_mid (k + 1)).le
    have hσk_le1 : σ k ≤ 1 := hσ_le1 k
    have hσ1_le1 : σ (k + 1) ≤ 1 := hσ_le1 (k + 1)
    let t₁ : ℝ := gp.aMinus (σ (k + 1)) * τ
    let t₂ : ℝ := gp.bMinus (σ (k + 1)) * τ
    let t₂' : ℝ := gp.bMinus (σ k) * τ
    let r : ℝ := gp.rad (σ (k + 1)) * R
    let ρ : ℝ := gp.rad (σ k) * R
    let r' : ℝ := (r + ρ) / 2
    have ht₁_pos : 0 < t₁ := mul_pos (gp.aMinus_pos hσ1_le1) hτ_pos
    have ht₁₂ : t₁ < t₂ := by
      have h1 : 0 < (gp.bMinus (σ (k + 1)) - gp.aMinus (σ (k + 1))) * τ :=
        mul_pos (lt_of_lt_of_le (mul_pos zero_lt_two gp.γt_pos)
          (gp.bMinus_sub_aMinus_ge hσ1_ge)) hτ_pos
      dsimp only [t₁, t₂]; linarith [show (gp.bMinus (σ (k + 1)) - gp.aMinus (σ (k + 1))) * τ =
        gp.bMinus (σ (k + 1)) * τ - gp.aMinus (σ (k + 1)) * τ by ring]
    have ht₂₂'_eq : t₂' - t₂ = (gp.γt / 2) * δ * (1 / 2 : ℝ) ^ k * τ := by
      dsimp only [t₂', t₂]
      rw [show gp.bMinus (σ k) * τ - gp.bMinus (σ (k + 1)) * τ =
        (gp.bMinus (σ k) - gp.bMinus (σ (k + 1))) * τ by ring, gp.bMinus_sub, hσ_step]; ring
    have ht₂₂' : t₂ < t₂' := by
      have : 0 < t₂' - t₂ := by
        rw [ht₂₂'_eq]
        exact mul_pos (mul_pos (mul_pos (half_pos gp.γt_pos) hδ_pos) hpow_pos) hτ_pos
      linarith
    have hlen : t₂ - t₁ ≤ gp.bPlus * τ := by
      have h1 := mul_le_mul_of_nonneg_right (gp.bMinus_sub_aMinus_le hσ1_le1) hτ_pos.le
      dsimp only [t₁, t₂]
      linarith [show (gp.bMinus (σ (k + 1)) - gp.aMinus (σ (k + 1))) * τ =
        gp.bMinus (σ (k + 1)) * τ - gp.aMinus (σ (k + 1)) * τ by ring]
    have hr_pos : 0 < r := mul_pos (gp.rad_pos hσ1_ge) hR
    have hrρ : r < ρ := mul_lt_mul_of_pos_right (gp.rad_strictMono hσ_lt) hR
    have hρ_le_R₀ : ρ ≤ R₀ := mul_le_mul_of_nonneg_right (gp.rad_le_rHi hσk_le1) hR.le
    have hρR : ρ < R := hρ_le_R₀.trans_lt hR₀_lt_R
    have hr_r' : r < r' := by dsimp only [r']; linarith
    have hr'_ge : gp.δ * R ≤ r' := by
      have h1 : gp.δ * R ≤ r := mul_le_mul_of_nonneg_right (gp.rad_ge_δ hσ1_ge) hR.le
      linarith
    have hr'_le : r' ≤ R₀ := by dsimp only [r']; linarith
    have hstep_eq : (ρ - r) / 2 = ((1 - gp.δ) / 8) * δ * (1 / 2 : ℝ) ^ k * R := by
      dsimp only [ρ, r]
      rw [show gp.rad (σ k) * R - gp.rad (σ (k + 1)) * R =
        (gp.rad (σ k) - gp.rad (σ (k + 1))) * R by ring, gp.rad_sub, hσ_step]; ring
    have hstep_pos : 0 < (ρ - r) / 2 := by rw [hstep_eq]; positivity
    have hstep_le_R : (ρ - r) / 2 ≤ R := by
      rw [hstep_eq]
      have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1d : (1 - gp.δ) / 8 ≤ 1 := by linarith [gp.hδ₀]
      have h1 : ((1 - gp.δ) / 8) * δ * (1 / 2 : ℝ) ^ k ≤ 1 := by
        calc ((1 - gp.δ) / 8) * δ * (1 / 2 : ℝ) ^ k ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hR.le
    have ht_in_1 : ∀ t ∈ Icc t₁ t₂', t ∈ Icc (gp.aMinus 1 * τ) (gp.bMinus 1 * τ) := fun t ht' ↦
      ⟨(mul_le_mul_of_nonneg_right (gp.aMinus_antitone hσ1_le1) hτ_pos.le).trans ht'.1,
        ht'.2.trans (mul_le_mul_of_nonneg_right (gp.bMinus_mono hσk_le1) hτ_pos.le)⟩
    have hcac := hSub hD hr_pos hrρ hρR hball hs₀ hh ht₁_pos ht₁₂.le ht₂₂' hε hqk_pos hqk_le
      hx_star
    dsimp only at hcac
    let RHS_k : ℝ := C_sub * ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
      ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q_seq k
    have hRHS_nn : 0 ≤ RHS_k :=
      mul_nonneg (mul_nonneg hC_sub.le (add_nonneg (inv_nonneg.mpr (sub_pos.mpr ht₂₂').le)
        (inv_nonneg.mpr (stableLikeScale_pos β α hstep_pos).le)))
        (setIntegral_nonneg measurableSet_Icc fun t ht' ↦
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
            Real.rpow_nonneg (by linarith [(hw_bounds_Q1 t (ht_in_1 t ht') x).1]) _)
    have hK_sub : Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r' ⊆ Ioi (0 : ℝ) ×ˢ D := fun q_pt hq_pt ↦
      ⟨ht₁_pos.trans_le hq_pt.1.1,
        hball (Metric.closedBall_subset_ball (hr'_le.trans_lt hR₀_lt_R) hq_pt.2)⟩
    have hf_cont : ContinuousOn (fun q_pt : ℝ × EuclideanSpace ℝ (Fin d) ↦
        w q_pt.1 q_pt.2 ^ (q_seq k / 2)) (Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r') :=
      (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
        continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hps_k := parabolic_sobolev_of_energy_bound hadm hC_PS hPS hR hr_pos hr_r'
      (mul_pos gp.hδ₀ hR) hr'_ge hr'_le hR₀_lt_R.le ht₁₂ gp.bPlus_pos hlen hRHS_nn
      (Real.rpow_nonneg hM_glob_pos.le (q_seq k / 2))
      (f := fun t x ↦ w t x ^ (q_seq k / 2))
      (fun t ht' x _ ↦ Real.rpow_nonneg
        (by linarith [(hw_bounds_Q1 t (ht_in_1 t ⟨ht'.1, ht'.2.trans ht₂₂'.le⟩) x).1]) _)
      (fun t ht' x _ ↦ Real.rpow_le_rpow
        (by linarith [(hw_bounds_Q1 t (ht_in_1 t ⟨ht'.1, ht'.2.trans ht₂₂'.le⟩) x).1])
        (hw_bounds_Q1 t (ht_in_1 t ⟨ht'.1, ht'.2.trans ht₂₂'.le⟩) x).2 (by positivity))
      hf_cont hcac.1 hcac.2.1
      (fun t ht' ↦ by
        have hE_nn : 0 ≤ ∫ s' in Icc t t₂,
            nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
              (fun x ↦ jphRadialCut x₀ r r' x * w s' x ^ (q_seq k / 2))
              (fun x ↦ jphRadialCut x₀ r r' x * w s' x ^ (q_seq k / 2)) :=
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦
            nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff _ _
        linarith [hcac.2.2 t ht'])
      (by
        have hsq_nn : 0 ≤ ∫ x in Metric.ball x₀ r',
            (jphRadialCut x₀ r r' x * w t₁ x ^ (q_seq k / 2)) ^ 2 :=
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
        linarith [hcac.2.2 t₁ ⟨le_rfl, ht₁₂.le⟩])
    have hR_ratio_eq : R₀ / (gp.δ * R) = gp.rHi / gp.δ := by
      dsimp only [R₀]; field_simp [hR.ne', gp.hδ₀.ne']
    rw [hR_ratio_eq] at hps_k
    have hK1_sub : Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r ⊆ Ioi (0 : ℝ) ×ˢ D := fun q_pt hq_pt ↦
      ⟨ht₁_pos.trans_le hq_pt.1.1,
        hball (Metric.closedBall_subset_ball (hrρ.trans hρR) hq_pt.2)⟩
    have hw_q1_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ w t x ^ q_seq (k + 1))
      ((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK1_sub).add
        continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity))).1
    have hK0_sub : Icc (gp.aMinus (σ k) * τ) t₂' ×ˢ Metric.closedBall x₀ ρ ⊆
        Ioi (0 : ℝ) ×ˢ D := fun q_pt hq_pt ↦
      ⟨(mul_pos (gp.aMinus_pos hσk_le1) hτ_pos).trans_le hq_pt.1.1,
        hball (Metric.closedBall_subset_ball hρR hq_pt.2)⟩
    have hw_qk_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ w t x ^ q_seq k)
      ((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK0_sub).add
        continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity))).1
    have hlhs_eq : I (k + 1) ^ q_seq (k + 1) = (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ t in Icc t₁ t₂, ∫ x in Metric.ball x₀ r,
          (w t x ^ (q_seq k / 2)) ^ (2 * (1 + γ)) := by
      dsimp only [I]
      rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
        (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R (σ (k + 1)))
          fun y hy ↦ Real.rpow_nonneg (hw_nn_Q hσ1_le1 y hy) _)),
        one_div_mul_cancel hqk1_pos.ne', Real.rpow_one]
      congr 1
      change ∫ y in Icc t₁ t₂ ×ˢ Metric.ball x₀ r, w y.1 y.2 ^ q_seq (k + 1) ∂(volume.prod volume)
        = _
      rw [MeasureTheory.setIntegral_prod _ hw_q1_int]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht' ↦
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      have hw_nn : 0 ≤ w t x := by
        linarith [(hw_bounds_Q1 t (ht_in_1 t ⟨ht'.1, ht'.2.trans ht₂₂'.le⟩) x).1]
      rw [← Real.rpow_mul hw_nn]
      congr 1; dsimp only [q_seq, θ]; rw [pow_succ]; ring
    have hdt_inv : (t₂' - t₂)⁻¹ ≤ (2 / gp.γt) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
      rw [ht₂₂'_eq]
      have h1 : ((gp.γt / 2) * δ * (1 / 2 : ℝ) ^ k * τ)⁻¹ =
          (2 / gp.γt) * (2 : ℝ) ^ k * δ⁻¹ * τ⁻¹ := by
        rw [one_div, inv_pow]; field_simp [gp.γt_pos.ne', hδ_pos.ne', hτ_pos.ne']
      rw [h1]
      have h24 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hδi := rpow_inv_delta_le_neg_two hδ_pos hδ_le1
      have h2g_nn : 0 ≤ 2 / gp.γt := div_nonneg zero_le_two gp.γt_pos.le
      calc (2 / gp.γt) * (2 : ℝ) ^ k * δ⁻¹ * τ⁻¹ = (2 / gp.γt) * ((2 : ℝ) ^ k * δ⁻¹) * τ⁻¹ := by
            ring
        _ ≤ (2 / gp.γt) * ((4 : ℝ) ^ k * δ ^ (-2 : ℝ)) * τ⁻¹ := by gcongr
        _ = (2 / gp.γt) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by ring
    have hΦ_inv : (stableLikeScale β α ((ρ - r) / 2))⁻¹ ≤
        (8 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
      have h1 := inv_stableLikeScale_le_of_le β hα₀ hα₂ hstep_pos hstep_le_R
      have hratio : R / ((ρ - r) / 2) = (8 / (1 - gp.δ)) * (2 : ℝ) ^ k * δ⁻¹ := by
        rw [hstep_eq, one_div, inv_pow]; field_simp [hR.ne', hδ_pos.ne', h1mδ.ne']
      rw [hratio] at h1
      have hsq : ((8 / (1 - gp.δ)) * (2 : ℝ) ^ k * δ⁻¹) ^ 2 =
          (8 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hδ_pos.le, Real.rpow_two, show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← pow_mul, mul_comm 2 k, pow_mul, mul_pow, mul_pow, inv_pow]
      rwa [hsq] at h1
    have hint_le : ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q_seq k ≤
        ∫ y in Q (σ k), w y.1 y.2 ^ q_seq k ∂(volume.prod volume) := by
      have hsub : Icc t₁ t₂' ×ˢ Metric.ball x₀ ρ ⊆ Q (σ k) :=
        Set.prod_mono
          (Icc_subset_Icc_left (mul_le_mul_of_nonneg_right (gp.aMinus_antitone hσ_lt.le) hτ_pos.le))
          Subset.rfl
      rw [← MeasureTheory.setIntegral_prod _ (hw_qk_int.mono_set hsub)]
      refine setIntegral_mono_set hw_qk_int ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem (harnackCylinderMinus_measurableSet gp β α x₀ R (σ k))]
        with y hy
      exact Real.rpow_nonneg (hw_nn_Q hσk_le1 y hy) _
    have hIk_pow : (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ y in Q (σ k), w y.1 y.2 ^ q_seq k ∂(volume.prod volume) = I k ^ q_seq k := by
      dsimp only [I]
      rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
        (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R (σ k))
          fun y hy ↦ Real.rpow_nonneg (hw_nn_Q hσk_le1 y hy) _)),
        one_div_mul_cancel hqk_pos.ne', Real.rpow_one]
    have hRHS_ub : (volume.real (Metric.ball x₀ R₀))⁻¹ * RHS_k ≤
        C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k := by
      have hcoeff : C_sub * ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) ≤
          C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
        dsimp only [C_1]
        have hsum : (t₂' - t₂)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹ ≤
            (2 / gp.γt + (8 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
          linarith [show (2 / gp.γt + (8 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ =
            (2 / gp.γt) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ +
              (8 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ by ring]
        calc C_sub * ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹)
            ≤ C_sub * ((2 / gp.γt + (8 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹) :=
              mul_le_mul_of_nonneg_left hsum hC_sub.le
          _ = C_sub * (2 / gp.γt + (8 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
              ring
      have hI_nn_in : 0 ≤ ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q_seq k :=
        setIntegral_nonneg measurableSet_Icc fun t ht' ↦
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
            Real.rpow_nonneg (by linarith [(hw_bounds_Q1 t (ht_in_1 t ht') x).1]) _
      calc (volume.real (Metric.ball x₀ R₀))⁻¹ * RHS_k
          ≤ (volume.real (Metric.ball x₀ R₀))⁻¹ *
              ((C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹) *
                ∫ y in Q (σ k), w y.1 y.2 ^ q_seq k ∂(volume.prod volume)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcoeff hint_le hI_nn_in (by positivity))
              (inv_nonneg.mpr hvol_R₀_pos.le)
        _ = C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) *
              ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
                ∫ y in Q (σ k), w y.1 y.2 ^ q_seq k ∂(volume.prod volume)) := by
            rw [mul_inv]; ring
        _ = C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k := by rw [hIk_pow]
    have hpow_step : I (k + 1) ^ (q * θ ^ (k + 1)) ≤
        C_step * δ ^ (-2 * θ) * ((4 : ℝ) ^ θ) ^ k * I k ^ (q * θ ^ (k + 1)) := by
      have h1 : I (k + 1) ^ q_seq (k + 1) ≤
          (1 + gp.bPlus) * C_PS *
            ((gp.rHi / gp.δ) ^ d * (C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k)) ^ θ := by
        rw [hlhs_eq]
        exact hps_k.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (pow_nonneg (div_nonneg gp.rHi_pos.le gp.hδ₀.le) d)
            (mul_nonneg (inv_nonneg.mpr hvol_R₀_pos.le) hRHS_nn))
            (mul_le_mul_of_nonneg_left hRHS_ub (pow_nonneg (div_nonneg gp.rHi_pos.le gp.hδ₀.le) d))
            hθ_pos.le) (mul_nonneg (by linarith [gp.bPlus_pos]) hC_PS.le))
      have h4k : ((4 : ℝ) ^ k) ^ θ = ((4 : ℝ) ^ θ) ^ k := by
        rw [← Real.rpow_natCast 4 k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) θ,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hδt : (δ ^ (-2 : ℝ)) ^ θ = δ ^ (-2 * θ) := by rw [← Real.rpow_mul hδ_pos.le]
      have hIkt : (I k ^ q_seq k) ^ θ = I k ^ (q * θ ^ (k + 1)) := by
        rw [← Real.rpow_mul (hI_nn k)]; congr 1; dsimp only [q_seq]; rw [pow_succ]; ring
      have hexp : (1 + gp.bPlus) * C_PS *
            ((gp.rHi / gp.δ) ^ d * (C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k)) ^ θ =
          ((1 + gp.bPlus) * C_PS * ((gp.rHi / gp.δ) ^ d * C_1) ^ θ) * δ ^ (-2 * θ) *
            ((4 : ℝ) ^ θ) ^ k * I k ^ (q * θ ^ (k + 1)) := by
        have h1_nn : 0 ≤ (gp.rHi / gp.δ) ^ d * C_1 :=
          mul_nonneg (pow_nonneg (div_nonneg gp.rHi_pos.le gp.hδ₀.le) d) hC_1_pos.le
        have h2_nn : 0 ≤ (4 : ℝ) ^ k := pow_nonneg (by norm_num) k
        have h3_nn : 0 ≤ δ ^ (-2 : ℝ) := Real.rpow_nonneg hδ_pos.le _
        have hr : (gp.rHi / gp.δ) ^ d * (C_1 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k) =
            ((gp.rHi / gp.δ) ^ d * C_1) * ((4 : ℝ) ^ k * δ ^ (-2 : ℝ)) * I k ^ q_seq k := by ring
        rw [hr, Real.mul_rpow (mul_nonneg h1_nn (mul_nonneg h2_nn h3_nn))
            (Real.rpow_nonneg (hI_nn k) _),
          Real.mul_rpow h1_nn (mul_nonneg h2_nn h3_nn),
          Real.mul_rpow h2_nn h3_nn, h4k, hδt, hIkt]; ring
      rw [hexp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
        (Real.rpow_nonneg (hI_nn k) _))
    exact rpow_step_from_theta (hI_nn (k + 1)) (hI_nn k) hC_step_ge1 (by norm_num) hδ_pos hq0
      hθ_gt1 hpow_step
  let J : ℕ → ℝ := fun k ↦ if k ≤ m then I k else I m
  have hJ_nn : ∀ k, 0 ≤ J k := fun k ↦ by
    dsimp only [J]; split_ifs <;> exact hI_nn _
  have hCδ_ge1 : 1 ≤ C_0 * δ ^ (-2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hC_0_ge1 (one_le_delta_rpow_neg_two hδ_pos hδ_le1)
  have hJ_step : ∀ k, J (k + 1) ≤ (C_0 * δ ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (1 / (q * θ ^ k)) * J k :=
    fun k ↦ by
      by_cases hk : k < m
      · have hk1 : k + 1 ≤ m := hk
        have hk0 : k ≤ m := hk.le
        simp only [J, hk1, hk0, ↓reduceIte]
        exact hI_step k hk
      · have hnot : ¬ k + 1 ≤ m := by omega
        have hJk : J k = I m := by
          dsimp only [J]; split_ifs with h
          · have : k = m := by omega
            rw [this]
          · rfl
        rw [hJk]
        simp only [J, hnot, ↓reduceIte]
        have hfac : 1 ≤ (C_0 * δ ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (1 / (q * θ ^ k)) :=
          Real.one_le_rpow
            (one_le_mul_of_one_le_of_one_le hCδ_ge1 (one_le_pow₀ (by norm_num)))
            (one_div_nonneg.mpr (mul_pos hq0 (pow_pos hθ_pos k)).le)
        exact le_mul_of_one_le_left (hI_nn m) hfac
  have hmoser := moser_iteration_product_bound hCδ_ge1 (by norm_num : (1 : ℝ) ≤ 4) hq0 hθ_gt1
    hJ_nn hJ_step m
  simp only [J, le_rfl, Nat.zero_le, ↓reduceIte] at hmoser
  have hI0_le : I 0 ≤ C_hi ^ (1 / q) * (((volume.prod volume).real (Q s'))⁻¹ *
      ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)) ^ (1 / q) := by
    have hσ0 : σ 0 = s' := by dsimp only [σ, s_mid, δ]; ring
    have hq0_eq : q_seq 0 = q := by dsimp only [q_seq]; ring
    dsimp only [I]; rw [hσ0, hq0_eq]
    have hQs'_pos : 0 < (volume.prod volume).real (Q s') :=
      harnackCylinderMinus_measureReal_pos gp β α x₀ hR hs'_ge
    have hQs'_le : (volume.prod volume).real (Q s') ≤
        C_hi * (τ * volume.real (Metric.ball x₀ R₀)) :=
      (harnackCylinderMinus_measureReal_le gp β α x₀ hR hs'_ge hs').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hτ_pos hvol_R₀_pos).le)
    have hinv_V : (τ * volume.real (Metric.ball x₀ R₀))⁻¹ ≤
        C_hi * ((volume.prod volume).real (Q s'))⁻¹ := by
      have hVpos : 0 < τ * volume.real (Metric.ball x₀ R₀) := mul_pos hτ_pos hvol_R₀_pos
      rw [inv_le_iff_one_le_mul₀ hVpos]
      have h1 := mul_le_mul_of_nonneg_right hQs'_le (inv_nonneg.mpr hQs'_pos.le)
      rw [mul_inv_cancel₀ hQs'_pos.ne'] at h1
      linarith [show C_hi * ((volume.prod volume).real (Q s'))⁻¹ *
        (τ * volume.real (Metric.ball x₀ R₀)) =
        C_hi * (τ * volume.real (Metric.ball x₀ R₀)) *
          ((volume.prod volume).real (Q s'))⁻¹ by ring]
    have hint_nn : 0 ≤ ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume) :=
      setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R s') fun y hy ↦
        Real.rpow_nonneg (hw_nn_Q hs' y hy) _
    rw [← Real.mul_rpow (by linarith) (mul_nonneg (inv_nonneg.mpr hQs'_pos.le) hint_nn)]
    refine Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le) hint_nn) ?_
      (one_div_nonneg.mpr hq0.le)
    calc (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
          ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)
        ≤ (C_hi * ((volume.prod volume).real (Q s'))⁻¹) *
          ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_right hinv_V hint_nn
      _ = C_hi * (((volume.prod volume).real (Q s'))⁻¹ *
          ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)) := by ring
  have havg_sqrt_sq : (((volume.prod volume).real (Q s_mid))⁻¹ *
      ∫ y in Q s_mid, Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2 ≤
      C_lo ^ (1 / q) * I m := by
    have hQm_pos : 0 < (volume.prod volume).real (Q s_mid) :=
      harnackCylinderMinus_measureReal_pos gp β α x₀ hR hmid_ge
    have hKmid_sub : Icc (gp.aMinus s_mid * τ) (gp.bMinus s_mid * τ) ×ˢ
        Metric.closedBall x₀ (gp.rad s_mid * R) ⊆ Ioi (0 : ℝ) ×ˢ D := fun y hy ↦
      ⟨(mul_pos (gp.aMinus_pos hmid_le1) hτ_pos).trans_le hy.1.1,
        hball (Metric.closedBall_subset_ball
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right (gp.rad_lt_one hmid_le1) hR)
          hy.2)⟩
    have hw_cont_mid : ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ w y.1 y.2)
        (Icc (gp.aMinus s_mid * τ) (gp.bMinus s_mid * τ) ×ˢ
          Metric.closedBall x₀ (gp.rad s_mid * R)) :=
      ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hKmid_sub).add
        continuousOn_const
    have hsqrt_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ Real.sqrt (w t x))
      (Real.continuous_sqrt.comp_continuousOn hw_cont_mid)).1
    have hsqrt_p_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ Real.sqrt (w t x) ^ (2 * q_seq m))
      ((Real.continuous_sqrt.comp_continuousOn hw_cont_mid).rpow_const fun _ _ ↦
        Or.inr (by positivity : 0 ≤ 2 * q_seq m))).1
    have hjensen := avg_rpow_le_rpow_avg
      (harnackCylinderMinus_measurableSet gp β α x₀ R s_mid) hQm_pos
      (harnackCylinderMinus_measure_lt_top gp β α x₀ R s_mid).ne
      (by dsimp only [q_seq]; linarith : (1 : ℝ) ≤ 2 * q_seq m)
      (fun _ _ ↦ Real.sqrt_nonneg _) hsqrt_int hsqrt_p_int
    have hqm_pos : 0 < q_seq m := mul_pos hq0 (pow_pos hθ_pos m)
    have hpow2 := pow_le_pow_left₀
      (mul_nonneg (inv_nonneg.mpr hQm_pos.le)
        (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R s_mid)
          fun _ _ ↦ Real.sqrt_nonneg _)) hjensen 2
    have hrhs_sq : ((((volume.prod volume).real (Q s_mid))⁻¹ *
        ∫ y in Q s_mid, Real.sqrt (w y.1 y.2) ^ (2 * q_seq m) ∂(volume.prod volume)) ^
          (1 / (2 * q_seq m))) ^ 2 =
        (((volume.prod volume).real (Q s_mid))⁻¹ *
          ∫ y in Q s_mid, w y.1 y.2 ^ q_seq m ∂(volume.prod volume)) ^ (1 / q_seq m) := by
      have hcongr : ∫ y in Q s_mid, Real.sqrt (w y.1 y.2) ^ (2 * q_seq m) ∂(volume.prod volume) =
          ∫ y in Q s_mid, w y.1 y.2 ^ q_seq m ∂(volume.prod volume) :=
        setIntegral_congr_fun (harnackCylinderMinus_measurableSet gp β α x₀ R s_mid)
          fun y hy ↦ by
            have hwnn : 0 ≤ w y.1 y.2 := hw_nn_Q hmid_le1 y hy
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hwnn]; congr 1; ring
      rw [hcongr, ← Real.rpow_natCast _ 2, ← Real.rpow_mul
        (mul_nonneg (inv_nonneg.mpr hQm_pos.le)
          (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R s_mid)
            fun y hy ↦ Real.rpow_nonneg (hw_nn_Q hmid_le1 y hy) _))]
      congr 1; push_cast; field_simp [hqm_pos.ne']
    rw [hrhs_sq] at hpow2
    have hσm_gt : s_mid < σ m := hσ_gt_mid m
    have hσm_le1 : σ m ≤ 1 := hσ_le1 m
    have hKσm_sub : Icc (gp.aMinus (σ m) * τ) (gp.bMinus (σ m) * τ) ×ˢ
        Metric.closedBall x₀ (gp.rad (σ m) * R) ⊆ Ioi (0 : ℝ) ×ˢ D := fun y hy ↦
      ⟨(mul_pos (gp.aMinus_pos hσm_le1) hτ_pos).trans_le hy.1.1,
        hball (Metric.closedBall_subset_ball
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right (gp.rad_lt_one hσm_le1) hR)
          hy.2)⟩
    have hw_qm_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ w t x ^ q_seq m)
      ((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hKσm_sub).add
        continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity : 0 ≤ q_seq m))).1
    have hvol_mid : ((volume.prod volume).real (Q s_mid))⁻¹ ≤
        C_lo * (τ * volume.real (Metric.ball x₀ R₀))⁻¹ := by
      have hge := harnackCylinderMinus_measureReal_ge gp β α x₀ hR hmid_ge
      have hinv := inv_anti₀ (mul_pos (gp.cVolLo_pos d) (mul_pos hτ_pos hvol_R₀_pos)) hge
      rw [mul_inv] at hinv
      exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le))
    have hint_mid_le : ∫ y in Q s_mid, w y.1 y.2 ^ q_seq m ∂(volume.prod volume) ≤
        ∫ y in Q (σ m), w y.1 y.2 ^ q_seq m ∂(volume.prod volume) := by
      refine setIntegral_mono_set hw_qm_int ?_
        (harnackCylinderMinus_mono gp β α x₀ hR hσm_gt.le).eventuallySubset
      filter_upwards [ae_restrict_mem (harnackCylinderMinus_measurableSet gp β α x₀ R (σ m))]
        with y hy
      exact Real.rpow_nonneg (hw_nn_Q hσm_le1 y hy) _
    have hcomp : (((volume.prod volume).real (Q s_mid))⁻¹ *
        ∫ y in Q s_mid, w y.1 y.2 ^ q_seq m ∂(volume.prod volume)) ^ (1 / q_seq m) ≤
        C_lo ^ (1 / q_seq m) * I m := by
      have hmul_le : ((volume.prod volume).real (Q s_mid))⁻¹ *
            ∫ y in Q s_mid, w y.1 y.2 ^ q_seq m ∂(volume.prod volume) ≤
          C_lo * ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
            ∫ y in Q (σ m), w y.1 y.2 ^ q_seq m ∂(volume.prod volume)) := by
        have := mul_le_mul hvol_mid hint_mid_le
          (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R s_mid)
            fun y hy ↦ Real.rpow_nonneg (hw_nn_Q hmid_le1 y hy) _) (by positivity)
        linarith [show C_lo * (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
          ∫ y in Q (σ m), w y.1 y.2 ^ q_seq m ∂(volume.prod volume) =
          C_lo * ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
            ∫ y in Q (σ m), w y.1 y.2 ^ q_seq m ∂(volume.prod volume)) by ring]
      refine (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hQm_pos.le)
        (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R s_mid)
          fun y hy ↦ Real.rpow_nonneg (hw_nn_Q hmid_le1 y hy) _))
        hmul_le (one_div_nonneg.mpr hqm_pos.le)).trans_eq ?_
      rw [Real.mul_rpow (by linarith) (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
        (setIntegral_nonneg (harnackCylinderMinus_measurableSet gp β α x₀ R (σ m))
          fun y hy ↦ Real.rpow_nonneg (hw_nn_Q hσm_le1 y hy) _))]
    have hq_le_qm : q ≤ q_seq m := by
      dsimp only [q_seq]
      exact le_mul_of_one_le_right hq0.le (one_le_pow₀ hθ_gt1.le)
    have h2_exp : C_lo ^ (1 / q_seq m) ≤ C_lo ^ (1 / q) :=
      Real.rpow_le_rpow_of_exponent_le hC_lo_ge1 (one_div_le_one_div_of_le hq0 hq_le_qm)
    exact (hpow2.trans hcomp).trans (mul_le_mul_of_nonneg_right h2_exp (hI_nn m))
  intro z hz
  have hhalf := hDG_half hD hR hball hs₀ hh hε hx_star hs hs_lt_mid hmid_le1 z hz
  have hhalf_fac : (C_half / (s_mid - s) ^ κ_half) ^ 2 ≤
      ((2 : ℝ) ^ κ_half * C_half / δ ^ κ_half) ^ (1 / q) := by
    have hsm : s_mid - s = δ / 2 := by dsimp only [s_mid, δ]; ring
    rw [hsm, Real.div_rpow hδ_pos.le zero_le_two κ_half, div_div_eq_mul_div, mul_comm C_half]
    have hge1 : 1 ≤ (2 : ℝ) ^ κ_half * C_half / δ ^ κ_half := by
      rw [one_le_div (Real.rpow_pos_of_pos hδ_pos _)]
      have h1 : δ ^ κ_half ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 hκ_half.le
      have h2 : 1 ≤ (2 : ℝ) ^ κ_half * C_half :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two hκ_half.le) hC_half
      linarith
    have h2_le_iq : (2 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le hge1 (by push_cast; exact h2_le_iq)
  have hcomb_const : ((2 : ℝ) ^ κ_half * C_half / δ ^ κ_half) ^ (1 / q) *
      (C_lo ^ (1 / q) *
        (((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * (4 : ℝ) ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) *
          C_hi ^ (1 / q))) = (C_B / δ ^ κ_B) ^ (1 / q) := by
    rw [← Real.mul_rpow (by positivity) (by linarith),
      ← Real.mul_rpow (by linarith) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow hC_0_pos.le (Real.rpow_nonneg hδ_pos.le _),
      ← Real.rpow_mul hδ_pos.le, show (-2 : ℝ) * (θ / (θ - 1)) = -(2 * θ / (θ - 1)) by ring,
      Real.rpow_neg hδ_pos.le, div_eq_mul_inv ((2 : ℝ) ^ κ_half * C_half), div_eq_mul_inv C_B,
      show κ_B = κ_half + 2 * θ / (θ - 1) from rfl, Real.rpow_add hδ_pos, mul_inv]
    dsimp only [C_B]; ring
  calc w z.1 z.2
      ≤ (C_half / (s_mid - s) ^ κ_half) ^ 2 *
          (((volume.prod volume).real (Q s_mid))⁻¹ *
            ∫ y in Q s_mid, Real.sqrt (w y.1 y.2) ∂(volume.prod volume)) ^ 2 := hhalf
    _ ≤ ((2 : ℝ) ^ κ_half * C_half / δ ^ κ_half) ^ (1 / q) * (C_lo ^ (1 / q) * I m) :=
        mul_le_mul hhalf_fac havg_sqrt_sq (sq_nonneg _) (by positivity)
    _ ≤ ((2 : ℝ) ^ κ_half * C_half / δ ^ κ_half) ^ (1 / q) *
          (C_lo ^ (1 / q) *
            (((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * (4 : ℝ) ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) *
              (C_hi ^ (1 / q) * (((volume.prod volume).real (Q s'))⁻¹ *
                ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)) ^ (1 / q)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hmoser.trans (mul_le_mul_of_nonneg_left hI0_le (by positivity))) (by positivity))
          (by positivity)
    _ = ((2 : ℝ) ^ κ_half * C_half / δ ^ κ_half) ^ (1 / q) *
          (C_lo ^ (1 / q) *
            (((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * (4 : ℝ) ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) *
              C_hi ^ (1 / q))) *
          (((volume.prod volume).real (Q s'))⁻¹ *
            ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)) ^ (1 / q) := by ring
    _ = (C_B / δ ^ κ_B) ^ (1 / q) *
          (((volume.prod volume).real (Q s'))⁻¹ *
            ∫ y in Q s', w y.1 y.2 ^ q ∂(volume.prod volume)) ^ (1 / q) := by rw [hcomb_const]

end BackwardMoser

/-! ### 3. Forward Negative-Power Moser Iteration ($L^q \to L^\infty$ on $Q_+$) -/

section ForwardMoser

/-- **Forward negative-power Moser $L^q \to L^\infty$ estimate**: for $q \in (0, 1]$ and
$1/2 \le s < s' \le 1$,
$$\sup_{Q_+(s)} (u_h + \varepsilon)^{-1} \le \left(\frac{C_F}{(s' - s)^{\kappa_F}}\right)^{1/q}
\left(\fint_{Q_+(s')} (u_h + \varepsilon)^{-q}\right)^{1/q}.$$ -/
theorem steklov_inv_sup_le_lq_forward {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams) :
    ∃ C_F ≥ (1 : ℝ), ∃ κ_F > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ},
          0 < R → Metric.ball x₀ R ⊆ D → 0 ≤ s₀ → 0 < h → 0 < ε →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          ∀ {s s' : ℝ}, (1 / 2 : ℝ) ≤ s → s < s' → s' ≤ 1 →
          ∀ {q : ℝ}, 0 < q → q ≤ 1 →
          let Q := harnackCylinderPlus gp β α x₀ R
          let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            steklovHeatKernel pD D s₀ x_star h t x + ε
          ∀ z ∈ Q s,
            (w z.1 z.2)⁻¹ ≤ (C_F / (s' - s) ^ κ_F) ^ (1 / q) *
              (((volume.prod volume).real (Q s'))⁻¹ *
                ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)) ^ (1 / q) := by
  have hadm := hsys.admissible
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have h1mδ : 0 < 1 - gp.δ := sub_pos.mpr gp.hδ₁
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    have := hadm.nontrivial_space; subst h0
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  obtain ⟨C_neg, hC_neg, hNeg⟩ := caccioppoli_neg_power_forward hsys
  obtain ⟨C_PS, hC_PS, hPS⟩ := exists_parabolic_sobolev hadm
  let γ : ℝ := (α / 2) / (d : ℝ)
  have hγ_pos : 0 < γ := div_pos (half_pos hα₀) (by linarith)
  let θ : ℝ := 1 + γ
  have hθ_gt1 : 1 < θ := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt1
  let B_F : ℝ := 4 * θ
  have hB_F_ge1 : 1 ≤ B_F := by dsimp only [B_F]; linarith
  let C_2 : ℝ := 2 * C_neg * (gp.γt⁻¹ + (4 / (1 - gp.δ)) ^ 2)
  have hC_2_pos : 0 < C_2 := mul_pos (mul_pos zero_lt_two hC_neg)
    (add_pos (inv_pos.mpr gp.γt_pos) (sq_pos_of_pos (div_pos (by norm_num) h1mδ)))
  let C_step : ℝ := max 1 ((1 + gp.bPlus) * C_PS * ((gp.rHi / gp.δ) ^ d * C_2) ^ θ)
  have hC_step_ge1 : 1 ≤ C_step := le_max_left _ _
  have hC_step_pos : 0 < C_step := zero_lt_one.trans_le hC_step_ge1
  let C_0 : ℝ := C_step ^ (1 / θ)
  have hC_0_ge1 : 1 ≤ C_0 := Real.one_le_rpow hC_step_ge1 (one_div_nonneg.mpr hθ_pos.le)
  have hC_0_pos : 0 < C_0 := zero_lt_one.trans_le hC_0_ge1
  let C_hi : ℝ := max 1 gp.bPlus
  have hC_hi_ge1 : 1 ≤ C_hi := le_max_left _ _
  let C_F : ℝ := C_hi * C_0 ^ (θ / (θ - 1)) * B_F ^ (θ / (θ - 1) ^ 2)
  let κ_F : ℝ := 2 * θ / (θ - 1)
  have hC_F_ge1 : 1 ≤ C_F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC_hi_ge1
      (Real.one_le_rpow hC_0_ge1 (div_nonneg hθ_pos.le (sub_pos.mpr hθ_gt1).le)))
    (Real.one_le_rpow hB_F_ge1 (div_nonneg hθ_pos.le (sq_nonneg _)))
  have hκ_F_pos : 0 < κ_F := div_pos (by positivity) (sub_pos.mpr hθ_gt1)
  refine ⟨C_F, hC_F_ge1, κ_F, hκ_F_pos,
    fun {D} hD {x₀} {R s₀ h ε} hR hball hs₀ hh hε {x_star} hx_star
      {s s'} hs hss' hs' {q} hq0 hq1 ↦ ?_⟩
  dsimp only
  let Q := harnackCylinderPlus gp β α x₀ R
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let τ : ℝ := stableLikeScale β α R
  let R₀ : ℝ := gp.rHi * R
  let δ : ℝ := s' - s
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hR₀_pos : 0 < R₀ := mul_pos gp.rHi_pos hR
  have hR₀_lt_R : R₀ < R := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right gp.rHi_lt_one hR
  have hδ_pos : 0 < δ := sub_pos.mpr hss'
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hs'_ge : (1 / 2 : ℝ) ≤ s' := hs.trans hss'.le
  have hvol_R₀_pos : 0 < volume.real (Metric.ball x₀ R₀) := by
    rw [volume_real_ball_eq d x₀ hR₀_pos]
    exact mul_pos (pow_pos hR₀_pos d) (volume_real_unitBall_pos d)
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hw_ge_ε : ∀ t > (0 : ℝ), ∀ x, ε ≤ w t x := fun t ht x ↦ by
    dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht x_star x]
  have hy_pos_Q : ∀ {u : ℝ}, u ≤ 1 → ∀ y ∈ Q u, 0 < y.1 := fun hu1 y hy ↦
    (mul_pos (gp.aPlus_pos hu1) hτ_pos).trans_le hy.1.1
  let σ : ℕ → ℝ := fun k ↦ s + δ * (1 / 2 : ℝ) ^ k
  have hσ_le1 : ∀ k, σ k ≤ 1 := fun k ↦ by
    have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul : δ * (1 / 2 : ℝ) ^ k ≤ δ := mul_le_of_le_one_right hδ_pos.le hle1
    dsimp only [σ, δ]; linarith
  have hσ_gt_s : ∀ k, s < σ k := fun k ↦ by
    dsimp only [σ]; linarith [mul_pos hδ_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)]
  let q_seq : ℕ → ℝ := fun k ↦ q * θ ^ k
  let I : ℕ → ℝ := fun k ↦ ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
    ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume)) ^ (1 / q_seq k)
  have hI_nn : ∀ k, 0 ≤ I k := fun k ↦ Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
      (setIntegral_nonneg (harnackCylinderPlus_measurableSet gp β α x₀ R (σ k)) fun y hy ↦
        Real.rpow_nonneg (inv_nonneg.mpr (by linarith [hw_ge_ε y.1 (hy_pos_Q (hσ_le1 k) y hy) y.2]))
          _)) _
  have hI_step : ∀ k,
      I (k + 1) ≤ (C_0 * δ ^ (-2 : ℝ) * B_F ^ k) ^ (1 / (q * θ ^ k)) * I k := fun k ↦ by
    have hqk_pos : 0 < q_seq k := mul_pos hq0 (pow_pos hθ_pos k)
    have hqk1_pos : 0 < q_seq (k + 1) := mul_pos hq0 (pow_pos hθ_pos (k + 1))
    let p_k : ℝ := q_seq k / 2
    have hpk_pos : 0 < p_k := half_pos hqk_pos
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hσ_step : σ k - σ (k + 1) = (δ / 2) * (1 / 2 : ℝ) ^ k := by
      dsimp only [σ]; rw [pow_succ]; ring
    have hσ_lt : σ (k + 1) < σ k := by linarith [mul_pos (half_pos hδ_pos) hpow_pos]
    have hσ1_ge : (1 / 2 : ℝ) ≤ σ (k + 1) := hs.trans (hσ_gt_s (k + 1)).le
    have hσk_le1 : σ k ≤ 1 := hσ_le1 k
    have hσ1_le1 : σ (k + 1) ≤ 1 := hσ_le1 (k + 1)
    let t₀ : ℝ := gp.aPlus (σ k) * τ
    let t₁ : ℝ := gp.aPlus (σ (k + 1)) * τ
    let t₂ : ℝ := gp.bPlus * τ
    let r : ℝ := gp.rad (σ (k + 1)) * R
    let ρ : ℝ := gp.rad (σ k) * R
    let r' : ℝ := (r + ρ) / 2
    have ht₀_pos : 0 < t₀ := mul_pos (gp.aPlus_pos hσk_le1) hτ_pos
    have ht₀₁_eq : t₁ - t₀ = gp.γt * δ * (1 / 2 : ℝ) ^ k * τ := by
      dsimp only [t₁, t₀]
      rw [show gp.aPlus (σ (k + 1)) * τ - gp.aPlus (σ k) * τ =
        (gp.aPlus (σ (k + 1)) - gp.aPlus (σ k)) * τ by ring, gp.aPlus_sub, hσ_step]; ring
    have ht₀₁ : t₀ < t₁ := by
      have : 0 < t₁ - t₀ := by
        rw [ht₀₁_eq]
        exact mul_pos (mul_pos (mul_pos gp.γt_pos hδ_pos) hpow_pos) hτ_pos
      linarith
    have ht₁₂ : t₁ < t₂ := by
      have h1 : 0 < (gp.bPlus - gp.aPlus (σ (k + 1))) * τ :=
        mul_pos (lt_of_lt_of_le (mul_pos zero_lt_two gp.γt_pos)
          (gp.bPlus_sub_aPlus_ge hσ1_ge)) hτ_pos
      dsimp only [t₁, t₂]; linarith [show (gp.bPlus - gp.aPlus (σ (k + 1))) * τ =
        gp.bPlus * τ - gp.aPlus (σ (k + 1)) * τ by ring]
    have hlen : t₂ - t₁ ≤ gp.bPlus * τ := by
      have h1 := mul_le_mul_of_nonneg_right (gp.bPlus_sub_aPlus_le hσ1_le1) hτ_pos.le
      dsimp only [t₁, t₂]
      linarith [show (gp.bPlus - gp.aPlus (σ (k + 1))) * τ =
        gp.bPlus * τ - gp.aPlus (σ (k + 1)) * τ by ring]
    have hr_pos : 0 < r := mul_pos (gp.rad_pos hσ1_ge) hR
    have hrρ : r < ρ := mul_lt_mul_of_pos_right (gp.rad_strictMono hσ_lt) hR
    have hρ_le_R₀ : ρ ≤ R₀ := mul_le_mul_of_nonneg_right (gp.rad_le_rHi hσk_le1) hR.le
    have hρR : ρ < R := hρ_le_R₀.trans_lt hR₀_lt_R
    have hr_r' : r < r' := by dsimp only [r']; linarith
    have hr'_ge : gp.δ * R ≤ r' := by
      have h1 : gp.δ * R ≤ r := mul_le_mul_of_nonneg_right (gp.rad_ge_δ hσ1_ge) hR.le
      linarith
    have hr'_le : r' ≤ R₀ := by dsimp only [r']; linarith
    have hstep_eq : (ρ - r) / 2 = ((1 - gp.δ) / 4) * δ * (1 / 2 : ℝ) ^ k * R := by
      dsimp only [ρ, r]
      rw [show gp.rad (σ k) * R - gp.rad (σ (k + 1)) * R =
        (gp.rad (σ k) - gp.rad (σ (k + 1))) * R by ring, gp.rad_sub, hσ_step]; ring
    have hstep_pos : 0 < (ρ - r) / 2 := by rw [hstep_eq]; positivity
    have hstep_le_R : (ρ - r) / 2 ≤ R := by
      rw [hstep_eq]
      have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1d : (1 - gp.δ) / 4 ≤ 1 := by linarith [gp.hδ₀]
      have h1 : ((1 - gp.δ) / 4) * δ * (1 / 2 : ℝ) ^ k ≤ 1 := by
        calc ((1 - gp.δ) / 4) * δ * (1 / 2 : ℝ) ^ k ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hR.le
    have hcac := hNeg hD hr_pos hrρ hρR hball hs₀ hh ht₀_pos ht₀₁ ht₁₂.le hε hpk_pos hx_star
    dsimp only at hcac
    let RHS_k : ℝ := C_neg * (1 + p_k) * ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
      ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * p_k)
    have hRHS_nn : 0 ≤ RHS_k :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_neg.le (by positivity))
        (add_nonneg (inv_nonneg.mpr (sub_pos.mpr ht₀₁).le)
          (inv_nonneg.mpr (stableLikeScale_pos β α hstep_pos).le)))
        (setIntegral_nonneg measurableSet_Icc fun t ht' ↦
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
            Real.rpow_nonneg (by linarith [hw_ge_ε t (ht₀_pos.trans_le ht'.1) x]) _)
    have hK_sub : Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r' ⊆ Ioi (0 : ℝ) ×ˢ D := fun q_pt hq_pt ↦
      ⟨(ht₀_pos.trans ht₀₁).trans_le hq_pt.1.1,
        hball (Metric.closedBall_subset_ball (hr'_le.trans_lt hR₀_lt_R) hq_pt.2)⟩
    have hf_cont : ContinuousOn (fun q_pt : ℝ × EuclideanSpace ℝ (Fin d) ↦
        w q_pt.1 q_pt.2 ^ (-p_k)) (Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r') :=
      (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
        continuousOn_const).rpow_const fun q_pt hq_pt ↦
          Or.inl (lt_of_lt_of_le hε
            (hw_ge_ε q_pt.1 ((ht₀_pos.trans ht₀₁).trans_le hq_pt.1.1) q_pt.2)).ne'
    have hps_k := parabolic_sobolev_of_energy_bound hadm hC_PS hPS hR hr_pos hr_r'
      (mul_pos gp.hδ₀ hR) hr'_ge hr'_le hR₀_lt_R.le ht₁₂ gp.bPlus_pos hlen hRHS_nn
      (Real.rpow_nonneg hε.le (-p_k)) (f := fun t x ↦ w t x ^ (-p_k))
      (fun t ht' x _ ↦ Real.rpow_nonneg
        (by linarith [hw_ge_ε t ((ht₀_pos.trans ht₀₁).trans_le ht'.1) x]) _)
      (fun t ht' x _ ↦ Real.rpow_le_rpow_of_nonpos hε
        (hw_ge_ε t ((ht₀_pos.trans ht₀₁).trans_le ht'.1) x) (by linarith))
      hf_cont hcac.1 hcac.2.1
      (fun t ht' ↦ by
        have hE_nn : 0 ≤ ∫ s' in Icc t₁ t,
            nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
              (fun x ↦ jphRadialCut x₀ r r' x * w s' x ^ (-p_k))
              (fun x ↦ jphRadialCut x₀ r r' x * w s' x ^ (-p_k)) :=
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦
            nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff _ _
        linarith [hcac.2.2 t ht'])
      (by
        have hsq_nn : 0 ≤ ∫ x in Metric.ball x₀ r',
            (jphRadialCut x₀ r r' x * w t₂ x ^ (-p_k)) ^ 2 :=
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
        linarith [hcac.2.2 t₂ ⟨ht₁₂.le, le_rfl⟩])
    have hR_ratio_eq : R₀ / (gp.δ * R) = gp.rHi / gp.δ := by
      dsimp only [R₀]; field_simp [hR.ne', gp.hδ₀.ne']
    rw [hR_ratio_eq] at hps_k
    have hK1_sub : Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r ⊆ Ioi (0 : ℝ) ×ˢ D := fun q_pt hq_pt ↦
      ⟨(ht₀_pos.trans ht₀₁).trans_le hq_pt.1.1,
        hball (Metric.closedBall_subset_ball (hrρ.trans hρR) hq_pt.2)⟩
    have hw_q1_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ (w t x)⁻¹ ^ q_seq (k + 1))
      (((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK1_sub).add
        continuousOn_const).inv₀ fun q_pt hq_pt ↦
          (by linarith [hw_ge_ε q_pt.1 ((ht₀_pos.trans ht₀₁).trans_le hq_pt.1.1) q_pt.2] :
            0 < w q_pt.1 q_pt.2).ne').rpow_const fun _ _ ↦ Or.inr (by positivity))).1
    have hK0_sub : Icc t₀ t₂ ×ˢ Metric.closedBall x₀ ρ ⊆ Ioi (0 : ℝ) ×ˢ D := fun q_pt hq_pt ↦
      ⟨ht₀_pos.trans_le hq_pt.1.1, hball (Metric.closedBall_subset_ball hρR hq_pt.2)⟩
    have hw_qk_int := (integrableOn_prod_and_iterated_of_continuousOn
      (f := fun t x ↦ (w t x)⁻¹ ^ q_seq k)
      (((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK0_sub).add
        continuousOn_const).inv₀ fun q_pt hq_pt ↦
          (by linarith [hw_ge_ε q_pt.1 (ht₀_pos.trans_le hq_pt.1.1) q_pt.2] :
            0 < w q_pt.1 q_pt.2).ne').rpow_const fun _ _ ↦ Or.inr (by positivity))).1
    have hlhs_eq : I (k + 1) ^ q_seq (k + 1) = (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ t in Icc t₁ t₂, ∫ x in Metric.ball x₀ r,
          (w t x ^ (-p_k)) ^ (2 * (1 + γ)) := by
      dsimp only [I]
      rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
        (setIntegral_nonneg (harnackCylinderPlus_measurableSet gp β α x₀ R (σ (k + 1)))
          fun y hy ↦ Real.rpow_nonneg
            (inv_nonneg.mpr (by linarith [hw_ge_ε y.1 (hy_pos_Q hσ1_le1 y hy) y.2])) _)),
        one_div_mul_cancel hqk1_pos.ne', Real.rpow_one]
      congr 1
      change ∫ y in Icc t₁ t₂ ×ˢ Metric.ball x₀ r,
        (w y.1 y.2)⁻¹ ^ q_seq (k + 1) ∂(volume.prod volume) = _
      rw [MeasureTheory.setIntegral_prod _ hw_q1_int]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht' ↦
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      have hw_pos : 0 < w t x :=
        lt_of_lt_of_le hε (hw_ge_ε t ((ht₀_pos.trans ht₀₁).trans_le ht'.1) x)
      rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, ← Real.rpow_mul hw_pos.le]
      congr 1; dsimp only [p_k, q_seq, θ]; rw [pow_succ]; ring
    have hdt_inv : (t₁ - t₀)⁻¹ ≤ gp.γt⁻¹ * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
      rw [ht₀₁_eq]
      have h1 : (gp.γt * δ * (1 / 2 : ℝ) ^ k * τ)⁻¹ = gp.γt⁻¹ * (2 : ℝ) ^ k * δ⁻¹ * τ⁻¹ := by
        rw [one_div, inv_pow]; field_simp [gp.γt_pos.ne', hδ_pos.ne', hτ_pos.ne']
      rw [h1]
      have h24 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hδi := rpow_inv_delta_le_neg_two hδ_pos hδ_le1
      have hgi_nn : 0 ≤ gp.γt⁻¹ := inv_nonneg.mpr gp.γt_pos.le
      calc gp.γt⁻¹ * (2 : ℝ) ^ k * δ⁻¹ * τ⁻¹ = gp.γt⁻¹ * ((2 : ℝ) ^ k * δ⁻¹) * τ⁻¹ := by ring
        _ ≤ gp.γt⁻¹ * ((4 : ℝ) ^ k * δ ^ (-2 : ℝ)) * τ⁻¹ := by gcongr
        _ = gp.γt⁻¹ * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by ring
    have hΦ_inv : (stableLikeScale β α ((ρ - r) / 2))⁻¹ ≤
        (4 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
      have h1 := inv_stableLikeScale_le_of_le β hα₀ hα₂ hstep_pos hstep_le_R
      have hratio : R / ((ρ - r) / 2) = (4 / (1 - gp.δ)) * (2 : ℝ) ^ k * δ⁻¹ := by
        rw [hstep_eq, one_div, inv_pow]; field_simp [hR.ne', hδ_pos.ne', h1mδ.ne']
      rw [hratio] at h1
      have hsq : ((4 / (1 - gp.δ)) * (2 : ℝ) ^ k * δ⁻¹) ^ 2 =
          (4 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hδ_pos.le, Real.rpow_two, ← inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← pow_mul, mul_comm 2 k, pow_mul]; ring
      rwa [hsq] at h1
    have hint_eq : ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * p_k) =
        ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) := by
      change _ = ∫ y in Icc t₀ t₂ ×ˢ Metric.ball x₀ ρ, (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume)
      rw [MeasureTheory.setIntegral_prod _ hw_qk_int]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht' ↦
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      have hw_pos : 0 < w t x := lt_of_lt_of_le hε (hw_ge_ε t (ht₀_pos.trans_le ht'.1) x)
      rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le]
      congr 1; dsimp only [p_k]; ring
    have hIk_pow : (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) = I k ^ q_seq k := by
      dsimp only [I]
      rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
        (setIntegral_nonneg (harnackCylinderPlus_measurableSet gp β α x₀ R (σ k)) fun y hy ↦
          Real.rpow_nonneg
            (inv_nonneg.mpr (by linarith [hw_ge_ε y.1 (hy_pos_Q hσk_le1 y hy) y.2])) _)),
        one_div_mul_cancel hqk_pos.ne', Real.rpow_one]
    have h1pk : 1 + p_k ≤ 2 * θ ^ k := by
      have hθk : (1 : ℝ) ≤ θ ^ k := one_le_pow₀ hθ_gt1.le
      have hpk_le : p_k ≤ θ ^ k := by
        have hq_mul : q * θ ^ k ≤ 1 * θ ^ k :=
          mul_le_mul_of_nonneg_right hq1 (pow_pos hθ_pos k).le
        dsimp only [p_k, q_seq]; linarith
      linarith
    have hRHS_ub : (volume.real (Metric.ball x₀ R₀))⁻¹ * RHS_k ≤
        C_2 * B_F ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k := by
      have hsum : (t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹ ≤
          (gp.γt⁻¹ + (4 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
        linarith [show (gp.γt⁻¹ + (4 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ =
          gp.γt⁻¹ * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ +
            (4 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹ by ring]
      have hcoeff : C_neg * (1 + p_k) * ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) ≤
          C_2 * B_F ^ k * δ ^ (-2 : ℝ) * τ⁻¹ := by
        dsimp only [C_2, B_F]
        calc C_neg * (1 + p_k) * ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹)
            ≤ C_neg * (2 * θ ^ k) *
                ((gp.γt⁻¹ + (4 / (1 - gp.δ)) ^ 2) * (4 : ℝ) ^ k * δ ^ (-2 : ℝ) * τ⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1pk hC_neg.le) hsum
                (add_nonneg (inv_nonneg.mpr (sub_pos.mpr ht₀₁).le)
                  (inv_nonneg.mpr (stableLikeScale_pos β α hstep_pos).le)) (by positivity)
          _ = 2 * C_neg * (gp.γt⁻¹ + (4 / (1 - gp.δ)) ^ 2) * ((4 : ℝ) ^ k * θ ^ k) *
                δ ^ (-2 : ℝ) * τ⁻¹ := by ring
          _ = 2 * C_neg * (gp.γt⁻¹ + (4 / (1 - gp.δ)) ^ 2) * (4 * θ) ^ k *
                δ ^ (-2 : ℝ) * τ⁻¹ := by rw [mul_pow]
      have hint_nn : 0 ≤ ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) :=
        setIntegral_nonneg (harnackCylinderPlus_measurableSet gp β α x₀ R (σ k)) fun y hy ↦
          Real.rpow_nonneg
            (inv_nonneg.mpr (by linarith [hw_ge_ε y.1 (hy_pos_Q hσk_le1 y hy) y.2])) _
      dsimp only [RHS_k]; rw [hint_eq]
      calc (volume.real (Metric.ball x₀ R₀))⁻¹ *
            (C_neg * (1 + p_k) * ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
              ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume))
          ≤ (volume.real (Metric.ball x₀ R₀))⁻¹ *
              (C_2 * B_F ^ k * δ ^ (-2 : ℝ) * τ⁻¹ *
                ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hint_nn)
              (inv_nonneg.mpr hvol_R₀_pos.le)
        _ = C_2 * B_F ^ k * δ ^ (-2 : ℝ) *
              ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
                ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume)) := by
            rw [mul_inv]; ring
        _ = C_2 * B_F ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k := by rw [hIk_pow]
    have hpow_step : I (k + 1) ^ (q * θ ^ (k + 1)) ≤
        C_step * δ ^ (-2 * θ) * (B_F ^ θ) ^ k * I k ^ (q * θ ^ (k + 1)) := by
      have h1 : I (k + 1) ^ q_seq (k + 1) ≤
          (1 + gp.bPlus) * C_PS *
            ((gp.rHi / gp.δ) ^ d * (C_2 * B_F ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k)) ^ θ := by
        rw [hlhs_eq]
        exact hps_k.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (pow_nonneg (div_nonneg gp.rHi_pos.le gp.hδ₀.le) d)
            (mul_nonneg (inv_nonneg.mpr hvol_R₀_pos.le) hRHS_nn))
            (mul_le_mul_of_nonneg_left hRHS_ub (pow_nonneg (div_nonneg gp.rHi_pos.le gp.hδ₀.le) d))
            hθ_pos.le) (mul_nonneg (by linarith [gp.bPlus_pos]) hC_PS.le))
      have hBk : (B_F ^ k) ^ θ = (B_F ^ θ) ^ k := by
        rw [← Real.rpow_natCast B_F k, ← Real.rpow_mul (by linarith), mul_comm (k : ℝ) θ,
          Real.rpow_mul (by linarith), Real.rpow_natCast]
      have hδt : (δ ^ (-2 : ℝ)) ^ θ = δ ^ (-2 * θ) := by rw [← Real.rpow_mul hδ_pos.le]
      have hIkt : (I k ^ q_seq k) ^ θ = I k ^ (q * θ ^ (k + 1)) := by
        rw [← Real.rpow_mul (hI_nn k)]; congr 1; dsimp only [q_seq]; rw [pow_succ]; ring
      have hexp : (1 + gp.bPlus) * C_PS *
            ((gp.rHi / gp.δ) ^ d * (C_2 * B_F ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k)) ^ θ =
          ((1 + gp.bPlus) * C_PS * ((gp.rHi / gp.δ) ^ d * C_2) ^ θ) * δ ^ (-2 * θ) *
            (B_F ^ θ) ^ k * I k ^ (q * θ ^ (k + 1)) := by
        have h1_nn : 0 ≤ (gp.rHi / gp.δ) ^ d * C_2 :=
          mul_nonneg (pow_nonneg (div_nonneg gp.rHi_pos.le gp.hδ₀.le) d) hC_2_pos.le
        have h2_nn : 0 ≤ B_F ^ k := pow_nonneg (by linarith) k
        have h3_nn : 0 ≤ δ ^ (-2 : ℝ) := Real.rpow_nonneg hδ_pos.le _
        have hr : (gp.rHi / gp.δ) ^ d * (C_2 * B_F ^ k * δ ^ (-2 : ℝ) * I k ^ q_seq k) =
            ((gp.rHi / gp.δ) ^ d * C_2) * (B_F ^ k * δ ^ (-2 : ℝ)) * I k ^ q_seq k := by ring
        rw [hr, Real.mul_rpow (mul_nonneg h1_nn (mul_nonneg h2_nn h3_nn))
            (Real.rpow_nonneg (hI_nn k) _),
          Real.mul_rpow h1_nn (mul_nonneg h2_nn h3_nn),
          Real.mul_rpow h2_nn h3_nn, hBk, hδt, hIkt]; ring
      rw [hexp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
        (Real.rpow_nonneg (hI_nn k) _))
    exact rpow_step_from_theta (hI_nn (k + 1)) (hI_nn k) hC_step_ge1 hB_F_ge1 hδ_pos hq0
      hθ_gt1 hpow_step
  have hCδ_ge1 : 1 ≤ C_0 * δ ^ (-2 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hC_0_ge1 (one_le_delta_rpow_neg_two hδ_pos hδ_le1)
  have hmoser := moser_iteration_product_bound hCδ_ge1 hB_F_ge1 hq0 hθ_gt1 hI_nn hI_step
  have hI0_le : I 0 ≤ C_hi ^ (1 / q) * (((volume.prod volume).real (Q s'))⁻¹ *
      ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)) ^ (1 / q) := by
    have hσ0 : σ 0 = s' := by dsimp only [σ, δ]; ring
    have hq0_eq : q_seq 0 = q := by dsimp only [q_seq]; ring
    dsimp only [I]; rw [hσ0, hq0_eq]
    have hQs'_pos : 0 < (volume.prod volume).real (Q s') :=
      harnackCylinderPlus_measureReal_pos gp β α x₀ hR hs'_ge
    have hQs'_le : (volume.prod volume).real (Q s') ≤
        C_hi * (τ * volume.real (Metric.ball x₀ R₀)) :=
      (harnackCylinderPlus_measureReal_le gp β α x₀ hR hs'_ge hs').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hτ_pos hvol_R₀_pos).le)
    have hinv_V : (τ * volume.real (Metric.ball x₀ R₀))⁻¹ ≤
        C_hi * ((volume.prod volume).real (Q s'))⁻¹ := by
      have hVpos : 0 < τ * volume.real (Metric.ball x₀ R₀) := mul_pos hτ_pos hvol_R₀_pos
      rw [inv_le_iff_one_le_mul₀ hVpos]
      have h1 := mul_le_mul_of_nonneg_right hQs'_le (inv_nonneg.mpr hQs'_pos.le)
      rw [mul_inv_cancel₀ hQs'_pos.ne'] at h1
      linarith [show C_hi * ((volume.prod volume).real (Q s'))⁻¹ *
        (τ * volume.real (Metric.ball x₀ R₀)) =
        C_hi * (τ * volume.real (Metric.ball x₀ R₀)) *
          ((volume.prod volume).real (Q s'))⁻¹ by ring]
    have hint_nn : 0 ≤ ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume) :=
      setIntegral_nonneg (harnackCylinderPlus_measurableSet gp β α x₀ R s') fun y hy ↦
        Real.rpow_nonneg
          (inv_nonneg.mpr (by linarith [hw_ge_ε y.1 (hy_pos_Q hs' y hy) y.2])) _
    rw [← Real.mul_rpow (by linarith) (mul_nonneg (inv_nonneg.mpr hQs'_pos.le) hint_nn)]
    refine Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le) hint_nn) ?_
      (one_div_nonneg.mpr hq0.le)
    calc (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
          ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)
        ≤ (C_hi * ((volume.prod volume).real (Q s'))⁻¹) *
          ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_right hinv_V hint_nn
      _ = C_hi * (((volume.prod volume).real (Q s'))⁻¹ *
          ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)) := by ring
  let L : ℝ := ((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * B_F ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) * I 0
  have hI_le_L : ∀ k, I k ≤ L := fun k ↦ hmoser k
  intro z hz
  have hinv_le_L : (w z.1 z.2)⁻¹ ≤ L := by
    by_contra hgt
    push Not at hgt
    let c : ℝ := (L + (w z.1 z.2)⁻¹) / 2
    have hLc : L < c := by dsimp only [c]; linarith
    have hc_lt : c < (w z.1 z.2)⁻¹ := by dsimp only [c]; linarith
    have hL_nn : 0 ≤ L := by dsimp only [L]; exact mul_nonneg (by positivity) (hI_nn 0)
    have hc_pos : 0 < c := lt_of_le_of_lt hL_nn hLc
    have hs_le1 : s ≤ 1 := hss'.le.trans hs'
    have hQs_sub : Q s ⊆ Ioi (0 : ℝ) ×ˢ D := fun y hy ↦
      ⟨hy_pos_Q hs_le1 y hy,
        hball (Metric.ball_subset_ball
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (gp.rad_lt_one hs_le1).le hR.le)
          hy.2)⟩
    have hcont_inv : ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ (w y.1 y.2)⁻¹) (Q s) :=
      (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hQs_sub).add
        continuousOn_const).inv₀ fun y hy ↦ (by linarith [hw_ge_ε y.1 (hQs_sub hy).1 y.2] :
          0 < w y.1 y.2).ne'
    have hab_s : gp.aPlus s * τ < gp.bPlus * τ := by
      have h1 : 0 < (gp.bPlus - gp.aPlus s) * τ :=
        mul_pos (lt_of_lt_of_le (mul_pos zero_lt_two gp.γt_pos) (gp.bPlus_sub_aPlus_ge hs)) hτ_pos
      linarith [show (gp.bPlus - gp.aPlus s) * τ = gp.bPlus * τ - gp.aPlus s * τ by ring]
    obtain ⟨t_a, t_b, η₀, htab, hη₀, hbox_sub, hbox_ge⟩ :=
      exists_box_mem_of_continuousOn_cylinder hab_s hcont_inv hz hc_lt
    let μ_ratio : ℝ := ((t_b - t_a) * volume.real (Metric.ball z.2 η₀)) /
      (τ * volume.real (Metric.ball x₀ R₀))
    have hμ_pos : 0 < μ_ratio := by
      dsimp only [μ_ratio]
      have hvη : 0 < volume.real (Metric.ball z.2 η₀) := by
        rw [volume_real_ball_eq d z.2 hη₀]
        exact mul_pos (pow_pos hη₀ d) (volume_real_unitBall_pos d)
      exact div_pos (mul_pos (sub_pos.mpr htab) hvη) (mul_pos hτ_pos hvol_R₀_pos)
    have hI_ge : ∀ k, μ_ratio ^ (1 / q_seq k) * c ≤ I k := fun k ↦ by
      have hqk_pos : 0 < q_seq k := mul_pos hq0 (pow_pos hθ_pos k)
      have hσk_gt : s < σ k := hσ_gt_s k
      have hσk_le1 : σ k ≤ 1 := hσ_le1 k
      have hbox_k : Icc t_a t_b ×ˢ Metric.ball z.2 η₀ ⊆ Q (σ k) :=
        hbox_sub.trans (harnackCylinderPlus_mono gp β α x₀ hR hσk_gt.le)
      have hKk_sub : Icc (gp.aPlus (σ k) * τ) (gp.bPlus * τ) ×ˢ
          Metric.closedBall x₀ (gp.rad (σ k) * R) ⊆ Ioi (0 : ℝ) ×ˢ D := fun y hy ↦
        ⟨(mul_pos (gp.aPlus_pos hσk_le1) hτ_pos).trans_le hy.1.1,
          hball (Metric.closedBall_subset_ball
            (by simpa only [one_mul] using mul_lt_mul_of_pos_right (gp.rad_lt_one hσk_le1) hR)
            hy.2)⟩
      have hint_k := (integrableOn_prod_and_iterated_of_continuousOn
        (f := fun t x ↦ (w t x)⁻¹ ^ q_seq k)
        (((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hKk_sub).add
          continuousOn_const).inv₀ fun y hy ↦
            (by linarith [hw_ge_ε y.1 (hKk_sub hy).1 y.2] : 0 < w y.1 y.2).ne').rpow_const
          fun _ _ ↦ Or.inr (by positivity : 0 ≤ q_seq k))).1
      have hbox_fin : (volume.prod volume) (Icc t_a t_b ×ˢ Metric.ball z.2 η₀) ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact (ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          measure_ball_lt_top).ne
      have hlow : (t_b - t_a) * volume.real (Metric.ball z.2 η₀) * c ^ q_seq k ≤
          ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) := by
        calc (t_b - t_a) * volume.real (Metric.ball z.2 η₀) * c ^ q_seq k
            = ∫ _ in Icc t_a t_b ×ˢ Metric.ball z.2 η₀, c ^ q_seq k ∂(volume.prod volume) := by
              rw [setIntegral_const, smul_eq_mul, volume_prod_Icc_ball_real z.2 htab.le]
          _ ≤ ∫ y in Icc t_a t_b ×ˢ Metric.ball z.2 η₀,
                (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) :=
              setIntegral_mono_on (integrableOn_const hbox_fin) (hint_k.mono_set hbox_k)
                (measurableSet_Icc.prod Metric.isOpen_ball.measurableSet) fun y hy ↦
                Real.rpow_le_rpow hc_pos.le (hbox_ge y hy) hqk_pos.le
          _ ≤ ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) := by
              refine setIntegral_mono_set hint_k ?_ hbox_k.eventuallySubset
              filter_upwards [ae_restrict_mem
                (harnackCylinderPlus_measurableSet gp β α x₀ R (σ k))] with y hy
              exact Real.rpow_nonneg
                (inv_nonneg.mpr (by linarith [hw_ge_ε y.1 (hy_pos_Q hσk_le1 y hy) y.2])) _
      have hmul : μ_ratio * c ^ q_seq k ≤ (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
          ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) := by
        calc μ_ratio * c ^ q_seq k
            = (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
                ((t_b - t_a) * volume.real (Metric.ball z.2 η₀) * c ^ q_seq k) := by
              dsimp only [μ_ratio]; rw [div_eq_mul_inv]; ring
          _ ≤ (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
                ∫ y in Q (σ k), (w y.1 y.2)⁻¹ ^ q_seq k ∂(volume.prod volume) :=
              mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
      have hrp := Real.rpow_le_rpow (mul_nonneg hμ_pos.le (Real.rpow_nonneg hc_pos.le _)) hmul
        (one_div_nonneg.mpr hqk_pos.le)
      rw [Real.mul_rpow hμ_pos.le (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
        mul_one_div_cancel hqk_pos.ne', Real.rpow_one] at hrp
      exact hrp
    have hinv_tendsto : Tendsto (fun k : ℕ ↦ 1 / q_seq k) atTop (𝓝 0) := by
      have h1 : Tendsto q_seq atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hθ_gt1).const_mul_atTop hq0
      exact (tendsto_inv_atTop_zero.comp h1).congr fun k ↦ (one_div _).symm
    have hμ_tendsto : Tendsto (fun k : ℕ ↦ μ_ratio ^ (1 / q_seq k) * c) atTop (𝓝 c) := by
      have h1 : Tendsto (fun k : ℕ ↦ μ_ratio ^ (1 / q_seq k)) atTop (𝓝 (μ_ratio ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hμ_pos.ne').tendsto.comp hinv_tendsto
      rw [Real.rpow_zero] at h1
      simpa only [one_mul] using h1.mul_const c
    have hc_le_L : c ≤ L := le_of_tendsto hμ_tendsto (Eventually.of_forall fun k ↦
      (hI_ge k).trans (hI_le_L k))
    linarith
  have hconst_eq : ((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * B_F ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) *
      C_hi ^ (1 / q) = (C_F / δ ^ κ_F) ^ (1 / q) := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    congr 1
    rw [Real.mul_rpow hC_0_pos.le (Real.rpow_nonneg hδ_pos.le _), ← Real.rpow_mul hδ_pos.le,
      show (-2 : ℝ) * (θ / (θ - 1)) = -κ_F by dsimp only [κ_F]; ring,
      Real.rpow_neg hδ_pos.le, div_eq_mul_inv C_F]
    dsimp only [C_F]; ring
  calc (w z.1 z.2)⁻¹ ≤ L := hinv_le_L
    _ ≤ ((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * B_F ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) *
          (C_hi ^ (1 / q) * (((volume.prod volume).real (Q s'))⁻¹ *
            ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hI0_le (by positivity)
    _ = ((C_0 * δ ^ (-2 : ℝ)) ^ (θ / (θ - 1)) * B_F ^ (θ / (θ - 1) ^ 2)) ^ (1 / q) *
          C_hi ^ (1 / q) * (((volume.prod volume).real (Q s'))⁻¹ *
            ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)) ^ (1 / q) := by ring
    _ = (C_F / δ ^ κ_F) ^ (1 / q) * (((volume.prod volume).real (Q s'))⁻¹ *
          ∫ y in Q s', (w y.1 y.2)⁻¹ ^ q ∂(volume.prod volume)) ^ (1 / q) := by rw [hconst_eq]

end ForwardMoser

end ProbabilityTheory
