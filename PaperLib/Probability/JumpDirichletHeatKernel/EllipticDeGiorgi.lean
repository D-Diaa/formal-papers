module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticCaccioppoli
public import PaperLib.Probability.JumpDirichletHeatKernel.ParabolicCylinder
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashSobolev
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpPoincare
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTentCutoff
public import PaperLib.Probability.JumpDirichletHeatKernel.BombieriGiusti

/-!
# Elliptic De Giorgi Iteration, Logarithmic Density Lemma, and Hölder Oscillation Decay

Establishes the scale-invariant elliptic De Giorgi smallness-implies-boundedness lemma
(`elliptic_degiorgi_smallness`), the elliptic logarithmic density estimate
(`elliptic_log_density`), and geometric Hölder oscillation decay (`elliptic_oscillation_decay`)
for bounded elliptic weak solutions `IsEllipticWeakSol hadm D u_fn g_fn M_u M_g`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section EllipticDeGiorgi

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma max_sub_sq_le_mid_rpow {Δ γ : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ) (u k : ℝ) :
    max (u - (k + Δ)) 0 ^ 2 ≤
      (2 / Δ) ^ (2 * γ) * max (u - (k + Δ / 2)) 0 ^ (2 * (1 + γ)) := by
  by_cases h : u ≤ k + Δ
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow two_ne_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (le_max_right _ _) _)
  · push Not at h
    set a : ℝ := u - (k + Δ)
    set b : ℝ := u - (k + Δ / 2)
    have ha_pos : 0 < a := sub_pos.mpr h
    have hb_eq : b = a + Δ / 2 := by dsimp only [a, b]; ring
    have hb_pos : 0 < b := by linarith
    rw [max_eq_left ha_pos.le, max_eq_left hb_pos.le]
    have h1 : (1 : ℝ) ≤ (2 / Δ) * b := by
      have hΔ1 : (2 / Δ) * (Δ / 2) = 1 := by field_simp [hΔ.ne']
      calc (1 : ℝ) = (2 / Δ) * (Δ / 2) := hΔ1.symm
        _ ≤ (2 / Δ) * b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpow : (1 : ℝ) ≤ ((2 / Δ) * b) ^ (2 * γ) := Real.one_le_rpow h1 (by positivity)
    rw [Real.mul_rpow (by positivity) hb_pos.le] at hpow
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha_pos.le (by linarith) 2
    have hrpow_eq : b ^ (2 * (1 + γ)) = b ^ 2 * b ^ (2 * γ) := by
      rw [show (2 : ℝ) * (1 + γ) = (2 : ℝ) + 2 * γ by ring,
        Real.rpow_add hb_pos, Real.rpow_two]
    rw [hrpow_eq]
    calc a ^ 2 = 1 * a ^ 2 := (one_mul _).symm
      _ ≤ ((2 / Δ) ^ (2 * γ) * b ^ (2 * γ)) * b ^ 2 :=
          mul_le_mul hpow hsq (sq_nonneg a) (by positivity)
      _ = (2 / Δ) ^ (2 * γ) * (b ^ 2 * b ^ (2 * γ)) := by ring

private lemma max_sub_mid_le_sq {Δ : ℝ} (hΔ : 0 < Δ) (u k : ℝ) :
    max (u - (k + Δ / 2)) 0 ≤ (2 / Δ) * max (u - k) 0 ^ 2 := by
  by_cases h : u ≤ k + Δ / 2
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · push Not at h
    set a : ℝ := u - (k + Δ / 2)
    set b : ℝ := u - k
    have ha_pos : 0 < a := sub_pos.mpr h
    have hb_eq : b = a + Δ / 2 := by dsimp only [a, b]; ring
    have hb_pos : 0 < b := by linarith
    rw [max_eq_left ha_pos.le, max_eq_left hb_pos.le]
    have hmul : a * (Δ / 2) ≤ b * b :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hb_pos.le
    calc a = (2 / Δ) * (a * (Δ / 2)) := by field_simp [hΔ.ne']
      _ ≤ (2 / Δ) * (b * b) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 / Δ) * b ^ 2 := by ring

private lemma elliptic_ball_sobolev_interp (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_PS : ℝ}
    (hPS : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r a b E_sup M : ℝ},
      0 < r → a < b → 0 ≤ E_sup → 0 ≤ M →
      ∀ {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ t ∈ Set.Icc a b,
          w t ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r))) →
        (∀ t ∈ Set.Icc a b, ∀ x, |w t x| ≤ M) →
        (∀ t ∈ Set.Icc a b, ∀ x, x ∉ Metric.ball x₀ r → w t x = 0) →
        (∀ t ∈ Set.Icc a b,
          (volume.real (Metric.ball x₀ r))⁻¹ *
            ∫ x in Metric.ball x₀ r, w t x ^ 2 ≤ E_sup) →
        IntegrableOn (fun t ↦ (volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))))
          (Set.Icc a b) volume →
        IntegrableOn (fun t ↦
          stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2)
          (Set.Icc a b) volume →
        ∫ t in Set.Icc a b, (volume.real (Metric.ball x₀ r))⁻¹ *
            ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))) ≤
          C_PS * E_sup ^ ((α / 2) / (d : ℝ)) *
            ∫ t in Set.Icc a b,
              (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
                nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
              (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2))
    (x₀ : EuclideanSpace ℝ (Fin d)) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_dom : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r)))
    (hg_bd : ∀ x, |g x| ≤ M) (hg_zero : ∀ x, x ∉ Metric.ball x₀ r → g x = 0) :
    let γ : ℝ := (α / 2) / (d : ℝ)
    (volume.real (Metric.ball x₀ r))⁻¹ *
        ∫ x in Metric.ball x₀ r, |g x| ^ (2 * (1 + γ)) ≤
      C_PS * ((volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, g x ^ 2) ^ γ *
        (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r)) g g +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, g x ^ 2) := by
  intro γ
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hγ_nn : 0 ≤ γ := div_nonneg (half_pos hadm.alpha_pos).le hd_pos.le
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := by
    rw [volume_real_ball_eq d x₀ hr]; exact mul_pos (pow_pos hr d) (volume_real_unitBall_pos d)
  let E_sup : ℝ := (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, g x ^ 2
  have hEsup_nn : 0 ≤ E_sup :=
    mul_nonneg (inv_nonneg.mpr hvol_pos.le)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hps := hPS x₀ hr (zero_lt_one : (0 : ℝ) < 1) hEsup_nn hM
    (w := fun _ ↦ g)
    (fun _ _ ↦ hg_dom) (fun _ _ ↦ hg_bd) (fun _ _ ↦ hg_zero) (fun _ _ ↦ le_rfl)
    (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne)
    (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne)
  have hvol_Icc : volume.real (Icc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  rw [setIntegral_const, hvol_Icc, one_smul, setIntegral_const, hvol_Icc, one_smul] at hps
  exact hps

private lemma elliptic_degiorgi_step (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail C_cut C_PS A_ext : ℝ}
    (hC_tail : 0 < C_tail) (hC_cut : 0 < C_cut) (hC_PS : 0 < C_PS) (hA_ext : 1 ≤ A_ext)
    (htail : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ}, 0 < δ →
      IntegrableOn (stableLikeJumpKernel β α ψ κ x₀) (Metric.ball x₀ δ)ᶜ volume ∧
        ∫ y in (Metric.ball x₀ δ)ᶜ, stableLikeJumpKernel β α ψ κ x₀ y ≤
          C_tail / stableLikeScale β α δ)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    (hPS : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r_p a b E_sup M : ℝ},
      0 < r_p → a < b → 0 ≤ E_sup → 0 ≤ M →
      ∀ {w_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ t ∈ Set.Icc a b,
          w_t t ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ (2 * r_p))) →
        (∀ t ∈ Set.Icc a b, ∀ x, |w_t t x| ≤ M) →
        (∀ t ∈ Set.Icc a b, ∀ x, x ∉ Metric.ball x₀ r_p → w_t t x = 0) →
        (∀ t ∈ Set.Icc a b,
          (volume.real (Metric.ball x₀ r_p))⁻¹ *
            ∫ x in Metric.ball x₀ r_p, w_t t x ^ 2 ≤ E_sup) →
        IntegrableOn (fun t ↦ (volume.real (Metric.ball x₀ r_p))⁻¹ *
          ∫ x in Metric.ball x₀ r_p, |w_t t x| ^ (2 * (1 + (α / 2) / (d : ℝ))))
          (Set.Icc a b) volume →
        IntegrableOn (fun t ↦
          stableLikeScale β α r_p * (volume.real (Metric.ball x₀ r_p))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψ κ
              (Metric.ball x₀ (2 * r_p)) (w_t t) (w_t t) +
          (volume.real (Metric.ball x₀ r_p))⁻¹ * ∫ x in Metric.ball x₀ r_p, w_t t x ^ 2)
          (Set.Icc a b) volume →
        ∫ t in Set.Icc a b, (volume.real (Metric.ball x₀ r_p))⁻¹ *
            ∫ x in Metric.ball x₀ r_p, |w_t t x| ^ (2 * (1 + (α / 2) / (d : ℝ))) ≤
          C_PS * E_sup ^ ((α / 2) / (d : ℝ)) *
            ∫ t in Set.Icc a b,
              (stableLikeScale β α r_p * (volume.real (Metric.ball x₀ r_p))⁻¹ *
                nonlocalEuclideanDirichletForm β α ψ κ
                  (Metric.ball x₀ (2 * r_p)) (w_t t) (w_t t) +
              (volume.real (Metric.ball x₀ r_p))⁻¹ *
                ∫ x in Metric.ball x₀ r_p, w_t t x ^ 2))
    {D : Set (EuclideanSpace ℝ (Fin d))} {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {M_u M_g : ℝ} (hsol : IsEllipticWeakSol hadm D u_fn g_fn M_u M_g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ R_ext s c K_pos M_ext T_ext : ℝ}
    (hs : s = 1 ∨ s = -1) (hR₀ : 0 < R₀) (hR₀_ext : R₀ ≤ R_ext)
    (hball_D : Metric.ball x₀ R₀ ⊆ D)
    (hK : 0 < K_pos) (hM_ext : 0 ≤ M_ext) (hT_ext : 0 ≤ T_ext)
    (hMext_bd : M_ext ≤ A_ext * K_pos)
    (hText_bd : stableLikeScale β α R₀ * T_ext ≤ A_ext * K_pos)
    (hMg_bd : stableLikeScale β α R₀ * M_g ≤ A_ext * K_pos)
    (hv_ext : ∀ᵐ y ∂volume, y ∈ Metric.ball x₀ R_ext → max (s * u_fn y + c) 0 ≤ M_ext)
    (hTail_bd : ∀ x ∈ Metric.ball x₀ R₀,
      ∫ y in (Metric.ball x₀ R_ext)ᶜ,
        max (s * u_fn y + c) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_ext)
    (n : ℕ) :
    let γ : ℝ := (α / 2) / (d : ℝ)
    let C_comb : ℝ := ((2 * C_tail + 10 * C_cut) * 64 + 1) + 2 * (C_tail * 64 + 2) * 4
    let C_DG : ℝ := C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * 4 ^ (2 * γ) * (C_comb * A_ext)
    let r := R₀ * (1 / 2 + (1 / 2 : ℝ) ^ (n + 2))
    let ρ := R₀ * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1))
    let k_n := K_pos * (1 - (1 / 2 : ℝ) ^ n)
    let k_succ := K_pos * (1 - (1 / 2 : ℝ) ^ (n + 1))
    (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ x in Metric.ball x₀ r, max (s * u_fn x + c - k_succ) 0 ^ 2 ≤
      C_DG * (2 ^ (2 * γ) * 8) ^ n *
        ((K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
          ∫ x in Metric.ball x₀ ρ, max (s * u_fn x + c - k_n) 0 ^ 2) ^ (1 + γ) := by
  intro γ C_comb C_DG r ρ k_n k_succ
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  have hγ_pos : 0 < γ := div_pos (half_pos hα₀) hd_pos
  have hA_pos : 0 < A_ext := lt_of_lt_of_le zero_lt_one hA_ext
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s * u_fn x + c
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hw_m : Measurable w := (measurable_const.mul hsol.u_dom.1).add measurable_const
  let M_w : ℝ := M_u + |c|
  have hMw_nn : 0 ≤ M_w := add_nonneg hsol.M_u_nonneg (abs_nonneg _)
  have hw_bd : ∀ x, |w x| ≤ M_w := fun x ↦ by
    dsimp only [w, M_w]
    calc |s * u_fn x + c| ≤ |s * u_fn x| + |c| := abs_add_le _ _
      _ = 1 * |u_fn x| + |c| := by rw [abs_mul, hs_abs]
      _ ≤ M_u + |c| := by linarith [hsol.u_bound x]
  have hB0_pos : 0 < volume.real (Metric.ball x₀ R₀) := by
    rw [volume_real_ball_eq d x₀ hR₀]
    exact mul_pos (pow_pos hR₀ d) (volume_real_unitBall_pos d)
  have hr_half : R₀ / 2 < r := by
    dsimp only [r]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    nlinarith
  have hρ_half : R₀ / 2 < ρ := by
    dsimp only [ρ]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    nlinarith
  have hρ_le_R0 : ρ ≤ R₀ := by
    dsimp only [ρ]
    have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by rw [pow_succ']; linarith
    nlinarith
  have hr_pos_n : 0 < r := (half_pos hR₀).trans hr_half
  have hrr : r < ρ := by
    dsimp only [r, ρ]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hlt : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith
    nlinarith
  have hr_le_R0 : r ≤ R₀ := hrr.le.trans hρ_le_R0
  have hρR : ρ ≤ R_ext := hρ_le_R0.trans hR₀_ext
  have hkn_nn : 0 ≤ k_n := by
    dsimp only [k_n]
    exact mul_nonneg hK.le (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  let r' : ℝ := (r + ρ) / 2
  let Δ : ℝ := K_pos * (1 / 2 : ℝ) ^ (n + 1)
  let k_mid : ℝ := k_n + Δ / 2
  have hΔ_pos : 0 < Δ := by positivity
  have hk_succ : k_succ = k_n + Δ := by
    dsimp only [k_succ, k_n, Δ]; rw [pow_succ]; ring
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_le_R0 : r' ≤ R₀ := by dsimp only [r']; linarith
  have hkmid_nn : 0 ≤ k_mid := add_nonneg hkn_nn (by positivity)
  have hv_ext_mid : ∀ᵐ y ∂volume,
      y ∈ Metric.ball x₀ R_ext → max (w y - k_mid) 0 ≤ M_ext := by
    filter_upwards [hv_ext] with y hy hm
    exact (max_le_max (sub_le_self _ hkmid_nn) le_rfl).trans (hy hm)
  have hTail_mid : ∀ x ∈ Metric.ball x₀ ((r + ρ) / 2),
      ∫ y in (Metric.ball x₀ R_ext)ᶜ,
        max (w y - k_mid) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_ext := by
    intro x hx
    have hx0 : x ∈ Metric.ball x₀ R₀ := Metric.ball_subset_ball hr'_le_R0 hx
    have hδx : 0 < R_ext - dist x x₀ := by
      rw [Metric.mem_ball] at hx0; linarith [hR₀_ext]
    obtain ⟨ht_int, _⟩ := htail x hδx
    have hsub_compl : (Metric.ball x₀ R_ext)ᶜ ⊆
        (Metric.ball x (R_ext - dist x x₀))ᶜ := fun y hy hm ↦ by
      apply hy; rw [Metric.mem_ball] at hm ⊢
      linarith [dist_triangle y x x₀]
    have hint_dom : IntegrableOn
        (fun y ↦ max (w y - k_mid) 0 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.ball x₀ R_ext)ᶜ volume := by
      refine ((ht_int.mono_set hsub_compl).const_mul (M_w + |k_mid|)).mono'
        (((hw_m.sub measurable_const).max measurable_const).mul
          ((measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hJ_nn x y))]
      have hle : max (w y - k_mid) 0 ≤ M_w + |k_mid| :=
        max_le (by linarith [le_abs_self (w y), neg_le_abs k_mid, hw_bd y])
          (add_nonneg hMw_nn (abs_nonneg _))
      exact mul_le_mul_of_nonneg_right hle (hJ_nn x y)
    have hint_dom0 : IntegrableOn
        (fun y ↦ max (w y) 0 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.ball x₀ R_ext)ᶜ volume := by
      refine ((ht_int.mono_set hsub_compl).const_mul M_w).mono'
        ((hw_m.max measurable_const).mul
          ((measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hJ_nn x y))]
      have hle : max (w y) 0 ≤ M_w := max_le ((le_abs_self _).trans (hw_bd y)) hMw_nn
      exact mul_le_mul_of_nonneg_right hle (hJ_nn x y)
    refine (setIntegral_mono_on hint_dom hint_dom0 Metric.isOpen_ball.measurableSet.compl
      fun y _ ↦ ?_).trans (hTail_bd x hx0)
    exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_self _ hkmid_nn) le_rfl) (hJ_nn x y)
  have hball_D_ρ : Metric.ball x₀ ρ ⊆ D := (Metric.ball_subset_ball hρ_le_R0).trans hball_D
  have hcacc := elliptic_degiorgi_caccioppoli hadm hC_tail hC_cut htail hcut_e hsol
    hs hr_pos_n hrr hρR hball_D_ρ hM_ext hT_ext hv_ext_mid hTail_mid
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
  let v_mid : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (w x - k_mid) 0
  let v_n : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (w x - k_n) 0
  let g_n : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * v_mid x
  obtain ⟨hg_dom, hg_bd, hg_zero, hg_en⟩ := hcacc
  have hsob := elliptic_ball_sobolev_interp hadm hPS x₀ hr'_pos
    (add_nonneg hsol.M_u_nonneg (abs_nonneg _)) hg_dom hg_bd hg_zero
  have hBr'_pos : 0 < volume.real (Metric.ball x₀ r') := by
    rw [volume_real_ball_eq d x₀ hr'_pos]
    exact mul_pos (pow_pos hr'_pos d) (volume_real_unitBall_pos d)
  have hBr'_le : volume.real (Metric.ball x₀ r') ≤ volume.real (Metric.ball x₀ R₀) := by
    rw [volume_real_ball_eq d x₀ hr'_pos, volume_real_ball_eq d x₀ hR₀]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr'_pos.le hr'_le_R0 d)
      (volume_real_unitBall_pos d).le
  have hinv_Br' : (volume.real (Metric.ball x₀ r'))⁻¹ ≤
      (2 : ℝ) ^ d * (volume.real (Metric.ball x₀ R₀))⁻¹ := by
    rw [volume_real_ball_eq d x₀ hr'_pos, volume_real_ball_eq d x₀ hR₀]
    have hV1 := volume_real_unitBall_pos d
    have hr'd_pos :
        0 < r' ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      mul_pos (pow_pos hr'_pos d) hV1
    have hR0d_pos :
        0 < R₀ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      mul_pos (pow_pos hR₀ d) hV1
    have hdiv : R₀ ^ d ≤ (2 : ℝ) ^ d * r' ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hR₀.le (by dsimp only [r']; linarith) d
    have hmul_le :
        R₀ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        (2 : ℝ) ^ d *
          (r' ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdiv hV1.le
    rw [inv_le_iff_one_le_mul₀ hr'd_pos]
    calc (1 : ℝ) =
          (R₀ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          (R₀ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
          (inv_mul_cancel₀ hR0d_pos.ne').symm
      _ ≤ (R₀ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          ((2 : ℝ) ^ d *
            (r' ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = (2 : ℝ) ^ d *
            (R₀ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
            (r' ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by ring
  have hgm_meas : Measurable g_n :=
    (lipschitzWith_radialCutoff x₀ (by dsimp only [r']; linarith)).continuous.measurable.mul
      ((hw_m.sub measurable_const).max measurable_const)
  have hvm_meas : Measurable v_mid := (hw_m.sub measurable_const).max measurable_const
  have hvn_meas : Measurable v_n := (hw_m.sub measurable_const).max measurable_const
  have hv_succ_m : Measurable (fun x ↦ max (w x - k_succ) 0 ^ 2) :=
    ((hw_m.sub measurable_const).max measurable_const).pow_const 2
  have hvm_int_ρ : IntegrableOn v_mid (Metric.ball x₀ ρ) volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne (C := M_w + |k_mid|)).mono'
      hvm_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (w x), neg_le_abs k_mid, hw_bd x])
          (add_nonneg hMw_nn (abs_nonneg _)))
  have hvm2_int_ρ : IntegrableOn (fun x ↦ v_mid x ^ 2) (Metric.ball x₀ ρ) volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      (C := (M_w + |k_mid|) ^ 2)).mono'
      (hvm_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : v_mid x ≤ M_w + |k_mid| :=
          max_le (by linarith [le_abs_self (w x), neg_le_abs k_mid, hw_bd x])
            (add_nonneg hMw_nn (abs_nonneg _))
        exact pow_le_pow_left₀ (le_max_right _ _) hle 2)
  have hvn2_int_ρ : IntegrableOn (fun x ↦ v_n x ^ 2) (Metric.ball x₀ ρ) volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne (C := (M_w + |k_n|) ^ 2)).mono'
      (hvn_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : v_n x ≤ M_w + |k_n| :=
          max_le (by linarith [le_abs_self (w x), neg_le_abs k_n, hw_bd x])
            (add_nonneg hMw_nn (abs_nonneg _))
        exact pow_le_pow_left₀ (le_max_right _ _) hle 2)
  have hgn2_int_r' : IntegrableOn (fun x ↦ g_n x ^ 2) (Metric.ball x₀ r') volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      (C := (M_u + |c - k_mid|) ^ 2)).mono'
      (hgm_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g_n x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x) 2)
  have hgnp_int_r' : IntegrableOn
      (fun x ↦ |g_n x| ^ (2 * (1 + γ))) (Metric.ball x₀ r') volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      (C := (M_u + |c - k_mid|) ^ (2 * (1 + γ)))).mono'
      ((continuous_abs.measurable.comp hgm_meas).pow_const (2 * (1 + γ))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hg_bd x) (by positivity))
  have hvsucc_int : IntegrableOn
      (fun x ↦ max (w x - k_succ) 0 ^ 2) (Metric.ball x₀ r) volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      (C := (M_w + |k_succ|) ^ 2)).mono'
      hv_succ_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : max (w x - k_succ) 0 ≤ M_w + |k_succ| :=
          max_le (by linarith [le_abs_self (w x), neg_le_abs k_succ, hw_bd x])
            (add_nonneg hMw_nn (abs_nonneg _))
        exact pow_le_pow_left₀ (le_max_right _ _) hle 2)
  have h2Δ : 2 / Δ = 4 * (2 : ℝ) ^ n / K_pos := by
    dsimp only [Δ]; rw [one_div, inv_pow, pow_succ]; field_simp [hK.ne']; ring
  let Y_n : ℝ := (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
    ∫ x in Metric.ball x₀ ρ, v_n x ^ 2
  let Y_next : ℝ := (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
    ∫ x in Metric.ball x₀ r, max (w x - k_succ) 0 ^ 2
  have hYn_nn : 0 ≤ Y_n := mul_nonneg (by positivity)
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hY_next_le : Y_next ≤ (4 * (2 : ℝ) ^ n / K_pos) ^ (2 * γ) * K_pos ^ (-2 : ℝ) *
      ((volume.real (Metric.ball x₀ r'))⁻¹ *
        ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ))) := by
    have hsub_int : ∫ x in Metric.ball x₀ r, max (w x - k_succ) 0 ^ 2 ≤
        (2 / Δ) ^ (2 * γ) * ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ)) := by
      calc ∫ x in Metric.ball x₀ r, max (w x - k_succ) 0 ^ 2
          ≤ ∫ x in Metric.ball x₀ r, (2 / Δ) ^ (2 * γ) * |g_n x| ^ (2 * (1 + γ)) := by
            have hrr' : r < r' := by dsimp only [r']; linarith
            refine setIntegral_mono_on hvsucc_int
              ((hgnp_int_r'.mono_set (Metric.ball_subset_ball hrr'.le)).const_mul _)
              Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
            have hη1 : η x = 1 := radialCutoff_eq_one hrr'
              (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le)
            have hg_eq : |g_n x| = max (w x - k_mid) 0 := by
              dsimp only [g_n, v_mid]; rw [hη1, one_mul, abs_of_nonneg (le_max_right _ _)]
            rw [hg_eq, hk_succ]
            exact max_sub_sq_le_mid_rpow hΔ_pos hγ_pos (w x) k_n
        _ ≤ (2 / Δ) ^ (2 * γ) * ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ)) := by
            have hrr' : r ≤ r' := by dsimp only [r']; linarith
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hgnp_int_r'
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (Metric.ball_subset_ball hrr').eventuallySubset)
              (Real.rpow_nonneg (by positivity) _)
    have hK_neg2 : K_pos ^ (-2 : ℝ) = (K_pos ^ 2)⁻¹ := by
      rw [Real.rpow_neg hK.le, Real.rpow_two]
    calc Y_next = (K_pos ^ 2)⁻¹ * (volume.real (Metric.ball x₀ R₀))⁻¹ *
          ∫ x in Metric.ball x₀ r, max (w x - k_succ) 0 ^ 2 := by
          dsimp only [Y_next]; rw [mul_inv, mul_comm (K_pos ^ 2)⁻¹]
      _ ≤ K_pos ^ (-2 : ℝ) * (volume.real (Metric.ball x₀ r'))⁻¹ *
          ((2 / Δ) ^ (2 * γ) * ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ))) := by
          rw [← hK_neg2]
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (inv_anti₀ hBr'_pos hBr'_le) (by positivity)) hsub_int
            (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
            (by positivity)
      _ = (4 * (2 : ℝ) ^ n / K_pos) ^ (2 * γ) * K_pos ^ (-2 : ℝ) *
          ((volume.real (Metric.ball x₀ r'))⁻¹ *
            ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ))) := by rw [h2Δ]; ring
  have hg_sq_le : ∫ x in Metric.ball x₀ r', g_n x ^ 2 ≤
      ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
    have hr'ρ : r' ≤ ρ := by dsimp only [r']; linarith
    have h1 :
        ∫ x in Metric.ball x₀ r', g_n x ^ 2 ≤ ∫ x in Metric.ball x₀ r', v_n x ^ 2 := by
      refine setIntegral_mono_on hgn2_int_r'
        (hvn2_int_ρ.mono_set (Metric.ball_subset_ball hr'ρ))
        Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      have hη_bd := radialCutoff_bounds x₀ r r' x
      have hk_le_mid : k_n ≤ k_mid := by dsimp only [k_mid]; linarith
      have hv_le : v_mid x ≤ v_n x := max_le_max (by linarith) le_rfl
      have hgn_le : g_n x ≤ v_n x := by
        dsimp only [g_n]; exact (mul_le_of_le_one_left (le_max_right _ _) hη_bd.2).trans hv_le
      have hgn_nn : 0 ≤ g_n x := mul_nonneg hη_bd.1 (le_max_right _ _)
      exact pow_le_pow_left₀ hgn_nn hgn_le 2
    exact h1.trans (setIntegral_mono_set hvn2_int_ρ (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Metric.ball_subset_ball hr'ρ).eventuallySubset)
  have hV_int_nn : 0 ≤ ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  have hKY : K_pos ^ 2 * Y_n =
      (volume.real (Metric.ball x₀ R₀))⁻¹ * ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
    dsimp only [Y_n]; rw [mul_inv, mul_comm (K_pos ^ 2)⁻¹]
    field_simp [hK.ne', hB0_pos.ne']
  have hEsup_le :
      (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g_n x ^ 2 ≤
      (2 : ℝ) ^ d * (K_pos ^ 2 * Y_n) := by
    rw [hKY]
    calc (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g_n x ^ 2
        ≤ ((2 : ℝ) ^ d * (volume.real (Metric.ball x₀ R₀))⁻¹) *
            ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 :=
          mul_le_mul hinv_Br' hg_sq_le
            (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
            (by positivity)
      _ = (2 : ℝ) ^ d * ((volume.real (Metric.ball x₀ R₀))⁻¹ *
            ∫ x in Metric.ball x₀ ρ, v_n x ^ 2) := by ring
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  have hstep_eq : (ρ - r) / 2 = R₀ * (1 / 2 : ℝ) ^ (n + 3) := by
    dsimp only [ρ, r]; rw [pow_succ, pow_succ]; ring
  have hstep_le : (ρ - r) / 2 ≤ R₀ := by linarith
  have hΦr'_le : stableLikeScale β α r' ≤ stableLikeScale β α R₀ :=
    stableLikeScale_le_of_le β hα₀ hα₂ hr'_pos hr'_le_R0
  have hΦ_ratio : stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹ ≤
      64 * (4 : ℝ) ^ n := by
    have hinv := inv_stableLikeScale_le_of_le β hα₀ hα₂ hstep_pos hstep_le
    have hsq : (R₀ / ((ρ - r) / 2)) ^ 2 = 64 * (4 : ℝ) ^ n := by
      rw [hstep_eq]
      have hdiv : R₀ / (R₀ * (1 / 2 : ℝ) ^ (n + 3)) = 8 * (2 : ℝ) ^ n := by
        rw [pow_add, one_div, inv_pow]; field_simp [hR₀.ne']; norm_num
      rw [hdiv, mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    rw [hsq] at hinv
    calc stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹
        ≤ stableLikeScale β α R₀ *
            (64 * (4 : ℝ) ^ n * (stableLikeScale β α R₀)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (stableLikeScale_pos β α hR₀).le
      _ = 64 * (4 : ℝ) ^ n := by
          rw [mul_comm (64 * (4 : ℝ) ^ n), ← mul_assoc,
            mul_inv_cancel₀ (stableLikeScale_pos β α hR₀).ne', one_mul]
  have hvm_sq_le :
      ∫ x in Metric.ball x₀ ρ, v_mid x ^ 2 ≤ ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 :=
    setIntegral_mono_on hvm2_int_ρ hvn2_int_ρ Metric.isOpen_ball.measurableSet fun x _ ↦
      pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_left (by dsimp only [k_mid]; linarith) _) le_rfl) 2
  have hvm_le : ∫ x in Metric.ball x₀ ρ, v_mid x ≤
      (4 * (2 : ℝ) ^ n / K_pos) * ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
    calc ∫ x in Metric.ball x₀ ρ, v_mid x
        ≤ ∫ x in Metric.ball x₀ ρ, (2 / Δ) * v_n x ^ 2 :=
          setIntegral_mono_on hvm_int_ρ (hvn2_int_ρ.const_mul _)
            Metric.isOpen_ball.measurableSet fun x _ ↦
            max_sub_mid_le_sq hΔ_pos (w x) k_n
      _ = (4 * (2 : ℝ) ^ n / K_pos) * ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
          rw [integral_const_mul, h2Δ]
  have hEn_nn :
      0 ≤ nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n :=
    nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff _ _
  have hΦ_En_le : stableLikeScale β α r' *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n ≤
      (((2 * C_tail + 10 * C_cut) * 64 + 2 * (C_tail * 64 + 2) * 4) *
        A_ext * (8 : ℝ) ^ n) * ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
    have h4le8 : (4 : ℝ) ^ n ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h1le4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h1 := mul_le_mul hΦr'_le hg_en hEn_nn (stableLikeScale_pos β α hR₀).le
    have ht1 : stableLikeScale β α R₀ *
          ((2 * C_tail + 10 * C_cut) / stableLikeScale β α ((ρ - r) / 2) *
            ∫ x in Metric.ball x₀ ρ, v_mid x ^ 2) ≤
        (2 * C_tail + 10 * C_cut) * 64 * A_ext * (8 : ℝ) ^ n *
          ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
      have hrew : stableLikeScale β α R₀ *
            ((2 * C_tail + 10 * C_cut) / stableLikeScale β α ((ρ - r) / 2) *
              ∫ x in Metric.ball x₀ ρ, v_mid x ^ 2) =
          (2 * C_tail + 10 * C_cut) *
            (stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
            ∫ x in Metric.ball x₀ ρ, v_mid x ^ 2 := by ring
      rw [hrew]
      calc (2 * C_tail + 10 * C_cut) *
            (stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
            ∫ x in Metric.ball x₀ ρ, v_mid x ^ 2
          ≤ (2 * C_tail + 10 * C_cut) * (64 * (4 : ℝ) ^ n) *
              ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΦ_ratio (by positivity)) hvm_sq_le
              (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
              (by positivity)
        _ ≤ (2 * C_tail + 10 * C_cut) * (64 * (8 : ℝ) ^ n) *
              ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4le8 (by norm_num))
                (by positivity)) hV_int_nn
        _ ≤ (2 * C_tail + 10 * C_cut) * 64 * A_ext * (8 : ℝ) ^ n *
              ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
            have h1A : (2 * C_tail + 10 * C_cut) * (64 * (8 : ℝ) ^ n) =
                1 * ((2 * C_tail + 10 * C_cut) * 64 * (8 : ℝ) ^ n) := by ring
            have h2A : (2 * C_tail + 10 * C_cut) * 64 * A_ext * (8 : ℝ) ^ n =
                A_ext * ((2 * C_tail + 10 * C_cut) * 64 * (8 : ℝ) ^ n) := by ring
            rw [h1A, h2A]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA_ext (by positivity)) hV_int_nn
    have ht2 : stableLikeScale β α R₀ *
          (2 * (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) *
            ∫ x in Metric.ball x₀ ρ, v_mid x) ≤
        2 * (C_tail * 64 + 2) * 4 * A_ext * (8 : ℝ) ^ n *
          ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
      have hcoeff : stableLikeScale β α R₀ *
            (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) ≤
          (C_tail * 64 + 2) * (A_ext * K_pos) * (4 : ℝ) ^ n := by
        have h1eq : stableLikeScale β α R₀ *
              (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2)) =
            M_ext * C_tail *
              (stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹) := by ring
        have h2 : M_ext * C_tail *
              (stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹) ≤
            (A_ext * K_pos) * C_tail * (64 * (4 : ℝ) ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hMext_bd hC_tail.le) hΦ_ratio
            (mul_nonneg (stableLikeScale_pos β α hR₀).le
              (inv_nonneg.mpr (stableLikeScale_pos β α hstep_pos).le)) (by positivity)
        rw [mul_add, mul_add, h1eq]
        calc M_ext * C_tail *
                (stableLikeScale β α R₀ * (stableLikeScale β α ((ρ - r) / 2))⁻¹) +
              stableLikeScale β α R₀ * T_ext + stableLikeScale β α R₀ * M_g
            ≤ (A_ext * K_pos) * C_tail * (64 * (4 : ℝ) ^ n) +
                A_ext * K_pos * (4 : ℝ) ^ n + A_ext * K_pos * (4 : ℝ) ^ n :=
              add_le_add (add_le_add h2
                (hText_bd.trans (le_mul_of_one_le_right (by positivity) h1le4)))
                (hMg_bd.trans (le_mul_of_one_le_right (by positivity) h1le4))
          _ = (C_tail * 64 + 2) * (A_ext * K_pos) * (4 : ℝ) ^ n := by ring
      have hrew : stableLikeScale β α R₀ *
            (2 * (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g) *
              ∫ x in Metric.ball x₀ ρ, v_mid x) =
          2 * (stableLikeScale β α R₀ *
            (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g)) *
            ∫ x in Metric.ball x₀ ρ, v_mid x := by ring
      rw [hrew]
      calc 2 * (stableLikeScale β α R₀ *
              (M_ext * C_tail / stableLikeScale β α ((ρ - r) / 2) + T_ext + M_g)) *
              ∫ x in Metric.ball x₀ ρ, v_mid x
          ≤ 2 * ((C_tail * 64 + 2) * (A_ext * K_pos) * (4 : ℝ) ^ n) *
              ((4 * (2 : ℝ) ^ n / K_pos) * ∫ x in Metric.ball x₀ ρ, v_n x ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcoeff zero_le_two) hvm_le
              (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ le_max_right _ _)
              (by positivity)
        _ = 2 * (C_tail * 64 + 2) * 4 * A_ext * ((4 : ℝ) ^ n * (2 : ℝ) ^ n) *
              ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by field_simp [hK.ne']
        _ = 2 * (C_tail * 64 + 2) * 4 * A_ext * (8 : ℝ) ^ n *
              ∫ x in Metric.ball x₀ ρ, v_n x ^ 2 := by
            rw [← mul_pow, show (4 : ℝ) * 2 = 8 by norm_num]
    rw [mul_add] at h1
    exact (h1.trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have h1le8 : (1 : ℝ) ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hbracket_le : stableLikeScale β α r' * (volume.real (Metric.ball x₀ r'))⁻¹ *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n +
      (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g_n x ^ 2 ≤
      (2 : ℝ) ^ d * (C_comb * A_ext) * (8 : ℝ) ^ n * (K_pos ^ 2 * Y_n) := by
    have htA : (volume.real (Metric.ball x₀ r'))⁻¹ *
          (stableLikeScale β α r' *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n) ≤
        (2 : ℝ) ^ d * (((2 * C_tail + 10 * C_cut) * 64 + 2 * (C_tail * 64 + 2) * 4) *
          A_ext * (8 : ℝ) ^ n) * (K_pos ^ 2 * Y_n) := by
      rw [hKY]
      calc (volume.real (Metric.ball x₀ r'))⁻¹ *
            (stableLikeScale β α r' *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n)
          ≤ ((2 : ℝ) ^ d * (volume.real (Metric.ball x₀ R₀))⁻¹) *
              ((((2 * C_tail + 10 * C_cut) * 64 + 2 * (C_tail * 64 + 2) * 4) *
                A_ext * (8 : ℝ) ^ n) * ∫ x in Metric.ball x₀ ρ, v_n x ^ 2) :=
            mul_le_mul hinv_Br' hΦ_En_le
              (mul_nonneg (stableLikeScale_pos β α hr'_pos).le hEn_nn) (by positivity)
        _ = _ := by ring
    have htB : (volume.real (Metric.ball x₀ r'))⁻¹ *
          ∫ x in Metric.ball x₀ r', g_n x ^ 2 ≤
        (2 : ℝ) ^ d * (1 * A_ext * (8 : ℝ) ^ n) * (K_pos ^ 2 * Y_n) := by
      calc (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g_n x ^ 2
          ≤ (2 : ℝ) ^ d * (K_pos ^ 2 * Y_n) := hEsup_le
        _ ≤ (2 : ℝ) ^ d * (1 * A_ext * (8 : ℝ) ^ n) * (K_pos ^ 2 * Y_n) := by
            have hle : (1 : ℝ) ≤ 1 * A_ext * (8 : ℝ) ^ n := by
              rw [one_mul, ← one_mul (1 : ℝ)]
              exact mul_le_mul hA_ext h1le8 zero_le_one hA_pos.le
            have h1 : (2 : ℝ) ^ d * (K_pos ^ 2 * Y_n) =
                1 * ((2 : ℝ) ^ d * (K_pos ^ 2 * Y_n)) := by ring
            have h2 : (2 : ℝ) ^ d * (1 * A_ext * (8 : ℝ) ^ n) * (K_pos ^ 2 * Y_n) =
                (1 * A_ext * (8 : ℝ) ^ n) * ((2 : ℝ) ^ d * (K_pos ^ 2 * Y_n)) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_right hle (by positivity)
    have hring : stableLikeScale β α r' * (volume.real (Metric.ball x₀ r'))⁻¹ *
          nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n =
        (volume.real (Metric.ball x₀ r'))⁻¹ *
          (stableLikeScale β α r' *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n) := by
      ring
    rw [hring]
    calc (volume.real (Metric.ball x₀ r'))⁻¹ *
            (stableLikeScale β α r' *
              nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ (2 * r')) g_n g_n) +
          (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g_n x ^ 2
        ≤ (2 : ℝ) ^ d * (((2 * C_tail + 10 * C_cut) * 64 + 2 * (C_tail * 64 + 2) * 4) *
            A_ext * (8 : ℝ) ^ n) * (K_pos ^ 2 * Y_n) +
          (2 : ℝ) ^ d * (1 * A_ext * (8 : ℝ) ^ n) * (K_pos ^ 2 * Y_n) := add_le_add htA htB
      _ = (2 : ℝ) ^ d * (C_comb * A_ext) * (8 : ℝ) ^ n * (K_pos ^ 2 * Y_n) := by
          dsimp only [C_comb]; ring
  have hE_rpow_le : ((volume.real (Metric.ball x₀ r'))⁻¹ *
        ∫ x in Metric.ball x₀ r', g_n x ^ 2) ^ γ ≤
      ((2 : ℝ) ^ d) ^ γ * K_pos ^ (2 * γ) * Y_n ^ γ := by
    calc ((volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g_n x ^ 2) ^ γ
        ≤ ((2 : ℝ) ^ d * (K_pos ^ 2 * Y_n)) ^ γ :=
          Real.rpow_le_rpow
            (mul_nonneg (inv_nonneg.mpr hBr'_pos.le)
              (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _))
            hEsup_le hγ_pos.le
      _ = ((2 : ℝ) ^ d) ^ γ * K_pos ^ (2 * γ) * Y_n ^ γ := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (sq_nonneg K_pos) hYn_nn,
            ← Real.rpow_natCast K_pos 2, ← Real.rpow_mul hK.le]
          simp only [Nat.cast_ofNat, mul_assoc]
  have hsob_bd : (volume.real (Metric.ball x₀ r'))⁻¹ *
        ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ)) ≤
      C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * (C_comb * A_ext) * (8 : ℝ) ^ n *
        K_pos ^ (2 + 2 * γ) * Y_n ^ (1 + γ) := by
    have hprod := mul_le_mul hE_rpow_le hbracket_le
      (add_nonneg (mul_nonneg (mul_nonneg (stableLikeScale_pos β α hr'_pos).le
        (inv_nonneg.mpr hBr'_pos.le)) hEn_nn)
        (mul_nonneg (inv_nonneg.mpr hBr'_pos.le)
          (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)))
      (by positivity)
    have hsob_sim := hsob
    dsimp only at hsob_sim
    have hmul_ps : (volume.real (Metric.ball x₀ r'))⁻¹ *
          ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ)) ≤
        C_PS * ((((2 : ℝ) ^ d) ^ γ * K_pos ^ (2 * γ) * Y_n ^ γ) *
          ((2 : ℝ) ^ d * (C_comb * A_ext) * (8 : ℝ) ^ n * (K_pos ^ 2 * Y_n))) := by
      refine hsob_sim.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hC_PS.le
    have h2d : ((2 : ℝ) ^ d) ^ γ * (2 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ (1 + γ) := by
      rw [add_comm (1 : ℝ) γ, Real.rpow_add (by positivity), Real.rpow_one]
    have hKp : K_pos ^ (2 * γ) * K_pos ^ 2 = K_pos ^ (2 + 2 * γ) := by
      rw [add_comm (2 : ℝ) (2 * γ), Real.rpow_add hK, Real.rpow_two]
    have hYp : Y_n ^ γ * Y_n = Y_n ^ (1 + γ) := by
      rcases eq_or_lt_of_le hYn_nn with h0 | hp
      · rw [← h0, Real.zero_rpow hγ_pos.ne', Real.zero_rpow (by linarith), zero_mul]
      · rw [add_comm (1 : ℝ) γ, Real.rpow_add hp, Real.rpow_one]
    refine hmul_ps.trans_eq ?_
    calc C_PS * ((((2 : ℝ) ^ d) ^ γ * K_pos ^ (2 * γ) * Y_n ^ γ) *
            ((2 : ℝ) ^ d * (C_comb * A_ext) * (8 : ℝ) ^ n * (K_pos ^ 2 * Y_n)))
        = C_PS * (((2 : ℝ) ^ d) ^ γ * (2 : ℝ) ^ d) * (C_comb * A_ext) * (8 : ℝ) ^ n *
            (K_pos ^ (2 * γ) * K_pos ^ 2) * (Y_n ^ γ * Y_n) := by ring
      _ = C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * (C_comb * A_ext) * (8 : ℝ) ^ n *
            K_pos ^ (2 + 2 * γ) * Y_n ^ (1 + γ) := by rw [h2d, hKp, hYp]
  have hpow_split : (4 * (2 : ℝ) ^ n / K_pos) ^ (2 * γ) =
      4 ^ (2 * γ) * (2 ^ (2 * γ)) ^ n * K_pos ^ (-(2 * γ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hK.le),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK.le,
      ← Real.rpow_neg hK.le, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
      mul_comm (n : ℝ) (2 * γ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hK_cancel : K_pos ^ (-(2 * γ)) * K_pos ^ (-2 : ℝ) * K_pos ^ (2 + 2 * γ) = 1 := by
    rw [← Real.rpow_add hK, ← Real.rpow_add hK]; norm_num
  have hstep_comb : (4 ^ (2 * γ) * (2 ^ (2 * γ)) ^ n * K_pos ^ (-(2 * γ))) *
        K_pos ^ (-2 : ℝ) *
        (C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * (C_comb * A_ext) * (8 : ℝ) ^ n *
          K_pos ^ (2 + 2 * γ) * Y_n ^ (1 + γ)) =
      C_DG * (2 ^ (2 * γ) * 8) ^ n * Y_n ^ (1 + γ) := by
    calc (4 ^ (2 * γ) * (2 ^ (2 * γ)) ^ n * K_pos ^ (-(2 * γ))) * K_pos ^ (-2 : ℝ) *
          (C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * (C_comb * A_ext) * (8 : ℝ) ^ n *
            K_pos ^ (2 + 2 * γ) * Y_n ^ (1 + γ))
        = C_DG * ((2 ^ (2 * γ)) ^ n * (8 : ℝ) ^ n) *
            (K_pos ^ (-(2 * γ)) * K_pos ^ (-2 : ℝ) * K_pos ^ (2 + 2 * γ)) *
            Y_n ^ (1 + γ) := by dsimp only [C_DG]; ring
      _ = C_DG * ((2 ^ (2 * γ)) ^ n * (8 : ℝ) ^ n) * 1 * Y_n ^ (1 + γ) := by
          rw [hK_cancel]
      _ = C_DG * (2 ^ (2 * γ) * 8) ^ n * Y_n ^ (1 + γ) := by rw [mul_one, ← mul_pow]
  calc Y_next ≤ (4 * (2 : ℝ) ^ n / K_pos) ^ (2 * γ) * K_pos ^ (-2 : ℝ) *
          ((volume.real (Metric.ball x₀ r'))⁻¹ *
            ∫ x in Metric.ball x₀ r', |g_n x| ^ (2 * (1 + γ))) := hY_next_le
    _ ≤ (4 ^ (2 * γ) * (2 ^ (2 * γ)) ^ n * K_pos ^ (-(2 * γ))) * K_pos ^ (-2 : ℝ) *
          (C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * (C_comb * A_ext) * (8 : ℝ) ^ n *
            K_pos ^ (2 + 2 * γ) * Y_n ^ (1 + γ)) := by
        rw [← hpow_split]; exact mul_le_mul_of_nonneg_left hsob_bd (by positivity)
    _ = C_DG * (2 ^ (2 * γ) * 8) ^ n * Y_n ^ (1 + γ) := hstep_comb

/-- **Elliptic De Giorgi smallness lemma**: if $w = s u_{\mathrm{fn}} + c$ ($s \in \{1, -1\}$)
for a bounded weak solution `IsEllipticWeakSol hadm D u_fn g_fn M_u M_g` on
$B(x_0, R_0) \subseteq D$
satisfies the exterior control $M_{\mathrm{ext}} \le A_{\mathrm{ext}} K_+$,
$\Phi(R_0) T_{\mathrm{ext}} \le A_{\mathrm{ext}} K_+$, and
$\Phi(R_0) M_g \le A_{\mathrm{ext}} K_+$ together with the small $L^2$ threshold
$\fint_{B(x_0, R_0)} w_+^2 \le \delta_{\mathrm{DG}} K_+^2$, then $w \le K_+$ a.e. on
$B(x_0, R_0 / 2)$. -/
theorem elliptic_degiorgi_smallness (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {A_ext : ℝ} (hA_ext : 1 ≤ A_ext) :
    ∃ δ_DG > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}
      {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
      {M_u M_g : ℝ}, IsEllipticWeakSol hadm D u_fn g_fn M_u M_g →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ R_ext s c K_pos M_ext T_ext : ℝ},
        (s = 1 ∨ s = -1) → 0 < R₀ → R₀ ≤ R_ext → Metric.ball x₀ R₀ ⊆ D →
        0 < K_pos → 0 ≤ M_ext → 0 ≤ T_ext →
        M_ext ≤ A_ext * K_pos →
        stableLikeScale β α R₀ * T_ext ≤ A_ext * K_pos →
        stableLikeScale β α R₀ * M_g ≤ A_ext * K_pos →
        (∀ᵐ y ∂volume, y ∈ Metric.ball x₀ R_ext → max (s * u_fn y + c) 0 ≤ M_ext) →
        (∀ x ∈ Metric.ball x₀ R₀,
          ∫ y in (Metric.ball x₀ R_ext)ᶜ,
            max (s * u_fn y + c) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_ext) →
        (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
            ∫ x in Metric.ball x₀ R₀, max (s * u_fn x + c) 0 ^ 2 ≤ δ_DG →
        ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R₀ / 2) → s * u_fn x + c ≤ K_pos := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hγ_pos : 0 < (α / 2) / (d : ℝ) := div_pos (half_pos hadm.alpha_pos) hd_pos
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hadm
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  obtain ⟨C_PS, hC_PS, hPS⟩ := exists_parabolic_sobolev hadm
  let γ : ℝ := (α / 2) / (d : ℝ)
  let C_comb : ℝ := ((2 * C_tail + 10 * C_cut) * 64 + 1) + 2 * (C_tail * 64 + 2) * 4
  let C_DG : ℝ := C_PS * ((2 : ℝ) ^ d) ^ (1 + γ) * 4 ^ (2 * γ) * (C_comb * A_ext)
  have hA_pos : 0 < A_ext := lt_of_lt_of_le zero_lt_one hA_ext
  have hC_comb : 0 < C_comb := by positivity
  have hC_DG : 0 < C_DG := by positivity
  let B_DG : ℝ := 2 ^ (2 * γ) * 8
  have hB_DG : 1 < B_DG := by
    have h2γ : (1 : ℝ) ≤ 2 ^ (2 * γ) := Real.one_le_rpow one_le_two (by positivity)
    dsimp only [B_DG]; linarith
  let δ_DG : ℝ := C_DG ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2))
  have hδ_DG : 0 < δ_DG := by positivity
  refine ⟨δ_DG, hδ_DG, fun {D u_fn g_fn M_u M_g} hsol
    {x₀ R₀ R_ext s c K_pos M_ext T_ext} hs hR₀ hR₀_ext hball_D hK hM_ext hT_ext
    hMext_bd hText_bd hMg_bd hv_ext hTail_bd hY0 ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s * u_fn x + c
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hw_m : Measurable w := (measurable_const.mul hsol.u_dom.1).add measurable_const
  let M_w : ℝ := M_u + |c|
  have hMw_nn : 0 ≤ M_w := add_nonneg hsol.M_u_nonneg (abs_nonneg _)
  have hw_bd : ∀ x, |w x| ≤ M_w := fun x ↦ by
    dsimp only [w, M_w]
    calc |s * u_fn x + c| ≤ |s * u_fn x| + |c| := abs_add_le _ _
      _ = 1 * |u_fn x| + |c| := by rw [abs_mul, hs_abs]
      _ ≤ M_u + |c| := by linarith [hsol.u_bound x]
  let r_rad : ℕ → ℝ := fun n ↦ R₀ * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1))
  let k_lvl : ℕ → ℝ := fun n ↦ K_pos * (1 - (1 / 2 : ℝ) ^ n)
  have hr_pos : ∀ n, R₀ / 2 < r_rad n := fun n ↦ by
    dsimp only [r_rad]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    nlinarith
  have hk_le : ∀ n, k_lvl n ≤ K_pos := fun n ↦ by
    dsimp only [k_lvl]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  have hB0_pos : 0 < volume.real (Metric.ball x₀ R₀) := by
    rw [volume_real_ball_eq d x₀ hR₀]
    exact mul_pos (pow_pos hR₀ d) (volume_real_unitBall_pos d)
  let Y : ℕ → ℝ := fun n ↦
    (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
      ∫ x in Metric.ball x₀ (r_rad n), max (w x - k_lvl n) 0 ^ 2
  have hY_nn : ∀ n, 0 ≤ Y n := fun n ↦
    mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hB0_pos.le))
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hY_step : ∀ n, Y (n + 1) ≤ C_DG * B_DG ^ n * Y n ^ (1 + γ) := fun n ↦
    elliptic_degiorgi_step hadm hC_tail hC_cut hC_PS hA_ext htail hcut_e hPS hsol
      hs hR₀ hR₀_ext hball_D hK hM_ext hT_ext hMext_bd hText_bd hMg_bd hv_ext hTail_bd n
  have hY0_lt : Y 0 ≤ C_DG ^ (-(1 / γ)) * B_DG ^ (-(1 / γ ^ 2)) := by
    have hr0 : r_rad 0 = R₀ := by dsimp only [r_rad]; norm_num
    have hk0 : k_lvl 0 = 0 := by dsimp only [k_lvl]; norm_num
    have hY0_eq : Y 0 = (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ x in Metric.ball x₀ R₀, max (w x) 0 ^ 2 := by
      dsimp only [Y]; rw [hr0, hk0]; simp only [sub_zero]
    rwa [hY0_eq]
  have htend : Tendsto Y atTop (𝓝 0) :=
    degiorgi_iteration_tendsto_zero hC_DG hB_DG hγ_pos hY_nn hY_step hY0_lt
  let I_end : ℝ := ∫ x in Metric.ball x₀ (R₀ / 2), max (w x - K_pos) 0 ^ 2
  have hI_le_Y :
      ∀ n, (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ * I_end ≤ Y n := fun n ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_m : Measurable (fun x ↦ max (w x - K_pos) 0 ^ 2) :=
      ((hw_m.sub measurable_const).max measurable_const).pow_const 2
    have h_m_n : Measurable (fun x ↦ max (w x - k_lvl n) 0 ^ 2) :=
      ((hw_m.sub measurable_const).max measurable_const).pow_const 2
    have hi_n : IntegrableOn (fun x ↦ max (w x - k_lvl n) 0 ^ 2)
        (Metric.ball x₀ (r_rad n)) volume :=
      (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
        (C := (M_w + |k_lvl n|) ^ 2)).mono' h_m_n.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : max (w x - k_lvl n) 0 ≤ M_w + |k_lvl n| :=
            max_le (sub_eq_add_neg (w x) (k_lvl n) ▸
                add_le_add ((le_abs_self (w x)).trans (hw_bd x)) (neg_le_abs (k_lvl n)))
              (add_nonneg hMw_nn (abs_nonneg _))
          exact pow_le_pow_left₀ (le_max_right _ _) hle 2)
    have hmono1 : I_end ≤ ∫ x in Metric.ball x₀ (R₀ / 2), max (w x - k_lvl n) 0 ^ 2 := by
      refine setIntegral_mono_on
        (hi_n.mono_set (Metric.ball_subset_ball (hr_pos n).le) |>.mono'
          h_m.aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (le_max_right _ _)
              (max_le_max (sub_le_sub_left (hk_le n) _) le_rfl) 2))
        (hi_n.mono_set (Metric.ball_subset_ball (hr_pos n).le))
        Metric.isOpen_ball.measurableSet fun x _ ↦
        pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left (hk_le n) _) le_rfl) 2
    exact hmono1.trans (setIntegral_mono_set hi_n (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Metric.ball_subset_ball (hr_pos n).le).eventuallySubset)
  have hI_le0 : (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ * I_end ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hI_le_Y)
  have hI_nn : 0 ≤ I_end :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  have hI_eq0 : I_end = 0 := by
    have hcoeff : 0 < (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ := by positivity
    nlinarith
  have hi_end :
      IntegrableOn (fun x ↦ max (w x - K_pos) 0 ^ 2) (Metric.ball x₀ (R₀ / 2)) volume :=
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      (C := (M_w + |K_pos|) ^ 2)).mono'
      (((hw_m.sub measurable_const).max measurable_const).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : max (w x - K_pos) 0 ≤ M_w + |K_pos| :=
          max_le (sub_eq_add_neg (w x) K_pos ▸
              add_le_add ((le_abs_self (w x)).trans (hw_bd x)) (neg_le_abs K_pos))
            (add_nonneg hMw_nn (abs_nonneg _))
        exact pow_le_pow_left₀ (le_max_right _ _) hle 2)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sq_nonneg _) hi_end).mp hI_eq0
  have hae0' : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R₀ / 2))),
      max (w x - K_pos) 0 ^ 2 = 0 := hae0
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae0'
  filter_upwards [hae0'] with x hx_fun hx
  have hsq0 : max (w x - K_pos) 0 ^ 2 = 0 := hx_fun hx
  have hmax0 : max (w x - K_pos) 0 = 0 := sq_eq_zero_iff.mp hsq0
  have hsub0 : w x - K_pos ≤ 0 := by linarith [le_max_left (w x - K_pos) 0]
  linarith

end EllipticDeGiorgi

end ProbabilityTheory
