module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticLogDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elliptic Hölder Oscillation Decay

Establishes the (under standard Lean axioms) scale-invariant geometric Hölder oscillation decay
(`exists_elliptic_holder_oscillation`) for bounded elliptic weak solutions
`IsEllipticWeakSol hadm D u_fn g_fn M_u M_g` on Euclidean open domains $D \subseteq \mathbb{R}^d$
($d \ge 1$).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section EllipticOscillation

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma geom_sum_half_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - j) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n + 1 - j) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [Nat.sub_add_comm hjn.le, pow_succ']
    rw [hsplit, Nat.add_sub_cancel_left, pow_one]
    linarith

private lemma elliptic_holder_step (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail C_cut C_P δ_DG δ_bad θ_ε η_osc σ : ℝ}
    (hC_tail : 0 < C_tail) (hC_cut : 0 < C_cut) (hC_P : 0 < C_P)
    (hδ_bad : 0 < δ_bad) (hδ_bad_eq : δ_bad = δ_DG / 4)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
        C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    (hP : ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, Measurable v →
      (∃ M_v, ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) →
        let B := Metric.ball y₀ r
        let φ := tentCutoff y₀ r
        let M_φ := ∫ x in B, φ x ^ 2
        let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
        let vbar : ℝ := ∫ x in B, ρ x * v x
        ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2) ≤
          ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
            ∫⁻ z in B ×ˢ B,
              ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
                stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume))
    (hDG : ∀ {D : Set (EuclideanSpace ℝ (Fin d))}
      {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ} {M_u M_g : ℝ},
      IsEllipticWeakSol hadm D u_fn g_fn M_u M_g →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ R_ext s c K_pos M_ext T_ext : ℝ},
        s = 1 ∨ s = -1 → 0 < R₀ → R₀ ≤ R_ext → Metric.ball x₀ R₀ ⊆ D →
        0 < K_pos → 0 ≤ M_ext → 0 ≤ T_ext →
        M_ext ≤ 2 * K_pos → stableLikeScale β α R₀ * T_ext ≤ 2 * K_pos →
        stableLikeScale β α R₀ * M_g ≤ 2 * K_pos →
        (∀ᵐ y ∂volume, y ∈ Metric.ball x₀ R_ext → max (s * u_fn y + c) 0 ≤ M_ext) →
        (∀ x ∈ Metric.ball x₀ R₀,
          ∫ y in (Metric.ball x₀ R_ext)ᶜ,
            max (s * u_fn y + c) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_ext) →
        (K_pos ^ 2 * volume.real (Metric.ball x₀ R₀))⁻¹ *
            ∫ x in Metric.ball x₀ R₀, max (s * u_fn x + c) 0 ^ 2 ≤ δ_DG →
        ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R₀ / 2) → s * u_fn x + c ≤ K_pos)
    (hθε_pos : 0 < θ_ε)
    (hθε_eq : θ_ε = min (1 / 4) ((1 / 2) * Real.exp
      (-(Real.sqrt (2 * (C_P * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        tentCutoffMass d) * 16 * (32 * C_cut + 2 * C_tail + 2)) /
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
          (16 * (4 : ℝ) ^ d * tentCutoffMass d))) +
        Real.sqrt ((C_P * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
          tentCutoffMass d) * 16 * (32 * C_cut + 2 * C_tail + 2)) /
          ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
            (16 * (4 : ℝ) ^ d * tentCutoffMass d)) * δ_bad))))))
    (hη_eq : η_osc = θ_ε / 4) (h1mη_pos : 0 < 1 - η_osc) (h1mη_lt1 : 1 - η_osc < 1)
    (hσ_ge32 : 32 ≤ σ) (hσ_pos : 0 < σ) (hσ_ratio : σ ^ (-α) ≤ (1 - η_osc) / 2)
    (hσ_tail1 : C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) ≤ θ_ε / 24)
    (hσ_tail2 : C_tail * (16 / σ) ^ α ≤ 1 / 4)
    {D : Set (EuclideanSpace ℝ (Fin d))} {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {M_u M_g : ℝ} (hsol : IsEllipticWeakSol hadm D u_fn g_fn M_u M_g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hball_D : Metric.ball x₀ R₀ ⊆ D)
    (n : ℕ) (m_seq M_seq : ℕ → ℝ) :
    let R_rad : ℕ → ℝ := fun j ↦ R₀ / σ ^ j
    let ω_init : ℝ := 2 * M_u + (8 / θ_ε) * stableLikeScale β α R₀ * M_g
    let M₀_init : ℝ := M_u + (8 / θ_ε) * stableLikeScale β α R₀ * M_g
    m_seq 0 = -M_u → M_seq 0 = M₀_init →
    (∀ j ≤ n, m_seq j ≤ M_seq j) →
    (∀ j ≤ n, M_seq j - m_seq j ≤ (1 - η_osc) ^ j * ω_init) →
    (∀ j k, j ≤ k → k ≤ n → m_seq j ≤ m_seq k ∧ M_seq k ≤ M_seq j) →
    (∀ j ≤ n, ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R_rad j) →
      m_seq j ≤ u_fn x ∧ u_fn x ≤ M_seq j) →
    ∃ m_next M_next : ℝ,
      m_seq n ≤ m_next ∧ m_next ≤ M_next ∧ M_next ≤ M_seq n ∧
      M_next - m_next ≤ (1 - η_osc) ^ (n + 1) * ω_init ∧
      (∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R_rad (n + 1)) →
        m_next ≤ u_fn x ∧ u_fn x ≤ M_next) := by
  intro R_rad ω_init M₀_init hm0 hM0 hmM_le hω_bd hmono_n hmM_ae
  let m_n : ℝ := m_seq n
  let M_n : ℝ := M_seq n
  let ω_n : ℝ := M_n - m_n
  by_cases h_already : ω_n ≤ (1 - η_osc) ^ (n + 1) * ω_init
  · refine ⟨m_n, M_n, le_rfl, hmM_le n le_rfl, le_rfl, h_already, ?_⟩
    filter_upwards [hmM_ae n le_rfl] with x hxmem hx
    exact hxmem (Metric.ball_subset_ball (by
      dsimp only [R_rad]
      exact div_le_div_of_nonneg_left hR₀.le (pow_pos hσ_pos n)
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ n))) hx)
  push Not at h_already
  have hω_init_nn : 0 ≤ ω_init := by
    dsimp only [ω_init]
    have := hsol.M_u_nonneg; have := hsol.M_g_nonneg
    have := stableLikeScale_nonneg β α R₀; positivity
  have hω_zero : 0 < ω_n :=
    lt_of_le_of_lt (mul_nonneg (pow_nonneg h1mη_pos.le _) hω_init_nn) h_already
  let r₀ : ℝ := 2 * R_rad (n + 1)
  have hr₀ : 0 < r₀ := by dsimp only [r₀, R_rad]; positivity
  have hR_pos : ∀ j, 0 < R_rad j := fun j ↦ div_pos hR₀ (pow_pos hσ_pos j)
  have h8r0_le : 8 * r₀ ≤ R_rad n := by
    have h1 : 8 * r₀ = (16 / σ) * R_rad n := by
      dsimp only [r₀, R_rad]
      rw [pow_succ]
      field_simp [hσ_pos.ne', (pow_pos hσ_pos n).ne']
      ring
    rw [h1]
    have h16σ : 16 / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
    nlinarith [hR_pos n]
  have h4r0_sub_Rn : 4 * r₀ ≤ R_rad n / 2 := by linarith
  have hRn_le_R0 : R_rad n ≤ R₀ := by
    dsimp only [R_rad]; exact div_le_self hR₀.le (one_le_pow₀ (by linarith))
  have h4r0_sub_D : Metric.ball x₀ (4 * r₀) ⊆ D :=
    (Metric.ball_subset_ball (by linarith)).trans hball_D
  let H : ℝ := ω_n / 2
  have hH : 0 < H := half_pos hω_zero
  let ε₀ : ℝ := θ_ε * H
  have hε₀ : 0 < ε₀ := mul_pos hθε_pos hH
  have hω_n_pow : (1 - η_osc) ^ n * ω_init ≤ 2 * ω_n := by
    have h1 : (1 - η_osc) ^ n * ω_init ≤ (1 - η_osc)⁻¹ * ω_n := by
      have heq : (1 - η_osc) ^ n * ω_init =
          (1 - η_osc)⁻¹ * ((1 - η_osc) ^ (n + 1) * ω_init) := by
        rw [pow_succ']
        field_simp [h1mη_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left h_already.le (inv_nonneg.mpr h1mη_pos.le)
    have hinv_le : (1 - η_osc)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1mη_pos]
      have hη_le : η_osc ≤ 1 / 16 := by
        rw [hη_eq, hθε_eq]
        exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans_eq (by norm_num)
      linarith only [hη_le]
    exact h1.trans (mul_le_mul_of_nonneg_right hinv_le hω_zero.le)
  have hΦ_Mg_ε : stableLikeScale β α (4 * r₀) * M_g ≤ ε₀ / 2 := by
    have hΦ_le : stableLikeScale β α (4 * r₀) ≤ stableLikeScale β α (R_rad n) :=
      stableLikeScale_le_of_le β hadm.alpha_pos hadm.alpha_lt_two (by positivity)
        (by linarith)
    have hΦ_div : stableLikeScale β α (R_rad n) / stableLikeScale β α R₀ ≤
        (R_rad n / R₀) ^ α :=
      stableLikeScale_div_le_rpow β hadm.alpha_pos hadm.alpha_lt_two (hR_pos n) hRn_le_R0
    have hR_ratio : (R_rad n / R₀) ^ α = (σ ^ (-α)) ^ n := by
      dsimp only [R_rad]
      rw [div_div_cancel_left₀ hR₀.ne', Real.inv_rpow (pow_nonneg hσ_pos.le _),
        ← Real.rpow_natCast σ n, ← Real.rpow_mul hσ_pos.le,
        ← Real.rpow_neg hσ_pos.le,
        ← Real.rpow_natCast (σ ^ (-α)) n, ← Real.rpow_mul hσ_pos.le]
      congr 1; ring
    have hpow_le : (σ ^ (-α)) ^ n ≤ (1 - η_osc) ^ n :=
      pow_le_pow_left₀ (Real.rpow_nonneg hσ_pos.le _) (hσ_ratio.trans (by linarith)) n
    have hΦ0_pos : 0 < stableLikeScale β α R₀ := stableLikeScale_pos β α hR₀
    have hΦn_le : stableLikeScale β α (4 * r₀) ≤
        (1 - η_osc) ^ n * stableLikeScale β α R₀ := by
      calc stableLikeScale β α (4 * r₀) ≤ stableLikeScale β α (R_rad n) := hΦ_le
        _ = (stableLikeScale β α (R_rad n) / stableLikeScale β α R₀) *
              stableLikeScale β α R₀ := (div_mul_cancel₀ _ hΦ0_pos.ne').symm
        _ ≤ (R_rad n / R₀) ^ α * stableLikeScale β α R₀ :=
            mul_le_mul_of_nonneg_right hΦ_div hΦ0_pos.le
        _ = (σ ^ (-α)) ^ n * stableLikeScale β α R₀ := by rw [hR_ratio]
        _ ≤ (1 - η_osc) ^ n * stableLikeScale β α R₀ :=
            mul_le_mul_of_nonneg_right hpow_le hΦ0_pos.le
    calc stableLikeScale β α (4 * r₀) * M_g
        ≤ ((1 - η_osc) ^ n * stableLikeScale β α R₀) * M_g :=
          mul_le_mul_of_nonneg_right hΦn_le hsol.M_g_nonneg
      _ = (θ_ε / 8) * (1 - η_osc) ^ n * ((8 / θ_ε) * stableLikeScale β α R₀ * M_g) := by
          field_simp [hθε_pos.ne']
      _ ≤ (θ_ε / 8) * (1 - η_osc) ^ n * ω_init := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [ω_init]; linarith [hsol.M_u_nonneg]
      _ = (θ_ε / 8) * ((1 - η_osc) ^ n * ω_init) := by ring
      _ ≤ (θ_ε / 8) * (2 * ω_n) := mul_le_mul_of_nonneg_left hω_n_pow (by positivity)
      _ = ε₀ / 2 := by dsimp only [ε₀, H]; ring
  let m' : ℕ → ℝ := fun j ↦ if j ≤ n then m_seq j else m_n
  let M' : ℕ → ℝ := fun j ↦ if j ≤ n then M_seq j else M_n
  have hm'_eq : ∀ j ≤ n, m' j = m_seq j := fun j hj ↦ by simp only [m', hj, ↓reduceIte]
  have hM'_eq : ∀ j ≤ n, M' j = M_seq j := fun j hj ↦ by simp only [M', hj, ↓reduceIte]
  have hm'M'_univ : ∀ y, m' 0 ≤ u_fn y ∧ u_fn y ≤ M' 0 := fun y ↦ by
    rw [hm'_eq 0 (Nat.zero_le n), hM'_eq 0 (Nat.zero_le n), hm0, hM0]
    have hbd := abs_le.mp (hsol.u_bound y)
    refine ⟨hbd.1, hbd.2.trans ?_⟩
    dsimp only [M₀_init]
    have hterm : 0 ≤ 8 / θ_ε * stableLikeScale β α R₀ * M_g :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hθε_pos.le)
        (stableLikeScale_nonneg β α R₀)) hsol.M_g_nonneg
    linarith only [hterm]
  have hmono' : ∀ j k, j ≤ k → m' j ≤ m' k ∧ M' k ≤ M' j := fun j k hjk ↦ by
    by_cases hk : k ≤ n
    · rw [hm'_eq j (hjk.trans hk), hm'_eq k hk, hM'_eq j (hjk.trans hk), hM'_eq k hk]
      exact hmono_n j k hjk hk
    · by_cases hj : j ≤ n
      · simp only [m', M', hj, hk, ↓reduceIte]
        exact hmono_n j n hj le_rfl
      · simp only [m', M', hj, hk, ↓reduceIte]
        exact ⟨le_rfl, le_rfl⟩
  have hmM' : ∀ j, ∀ᵐ y ∂volume, y ∈ Metric.ball x₀ (R_rad j) →
      m' j ≤ u_fn y ∧ u_fn y ≤ M' j := fun j ↦ by
    by_cases hj : j ≤ n
    · filter_upwards [hmM_ae j hj] with y hy hyb
      rw [hm'_eq j hj, hM'_eq j hj]; exact hy hyb
    · filter_upwards [hmM_ae n le_rfl] with y hy hyb
      simp only [m', M', hj, ↓reduceIte]
      exact hy (Metric.ball_subset_ball (by
        dsimp only [R_rad]
        exact div_le_div_of_nonneg_left hR₀.le (pow_pos hσ_pos n)
          (pow_le_pow_right₀ (by linarith) (by omega))) hyb)
  have hm_le_M' : ∀ j, m' j ≤ M' j := fun j ↦ by
    by_cases hj : j ≤ n
    · rw [hm'_eq j hj, hM'_eq j hj]; exact hmM_le j hj
    · simp only [m', M', hj, ↓reduceIte]; exact hmM_le n le_rfl
  let T_neg : ℝ := (M' 0 - m' 0) * (C_tail / stableLikeScale β α (R_rad 0 / 2)) +
    ∑ j ∈ Finset.range n, (M' j - m' j) * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2))
  have hTneg_nn : 0 ≤ T_neg := by
    dsimp only [T_neg]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr (hm_le_M' 0))
      (div_nonneg hC_tail.le (stableLikeScale_nonneg _ _ _)))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hm_le_M' j))
        (div_nonneg hC_tail.le (stableLikeScale_nonneg _ _ _)))
  have hΦ_Tneg : stableLikeScale β α (4 * r₀) * T_neg ≤ ε₀ / 2 := by
    have hscale_div : ∀ k ≤ n,
        stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_rad k / 2) ≤
          16 ^ α * (σ ^ (-α)) ^ (n + 1 - k) := fun k hk ↦ by
      have hposk : 0 < R_rad k / 2 := half_pos (hR_pos k)
      have hle_k : 4 * r₀ ≤ R_rad k / 2 := by
        have h1 : 4 * r₀ = (16 / σ ^ (n + 1 - k)) * (R_rad k / 2) := by
          dsimp only [r₀, R_rad]
          have hpow : σ ^ (n + 1) = σ ^ k * σ ^ (n + 1 - k) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow]
          field_simp [hσ_pos.ne', (pow_pos hσ_pos k).ne', (pow_pos hσ_pos (n + 1 - k)).ne']
          ring
        have h16_le : 16 / σ ^ (n + 1 - k) ≤ 1 := by
          rw [div_le_one (pow_pos hσ_pos _)]
          calc (16 : ℝ) ≤ 32 := by norm_num
            _ ≤ σ ^ 1 := by rw [pow_one]; exact hσ_ge32
            _ ≤ σ ^ (n + 1 - k) := pow_le_pow_right₀ (by linarith) (by omega)
        rw [h1]; nlinarith
      have hd := stableLikeScale_div_le_rpow β hadm.alpha_pos hadm.alpha_lt_two
        (by positivity : 0 < 4 * r₀) hle_k
      have hratio : (4 * r₀) / (R_rad k / 2) = 16 * (σ⁻¹) ^ (n + 1 - k) := by
        dsimp only [r₀, R_rad]
        have hpow : σ ^ (n + 1) = σ ^ k * σ ^ (n + 1 - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, inv_pow]
        field_simp [hσ_pos.ne', (pow_pos hσ_pos k).ne', (pow_pos hσ_pos (n + 1 - k)).ne']
        ring
      have hrpow_rhs : ((4 * r₀) / (R_rad k / 2)) ^ α =
          16 ^ α * (σ ^ (-α)) ^ (n + 1 - k) := by
        rw [hratio, Real.mul_rpow (by norm_num) (pow_nonneg (inv_nonneg.mpr hσ_pos.le) _),
          ← Real.rpow_natCast (σ⁻¹) (n + 1 - k),
          ← Real.rpow_mul (inv_nonneg.mpr hσ_pos.le),
          mul_comm (↑(n + 1 - k)) α, Real.rpow_mul (inv_nonneg.mpr hσ_pos.le),
          Real.rpow_natCast, Real.inv_rpow hσ_pos.le, ← Real.rpow_neg hσ_pos.le]
      exact hd.trans_eq hrpow_rhs
    have hterm0 : stableLikeScale β α (4 * r₀) *
        ((M' 0 - m' 0) * (C_tail / stableLikeScale β α (R_rad 0 / 2))) ≤
        2 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n := by
      have h0_eq : M' 0 - m' 0 = ω_init := by
        rw [hm'_eq 0 (Nat.zero_le n), hM'_eq 0 (Nat.zero_le n), hm0, hM0]
        dsimp only [M₀_init, ω_init]; ring
      have hpow_split : (σ ^ (-α)) ^ (n + 1) = σ ^ (-α) * (σ ^ (-α)) ^ n := by
        rw [pow_succ']
      have hratio_n : (σ ^ (-α)) ^ n ≤ (1 - η_osc) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg hσ_pos.le _) (hσ_ratio.trans (by linarith)) n
      have hsd := hscale_div 0 (Nat.zero_le n)
      rw [Nat.sub_zero, hpow_split] at hsd
      have heq_mul : stableLikeScale β α (4 * r₀) *
          ((M' 0 - m' 0) * (C_tail / stableLikeScale β α (R_rad 0 / 2))) =
          C_tail * (M' 0 - m' 0) *
            (stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_rad 0 / 2)) := by ring
      rw [heq_mul]
      calc C_tail * (M' 0 - m' 0) *
            (stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_rad 0 / 2))
          ≤ C_tail * ω_init * (16 ^ α * (σ ^ (-α) * (σ ^ (-α)) ^ n)) := by
            rw [h0_eq]
            exact mul_le_mul_of_nonneg_left hsd (mul_nonneg hC_tail.le hω_init_nn)
        _ ≤ C_tail * ω_init * (16 ^ α * (σ ^ (-α) * (1 - η_osc) ^ n)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_n
                (Real.rpow_nonneg hσ_pos.le _)) (Real.rpow_nonneg (by norm_num) _))
              (mul_nonneg hC_tail.le hω_init_nn)
        _ = C_tail * 16 ^ α * σ ^ (-α) * ((1 - η_osc) ^ n * ω_init) := by ring
        _ ≤ C_tail * 16 ^ α * σ ^ (-α) * (2 * ω_n) :=
            mul_le_mul_of_nonneg_left hω_n_pow
              (mul_nonneg (mul_nonneg hC_tail.le (Real.rpow_nonneg (by norm_num) _))
                (Real.rpow_nonneg hσ_pos.le _))
        _ ≤ 2 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n := by
            have hle_div : σ ^ (-α) ≤ σ ^ (-α) / (1 - η_osc) :=
              le_div_self (Real.rpow_nonneg hσ_pos.le _) h1mη_pos h1mη_lt1.le
            have hmul : σ ^ (-α) * (2 * C_tail * 16 ^ α * ω_n) ≤
                (σ ^ (-α) / (1 - η_osc)) * (2 * C_tail * 16 ^ α * ω_n) :=
              mul_le_mul_of_nonneg_right hle_div
                (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC_tail.le)
                  (Real.rpow_nonneg (by norm_num) _)) hω_zero.le)
            calc C_tail * 16 ^ α * σ ^ (-α) * (2 * ω_n)
                = σ ^ (-α) * (2 * C_tail * 16 ^ α * ω_n) := by ring
              _ ≤ (σ ^ (-α) / (1 - η_osc)) * (2 * C_tail * 16 ^ α * ω_n) := hmul
              _ = 2 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n := by ring
    have hterm_j : ∀ j ∈ Finset.range n,
        stableLikeScale β α (4 * r₀) *
          ((M' j - m' j) * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2))) ≤
        4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n * (1 / 2 : ℝ) ^ (n - j) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hj_le : j ≤ n := hjn.le
      have hj1_le : j + 1 ≤ n := hjn
      have hsd := hscale_div (j + 1) hj1_le
      have hsub_eq : n + 1 - (j + 1) = n - j := by omega
      rw [hsub_eq] at hsd
      have hωj : M' j - m' j ≤ (1 - η_osc) ^ j * ω_init := by
        rw [hm'_eq j hj_le, hM'_eq j hj_le]; exact hω_bd j hj_le
      have hωj_bd : (1 - η_osc) ^ j * ω_init ≤ 2 * (1 - η_osc)⁻¹ ^ (n - j) * ω_n := by
        have hpow_id : (1 - η_osc) ^ n = (1 - η_osc) ^ j * (1 - η_osc) ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hj_le]
        have h1 : (1 - η_osc) ^ j * ω_init = (1 - η_osc)⁻¹ ^ (n - j) *
            ((1 - η_osc) ^ n * ω_init) := by
          rw [hpow_id, inv_pow]
          field_simp [(pow_pos h1mη_pos (n - j)).ne']
        rw [h1]
        calc (1 - η_osc)⁻¹ ^ (n - j) * ((1 - η_osc) ^ n * ω_init)
            ≤ (1 - η_osc)⁻¹ ^ (n - j) * (2 * ω_n) :=
              mul_le_mul_of_nonneg_left hω_n_pow (pow_nonneg (inv_nonneg.mpr h1mη_pos.le) _)
          _ = 2 * (1 - η_osc)⁻¹ ^ (n - j) * ω_n := by ring
      have hωj_le : M' j - m' j ≤ 2 * (1 - η_osc)⁻¹ ^ (n - j) * ω_n := hωj.trans hωj_bd
      have hratio_ge : σ ^ (-α) / (1 - η_osc) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right hσ_ratio h1mη_pos.le).trans_eq (by
          field_simp [h1mη_pos.ne'])
      have hpow_ge : (σ ^ (-α) / (1 - η_osc)) ^ (n - j) ≤
          (σ ^ (-α) / (1 - η_osc)) * (1 / 2 : ℝ) ^ (n - 1 - j) := by
        have hsub1 : n - j = (n - 1 - j) + 1 := by omega
        rw [hsub1, pow_succ']
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hσ_pos.le _) h1mη_pos.le)
            hratio_ge _)
          (div_nonneg (Real.rpow_nonneg hσ_pos.le _) h1mη_pos.le)
      have h2pow : (1 / 2 : ℝ) ^ (n - 1 - j) = 2 * (1 / 2 : ℝ) ^ (n - j) := by
        have hsub1 : n - j = (n - 1 - j) + 1 := by omega
        rw [hsub1, pow_succ']; ring
      have hc2_nn : 0 ≤ 2 * (1 - η_osc)⁻¹ ^ (n - j) * ω_n :=
        mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.mpr h1mη_pos.le) _))
          hω_zero.le
      have hcoef2_nn : 0 ≤ 2 * C_tail * 16 ^ α * ω_n :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC_tail.le)
          (Real.rpow_nonneg (by norm_num) _)) hω_zero.le
      rw [show stableLikeScale β α (4 * r₀) *
          ((M' j - m' j) * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2))) =
          C_tail * (M' j - m' j) *
            (stableLikeScale β α (4 * r₀) /
              stableLikeScale β α (R_rad (j + 1) / 2)) by ring]
      calc C_tail * (M' j - m' j) *
            (stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_rad (j + 1) / 2))
          ≤ C_tail * (2 * (1 - η_osc)⁻¹ ^ (n - j) * ω_n) *
              (16 ^ α * (σ ^ (-α)) ^ (n - j)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hωj_le hC_tail.le) hsd
              (div_nonneg (stableLikeScale_nonneg _ _ _) (stableLikeScale_nonneg _ _ _))
              (mul_nonneg hC_tail.le hc2_nn)
        _ = 2 * C_tail * 16 ^ α * ω_n * ((σ ^ (-α) / (1 - η_osc)) ^ (n - j)) := by
            rw [div_pow, inv_pow]; ring
        _ ≤ 2 * C_tail * 16 ^ α * ω_n *
              ((σ ^ (-α) / (1 - η_osc)) * (1 / 2 : ℝ) ^ (n - 1 - j)) :=
            mul_le_mul_of_nonneg_left hpow_ge hcoef2_nn
        _ = 4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n *
              (1 / 2 : ℝ) ^ (n - j) := by
            rw [h2pow]; ring
    have hsum_le : stableLikeScale β α (4 * r₀) *
        ∑ j ∈ Finset.range n,
          (M' j - m' j) * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2)) ≤
        4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n := by
      have hcoef4_nn : 0 ≤ 4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_tail.le)
          (Real.rpow_nonneg (by norm_num) _))
          (div_nonneg (Real.rpow_nonneg hσ_pos.le _) h1mη_pos.le)) hω_zero.le
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range n, stableLikeScale β α (4 * r₀) *
              ((M' j - m' j) * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2)))
          ≤ ∑ j ∈ Finset.range n,
              4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n *
                (1 / 2 : ℝ) ^ (n - j) :=
            Finset.sum_le_sum hterm_j
        _ = 4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n *
              ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - j) := by
            rw [← Finset.mul_sum]
        _ ≤ 4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n * 1 :=
            mul_le_mul_of_nonneg_left (geom_sum_half_le n) hcoef4_nn
        _ = _ := mul_one _
    calc stableLikeScale β α (4 * r₀) * T_neg
        = stableLikeScale β α (4 * r₀) *
            ((M' 0 - m' 0) * (C_tail / stableLikeScale β α (R_rad 0 / 2))) +
          stableLikeScale β α (4 * r₀) * ∑ j ∈ Finset.range n,
            (M' j - m' j) * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2)) := by
          dsimp only [T_neg]; rw [mul_add]
      _ ≤ 2 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n +
            4 * C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) * ω_n :=
          add_le_add hterm0 hsum_le
      _ = 6 * (C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc))) * ω_n := by ring
      _ ≤ 6 * (θ_ε / 24) * ω_n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_tail1 (by norm_num))
            hω_zero.le
      _ = ε₀ / 2 := by dsimp only [ε₀, H]; ring
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r₀
  have hB0_meas : MeasurableSet B₀ := by
    dsimp only [B₀]; exact Metric.isOpen_ball.measurableSet
  have hr0_le_4r0 : r₀ ≤ 4 * r₀ := le_mul_of_one_le_left hr₀.le (by norm_num)
  have B₀_sub_D : B₀ ⊆ D := (Metric.ball_subset_ball hr0_le_4r0).trans h4r0_sub_D
  let mid : ℝ := (m_n + M_n) / 2
  let A_pos : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ B₀ | mid ≤ u_fn x}
  let A_neg : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ B₀ | u_fn x ≤ mid}
  have hhalf_disj : volume.real B₀ / 2 ≤ volume.real A_pos ∨
      volume.real B₀ / 2 ≤ volume.real A_neg := by
    have hB0_sub_un : B₀ ⊆ A_pos ∪ A_neg := fun x hx ↦ by
      rcases le_total mid (u_fn x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have hun_le : volume B₀ ≤ volume A_pos + volume A_neg :=
      (measure_mono hB0_sub_un).trans (measure_union_le _ _)
    have hApos_fin : volume A_pos ≠ ⊤ :=
      ((measure_mono (sep_subset B₀ _)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
    have hAneg_fin : volume A_neg ≠ ⊤ :=
      ((measure_mono (sep_subset B₀ _)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
    have hreal : volume.real B₀ ≤ volume.real A_pos + volume.real A_neg := by
      simpa [Measure.real, ENNReal.toReal_add hApos_fin hAneg_fin] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hApos_fin, hAneg_fin⟩) hun_le
    by_contra hnot
    push Not at hnot
    linarith only [hreal, hnot.1, hnot.2]
  have hΦ_r0_4 : stableLikeScale β α r₀ ≤ stableLikeScale β α (4 * r₀) :=
    stableLikeScale_le_of_le β hadm.alpha_pos hadm.alpha_lt_two hr₀ hr0_le_4r0
  have h_apply_DG : ∀ (s c : ℝ),
      (s = 1 ∧ c = -m_n) ∨ (s = -1 ∧ c = M_n) →
      volume.real B₀ / 2 ≤ volume.real {x ∈ B₀ | H ≤ s * u_fn x + c} →
      ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R_rad (n + 1)) →
        ε₀ / 2 ≤ s * u_fn x + c := fun s c hc hhalf ↦ by
    have hs : s = 1 ∨ s = -1 := by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hdrop : volume.real {x ∈ B₀ | s * u_fn x + c ≤ θ_ε * H} ≤
        δ_bad * volume.real B₀ := by
      rw [hθε_eq]
      exact elliptic_log_density_drop hadm hC_tail hC_cut hC_P hδ_bad htail hcut_e hP
        hsol hs hr₀ h8r0_le h4r0_sub_D hH hTneg_nn
        (by
          have hsum : stableLikeScale β α (4 * r₀) * (T_neg + M_g) ≤ θ_ε * H := by
            have hε0' : ε₀ / 2 + ε₀ / 2 = θ_ε * H := by dsimp only [ε₀]; ring
            rw [mul_add]; linarith only [hΦ_Tneg, hΦ_Mg_ε, hε0']
          rwa [hθε_eq] at hsum)
        (by
          filter_upwards [hmM_ae n le_rfl] with y hy hyb
          obtain ⟨hlo, hhi⟩ := hy hyb
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [hlo, hhi])
        (fun x hx ↦ tail_integral_nested_decomp hadm hC_tail htail hsol.u_dom.1 hsol.u_bound
          hR₀ hσ_ge32 m' M' hm'M'_univ hmono' hmM' n s c
          (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [left; right] <;> simp [hm'_eq n le_rfl, hM'_eq n le_rfl] <;> rfl)
          hm_le_M' x hx)
        hhalf
    let T_ext : ℝ := T_neg + ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2))
    have hText_nn : 0 ≤ T_ext :=
      add_nonneg hTneg_nn (mul_nonneg hε₀.le
        (div_nonneg hC_tail.le (stableLikeScale_nonneg β α (R_rad n / 2))))
    have hΦ_Text : stableLikeScale β α r₀ * T_ext ≤ 2 * (ε₀ / 2) := by
      have h16 : (4 * r₀) / (R_rad n / 2) = 16 / σ := by
        dsimp only [r₀, R_rad]
        rw [pow_succ]
        field_simp [hσ_pos.ne', (pow_pos hσ_pos n).ne']
        ring
      have hdiv := stableLikeScale_div_le_rpow β hadm.alpha_pos hadm.alpha_lt_two
        (mul_pos (by norm_num) hr₀) h4r0_sub_Rn
      rw [h16] at hdiv
      have htail_eps : stableLikeScale β α (4 * r₀) *
          (ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2))) ≤ ε₀ / 4 := by
        calc stableLikeScale β α (4 * r₀) *
              (ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2)))
            = ε₀ * (C_tail * (stableLikeScale β α (4 * r₀) /
                stableLikeScale β α (R_rad n / 2))) := by ring
          _ ≤ ε₀ * (C_tail * (16 / σ) ^ α) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hC_tail.le) hε₀.le
          _ ≤ ε₀ * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hσ_tail2 hε₀.le
          _ = ε₀ / 4 := by ring
      calc stableLikeScale β α r₀ * T_ext
          ≤ stableLikeScale β α (4 * r₀) * T_ext :=
            mul_le_mul_of_nonneg_right hΦ_r0_4 hText_nn
        _ = stableLikeScale β α (4 * r₀) * T_neg +
              stableLikeScale β α (4 * r₀) *
                (ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2))) := by
            dsimp only [T_ext]; rw [mul_add]
        _ ≤ ε₀ / 2 + ε₀ / 4 := add_le_add hΦ_Tneg htail_eps
        _ ≤ 2 * (ε₀ / 2) := by linarith only [hε₀]
    have hr0_le_Rn : r₀ ≤ R_rad n :=
      (hr0_le_4r0.trans h4r0_sub_Rn).trans (half_le_self (hR_pos n).le)
    have hDG_res := hDG hsol (x₀ := x₀) (R₀ := r₀) (R_ext := R_rad n)
      (s := -s) (c := -c + ε₀) (K_pos := ε₀ / 2) (M_ext := ε₀) (T_ext := T_ext)
      (by rcases hs with rfl | rfl <;> [right; left] <;> norm_num)
      hr₀ hr0_le_Rn B₀_sub_D (half_pos hε₀) hε₀.le hText_nn
      (by ring_nf; exact le_rfl) hΦ_Text
      ((mul_le_mul_of_nonneg_right hΦ_r0_4 hsol.M_g_nonneg).trans
        (hΦ_Mg_ε.trans (by linarith only [hε₀])))
      (by
        filter_upwards [hmM_ae n le_rfl] with y hy hyb
        obtain ⟨hlo, hhi⟩ := hy hyb
        refine max_le ?_ hε₀.le
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [hlo, hhi])
      (fun x hx ↦ by
        have hx4 : x ∈ Metric.ball x₀ (4 * r₀) := Metric.ball_subset_ball hr0_le_4r0 hx
        have hT1 := tail_integral_nested_decomp hadm hC_tail htail hsol.u_dom.1 hsol.u_bound
          hR₀ hσ_ge32 m' M' hm'M'_univ hmono' hmM' n s c
          (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [left; right] <;> simp [hm'_eq n le_rfl, hM'_eq n le_rfl] <;> rfl)
          hm_le_M' x hx4
        have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff
        have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff
        have hcompl_sub : (Metric.ball x₀ (R_rad n))ᶜ ⊆
            (Metric.ball x (R_rad n / 2))ᶜ := fun y hy ↦ by
          rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy ⊢
          have hx_dist : ‖x - x₀‖ < R_rad n / 2 :=
            (Metric.mem_ball.mp hx4).trans_le h4r0_sub_Rn
          have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
            have : y - x₀ = (y - x) + (x - x₀) := by abel
            rw [this]; exact norm_add_le _ _
          linarith
        have hJ_int := (htail x (half_pos (hR_pos n))).1.mono_set hcompl_sub
        have hT2 : ∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
            ε₀ * stableLikeJumpKernel β α ψ κ x y ≤
            ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2)) := by
          calc ∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
                ε₀ * stableLikeJumpKernel β α ψ κ x y
              = ε₀ * ∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
                  stableLikeJumpKernel β α ψ κ x y := integral_const_mul _ _
            _ ≤ ε₀ * ∫ y in (Metric.ball x (R_rad n / 2))ᶜ,
                  stableLikeJumpKernel β α ψ κ x y :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_set
                  (htail x (half_pos (hR_pos n))).1
                  (ae_of_all _ fun y ↦ hJ_nn x y) hcompl_sub.eventuallySubset) hε₀.le
            _ ≤ ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2)) :=
                mul_le_mul_of_nonneg_left (htail x (half_pos (hR_pos n))).2 hε₀.le
        have hint_lhs : IntegrableOn (fun y ↦ max (-s * u_fn y + (-c + ε₀)) 0 *
            stableLikeJumpKernel β α ψ κ x y) (Metric.ball x₀ (R_rad n))ᶜ volume := by
          have hbd_c : ∀ y, max (-s * u_fn y + (-c + ε₀)) 0 ≤ M_u + |c| + ε₀ :=
            fun y ↦ by
              have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
              have h1 : -s * u_fn y + (-c + ε₀) ≤ |u_fn y| + |c| + ε₀ := by
                have hsu : -s * u_fn y ≤ |s * u_fn y| := by
                  simpa [neg_mul] using le_abs_self (-(s * u_fn y))
                rw [abs_mul, hs_abs, one_mul] at hsu
                linarith [neg_le_abs c]
              have hMu_nn : 0 ≤ M_u := hsol.M_u_nonneg
              exact max_le (by linarith [hsol.u_bound y]) (by positivity)
          refine (hJ_int.const_mul (M_u + |c| + ε₀)).mono'
            (((((measurable_const.mul hsol.u_dom.1).add measurable_const).max
              measurable_const).mul
              (hJ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hJ_nn x y))]
          exact mul_le_mul_of_nonneg_right (hbd_c y) (hJ_nn x y)
        have hint_rhs : IntegrableOn (fun y ↦ (max (-(s * u_fn y + c)) 0 + ε₀) *
            stableLikeJumpKernel β α ψ κ x y) (Metric.ball x₀ (R_rad n))ᶜ volume :=
          (((htail x (half_pos (hR_pos n))).1.mono_set hcompl_sub).const_mul _).mono'
            (((((((measurable_const.mul hsol.u_dom.1).add measurable_const).neg).max
              measurable_const).add measurable_const).mul
              (hJ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (le_max_right _ _) hε₀.le)
                (hJ_nn x y))]
              have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
              have h1 : max (-(s * u_fn y + c)) 0 + ε₀ ≤ M_u + |c| + ε₀ := by
                have h2 : -(s * u_fn y + c) ≤ |u_fn y| + |c| := by
                  calc -(s * u_fn y + c) ≤ |s * u_fn y + c| := neg_le_abs _
                    _ ≤ |s * u_fn y| + |c| := abs_add_le _ _
                    _ = |u_fn y| + |c| := by rw [abs_mul, hs_abs, one_mul]
                have hmax_le : max (-(s * u_fn y + c)) 0 ≤ M_u + |c| :=
                  max_le (by linarith [hsol.u_bound y]) (add_nonneg hsol.M_u_nonneg (abs_nonneg c))
                linarith
              exact mul_le_mul_of_nonneg_right h1 (hJ_nn x y))
        calc ∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
              max (-s * u_fn y + (-c + ε₀)) 0 * stableLikeJumpKernel β α ψ κ x y
            ≤ ∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
                (max (-(s * u_fn y + c)) 0 + ε₀) * stableLikeJumpKernel β α ψ κ x y := by
              refine setIntegral_mono_on hint_lhs hint_rhs
                Metric.isOpen_ball.measurableSet.compl fun y _ ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (hJ_nn x y)
              have heq : -s * u_fn y + (-c + ε₀) = -(s * u_fn y + c) + ε₀ := by ring
              rw [heq]
              exact max_le (add_le_add (le_max_left _ _) le_rfl)
                (by linarith [le_max_right (-(s * u_fn y + c)) 0])
          _ = (∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
                max (-(s * u_fn y + c)) 0 * stableLikeJumpKernel β α ψ κ x y) +
              (∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
                ε₀ * stableLikeJumpKernel β α ψ κ x y) := by
              simp_rw [add_mul]
              have hint1 : IntegrableOn (fun y ↦ max (-(s * u_fn y + c)) 0 *
                  stableLikeJumpKernel β α ψ κ x y) (Metric.ball x₀ (R_rad n))ᶜ volume := by
                refine (hJ_int.const_mul (M_u + |c|)).mono' ?_ ?_
                · exact (((((measurable_const.mul hsol.u_dom.1).add measurable_const).neg).max
                    measurable_const).mul (hJ_meas.comp
                    (measurable_const.prodMk measurable_id))).aestronglyMeasurable
                · refine ae_of_all _ fun y ↦ ?_
                  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hJ_nn x y))]
                  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
                  have h2 : max (-(s * u_fn y + c)) 0 ≤ M_u + |c| := by
                    have h3 : -(s * u_fn y + c) ≤ |u_fn y| + |c| := by
                      calc -(s * u_fn y + c) ≤ |s * u_fn y + c| := neg_le_abs _
                        _ ≤ |s * u_fn y| + |c| := abs_add_le _ _
                        _ = |u_fn y| + |c| := by rw [abs_mul, hs_abs, one_mul]
                    exact max_le (by linarith [hsol.u_bound y])
                      (add_nonneg hsol.M_u_nonneg (abs_nonneg _))
                  exact mul_le_mul_of_nonneg_right h2 (hJ_nn x y)
              exact integral_add hint1 (hJ_int.const_mul ε₀)
          _ ≤ T_neg + ε₀ * (C_tail / stableLikeScale β α (R_rad n / 2)) := by
              dsimp only [T_neg, R_rad]
              dsimp only [R_rad] at hT1 hT2
              exact add_le_add hT1 hT2)
      (by
        let E_bad : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ B₀ | s * u_fn x + c ≤ ε₀}
        have hEbad_meas : MeasurableSet E_bad := hB0_meas.inter
          (measurableSet_le ((measurable_const.mul hsol.u_dom.1).add measurable_const)
            measurable_const)
        have hB0_fin : volume B₀ ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
        have hEbad_fin : volume E_bad ≠ ⊤ :=
          ((measure_mono (sep_subset B₀ _)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
        have hB0_vol_pos : 0 < volume.real B₀ := by
          rw [volume_real_ball_eq d x₀ hr₀]
          exact mul_pos (pow_pos hr₀ d) (volume_real_unitBall_pos d)
        have h_m : Measurable (fun x ↦ max (-s * u_fn x + (-c + ε₀)) 0 ^ 2) :=
          (((measurable_const.mul hsol.u_dom.1).add measurable_const).max
            measurable_const).pow_const 2
        have hi_lhs :
            IntegrableOn (fun x ↦ max (-s * u_fn x + (-c + ε₀)) 0 ^ 2) B₀ volume := by
          refine (integrableOn_const hB0_fin (C := (M_u + |c| + ε₀) ^ 2)).mono'
            h_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
          have hbd_c : max (-s * u_fn x + (-c + ε₀)) 0 ≤ M_u + |c| + ε₀ := by
            have h1 : -s * u_fn x + (-c + ε₀) ≤ |u_fn x| + |c| + ε₀ := by
              have hsu : -s * u_fn x ≤ |s * u_fn x| := by
                simpa [neg_mul] using le_abs_self (-(s * u_fn x))
              rw [abs_mul, hs_abs, one_mul] at hsu
              linarith [neg_le_abs c]
            exact max_le (by linarith [hsol.u_bound x])
              (by linarith [hsol.M_u_nonneg, abs_nonneg c])
          exact pow_le_pow_left₀ (le_max_right _ _) hbd_c 2
        have hi_rhs : IntegrableOn (E_bad.indicator (fun _ ↦ ε₀ ^ 2)) B₀ volume :=
          (integrableOn_const hB0_fin (C := ε₀ ^ 2)).indicator hEbad_meas
        have hae_le : ∀ᵐ x ∂(volume.restrict B₀),
            max (-s * u_fn x + (-c + ε₀)) 0 ^ 2 ≤
              E_bad.indicator (fun _ ↦ ε₀ ^ 2) x := by
          have hae := hmM_ae n le_rfl
          rw [← ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae
          have hae_B0 := ae_restrict_of_ae_restrict_of_subset
            (Metric.ball_subset_ball (by linarith : r₀ ≤ R_rad n)) hae
          filter_upwards [ae_restrict_mem hB0_meas, hae_B0] with x hxB ⟨hlo, hhi⟩
          have hw_nn : 0 ≤ s * u_fn x + c := by
            rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
          have heq : -s * u_fn x + (-c + ε₀) = ε₀ - (s * u_fn x + c) := by ring
          rw [heq]
          by_cases hxbad : x ∈ E_bad
          · rw [Set.indicator_of_mem hxbad]
            have h0 : 0 ≤ ε₀ - (s * u_fn x + c) := by
              have := hxbad.2; linarith
            exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hε₀.le) 2
          · rw [Set.indicator_of_notMem hxbad]
            have hgt : ε₀ < s * u_fn x + c := by
              by_contra hle; exact hxbad ⟨hxB, not_lt.mp hle⟩
            rw [max_eq_right (by linarith), zero_pow two_ne_zero]
        have hint_le : ∫ x in B₀, max (-s * u_fn x + (-c + ε₀)) 0 ^ 2 ≤
            ε₀ ^ 2 * volume.real B₀ * δ_bad := by
          calc ∫ x in B₀, max (-s * u_fn x + (-c + ε₀)) 0 ^ 2
              ≤ ∫ x in B₀, E_bad.indicator (fun _ ↦ ε₀ ^ 2) x :=
                setIntegral_mono_ae_restrict hi_lhs hi_rhs hae_le
            _ = ∫ _ in E_bad, ε₀ ^ 2 := by
                rw [setIntegral_indicator hEbad_meas,
                  inter_eq_self_of_subset_right (sep_subset B₀ _)]
            _ = ε₀ ^ 2 * volume.real E_bad := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ε₀ ^ 2 * (δ_bad * volume.real B₀) :=
                mul_le_mul_of_nonneg_left hdrop (sq_nonneg _)
            _ = ε₀ ^ 2 * volume.real B₀ * δ_bad := by ring
        have hK_eq : (ε₀ / 2) ^ 2 * volume.real B₀ =
            (ε₀ ^ 2 * volume.real B₀) / 4 := by ring
        calc ((ε₀ / 2) ^ 2 * volume.real B₀)⁻¹ *
              ∫ x in B₀, max (-s * u_fn x + (-c + ε₀)) 0 ^ 2
            ≤ ((ε₀ / 2) ^ 2 * volume.real B₀)⁻¹ *
                (ε₀ ^ 2 * volume.real B₀ * δ_bad) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = 4 * δ_bad := by
              rw [hK_eq]
              have hne : ε₀ ^ 2 * volume.real B₀ ≠ 0 := by positivity
              field_simp [hne]
          _ = δ_DG := by rw [hδ_bad_eq]; ring)
    filter_upwards [hDG_res] with x hxmem hx
    have hx' : x ∈ Metric.ball x₀ (r₀ / 2) := by
      simpa only [r₀, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
    have hle := hxmem hx'
    linarith
  rcases hhalf_disj with hpos | hneg
  · have hlow := h_apply_DG 1 (-m_n) (Or.inl ⟨rfl, rfl⟩) (by
      have heq : {x ∈ B₀ | H ≤ 1 * u_fn x + -m_n} = A_pos := by
        ext x
        simp only [A_pos, mem_sep_iff, one_mul, H, ω_n, mid]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      rw [heq]; exact hpos)
    have hε_half : ε₀ / 2 = η_osc * ω_n := by dsimp only [ε₀, H]; rw [hη_eq]; ring
    have hle_ω : ε₀ / 2 ≤ ω_n := by
      rw [hε_half]
      exact mul_le_of_le_one_left hω_zero.le (by linarith [h1mη_pos, h1mη_lt1])
    refine ⟨m_n + ε₀ / 2, M_n, by linarith only [hε₀],
        by dsimp only [ω_n] at hle_ω; linarith only [hle_ω], le_rfl, ?_, ?_⟩
    · rw [show M_n - (m_n + ε₀ / 2) = (1 - η_osc) * ω_n by linarith only [hε_half]]
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hω_bd n le_rfl) h1mη_pos.le
    · filter_upwards [hlow, hmM_ae n le_rfl] with x h1 h2 hx
      have hxn : x ∈ Metric.ball x₀ (R_rad n) := Metric.ball_subset_ball (by
        dsimp only [R_rad]
        exact div_le_div_of_nonneg_left hR₀.le (pow_pos hσ_pos n)
          (pow_le_pow_right₀ (by linarith only [hσ_ge32]) (Nat.le_succ n))) hx
      exact ⟨by linarith only [h1 hx], (h2 hxn).2⟩
  · have hlow := h_apply_DG (-1) M_n (Or.inr ⟨rfl, rfl⟩) (by
      have heq : {x ∈ B₀ | H ≤ (-1) * u_fn x + M_n} = A_neg := by
        ext x
        simp only [A_neg, mem_sep_iff, neg_one_mul, H, ω_n, mid]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith only [h2]⟩
      rw [heq]; exact hneg)
    have hε_half : ε₀ / 2 = η_osc * ω_n := by dsimp only [ε₀, H]; rw [hη_eq]; ring
    have hle_ω : ε₀ / 2 ≤ ω_n := by
      rw [hε_half]
      exact mul_le_of_le_one_left hω_zero.le (by linarith only [h1mη_pos, h1mη_lt1])
    refine ⟨m_n, M_n - ε₀ / 2, le_rfl,
        by dsimp only [ω_n] at hle_ω; linarith only [hle_ω], by linarith only [hε₀], ?_, ?_⟩
    · rw [show M_n - ε₀ / 2 - m_n = (1 - η_osc) * ω_n by linarith only [hε_half]]
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hω_bd n le_rfl) h1mη_pos.le
    · filter_upwards [hlow, hmM_ae n le_rfl] with x h1 h2 hx
      have hxn : x ∈ Metric.ball x₀ (R_rad n) := Metric.ball_subset_ball (by
        dsimp only [R_rad]
        exact div_le_div_of_nonneg_left hR₀.le (pow_pos hσ_pos n)
          (pow_le_pow_right₀ (by linarith only [hσ_ge32]) (Nat.le_succ n))) hx
      exact ⟨(h2 hxn).1, by linarith only [h1 hx]⟩

/-- **Scale-invariant elliptic Hölder oscillation decay**: there exist $\theta_H \in (0, 1)$ and
$C_H > 0$ depending only on the admissible jump kernel such that for any bounded elliptic weak
solution `IsEllipticWeakSol hadm D u_fn g_fn M_u M_g` on $B(x_0, R_0) \subseteq D$ and any
$0 < r \le R_0$, there exist $m \le M$ holding a.e. on $B(x_0, r)$ with
$M - m \le C_H (r / R_0)^{\theta_H} (M_u + \Phi(R_0) M_g)$. -/
theorem exists_elliptic_holder_oscillation (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ θ_H ∈ Set.Ioo (0 : ℝ) 1, ∃ C_H > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}
      {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ} {M_u M_g : ℝ},
      IsEllipticWeakSol hadm D u_fn g_fn M_u M_g →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ},
        0 < R₀ → Metric.ball x₀ R₀ ⊆ D → ∀ {r : ℝ}, 0 < r → r ≤ R₀ →
      ∃ m M : ℝ, m ≤ M ∧
        M - m ≤ C_H * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g) ∧
        (∀ᵐ x ∂volume, x ∈ Metric.ball x₀ r → m ≤ u_fn x ∧ u_fn x ≤ M) := by
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hadm
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  obtain ⟨C_P, hC_P, hP⟩ := exists_weighted_nonlocal_poincare hadm
  obtain ⟨δ_DG, hδ_DG, hDG⟩ := elliptic_degiorgi_smallness hadm (A_ext := 2) (by norm_num)
  let δ_bad : ℝ := δ_DG / 4
  have hδ_bad : 0 < δ_bad := by dsimp only [δ_bad]; positivity
  let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hωd : 0 < ωd := volume_real_unitBall_pos d
  let C_log : ℝ := C_P * (ωd / tentCutoffMass d) * 16 * (32 * C_cut + 2 * C_tail + 2)
  let c_ρ : ℝ := ωd / (16 * (4 : ℝ) ^ d * tentCutoffMass d)
  let M_log : ℝ := Real.sqrt (2 * C_log / c_ρ) + Real.sqrt (C_log / (c_ρ * δ_bad))
  let θ_ε : ℝ := min (1 / 4) ((1 / 2) * Real.exp (-M_log))
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  have hC_log : 0 < C_log := by dsimp only [C_log]; positivity
  have hc_ρ : 0 < c_ρ := by dsimp only [c_ρ]; positivity
  have hθε_pos : 0 < θ_ε := lt_min (by norm_num) (by positivity)
  have hθε_le : θ_ε ≤ 1 / 4 := min_le_left _ _
  let η_osc : ℝ := θ_ε / 4
  have hη_pos : 0 < η_osc := by dsimp only [η_osc]; positivity
  have hη_le : η_osc ≤ 1 / 16 := by dsimp only [η_osc]; linarith
  have h1mη_pos : 0 < 1 - η_osc := by linarith
  have h1mη_lt1 : 1 - η_osc < 1 := by linarith
  let A_σ : ℝ := max (2 / (1 - η_osc))
    (max (24 * C_tail * 16 ^ α / (θ_ε * (1 - η_osc))) (4 * C_tail * 16 ^ α))
  have hA_σ : 0 < A_σ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let σ : ℝ := max 32 (max (A_σ ^ (1 / α)) (Real.exp (2 * (-Real.log (1 - η_osc)))))
  have hσ_ge32 : 32 ≤ σ := le_max_left _ _
  have hσ_pos : 0 < σ := by linarith
  have hσ_gt1 : 1 < σ := by linarith
  have hlogσ_pos : 0 < Real.log σ := Real.log_pos hσ_gt1
  have hσ_negα_le : σ ^ (-α) ≤ A_σ⁻¹ := by
    have hA_le_σ : A_σ ^ (1 / α) ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
    have hA_rpow : A_σ ≤ σ ^ α := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_σ.le _) hA_le_σ hadm.alpha_pos.le
      rwa [← Real.rpow_mul hA_σ.le, one_div_mul_cancel hadm.alpha_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hσ_pos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hσ_pos _) hA_σ).mpr hA_rpow
  have hσ_ratio : σ ^ (-α) ≤ (1 - η_osc) / 2 := by
    refine hσ_negα_le.trans ?_
    have h1 : 2 / (1 - η_osc) ≤ A_σ := le_max_left _ _
    have h2 := (inv_le_inv₀ hA_σ (by positivity)).mpr h1
    simpa [one_div, inv_div] using h2
  have hσ_tail1 : C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc)) ≤ θ_ε / 24 := by
    have h1 : 24 * C_tail * 16 ^ α / (θ_ε * (1 - η_osc)) ≤ A_σ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : C_tail * 16 ^ α * A_σ⁻¹ / (1 - η_osc) ≤ θ_ε / 24 := by
      rw [div_le_iff₀ h1mη_pos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have h3 : (24 * C_tail * 16 ^ α) / (θ_ε * (1 - η_osc)) * (θ_ε * (1 - η_osc)) ≤
          A_σ * (θ_ε * (1 - η_osc)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [div_mul_cancel₀ _ (mul_pos hθε_pos h1mη_pos).ne'] at h3
      calc C_tail * 16 ^ α * A_σ⁻¹ * 24
          = (24 * C_tail * 16 ^ α) * A_σ⁻¹ := by ring
        _ ≤ (A_σ * (θ_ε * (1 - η_osc))) * A_σ⁻¹ :=
            mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hA_σ.le)
        _ = θ_ε * (1 - η_osc) := by field_simp [hA_σ.ne']
    calc C_tail * 16 ^ α * (σ ^ (-α) / (1 - η_osc))
        = (C_tail * 16 ^ α * σ ^ (-α)) / (1 - η_osc) := by ring
      _ ≤ (C_tail * 16 ^ α * A_σ⁻¹) / (1 - η_osc) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hσ_negα_le (by positivity)) h1mη_pos.le
      _ ≤ θ_ε / 24 := h2
  have hσ_tail2 : C_tail * (16 / σ) ^ α ≤ 1 / 4 := by
    have h1 : 4 * C_tail * 16 ^ α ≤ A_σ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hrpow : (16 / σ) ^ α = 16 ^ α * σ ^ (-α) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hσ_pos.le),
        Real.inv_rpow hσ_pos.le, Real.rpow_neg hσ_pos.le]
    rw [hrpow]
    calc C_tail * (16 ^ α * σ ^ (-α)) = (C_tail * 16 ^ α) * σ ^ (-α) := by ring
      _ ≤ (C_tail * 16 ^ α) * A_σ⁻¹ := mul_le_mul_of_nonneg_left hσ_negα_le (by positivity)
      _ ≤ 1 / 4 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hA_σ]
          linarith
  let θ_H : ℝ := -Real.log (1 - η_osc) / Real.log σ
  have hlog1mη_neg : Real.log (1 - η_osc) < 0 := Real.log_neg h1mη_pos h1mη_lt1
  have hθH_pos : 0 < θ_H := div_pos (neg_pos.mpr hlog1mη_neg) hlogσ_pos
  have hθH_lt1 : θ_H < 1 := by
    have hexp_le : Real.exp (2 * (-Real.log (1 - η_osc))) ≤ σ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hlog_ge : 2 * (-Real.log (1 - η_osc)) ≤ Real.log σ := by
      rw [← Real.log_exp (2 * (-Real.log (1 - η_osc)))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hle_half : θ_H ≤ 1 / 2 := by rw [div_le_iff₀ hlogσ_pos]; linarith
    linarith
  let C_H : ℝ := (1 - η_osc)⁻¹ * max 2 (8 / θ_ε)
  have hCH_pos : 0 < C_H := by
    have hmx : (0 : ℝ) < max 2 (8 / θ_ε) := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    exact mul_pos (inv_pos.mpr h1mη_pos) hmx
  refine ⟨θ_H, ⟨hθH_pos, hθH_lt1⟩, C_H, hCH_pos, fun {D u_fn g_fn M_u M_g} hsol
    {x₀ R₀} hR₀ hball_D {r} hr hrR ↦ ?_⟩
  let R_rad : ℕ → ℝ := fun j ↦ R₀ / σ ^ j
  let ω_init : ℝ := 2 * M_u + (8 / θ_ε) * stableLikeScale β α R₀ * M_g
  have hω_init_nn : 0 ≤ ω_init := by
    have := hsol.M_u_nonneg; have := hsol.M_g_nonneg
    have := stableLikeScale_nonneg β α R₀
    positivity
  have hω_init_bd : ω_init ≤ max 2 (8 / θ_ε) * (M_u + stableLikeScale β α R₀ * M_g) := by
    have h1 : 2 * M_u ≤ max 2 (8 / θ_ε) * M_u :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsol.M_u_nonneg
    have h2 : (8 / θ_ε) * (stableLikeScale β α R₀ * M_g) ≤
        max 2 (8 / θ_ε) * (stableLikeScale β α R₀ * M_g) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (stableLikeScale_nonneg β α R₀) hsol.M_g_nonneg)
    dsimp only [ω_init]; linarith
  let M₀_init : ℝ := M_u + (8 / θ_ε) * stableLikeScale β α R₀ * M_g
  have h_step : ∀ (n : ℕ) (m_seq M_seq : ℕ → ℝ),
      m_seq 0 = -M_u → M_seq 0 = M₀_init →
      (∀ j ≤ n, m_seq j ≤ M_seq j) →
      (∀ j ≤ n, M_seq j - m_seq j ≤ (1 - η_osc) ^ j * ω_init) →
      (∀ j k, j ≤ k → k ≤ n → m_seq j ≤ m_seq k ∧ M_seq k ≤ M_seq j) →
      (∀ j ≤ n, ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R_rad j) →
        m_seq j ≤ u_fn x ∧ u_fn x ≤ M_seq j) →
      ∃ m_next M_next : ℝ,
        m_seq n ≤ m_next ∧ m_next ≤ M_next ∧ M_next ≤ M_seq n ∧
        M_next - m_next ≤ (1 - η_osc) ^ (n + 1) * ω_init ∧
        (∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R_rad (n + 1)) →
          m_next ≤ u_fn x ∧ u_fn x ≤ M_next) :=
    fun n m_seq M_seq ↦ elliptic_holder_step hadm hC_tail hC_cut hC_P hδ_bad rfl
      htail hcut_e hP hDG hθε_pos rfl rfl h1mη_pos h1mη_lt1 hσ_ge32 hσ_pos hσ_ratio
      hσ_tail1 hσ_tail2 hsol hR₀ hball_D n m_seq M_seq
  let State : ℕ → Prop := fun n ↦
    ∃ ms Ms : Fin (n + 1) → ℝ,
      ms 0 = -M_u ∧ Ms 0 = M₀_init ∧
      (∀ j : Fin (n + 1), ms j ≤ Ms j) ∧
      (∀ j : Fin (n + 1), Ms j - ms j ≤ (1 - η_osc) ^ (j : ℕ) * ω_init) ∧
      (∀ j k : Fin (n + 1), j ≤ k → ms j ≤ ms k ∧ Ms k ≤ Ms j) ∧
      (∀ j : Fin (n + 1), ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ (R_rad j) →
        ms j ≤ u_fn x ∧ u_fn x ≤ Ms j)
  have hbuild : ∀ n : ℕ, State n := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ -M_u, fun _ ↦ M₀_init, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [M₀_init]
        have hMu := hsol.M_u_nonneg; have hMg := hsol.M_g_nonneg
        have hΦ := stableLikeScale_nonneg β α R₀
        have h8θ : 0 ≤ 8 / θ_ε := by positivity
        linarith [mul_nonneg (mul_nonneg h8θ hΦ) hMg]
      · intro j; rw [Fin.eq_zero j, Fin.val_zero, pow_zero, one_mul]
        dsimp only [M₀_init, ω_init]; linarith
      · intro j k _; rw [Fin.eq_zero j, Fin.eq_zero k]; exact ⟨le_rfl, le_rfl⟩
      · intro j
        refine ae_of_all _ fun x _ ↦ ?_
        have hbd := abs_le.mp (hsol.u_bound x)
        refine ⟨hbd.1, hbd.2.trans ?_⟩
        dsimp only [M₀_init]
        have hMg := hsol.M_g_nonneg
        have hΦ := stableLikeScale_nonneg β α R₀
        have h8θ : 0 ≤ 8 / θ_ε := by positivity
        linarith [mul_nonneg (mul_nonneg h8θ hΦ) hMg]
    | succ n ih =>
      rcases ih with ⟨ms, Ms, hm0, hM0, hmM_le, hω_bd, hmono_n, hmM_ae⟩
      let ms_ext : ℕ → ℝ := fun j ↦
        if h : j ≤ n then ms ⟨j, Nat.lt_succ_of_le h⟩ else ms ⟨n, Nat.lt_succ_self n⟩
      let Ms_ext : ℕ → ℝ := fun j ↦
        if h : j ≤ n then Ms ⟨j, Nat.lt_succ_of_le h⟩ else Ms ⟨n, Nat.lt_succ_self n⟩
      have hms_ext : ∀ j (hj : j ≤ n), ms_ext j = ms ⟨j, Nat.lt_succ_of_le hj⟩ :=
        fun j hj ↦ by simp only [ms_ext, hj, ↓reduceDIte]
      have hMs_ext : ∀ j (hj : j ≤ n), Ms_ext j = Ms ⟨j, Nat.lt_succ_of_le hj⟩ :=
        fun j hj ↦ by simp only [Ms_ext, hj, ↓reduceDIte]
      obtain ⟨m_next, M_next, hm_up, hmM_next, hM_dn, hω_next, hae_next⟩ :=
        h_step n ms_ext Ms_ext hm0 hM0
          (fun j hj ↦ by rw [hms_ext j hj, hMs_ext j hj]; exact hmM_le _)
          (fun j hj ↦ by rw [hms_ext j hj, hMs_ext j hj]; exact hω_bd _)
          (fun j k hjk hkn ↦ by
            rw [hms_ext j (hjk.trans hkn), hms_ext k hkn,
              hMs_ext j (hjk.trans hkn), hMs_ext k hkn]
            exact hmono_n ⟨j, Nat.lt_succ_of_le (hjk.trans hkn)⟩
              ⟨k, Nat.lt_succ_of_le hkn⟩ hjk)
          (fun j hj ↦ by
            rw [hms_ext j hj, hMs_ext j hj]
            exact hmM_ae ⟨j, Nat.lt_succ_of_le hj⟩)
      let ms' : Fin (n + 2) → ℝ :=
        fun j ↦ if h : (j : ℕ) ≤ n then ms ⟨j, Nat.lt_succ_of_le h⟩ else m_next
      let Ms' : Fin (n + 2) → ℝ :=
        fun j ↦ if h : (j : ℕ) ≤ n then Ms ⟨j, Nat.lt_succ_of_le h⟩ else M_next
      have hms'_le : ∀ (j : Fin (n + 2)) (hj : (j : ℕ) ≤ n),
          ms' j = ms ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj ↦ by
        simp only [ms', hj, ↓reduceDIte]
      have hMs'_le : ∀ (j : Fin (n + 2)) (hj : (j : ℕ) ≤ n),
          Ms' j = Ms ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj ↦ by
        simp only [Ms', hj, ↓reduceDIte]
      have hms'_last : ∀ (j : Fin (n + 2)), (j : ℕ) = n + 1 → ms' j = m_next := fun j hj ↦ by
        have hnot : ¬ (j : ℕ) ≤ n := by omega
        simp only [ms', hnot, ↓reduceDIte]
      have hMs'_last : ∀ (j : Fin (n + 2)), (j : ℕ) = n + 1 → Ms' j = M_next := fun j hj ↦ by
        have hnot : ¬ (j : ℕ) ≤ n := by omega
        simp only [Ms', hnot, ↓reduceDIte]
      refine ⟨ms', Ms', (hms'_le 0 (Nat.zero_le n)).trans hm0,
        (hMs'_le 0 (Nat.zero_le n)).trans hM0, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : (j : ℕ) ≤ n
        · rw [hms'_le j hj, hMs'_le j hj]; exact hmM_le _
        · have hj_eq : (j : ℕ) = n + 1 := by omega
          rw [hms'_last j hj_eq, hMs'_last j hj_eq]; exact hmM_next
      · intro j
        by_cases hj : (j : ℕ) ≤ n
        · rw [hms'_le j hj, hMs'_le j hj]; exact hω_bd _
        · have hj_eq : (j : ℕ) = n + 1 := by omega
          rw [hms'_last j hj_eq, hMs'_last j hj_eq, hj_eq]; exact hω_next
      · intro j k hjk
        by_cases hk : (k : ℕ) ≤ n
        · have hj : (j : ℕ) ≤ n := le_trans hjk hk
          rw [hms'_le j hj, hms'_le k hk, hMs'_le j hj, hMs'_le k hk]
          exact hmono_n ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩ hjk
        · have hk_eq : (k : ℕ) = n + 1 := by omega
          rw [hms'_last k hk_eq, hMs'_last k hk_eq]
          by_cases hj : (j : ℕ) ≤ n
          · rw [hms'_le j hj, hMs'_le j hj]
            have h1 := hmono_n ⟨j, Nat.lt_succ_of_le hj⟩ ⟨n, Nat.lt_succ_self n⟩ hj
            rw [hms_ext n le_rfl] at hm_up
            rw [hMs_ext n le_rfl] at hM_dn
            exact ⟨h1.1.trans hm_up, hM_dn.trans h1.2⟩
          · have hj_eq : (j : ℕ) = n + 1 := by omega
            rw [hms'_last j hj_eq, hMs'_last j hj_eq]
            exact ⟨le_rfl, le_rfl⟩
      · intro j
        by_cases hj : (j : ℕ) ≤ n
        · rw [hms'_le j hj, hMs'_le j hj]; exact hmM_ae ⟨j, Nat.lt_succ_of_le hj⟩
        · have hj_eq : (j : ℕ) = n + 1 := by omega
          rw [hms'_last j hj_eq, hMs'_last j hj_eq, hj_eq]; exact hae_next
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (R₀ / r) / Real.log σ)
  have hlog_lt : Real.log (R₀ / r) < (n : ℝ) * Real.log σ :=
    (div_lt_iff₀ hlogσ_pos).mp hn
  have hRn_lt : R₀ / r < σ ^ n := by
    rw [← Real.log_lt_log_iff (div_pos hR₀ hr) (pow_pos hσ_pos n), Real.log_pow]
    exact hlog_lt
  have hn_pos : 1 ≤ n := by
    have h1 : 0 ≤ Real.log (R₀ / r) / Real.log σ :=
      div_nonneg (Real.log_nonneg ((one_le_div hr).mpr hrR)) hlogσ_pos.le
    exact_mod_cast (show (0 : ℝ) < n from lt_of_le_of_lt h1 hn)
  let P : ℕ → Prop := fun m ↦ R₀ / r < σ ^ m
  have hP_ex : ∃ m, P m := ⟨n, hRn_lt⟩
  let m_min : ℕ := Nat.find hP_ex
  have hm_spec : R₀ / r < σ ^ m_min := Nat.find_spec hP_ex
  have hm_pos : 1 ≤ m_min := by
    by_contra h0
    have hm0 : m_min = 0 := by omega
    rw [hm0, pow_zero] at hm_spec
    have : 1 ≤ R₀ / r := (one_le_div hr).mpr hrR
    linarith
  let k : ℕ := m_min - 1
  have hk_succ : k + 1 = m_min := Nat.sub_add_cancel hm_pos
  have hk_le : σ ^ k ≤ R₀ / r := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hP_ex (by omega : k < m_min) hlt
  have hr_le_Rk : r ≤ R_rad k := by
    dsimp only [R_rad]
    rw [le_div_iff₀ (pow_pos hσ_pos k), mul_comm, ← le_div_iff₀ hr]
    exact hk_le
  have hRk1_lt_r : R₀ / σ ^ (k + 1) < r := by
    rw [hk_succ, div_lt_iff₀ (pow_pos hσ_pos m_min)]
    have := (div_lt_iff₀ hr).mp hm_spec
    linarith
  obtain ⟨ms, Ms, _, _, hmM_le, hω_bd, _, hmM_ae⟩ := hbuild k
  let j_last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  refine ⟨ms j_last, Ms j_last, hmM_le j_last, ?_, ?_⟩
  · have hpow_neg : (1 - η_osc) = σ ^ (-θ_H) := by
      have hmul : Real.log σ * θ_H = -Real.log (1 - η_osc) := by
        rw [mul_comm]; exact div_mul_cancel₀ _ hlogσ_pos.ne'
      rw [Real.rpow_neg hσ_pos.le, Real.rpow_def_of_pos hσ_pos, hmul, Real.exp_neg, inv_inv,
        Real.exp_log h1mη_pos]
    have hpow_k1 : (1 - η_osc) ^ (k + 1) ≤ (r / R₀) ^ θ_H := by
      have hratio : σ ^ (-(k + 1 : ℤ)) ≤ r / R₀ := by
        rw [zpow_neg, ← one_div, div_le_div_iff₀ (zpow_pos hσ_pos _) hR₀]
        have hmul : R₀ < r * σ ^ (k + 1) := (div_lt_iff₀ (pow_pos hσ_pos _)).mp hRk1_lt_r
        have hpow : (σ ^ (k + 1 : ℤ)) = σ ^ (k + 1) := by norm_cast
        rw [one_mul, hpow]; exact hmul.le
      calc (1 - η_osc) ^ (k + 1)
          = (σ ^ (-θ_H)) ^ (k + 1) := by rw [hpow_neg]
        _ = (σ ^ (-(k + 1 : ℤ))) ^ θ_H := by
            rw [← Real.rpow_natCast (σ ^ (-θ_H)) (k + 1), ← Real.rpow_mul hσ_pos.le,
              ← Real.rpow_intCast σ (-(k + 1 : ℤ)), ← Real.rpow_mul hσ_pos.le]
            congr 1; push_cast; ring
        _ ≤ (r / R₀) ^ θ_H := Real.rpow_le_rpow (zpow_nonneg hσ_pos.le _) hratio hθH_pos.le
    calc Ms j_last - ms j_last
        ≤ (1 - η_osc) ^ k * ω_init := hω_bd j_last
      _ = (1 - η_osc)⁻¹ * (1 - η_osc) ^ (k + 1) * ω_init := by
          rw [pow_succ']; field_simp [h1mη_pos.ne']
      _ ≤ (1 - η_osc)⁻¹ * (r / R₀) ^ θ_H *
            (max 2 (8 / θ_ε) * (M_u + stableLikeScale β α R₀ * M_g)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_k1 (inv_nonneg.mpr h1mη_pos.le))
            hω_init_bd hω_init_nn (by positivity)
      _ = C_H * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g) := by
          dsimp only [C_H]; ring
  · filter_upwards [hmM_ae j_last] with x hxmem hx
    exact hxmem (Metric.ball_subset_ball hr_le_Rk hx)

end EllipticOscillation

end ProbabilityTheory
