module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicRecursion
public import PaperLib.Probability.RandomMatrixUniversality.StrongLocalLaw

/-!
# Single-Step High-Probability Isotropic Bootstrap

Deduces `exists_N0_isotropic_single_step` from the `2p`-th moment self-consistent recursion
`integral_norm_pow_isoOffDiag_le`, the strong entrywise local law, and linear LDIs.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory


section SingleStep

private lemma isoBootstrap_markov_combine {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ δ B D_in D_out C_mom C_bad C_ent K_ent : ℝ} {z : ℂ} {v : Fin N → ℂ}
    {p E_bad E_ent q_ent : ℕ}
    (hN1 : 1 ≤ N) (hτ0 : 0 < τ) (hδ0 : 0 < δ)
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) (hB0 : 0 ≤ B)
    (hp_bd : D_out + 1 ≤ 4 * δ * (p : ℝ))
    (hDin_eq : D_in = D_out + ((2 * p + E_bad : ℕ) : ℝ) + 2)
    (hCmom_nn : 0 ≤ C_mom) (hCbad_nn : 0 ≤ C_bad)
    (hCent_nn : 0 ≤ C_ent) (hKent_nn : 0 ≤ K_ent)
    (hZ_int : Integrable (fun ω ↦ ‖isoOffDiag (H ω) ∅ z v‖ ^ (2 * p)) P)
    (hZ_mom : ∫ ω, ‖isoOffDiag (H ω) ∅ z v‖ ^ (2 * p) ∂P ≤
      C_mom * (6 * (N : ℝ) ^ (2 * δ) * isoControl N z B) ^ (2 * p) +
      C_bad * (N : ℝ) ^ E_bad * P.real (isoGoodEvent H z v δ B)ᶜ +
      C_ent * (N : ℝ) ^ E_ent * Real.sqrt (P.real {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}))
    (hEgood_compl : P.real (isoGoodEvent H z v δ B)ᶜ ≤ 3 * (N : ℝ) ^ (-D_in))
    (hEent_sqrt : Real.sqrt (P.real {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}) ≤
      K_ent ^ q_ent * (N : ℝ) ^ (-(D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2)))
    (h8 : C_mom * (6 : ℝ) ^ (2 * p) * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 3)
    (h9 : 3 * C_bad * (1 + 2 * τ⁻¹) ^ (2 * p) * (N : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 3)
    (h10 : C_ent * (1 + 2 * τ⁻¹) ^ (2 * p) * K_ent ^ q_ent * (N : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 3) :
    P.real {ω | (N : ℝ) ^ (4 * δ) * isoControl N z B < ‖isoOffDiag (H ω) ∅ z v‖} ≤
      (N : ℝ) ^ (-D_out) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
  set t := (N : ℝ) ^ (4 * δ) * isoControl N z B
  have hΨ_ge : (1 + 2 * τ⁻¹)⁻¹ * (N : ℝ)⁻¹ ≤ isoControl N z B := by
    have h1 := (localLawControl_ge_inv_sqrt hN1 hτ0 hz).trans
      (localLawControl_le_isoControl hzim hB0)
    have hinv_le : (N : ℝ)⁻¹ ≤ (Real.sqrt N)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hN_pos) (by
        conv_rhs => rw [← Real.sqrt_sq hN_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith))
    exact (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans h1
  have ht_ge : (1 + 2 * τ⁻¹)⁻¹ * (N : ℝ)⁻¹ ≤ t := by
    dsimp only [t]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * δ) := Real.one_le_rpow hN1r (by positivity)
    exact hΨ_ge.trans (le_mul_of_one_le_left (isoControl_nonneg hzim B) h1)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht_inv_le : t⁻¹ ≤ (1 + 2 * τ⁻¹) * (N : ℝ) :=
    (inv_anti₀ (by positivity) ht_ge).trans_eq (by rw [mul_inv, inv_inv, inv_inv])
  have ht_pow_inv : (t ^ (2 * p))⁻¹ ≤ (1 + 2 * τ⁻¹) ^ (2 * p) * (N : ℝ) ^ (2 * p) := by
    rw [← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht_inv_le (2 * p)
  have hmark := measureReal_gt_le_of_norm_pow hZ_int ht_pos hZ_mom
  refine hmark.trans ?_
  rw [add_div, add_div]
  have hT1 : C_mom * (6 * (N : ℝ) ^ (2 * δ) * isoControl N z B) ^ (2 * p) / t ^ (2 * p) ≤
      (1 / 3) * (N : ℝ) ^ (-D_out) := by
    have hratio : 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B / t = 6 * (N : ℝ) ^ (-(2 * δ)) := by
      have hΨ_pos : 0 < isoControl N z B := lt_of_lt_of_le (by positivity) hΨ_ge
      dsimp only [t]
      rw [Real.rpow_neg hN_pos.le]
      have h4 : (N : ℝ) ^ (4 * δ) = (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [h4]
      have h2pos : (N : ℝ) ^ (2 * δ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      field_simp [hΨ_pos.ne', h2pos]
    rw [mul_div_assoc, ← div_pow, hratio, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(2 * δ))),
      ← Real.rpow_mul hN_pos.le]
    have hexp : -(2 * δ) * ((2 * p : ℕ) : ℝ) ≤ -(1 : ℝ) + -D_out := by
      push_cast; linarith [hp_bd]
    calc C_mom * ((6 : ℝ) ^ (2 * p) * (N : ℝ) ^ (-(2 * δ) * ((2 * p : ℕ) : ℝ)))
        ≤ C_mom * ((6 : ℝ) ^ (2 * p) * (N : ℝ) ^ (-(1 : ℝ) + -D_out)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1r hexp) (by positivity))
            hCmom_nn
      _ = (C_mom * (6 : ℝ) ^ (2 * p) * (N : ℝ) ^ (-(1 : ℝ))) * (N : ℝ) ^ (-D_out) := by
          rw [Real.rpow_add hN_pos]; ring
      _ ≤ (1 / 3) * (N : ℝ) ^ (-D_out) := mul_le_mul_of_nonneg_right h8 (by positivity)
  have hT2 : C_bad * (N : ℝ) ^ E_bad * P.real (isoGoodEvent H z v δ B)ᶜ / t ^ (2 * p) ≤
      (1 / 3) * (N : ℝ) ^ (-D_out) := by
    rw [div_eq_mul_inv]
    calc C_bad * (N : ℝ) ^ E_bad * P.real (isoGoodEvent H z v δ B)ᶜ * (t ^ (2 * p))⁻¹
        ≤ C_bad * (N : ℝ) ^ E_bad * (3 * (N : ℝ) ^ (-D_in)) *
            ((1 + 2 * τ⁻¹) ^ (2 * p) * (N : ℝ) ^ (2 * p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEgood_compl (by positivity)) ht_pow_inv
            (by positivity) (by positivity)
      _ = (3 * C_bad * (1 + 2 * τ⁻¹) ^ (2 * p)) *
            ((N : ℝ) ^ ((2 * p + E_bad : ℕ) : ℝ) * (N : ℝ) ^ (-D_in)) := by
          rw [Real.rpow_natCast, pow_add]; ring
      _ = (3 * C_bad * (1 + 2 * τ⁻¹) ^ (2 * p)) * (N : ℝ) ^ (-(2 : ℝ) + -D_out) := by
          rw [← Real.rpow_add hN_pos, hDin_eq]; congr 2; ring
      _ = (3 * C_bad * (1 + 2 * τ⁻¹) ^ (2 * p) * (N : ℝ) ^ (-(2 : ℝ))) * (N : ℝ) ^ (-D_out) := by
          rw [Real.rpow_add hN_pos]; ring
      _ ≤ (1 / 3) * (N : ℝ) ^ (-D_out) := mul_le_mul_of_nonneg_right h9 (by positivity)
  have hT3 : C_ent * (N : ℝ) ^ E_ent *
      Real.sqrt (P.real {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}) / t ^ (2 * p) ≤
      (1 / 3) * (N : ℝ) ^ (-D_out) := by
    rw [div_eq_mul_inv]
    calc C_ent * (N : ℝ) ^ E_ent *
          Real.sqrt (P.real {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}) * (t ^ (2 * p))⁻¹
        ≤ C_ent * (N : ℝ) ^ E_ent *
            (K_ent ^ q_ent * (N : ℝ) ^ (-(D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2))) *
            ((1 + 2 * τ⁻¹) ^ (2 * p) * (N : ℝ) ^ (2 * p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEent_sqrt (by positivity)) ht_pow_inv
            (by positivity) (by positivity)
      _ = (C_ent * (1 + 2 * τ⁻¹) ^ (2 * p) * K_ent ^ q_ent) *
            ((N : ℝ) ^ ((2 * p + E_ent : ℕ) : ℝ) *
              (N : ℝ) ^ (-(D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2))) := by
          rw [Real.rpow_natCast, pow_add]; ring
      _ = (C_ent * (1 + 2 * τ⁻¹) ^ (2 * p) * K_ent ^ q_ent) *
            (N : ℝ) ^ (-(2 : ℝ) + -D_out) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ = (C_ent * (1 + 2 * τ⁻¹) ^ (2 * p) * K_ent ^ q_ent * (N : ℝ) ^ (-(2 : ℝ))) *
            (N : ℝ) ^ (-D_out) := by rw [Real.rpow_add hN_pos]; ring
      _ ≤ (1 / 3) * (N : ℝ) ^ (-D_out) := mul_le_mul_of_nonneg_right h10 (by positivity)
  linarith

/-- Single-step isotropic bootstrap improvement: given a high-probability prior
`(isoQuadMinor (H N ω) ∅ z v).im ≤ Im m_sc(z) + B` (`0 ≤ B ≤ 2 N^(τ/8)`),
the off-diagonal isotropic quadratic form satisfies
`‖isoOffDiag (H N ω) ∅ z v‖ ≤ N^(4δ) * isoControl N z B`
with probability `≥ 1 - N^(-D_out)`, uniformly in `(z, v, B)` for all `N ≥ N₀`. -/
theorem exists_N0_isotropic_single_step
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ δ D_out : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ τ / 64)
    (hD_out : 0 < D_out) :
    ∃ D_in : ℝ, 0 < D_in ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      ∀ v : Fin N → ℂ, ∑ c : Fin N, ‖v c‖ ^ 2 = 1 →
      ∀ B : ℝ, 0 ≤ B → B ≤ 2 * (N : ℝ) ^ (τ / 8) →
        (P N).real {ω | (resolventTransform (semicircleReal 0 1) z).im + B <
          (isoQuadMinor (H N ω) ∅ z v).im} ≤ (N : ℝ) ^ (-D_in) →
        (P N).real {ω | (N : ℝ) ^ (4 * δ) * isoControl N z B <
          ‖isoOffDiag (H N ω) ∅ z v‖} ≤ (N : ℝ) ^ (-D_out) := by
  have hτ0 : 0 < τ := hτ.1
  have hc2_nn : 0 ≤ c₂ := by
    have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
    exact hWd.1.le.trans hWd.2.1
  have hc3_nn : 0 ≤ c₃ := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)).2.2.1
  -- Fixed parameters depending only on `(τ, δ, D_out)`
  let p : ℕ := Nat.ceil ((D_out + 1) / (4 * δ)) + 1
  have hp1 : 1 ≤ p := Nat.le_add_left 1 _
  have hp_bd : D_out + 1 ≤ 4 * δ * (p : ℝ) := by
    have h1 : (D_out + 1) / (4 * δ) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  let M : ℕ := Nat.ceil (2 / τ) + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hMτ : (1 / 2 : ℝ) ≤ (M : ℝ) * (τ / 4) := by
    have h1 : 2 / τ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : 2 ≤ (M : ℝ) * τ := (div_le_iff₀ hτ0).mp h1
    linarith
  let d_max : ℕ := (2 * M + 2) * (2 * p)
  let E_bad : ℕ := 2 * p + d_max + 1
  let E_ent : ℕ := 2 * p + d_max + 2
  let D_in : ℝ := D_out + (2 * p + E_bad : ℕ) + 2
  have hDin_pos : 0 < D_in := by dsimp only [D_in]; positivity
  -- Moment bounds for the three degrees we need
  obtain ⟨K, hK1, hK_mom⟩ := hasUniformMoments_le_pow hmom (by dsimp only [d_max]; nlinarith :
    1 ≤ 2 * d_max)
  let q_lin : ℕ := Nat.ceil ((D_in + 2) / (2 * δ)) + 1
  have hqlin1 : 1 ≤ q_lin := Nat.le_add_left 1 _
  obtain ⟨K_lin, hKlin1, hKlin_mom⟩ := hasUniformMoments_le_pow hmom (by omega : 1 ≤ 2 * q_lin)
  let q_ent : ℕ := Nat.ceil (2 * (D_out + (2 * p + E_ent : ℕ) + 2) + 2) + 1
  have hqent1 : 1 ≤ q_ent := Nat.le_add_left 1 _
  obtain ⟨K_ent, hKent1, hKent_mom⟩ := hasUniformMoments_le_pow hmom (by omega : 1 ≤ 2 * q_ent)
  -- Strong local law at precision `(δ, D_in)`
  obtain ⟨N_sll, hN_sll⟩ := exists_N0_strong_local_law_event hW hmom hτ hδ0 hDin_pos
  -- Constants from `integral_norm_pow_isoOffDiag_le`
  let C_main : ℝ := ∑ k ∈ Finset.range (2 * p), isoMainTermConst M k K c₂
  let C_row : ℝ := ∑ k ∈ Finset.range (2 * p), isoRowPolyConst M k c₂
  let C_lead : ℝ := 16 * (p : ℝ) + (4 : ℝ) ^ p * ((2 * p : ℝ) * (8 : ℝ) ^ (2 * p) + C_main)
  let θ : ℝ := (2 * max (C_lead * (2 : ℝ) ^ (2 * p)) 1)⁻¹
  let C_mom : ℝ := 2 * C_lead * (2 : ℝ) ^ (2 * p) * (θ⁻¹ ^ (2 * p) + (8 : ℝ) ^ (2 * p))
  let C_bad : ℝ := 2 * (1 + (4 : ℝ) ^ p * (C_main + C_row)) * (2 : ℝ) ^ E_bad
  let C_ent : ℝ := 2 * (4 : ℝ) ^ p * C_row * K ^ d_max * (2 : ℝ) ^ E_ent
  -- Thresholds for all asymptotic smallness conditions
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_neg_bound (C := 18) (α := τ / 4) (r := 1 / 4)
    (by positivity) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_neg_bound (C := 2) (α := τ / 4)
    (r := (1 / 2) * (1 + 2 * τ⁻¹)⁻¹) (by positivity) (by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_neg_bound (C := (1 / 3) * (1 + 2 * τ⁻¹)) (α := δ)
    (r := 1) hδ0 one_pos
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_neg_bound (C := c₃ + c₂) (α := 3 / 4) (r := 1 / 16)
    (by norm_num) (by norm_num)
  obtain ⟨N₅, hN₅⟩ := exists_nat_rpow_neg_bound (C := (1 + c₃) * 4) (α := τ / 8) (r := 1 / 16)
    (by positivity) (by norm_num)
  obtain ⟨N₆, hN₆⟩ := exists_nat_rpow_neg_bound (C := 4 * (1 + 2 * τ⁻¹) ^ 2) (α := τ / 8)
    (r := 1 / 8) (by positivity) (by norm_num)
  obtain ⟨N₇, hN₇⟩ := exists_nat_rpow_neg_bound
    (C := 2 * ((2 * q_lin : ℝ) * K_lin) ^ (2 * q_lin)) (α := 1) (r := 1) one_pos one_pos
  obtain ⟨N₈, hN₈⟩ := exists_nat_rpow_neg_bound (C := C_mom * (6 : ℝ) ^ (2 * p)) (α := 1)
    (r := 1 / 3) one_pos (by norm_num)
  obtain ⟨N₉, hN₉⟩ := exists_nat_rpow_neg_bound
    (C := 3 * C_bad * (1 + 2 * τ⁻¹) ^ (2 * p)) (α := 2) (r := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨N₁₀, hN₁₀⟩ := exists_nat_rpow_neg_bound
    (C := C_ent * (1 + 2 * τ⁻¹) ^ (2 * p) * K_ent ^ q_ent) (α := 2) (r := 1 / 3)
    (by norm_num) (by norm_num)
  let N₀ := max N_sll (max N₁ (max N₂ (max N₃ (max N₄
    (max N₅ (max N₆ (max N₇ (max N₈ (max N₉ N₁₀)))))))))
  refine ⟨D_in, hDin_pos, N₀, fun N hN hN1 z hz v hv B hB0 hB_hi hprior ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
  have hNsll : N_sll ≤ N := le_trans (le_max_left _ _) hN
  have hN1_le : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN2_le : N₂ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN3_le : N₃ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))
  have hN4_le : N₄ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))))
  have hN5_le : N₅ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hN)))))
  have hN6_le : N₆ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))))))
  have hN7_le : N₇ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hN)))))))
  have hN8_le : N₈ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))))))))
  have hN9_le : N₉ ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hN)))))))))
  have hN10_le : N₁₀ ≤ N := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hN)))))))))
  -- Verify the 6 smallness conditions
  have hΦ_hi : 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B ≤ 1 / 4 := by
    have h1 := isoControl_le_three_rpow hN1 hτ0 hz hB_hi
    calc 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B
        ≤ 6 * (N : ℝ) ^ (2 * δ) * (3 * (N : ℝ) ^ (-(7 * τ / 16))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 18 * ((N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (-(7 * τ / 16))) := by ring
      _ = 18 * (N : ℝ) ^ (2 * δ + -(7 * τ / 16)) := by rw [← Real.rpow_add hN_pos]
      _ ≤ 18 * (N : ℝ) ^ (-(τ / 4)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by norm_num)
      _ ≤ 1 / 4 := hN₁ N hN1_le hN1
  have hΨ_rpow : (N : ℝ) ^ δ * localLawControl N z ≤ 2 * (N : ℝ) ^ (-(τ / 4)) := by
    have h1 := localLawControl_le_two_rpow hN1 hτ0 hz
    calc (N : ℝ) ^ δ * localLawControl N z
        ≤ (N : ℝ) ^ δ * (2 * (N : ℝ) ^ (-(τ / 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * ((N : ℝ) ^ δ * (N : ℝ) ^ (-(τ / 2))) := by ring
      _ = 2 * (N : ℝ) ^ (δ + -(τ / 2)) := by rw [← Real.rpow_add hN_pos]
      _ ≤ 2 * (N : ℝ) ^ (-(τ / 4)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) zero_le_two
  have hΨ_small : (N : ℝ) ^ δ * localLawControl N z ≤ (1 / 2) * (1 + 2 * τ⁻¹)⁻¹ :=
    hΨ_rpow.trans (hN₂ N hN2_le hN1)
  have hτ_small : 2 * (1 + 2 * τ⁻¹) ≤ 6 * (N : ℝ) ^ δ := by
    have h1 := hN₃ N hN3_le hN1
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos δ)] at h1
    linarith
  have hquad_small : 2 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) * z.im)⁻¹ ≤ 1 / 4 := by
    have hNη := mul_im_ge_rpow_of_mem_localLawDomain hN1 hz
    have hinv : ((N : ℝ) * z.im)⁻¹ ≤ (N : ℝ) ^ (-τ) := by
      rw [Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos τ) hNη
    calc 2 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) * z.im)⁻¹
        ≤ 2 * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (-τ) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (N : ℝ) ^ (2 * δ + -τ) := by rw [mul_assoc, ← Real.rpow_add hN_pos]
      _ ≤ 18 * (N : ℝ) ^ (-(τ / 4)) :=
          mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith))
            (by positivity) (by norm_num)
      _ ≤ 1 / 4 := hN₁ N hN1_le hN1
  have hD_err : (c₃ + c₂) / (N : ℝ) +
      (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := by
    have h1 : (c₃ + c₂) / (N : ℝ) ≤ (1 / 16) * (N : ℝ) ^ (-(τ / 4)) := by
      have ha : (c₃ + c₂) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 16 := hN₄ N hN4_le hN1
      calc (c₃ + c₂) / (N : ℝ)
          = (c₃ + c₂) * (N : ℝ) ^ (-(1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ = (c₃ + c₂) * (N : ℝ) ^ (-(3 / 4 : ℝ) + -(1 / 4 : ℝ)) := by congr 2; norm_num
        _ = ((c₃ + c₂) * (N : ℝ) ^ (-(3 / 4 : ℝ))) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Real.rpow_add hN_pos]; ring
        _ ≤ (1 / 16) * (N : ℝ) ^ (-(τ / 4)) :=
            mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith [hτ.2]))
              (by positivity) (by norm_num)
    have h2 : (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) ≤
        (1 / 16) * (N : ℝ) ^ (-(τ / 4)) := by
      have hc3_div : 1 + c₃ / (N : ℝ) ≤ 1 + c₃ := by
        linarith [div_le_self hc3_nn hN1r]
      have hb : (1 + c₃) * 4 * (N : ℝ) ^ (-(τ / 8)) ≤ 1 / 16 := hN₅ N hN5_le hN1
      have hΨ2 := localLawControl_le_two_rpow hN1 hτ0 hz
      calc (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z)
          ≤ (1 + c₃) * (2 * (N : ℝ) ^ δ * (2 * (N : ℝ) ^ (-(τ / 2)))) :=
            mul_le_mul hc3_div (mul_le_mul_of_nonneg_left hΨ2 (by positivity))
              (mul_nonneg (by positivity) (localLawControl_nonneg hzim.le)) (by positivity)
        _ = (1 + c₃) * 4 * (N : ℝ) ^ (δ + -(τ / 2)) := by
            rw [show (1 + c₃) * (2 * (N : ℝ) ^ δ * (2 * (N : ℝ) ^ (-(τ / 2)))) =
              (1 + c₃) * 4 * ((N : ℝ) ^ δ * (N : ℝ) ^ (-(τ / 2))) by ring, ← Real.rpow_add hN_pos]
        _ ≤ (1 + c₃) * 4 * (N : ℝ) ^ (-(τ / 8) + -(τ / 4)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by positivity)
        _ = ((1 + c₃) * 4 * (N : ℝ) ^ (-(τ / 8))) * (N : ℝ) ^ (-(τ / 4)) := by
            rw [Real.rpow_add hN_pos]; ring
        _ ≤ (1 / 16) * (N : ℝ) ^ (-(τ / 4)) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
    linarith
  have hR_err : 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := by
    have hΨ2 := localLawControl_le_two_rpow hN1 hτ0 hz
    have hc := hN₆ N hN6_le hN1
    calc 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * localLawControl N z)
        ≤ 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * (2 * (N : ℝ) ^ (-(τ / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ2 (by positivity)) (by positivity)
      _ = 4 * (1 + 2 * τ⁻¹) ^ 2 * (N : ℝ) ^ (δ + -(τ / 2)) := by
          rw [show 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * (2 * (N : ℝ) ^ (-(τ / 2)))) =
            4 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * (N : ℝ) ^ (-(τ / 2))) by ring,
            ← Real.rpow_add hN_pos]
      _ ≤ 4 * (1 + 2 * τ⁻¹) ^ 2 * (N : ℝ) ^ (-(τ / 8) + -(τ / 4)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by positivity)
      _ = (4 * (1 + 2 * τ⁻¹) ^ 2 * (N : ℝ) ^ (-(τ / 8))) * (N : ℝ) ^ (-(τ / 4)) := by
          rw [Real.rpow_add hN_pos]; ring
      _ ≤ (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := mul_le_mul_of_nonneg_right hc (by positivity)
  -- Apply `integral_norm_pow_isoOffDiag_le`
  have hmom_N : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (2 * M + 2) * (2 * p) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H N ω x y‖ ^ m) (P N) ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H N ω x y‖ ^ m ∂(P N) ≤ K ^ m := fun x y m hm1 hm2 ↦ by
    have ⟨hLp, hbd⟩ := hK_mom N hN1 x y
    have hm_le : m ≤ 2 * d_max := hm2.trans_eq (mul_assoc _ _ _)
    have hLp_m := hLp.mono_exponent
      (by exact_mod_cast hm_le : (m : ℝ≥0∞) ≤ ((2 * d_max : ℕ) : ℝ≥0∞))
    exact ⟨hLp_m.integrable_norm_pow (by exact_mod_cast (by omega : m ≠ 0)), hbd m hm1 hm_le⟩
  obtain ⟨hZ_int, hZ_mom⟩ := integral_norm_pow_isoOffDiag_le (hW N hN1) hN1 hτ hδ0 hz hv hB0
    p M hp1 hM1 hMτ hK1 hmom_N hΦ_hi hΨ_small hτ_small hquad_small hD_err hR_err
  -- Bound `P.real (isoGoodEvent)ᶜ ≤ 3 * N^(-D_in)`
  have hEgood_compl : (P N).real (isoGoodEvent (H N) z v δ B)ᶜ ≤ 3 * (N : ℝ) ^ (-D_in) := by
    let E₁ : Set (Ω N) := {ω | (resolventTransform (semicircleReal 0 1) z).im + B <
      (isoQuadMinor (H N ω) ∅ z v).im}
    let E₂ : Set (Ω N) := {ω |
      (∃ i : Fin N, (N : ℝ) ^ δ * localLawControl N z <
        ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ * localLawControl N z <
        ‖minorResolvent (H N ω) ∅ z i j‖) ∨
      (5 * (N : ℝ) ^ (δ / 2) * localLawControl N z <
        ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z‖) ∨
      (4 * (N : ℝ) ^ (δ / 2) * localLawControl N z ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
        2 * ((N : ℝ) ^ (δ / 2) * localLawControl N z) ^ 2 /
            ‖semicircleStabilityDenom 0 1 z‖ <
          ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
            resolventTransform (semicircleReal 0 1) z‖)}
    let E₃ : Set (Ω N) := ⋃ i : Fin N,
      ({ω | (N : ℝ) ^ δ / Real.sqrt N *
          Real.sqrt (∑ k : Fin N, ‖isoVec (H N ω) z v i k‖ ^ 2) < ‖isoLin (H N ω) z v i‖} ∪
       {ω | (N : ℝ) ^ δ / Real.sqrt N *
          Real.sqrt (∑ k : Fin N, ‖isoRowVec (H N ω) z v i k‖ ^ 2) < ‖isoRowLin (H N ω) z v i‖})
    have hsub : (isoGoodEvent (H N) z v δ B)ᶜ ⊆ E₁ ∪ (E₂ ∪ E₃) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      apply hω
      refine ⟨not_lt.mp h1, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
      · by_contra hgt; push Not at hgt; exact h2 (Or.inl ⟨i, hgt⟩)
      · by_contra hgt; push Not at hgt; exact h2 (Or.inr (Or.inl ⟨i, j, hij, hgt⟩))
      · by_contra hgt; push Not at hgt
        exact h3 (Set.mem_iUnion.mpr ⟨i, Or.inl hgt⟩)
      · by_contra hgt; push Not at hgt
        exact h3 (Set.mem_iUnion.mpr ⟨i, Or.inr hgt⟩)
    have hE₂_bd : (P N).real E₂ ≤ (N : ℝ) ^ (-D_in) := hN_sll N hNsll z hz
    have hE₃_bd : (P N).real E₃ ≤ (N : ℝ) ^ (-D_in) := by
      have hbi := iso_measureReal_biUnion_le (P := P N) (Finset.univ : Finset (Fin N))
        (fun i ↦
          {ω | (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoVec (H N ω) z v i k‖ ^ 2) < ‖isoLin (H N ω) z v i‖} ∪
          {ω | (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoRowVec (H N ω) z v i k‖ ^ 2) <
              ‖isoRowLin (H N ω) z v i‖})
      have hEq : E₃ = ⋃ i ∈ (Finset.univ : Finset (Fin N)),
          ({ω | (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoVec (H N ω) z v i k‖ ^ 2) < ‖isoLin (H N ω) z v i‖} ∪
           {ω | (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoRowVec (H N ω) z v i k‖ ^ 2) <
              ‖isoRowLin (H N ω) z v i‖}) := by simp [E₃]
      rw [hEq]
      refine hbi.trans ?_
      have hql_exp : D_in + 2 ≤ (2 * q_lin : ℕ) * δ := by
        have h1 : (D_in + 2) / (2 * δ) ≤ (q_lin : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have h2 : D_in + 2 ≤ (q_lin : ℝ) * (2 * δ) := (div_le_iff₀ (by positivity)).mp h1
        push_cast; linarith
      have hterm (i : Fin N) :
          (P N).real ({ω | (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoVec (H N ω) z v i k‖ ^ 2) < ‖isoLin (H N ω) z v i‖} ∪
            {ω | (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoRowVec (H N ω) z v i k‖ ^ 2) <
              ‖isoRowLin (H N ω) z v i‖}) ≤
          2 * (((2 * q_lin : ℝ) * K_lin / (N : ℝ) ^ δ) ^ (2 * q_lin)) := by
        refine (measureReal_union_le _ _).trans ?_
        have h1 := measureReal_norm_isoLin_gt_le (z := z) (hW N hN1) hN1 v i q_lin hqlin1
          (by linarith) (Real.rpow_pos_of_pos hN_pos δ)
          (fun a ↦ (hKlin_mom N hN1 a i).1)
          (fun a m hm1 hm2 ↦ (hKlin_mom N hN1 a i).2 m (by omega) hm2)
        have h2 := measureReal_norm_isoRowLin_gt_le (z := z) (hW N hN1) hN1 v i q_lin hqlin1
          (by linarith) (Real.rpow_pos_of_pos hN_pos δ)
          (fun a ↦ (hKlin_mom N hN1 a i).1)
          (fun a m hm1 hm2 ↦ (hKlin_mom N hN1 a i).2 m (by omega) hm2)
        linarith
      calc ∑ i : Fin N, _
          ≤ ∑ _i : Fin N, (2 * (((2 * q_lin : ℝ) * K_lin / (N : ℝ) ^ δ) ^ (2 * q_lin))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (N : ℝ) * (2 * (((2 * q_lin : ℝ) * K_lin) ^ (2 * q_lin) /
              ((N : ℝ) ^ δ) ^ (2 * q_lin))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
        _ = (2 * ((2 * q_lin : ℝ) * K_lin) ^ (2 * q_lin)) *
              ((N : ℝ) * (N : ℝ) ^ (-(((2 * q_lin : ℕ) : ℝ) * δ))) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ δ), ← Real.rpow_mul hN_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, mul_comm δ]
            ring
        _ = (2 * ((2 * q_lin : ℝ) * K_lin) ^ (2 * q_lin)) *
              (N : ℝ) ^ (1 + -(((2 * q_lin : ℕ) : ℝ) * δ)) := by
            rw [Real.rpow_add hN_pos, Real.rpow_one]
        _ ≤ (2 * ((2 * q_lin : ℝ) * K_lin) ^ (2 * q_lin)) *
              (N : ℝ) ^ (-(1 : ℝ) + -D_in) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by positivity)
        _ = (2 * ((2 * q_lin : ℝ) * K_lin) ^ (2 * q_lin) * (N : ℝ) ^ (-(1 : ℝ))) *
              (N : ℝ) ^ (-D_in) := by rw [Real.rpow_add hN_pos]; ring
        _ ≤ 1 * (N : ℝ) ^ (-D_in) :=
            mul_le_mul_of_nonneg_right (hN₇ N hN7_le hN1) (by positivity)
        _ = (N : ℝ) ^ (-D_in) := one_mul _
    calc (P N).real (isoGoodEvent (H N) z v δ B)ᶜ
        ≤ (P N).real (E₁ ∪ (E₂ ∪ E₃)) := measureReal_mono hsub
      _ ≤ (P N).real E₁ + (P N).real (E₂ ∪ E₃) := measureReal_union_le _ _
      _ ≤ (P N).real E₁ + ((P N).real E₂ + (P N).real E₃) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ 3 * (N : ℝ) ^ (-D_in) := by linarith
  -- Bound `Real.sqrt (P.real E_ent_set) ≤ K_ent ^ q_ent * N^(-(D_out + 2p + E_ent + 2))`
  have hEent_sqrt : Real.sqrt ((P N).real {ω | ∃ x y : Fin N, 1 < ‖H N ω x y‖}) ≤
      K_ent ^ q_ent * (N : ℝ) ^ (-(D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2)) := by
    have hEq : {ω | ∃ x y : Fin N, 1 < ‖H N ω x y‖} =
        ⋃ p' ∈ (Finset.univ : Finset (Fin N × Fin N)),
          {ω | Real.sqrt N / Real.sqrt N < ‖H N ω p'.1 p'.2‖} := by
      ext ω
      simp [div_self (Real.sqrt_pos.mpr hN_pos).ne']
    have hPE_le : (P N).real {ω | ∃ x y : Fin N, 1 < ‖H N ω x y‖} ≤
        K_ent ^ (2 * q_ent) * (N : ℝ) ^ ((2 : ℝ) - (q_ent : ℝ)) := by
      rw [hEq]
      refine (iso_measureReal_biUnion_le _ _).trans ?_
      have hterm (p' : Fin N × Fin N) :
          (P N).real {ω | Real.sqrt N / Real.sqrt N < ‖H N ω p'.1 p'.2‖} ≤
            (K_ent / Real.sqrt N) ^ (2 * q_ent) :=
        measureReal_norm_entry_gt_le hN1 q_ent hqent1 (Real.sqrt_pos.mpr hN_pos)
          (hKent_mom N hN1 p'.1 p'.2).1
          ((hKent_mom N hN1 p'.1 p'.2).2 (2 * q_ent) (by omega) le_rfl)
      calc ∑ p' : Fin N × Fin N, _
          ≤ ∑ _p' : Fin N × Fin N, (K_ent / Real.sqrt N) ^ (2 * q_ent) :=
            Finset.sum_le_sum fun p' _ ↦ hterm p'
        _ = (N : ℝ) ^ 2 * (K_ent ^ (2 * q_ent) / (N : ℝ) ^ q_ent) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, ← sq, div_pow]
            congr 2; rw [pow_mul, Real.sq_sqrt hN_pos.le]
        _ = K_ent ^ (2 * q_ent) * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(q_ent : ℝ))) := by
            rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv]; ring
        _ = K_ent ^ (2 * q_ent) * (N : ℝ) ^ ((2 : ℝ) - (q_ent : ℝ)) := by
            rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    have hq_exp : (2 : ℝ) - (q_ent : ℝ) ≤ -(2 * (D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2)) := by
      have h1 : 2 * (D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2) + 2 ≤ (q_ent : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      linarith
    have hPE_le2 : (P N).real {ω | ∃ x y : Fin N, 1 < ‖H N ω x y‖} ≤
        (K_ent ^ q_ent * (N : ℝ) ^ (-(D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2))) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm q_ent 2, ← Real.rpow_natCast ((N : ℝ) ^ _),
        ← Real.rpow_mul hN_pos.le]
      exact hPE_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1r (by rw [Nat.cast_ofNat]; linarith [hq_exp]))
        (by positivity))
    rw [← Real.sqrt_sq (by positivity :
      0 ≤ K_ent ^ q_ent * (N : ℝ) ^ (-(D_out + ((2 * p + E_ent : ℕ) : ℝ) + 2)))]
    exact Real.sqrt_le_sqrt hPE_le2
  -- Apply Markov at threshold `t = N^(4δ) * isoControl N z B`
  have hCm_nn : 0 ≤ C_main :=
    Finset.sum_nonneg fun k _ ↦ isoMainTermConst_nonneg M k (by linarith) hc2_nn
  have hCr_nn : 0 ≤ C_row :=
    Finset.sum_nonneg fun k _ ↦ isoRowPolyConst_nonneg M k hc2_nn
  have hClead_nn : 0 ≤ C_lead := by dsimp only [C_lead]; positivity
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  have hCmom_nn : 0 ≤ C_mom := by dsimp only [C_mom]; positivity
  have hCbad_nn : 0 ≤ C_bad := by dsimp only [C_bad]; positivity
  have hCent_nn : 0 ≤ C_ent := by dsimp only [C_ent]; positivity
  exact isoBootstrap_markov_combine hN1 hτ0 hδ0 hz hB0 hp_bd rfl
    hCmom_nn hCbad_nn hCent_nn (by linarith) hZ_int hZ_mom hEgood_compl hEent_sqrt
    (hN₈ N hN8_le hN1) (hN₉ N hN9_le hN1) (hN₁₀ N hN10_le hN1)

end SingleStep

end ProbabilityTheory
