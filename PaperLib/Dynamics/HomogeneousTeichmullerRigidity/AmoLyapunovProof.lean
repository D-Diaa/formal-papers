module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLowerChambers
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoPeriodicSpectrum
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoPerturbLiouville
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoSpectralContinuity

/-!
# Proof of the Bourgain–Jitomirskaya–Avila Almost Mathieu Lyapunov Formula

Completes the Non-Liouville multi-scale Avalanche bootstrap
(`amo_lyapunov_nonliouville_contradiction`) and combines it with the Herman–Jensen lower bound
(`complexifiedLyapunov_almostMathieu_ge`) and the Liouville contradiction
(`amo_lyapunov_liouville_contradiction`) to prove
`bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof` for every irrational frequency $\alpha$,
coupling $\lambda > 0$, spectral energy $E \in \Sigma_{\lambda, \alpha}$, and shift
$\varepsilon \in \mathbb{R}$.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory Set Topology PaperLib.Dynamics

namespace Dynamics

public section

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ

/-! ### 1. Non-Liouville Scale Sequence, Multi-Scale Induction, and Final Contradiction -/

private lemma amo_nonliouville_scale_seq {M γ κ : ℝ} (hM_pos : 0 < M) (hγ_pos : 0 < γ)
    (hκ_pos : 0 < κ) {Q_min N₀ : ℕ}
    (hQmin_le : Q_min ≤ Nat.floor ((γ / (160 * M)) * (N₀ : ℝ)))
    (hQ_step : ∀ Q : ℕ, Q_min ≤ Q →
      2 ≤ Q ∧ 2 ≤ Nat.floor (Real.exp ((κ / 2) * Real.log (Q : ℝ))) ∧
        Real.exp (2 / κ) ≤ (Nat.floor (Real.exp ((κ / 2) * Real.log (Q : ℝ))) : ℝ)) :
    let Qof : ℕ → ℕ := fun N ↦ Nat.floor ((γ / (160 * M)) * (N : ℝ))
    let mof : ℕ → ℕ := fun N ↦ Nat.floor (Real.exp ((κ / 2) * Real.log (Qof N : ℝ)))
    let Rof : ℕ → ℝ := fun N ↦ Real.exp (-(κ / 2) * Real.log (Qof N : ℝ))
    let Nseq : ℕ → ℕ := Nat.rec N₀ (fun _ n ↦ mof n * n)
    ∀ k : ℕ, N₀ ≤ Nseq k ∧ Qof N₀ ≤ Qof (Nseq k) ∧ k ≤ Qof (Nseq k) ∧
      Rof (Nseq k) ≤ (1 / 2 : ℝ) ^ k * Rof N₀ := by
  intro Qof mof Rof Nseq k
  induction k with
  | zero =>
    change N₀ ≤ N₀ ∧ Qof N₀ ≤ Qof N₀ ∧ 0 ≤ Qof N₀ ∧ Rof N₀ ≤ (1 / 2 : ℝ) ^ 0 * Rof N₀
    simp
  | succ k ih =>
    obtain ⟨hN_ge, hQ_ge, hk_le, hR_le⟩ := ih
    have hQmin_k : Q_min ≤ Qof (Nseq k) := hQmin_le.trans hQ_ge
    obtain ⟨hQk2, hmk2, hmk_exp⟩ := hQ_step (Qof (Nseq k)) hQmin_k
    have hmk2' : 2 ≤ mof (Nseq k) := hmk2
    have hN_next : Nseq (k + 1) = mof (Nseq k) * Nseq k := rfl
    have hN_ge' : N₀ ≤ Nseq (k + 1) := by
      rw [hN_next]; exact hN_ge.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hQ_mul : mof (Nseq k) * Qof (Nseq k) ≤ Qof (Nseq (k + 1)) := by
      rw [hN_next]; exact floor_mul_ge_mul_floor (by positivity) (mof (Nseq k)) (Nseq k)
    have hQ_ge' : Qof N₀ ≤ Qof (Nseq (k + 1)) :=
      hQ_ge.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hQ_mul)
    have hk_le' : k + 1 ≤ Qof (Nseq (k + 1)) := by
      have : 2 * Qof (Nseq k) ≤ mof (Nseq k) * Qof (Nseq k) := Nat.mul_le_mul_right _ hmk2'
      omega
    have hR_step : Rof (Nseq (k + 1)) ≤ (1 / 2 : ℝ) * Rof (Nseq k) := by
      have hQ_k_pos : (0 : ℝ) < Qof (Nseq k) := by exact_mod_cast (by omega : 0 < Qof (Nseq k))
      have hm_k_pos : (0 : ℝ) < mof (Nseq k) := by exact_mod_cast (by omega : 0 < mof (Nseq k))
      have hQ_mul_r : (mof (Nseq k) : ℝ) * (Qof (Nseq k) : ℝ) ≤ (Qof (Nseq (k + 1)) : ℝ) := by
        exact_mod_cast hQ_mul
      have hlog_mul : Real.log (mof (Nseq k) : ℝ) + Real.log (Qof (Nseq k) : ℝ) ≤
          Real.log (Qof (Nseq (k + 1)) : ℝ) := by
        rw [← Real.log_mul hm_k_pos.ne' hQ_k_pos.ne']
        exact Real.log_le_log (mul_pos hm_k_pos hQ_k_pos) hQ_mul_r
      have hlog_m : 2 / κ ≤ Real.log (mof (Nseq k) : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hmk_exp
        rwa [Real.log_exp] at this
      have h1 : 1 + (κ / 2) * Real.log (Qof (Nseq k) : ℝ) ≤
          (κ / 2) * Real.log (Qof (Nseq (k + 1)) : ℝ) := by
        have hκm : 1 ≤ (κ / 2) * Real.log (mof (Nseq k) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_m (by positivity : 0 ≤ κ / 2)
          have hc : (κ / 2) * (2 / κ) = 1 := by field_simp [hκ_pos.ne']
          linarith
        nlinarith
      have hexp_half : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      calc Rof (Nseq (k + 1))
          = Real.exp (-(κ / 2) * Real.log (Qof (Nseq (k + 1)) : ℝ)) := rfl
        _ ≤ Real.exp (-1 + -(κ / 2) * Real.log (Qof (Nseq k) : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1) * Rof (Nseq k) := Real.exp_add _ _
        _ ≤ (1 / 2 : ℝ) * Rof (Nseq k) :=
            mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
    have hR_le' : Rof (Nseq (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) * Rof N₀ := by
      rw [pow_succ']
      calc Rof (Nseq (k + 1)) ≤ (1 / 2 : ℝ) * Rof (Nseq k) := hR_step
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * Rof N₀) :=
            mul_le_mul_of_nonneg_left hR_le (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * Rof N₀ := by ring
    exact ⟨hN_ge', hQ_ge', hk_le', hR_le'⟩

private lemma amo_nonliouville_induction {α β lam E E' ε M γ L : ℝ} (hlam : 0 < lam)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hM_ge1 : 1 ≤ M) (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hγ_le_L : γ ≤ L)
    (hE'_le1 : |E' - E| ≤ 1)
    {B_scale Q_min N₁ N₀ q r : ℕ} (hN₁_pos : 1 ≤ N₁) (hN₀_N₁ : N₁ ≤ N₀)
    (hB_ge2 : 2 ≤ B_scale) (hB_scale : (41504 * M / (γ / 40)) ^ 2 ≤ (B_scale : ℝ))
    (hN₀_μ : 16 ≤ Real.exp ((3 / 8 : ℝ) * (N₀ : ℝ) * γ))
    (hQmin_le_QN₀ : Q_min ≤ Nat.floor ((γ / (160 * M)) * (N₀ : ℝ)))
    (hQ_props : ∀ Q : ℕ, Q_min ≤ Q →
      2 ≤ Q ∧ (B_scale : ℝ) ≤ Real.log (Q : ℝ) / (16 * M) ∧
        2 ≤ Nat.floor (Real.exp (((γ / (655360 * M) / (32 * M)) / 2) * Real.log (Q : ℝ))) ∧
        (4 * M + 14 + 160 * M / (γ / (655360 * M))) *
          Real.exp (-((γ / (655360 * M) / (32 * M)) / 2) * Real.log (Q : ℝ)) ≤ γ / 2000)
    (hden_lb : ∀ {Q b : ℕ} {a : ℤ}, Q_min ≤ Q → 1 ≤ b → Nat.Coprime a.natAbs b →
      |α - (a : ℝ) / (b : ℝ)| ≤ 1 / (Q : ℝ) → Real.log (Q : ℝ) / (16 * M) < (b : ℝ))
    (hN₁ : ∀ N ≥ N₁,
      |qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) N - L| ≤ γ / 100)
    (hpert0 : ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      |qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (s * N₀) -
        qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) (s * N₀)| ≤ γ / 1000)
    (hpq_le_invq2 : |α - β| ≤ 1 / ((q : ℝ) ^ 2))
    {Nseq : ℕ → ℕ} (hNseq0 : Nseq 0 = N₀)
    (hNseq_succ : ∀ k, Nseq (k + 1) =
      Nat.floor (Real.exp (((γ / (655360 * M) / (32 * M)) / 2) *
        Real.log ((Nat.floor ((γ / (160 * M)) * (Nseq k : ℝ)) : ℕ) : ℝ))) * Nseq k)
    (hNseq_props : ∀ k : ℕ, N₀ ≤ Nseq k ∧
      Nat.floor ((γ / (160 * M)) * (N₀ : ℝ)) ≤ Nat.floor ((γ / (160 * M)) * (Nseq k : ℝ)) ∧
      Real.exp (-((γ / (655360 * M) / (32 * M)) / 2) *
          Real.log ((Nat.floor ((γ / (160 * M)) * (Nseq k : ℝ)) : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ k *
          Real.exp (-((γ / (655360 * M) / (32 * M)) / 2) *
            Real.log ((Nat.floor ((γ / (160 * M)) * (N₀ : ℝ)) : ℕ) : ℝ)))
    (hr_min : ∀ k < r, Nat.floor ((γ / (160 * M)) * (Nseq k : ℝ)) ≤ q) :
    ∀ k ≤ r,
      |qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (Nseq k) -
        qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * Nseq k)| ≤
          (γ / 40) * (1 / 2 : ℝ) ^ k ∧
      L - γ / 20 - (γ / 8) * (1 - (1 / 2 : ℝ) ^ k) ≤
        qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (Nseq k) := by
  have hM_pos : 0 < M := by linarith
  have hN₀_ge1 : 1 ≤ N₀ := hN₁_pos.trans hN₀_N₁
  set c_star : ℝ := γ / (655360 * M)
  set κ : ℝ := c_star / (32 * M)
  set C_err : ℝ := 4 * M + 14 + 160 * M / c_star
  have hc_pos : 0 < c_star := by dsimp [c_star]; positivity
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  let Qof : ℕ → ℕ := fun N ↦ Nat.floor ((γ / (160 * M)) * (N : ℝ))
  let mof : ℕ → ℕ := fun N ↦ Nat.floor (Real.exp ((κ / 2) * Real.log (Qof N : ℝ)))
  let Rof : ℕ → ℝ := fun N ↦ Real.exp (-(κ / 2) * Real.log (Qof N : ℝ))
  let L_n : ℕ → ℝ := fun n ↦ qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) n
  intro k
  induction k with
  | zero =>
    intro _
    have h1 := hN₁ N₀ hN₀_N₁
    have h2 := hN₁ (2 * N₀) (by omega)
    have hp1 := hpert0 1 le_rfl (by omega)
    have hp2 := hpert0 2 (by omega) le_rfl
    rw [one_mul] at hp1
    have ha1 : |L_n N₀ - L| ≤ 11 * γ / 1000 := by
      have := (abs_le.mp h1).1; have := (abs_le.mp h1).2
      have := (abs_le.mp hp1).1; have := (abs_le.mp hp1).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ha2 : |L_n (2 * N₀) - L| ≤ 11 * γ / 1000 := by
      have := (abs_le.mp h2).1; have := (abs_le.mp h2).2
      have := (abs_le.mp hp2).1; have := (abs_le.mp hp2).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |L_n (Nseq 0) - L_n (2 * Nseq 0)| ≤ (γ / 40) * (1 / 2 : ℝ) ^ 0 ∧
      L - γ / 20 - (γ / 8) * (1 - (1 / 2 : ℝ) ^ 0) ≤ L_n (Nseq 0)
    rw [hNseq0]
    simp only [pow_zero, mul_one, sub_self, mul_zero, sub_zero]
    refine ⟨?_, ?_⟩
    · have := (abs_le.mp ha1).1; have := (abs_le.mp ha1).2
      have := (abs_le.mp ha2).1; have := (abs_le.mp ha2).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have := (abs_le.mp ha1).1; linarith
  | succ k ih =>
    intro hk_le
    have hk_lt : k < r := Nat.lt_of_succ_le hk_le
    obtain ⟨hdiff_k, hlb_k⟩ := ih hk_lt.le
    obtain ⟨hNk_ge, hQk_ge, hRk_le⟩ := hNseq_props k
    have hQmin_k : Q_min ≤ Qof (Nseq k) := hQmin_le_QN₀.trans hQk_ge
    obtain ⟨hQk2, hBk_le, hmk2, _⟩ := hQ_props (Qof (Nseq k)) hQmin_k
    have hCerr0 : C_err * Rof N₀ ≤ γ / 2000 := (hQ_props (Qof N₀) hQmin_le_QN₀).2.2.2
    have hQk_le_q : Qof (Nseq k) ≤ q := hr_min k hk_lt
    obtain ⟨ak, bk, hbk1, hbk_le_Qk, hcop_k, hdist_k⟩ :=
      exists_dirichlet_approx α (by omega : 1 ≤ Qof (Nseq k))
    have hQk_rpos : (0 : ℝ) < Qof (Nseq k) := by exact_mod_cast (by omega : 0 < Qof (Nseq k))
    have hdist_invQ : |α - (ak : ℝ) / (bk : ℝ)| ≤ 1 / (Qof (Nseq k) : ℝ) := by
      refine hdist_k.trans (one_div_le_one_div_of_le hQk_rpos ?_)
      have : (1 : ℝ) ≤ (bk : ℝ) := by exact_mod_cast hbk1
      nlinarith
    have hbk_gt_log : Real.log (Qof (Nseq k) : ℝ) / (16 * M) < (bk : ℝ) :=
      hden_lb hQmin_k hbk1 hcop_k hdist_invQ
    have hbk_ge_B : B_scale ≤ bk := by exact_mod_cast (hBk_le.trans_lt hbk_gt_log).le
    have hbk2 : 2 ≤ bk := hB_ge2.trans hbk_ge_B
    have hbk_scale : (41504 * M / (γ / 40)) ^ 2 ≤ (bk : ℝ) :=
      hB_scale.trans (by exact_mod_cast hbk_ge_B)
    have happrox_k : |β - (ak : ℝ) / (bk : ℝ)| ≤ 2 / ((bk : ℝ) ^ 2) := by
      have hbk_rpos : (0 : ℝ) < (bk : ℝ) := by exact_mod_cast hbk1
      have h1 : |α - (ak : ℝ) / (bk : ℝ)| ≤ 1 / ((bk : ℝ) ^ 2) := by
        refine hdist_k.trans (one_div_le_one_div_of_le (by positivity) ?_)
        have hle : (bk : ℝ) ≤ (Qof (Nseq k) : ℝ) := by exact_mod_cast hbk_le_Qk
        nlinarith
      have h2 : |β - α| ≤ 1 / ((bk : ℝ) ^ 2) := by
        rw [abs_sub_comm]
        refine hpq_le_invq2.trans (one_div_le_one_div_of_le (by positivity) ?_)
        have hle : (bk : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hbk_le_Qk.trans hQk_le_q)
        nlinarith
      have htri : |β - (ak : ℝ) / (bk : ℝ)| ≤ |β - α| + |α - (ak : ℝ) / (bk : ℝ)| := by
        have : β - (ak : ℝ) / (bk : ℝ) = (β - α) + (α - (ak : ℝ) / (bk : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      have hadd : 1 / ((bk : ℝ) ^ 2) + 1 / ((bk : ℝ) ^ 2) = 2 / ((bk : ℝ) ^ 2) := by ring
      linarith only [h1, h2, htri, hadd]
    have hshift_k : 2 * (bk : ℝ) * M / (Nseq k : ℝ) ≤ γ / 80 := by
      have hNk_pos : (0 : ℝ) < (Nseq k : ℝ) := by exact_mod_cast (hN₀_ge1.trans hNk_ge)
      have hbk_le_fl : (bk : ℝ) ≤ (γ / (160 * M)) * (Nseq k : ℝ) :=
        (by exact_mod_cast hbk_le_Qk : (bk : ℝ) ≤ (Qof (Nseq k) : ℝ)).trans
          (Nat.floor_le (by positivity))
      rw [div_le_iff₀ hNk_pos]
      have h1 := mul_le_mul_of_nonneg_left hbk_le_fl (by positivity : 0 ≤ 2 * M)
      have h2 : 2 * M * ((γ / (160 * M)) * (Nseq k : ℝ)) = γ / 80 * (Nseq k : ℝ) := by
        field_simp [hM_pos.ne']; ring
      linarith only [h1, h2]
    have hμ_k : 16 ≤ Real.exp ((3 / 8 : ℝ) * (Nseq k : ℝ) * γ) :=
      hN₀_μ.trans (Real.exp_le_exp.mpr (by
        have hle : (N₀ : ℝ) ≤ (Nseq k : ℝ) := by exact_mod_cast hNk_ge
        nlinarith only [hle, hγ_pos]))
    have hpow_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hLN_k : γ / 2 ≤ L_n (Nseq k) := by
      change γ / 2 ≤ qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (Nseq k)
      nlinarith only [hlb_k, hγ_le_L, hγ_pos, hpow_nn]
    have hL2N_k : L_n (Nseq k) - L_n (2 * Nseq k) ≤ γ / 40 := by
      have h1 := (abs_le.mp hdiff_k).2
      change qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (Nseq k) -
        qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * Nseq k) ≤ γ / 40
      nlinarith only [h1, hγ_pos, hpow_le1]
    have hjump_s : ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
        |L_n ((s * mof (Nseq k)) * Nseq k) + L_n (Nseq k) - 2 * L_n (2 * Nseq k)| ≤
          (γ / 2000) * (1 / 2 : ℝ) ^ k := by
      intro s hs1 hs2
      have hmk2' : 2 ≤ mof (Nseq k) := hmk2
      have hsm2 : 2 ≤ s * mof (Nseq k) := hmk2'.trans (Nat.le_mul_of_pos_left _ hs1)
      have hj := amo_avalanche_jump hlam hM_eq hM_pos hE'_le1 hγ_pos hbk2
        (hN₀_ge1.trans hNk_ge) hsm2 hcop_k happrox_k hshift_k hbk_scale hμ_k hLN_k hL2N_k
      have herr := amo_nonliouville_error_bound hM_ge1 hγ_pos hγ_le1 (hN₀_ge1.trans hNk_ge)
        hmk2' hs1 hs2 hQk2 rfl hbk_gt_log
      have hbound_k : C_err * Rof (Nseq k) ≤ (γ / 2000) * (1 / 2 : ℝ) ^ k := by
        calc C_err * Rof (Nseq k) ≤ C_err * ((1 / 2 : ℝ) ^ k * Rof N₀) :=
              mul_le_mul_of_nonneg_left hRk_le hCerr_pos.le
          _ = (C_err * Rof N₀) * (1 / 2 : ℝ) ^ k := by ring
          _ ≤ (γ / 2000) * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hCerr0 hpow_nn
      exact hj.trans (herr.trans hbound_k)
    have hj1 := hjump_s 1 le_rfl (by omega)
    have hj2 := hjump_s 2 (by omega) le_rfl
    rw [one_mul] at hj1
    have hN_next : Nseq (k + 1) = mof (Nseq k) * Nseq k := hNseq_succ k
    have h2N_next : 2 * Nseq (k + 1) = (2 * mof (Nseq k)) * Nseq k := by rw [hN_next]; ring
    change |L_n (Nseq (k + 1)) - L_n (2 * Nseq (k + 1))| ≤ (γ / 40) * (1 / 2 : ℝ) ^ (k + 1) ∧
      L - γ / 20 - (γ / 8) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤ L_n (Nseq (k + 1))
    rw [h2N_next, hN_next]
    refine ⟨?_, ?_⟩
    · have h1 := (abs_le.mp hj1).1; have h2 := (abs_le.mp hj1).2
      have h3 := (abs_le.mp hj2).1; have h4 := (abs_le.mp hj2).2
      rw [pow_succ']
      exact abs_le.mpr ⟨by nlinarith only [h1, h2, h3, h4, hγ_pos, hpow_nn],
        by nlinarith only [h1, h2, h3, h4, hγ_pos, hpow_nn]⟩
    · have h1 := (abs_le.mp hj1).1
      have h2 := (abs_le.mp hdiff_k).2
      have hlb_k' : L - γ / 20 - (γ / 8) * (1 - (1 / 2 : ℝ) ^ k) ≤ L_n (Nseq k) := hlb_k
      rw [pow_succ']
      nlinarith only [h1, h2, hlb_k', hγ_pos, hpow_nn]

private lemma amo_nonliouville_final {lam E E' ε M γ L₀ L : ℝ} (hlam : 0 < lam)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hL₀_eq : L₀ = max (Real.log lam + 2 * Real.pi * |ε|) 0)
    (hM_ge1 : 1 ≤ M) (hγ_pos : 0 < γ) (hγ_le : γ ≤ L - L₀) (hγ_le1 : γ ≤ 1)
    (hE'_le1 : |E' - E| ≤ 1)
    {p : ℤ} {q N_r r : ℕ} (hq2 : 2 ≤ q) (hcop_pq : Nat.Coprime p.natAbs q)
    (hNr_ge1 : 1 ≤ N_r)
    {x₀ : ℝ} (hE'_spec : E' ∈ spectrum ℝ (almostMathieuOperator lam ((p : ℝ) / q) x₀))
    (hq_scale : (41504 * M / (γ / 40)) ^ 2 ≤ (q : ℝ))
    (hq_1200 : 1200 * M / γ ≤ (q : ℝ))
    (hq_log : 4 * (Real.log 7 + Real.log 4) / γ ≤ (q : ℝ))
    (hq_t3 : 80 * 27 * 600 * M / ((γ / (655360 * M)) ^ 3 * γ) ≤ (q : ℝ))
    (hr_gt : q < Nat.floor ((γ / (160 * M)) * (N_r : ℝ)))
    (hQr2 : 2 ≤ Nat.floor ((γ / (160 * M)) * (N_r : ℝ)))
    (hCerr_r : (4 * M + 14 + 160 * M / (γ / (655360 * M))) *
      Real.exp (-((γ / (655360 * M) / (32 * M)) / 2) *
        Real.log ((Nat.floor ((γ / (160 * M)) * (N_r : ℝ)) : ℕ) : ℝ)) ≤ γ / 2000)
    (hμ_r : 16 ≤ Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ))
    (hdiff_r : |qpLogNormAvg ((p : ℝ) / q) (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N_r -
      qpLogNormAvg ((p : ℝ) / q) (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * N_r)| ≤
        (γ / 40) * (1 / 2 : ℝ) ^ r)
    (hlb_r : L - γ / 20 - (γ / 8) * (1 - (1 / 2 : ℝ) ^ r) ≤
      qpLogNormAvg ((p : ℝ) / q) (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N_r) : False := by
  have hM_pos : 0 < M := by linarith
  have hL₀_nn : 0 ≤ L₀ := by rw [hL₀_eq]; exact le_max_right _ 0
  have hγ_le_L : γ ≤ L := by linarith
  have hq_pos : 0 < q := by omega
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  set β : ℝ := (p : ℝ) / (q : ℝ)
  set c_star : ℝ := γ / (655360 * M)
  set κ : ℝ := c_star / (32 * M)
  set C_err : ℝ := 4 * M + 14 + 160 * M / c_star
  set Qr : ℕ := Nat.floor ((γ / (160 * M)) * (N_r : ℝ))
  set Rr : ℝ := Real.exp (-(κ / 2) * Real.log (Qr : ℝ))
  have hc_pos : 0 < c_star := by dsimp [c_star]; positivity
  let L_n : ℕ → ℝ := fun n ↦ qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) n
  have hpow_r_le1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_r_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  have happrox_r : |β - (p : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2) := by
    dsimp [β]; rw [sub_self, abs_zero]; positivity
  have hshift_r : 2 * (q : ℝ) * M / (N_r : ℝ) ≤ γ / 80 := by
    have hNr_pos : (0 : ℝ) < (N_r : ℝ) := by exact_mod_cast hNr_ge1
    have hq_le_fl : (q : ℝ) ≤ (γ / (160 * M)) * (N_r : ℝ) :=
      (by exact_mod_cast hr_gt.le : (q : ℝ) ≤ (Qr : ℝ)).trans (Nat.floor_le (by positivity))
    rw [div_le_iff₀ hNr_pos]
    have h1 := mul_le_mul_of_nonneg_left hq_le_fl (by positivity : 0 ≤ 2 * M)
    have h2 : 2 * M * ((γ / (160 * M)) * (N_r : ℝ)) = γ / 80 * (N_r : ℝ) := by
      field_simp [hM_pos.ne']; ring
    linarith
  have hLN_r : γ / 2 ≤ L_n N_r := by
    change γ / 2 ≤ qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N_r
    nlinarith only [hlb_r, hγ_le_L, hγ_pos, hpow_r_nn]
  have hL2N_r : L_n N_r - L_n (2 * N_r) ≤ γ / 40 := by
    have h1 := (abs_le.mp hdiff_r).2
    change qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N_r -
      qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * N_r) ≤ γ / 40
    nlinarith only [h1, hγ_pos, hpow_r_le1]
  have hfinal_s : ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      |L_n ((s * q) * N_r) + L_n N_r - 2 * L_n (2 * N_r)| ≤ γ / 200 := by
    intro s hs1 hs2
    have hsq2 : 2 ≤ s * q := hq2.trans (Nat.le_mul_of_pos_left q hs1)
    have hj := amo_avalanche_jump hlam hM_eq hM_pos hE'_le1 hγ_pos hq2 hNr_ge1
      hsq2 hcop_pq happrox_r hshift_r hq_scale hμ_r hLN_r hL2N_r
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hs_le2 : (s : ℝ) ≤ 2 := by exact_mod_cast hs2
    have ht1 : 2 * M / ((s * q : ℕ) : ℝ) ≤ γ / 600 := by
      have hsq_ge : (q : ℝ) ≤ ((s * q : ℕ) : ℝ) := by
        push_cast; nlinarith only [hs_ge1, hq_rpos]
      calc 2 * M / ((s * q : ℕ) : ℝ) ≤ 2 * M / (q : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hq_rpos hsq_ge
        _ ≤ γ / 600 := by
            rw [div_le_div_iff₀ hq_rpos (by norm_num : (0 : ℝ) < 600)]
            have h1 := (div_le_iff₀ hγ_pos).mp hq_1200
            linarith only [h1]
    have ht2 : 14 / ((N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ)) ≤ γ / 600 := by
      have hQr_pos : (0 : ℝ) < (Qr : ℝ) := by exact_mod_cast (by omega : 0 < Qr)
      have hQr_ge1 : (1 : ℝ) ≤ (Qr : ℝ) := by exact_mod_cast (by omega : 1 ≤ Qr)
      have hlogQr_nn : 0 ≤ Real.log (Qr : ℝ) := Real.log_nonneg hQr_ge1
      have hNr_pos : (0 : ℝ) < (N_r : ℝ) := by exact_mod_cast hNr_ge1
      have hκ_le1 : κ / 2 ≤ 1 := by
        have h1 : c_star ≤ 1 := by
          dsimp [c_star]; rw [div_le_one (by positivity)]; linarith only [hM_ge1, hγ_le1]
        have h2 : κ ≤ 1 := by
          dsimp [κ]; rw [div_le_one (by positivity)]; linarith only [h1, hM_ge1]
        linarith only [h2]
      have hQr_le_Nr : (Qr : ℝ) ≤ (N_r : ℝ) := by
        have hfl : (Qr : ℝ) ≤ (γ / (160 * M)) * (N_r : ℝ) := Nat.floor_le (by positivity)
        have hc : γ / (160 * M) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hM_ge1, hγ_le1]
        nlinarith only [hfl, hc, hNr_pos]
      have hE_le : Real.exp ((κ / 2) * Real.log (Qr : ℝ)) ≤
          (N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ) := by
        calc Real.exp ((κ / 2) * Real.log (Qr : ℝ))
            ≤ Real.exp (1 * Real.log (Qr : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ_le1 hlogQr_nn)
          _ = (Qr : ℝ) := by rw [one_mul, Real.exp_log hQr_pos]
          _ ≤ (N_r : ℝ) := hQr_le_Nr
          _ ≤ (N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ) :=
              le_mul_of_one_le_right hNr_pos.le (Real.one_le_exp (by positivity))
      have hinv : 1 / ((N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ)) ≤ Rr := by
        rw [div_le_iff₀ (mul_pos hNr_pos (Real.exp_pos _))]
        have h1 : Rr * Real.exp ((κ / 2) * Real.log (Qr : ℝ)) ≤
            Rr * ((N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ)) :=
          mul_le_mul_of_nonneg_left hE_le (Real.exp_pos _).le
        have hcan : Rr * Real.exp ((κ / 2) * Real.log (Qr : ℝ)) = 1 := by
          dsimp [Rr]; rw [← Real.exp_add]; simp
        linarith only [h1, hcan]
      have h14_le : (14 : ℝ) ≤ C_err := by
        have h1 : 0 < 4 * M := by linarith only [hM_pos]
        have h2 : 0 < 160 * M / c_star := div_pos (by linarith only [hM_pos]) hc_pos
        change (14 : ℝ) ≤ 4 * M + 14 + 160 * M / c_star
        linarith only [h1, h2]
      calc 14 / ((N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ))
          = 14 * (1 / ((N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ))) := by ring
        _ ≤ 14 * Rr := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ ≤ C_err * Rr := mul_le_mul_of_nonneg_right h14_le (Real.exp_pos _).le
        _ ≤ γ / 2000 := hCerr_r
        _ ≤ γ / 600 := by linarith only [hγ_pos]
    have ht3 : 40 * ((s * q : ℕ) : ℝ) * (q : ℝ) * M *
        Real.exp (-((q : ℝ) * γ / (655360 * M))) ≤ γ / 600 := by
      have hsq_le : ((s * q : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
        push_cast; nlinarith only [hs_le2, hq_rpos]
      have harg : -((q : ℝ) * γ / (655360 * M)) = -c_star * (q : ℝ) := by dsimp [c_star]; ring
      rw [harg]
      have hdec := sq_mul_exp_neg_le hc_pos hq_rpos
      have hc3_pos : 0 < c_star ^ 3 := pow_pos hc_pos 3
      calc 40 * ((s * q : ℕ) : ℝ) * (q : ℝ) * M * Real.exp (-c_star * (q : ℝ))
          ≤ 40 * (2 * (q : ℝ)) * (q : ℝ) * M * Real.exp (-c_star * (q : ℝ)) := by
            have hqM : 0 ≤ (q : ℝ) * M := mul_nonneg hq_rpos.le hM_pos.le
            have h1 : 40 * ((s * q : ℕ) : ℝ) * (q : ℝ) * M ≤
                40 * (2 * (q : ℝ)) * (q : ℝ) * M := by
              have h2 : 40 * ((s * q : ℕ) : ℝ) ≤ 40 * (2 * (q : ℝ)) := by linarith only [hsq_le]
              have h3 := mul_le_mul_of_nonneg_right h2 hqM
              linarith only [h3]
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 80 * M * ((q : ℝ) ^ 2 * Real.exp (-c_star * (q : ℝ))) := by ring
        _ ≤ 80 * M * (27 / (c_star ^ 3 * (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hdec (by linarith only [hM_pos])
        _ = 80 * 27 * M / (c_star ^ 3 * (q : ℝ)) := by ring
        _ ≤ γ / 600 := by
            rw [div_le_div_iff₀ (mul_pos hc3_pos hq_rpos) (by norm_num : (0 : ℝ) < 600)]
            have h1 := (div_le_iff₀ (mul_pos hc3_pos hγ_pos)).mp hq_t3
            nlinarith only [h1]
    have hj' : |L_n ((s * q) * N_r) + L_n N_r - 2 * L_n (2 * N_r)| ≤
        2 * M / ((s * q : ℕ) : ℝ) +
          14 / ((N_r : ℝ) * Real.exp ((3 / 8 : ℝ) * (N_r : ℝ) * γ)) +
          40 * ((s * q : ℕ) : ℝ) * (q : ℝ) * M * Real.exp (-((q : ℝ) * γ / (655360 * M))) := hj
    linarith only [hj', ht1, ht2, ht3]
  have hf1 := hfinal_s 1 le_rfl (by omega)
  have hf2 := hfinal_s 2 (by omega) le_rfl
  rw [one_mul] at hf1
  have hmul1 : N_r * q = q * N_r := mul_comm _ _
  have hmul2 : 2 * (N_r * q) = (2 * q) * N_r := by ring
  have hcomb_u : L - 24 * γ / 100 ≤ 2 * L_n (2 * (N_r * q)) - L_n (N_r * q) := by
    rw [hmul2, hmul1]
    have h1 := (abs_le.mp hf1).2
    have h2 := (abs_le.mp hf2).1
    have h3 := (abs_le.mp hdiff_r).2
    have hlb_r' : L - γ / 20 - (γ / 8) * (1 - (1 / 2 : ℝ) ^ r) ≤ L_n N_r := hlb_r
    nlinarith only [h1, h2, h3, hlb_r', hγ_pos, hpow_r_nn, hpow_r_le1]
  have hcayley := qpLyapunov_periodic_ge_cayley (p := p) hq_pos
    (continuous_amoShifted_real lam E' ε) (periodic_amoShifted_real lam E' ε) (s := N_r) hNr_ge1
  simp only [← qpLogNormAvg_def] at hcayley
  have hper_le := complexifiedLyapunov_periodic_le hq_pos hcop_pq hlam hE'_spec ε
  rw [TransferCocycle.complexifiedLyapunov_def] at hper_le
  have hper_eq : TransferCocycle.qpLyapunov β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) =
      TransferCocycle.qpLyapunov ((p : ℝ) / q)
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E' : ℂ)) ε) :=
    congrArg (TransferCocycle.qpLyapunov β) (funext fun x ↦ amoShifted_ofReal lam E' ε x)
  have hlog4_le : Real.log 4 / ((N_r * q : ℕ) : ℝ) ≤ Real.log 4 / (q : ℝ) := by
    have hq_le_Nrq : (q : ℝ) ≤ ((N_r * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left q hNr_ge1
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hq_rpos hq_le_Nrq
  have hlog_le : (Real.log 7 + Real.log 4) / (q : ℝ) ≤ γ / 4 := by
    rw [div_le_div_iff₀ hq_rpos (by norm_num : (0 : ℝ) < 4)]
    have h1 := (div_le_iff₀ hγ_pos).mp hq_log
    linarith only [h1]
  have hlog_add : Real.log 7 / (q : ℝ) + Real.log 4 / (q : ℝ) =
      (Real.log 7 + Real.log 4) / (q : ℝ) := by ring
  have hper_le' : TransferCocycle.qpLyapunov ((p : ℝ) / q)
      (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E' : ℂ)) ε) ≤
      L₀ + Real.log 7 / (q : ℝ) := by
    rw [hL₀_eq]; exact hper_le
  have hcayley' : 2 * L_n (2 * (N_r * q)) - L_n (N_r * q) -
      Real.log 4 / ((N_r * q : ℕ) : ℝ) ≤
      TransferCocycle.qpLyapunov β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) := hcayley
  linarith only [hcayley', hper_le', hper_eq, hcomb_u, hlog4_le, hlog_le, hlog_add, hγ_le, hγ_pos]

/-! ### 2. Non-Liouville Contradiction and Main Theorem -/

private lemma nonliouville_pert0 {α β lam E E' ε M γ C_E L_A η : ℝ}
    (hlam : 0 < lam) (hM_pos : 0 < M)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hCE_pos : 0 < C_E) (hLA_pos : 0 < L_A)
    (hLA_eq : L_A = 4 * Real.pi * lam * Real.exp (2 * Real.pi * |ε|))
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1) {N₀ s : ℕ} (hN₀_ge1 : 1 ≤ N₀) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hβα_le_η2 : |β - α| ≤ η ^ 2) (hE'_le_CEη : |E' - E| ≤ C_E * η) (hE'_le1 : |E' - E| ≤ 1)
    (hη_bd : η ≤ γ / (1000 * (C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M))) :
    |qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (s * N₀) -
      qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) (s * N₀)| ≤ γ / 1000 := by
  have hN₀_rpos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  have hbd_A : ∀ x : ℝ, Real.log ‖(amoShifted lam E ε (x : ℂ) : Mat2ℂ)‖ ≤ M := fun x ↦ by
    rw [hM_eq]; exact log_norm_amoShifted_le hlam (by simp) (by simp; norm_num)
  have hbd_A' : ∀ x : ℝ, Real.log ‖(amoShifted lam E' ε (x : ℂ) : Mat2ℂ)‖ ≤ M := fun x ↦ by
    rw [hM_eq]; exact log_norm_amoShifted_le hlam hE'_le1 (by simp; norm_num)
  have hlip : ∀ x₁ x₂ : ℝ,
      ‖(amoShifted lam E' ε (x₁ : ℂ) : Mat2ℂ) - (amoShifted lam E ε (x₂ : ℂ) : Mat2ℂ)‖ ≤
        |E' - E| + L_A * |x₁ - x₂| := fun x₁ x₂ ↦ by
    rw [hLA_eq]; exact norm_amoShifted_sub_le hlam E' E ε x₁ x₂
  have hdiff := abs_qpLogNormAvg_sub_le (α₁ := β) (α₂ := α)
    (continuous_amoShifted_real lam E' ε) (continuous_amoShifted_real lam E ε)
    hM_pos.le (abs_nonneg _) hLA_pos.le hbd_A' hbd_A hlip (Nat.mul_pos hs1 hN₀_ge1)
  have hs_r : (s : ℝ) ≤ 2 := by exact_mod_cast hs2
  have hsN_le : ((s * N₀ : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
    push_cast; nlinarith only [hs_r, hN₀_rpos]
  have hβα_le_η : |β - α| ≤ η := hβα_le_η2.trans (by nlinarith only [hη_pos, hη_le1])
  have hexp_le : Real.exp (((s * N₀ : ℕ) : ℝ) * M) ≤ Real.exp (2 * (N₀ : ℝ) * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsN_le hM_pos.le)
  have hlin : |E' - E| + L_A * ((s * N₀ : ℕ) : ℝ) * |β - α| ≤
      (C_E + 2 * L_A * (N₀ : ℝ)) * η := by
    have h1 : ((s * N₀ : ℕ) : ℝ) * |β - α| ≤ (2 * (N₀ : ℝ)) * η :=
      mul_le_mul hsN_le hβα_le_η (abs_nonneg _) (by linarith only [hN₀_rpos])
    nlinarith only [hE'_le_CEη, h1, hLA_pos]
  have hsum_nn : 0 ≤ |E' - E| + L_A * ((s * N₀ : ℕ) : ℝ) * |β - α| :=
    add_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg hLA_pos.le (Nat.cast_nonneg _)) (abs_nonneg _))
  have hden_pos : 0 < (C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M) :=
    mul_pos (by nlinarith only [hCE_pos, hLA_pos, hN₀_rpos]) (Real.exp_pos _)
  refine hdiff.trans ?_
  calc Real.exp (((s * N₀ : ℕ) : ℝ) * M) * (|E' - E| + L_A * ((s * N₀ : ℕ) : ℝ) * |β - α|)
      ≤ Real.exp (2 * (N₀ : ℝ) * M) * ((C_E + 2 * L_A * (N₀ : ℝ)) * η) :=
        mul_le_mul hexp_le hlin hsum_nn (Real.exp_pos _).le
    _ = ((C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M)) * η := by ring
    _ ≤ ((C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M)) *
          (γ / (1000 * (C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M))) :=
        mul_le_mul_of_nonneg_left hη_bd hden_pos.le
    _ = γ / 1000 := by field_simp [hden_pos.ne']

private lemma amo_lyapunov_nonliouville_contradiction {α lam E ε M γ L₀ L : ℝ}
    (hα : Irrational α) (hlam : 0 < lam) (hE : E ∈ almostMathieuSpectrum lam α)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hL₀_eq : L₀ = max (Real.log lam + 2 * Real.pi * |ε|) 0)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ L - L₀) (hγ_le1 : γ ≤ 1)
    {N₁ : ℕ} (hN₁_pos : 1 ≤ N₁)
    (hN₁ : ∀ N ≥ N₁,
      |qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) N - L| ≤ γ / 100)
    (hnonliouv : ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ (p : ℤ) (q : ℕ), Q₀ ≤ q → Nat.Coprime p.natAbs q →
      Real.exp (-(16 * M * (q : ℝ))) < |α - (p : ℝ) / (q : ℝ)|) : False := by
  have hM_ge1 : 1 ≤ M := by
    rw [hM_eq]
    have hge1 : (1 : ℝ) ≤ |E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1)) := by
      have : 0 ≤ |E| := abs_nonneg E
      have : 0 < 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1)) := by positivity
      linarith
    linarith [Real.log_nonneg hge1]
  have hM_pos : 0 < M := by linarith
  have hL₀_nn : 0 ≤ L₀ := by rw [hL₀_eq]; exact le_max_right _ 0
  have hγ_le_L : γ ≤ L := by linarith
  obtain ⟨Q₀, _, hQ₀_lb⟩ := hnonliouv
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := exists_pos_dist_le_den hα Q₀
  set C₄ : ℝ := 16 * M
  set C_E : ℝ := 8 + 8 * Real.pi * lam
  set L_A : ℝ := 4 * Real.pi * lam * Real.exp (2 * Real.pi * |ε|)
  set c_star : ℝ := γ / (655360 * M)
  set κ : ℝ := c_star / (32 * M)
  set C_err : ℝ := 4 * M + 14 + 160 * M / c_star
  have hC₄_pos : 0 < C₄ := by dsimp [C₄]; positivity
  have hCE_pos : 0 < C_E := by dsimp [C_E]; positivity
  have hLA_pos : 0 < L_A := by dsimp [L_A]; positivity
  have hc_pos : 0 < c_star := by dsimp [c_star]; positivity
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  set B_scale : ℕ := max Q₀ (max 2 (Nat.ceil ((41504 * M / (γ / 40)) ^ 2)))
  set Q_min : ℕ := max 2 (max (Nat.ceil (1 / c₀) + 2)
    (max (Nat.ceil (Real.exp (C₄ * (B_scale : ℝ))))
      (max (Nat.ceil (Real.exp ((2 / κ) * Real.log (max 3 (Real.exp (2 / κ) + 1)))))
        (Nat.ceil (Real.exp ((2 / κ) * Real.log (max 1 (2000 * C_err / γ))))))))
  let Qof : ℕ → ℕ := fun N ↦ Nat.floor ((γ / (160 * M)) * (N : ℝ))
  let mof : ℕ → ℕ := fun N ↦ Nat.floor (Real.exp ((κ / 2) * Real.log (Qof N : ℝ)))
  set N₀ : ℕ := max N₁ (max (Nat.ceil (8 * Real.log 16 / (3 * γ)) + 1)
    (Nat.ceil ((160 * M / γ) * ((Q_min : ℝ) + 1))))
  have hN₀_N₁ : N₁ ≤ N₀ := le_max_left _ _
  have hN₀_ge1 : 1 ≤ N₀ := hN₁_pos.trans hN₀_N₁
  have hN₀_μ : 16 ≤ Real.exp ((3 / 8 : ℝ) * (N₀ : ℝ) * γ) := by
    have h1 : 8 * Real.log 16 / (3 * γ) ≤ (N₀ : ℝ) := by
      have hceil := Nat.le_ceil (8 * Real.log 16 / (3 * γ))
      have hnat : Nat.ceil (8 * Real.log 16 / (3 * γ)) + 1 ≤ N₀ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hcast : (Nat.ceil (8 * Real.log 16 / (3 * γ)) : ℝ) + 1 ≤ (N₀ : ℝ) := by
        exact_mod_cast hnat
      linarith only [hceil, hcast]
    have h2 : Real.log 16 ≤ (3 / 8 : ℝ) * (N₀ : ℝ) * γ := by
      have h3 := (div_le_iff₀ (by linarith only [hγ_pos] : 0 < 3 * γ)).mp h1
      linarith only [h3]
    calc (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((3 / 8 : ℝ) * (N₀ : ℝ) * γ) := Real.exp_le_exp.mpr h2
  have hQmin_le_QN₀ : Q_min ≤ Qof N₀ := by
    refine Nat.le_floor ?_
    have hnat : Nat.ceil ((160 * M / γ) * ((Q_min : ℝ) + 1)) ≤ N₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h1 : (160 * M / γ) * ((Q_min : ℝ) + 1) ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ / (160 * M))
    have hcancel : (γ / (160 * M)) * ((160 * M / γ) * ((Q_min : ℝ) + 1)) = (Q_min : ℝ) + 1 := by
      field_simp [hγ_pos.ne', hM_pos.ne']
    linarith only [h2, hcancel]
  have hQ_props : ∀ Q : ℕ, Q_min ≤ Q →
      2 ≤ Q ∧ 1 / (Q : ℝ) < c₀ ∧ (B_scale : ℝ) ≤ Real.log (Q : ℝ) / C₄ ∧
        2 ≤ Nat.floor (Real.exp ((κ / 2) * Real.log (Q : ℝ))) ∧
        Real.exp (2 / κ) ≤ (Nat.floor (Real.exp ((κ / 2) * Real.log (Q : ℝ))) : ℝ) ∧
        C_err * Real.exp (-(κ / 2) * Real.log (Q : ℝ)) ≤ γ / 2000 := by
    intro Q hQ
    have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hinv_c₀ : 1 / (Q : ℝ) < c₀ := by
      have h1 : Nat.ceil (1 / c₀) + 2 ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
      have h2 : 1 / c₀ < (Q : ℝ) := by
        have hceil := Nat.le_ceil (1 / c₀)
        have hcast : (Nat.ceil (1 / c₀) : ℝ) + 2 ≤ (Q : ℝ) := by exact_mod_cast h1
        linarith only [hceil, hcast]
      rw [div_lt_iff₀ hQ_pos]; have h3 := (div_lt_iff₀ hc₀_pos).mp h2; linarith only [h3]
    have hB_le : (B_scale : ℝ) ≤ Real.log (Q : ℝ) / C₄ := by
      have h1 : Nat.ceil (Real.exp (C₄ * (B_scale : ℝ))) ≤ Q :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
      have h2 : Real.exp (C₄ * (B_scale : ℝ)) ≤ (Q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1)
      rw [le_div_iff₀ hC₄_pos]
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp, mul_comm] at h3
    have hE_ge_m : max 3 (Real.exp (2 / κ) + 1) ≤ Real.exp ((κ / 2) * Real.log (Q : ℝ)) := by
      have h1 : Nat.ceil (Real.exp ((2 / κ) * Real.log (max 3 (Real.exp (2 / κ) + 1)))) ≤ Q :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hQ
      have h2 : Real.exp ((2 / κ) * Real.log (max 3 (Real.exp (2 / κ) + 1))) ≤ (Q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      have h4 : Real.log (max 3 (Real.exp (2 / κ) + 1)) ≤ (κ / 2) * Real.log (Q : ℝ) := by
        have h5 := mul_le_mul_of_nonneg_left h3 (by linarith only [hκ_pos] : 0 ≤ κ / 2)
        have hc : (κ / 2) * ((2 / κ) * Real.log (max 3 (Real.exp (2 / κ) + 1))) =
            Real.log (max 3 (Real.exp (2 / κ) + 1)) := by field_simp [hκ_pos.ne']
        linarith only [h5, hc]
      calc max 3 (Real.exp (2 / κ) + 1)
          = Real.exp (Real.log (max 3 (Real.exp (2 / κ) + 1))) :=
            (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).symm
        _ ≤ Real.exp ((κ / 2) * Real.log (Q : ℝ)) := Real.exp_le_exp.mpr h4
    have hm2 : 2 ≤ Nat.floor (Real.exp ((κ / 2) * Real.log (Q : ℝ))) :=
      Nat.le_floor (by
        have h3 : (3 : ℝ) ≤ Real.exp ((κ / 2) * Real.log (Q : ℝ)) :=
          (le_max_left _ _).trans hE_ge_m
        norm_num; linarith only [h3])
    have hm_exp : Real.exp (2 / κ) ≤
        (Nat.floor (Real.exp ((κ / 2) * Real.log (Q : ℝ))) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.exp ((κ / 2) * Real.log (Q : ℝ)))
      have hle := (le_max_right (3 : ℝ) _).trans hE_ge_m
      linarith only [hlt, hle]
    have hCerr_le : C_err * Real.exp (-(κ / 2) * Real.log (Q : ℝ)) ≤ γ / 2000 := by
      have h1 : Nat.ceil (Real.exp ((2 / κ) * Real.log (max 1 (2000 * C_err / γ)))) ≤ Q :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hQ
      have h2 : Real.exp ((2 / κ) * Real.log (max 1 (2000 * C_err / γ))) ≤ (Q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      have h4 : Real.log (max 1 (2000 * C_err / γ)) ≤ (κ / 2) * Real.log (Q : ℝ) := by
        have h5 := mul_le_mul_of_nonneg_left h3 (by linarith only [hκ_pos] : 0 ≤ κ / 2)
        have hc : (κ / 2) * ((2 / κ) * Real.log (max 1 (2000 * C_err / γ))) =
            Real.log (max 1 (2000 * C_err / γ)) := by field_simp [hκ_pos.ne']
        linarith only [h5, hc]
      have h5 : 2000 * C_err / γ ≤ Real.exp ((κ / 2) * Real.log (Q : ℝ)) := by
        calc 2000 * C_err / γ ≤ max 1 (2000 * C_err / γ) := le_max_right _ _
          _ = Real.exp (Real.log (max 1 (2000 * C_err / γ))) :=
              (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
          _ ≤ Real.exp ((κ / 2) * Real.log (Q : ℝ)) := Real.exp_le_exp.mpr h4
      have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(κ / 2) * Real.log (Q : ℝ))).le
      have hcan : Real.exp ((κ / 2) * Real.log (Q : ℝ)) *
          Real.exp (-(κ / 2) * Real.log (Q : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      rw [hcan] at h6
      have h7 := mul_le_mul_of_nonneg_right h6 (by linarith only [hγ_pos] : 0 ≤ γ / 2000)
      have hl : 2000 * C_err / γ * Real.exp (-(κ / 2) * Real.log (Q : ℝ)) * (γ / 2000) =
          C_err * Real.exp (-(κ / 2) * Real.log (Q : ℝ)) := by field_simp [hγ_pos.ne']
      linarith only [h7, hl]
    exact ⟨hQ2, hinv_c₀, hB_le, hm2, hm_exp, hCerr_le⟩
  have hden_lb : ∀ {Q b : ℕ} {a : ℤ}, Q_min ≤ Q → 1 ≤ b → Nat.Coprime a.natAbs b →
      |α - (a : ℝ) / (b : ℝ)| ≤ 1 / (Q : ℝ) → Real.log (Q : ℝ) / C₄ < (b : ℝ) := by
    intro Q b a hQ hb1 hcop hdist
    have ⟨_, hinv_c₀, _, _, _, _⟩ := hQ_props Q hQ
    have hb_Q₀ : Q₀ ≤ b := by
      by_contra hlt
      push Not at hlt
      exact not_lt.mpr (hc₀_lb a b hb1 hlt.le) (hdist.trans_lt hinv_c₀)
    have hlt : Real.exp (-(C₄ * (b : ℝ))) < 1 / (Q : ℝ) := (hQ₀_lb a b hb_Q₀ hcop).trans_le hdist
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    rw [div_lt_iff₀ hC₄_pos]; linarith only [hlog]
  set q_min : ℕ := max B_scale (max (Nat.ceil (1200 * M / γ))
    (max (Nat.ceil (4 * (Real.log 7 + Real.log 4) / γ))
      (Nat.ceil (80 * 27 * 600 * M / (c_star ^ 3 * γ)))))
  set η : ℝ := min 1 (min (1 / (C_E + 1))
    (γ / (1000 * (C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M))))
  have hη_pos : 0 < η := by
    dsimp [η]
    refine lt_min zero_lt_one (lt_min (div_pos zero_lt_one (by linarith only [hCE_pos])) ?_)
    have hN₀_rpos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
    exact div_pos hγ_pos (mul_pos (by nlinarith only [hCE_pos, hLA_pos, hN₀_rpos]) (Real.exp_pos _))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  set Q_big : ℕ := max (Qof N₀)
    (max (Nat.ceil (Real.exp (C₄ * (q_min : ℝ)))) (Nat.ceil (1 / η ^ 2) + 2))
  have hQbig_ge_Qmin : Q_min ≤ Q_big := hQmin_le_QN₀.trans (le_max_left _ _)
  have hQbig_ge1 : 1 ≤ Q_big := by have := (hQ_props Q_big hQbig_ge_Qmin).1; omega
  obtain ⟨p, q, hq_ge1, hq_le_Qbig, hcop_pq, hpq_dist⟩ := exists_dirichlet_approx α hQbig_ge1
  have hQbig_rpos : (0 : ℝ) < (Q_big : ℝ) := by exact_mod_cast hQbig_ge1
  have hpq_le_invQ : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (Q_big : ℝ) := by
    refine hpq_dist.trans (one_div_le_one_div_of_le hQbig_rpos ?_)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    nlinarith only [hq1, hQbig_rpos]
  have hpq_le_invq2 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
    refine hpq_dist.trans (one_div_le_one_div_of_le (pow_pos hq_rpos 2) ?_)
    have hle : (q : ℝ) ≤ (Q_big : ℝ) := by exact_mod_cast hq_le_Qbig
    nlinarith only [hle, hq_rpos]
  have hq_ge_qmin : q_min ≤ q := by
    have hlog_lt := hden_lb hQbig_ge_Qmin hq_ge1 hcop_pq hpq_le_invQ
    have h1 : Nat.ceil (Real.exp (C₄ * (q_min : ℝ))) ≤ Q_big :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : Real.exp (C₄ * (q_min : ℝ)) ≤ (Q_big : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 : (q_min : ℝ) ≤ Real.log (Q_big : ℝ) / C₄ := by
      rw [le_div_iff₀ hC₄_pos]
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp, mul_comm] at this
    exact_mod_cast (h3.trans_lt hlog_lt).le
  set β : ℝ := (p : ℝ) / (q : ℝ)
  have hβα_le_η2 : |β - α| ≤ η ^ 2 := by
    rw [abs_sub_comm]
    have h1 : Nat.ceil (1 / η ^ 2) + 2 ≤ Q_big := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 / η ^ 2 ≤ (Q_big : ℝ) := by
      have hceil := Nat.le_ceil (1 / η ^ 2)
      have hcast : (Nat.ceil (1 / η ^ 2) : ℝ) + 2 ≤ (Q_big : ℝ) := by exact_mod_cast h1
      linarith only [hceil, hcast]
    refine hpq_le_invQ.trans ?_
    rw [div_le_iff₀ hQbig_rpos]
    have h3 := (div_le_iff₀ (pow_pos hη_pos 2)).mp h2
    linarith only [h3]
  obtain ⟨x₀, E', hE'_spec, hE'_dist⟩ :=
    exists_mem_spectrum_near_of_mem_almostMathieuSpectrum (α' := β) hE
  have hE'_le_CEη : |E' - E| ≤ C_E * η := by
    have hsq : Real.sqrt |β - α| ≤ η := by
      calc Real.sqrt |β - α| ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hβα_le_η2
        _ = η := Real.sqrt_sq hη_pos.le
    have hlin : |β - α| ≤ η := hβα_le_η2.trans (by nlinarith only [hη_pos, hη_le1])
    rw [abs_of_pos hlam] at hE'_dist
    have h4pi : 0 ≤ 4 * Real.pi * lam := by positivity
    have hCE_eq : (8 + 4 * Real.pi * lam) + 4 * Real.pi * lam = C_E := by dsimp [C_E]; ring
    nlinarith only [hE'_dist, h4pi, hsq, hlin, hCE_eq]
  have hE'_le1 : |E' - E| ≤ 1 := by
    have hη_ce : η ≤ 1 / (C_E + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc |E' - E| ≤ C_E * η := hE'_le_CEη
      _ ≤ C_E * (1 / (C_E + 1)) := mul_le_mul_of_nonneg_left hη_ce hCE_pos.le
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith only [hCE_pos])]; linarith only [hCE_pos]
  have hη_bd : η ≤ γ / (1000 * (C_E + 2 * L_A * (N₀ : ℝ)) * Real.exp (2 * (N₀ : ℝ) * M)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpert0 : ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      |qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (s * N₀) -
        qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) (s * N₀)| ≤ γ / 1000 :=
    fun s hs1 hs2 ↦ nonliouville_pert0 hlam hM_pos hM_eq hCE_pos hLA_pos rfl hη_pos hη_le1
      hN₀_ge1 hs1 hs2 hβα_le_η2 hE'_le_CEη hE'_le1 hη_bd
  have hNseq_all := amo_nonliouville_scale_seq hM_pos hγ_pos hκ_pos hQmin_le_QN₀
    (fun Q hQ ↦ let p := hQ_props Q hQ; ⟨p.1, p.2.2.2.1, p.2.2.2.2.1⟩)
  let Nseq : ℕ → ℕ := Nat.rec N₀ (fun _ n ↦ mof n * n)
  have hex_r : ∃ r : ℕ, q < Qof (Nseq r) :=
    ⟨q + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (hNseq_all (q + 1)).2.2.1⟩
  classical
  set r : ℕ := Nat.find hex_r
  have hr_gt : q < Qof (Nseq r) := Nat.find_spec hex_r
  have hr_min : ∀ k < r, Qof (Nseq k) ≤ q := fun k hk ↦ not_lt.mp (Nat.find_min hex_r hk)
  have hind := amo_nonliouville_induction hlam hM_eq hM_ge1 hγ_pos hγ_le1 hγ_le_L hE'_le1
    hN₁_pos hN₀_N₁ ((le_max_left _ _).trans (le_max_right _ _))
    ((Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _))))
    hN₀_μ hQmin_le_QN₀
    (fun Q hQ ↦ let p := hQ_props Q hQ; ⟨p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2⟩)
    hden_lb hN₁ hpert0 hpq_le_invq2 rfl (fun _ ↦ rfl)
    (fun k ↦ let p := hNseq_all k; ⟨p.1, p.2.1, p.2.2.2⟩) hr_min
  obtain ⟨hdiff_r, hlb_r⟩ := hind r le_rfl
  obtain ⟨hNr_ge, hQr_ge, _, _⟩ := hNseq_all r
  have hQmin_r : Q_min ≤ Qof (Nseq r) := hQmin_le_QN₀.trans hQr_ge
  have hB_le_q : B_scale ≤ q := (le_max_left _ _).trans hq_ge_qmin
  exact amo_nonliouville_final hlam hM_eq hL₀_eq hM_ge1 hγ_pos hγ_le hγ_le1 hE'_le1
    (((le_max_left _ _).trans (le_max_right _ _)).trans hB_le_q) hcop_pq
    (hN₀_ge1.trans hNr_ge) hE'_spec
    ((Nat.le_ceil _).trans (by exact_mod_cast
      ((le_max_right _ _).trans (le_max_right _ _)).trans hB_le_q))
    ((Nat.le_ceil _).trans (by exact_mod_cast
      ((le_max_left _ _).trans (le_max_right _ _)).trans hq_ge_qmin))
    ((Nat.le_ceil _).trans (by exact_mod_cast
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hq_ge_qmin))
    ((Nat.le_ceil _).trans (by exact_mod_cast
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hq_ge_qmin))
    hr_gt (hQ_props (Qof (Nseq r)) hQmin_r).1 (hQ_props (Qof (Nseq r)) hQmin_r).2.2.2.2.2
    (hN₀_μ.trans (Real.exp_le_exp.mpr (by
      have hle : (N₀ : ℝ) ≤ (Nseq r : ℝ) := by exact_mod_cast hNr_ge
      nlinarith only [hle, hγ_pos])))
    hdiff_r hlb_r

/-- Pure-proof under standard Lean axioms of the Bourgain–Jitomirskaya–Avila exact complexified
Lyapunov formula
for the Almost Mathieu operator at every irrational frequency $\alpha$, coupling $\lambda > 0$,
spectral energy $E \in \Sigma_{\lambda, \alpha}$, and complexification $\varepsilon \in \mathbb{R}$:
$$L(\alpha, A_{\lambda, E, \varepsilon}) = \max\{\log \lambda + 2\pi|\varepsilon|, 0\}.$$ -/
theorem bourgainJitomirskayaAvila_almostMathieu_lyapunov_proof {α lam : ℝ}
    (hα : Irrational α) (hlam : 0 < lam)
    {E : ℝ} (hE : E ∈ almostMathieuSpectrum lam α) (ε : ℝ) :
    TransferCocycle.complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) ε =
      max (Real.log lam + 2 * Real.pi * |ε|) 0 := by
  refine le_antisymm ?_ (complexifiedLyapunov_almostMathieu_ge α hlam E ε)
  by_contra hgt
  push Not at hgt
  set L₀ : ℝ := max (Real.log lam + 2 * Real.pi * |ε|) 0
  set L : ℝ := TransferCocycle.complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) ε
  set γ : ℝ := min (L - L₀) 1
  set M : ℝ := Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1
  have hγ_pos : 0 < γ := lt_min (sub_pos.mpr hgt) zero_lt_one
  have hγ_le : γ ≤ L - L₀ := min_le_left _ _
  have hγ_le1 : γ ≤ 1 := min_le_right _ _
  have htend := TransferCocycle.tendsto_qpLyapunov α
    (continuous_amoShifted_real lam E ε) (periodic_amoShifted_real lam E ε)
  have hL_eq_qp : TransferCocycle.qpLyapunov α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) = L := by
    dsimp only [L]; rw [TransferCocycle.complexifiedLyapunov_def]
    exact congrArg (TransferCocycle.qpLyapunov α) (funext fun x ↦ amoShifted_ofReal lam E ε x)
  rw [hL_eq_qp] at htend
  obtain ⟨N₁', hN₁'⟩ := Metric.tendsto_atTop.mp htend (γ / 100) (by positivity)
  set N₁ : ℕ := max N₁' 1
  have hN₁ : ∀ N ≥ N₁,
      |qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) N - L| ≤ γ / 100 := fun N hN ↦ by
    have hlt := hN₁' N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, ← qpLogNormAvg_def] at hlt
    exact hlt.le
  by_cases hliouv : ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ Nat.Coprime p.natAbs q ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-(16 * M * (q : ℝ)))
  · exact amo_lyapunov_liouville_contradiction hlam hE rfl rfl hγ_pos hγ_le hN₁ hliouv
  · push Not at hliouv
    obtain ⟨Q₀, hQ₀⟩ := hliouv
    exact amo_lyapunov_nonliouville_contradiction hα hlam hE rfl rfl hγ_pos hγ_le hγ_le1
      (le_max_right _ _) hN₁ ⟨max Q₀ 2, le_max_right _ _, fun p q hq hcop ↦
        hQ₀ p q ((le_max_left _ _).trans hq) hcop⟩

end

end Dynamics
