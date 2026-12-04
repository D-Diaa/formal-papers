module

public import PaperLib.Probability.RandomWalk.GraphHeatKernel.EinsteinHeat

import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quenched Log-Ratio Einstein Exponents for Exit Times and Graph Heat Kernels

Following T. Kumagai and J. Misumi (*J. Theoret. Probab.* **21**, 2008, 910–935, Propositions 3.1
and 3.2), this module combines the variational exit-time bounds of
`PaperLib.Probability.RandomWalk.GraphHeatKernel.KilledGreenResistance` and the
Khaśminskii–Cauchy–Schwarz / Nash–resistance heat-kernel bounds of
`PaperLib.Probability.RandomWalk.GraphHeatKernel.EinsteinHeat` across an arbitrary sequence of
multiscale tolerances `ε_k = min (df / 4) (min (β / 4) (1 / (k + 2)))` to establish the exact
quenched logarithmic limits:
- `log E_{x₀}[τ_{B_n}] / log n → df + β` as `n → ∞`, and
- `log p_{2t}(x₀, x₀) / log t → -df / (df + β)` as `t → ∞`.
-/

public section
noncomputable section

open Filter ProbabilityTheory SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section LogRatioHelpers

private theorem eventually_log_div_log_gt {f : ℕ → ℝ} {a γ c : ℝ} {N : ℕ}
    (hag : a < γ) (hc : 0 < c) (hge : ∀ n : ℕ, N ≤ n → c * (n : ℝ) ^ γ ≤ f n) :
    ∀ᶠ n : ℕ in atTop, a < Real.log (f n) / Real.log (n : ℝ) := by
  have htend : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) + γ) atTop (𝓝 (0 + γ)) :=
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
  filter_upwards [htend.eventually (lt_mem_nhds (by linarith : a < 0 + γ)),
    eventually_ge_atTop (max N 2)] with n hn_gt hn_ge
  have hnN : N ≤ n := (le_max_left N 2).trans hn_ge
  have hn2 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two ((le_max_right N 2).trans hn_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn2
  have hrpow_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have hlog_le := Real.log_le_log (mul_pos hc hrpow_pos) (hge n hnN)
  rw [Real.log_mul hc.ne' hrpow_pos.ne', Real.log_rpow hn_pos] at hlog_le
  have hdiv_le := div_le_div_of_nonneg_right hlog_le hlog_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv_le
  exact lt_of_lt_of_le hn_gt hdiv_le

private theorem eventually_log_div_log_lt {f : ℕ → ℝ} {b γ C : ℝ} {N : ℕ}
    (hgb : γ < b) (hC : 0 < C) (hf_pos : ∀ n : ℕ, N ≤ n → 0 < f n)
    (hle : ∀ n : ℕ, N ≤ n → f n ≤ C * (n : ℝ) ^ γ) :
    ∀ᶠ n : ℕ in atTop, Real.log (f n) / Real.log (n : ℝ) < b := by
  have htend : Tendsto (fun n : ℕ ↦ Real.log C / Real.log (n : ℝ) + γ) atTop (𝓝 (0 + γ)) :=
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
  filter_upwards [htend.eventually (gt_mem_nhds (by linarith : 0 + γ < b)),
    eventually_ge_atTop (max N 2)] with n hn_lt hn_ge
  have hnN : N ≤ n := (le_max_left N 2).trans hn_ge
  have hn2 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two ((le_max_right N 2).trans hn_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn2
  have hlog_le := Real.log_le_log (hf_pos n hnN) (hle n hnN)
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos γ).ne', Real.log_rpow hn_pos] at hlog_le
  have hdiv_le := div_le_div_of_nonneg_right hlog_le hlog_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv_le
  exact lt_of_le_of_lt hdiv_le hn_lt

end LogRatioHelpers

section QuenchedExponents

variable {α : Type*} [DecidableEq α] (H : SimpleGraph α) [∀ x, Fintype (H.neighborSet x)]

private theorem quenched_exit_lower_of_eps {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (B : ℕ → Finset α)
    (hmono : ∀ {m n : ℕ}, m ≤ n → B m ⊆ B n)
    (hx₀B : ∀ {n : ℕ}, 1 ≤ n → x₀ ∈ B n)
    (hstep : ∀ {n : ℕ} {u w : α}, u ∈ B n → H.Reachable x₀ u → H.Adj u w → w ∈ B (n + 1))
    {df β ε : ℝ} (hε_pos : 0 < ε) (hε_df : ε < df) (hε_β : ε < β) {N : ℕ} (hN2 : 2 ≤ N)
    (hvol_lo : ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (df - ε) ≤ (({z : α | H.Reachable x₀ z} ∩ (B n : Set α)).ncard : ℝ))
    (hres_lo : ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (β - ε) ≤
      (effectiveConductance (H.induce (B (n + 1) : Set α)).unitConductance
        {⟨x₀, hx₀B (Nat.succ_pos n)⟩} {v : ↥(B (n + 1) : Set α) | v.1 ∉ B n})⁻¹)
    (hp2p : ∀ m : ℕ, N ≤ m → ∀ r_min : ℕ, ∀ y ∈ B m, H.Reachable x₀ y →
      ∃ r : ℕ, r_min ≤ r ∧ ∃ (hx₀r : x₀ ∈ B r) (hyr : y ∈ B r),
        (H.induce (B r : Set α)).Reachable ⟨x₀, hx₀r⟩ ⟨y, hyr⟩ ∧
        effectiveResistance (H.induce (B r : Set α)).unitConductance ⟨x₀, hx₀r⟩ ⟨y, hyr⟩ ≤
          2 * (m : ℝ) ^ (β + ε)) :
    ∃ (N' : ℕ) (c_exit : ℝ), N ≤ N' ∧ 0 < c_exit ∧ ∀ n : ℕ, N' ≤ n →
      c_exit * (n : ℝ) ^ (((β - ε) / (β + ε)) * (df - ε) + (β - ε)) ≤
        (killedExitTime H (B n) x₀).toReal := by
  have hdf_sub : 0 < df - ε := sub_pos.mpr hε_df
  have hβ_sub : 0 < β - ε := sub_pos.mpr hε_β
  have hβ_add : 0 < β + ε := by linarith
  let θ : ℝ := (β - ε) / (β + ε)
  have hθ_pos : 0 < θ := div_pos hβ_sub hβ_add
  have hθ_le_one : θ ≤ 1 := (div_le_one hβ_add).mpr (by linarith)
  let κ : ℝ := (8 : ℝ) ^ (-1 / (β + ε))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hκ_le_one : κ ≤ 1 := by
    dsimp [κ]
    rw [show -1 / (β + ε) = -(1 / (β + ε)) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
  let N_thr : ℝ := ((N : ℝ) / κ) ^ (1 / θ)
  let N' : ℕ := max N (Nat.ceil N_thr)
  let c_exit : ℝ := (1 / 2) * (κ / 2) ^ (df - ε)
  refine ⟨N', c_exit, le_max_left _ _, by positivity, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N _).trans hn
  have hn_pos_nat : 1 ≤ n := by omega
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hκn_ge_N : (N : ℝ) ≤ κ * (n : ℝ) ^ θ := by
    have hn_thr : N_thr ≤ (n : ℝ) :=
      (Nat.le_ceil N_thr).trans (Nat.cast_le.mpr ((le_max_right N _).trans hn))
    have hrp := Real.rpow_le_rpow (by positivity) hn_thr hθ_pos.le
    dsimp [N_thr] at hrp
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hrp
    have hmul := (div_le_iff₀ hκ_pos).mp hrp
    linarith
  have hκn_ge_two : (2 : ℝ) ≤ κ * (n : ℝ) ^ θ :=
    (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2).trans hκn_ge_N
  let m : ℕ := Nat.floor (κ * (n : ℝ) ^ θ)
  have hm_ge_N : N ≤ m := (Nat.le_floor_iff (by positivity)).mpr hκn_ge_N
  have hm_le_κn : (m : ℝ) ≤ κ * (n : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hm_le_n : m ≤ n := by
    have hκn_le_n : κ * (n : ℝ) ^ θ ≤ (n : ℝ) := by
      calc κ * (n : ℝ) ^ θ ≤ 1 * (n : ℝ) ^ (1 : ℝ) :=
            mul_le_mul hκ_le_one (Real.rpow_le_rpow_of_exponent_le hn_ge_one hθ_le_one)
              (by positivity) zero_le_one
        _ = (n : ℝ) := by rw [one_mul, Real.rpow_one]
    exact_mod_cast hm_le_κn.trans hκn_le_n
  have hm_ge_half : (κ / 2) * (n : ℝ) ^ θ ≤ (m : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (κ * (n : ℝ) ^ θ)
    linarith
  set R_box : ℝ := (effectiveConductance (H.induce (B (n + 1) : Set α)).unitConductance
    {⟨x₀, hx₀B (Nat.succ_pos n)⟩} {v : ↥(B (n + 1) : Set α) | v.1 ∉ B n})⁻¹
  have h8m_le : 2 * (m : ℝ) ^ (β + ε) ≤ (1 / 4) * R_box := by
    have hrp := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_κn hβ_add.le
    rw [Real.mul_rpow hκ_pos.le (by positivity)] at hrp
    have hκ_pow : κ ^ (β + ε) = (1 / 8 : ℝ) := by
      dsimp [κ]
      rw [← Real.rpow_mul (by norm_num), neg_div, neg_mul, one_div_mul_cancel hβ_add.ne',
        Real.rpow_neg_one]
      norm_num
    have hn_pow : ((n : ℝ) ^ θ) ^ (β + ε) = (n : ℝ) ^ (β - ε) := by
      rw [← Real.rpow_mul hn_pos.le]
      dsimp [θ]
      rw [div_mul_cancel₀ _ hβ_add.ne']
    rw [hκ_pow, hn_pow] at hrp
    linarith [hres_lo n hnN]
  have hp2p_in : ∀ (y : α) (hyB : y ∈ B m), H.Reachable x₀ y →
      ∃ (S'' : Finset α) (hS'S'' : B (n + 1) ⊆ S''),
        (H.induce (S'' : Set α)).Reachable
          ⟨x₀, hS'S'' (hmono (Nat.le_succ n) (hx₀B hn_pos_nat))⟩
          ⟨y, hS'S'' (hmono (hm_le_n.trans (Nat.le_succ n)) hyB)⟩ ∧
        effectiveResistance (H.induce (S'' : Set α)).unitConductance
          ⟨x₀, hS'S'' (hmono (Nat.le_succ n) (hx₀B hn_pos_nat))⟩
          ⟨y, hS'S'' (hmono (hm_le_n.trans (Nat.le_succ n)) hyB)⟩ ≤ (1 / 4) * R_box := by
    intro y hyB hyR
    obtain ⟨r, hr_ge, _, _, hreach_r, hres_r⟩ := hp2p m hm_ge_N (n + 1) y hyB hyR
    exact ⟨B r, hmono hr_ge, hreach_r, hres_r.trans h8m_le⟩
  have hex_ge := killedExitTime_toReal_ge_of_point_resistance H hD hinf hdeg
    (hmono hm_le_n) (hmono (Nat.le_succ n)) (fun u hu huR w hadj ↦ hstep hu huR hadj)
    (hx₀B hn_pos_nat) hp2p_in
  have hvol_m : (κ / 2) ^ (df - ε) * (n : ℝ) ^ (θ * (df - ε)) ≤
      (({z : α | H.Reachable x₀ z} ∩ (B m : Set α)).ncard : ℝ) := by
    have hrp := Real.rpow_le_rpow (by positivity) hm_ge_half hdf_sub.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le] at hrp
    exact hrp.trans (hvol_lo m hm_ge_N)
  calc c_exit * (n : ℝ) ^ (θ * (df - ε) + (β - ε))
      = (1 / 2) * ((κ / 2) ^ (df - ε) * (n : ℝ) ^ (θ * (df - ε))) * (n : ℝ) ^ (β - ε) := by
        rw [Real.rpow_add hn_pos]
        dsimp [c_exit]
        ring
    _ ≤ (1 / 2) * (({z : α | H.Reachable x₀ z} ∩ (B m : Set α)).ncard : ℝ) * R_box :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvol_m (by norm_num)) (hres_lo n hnN)
          (by positivity) (by positivity)
    _ ≤ (killedExitTime H (B n) x₀).toReal := hex_ge

/-- **Quenched random-media Einstein exponent theorem on bounded-degree infinite graphs**:
if along the sequence `ε_k = min (df / 4) (min (β / 4) (1 / (k + 2)))` the box volumes,
box-to-boundary effective resistances, and point-to-point resistances satisfy multiscale power-law
bounds with exponents `df > 0` and `β > 0`, then `log p_{2t}(x₀, x₀) / log t → -df / (df + β)` and
`log E_{x₀}[τ_{B_n}] / log n → df + β`. -/
theorem tendsto_quenched_einstein_exponents {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (B : ℕ → Finset α)
    (hmono : ∀ {m n : ℕ}, m ≤ n → B m ⊆ B n)
    (hx₀B : ∀ {n : ℕ}, 1 ≤ n → x₀ ∈ B n)
    (hstep : ∀ {n : ℕ} {u w : α}, u ∈ B n → H.Reachable x₀ u → H.Adj u w → w ∈ B (n + 1))
    {df β : ℝ} (hdf : 0 < df) (hbeta : 0 < β)
    (hscales : ∀ k : ℕ,
      let ε := min (df / 4) (min (β / 4) (1 / ((k : ℝ) + 2)))
      ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        (({z : α | H.Reachable x₀ z} ∩ (B n : Set α)).ncard : ℝ) ∈
          Set.Icc ((n : ℝ) ^ (df - ε)) ((n : ℝ) ^ (df + ε)) ∧
        (effectiveConductance (H.induce (B (n + 1) : Set α)).unitConductance
          {⟨x₀, hx₀B (Nat.succ_pos n)⟩} {v : ↥(B (n + 1) : Set α) | v.1 ∉ B n})⁻¹ ∈
          Set.Icc ((n : ℝ) ^ (β - ε)) ((n : ℝ) ^ (β + ε)) ∧
        ∀ r_min : ℕ, ∀ y ∈ B n, H.Reachable x₀ y →
          ∃ r : ℕ, r_min ≤ r ∧ ∃ (hx₀r : x₀ ∈ B r) (hyr : y ∈ B r),
            (H.induce (B r : Set α)).Reachable ⟨x₀, hx₀r⟩ ⟨y, hyr⟩ ∧
            effectiveResistance (H.induce (B r : Set α)).unitConductance ⟨x₀, hx₀r⟩ ⟨y, hyr⟩ ≤
              2 * (n : ℝ) ^ (β + ε)) :
    Tendsto (fun t : ℕ ↦ Real.log (graphHeatKernel H (2 * t) x₀ x₀) / Real.log (t : ℝ))
      atTop (𝓝 (-df / (df + β))) ∧
    Tendsto (fun n : ℕ ↦ Real.log (killedExitTime H (B n) x₀).toReal / Real.log (n : ℝ))
      atTop (𝓝 (df + β)) := by
  let εf : ℕ → ℝ := fun k ↦ min (df / 4) (min (β / 4) (1 / ((k : ℝ) + 2)))
  have hε_pos : ∀ k : ℕ, 0 < εf k :=
    fun k ↦ lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_df : ∀ k : ℕ, εf k < df :=
    fun _ ↦ lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_β : ∀ k : ℕ, εf k < β :=
    fun _ ↦ lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hε_inv : ∀ k : ℕ, εf k ≤ 1 / ((k : ℝ) + 2) :=
    fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)
  have hdfβ_pos : 0 < df + β := add_pos hdf hbeta
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let M₁ : ℝ := 2 + 2 * df / β
  have hM₁_pos : 0 < M₁ := by positivity
  have hγ_lower_bound : ∀ k : ℕ,
      df + β - M₁ * εf k ≤ ((β - εf k) / (β + εf k)) * (df - εf k) + (β - εf k) := fun k ↦ by
    have hβ_add : 0 < β + εf k := by linarith [hε_pos k]
    have hfrac : 1 - (β - εf k) / (β + εf k) ≤ 2 * εf k / β := by
      rw [one_sub_div hβ_add.ne', show β + εf k - (β - εf k) = 2 * εf k by ring]
      exact div_le_div_of_nonneg_left (by positivity) hbeta (by linarith [hε_pos k])
    have hprod := mul_le_mul_of_nonneg_right hfrac (sub_pos.mpr (hε_df k)).le
    have hle_df : (2 * εf k / β) * (df - εf k) ≤ (2 * df / β) * εf k := by
      have hsub_le : df - εf k ≤ df := by linarith [hε_pos k]
      calc (2 * εf k / β) * (df - εf k) ≤ (2 * εf k / β) * df :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (2 * df / β) * εf k := by ring
    dsimp [M₁]
    linarith
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · -- 1. Heat-kernel lower exponent bound: a < -df / (df + β)
    intro a ha
    let gap : ℝ := -df / (df + β) - a
    have hgap_pos : 0 < gap := sub_pos.mpr ha
    let M₂ : ℝ := 2 * (5 * (df + β) + (3 * df + 2 * β) * M₁) / (df + β) ^ 2
    have hM₂_pos : 0 < M₂ := by positivity
    let k : ℕ := Nat.ceil (max (2 * M₁ / (df + β)) (M₂ / gap))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε_lt_gap : M₂ * εf k < gap := by
      have hk_ge : M₂ / gap ≤ (k : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
      have h1 : M₂ / ((k : ℝ) + 2) < gap := by
        rw [div_lt_iff₀ hk_pos]
        have h2 := (div_le_iff₀ hgap_pos).mp hk_ge
        linarith
      exact (mul_le_mul_of_nonneg_left (hε_inv k) hM₂_pos.le).trans_lt (by rwa [mul_one_div])
    have hM₁ε_le : M₁ * εf k ≤ (df + β) / 2 := by
      have hk_ge : 2 * M₁ / (df + β) ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h1 : M₁ / ((k : ℝ) + 2) ≤ (df + β) / 2 := by
        rw [div_le_div_iff₀ hk_pos zero_lt_two]
        have h2 := (div_le_iff₀ hdfβ_pos).mp hk_ge
        linarith
      exact (mul_le_mul_of_nonneg_left (hε_inv k) hM₁_pos.le).trans (by rwa [mul_one_div])
    obtain ⟨N, hN2, hNk⟩ := hscales k
    obtain ⟨N', c_exit, hNN', hc_exit_pos, hex_lo⟩ := quenched_exit_lower_of_eps H hD hinf hdeg B
      hmono hx₀B hstep (hε_pos k) (hε_df k) (hε_β k) hN2 (fun n hn ↦ (hNk n hn).1.1)
      (fun n hn ↦ (hNk n hn).2.1.1) (fun m hm ↦ (hNk m hm).2.2)
    let γ_lo : ℝ := ((β - εf k) / (β + εf k)) * (df - εf k) + (β - εf k)
    have hγ_ge_sub : df + β - M₁ * εf k ≤ γ_lo := hγ_lower_bound k
    have hγ_ge_half : (df + β) / 2 ≤ γ_lo := by linarith
    have hγ_pos : 0 < γ_lo := by linarith
    let p_exp : ℝ := 3 * df + 2 * β + 5 * εf k
    have hp_exp_pos : 0 < p_exp := by positivity
    let η_lo : ℝ := 2 - p_exp / γ_lo
    have ha_lt_η : a < η_lo := by
      have hdiff_le : -df / (df + β) - η_lo ≤ M₂ * εf k := by
        have hident : -df / (df + β) - η_lo =
            p_exp / γ_lo - (3 * df + 2 * β) / (df + β) := by
          dsimp [η_lo, p_exp]
          field_simp [hdfβ_pos.ne', hγ_pos.ne']
          ring
        rw [hident, div_sub_div _ _ hγ_pos.ne' hdfβ_pos.ne',
          div_le_iff₀ (mul_pos hγ_pos hdfβ_pos)]
        have hnum : p_exp * (df + β) - γ_lo * (3 * df + 2 * β) ≤
            (5 * (df + β) + (3 * df + 2 * β) * M₁) * εf k := by
          dsimp [p_exp]
          nlinarith [hγ_ge_sub]
        have hden : (df + β) ^ 2 / 2 ≤ γ_lo * (df + β) := by nlinarith [hγ_ge_half]
        have h1 : (5 * (df + β) + (3 * df + 2 * β) * M₁) * εf k =
            M₂ * εf k * ((df + β) ^ 2 / 2) := by
          dsimp [M₂]
          field_simp [hdfβ_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left hden (mul_nonneg hM₂_pos.le (hε_pos k).le)
        linarith
      dsimp [gap] at hε_lt_gap
      linarith
    let K_q : ℝ := (2 / c_exit) ^ (1 / γ_lo)
    let T₀ : ℕ := max 2 (Nat.ceil ((c_exit / 2) * (max (N' : ℝ) 1) ^ γ_lo))
    let c_heat : ℝ := (36 * (D : ℝ) ^ 3 * (2 * K_q) ^ p_exp)⁻¹
    refine eventually_log_div_log_gt ha_lt_η (by positivity : 0 < c_heat) (N := T₀) fun t ht ↦ ?_
    have ht2 : 2 ≤ t := (le_max_left 2 _).trans ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    let qt : ℝ := ((2 / c_exit) * (t : ℝ)) ^ (1 / γ_lo)
    have hqt_eq : qt = K_q * (t : ℝ) ^ (1 / γ_lo) :=
      Real.mul_rpow (by positivity) ht_pos.le
    have hqt_ge_max : max (N' : ℝ) 1 ≤ qt := by
      have ht_ceil : (c_exit / 2) * (max (N' : ℝ) 1) ^ γ_lo ≤ (t : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans ht))
      have hmul := mul_le_mul_of_nonneg_left ht_ceil (by positivity : (0 : ℝ) ≤ 2 / c_exit)
      have hcancel : (2 / c_exit) * ((c_exit / 2) * (max (N' : ℝ) 1) ^ γ_lo) =
          (max (N' : ℝ) 1) ^ γ_lo := by
        field_simp [hc_exit_pos.ne']
      rw [hcancel] at hmul
      have hrp := Real.rpow_le_rpow (by positivity) hmul (one_div_nonneg.mpr hγ_pos.le)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at hrp
    let nt : ℕ := Nat.ceil qt
    have hqt_ge_one : 1 ≤ qt := (le_max_right (N' : ℝ) 1).trans hqt_ge_max
    have hnt_ge_N' : N' ≤ nt := by
      exact_mod_cast ((le_max_left (N' : ℝ) 1).trans hqt_ge_max).trans (Nat.le_ceil qt)
    have hnt_ge_N : N ≤ nt := hNN'.trans hnt_ge_N'
    have hnt_pos_nat : 1 ≤ nt := by exact_mod_cast hqt_ge_one.trans (Nat.le_ceil qt)
    have hnt_pos : (0 : ℝ) < (nt : ℝ) := Nat.cast_pos.mpr hnt_pos_nat
    have hnt_le_2qt : (nt : ℝ) ≤ 2 * K_q * (t : ℝ) ^ (1 / γ_lo) := by
      have hceil_lt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ qt)).le
      linarith [hqt_ge_one, hqt_eq]
    have hex_nt : 2 * (t : ℝ) ≤ (killedExitTime H (B nt) x₀).toReal := by
      have hqt_le_nt : qt ≤ (nt : ℝ) := Nat.le_ceil qt
      have hrp := Real.rpow_le_rpow (by positivity) hqt_le_nt hγ_pos.le
      dsimp [qt] at hrp
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hrp
      have hm := mul_le_mul_of_nonneg_left hrp hc_exit_pos.le
      have hc2 : c_exit * ((2 / c_exit) * (t : ℝ)) = 2 * (t : ℝ) := by
        field_simp [hc_exit_pos.ne']
      rw [hc2] at hm
      exact hm.trans (hex_lo nt hnt_ge_N')
    have hNk_nt := hNk nt hnt_ge_N
    have hp2p_nt : ∀ (z : α) (hzB : z ∈ B nt), H.Reachable x₀ z →
        ∃ (S'' : Finset α) (hS'S'' : B (nt + 1) ⊆ S''),
          (H.induce (S'' : Set α)).Reachable
            ⟨x₀, hS'S'' (hmono (Nat.le_succ nt) (hx₀B hnt_pos_nat))⟩
            ⟨z, hS'S'' (hmono (Nat.le_succ nt) hzB)⟩ ∧
          effectiveResistance (H.induce (S'' : Set α)).unitConductance
            ⟨x₀, hS'S'' (hmono (Nat.le_succ nt) (hx₀B hnt_pos_nat))⟩
            ⟨z, hS'S'' (hmono (Nat.le_succ nt) hzB)⟩ ≤ 2 * (nt : ℝ) ^ (β + εf k) := by
      intro z hzB hzR
      obtain ⟨r, hr_ge, _, _, hreach_r, hres_r⟩ := hNk_nt.2.2 (nt + 1) z hzB hzR
      exact ⟨B r, hmono hr_ge, hreach_r, hres_r⟩
    have hsurv := killedExitTime_survival_lower_bound H hD hinf hdeg
      (hmono (Nat.le_succ nt)) (fun u hu huR w hadj ↦ hstep hu huR hadj)
      (hx₀B hnt_pos_nat) hp2p_nt t
    let psurv : ℝ := ∑ y ∈ B nt, killedGraphProb H (B nt) t x₀ y
    have hpsurv_nn : 0 ≤ psurv :=
      Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H (B nt) t x₀ y
    have ht_le_surv : (t : ℝ) ≤ 6 * (D : ℝ) * (nt : ℝ) ^ (df + β + 2 * εf k) * psurv := by
      set R_nt : ℝ := (effectiveConductance (H.induce (B (nt + 1) : Set α)).unitConductance
        {⟨x₀, hx₀B (Nat.succ_pos nt)⟩} {v : ↥(B (nt + 1) : Set α) | v.1 ∉ B nt})⁻¹
      have hR_nt_nn : 0 ≤ R_nt := inv_nonneg.mpr (effectiveConductance_nonneg' _ _ _)
      have hvol_nt_up : (({z : α | H.Reachable x₀ z} ∩ (B nt : Set α)).ncard : ℝ) ≤
          (nt : ℝ) ^ (df + εf k) := hNk_nt.1.2
      have hres_nt_up : R_nt ≤ (nt : ℝ) ^ (β + εf k) := hNk_nt.2.1.2
      have hcap : 2 * (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (B nt : Set α)).ncard : ℝ) *
          (2 * (nt : ℝ) ^ (β + εf k) + R_nt) ≤
          6 * (D : ℝ) * (nt : ℝ) ^ (df + β + 2 * εf k) := by
        have h1 : 2 * (nt : ℝ) ^ (β + εf k) + R_nt ≤ 3 * (nt : ℝ) ^ (β + εf k) := by
          linarith [hres_nt_up]
        have hm := mul_le_mul hvol_nt_up h1 (by positivity) (by positivity)
        have hpow : (nt : ℝ) ^ (df + εf k) * (3 * (nt : ℝ) ^ (β + εf k)) =
            3 * (nt : ℝ) ^ (df + β + 2 * εf k) := by
          calc (nt : ℝ) ^ (df + εf k) * (3 * (nt : ℝ) ^ (β + εf k))
              = 3 * ((nt : ℝ) ^ (df + εf k) * (nt : ℝ) ^ (β + εf k)) := by ring
            _ = 3 * (nt : ℝ) ^ ((df + εf k) + (β + εf k)) := by rw [← Real.rpow_add hnt_pos]
            _ = 3 * (nt : ℝ) ^ (df + β + 2 * εf k) := by
                rw [show (df + εf k) + (β + εf k) = df + β + 2 * εf k by ring]
        rw [hpow] at hm
        nlinarith [hD_pos]
      have hsurv2 := hsurv.trans (mul_le_mul_of_nonneg_right hcap hpsurv_nn)
      dsimp [psurv] at hsurv2 ⊢
      linarith [hex_nt, hsurv2]
    have hsq_t : (t : ℝ) ^ 2 ≤
        36 * (D : ℝ) ^ 3 * (nt : ℝ) ^ p_exp * graphHeatKernel H (2 * t) x₀ x₀ := by
      have hsq1 := pow_le_pow_left₀ ht_pos.le ht_le_surv 2
      have hcs := graphHeatKernel_two_mul_ge_of_killed H hinf hdeg (B nt) t
      have hp2t_nn : 0 ≤ graphHeatKernel H (2 * t) x₀ x₀ :=
        (graphHeatKernel_even_pos H hinf t).le
      have hcs2 : psurv ^ 2 ≤ (D : ℝ) * (nt : ℝ) ^ (df + εf k) *
          graphHeatKernel H (2 * t) x₀ x₀ :=
        hcs.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNk_nt.1.2 hD_pos.le) hp2t_nn)
      have hpow_nt : ((nt : ℝ) ^ (df + β + 2 * εf k)) ^ 2 * (nt : ℝ) ^ (df + εf k) =
          (nt : ℝ) ^ p_exp := by
        rw [← Real.rpow_natCast ((nt : ℝ) ^ _), Nat.cast_ofNat, ← Real.rpow_mul hnt_pos.le,
          ← Real.rpow_add hnt_pos]
        congr 1
        dsimp [p_exp]
        ring
      calc (t : ℝ) ^ 2
          ≤ (6 * (D : ℝ) * (nt : ℝ) ^ (df + β + 2 * εf k)) ^ 2 * psurv ^ 2 := by
            nlinarith [hsq1]
        _ ≤ (6 * (D : ℝ) * (nt : ℝ) ^ (df + β + 2 * εf k)) ^ 2 *
              ((D : ℝ) * (nt : ℝ) ^ (df + εf k) * graphHeatKernel H (2 * t) x₀ x₀) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = 36 * (D : ℝ) ^ 3 * (((nt : ℝ) ^ (df + β + 2 * εf k)) ^ 2 * (nt : ℝ) ^ (df + εf k)) *
              graphHeatKernel H (2 * t) x₀ x₀ := by ring
        _ = 36 * (D : ℝ) ^ 3 * (nt : ℝ) ^ p_exp * graphHeatKernel H (2 * t) x₀ x₀ := by
            rw [hpow_nt]
    have hnt_p : (nt : ℝ) ^ p_exp ≤ (2 * K_q) ^ p_exp * (t : ℝ) ^ (p_exp / γ_lo) := by
      have hrp := Real.rpow_le_rpow hnt_pos.le hnt_le_2qt hp_exp_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_pos.le,
        one_div_mul_eq_div] at hrp
      exact hrp
    have hsq_t2 : (t : ℝ) ^ 2 ≤ (c_heat)⁻¹ * (t : ℝ) ^ (p_exp / γ_lo) *
        graphHeatKernel H (2 * t) x₀ x₀ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnt_p (by positivity : (0 : ℝ) ≤ 36 * (D : ℝ) ^ 3))
        (graphHeatKernel_even_pos H hinf t).le
      have heq_c : 36 * (D : ℝ) ^ 3 * ((2 * K_q) ^ p_exp * (t : ℝ) ^ (p_exp / γ_lo)) =
          (c_heat)⁻¹ * (t : ℝ) ^ (p_exp / γ_lo) := by
        dsimp [c_heat]
        rw [inv_inv]
        ring
      rw [heq_c] at hm
      exact hsq_t.trans hm
    have ht_η : (t : ℝ) ^ η_lo = (t : ℝ) ^ 2 * ((t : ℝ) ^ (p_exp / γ_lo))⁻¹ := by
      dsimp [η_lo]
      rw [Real.rpow_sub ht_pos, Real.rpow_two, div_eq_mul_inv]
    have hpos_tp : 0 < (t : ℝ) ^ (p_exp / γ_lo) := Real.rpow_pos_of_pos ht_pos _
    have hmul_end := mul_le_mul_of_nonneg_left hsq_t2
      (mul_nonneg (by positivity : 0 ≤ c_heat) (inv_nonneg.mpr hpos_tp.le))
    have hc_heat_ne : c_heat ≠ 0 := by positivity
    calc c_heat * (t : ℝ) ^ η_lo
        = c_heat * ((t : ℝ) ^ (p_exp / γ_lo))⁻¹ * (t : ℝ) ^ 2 := by
          rw [ht_η]
          ring
      _ ≤ c_heat * ((t : ℝ) ^ (p_exp / γ_lo))⁻¹ *
            ((c_heat)⁻¹ * (t : ℝ) ^ (p_exp / γ_lo) * graphHeatKernel H (2 * t) x₀ x₀) := by
          simpa [mul_assoc] using hmul_end
      _ = graphHeatKernel H (2 * t) x₀ x₀ := by
          field_simp [hc_heat_ne, hpos_tp.ne']
  · -- 2. Heat-kernel upper exponent bound: b > -df / (df + β)
    intro b hb
    let gap : ℝ := b - (-df / (df + β))
    have hgap_pos : 0 < gap := sub_pos.mpr hb
    let k : ℕ := Nat.ceil (1 / (gap * (df + β)))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hγ_lt_b : -(df - εf k) / (df + β) < b := by
      have hk_ge : 1 / (gap * (df + β)) ≤ (k : ℝ) := Nat.le_ceil _
      have h1 := (div_le_iff₀ (mul_pos hgap_pos hdfβ_pos)).mp hk_ge
      have h2 : εf k < gap * (df + β) := by
        refine (hε_inv k).trans_lt ?_
        rw [div_lt_iff₀ hk_pos]
        nlinarith
      have h3 : εf k / (df + β) < gap := (div_lt_iff₀ hdfβ_pos).mpr h2
      have hsplit : -(df - εf k) / (df + β) = -df / (df + β) + εf k / (df + β) := by ring
      dsimp [gap] at h3
      linarith
    obtain ⟨N, hN2, hNk⟩ := hscales k
    have hp2p_up : ∀ m : ℕ, N ≤ m → ∀ y ∈ B m, H.Reachable x₀ y →
        ∃ (M_y : Finset α) (hx₀ : x₀ ∈ M_y) (hy : y ∈ M_y),
          (H.induce (M_y : Set α)).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩ ∧
          effectiveResistance (H.induce (M_y : Set α)).unitConductance ⟨x₀, hx₀⟩ ⟨y, hy⟩ ≤
            2 * (m : ℝ) ^ (β + εf k) := by
      intro m hm y hyB hyR
      obtain ⟨r, _, hx₀r, hyr, hreach_r, hres_r⟩ := (hNk m hm).2.2 1 y hyB hyR
      exact ⟨B r, hx₀r, hyr, hreach_r, hres_r⟩
    obtain ⟨C, hC_pos, hup⟩ := graphHeatKernel_two_mul_upper_of_growth H hD hinf hdeg B
      (by omega : 1 ≤ N) (sub_pos.mpr (hε_df k)) (by linarith [hε_pos k] : 0 < β + εf k)
      (fun m hm ↦ (hNk m hm).1.1) hp2p_up
    have hexp_eq : -(df - εf k) / ((df - εf k) + (β + εf k)) = -(df - εf k) / (df + β) := by
      congr 1
      ring
    exact eventually_log_div_log_lt hγ_lt_b hC_pos
      (N := 1) (fun t _ ↦ graphHeatKernel_even_pos H hinf t)
      (fun t ht ↦ hexp_eq ▸ hup t ht)
  · -- 3. Exit-time lower exponent bound: a < df + β
    intro a ha
    let gap : ℝ := df + β - a
    have hgap_pos : 0 < gap := sub_pos.mpr ha
    let k : ℕ := Nat.ceil (M₁ / gap)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε_lt : M₁ * εf k < gap := by
      have hk_ge : M₁ / gap ≤ (k : ℝ) := Nat.le_ceil _
      have h1 := (div_le_iff₀ hgap_pos).mp hk_ge
      have h2 : M₁ / ((k : ℝ) + 2) < gap := by
        rw [div_lt_iff₀ hk_pos]
        linarith
      exact (mul_le_mul_of_nonneg_left (hε_inv k) hM₁_pos.le).trans_lt (by rwa [mul_one_div])
    obtain ⟨N, hN2, hNk⟩ := hscales k
    obtain ⟨N', c_exit, _, hc_exit_pos, hex_lo⟩ := quenched_exit_lower_of_eps H hD hinf hdeg B
      hmono hx₀B hstep (hε_pos k) (hε_df k) (hε_β k) hN2 (fun n hn ↦ (hNk n hn).1.1)
      (fun n hn ↦ (hNk n hn).2.1.1) (fun m hm ↦ (hNk m hm).2.2)
    have ha_lt : a < ((β - εf k) / (β + εf k)) * (df - εf k) + (β - εf k) := by
      have hlo := hγ_lower_bound k
      dsimp [gap] at hε_lt
      linarith
    exact eventually_log_div_log_gt ha_lt hc_exit_pos hex_lo
  · -- 4. Exit-time upper exponent bound: b > df + β
    intro b hb
    let gap : ℝ := b - (df + β)
    have hgap_pos : 0 < gap := sub_pos.mpr hb
    let k : ℕ := Nat.ceil (2 / gap)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε_lt : 2 * εf k < gap := by
      have hk_ge : 2 / gap ≤ (k : ℝ) := Nat.le_ceil _
      have h1 := (div_le_iff₀ hgap_pos).mp hk_ge
      have h2 : 2 / ((k : ℝ) + 2) < gap := by
        rw [div_lt_iff₀ hk_pos]
        linarith
      exact (mul_le_mul_of_nonneg_left (hε_inv k) zero_le_two).trans_lt (by rwa [mul_one_div])
    obtain ⟨N, hN2, hNk⟩ := hscales k
    obtain ⟨N', c_exit, hNN', hc_exit_pos, hex_lo⟩ := quenched_exit_lower_of_eps H hD hinf hdeg B
      hmono hx₀B hstep (hε_pos k) (hε_df k) (hε_β k) hN2 (fun n hn ↦ (hNk n hn).1.1)
      (fun n hn ↦ (hNk n hn).2.1.1) (fun m hm ↦ (hNk m hm).2.2)
    have hγ_lt : df + β + 2 * εf k < b := by
      dsimp [gap] at hε_lt
      linarith
    refine eventually_log_div_log_lt hγ_lt hD_pos (N := N')
      (fun n hn ↦ lt_of_lt_of_le (mul_pos hc_exit_pos
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)) (hex_lo n hn))
      fun n hn ↦ ?_
    have hnN : N ≤ n := hNN'.trans hn
    have hn_pos_nat : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hex_up := killedExitTime_toReal_le_mul_inv_conductance H hD hinf hdeg
      (hmono (Nat.le_succ n)) (fun u hu huR w hadj ↦ hstep hu huR hadj)
      (hx₀B hn_pos_nat) (Reachable.refl x₀)
    have hR_nn : 0 ≤ (effectiveConductance (H.induce (B (n + 1) : Set α)).unitConductance
        {⟨x₀, hx₀B (Nat.succ_pos n)⟩} {v : ↥(B (n + 1) : Set α) | v.1 ∉ B n})⁻¹ :=
      inv_nonneg.mpr (effectiveConductance_nonneg' _ _ _)
    have hvol_n_up : (({z : α | H.Reachable x₀ z} ∩ (B n : Set α)).ncard : ℝ) ≤
        (n : ℝ) ^ (df + εf k) := (hNk n hnN).1.2
    have hres_n_up : (effectiveConductance (H.induce (B (n + 1) : Set α)).unitConductance
        {⟨x₀, hx₀B (Nat.succ_pos n)⟩} {v : ↥(B (n + 1) : Set α) | v.1 ∉ B n})⁻¹ ≤
        (n : ℝ) ^ (β + εf k) := (hNk n hnN).2.1.2
    calc (killedExitTime H (B n) x₀).toReal
        ≤ (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (B n : Set α)).ncard : ℝ) *
            (effectiveConductance (H.induce (B (n + 1) : Set α)).unitConductance
              {⟨x₀, hx₀B (Nat.succ_pos n)⟩} {v : ↥(B (n + 1) : Set α) | v.1 ∉ B n})⁻¹ := hex_up
      _ ≤ (D : ℝ) * (n : ℝ) ^ (df + εf k) * (n : ℝ) ^ (β + εf k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvol_n_up hD_pos.le) hres_n_up
            hR_nn (by positivity)
      _ = (D : ℝ) * (n : ℝ) ^ (df + β + 2 * εf k) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]
          congr 2
          ring

end QuenchedExponents

end PaperLib.ProbabilityTheory
