/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierTuning
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockObservable

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fixed-Energy Local Block Comparison

Combines the tuned Tricomi/Hilbert zero-constant barrier (`BarrierTuning`), the shifted `m`-gap
observable and 3-term covariance inequality (`BlockObservable`), the Leibniz covariance rule
(`BlockLeibniz`), and uniform conditional block rigidity (`BlockRigidity`) to prove the
parameter-uniform `O(N^{-1/25})` fixed-energy block comparison theorem
`fixed_energy_block_comparison` between any two rigid exterior configurations
`y, y' ∈ extRigidEvent N a K τ`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal
open PaperLib.Probability.RandomMatrixUniversality.BGG

namespace ProbabilityTheory

private lemma blockDiscreteOp_eq_discreteOp0 {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y φ φ' φ'' u k = discreteOp0 y φ φ' φ'' u k := by
  rw [blockDiscreteOp_def, discreteOp0_def]

private lemma rpow_neg95_le_half {N : ℕ} (hN2 : 2 ≤ N) :
    (N : ℝ) ^ (-(95 : ℝ)) ≤ 1 / 2 := by
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  calc (N : ℝ) ^ (-(95 : ℝ))
      ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    _ = ((N : ℝ))⁻¹ := Real.rpow_neg_one (N : ℝ)
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN_ge2
    _ = 1 / 2 := by norm_num

private lemma rpow_quarter_mul_neg95_le {N : ℕ} (hN1 : 1 ≤ N) :
    (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  rw [← Real.rpow_add hN_pos]
  exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)

private lemma tail_half_le_of_extRigid {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ : ℝ} (hΔ_pos : 0 < bulkRigidityScale N κ' τ)
    {y : BlockExt N a K → ℝ} (hy_ch : y ∈ extWeylChamber N a K)
    (h3 : (goeCondBlockMeasure ha hN y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          3 * bulkRigidityScale N κ' τ <
            |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      (N : ℝ) ^ (-(95 : ℝ))) :
    (goeCondBlockMeasure ha hN y).real
      {u : Fin K → ℝ | ∃ j : Fin K,
        (10 * bulkRigidityScale N κ' τ) / 2 <
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      (N : ℝ) ^ (-(95 : ℝ)) := by
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  refine le_trans (measureReal_mono fun u hu ↦ ?_) h3
  rcases hu with ⟨j, hj⟩
  exact ⟨j, by linarith⟩

/-- **Fixed-energy block comparison (`O(N^{-1/25})`)**:
for any bulk margin `κ' ∈ (0, 1/2)`, rigidity exponent `τ ∈ (0, 1/1000]`, and smooth compactly
supported `m`-gap observable `O`, there exist uniform `N₀` and `C_cmp > 0` such that for every
`N ≥ N₀`, every bulk block `[a, a + K)` with `(1/2) N^{1/4} ≤ K ≤ N^{1/4}`, every rescaling
factor `0 ≤ α ≤ N`, every interior block index `j₀ ∈ [K/4, 3K/4 - m]`, and every pair of rigid
exterior configurations `y, y' ∈ extRigidEvent N a K τ`,
`|𝔼_{σ_y}[blockGapFn O α j₀] - 𝔼_{σ_{y'}}[blockGapFn O α j₀]| ≤ C_cmp * N^{-1/25}`. -/
theorem fixed_energy_block_comparison {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ (N₀ : ℕ) (C_cmp : ℝ), 0 < C_cmp ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ (α : ℝ), 0 ≤ α → α ≤ (N : ℝ) →
        ∀ (j₀ : Fin K) (hj₀ : j₀.val + m < K),
          (K : ℝ) / 4 ≤ (j₀.val : ℝ) →
          ((j₀.val + m : ℕ) : ℝ) ≤ 3 * (K : ℝ) / 4 →
          ∀ {y y' : BlockExt N a K → ℝ},
            y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
            |(∫ u, blockGapFn O α j₀ hj₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockGapFn O α j₀ hj₀ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
  obtain ⟨M_O, G₁, R_O, hMO, hG₁, hRO_pos, hO_bd, hO_grad, hO_supp_ball⟩ :=
    exists_bounds_smooth_compact_supp hO_smooth hO_supp
  obtain ⟨C_wall, hCw_pos, hCw_bd⟩ := exists_bound_abs_wallExpDeriv
  obtain ⟨N_bar, C_phi0, C_phi1, C_bar, hCphi0_pos, hCphi1_pos, hCbar_pos, hbar⟩ :=
    tricomi_tuned_barrier_of_extRigid hκ' hτ_pos hτ_le
  obtain ⟨N_sep, hsep⟩ := interior_sep_of_extRigid hκ' hτ_pos hτ_le
  obtain ⟨N_rig, hrig⟩ := uniform_condBlock_rigidity hκ' hτ_pos (hτ_le.trans (by norm_num))
  set C_main : ℝ := (m : ℝ) * G₁ * R_O * C_phi1 + 2 * (m : ℝ) * G₁ * C_bar +
    4 * M_O * C_phi0 * C_wall
  have hCmain_nn : 0 ≤ C_main := by positivity
  set C_cmp : ℝ := C_main + 8 * M_O + 1
  refine ⟨max 2 (max N_bar (max N_sep N_rig)), C_cmp, by positivity, ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi α hα_nn hα_le j₀ hj₀ hj₀_lo hj₀_hi
    y y' hy hy'
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_bar : N_bar ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_sep : N_sep ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge
  have hN_rig : N_rig ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge
  have haK_hi_add : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ) := by
    have : ((a + K : ℕ) : ℝ) = (a : ℝ) + (K : ℝ) := Nat.cast_add a K
    linarith
  set Δ₀ : ℝ := 10 * bulkRigidityScale N κ' τ
  set F : (Fin K → ℝ) → ℝ := blockGapFn O α j₀ hj₀
  have hF_meas : Measurable F := (continuous_blockGapFn hO_smooth.continuous α j₀ hj₀).measurable
  have hF_bd : ∀ u, |F u| ≤ M_O := fun u ↦ by
    dsimp only [F]; rw [blockGapFn_def]; exact hO_bd _
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  have hy'_ch : y' ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy').1
  have hΔ_pos : 0 < Δ₀ := by
    have h0 := hbar N a K ha hN hN_bar ha_lo haK_hi hK_lo hK_hi hy hy'
      (s := 0) ⟨le_rfl, zero_le_one⟩
    exact h0.1
  have hbr_pos : 0 < bulkRigidityScale N κ' τ := by dsimp only [Δ₀] at hΔ_pos; linarith
  have htail_any : ∀ z ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
        (N : ℝ) ^ (-(95 : ℝ)) := fun z hz ↦
    tail_half_le_of_extRigid ha hN hbr_pos (extRigidEvent_def N a K τ ▸ hz).1
      (hrig N a K ha hN hN_rig ha_lo haK_hi_add hK_hi z hz)
  have h95_half : (N : ℝ) ^ (-(95 : ℝ)) ≤ 1 / 2 := rpow_neg95_le_half hN2
  have h95_le_25 : (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  -- Endpoint proximity bounds between `wallBlockExpect` and `goeCondBlockMeasure`
  have hend_y : |wallBlockExpect ha hN Δ₀ y F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y)| ≤
      4 * M_O * (N : ℝ) ^ (-(95 : ℝ)) :=
    abs_wallBlockExpect_sub_goeCondBlockMeasure_le ha hN hΔ_pos hy_ch
      (htail_any y hy) h95_half hF_meas hMO hF_bd
  have hend_y' : |wallBlockExpect ha hN Δ₀ y' F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y')| ≤
      4 * M_O * (N : ℝ) ^ (-(95 : ℝ)) :=
    abs_wallBlockExpect_sub_goeCondBlockMeasure_le ha hN hΔ_pos hy'_ch
      (htail_any y' hy') h95_half hF_meas hMO hF_bd
  -- Interpolation path `g(t) = wallBlockExpect (extInterp y y' t) F`
  set g : ℝ → ℝ := fun t ↦ wallBlockExpect ha hN Δ₀ (extInterp y y' t) F
  set g' : ℝ → ℝ := fun s ↦
    ((∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN)),
        F u * extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) *
        wallBlockZ ha hN Δ₀ (extInterp y y' s) -
      (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN)),
        F u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) *
      (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN)),
        extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u)) /
      (wallBlockZ ha hN Δ₀ (extInterp y y' s)) ^ 2
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (g' s) s ∧ |g' s| ≤ C_main * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
    intro s hs
    have hy_s_rig : extInterp y y' s ∈ extRigidEvent N a K τ :=
      extInterp_mem_extRigidEvent hy hy' hs
    have hy_s_ch : extInterp y y' s ∈ extWeylChamber N a K :=
      (extRigidEvent_def N a K τ ▸ hy_s_rig).1
    set y_s := extInterp y y' s
    set Z := wallBlockZ ha hN Δ₀ y_s
    set Z_σ := (condBlockZ ha hN y_s).toReal
    have hZ_σ_pos : 0 < Z_σ := by
      obtain ⟨hp, hne⟩ := condBlockZ_pos_and_ne_top ha hN hy_s_ch
      exact ENNReal.toReal_pos hp.ne' hne
    have hp_s : (goeCondBlockMeasure ha hN y_s).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
        (N : ℝ) ^ (-(95 : ℝ)) := htail_any y_s hy_s_rig
    have hZ_lo : (1 / 2 : ℝ) * Z_σ ≤ Z := by
      have hzb := (wallBlockZ_bounds_of_tail ha hN hΔ_pos hy_s_ch).1
      have h1 : (1 / 2 : ℝ) ≤ 1 - (goeCondBlockMeasure ha hN y_s).real
          {u : Fin K → ℝ | ∃ j : Fin K,
            Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 hZ_σ_pos.le) hzb
    have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) hZ_lo
    have hderiv := hasDerivAt_wallBlockExpect ha hN hΔ_pos hy_ch hy'_ch hF_meas hMO hF_bd hs hZ_pos
    refine ⟨hderiv, ?_⟩
    -- Instantiate `tricomi_tuned_barrier_of_extRigid` at `s`
    have hbt := hbar N a K ha hN hN_bar ha_lo haK_hi hK_lo hK_hi hy hy' hs
    dsimp only at hbt
    rcases hbt with ⟨_, _, hsub_Ioo, hφ_m, hφ'_m, hb_m, hb'_m, hder_all, hcont_all, hbd_all,
      hint_bd, hdom_all⟩
    set L_0 : ℝ := (N : ℝ) ^ (-(24 / 25 : ℝ))
    set y_L : ℝ := y_s (blockLeftIdx ha hN)
    set y_R : ℝ := y_s (blockRightIdx hN)
    set s_L : ℝ := y_L - L_0
    set s_R : ℝ := y_R + L_0
    set w_L : ℝ := y_L - 2 * L_0
    set w_R : ℝ := y_R + 2 * L_0
    set yL' : ℝ := y_L - 4 * L_0
    set yR' : ℝ := y_R + 4 * L_0
    set S_far := Finset.univ.filter fun r : BlockExt N a K ↦
      y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
    set M_far : ℝ := tricomiFarEnv N κ' τ Δ₀
    set c_b : ℝ := tricomiBarrierCoeff 256 κ' * M_far * L_0 ^ (1 / 4 : ℝ)
    set φ := (Icc s_L s_R).indicator (farPhi w_L w_R S_far y y' y_s)
    set φ' := (Icc s_L s_R).indicator (farPhiDeriv w_L w_R S_far y y' y_s)
    set φ'' := farPhiDeriv2 w_L w_R S_far y y' y_s
    set b := (Icc s_L s_R).indicator (barrierFn c_b yL' yR')
    set b' := (Icc s_L s_R).indicator (barrierDeriv c_b yL' yR')
    set b'' := barrierDeriv2 c_b yL' yR'
    have hL0_pos : 0 < L_0 := Real.rpow_pos_of_pos hN_pos _
    have hmem_Ioo : ∀ k : Fin K, ∀ t : ℝ,
        |t - classicalIncLoc N (blockIdx (le_of_lt hN) k)| < Δ₀ → t ∈ Ioo s_L s_R := by
      intro k t ht
      have hlt := abs_lt.mp ht
      exact hsub_Ioo k ⟨by linarith, by linarith⟩
    have hdom_op : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ k : Fin K,
        |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
            discreteOp0 y_s φ φ' φ'' u k| ≤
          discreteOp0 y_s b b' b'' u k +
            ((1 / Δ₀ ^ 2) *
              wallPhiDeriv2 ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                b (u k) +
              (1 / Δ₀) *
                wallPhiDeriv ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                  b' (u k)) := fun u hu k ↦ by
      have h := hdom_all u hu k
      rwa [blockDiscreteOp_eq_discreteOp0, blockDiscreteOp_eq_discreteOp0] at h
    have hk_end_lo : (K : ℝ) / 4 ≤ ((⟨j₀.val + m, hj₀⟩ : Fin K).val : ℝ) := by
      have : (j₀.val : ℝ) ≤ ((j₀.val + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j₀.val m
      exact le_trans hj₀_lo this
    have hk_j0_hi : (j₀.val : ℝ) ≤ 3 * (K : ℝ) / 4 := by
      have : (j₀.val : ℝ) ≤ ((j₀.val + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j₀.val m
      exact le_trans this hj₀_hi
    have hφ'_int : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s,
        ∀ t ∈ Icc (u j₀) (u ⟨j₀.val + m, hj₀⟩),
          HasDerivAt φ (φ' t) t ∧ |φ' t| ≤ C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
      intro u hu t ht
      have hsep_L := hsep N a K ha hN hN_sep ha_lo haK_hi hK_lo hy_s_rig hu hj₀_lo hk_j0_hi
      have hsep_R := hsep N a K ha hN hN_sep ha_lo haK_hi hK_lo hy_s_rig hu hk_end_lo hj₀_hi
      have hch := blockChamber_def K y_L y_R ▸ (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu).1
      have ht_Ioo : t ∈ Ioo s_L s_R := ⟨by linarith [(hch.2 j₀).1, ht.1, hL0_pos],
        by linarith [(hch.2 ⟨j₀.val + m, hj₀⟩).2, ht.2, hL0_pos]⟩
      have ht_sep : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ min (t - y_L) (y_R - t) := by
        refine le_min ?_ ?_
        · exact le_trans (le_trans hsep_L (min_le_left _ _)) (by linarith [ht.1])
        · exact le_trans (le_trans hsep_R (min_le_right _ _)) (by linarith [ht.2])
      exact ⟨(hder_all t ht_Ioo).1, (hint_bd t ht_Ioo ht_sep).1⟩
    have hb_int : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s,
        ∀ k : Fin K, j₀.val ≤ k.val → k.val ≤ j₀.val + m →
          b (u k) ≤ (C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) / (N : ℝ) := by
      intro u hu k hk_lo hk_hi
      have hk1 : (K : ℝ) / 4 ≤ (k.val : ℝ) :=
        le_trans hj₀_lo (by exact_mod_cast hk_lo)
      have hk2 : (k.val : ℝ) ≤ 3 * (K : ℝ) / 4 :=
        le_trans (by exact_mod_cast hk_hi) hj₀_hi
      have hsep_k := hsep N a K ha hN hN_sep ha_lo haK_hi hK_lo hy_s_rig hu hk1 hk2
      have hch := blockChamber_def K y_L y_R ▸ (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu).1
      have huk_Ioo : u k ∈ Ioo s_L s_R :=
        ⟨by linarith [(hch.2 k).1, hL0_pos], by linarith [(hch.2 k).2, hL0_pos]⟩
      have hNb := (hint_bd (u k) huk_Ioo hsep_k).2
      exact (le_div_iff₀' hN_pos).mpr hNb
    have hcov := abs_cov_extForce_le_of_barrier ha hN hΔ_pos hy_ch hy'_ch hs hO_smooth
      hMO hG₁ hRO_pos.le hO_bd hO_grad hO_supp_ball hα_nn hj₀
      hφ_m hφ'_m hb_m hb'_m
      (fun k ↦ (hcont_all k).1)
      (fun k t ht ↦ (hder_all t (hsub_Ioo k ⟨ht.1.le, ht.2.le⟩)).1)
      (fun k ↦ (hcont_all k).2.1)
      (fun k t ht ↦ (hder_all t (hsub_Ioo k ⟨ht.1.le, ht.2.le⟩)).2.1)
      (fun k ↦ (hcont_all k).2.2.1)
      (fun k t ht ↦ (hder_all t (hsub_Ioo k ⟨ht.1.le, ht.2.le⟩)).2.2.1)
      (fun k ↦ (hcont_all k).2.2.2)
      (fun k t ht ↦ (hder_all t (hsub_Ioo k ⟨ht.1.le, ht.2.le⟩)).2.2.2)
      hdom_op
      (M_φ := C_phi0 * Δ₀) (M_φ' := C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)))
      (B_int := (C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) / (N : ℝ))
      (by positivity) (by positivity) hCw_pos.le hCw_bd
      (fun k t ht ↦ (hbd_all t (hmem_Ioo k t ht)).1)
      hφ'_int hb_int
    dsimp only [g']
    rw [abs_div, abs_of_pos (sq_pos_of_pos hZ_pos)]
    refine (div_le_iff₀ (sq_pos_of_pos hZ_pos)).mpr ?_
    have hterm_b : 2 * (m : ℝ) * G₁ * α *
        ((C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) / (N : ℝ)) ≤
        2 * (m : ℝ) * G₁ * C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
      have hdiv : α / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hα_le
      calc 2 * (m : ℝ) * G₁ * α * ((C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) / (N : ℝ))
          = 2 * (m : ℝ) * G₁ * C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) * (α / (N : ℝ)) := by ring
        _ ≤ 2 * (m : ℝ) * G₁ * C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * (m : ℝ) * G₁ * C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) := mul_one _
    have hterm_w : 2 * M_O * Z * ((K : ℝ) * (C_phi0 * Δ₀ / Δ₀) * C_wall * Z_σ *
          (goeCondBlockMeasure ha hN y_s).real
            {u : Fin K → ℝ | ∃ j : Fin K,
              Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) ≤
        4 * M_O * C_phi0 * C_wall * (N : ℝ) ^ (-(1 / 25 : ℝ)) * Z ^ 2 := by
      have hcancel : C_phi0 * Δ₀ / Δ₀ = C_phi0 := mul_div_cancel_right₀ C_phi0 hΔ_pos.ne'
      have hZ_sig_le : Z_σ ≤ 2 * Z := by linarith
      have hKp : (K : ℝ) * (goeCondBlockMeasure ha hN y_s).real
            {u : Fin K → ℝ | ∃ j : Fin K,
              Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
          (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
        calc (K : ℝ) * (goeCondBlockMeasure ha hN y_s).real _
            ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(95 : ℝ)) :=
              mul_le_mul hK_hi hp_s measureReal_nonneg (by positivity)
          _ ≤ (N : ℝ) ^ (-(1 / 25 : ℝ)) := rpow_quarter_mul_neg95_le hN1
      rw [hcancel]
      calc 2 * M_O * Z * ((K : ℝ) * C_phi0 * C_wall * Z_σ *
              (goeCondBlockMeasure ha hN y_s).real _)
          = 2 * M_O * C_phi0 * C_wall * Z * Z_σ *
              ((K : ℝ) * (goeCondBlockMeasure ha hN y_s).real _) := by ring
        _ ≤ 2 * M_O * C_phi0 * C_wall * Z * (2 * Z) * (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_sig_le (by positivity))
              hKp (by positivity) (by positivity)
        _ = 4 * M_O * C_phi0 * C_wall * (N : ℝ) ^ (-(1 / 25 : ℝ)) * Z ^ 2 := by ring
    refine hcov.trans ?_
    have hZ2_nn : 0 ≤ Z ^ 2 := sq_nonneg Z
    calc ((m : ℝ) * G₁ * R_O * (C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ))) +
            2 * (m : ℝ) * G₁ * α * ((C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) / (N : ℝ))) * Z ^ 2 +
          2 * M_O * Z * ((K : ℝ) * (C_phi0 * Δ₀ / Δ₀) * C_wall * Z_σ *
            (goeCondBlockMeasure ha hN y_s).real _)
        ≤ ((m : ℝ) * G₁ * R_O * C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)) +
            2 * (m : ℝ) * G₁ * C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) * Z ^ 2 +
          4 * M_O * C_phi0 * C_wall * (N : ℝ) ^ (-(1 / 25 : ℝ)) * Z ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_right (add_le_add (le_of_eq (by ring)) hterm_b) hZ2_nn)
            hterm_w
      _ = C_main * (N : ℝ) ^ (-(1 / 25 : ℝ)) * Z ^ 2 := by dsimp only [C_main]; ring
  -- Mean Value Theorem on `[0, 1]`
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hg_deriv s hs).1.continuousAt.continuousWithinAt
  have hg_der_oo : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s hs ↦ (hg_deriv s ⟨hs.1.le, hs.2.le⟩).1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont hg_der_oo
  have hmid : |wallBlockExpect ha hN Δ₀ y F - wallBlockExpect ha hN Δ₀ y' F| ≤
      C_main * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
    have hg0 : g 0 = wallBlockExpect ha hN Δ₀ y F := by dsimp only [g]; rw [extInterp_zero]
    have hg1 : g 1 = wallBlockExpect ha hN Δ₀ y' F := by dsimp only [g]; rw [extInterp_one]
    have hslope : g 1 - g 0 = g' c := by
      have := hc_eq.symm
      rw [sub_zero, div_one] at this
      exact this
    rw [← hg0, ← hg1, abs_sub_comm, hslope]
    exact (hg_deriv c ⟨hc_mem.1.le, hc_mem.2.le⟩).2
  have htri : |(∫ u, F u ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, F u ∂(goeCondBlockMeasure ha hN y'))| ≤
      |wallBlockExpect ha hN Δ₀ y F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y)| +
      |wallBlockExpect ha hN Δ₀ y F - wallBlockExpect ha hN Δ₀ y' F| +
      |wallBlockExpect ha hN Δ₀ y' F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y')| := by
    have heq : (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) -
          (∫ u, F u ∂(goeCondBlockMeasure ha hN y')) =
        -(wallBlockExpect ha hN Δ₀ y F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y)) +
        (wallBlockExpect ha hN Δ₀ y F - wallBlockExpect ha hN Δ₀ y' F) +
        (wallBlockExpect ha hN Δ₀ y' F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y')) := by ring
    rw [heq]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
    rw [abs_neg]
  have h1 : 4 * M_O * (N : ℝ) ^ (-(95 : ℝ)) ≤ 4 * M_O * (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
    mul_le_mul_of_nonneg_left h95_le_25 (by positivity)
  have hpos_rpow : 0 ≤ (N : ℝ) ^ (-(1 / 25 : ℝ)) := Real.rpow_nonneg hN_pos.le _
  dsimp only [F] at htri hend_y hend_y' hmid
  calc |(∫ u, blockGapFn O α j₀ hj₀ u ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, blockGapFn O α j₀ hj₀ u ∂(goeCondBlockMeasure ha hN y'))|
      ≤ 4 * M_O * (N : ℝ) ^ (-(1 / 25 : ℝ)) + C_main * (N : ℝ) ^ (-(1 / 25 : ℝ)) +
          4 * M_O * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by linarith
    _ = (C_main + 8 * M_O) * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by ring
    _ ≤ C_cmp * (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
        dsimp only [C_cmp]; nlinarith

end ProbabilityTheory
