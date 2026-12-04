/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.FixedEnergyRes
public import PaperLib.Probability.RandomMatrixUniversality.FixedEnergyMesh
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fixed-Energy Block Resolvent Comparison via Euler Discretization

Uses `FixedEnergyRes.hasDerivAt_wallBlockExpect_with_param` and
`FixedEnergyRes.abs_cov_deriv_blockResProd_le` along a piecewise-linear Euler trajectory `E(s)` on
`[0, 1]` driven by the frozen Tricomi drift `farPhi`, proving:
1. `fixed_energy_blockResProd_comparison`: for any `y, y' ∈ extRigidEvent N a K τ`, there exists
   `E₁` with `|E₁ - E₀| ≤ C * N^{-1 + 4τ}` such that
   `|𝔼_{σ_y}[blockResProd(E₀)] - 𝔼_{σ_{y'}}[blockResProd(E₁)]| ≤ C * N^{-1/35}`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology
open PaperLib.Probability.RandomMatrixUniversality.BGG

namespace ProbabilityTheory

/-- Cutoff-windowed far-field Tricomi profile on `[y_L - L_0, y_R + L_0]`. -/
@[expose] def farPhiInd {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (L_0 : ℝ)
    (y y' : BlockExt N a K → ℝ) (s E : ℝ) : ℝ :=
  let y_s := extInterp y y' s
  let y_L := y_s (blockLeftIdx ha hN)
  let y_R := y_s (blockRightIdx hN)
  let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
    y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
  ((Icc (y_L - L_0) (y_R + L_0)).indicator
    (farPhi (y_L - 2 * L_0) (y_R + 2 * L_0) S_far y y' y_s)) E

/-- Definitional expansion of `ProbabilityTheory.farPhiInd`. -/
theorem farPhiInd_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (L_0 : ℝ)
    (y y' : BlockExt N a K → ℝ) (s E : ℝ) :
    farPhiInd ha hN L_0 y y' s E =
      let y_s := extInterp y y' s
      let y_L := y_s (blockLeftIdx ha hN)
      let y_R := y_s (blockRightIdx hN)
      let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
        y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
      ((Icc (y_L - L_0) (y_R + L_0)).indicator
        (farPhi (y_L - 2 * L_0) (y_R + 2 * L_0) S_far y y' y_s)) E := rfl

private def cmpPSum (N : ℕ) (Δ₀ ρ₀ η R : ℝ) : ℝ :=
  2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
    (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
      (ρ₀ ^ 2 / η ^ 2) + 8)

private def cmpCSum (N : ℕ) (Δ₀ ρ₀ η : ℝ) : ℝ :=
  (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) +
    8 * (N : ℝ)

private def cmpBarrierProp {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (Δ₀ B_φ B_int M_φ' : ℝ) (y y' : BlockExt N a K → ℝ) (φ_s : ℝ → ℝ) (s : ℝ) : Prop :=
  let y_s := extInterp y y' s
  let y_L := y_s (blockLeftIdx ha hN)
  let y_R := y_s (blockRightIdx hN)
  ∃ φ φ' φ'' b b' b'' : ℝ → ℝ,
    φ = φ_s ∧ Measurable φ ∧ Measurable φ' ∧ Measurable b ∧ Measurable b' ∧
    (∀ j : Fin K,
      ContinuousOn φ (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)) ∧
      ContinuousOn φ' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)) ∧
      ContinuousOn b (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)) ∧
      ContinuousOn b' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀))) ∧
    (∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀),
      HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧
      HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t) ∧
    (∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ j : Fin K,
      |(∑ r : BlockExt N a K, (y' r - y r) / (u j - y_s r) ^ 2) -
          discreteOp0 y_s φ φ' φ'' u j| ≤
        discreteOp0 y_s b b' b'' u j +
          ((1 / Δ₀ ^ 2) *
            wallPhiDeriv2 ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) *
              b (u j) +
            (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) *
                b' (u j))) ∧
    (∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ B_φ) ∧
    (∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ j ∈ blkInSet K, b (u j) ≤ B_int) ∧
    (∀ t : ℝ,
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ min (t - y_L) (y_R - t) →
      HasDerivAt φ (φ' t) t ∧ |φ' t| ≤ M_φ')

private lemma fixedEnergyCmp_barrier_common {κ' τ : ℝ}
    {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (hN_pos : (0 : ℝ) < N)
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ))
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    {N_bar N_sep : ℕ} {C_phi0 C_phi1 C_bar : ℝ}
    (hbar : ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
      N_bar ≤ N → κ' * (N : ℝ) ≤ (a + 1 : ℝ) → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
      ∀ {y y' : BlockExt N a K → ℝ},
        y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
        ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
          let Δ₀ := 10 * bulkRigidityScale N κ' τ
          let L_0 := (N : ℝ) ^ (-(24 / 25 : ℝ))
          let y_s := extInterp y y' s
          let y_L := y_s (blockLeftIdx ha hN)
          let y_R := y_s (blockRightIdx hN)
          let s_L := y_L - L_0
          let s_R := y_R + L_0
          let w_L := y_L - 2 * L_0
          let w_R := y_R + 2 * L_0
          let yL' := y_L - 4 * L_0
          let yR' := y_R + 4 * L_0
          let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
            y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
          let M_far := tricomiFarEnv N κ' τ Δ₀
          let c_b := tricomiBarrierCoeff 256 κ' * M_far * L_0 ^ (1 / 4 : ℝ)
          let φ := (Icc s_L s_R).indicator (farPhi w_L w_R S_far y y' y_s)
          let φ' := (Icc s_L s_R).indicator (farPhiDeriv w_L w_R S_far y y' y_s)
          let φ'' := farPhiDeriv2 w_L w_R S_far y y' y_s
          let b := (Icc s_L s_R).indicator (barrierFn c_b yL' yR')
          let b' := (Icc s_L s_R).indicator (barrierDeriv c_b yL' yR')
          let b'' := barrierDeriv2 c_b yL' yR'
          0 < Δ₀ ∧ 0 < M_far ∧
          (∀ k : Fin K,
            Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
                (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀) ⊆ Ioo s_L s_R) ∧
          Measurable φ ∧ Measurable φ' ∧ Measurable b ∧ Measurable b' ∧
          (∀ t ∈ Ioo s_L s_R,
            HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧
            HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t) ∧
          (∀ k : Fin K,
            ContinuousOn φ (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
              (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)) ∧
            ContinuousOn φ' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
              (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)) ∧
            ContinuousOn b (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
              (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)) ∧
            ContinuousOn b' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
              (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀))) ∧
          (∀ t ∈ Ioo s_L s_R, |φ t| ≤ C_phi0 * Δ₀ ∧ 0 ≤ b t ∧ Δ₀ * |b' t| ≤ b t) ∧
          (∀ t ∈ Ioo s_L s_R,
            min (t - y_L) (y_R - t) ≥ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) →
            |φ' t| ≤ C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)) ∧
            (N : ℝ) * b t ≤ C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) ∧
          (∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ k : Fin K,
            |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
                blockDiscreteOp y_s φ φ' φ'' u k| ≤
              blockDiscreteOp y_s b b' b'' u k +
                ((1 / Δ₀ ^ 2) * wallPhiDeriv2
                    ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b (u k) +
                  (1 / Δ₀) * wallPhiDeriv
                    ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b' (u k))))
    (hN_bar : N_bar ≤ N)
    (hsep : ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
      N_sep ≤ N → κ' * (N : ℝ) ≤ (a + 1 : ℝ) → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
      ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
      ∀ {u : Fin K → ℝ}, u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) y →
      ∀ {k : Fin K}, (K : ℝ) / 4 ≤ (k.val : ℝ) → (k.val : ℝ) ≤ 3 * (K : ℝ) / 4 →
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (u k - y (blockLeftIdx ha hN)) (y (blockRightIdx hN) - u k))
    (hN_sep : N_sep ≤ N)
    {y y' : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cmpBarrierProp ha hN (10 * bulkRigidityScale N κ' τ)
      (C_phi0 * (10 * bulkRigidityScale N κ' τ))
      (C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) / (N : ℝ))
      (C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)))
      y y' (farPhiInd ha hN ((N : ℝ) ^ (-(24 / 25 : ℝ))) y y' s) s := by
  have hbt := hbar N a K ha hN hN_bar ha_lo haK_hi hK_lo hK_hi hy hy' hs
  dsimp only at hbt
  rcases hbt with ⟨_, _, hsub_Ioo, hφ_m, hφ'_m, hb_m, hb'_m, hder_all, hcont_all, hbd_all,
    hint_bd, hdom_all⟩
  have hs_rig := extInterp_mem_extRigidEvent hy hy' hs
  set Δ₀ := 10 * bulkRigidityScale N κ' τ
  set L_0 := (N : ℝ) ^ (-(24 / 25 : ℝ))
  have hL0_pos : 0 < L_0 := Real.rpow_pos_of_pos hN_pos _
  set y_s := extInterp y y' s
  set y_L := y_s (blockLeftIdx ha hN)
  set y_R := y_s (blockRightIdx hN)
  set s_L := y_L - L_0
  set s_R := y_R + L_0
  let w_L := y_L - 2 * L_0
  let w_R := y_R + 2 * L_0
  let yL' := y_L - 4 * L_0
  let yR' := y_R + 4 * L_0
  let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
    y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
  let M_far := tricomiFarEnv N κ' τ Δ₀
  let c_b := tricomiBarrierCoeff 256 κ' * M_far * L_0 ^ (1 / 4 : ℝ)
  let φ := (Icc s_L s_R).indicator (farPhi w_L w_R S_far y y' y_s)
  let φ' := (Icc s_L s_R).indicator (farPhiDeriv w_L w_R S_far y y' y_s)
  let φ'' := farPhiDeriv2 w_L w_R S_far y y' y_s
  let b := (Icc s_L s_R).indicator (barrierFn c_b yL' yR')
  let b' := (Icc s_L s_R).indicator (barrierDeriv c_b yL' yR')
  let b'' := barrierDeriv2 c_b yL' yR'
  refine ⟨φ, φ', φ'', b, b', b'', rfl, hφ_m, hφ'_m, hb_m, hb'_m, hcont_all, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t ht
    exact hder_all t (hsub_Ioo j (Ioo_subset_Icc_self ht))
  · intro u hu j
    simpa only [blockDiscreteOp_def, discreteOp0_def] using hdom_all u hu j
  · intro j t ht
    have ht_mem : t ∈ Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀) :=
      ⟨by linarith only [(abs_lt.mp ht).1], by linarith only [(abs_lt.mp ht).2]⟩
    exact (hbd_all t (hsub_Ioo j ht_mem)).1
  · intro u hu j hj
    have hj_mem := (mem_blkInSet j).mp hj
    have hk_lo : (K : ℝ) / 4 ≤ (j.val : ℝ) := by
      have : (K : ℝ) ≤ 4 * (j.val : ℝ) := by exact_mod_cast hj_mem.1
      linarith only [this]
    have hk_hi : (j.val : ℝ) ≤ 3 * (K : ℝ) / 4 := by
      have : 4 * (j.val : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hj_mem.2
      linarith only [this]
    have hsep_j := hsep N a K ha hN hN_sep ha_lo haK_hi hK_lo hs_rig hu hk_lo hk_hi
    have hu_oo : u j ∈ Ioo s_L s_R := by
      have hch := (blockChamber_def K y_L y_R ▸ (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu).1).2 j
      exact ⟨(sub_lt_self y_L hL0_pos).trans hch.1, hch.2.trans (lt_add_of_pos_right y_R hL0_pos)⟩
    have hnb := (hint_bd (u j) hu_oo hsep_j).2
    exact (le_div_iff₀ hN_pos).mpr (by rw [mul_comm]; exact hnb)
  · intro t ht
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    have hm := le_min_iff.mp ht
    have htyL : y_L < t := sub_pos.mp (lt_of_lt_of_le hpos hm.1)
    have htyR : t < y_R := sub_pos.mp (lt_of_lt_of_le hpos hm.2)
    have ht_oo : t ∈ Ioo s_L s_R :=
      ⟨(sub_lt_self y_L hL0_pos).trans htyL, htyR.trans (lt_add_of_pos_right y_R hL0_pos)⟩
    exact ⟨(hder_all t ht_oo).1, (hint_bd t ht_oo ht).1⟩

private lemma fixedEnergyCmp_step_bad {N a K k Q : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hK1 : 1 ≤ K) (hk : 1 ≤ k) {κ' τ ρ₀ η M R B_φ B_int C_wall : ℝ}
    (hΔ_pos : 0 < 10 * bulkRigidityScale N κ' τ) (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hM_pos : 0 < M) {x : Fin k → ℝ} (hx : ∀ r, |x r| ≤ R)
    (hBφ_nn : 0 ≤ B_φ) (hBint_nn : 0 ≤ B_int) (hCw_nn : 0 ≤ C_wall)
    (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    (hQ_pos : 0 < Q) (E₀ : ℝ)
    {y y' : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ)
    (φ_fn : ℝ → ℝ → ℝ)
    (hφ_fn_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ), |φ_fn s E| ≤ B_φ)
    (hZ_any : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (condBlockZ ha hN (extInterp y y' s)).toReal ≤
        wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s) ∧
      0 < wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s))
    (htail_any : ∀ z ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          (10 * bulkRigidityScale N κ' τ) / 2 <
            |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤ (N : ℝ) ^ (-(95 : ℝ)))
    (hbar_common : ∀ s ∈ Icc (0 : ℝ) 1, ∃ φ φ' φ'' b b' b'' : ℝ → ℝ,
      φ = φ_fn s ∧ Measurable φ ∧ Measurable φ' ∧ Measurable b ∧ Measurable b' ∧
      (∀ j : Fin K,
        ContinuousOn φ (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ)) ∧
        ContinuousOn φ' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ)) ∧
        ContinuousOn b (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ)) ∧
        ContinuousOn b' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ))) ∧
      (∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ),
        HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧
        HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t) ∧
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
        ∀ j : Fin K,
        |(∑ r : BlockExt N a K, (y' r - y r) / (u j - extInterp y y' s r) ^ 2) -
            discreteOp0 (extInterp y y' s) φ φ' φ'' u j| ≤
          discreteOp0 (extInterp y y' s) b b' b'' u j +
            ((1 / (10 * bulkRigidityScale N κ' τ) ^ 2) *
              wallPhiDeriv2 ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) /
                (10 * bulkRigidityScale N κ' τ)) * b (u j) +
              (1 / (10 * bulkRigidityScale N κ' τ)) *
                wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) /
                  (10 * bulkRigidityScale N κ' τ)) * b' (u j))) ∧
      (∀ j : Fin K, ∀ t : ℝ,
        |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| <
          10 * bulkRigidityScale N κ' τ → |φ t| ≤ B_φ) ∧
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
        ∀ j ∈ blkInSet K, b (u j) ≤ B_int))
    {i : ℕ} (hi : i ∈ Finset.range Q) :
    let Δ₀ := 10 * bulkRigidityScale N κ' τ
    let E_grid := eulerEnergy φ_fn Q E₀
    let P_sum : ℝ := cmpPSum N Δ₀ ρ₀ η R
    let C_sum : ℝ := cmpCSum N Δ₀ ρ₀ η
    let D_bad : ℝ :=
      (0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
        (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
      4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
    |wallBlockExpect ha hN Δ₀ (extInterp y y' (((i : ℝ) + 1) / (Q : ℝ)))
        (blockResProd ρ₀ N K k x η M (E_grid (i + 1))) -
     wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
        (blockResProd ρ₀ N K k x η M (E_grid i))| ≤
      (1 / (Q : ℝ)) * D_bad := by
  intro Δ₀ E_grid P_sum C_sum D_bad
  have hi_lt : i < Q := Finset.mem_range.mp hi
  have hQ_cast : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  set t_lo : ℝ := (i : ℝ) / (Q : ℝ)
  set t_hi : ℝ := ((i : ℝ) + 1) / (Q : ℝ)
  have ht_lt : t_lo < t_hi := by
    dsimp only [t_lo, t_hi]; exact div_lt_div_of_pos_right (by linarith only) hQ_cast
  have ht_sub : Icc t_lo t_hi ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(div_nonneg (Nat.cast_nonneg i) hQ_cast.le).trans hs.1,
     hs.2.trans ((div_le_one hQ_cast).mpr (by exact_mod_cast (by omega : i + 1 ≤ Q)))⟩
  have hi01 : t_lo ∈ Icc (0 : ℝ) 1 := ht_sub ⟨le_rfl, ht_lt.le⟩
  have hEi_mem : E_grid i ∈ Icc (E₀ - B_φ) (E₀ + B_φ) := by
    have h1 := eulerEnergy_sub_abs_le φ_fn hQ_pos E₀ hBφ_nn hφ_fn_bd i (by omega)
    have hle1 : (i : ℝ) / (Q : ℝ) ≤ 1 :=
      (div_le_one hQ_cast).mpr (by exact_mod_cast (by omega : i ≤ Q))
    have h2 := h1.trans (mul_le_of_le_one_left hBφ_nn hle1)
    have hab := abs_le.mp h2
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  set E_dot : ℝ := φ_fn t_lo (E_grid i)
  have hEdot_bd : |E_dot| ≤ B_φ := hφ_fn_bd t_lo hi01 (E_grid i) hEi_mem
  have hElin_end : E_grid i + (t_hi - t_lo) * E_dot = E_grid (i + 1) := by
    have hsub : t_hi - t_lo = 1 / (Q : ℝ) := by dsimp only [t_hi, t_lo]; ring
    rw [hsub]; dsimp only [E_grid, E_dot]; rw [eulerEnergy_succ]
  have hElin_start : E_grid i + (t_lo - t_lo) * E_dot = E_grid i := by ring
  have hpiece := wallBlockExpect_piece_diff_le ha hN hK1 hk hΔ_pos
    (extRigidEvent_def N a K τ ▸ hy).1 (extRigidEvent_def N a K τ ▸ hy').1
    hρ₀ hη hM_pos hx ht_lt ht_sub (E_grid i) E_dot
    (M_φ := B_φ) (M_φ' := 0) (B_int := B_int) (C_wall := C_wall) (ε_step := 2 * B_φ)
    hBφ_nn le_rfl hBint_nn hCw_nn (by positivity) hCw_bd
    (fun s hs ↦ hZ_any s (ht_sub hs))
    (fun s hs ↦ htail_any _ (extInterp_mem_extRigidEvent hy hy' (ht_sub hs)))
    (fun s hs ↦ by
      obtain ⟨φ, φ', φ'', b, b', b'', _, hφm, hφ'm, hbm, hb'm, hcont, hderiv, hdom,
        hφb, hbi⟩ := hbar_common s (ht_sub ⟨hs.1.le, hs.2.le⟩)
      refine ⟨φ, φ', φ'', b, b', b'', hφm, hφ'm, hbm, hb'm, hcont, hderiv, hdom, hφb, ?_, hbi⟩
      intro u hu j _hj
      have hub : |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ :=
        (rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸
          (rigidBlockDomain_def ha hN Δ₀ _ ▸ hu).2) j
      have hφ_uj := hφb j (u j) hub
      calc |φ (u j) - E_dot| ≤ |φ (u j)| + |E_dot| := abs_sub _ _
        _ ≤ B_φ + B_φ := add_le_add hφ_uj hEdot_bd
        _ = 0 * |u j - (E_grid i + (s - t_lo) * E_dot)| + 2 * B_φ := by ring)
  dsimp only at hpiece
  rw [hElin_end, hElin_start] at hpiece
  have hsub : t_hi - t_lo = 1 / (Q : ℝ) := by dsimp only [t_hi, t_lo]; ring
  rw [hsub] at hpiece
  dsimp only [Δ₀, D_bad]
  exact hpiece

private lemma fixedEnergyCmp_step_good {N a K k Q : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hK1 : 1 ≤ K) (hk : 1 ≤ k) {κ' τ ρ₀ η M R B_φ M_φ' B_int C_wall L_0 ε_mesh : ℝ}
    (hΔ_pos : 0 < 10 * bulkRigidityScale N κ' τ) (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hM_pos : 0 < M) (hL0_pos : 0 < L_0) {x : Fin k → ℝ} (hx : ∀ r, |x r| ≤ R)
    (hBφ_nn : 0 ≤ B_φ) (hMφ'_nn : 0 ≤ M_φ') (hBint_nn : 0 ≤ B_int) (hCw_nn : 0 ≤ C_wall)
    (hε_mesh_nn : 0 ≤ ε_mesh) (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    (hQ_pos : 0 < Q) (hinvQ_eps : 1 / (Q : ℝ) ≤ ε_mesh) (E₀ : ℝ)
    {y y' : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ)
    (hE_lo_gt : ∀ s ∈ Icc (0 : ℝ) 1, extInterp y y' s (blockLeftIdx ha hN) < E₀ - B_φ)
    (hE_hi_lt : ∀ s ∈ Icc (0 : ℝ) 1, E₀ + B_φ < extInterp y y' s (blockRightIdx hN))
    (hE_sep_any : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ),
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        min (E - extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN) - E))
    (hsep_u : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
      ∀ j : Fin K, (K : ℝ) / 4 ≤ (j.val : ℝ) → (j.val : ℝ) ≤ 3 * (K : ℝ) / 4 →
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        min (u j - extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN) - u j))
    (φ_fn : ℝ → ℝ → ℝ)
    (hφ_fn_def : ∀ s E, φ_fn s E =
      let y_s := extInterp y y' s
      let y_L := y_s (blockLeftIdx ha hN)
      let y_R := y_s (blockRightIdx hN)
      let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
        y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
      ((Icc (y_L - L_0) (y_R + L_0)).indicator
        (farPhi (y_L - 2 * L_0) (y_R + 2 * L_0) S_far y y' y_s)) E)
    (hφ_fn_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ), |φ_fn s E| ≤ B_φ)
    (hZ_any : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (condBlockZ ha hN (extInterp y y' s)).toReal ≤
        wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s) ∧
      0 < wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s))
    (htail_any : ∀ z ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          (10 * bulkRigidityScale N κ' τ) / 2 <
            |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤ (N : ℝ) ^ (-(95 : ℝ)))
    (hbar_common : ∀ s ∈ Icc (0 : ℝ) 1, ∃ φ φ' φ'' b b' b'' : ℝ → ℝ,
      φ = φ_fn s ∧ Measurable φ ∧ Measurable φ' ∧ Measurable b ∧ Measurable b' ∧
      (∀ j : Fin K,
        ContinuousOn φ (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ)) ∧
        ContinuousOn φ' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ)) ∧
        ContinuousOn b (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ)) ∧
        ContinuousOn b' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ))) ∧
      (∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            10 * bulkRigidityScale N κ' τ)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + 10 * bulkRigidityScale N κ' τ),
        HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧
        HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t) ∧
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
        ∀ j : Fin K,
        |(∑ r : BlockExt N a K, (y' r - y r) / (u j - extInterp y y' s r) ^ 2) -
            discreteOp0 (extInterp y y' s) φ φ' φ'' u j| ≤
          discreteOp0 (extInterp y y' s) b b' b'' u j +
            ((1 / (10 * bulkRigidityScale N κ' τ) ^ 2) *
              wallPhiDeriv2 ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) /
                (10 * bulkRigidityScale N κ' τ)) * b (u j) +
              (1 / (10 * bulkRigidityScale N κ' τ)) *
                wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) /
                  (10 * bulkRigidityScale N κ' τ)) * b' (u j))) ∧
      (∀ j : Fin K, ∀ t : ℝ,
        |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| <
          10 * bulkRigidityScale N κ' τ → |φ t| ≤ B_φ) ∧
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
        ∀ j ∈ blkInSet K, b (u j) ≤ B_int) ∧
      (∀ t : ℝ,
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (t - extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN) - t) →
        HasDerivAt φ (φ' t) t ∧ |φ' t| ≤ M_φ'))
    {i : ℕ} (hi : i ∈ Finset.range Q)
    (hmesh_i : ∀ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
      ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ),
      |farPhi (extInterp y y' s (blockLeftIdx ha hN) - 2 * L_0)
          (extInterp y y' s (blockRightIdx hN) + 2 * L_0)
          (Finset.univ.filter fun r : BlockExt N a K ↦
            extInterp y y' s r ≤ extInterp y y' s (blockLeftIdx ha hN) - 3 * L_0 ∨
            extInterp y y' s (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' s r)
          y y' (extInterp y y' s) E -
        farPhi (extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockLeftIdx ha hN) - 2 * L_0)
          (extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockRightIdx hN) + 2 * L_0)
          (Finset.univ.filter fun r : BlockExt N a K ↦
            extInterp y y' ((i : ℝ) / (Q : ℝ)) r ≤
              extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockLeftIdx ha hN) - 3 * L_0 ∨
            extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockRightIdx hN) + 3 * L_0 ≤
              extInterp y y' ((i : ℝ) / (Q : ℝ)) r)
          y y' (extInterp y y' ((i : ℝ) / (Q : ℝ))) E| ≤ ε_mesh) :
    let Δ₀ := 10 * bulkRigidityScale N κ' τ
    let E_grid := eulerEnergy φ_fn Q E₀
    let ε_step := (1 + M_φ' * B_φ) * ε_mesh
    let P_sum : ℝ := cmpPSum N Δ₀ ρ₀ η R
    let C_sum : ℝ := cmpCSum N Δ₀ ρ₀ η
    let D_good : ℝ :=
      (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
        (ε_step + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
      4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
    |wallBlockExpect ha hN Δ₀ (extInterp y y' (((i : ℝ) + 1) / (Q : ℝ)))
        (blockResProd ρ₀ N K k x η M (E_grid (i + 1))) -
     wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
        (blockResProd ρ₀ N K k x η M (E_grid i))| ≤
      (1 / (Q : ℝ)) * D_good := by
  intro Δ₀ E_grid ε_step P_sum C_sum D_good
  have hi_lt : i < Q := Finset.mem_range.mp hi
  have hQ_cast : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  set t_lo : ℝ := (i : ℝ) / (Q : ℝ)
  set t_hi : ℝ := ((i : ℝ) + 1) / (Q : ℝ)
  have ht_lt : t_lo < t_hi := by
    dsimp only [t_lo, t_hi]; exact div_lt_div_of_pos_right (by linarith only) hQ_cast
  have ht_sub : Icc t_lo t_hi ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(div_nonneg (Nat.cast_nonneg i) hQ_cast.le).trans hs.1,
     hs.2.trans ((div_le_one hQ_cast).mpr (by exact_mod_cast (by omega : i + 1 ≤ Q)))⟩
  have hi01 : t_lo ∈ Icc (0 : ℝ) 1 := ht_sub ⟨le_rfl, ht_lt.le⟩
  have hEi_mem : E_grid i ∈ Icc (E₀ - B_φ) (E₀ + B_φ) := by
    have h1 := eulerEnergy_sub_abs_le φ_fn hQ_pos E₀ hBφ_nn hφ_fn_bd i (by omega)
    have hle1 : t_lo ≤ 1 := (div_le_one hQ_cast).mpr (by exact_mod_cast (by omega : i ≤ Q))
    have h2 := h1.trans (mul_le_of_le_one_left hBφ_nn hle1)
    have hab := abs_le.mp h2
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  set E_dot : ℝ := φ_fn t_lo (E_grid i)
  have hEdot_bd : |E_dot| ≤ B_φ := hφ_fn_bd t_lo hi01 (E_grid i) hEi_mem
  have hElin_end : E_grid i + (t_hi - t_lo) * E_dot = E_grid (i + 1) := by
    have hsub : t_hi - t_lo = 1 / (Q : ℝ) := by dsimp only [t_hi, t_lo]; ring
    rw [hsub]; dsimp only [E_grid, E_dot]; rw [eulerEnergy_succ]
  have hElin_start : E_grid i + (t_lo - t_lo) * E_dot = E_grid i := by ring
  obtain ⟨φ_i, φ'_i, _, _, _, _, hφi_eq, _, _, _, _, _, _, _, _, _, hφi_mvt⟩ :=
    hbar_common t_lo hi01
  have hpiece := wallBlockExpect_piece_diff_le ha hN hK1 hk hΔ_pos
    (extRigidEvent_def N a K τ ▸ hy).1 (extRigidEvent_def N a K τ ▸ hy').1
    hρ₀ hη hM_pos hx ht_lt ht_sub (E_grid i) E_dot
    (M_φ := B_φ) (M_φ' := M_φ') (B_int := B_int) (C_wall := C_wall) (ε_step := ε_step)
    hBφ_nn hMφ'_nn hBint_nn hCw_nn (by positivity) hCw_bd
    (fun s hs ↦ hZ_any s (ht_sub hs))
    (fun s hs ↦ htail_any _ (extInterp_mem_extRigidEvent hy hy' (ht_sub hs)))
    (fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ht_sub ⟨hs.1.le, hs.2.le⟩
      obtain ⟨φ, φ', φ'', b, b', b'', hφ_eq, hφm, hφ'm, hbm, hb'm, hcont, hderiv, hdom,
        hφb, hbi, hφ_mvt⟩ := hbar_common s hs01
      refine ⟨φ, φ', φ'', b, b', b'', hφm, hφ'm, hbm, hb'm, hcont, hderiv, hdom, hφb, ?_, hbi⟩
      intro u hu j hj
      have hj_mem := (mem_blkInSet j).mp hj
      have hk_lo : (K : ℝ) / 4 ≤ (j.val : ℝ) := by
        have : (K : ℝ) ≤ 4 * (j.val : ℝ) := by exact_mod_cast hj_mem.1
        linarith only [this]
      have hk_hi : (j.val : ℝ) ≤ 3 * (K : ℝ) / 4 := by
        have : 4 * (j.val : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hj_mem.2
        linarith only [this]
      have hu_sep := hsep_u s hs01 u hu j hk_lo hk_hi
      set E_s := E_grid i + (s - t_lo) * E_dot
      have hEs_mem : E_s ∈ Icc (E₀ - B_φ) (E₀ + B_φ) := by
        have h1 := eulerEnergy_sub_abs_le φ_fn hQ_pos E₀ hBφ_nn hφ_fn_bd i (by omega)
        have hsm : |s - t_lo| ≤ 1 / (Q : ℝ) := by
          rw [abs_le]
          have hadd : t_hi - t_lo = 1 / (Q : ℝ) := by dsimp only [t_hi, t_lo]; ring
          constructor <;> linarith only [hs.1, hs.2, hadd]
        have hEs_E0 : |E_s - E₀| ≤ B_φ := by
          have ha_le := abs_add_le (E_grid i - E₀) ((s - t_lo) * E_dot)
          have hm_le := abs_mul (s - t_lo) E_dot
          have hprod : |s - t_lo| * |E_dot| ≤ (1 / (Q : ℝ)) * B_φ :=
            mul_le_mul hsm hEdot_bd (abs_nonneg _) (by positivity)
          have hfrac : (((i + 1 : ℕ) : ℝ) / (Q : ℝ)) * B_φ ≤ 1 * B_φ :=
            mul_le_mul_of_nonneg_right
              ((div_le_one hQ_cast).mpr (by exact_mod_cast (by omega : i + 1 ≤ Q))) hBφ_nn
          have hcast : ((i : ℝ) / (Q : ℝ)) * B_φ + (1 / (Q : ℝ)) * B_φ =
              (((i + 1 : ℕ) : ℝ) / (Q : ℝ)) * B_φ := by push_cast; ring
          have heq : E_s - E₀ = (E_grid i - E₀) + (s - t_lo) * E_dot := by
            dsimp only [E_s]; ring
          rw [heq]
          linarith only [ha_le, hm_le, h1, hprod, hfrac, hcast]
        have hab := abs_le.mp hEs_E0
        exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
      have hEs_sep := hE_sep_any s hs01 E_s hEs_mem
      set A_s := extInterp y y' s (blockLeftIdx ha hN) + (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
      set B_s := extInterp y y' s (blockRightIdx hN) - (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
      have hu_mem : u j ∈ Icc A_s B_s := by
        dsimp only [A_s, B_s]
        exact ⟨by linarith only [(le_min_iff.mp hu_sep).1],
          by linarith only [(le_min_iff.mp hu_sep).2]⟩
      have hEs_mem_s : E_s ∈ Icc A_s B_s := by
        dsimp only [A_s, B_s]
        exact ⟨by linarith only [(le_min_iff.mp hEs_sep).1],
          by linarith only [(le_min_iff.mp hEs_sep).2]⟩
      have hmvt_s : |φ (u j) - φ E_s| ≤ M_φ' * |u j - E_s| :=
        mvt_abs_sub_le (hu_mem.1.trans hu_mem.2) hMφ'_nn
          (fun t ht ↦ (hφ_mvt t (le_min (by dsimp only [A_s] at ht; linarith only [ht.1])
            (by dsimp only [B_s] at ht; linarith only [ht.2]))).1
            |>.continuousAt.continuousWithinAt)
          (fun t ht ↦ hφ_mvt t (le_min (by dsimp only [A_s] at ht; linarith only [ht.1.le])
            (by dsimp only [B_s] at ht; linarith only [ht.2.le])))
          hu_mem hEs_mem_s
      have hmesh_s : |φ E_s - φ_i E_s| ≤ ε_mesh := by
        have hmem_s : E_s ∈ Icc (extInterp y y' s (blockLeftIdx ha hN) - L_0)
            (extInterp y y' s (blockRightIdx hN) + L_0) :=
          ⟨by linarith only [hE_lo_gt s hs01, hEs_mem.1, hL0_pos],
           by linarith only [hE_hi_lt s hs01, hEs_mem.2, hL0_pos]⟩
        have hmem_i : E_s ∈ Icc (extInterp y y' t_lo (blockLeftIdx ha hN) - L_0)
            (extInterp y y' t_lo (blockRightIdx hN) + L_0) :=
          ⟨by linarith only [hE_lo_gt t_lo hi01, hEs_mem.1, hL0_pos],
           by linarith only [hE_hi_lt t_lo hi01, hEs_mem.2, hL0_pos]⟩
        have h1 : φ E_s = farPhi (extInterp y y' s (blockLeftIdx ha hN) - 2 * L_0)
            (extInterp y y' s (blockRightIdx hN) + 2 * L_0)
            (Finset.univ.filter fun r : BlockExt N a K ↦
              extInterp y y' s r ≤ extInterp y y' s (blockLeftIdx ha hN) - 3 * L_0 ∨
              extInterp y y' s (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' s r)
            y y' (extInterp y y' s) E_s := by
          rw [hφ_eq, hφ_fn_def]; exact Set.indicator_of_mem hmem_s _
        have h2 : φ_i E_s = farPhi (extInterp y y' t_lo (blockLeftIdx ha hN) - 2 * L_0)
            (extInterp y y' t_lo (blockRightIdx hN) + 2 * L_0)
            (Finset.univ.filter fun r : BlockExt N a K ↦
              extInterp y y' t_lo r ≤ extInterp y y' t_lo (blockLeftIdx ha hN) - 3 * L_0 ∨
              extInterp y y' t_lo (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' t_lo r)
            y y' (extInterp y y' t_lo) E_s := by
          rw [hφi_eq, hφ_fn_def]; exact Set.indicator_of_mem hmem_i _
        rw [h1, h2]
        exact hmesh_i s ⟨hs.1.le, hs.2.le⟩ E_s hEs_mem
      set A_i := extInterp y y' t_lo (blockLeftIdx ha hN) + (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
      set B_i := extInterp y y' t_lo (blockRightIdx hN) - (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
      have hEs_i_sep := hE_sep_any t_lo hi01 E_s hEs_mem
      have hEi_i_sep := hE_sep_any t_lo hi01 (E_grid i) hEi_mem
      have hEs_mem_i : E_s ∈ Icc A_i B_i := by
        dsimp only [A_i, B_i]
        exact ⟨by linarith only [(le_min_iff.mp hEs_i_sep).1],
          by linarith only [(le_min_iff.mp hEs_i_sep).2]⟩
      have hEi_mem_i : E_grid i ∈ Icc A_i B_i := by
        dsimp only [A_i, B_i]
        exact ⟨by linarith only [(le_min_iff.mp hEi_i_sep).1],
          by linarith only [(le_min_iff.mp hEi_i_sep).2]⟩
      have hmvt_i : |φ_i E_s - E_dot| ≤ M_φ' * (B_φ * ε_mesh) := by
        have hEdot_eq : E_dot = φ_i (E_grid i) := hφi_eq.symm ▸ rfl
        rw [hEdot_eq]
        have hm := mvt_abs_sub_le (hEi_mem_i.1.trans hEi_mem_i.2) hMφ'_nn
          (fun t ht ↦ (hφi_mvt t (le_min (by dsimp only [A_i] at ht; linarith only [ht.1])
            (by dsimp only [B_i] at ht; linarith only [ht.2]))).1
            |>.continuousAt.continuousWithinAt)
          (fun t ht ↦ hφi_mvt t (le_min (by dsimp only [A_i] at ht; linarith only [ht.1.le])
            (by dsimp only [B_i] at ht; linarith only [ht.2.le])))
          hEs_mem_i hEi_mem_i
        have hdist : |E_s - E_grid i| ≤ B_φ * ε_mesh := by
          have hsub : E_s - E_grid i = (s - t_lo) * E_dot := by dsimp only [E_s]; ring
          have hsm : |s - t_lo| ≤ 1 / (Q : ℝ) := by
            rw [abs_le]
            have hadd : t_hi - t_lo = 1 / (Q : ℝ) := by dsimp only [t_hi, t_lo]; ring
            constructor <;> linarith only [hs.1, hs.2, hadd]
          rw [hsub, abs_mul]
          exact (mul_le_mul hsm hEdot_bd (abs_nonneg _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_right hinvQ_eps hBφ_nn).trans_eq (mul_comm _ _))
        exact hm.trans (mul_le_mul_of_nonneg_left hdist hMφ'_nn)
      have ha1 := abs_add_le (φ (u j) - φ E_s + (φ E_s - φ_i E_s)) (φ_i E_s - E_dot)
      have ha2 := abs_add_le (φ (u j) - φ E_s) (φ E_s - φ_i E_s)
      have heq : φ (u j) - E_dot = (φ (u j) - φ E_s + (φ E_s - φ_i E_s)) + (φ_i E_s - E_dot) := by
        ring
      have hr : M_φ' * |u j - E_s| + ε_mesh + M_φ' * (B_φ * ε_mesh) =
          M_φ' * |u j - E_s| + ε_step := by dsimp only [ε_step]; ring
      rw [heq]
      linarith only [ha1, ha2, hmvt_s, hmesh_s, hmvt_i, hr])
  dsimp only at hpiece
  rw [hElin_end, hElin_start] at hpiece
  have hsub : t_hi - t_lo = 1 / (Q : ℝ) := by dsimp only [t_hi, t_lo]; ring
  rw [hsub] at hpiece
  dsimp only [Δ₀, D_good]
  exact hpiece

private lemma fixedEnergyCmp_euler_core {κ' τ ρ₀ _C_B C_wall C_phi0 C_phi1 C_bar C_E _C_cnt C_P C_C
      C_good1 C_good2 C_tail C_end C_cmp : ℝ}
    (hτ_le : τ ≤ 1 / 1000)
    {k N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hN2 : 2 ≤ N) (_hN1 : 1 ≤ N) (_hN_pos : (0 : ℝ) < N) (_hN1R : (1 : ℝ) ≤ N) (hK1 : 1 ≤ K)
    (hk : 1 ≤ k) (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    {E₀ R η M Δ₀ L_0 B_φ B_loc E_lo E_hi P_sum C_sum M_φ' B_int D_bad C_step_fac ε_mesh : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 0 < η) (hM_pos : 0 < M)
    (hCw_nn : 0 ≤ C_wall) (hCw_bd : ∀ t, |wallExpDeriv t| ≤ C_wall)
    (hCphi0_pos : 0 < C_phi0) (hCphi1_pos : 0 < C_phi1) (hCbar_pos : 0 < C_bar)
    (hL0_pos : 0 < L_0) (hΔ_pos : 0 < Δ₀)
    (hBφ_nn : 0 ≤ B_φ) (hBloc_nn : 0 ≤ B_loc) (hBloc_le : B_loc ≤ B_φ)
    (hMφ'_nn : 0 ≤ M_φ') (hBint_nn : 0 ≤ B_int)
    (hCP_nn : 0 ≤ C_P) (hCC_nn : 0 ≤ C_C) (hP_nn : 0 ≤ P_sum) (hC_nn : 0 ≤ C_sum)
    (hε_mesh : 0 < ε_mesh) (hE_le : E_lo ≤ E_hi)
    (hbulk_E : E_lo ∈ Ioo (-2 : ℝ) 2 ∧ E_hi ∈ Ioo (-2 : ℝ) 2)
    (h95_half : (N : ℝ) ^ (-(95 : ℝ)) ≤ 1 / 2)
    (hMk1_bd : ((4 / 3 : ℝ) * M) ^ (k - 1) ≤ ((4 / 3 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (1 / 200 : ℝ))
    (hMk_bd : ((4 / 3 : ℝ) * M) ^ k ≤ ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (1 / 200 : ℝ))
    (hP_bd : P_sum ≤ C_P * (N : ℝ) ^ (4 * τ))
    (hC_bd : C_sum ≤ C_C * (N : ℝ) * (N : ℝ) ^ (4 * τ))
    (_hBφ_eq : B_φ = C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
    (hBφ_div : B_φ / Δ₀ = C_phi0)
    (hMφ'_le : M_φ' ≤ C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)))
    (hBint_le : B_int ≤ C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) / (N : ℝ))
    (hDbad_eq : D_bad =
      (0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
        (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
      4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ)))
    (hCstep_eq : C_step_fac = (1 + M_φ' * B_φ) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum))
    (hε_eq : ε_mesh =
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) / (4 * (N : ℝ) * D_bad + C_step_fac + 1))
    (hCg1 : C_good1 = C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P)
    (hCg2 : C_good2 = C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C)
    (hCtail : C_tail = 4 * ((4 / 3 : ℝ) ^ k) * C_phi0 * C_wall)
    (hCend : C_end = 8 * ((4 / 3 : ℝ) ^ k))
    (hCcmp : C_cmp = C_good1 + C_good2 + C_tail + C_end + 1)
    (hElo_eq : E_lo = E₀ - B_φ) (hEhi_eq : E_hi = E₀ + B_φ)
    (hΔ_eq : Δ₀ = 10 * bulkRigidityScale N κ' τ)
    (hP_eq : P_sum = cmpPSum N Δ₀ ρ₀ η R)
    (hC_eq : C_sum = cmpCSum N Δ₀ ρ₀ η)
    {x : Fin k → ℝ} (hx : ∀ r, |x r| ≤ R)
    {y y' : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ)
    (hE_lo_gt : ∀ s ∈ Icc (0 : ℝ) 1, extInterp y y' s (blockLeftIdx ha hN) < E_lo)
    (hE_hi_lt : ∀ s ∈ Icc (0 : ℝ) 1, E_hi < extInterp y y' s (blockRightIdx hN))
    (hE_sep_any : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc E_lo E_hi,
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        min (E - extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN) - E))
    (hrig_any : ∀ z ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          (Δ₀ / 2) < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
        (N : ℝ) ^ (-(95 : ℝ)))
    (hsep_any : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s),
      ∀ j : Fin K, (K : ℝ) / 4 ≤ (j.val : ℝ) → (j.val : ℝ) ≤ 3 * (K : ℝ) / 4 →
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (u j - extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN) - u j))
    (hφ_bd_any : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc E_lo E_hi,
      |farPhiInd ha hN L_0 y y' s E| ≤ B_φ)
    (hφ_bd_loc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc E_lo E_hi,
      |farPhiInd ha hN L_0 y y' s E| ≤ B_loc)
    (hbar_common : ∀ s ∈ Icc (0 : ℝ) 1,
      cmpBarrierProp ha hN Δ₀ B_φ B_int M_φ' y y' (farPhiInd ha hN L_0 y y' s) s) :
    ∃ E₁ : ℝ, |E₁ - E₀| ≤ B_loc ∧
      |(∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
       (∫ u, blockResProd ρ₀ N K k x η M E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
        C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  obtain ⟨Q, badIdx, hQ_pos, hbad_sub, hbad_card, hinvQ_eps, hmesh⟩ :=
    exists_euler_unif_mesh ha hN hL0_pos hE_lo_gt hE_hi_lt hbulk_E hE_le hε_mesh
  have hQ_cast : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  let φ_fn : ℝ → ℝ → ℝ := farPhiInd ha hN L_0 y y'
  let E₁ : ℝ := eulerEnergy φ_fn Q E₀ Q
  have hφ_bd_raw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ),
      |φ_fn s E| ≤ B_φ := fun s hs E hE ↦
    hφ_bd_any s hs E (by rw [hElo_eq, hEhi_eq]; exact hE)
  have hφ_bd_loc_raw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_loc) (E₀ + B_loc),
      |φ_fn s E| ≤ B_loc := fun s hs E hE ↦
    hφ_bd_loc s hs E (by
      rw [hElo_eq, hEhi_eq]
      exact ⟨by linarith [hE.1, hBloc_le], by linarith [hE.2, hBloc_le]⟩)
  have hE₁_bd : |E₁ - E₀| ≤ B_loc := by
    have h1 := eulerEnergy_sub_abs_le φ_fn hQ_pos E₀ hBloc_nn hφ_bd_loc_raw Q le_rfl
    have hQQ : (Q : ℝ) / (Q : ℝ) = 1 := div_self hQ_cast.ne'
    rwa [hQQ, one_mul] at h1
  refine ⟨E₁, hE₁_bd, ?_⟩
  have hZ_any : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (condBlockZ ha hN (extInterp y y' s)).toReal ≤
        wallBlockZ ha hN Δ₀ (extInterp y y' s) ∧
      0 < wallBlockZ ha hN Δ₀ (extInterp y y' s) := fun s hs ↦ by
    have hs_rig := extInterp_mem_extRigidEvent hy hy' hs
    have hs_ch := (extRigidEvent_def N a K τ ▸ hs_rig).1
    obtain ⟨hp, hne⟩ := condBlockZ_pos_and_ne_top ha hN hs_ch
    have hZσ_pos : 0 < (condBlockZ ha hN (extInterp y y' s)).toReal :=
      ENNReal.toReal_pos hp.ne' hne
    have hzb := (wallBlockZ_bounds_of_tail ha hN hΔ_pos hs_ch).1
    have ht := hrig_any _ hs_rig
    have h1 : (1 / 2 : ℝ) ≤ 1 - (goeCondBlockMeasure ha hN (extInterp y y' s)).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by linarith
    have hlo : (1 / 2 : ℝ) * (condBlockZ ha hN (extInterp y y' s)).toReal ≤
        wallBlockZ ha hN Δ₀ (extInterp y y' s) :=
      le_trans (mul_le_mul_of_nonneg_right h1 hZσ_pos.le) hzb
    exact ⟨hlo, lt_of_lt_of_le (by positivity) hlo⟩
  have hΔ_raw_pos : 0 < 10 * bulkRigidityScale N κ' τ := hΔ_eq ▸ hΔ_pos
  have hZ_raw : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (condBlockZ ha hN (extInterp y y' s)).toReal ≤
        wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s) ∧
      0 < wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s) := by
    simpa only [← hΔ_eq] using hZ_any
  have hrig_raw : ∀ z ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN z).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          (10 * bulkRigidityScale N κ' τ) / 2 <
            |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
        (N : ℝ) ^ (-(95 : ℝ)) := by
    simpa only [← hΔ_eq] using hrig_any
  have hbar_raw : ∀ s ∈ Icc (0 : ℝ) 1,
      cmpBarrierProp ha hN (10 * bulkRigidityScale N κ' τ) B_φ B_int M_φ' y y'
        (φ_fn s) s := fun s hs ↦ by
    have hb := hbar_common s hs
    rwa [← hΔ_eq]
  have hstep_bad : ∀ i ∈ Finset.range Q,
      |wallBlockExpect ha hN Δ₀ (extInterp y y' (((i : ℝ) + 1) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ (i + 1))) -
       wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ i))| ≤
        (1 / (Q : ℝ)) *
          ((0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
           4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))) :=
    fun i hi ↦ by
    rw [hP_eq, hC_eq, hΔ_eq]
    convert fixedEnergyCmp_step_bad ha hN hK1 hk hΔ_raw_pos hρ₀ hη hM_pos hx hBφ_nn
      hBint_nn hCw_nn hCw_bd hQ_pos E₀ hy hy' φ_fn hφ_bd_raw hZ_raw hrig_raw
      (fun s hs ↦ by
        rcases hbar_raw s hs with
          ⟨a1, a2, a3, a4, a5, a6, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
        exact ⟨a1, a2, a3, a4, a5, a6, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
      hi using 1
  have hE_lo_raw : ∀ s ∈ Icc (0 : ℝ) 1, extInterp y y' s (blockLeftIdx ha hN) < E₀ - B_φ := by
    simpa only [← hElo_eq] using hE_lo_gt
  have hE_hi_raw : ∀ s ∈ Icc (0 : ℝ) 1, E₀ + B_φ < extInterp y y' s (blockRightIdx hN) := by
    simpa only [← hEhi_eq] using hE_hi_lt
  have hE_sep_raw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ),
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        min (E - extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN) - E) := by
    simpa only [← hElo_eq, ← hEhi_eq] using hE_sep_any
  have hsep_raw : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
      ∀ j : Fin K, (K : ℝ) / 4 ≤ (j.val : ℝ) → (j.val : ℝ) ≤ 3 * (K : ℝ) / 4 →
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (u j - extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN) - u j) := by
    simpa only [← hΔ_eq] using hsep_any
  have hstep_good : ∀ i ∈ Finset.range Q, i ∉ badIdx →
      |wallBlockExpect ha hN Δ₀ (extInterp y y' (((i : ℝ) + 1) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ (i + 1))) -
       wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ i))| ≤
        (1 / (Q : ℝ)) *
          ((M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            ((1 + M_φ' * B_φ) * ε_mesh + B_int) *
              ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
           4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))) :=
    fun i hi hnot ↦ by
    have hmesh' : ∀ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
        ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ),
          |farPhi (extInterp y y' s (blockLeftIdx ha hN) - 2 * L_0)
              (extInterp y y' s (blockRightIdx hN) + 2 * L_0)
              {r | extInterp y y' s r ≤ extInterp y y' s (blockLeftIdx ha hN) - 3 * L_0 ∨
                extInterp y y' s (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' s r}
              y y' (extInterp y y' s) E -
            farPhi (extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockLeftIdx ha hN) - 2 * L_0)
              (extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockRightIdx hN) + 2 * L_0)
              {r | extInterp y y' ((i : ℝ) / (Q : ℝ)) r ≤
                extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockLeftIdx ha hN) - 3 * L_0 ∨
                extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockRightIdx hN) + 3 * L_0 ≤
                extInterp y y' ((i : ℝ) / (Q : ℝ)) r}
              y y' (extInterp y y' ((i : ℝ) / (Q : ℝ))) E| ≤ ε_mesh := by
      simpa only [← hElo_eq, ← hEhi_eq] using hmesh i hi hnot
    rw [hP_eq, hC_eq, hΔ_eq]
    convert fixedEnergyCmp_step_good ha hN hK1 hk hΔ_raw_pos hρ₀ hη hM_pos hL0_pos hx hBφ_nn
      hMφ'_nn hBint_nn hCw_nn hε_mesh.le hCw_bd hQ_pos hinvQ_eps
      E₀ hy hy' hE_lo_raw hE_hi_raw hE_sep_raw hsep_raw
      φ_fn (fun s E ↦ rfl) hφ_bd_raw hZ_raw hrig_raw hbar_raw hi hmesh' using 1
  have hε_eq' := hε_eq
  rw [hDbad_eq, hCstep_eq] at hε_eq'
  exact fixedEnergyCmp_combine ha hN hN2 hQ_pos hτ_le hΔ_pos hρ₀ hη hM_pos hBφ_nn
    hMφ'_nn hBint_nn hCw_nn hK_hi hinvQ_eps h95_half hMk1_bd hMk_bd
    hCphi0_pos hCphi1_pos hCbar_pos hCP_nn hCC_nn hP_nn hC_nn
    hBφ_div hMφ'_le hBint_le hP_bd hC_bd
    hCg1 hCg2 hCtail hCend hCcmp E₀ φ_fn badIdx hbad_card
    (extRigidEvent_def N a K τ ▸ hy).1 (extRigidEvent_def N a K τ ▸ hy').1
    (hrig_any y hy) (hrig_any y' hy') hstep_bad hstep_good hε_eq'

private lemma cmp_constants_mono {C_cnt ρ₀ ρ_lo ρ_hi η R C_phi1 C_bar C_tail C_end : ℝ}
    {k : ℕ} (hCcnt : 0 ≤ C_cnt) (hρ₀ : 0 < ρ₀) (hρlo : 0 < ρ_lo)
    (hρ_lo_le : ρ_lo ≤ ρ₀) (hρ_le_hi : ρ₀ ≤ ρ_hi) (hη : 0 < η) (hR : 0 < R)
    (hCphi1 : 0 ≤ C_phi1) (hCbar : 0 ≤ C_bar) :
    let C_P := 2 * (C_cnt * (ρ₀ / η) + 8 * (η / ρ₀)) +
      (R / ρ₀) * (C_cnt * (ρ₀ ^ 2 / η ^ 2) + 8)
    let C_P_max := 2 * (C_cnt * (ρ_hi / η) + 8 * (η / ρ_lo)) +
      (R / ρ_lo) * (C_cnt * (ρ_hi ^ 2 / η ^ 2) + 8)
    let C_C := C_cnt * (ρ₀ ^ 2 / η ^ 2) + 8
    let C_C_max := C_cnt * (ρ_hi ^ 2 / η ^ 2) + 8
    let C_cmp := C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P +
      C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C + C_tail + C_end + 1
    let C_cmp_max := C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P_max +
      C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C_max + C_tail + C_end + 1
    C_cmp ≤ C_cmp_max := by
  intro C_P C_P_max C_C C_C_max C_cmp C_cmp_max
  have h3 : ρ₀ ^ 2 / η ^ 2 ≤ ρ_hi ^ 2 / η ^ 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ₀.le hρ_le_hi 2) (sq_nonneg η)
  have hCC : C_C ≤ C_C_max := add_le_add_left (mul_le_mul_of_nonneg_left h3 hCcnt) 8
  have hCP : C_P ≤ C_P_max := by
    have h1 : ρ₀ / η ≤ ρ_hi / η := div_le_div_of_nonneg_right hρ_le_hi hη.le
    have h2 : η / ρ₀ ≤ η / ρ_lo := div_le_div_of_nonneg_left hη.le hρlo hρ_lo_le
    have h4 : R / ρ₀ ≤ R / ρ_lo := div_le_div_of_nonneg_left hR.le hρlo hρ_lo_le
    have h5 : 0 ≤ C_C := add_nonneg (mul_nonneg hCcnt (div_nonneg (sq_nonneg ρ₀) (sq_nonneg η)))
      (by norm_num)
    have hP1 : 2 * (C_cnt * (ρ₀ / η) + 8 * (η / ρ₀)) ≤
        2 * (C_cnt * (ρ_hi / η) + 8 * (η / ρ_lo)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h1 hCcnt)
          (mul_le_mul_of_nonneg_left h2 (by norm_num)))
        (by norm_num)
    have hP2 : (R / ρ₀) * C_C ≤ (R / ρ_lo) * C_C_max :=
      mul_le_mul h4 hCC h5 (div_nonneg hR.le hρlo.le)
    exact add_le_add hP1 hP2
  have hg1 : C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P ≤
      C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P_max :=
    mul_le_mul_of_nonneg_left hCP (by positivity)
  have hg2 : C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C ≤
      C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C_max :=
    mul_le_mul_of_nonneg_left hCC (by positivity)
  exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add hg1 hg2) C_tail) C_end) 1

private lemma fixedEnergyCmp_sum_bounds {N : ℕ} {τ C_B ρ₀ η R Δ₀ : ℝ}
    (hN_pos : (0 : ℝ) < N) (hN1R : (1 : ℝ) ≤ N) (hτ_pos : 0 < τ)
    (hCB_pos : 0 < C_B) (hρ₀ : 0 < ρ₀) (hη : 0 < η) (hR : 0 < R)
    (hΔ_eq : Δ₀ = 10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) :
    let C_cnt : ℝ := 3200 * C_B + 5
    let C_P : ℝ := 2 * (C_cnt * (ρ₀ / η) + 8 * (η / ρ₀)) +
      (R / ρ₀) * (C_cnt * (ρ₀ ^ 2 / η ^ 2) + 8)
    let C_C : ℝ := C_cnt * (ρ₀ ^ 2 / η ^ 2) + 8
    let P_sum : ℝ := cmpPSum N Δ₀ ρ₀ η R
    let C_sum : ℝ := cmpCSum N Δ₀ ρ₀ η
    P_sum ≤ C_P * (N : ℝ) ^ (4 * τ) ∧
      C_sum ≤ C_C * (N : ℝ) * (N : ℝ) ^ (4 * τ) ∧ 0 ≤ P_sum ∧ 0 ≤ C_sum := by
  intro C_cnt C_P C_C P_sum C_sum
  have hΔ_nn : 0 ≤ Δ₀ := by rw [hΔ_eq]; positivity
  have h4τ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow hN1R (by positivity)
  have hcnt_bd : 2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1 ≤
      C_cnt * (N : ℝ) ^ (4 * τ) := by
    have h4NΔ : 4 * (N : ℝ) * Δ₀ = 40 * C_B * (N : ℝ) ^ (4 * τ) := by
      rw [hΔ_eq]
      calc 4 * (N : ℝ) * (10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
          = 40 * C_B * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
            rw [Real.rpow_one]; ring
        _ = 40 * C_B * (N : ℝ) ^ (4 * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hceil : ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) * Δ₀ + 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (N : ℝ) * Δ₀ by positivity)
      linarith
    calc 2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1
        ≤ 2 * (4 * (N : ℝ) * Δ₀ + 2) + 1 := by linarith
      _ = 80 * C_B * (N : ℝ) ^ (4 * τ) + 5 := by rw [h4NΔ]; ring
      _ ≤ 3200 * C_B * (N : ℝ) ^ (4 * τ) + 5 * (N : ℝ) ^ (4 * τ) := by
          refine add_le_add ?_ (le_mul_of_one_le_right (by norm_num) h4τ_ge1)
          have h2 : 0 ≤ C_B * (N : ℝ) ^ (4 * τ) := by positivity
          calc (80 : ℝ) * C_B * (N : ℝ) ^ (4 * τ)
              = (80 : ℝ) * (C_B * (N : ℝ) ^ (4 * τ)) := by ring
            _ ≤ (3200 : ℝ) * (C_B * (N : ℝ) ^ (4 * τ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) h2
            _ = 3200 * C_B * (N : ℝ) ^ (4 * τ) := by ring
      _ = C_cnt * (N : ℝ) ^ (4 * τ) := by dsimp only [C_cnt]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h8a : 8 * (η / ρ₀) ≤ 8 * (η / ρ₀) * (N : ℝ) ^ (4 * τ) :=
      le_mul_of_one_le_right (by positivity) h4τ_ge1
    have h8b : (8 : ℝ) ≤ 8 * (N : ℝ) ^ (4 * τ) := by linarith
    have h1 : (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) ≤
        (C_cnt * (N : ℝ) ^ (4 * τ)) * (ρ₀ / η) :=
      mul_le_mul_of_nonneg_right hcnt_bd (by positivity)
    have h2 : (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ ^ 2 / η ^ 2) ≤
        (C_cnt * (N : ℝ) ^ (4 * τ)) * (ρ₀ ^ 2 / η ^ 2) :=
      mul_le_mul_of_nonneg_right hcnt_bd (by positivity)
    have hP1 : 2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) +
          8 * (η / ρ₀)) ≤
        2 * ((C_cnt * (N : ℝ) ^ (4 * τ)) * (ρ₀ / η) + 8 * (η / ρ₀) * (N : ℝ) ^ (4 * τ)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h8a) (by norm_num)
    have hP2 : (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          (ρ₀ ^ 2 / η ^ 2) + 8) ≤
        (R / ρ₀) * ((C_cnt * (N : ℝ) ^ (4 * τ)) * (ρ₀ ^ 2 / η ^ 2) +
          8 * (N : ℝ) ^ (4 * τ)) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 h8b) (by positivity)
    calc P_sum
        ≤ 2 * ((C_cnt * (N : ℝ) ^ (4 * τ)) * (ρ₀ / η) + 8 * (η / ρ₀) * (N : ℝ) ^ (4 * τ)) +
            (R / ρ₀) * ((C_cnt * (N : ℝ) ^ (4 * τ)) * (ρ₀ ^ 2 / η ^ 2) +
              8 * (N : ℝ) ^ (4 * τ)) := by
          dsimp only [P_sum, cmpPSum]; exact add_le_add hP1 hP2
      _ = C_P * (N : ℝ) ^ (4 * τ) := by dsimp only [C_P]; ring
  · have h1 : (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) ≤
        (C_cnt * (N : ℝ) ^ (4 * τ)) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) :=
      mul_le_mul_of_nonneg_right hcnt_bd (by positivity)
    have h2 : 8 * (N : ℝ) ≤ 8 * (N : ℝ) * (N : ℝ) ^ (4 * τ) :=
      le_mul_of_one_le_right (by positivity) h4τ_ge1
    calc C_sum
        ≤ (C_cnt * (N : ℝ) ^ (4 * τ)) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) +
            8 * (N : ℝ) * (N : ℝ) ^ (4 * τ) := by
          dsimp only [C_sum, cmpCSum]; exact add_le_add h1 h2
      _ = C_C * (N : ℝ) * (N : ℝ) ^ (4 * τ) := by dsimp only [C_C]; ring
  · dsimp only [P_sum, cmpPSum]; positivity
  · dsimp only [C_sum, cmpCSum]; positivity

private lemma fixedEnergyCmp_sep_bounds {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (hN1 : 1 ≤ N) (hN_pos : (0 : ℝ) < N)
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (haK_hi_add : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hNκ : 2 ≤ κ' * (N : ℝ))
    {E₀ B_φ : ℝ}
    (hE₀_sep : (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E₀))
    (hbr_le_24 : bulkRigidityScale N κ' τ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hBφ_le_24 : B_φ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc (E₀ - B_φ) (E₀ + B_φ),
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        min (E - extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN) - E) := by
  intro s hs E hE
  have hκ'_pos : 0 < κ' := hκ'.1
  have hys_rig : extInterp y y' s ∈ extRigidEvent N a K τ :=
    extInterp_mem_extRigidEvent hy hy' hs
  have hys_mem := (extRigidEvent_def N a K τ ▸ hys_rig).2
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hL_tol : rigidityTol N τ (blockLeftIdx ha hN).1 ≤ bulkRigidityScale N κ' τ := by
    refine rigidityTol_le_bulkRigidityScale hN1 hκ'_pos ?_ ?_
    · rw [blockLeftIdx_def]
      have ha1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
        rw [Nat.cast_sub ha, Nat.cast_one]; ring
      change κ' / 2 * (N : ℝ) ≤ ((a - 1 : ℕ) : ℝ) + 1
      rw [ha1]
      have h1 : κ' / 2 * (N : ℝ) ≤ κ' * (N : ℝ) - 1 := by linarith [hNκ]
      linarith [ha_lo]
    · rw [blockLeftIdx_def]
      have ha1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
        rw [Nat.cast_sub ha, Nat.cast_one]; ring
      change ((a - 1 : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
      rw [ha1]
      have hκ'_ge : (1 - κ') * (N : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hκ'.1]) hN_pos.le
      linarith [haK_hi_add, hK_nn, hκ'_ge]
  have hR_tol : rigidityTol N τ (blockRightIdx hN).1 ≤ bulkRigidityScale N κ' τ := by
    refine rigidityTol_le_bulkRigidityScale hN1 hκ'_pos ?_ ?_
    · rw [blockRightIdx_def]
      change κ' / 2 * (N : ℝ) ≤ ((a + K : ℕ) : ℝ) + 1
      rw [Nat.cast_add]
      have hκ'_le : κ' / 2 * (N : ℝ) ≤ κ' * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hκ'.1]) hN_pos.le
      linarith [ha_lo, hK_nn, hκ'_le]
    · rw [blockRightIdx_def]
      change ((a + K : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
      have h1 : (1 : ℝ) ≤ κ' / 2 * (N : ℝ) := by linarith [hNκ]
      have h2 : (1 - κ') * (N : ℝ) + κ' / 2 * (N : ℝ) = (1 - κ' / 2) * (N : ℝ) := by ring
      linarith [haK_hi]
  have hL_hi := (abs_le.mp ((hys_mem (blockLeftIdx ha hN)).trans hL_tol)).2
  have hR_lo := (abs_le.mp ((hys_mem (blockRightIdx hN)).trans hR_tol)).1
  have hE0L := (le_min_iff.mp hE₀_sep).1
  have hE0R := (le_min_iff.mp hE₀_sep).2
  have hE_abs : |E - E₀| ≤ B_φ := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hEL : E₀ - E ≤ B_φ := (abs_le.mp hE_abs).1 |> fun h ↦ by linarith
  have hER : E - E₀ ≤ B_φ := (abs_le.mp hE_abs).2
  refine le_min ?_ ?_ <;> linarith

/-- **Master fixed-energy `blockResProd` comparison (`O(N^{-1/35})`)**:
for any two rigid exterior configurations `y, y' ∈ extRigidEvent N a K τ`, there exists an
adjusted energy `E₁` with `|E₁ - E₀| ≤ C_E * N^{-1 + 4τ}` such that
`|𝔼_{σ_y}[blockResProd(E₀)] - 𝔼_{σ_{y'}}[blockResProd(E₁)]| ≤ C_cmp * N^{-1/35}`. -/
private lemma fixed_energy_blockResProd_comparison_uniform_aux {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    {c_E R η : ℝ} (hcE : c_E ∈ Ioo (0 : ℝ) 2) (hR : 0 < R) (hη : 0 < η) :
    ∃ (N₀ : ℕ) (C_E C_cmp : ℝ), 0 < C_E ∧ 0 < C_cmp ∧
      ∀ {E₀ : ℝ}, E₀ ∈ Icc (-2 + c_E) (2 - c_E) →
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) →
        ∀ (M : ℝ), 0 < M → M ≤ (N : ℝ) ^ (5 * τ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
          (∀ (B_loc : ℝ), 0 ≤ B_loc → B_loc ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
            (∀ s ∈ Icc (0 : ℝ) 1,
              ∀ E ∈ Icc (E₀ - C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
                (E₀ + C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)),
                |farPhiInd ha hN ((N : ℝ) ^ (-(24 / 25 : ℝ))) y y' s E| ≤ B_loc) →
            ∃ E₁ : ℝ, |E₁ - E₀| ≤ B_loc ∧
              |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                  M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
               (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                  M E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
                C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ))) ∧
          (∃ E₁ : ℝ, |E₁ - E₀| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ∧
            |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ))) := by
  set ρ_lo : ℝ := Real.sqrt (2 * c_E) / (2 * Real.pi)
  set ρ_hi : ℝ := Real.pi⁻¹
  have hρlo_pos : 0 < ρ_lo :=
    div_pos (Real.sqrt_pos.mpr (by linarith [hcE.1])) (by positivity)
  have hρhi_pos : 0 < ρ_hi := by dsimp only [ρ_hi]; positivity
  have hκ'_pos : 0 < κ' := hκ'.1
  set C_B : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  obtain ⟨C_wall, hCw_pos, hCw_bd⟩ := exists_bound_abs_wallExpDeriv
  obtain ⟨N_bar, C_phi0, C_phi1, C_bar, hCphi0_pos, hCphi1_pos, hCbar_pos, hbar⟩ :=
    tricomi_tuned_barrier_of_extRigid hκ' hτ_pos hτ_le
  obtain ⟨N_sep, hsep⟩ := interior_sep_of_extRigid hκ' hτ_pos hτ_le
  obtain ⟨N_rig, hrig⟩ := uniform_condBlock_rigidity hκ' hτ_pos (hτ_le.trans (by norm_num))
  set C_E : ℝ := C_phi0 * 10 * C_B
  have hCE_pos : 0 < C_E := by positivity
  set C_cnt : ℝ := 3200 * C_B + 5
  set C_P_max : ℝ := 2 * (C_cnt * (ρ_hi / η) + 8 * (η / ρ_lo)) +
    (R / ρ_lo) * (C_cnt * (ρ_hi ^ 2 / η ^ 2) + 8)
  set C_C_max : ℝ := C_cnt * (ρ_hi ^ 2 / η ^ 2) + 8
  set C_good1_max : ℝ := C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P_max
  set C_good2_max : ℝ := C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C_max
  set C_tail : ℝ := 4 * ((4 / 3 : ℝ) ^ k) * C_phi0 * C_wall
  set C_end : ℝ := 8 * ((4 / 3 : ℝ) ^ k)
  set C_cmp_max : ℝ := C_good1_max + C_good2_max + C_tail + C_end + 1
  have hCcmp_max_pos : 0 < C_cmp_max := by positivity
  obtain ⟨N_k, _, hNk⟩ := exists_nat_rpow_neg_le_cmp (C := 2) (α := -(1 : ℝ)) (ε := κ')
    (by norm_num) hκ'_pos
  obtain ⟨N_d, _, hNd⟩ := exists_nat_rpow_neg_le_cmp
    (C := max C_B C_E) (α := -(123 / 500 : ℝ)) (ε := 1 / 24) (by norm_num) (by norm_num)
  have hwin_pos : 0 < (1 / 2 : ℝ) * c_E := mul_pos (by norm_num) hcE.1
  obtain ⟨N_win, _, hNwin⟩ := exists_nat_rpow_neg_le_cmp
    (C := C_E) (α := -(249 / 250 : ℝ)) (ε := (1 / 2) * c_E)
    (by norm_num) hwin_pos
  set N₀ : ℕ := max 2 (max N_bar (max N_sep (max N_rig (max N_k (max N_d N_win)))))
  refine ⟨N₀, C_E, C_cmp_max, hCE_pos, hCcmp_max_pos, ?_⟩
  intro E₀ hE₀_mem N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi hE₀_sep
    M hM_pos hM_le_rpow x hx y y' hy hy'
  have hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith [hE₀_mem.1, hcE.1], by linarith [hE₀_mem.2, hcE.1]⟩
  set ρ₀ : ℝ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  have hρ_lo_le : ρ_lo ≤ ρ₀ := stdSemicircleDensity_ge_of_margin hcE.1.le hE₀_mem
  have hρ_le_hi : ρ₀ ≤ ρ_hi := stdSemicircleDensity_le_inv_pi E₀
  set C_P : ℝ := 2 * (C_cnt * (ρ₀ / η) + 8 * (η / ρ₀)) +
    (R / ρ₀) * (C_cnt * (ρ₀ ^ 2 / η ^ 2) + 8)
  set C_C : ℝ := C_cnt * (ρ₀ ^ 2 / η ^ 2) + 8
  set C_good1 : ℝ := C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P
  set C_good2 : ℝ := C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C
  set C_cmp : ℝ := C_good1 + C_good2 + C_tail + C_end + 1
  have hCcnt_nn : 0 ≤ C_cnt :=
    add_nonneg (mul_nonneg (by norm_num) hCB_pos.le) (by norm_num)
  have hCcmp_le_max : C_cmp ≤ C_cmp_max :=
    cmp_constants_mono (k := k) hCcnt_nn hρ₀ hρlo_pos hρ_lo_le hρ_le_hi hη hR
      hCphi1_pos.le hCbar_pos.le
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_bar : N_bar ≤ N := by omega
  have hN_sep : N_sep ≤ N := by omega
  have hN_rig : N_rig ≤ N := by omega
  have hN_k : N_k ≤ N := by omega
  have hN_d : N_d ≤ N := by omega
  have hN_win : N_win ≤ N := by omega
  have haK_hi_add : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ) := by
    have : ((a + K : ℕ) : ℝ) = (a : ℝ) + (K : ℝ) := Nat.cast_add a K
    linarith
  have hK1 : 1 ≤ K := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_lo
    exact_mod_cast hK_pos
  set Δ₀ : ℝ := 10 * bulkRigidityScale N κ' τ
  set L_0 : ℝ := (N : ℝ) ^ (-(24 / 25 : ℝ))
  have hL0_pos : 0 < L_0 := Real.rpow_pos_of_pos hN_pos _
  have hbr_pos : 0 < bulkRigidityScale N κ' τ := by rw [bulkRigidityScale_def]; positivity
  have hΔ_pos : 0 < Δ₀ := by dsimp only [Δ₀]; positivity
  have hΔ_eq : Δ₀ = 10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [Δ₀, C_B]; rw [bulkRigidityScale_def]; ring
  set B_φ : ℝ := C_phi0 * Δ₀
  have hBφ_eq : B_φ = C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [B_φ, C_E]; rw [hΔ_eq]; ring
  have hBφ_nn : 0 ≤ B_φ := by positivity
  have hNκ : 2 ≤ κ' * (N : ℝ) := by
    have h1 := hNk N hN_k
    rw [Real.rpow_neg_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one] at h2
    exact h2
  have hbr_le_24 : bulkRigidityScale N κ' τ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have h1 := hNd N hN_d
    have hrp : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
        (N : ℝ) ^ (-(123 / 500 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)).trans_eq (Real.rpow_add hN_pos _ _)
    rw [bulkRigidityScale_def]
    have hle : C_B * (N : ℝ) ^ (-(123 / 500 : ℝ)) ≤ 1 / 24 := le_trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)) h1
    calc C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
        ≤ C_B * ((N : ℝ) ^ (-(123 / 500 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrp hCB_pos.le
      _ = (C_B * (N : ℝ) ^ (-(123 / 500 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      _ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hN_pos.le _)
  have hBφ_le_24 : B_φ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have h1 := hNd N hN_d
    have hrp : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
        (N : ℝ) ^ (-(123 / 500 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)).trans_eq (Real.rpow_add hN_pos _ _)
    rw [hBφ_eq]
    have hle : C_E * (N : ℝ) ^ (-(123 / 500 : ℝ)) ≤ 1 / 24 := le_trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)) h1
    calc C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
        ≤ C_E * ((N : ℝ) ^ (-(123 / 500 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrp hCE_pos.le
      _ = (C_E * (N : ℝ) ^ (-(123 / 500 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      _ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hN_pos.le _)
  have hBφ_win : B_φ ≤ (1 / 2 : ℝ) * min (E₀ + 2) (2 - E₀) := by
    have hrp : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(249 / 250 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)
    have hc_le : c_E ≤ min (E₀ + 2) (2 - E₀) :=
      le_min (by linarith [hE₀_mem.1]) (by linarith [hE₀_mem.2])
    rw [hBφ_eq]
    have hle := (mul_le_mul_of_nonneg_left hrp hCE_pos.le).trans (hNwin N hN_win)
    exact hle.trans (mul_le_mul_of_nonneg_left hc_le (by norm_num))
  set E_lo : ℝ := E₀ - B_φ
  set E_hi : ℝ := E₀ + B_φ
  have hE_le : E_lo ≤ E_hi := by dsimp only [E_lo, E_hi]; linarith
  have hbulk_E : E_lo ∈ Ioo (-2 : ℝ) 2 ∧ E_hi ∈ Ioo (-2 : ℝ) 2 := by
    have hm1 := hBφ_win.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    have hm2 := hBφ_win.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    exact ⟨⟨by linarith [hE₀.1], by linarith [hE₀.2]⟩, ⟨by linarith [hE₀.1], by linarith [hE₀.2]⟩⟩
  have hE_sep_any : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc E_lo E_hi,
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        min (E - extInterp y y' s (blockLeftIdx ha hN))
          (extInterp y y' s (blockRightIdx hN) - E) :=
    fixedEnergyCmp_sep_bounds hκ' ha hN hN1 hN_pos ha_lo haK_hi haK_hi_add hNκ
      hE₀_sep hbr_le_24 hBφ_le_24 hy hy'
  have hE_lo_gt : ∀ s ∈ Icc (0 : ℝ) 1, extInterp y y' s (blockLeftIdx ha hN) < E_lo := fun s hs ↦ by
    have h := (le_min_iff.mp (hE_sep_any s hs E_lo ⟨le_rfl, hE_le⟩)).1
    have hp : (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    linarith
  have hE_hi_lt : ∀ s ∈ Icc (0 : ℝ) 1, E_hi < extInterp y y' s (blockRightIdx hN) := fun s hs ↦ by
    have h := (le_min_iff.mp (hE_sep_any s hs E_hi ⟨hE_le, le_rfl⟩)).2
    have hp : (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    linarith
  have h95_half : (N : ℝ) ^ (-(95 : ℝ)) ≤ 1 / 2 := by
    have h1 := (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num : -(95 : ℝ) ≤ -1)).trans_eq
      (Real.rpow_neg_one (N : ℝ))
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    exact h1.trans ((inv_anti₀ (by norm_num) h2).trans (by norm_num))
  have hMk_pow : ∀ m : ℕ, m ≤ k →
      ((4 / 3 : ℝ) * M) ^ m ≤ ((4 / 3 : ℝ) ^ m) * (N : ℝ) ^ (1 / 200 : ℝ) := fun m hm ↦ by
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hM_le_rpow (by norm_num)) m).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast ((N : ℝ) ^ (5 * τ)) m, ← Real.rpow_mul hN_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1R ?_
    have hmR : (m : ℝ) ≤ k := by exact_mod_cast hm
    have : 5 * τ * (m : ℝ) ≤ 5 * τ * k := mul_le_mul_of_nonneg_left hmR (by positivity)
    linarith
  have hMk1_bd := hMk_pow (k - 1) (Nat.sub_le k 1)
  have hMk_bd := hMk_pow k le_rfl
  set P_sum : ℝ := cmpPSum N Δ₀ ρ₀ η R
  set C_sum : ℝ := cmpCSum N Δ₀ ρ₀ η
  obtain ⟨hP_bd, hC_bd, hP_nn, hC_nn⟩ :=
    fixedEnergyCmp_sum_bounds hN_pos hN1R hτ_pos hCB_pos hρ₀ hη hR hΔ_eq
  set M_φ' : ℝ := C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ))
  set B_int : ℝ := C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) / (N : ℝ)
  have hMφ'_nn : 0 ≤ M_φ' := mul_nonneg hCphi1_pos.le (Real.rpow_nonneg hN_pos.le _)
  have hBint_nn : 0 ≤ B_int :=
    div_nonneg (mul_nonneg hCbar_pos.le (Real.rpow_nonneg hN_pos.le _)) hN_pos.le
  set D_bad : ℝ :=
    (0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
      (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
    4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
  have h43M_nn : 0 ≤ (4 / 3 : ℝ) * M := mul_nonneg (by norm_num) hM_pos.le
  have hDbad_nn : 0 ≤ D_bad := by
    dsimp only [D_bad]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · simp only [zero_mul, le_refl]
    · exact mul_nonneg (add_nonneg (mul_nonneg zero_le_two hBφ_nn) hBint_nn)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg h43M_nn _)) hC_nn)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (pow_nonneg h43M_nn _)) (Nat.cast_nonneg K))
        (div_nonneg hBφ_nn hΔ_pos.le)) hCw_pos.le) (Real.rpow_nonneg hN_pos.le _)
  set C_step_fac : ℝ :=
    (1 + M_φ' * B_φ) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)
  have hCstep_nn : 0 ≤ C_step_fac :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hMφ'_nn hBφ_nn))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg h43M_nn _)) hC_nn)
  set ε_mesh : ℝ :=
    (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) / (4 * (N : ℝ) * D_bad + C_step_fac + 1)
  have hε_mesh : 0 < ε_mesh :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _))
      (add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN_pos.le) hDbad_nn) hCstep_nn)
        zero_lt_one)
  have hCP_nn : 0 ≤ C_P :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg hCcnt_nn (div_nonneg hρ₀.le hη.le))
      (mul_nonneg (by norm_num) (div_nonneg hη.le hρ₀.le))))
      (mul_nonneg (div_nonneg hR.le hρ₀.le) (add_nonneg
        (mul_nonneg hCcnt_nn (div_nonneg (sq_nonneg ρ₀) (sq_nonneg η))) (by norm_num)))
  have hCC_nn : 0 ≤ C_C :=
    add_nonneg (mul_nonneg hCcnt_nn (div_nonneg (sq_nonneg ρ₀) (sq_nonneg η))) (by norm_num)
  have hφ_Bphi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc E_lo E_hi,
      |farPhiInd ha hN L_0 y y' s E| ≤ B_φ := fun s hs E hE ↦ by
    have hbt := hbar N a K ha hN hN_bar ha_lo haK_hi hK_lo hK_hi hy hy' hs
    dsimp only at hbt
    rcases hbt with ⟨_, _, _, _, _, _, _, _, _, hbd_all, _, _⟩
    exact (hbd_all E ⟨by linarith [hE_lo_gt s hs, hE.1, hL0_pos],
      by linarith [hE_hi_lt s hs, hE.2, hL0_pos]⟩).1
  have hrun : ∀ (B_loc : ℝ), 0 ≤ B_loc → B_loc ≤ B_φ →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ E ∈ Icc E_lo E_hi, |farPhiInd ha hN L_0 y y' s E| ≤ B_loc) →
      ∃ E₁ : ℝ, |E₁ - E₀| ≤ B_loc ∧
        |(∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
         (∫ u, blockResProd ρ₀ N K k x η M E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
          C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
    fun B_loc hBloc_nn hBloc_le hφ_bd_loc ↦
    fixedEnergyCmp_euler_core (_C_B := C_B) (_C_cnt := C_cnt)
      hτ_le ha hN hN2 hN1 hN_pos hN1R hK1 hk hK_hi
      hρ₀ hη hM_pos hCw_pos.le hCw_bd hCphi0_pos hCphi1_pos hCbar_pos hL0_pos hΔ_pos
      hBφ_nn hBloc_nn hBloc_le hMφ'_nn hBint_nn hCP_nn hCC_nn hP_nn hC_nn
      hε_mesh hE_le hbulk_E h95_half hMk1_bd hMk_bd hP_bd hC_bd
      hBφ_eq (mul_div_cancel_right₀ C_phi0 hΔ_pos.ne')
      le_rfl le_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx hy hy'
      hE_lo_gt hE_hi_lt hE_sep_any
      (fun z hz ↦ by
        have hz_ch := (extRigidEvent_def N a K τ ▸ hz).1
        have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hz_ch
        refine le_trans (measureReal_mono fun u hu ↦ ?_)
          (hrig N a K ha hN hN_rig ha_lo haK_hi_add hK_hi z hz)
        rcases hu with ⟨j, hj⟩; exact ⟨j, by linarith⟩)
      (fun s hs u hu j hj_lo hj_hi ↦
        hsep N a K ha hN hN_sep ha_lo haK_hi hK_lo
          (extInterp_mem_extRigidEvent hy hy' hs) hu hj_lo hj_hi)
      hφ_Bphi hφ_bd_loc
      (fun s hs ↦ fixedEnergyCmp_barrier_common ha hN hN_pos ha_lo haK_hi hK_lo hK_hi
        hbar hN_bar hsep hN_sep hy hy' hs)
  refine ⟨fun B_loc hBloc_nn hBloc_le hφ_loc ↦ ?_, ?_⟩
  · obtain ⟨E₁, hE1_bd, hdiff_le⟩ := hrun B_loc hBloc_nn (hBφ_eq ▸ hBloc_le) fun s hs E hE ↦
      hφ_loc s hs E (by dsimp only [E_lo, E_hi] at hE; rwa [← hBφ_eq])
    refine ⟨E₁, hE1_bd, hdiff_le.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hCcmp_le_max (Real.rpow_nonneg hN_pos.le _)
  · obtain ⟨E₁, hE1_bd, hdiff_le⟩ := hrun B_φ hBφ_nn le_rfl hφ_Bphi
    refine ⟨E₁, (hBφ_eq ▸ hE1_bd), hdiff_le.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hCcmp_le_max (Real.rpow_nonneg hN_pos.le _)

private lemma fixed_energy_blockResProd_comparison_aux {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    {E₀ R η : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η) :
    ∃ (N₀ : ℕ) (C_E C_cmp : ℝ), 0 < C_E ∧ 0 < C_cmp ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) →
        ∀ (M : ℝ), 0 < M → M ≤ (N : ℝ) ^ (5 * τ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
          (∀ (B_loc : ℝ), 0 ≤ B_loc → B_loc ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
            (∀ s ∈ Icc (0 : ℝ) 1,
              ∀ E ∈ Icc (E₀ - C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
                (E₀ + C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)),
                |farPhiInd ha hN ((N : ℝ) ^ (-(24 / 25 : ℝ))) y y' s E| ≤ B_loc) →
            ∃ E₁ : ℝ, |E₁ - E₀| ≤ B_loc ∧
              |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                  M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
               (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                  M E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
                C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ))) ∧
          (∃ E₁ : ℝ, |E₁ - E₀| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ∧
            |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ))) := by
  let c_E : ℝ := min (2 + E₀) (2 - E₀) / 2
  have hcE_mem : c_E ∈ Ioo (0 : ℝ) 2 := by
    have h1 : 0 < 2 + E₀ := by linarith [hE₀.1]
    have h2 : 0 < 2 - E₀ := by linarith [hE₀.2]
    refine ⟨by positivity, ?_⟩
    have hmin_le : min (2 + E₀) (2 - E₀) ≤ 2 := by
      linarith [min_le_left (2 + E₀) (2 - E₀), min_le_right (2 + E₀) (2 - E₀)]
    dsimp only [c_E]; linarith
  have hE₀_mem : E₀ ∈ Icc (-2 + c_E) (2 - c_E) := by
    have hmin_nn : 0 ≤ min (2 + E₀) (2 - E₀) := le_min (by linarith [hE₀.1]) (by linarith [hE₀.2])
    have hcE_le_min : c_E ≤ min (2 + E₀) (2 - E₀) := half_le_self hmin_nn
    have h1 : c_E ≤ 2 + E₀ := hcE_le_min.trans (min_le_left _ _)
    have h2 : c_E ≤ 2 - E₀ := hcE_le_min.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N₀, C_E, C_cmp, hCE, hCc, hmain⟩ :=
    fixed_energy_blockResProd_comparison_uniform_aux hκ' hτ_pos hτ_le hk hkτ hcE_mem hR hη
  exact ⟨N₀, C_E, C_cmp, hCE, hCc, fun N a K ha hN ↦ hmain hE₀_mem N a K ha hN⟩

/-- **Master fixed-energy `blockResProd` comparison (`O(N^{-1/35})`)**:
for any two rigid exterior configurations `y, y' ∈ extRigidEvent N a K τ`, there exists an
adjusted energy `E₁` with `|E₁ - E₀| ≤ C_E * N^{-1 + 4τ}` such that
`|𝔼_{σ_y}[blockResProd(E₀)] - 𝔼_{σ_{y'}}[blockResProd(E₁)]| ≤ C_cmp * N^{-1/35}`. -/
theorem fixed_energy_blockResProd_comparison {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    {E₀ R η : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η) :
    ∃ (N₀ : ℕ) (C_E C_cmp : ℝ), 0 < C_E ∧ 0 < C_cmp ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N), N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
          ∃ E₁ : ℝ, |E₁ - E₀| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ∧
            |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                ((N : ℝ) ^ (5 * τ)) E₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                ((N : ℝ) ^ (5 * τ)) E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  obtain ⟨N₀, C_E, C_cmp, hCE, hCc, hmain⟩ :=
    fixed_energy_blockResProd_comparison_aux hκ' hτ_pos hτ_le hk hkτ hE₀ hR hη
  refine ⟨max N₀ 1, C_E, C_cmp, hCE, hCc, fun N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi hsep x hx
      {y y'} hy hy' ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN_ge
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  exact (hmain N a K ha hN (le_trans (le_max_left N₀ 1) hN_ge) ha_lo haK_hi hK_lo hK_hi hsep
    ((N : ℝ) ^ (5 * τ)) (Real.rpow_pos_of_pos hN_pos _) le_rfl x hx hy hy').2

/-- **Fixed-cap variant of `fixed_energy_blockResProd_comparison`** for an arbitrary fixed
truncation threshold `0 < M₀`. -/
theorem fixed_energy_blockResProd_comparison_of_cap {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    {E₀ R η M₀ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η) (hM₀ : 0 < M₀) :
    ∃ (N₀ : ℕ) (C_E C_cmp : ℝ), 0 < C_E ∧ 0 < C_cmp ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N), N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
          ∃ E₁ : ℝ, |E₁ - E₀| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ∧
            |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M₀ E₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M₀ E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  obtain ⟨N₀, C_E, C_cmp, hCE, hCc, hmain⟩ :=
    fixed_energy_blockResProd_comparison_aux hκ' hτ_pos hτ_le hk hkτ hE₀ hR hη
  obtain ⟨N_M, hNM⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 5 * τ) (by positivity) M₀
  refine ⟨max N₀ N_M, C_E, C_cmp, hCE, hCc, fun N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi hsep
      x hx {y y'} hy hy' ↦ ?_⟩
  exact (hmain N a K ha hN (le_trans (le_max_left N₀ N_M) hN_ge) ha_lo haK_hi hK_lo hK_hi hsep
    M₀ hM₀ (hNM N (le_trans (le_max_right N₀ N_M) hN_ge)) x hx hy hy').2

/-- **Localized fixed-cap comparison** with an explicit sharper bound `B_loc` on the
windowed far-field Tricomi drift `farPhiInd`. -/
theorem fixed_energy_blockResProd_comparison_of_cap_loc {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    {E₀ R η M₀ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η) (hM₀ : 0 < M₀) :
    ∃ (N₀ : ℕ) (C_E C_cmp : ℝ), 0 < C_E ∧ 0 < C_cmp ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N), N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
        ∀ (B_loc : ℝ), 0 ≤ B_loc → B_loc ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
          (∀ s ∈ Icc (0 : ℝ) 1,
            ∀ E ∈ Icc (E₀ - C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
              (E₀ + C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)),
              |farPhiInd ha hN ((N : ℝ) ^ (-(24 / 25 : ℝ))) y y' s E| ≤ B_loc) →
          ∃ E₁ : ℝ, |E₁ - E₀| ≤ B_loc ∧
            |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M₀ E₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M₀ E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  obtain ⟨N₀, C_E, C_cmp, hCE, hCc, hmain⟩ :=
    fixed_energy_blockResProd_comparison_aux hκ' hτ_pos hτ_le hk hkτ hE₀ hR hη
  obtain ⟨N_M, hNM⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 5 * τ) (by positivity) M₀
  refine ⟨max N₀ N_M, C_E, C_cmp, hCE, hCc, fun N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi hsep
      x hx {y y'} hy hy' B_loc hBloc_nn hBloc_le hφ_loc ↦ ?_⟩
  exact (hmain N a K ha hN (le_trans (le_max_left N₀ N_M) hN_ge) ha_lo haK_hi hK_lo hK_hi hsep
    M₀ hM₀ (hNM N (le_trans (le_max_right N₀ N_M) hN_ge)) x hx hy hy').1
    B_loc hBloc_nn hBloc_le hφ_loc

/-- **Uniform localized fixed-cap comparison** for `E₀ ∈ [-2 + c_E, 2 - c_E]`. -/
theorem fixed_energy_blockResProd_comparison_of_cap_loc_uniform {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    {c_E R η M₀ : ℝ} (hcE : c_E ∈ Ioo (0 : ℝ) 2) (hR : 0 < R) (hη : 0 < η) (hM₀ : 0 < M₀) :
    ∃ (N₀ : ℕ) (C_E C_cmp : ℝ), 0 < C_E ∧ 0 < C_cmp ∧
      ∀ {E₀ : ℝ}, E₀ ∈ Icc (-2 + c_E) (2 - c_E) →
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N), N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
        ∀ (B_loc : ℝ), 0 ≤ B_loc → B_loc ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
          (∀ s ∈ Icc (0 : ℝ) 1,
            ∀ E ∈ Icc (E₀ - C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
              (E₀ + C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)),
              |farPhiInd ha hN ((N : ℝ) ^ (-(24 / 25 : ℝ))) y y' s E| ≤ B_loc) →
          ∃ E₁ : ℝ, |E₁ - E₀| ≤ B_loc ∧
            |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M₀ E₀ u ∂(goeCondBlockMeasure ha hN y)) -
             (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η
                M₀ E₁ u ∂(goeCondBlockMeasure ha hN y'))| ≤
              C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  obtain ⟨N₀, C_E, C_cmp, hCE, hCc, hmain⟩ :=
    fixed_energy_blockResProd_comparison_uniform_aux hκ' hτ_pos hτ_le hk hkτ hcE hR hη
  obtain ⟨N_M, hNM⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 5 * τ) (by positivity) M₀
  refine ⟨max N₀ N_M, C_E, C_cmp, hCE, hCc, fun {E₀} hE₀_mem N a K ha hN hN_ge ha_lo haK_hi
      hK_lo hK_hi hsep x hx {y y'} hy hy' B_loc hBloc_nn hBloc_le hφ_loc ↦ ?_⟩
  exact (hmain hE₀_mem N a K ha hN (le_trans (le_max_left N₀ N_M) hN_ge) ha_lo haK_hi
    hK_lo hK_hi hsep M₀ hM₀ (hNM N (le_trans (le_max_right N₀ N_M) hN_ge))
    x hx hy hy').1 B_loc hBloc_nn hBloc_le hφ_loc

end ProbabilityTheory
