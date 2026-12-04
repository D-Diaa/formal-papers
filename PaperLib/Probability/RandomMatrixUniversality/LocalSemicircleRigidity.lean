module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.EdgeWindowAsymptotics
public import PaperLib.Probability.RandomMatrixUniversality.TruncWignerInterp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Edge Eigenvalue Rigidity for Interpolated and Truncated Wigner Matrices

Under standard Lean axioms, high-probability upper-edge eigenvalue rigidity
`λ₁ ≤ rigidityCutoff N = 2 + (1 / 2) * N^(-2/3 + 1/200)` for interpolated complex Hermitian
Wigner--GUE matrices `interpWignerGue A θ`, with immediate marginal projections to the normalized
truncated Wigner ensemble (`θ = 0`) and complex GUE (`θ = π / 2`).

## Main theorems
* `ProbabilityTheory.prob_interpWignerGue_eigenvalues₀_zero_gt_le`
* `ProbabilityTheory.prob_truncWigner_eigenvalues₀_zero_gt_le`
* `ProbabilityTheory.prob_gue_eigenvalues₀_zero_gt_le_of_trunc`
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory PaperLib.Probability Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

section Helpers

private lemma interpWignerGue_eq_real_smul {Ω : Type*} {N : ℕ}
    (A : Ω → Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) :
    interpWignerGue A θ p =
      Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2 := by
  ext i j
  simp [interpWignerGue_def, Complex.real_smul]

private lemma eigenvalues₀_congr_matrix {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (i : Fin (Fintype.card (Fin N))) :
    hX.eigenvalues₀ i = hY.eigenvalues₀ i := by
  subst hXY; rfl

private lemma exists_nat_mul_exp_neg_le (C D : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * Real.exp (-(N : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D) := by
  let m : ℕ := Nat.ceil (max 0 D) + 1
  obtain ⟨N₁, hN₁, h1⟩ :=
    exists_nat_mul_rpow_le (2 * C * (m.factorial : ℝ)) (-(m : ℝ)) (-D) (by
      have hceil : max 0 D ≤ (Nat.ceil (max 0 D) : ℝ) := Nat.le_ceil (max 0 D)
      have hm : (m : ℝ) = (Nat.ceil (max 0 D) : ℝ) + 1 := by dsimp only [m]; push_cast; ring
      have hD : D ≤ max 0 D := le_max_right 0 D
      linarith)
  refine ⟨N₁, hN₁, fun N hN ↦ ?_⟩
  have h1N : 1 ≤ N := hN₁.trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1N
  have hpow_le : (N : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (N : ℝ) :=
    Real.pow_div_factorial_le_exp (N : ℝ) hNpos.le m
  have hexp_le : Real.exp (-(N : ℝ)) ≤ (m.factorial : ℝ) * (N : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg hNpos.le, Real.rpow_natCast]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hNpos m
    have hinv := inv_anti₀ (div_pos hpow_pos hfac_pos) hpow_le
    rw [inv_div] at hinv
    exact hinv.trans_eq (div_eq_mul_inv _ _)
  have hbd := h1 N hN
  calc C * Real.exp (-(N : ℝ))
      ≤ C * ((m.factorial : ℝ) * (N : ℝ) ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le hC
    _ = (1 / 2 : ℝ) * (2 * C * (m.factorial : ℝ) * (N : ℝ) ^ (-(m : ℝ))) := by ring
    _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_left hbd (by norm_num)

end Helpers

/-- **Upper-edge eigenvalue rigidity for interpolated Wigner--GUE matrices**:
for any `c₂ ≥ 0`, uniform moment sequence `μ ≥ 0`, and decay exponent `D : ℝ`, there exists
`N₀ ≥ 1` (depending only on `c₂, μ, D`) such that for all `N ≥ N₀`, every normalized truncated
Wigner matrix `A` at scale `τ = 1 / 200` with `√N`-scaled coordinate moments bounded by `μ`, and
every interpolation angle `θ : ℝ`, the largest eigenvalue of `interpWignerGue A θ` exceeds
`rigidityCutoff N = 2 + (1 / 2) * N^(-2/3 + 1/200)` with probability at most `N^(-D)`. -/
theorem prob_interpWignerGue_eigenvalues₀_zero_gt_le
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) (D : ℝ) :
    ∃ N₀ : ℕ, ∃ (_hN₀ : 1 ≤ N₀), ∀ N : ℕ, ∀ (_hN : N₀ ≤ N),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A : Ω → Matrix (Fin N) (Fin N) ℂ}
        (hA : IsNormalizedTruncWigner A P c₂ (1 / 200)),
        (∀ r q, ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ r ∂P ≤ μ r) →
        ∀ θ : ℝ,
          (P.prod (gaussianMatrixMeasure N)).real
            {p | rigidityCutoff N <
              (isHermitian_interpWignerGue hA.isHermitian θ p).eigenvalues₀
                ⟨0, by simp; omega⟩} ≤ (N : ℝ) ^ (-D) := by
  set D' : ℝ := max 0 D
  obtain ⟨N_net, hNnet1, hnet_cov⟩ := rigidityNet_cover
  obtain ⟨N_sh, hNsh1, hsharp⟩ :=
    prob_local_semicircle_sharp_avg_le hc₂ hμ (ε := 1 / 10000) (by norm_num) (D' + 2)
  obtain ⟨N_R, _, hN_R⟩ :=
    exists_nat_mul_rpow_le 2 (-(1 / 2 : ℝ) + 1 / 200) (-(1 : ℝ) / 4) (by norm_num)
  obtain ⟨N_exp, _, hN_exp⟩ := exists_nat_mul_exp_neg_le 32 D' (by norm_num)
  obtain ⟨N_sum, _, hN_sum⟩ :=
    exists_nat_mul_rpow_le 602 (1 - (D' + 2)) (-D') (by linarith)
  let N₀ : ℕ := max (max N_net N_sh) (max N_R (max N_exp N_sum))
  refine ⟨N₀, by omega, fun N hN Ω _ P _ A hA hAmom θ ↦ ?_⟩
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  let P_prod := P.prod (gaussianMatrixMeasure N)
  set η : ℝ := rigidityEta N
  have hη_pos : 0 < η := rigidityEta_pos h1
  have hη_lb : (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ η := (rigidityEta_def N).symm.le
  set M_cnt : ℕ := rigidityNetCount N
  set γ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 1000)
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hNpos _
  have hγ1 : γ ≤ 1 := by
    calc γ = (N : ℝ) ^ (-(1 : ℝ) / 1000) := rfl
      _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  obtain ⟨_, hcov_hi, hM_le, hEj_mem, hpt⟩ := hnet_cov N (by omega)
  have hdata := hA.isInterpolatedWigner h1 hμ hAmom θ
  have hR_le : 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) :=
    hN_R N (by omega)
  let M_fn : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun p ↦ Real.cos θ • A p.1 + Real.sin θ • gaussianEnsemble 2 N p.2
  have hM_eq (p : Ω × (Fin N × Fin N → ℝ)) : interpWignerGue A θ p = M_fn p :=
    interpWignerGue_eq_real_smul A θ p
  let E_pt : Fin (M_cnt + 1) → ℝ := fun j ↦ rigidityCutoff N + (2 * (j : ℝ) + 1) * η
  let z_pt : Fin (M_cnt + 1) → ℂ := fun j ↦ (E_pt j : ℂ) + Complex.I * (η : ℂ)
  let β_pt : Fin (M_cnt + 1) → ℝ := fun j ↦ ‖semicircleStabilityDenom 0 1 (z_pt j)‖
  let S_norm : Set (Ω × (Fin N × Fin N → ℝ)) :=
    {p | 300 * (N : ℝ) ^ (1 / 200 : ℝ) < ‖interpWignerGue A θ p‖}
  let S_net : Fin (M_cnt + 1) → Set (Ω × (Fin N × Fin N → ℝ)) := fun j ↦
    {p | ¬ (M_fn p ∈ bootstrapGoodSet N (E_pt j) η ∧
      ‖normTrace (M_fn p) (z_pt j) - resolventTransform (semicircleReal 0 1) (z_pt j)‖ ≤
        2 * (N : ℝ) ^ (1 / 10000 : ℝ) *
          ((1500 * Real.sqrt (Real.sqrt γ) + 2500 * ((‖z_pt j‖ + 7) * η / β_pt j)) /
            ((N : ℝ) * η)))}
  have hsub : {p | rigidityCutoff N <
        (isHermitian_interpWignerGue hA.isHermitian θ p).eigenvalues₀ ⟨0, by simp; omega⟩} ⊆
      S_norm ∪ ⋃ j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), S_net j := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists, S_norm, S_net,
      Set.mem_ofPred_eq, not_lt, not_not, forall_const] at hnot
    obtain ⟨hnorm_le, hnet_ok⟩ := hnot
    have hlam_le : (isHermitian_interpWignerGue hA.isHermitian θ p).eigenvalues₀
        ⟨0, by simp; omega⟩ ≤ rigidityCutoff N := by
      refine eigenvalues₀_zero_le_of_net_im_normTrace_lt h1
        (isHermitian_interpWignerGue hA.isHermitian θ p) hη_pos hcov_hi hnorm_le fun j ↦ ?_
      dsimp only
      obtain ⟨_, _, _, _, him_sc, _, _, _, h16⟩ := hpt (E_pt j) (hEj_mem j)
      have hz_pos : 0 < (z_pt j).im := by simp [z_pt, hη_pos]
      have hβ_pos : 0 < β_pt j := norm_semicircleStabilityDenom_pos hz_pos
      have hB_ge1 : 1 ≤ max 1 (β_pt j) := le_max_left 1 (β_pt j)
      have hz_le_11B : ‖z_pt j‖ + 7 ≤ 11 * max 1 (β_pt j) := by
        have h4 := norm_le_four_mul_max_one_stabilityDenom hz_pos
        linarith
      have hdiff_le :
          ‖normTrace (M_fn p) (z_pt j) - resolventTransform (semicircleReal 0 1) (z_pt j)‖ ≤
            (1 / 8 : ℝ) * ((N : ℝ) * η)⁻¹ := by
        have hok := (hnet_ok j).2
        have hnum_le :
            1500 * Real.sqrt (Real.sqrt γ) + 2500 * ((‖z_pt j‖ + 7) * η / β_pt j) ≤
              1500 * Real.sqrt (Real.sqrt γ) +
                2500 * ((11 * max 1 (β_pt j)) * η / β_pt j) := by
          gcongr
        have hprod_le :
            (N : ℝ) ^ (1 / 10000 : ℝ) *
                (1500 * Real.sqrt (Real.sqrt γ) + 2500 * ((‖z_pt j‖ + 7) * η / β_pt j)) ≤
              1 / 16 :=
          (mul_le_mul_of_nonneg_left hnum_le (Real.rpow_nonneg hNpos.le _)).trans h16
        calc ‖normTrace (M_fn p) (z_pt j) - resolventTransform (semicircleReal 0 1) (z_pt j)‖
            ≤ 2 * (N : ℝ) ^ (1 / 10000 : ℝ) *
                ((1500 * Real.sqrt (Real.sqrt γ) + 2500 * ((‖z_pt j‖ + 7) * η / β_pt j)) /
                  ((N : ℝ) * η)) := hok
          _ = 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
                (1500 * Real.sqrt (Real.sqrt γ) + 2500 * ((‖z_pt j‖ + 7) * η / β_pt j))) *
                ((N : ℝ) * η)⁻¹ := by rw [div_eq_mul_inv]; ring
          _ ≤ 2 * (1 / 16 : ℝ) * ((N : ℝ) * η)⁻¹ := by gcongr
          _ = (1 / 8 : ℝ) * ((N : ℝ) * η)⁻¹ := by ring
      have him_sub :
          (normTrace (M_fn p) (z_pt j)).im -
              (resolventTransform (semicircleReal 0 1) (z_pt j)).im ≤
            ‖normTrace (M_fn p) (z_pt j) - resolventTransform (semicircleReal 0 1) (z_pt j)‖ := by
        have h := (le_abs_self (normTrace (M_fn p) (z_pt j) -
          resolventTransform (semicircleReal 0 1) (z_pt j)).im).trans (Complex.abs_im_le_norm _)
        rwa [Complex.sub_im] at h
      have hnt_eq : (((N : ℂ)⁻¹) * (interpWignerGue A θ p - (z_pt j) • 1)⁻¹.trace).im =
          (normTrace (M_fn p) (z_pt j)).im := by rw [hM_eq p, normTrace_def]
      have hinv_pos : 0 < ((N : ℝ) * η)⁻¹ := inv_pos.mpr (mul_pos hNpos hη_pos)
      have hhalf_eq : (2 * (N : ℝ) * η)⁻¹ = (1 / 2 : ℝ) * ((N : ℝ) * η)⁻¹ := by
        rw [mul_assoc, mul_inv]; ring
      change (((N : ℂ)⁻¹) * (interpWignerGue A θ p - (z_pt j) • 1)⁻¹.trace).im <
        (2 * (N : ℝ) * η)⁻¹
      rw [hnt_eq, hhalf_eq]
      linarith
    exact (not_lt_of_ge hlam_le) hp
  have hnorm_prob : P_prod.real S_norm ≤ 32 * Real.exp (-(N : ℝ)) :=
    hA.measureReal_interpWignerGue_l2_opNorm_gt_le h1 (by norm_num : (0 : ℝ) < 1 / 200) θ
  have hnet_prob (j : Fin (M_cnt + 1)) : P_prod.real (S_net j) ≤ (N : ℝ) ^ (-(D' + 2)) := by
    obtain ⟨hE1, hE_ub, hη_ub, hNηβ, _, hηγ, hIγ, _, _⟩ := hpt (E_pt j) (hEj_mem j)
    have hdiag_le : diagImEnv N (E_pt j) η ≤ 2 * γ * β_pt j := by
      rw [diagImEnv_def]; exact hIγ
    exact hsharp N (by omega) hdata hR_le hE1 hE_ub hη_lb hη_ub hNηβ hγ0 hγ1 hdiag_le hηγ
  have hunion : P_prod.real {p | rigidityCutoff N <
        (isHermitian_interpWignerGue hA.isHermitian θ p).eigenvalues₀ ⟨0, by simp; omega⟩} ≤
      P_prod.real S_norm +
        ∑ j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), P_prod.real (S_net j) := by
    have h1u := measureReal_mono (μ := P_prod) hsub
    have h2u := measureReal_union_le (μ := P_prod) S_norm
      (⋃ j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), S_net j)
    have h3u := measureReal_biUnion_finset_le (P := P_prod)
      (Finset.univ : Finset (Fin (M_cnt + 1))) S_net
    linarith
  have hsum_net :
      ∑ j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), P_prod.real (S_net j) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := by
    have hcard : ((M_cnt + 1 : ℕ) : ℝ) ≤ 301 * (N : ℝ) := by
      have h301 : M_cnt + 1 ≤ 301 * N := by omega
      exact_mod_cast h301
    have h602 := hN_sum N (by omega)
    calc ∑ j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), P_prod.real (S_net j)
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), (N : ℝ) ^ (-(D' + 2)) :=
          Finset.sum_le_sum fun j _ ↦ hnet_prob j
      _ = ((M_cnt + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(D' + 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (301 * (N : ℝ)) * (N : ℝ) ^ (-(D' + 2)) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hNpos.le _)
      _ = (1 / 2 : ℝ) * (602 * (N : ℝ) ^ (1 - (D' + 2))) := by
          rw [show (1 - (D' + 2) : ℝ) = (1 : ℝ) + -(D' + 2) by ring, Real.rpow_add hNpos,
            Real.rpow_one]
          ring
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := mul_le_mul_of_nonneg_left h602 (by norm_num)
  have hexp_bd : 32 * Real.exp (-(N : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') := hN_exp N (by omega)
  have hD_le : (N : ℝ) ^ (-D') ≤ (N : ℝ) ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (le_max_right 0 D))
  calc (P.prod (gaussianMatrixMeasure N)).real {p | rigidityCutoff N <
          (isHermitian_interpWignerGue hA.isHermitian θ p).eigenvalues₀ ⟨0, by simp; omega⟩}
      ≤ P_prod.real S_norm +
          ∑ j ∈ (Finset.univ : Finset (Fin (M_cnt + 1))), P_prod.real (S_net j) := hunion
    _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D') + (1 / 2 : ℝ) * (N : ℝ) ^ (-D') :=
        add_le_add (hnorm_prob.trans hexp_bd) hsum_net
    _ = (N : ℝ) ^ (-D') := by ring
    _ ≤ (N : ℝ) ^ (-D) := hD_le

/-- **Upper-edge eigenvalue rigidity for normalized truncated Wigner matrices (`θ = 0`)**. -/
theorem prob_truncWigner_eigenvalues₀_zero_gt_le
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) (D : ℝ) :
    ∃ N₀ : ℕ, ∃ (_hN₀ : 1 ≤ N₀), ∀ N : ℕ, ∀ (_hN : N₀ ≤ N),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A : Ω → Matrix (Fin N) (Fin N) ℂ}
        (hA : IsNormalizedTruncWigner A P c₂ (1 / 200)),
        (∀ r q, ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ r ∂P ≤ μ r) →
        P.real {ω | rigidityCutoff N <
          (hA.isHermitian ω).eigenvalues₀ ⟨0, by simp; omega⟩} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hmain⟩ := prob_interpWignerGue_eigenvalues₀_zero_gt_le hc₂ hμ D
  refine ⟨N₀, hN₀, fun N hN Ω _ P _ A hA hAmom ↦ ?_⟩
  let S : Set Ω := {ω | rigidityCutoff N < (hA.isHermitian ω).eigenvalues₀ ⟨0, by simp; omega⟩}
  have hprod_eq : S ×ˢ (Set.univ : Set (Fin N × Fin N → ℝ)) =
      {p | rigidityCutoff N <
        (isHermitian_interpWignerGue hA.isHermitian 0 p).eigenvalues₀ ⟨0, by simp; omega⟩} := by
    ext p
    simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, S]
    rw [eigenvalues₀_congr_matrix (interpWignerGue_zero A p)
      (isHermitian_interpWignerGue hA.isHermitian 0 p) (hA.isHermitian p.1)]
  have hmeas_eq : P.real S = (P.prod (gaussianMatrixMeasure N)).real
      (S ×ˢ (Set.univ : Set (Fin N × Fin N → ℝ))) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      measure_univ, ENNReal.toReal_one, mul_one]
  rw [hmeas_eq, hprod_eq]
  exact hmain N hN hA hAmom 0

/-- **Upper-edge eigenvalue rigidity for complex GUE (`θ = π / 2`)** derived from the interpolated
rigidity theorem. -/
theorem prob_gue_eigenvalues₀_zero_gt_le_of_trunc
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) (D : ℝ) :
    ∃ N₀ : ℕ, ∃ (_hN₀ : 1 ≤ N₀), ∀ N : ℕ, ∀ (_hN : N₀ ≤ N),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A : Ω → Matrix (Fin N) (Fin N) ℂ},
        IsNormalizedTruncWigner A P c₂ (1 / 200) →
        (∀ r q, ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ r ∂P ≤ μ r) →
        (gaussianMatrixMeasure N).real {g | rigidityCutoff N <
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ ⟨0, by simp; omega⟩} ≤
          (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hmain⟩ := prob_interpWignerGue_eigenvalues₀_zero_gt_le hc₂ hμ D
  refine ⟨N₀, hN₀, fun N hN Ω _ P _ A hA hAmom ↦ ?_⟩
  let T : Set (Fin N × Fin N → ℝ) :=
    {g | rigidityCutoff N < (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ ⟨0, by simp; omega⟩}
  have hprod_eq : (Set.univ : Set Ω) ×ˢ T =
      {p | rigidityCutoff N <
        (isHermitian_interpWignerGue hA.isHermitian (Real.pi / 2) p).eigenvalues₀
          ⟨0, by simp; omega⟩} := by
    ext p
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, T]
    rw [eigenvalues₀_congr_matrix (interpWignerGue_pi_div_two A p)
      (isHermitian_interpWignerGue hA.isHermitian (Real.pi / 2) p)
      (isHermitian_gaussianEnsemble 2 N p.2)]
  have hmeas_eq : (gaussianMatrixMeasure N).real T =
      (P.prod (gaussianMatrixMeasure N)).real ((Set.univ : Set Ω) ×ˢ T) := by
    rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      measure_univ, ENNReal.toReal_one, one_mul]
  rw [hmeas_eq, hprod_eq]
  exact hmain N hN hA hAmom (Real.pi / 2)

end ProbabilityTheory

end
