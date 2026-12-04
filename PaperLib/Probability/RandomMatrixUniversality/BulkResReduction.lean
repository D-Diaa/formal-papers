/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockRigReduction

/-!
# Reduction of `bulk_goe_correlation_universality` to Fixed-Energy Block Shift Invariance

Combines `CorrReduction`, `OuGreenComparison`, `SubgaussianTruncation`, `BGG.LocalRelaxation`,
`BlockRigReduction`, and `FixedEnergyCmp` to reduce `bulk_goe_correlation_universality` to:
1. `bulk_goe_correlation_universality_of_extMarginal_diff`: matching the `ouExtMarginal` and
   `goeExtMarginal` conditional block expectations of `blockResProd`.
2. `bulk_goe_correlation_universality_of_anchor_shift_invariance`: single-anchor `O(N^{-1+4τ})`
   energy-shift invariance of `𝔼_{σ_{y₀}}[blockResProd(E₁)]` on `extRigidEvent`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
  TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

private lemma exists_nat_rpow_neg_le_resred {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  set C' := max 0 C
  have hC'_nn : 0 ≤ C' := le_max_left 0 C
  have hC_le : C ≤ C' := le_max_right 0 C
  have hma : 0 < -α := neg_pos.mpr hα
  set B := (C' / ε) ^ (-α)⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 B)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := (le_max_left 1 N₀).trans hN
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hBN : B ≤ (N : ℝ) := by
    have h1 : max 1 B ≤ (N₀ : ℝ) := hN₀
    have h2 : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN)
    exact (le_max_right 1 B).trans (h1.trans h2)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg hC'_nn hε.le) _
  have hpow : C' / ε ≤ (N : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow hB_nn hBN hma.le
    have hinv : B ^ (-α) = C' / ε := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_nonneg hC'_nn hε.le), inv_mul_cancel₀ hma.ne', Real.rpow_one]
    linarith only [h1, hinv]
  have hNα_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  calc C * (N : ℝ) ^ α ≤ C' * (N : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
    _ = C' / (N : ℝ) ^ (-α) := by
        rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by
        rw [div_le_iff₀ hNα_pos]
        have := (div_le_iff₀ hε).mp hpow
        linarith only [this]

/-- Centered block bounds together with the `(1/3) N^{-3/4}` wall-to-energy separation bound. -/
theorem exists_centeredBlock_sep_bounds {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀
      let K := centeredBlockK (3 / 4) (1 / 4) N
      let κ' := centeredBulkMargin E₀ (1 / 3)
      ∃ (ha : 1 ≤ a) (hN : a + K < N),
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 ∧
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) ∧
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ∧
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
        4 ≤ K ∧
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₀ - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E₀) := by
  let ρ₀ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  obtain ⟨N_blk, hN_blk2, hblk⟩ := exists_centeredBlock_bounds
    (c := 3 / 4) (α := 1 / 4) (θ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) hE₀
  obtain ⟨N_sep, hN_sep1, hsep⟩ := exists_nat_rpow_neg_le_resred
    (C := 4 / ρ₀) (α := -(1 / 4 : ℝ)) (ε := 1 / 12) (by norm_num) (by norm_num)
  refine ⟨max N_blk N_sep, le_trans hN_blk2 (le_max_left _ _), fun N hN_ge ↦ ?_⟩
  obtain ⟨ha, hN, ha_lo, haK_hi, hK_lo, hK_hi, hK4, hmid, _⟩ :=
    hblk N ((le_max_left _ _).trans hN_ge)
  have hsep_N := hsep N ((le_max_right _ _).trans hN_ge)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀
  set K := centeredBlockK (3 / 4) (1 / 4) N
  have hK_lo' : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) := by linarith
  have hK_hi' : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_nonneg hN_pos.le (1 / 4 : ℝ)
    linarith
  let jmid : Fin N := ⟨a + K / 2, by omega⟩
  have hjmid_L : (blockLeftIdx ha hN).1 ≤ jmid := by
    rw [Fin.le_def, blockLeftIdx_def]; dsimp only [jmid]; omega
  have hjmid_R : jmid ≤ (blockRightIdx hN).1 := by
    rw [Fin.le_def, blockRightIdx_def]; dsimp only [jmid]; omega
  have hsp_L := classicalIncLoc_sub_ge_real hjmid_L
  have hsp_R := classicalIncLoc_sub_ge_real hjmid_R
  have hK2_ge : (K : ℝ) / 3 ≤ ((K / 2 : ℕ) : ℝ) := by
    have hK4' : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
    have h1 : (K : ℝ) - 1 ≤ 2 * ((K / 2 : ℕ) : ℝ) := by
      have hK_nat : K ≤ 2 * (K / 2) + 1 := by omega
      have hK_real : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hK_nat
      linarith
    linarith
  have hd_L : (K : ℝ) / 3 ≤ ((jmid.val : ℝ) - ((blockLeftIdx ha hN).1.val : ℝ)) := by
    rw [blockLeftIdx_def]; dsimp only [jmid]
    rw [Nat.cast_add, Nat.cast_sub ha, Nat.cast_one]
    linarith
  have hd_R : (K : ℝ) / 3 ≤ (((blockRightIdx hN).1.val : ℝ) - (jmid.val : ℝ)) := by
    rw [blockRightIdx_def]; dsimp only [jmid]
    rw [Nat.cast_add, Nat.cast_add]
    have : (K : ℝ) - ((K / 2 : ℕ) : ℝ) ≥ (K : ℝ) / 3 := by
      have h2 : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_div_le K 2
      linarith
    linarith
  have hN_rel : (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) := by
    symm
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have h4N : 4 / (ρ₀ * (N : ℝ)) ≤ (1 / 12 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hpow : (4 / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) =
        4 / (ρ₀ * (N : ℝ)) := by
      have hexp : -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 := by norm_num
      rw [mul_assoc, ← Real.rpow_add hN_pos, hexp, Real.rpow_neg_one]
      ring
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right hsep_N (Real.rpow_nonneg hN_pos.le _)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hgap_L : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N jmid - classicalIncLoc N (blockLeftIdx ha hN).1 := by
    have h1 : Real.pi * ((K : ℝ) / 3 / (N : ℝ)) ≤
        classicalIncLoc N jmid - classicalIncLoc N (blockLeftIdx ha hN).1 :=
      le_trans (by gcongr) hsp_L
    have h2 : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        Real.pi * ((K : ℝ) / 3 / (N : ℝ)) := by
      rw [hN_rel]
      calc (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ))
          = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 3 / (N : ℝ)) := by ring
        _ ≤ Real.pi * ((K : ℝ) / 3 / (N : ℝ)) := by gcongr
    exact h2.trans h1
  have hgap_R : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N jmid := by
    have h1 : Real.pi * ((K : ℝ) / 3 / (N : ℝ)) ≤
        classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N jmid :=
      le_trans (by gcongr) hsp_R
    have h2 : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        Real.pi * ((K : ℝ) / 3 / (N : ℝ)) := by
      rw [hN_rel]
      calc (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ))
          = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 3 / (N : ℝ)) := by ring
        _ ≤ Real.pi * ((K : ℝ) / 3 / (N : ℝ)) := by gcongr
    exact h2.trans h1
  have hmid_abs := abs_le.mp hmid
  refine ⟨ha, hN, ha_lo, haK_hi, hK_lo', hK_hi', hK4, le_min ?_ ?_⟩
  · linarith
  · linarith

/-- Reduces `bulk_goe_correlation_universality` to matching the `ouExtMarginal` and
`goeExtMarginal` expectations of `blockResProd` for large `N`. -/
theorem bulk_goe_correlation_universality_of_extMarginal_diff.{u}
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hR : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hM : HasUniformMoments H P μ)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O)
    (hExt : ∀ (k' : ℕ), 1 ≤ k' → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      let τ : ℝ := 1 / (1000 * ((k' : ℝ) + 10))
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
        let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
        let K := centeredBlockK (3 / 4) (1 / 4) N
        let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
        let M_res : ℝ := (N : ℝ) ^ (5 * τ)
        let ρ₀ := stdSemicircleDensity E
        ∃ (ha : 1 ≤ a) (hN : a + K < N),
          ∀ (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
            [∀ p, IsProbabilityMeasure (μ₀ p)],
            (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ (N : ℝ)) →
            (∀ s : ℝ, 0 ≤ s → s ≤ t₀ →
              let μ_s := fun p ↦ ouFlowEntryMeasure N s p (μ₀ p)
              (∀ p, HasSubgaussianMGF id (Real.toNNReal (|s| + N)) (μ_s p)) ∨ True) →
            (ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ ≤
              (N : ℝ) ^ (-(100 : ℝ)) →
            ∀ (x : Fin k' → ℝ), (∀ r, |x r| ≤ R) →
              |(∫ y, (∫ u, blockResProd ρ₀ N K k' x η M_res E u
                    ∂(goeCondBlockMeasure ha hN y))
                  ∂(ouExtMarginal N a K t₀ μ₀)) -
               (∫ y', (∫ u, blockResProd ρ₀ N K k' x η M_res E u
                    ∂(goeCondBlockMeasure ha hN y'))
                  ∂(goeExtMarginal N a K))| ≤ ε) :
    ∃ L : ℝ,
      Tendsto
        (fun n : ℕ ↦ ∫ s, empiricalCorrelationSum (H (n + 1) s)
          ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
          k E (stdSemicircleDensity E) O ∂(P (n + 1)))
        atTop (nhds L) ∧
      Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds L) := by
  have h1 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
  have hc₁ : 0 < c₁ := h1.1
  have hc₂ : c₁ ≤ c₂ := h1.2.1
  have hc₃ : 0 ≤ c₃ := h1.2.2.1
  have hμ : ∀ p, 1 ≤ p → 0 < μ p :=
    fun p hp ↦ ((hasUniformMoments_def _ _ _).mp hM p hp).1
  have hH_herm : ∀ N, 0 < N → ∀ s, (H N s).IsHermitian :=
    fun N hN s ↦ (hW N hN).isHermitian s
  have hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun s ↦ H N s i j :=
    fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1
  refine bulk_goe_correlation_universality_of_bulkResolventProd_comparison hH_herm hH_meas hE
    ?_ hk hO_cont hO_supp
  intro k' hk' R η hR_pos hη ε hε
  let τ : ℝ := 1 / (1000 * ((k' : ℝ) + 10))
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_le : τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
  have hkτ : (k' : ℝ) * τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
  let κ' : ℝ := centeredBulkMargin E (1 / 3)
  have hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2) := centeredBulkMargin_mem_Ioo hE (by norm_num)
  let ρ₀ : ℝ := stdSemicircleDensity E
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE
  obtain ⟨N_cmp, C_cmp, B₀, C_K, hCcmp_pos, hB₀_pos, hCK_pos, hmatch⟩ :=
    exists_ou_matched_green_comparison.{u} hc₁ hc₂ hc₃ hμ hE hR_pos hη hk'
  let c₁' : ℝ := c₁ / 6
  let c₂' : ℝ := 3 * c₂ + 2
  let c₃' : ℝ := 2 * c₃ + 3 * c₂ + 3
  have hc₁' : 0 < c₁' := by dsimp only [c₁']; positivity
  have hc₂' : c₁' ≤ c₂' := by dsimp only [c₁', c₂']; linarith
  have hc₃' : 0 ≤ c₃' := by dsimp only [c₃']; linarith
  obtain ⟨N_tr_ou, C_tr_ou, _, hCtr_ou_pos, htr_ou⟩ :=
    abs_integral_bulkResolventProd_sub_blockResProd_le_of_subgaussian_pi
      hc₁' hc₂' hc₃' hCK_pos hE hR_pos hη hτ_pos hτ_le hkτ
  obtain ⟨N_tr_goe, C_tr_goe, _, hCtr_goe_pos, htr_goe⟩ :=
    abs_integral_goe_bulkResolventProd_sub_blockResProd_le hE hR_pos hη hτ_pos hτ_le hkτ
  obtain ⟨N_rel, C_rel, hCrel_pos, hrel_all⟩ :=
    local_relaxation_ouEntry hc₁' hc₂' hc₃' hB₀_pos hCK_pos hκ' hτ_pos hτ_le
  obtain ⟨N_blk, _, hblk_all⟩ := exists_centeredBlock_sep_bounds hE
  obtain ⟨N_ext, _, hext_all⟩ := hExt k' hk' hR_pos hη (ε / 5) (by positivity)
  obtain ⟨N_p1, _, hp1⟩ := exists_nat_rpow_neg_le_resred
    (C := C_cmp) (α := -(4 * τ)) (ε := ε / 5) (by linarith) (by positivity)
  obtain ⟨N_p2, _, hp2⟩ := exists_nat_rpow_neg_le_resred
    (C := C_tr_ou + C_tr_goe) (α := -(1 / 5 : ℝ)) (ε := ε / 5) (by norm_num) (by positivity)
  have hexp_rel : (5 * (k' : ℝ) * τ - 1 / 4 : ℝ) < 0 := by linarith
  obtain ⟨N_p3, _, hp3⟩ := exists_nat_rpow_neg_le_resred
    (C := (4 / 3 : ℝ) ^ k' * C_rel) (α := 5 * (k' : ℝ) * τ - 1 / 4) (ε := ε / 5)
    hexp_rel (by positivity)
  obtain ⟨N_B0, hNB0⟩ := exists_nat_ge B₀
  let N_tot : ℕ := max N_cmp (max N_tr_ou (max N_tr_goe (max N_rel
    (max N_blk (max N_ext (max N_p1 (max N_p2 (max N_p3 (max N_B0 2)))))))))
  refine ⟨N_tot, fun n hn x hx ↦ ?_⟩
  let N : ℕ := n + 1
  have hN_ge : N_tot ≤ N := le_trans hn (Nat.le_succ n)
  have hN_cmp : N_cmp ≤ N := (le_max_left _ _).trans hN_ge
  have hN_trou : N_tr_ou ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_trgoe : N_tr_goe ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_rel : N_rel ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_blk : N_blk ≤ N :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_ext : N_ext ≤ N :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_p1 : N_p1 ≤ N :=
    (((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_p2 : N_p2 ≤ N :=
    ((((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_p3 : N_p3 ≤ N :=
    (((((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_B0 : N_B0 ≤ N :=
    ((((((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_2 : 2 ≤ N :=
    ((((((((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  obtain ⟨μ₀, hprob, hbd, _, hou_props, hgreen⟩ := hmatch P H hW hR hM N hN_cmp
  have _ : ∀ p, IsProbabilityMeasure (μ₀ p) := hprob
  have hs1 : |(∫ s, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (H N s) ∂(P N)) -
      (∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (symMatrixOfUpper y)
        ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| ≤ ε / 5 := by
    refine (hgreen x hx).trans ?_
    convert hp1 N hN_p1 using 2
    dsimp only [τ]
    ring_nf
  have hprop_t0 := hou_props t₀ ht₀_pos.le le_rfl
  let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
  let K := centeredBlockK (3 / 4) (1 / 4) N
  let M_res : ℝ := (N : ℝ) ^ (5 * τ)
  have hM_res_pos : 0 < M_res := Real.rpow_pos_of_pos hN_pos _
  obtain ⟨ha, hN_aK, ha_lo, haK_hi, hK_lo, hK_hi, _, _⟩ := hblk_all N hN_blk
  obtain ⟨haK_lt_tr, htr_ou_bd⟩ := htr_ou N hN_trou
    (fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)) (K_sg := Real.toNNReal (C_K / (N : ℝ)))
    hprop_t0.1 hprop_t0.2.1 hprop_t0.2.2.1 hprop_t0.2.2.2.1 hprop_t0.2.2.2.2
    (by rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hN_pos.ne']; exact le_rfl)
  obtain ⟨haK_lt_goe, htr_goe_bd⟩ := htr_goe N hN_trgoe
  have htr_ou_le := htr_ou_bd x hx
  have htr_goe_le := htr_goe_bd x hx
  obtain ⟨htail_ou, hrel_F⟩ := hrel_all N hN_rel μ₀ hbd
    (fun s hs_pos hs_le ↦ hou_props s hs_pos.le hs_le) a K ha hN_aK ha_lo haK_hi hK_lo hK_hi
  let F : (Fin K → ℝ) → ℝ := blockResProd ρ₀ N K k' x η M_res E
  have hF_cont : Continuous F :=
    (continuous_blockResProd ρ₀ N K k' x hη.ne' hM_res_pos.ne').comp
      (continuous_const.prodMk continuous_id)
  have hF_m : Measurable F := hF_cont.measurable
  let M_F : ℝ := ((4 / 3 : ℝ) * M_res) ^ k'
  have hM_F_nn : 0 ≤ M_F := by positivity
  have hF_bd : ∀ u, |F u| ≤ M_F :=
    fun u ↦ abs_blockResProd_le hρ₀.le hη.le hM_res_pos N K k' x E u
  have hrel_le_raw := hrel_F F M_F hM_F_nn hF_m hF_bd
  have hM_F_pow : M_F * C_rel * (N : ℝ) ^ (-(1 / 4 : ℝ)) =
      ((4 / 3 : ℝ) ^ k' * C_rel) * (N : ℝ) ^ (5 * (k' : ℝ) * τ - 1 / 4) := by
    dsimp only [M_F, M_res]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (5 * τ)) k', ← Real.rpow_mul hN_pos.le]
    have hsub : (N : ℝ) ^ (5 * (k' : ℝ) * τ - 1 / 4) =
        (N : ℝ) ^ (5 * τ * (k' : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hsub]; ring
  have hs3 : |(∫ y, F (fun j ↦ (isHermitian_symMatrixOfUpper y).eigenvalues₀
          ((blockIdx (le_of_lt hN_aK) j).rev.cast (Fintype.card_fin N).symm))
        ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))) -
      (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y))
        ∂(ouExtMarginal N a K t₀ μ₀))| ≤ ε / 5 := by
    refine hrel_le_raw.trans ?_
    rw [hM_F_pow]
    exact hp3 N hN_p3
  have hgoe_dis :
      ∫ ev, F (fun j ↦ ev (blockIdx (le_of_lt hN_aK) j)) ∂(goeEigenvalueMeasure N) =
        ∫ y', (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y')) ∂(goeExtMarginal N a K) :=
    bochner_disintegrate_goe_bdd_pub ha hN_aK hM_F_nn hF_m hF_bd
  have hbd_N : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ (N : ℝ) := fun p ↦ by
    filter_upwards [hbd p] with z hz
    have hB0_le : B₀ ≤ (N : ℝ) := hNB0.trans (Nat.cast_le.mpr hN_B0)
    have hsq : B₀ / Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      calc B₀ / Real.sqrt (N : ℝ) ≤ B₀ / 1 := by
            gcongr; rw [Real.one_le_sqrt]; exact hN_ge1
        _ = B₀ := div_one _
        _ ≤ (N : ℝ) := hB0_le
    exact hz.trans hsq
  obtain ⟨ha_ext, hN_ext', hext_bd⟩ := hext_all N hN_ext
  have hs4 := hext_bd μ₀ hbd_N (fun _ _ _ ↦ Or.inr trivial) htail_ou x hx
  have hs25 : |(∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (symMatrixOfUpper y)
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))) -
        (∫ y, F (fun j ↦ (isHermitian_symMatrixOfUpper y).eigenvalues₀
          ((blockIdx (le_of_lt hN_aK) j).rev.cast (Fintype.card_fin N).symm))
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| +
      |(∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
          ∂(gaussianMatrixMeasure N)) -
        (∫ ev, F (fun j ↦ ev (blockIdx (le_of_lt hN_aK) j)) ∂(goeEigenvalueMeasure N))| ≤
      ε / 5 := by
    have hsum : (C_tr_ou + C_tr_goe) * (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ε / 5 := hp2 N hN_p2
    linarith [htr_ou_le, htr_goe_le]
  have htri : |(∫ s, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (H N s) ∂(P N)) -
        (∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
          ∂(gaussianMatrixMeasure N))| ≤
      |(∫ s, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (H N s) ∂(P N)) -
        (∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (symMatrixOfUpper y)
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| +
      |(∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (symMatrixOfUpper y)
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))) -
        (∫ y, F (fun j ↦ (isHermitian_symMatrixOfUpper y).eigenvalues₀
          ((blockIdx (le_of_lt hN_aK) j).rev.cast (Fintype.card_fin N).symm))
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| +
      |(∫ y, F (fun j ↦ (isHermitian_symMatrixOfUpper y).eigenvalues₀
          ((blockIdx (le_of_lt hN_aK) j).rev.cast (Fintype.card_fin N).symm))
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))) -
        (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y))
          ∂(ouExtMarginal N a K t₀ μ₀))| +
      |(∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y))
          ∂(ouExtMarginal N a K t₀ μ₀)) -
        (∫ y', (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y'))
          ∂(goeExtMarginal N a K))| +
      |(∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
          ∂(gaussianMatrixMeasure N)) -
        (∫ ev, F (fun j ↦ ev (blockIdx (le_of_lt hN_aK) j)) ∂(goeEigenvalueMeasure N))| := by
    rw [hgoe_dis]
    have h0 := abs_sub_le
      (∫ s, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (H N s) ∂(P N))
      (∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (symMatrixOfUpper y)
        ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))
      (∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
        ∂(gaussianMatrixMeasure N))
    have h1 := abs_sub_le
      (∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (symMatrixOfUpper y)
        ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))
      (∫ y, F (fun j ↦ (isHermitian_symMatrixOfUpper y).eigenvalues₀
        ((blockIdx (le_of_lt hN_aK) j).rev.cast (Fintype.card_fin N).symm))
        ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))
      (∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
        ∂(gaussianMatrixMeasure N))
    have h2 := abs_sub_le
      (∫ y, F (fun j ↦ (isHermitian_symMatrixOfUpper y).eigenvalues₀
        ((blockIdx (le_of_lt hN_aK) j).rev.cast (Fintype.card_fin N).symm))
        ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))
      (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y))
        ∂(ouExtMarginal N a K t₀ μ₀))
      (∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
        ∂(gaussianMatrixMeasure N))
    have h3 := abs_sub_le
      (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y))
        ∂(ouExtMarginal N a K t₀ μ₀))
      (∫ y', (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y'))
        ∂(goeExtMarginal N a K))
      (∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (gaussianEnsemble 1 N g)
        ∂(gaussianMatrixMeasure N))
    rw [abs_sub_comm (∫ y', (∫ u, F u ∂(goeCondBlockMeasure ha hN_aK y'))
        ∂(goeExtMarginal N a K))] at h3
    linarith
  linarith

/-- Reduces `bulk_goe_correlation_universality` to single-anchor `O(N^{-1 + 4τ})`
energy-shift invariance of `𝔼_{σ_{y₀}}[blockResProd(E₁)]` on `extRigidEvent`. -/
theorem bulk_goe_correlation_universality_of_anchor_shift_invariance.{u}
    {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hR : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hM : HasUniformMoments H P μ)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O)
    (hShift : ∀ (k' : ℕ), 1 ≤ k' → ∀ {R η : ℝ}, 0 < R → 0 < η →
      ∀ C_E > (0 : ℝ), ∀ ε > 0,
      let τ : ℝ := 1 / (1000 * ((k' : ℝ) + 10))
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
        let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
        let K := centeredBlockK (3 / 4) (1 / 4) N
        let M_res : ℝ := (N : ℝ) ^ (5 * τ)
        let ρ₀ := stdSemicircleDensity E
        ∃ (ha : 1 ≤ a) (hN : a + K < N) (y₀ : BlockExt N a K → ℝ),
          y₀ ∈ extRigidEvent N a K τ ∧
          ∀ (x : Fin k' → ℝ), (∀ r, |x r| ≤ R) →
          ∀ E₁ : ℝ, |E₁ - E| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
            |(∫ u, blockResProd ρ₀ N K k' x η M_res E₁ u
                ∂(goeCondBlockMeasure ha hN y₀)) -
             (∫ u, blockResProd ρ₀ N K k' x η M_res E u
                ∂(goeCondBlockMeasure ha hN y₀))| ≤
              ε) :
    ∃ L : ℝ,
      Tendsto
        (fun n : ℕ ↦ ∫ s, empiricalCorrelationSum (H (n + 1) s)
          ((hW (n + 1) (Nat.succ_pos n)).isHermitian s)
          k E (stdSemicircleDensity E) O ∂(P (n + 1)))
        atTop (nhds L) ∧
      Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g)
          k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds L) := by
  refine bulk_goe_correlation_universality_of_extMarginal_diff hW hR hM hE hk hO_cont hO_supp ?_
  intro k' hk' R η hR_pos hη_pos ε hε
  let τ : ℝ := 1 / (1000 * ((k' : ℝ) + 10))
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_le : τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
  have hτ_le6 : τ ≤ 1 / 6 := by linarith
  have hkτ : (k' : ℝ) * τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
  let κ' : ℝ := centeredBulkMargin E (1 / 3)
  have hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2) := centeredBulkMargin_mem_Ioo hE (by norm_num)
  let ρ₀ : ℝ := stdSemicircleDensity E
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE
  obtain ⟨N_fe, C_E, C_fe, hCE_pos, hCfe_pos, hfe⟩ :=
    fixed_energy_blockResProd_comparison hκ' hτ_pos hτ_le hk' hkτ hE hR_pos hη_pos
  obtain ⟨N_blk, _, hblk⟩ := exists_centeredBlock_sep_bounds hE
  obtain ⟨N_goe, hgoe_tail⟩ :=
    goeExtMarginal_extRigidEvent_compl_le hτ_pos hτ_le6 (by norm_num : (0 : ℝ) < 100)
  obtain ⟨N_sh, _, hsh⟩ := hShift k' hk' hR_pos hη_pos C_E hCE_pos (ε / 24) (by positivity)
  obtain ⟨N_p_fe, _, hp_fe⟩ := exists_nat_rpow_neg_le_resred
    (C := C_fe) (α := -(1 / 35 : ℝ)) (ε := ε / 24) (by norm_num) (by positivity)
  have hexp_tail : (5 * (k' : ℝ) * τ - 100 : ℝ) < 0 := by linarith
  obtain ⟨N_p_tail, _, hp_tail⟩ := exists_nat_rpow_neg_le_resred
    (C := 4 * (4 / 3 : ℝ) ^ k') (α := 5 * (k' : ℝ) * τ - 100) (ε := ε / 2)
    hexp_tail (by positivity)
  let N₀ := max 2 (max N_fe (max N_blk (max N_goe (max N_sh (max N_p_fe N_p_tail)))))
  refine ⟨N₀, le_max_left _ _, fun N hN_ge ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_fe : N_fe ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_blk : N_blk ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_goe : N_goe ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_sh : N_sh ≤ N :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_pfe : N_p_fe ≤ N :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_ptail : N_p_tail ≤ N :=
    ((((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  obtain ⟨ha, hN, ha_lo, haK_hi, hK_lo, hK_hi, _, hsep_min⟩ := hblk N hN_blk
  obtain ⟨_, _, y₀, hy₀, hsh_bd⟩ := hsh N hN_sh
  refine ⟨ha, hN, fun μ₀ _ hbd _ htail_ou x hx ↦ ?_⟩
  let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
  let K := centeredBlockK (3 / 4) (1 / 4) N
  let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  let M_res : ℝ := (N : ℝ) ^ (5 * τ)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  have hM_res_pos : 0 < M_res := Real.rpow_pos_of_pos hN_pos _
  let F : (Fin K → ℝ) → ℝ := blockResProd ρ₀ N K k' x η M_res E
  have hF_cont : Continuous F :=
    (continuous_blockResProd ρ₀ N K k' x hη_pos.ne' hM_res_pos.ne').comp
      (continuous_const.prodMk continuous_id)
  have hF_m : Measurable F := hF_cont.measurable
  let M_F : ℝ := ((4 / 3 : ℝ) * M_res) ^ k'
  have hM_F_nn : 0 ≤ M_F := by positivity
  have hF_bd : ∀ u, |F u| ≤ M_F :=
    fun u ↦ abs_blockResProd_le hρ₀.le hη_pos.le hM_res_pos N K k' x E u
  have _ : IsProbabilityMeasure (goeExtMarginal N a K) :=
    isProbabilityMeasure_goeExtMarginal hN1
  have _ : IsProbabilityMeasure (ouExtMarginal N a K t₀ μ₀) :=
    isProbabilityMeasure_ouExtMarginal N a K t₀ μ₀
  have hbd_sq : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ ((N : ℝ) * Real.sqrt N) / Real.sqrt N :=
    fun p ↦ by
    filter_upwards [hbd p] with z hz
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    rwa [mul_div_cancel_right₀ _ hsq_pos.ne']
  have hae_ou : ∀ᵐ y ∂(ouExtMarginal N a K t₀ μ₀), y ∈ extWeylChamber N a K := by
    rw [ouExtMarginal_eq_withDensity ha hN ht₀_pos μ₀ hbd_sq]
    have hmZ : Measurable (fun y ↦ ENNReal.ofReal (ouExtDensity ha hN t₀ μ₀ y)) :=
      ENNReal.measurable_ofReal.comp (measurable_ouExtDensity ha hN ht₀_pos μ₀ hbd_sq)
    exact (ae_withDensity_iff hmZ).mpr (by
      filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy _
      exact hy)
  obtain ⟨hint_ou, hbd_ou⟩ := integrable_condBlockExpect_pub ha hN hae_ou hM_F_nn hF_m hF_bd
  obtain ⟨hint_goe, hbd_goe⟩ := integrable_condBlockExpect_pub ha hN
    (ae_extWeylChamber_goeExtMarginal ha hN) hM_F_nn hF_m hF_bd
  have htail_goe : (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ ≤
      (N : ℝ) ^ (-(100 : ℝ)) := hgoe_tail N a K hN_goe
  have hdiff_on_rig : ∀ y ∈ extRigidEvent N a K τ, ∀ y' ∈ extRigidEvent N a K τ,
      |(∫ u, F u ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, F u ∂(goeCondBlockMeasure ha hN y'))| ≤ ε / 6 := by
    intro y hy y' hy'
    have hanch : ∀ z ∈ extRigidEvent N a K τ,
        |(∫ u, F u ∂(goeCondBlockMeasure ha hN z)) -
          (∫ u, F u ∂(goeCondBlockMeasure ha hN y₀))| ≤ ε / 12 := by
      intro z hz
      obtain ⟨E₁, hE₁_bd, hcmp⟩ := hfe N a K ha hN hN_fe ha_lo haK_hi hK_lo hK_hi
        hsep_min x hx hz hy₀
      have h1 : |(∫ u, F u ∂(goeCondBlockMeasure ha hN z)) -
          (∫ u, blockResProd ρ₀ N K k' x η M_res E₁ u
            ∂(goeCondBlockMeasure ha hN y₀))| ≤
          ε / 24 := hcmp.trans (hp_fe N hN_pfe)
      have h2 := hsh_bd x hx E₁ hE₁_bd
      have htri := abs_sub_le
        (∫ u, F u ∂(goeCondBlockMeasure ha hN z))
        (∫ u, blockResProd ρ₀ N K k' x η M_res E₁ u ∂(goeCondBlockMeasure ha hN y₀))
        (∫ u, F u ∂(goeCondBlockMeasure ha hN y₀))
      linarith
    have hy1 := hanch y hy
    have hy2 := hanch y' hy'
    have htri := abs_sub_le
      (∫ u, F u ∂(goeCondBlockMeasure ha hN y))
      (∫ u, F u ∂(goeCondBlockMeasure ha hN y₀))
      (∫ u, F u ∂(goeCondBlockMeasure ha hN y'))
    rw [abs_sub_comm (∫ u, F u ∂(goeCondBlockMeasure ha hN y₀))] at htri
    linarith
  have hbound := abs_integral_sub_of_goodSet_bound (measurableSet_extRigidEvent N a K τ)
    hM_F_nn (by positivity : 0 ≤ ε / 6) hint_ou hint_goe hbd_ou hbd_goe
    htail_ou htail_goe hdiff_on_rig
  have htail_eps :
      2 * M_F * ((N : ℝ) ^ (-(100 : ℝ)) + (N : ℝ) ^ (-(100 : ℝ))) ≤ ε / 2 := by
    have hpow : 2 * M_F * ((N : ℝ) ^ (-(100 : ℝ)) + (N : ℝ) ^ (-(100 : ℝ))) =
        (4 * (4 / 3 : ℝ) ^ k') * (N : ℝ) ^ (5 * (k' : ℝ) * τ - 100) := by
      dsimp only [M_F, M_res]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (5 * τ)) k', ← Real.rpow_mul hN_pos.le]
      have hsub : (N : ℝ) ^ (5 * (k' : ℝ) * τ - 100) =
          (N : ℝ) ^ (5 * τ * (k' : ℝ)) * (N : ℝ) ^ (-(100 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hsub]; ring
    rw [hpow]
    exact hp_tail N hN_ptail
  linarith

end ProbabilityTheory

end
