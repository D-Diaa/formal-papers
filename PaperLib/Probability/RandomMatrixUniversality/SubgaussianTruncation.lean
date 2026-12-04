/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockTruncation

/-!
# Sub-Gaussian and GOE Resolvent Product Truncation

Replaces `bulkResolventProd` under any sub-Gaussian upper-triangular product measure
`Measure.pi ν` (and specifically under `gaussianMatrixMeasure N` via
`integral_gaussianEnsemble_one_eq_pi`) by the smooth-capped centered block product
`blockResProd` with threshold `M_res = N^{5τ}` up to `O(N^{-1/5})`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
  TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma exists_nat_rpow_neg_le'' {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  by_cases hC : C ≤ 0
  · refine ⟨1, le_rfl, fun N _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) α)).trans hε.le
  · push Not at hC
    have hten : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ α) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -α)).comp
        tendsto_natCast_atTop_atTop |>.const_mul C
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hten.eventually (Iic_mem_nhds hε))
    exact ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ hN₀ N ((le_max_right _ _).trans hN)⟩

private lemma abs_prod_sub_prod_le_of_bd' {k : ℕ} (f g : Fin k → ℝ) {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hf : ∀ r, |f r| ≤ B) (hg : ∀ r, |g r| ≤ B)
    (hfg : ∀ r, |f r - g r| ≤ d) :
    |∏ r : Fin k, f r - ∏ r : Fin k, g r| ≤ (k : ℝ) * B ^ (k - 1) * d := by
  classical
  have aux : ∀ (s : Finset (Fin k)),
      |∏ r ∈ s, f r - ∏ r ∈ s, g r| ≤ (s.card : ℝ) * B ^ (s.card - 1) * d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
      have hprod_f : |∏ r ∈ t, f r| ≤ B ^ t.card := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hf r).trans (by simp)
      have hdecomp : f a * ∏ r ∈ t, f r - g a * ∏ r ∈ t, g r =
          (f a - g a) * ∏ r ∈ t, f r + g a * (∏ r ∈ t, f r - ∏ r ∈ t, g r) := by ring
      rw [hdecomp]
      have h1 : |(f a - g a) * ∏ r ∈ t, f r| ≤ d * B ^ t.card := by
        rw [abs_mul]; exact mul_le_mul (hfg a) hprod_f (abs_nonneg _) hd
      have h2 : |g a * (∏ r ∈ t, f r - ∏ r ∈ t, g r)| ≤
          B * ((t.card : ℝ) * B ^ (t.card - 1) * d) := by
        rw [abs_mul]; exact mul_le_mul (hg a) ih (abs_nonneg _) hB
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      cases ht : t.card with
      | zero => simp
      | succ m =>
        have hpow : B * B ^ m = B ^ (m + 1) := (pow_succ' B m).symm
        calc d * B ^ (m + 1) + B * (((m + 1 : ℕ) : ℝ) * B ^ m * d)
            = (((m + 1 : ℕ) : ℝ) + 1) * B ^ (m + 1) * d := by
              rw [← hpow]; push_cast; ring
          _ = (((m + 1 + 1 : ℕ) : ℝ)) * B ^ (m + 1 + 1 - 1) * d := by
              simp [Nat.cast_add, Nat.cast_one]
  simpa using aux Finset.univ

private lemma imResFull_le_mul_div {ρ₀ η : ℝ} (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (N : ℕ) (x_val E₀ : ℝ) (u : Fin N → ℝ) :
    imResFull ρ₀ N x_val η E₀ u ≤ (N : ℝ) * (ρ₀ / η) := by
  rw [imResFull_def]
  calc ∑ i : Fin N, lorentzTerm ρ₀ N x_val η E₀ (u i)
      ≤ ∑ _i : Fin N, ρ₀ / η := Finset.sum_le_sum fun i _ ↦ by
        rw [lorentzTerm_def]
        have hden : η ^ 2 ≤ (x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 + η ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
        calc ρ₀ * η / ((x_val - (N : ℝ) * ρ₀ * (u i - E₀)) ^ 2 + η ^ 2)
            ≤ ρ₀ * η / η ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = ρ₀ / η := by field_simp [hη.ne']
    _ = (N : ℝ) * (ρ₀ / η) := by simp

/-- **Sub-Gaussian product resolvent truncation**: replaces `bulkResolventProd` on
`Measure.pi ν` by the smooth-capped block product `blockResProd` with `M_res = N^{5τ}`
up to `O(N^{-1/5})`. -/
theorem abs_integral_bulkResolventProd_sub_blockResProd_le_of_subgaussian_pi
    {c₁ c₂ c₃ C_K E₀ R η τ : ℝ} {k : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCK : 0 < C_K)
    (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hkτ : (k : ℝ) * τ ≤ 1 / 1000) :
    ∃ (N₀ : ℕ) (C : ℝ), 16 ^ 4 ≤ N₀ ∧ 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K_sg : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K_sg (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K_sg : ℝ) ≤ C_K →
        let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀
        let K := centeredBlockK (3 / 4) (1 / 4) N
        let M_res := (N : ℝ) ^ (5 * τ)
        let ρ₀ := stdSemicircleDensity E₀
        ∃ hN : a + K < N, ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
          |(∫ u, bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (symMatrixOfUpper u)
              ∂(Measure.pi ν)) -
           (∫ u, blockResProd ρ₀ N K k x η M_res E₀
              (fun j ↦ (isHermitian_symMatrixOfUpper u).eigenvalues₀
                ((blockIdx (le_of_lt hN) j).rev.cast (Fintype.card_fin N).symm))
              ∂(Measure.pi ν))| ≤
            C * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  let ρ₀ := stdSemicircleDensity E₀
  let κ' := centeredBulkMargin E₀ (1 / 3)
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  let C_tail : ℝ := 48 * η / (ρ₀ * (3 / 4)) + 16 * η / (ρ₀ * κ' ^ 2)
  let C : ℝ := (k : ℝ) * C_tail + (ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k + 1
  have hC_pos : 0 < C := by
    have hκ'_nn : 0 ≤ κ' := (centeredBulkMargin_mem_Ioo hE₀ (by norm_num)).1.le
    dsimp only [C, C_tail]; positivity
  obtain ⟨N_blk, _, hblk⟩ :=
    exists_centeredBlock_bounds (c := 3 / 4) (α := 1 / 4) (θ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) hE₀
  obtain ⟨N_tail, _, htail_all⟩ :=
    exists_abs_imResFull_sub_imResBlk_le_of_rigid (c := 3 / 4) (α := 1 / 4) (θ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) hE₀ hR hη
  obtain ⟨N_rig, hN_rig⟩ := eigenvalue_rigidity_of_subgaussian_pi hc₁ hc₂ hc₃ hCK
    hτ_pos (by linarith : τ ≤ 1 / 6) (by positivity : (0 : ℝ) < (k : ℝ) + 5)
  obtain ⟨N_re, _, hN_re⟩ := exists_nat_rpow_neg_le''
    (C := R / ρ₀) (α := -(1 : ℝ)) (ε := 1) (by norm_num) one_pos
  obtain ⟨N_τ, _, hN_τ⟩ := exists_nat_rpow_neg_le''
    (C := η / ρ₀) (α := -τ) (ε := 1) (by linarith) one_pos
  obtain ⟨N_4τ, _, hN_4τ⟩ := exists_nat_rpow_neg_le''
    (C := 3 * (ρ₀ / η)) (α := -(4 * τ)) (ε := 1) (by linarith) one_pos
  let N₀ := max (16 ^ 4) (max N_blk (max N_tail (max N_rig (max N_re (max N_τ N_4τ)))))
  refine ⟨N₀, C, le_max_left _ _, hC_pos, fun N hN ν _ K_sg hsg hmean hlo hhi hrow hNK ↦ ?_⟩
  have hN164 : 16 ^ 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_blk' : N_blk ≤ N := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hN
  have hN_tail' : N_tail ≤ N :=
    ((le_max_left _ _ |>.trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN_rig' : N_rig ≤ N :=
    (((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN_re' : N_re ≤ N :=
    ((((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN_τ' : N_τ ≤ N :=
    (((((le_max_left _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN_4τ' : N_4τ ≤ N :=
    (((((le_max_right _ _ |>.trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hblk_N := hblk N hN_blk'
  have haK_lt :
      centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀ +
        centeredBlockK (3 / 4) (1 / 4) N < N := hblk_N.2.1
  refine ⟨haK_lt, fun x hx ↦ ?_⟩
  let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀
  let K := centeredBlockK (3 / 4) (1 / 4) N
  let M_res : ℝ := (N : ℝ) ^ (5 * τ)
  have hM_res_ge1 : 1 ≤ M_res := Real.one_le_rpow hN_ge1 (by positivity)
  have hM_res_pos : 0 < M_res := by positivity
  obtain ⟨Ω_rig, hΩ_meas, hΩ_prob, hΩ_all, _, _⟩ :=
    hN_rig N hN_rig' ν hsg hmean hlo hhi hrow hNK
  let ev : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → Fin N → ℝ := fun u i ↦
    (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)
  let f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ := fun u ↦
    bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (symMatrixOfUpper u)
  let g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ := fun u ↦
    blockResProd ρ₀ N K k x η M_res E₀ (fun j ↦ ev u (blockIdx (le_of_lt haK_lt) j))
  have hz_im : ∀ r, 0 < (bulkScaledZ E₀ N (x r) η).im := fun r ↦ by
    rw [bulkScaledZ_im]; positivity
  have hf_cont : Continuous f := by
    let hM : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) →
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} :=
      fun u ↦ ⟨symMatrixOfUpper u, isHermitian_symMatrixOfUpper u⟩
    have hhM : Continuous hM :=
      Continuous.subtype_mk (continuous_symMatrixOfUpper N) isHermitian_symMatrixOfUpper
    exact (continuous_bulkResolventProd_hermitian (N := N) hz_im).comp hhM
  have hev_cont : Continuous ev :=
    continuous_pi fun i ↦ (continuous_apply _).comp
      (Matrix.continuous_eigenvalues₀.comp
        (Continuous.subtype_mk (continuous_symMatrixOfUpper N) isHermitian_symMatrixOfUpper))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun v : Fin K → ℝ ↦ blockResProd ρ₀ N K k x η M_res E₀ v) :=
      (continuous_blockResProd ρ₀ N K k x hη.ne' hM_res_pos.ne').comp
        (continuous_const.prodMk continuous_id)
    exact h1.comp (continuous_pi fun j ↦ (continuous_apply (blockIdx (le_of_lt haK_lt) j)).comp
      hev_cont)
  have : NeZero N := ⟨by omega⟩
  have hf_eq : ∀ u, f u = fullResProd ρ₀ N k x η E₀ (ev u) := fun u ↦
    bulkResolventProd_symMatrixOfUpper_eq_fullResProd hE₀ hη x u
  have hf_bd : ∀ u, |f u| ≤ ((N : ℝ) * (ρ₀ / η)) ^ k := fun u ↦ by
    rw [hf_eq u, fullResProd_def, Finset.abs_prod]
    calc ∏ r : Fin k, |imResFull ρ₀ N (x r) η E₀ (ev u)|
        ≤ ∏ _r : Fin k, ((N : ℝ) * (ρ₀ / η)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
            rw [abs_of_nonneg (imResFull_nonneg hρ₀.le hη.le N (x r) E₀ (ev u))]
            exact imResFull_le_mul_div hρ₀ hη N (x r) E₀ (ev u)
      _ = ((N : ℝ) * (ρ₀ / η)) ^ k := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hg_bd : ∀ u, |g u| ≤ ((4 / 3 : ℝ) * M_res) ^ k := fun u ↦
    abs_blockResProd_le hρ₀.le hη.le hM_res_pos N K k x E₀ _
  have hf_int : Integrable f (Measure.pi ν) :=
    Integrable.of_bound hf_cont.aestronglyMeasurable (((N : ℝ) * (ρ₀ / η)) ^ k)
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd u)
  have hg_int : Integrable g (Measure.pi ν) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable (((4 / 3 : ℝ) * M_res) ^ k)
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hg_bd u)
  have hη_top_bd : η / ((N : ℝ) * ρ₀) ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) := by
    have h1 := hN_τ N hN_τ'
    have hτ_pos_pow : 0 < (N : ℝ) ^ τ := Real.rpow_pos_of_pos hN_pos _
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one hτ_pos_pow] at h1
    rw [show (-(1 : ℝ) + τ) = (-1 : ℝ) + τ by ring, Real.rpow_add hN_pos,
      Real.rpow_neg_one, inv_mul_eq_div]
    calc η / ((N : ℝ) * ρ₀) = (η / ρ₀) / (N : ℝ) := by ring
      _ ≤ (N : ℝ) ^ τ / (N : ℝ) := div_le_div_of_nonneg_right h1 hN_pos.le
  have hcap_bd : 2 * ((N : ℝ) ^ (-(1 : ℝ) + τ) / (η / ((N : ℝ) * ρ₀))) ≤ (2 / 3 : ℝ) * M_res := by
    have h1 := hN_4τ N hN_4τ'
    have h4τ_pos : 0 < (N : ℝ) ^ (4 * τ) := Real.rpow_pos_of_pos hN_pos _
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one h4τ_pos] at h1
    have hratio : (N : ℝ) ^ (-(1 : ℝ) + τ) / (η / ((N : ℝ) * ρ₀)) = (ρ₀ / η) * (N : ℝ) ^ τ := by
      rw [show (-(1 : ℝ) + τ) = (-1 : ℝ) + τ by ring, Real.rpow_add hN_pos, Real.rpow_neg_one]
      field_simp [hN_pos.ne', hρ₀.ne', hη.ne']
    have hM : M_res = (N : ℝ) ^ τ * (N : ℝ) ^ (4 * τ) := by
      dsimp only [M_res]; rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hratio, hM]
    calc 2 * ((ρ₀ / η) * (N : ℝ) ^ τ) = (2 / 3) * (3 * (ρ₀ / η)) * (N : ℝ) ^ τ := by ring
      _ ≤ (2 / 3) * (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ τ := by gcongr
      _ = (2 / 3) * ((N : ℝ) ^ τ * (N : ℝ) ^ (4 * τ)) := by ring
  have hfg_rig : ∀ u ∈ Ω_rig,
      |f u - g u| ≤ (k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) := fun u hu ↦ by
    have hurig : ∀ i : Fin N, |ev u i - classicalIncLoc N i| ≤ rigidityTol N τ i := fun i ↦ by
      have hk := (hΩ_all u hu).1 i.rev
      rw [classicalIncLoc_def, ← rigidityTol_rev N τ i, rigidityTol_def]
      exact hk
    have hlaw_z (r : Fin k) :
        let z_top : ℂ := ⟨E₀ + x r / ((N : ℝ) * ρ₀), (N : ℝ) ^ (-(1 : ℝ) + τ)⟩
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, ((symMatrixOfUpper u - z_top • 1)⁻¹ i i)) -
          resolventTransform (semicircleReal 0 1) z_top‖ ≤
          (N : ℝ) ^ (τ / 2) / ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ)) := by
      intro z_top
      have hre : |z_top.re| ≤ 5 := by
        have h1 := hN_re N hN_re'
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hN_pos] at h1
        have hxr : |x r / ((N : ℝ) * ρ₀)| ≤ 1 := by
          rw [abs_div, abs_of_pos (mul_pos hN_pos hρ₀)]
          calc |x r| / ((N : ℝ) * ρ₀) ≤ R / ((N : ℝ) * ρ₀) :=
                div_le_div_of_nonneg_right (hx r) (by positivity)
            _ = (R / ρ₀) / (N : ℝ) := by ring
            _ ≤ 1 := div_le_one_of_le₀ h1 hN_pos.le
        have hE : |E₀| < 2 := abs_lt.mpr hE₀
        have hadd := abs_add_le E₀ (x r / ((N : ℝ) * ρ₀))
        change |E₀ + x r / ((N : ℝ) * ρ₀)| ≤ 5
        linarith
      have hhi : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ localLawEtaMax c₁ c₂ :=
        (Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)).trans
          ((by norm_num : (1 : ℝ) ≤ 4000).trans (le_max_left _ _))
      exact ((hΩ_all u hu).2.2 z_top hre le_rfl hhi).1
    have him_bd (r : Fin k) :
        imResFull ρ₀ N (x r) η E₀ (ev u) ≤ (2 / 3 : ℝ) * M_res := by
      let z_top : ℂ := ⟨E₀ + x r / ((N : ℝ) * ρ₀), (N : ℝ) ^ (-(1 : ℝ) + τ)⟩
      have hm1 := imResFull_le_div_mul_im_mN hρ₀ hη hη_top_bd (x r) u
      have hm2 : (((N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper u - z_top • 1)⁻¹ i i)).im ≤ 2 := by
        refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
        have hm_sc : ‖resolventTransform (semicircleReal 0 1) z_top‖ ≤ 1 :=
          norm_resolventTransform_semicircleReal_zero_one_le_one (Real.rpow_pos_of_pos hN_pos _)
        have herr : (N : ℝ) ^ (τ / 2) / ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ)) ≤ 1 := by
          have hNτ : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) = (N : ℝ) ^ τ := by
            conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          rw [hNτ, div_le_one (Real.rpow_pos_of_pos hN_pos _)]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        have htri := norm_sub_norm_le
          ((N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper u - z_top • 1)⁻¹ i i)
          (resolventTransform (semicircleReal 0 1) z_top)
        linarith [hlaw_z r]
      calc imResFull ρ₀ N (x r) η E₀ (ev u)
          ≤ ((N : ℝ) ^ (-(1 : ℝ) + τ) / (η / ((N : ℝ) * ρ₀))) *
              (((N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper u - z_top • 1)⁻¹ i i)).im := hm1
        _ ≤ ((N : ℝ) ^ (-(1 : ℝ) + τ) / (η / ((N : ℝ) * ρ₀))) * 2 :=
            mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ ≤ (2 / 3 : ℝ) * M_res := by linarith [hcap_bd]
    have him_blk_bd (r : Fin k) :
        imResBlk ρ₀ N K (x r) η E₀ (fun j ↦ ev u (blockIdx (le_of_lt haK_lt) j)) ≤
          (2 / 3 : ℝ) * M_res :=
      (imResBlk_le_imResFull hρ₀.le hη.le haK_lt.le (x r) E₀ (ev u)).trans (him_bd r)
    have hdiff_r (r : Fin k) :
        |imResFull ρ₀ N (x r) η E₀ (ev u) -
          smoothCap M_res (imResBlk ρ₀ N K (x r) η E₀
            (fun j ↦ ev u (blockIdx (le_of_lt haK_lt) j)))| ≤
          C_tail * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [smoothCap_eq_self hM_res_pos ((him_blk_bd r).trans (by linarith))]
      exact htail_all hN_tail' hτ_pos (hτ_le.trans (by norm_num)) haK_lt (x r) (hx r) (ev u) hurig
    rw [hf_eq u, fullResProd_def]
    dsimp only [g]
    rw [blockResProd_def]
    have hprod := abs_prod_sub_prod_le_of_bd'
      (fun r ↦ imResFull ρ₀ N (x r) η E₀ (ev u))
      (fun r ↦ smoothCap M_res (imResBlk ρ₀ N K (x r) η E₀
        (fun j ↦ ev u (blockIdx (le_of_lt haK_lt) j))))
      hM_res_pos.le (by dsimp only [C_tail]; positivity)
      (fun r ↦ by
        rw [abs_of_nonneg (imResFull_nonneg hρ₀.le hη.le N (x r) E₀ (ev u))]
        exact (him_bd r).trans (by linarith))
      (fun r ↦ by
        rw [smoothCap_eq_self hM_res_pos ((him_blk_bd r).trans (by linarith)),
          abs_of_nonneg (imResBlk_nonneg hρ₀.le hη.le N K (x r) E₀ _)]
        exact (him_blk_bd r).trans (by linarith))
      hdiff_r
    have hpow_M : M_res ^ (k - 1) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have h1 : M_res ^ (k - 1) ≤ M_res ^ k :=
        pow_le_pow_right₀ hM_res_ge1 (Nat.sub_le k 1)
      have h2 : M_res ^ k = (N : ℝ) ^ (5 * (k : ℝ) * τ) := by
        dsimp only [M_res]
        rw [← Real.rpow_natCast ((N : ℝ) ^ (5 * τ)) k, ← Real.rpow_mul hN_pos.le]
        congr 1; ring
      have h3 : (N : ℝ) ^ (5 * (k : ℝ) * τ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc M_res ^ (k - 1) * (N : ℝ) ^ (-(1 / 4 : ℝ))
          ≤ M_res ^ k * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
        _ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := h2 ▸ h3
    calc _ ≤ (k : ℝ) * M_res ^ (k - 1) * (C_tail * (N : ℝ) ^ (-(1 / 4 : ℝ))) := hprod
      _ = (k : ℝ) * C_tail * (M_res ^ (k - 1) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ (k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by gcongr
  let M_out : ℝ := (((ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * (N : ℝ) ^ k)
  have hfg_out : ∀ u, |f u - g u| ≤ M_out := fun u ↦ by
    have hM_le_N : M_res ≤ (N : ℝ) := by
      dsimp only [M_res]; conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hf1 : |f u| ≤ (ρ₀ / η) ^ k * (N : ℝ) ^ k := by
      refine (hf_bd u).trans_eq ?_; rw [mul_pow]; ring
    have hg1 : |g u| ≤ (4 / 3 : ℝ) ^ k * (N : ℝ) ^ k := by
      refine (hg_bd u).trans ?_; rw [mul_pow]; gcongr
    calc |f u - g u| ≤ |f u| + |g u| := abs_sub _ _
      _ ≤ M_out := by dsimp only [M_out]; linarith
  have hM_out_nn : 0 ≤ M_out := by dsimp only [M_out]; positivity
  have hmaj : ∀ u, |f u - g u| ≤
      (k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) +
        Ω_rigᶜ.indicator (fun _ ↦ M_out) u := fun u ↦ by
    by_cases hu : u ∈ Ω_rig
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), add_zero]
      exact hfg_rig u hu
    · rw [Set.indicator_of_mem hu]
      exact (hfg_out u).trans (le_add_of_nonneg_left (by dsimp only [C_tail]; positivity))
  have hint_ind : Integrable (Ω_rigᶜ.indicator (fun _ ↦ M_out)) (Measure.pi ν) :=
    (integrable_const M_out).indicator hΩ_meas.compl
  have hint_rhs : Integrable (fun u ↦ (k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) +
      Ω_rigᶜ.indicator (fun _ ↦ M_out) u) (Measure.pi ν) :=
    (integrable_const _).add hint_ind
  have hout_le : M_out * (Measure.pi ν).real Ω_rigᶜ ≤
      ((ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hΩ_prob hM_out_nn
    have hNk : (N : ℝ) ^ k * (N : ℝ) ^ (-((k : ℝ) + 5)) = (N : ℝ) ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hN_pos]; congr 1; ring
    have hN5 : (N : ℝ) ^ (-(5 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    calc M_out * (Measure.pi ν).real Ω_rigᶜ
        ≤ (((ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * (N : ℝ) ^ k) *
            (N : ℝ) ^ (-((k : ℝ) + 5)) := h1
      _ = ((ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * ((N : ℝ) ^ k * (N : ℝ) ^ (-((k : ℝ) + 5))) := by
          ring
      _ ≤ ((ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [hNk]; gcongr
  have hC_le : ((k : ℝ) * C_tail + (ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) ≤ C := by
    dsimp only [C]; linarith
  calc |(∫ u, f u ∂(Measure.pi ν)) - ∫ u, g u ∂(Measure.pi ν)|
      = |∫ u, (f u - g u) ∂(Measure.pi ν)| := by rw [integral_sub hf_int hg_int]
    _ ≤ ∫ u, |f u - g u| ∂(Measure.pi ν) := abs_integral_le_integral_abs
    _ ≤ ∫ u, ((k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) +
          Ω_rigᶜ.indicator (fun _ ↦ M_out) u) ∂(Measure.pi ν) :=
        integral_mono (hf_int.sub hg_int).abs hint_rhs hmaj
    _ = (k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) +
          M_out * (Measure.pi ν).real Ω_rigᶜ := by
        rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ,
          one_smul, integral_indicator hΩ_meas.compl, setIntegral_const, smul_eq_mul,
          mul_comm M_out]
    _ ≤ (k : ℝ) * C_tail * (N : ℝ) ^ (-(1 / 5 : ℝ)) +
          ((ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
        add_le_add le_rfl hout_le
    _ = ((k : ℝ) * C_tail + (ρ₀ / η) ^ k + (4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        ring
    _ ≤ C * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        gcongr

/-- **GOE block truncation**: replaces `𝔼_{GOE(N)}[bulkResolventProd]` by the block expectation
`𝔼_{goeEigenvalueMeasure N}[blockResProd]` with cap `M_res = N^{5τ}` up to `O(N^{-1/5})`. -/
theorem abs_integral_goe_bulkResolventProd_sub_blockResProd_le
    {E₀ R η τ : ℝ} {k : ℕ}
    (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hkτ : (k : ℝ) * τ ≤ 1 / 1000) :
    ∃ (N₀ : ℕ) (C : ℝ), 16 ^ 4 ≤ N₀ ∧ 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀
      let K := centeredBlockK (3 / 4) (1 / 4) N
      let M_res := (N : ℝ) ^ (5 * τ)
      let ρ₀ := stdSemicircleDensity E₀
      ∃ hN : a + K < N, ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        |(∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η)
              (gaussianEnsemble 1 N g) ∂(gaussianMatrixMeasure N)) -
         (∫ ev, blockResProd ρ₀ N K k x η M_res E₀
              (fun j ↦ ev (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N))| ≤
          C * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨N₀, C, hN₀_16, hC_pos, hmain⟩ :=
    abs_integral_bulkResolventProd_sub_blockResProd_le_of_subgaussian_pi
      (c₁ := 1) (c₂ := 2) (c₃ := 1) (C_K := 2) zero_lt_one (by norm_num) zero_le_one (by norm_num)
      hE₀ hR hη hτ_pos hτ_le hkτ
  refine ⟨N₀, C, hN₀_16, hC_pos, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hrow (i : Fin N) :
      |∑ j : Fin N, (∫ r, r ^ 2 ∂(goeEntryMeasure N (upperIdx i j))) - 1| ≤ 1 / (N : ℝ) := by
    have hsum : ∑ j : Fin N, ∫ r, r ^ 2 ∂(goeEntryMeasure N (upperIdx i j)) =
        ((N : ℝ) + 1) / (N : ℝ) := by
      have hterm (j : Fin N) :
          ∫ r, r ^ 2 ∂(goeEntryMeasure N (upperIdx i j)) =
            1 / (N : ℝ) + if j = i then 1 / (N : ℝ) else 0 := by
        rw [integral_sq_goeEntryMeasure]
        have heq : (upperIdx i j).1.1 = (upperIdx i j).1.2 ↔ j = i := by
          rw [upperIdx_def]; split_ifs with h
          · exact ⟨fun he ↦ he.symm, fun he ↦ he.symm⟩
          · exact ⟨fun he ↦ he, fun he ↦ he⟩
        simp only [heq]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hN_pos.ne']
    rw [hsum, show ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) by field_simp [hN_pos.ne']; ring,
      abs_of_pos (by positivity)]
  obtain ⟨haK_lt, hbd⟩ := hmain N hN (goeEntryMeasure N) (K_sg := Real.toNNReal (2 / (N : ℝ)))
    (fun e ↦ hasSubgaussianMGF_goeEntryMeasure N e)
    (fun e ↦ integral_goeEntryMeasure N e)
    (fun i j hij ↦ by
      rw [integral_sq_goeEntryMeasure]
      have hne : (upperIdx i j).1.1 ≠ (upperIdx i j).1.2 := by
        rw [upperIdx_def]; split_ifs <;> [exact hij; exact hij.symm]
      simp [hne])
    (fun i j ↦ by
      rw [integral_sq_goeEntryMeasure]; split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le)
    hrow
    (by rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hN_pos.ne']; exact le_rfl)
  refine ⟨haK_lt, fun x hx ↦ ?_⟩
  let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E₀
  let K := centeredBlockK (3 / 4) (1 / 4) N
  let M_res := (N : ℝ) ^ (5 * τ)
  let ρ₀ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE₀
  have hz_im : ∀ r, 0 < (bulkScaledZ E₀ N (x r) η).im := fun r ↦ by
    rw [bulkScaledZ_im]; positivity
  let hPart : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun M ↦
    (1 / 2 : ℂ) • (M + Mᴴ)
  have hhPart_herm : ∀ M, (hPart M).IsHermitian := fun M ↦ by
    ext i j; simp [hPart, Matrix.conjTranspose_apply, add_comm]
  have hhPart_cont : Continuous hPart := by
    refine (continuous_const (y := (1 / 2 : ℂ))).smul (continuous_id.add ?_)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hhPart_self : ∀ {M : Matrix (Fin N) (Fin N) ℂ}, M.IsHermitian → hPart M = M :=
    fun {M} hM ↦ by
      dsimp only [hPart]
      rw [hM.eq, ← two_smul ℂ M, smul_smul]
      simp
  let fM : Matrix (Fin N) (Fin N) ℂ → ℝ := fun M ↦
    bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (hPart M)
  have hfM_cont : Continuous fM := by
    let hH : Matrix (Fin N) (Fin N) ℂ → {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} :=
      fun M ↦ ⟨hPart M, hhPart_herm M⟩
    have hhH : Continuous hH := Continuous.subtype_mk hhPart_cont hhPart_herm
    exact (continuous_bulkResolventProd_hermitian (N := N) hz_im).comp hhH
  have hfM_eq : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian),
      fM M = bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) M := fun M hM ↦ by
    dsimp only [fM]; rw [hhPart_self hM]
  have hgoe1 :
      ∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (gaussianEnsemble 1 N g)
          ∂(gaussianMatrixMeasure N) =
        ∫ u, bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (symMatrixOfUpper u)
          ∂(Measure.pi (goeEntryMeasure N)) := by
    calc ∫ g, bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (gaussianEnsemble 1 N g)
            ∂(gaussianMatrixMeasure N)
        = ∫ g, fM (gaussianEnsemble 1 N g) ∂(gaussianMatrixMeasure N) :=
          integral_congr_ae (ae_of_all _ fun g ↦
            (hfM_eq _ (isHermitian_gaussianEnsemble 1 N g)).symm)
      _ = ∫ u, fM (symMatrixOfUpper u) ∂(Measure.pi (goeEntryMeasure N)) :=
          integral_gaussianEnsemble_one_eq_pi hN1 hfM_cont.stronglyMeasurable
      _ = ∫ u, bulkResolventProd (fun r ↦ bulkScaledZ E₀ N (x r) η) (symMatrixOfUpper u)
            ∂(Measure.pi (goeEntryMeasure N)) :=
          integral_congr_ae (ae_of_all _ fun u ↦
            hfM_eq _ (isHermitian_symMatrixOfUpper u))
  have hgoe2 :
      ∫ ev, blockResProd ρ₀ N K k x η M_res E₀ (fun j ↦ ev (blockIdx (le_of_lt haK_lt) j))
          ∂(goeEigenvalueMeasure N) =
        ∫ u, blockResProd ρ₀ N K k x η M_res E₀
          (fun j ↦ (isHermitian_symMatrixOfUpper u).eigenvalues₀
            ((blockIdx (le_of_lt haK_lt) j).rev.cast (Fintype.card_fin N).symm))
          ∂(Measure.pi (goeEntryMeasure N)) := by
    let evMap : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → Fin N → ℝ := fun u i ↦
      (isHermitian_symMatrixOfUpper u).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)
    have hev_cont : Continuous evMap :=
      continuous_pi fun i ↦ (continuous_apply _).comp
        (Matrix.continuous_eigenvalues₀.comp
          (Continuous.subtype_mk (continuous_symMatrixOfUpper N) isHermitian_symMatrixOfUpper))
    have hF_cont : Continuous (fun ev : Fin N → ℝ ↦
        blockResProd ρ₀ N K k x η M_res E₀ (fun j ↦ ev (blockIdx (le_of_lt haK_lt) j))) :=
      ((continuous_blockResProd ρ₀ N K k x hη.ne' (by positivity : M_res ≠ 0)).comp
        (continuous_const.prodMk continuous_id)).comp
        (continuous_pi fun j ↦ continuous_apply _)
    rw [← map_complexIncreasingEigenvalues_goeEntry hN1,
      integral_map hev_cont.measurable.aemeasurable hF_cont.measurable.aestronglyMeasurable]
  rw [hgoe1, hgoe2]
  exact hbd x hx

end PaperLib.ProbabilityTheory
