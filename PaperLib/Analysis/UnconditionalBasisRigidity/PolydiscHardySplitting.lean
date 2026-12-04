/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyUtap
public import PaperLib.Analysis.UnconditionalBasisRigidity.Subprojective

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCancel
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyFredholm
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyProj
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.OrderIsoNat

/-!
# Albiac–Ansorena–Wojtaszczyk Direct-Sum Splitting for `PolydiscHardy p d × Y`

This module proves the Albiac–Ansorena–Wojtaszczyk (2021) unconditional-basis splitting theorem
for `PolydiscHardy p d × Y` (`0 < p < 1`, `1 ≤ d`, `𝕜 ∈ {ℝ, ℂ}`, `Y` a subprojective Banach space
with `HasUTAPQuasiUnconditionalBasis 𝕜 Y`):

1. **Local convexity of `Z_B`** (`local_convexity_Z_B`): splitting `ℕ` into
   `A := {n | 1/2 ≤ ‖ez n (z_n.1, 0)‖}` and `B := Aᶜ`, the degree-2 Rademacher contraction on
   `PolydiscHardy p d` and `Y` yields a uniform finite-sum triangle inequality on `Z_B = Q_B.range`.
2. **Strict singularity of `U_Y = P_Y ∘ Q_A ∘ I_Y`** (`isStrictlySingular_U_Y`): subprojectivity
   of `Y`, $\ell^r$-domination of `(z_n)_{n ∈ A}`, and
   `moduleFinite_of_complemented_convex_in_lr_basis` prevent `U_Y` from being bounded below on any
   closed infinite-dimensional subspace of `Y`.
3. **Fredholm splitting, shears, index transfer, and cancellation**
   (`exists_splitting_partition_equiv`): Fredholm index `0` of `id_Y - U_Y = T_Y ∘ S_Y` yields
   finite-dimensional `F_Y` and `T_Y.ker`, continuous linear shears
   `Z_B × F_Y ≃L[𝕜] Y × T_Y.ker` and `Z_A × T_Y.ker ≃L[𝕜] X × F_Y`, finite index transfer to an
   infinite partition `ℕ = A' ⊔ A'ᶜ`, and TVS cancellation giving `Z_{A'} ≃L[𝕜] X` and
   `Z_{A'ᶜ} ≃L[𝕜] Y`.
4. **UTAP conclusion** (`albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod_proof`):
   intrinsic UTAP on `PolydiscHardy p d` and `Y` yields a global permutation equivalencing any
   normalized quasi-unconditional basis of `PolydiscHardy p d × Y` with the interleaved basis.
-/

public section

open Filter Finset Set Topology
open PolydiscHardyCombinatorics PolydiscHardyExpansion PolydiscHardyPacking
open PolydiscHardyCopy PolydiscHardyUtap PolydiscHardyProj

namespace PolydiscHardySplitting

private lemma prod_isQuasiNormedSpace.{u}
    (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p ≤ 1)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    NormedSpace.IsQuasiNormedSpace 𝕜 (PolydiscHardy p d × Y)
      (max ((2 : ℝ) ^ (1 / p - 1)) 1) :=
  (polydiscHardy_isQuasiNormedSpace 𝕜 d hp1).prod
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 Y)

/-! ### Section 1: Local Convexity of `Z_B` -/

private lemma local_convexity_Z_B.{u}
    (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    [ContinuousSMul 𝕜 (PolydiscHardy p d)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {z : ℕ → PolydiscHardy p d × Y} {ez : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜)}
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    (B : Set ℕ) (hB_diag : ∀ n ∈ B, (1 / 2 : ℝ) ≤ ‖ez n (0, (z n).2)‖) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (m : ℕ) (v : Fin m → (basisProj (prod_isQuasiNormedSpace 𝕜 d hp1.le Y) hz B).range),
        ‖∑ r : Fin m, (v r : PolydiscHardy p d × Y)‖ ≤
          C_B * ∑ r : Fin m, ‖(v r : PolydiscHardy p d × Y)‖ := by
  classical
  have hp0 : 0 < p := Fact.out
  have hp2 : p < 2 := by linarith
  have hX := polydiscHardy_isQuasiNormedSpace 𝕜 d hp1.le
  have hZ := prod_isQuasiNormedSpace 𝕜 d hp1.le Y
  set KZ : ℝ := max ((2 : ℝ) ^ (1 / p - 1)) 1
  have hKZ_pos : 0 < KZ := zero_lt_one.trans_le hZ.one_le
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨_, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
  set K_p : ℝ := (27 : ℝ) ^ ((2 - p) / (2 * p))
  have hKp_ge1 : 1 ≤ K_p :=
    Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) (by positivity))
  have hKp_pos : 0 < K_p := zero_lt_one.trans_le hKp_ge1
  refine ⟨KZ * K_p * (2 * Kz ^ 2), by positivity, fun m v ↦ ?_⟩
  let V : PolydiscHardy p d × Y := ∑ r : Fin m, (v r : PolydiscHardy p d × Y)
  have hV_mem : V ∈ (basisProj hZ hz B).range := Submodule.sum_mem _ fun r _ ↦ (v r).2
  have hV_sum : HasSum (B.indicator fun n ↦ ez n V • z n) V := by
    simpa [(mem_range_basisProj_iff hZ hz B V).mp hV_mem] using hasSum_basisProj hZ hz B V
  have hpartial : ∀ F₀ : Finset ℕ,
      ‖∑ n ∈ F₀, B.indicator (fun n ↦ ez n V • z n) n‖ ≤
        K_p * (2 * Kz ^ 2) * ∑ r : Fin m, ‖(v r : PolydiscHardy p d × Y)‖ := fun F₀ ↦ by
    let F : Finset ℕ := F₀.filter (· ∈ B)
    have hsum_eq : (∑ n ∈ F₀, B.indicator (fun n ↦ ez n V • z n) n) =
        ∑ n ∈ F, ez n V • z n := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn : n ∈ B <;> simp [hn]
    rw [hsum_eq]
    let w₀ : PolydiscHardy p d × Y := ∑ n ∈ F, ez n V • z n
    let d_coeff : F → 𝕜 := fun i ↦ ez i.1 (0, (z i.1).2)
    have hd_ge : ∀ i : F, (1 / 2 : ℝ) ≤ ‖d_coeff i‖ := fun i ↦
      hB_diag i.1 (Finset.mem_filter.mp i.2).2
    have hd_ne : ∀ i : F, d_coeff i ≠ 0 := fun i h0 ↦ by
      have := hd_ge i; rw [h0, norm_zero] at this; linarith
    have hd_inv_le : ∀ i : F, ‖(d_coeff i)⁻¹‖ ≤ 2 := fun i ↦ by
      rw [norm_inv]
      have hpos : 0 < ‖d_coeff i‖ := norm_pos_iff.mpr (hd_ne i)
      rw [inv_le_comm₀ hpos zero_lt_two]
      simpa [one_div] using hd_ge i
    let g : F → F → PolydiscHardy p d × Y := fun i j ↦
      (ez i.1 (0, ((d_coeff j)⁻¹ * ez j.1 V) • (z j.1).2)) • z i.1
    have hdiag : ∑ i : F, g i i = w₀ := by
      have hterm : ∀ i : F, g i i = ez i.1 V • z i.1 := fun i ↦ by
        dsimp only [g]
        have hpair : ((0 : PolydiscHardy p d), ((d_coeff i)⁻¹ * ez i.1 V) • (z i.1).2) =
            ((d_coeff i)⁻¹ * ez i.1 V) • ((0 : PolydiscHardy p d), (z i.1).2) := by
          ext <;> simp
        rw [hpair, map_smul, smul_eq_mul]
        have hcancel : (d_coeff i)⁻¹ * ez i.1 V * d_coeff i = ez i.1 V := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (hd_ne i), one_mul]
        change ((d_coeff i)⁻¹ * ez i.1 V * d_coeff i) • z i.1 = ez i.1 V • z i.1
        rw [hcancel]
      simp_rw [hterm]
      exact Finset.sum_coe_sort F (fun n ↦ ez n V • z n)
    set B_rhs : ℝ := 2 * Kz ^ 2 * ∑ r : Fin m, ‖(v r : PolydiscHardy p d × Y)‖
    have hBrhs_nn : 0 ≤ B_rhs :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ hZ.norm_nonneg _)
    have hW_bound : ∀ ε : F → Bool,
        ‖w₀ + ∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0‖ ≤
          B_rhs := by
      intro ε
      let y_ε : Y :=
        ∑ j : F, (((radSign (ε j) : ℝ) : 𝕜) * (d_coeff j)⁻¹ * ez j.1 V) • (z j.1).2
      let W_ε : PolydiscHardy p d × Y :=
        ∑ i : F, (((radSign (ε i) : ℝ) : 𝕜) * ez i.1 (0, y_ε)) • z i.1
      have hW_eq : W_ε = w₀ + ∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0 := by
        have hexp : ∀ i : F,
            (((radSign (ε i) : ℝ) : 𝕜) * ez i.1 (0, y_ε)) • z i.1 =
              ∑ j : F, ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j := fun i ↦ by
          have hy_pair : ((0 : PolydiscHardy p d), y_ε) =
              ∑ j : F, (((radSign (ε j) : ℝ) : 𝕜) •
                ((0 : PolydiscHardy p d), ((d_coeff j)⁻¹ * ez j.1 V) • (z j.1).2)) := by
            apply Prod.ext
            · rw [Prod.fst_sum]; simp
            · rw [Prod.snd_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Prod.smul_snd, smul_smul, mul_assoc]
          rw [hy_pair, map_sum, Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, RCLike.ofReal_mul, smul_smul]
          congr 1; ring
        have hW_double : W_ε =
            ∑ i : F, ∑ j : F, ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j :=
          Finset.sum_congr rfl fun i _ ↦ hexp i
        rw [hW_double, ← hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsplit_j : (∑ j : F, ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j) =
            ((radSign (ε i) * radSign (ε i) : ℝ) : 𝕜) • g i i +
              ∑ j ∈ Finset.univ.erase i,
                ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hsq : radSign (ε i) * radSign (ε i) = 1 := radSign_mul_self (ε i)
        rw [hsplit_j, hsq, RCLike.ofReal_one, one_smul]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext j; simp [ne_comm]
      rw [← hW_eq]
      have h1 : ‖W_ε‖ ≤ Kz * ‖y_ε‖ := by
        let β : ℕ → 𝕜 := fun n ↦ if h : n ∈ F then ((radSign (ε ⟨n, h⟩) : ℝ) : 𝕜) else 0
        have hW_rew : W_ε = ∑ n ∈ F, (β n * ez n (0, y_ε)) • z n := by
          dsimp only [W_ε]
          rw [← Finset.sum_coe_sort F (fun n ↦ (β n * ez n (0, y_ε)) • z n)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [β, i.2]
        have hβ : ∀ n ∈ F, ‖β n‖ ≤ 1 := fun n hn ↦ by
          simp only [β, dite_eq_left hn, RCLike.norm_ofReal, abs_radSign, le_refl]
        rw [hW_rew]
        have hbd := hKz ((0 : PolydiscHardy p d), y_ε) F β hβ
        have hpair_norm : ‖((0 : PolydiscHardy p d), y_ε)‖ = ‖y_ε‖ := by
          rw [Prod.norm_def, hX.norm_zero, max_eq_right (norm_nonneg y_ε)]
        rwa [hpair_norm] at hbd
      have h2 : ‖y_ε‖ ≤ 2 * Kz * ∑ r : Fin m, ‖(v r : PolydiscHardy p d × Y)‖ := by
        have hy_swap : y_ε =
            ∑ r : Fin m, ∑ j : F,
              (((radSign (ε j) : ℝ) : 𝕜) * (d_coeff j)⁻¹ *
                ez j.1 (v r : PolydiscHardy p d × Y)) • (z j.1).2 := by
          have hexp_j : ∀ j : F,
              (((radSign (ε j) : ℝ) : 𝕜) * (d_coeff j)⁻¹ * ez j.1 V) • (z j.1).2 =
                ∑ r : Fin m,
                  (((radSign (ε j) : ℝ) : 𝕜) * (d_coeff j)⁻¹ *
                    ez j.1 (v r : PolydiscHardy p d × Y)) • (z j.1).2 := by
            intro j; dsimp only [V]; rw [map_sum, Finset.mul_sum, Finset.sum_smul]
          calc
            y_ε = ∑ j : F, ∑ r : Fin m,
                (((radSign (ε j) : ℝ) : 𝕜) * (d_coeff j)⁻¹ *
                  ez j.1 (v r : PolydiscHardy p d × Y)) • (z j.1).2 :=
              Finset.sum_congr rfl fun j _ ↦ hexp_j j
            _ = _ := Finset.sum_comm
        rw [hy_swap, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        let γ : ℕ → 𝕜 := fun n ↦
          if h : n ∈ F then ((radSign (ε ⟨n, h⟩) : ℝ) : 𝕜) * (d_coeff ⟨n, h⟩)⁻¹ else 0
        have hγ : ∀ n ∈ F, ‖γ n‖ ≤ 2 := fun n hn ↦ by
          simp only [γ, dite_eq_left hn, norm_mul, RCLike.norm_ofReal, abs_radSign, one_mul]
          exact hd_inv_le ⟨n, hn⟩
        let u_r : PolydiscHardy p d × Y :=
          ∑ n ∈ F, (γ n * ez n (v r : PolydiscHardy p d × Y)) • z n
        have hu_r_snd : u_r.2 =
            ∑ j : F, (((radSign (ε j) : ℝ) : 𝕜) * (d_coeff j)⁻¹ *
              ez j.1 (v r : PolydiscHardy p d × Y)) • (z j.1).2 := by
          dsimp only [u_r]
          rw [Prod.snd_sum,
            ← Finset.sum_coe_sort F
              (fun n ↦ ((γ n * ez n (v r : PolydiscHardy p d × Y)) • z n).2)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [γ, j.2]
        rw [← hu_r_snd]
        have hsnd_le : ‖u_r.2‖ ≤ ‖u_r‖ := le_max_right _ _
        have hu_le : ‖u_r‖ ≤ 2 * Kz * ‖(v r : PolydiscHardy p d × Y)‖ := by
          have hhalf : u_r = (2 : 𝕜) •
              ∑ n ∈ F, (((2 : 𝕜)⁻¹ * γ n) * ez n (v r : PolydiscHardy p d × Y)) • z n := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [smul_smul]; congr 1; ring
          have hnorm2 : ‖(2 : 𝕜)‖ = 2 := by simp
          rw [hhalf, hZ.norm_smul, hnorm2]
          have hbd := hKz (v r : PolydiscHardy p d × Y) F (fun n ↦ (2 : 𝕜)⁻¹ * γ n) fun n hn ↦ by
            rw [norm_mul, norm_inv, hnorm2]
            have := hγ n hn
            linarith
          calc
            2 * ‖∑ n ∈ F, (((2 : 𝕜)⁻¹ * γ n) * ez n (v r : PolydiscHardy p d × Y)) • z n‖
                ≤ 2 * (Kz * ‖(v r : PolydiscHardy p d × Y)‖) :=
              mul_le_mul_of_nonneg_left hbd zero_le_two
            _ = 2 * Kz * ‖(v r : PolydiscHardy p d × Y)‖ := by ring
        exact hsnd_le.trans hu_le
      calc
        ‖W_ε‖ ≤ Kz * ‖y_ε‖ := h1
        _ ≤ Kz * (2 * Kz * ∑ r : Fin m, ‖(v r : PolydiscHardy p d × Y)‖) :=
            mul_le_mul_of_nonneg_left h2 hKz_pos.le
        _ = B_rhs := by dsimp [B_rhs]; ring
    have hw1 : ‖w₀.1‖ ≤ K_p * B_rhs := by
      refine norm_le_of_deg2_rademacher_polydiscHardy (𝕜 := 𝕜) hp2 w₀.1 (fun i j ↦ (g i j).1)
        hBrhs_nn fun ε ↦ ?_
      have hfst : (w₀ + ∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0).1 =
          w₀.1 + ∑ i : F, ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • (g i j).1 else 0 := by
        simp only [Prod.fst_add, Prod.fst_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i ≠ j <;> simp [hij]
      rw [← hfst]
      exact (le_max_left _ _).trans (hW_bound ε)
    have hw2 : ‖w₀.2‖ ≤ K_p * B_rhs := by
      have h2_le : ‖w₀.2‖ ≤ B_rhs := by
        refine norm_le_of_deg2_rademacher_normed (𝕜 := 𝕜) w₀.2 (fun i j ↦ (g i j).2) fun ε ↦ ?_
        have hsnd : (w₀ + ∑ i : F, ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0).2 =
            w₀.2 + ∑ i : F, ∑ j : F,
              if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • (g i j).2 else 0 := by
          simp only [Prod.snd_add, Prod.snd_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i ≠ j <;> simp [hij]
        rw [← hsnd]
        exact (le_max_right _ _).trans (hW_bound ε)
      exact h2_le.trans (by simpa using mul_le_mul_of_nonneg_right hKp_ge1 hBrhs_nn)
    calc
      ‖w₀‖ = max ‖w₀.1‖ ‖w₀.2‖ := Prod.norm_def _
      _ ≤ K_p * B_rhs := max_le hw1 hw2
      _ = K_p * (2 * Kz ^ 2) * ∑ r : Fin m, ‖(v r : PolydiscHardy p d × Y)‖ := by
            dsimp [B_rhs]; ring
  simpa [V, mul_assoc] using PolydiscHardyCancel.norm_le_of_hasSum_quasi hZ hV_sum hpartial

/-! ### Section 2: Strict Singularity of `U_Y = P_Y ∘ Q_A ∘ I_Y` -/

private lemma isStrictlySingular_U_Y.{u}
    (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    [ContinuousSMul 𝕜 (PolydiscHardy p d)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hsub : NormedSpace.IsSubprojective 𝕜 Y)
    {z : ℕ → PolydiscHardy p d × Y} {ez : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜)}
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    (A : Set ℕ) (hA_diag : ∀ n ∈ A, (1 / 2 : ℝ) ≤ ‖ez n ((z n).1, 0)‖) :
    PolydiscHardyFredholm.IsStrictlySingular
      (((ContinuousLinearMap.snd 𝕜 (PolydiscHardy p d) Y).comp
        (basisProj (prod_isQuasiNormedSpace 𝕜 d hp1.le Y) hz A)).comp
        (ContinuousLinearMap.inr 𝕜 (PolydiscHardy p d) Y)) := by
  classical
  have hp0 : 0 < p := Fact.out
  have hZ := prod_isQuasiNormedSpace 𝕜 d hp1.le Y
  let Q_A : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d × Y := basisProj hZ hz A
  let U_Y : Y →L[𝕜] Y :=
    ((ContinuousLinearMap.snd 𝕜 (PolydiscHardy p d) Y).comp Q_A).comp
      (ContinuousLinearMap.inr 𝕜 (PolydiscHardy p d) Y)
  rw [PolydiscHardyFredholm.isStrictlySingular_iff]
  intro M hM_closed hM_inf ⟨c, hc, hbd⟩
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let f : M →L[𝕜] Y := U_Y.domRestrict M
  have hf_anti : AntilipschitzWith (Real.toNNReal c⁻¹) f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    have h1 := hbd (x - y)
    calc
      ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖f (x - y)‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  have hf_clemb : Topology.IsClosedEmbedding f := hf_anti.isClosedEmbedding f.uniformContinuous
  let M' : Submodule 𝕜 Y := f.range
  have hM'_closed : IsClosed (M' : Set Y) := hf_clemb.isClosed_range
  let eU_lin : M ≃ₗ[𝕜] M' := LinearEquiv.ofInjective f.toLinearMap hf_clemb.injective
  have heU_inv_bd : ∀ y : M', ‖eU_lin.symm y‖ ≤ c⁻¹ * ‖y‖ := fun y ↦ by
    have h1 := hbd (eU_lin.symm y)
    have hfeq : f (eU_lin.symm y) = (y : Y) := congrArg Subtype.val (eU_lin.apply_symm_apply y)
    change c * ‖eU_lin.symm y‖ ≤ ‖f (eU_lin.symm y)‖ at h1
    rw [hfeq] at h1
    calc
      ‖eU_lin.symm y‖ = c⁻¹ * (c * ‖eU_lin.symm y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  let eU : M ≃L[𝕜] M' :=
    { eU_lin with
      continuous_toFun := continuous_induced_rng.mpr f.continuous
      continuous_invFun := (eU_lin.symm.toLinearMap.mkContinuous c⁻¹ heU_inv_bd).continuous }
  have hM'_inf : ¬ Module.Finite 𝕜 M' := fun _ ↦
    hM_inf (Module.Finite.equiv eU.symm.toLinearEquiv)
  obtain ⟨N', hN'M', _, hN'_inf, ⟨P_N', hPN'⟩⟩ :=
    NormedSpace.isSubprojective_iff.mp hsub M' hM'_closed hM'_inf
  let Q_A_onto : PolydiscHardy p d × Y →L[𝕜] Q_A.range :=
    Q_A.codRestrict Q_A.range fun w ↦ ⟨w, rfl⟩
  let incl : N' →L[𝕜] M' :=
    ⟨Submodule.inclusion hN'M', continuous_induced_rng.mpr continuous_subtype_val⟩
  let J₀ : N' →L[𝕜] Q_A.range :=
    Q_A_onto.comp ((ContinuousLinearMap.inr 𝕜 (PolydiscHardy p d) Y).comp
      (M.subtypeL.comp (eU.symm.toContinuousLinearMap.comp incl)))
  let R₀ : Q_A.range →L[𝕜] N' :=
    P_N'.comp ((ContinuousLinearMap.snd 𝕜 (PolydiscHardy p d) Y).comp Q_A.range.subtypeL)
  have hR₀J₀ : ∀ y : N', R₀ (J₀ y) = y := fun y ↦ by
    have hval : (J₀ y : PolydiscHardy p d × Y).2 = (y : Y) := by
      change U_Y (eU.symm (incl y) : Y) = (y : Y)
      exact congrArg Subtype.val (eU.apply_symm_apply (incl y))
    change P_N' (J₀ y : PolydiscHardy p d × Y).2 = y
    rw [hval]
    exact hPN' y
  have hJ₀_inj : Function.Injective J₀ := Function.LeftInverse.injective hR₀J₀
  by_cases hA_fin : A.Finite
  · have : Module.Finite 𝕜 Q_A.range := basisProj_range_finite hZ hz hA_fin
    exact hN'_inf (Module.Finite.of_injective J₀.toLinearMap hJ₀_inj)
  · have hA_inf : A.Infinite := hA_fin
    let eA : ℕ ≃ A := (@Nat.Subtype.orderIsoOfNat A hA_inf.to_subtype).toEquiv
    let E_A := SubspaceCopy Q_A.range
    have hEA := subspaceCopy_isQuasiNormedSpace hZ Q_A.range
    have hN'_qn := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 N'
    let J : N' →L[𝕜] E_A := (subspaceCopyEquiv Q_A.range).symm.toContinuousLinearMap.comp J₀
    let R : E_A →L[𝕜] N' := R₀.comp (subspaceCopyEquiv Q_A.range).toContinuousLinearMap
    have hRJ : ∀ y : N', R (J y) = y := fun y ↦ hR₀J₀ y
    let N_A : Submodule 𝕜 E_A := J.range
    let P_NA : E_A →L[𝕜] N_A := (J.comp R).codRestrict N_A fun w ↦ ⟨R w, rfl⟩
    have hP_NA : ∀ w : N_A, P_NA w = w := fun w ↦ by
      obtain ⟨y, hy⟩ := w.2
      change J y = w.1 at hy
      apply Subtype.ext
      change J (R w.1) = w.1
      rw [← hy, hRJ y]
    obtain ⟨C_J, hCJ_pos, hCJ_bd⟩ := hN'_qn.exists_pos_hasQuasiOpBound hEA J
    obtain ⟨_, hCJ⟩ := (NormedSpace.hasQuasiOpBound_iff J C_J).mp hCJ_bd
    obtain ⟨C_R, hCR_pos, hCR_bd⟩ := hEA.exists_pos_hasQuasiOpBound hN'_qn R
    obtain ⟨_, hCR⟩ := (NormedSpace.hasQuasiOpBound_iff R C_R).mp hCR_bd
    have hconv_NA : ∀ (m : ℕ) (u : Fin m → N_A),
        ‖∑ k : Fin m, (u k : E_A)‖ ≤ (C_J * C_R) * ∑ k : Fin m, ‖(u k : E_A)‖ := fun m u ↦ by
      have hsum_eq : (∑ k : Fin m, (u k : E_A)) = J (∑ k : Fin m, R (u k : E_A)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        obtain ⟨y, hy⟩ := (u k).2
        change J y = (u k : E_A) at hy
        rw [← hy, hRJ y]
      rw [hsum_eq]
      calc
        ‖J (∑ k : Fin m, R (u k : E_A))‖
            ≤ C_J * ‖∑ k : Fin m, R (u k : E_A)‖ := hCJ _
        _ ≤ C_J * ∑ k : Fin m, ‖R (u k : E_A)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hCJ_pos.le
        _ ≤ C_J * ∑ k : Fin m, (C_R * ‖(u k : E_A)‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hCR _) hCJ_pos.le
        _ = (C_J * C_R) * ∑ k : Fin m, ‖(u k : E_A)‖ := by rw [← Finset.mul_sum]; ring
    set r₀ : ℝ := (p + 1) / 2
    have hr₀_gt : p < r₀ := by dsimp [r₀]; linarith
    have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
    have hr₀_pos : 0 < r₀ := hp0.trans hr₀_gt
    obtain ⟨C_r, hCr_pos, hlr_A⟩ :=
      exists_sum_norm_rpow_le_of_diagonal_factor 𝕜 (p := p) (r := r₀) d hp1 hd hr₀_gt hz
        (ContinuousLinearMap.fst 𝕜 (PolydiscHardy p d) Y)
        (ContinuousLinearMap.inl 𝕜 (PolydiscHardy p d) Y) A (c₀ := 1 / 2)
        (by norm_num) hA_diag
    have hlr_EA : ∀ (F : Finset ℕ) (a : ℕ → 𝕜),
        (∑ k ∈ F, ‖a k‖ ^ r₀) ^ (1 / r₀) ≤
          C_r * ‖∑ k ∈ F, a k •
            (⟨⟨z (eA k).1, by
              rw [mem_range_basisProj_iff, basisProj_basis,
                Set.indicator_of_mem (eA k).2]⟩⟩ : E_A)‖ := by
      intro F a
      let F' : Finset ℕ := F.image fun k ↦ (eA k).1
      let a' : ℕ → 𝕜 := fun n ↦ if h : n ∈ A then a (eA.symm ⟨n, h⟩) else 0
      have hinj : Set.InjOn (fun k : ℕ ↦ (eA k).1) (F : Set ℕ) :=
        fun i _ j _ h ↦ eA.injective (Subtype.ext h)
      have hF'A : (F' : Set ℕ) ⊆ A := by
        intro n hn
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
        exact (eA k).2
      have h1 := hlr_A F' a' hF'A
      have hlhs : ∑ n ∈ F', ‖a' n‖ ^ r₀ = ∑ k ∈ F, ‖a k‖ ^ r₀ := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm : (eA k).1 ∈ A := (eA k).2
        simp [a', hm]
      have hrhs : ‖∑ n ∈ F', a' n • z n‖ =
          ‖∑ k ∈ F, a k •
            (⟨⟨z (eA k).1, by
              rw [mem_range_basisProj_iff, basisProj_basis,
                Set.indicator_of_mem (eA k).2]⟩⟩ : E_A)‖ := by
        let valAdd : E_A →+ PolydiscHardy p d × Y :=
          { toFun := fun w ↦ (w.val : PolydiscHardy p d × Y)
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        change ‖∑ n ∈ F', a' n • z n‖ = ‖valAdd (∑ k ∈ F, _)‖
        rw [map_sum, Finset.sum_image hinj]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm : (eA k).1 ∈ A := (eA k).2
        simp [a', hm, valAdd]
        rfl
      rwa [hlhs, hrhs] at h1
    have hNA_fin : Module.Finite 𝕜 N_A :=
      PolydiscHardyCancel.moduleFinite_of_complemented_convex_in_lr_basis hEA
        (subspaceCopy_basis hZ hz eA) hr₀_pos hr₀_lt hCr_pos hlr_EA N_A P_NA hP_NA
        (mul_pos hCJ_pos hCR_pos) hconv_NA
    let ι : N' →ₗ[𝕜] N_A := LinearMap.rangeRestrict J.toLinearMap
    have hι_inj : Function.Injective ι := fun y₁ y₂ h ↦
      Function.LeftInverse.injective hRJ (congrArg Subtype.val h)
    exact hN'_inf (Module.Finite.of_injective ι hι_inj)

/-! ### Section 3: Fredholm Splitting, Shears, Index Transfer, and Cancellation -/

private lemma not_finite_of_normalized_basis {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E] [TopologicalSpace E]
    {u : ℕ → E} {eu : ℕ → (E →L[𝕜] 𝕜)}
    (hu : NormedSpace.IsNormalizedQuasiUnconditionalBasis u eu) :
    ¬ Module.Finite 𝕜 E := by
  intro hfin
  obtain ⟨hu_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨hbio, _, _⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu_ub
  let n : ℕ := Module.finrank 𝕜 E + 1
  have hli : LinearIndependent 𝕜 (fun i : Fin n ↦ u i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (eu i.1) hg
    rw [map_sum, map_zero] at h0
    have hsum : ∑ j : Fin n, eu i.1 (g j • u j.1) = g i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, hbio, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_smul, hbio, ite_eq_right (fun h ↦ hji (Fin.ext h.symm)), smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hsum.symm.trans h0
  have hle := hli.fintype_card_le_finrank
  simp [n] at hle

private lemma exists_splitting_partition_equiv.{u}
    (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    [ContinuousSMul 𝕜 (PolydiscHardy p d)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hsub : NormedSpace.IsSubprojective 𝕜 Y)
    (hY : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 Y)
    {z : ℕ → PolydiscHardy p d × Y} {ez : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜)}
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez) :
    ∃ (A' : Set ℕ), A'.Infinite ∧ A'ᶜ.Infinite ∧
      Nonempty ((basisProj (prod_isQuasiNormedSpace 𝕜 d hp1.le Y) hz A').range ≃L[𝕜]
        PolydiscHardy p d) ∧
      Nonempty ((basisProj (prod_isQuasiNormedSpace 𝕜 d hp1.le Y) hz A'ᶜ).range ≃L[𝕜] Y) := by
  classical
  have hp0 : 0 < p := Fact.out
  let X := PolydiscHardy p d
  let Z := X × Y
  have hX := polydiscHardy_isQuasiNormedSpace 𝕜 d hp1.le
  have hZ := prod_isQuasiNormedSpace 𝕜 d hp1.le Y
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨hbio, _, _⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  let A : Set ℕ := {n : ℕ | (1 / 2 : ℝ) ≤ ‖ez n ((z n).1, 0)‖}
  let B : Set ℕ := Aᶜ
  have hA_diag : ∀ n ∈ A, (1 / 2 : ℝ) ≤ ‖ez n ((z n).1, 0)‖ := fun _ hn ↦ hn
  have hB_diag : ∀ n ∈ B, (1 / 2 : ℝ) ≤ ‖ez n (0, (z n).2)‖ := fun n hn ↦ by
    have hlt : ‖ez n ((z n).1, 0)‖ < (1 / 2 : ℝ) := lt_of_not_ge hn
    have hsum1 : ez n ((z n).1, 0) + ez n (0, (z n).2) = 1 := by
      rw [← map_add]
      have hpair : (((z n).1, (0 : Y)) : Z) + ((0 : X), (z n).2) = z n := by ext <;> simp
      rw [hpair, hbio n n, ite_eq_left rfl]
    have htri : (1 : ℝ) ≤ ‖ez n ((z n).1, 0)‖ + ‖ez n (0, (z n).2)‖ := by
      have h1 : (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
      rw [h1, ← hsum1]
      exact norm_add_le _ _
    linarith
  let Q_A : Z →L[𝕜] Z := basisProj hZ hz A
  let Q_B : Z →L[𝕜] Z := basisProj hZ hz B
  let Q_A_onto : Z →L[𝕜] Q_A.range := Q_A.codRestrict Q_A.range fun w ↦ ⟨w, rfl⟩
  let Q_B_onto : Z →L[𝕜] Q_B.range := Q_B.codRestrict Q_B.range fun w ↦ ⟨w, rfl⟩
  obtain ⟨C_B, hCB_pos, hconv_B⟩ := local_convexity_Z_B 𝕜 d hp1 hz B hB_diag
  let U_Y : Y →L[𝕜] Y :=
    ((ContinuousLinearMap.snd 𝕜 X Y).comp Q_A).comp (ContinuousLinearMap.inr 𝕜 X Y)
  have hU_ss : PolydiscHardyFredholm.IsStrictlySingular U_Y :=
    isStrictlySingular_U_Y 𝕜 d hp1 hd hsub hz A hA_diag
  let T_Y : Q_B.range →L[𝕜] Y := (ContinuousLinearMap.snd 𝕜 X Y).comp Q_B.range.subtypeL
  let S_Y : Y →L[𝕜] Q_B.range := Q_B_onto.comp (ContinuousLinearMap.inr 𝕜 X Y)
  have hTS_eq : T_Y.comp S_Y = ContinuousLinearMap.id 𝕜 Y - U_Y := by
    ext y
    have hadd := congrArg Prod.snd (basisProj_add_compl hZ hz A ((0 : X), y))
    change (Q_A (0, y)).2 + (Q_B (0, y)).2 = y at hadd
    change (Q_B (0, y)).2 = y - (Q_A (0, y)).2
    exact eq_sub_of_add_eq' hadd
  have hTS_fred : (T_Y.comp S_Y).IsFredholm := by
    rw [hTS_eq]
    exact (PolydiscHardyFredholm.isFredholm_and_index_zero_id_sub_of_isStrictlySingular hU_ss).1
  obtain ⟨F_Y, hRF, R₀, hFY_fin, hR₀_right⟩ :=
    PolydiscHardyFredholm.exists_rightInverse_of_isFredholm_comp T_Y S_Y hTS_fred
  let π_R : Y →L[𝕜] T_Y.range := T_Y.range.projectionOntoL F_Y hRF
  let π_F : Y →L[𝕜] F_Y := F_Y.projectionOntoL T_Y.range hRF.symm
  have hπ_sum : ∀ y : Y, (π_R y : Y) + (π_F y : Y) = y := fun y ↦
    Submodule.projection_add_projection_eq_self hRF.isCompl y
  have hπR_left : ∀ y : T_Y.range, π_R y = y := fun y ↦
    Submodule.projectionOnto_apply_left hRF.isCompl y
  have hπR_right : ∀ f : F_Y, π_R f = 0 := fun f ↦
    Submodule.projectionOnto_apply_right hRF.isCompl f
  have hπF_left : ∀ f : F_Y, π_F f = f := fun f ↦
    Submodule.projectionOnto_apply_left hRF.symm.isCompl f
  have hπF_right : ∀ y : T_Y.range, π_F y = 0 := fun y ↦
    Submodule.projectionOnto_apply_right hRF.symm.isCompl y
  let P_B : Q_B.range →L[𝕜] Q_B.range :=
    R₀.comp (T_Y.codRestrict T_Y.range fun w ↦ ⟨w, rfl⟩)
  have hTY_PB : ∀ w : Q_B.range, T_Y (P_B w) = T_Y w := fun w ↦
    hR₀_right ⟨T_Y w, ⟨w, rfl⟩⟩
  have hPB_ker : ∀ k : T_Y.ker, P_B k.1 = 0 := fun k ↦ by
    have hk : T_Y k.1 = 0 := k.2
    change R₀ ⟨T_Y k.1, ⟨k.1, rfl⟩⟩ = 0
    have h0 : (⟨T_Y k.1, ⟨k.1, rfl⟩⟩ : T_Y.range) = 0 := Subtype.ext hk
    rw [h0, map_zero]
  have hPB_R₀ : ∀ y : T_Y.range, P_B (R₀ y) = R₀ y := fun y ↦ by
    change R₀ ⟨T_Y (R₀ y), _⟩ = R₀ y
    congr 1; exact Subtype.ext (hR₀_right y)
  -- Finite-dimensionality of T_Y.ker
  have hker_fin : FiniteDimensional 𝕜 T_Y.ker := by
    let K_X : Submodule 𝕜 X := Q_B.range.comap (LinearMap.inl 𝕜 X Y)
    let idSubPB : Q_B.range →L[𝕜] Q_B.range := ContinuousLinearMap.id 𝕜 Q_B.range - P_B
    let P_KX_X : X →L[𝕜] X :=
      (ContinuousLinearMap.fst 𝕜 X Y).comp
        (Q_B.range.subtypeL.comp (idSubPB.comp (Q_B_onto.comp (ContinuousLinearMap.inl 𝕜 X Y))))
    have hPKX_mem : ∀ x : X, P_KX_X x ∈ K_X := fun x ↦ by
      let w : Q_B.range := idSubPB (Q_B_onto (x, 0))
      have hw_snd : w.1.2 = 0 := by
        change T_Y (Q_B_onto (x, 0) - P_B (Q_B_onto (x, 0))) = 0
        rw [map_sub, hTY_PB, sub_self]
      have hpair : (P_KX_X x, (0 : Y)) = w.1 := Prod.ext rfl hw_snd.symm
      change (P_KX_X x, (0 : Y)) ∈ Q_B.range
      rw [hpair]
      exact w.2
    let P_KX : X →L[𝕜] K_X := P_KX_X.codRestrict K_X hPKX_mem
    have hPKX : ∀ x : K_X, P_KX x = x := fun x ↦ by
      apply Subtype.ext
      have hQB : Q_B_onto ((x : X), 0) = ⟨((x : X), 0), x.2⟩ := by
        apply Subtype.ext
        exact (mem_range_basisProj_iff hZ hz B ((x : X), 0)).mp x.2
      have hker_x : (⟨((x : X), 0), x.2⟩ : Q_B.range) ∈ T_Y.ker := rfl
      have hPB0 : P_B (Q_B_onto ((x : X), 0)) = 0 := by
        rw [hQB]; exact hPB_ker ⟨⟨((x : X), 0), x.2⟩, hker_x⟩
      change (Q_B_onto ((x : X), 0) - P_B (Q_B_onto ((x : X), 0))).1.1 = (x : X)
      rw [hPB0, sub_zero, hQB]
    have hconv_KX : ∀ (m : ℕ) (u : Fin m → K_X),
        ‖∑ r : Fin m, (u r : X)‖ ≤ C_B * ∑ r : Fin m, ‖(u r : X)‖ := fun m u ↦ by
      let v : Fin m → Q_B.range := fun r ↦ ⟨((u r : X), 0), (u r).2⟩
      have h1 := hconv_B m v
      have hlhs : ‖∑ r : Fin m, (v r : Z)‖ = ‖∑ r : Fin m, (u r : X)‖ := by
        have hpair : (∑ r : Fin m, (v r : Z)) = (∑ r : Fin m, (u r : X), (0 : Y)) := by
          apply Prod.ext
          · rw [Prod.fst_sum]
          · rw [Prod.snd_sum]; simp [v]
        rw [hpair, Prod.norm_def, norm_zero, max_eq_left (hX.norm_nonneg _)]
      have hrhs : ∑ r : Fin m, ‖(v r : Z)‖ = ∑ r : Fin m, ‖(u r : X)‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change ‖((u r : X), (0 : Y))‖ = ‖(u r : X)‖
        rw [Prod.norm_def, norm_zero, max_eq_left (hX.norm_nonneg _)]
      rwa [hlhs, hrhs] at h1
    set r₀ : ℝ := (p + 1) / 2
    have hr₀_gt : p < r₀ := by dsimp [r₀]; linarith
    have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
    have hr₀_pos : 0 < r₀ := hp0.trans hr₀_gt
    obtain ⟨C_r, hCr_pos, hlr⟩ :=
      exists_sum_norm_rpow_le_polyWavBasisK 𝕜 (p := p) (r := r₀) d hp1.le hd hr₀_gt
    have hKX_fin : Module.Finite 𝕜 K_X :=
      PolydiscHardyCancel.moduleFinite_of_complemented_convex_in_lr_basis hX
        (isNormalizedQuasiUnconditionalBasis_polyWavBasisK 𝕜 (p := p) hp1.le hd)
        hr₀_pos hr₀_lt hCr_pos hlr K_X P_KX hPKX hCB_pos hconv_KX
    let ι : T_Y.ker →ₗ[𝕜] K_X :=
      { toFun := fun k ↦ ⟨k.1.1.1, by
          have hk0 : k.1.1.2 = 0 := k.2
          have hpair : (k.1.1.1, (0 : Y)) = k.1.1 := Prod.ext rfl hk0.symm
          change (k.1.1.1, (0 : Y)) ∈ Q_B.range
          rw [hpair]; exact k.1.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact congrArg Subtype.val h
      · exact (show k₁.1.1.2 = 0 from k₁.2).trans (show k₂.1.1.2 = 0 from k₂.2).symm
    exact Module.Finite.of_injective ι hι_inj
  -- Shear 1: (Q_B.range × F_Y) ≃L[𝕜] (Y × T_Y.ker)
  let idSubPB_ker : Q_B.range →L[𝕜] T_Y.ker :=
    (ContinuousLinearMap.id 𝕜 Q_B.range - P_B).codRestrict T_Y.ker fun w ↦ by
      change T_Y (w - P_B w) = 0; rw [map_sub, hTY_PB, sub_self]
  let e₁_to : Q_B.range × F_Y →L[𝕜] Y × T_Y.ker :=
    ContinuousLinearMap.prod
      (T_Y.comp (ContinuousLinearMap.fst 𝕜 _ _) +
        F_Y.subtypeL.comp (ContinuousLinearMap.snd 𝕜 _ _))
      (idSubPB_ker.comp (ContinuousLinearMap.fst 𝕜 _ _))
  let e₁_inv : Y × T_Y.ker →L[𝕜] Q_B.range × F_Y :=
    ContinuousLinearMap.prod
      ((R₀.comp π_R).comp (ContinuousLinearMap.fst 𝕜 _ _) +
        T_Y.ker.subtypeL.comp (ContinuousLinearMap.snd 𝕜 _ _))
      (π_F.comp (ContinuousLinearMap.fst 𝕜 _ _))
  let e₁ : (Q_B.range × F_Y) ≃L[𝕜] (Y × T_Y.ker) :=
    ContinuousLinearEquiv.equivOfInverse e₁_to e₁_inv
      (fun ⟨w, f⟩ ↦ by
        apply Prod.ext
        · change R₀ (π_R (T_Y w + f)) + (w - P_B w) = w
          have hπRw : π_R (T_Y w + f) = ⟨T_Y w, ⟨w, rfl⟩⟩ := by
            rw [map_add, hπR_left ⟨T_Y w, ⟨w, rfl⟩⟩, hπR_right f, add_zero]
          rw [hπRw]
          change P_B w + (w - P_B w) = w
          abel
        · change π_F (T_Y w + f) = f
          rw [map_add, hπF_right ⟨T_Y w, ⟨w, rfl⟩⟩, hπF_left f, zero_add])
      (fun ⟨y, k⟩ ↦ by
        have hk0 : T_Y k.1 = 0 := k.2
        apply Prod.ext
        · change T_Y (R₀ (π_R y) + k.1) + (π_F y : Y) = y
          rw [map_add, hR₀_right, hk0, add_zero, hπ_sum]
        · apply Subtype.ext
          change (R₀ (π_R y) + k.1) - P_B (R₀ (π_R y) + k.1) = k.1
          rw [map_add, hPB_R₀, hPB_ker k, add_zero]
          abel)
  -- Shear 2: (Q_A.range × T_Y.ker) ≃L[𝕜] (X × F_Y)
  let a_fst : Q_A.range →L[𝕜] X := (ContinuousLinearMap.fst 𝕜 X Y).comp Q_A.range.subtypeL
  let a_snd : Q_A.range →L[𝕜] Y := (ContinuousLinearMap.snd 𝕜 X Y).comp Q_A.range.subtypeL
  let k_fst : T_Y.ker →L[𝕜] X :=
    (ContinuousLinearMap.fst 𝕜 X Y).comp (Q_B.range.subtypeL.comp T_Y.ker.subtypeL)
  let r_fst : Q_A.range →L[𝕜] X :=
    (ContinuousLinearMap.fst 𝕜 X Y).comp (Q_B.range.subtypeL.comp (R₀.comp (π_R.comp a_snd)))
  let e₂_to : Q_A.range × T_Y.ker →L[𝕜] X × F_Y :=
    ContinuousLinearMap.prod
      (a_fst.comp (ContinuousLinearMap.fst 𝕜 _ _) +
        k_fst.comp (ContinuousLinearMap.snd 𝕜 _ _) -
        r_fst.comp (ContinuousLinearMap.fst 𝕜 _ _))
      ((π_F.comp a_snd).comp (ContinuousLinearMap.fst 𝕜 _ _))
  let pairXF : X × F_Y →L[𝕜] Z :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst 𝕜 X F_Y)
      (F_Y.subtypeL.comp (ContinuousLinearMap.snd 𝕜 X F_Y))
  let e₂_inv : X × F_Y →L[𝕜] Q_A.range × T_Y.ker :=
    ContinuousLinearMap.prod (Q_A_onto.comp pairXF) (idSubPB_ker.comp (Q_B_onto.comp pairXF))
  let e₂ : (Q_A.range × T_Y.ker) ≃L[𝕜] (X × F_Y) :=
    ContinuousLinearEquiv.equivOfInverse e₂_to e₂_inv
      (fun ⟨a, k⟩ ↦ by
        have hk0 : k.1.1.2 = 0 := k.2
        have hvec : pairXF (e₂_to (a, k)) = a.1 + k.1.1 - (R₀ (π_R a.1.2)).1 := by
          apply Prod.ext
          · rfl
          · change (π_F a.1.2 : Y) = a.1.2 + k.1.1.2 - (R₀ (π_R a.1.2)).1.2
            have hR0 : (R₀ (π_R a.1.2)).1.2 = (π_R a.1.2 : Y) := hR₀_right (π_R a.1.2)
            rw [hk0, add_zero, hR0]
            exact eq_sub_of_add_eq' (hπ_sum a.1.2)
        have hQA_a : Q_A a.1 = a.1 := (mem_range_basisProj_iff hZ hz A a.1).mp a.2
        have hQB_k : Q_B k.1.1 = k.1.1 := (mem_range_basisProj_iff hZ hz B k.1.1).mp k.1.2
        have hQB_R : Q_B (R₀ (π_R a.1.2)).1 = (R₀ (π_R a.1.2)).1 :=
          (mem_range_basisProj_iff hZ hz B _).mp (R₀ (π_R a.1.2)).2
        have hQA_B0 : ∀ u : Q_B.range, Q_A u.1 = 0 := fun u ↦ by
          rw [← (mem_range_basisProj_iff hZ hz B u.1).mp u.2]
          exact basisProj_eq_zero_of_disjoint hZ hz disjoint_compl_right u.1
        have hQB_A0 : ∀ u : Q_A.range, Q_B u.1 = 0 := fun u ↦ by
          rw [← (mem_range_basisProj_iff hZ hz A u.1).mp u.2]
          exact basisProj_eq_zero_of_disjoint hZ hz disjoint_compl_left u.1
        apply Prod.ext
        · apply Subtype.ext
          change Q_A (pairXF (e₂_to (a, k))) = a.1
          rw [hvec, map_sub, map_add, hQA_a, hQA_B0 k.1, hQA_B0 (R₀ (π_R a.1.2)), add_zero,
            sub_zero]
        · apply Subtype.ext; apply Subtype.ext
          have hQB_vec : Q_B_onto (pairXF (e₂_to (a, k))) = k.1 - R₀ (π_R a.1.2) := by
            apply Subtype.ext
            change Q_B (pairXF (e₂_to (a, k))) = k.1.1 - (R₀ (π_R a.1.2)).1
            rw [hvec, map_sub, map_add, hQB_A0 a, hQB_k, hQB_R, zero_add]
          change ((Q_B_onto (pairXF (e₂_to (a, k))) -
            P_B (Q_B_onto (pairXF (e₂_to (a, k))))) : Q_B.range).1 = k.1.1
          rw [hQB_vec, map_sub, hPB_ker k, hPB_R₀, zero_sub, sub_neg_eq_add, sub_add_cancel])
      (fun ⟨x, f⟩ ↦ by
        let w : Z := (x, (f : Y))
        have hsum_w : Q_A w + Q_B w = w := basisProj_add_compl hZ hz A w
        have ha_snd_eq : (Q_A w).2 = (f : Y) - T_Y (Q_B_onto w) := by
          have h2 := congrArg Prod.snd hsum_w
          change (Q_A w).2 + T_Y (Q_B_onto w) = (f : Y) at h2
          exact eq_sub_of_add_eq h2
        have hπR_a : π_R (Q_A w).2 = -⟨T_Y (Q_B_onto w), ⟨Q_B_onto w, rfl⟩⟩ := by
          rw [ha_snd_eq, map_sub, hπR_right f, hπR_left ⟨T_Y (Q_B_onto w), ⟨Q_B_onto w, rfl⟩⟩,
            zero_sub]
        have hR₀_a : R₀ (π_R (Q_A w).2) = -P_B (Q_B_onto w) := by
          rw [hπR_a, map_neg]; rfl
        apply Prod.ext
        · change (Q_A w).1 + ((Q_B_onto w - P_B (Q_B_onto w)) : Q_B.range).1.1 -
              (R₀ (π_R (Q_A w).2)).1.1 = x
          rw [hR₀_a]
          have h1 := congrArg Prod.fst hsum_w
          change (Q_A w).1 + (Q_B w).1 = x at h1
          have hneg : (-(P_B (Q_B_onto w) : Q_B.range)).1.1 = -(P_B (Q_B_onto w)).1.1 := rfl
          have hsub : (Q_B_onto w - P_B (Q_B_onto w) : Q_B.range).1.1 =
              (Q_B w).1 - (P_B (Q_B_onto w)).1.1 := rfl
          rw [hneg, hsub]
          calc
            (Q_A w).1 + ((Q_B w).1 - (P_B (Q_B_onto w)).1.1) - -(P_B (Q_B_onto w)).1.1
                = (Q_A w).1 + (Q_B w).1 := by abel
            _ = x := h1
        · change π_F (Q_A w).2 = f
          rw [ha_snd_eq, map_sub, hπF_left f, hπF_right ⟨T_Y (Q_B_onto w), ⟨Q_B_onto w, rfl⟩⟩,
            sub_zero])
  -- Both A and B are infinite
  have hX_inf : ¬ Module.Finite 𝕜 X :=
    not_finite_of_normalized_basis
      (isNormalizedQuasiUnconditionalBasis_polyWavBasisK 𝕜 (p := p) hp1.le hd)
  obtain ⟨⟨uY, euY, huY⟩, _⟩ := (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff 𝕜 Y).mp hY
  have hY_inf : ¬ Module.Finite 𝕜 Y := not_finite_of_normalized_basis huY
  have hA_inf : A.Infinite := fun hA_fin ↦ by
    have : Module.Finite 𝕜 Q_A.range := basisProj_range_finite hZ hz hA_fin
    have : Module.Finite 𝕜 (Q_A.range × T_Y.ker) := inferInstance
    have : Module.Finite 𝕜 (X × F_Y) := Module.Finite.equiv e₂.toLinearEquiv
    exact hX_inf (Module.Finite.of_injective (LinearMap.inl 𝕜 X F_Y)
      fun _ _ h ↦ congrArg Prod.fst h)
  have hB_inf : B.Infinite := fun hB_fin ↦ by
    have : Module.Finite 𝕜 Q_B.range := basisProj_range_finite hZ hz hB_fin
    have : Module.Finite 𝕜 (Q_B.range × F_Y) := inferInstance
    have : Module.Finite 𝕜 (Y × T_Y.ker) := Module.Finite.equiv e₁.toLinearEquiv
    exact hY_inf (Module.Finite.of_injective (LinearMap.inl 𝕜 Y T_Y.ker)
      fun _ _ h ↦ congrArg Prod.fst h)
  -- Index transfer and TVS cancellation
  let m₁ : ℕ := Module.finrank 𝕜 T_Y.ker
  let m₂ : ℕ := Module.finrank 𝕜 F_Y
  by_cases hm : m₁ ≤ m₂
  · obtain ⟨E, hEA, hEcard⟩ := hA_inf.exists_subset_card_eq (m₂ - m₁)
    let A' : Set ℕ := A \ (E : Set ℕ)
    have hA'_inf : A'.Infinite := hA_inf.sdiff E.finite_toSet
    have hA'c : A'ᶜ = B ∪ (E : Set ℕ) := by
      ext n; simp [A', B, not_and, imp_iff_not_or]
    have hA'c_inf : A'ᶜ.Infinite := by
      rw [hA'c]; exact hB_inf.mono Set.subset_union_left
    have hEA'c : (E : Set ℕ) ⊆ A'ᶜ := by rw [hA'c]; exact Set.subset_union_right
    have hA'c_sdiff : A'ᶜ \ (E : Set ℕ) = B := by
      rw [hA'c, Set.union_sdiff_right]
      have hdisj : Disjoint B (E : Set ℕ) :=
        Set.disjoint_left.mpr fun n hnB hnE ↦ hnB (hEA hnE)
      exact hdisj.sdiff_eq_left
    let eA_peel := basisRangePeelEquiv hZ hz A E hEA
    let eB'_peel_raw := basisRangePeelEquiv hZ hz A'ᶜ E hEA'c
    have hproj_eq : basisProj hZ hz (A'ᶜ \ (E : Set ℕ)) = Q_B :=
      congrArg (basisProj hZ hz) hA'c_sdiff
    let eB_cast : (basisProj hZ hz (A'ᶜ \ (E : Set ℕ))).range ≃L[𝕜] Q_B.range :=
      { toFun := fun u ↦ ⟨u.1, by rw [← hproj_eq]; exact u.2⟩
        invFun := fun u ↦ ⟨u.1, by rw [hproj_eq]; exact u.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
        continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
    let eB'_peel : (basisProj hZ hz A'ᶜ).range ≃L[𝕜] (Q_B.range × (Fin E.card → 𝕜)) :=
      eB'_peel_raw.trans (eB_cast.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))
    let isoX : ((basisProj hZ hz A').range × ((Fin E.card → 𝕜) × T_Y.ker)) ≃L[𝕜] (X × F_Y) :=
      ((ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _).symm.trans
        (eA_peel.symm.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))).trans e₂
    have hdimX : Module.finrank 𝕜 ((Fin E.card → 𝕜) × T_Y.ker) = Module.finrank 𝕜 F_Y := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, hEcard]
      change (m₂ - m₁) + m₁ = m₂; omega
    obtain ⟨eX⟩ := PolydiscHardyCancel.exists_continuousLinearEquiv_of_prod_finiteDimensional
      hdimX isoX
    let swap1 : ((Q_B.range × (Fin E.card → 𝕜)) × F_Y) ≃L[𝕜]
        ((Q_B.range × F_Y) × (Fin E.card → 𝕜)) :=
      ((ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _).trans
        ((ContinuousLinearEquiv.refl 𝕜 Q_B.range).prodCongr
          (ContinuousLinearEquiv.prodComm 𝕜 _ _))).trans
        (ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _).symm
    let isoY : ((basisProj hZ hz A'ᶜ).range × F_Y) ≃L[𝕜]
        (Y × (T_Y.ker × (Fin E.card → 𝕜))) :=
      (((eB'_peel.prodCongr (ContinuousLinearEquiv.refl 𝕜 F_Y)).trans swap1).trans
        (e₁.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))).trans
        (ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _)
    have hdimY : Module.finrank 𝕜 F_Y = Module.finrank 𝕜 (T_Y.ker × (Fin E.card → 𝕜)) := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, hEcard]
      change m₂ = m₁ + (m₂ - m₁); omega
    obtain ⟨eY⟩ := PolydiscHardyCancel.exists_continuousLinearEquiv_of_prod_finiteDimensional
      hdimY isoY
    exact ⟨A', hA'_inf, hA'c_inf, ⟨eX⟩, ⟨eY⟩⟩
  · push Not at hm
    obtain ⟨E, hEB, hEcard⟩ := hB_inf.exists_subset_card_eq (m₁ - m₂)
    let A' : Set ℕ := A ∪ (E : Set ℕ)
    have hA'_inf : A'.Infinite := hA_inf.mono Set.subset_union_left
    have hA'c : A'ᶜ = B \ (E : Set ℕ) := by
      ext n; simp [A', B]
    have hA'c_inf : A'ᶜ.Infinite := by
      rw [hA'c]; exact hB_inf.sdiff E.finite_toSet
    have hEA' : (E : Set ℕ) ⊆ A' := Set.subset_union_right
    have hA'_sdiff : A' \ (E : Set ℕ) = A := by
      rw [Set.union_sdiff_right]
      have hdisj : Disjoint A (E : Set ℕ) :=
        Set.disjoint_left.mpr fun n hnA hnE ↦ (hEB hnE) hnA
      exact hdisj.sdiff_eq_left
    let eA'_peel_raw := basisRangePeelEquiv hZ hz A' E hEA'
    have hproj_eqA : basisProj hZ hz (A' \ (E : Set ℕ)) = Q_A :=
      congrArg (basisProj hZ hz) hA'_sdiff
    let eA_cast : (basisProj hZ hz (A' \ (E : Set ℕ))).range ≃L[𝕜] Q_A.range :=
      { toFun := fun u ↦ ⟨u.1, by rw [← hproj_eqA]; exact u.2⟩
        invFun := fun u ↦ ⟨u.1, by rw [hproj_eqA]; exact u.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
        continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
    let eA'_peel : (basisProj hZ hz A').range ≃L[𝕜] (Q_A.range × (Fin E.card → 𝕜)) :=
      eA'_peel_raw.trans (eA_cast.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))
    let eB_peel_raw := basisRangePeelEquiv hZ hz B E hEB
    have hproj_eqB : basisProj hZ hz (B \ (E : Set ℕ)) = basisProj hZ hz A'ᶜ :=
      congrArg (basisProj hZ hz) hA'c.symm
    let eB'_cast : (basisProj hZ hz (B \ (E : Set ℕ))).range ≃L[𝕜]
        (basisProj hZ hz A'ᶜ).range :=
      { toFun := fun u ↦ ⟨u.1, by rw [← hproj_eqB]; exact u.2⟩
        invFun := fun u ↦ ⟨u.1, by rw [hproj_eqB]; exact u.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
        continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
    let eB_peel : Q_B.range ≃L[𝕜] ((basisProj hZ hz A'ᶜ).range × (Fin E.card → 𝕜)) :=
      eB_peel_raw.trans (eB'_cast.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))
    let swapA : ((Q_A.range × (Fin E.card → 𝕜)) × T_Y.ker) ≃L[𝕜]
        ((Q_A.range × T_Y.ker) × (Fin E.card → 𝕜)) :=
      ((ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _).trans
        ((ContinuousLinearEquiv.refl 𝕜 Q_A.range).prodCongr
          (ContinuousLinearEquiv.prodComm 𝕜 _ _))).trans
        (ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _).symm
    let isoX : ((basisProj hZ hz A').range × T_Y.ker) ≃L[𝕜]
        (X × (F_Y × (Fin E.card → 𝕜))) :=
      (((eA'_peel.prodCongr (ContinuousLinearEquiv.refl 𝕜 T_Y.ker)).trans swapA).trans
        (e₂.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))).trans
        (ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _)
    have hdimX : Module.finrank 𝕜 T_Y.ker = Module.finrank 𝕜 (F_Y × (Fin E.card → 𝕜)) := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, hEcard]
      change m₁ = m₂ + (m₁ - m₂); omega
    obtain ⟨eX⟩ := PolydiscHardyCancel.exists_continuousLinearEquiv_of_prod_finiteDimensional
      hdimX isoX
    let isoY : ((basisProj hZ hz A'ᶜ).range × ((Fin E.card → 𝕜) × F_Y)) ≃L[𝕜] (Y × T_Y.ker) :=
      ((ContinuousLinearEquiv.prodAssoc 𝕜 _ _ _).symm.trans
        (eB_peel.symm.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))).trans e₁
    have hdimY : Module.finrank 𝕜 ((Fin E.card → 𝕜) × F_Y) = Module.finrank 𝕜 T_Y.ker := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, hEcard]
      change (m₁ - m₂) + m₂ = m₁; omega
    obtain ⟨eY⟩ := PolydiscHardyCancel.exists_continuousLinearEquiv_of_prod_finiteDimensional
      hdimY isoY
    exact ⟨A', hA'_inf, hA'c_inf, ⟨eX⟩, ⟨eY⟩⟩

/-! ### Section 4: Proof of the Albiac–Ansorena–Wojtaszczyk Direct-Sum UTAP Theorem -/

/-- Pure-proof under standard Lean axioms of the Albiac–Ansorena–Wojtaszczyk subprojective
direct-sum UTAP theorem:
for every `0 < p < 1`, `1 ≤ d`, `𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`, and subprojective
Banach space `Y` over `𝕜` satisfying `HasUTAPQuasiUnconditionalBasis 𝕜 Y`, the product
`PolydiscHardy p d × Y` satisfies `HasUTAPQuasiUnconditionalBasis 𝕜`. -/
theorem albiacAnsorenaWojtaszczyk_hasUTAPQuasiUnconditionalBasis_prod_proof.{u}
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hsub : NormedSpace.IsSubprojective 𝕜 Y)
    (hY : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 Y) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d × Y) := by
  classical
  have : ContinuousSMul 𝕜 (PolydiscHardy p d) :=
    ⟨by
      have h1 : (fun q : 𝕜 × PolydiscHardy p d ↦ q.1 • q.2) =
          (fun q : ℂ × PolydiscHardy p d ↦ q.1 • q.2) ∘
            Prod.map (algebraMap 𝕜 ℂ) id := by
        ext ⟨c, x⟩; simp [algebraMap_smul]
      rw [h1]
      exact continuous_smul.comp ((continuous_algebraMap 𝕜 ℂ).prodMap continuous_id)⟩
  have hX := polydiscHardy_isQuasiNormedSpace 𝕜 d hp1.le
  have hY_qn := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 Y
  have hZ := prod_isQuasiNormedSpace 𝕜 d hp1.le Y
  have hX_utap : NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d) :=
    polydiscHardy_hasUTAPQuasiUnconditionalBasis 𝕜 p d hp1 hd
  let uX := polyWavBasisK 𝕜 p d hd
  let euX := polyWavDualK 𝕜 p d hd
  have huX : NormedSpace.IsNormalizedQuasiUnconditionalBasis uX euX :=
    isNormalizedQuasiUnconditionalBasis_polyWavBasisK 𝕜 (p := p) hp1.le hd
  obtain ⟨⟨uY, euY, huY⟩, _⟩ := (NormedSpace.hasUTAPQuasiUnconditionalBasis_iff 𝕜 Y).mp hY
  let b_ref : ℕ → PolydiscHardy p d × Y := Prod.quasiInterleavedBasis uX uY
  let eb_ref : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜) := Prod.quasiInterleavedDual euX euY
  have hb_ref : NormedSpace.IsNormalizedQuasiUnconditionalBasis b_ref eb_ref :=
    Prod.isNormalizedQuasiUnconditionalBasis_interleaved hX hY_qn huX huY
  have hperm_ref : ∀ (z : ℕ → PolydiscHardy p d × Y)
      (ez : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜)),
      NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez →
        ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 z (b_ref ∘ π) := by
    intro z ez hz
    obtain ⟨A', hA'_inf, hA'c_inf, ⟨eX⟩, ⟨eY⟩⟩ :=
      exists_splitting_partition_equiv 𝕜 d hp1 hd hsub hY hz
    let Q_A' := basisProj hZ hz A'
    let Q_B' := basisProj hZ hz A'ᶜ
    let Q_A'_onto : PolydiscHardy p d × Y →L[𝕜] Q_A'.range :=
      Q_A'.codRestrict Q_A'.range fun w ↦ ⟨w, rfl⟩
    let Q_B'_onto : PolydiscHardy p d × Y →L[𝕜] Q_B'.range :=
      Q_B'.codRestrict Q_B'.range fun w ↦ ⟨w, rfl⟩
    let Φ_to : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d × Y :=
      ContinuousLinearMap.prod (eX.toContinuousLinearMap.comp Q_A'_onto)
        (eY.toContinuousLinearMap.comp Q_B'_onto)
    let Φ_inv : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d × Y :=
      (Q_A'.range.subtypeL.comp (eX.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst 𝕜 (PolydiscHardy p d) Y))) +
      (Q_B'.range.subtypeL.comp (eY.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd 𝕜 (PolydiscHardy p d) Y)))
    let Φ : (PolydiscHardy p d × Y) ≃L[𝕜] (PolydiscHardy p d × Y) :=
      ContinuousLinearEquiv.equivOfInverse Φ_to Φ_inv
        (fun w ↦ by
          change (eX.symm (eX (Q_A'_onto w))).1 + (eY.symm (eY (Q_B'_onto w))).1 = w
          rw [eX.symm_apply_apply, eY.symm_apply_apply]
          exact basisProj_add_compl hZ hz A' w)
        (fun ⟨x, y⟩ ↦ by
          have hA_fix : Q_A' (eX.symm x).1 = (eX.symm x).1 :=
            (mem_range_basisProj_iff hZ hz A' _).mp (eX.symm x).2
          have hB_fix : Q_B' (eY.symm y).1 = (eY.symm y).1 :=
            (mem_range_basisProj_iff hZ hz A'ᶜ _).mp (eY.symm y).2
          have hAB0 : Q_A' (eY.symm y).1 = 0 := by
            rw [← hB_fix]
            exact basisProj_eq_zero_of_disjoint hZ hz disjoint_compl_right (eY.symm y).1
          have hBA0 : Q_B' (eX.symm x).1 = 0 := by
            rw [← hA_fix]
            exact basisProj_eq_zero_of_disjoint hZ hz disjoint_compl_left (eX.symm x).1
          apply Prod.ext
          · change eX (Q_A'_onto ((eX.symm x).1 + (eY.symm y).1)) = x
            have h1 : Q_A'_onto ((eX.symm x).1 + (eY.symm y).1) = eX.symm x := by
              apply Subtype.ext
              change Q_A' ((eX.symm x).1 + (eY.symm y).1) = (eX.symm x).1
              rw [map_add, hA_fix, hAB0, add_zero]
            rw [h1, eX.apply_symm_apply]
          · change eY (Q_B'_onto ((eX.symm x).1 + (eY.symm y).1)) = y
            have h1 : Q_B'_onto ((eX.symm x).1 + (eY.symm y).1) = eY.symm y := by
              apply Subtype.ext
              change Q_B' ((eX.symm x).1 + (eY.symm y).1) = (eY.symm y).1
              rw [map_add, hBA0, hB_fix, zero_add]
            rw [h1, eY.apply_symm_apply])
    let B' : Set ℕ := A'ᶜ
    let α : ℕ ≃ A' := (@Nat.Subtype.orderIsoOfNat A' hA'_inf.to_subtype).toEquiv
    let β : ℕ ≃ B' := (@Nat.Subtype.orderIsoOfNat B' hA'c_inf.to_subtype).toEquiv
    let T_X : SubspaceCopy Q_A'.range ≃L[𝕜] PolydiscHardy p d :=
      (subspaceCopyEquiv Q_A'.range).trans eX
    let T_Y : SubspaceCopy Q_B'.range ≃L[𝕜] Y :=
      (subspaceCopyEquiv Q_B'.range).trans eY
    have hsemiX := ((subspaceCopy_basis hZ hz α).isSeminormalizedQuasiUnconditionalBasis).map_equiv
      (subspaceCopy_isQuasiNormedSpace hZ Q_A'.range) hX T_X
    have hsemiY := ((subspaceCopy_basis hZ hz β).isSeminormalizedQuasiUnconditionalBasis).map_equiv
      (subspaceCopy_isQuasiNormedSpace hZ Q_B'.range) hY_qn T_Y
    obtain ⟨πX, hπX⟩ := ((NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_seminormalized hX).mp
      hX_utap).2 _ _ _ _ hsemiX huX.isSeminormalizedQuasiUnconditionalBasis
    obtain ⟨πY, hπY⟩ := ((NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_seminormalized hY_qn).mp
      hY).2 _ _ _ _ hsemiY huY.isSeminormalizedQuasiUnconditionalBasis
    let u'X : ℕ → PolydiscHardy p d := fun k ↦ eX ⟨z (α k).1, by
      rw [mem_range_basisProj_iff, basisProj_basis, Set.indicator_of_mem (α k).2]⟩
    let u'Y : ℕ → Y := fun k ↦ eY ⟨z (β k).1, by
      rw [mem_range_basisProj_iff, basisProj_basis, Set.indicator_of_mem (β k).2]⟩
    let π : ℕ ≃ ℕ :=
      { toFun := fun n ↦
          if h : n ∈ A' then 2 * πX (α.symm ⟨n, h⟩) else 2 * πY (β.symm ⟨n, h⟩) + 1
        invFun := fun m ↦
          if m % 2 = 0 then (α (πX.symm (m / 2))).1 else (β (πY.symm (m / 2))).1
        left_inv := fun n ↦ by
          dsimp only
          by_cases h : n ∈ A'
          · rw [dite_eq_left h]
            have hmod : (2 * πX (α.symm ⟨n, h⟩)) % 2 = 0 := Nat.mul_mod_right 2 _
            rw [ite_eq_left hmod, Nat.mul_div_cancel_left _ zero_lt_two,
              Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          · rw [dite_eq_right h]
            have hmod : (2 * πY (β.symm ⟨n, h⟩) + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * πY (β.symm ⟨n, h⟩) + 1) / 2 = πY (β.symm ⟨n, h⟩) := by omega
            rw [ite_eq_right hmod, hdiv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        right_inv := fun m ↦ by
          dsimp only
          by_cases hm : m % 2 = 0
          · rw [ite_eq_left hm]
            have hmem : (α (πX.symm (m / 2))).1 ∈ A' := (α (πX.symm (m / 2))).2
            rw [dite_eq_left hmem, Subtype.coe_eta, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
            omega
          · rw [ite_eq_right hm]
            have hmem : (β (πY.symm (m / 2))).1 ∉ A' := (β (πY.symm (m / 2))).2
            rw [dite_eq_right hmem, Subtype.coe_eta, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
            omega }
    have hΦz_A : ∀ (n : ℕ) (hn : n ∈ A'), Φ (z n) = (u'X (α.symm ⟨n, hn⟩), 0) := fun n hn ↦ by
      apply Prod.ext
      · change eX (Q_A'_onto (z n)) = u'X (α.symm ⟨n, hn⟩)
        dsimp only [u'X]; congr 1; apply Subtype.ext
        change Q_A' (z n) = z (α (α.symm ⟨n, hn⟩)).1
        rw [basisProj_basis, Set.indicator_of_mem hn, Equiv.apply_symm_apply]
      · change eY (Q_B'_onto (z n)) = 0
        have h0 : Q_B'_onto (z n) = 0 := by
          apply Subtype.ext
          change Q_B' (z n) = 0
          rw [basisProj_basis, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hn)]
        rw [h0, map_zero]
    have hΦz_B : ∀ (n : ℕ) (hn : n ∉ A'), Φ (z n) = (0, u'Y (β.symm ⟨n, hn⟩)) := fun n hn ↦ by
      apply Prod.ext
      · change eX (Q_A'_onto (z n)) = 0
        have h0 : Q_A'_onto (z n) = 0 := by
          apply Subtype.ext
          change Q_A' (z n) = 0
          rw [basisProj_basis, Set.indicator_of_notMem hn]
        rw [h0, map_zero]
      · change eY (Q_B'_onto (z n)) = u'Y (β.symm ⟨n, hn⟩)
        dsimp only [u'Y]; congr 1; apply Subtype.ext
        change Q_B' (z n) = z (β (β.symm ⟨n, hn⟩)).1
        rw [basisProj_basis, Set.indicator_of_mem (show n ∈ A'ᶜ from hn), Equiv.apply_symm_apply]
    have hbref_A : ∀ (n : ℕ) (hn : n ∈ A'),
        b_ref (π n) = (uX (πX (α.symm ⟨n, hn⟩)), 0) := fun n hn ↦ by
      change Prod.quasiInterleavedBasis uX uY (if h : n ∈ A' then _ else _) = _
      rw [dite_eq_left hn, Prod.quasiInterleavedBasis_even]
    have hbref_B : ∀ (n : ℕ) (hn : n ∉ A'),
        b_ref (π n) = (0, uY (πY (β.symm ⟨n, hn⟩))) := fun n hn ↦ by
      change Prod.quasiInterleavedBasis uX uY (if h : n ∈ A' then _ else _) = _
      rw [dite_eq_right hn, Prod.quasiInterleavedBasis_odd]
    obtain ⟨hπX₁, hπX₂⟩ := (NormedSpace.isQuasiEquivalentSeq_iff).mp hπX
    obtain ⟨CX1, hCX1_pos, hCX1⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hπX₁
    obtain ⟨CX2, hCX2_pos, hCX2⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hπX₂
    obtain ⟨hπY₁, hπY₂⟩ := (NormedSpace.isQuasiEquivalentSeq_iff).mp hπY
    obtain ⟨CY1, hCY1_pos, hCY1⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hπY₁
    obtain ⟨CY2, hCY2_pos, hCY2⟩ := (NormedSpace.isQuasiDominatedBy_iff).mp hπY₂
    have hcomp_eq : ∀ (σ : Finset ℕ) (a : ℕ → 𝕜),
        let σA : Finset ℕ := (σ.filter (· ∈ A')).attach.image
          fun x ↦ α.symm ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        let σB : Finset ℕ := (σ.filter (· ∉ A')).attach.image
          fun x ↦ β.symm ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        (∑ n ∈ σ, a n • Φ (z n)).1 = ∑ k ∈ σA, a (α k).1 • u'X k ∧
        (∑ n ∈ σ, a n • Φ (z n)).2 = ∑ k ∈ σB, a (β k).1 • u'Y k ∧
        (∑ n ∈ σ, a n • b_ref (π n)).1 = ∑ k ∈ σA, a (α k).1 • uX (πX k) ∧
        (∑ n ∈ σ, a n • b_ref (π n)).2 = ∑ k ∈ σB, a (β k).1 • uY (πY k) := by
      intro σ a σA σB
      have hinjA : Set.InjOn
          (fun x : {n // n ∈ σ.filter (· ∈ A')} ↦ α.symm ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
          ((σ.filter (· ∈ A')).attach : Set _) := fun x _ y _ h ↦
        Subtype.ext (congrArg (Subtype.val : A' → ℕ) (α.symm.injective h))
      have hinjB : Set.InjOn
          (fun x : {n // n ∈ σ.filter (· ∉ A')} ↦ β.symm ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
          ((σ.filter (· ∉ A')).attach : Set _) := fun x _ y _ h ↦
        Subtype.ext (congrArg (Subtype.val : B' → ℕ) (β.symm.injective h))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Prod.fst_sum, ← Finset.sum_filter_add_sum_filter_not σ (· ∈ A')]
        have hzero : ∑ n ∈ σ.filter (· ∉ A'), (a n • Φ (z n)).1 = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [Prod.smul_fst, hΦz_B n (Finset.mem_filter.mp hn).2, smul_zero]
        rw [hzero, add_zero, ← Finset.sum_attach (σ.filter (· ∈ A')), Finset.sum_image hinjA]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxA : x.1 ∈ A' := (Finset.mem_filter.mp x.2).2
        rw [Prod.smul_fst, hΦz_A x.1 hxA, Equiv.apply_symm_apply]
      · rw [Prod.snd_sum, ← Finset.sum_filter_add_sum_filter_not σ (· ∈ A')]
        have hzero : ∑ n ∈ σ.filter (· ∈ A'), (a n • Φ (z n)).2 = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [Prod.smul_snd, hΦz_A n (Finset.mem_filter.mp hn).2, smul_zero]
        rw [hzero, zero_add, ← Finset.sum_attach (σ.filter (· ∉ A')), Finset.sum_image hinjB]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxB : x.1 ∉ A' := (Finset.mem_filter.mp x.2).2
        rw [Prod.smul_snd, hΦz_B x.1 hxB, Equiv.apply_symm_apply]
      · rw [Prod.fst_sum, ← Finset.sum_filter_add_sum_filter_not σ (· ∈ A')]
        have hzero : ∑ n ∈ σ.filter (· ∉ A'), (a n • b_ref (π n)).1 = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [Prod.smul_fst, hbref_B n (Finset.mem_filter.mp hn).2, smul_zero]
        rw [hzero, add_zero, ← Finset.sum_attach (σ.filter (· ∈ A')), Finset.sum_image hinjA]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxA : x.1 ∈ A' := (Finset.mem_filter.mp x.2).2
        rw [Prod.smul_fst, hbref_A x.1 hxA, Equiv.apply_symm_apply]
      · rw [Prod.snd_sum, ← Finset.sum_filter_add_sum_filter_not σ (· ∈ A')]
        have hzero : ∑ n ∈ σ.filter (· ∈ A'), (a n • b_ref (π n)).2 = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [Prod.smul_snd, hbref_A n (Finset.mem_filter.mp hn).2, smul_zero]
        rw [hzero, zero_add, ← Finset.sum_attach (σ.filter (· ∉ A')), Finset.sum_image hinjB]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxB : x.1 ∉ A' := (Finset.mem_filter.mp x.2).2
        rw [Prod.smul_snd, hbref_B x.1 hxB, Equiv.apply_symm_apply]
    have hΦ_equiv : NormedSpace.IsQuasiEquivalentSeq 𝕜 (Φ ∘ z) (b_ref ∘ π) := by
      rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
        NormedSpace.isQuasiDominatedBy_iff]
      refine ⟨⟨max CX1 CY1, lt_of_lt_of_le hCX1_pos (le_max_left _ _), fun σ a ↦ ?_⟩,
        ⟨max CX2 CY2, lt_of_lt_of_le hCX2_pos (le_max_left _ _), fun σ a ↦ ?_⟩⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hcomp_eq σ a
        change ‖∑ n ∈ σ, a n • Φ (z n)‖ ≤ max CX1 CY1 * ‖∑ n ∈ σ, a n • b_ref (π n)‖
        rw [Prod.norm_def, Prod.norm_def]
        refine max_le ?_ ?_
        · rw [h1]
          calc
            ‖∑ k ∈ _, a (α k).1 • u'X k‖
                ≤ CX1 * ‖∑ k ∈ _, a (α k).1 • uX (πX k)‖ := hCX1 _ _
            _ = CX1 * ‖(∑ n ∈ σ, a n • b_ref (π n)).1‖ := by rw [h3]
            _ ≤ max CX1 CY1 * max ‖(∑ n ∈ σ, a n • b_ref (π n)).1‖
                ‖(∑ n ∈ σ, a n • b_ref (π n)).2‖ :=
              mul_le_mul (le_max_left _ _) (le_max_left _ _) (hX.norm_nonneg _)
                (hCX1_pos.le.trans (le_max_left _ _))
        · rw [h2]
          calc
            ‖∑ k ∈ _, a (β k).1 • u'Y k‖
                ≤ CY1 * ‖∑ k ∈ _, a (β k).1 • uY (πY k)‖ := hCY1 _ _
            _ = CY1 * ‖(∑ n ∈ σ, a n • b_ref (π n)).2‖ := by rw [h4]
            _ ≤ max CX1 CY1 * max ‖(∑ n ∈ σ, a n • b_ref (π n)).1‖
                ‖(∑ n ∈ σ, a n • b_ref (π n)).2‖ :=
              mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
                (hCX1_pos.le.trans (le_max_left _ _))
      · obtain ⟨h1, h2, h3, h4⟩ := hcomp_eq σ a
        change ‖∑ n ∈ σ, a n • b_ref (π n)‖ ≤ max CX2 CY2 * ‖∑ n ∈ σ, a n • Φ (z n)‖
        rw [Prod.norm_def, Prod.norm_def]
        refine max_le ?_ ?_
        · rw [h3]
          calc
            ‖∑ k ∈ _, a (α k).1 • uX (πX k)‖
                ≤ CX2 * ‖∑ k ∈ _, a (α k).1 • u'X k‖ := hCX2 _ _
            _ = CX2 * ‖(∑ n ∈ σ, a n • Φ (z n)).1‖ := by rw [h1]
            _ ≤ max CX2 CY2 * max ‖(∑ n ∈ σ, a n • Φ (z n)).1‖
                ‖(∑ n ∈ σ, a n • Φ (z n)).2‖ :=
              mul_le_mul (le_max_left _ _) (le_max_left _ _) (hX.norm_nonneg _)
                (hCX2_pos.le.trans (le_max_left _ _))
        · rw [h4]
          calc
            ‖∑ k ∈ _, a (β k).1 • uY (πY k)‖
                ≤ CY2 * ‖∑ k ∈ _, a (β k).1 • u'Y k‖ := hCY2 _ _
            _ = CY2 * ‖(∑ n ∈ σ, a n • Φ (z n)).2‖ := by rw [h2]
            _ ≤ max CX2 CY2 * max ‖(∑ n ∈ σ, a n • Φ (z n)).1‖
                ‖(∑ n ∈ σ, a n • Φ (z n)).2‖ :=
              mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
                (hCX2_pos.le.trans (le_max_left _ _))
    exact ⟨π, (NormedSpace.isQuasiEquivalentSeq_comp_equiv hZ hZ Φ z).symm.trans hΦ_equiv⟩
  rw [NormedSpace.hasUTAPQuasiUnconditionalBasis_iff]
  refine ⟨⟨b_ref, eb_ref, hb_ref⟩, fun z₁ z₂ ez₁ ez₂ hz₁ hz₂ ↦ ?_⟩
  obtain ⟨π₁, hπ₁⟩ := hperm_ref z₁ ez₁ hz₁
  obtain ⟨π₂, hπ₂⟩ := hperm_ref z₂ ez₂ hz₂
  refine ⟨π₁.trans π₂.symm, hπ₁.trans ?_⟩
  have hcomp : (b_ref ∘ π₁) = (b_ref ∘ π₂) ∘ (π₁.trans π₂.symm) := by
    funext n; simp
  rw [hcomp]
  exact (hπ₂.symm).comp_equiv (π₁.trans π₂.symm)

end PolydiscHardySplitting

end
