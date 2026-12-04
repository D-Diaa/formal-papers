/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockShiftPot

import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleCells

/-!
# Total-Variation Block-Shift Equivalence for Conditional GOE Gibbs Measures

Completes the potential-shift error bounds (`abs_farMatch_shift_sub_le`,
`abs_near_shift_sub_le`, `exists_shifted_potential_const_bound`) and proves
Link 2 (`exists_N0_goeCondBlock_shiftTV_le`).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 4b. Far-match, near-wall, and total potential shift bounds -/

private lemma blockExt_card_le {N a K : ℕ} :
    (Finset.univ : Finset (BlockExt N a K)).card ≤ N := by
  have hinj : Function.Injective (fun r : BlockExt N a K ↦ r.1) := fun r₁ r₂ h ↦ by
    ext; exact congrArg Fin.val h
  calc (Finset.univ : Finset (BlockExt N a K)).card
      = ((Finset.univ : Finset (BlockExt N a K)).image fun r ↦ r.1).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = N := Finset.card_fin N

lemma abs_farMatch_shift_sub_le {κ' κ₀ E : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hκ₀_le : κ₀ ≤ κ' / 2)
    (hE_mem : E ∈ Icc (-2 + κ₀ / 2) (2 - κ₀ / 2))
    {N a a' K : ℕ} (_ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    (hN1 : 1 ≤ N) (hK1 : 1 ≤ K) (hNκ₀ : 2 ≤ κ₀ * (N : ℝ))
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (_ha'_lo : κ' * (N : ℝ) ≤ (a' : ℝ) + 1)
    (_ha'K_hi : ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hm_small : (K : ℝ) + ((((a' : ℤ) - (a : ℤ)).natAbs : ℝ)) + 2 ≤ (κ' / 4) * (N : ℝ))
    (v : Fin K → ℝ) {B₀ B₁ δ_blk δ_E δ_tot : ℝ}
    (hB₀_nn : 0 ≤ B₀) (_hB₁_nn : 0 ≤ B₁) (hδblk_nn : 0 ≤ δ_blk)
    (hδE_nn : 0 ≤ δ_E) (hδtot_nn : 0 ≤ δ_tot)
    (hB₀_le : B₀ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ))
    (hB₁_le : B₁ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ))
    (hv0 : ∀ j : Fin K, |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ B₀)
    (hv1 : ∀ j : Fin K,
      |(v j + (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) / ((N : ℝ) * stdSemicircleDensity E)) -
        classicalIncLoc N (blockIdx (le_of_lt hN') j)| ≤ B₁)
    (hblk_sh : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
        classicalIncLoc N (blockIdx (le_of_lt hN) j) -
        (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) / ((N : ℝ) * stdSemicircleDensity E)| ≤ δ_blk)
    (hblk_E : ∀ j : Fin K, |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤ δ_E)
    (hblk_tot : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
        classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ δ_tot) :
    let m : ℤ := (a' : ℤ) - (a : ℤ)
    let ρ₀ := stdSemicircleDensity E
    let Δ : ℝ := (m : ℝ) / ((N : ℝ) * ρ₀)
    let L_ρ := 1 / (Real.pi * Real.sqrt ((κ₀ / 2) * (4 - κ₀ / 2)))
    let C_sp := 2 * Real.pi / Real.sqrt κ₀
    let C_lin := L_ρ * C_sp / ρ₀
    let R0 := (extShiftFinset0 (N := N) (a := a) (K := K) m).2.1
    let sh := shiftBlockExt (N := N) (a := a) (K := K) ha' hN' m
    let f0 : Fin K → BlockExt N a K → ℝ := fun j r ↦
      Real.log (if r.1.val < a then v j - classicalIncLoc N r.1 else classicalIncLoc N r.1 - v j)
    let g0 : Fin K → BlockExt N a K → ℝ := fun j r ↦
      Real.log (if r.1.val < a then
        classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
      else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))
    let f1 : Fin K → BlockExt N a' K → ℝ := fun j r' ↦
      Real.log (if r'.1.val < a' then (v j + Δ) - classicalIncLoc N r'.1
        else classicalIncLoc N r'.1 - (v j + Δ))
    let g1 : Fin K → BlockExt N a' K → ℝ := fun j r' ↦
      Real.log (if r'.1.val < a' then
        classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N r'.1
      else classicalIncLoc N r'.1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))
    let L_log := 2 * (Real.log (max 1 N : ℝ) + 1)
    let C_b := δ_blk + C_lin * (|(m : ℝ)| / (N : ℝ)) * (δ_E + C_sp * (|(m : ℝ)| / (N : ℝ)))
    |∑ j : Fin K, ∑ r ∈ R0, ((f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r))| ≤
      2 * (K : ℝ) * (((N : ℝ) / Real.pi) * δ_blk * L_log +
        B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * L_log +
        B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * L_log +
        B₀ * (16 / (Real.pi * κ') ^ 2) * ((N : ℝ) * δ_tot + 4 * |(m : ℝ)|)) := by
  intro m ρ₀ Δ L_ρ C_sp C_lin R0 sh f0 g0 f1 g1 L_log C_b
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ₀_pos : 0 < κ₀ := hκ₀.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let R_bulk := R0.filter fun r ↦
    κ₀ * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧ (r.1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) ∧
    κ₀ * (N : ℝ) ≤ ((sh r).1.val + 1 : ℝ) ∧ ((sh r).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ)
  let R_nonbulk := R0.filter fun r ↦
    ¬(κ₀ * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧ (r.1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) ∧
      κ₀ * (N : ℝ) ≤ ((sh r).1.val + 1 : ℝ) ∧ ((sh r).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ))
  have hR0_props : ∀ r ∈ R0,
      ((r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val) ∧
        0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) ∧
        (sh r).1.val = ((r.1.val : ℤ) + m).toNat ∧
        (r.1.val < a ↔ (sh r).1.val < a')) := fun r hr ↦ by
    simp only [R0, extShiftFinset0_def, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hv := shiftBlockExt_val ha' hN' hr.2.1 hr.2.2
    have hlt := r.2
    refine ⟨hr.1, hr.2.1, hr.2.2, hv, ?_⟩
    rw [hv]; omega
  have hterm_pt : ∀ j : Fin K, ∀ r ∈ R0,
      let γ_j := classicalIncLoc N (blockIdx (le_of_lt hN) j)
      let γ'_j := classicalIncLoc N (blockIdx (le_of_lt hN') j)
      let γ_r := classicalIncLoc N r.1
      let γ'_r := classicalIncLoc N (sh r).1
      let D₀ := if r.1.val < a then γ_j - γ_r else γ_r - γ_j
      let D₁ := if r.1.val < a then γ'_j - γ'_r else γ'_r - γ'_j
      let d := ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs
      K ≤ d ∧
      Real.pi * (d : ℝ) / (N : ℝ) ≤ D₀ ∧
      Real.pi * (d : ℝ) / (N : ℝ) ≤ D₁ ∧
      |(f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r)| ≤
        2 * (δ_blk / D₁ + B₀ * |(γ'_j - γ_j) - (γ'_r - γ_r)| / (D₀ * D₁)) := by
    intro j r hr
    obtain ⟨hfar, hm1, hm2, hshv, hlt_iff⟩ := hR0_props r hr
    intro γ_j γ'_j γ_r γ'_r D₀ D₁ d
    have hd_ge : K ≤ d := by
      dsimp only [d]; have hj := j.isLt; omega
    have hD₀_ge : Real.pi * (d : ℝ) / (N : ℝ) ≤ D₀ := by
      dsimp only [D₀, γ_j, γ_r, d]
      split_ifs with hlt
      · have hle : r.1 ≤ blockIdx (le_of_lt hN) j := by
          rw [Fin.le_def, blockIdx_def]; dsimp; omega
        have hsub := classicalIncLoc_sub_ge hN1 hle
        have hnat : (blockIdx (le_of_lt hN) j).val - r.1.val =
            ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs := by
          rw [blockIdx_def]; dsimp; omega
        rwa [hnat] at hsub
      · have hle : blockIdx (le_of_lt hN) j ≤ r.1 := by
          rw [Fin.le_def, blockIdx_def]; dsimp; have := r.2; omega
        have hsub := classicalIncLoc_sub_ge hN1 hle
        have hnat : r.1.val - (blockIdx (le_of_lt hN) j).val =
            ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs := by
          rw [blockIdx_def]; dsimp; omega
        rwa [hnat] at hsub
    have hD₁_ge : Real.pi * (d : ℝ) / (N : ℝ) ≤ D₁ := by
      dsimp only [D₁, γ'_j, γ'_r, d]
      split_ifs with hlt
      · have hlt' : (sh r).1.val < a' := hlt_iff.mp hlt
        have hle : (sh r).1 ≤ blockIdx (le_of_lt hN') j := by
          rw [Fin.le_def, blockIdx_def]; dsimp; omega
        have hsub := classicalIncLoc_sub_ge hN1 hle
        have hnat : (blockIdx (le_of_lt hN') j).val - (sh r).1.val =
            ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs := by
          rw [blockIdx_def]; dsimp; omega
        rwa [hnat] at hsub
      · have hlt' : ¬((sh r).1.val < a') := fun h ↦ hlt (hlt_iff.mpr h)
        have hle : blockIdx (le_of_lt hN') j ≤ (sh r).1 := by
          rw [Fin.le_def, blockIdx_def]; dsimp; have := (sh r).2; omega
        have hsub := classicalIncLoc_sub_ge hN1 hle
        have hnat : (sh r).1.val - (blockIdx (le_of_lt hN') j).val =
            ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs := by
          rw [blockIdx_def]; dsimp; omega
        rwa [hnat] at hsub
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le hK1 hd_ge)
    have hK_le_d : (K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
    have hD₀_pos : 0 < D₀ := lt_of_lt_of_le (by positivity) hD₀_ge
    have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_ge
    have hD₀_K : Real.pi * (K : ℝ) / (N : ℝ) ≤ D₀ :=
      (by gcongr : Real.pi * (K : ℝ) / (N : ℝ) ≤ Real.pi * (d : ℝ) / (N : ℝ)).trans hD₀_ge
    have hD₁_K : Real.pi * (K : ℝ) / (N : ℝ) ≤ D₁ :=
      (by gcongr : Real.pi * (K : ℝ) / (N : ℝ) ≤ Real.pi * (d : ℝ) / (N : ℝ)).trans hD₁_ge
    let s : ℝ := if r.1.val < a then 1 else -1
    let u₀ : ℝ := v j - γ_j
    let u₁ : ℝ := (v j + Δ) - γ'_j
    have hu₀_bd : |u₀| ≤ B₀ := hv0 j
    have hu₁_bd : |u₁| ≤ B₁ := hv1 j
    have hx₀_bd : |s * u₀ / D₀| ≤ 1 / 2 := by
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      rw [abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hD₀_pos, div_le_iff₀ hD₀_pos]
      calc |u₀| ≤ B₀ := hu₀_bd
        _ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ) := hB₀_le
        _ = (1 / 2) * (Real.pi * (K : ℝ) / (N : ℝ)) := by ring
        _ ≤ (1 / 2) * D₀ := by gcongr
    have hx₁_bd : |s * u₁ / D₁| ≤ 1 / 2 := by
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      rw [abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hD₁_pos, div_le_iff₀ hD₁_pos]
      calc |u₁| ≤ B₁ := hu₁_bd
        _ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ) := hB₁_le
        _ = (1 / 2) * (Real.pi * (K : ℝ) / (N : ℝ)) := by ring
        _ ≤ (1 / 2) * D₁ := by gcongr
    have h1x₀_pos : 0 < 1 + s * u₀ / D₀ := by linarith [(abs_le.mp hx₀_bd).1]
    have h1x₁_pos : 0 < 1 + s * u₁ / D₁ := by linarith [(abs_le.mp hx₁_bd).1]
    have hlog0 : f0 j r - g0 j r = Real.log (1 + s * u₀ / D₀) := by
      dsimp only [f0, g0]
      split_ifs with hlt
      · have hs1 : s = 1 := by dsimp only [s]; simp [hlt]
        have hD0eq : D₀ = γ_j - γ_r := by dsimp only [D₀]; simp [hlt]
        have h1pos : 0 < 1 + (v j - γ_j) / (γ_j - γ_r) := by
          simpa [hs1, u₀, hD0eq] using h1x₀_pos
        have hD0pos' : 0 < γ_j - γ_r := by simpa [hD0eq] using hD₀_pos
        have heq : v j - γ_r = (γ_j - γ_r) * (1 + (v j - γ_j) / (γ_j - γ_r)) := by
          field_simp [hD0pos'.ne']; ring
        change Real.log (v j - γ_r) - Real.log (γ_j - γ_r) = Real.log (1 + s * u₀ / D₀)
        rw [heq, Real.log_mul hD0pos'.ne' h1pos.ne', add_sub_cancel_left, hs1, hD0eq]
        simp [u₀]
      · have hs1 : s = -1 := by dsimp only [s]; simp [hlt]
        have hD0eq : D₀ = γ_r - γ_j := by dsimp only [D₀]; simp [hlt]
        have h1pos : 0 < 1 + (-1) * (v j - γ_j) / (γ_r - γ_j) := by
          simpa [hs1, u₀, hD0eq] using h1x₀_pos
        have hD0pos' : 0 < γ_r - γ_j := by simpa [hD0eq] using hD₀_pos
        have heq : γ_r - v j = (γ_r - γ_j) * (1 + (-1) * (v j - γ_j) / (γ_r - γ_j)) := by
          field_simp [hD0pos'.ne']; ring
        change Real.log (γ_r - v j) - Real.log (γ_r - γ_j) = Real.log (1 + s * u₀ / D₀)
        rw [heq, Real.log_mul hD0pos'.ne' h1pos.ne', add_sub_cancel_left, hs1, hD0eq]
    have hlog1 : f1 j (sh r) - g1 j (sh r) = Real.log (1 + s * u₁ / D₁) := by
      dsimp only [f1, g1]
      split_ifs with hlt1
      · have hlt : r.1.val < a := hlt_iff.mpr hlt1
        have hs1 : s = 1 := by dsimp only [s]; simp [hlt]
        have hD1eq : D₁ = γ'_j - γ'_r := by dsimp only [D₁]; simp [hlt]
        have h1pos : 0 < 1 + ((v j + Δ) - γ'_j) / (γ'_j - γ'_r) := by
          simpa [hs1, u₁, hD1eq] using h1x₁_pos
        have hD1pos' : 0 < γ'_j - γ'_r := by simpa [hD1eq] using hD₁_pos
        have heq : (v j + Δ) - γ'_r =
            (γ'_j - γ'_r) * (1 + ((v j + Δ) - γ'_j) / (γ'_j - γ'_r)) := by
          field_simp [hD1pos'.ne']; ring
        change Real.log ((v j + Δ) - γ'_r) - Real.log (γ'_j - γ'_r) =
          Real.log (1 + s * u₁ / D₁)
        rw [heq, Real.log_mul hD1pos'.ne' h1pos.ne', add_sub_cancel_left, hs1, hD1eq]
        simp [u₁]
      · have hlt : ¬(r.1.val < a) := fun h ↦ hlt1 (hlt_iff.mp h)
        have hs1 : s = -1 := by dsimp only [s]; simp [hlt]
        have hD1eq : D₁ = γ'_r - γ'_j := by dsimp only [D₁]; simp [hlt]
        have h1pos : 0 < 1 + (-1) * ((v j + Δ) - γ'_j) / (γ'_r - γ'_j) := by
          simpa [hs1, u₁, hD1eq] using h1x₁_pos
        have hD1pos' : 0 < γ'_r - γ'_j := by simpa [hD1eq] using hD₁_pos
        have heq : γ'_r - (v j + Δ) =
            (γ'_r - γ'_j) * (1 + (-1) * ((v j + Δ) - γ'_j) / (γ'_r - γ'_j)) := by
          field_simp [hD1pos'.ne']; ring
        change Real.log (γ'_r - (v j + Δ)) - Real.log (γ'_r - γ'_j) =
          Real.log (1 + s * u₁ / D₁)
        rw [heq, Real.log_mul hD1pos'.ne' h1pos.ne', add_sub_cancel_left, hs1, hD1eq]
    have hlog_bd := abs_log_one_add_sub_le hx₁_bd hx₀_bd
    rw [← hlog1, ← hlog0] at hlog_bd
    have hs_diff : |(s * u₁ / D₁) - (s * u₀ / D₀)| = |u₁ / D₁ - u₀ / D₀| := by
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have heq : (s * u₁ / D₁) - (s * u₀ / D₀) = s * (u₁ / D₁ - u₀ / D₀) := by ring
      rw [heq, abs_mul, hs_abs, one_mul]
    rw [hs_diff] at hlog_bd
    have hsplit_rat : u₁ / D₁ - u₀ / D₀ =
        (u₁ - u₀) / D₁ + u₀ * (D₀ - D₁) / (D₀ * D₁) := by
      field_simp [hD₀_pos.ne', hD₁_pos.ne']; ring
    have hu_diff : |u₁ - u₀| ≤ δ_blk := by
      have heq : u₁ - u₀ = -(γ'_j - γ_j - Δ) := by
        dsimp only [u₁, u₀]; ring
      rw [heq, abs_neg]
      exact hblk_sh j
    have hD_diff : |D₀ - D₁| = |(γ'_j - γ_j) - (γ'_r - γ_r)| := by
      dsimp only [D₀, D₁]
      split_ifs
      · rw [abs_sub_comm]; congr 1; ring
      · congr 1; ring
    have hrat_bd : |u₁ / D₁ - u₀ / D₀| ≤
        δ_blk / D₁ + B₀ * |(γ'_j - γ_j) - (γ'_r - γ_r)| / (D₀ * D₁) := by
      rw [hsplit_rat]
      calc |(u₁ - u₀) / D₁ + u₀ * (D₀ - D₁) / (D₀ * D₁)|
          ≤ |(u₁ - u₀) / D₁| + |u₀ * (D₀ - D₁) / (D₀ * D₁)| := abs_add_le _ _
        _ = |u₁ - u₀| / D₁ + |u₀| * |D₀ - D₁| / (D₀ * D₁) := by
            rw [abs_div, abs_div, abs_mul, abs_of_pos hD₁_pos,
              abs_of_pos (mul_pos hD₀_pos hD₁_pos)]
        _ ≤ δ_blk / D₁ + B₀ * |(γ'_j - γ_j) - (γ'_r - γ_r)| / (D₀ * D₁) := by
            rw [hD_diff]
            gcongr
    refine ⟨hd_ge, hD₀_ge, hD₁_ge, hlog_bd.trans (mul_le_mul_of_nonneg_left hrat_bd (by norm_num))⟩
  have hsum_d : ∀ j : Fin K, ∀ S : Finset (BlockExt N a K), S ⊆ R0 →
      ∑ r ∈ S, (1 : ℝ) / ((((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) ≤ L_log := by
    intro j S hS
    refine sum_inv_dist_finset_le S (a + j.val) (by omega) fun r hr ↦ ?_
    obtain ⟨hfar, _⟩ := hR0_props r (hS hr)
    have hj := j.isLt
    omega
  have hblk_sum : ∀ j : Fin K,
      ∑ r ∈ R0, 2 * (δ_blk / (if r.1.val < a then
        classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
      else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))) ≤
        2 * ((N : ℝ) / Real.pi) * δ_blk * L_log := fun j ↦ by
    have hpt : ∀ r ∈ R0,
        2 * (δ_blk / (if r.1.val < a then
          classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
        else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))) ≤
          2 * ((N : ℝ) / Real.pi) * δ_blk *
            (1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) := fun r hr ↦ by
      obtain ⟨hd_ge, _, hD₁_ge, _⟩ := hterm_pt j r hr
      set d := ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le hK1 hd_ge)
      set D₁ := if r.1.val < a then
        classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
      else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)
      have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_ge
      have hinv : 1 / D₁ ≤ ((N : ℝ) / Real.pi) * (1 / (d : ℝ)) := by
        rw [div_le_iff₀ hD₁_pos]
        have h1 : Real.pi * (d : ℝ) ≤ D₁ * (N : ℝ) := (div_le_iff₀ hN_pos).mp hD₁_ge
        calc 1 ≤ D₁ * (N : ℝ) / (Real.pi * (d : ℝ)) := by
                rw [le_div_iff₀ (by positivity)]; simpa using h1
          _ = ((N : ℝ) / Real.pi) * (1 / (d : ℝ)) * D₁ := by ring
      calc 2 * (δ_blk / D₁) = 2 * (δ_blk * (1 / D₁)) := by rw [div_eq_mul_one_div]
        _ ≤ 2 * (δ_blk * (((N : ℝ) / Real.pi) * (1 / (d : ℝ)))) := by gcongr
        _ = 2 * ((N : ℝ) / Real.pi) * δ_blk * (1 / (d : ℝ)) := by ring
    calc ∑ r ∈ R0, _
        ≤ ∑ r ∈ R0, 2 * ((N : ℝ) / Real.pi) * δ_blk *
            (1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 2 * ((N : ℝ) / Real.pi) * δ_blk *
            ∑ r ∈ R0, 1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ((N : ℝ) / Real.pi) * δ_blk * L_log := by
          gcongr
          exact hsum_d j R0 (Subset.rfl)
  have hbulk_sum2 : ∀ j : Fin K,
      ∑ r ∈ R_bulk,
        2 * (B₀ * |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| /
          ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
           (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)))) ≤
        2 * (B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * L_log +
          B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * L_log) := fun j ↦ by
    have hpt_bulk : ∀ r ∈ R_bulk,
        2 * (B₀ * |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| /
          ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
           (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)))) ≤
          2 * (B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) *
              (1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) +
            B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) *
              (1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ))) := fun r hr ↦ by
      dsimp only [R_bulk] at hr
      rw [Finset.mem_filter] at hr
      obtain ⟨hr0, hκ1, hκ2, hκ3, hκ4⟩ := hr
      obtain ⟨hfar, hm1, hm2, hshv, _⟩ := hR0_props r hr0
      obtain ⟨hd_ge, hD₀_ge, hD₁_ge, _⟩ := hterm_pt j r hr0
      set d := ((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs
      set γ_j := classicalIncLoc N (blockIdx (le_of_lt hN) j)
      set γ_r := classicalIncLoc N r.1
      set γ'_j := classicalIncLoc N (blockIdx (le_of_lt hN') j)
      set γ'_r := classicalIncLoc N (sh r).1
      set D₀ := if r.1.val < a then γ_j - γ_r else γ_r - γ_j
      set D₁ := if r.1.val < a then γ'_j - γ'_r else γ'_r - γ'_j
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le hK1 hd_ge)
      have hD₀_pos : 0 < D₀ := lt_of_lt_of_le (by positivity) hD₀_ge
      have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_ge
      have hm_eq : ((sh r).1.val : ℤ) = (r.1.val : ℤ) + m := by rw [hshv]; omega
      have hsh_r := abs_classicalIncLoc_shift_sub_le hN1 hκ₀ hNκ₀ hE_mem hm_eq hκ1 hκ2 hκ3 hκ4
      have hγrE : |γ_r - E| ≤ D₀ + δ_E := by
        have hD₀_abs : D₀ = |γ_r - γ_j| := by
          have hD₀' := hD₀_pos
          dsimp only [D₀] at hD₀' ⊢; split_ifs with hlt
          · simp only [hlt, ↓reduceIte] at hD₀'
            rw [abs_sub_comm, abs_of_pos hD₀']
          · simp only [hlt, ↓reduceIte] at hD₀'
            rw [abs_of_pos hD₀']
        calc |γ_r - E| = |(γ_r - γ_j) + (γ_j - E)| := by ring_nf
          _ ≤ |γ_r - γ_j| + |γ_j - E| := abs_add_le _ _
          _ ≤ D₀ + δ_E := by rw [← hD₀_abs]; gcongr; exact hblk_E j
      have hD_diff : |(γ'_j - γ_j) - (γ'_r - γ_r)| ≤
          C_b + C_lin * (|(m : ℝ)| / (N : ℝ)) * D₀ := by
        have heq : (γ'_j - γ_j) - (γ'_r - γ_r) =
            (γ'_j - γ_j - Δ) - (γ'_r - γ_r - Δ) := by ring
        rw [heq]
        have hC_nn : 0 ≤ C_lin * (|(m : ℝ)| / (N : ℝ)) := by
          dsimp only [C_lin, L_ρ, C_sp]
          have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr
            ⟨by linarith [hE_mem.1, hκ₀.1], by linarith [hE_mem.2, hκ₀.1]⟩
          positivity
        calc |(γ'_j - γ_j - Δ) - (γ'_r - γ_r - Δ)|
            ≤ |γ'_j - γ_j - Δ| + |γ'_r - γ_r - Δ| := abs_sub _ _
          _ ≤ δ_blk + C_lin * (|(m : ℝ)| / (N : ℝ)) *
                (|γ_r - E| + C_sp * (|(m : ℝ)| / (N : ℝ))) := by
              gcongr; exact hblk_sh j
          _ ≤ δ_blk + C_lin * (|(m : ℝ)| / (N : ℝ)) *
                (D₀ + δ_E + C_sp * (|(m : ℝ)| / (N : ℝ))) := by gcongr
          _ = C_b + C_lin * (|(m : ℝ)| / (N : ℝ)) * D₀ := by
              dsimp only [C_b]; ring
      have hinv_D₁ : 1 / D₁ ≤ ((N : ℝ) / Real.pi) * (1 / (d : ℝ)) := by
        rw [div_le_iff₀ hD₁_pos]
        have h1 : Real.pi * (d : ℝ) ≤ D₁ * (N : ℝ) := (div_le_iff₀ hN_pos).mp hD₁_ge
        calc 1 ≤ (D₁ * (N : ℝ) / (Real.pi * (d : ℝ))) := by
                rw [le_div_iff₀ (by positivity)]; simpa using h1
          _ = ((N : ℝ) / Real.pi) * (1 / (d : ℝ)) * D₁ := by ring
      have hinv_D₀ : 1 / D₀ ≤ ((N : ℝ) / Real.pi) / (K : ℝ) := by
        have hD₀_K : Real.pi * (K : ℝ) / (N : ℝ) ≤ D₀ :=
          (by gcongr : Real.pi * (K : ℝ) / (N : ℝ) ≤ Real.pi * (d : ℝ) / (N : ℝ)).trans hD₀_ge
        have h1 : Real.pi * (K : ℝ) ≤ D₀ * (N : ℝ) := (div_le_iff₀ hN_pos).mp hD₀_K
        rw [div_le_iff₀ hD₀_pos]
        calc 1 ≤ D₀ * (N : ℝ) / (Real.pi * (K : ℝ)) := by
                rw [le_div_iff₀ (by positivity)]; simpa using h1
          _ = ((N : ℝ) / Real.pi) / (K : ℝ) * D₀ := by ring
      have hCb_nn : 0 ≤ C_b := by
        dsimp only [C_b, C_lin, L_ρ, C_sp]
        have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr
          ⟨by linarith [hE_mem.1, hκ₀.1], by linarith [hE_mem.2, hκ₀.1]⟩
        positivity
      have hCl_nn : 0 ≤ C_lin := by
        dsimp only [C_lin, L_ρ, C_sp]
        have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr
          ⟨by linarith [hE_mem.1, hκ₀.1], by linarith [hE_mem.2, hκ₀.1]⟩
        positivity
      have h2 : B₀ * |(γ'_j - γ_j) - (γ'_r - γ_r)| / (D₀ * D₁) ≤
          B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * (1 / (d : ℝ)) +
          B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * (1 / (d : ℝ)) := by
        calc B₀ * |(γ'_j - γ_j) - (γ'_r - γ_r)| / (D₀ * D₁)
            ≤ B₀ * (C_b + C_lin * (|(m : ℝ)| / (N : ℝ)) * D₀) / (D₀ * D₁) := by gcongr
          _ = B₀ * C_b * (1 / D₀) * (1 / D₁) +
              B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * (1 / D₁) := by
              field_simp [hD₀_pos.ne', hD₁_pos.ne']
          _ ≤ B₀ * C_b * (((N : ℝ) / Real.pi) / (K : ℝ)) *
                (((N : ℝ) / Real.pi) * (1 / (d : ℝ))) +
              B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) *
                (((N : ℝ) / Real.pi) * (1 / (d : ℝ))) := by gcongr
          _ = B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * (1 / (d : ℝ)) +
              B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * (1 / (d : ℝ)) := by
              ring
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hCb_nn : 0 ≤ C_b := by
      dsimp only [C_b, C_lin, L_ρ, C_sp]
      have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr
        ⟨by linarith [hE_mem.1, hκ₀.1], by linarith [hE_mem.2, hκ₀.1]⟩
      positivity
    have hCl_nn : 0 ≤ C_lin := by
      dsimp only [C_lin, L_ρ, C_sp]
      have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr
        ⟨by linarith [hE_mem.1, hκ₀.1], by linarith [hE_mem.2, hκ₀.1]⟩
      positivity
    have hs_bd := hsum_d j R_bulk (Finset.filter_subset _ _)
    calc ∑ r ∈ R_bulk, _
        ≤ ∑ r ∈ R_bulk, 2 * (B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) *
              (1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) +
            B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) *
              (1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ))) :=
          Finset.sum_le_sum hpt_bulk
      _ = 2 * (B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) *
              (∑ r ∈ R_bulk, 1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) +
            B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) *
              (∑ r ∈ R_bulk, 1 / (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ))) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * L_log +
            B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * L_log) := by
          gcongr
  have hnonbulk_sum2 : ∀ j : Fin K,
      ∑ r ∈ R_nonbulk,
        2 * (B₀ * |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| /
          ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
           (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)))) ≤
        2 * (B₀ * (16 / (Real.pi * κ') ^ 2) * ((N : ℝ) * δ_tot + 4 * |(m : ℝ)|)) := fun j ↦ by
    have hD_gap : ∀ r ∈ R_nonbulk,
        (κ' / 4) * (N : ℝ) ≤ ((((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) := by
      intro r hr
      dsimp only [R_nonbulk] at hr
      rw [Finset.mem_filter] at hr
      obtain ⟨hr0, hnot⟩ := hr
      obtain ⟨hfar, hm1, hm2, hshv, _⟩ := hR0_props r hr0
      have hj_lt : (j.val : ℝ) < (K : ℝ) := by exact_mod_cast j.isLt
      have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by
        have : ((a + K : ℕ) : ℝ) = (a : ℝ) + (K : ℝ) := Nat.cast_add a K
        linarith
      have h_or : (r.1.val + 1 : ℝ) < κ₀ * (N : ℝ) ∨ (1 - κ₀) * (N : ℝ) < (r.1.val + 1 : ℝ) ∨
          ((sh r).1.val + 1 : ℝ) < κ₀ * (N : ℝ) ∨
          (1 - κ₀) * (N : ℝ) < ((sh r).1.val + 1 : ℝ) := by
        by_contra hcon; push Not at hcon; exact hnot hcon
      have hm_le : |(m : ℝ)| ≤ (m.natAbs : ℝ) := by
        have h1 : |(m : ℝ)| = ((m.natAbs : ℕ) : ℝ) := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        exact le_of_eq h1
      have hsh_real : ((sh r).1.val : ℝ) = (r.1.val : ℝ) + (m : ℝ) := by
        have : ((sh r).1.val : ℤ) = (r.1.val : ℤ) + m := by rw [hshv]; omega
        exact_mod_cast this
      have hd_abs : ((((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) =
          |(r.1.val : ℝ) - ((a : ℝ) + (j.val : ℝ))| := by
        have h1 : (((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ) =
            |((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ) : ℝ)| := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
        rw [h1, Int.cast_natCast, Int.cast_natCast, Nat.cast_add]
      rw [hd_abs]
      have hκ₀N_le : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) := by gcongr
      rcases h_or with h1 | h1 | h1 | h1
      · have : (r.1.val : ℝ) < (a : ℝ) + (j.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith [Nat.cast_nonneg (α := ℝ) j.val]
      · have : (a : ℝ) + (j.val : ℝ) < (r.1.val : ℝ) := by linarith
        rw [abs_of_pos (by linarith)]
        linarith
      · have hr_lt : (r.1.val : ℝ) < κ₀ * (N : ℝ) - 1 + (m.natAbs : ℝ) := by
          linarith [(abs_le.mp hm_le).1]
        have : (r.1.val : ℝ) < (a : ℝ) + (j.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith [Nat.cast_nonneg (α := ℝ) j.val]
      · have hr_gt : (1 - κ₀) * (N : ℝ) - 1 - (m.natAbs : ℝ) < (r.1.val : ℝ) := by
          linarith [(abs_le.mp hm_le).2]
        have : (a : ℝ) + (j.val : ℝ) < (r.1.val : ℝ) := by linarith
        rw [abs_of_pos (by linarith)]
        linarith
    have hpt_nb : ∀ r ∈ R_nonbulk,
        2 * (B₀ * |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| /
          ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
           (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)))) ≤
          2 * (B₀ * (16 / (Real.pi * κ') ^ 2) *
            (δ_tot + (if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) then
              |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1|
            else 0))) := fun r hr ↦ by
      dsimp only [R_nonbulk] at hr
      rw [Finset.mem_filter] at hr
      have hr0 := hr.1
      obtain ⟨_, hm1, hm2, hshv, _⟩ := hR0_props r hr0
      obtain ⟨_, hD₀_ge, hD₁_ge, _⟩ := hterm_pt j r hr0
      have hd_gap := hD_gap r (Finset.mem_filter.mpr hr)
      have hD₀_lb : Real.pi * κ' / 4 ≤
          (if r.1.val < a then
            classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
          else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) := by
        calc Real.pi * κ' / 4
            = Real.pi * ((κ' / 4) * (N : ℝ)) / (N : ℝ) := by field_simp [hN_pos.ne']
          _ ≤ Real.pi * ((((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) / (N : ℝ) := by
              gcongr
          _ ≤ _ := hD₀_ge
      have hD₁_lb : Real.pi * κ' / 4 ≤
          (if r.1.val < a then
            classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
          else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)) := by
        calc Real.pi * κ' / 4
            = Real.pi * ((κ' / 4) * (N : ℝ)) / (N : ℝ) := by field_simp [hN_pos.ne']
          _ ≤ Real.pi * ((((r.1.val : ℤ) - ((a + j.val : ℕ) : ℤ)).natAbs : ℝ)) / (N : ℝ) := by
              gcongr
          _ ≤ _ := hD₁_ge
      have hprod_lb : (Real.pi * κ') ^ 2 / 16 ≤
          (if r.1.val < a then
            classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
          else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
          (if r.1.val < a then
            classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
          else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)) := by
        calc (Real.pi * κ') ^ 2 / 16
            = (Real.pi * κ' / 4) * (Real.pi * κ' / 4) := by ring
          _ ≤ _ := mul_le_mul hD₀_lb hD₁_lb (by positivity)
              ((by positivity : (0 : ℝ) ≤ Real.pi * κ' / 4).trans hD₀_lb)
      have hinv_prod : 1 / ((if r.1.val < a then
            classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
          else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
          (if r.1.val < a then
            classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
          else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))) ≤
          16 / (Real.pi * κ') ^ 2 := by
        calc 1 / ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
            (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)))
            ≤ 1 / ((Real.pi * κ') ^ 2 / 16) :=
              one_div_le_one_div_of_le (by positivity) hprod_lb
          _ = 16 / (Real.pi * κ') ^ 2 := by ring
      have hnum : |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| ≤
          δ_tot + (if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) then
            |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1|
          else 0) := by
        split_ifs with h_in
        · have heq_idx : (sh r).1 = ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ := by
            ext; exact hshv
          rw [heq_idx]
          calc |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
                  classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
                  (classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1)|
              ≤ |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
                  classicalIncLoc N (blockIdx (le_of_lt hN) j)| +
                |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1| :=
                abs_sub _ _
            _ ≤ δ_tot + _ := by gcongr; exact hblk_tot j
        · exfalso; exact h_in ⟨hm1, hm2⟩
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      let num := |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)|
      let tail := (if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) then
            |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1|
          else 0)
      have hnum' : num ≤ δ_tot + tail := hnum
      have htail_nn : 0 ≤ tail := by dsimp only [tail]; split_ifs <;> positivity
      calc B₀ * num * (1 / ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
            (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))))
          ≤ B₀ * (δ_tot + tail) * (16 / (Real.pi * κ') ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnum' hB₀_nn) hinv_prod
              (one_div_nonneg.mpr (le_trans (by positivity) hprod_lb)) (by positivity)
        _ = B₀ * (16 / (Real.pi * κ') ^ 2) * (δ_tot + tail) := by ring
    have hsum_sh : ∑ r ∈ R_nonbulk,
        (if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) then
          |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1|
        else 0) ≤ 4 * |(m : ℝ)| := by
      have hinj : ∀ r₁ ∈ R_nonbulk, ∀ r₂ ∈ R_nonbulk, r₁.1 = r₂.1 → r₁ = r₂ := fun r₁ _ r₂ _ h ↦ by
        ext; exact congrArg Fin.val h
      have hsub : R_nonbulk.image (fun r : BlockExt N a K ↦ r.1) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc ∑ r ∈ R_nonbulk, _
          = ∑ i ∈ R_nonbulk.image (fun r : BlockExt N a K ↦ r.1),
              (if h : 0 ≤ (i.val : ℤ) + m ∧ (i.val : ℤ) + m < (N : ℤ) then
                |classicalIncLoc N ⟨((i.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N i|
              else 0) := (Finset.sum_image hinj).symm
        _ ≤ ∑ i : Fin N,
              (if h : 0 ≤ (i.val : ℤ) + m ∧ (i.val : ℤ) + m < (N : ℤ) then
                |classicalIncLoc N ⟨((i.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N i|
              else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
              split_ifs <;> positivity
        _ ≤ 4 * |(m : ℝ)| := sum_abs_classicalIncLoc_shift_le hN1 m
    have hcard_le : (R_nonbulk.card : ℝ) ≤ (N : ℝ) := by
      have h1 : R_nonbulk.card ≤ (Finset.univ : Finset (BlockExt N a K)).card :=
        Finset.card_le_univ _
      exact_mod_cast h1.trans blockExt_card_le
    calc ∑ r ∈ R_nonbulk, _
        ≤ ∑ r ∈ R_nonbulk, 2 * (B₀ * (16 / (Real.pi * κ') ^ 2) *
            (δ_tot + (if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) then
              |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1|
            else 0))) := Finset.sum_le_sum hpt_nb
      _ = 2 * (B₀ * (16 / (Real.pi * κ') ^ 2) *
            ((R_nonbulk.card : ℝ) * δ_tot + ∑ r ∈ R_nonbulk,
              (if h : 0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) then
                |classicalIncLoc N ⟨((r.1.val : ℤ) + m).toNat, by omega⟩ - classicalIncLoc N r.1|
              else 0))) := by
          simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (B₀ * (16 / (Real.pi * κ') ^ 2) * ((N : ℝ) * δ_tot + 4 * |(m : ℝ)|)) := by
          gcongr
  have hj_sum : ∀ j : Fin K,
      ∑ r ∈ R0, |(f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r)| ≤
        2 * (((N : ℝ) / Real.pi) * δ_blk * L_log +
          B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * L_log +
          B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * L_log +
          B₀ * (16 / (Real.pi * κ') ^ 2) * ((N : ℝ) * δ_tot + 4 * |(m : ℝ)|)) := fun j ↦ by
    have hsplit_pt : ∑ r ∈ R0, |(f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r)| ≤
        (∑ r ∈ R0, 2 * (δ_blk / (if r.1.val < a then
          classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
        else classicalIncLoc N (sh r).1 - classicalIncLoc N (blockIdx (le_of_lt hN') j)))) +
        (∑ r ∈ R0, 2 * (B₀ * |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| /
          ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
           (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 -
              classicalIncLoc N (blockIdx (le_of_lt hN') j))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have h4 := (hterm_pt j r hr).2.2.2
      linarith
    have hR_part := (Finset.sum_filter_add_sum_filter_not R0 (fun r ↦
      κ₀ * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧ (r.1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) ∧
      κ₀ * (N : ℝ) ≤ ((sh r).1.val + 1 : ℝ) ∧ ((sh r).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ))
      (fun r ↦ 2 * (B₀ * |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
            (classicalIncLoc N (sh r).1 - classicalIncLoc N r.1)| /
          ((if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)) *
           (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N (sh r).1
            else classicalIncLoc N (sh r).1 -
              classicalIncLoc N (blockIdx (le_of_lt hN') j)))))).symm
    change _ = (∑ r ∈ R_bulk, _) + (∑ r ∈ R_nonbulk, _) at hR_part
    linarith [hsplit_pt, hR_part, hblk_sum j, hbulk_sum2 j, hnonbulk_sum2 j]
  calc |∑ j : Fin K, ∑ r ∈ R0, ((f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r))|
      ≤ ∑ j : Fin K, |∑ r ∈ R0, ((f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin K, ∑ r ∈ R0, |(f1 j (sh r) - g1 j (sh r)) - (f0 j r - g0 j r)| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin K, 2 * (((N : ℝ) / Real.pi) * δ_blk * L_log +
          B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * L_log +
          B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * L_log +
          B₀ * (16 / (Real.pi * κ') ^ 2) * ((N : ℝ) * δ_tot + 4 * |(m : ℝ)|)) :=
        Finset.sum_le_sum fun j _ ↦ hj_sum j
    _ = 2 * (K : ℝ) * (((N : ℝ) / Real.pi) * δ_blk * L_log +
          B₀ * C_b * ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * L_log +
          B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) * L_log +
          B₀ * (16 / (Real.pi * κ') ^ 2) * ((N : ℝ) * δ_tot + 4 * |(m : ℝ)|)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring


lemma abs_near_shift_sub_le {E : ℝ}
    {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    (hN1 : 1 ≤ N) (hK1 : 1 ≤ K)
    (hm_lo : K + ((a' : ℤ) - (a : ℤ)).natAbs < a)
    (hm_hi : a + 2 * K + ((a' : ℤ) - (a : ℤ)).natAbs < N)
    (j_cut : ℕ) (hj_cut1 : 1 ≤ j_cut) {w_gap B₀ B₁ δ_near : ℝ}
    (hwgap_pos : 0 < w_gap) (hδ_nn : 0 ≤ δ_near)
    (hB₀_cut : B₀ ≤ (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))
    (hB₁_cut : B₁ ≤ (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))
    (v : Fin K → ℝ)
    (hv0_ch : v ∈ blockChamber K (classicalIncLoc N (blockLeftIdx ha hN).1)
      (classicalIncLoc N (blockRightIdx hN).1))
    (hv1_ch : (fun j ↦ v j + (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) /
      ((N : ℝ) * stdSemicircleDensity E)) ∈
      blockChamber K (classicalIncLoc N (blockLeftIdx ha' hN').1)
        (classicalIncLoc N (blockRightIdx hN').1))
    (hv0 : ∀ j : Fin K, |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ B₀)
    (hv1 : ∀ j : Fin K,
      |(v j + (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) / ((N : ℝ) * stdSemicircleDensity E)) -
        classicalIncLoc N (blockIdx (le_of_lt hN') j)| ≤ B₁)
    (hwall0_L : w_gap ≤ v ⟨0, hK1⟩ - classicalIncLoc N (blockLeftIdx ha hN).1)
    (hwall0_R : w_gap ≤ classicalIncLoc N (blockRightIdx hN).1 -
      v ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩)
    (hwall1_L : w_gap ≤ (v ⟨0, hK1⟩ + (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) /
      ((N : ℝ) * stdSemicircleDensity E)) - classicalIncLoc N (blockLeftIdx ha' hN').1)
    (hwall1_R : w_gap ≤ classicalIncLoc N (blockRightIdx hN').1 -
      (v ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ + (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) /
        ((N : ℝ) * stdSemicircleDensity E)))
    (hnear_sh : ∀ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) ((a' : ℤ) - (a : ℤ))).1,
      |classicalIncLoc N (shiftBlockExt ha' hN' ((a' : ℤ) - (a : ℤ)) r).1 -
        classicalIncLoc N r.1 -
        (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) / ((N : ℝ) * stdSemicircleDensity E)| ≤ δ_near) :
    let m : ℤ := (a' : ℤ) - (a : ℤ)
    let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
    let R0 := (extShiftFinset0 (N := N) (a := a) (K := K) m).1
    let sh := shiftBlockExt (N := N) (a := a) (K := K) ha' hN' m
    let f0 : Fin K → BlockExt N a K → ℝ := fun j r ↦
      Real.log (if r.1.val < a then v j - classicalIncLoc N r.1 else classicalIncLoc N r.1 - v j)
    let f1 : Fin K → BlockExt N a' K → ℝ := fun j r' ↦
      Real.log (if r'.1.val < a' then (v j + Δ) - classicalIncLoc N r'.1
        else classicalIncLoc N r'.1 - (v j + Δ))
    |∑ j : Fin K, ∑ r ∈ R0, (f1 j (sh r) - f0 j r)| ≤
      2 * (j_cut : ℝ) ^ 2 * (δ_near / w_gap) +
      2 * (K : ℝ) ^ 2 * (δ_near / ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))) := by
  intro m Δ R0 sh f0 f1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hjc_pos : (0 : ℝ) < (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) := by
    have : (0 : ℝ) < j_cut := by exact_mod_cast hj_cut1
    positivity
  have hR0_props : ∀ r ∈ R0,
      ((r.1.val < a ∧ a < r.1.val + K) ∨ (a + K ≤ r.1.val ∧ r.1.val < a + 2 * K)) ∧
      0 ≤ (r.1.val : ℤ) + m ∧ (r.1.val : ℤ) + m < (N : ℤ) ∧
      (sh r).1.val = ((r.1.val : ℤ) + m).toNat ∧
      (r.1.val < a ↔ (sh r).1.val < a') := fun r hr ↦ by
    dsimp only [R0] at hr
    rw [extShiftFinset0_def] at hr
    rw [Finset.mem_filter] at hr
    have hnot := hr.2
    have hr2 := r.2
    have h1 : 0 ≤ (r.1.val : ℤ) + m := by omega
    have h2 : (r.1.val : ℤ) + m < (N : ℤ) := by omega
    have hv := shiftBlockExt_val ha' hN' h1 h2
    refine ⟨by omega, h1, h2, hv, ?_⟩
    rw [hv]; omega
  have hv0_mono : ∀ i j : Fin K, i ≤ j → v i ≤ v j := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h := hv0_ch; rw [blockChamber_def] at h; exact (h.1 hlt).le
  have hv1_mono : ∀ i j : Fin K, i ≤ j → v i + Δ ≤ v j + Δ := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h := hv1_ch; rw [blockChamber_def] at h; exact (h.1 hlt).le
  have hterm_all : ∀ j : Fin K, ∀ r ∈ R0, |f1 j (sh r) - f0 j r| ≤ δ_near / w_gap := fun j r hr ↦ by
    obtain ⟨_, _, _, hshv, hlt_iff⟩ := hR0_props r hr
    have hsh := hnear_sh r hr
    have h0_le : ⟨0, hK1⟩ ≤ j := by rw [Fin.le_def]; exact Nat.zero_le _
    have hj_le : j ≤ ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ := by
      rw [Fin.le_def]; dsimp; have := j.isLt; omega
    dsimp only [f1, f0]
    rcases lt_or_ge r.1.val a with hlt | hge
    · have hlt' : (sh r).1.val < a' := hlt_iff.mp hlt
      simp only [hlt', ↓reduceIte, hlt]
      have hrL : r.1 ≤ (blockLeftIdx ha hN).1 := by
        rw [Fin.le_def, blockLeftIdx_def]; dsimp; omega
      have hshrL : (sh r).1 ≤ (blockLeftIdx ha' hN').1 := by
        rw [Fin.le_def, blockLeftIdx_def]; dsimp; omega
      have ha0 : w_gap ≤ (v j + Δ) - classicalIncLoc N (sh r).1 := by
        have := (strictMono_classicalIncLoc N).monotone hshrL
        linarith [hv1_mono _ _ h0_le, hwall1_L]
      have hb0 : w_gap ≤ v j - classicalIncLoc N r.1 := by
        have := (strictMono_classicalIncLoc N).monotone hrL
        linarith [hv0_mono _ _ h0_le, hwall0_L]
      have hlog := abs_log_sub_log_le_of_pos hwgap_pos ha0 hb0
      have heq : |((v j + Δ) - classicalIncLoc N (sh r).1) - (v j - classicalIncLoc N r.1)| =
          |classicalIncLoc N (sh r).1 - classicalIncLoc N r.1 - Δ| := by
        rw [abs_sub_comm]; congr 1; ring
      rw [heq] at hlog
      exact hlog.trans (div_le_div_of_nonneg_right hsh hwgap_pos.le)
    · have hge' : ¬((sh r).1.val < a') := fun h ↦ absurd (hlt_iff.mpr h) (not_lt.mpr hge)
      have hneg : ¬(r.1.val < a) := not_lt.mpr hge
      simp only [hge', ↓reduceIte, hneg]
      have hr2 := r.2
      have hrR : (blockRightIdx hN).1 ≤ r.1 := by
        rw [Fin.le_def, blockRightIdx_def]; dsimp; omega
      have hshrR : (blockRightIdx hN').1 ≤ (sh r).1 := by
        rw [Fin.le_def, blockRightIdx_def]; dsimp; have := (sh r).2; omega
      have ha0 : w_gap ≤ classicalIncLoc N (sh r).1 - (v j + Δ) := by
        have := (strictMono_classicalIncLoc N).monotone hshrR
        linarith [hv1_mono _ _ hj_le, hwall1_R]
      have hb0 : w_gap ≤ classicalIncLoc N r.1 - v j := by
        have := (strictMono_classicalIncLoc N).monotone hrR
        linarith [hv0_mono _ _ hj_le, hwall0_R]
      have hlog := abs_log_sub_log_le_of_pos hwgap_pos ha0 hb0
      have heq : |(classicalIncLoc N (sh r).1 - (v j + Δ)) - (classicalIncLoc N r.1 - v j)| =
          |classicalIncLoc N (sh r).1 - classicalIncLoc N r.1 - Δ| := by
        congr 1; ring
      rw [heq] at hlog
      exact hlog.trans (div_le_div_of_nonneg_right hsh hwgap_pos.le)
  let Corner : Finset (Fin K × BlockExt N a K) :=
    (Finset.univ ×ˢ R0).filter fun p ↦
      (p.1.val < j_cut ∧ a ≤ p.2.1.val + j_cut ∧ p.2.1.val < a) ∨
      (K ≤ p.1.val + j_cut ∧ a + K ≤ p.2.1.val ∧ p.2.1.val < a + K + j_cut)
  let NonCorner : Finset (Fin K × BlockExt N a K) :=
    (Finset.univ ×ˢ R0).filter fun p ↦
      ¬((p.1.val < j_cut ∧ a ≤ p.2.1.val + j_cut ∧ p.2.1.val < a) ∨
        (K ≤ p.1.val + j_cut ∧ a + K ≤ p.2.1.val ∧ p.2.1.val < a + K + j_cut))
  have hterm_nc : ∀ p ∈ NonCorner,
      |f1 p.1 (sh p.2) - f0 p.1 p.2| ≤ δ_near / ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ)) := by
    intro p hp
    dsimp only [NonCorner] at hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨_, hr⟩, hnot⟩ := hp
    obtain ⟨_, _, _, hshv, hlt_iff⟩ := hR0_props p.2 hr
    have hsh := hnear_sh p.2 hr
    have hpi_rel : Real.pi * (j_cut : ℝ) / (N : ℝ) =
        2 * ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ)) := by ring
    dsimp only [f1, f0]
    rcases lt_or_ge p.2.1.val a with hlt | hge
    · have hlt' : (sh p.2).1.val < a' := hlt_iff.mp hlt
      simp only [hlt', ↓reduceIte, hlt]
      have hd : j_cut ≤ (a + p.1.val) - p.2.1.val := by omega
      have hd' : j_cut ≤ (a' + p.1.val) - (sh p.2).1.val := by omega
      have hle0 : p.2.1 ≤ blockIdx (le_of_lt hN) p.1 := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hle1 : (sh p.2).1 ≤ blockIdx (le_of_lt hN') p.1 := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hsp0 := classicalIncLoc_sub_ge hN1 hle0
      have hsp1 := classicalIncLoc_sub_ge hN1 hle1
      have hgap0 : Real.pi * (j_cut : ℝ) / (N : ℝ) ≤
          classicalIncLoc N (blockIdx (le_of_lt hN) p.1) - classicalIncLoc N p.2.1 := by
        have h1 : (j_cut : ℝ) ≤ ((blockIdx (le_of_lt hN) p.1).val - p.2.1.val : ℕ) := by
          rw [blockIdx_def]; dsimp; exact_mod_cast hd
        calc Real.pi * (j_cut : ℝ) / (N : ℝ)
            ≤ Real.pi * (((blockIdx (le_of_lt hN) p.1).val - p.2.1.val : ℕ) : ℝ) / (N : ℝ) := by
              gcongr
          _ ≤ _ := hsp0
      have hgap1 : Real.pi * (j_cut : ℝ) / (N : ℝ) ≤
          classicalIncLoc N (blockIdx (le_of_lt hN') p.1) - classicalIncLoc N (sh p.2).1 := by
        have h1 : (j_cut : ℝ) ≤ ((blockIdx (le_of_lt hN') p.1).val - (sh p.2).1.val : ℕ) := by
          rw [blockIdx_def]; dsimp; exact_mod_cast hd'
        calc Real.pi * (j_cut : ℝ) / (N : ℝ)
            ≤ Real.pi * (((blockIdx (le_of_lt hN') p.1).val -
                (sh p.2).1.val : ℕ) : ℝ) / (N : ℝ) := by
              gcongr
          _ ≤ _ := hsp1
      have ha0 : (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) ≤
          (v p.1 + Δ) - classicalIncLoc N (sh p.2).1 := by
        have h1 := (abs_le.mp (hv1 p.1)).1
        linarith
      have hb0 : (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) ≤
          v p.1 - classicalIncLoc N p.2.1 := by
        have h1 := (abs_le.mp (hv0 p.1)).1
        linarith
      have hlog := abs_log_sub_log_le_of_pos hjc_pos ha0 hb0
      have heq : |((v p.1 + Δ) - classicalIncLoc N (sh p.2).1) -
            (v p.1 - classicalIncLoc N p.2.1)| =
          |classicalIncLoc N (sh p.2).1 - classicalIncLoc N p.2.1 - Δ| := by
        rw [abs_sub_comm]; congr 1; ring
      rw [heq] at hlog
      exact hlog.trans (div_le_div_of_nonneg_right hsh hjc_pos.le)
    · have hge' : ¬((sh p.2).1.val < a') := fun h ↦ absurd (hlt_iff.mpr h) (not_lt.mpr hge)
      have hneg : ¬(p.2.1.val < a) := not_lt.mpr hge
      simp only [hge', ↓reduceIte, hneg]
      have hr2 := p.2.2
      have hd : j_cut ≤ p.2.1.val - (a + p.1.val) := by omega
      have hd' : j_cut ≤ (sh p.2).1.val - (a' + p.1.val) := by omega
      have hle0 : blockIdx (le_of_lt hN) p.1 ≤ p.2.1 := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hle1 : blockIdx (le_of_lt hN') p.1 ≤ (sh p.2).1 := by
        rw [Fin.le_def, blockIdx_def]; dsimp; have := (sh p.2).2; omega
      have hsp0 := classicalIncLoc_sub_ge hN1 hle0
      have hsp1 := classicalIncLoc_sub_ge hN1 hle1
      have hgap0 : Real.pi * (j_cut : ℝ) / (N : ℝ) ≤
          classicalIncLoc N p.2.1 - classicalIncLoc N (blockIdx (le_of_lt hN) p.1) := by
        have h1 : (j_cut : ℝ) ≤ (p.2.1.val - (blockIdx (le_of_lt hN) p.1).val : ℕ) := by
          rw [blockIdx_def]; dsimp; exact_mod_cast hd
        calc Real.pi * (j_cut : ℝ) / (N : ℝ)
            ≤ Real.pi * ((p.2.1.val - (blockIdx (le_of_lt hN) p.1).val : ℕ) : ℝ) / (N : ℝ) := by
              gcongr
          _ ≤ _ := hsp0
      have hgap1 : Real.pi * (j_cut : ℝ) / (N : ℝ) ≤
          classicalIncLoc N (sh p.2).1 - classicalIncLoc N (blockIdx (le_of_lt hN') p.1) := by
        have h1 : (j_cut : ℝ) ≤ ((sh p.2).1.val - (blockIdx (le_of_lt hN') p.1).val : ℕ) := by
          rw [blockIdx_def]; dsimp; exact_mod_cast hd'
        calc Real.pi * (j_cut : ℝ) / (N : ℝ)
            ≤ Real.pi * (((sh p.2).1.val -
                (blockIdx (le_of_lt hN') p.1).val : ℕ) : ℝ) / (N : ℝ) := by
              gcongr
          _ ≤ _ := hsp1
      have ha0 : (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) ≤
          classicalIncLoc N (sh p.2).1 - (v p.1 + Δ) := by
        have h1 := (abs_le.mp (hv1 p.1)).2
        linarith
      have hb0 : (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) ≤
          classicalIncLoc N p.2.1 - v p.1 := by
        have h1 := (abs_le.mp (hv0 p.1)).2
        linarith
      have hlog := abs_log_sub_log_le_of_pos hjc_pos ha0 hb0
      have heq : |(classicalIncLoc N (sh p.2).1 - (v p.1 + Δ)) -
            (classicalIncLoc N p.2.1 - v p.1)| =
          |classicalIncLoc N (sh p.2).1 - classicalIncLoc N p.2.1 - Δ| := by
        congr 1; ring
      rw [heq] at hlog
      exact hlog.trans (div_le_div_of_nonneg_right hsh hjc_pos.le)
  have hcorner_card : Corner.card ≤ 2 * j_cut ^ 2 := by
    let phi : Fin K × BlockExt N a K → ℕ × ℕ := fun p ↦ (p.1.val, p.2.1.val)
    have hinj : Function.Injective phi := fun p q h ↦ by
      rcases p with ⟨j1, r1⟩; rcases q with ⟨j2, r2⟩
      simp only [phi, Prod.mk.injEq] at h
      ext <;> [exact h.1; exact h.2]
    have hsub : Corner.image phi ⊆
        (Finset.range j_cut ×ˢ Finset.Ico (a - j_cut) a) ∪
        (Finset.Ico (K - j_cut) K ×ˢ Finset.Ico (a + K) (a + K + j_cut)) := by
      intro q hq
      rw [Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      dsimp only [Corner] at hp
      rw [Finset.mem_filter] at hp
      dsimp only [phi]
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product,
        Finset.mem_range, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_Ico]
      rcases hp.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨h1, by omega, h3⟩
      · right; exact ⟨⟨by omega, p.1.isLt⟩, h2, h3⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
      Finset.card_range, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico] at h1
    have hc1 : j_cut * (a - (a - j_cut)) ≤ j_cut * j_cut := by
      apply Nat.mul_le_mul_left; omega
    have hc2 : (K - (K - j_cut)) * (a + K + j_cut - (a + K)) ≤ j_cut * j_cut := by
      apply Nat.mul_le_mul <;> omega
    calc Corner.card ≤ j_cut * (a - (a - j_cut)) +
          (K - (K - j_cut)) * (a + K + j_cut - (a + K)) := h1
      _ ≤ j_cut * j_cut + j_cut * j_cut := Nat.add_le_add hc1 hc2
      _ = 2 * j_cut ^ 2 := by ring
  have hnc_card : NonCorner.card ≤ 2 * K ^ 2 := by
    have hinj : Function.Injective (fun r : BlockExt N a K ↦ r.1.val) := fun r₁ r₂ h ↦ by
      ext; exact h
    have hR0_sub : R0.image (fun r : BlockExt N a K ↦ r.1.val) ⊆
        Finset.Ico (a - K) a ∪ Finset.Ico (a + K) (a + 2 * K) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      obtain ⟨h1 | h1, _⟩ := hR0_props r hr
      · simp only [Finset.mem_union, Finset.mem_Ico]; left; omega
      · simp only [Finset.mem_union, Finset.mem_Ico]; right; exact h1
    have hR0_card : R0.card ≤ 2 * K := by
      have h1 := (Finset.card_le_card hR0_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico, Nat.card_Ico] at h1
      omega
    calc NonCorner.card ≤ (Finset.univ ×ˢ R0).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K * R0.card := by rw [Finset.card_product, Finset.card_fin]
      _ ≤ K * (2 * K) := Nat.mul_le_mul_left K hR0_card
      _ = 2 * K ^ 2 := by ring
  calc |∑ j : Fin K, ∑ r ∈ R0, (f1 j (sh r) - f0 j r)|
      ≤ ∑ j : Fin K, |∑ r ∈ R0, (f1 j (sh r) - f0 j r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin K, ∑ r ∈ R0, |f1 j (sh r) - f0 j r| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ Finset.univ ×ˢ R0, |f1 p.1 (sh p.2) - f0 p.1 p.2| := (Finset.sum_product' _ _ _).symm
    _ = (∑ p ∈ Corner, |f1 p.1 (sh p.2) - f0 p.1 p.2|) +
        (∑ p ∈ NonCorner, |f1 p.1 (sh p.2) - f0 p.1 p.2|) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (∑ _p ∈ Corner, (δ_near / w_gap)) +
        (∑ _p ∈ NonCorner, (δ_near / ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ)))) := by
        refine add_le_add (Finset.sum_le_sum fun p hp ↦ ?_) (Finset.sum_le_sum hterm_nc)
        dsimp only [Corner] at hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact hterm_all p.1 p.2 hp.1.2
    _ = (Corner.card : ℝ) * (δ_near / w_gap) +
        (NonCorner.card : ℝ) * (δ_near / ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (j_cut : ℝ) ^ 2 * (δ_near / w_gap) +
        2 * (K : ℝ) ^ 2 * (δ_near / ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))) := by
        have hc1 : (Corner.card : ℝ) ≤ 2 * (j_cut : ℝ) ^ 2 := by exact_mod_cast hcorner_card
        have hc2 : (NonCorner.card : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by exact_mod_cast hnc_card
        gcongr

end ProbabilityTheory
