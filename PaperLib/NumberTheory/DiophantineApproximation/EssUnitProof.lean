module

public import PaperLib.NumberTheory.UnitEquation.SubsumPartition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.NumberTheory.DiophantineApproximation.EssAbsSubspace
import PaperLib.NumberTheory.DiophantineApproximation.EssBounds
import PaperLib.NumberTheory.DiophantineApproximation.EssHeightRegimes
import PaperLib.NumberTheory.DiophantineApproximation.EssLargeCells
import PaperLib.NumberTheory.DiophantineApproximation.EssSmallHeight
import PaperLib.NumberTheory.DiophantineApproximation.EssSpecialization
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity

/-!
# Quantitative Evertse–Schlickewei–Schmidt Unit Equation Proof Assembly

This module assembles the complete proof under standard Lean axioms of the quantitative
Evertse–Schlickewei–Schmidt (2002) theorem on nondegenerate linear equations
`∑ i, a i * x i = 1` in finite-rank multiplicative subgroups over fields of
characteristic zero.

## Proof structure

1. Over a number field `K`, prove the uniform bound
   `(T.card : ℝ) ≤ Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1))`
   for every finite set `T` of nondegenerate solutions by strong induction on `n`:
   - Base cases `n = 0` (`T = ∅`) and `n = 1` (`T.card ≤ 1`).
   - Inductive step `2 ≤ n`: absorb coefficients via `exists_coeff_absorbed` (increasing rank
     from `r` to `r + 1`), cover the normalized solutions by proper `K`-subspaces across three
     height regimes — small height (`EssSmallHeight`), medium height (`EssHeightRegimes`), and
     large height (`EssLargeCells` + `EssAbsSubspace`) — apply the proper-subspace induction
     bound (`card_nondegenerate_in_proper_subspace`) using the original rank `r`, and close the
     numerical inequality via `EssBounds`.
2. Specialize arbitrary characteristic-zero fields `F` to number fields `K` via
   `exists_numberField_specialization`.
3. Deduce finiteness and the `Set.ncard` upper bound for the full solution set from the uniform
   bound on all finite subsets.
-/

public section

namespace TauCeti

open Finset

private theorem nat_pow_mono_ess {a b : ℕ} (hab : a ≤ b) :
    ((6 * a : ℕ) : ℝ) ^ (3 * a) ≤ ((6 * b : ℕ) : ℝ) ^ (3 * b) := by
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, pow_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ 6 * b by omega))
  · have h1 : (1 : ℝ) ≤ ((6 * a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * a by omega)
    have hbase : ((6 * a : ℕ) : ℝ) ≤ ((6 * b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 6 hab
    exact (pow_le_pow_left₀ (by positivity) hbase (3 * a)).trans
      (pow_le_pow_right₀ (h1.trans hbase) (Nat.mul_le_mul_left 3 hab))

private theorem two_mul_le_two_pow_ceil_mul {x R₀ : ℝ} (hx : 1 ≤ x) (hR₀ : 1 ≤ R₀) :
    x ≤ (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2) + 1) * R₀ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set m : ℕ := Nat.ceil (Real.log x / Real.log 2) + 1
  have hm : Real.log x / Real.log 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hlog_le : Real.log x ≤ Real.log ((2 : ℝ) ^ m) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2_pos).mp hm
  have hx_le : x ≤ (2 : ℝ) ^ m := by
    have h := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hx_pos, Real.exp_log (by positivity)] at h
  calc x ≤ (2 : ℝ) ^ m := hx_le
    _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ m * R₀ := mul_le_mul_of_nonneg_left hR₀ (by positivity)

private theorem card_nondegenerate_finset_numberField_le {K : Type*} [Field K] [NumberField K]
    (n r : ℕ) {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r) (a : Fin n → K)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsol : ∀ x ∈ T, IsNondegenerateSolution a (fun i ↦ (x i : K))) :
    (T.card : ℝ) ≤ Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hTempty : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hsum := (hTsol x hx).sum_eq_one
        simp at hsum
      rw [hTempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    by_cases hn1 : n = 1
    · subst hn1
      have hsub : (T : Set (Fin 1 → Kˣ)).Subsingleton := by
        intro x hx y hy
        have hx1 : a 0 * (x 0 : K) = 1 := by simpa using (hTsol x hx).sum_eq_one
        have hy1 : a 0 * (y 0 : K) = 1 := by simpa using (hTsol y hy).sum_eq_one
        have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one hx1
        funext i
        fin_cases i
        exact Units.ext (mul_left_cancel₀ ha0 (hx1.trans hy1.symm))
      have hcard1 : T.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ hsub hx hy
      exact (Nat.cast_le.mpr hcard1).trans (by simpa using Real.one_le_exp (by positivity))
    have hn : 2 ≤ n := by omega
    have hn_pos : 0 < n := by omega
    -- Step 1: Absorb coefficients `a` into a unit vector `aU` with rank `≤ r + 1`.
    obtain ⟨aU, S', hS', haU, hTrank', hTsol'⟩ := exists_coeff_absorbed hS hTrank hTsol
    let T₁ : Finset (Fin n → Kˣ) := T.image fun x ↦ aU * x
    have hT₁rank : ∀ y ∈ T₁, ∃ k : ℕ, 0 < k ∧
        y ^ k ∈ Subgroup.closure (S' : Set (Fin n → Kˣ)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hTrank' x hx
    have hT₁sum : ∀ y ∈ T₁, ∑ i : Fin n, (y i : K) = 1 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa using (hTsol' x hx).sum_eq_one
    -- Step 2: Small-height proper-subspace cover (`symLogH y ≤ R₀`).
    let R₀ : ℝ := 2 * (n : ℝ) ^ 3
    have hR₀_ge1 : 1 ≤ R₀ := by
      dsimp only [R₀]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
    have hR₀_log : 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ R₀ := by
      dsimp only [R₀]
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hnR_pos).trans (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
      linarith [show 2 * (n : ℝ) ^ 2 * (n : ℝ) = 2 * (n : ℝ) ^ 3 by ring]
    obtain ⟨𝒱_s, h𝒱_s_card, h𝒱_s_lt, h𝒱_s_cov⟩ :=
      exists_proper_subspaces_small_height hn hS' hT₁rank hT₁sum hR₀_pos.le
    have hVs_exp : (𝒱_s.card : ℝ) ≤
        Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) :=
      h𝒱_s_card.trans (ess_small_height_card_le hn)
    -- Step 3: Medium-height proper-subspace cover (`R₀ < symLogH y ≤ 2 * n * R₁`).
    let R₁ : ℝ := essLargeR1 n
    have hR₁_ge1 : 1 ≤ R₁ := one_le_essLargeR1 hn
    let m_med : ℕ := Nat.ceil (Real.log (2 * (n : ℝ) * R₁) / Real.log 2) + 1
    obtain ⟨𝒱_m, h𝒱_m_card, h𝒱_m_lt, h𝒱_m_cov⟩ :=
      exists_proper_subspaces_medium_height hn_pos hS' hT₁rank hT₁sum hR₀_pos hR₀_log m_med
    have hVm_exp : (𝒱_m.card : ℝ) ≤
        Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
      refine h𝒱_m_card.trans ?_
      simpa only [m_med, R₁, essLargeR1_def, essSubLogQ0_def, essSubEpsGap_def, essSubCLo_def] using
        ess_medium_height_card_le (r := r) hn
    -- Step 4: Large-height proper-subspace cover (`R₁ ≤ affLogH y`).
    let T_lrg : Finset (Fin n → Kˣ) := T₁.filter fun y ↦ R₁ ≤ affLogH y
    have hTlrg_rank : ∀ y ∈ T_lrg, ∃ k : ℕ, 0 < k ∧
        y ^ k ∈ Subgroup.closure (S' : Set (Fin n → Kˣ)) :=
      fun y hy ↦ hT₁rank y (Finset.mem_filter.mp hy).1
    have hTlrg_sum : ∀ y ∈ T_lrg, ∑ i : Fin n, (y i : K) = 1 :=
      fun y hy ↦ hT₁sum y (Finset.mem_filter.mp hy).1
    have hTlrg_pos : ∀ y ∈ T_lrg, 0 < affLogH y :=
      fun y hy ↦ lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR₁_ge1) (Finset.mem_filter.mp hy).2
    obtain ⟨I, hIcard, L, w, _, _, hL_cell, _, hw_fin, hw_sum, hw_l1, hIcov⟩ :=
      exists_large_height_cells hn_pos hS' hTlrg_rank hTlrg_sum hTlrg_pos
    have hcell : ∀ c ∈ I, ∃ 𝒱c : Finset (Submodule K (Fin n → K)),
        (𝒱c.card : ℝ) ≤ essLargeCellCard n (r + 1) ∧
        (∀ V ∈ 𝒱c, V < ⊤) ∧
        ∀ y ∈ T_lrg, R₁ ≤ affLogH y →
          twistedHeight (L c) (w c) (affMulH y) (fun i ↦ (y i : K)) ≤
            (affMulH y) ^ (-(7 : ℝ) / (8 * (n : ℝ))) →
          ∃ V ∈ 𝒱c, (fun i ↦ (y i : K)) ∈ V := fun c hc ↦
      exists_proper_subspaces_large_cell hn hS' hTlrg_rank hTlrg_sum
        (hL_cell c hc) (hw_fin c hc) (hw_sum c hc) (hw_l1 c hc)
    let 𝒱_c : (Fin n → Kˣ) → Finset (Submodule K (Fin n → K)) := fun c ↦
      if hc : c ∈ I then (hcell c hc).choose else ∅
    let 𝒱_l : Finset (Submodule K (Fin n → K)) := I.biUnion 𝒱_c
    have h𝒱_l_lt : ∀ V ∈ 𝒱_l, V < ⊤ := by
      intro V hV
      obtain ⟨c, hcI, hVc⟩ := Finset.mem_biUnion.mp hV
      have hVc' : V ∈ (hcell c hcI).choose := by simpa [𝒱_c, hcI] using hVc
      exact (hcell c hcI).choose_spec.2.1 V hVc'
    have hVl_exp : (𝒱_l.card : ℝ) ≤
        Real.exp ((3 / 4 : ℝ) * ((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
      have hsum_le : (𝒱_l.card : ℝ) ≤ ∑ c ∈ I, ((𝒱_c c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hbound : (𝒱_l.card : ℝ) ≤ (1 + 32 * (n : ℝ) ^ 2) ^ (r + 1) *
          essLargeCellCard n (r + 1) := calc
        (𝒱_l.card : ℝ) ≤ ∑ c ∈ I, ((𝒱_c c).card : ℝ) := hsum_le
        _ ≤ ∑ _c ∈ I, essLargeCellCard n (r + 1) := Finset.sum_le_sum fun c hc ↦ by
            simpa [𝒱_c, hc] using (hcell c hc).choose_spec.1
        _ = (I.card : ℝ) * essLargeCellCard n (r + 1) := by simp
        _ ≤ (1 + 32 * (n : ℝ) ^ 2) ^ (r + 1) * essLargeCellCard n (r + 1) :=
            mul_le_mul_of_nonneg_right hIcard (essLargeCellCard_nonneg n (r + 1))
      refine hbound.trans ?_
      simpa only [essLargeCellCard_def, essSubGridBins_def, essSubTotalM_def, essSubShells_def,
        essSubSigma_def, essSubEpsGap_def] using ess_large_height_card_le (r := r) hn
    -- Step 5: Combine all three covers and apply proper-subspace induction.
    let 𝒱 : Finset (Submodule K (Fin n → K)) := 𝒱_s ∪ 𝒱_m ∪ 𝒱_l
    have h𝒱_lt : ∀ V ∈ 𝒱, V < ⊤ := by
      intro V hV
      rcases Finset.mem_union.mp hV with hsm | hl
      · rcases Finset.mem_union.mp hsm with hs | hm
        · exact h𝒱_s_lt V hs
        · exact h𝒱_m_lt V hm
      · exact h𝒱_l_lt V hl
    have h𝒱_cov : ∀ x ∈ T, ∃ V ∈ 𝒱, (fun i ↦ a i * (x i : K)) ∈ V := by
      intro x hx
      let y : Fin n → Kˣ := aU * x
      have hyT₁ : y ∈ T₁ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hcoord : (fun i ↦ a i * (x i : K)) = fun i ↦ (y i : K) := by
        funext i
        simp [y, haU x hx i]
      rw [hcoord]
      by_cases hsmall : symLogH y ≤ R₀
      · obtain ⟨V, hV, hyV⟩ := h𝒱_s_cov y hyT₁ hsmall
        exact ⟨V, Finset.mem_union_left _ (Finset.mem_union_left _ hV), hyV⟩
      · have hgt₀ : R₀ < symLogH y := not_le.mp hsmall
        by_cases hmed : symLogH y ≤ 2 * (n : ℝ) * R₁
        · have h2nR₁ : 1 ≤ 2 * (n : ℝ) * R₁ := by
            have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
            nlinarith
          have hpow : symLogH y ≤ (2 : ℝ) ^ m_med * R₀ :=
            hmed.trans (two_mul_le_two_pow_ceil_mul h2nR₁ hR₀_ge1)
          obtain ⟨V, hV, hyV⟩ := h𝒱_m_cov y hyT₁ hgt₀ hpow
          exact ⟨V, Finset.mem_union_left _ (Finset.mem_union_right _ hV), hyV⟩
        · have hgt₁ : 2 * (n : ℝ) * R₁ < symLogH y := not_le.mp hmed
          have hsym_le : symLogH y ≤ (n : ℝ) * affLogH y := symLogH_le_mul_affLogH y
          have haff_ge : R₁ ≤ affLogH y := by
            have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
            nlinarith
          have hyTlrg : y ∈ T_lrg := Finset.mem_filter.mpr ⟨hyT₁, haff_ge⟩
          obtain ⟨c, hcI, htw⟩ := hIcov y hyTlrg
          obtain ⟨V, hVc, hyV⟩ := (hcell c hcI).choose_spec.2.2 y hyTlrg haff_ge htw
          have hVl : V ∈ 𝒱_l := Finset.mem_biUnion.mpr ⟨c, hcI, by simpa [𝒱_c, hcI] using hVc⟩
          exact ⟨V, Finset.mem_union_right _ hVl, hyV⟩
    let B : ℕ → ℝ := fun m ↦ Real.exp (((6 * m : ℕ) : ℝ) ^ (3 * m) * ((r : ℝ) + 1))
    let M : ℝ := Real.exp (2 * ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) * ((r : ℝ) + 1))
    have hBmul : ∀ k, 0 < k → k < n → B k * B (n - k) ≤ M := by
      intro k hk_pos hk_lt
      dsimp only [B, M]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk1 : ((6 * k : ℕ) : ℝ) ^ (3 * k) ≤ ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) :=
        nat_pow_mono_ess (by omega)
      have hk2 : ((6 * (n - k) : ℕ) : ℝ) ^ (3 * (n - k)) ≤
          ((6 * (n - 1) : ℕ) : ℝ) ^ (3 * (n - 1)) := nat_pow_mono_ess (by omega)
      have hr1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
      nlinarith
    have hVcard : ∀ V ∈ 𝒱, ((T.filter fun x ↦ (fun i ↦ a i * (x i : K)) ∈ V).card : ℝ) ≤
        (2 : ℝ) ^ (n - 1) * M := fun V hV ↦
      card_nondegenerate_in_proper_subspace hS
        (fun x hx ↦ hTrank x (Finset.mem_filter.mp hx).1)
        (fun x hx ↦ hTsol x (Finset.mem_filter.mp hx).1)
        (h𝒱_lt V hV)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (Real.exp_pos _).le hBmul
        (fun m _ hmn Sm hSm am Tm hTm_rank hTm_sol ↦ ih m hmn hSm am hTm_rank hTm_sol)
    have hTsub : T ⊆ 𝒱.biUnion fun V ↦ T.filter fun x ↦ (fun i ↦ a i * (x i : K)) ∈ V := by
      intro x hx
      obtain ⟨V, hV, hxV⟩ := h𝒱_cov x hx
      exact Finset.mem_biUnion.mpr ⟨V, hV, Finset.mem_filter.mpr ⟨hx, hxV⟩⟩
    have h𝒱_card_le : (𝒱.card : ℝ) ≤ (𝒱_s.card : ℝ) + (𝒱_m.card : ℝ) + (𝒱_l.card : ℝ) := by
      have h1 : 𝒱.card ≤ (𝒱_s ∪ 𝒱_m).card + 𝒱_l.card := Finset.card_union_le _ _
      have h2 : (𝒱_s ∪ 𝒱_m).card ≤ 𝒱_s.card + 𝒱_m.card := Finset.card_union_le _ _
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have hTle : (T.card : ℝ) ≤
        ((𝒱_s.card : ℝ) + (𝒱_m.card : ℝ) + (𝒱_l.card : ℝ)) * (2 : ℝ) ^ (n - 1) * M := calc
      (T.card : ℝ)
          ≤ ((𝒱.biUnion fun V ↦ T.filter fun x ↦ (fun i ↦ a i * (x i : K)) ∈ V).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hTsub
      _ ≤ ∑ V ∈ 𝒱, ((T.filter fun x ↦ (fun i ↦ a i * (x i : K)) ∈ V).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _V ∈ 𝒱, ((2 : ℝ) ^ (n - 1) * M) := Finset.sum_le_sum fun V hV ↦ hVcard V hV
      _ = (𝒱.card : ℝ) * ((2 : ℝ) ^ (n - 1) * M) := by simp
      _ ≤ ((𝒱_s.card : ℝ) + (𝒱_m.card : ℝ) + (𝒱_l.card : ℝ)) * ((2 : ℝ) ^ (n - 1) * M) :=
            mul_le_mul_of_nonneg_right h𝒱_card_le (by positivity)
      _ = ((𝒱_s.card : ℝ) + (𝒱_m.card : ℝ) + (𝒱_l.card : ℝ)) * (2 : ℝ) ^ (n - 1) * M := by ring
    exact hTle.trans (ess_combine_regime_bounds hn hVs_exp hVm_exp hVl_exp)

private theorem card_nondegenerate_finset_charZero_le {F : Type*} [Field F] [CharZero F]
    {n r : ℕ} {S : Finset (Fin n → Fˣ)} (hS : S.card ≤ r) (a : Fin n → F)
    {T : Finset (Fin n → Fˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Fˣ)))
    (hTsol : ∀ x ∈ T, IsNondegenerateSolution a (fun i ↦ (x i : F))) :
    (T.card : ℝ) ≤ Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  obtain ⟨K, instF, instNF, S', a', T', hS', hcard, hT'rank, hT'sol⟩ :=
    exists_numberField_specialization hS a hTrank hTsol
  rw [← hcard]
  exact @card_nondegenerate_finset_numberField_le K instF instNF n r S' hS' a' T' hT'rank hT'sol

/-- **Evertse–Schlickewei–Schmidt quantitative unit equation theorem (rank-generator form)**:
for any field `F` of characteristic zero, any `n, r : ℕ`, any subgroup `G ≤ (Fin n → Fˣ)` of
division-group rank at most `r`, and any coefficient tuple `a : Fin n → F`, the set of
nondegenerate solutions `x ∈ G` to `∑ i, a i * x i = 1` is finite with cardinality at most
`exp((6 * n) ^ (3 * n) * (r + 1))`. -/
theorem evertseSchlickeweiSchmidt_unitEquation_bound_aux {F : Type*} [Field F] [CharZero F]
    {n r : ℕ} {G : Subgroup (Fin n → Fˣ)}
    (hG : ∃ S : Finset (Fin n → Fˣ), S.card ≤ r ∧
      ∀ g ∈ G, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ Subgroup.closure (S : Set (Fin n → Fˣ)))
    (a : Fin n → F) :
    {x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.Finite ∧
      ({x : Fin n → Fˣ | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}.ncard : ℝ) ≤
        Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1)) := by
  obtain ⟨S, hS, hGrank⟩ := hG
  set X : Set (Fin n → Fˣ) := {x | x ∈ G ∧ IsNondegenerateSolution a (fun i ↦ (x i : F))}
  set B : ℝ := Real.exp (((6 * n : ℕ) : ℝ) ^ (3 * n) * ((r : ℝ) + 1))
  have hfin_bound : ∀ T : Finset (Fin n → Fˣ), (T : Set (Fin n → Fˣ)) ⊆ X → (T.card : ℝ) ≤ B := by
    intro T hTX
    exact card_nondegenerate_finset_charZero_le hS a
      (fun x hx ↦ hGrank x (hTX hx).1)
      (fun x hx ↦ (hTX hx).2)
  have hfin : X.Finite := by
    by_contra hinf
    obtain ⟨T, hTX, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor B + 1)
    have hle : ((Nat.floor B + 1 : ℕ) : ℝ) ≤ B := by
      rw [← hTcard]
      exact hfin_bound T hTX
    have hlt : B < ((Nat.floor B + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one B
    linarith
  refine ⟨hfin, ?_⟩
  have hncard : X.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card X hfin
  rw [hncard]
  exact hfin_bound hfin.toFinset (by intro x hx; exact (Set.Finite.mem_toFinset hfin).mp hx)

end TauCeti
