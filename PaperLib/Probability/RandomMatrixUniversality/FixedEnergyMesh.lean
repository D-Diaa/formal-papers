/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.FixedEnergyRes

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

namespace ProbabilityTheory

/-! ### 1. Bad-interval counting and `farPhi` uniform continuity -/

theorem wallBlockExpect_zero_one_sub {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (Δ₀ : ℝ) (y : BlockExt N a K → ℝ) (F : (Fin K → ℝ) → ℝ) :
    wallBlockExpect ha hN Δ₀ (extInterp y y 0) F = wallBlockExpect ha hN Δ₀ y F := by
  rw [extInterp_zero]

private lemma card_filter_mem_Icc_le_two (Q : ℕ) (hQ : 0 < Q) (c : ℝ) :
    ((Finset.range Q).filter fun i : ℕ ↦
      c ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ))).card ≤ 2 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  set i₀ : ℕ := Nat.floor (c * (Q : ℝ))
  refine (Finset.card_le_card (t := ({i₀, i₀ - 1} : Finset ℕ)) fun i hi ↦ ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  rw [Finset.mem_filter] at hi
  rcases hi.2 with ⟨hci_lo, hci_hi⟩
  have h1 : (i : ℝ) ≤ c * (Q : ℝ) := (div_le_iff₀ hQ_pos).mp hci_lo
  have h2 : c * (Q : ℝ) ≤ (i : ℝ) + 1 := (le_div_iff₀ hQ_pos).mp hci_hi
  have hcQ_nn : 0 ≤ c * (Q : ℝ) := (Nat.cast_nonneg i).trans h1
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases eq_or_lt_of_le h2 with heq | hlt
  · right
    have hfl : i₀ = i + 1 := by
      dsimp only [i₀]; rw [heq, ← Nat.cast_add_one, Nat.floor_natCast]
    omega
  · left
    have hfl : i = i₀ := by
      symm; dsimp only [i₀]
      exact Nat.floor_eq_iff hcQ_nn |>.mpr ⟨h1, by exact_mod_cast hlt⟩
    exact hfl

private lemma affine_root_interval_bad_count (Q : ℕ) (hQ : 0 < Q) (A B : ℝ)
    [DecidablePred fun i : ℕ ↦
      ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
        ((1 - s) * A + s * B ≤ 0) ≠
          ((1 - (i : ℝ) / (Q : ℝ)) * A + ((i : ℝ) / (Q : ℝ)) * B ≤ 0)] :
    ((Finset.range Q).filter fun i : ℕ ↦
      ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
        ((1 - s) * A + s * B ≤ 0) ≠
          ((1 - (i : ℝ) / (Q : ℝ)) * A + ((i : ℝ) / (Q : ℝ)) * B ≤ 0)).card ≤ 2 := by
  classical
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  set f : ℝ → ℝ := fun s ↦ A + (B - A) * s
  have hf_eq : ∀ s : ℝ, (1 - s) * A + s * B = f s := fun s ↦ by dsimp only [f]; ring
  have hsub_card :
      ((Finset.range Q).filter fun i : ℕ ↦
        ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
          ((1 - s) * A + s * B ≤ 0) ≠
            ((1 - (i : ℝ) / (Q : ℝ)) * A + ((i : ℝ) / (Q : ℝ)) * B ≤ 0)).card =
      ((Finset.range Q).filter fun i : ℕ ↦
        ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
          (f s ≤ 0) ≠ (f ((i : ℝ) / (Q : ℝ)) ≤ 0)).card := by
    congr 1; ext i; simp [hf_eq]
  rw [hsub_card]
  rcases lt_trichotomy (B - A) 0 with hd | hd | hd
  · set c : ℝ := (-A) / (B - A)
    have hiff : ∀ s : ℝ, f s ≤ 0 ↔ c ≤ s := fun s ↦ by
      dsimp only [f, c]
      rw [div_le_iff_of_neg hd]
      constructor <;> intro h <;> linarith
    refine (Finset.card_le_card (t := (Finset.range Q).filter fun i : ℕ ↦
        c ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ))) fun i hi ↦ ?_).trans ?_
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      by_contra hnot
      rcases hi.2 with ⟨s, hs, hne⟩
      have hi_le : (i : ℝ) / (Q : ℝ) ≤ ((i : ℝ) + 1) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hQ_pos.le
      rcases not_and_or.mp hnot with hc_lt | hc_gt
      · have hlt : c < (i : ℝ) / (Q : ℝ) := lt_of_not_ge hc_lt
        have hs_ge : c ≤ s := hlt.le.trans hs.1
        exact hne (by simp [hiff, hs_ge, hlt.le])
      · have hgt : ((i : ℝ) + 1) / (Q : ℝ) < c := lt_of_not_ge hc_gt
        have hs_lt : s < c := hs.2.trans_lt hgt
        have hi_lt : (i : ℝ) / (Q : ℝ) < c := hi_le.trans_lt hgt
        exact hne (by simp [hiff, hs_lt.not_ge, hi_lt.not_ge])
    · convert card_filter_mem_Icc_le_two Q hQ c
  · have hconst : ∀ s, f s = A := fun s ↦ by dsimp only [f]; rw [hd, zero_mul, add_zero]
    have hempty : ((Finset.range Q).filter fun i : ℕ ↦
        ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
          (f s ≤ 0) ≠ (f ((i : ℝ) / (Q : ℝ)) ≤ 0)) = ∅ := by
      ext i; simp [hconst]
    rw [hempty, Finset.card_empty]; omega
  · set c : ℝ := (-A) / (B - A)
    have hiff : ∀ s : ℝ, f s ≤ 0 ↔ s ≤ c := fun s ↦ by
      dsimp only [f, c]
      rw [le_div_iff₀ hd]
      constructor <;> intro h <;> linarith
    refine (Finset.card_le_card (t := (Finset.range Q).filter fun i : ℕ ↦
        c ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ))) fun i hi ↦ ?_).trans ?_
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      by_contra hnot
      rcases hi.2 with ⟨s, hs, hne⟩
      have hi_le : (i : ℝ) / (Q : ℝ) ≤ ((i : ℝ) + 1) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hQ_pos.le
      rcases not_and_or.mp hnot with hc_lt | hc_gt
      · have hlt : c < (i : ℝ) / (Q : ℝ) := lt_of_not_ge hc_lt
        have hs_gt : c < s := hlt.trans_le hs.1
        exact hne (by simp [hiff, hs_gt.not_ge, hlt.not_ge])
      · have hgt : ((i : ℝ) + 1) / (Q : ℝ) < c := lt_of_not_ge hc_gt
        have hs_le : s ≤ c := hs.2.trans hgt.le
        have hi_le' : (i : ℝ) / (Q : ℝ) ≤ c := hi_le.trans hgt.le
        exact hne (by simp [hiff, hs_le, hi_le'])
    · convert card_filter_mem_Icc_le_two Q hQ c

private lemma continuousOn_tricomiTerm {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {L_0 : ℝ} (hL0 : 0 < L_0) {y y' : BlockExt N a K → ℝ}
    {E_lo E_hi : ℝ} (hE_lo_gt : ∀ s ∈ Icc (0 : ℝ) 1, extInterp y y' s (blockLeftIdx ha hN) < E_lo)
    (hE_hi_lt : ∀ s ∈ Icc (0 : ℝ) 1, E_hi < extInterp y y' s (blockRightIdx hN))
    (hbulk_E : E_lo ∈ Ioo (-2 : ℝ) 2 ∧ E_hi ∈ Ioo (-2 : ℝ) 2) (hE_le : E_lo ≤ E_hi)
    (r : BlockExt N a K) (isLeft : Bool) :
    let K_set : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc E_lo E_hi ∧
        (if isLeft then extInterp y y' p.1 r ≤ extInterp y y' p.1 (blockLeftIdx ha hN) - 3 * L_0
         else extInterp y y' p.1 (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' p.1 r)}
    IsCompact K_set ∧
      ContinuousOn (fun p : ℝ × ℝ ↦
        tricomiKernel (extInterp y y' p.1 (blockLeftIdx ha hN) - 2 * L_0)
          (extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0) (extInterp y y' p.1 r) p.2 /
          stdSemicircleDensity p.2) K_set := by
  intro K_set
  have h1c : Continuous fun s : ℝ ↦ extInterp y y' s (blockLeftIdx ha hN) := by
    simp only [extInterp_def]; fun_prop
  have h2c : Continuous fun s : ℝ ↦ extInterp y y' s (blockRightIdx hN) := by
    simp only [extInterp_def]; fun_prop
  have hrc : Continuous fun s : ℝ ↦ extInterp y y' s r := by
    simp only [extInterp_def]; fun_prop
  have hK_closed : IsClosed K_set := by
    have hpred : IsClosed {p : ℝ × ℝ |
        if isLeft then extInterp y y' p.1 r ≤ extInterp y y' p.1 (blockLeftIdx ha hN) - 3 * L_0
        else extInterp y y' p.1 (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' p.1 r} := by
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isClosed_le ((h2c.comp continuous_fst).add continuous_const) (hrc.comp continuous_fst)
      · simp only [↓reduceIte]
        exact isClosed_le (hrc.comp continuous_fst) ((h1c.comp continuous_fst).sub continuous_const)
    have heq : K_set = ((Icc (0 : ℝ) 1) ×ˢ (Icc E_lo E_hi)) ∩
        {p : ℝ × ℝ |
          if isLeft then extInterp y y' p.1 r ≤ extInterp y y' p.1 (blockLeftIdx ha hN) - 3 * L_0
          else extInterp y y' p.1 (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' p.1 r} := by
      ext p; simp only [K_set, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, and_assoc]
    rw [heq]
    exact (isClosed_Icc.prod isClosed_Icc).inter hpred
  have hK_sub : K_set ⊆ Icc (0 : ℝ) 1 ×ˢ Icc E_lo E_hi := fun p hp ↦ ⟨hp.1, hp.2.1⟩
  refine ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub, ?_⟩
  intro p hp
  dsimp only [K_set] at hp
  have hs : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  have ht : p.2 ∈ Icc E_lo E_hi := hp.2.1
  have h_sep : 0 < (extInterp y y' p.1 r - (extInterp y y' p.1 (blockLeftIdx ha hN) - 2 * L_0)) *
        (extInterp y y' p.1 r - (extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0)) ∧
      extInterp y y' p.1 r - p.2 ≠ 0 ∧
      ((isLeft = false → extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0 < extInterp y y' p.1 r) ∧
       (isLeft = true → ¬ (extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0 <
         extInterp y y' p.1 r))) := by
    have hL_lt_R : extInterp y y' p.1 (blockLeftIdx ha hN) <
        extInterp y y' p.1 (blockRightIdx hN) :=
      (hE_lo_gt p.1 hs).trans (hE_le.trans_lt (hE_hi_lt p.1 hs))
    cases hL : isLeft
    · have hcond := hp.2.2
      rw [hL, ite_eq_right (by decide : (false : Bool) ≠ true)] at hcond
      have h1 : 0 < extInterp y y' p.1 r - (extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0) := by
        linarith
      have h2 : 0 < extInterp y y' p.1 r - (extInterp y y' p.1 (blockLeftIdx ha hN) - 2 * L_0) := by
        linarith
      have h3 : p.2 < extInterp y y' p.1 r := by linarith [ht.2, hE_hi_lt p.1 hs]
      exact ⟨mul_pos h2 h1, (sub_pos.mpr h3).ne', ⟨fun _ ↦ by linarith, fun h ↦ by contradiction⟩⟩
    · have hcond := hp.2.2
      rw [hL, ite_eq_left rfl] at hcond
      have h1 : extInterp y y' p.1 r - (extInterp y y' p.1 (blockLeftIdx ha hN) - 2 * L_0) < 0 := by
        linarith
      have h2 : extInterp y y' p.1 r - (extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0) < 0 := by
        linarith
      have h3 : extInterp y y' p.1 r < p.2 := by linarith [ht.1, hE_lo_gt p.1 hs]
      exact ⟨mul_pos_of_neg_of_neg h1 h2, (sub_neg.mpr h3).ne,
        ⟨fun h ↦ by contradiction, fun _ ↦ by linarith⟩⟩
  have hp2_mem : p.2 ∈ Ioo (-2 : ℝ) 2 :=
    ⟨lt_of_lt_of_le hbulk_E.1.1 ht.1, lt_of_le_of_lt ht.2 hbulk_E.2.2⟩
  have hrho_pos : 0 < stdSemicircleDensity p.2 := stdSemicircleDensity_pos_iff.mpr hp2_mem
  have hrho_cont : ContinuousAt stdSemicircleDensity p.2 := by
    have hev : (fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)) =ᶠ[𝓝 p.2]
        stdSemicircleDensity := by
      filter_upwards [isOpen_Ioo.mem_nhds hp2_mem] with t _
      rw [stdSemicircleDensity_def]
    exact ((continuous_const.mul
      (Continuous.sqrt (continuous_const.sub (continuous_pow 2)))).continuousAt).congr hev
  have hden_ne : Real.sqrt ((extInterp y y' p.1 r -
        (extInterp y y' p.1 (blockLeftIdx ha hN) - 2 * L_0)) *
      (extInterp y y' p.1 r - (extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0))) *
      (extInterp y y' p.1 r - p.2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr h_sep.1).ne' h_sep.2.1
  set sgn : ℝ := if isLeft then -1 else 1
  let expr : ℝ × ℝ → ℝ := fun q ↦
    sgn * (Real.sqrt ((q.2 - (extInterp y y' q.1 (blockLeftIdx ha hN) - 2 * L_0)) *
      ((extInterp y y' q.1 (blockRightIdx hN) + 2 * L_0) - q.2)) / Real.pi) /
      (Real.sqrt ((extInterp y y' q.1 r - (extInterp y y' q.1 (blockLeftIdx ha hN) - 2 * L_0)) *
        (extInterp y y' q.1 r - (extInterp y y' q.1 (blockRightIdx hN) + 2 * L_0))) *
        (extInterp y y' q.1 r - q.2))
  have hexpr_cont : ContinuousAt expr p := by
    dsimp only [expr]
    refine ContinuousAt.div ?_ ?_ hden_ne
    · refine continuousAt_const.mul ((Continuous.sqrt ?_).continuousAt.div continuousAt_const
        Real.pi_ne_zero)
      exact (((continuous_snd.sub ((h1c.comp continuous_fst).sub continuous_const)).mul
        (((h2c.comp continuous_fst).add continuous_const).sub continuous_snd)))
    · exact (Continuous.sqrt (((hrc.comp continuous_fst).sub
          ((h1c.comp continuous_fst).sub continuous_const)).mul
        ((hrc.comp continuous_fst).sub
          ((h2c.comp continuous_fst).add continuous_const)))).continuousAt.mul
        ((hrc.comp continuous_fst).sub continuous_snd).continuousAt
  have hev_k : expr =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦
      tricomiKernel (extInterp y y' q.1 (blockLeftIdx ha hN) - 2 * L_0)
        (extInterp y y' q.1 (blockRightIdx hN) + 2 * L_0) (extInterp y y' q.1 r) q.2 := by
    cases hL : isLeft
    · have hgt : extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0 < extInterp y y' p.1 r :=
        h_sep.2.2.1 hL
      have hopen : IsOpen {q : ℝ × ℝ |
          extInterp y y' q.1 (blockRightIdx hN) + 2 * L_0 < extInterp y y' q.1 r} :=
        isOpen_lt ((h2c.comp continuous_fst).add continuous_const) (hrc.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hgt] with q hq
      dsimp only [expr, sgn]
      rw [hL, ite_eq_right (by decide : (false : Bool) ≠ true), tricomiKernel_def,
        ite_eq_left hq]
    · have hlt : extInterp y y' p.1 r < extInterp y y' p.1 (blockRightIdx hN) + 2 * L_0 := by
        have hL_lt_R : extInterp y y' p.1 (blockLeftIdx ha hN) <
            extInterp y y' p.1 (blockRightIdx hN) :=
          (hE_lo_gt p.1 hs).trans (hE_le.trans_lt (hE_hi_lt p.1 hs))
        have hcond := hp.2.2
        rw [hL, ite_eq_left rfl] at hcond
        linarith
      have hopen : IsOpen {q : ℝ × ℝ |
          extInterp y y' q.1 r < extInterp y y' q.1 (blockRightIdx hN) + 2 * L_0} :=
        isOpen_lt (hrc.comp continuous_fst) ((h2c.comp continuous_fst).add continuous_const)
      filter_upwards [hopen.mem_nhds hlt] with q hq
      dsimp only [expr, sgn]
      rw [hL, ite_eq_left rfl, tricomiKernel_def, ite_eq_right hq.not_gt]
  have hquot := (hexpr_cont.congr hev_k).div (hrho_cont.comp continuousAt_snd) hrho_pos.ne'
  exact hquot.continuousWithinAt

/-! ### 2. Global energy-Lipschitz bound for `blockResProd` and Euler trajectory -/

private lemma abs_lorentzTermDeriv_global_le {ρ₀ η : ℝ} (_hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (N : ℕ) (x_val E' t : ℝ) :
    |lorentzTermDeriv ρ₀ N x_val η E' t| ≤ (N : ℝ) * ρ₀ ^ 2 / η ^ 2 := by
  rw [lorentzTermDeriv_def, abs_div]
  set d := x_val - (N : ℝ) * ρ₀ * (t - E')
  have hden_pos : 0 < d ^ 2 + η ^ 2 := by positivity
  rw [abs_of_pos (pow_pos hden_pos 2), abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 2 * (N : ℝ) * ρ₀ ^ 2 * η)]
  have h2am : 2 * η * |d| ≤ d ^ 2 + η ^ 2 := by
    have h := sq_nonneg (|d| - η)
    have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
    linarith
  have heta_sq : η ^ 2 ≤ d ^ 2 + η ^ 2 := le_add_of_nonneg_left (sq_nonneg d)
  rw [div_le_iff₀ (pow_pos hden_pos 2)]
  calc 2 * (N : ℝ) * ρ₀ ^ 2 * η * |d|
      = (N : ℝ) * ρ₀ ^ 2 * (2 * η * |d|) := by ring
    _ ≤ (N : ℝ) * ρ₀ ^ 2 * (d ^ 2 + η ^ 2) :=
        mul_le_mul_of_nonneg_left h2am (by positivity)
    _ = ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) * (η ^ 2 * (d ^ 2 + η ^ 2)) := by field_simp [hη.ne']
    _ ≤ ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) * ((d ^ 2 + η ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc η ^ 2 * (d ^ 2 + η ^ 2) ≤ (d ^ 2 + η ^ 2) * (d ^ 2 + η ^ 2) :=
              mul_le_mul_of_nonneg_right heta_sq hden_pos.le
          _ = (d ^ 2 + η ^ 2) ^ 2 := (sq _).symm

private lemma abs_sum_blockResProdDeriv_global_le {ρ₀ η M : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (hM : 0 < M) (N K k : ℕ) (x : Fin k → ℝ) (E' : ℝ) (u : Fin K → ℝ) :
    |∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u| ≤
      (K : ℝ) * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M E' j u|
      ≤ ∑ _j : Fin K, (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) *
          ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [blockResProdDeriv_def]
        split_ifs
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ r : Fin k, |(∏ s ∈ Finset.univ.erase r,
                  smoothCap M (imResBlk ρ₀ N K (x s) η E' u)) *
                smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u) *
                lorentzTermDeriv ρ₀ N (x r) η E' (u j)|
              ≤ ∑ _r : Fin k, ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [abs_mul, abs_mul]
                have hprod : |∏ s ∈ Finset.univ.erase r,
                    smoothCap M (imResBlk ρ₀ N K (x s) η E' u)| ≤
                    ((4 / 3 : ℝ) * M) ^ (k - 1) := by
                  rw [Finset.abs_prod]
                  calc ∏ s ∈ Finset.univ.erase r,
                        |smoothCap M (imResBlk ρ₀ N K (x s) η E' u)|
                      ≤ ∏ _s ∈ Finset.univ.erase r, ((4 / 3 : ℝ) * M) := by
                        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ ?_
                        rw [abs_of_nonneg (smoothCap_nonneg hM
                          (imResBlk_nonneg hρ hη.le N K (x s) E' u))]
                        exact smoothCap_le hM _
                    _ = ((4 / 3 : ℝ) * M) ^ (k - 1) := by
                        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                          Finset.card_fin]
                have hcap : |smoothCapDeriv M (imResBlk ρ₀ N K (x r) η E' u)| ≤ 1 := by
                  have hbd := smoothCapDeriv_bounds M (imResBlk ρ₀ N K (x r) η E' u)
                  rw [abs_of_nonneg hbd.1]; exact hbd.2
                have hlor := abs_lorentzTermDeriv_global_le hρ hη N (x r) E' (u j)
                calc |∏ s ∈ Finset.univ.erase r, _| * |smoothCapDeriv _ _| *
                        |lorentzTermDeriv _ _ _ _ _ _|
                    ≤ (((4 / 3 : ℝ) * M) ^ (k - 1) * 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) :=
                      mul_le_mul (mul_le_mul hprod hcap (abs_nonneg _) (by positivity))
                        hlor (abs_nonneg _) (by positivity)
                  _ = ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by ring
            _ = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        · rw [abs_zero]; positivity
    _ = (K : ℝ) * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma abs_blockResProd_sub_energy_le {ρ₀ η M : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (hM : 0 < M) (N K k : ℕ) (x : Fin k → ℝ) (u : Fin K → ℝ) (E₁ E₂ : ℝ) :
    |blockResProd ρ₀ N K k x η M E₁ u - blockResProd ρ₀ N K k x η M E₂ u| ≤
      ((K : ℝ) * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2)) *
        |E₁ - E₂| := by
  set L_E : ℝ := (K : ℝ) * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2)
  have hL : 0 ≤ L_E := by dsimp only [L_E]; positivity
  let f : ℝ → ℝ := fun s ↦ blockResProd ρ₀ N K k x η M s u
  let f' : ℝ → ℝ := fun s ↦ -∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M s j u
  have hf_der : ∀ s, HasDerivAt f (f' s) s := fun s ↦
    hasDerivAt_blockResProd_energy ρ₀ N K k x hη.ne' hM.ne' s u
  have hf_aux : ∀ a b : ℝ, a < b → |f a - f b| ≤ L_E * |a - b| := fun a b hab ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun s _ ↦ (hf_der s).continuousAt.continuousWithinAt) fun s _ ↦ hf_der s
    have hdiff : f b - f a = f' c * (b - a) := (div_eq_iff (sub_pos.mpr hab).ne').mp hc.symm
    rw [abs_sub_comm a b, abs_sub_comm (f a) (f b), hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hab).le
    change |-(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M c j u)| ≤ L_E
    rw [abs_neg]
    exact abs_sum_blockResProdDeriv_global_le hρ hη hM N K k x c u
  rcases lt_trichotomy E₁ E₂ with hlt | rfl | hgt
  · exact hf_aux E₁ E₂ hlt
  · simp
  · rw [abs_sub_comm E₁ E₂, abs_sub_comm (f E₁) (f E₂)]
    exact hf_aux E₂ E₁ hgt

/-- Explicit Euler iterates on `[0, 1]` with `Q` steps for fixed-energy flow `φ_fn`
starting at `E₀`. -/
@[expose] def eulerEnergy (φ_fn : ℝ → ℝ → ℝ) (Q : ℕ) (E₀ : ℝ) : ℕ → ℝ
  | 0 => E₀
  | i + 1 => eulerEnergy φ_fn Q E₀ i +
      (1 / (Q : ℝ)) * φ_fn ((i : ℝ) / (Q : ℝ)) (eulerEnergy φ_fn Q E₀ i)

@[simp] theorem eulerEnergy_zero (φ_fn : ℝ → ℝ → ℝ) (Q : ℕ) (E₀ : ℝ) :
    eulerEnergy φ_fn Q E₀ 0 = E₀ := rfl

@[simp] theorem eulerEnergy_succ (φ_fn : ℝ → ℝ → ℝ) (Q : ℕ) (E₀ : ℝ) (i : ℕ) :
    eulerEnergy φ_fn Q E₀ (i + 1) = eulerEnergy φ_fn Q E₀ i +
      (1 / (Q : ℝ)) * φ_fn ((i : ℝ) / (Q : ℝ)) (eulerEnergy φ_fn Q E₀ i) := rfl

lemma eulerEnergy_sub_abs_le (φ_fn : ℝ → ℝ → ℝ) {Q : ℕ} (hQ : 0 < Q) (E₀ : ℝ)
    {B_φ : ℝ} (hB : 0 ≤ B_φ)
    (hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (E₀ - B_φ) (E₀ + B_φ), |φ_fn s t| ≤ B_φ) :
    ∀ i ≤ Q, |eulerEnergy φ_fn Q E₀ i - E₀| ≤ ((i : ℝ) / (Q : ℝ)) * B_φ := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  intro i hi
  induction i with
  | zero => simp [eulerEnergy]
  | succ i ih =>
    have hi_le : i ≤ Q := Nat.le_of_succ_le hi
    have h_prev := ih hi_le
    have hiQ_le : (i : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr (by exact_mod_cast hi_le)
    have h_mem_s : (i : ℝ) / (Q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hiQ_le⟩
    have h_prev_B : |eulerEnergy φ_fn Q E₀ i - E₀| ≤ B_φ :=
      h_prev.trans (mul_le_of_le_one_left hB hiQ_le)
    have h_mem_t : eulerEnergy φ_fn Q E₀ i ∈ Icc (E₀ - B_φ) (E₀ + B_φ) := by
      have hab := abs_le.mp h_prev_B; exact ⟨by linarith, by linarith⟩
    have hstep := hφ_bd ((i : ℝ) / (Q : ℝ)) h_mem_s (eulerEnergy φ_fn Q E₀ i) h_mem_t
    dsimp only [eulerEnergy]
    have hrew : eulerEnergy φ_fn Q E₀ i + (1 / (Q : ℝ)) *
          φ_fn ((i : ℝ) / (Q : ℝ)) (eulerEnergy φ_fn Q E₀ i) - E₀ =
        (eulerEnergy φ_fn Q E₀ i - E₀) +
          (1 / (Q : ℝ)) * φ_fn ((i : ℝ) / (Q : ℝ)) (eulerEnergy φ_fn Q E₀ i) := by ring
    rw [hrew]
    calc |(eulerEnergy φ_fn Q E₀ i - E₀) +
            (1 / (Q : ℝ)) * φ_fn ((i : ℝ) / (Q : ℝ)) (eulerEnergy φ_fn Q E₀ i)|
        ≤ |eulerEnergy φ_fn Q E₀ i - E₀| +
            |(1 / (Q : ℝ)) * φ_fn ((i : ℝ) / (Q : ℝ)) (eulerEnergy φ_fn Q E₀ i)| :=
          abs_add_le _ _
      _ ≤ ((i : ℝ) / (Q : ℝ)) * B_φ + (1 / (Q : ℝ)) * B_φ := by
          refine add_le_add h_prev ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Q : ℝ))]
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (((i + 1 : ℕ) : ℝ) / (Q : ℝ)) * B_φ := by push_cast; ring

/-! ### 3. Mesh refinement and main `O(N^{-1/35})` fixed-energy comparison theorem -/

lemma exists_euler_unif_mesh {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {L_0 : ℝ} (hL0 : 0 < L_0) {y y' : BlockExt N a K → ℝ}
    {E_lo E_hi : ℝ} (hE_lo_gt : ∀ s ∈ Icc (0 : ℝ) 1, extInterp y y' s (blockLeftIdx ha hN) < E_lo)
    (hE_hi_lt : ∀ s ∈ Icc (0 : ℝ) 1, E_hi < extInterp y y' s (blockRightIdx hN))
    (hbulk_E : E_lo ∈ Ioo (-2 : ℝ) 2 ∧ E_hi ∈ Ioo (-2 : ℝ) 2) (hE_le : E_lo ≤ E_hi)
    {ε_target : ℝ} (hε : 0 < ε_target) :
    ∃ (Q : ℕ) (badIdx : Finset ℕ), 0 < Q ∧
      badIdx ⊆ Finset.range Q ∧
      badIdx.card ≤ 4 * Fintype.card (BlockExt N a K) ∧
      (1 : ℝ) / (Q : ℝ) ≤ ε_target ∧
      ∀ i ∈ Finset.range Q, i ∉ badIdx →
        ∀ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)), ∀ E ∈ Icc E_lo E_hi,
          let y_s := extInterp y y' s
          let y_i := extInterp y y' ((i : ℝ) / (Q : ℝ))
          let S_s := Finset.univ.filter fun r : BlockExt N a K ↦
            y_s r ≤ y_s (blockLeftIdx ha hN) - 3 * L_0 ∨
              y_s (blockRightIdx hN) + 3 * L_0 ≤ y_s r
          let S_i := Finset.univ.filter fun r : BlockExt N a K ↦
            y_i r ≤ y_i (blockLeftIdx ha hN) - 3 * L_0 ∨
              y_i (blockRightIdx hN) + 3 * L_0 ≤ y_i r
          |farPhi (y_s (blockLeftIdx ha hN) - 2 * L_0)
              (y_s (blockRightIdx hN) + 2 * L_0) S_s y y' y_s E -
            farPhi (y_i (blockLeftIdx ha hN) - 2 * L_0)
              (y_i (blockRightIdx hN) + 2 * L_0) S_i y y' y_i E| ≤ ε_target := by
  classical
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set D_sum : ℝ := ∑ r : BlockExt N a K, |y' r - y r|
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set ε_term : ℝ := ε_target / (1 + D_sum)
  have hε_term : 0 < ε_term := div_pos hε (by positivity)
  have hterm_delta : ∀ (r : BlockExt N a K) (isLeft : Bool),
      ∃ δ > (0 : ℝ), ∀ p₁ p₂ : ℝ × ℝ,
        p₁.1 ∈ Icc (0 : ℝ) 1 → p₁.2 ∈ Icc E_lo E_hi →
        (if isLeft then extInterp y y' p₁.1 r ≤ extInterp y y' p₁.1 (blockLeftIdx ha hN) - 3 * L_0
         else extInterp y y' p₁.1 (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' p₁.1 r) →
        p₂.1 ∈ Icc (0 : ℝ) 1 → p₂.2 ∈ Icc E_lo E_hi →
        (if isLeft then extInterp y y' p₂.1 r ≤ extInterp y y' p₂.1 (blockLeftIdx ha hN) - 3 * L_0
         else extInterp y y' p₂.1 (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' p₂.1 r) →
        dist p₁ p₂ < δ →
        |tricomiKernel (extInterp y y' p₁.1 (blockLeftIdx ha hN) - 2 * L_0)
            (extInterp y y' p₁.1 (blockRightIdx hN) + 2 * L_0) (extInterp y y' p₁.1 r) p₁.2 /
            stdSemicircleDensity p₁.2 -
          tricomiKernel (extInterp y y' p₂.1 (blockLeftIdx ha hN) - 2 * L_0)
            (extInterp y y' p₂.1 (blockRightIdx hN) + 2 * L_0) (extInterp y y' p₂.1 r) p₂.2 /
            stdSemicircleDensity p₂.2| ≤ ε_term := by
    intro r isLeft
    obtain ⟨hcpt, hcont⟩ :=
      continuousOn_tricomiTerm ha hN hL0 hE_lo_gt hE_hi_lt hbulk_E hE_le r isLeft
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hcpt.uniformContinuousOn_of_continuous hcont) ε_term hε_term
    refine ⟨δ, hδ_pos, fun p₁ p₂ hp1s hp1t hp1c hp2s hp2t hp2c hdist ↦ ?_⟩
    exact (hδ p₁ ⟨hp1s, hp1t, hp1c⟩ p₂ ⟨hp2s, hp2t, hp2c⟩ hdist).le
  choose δL hδL_pos hδL using fun r ↦ hterm_delta r true
  choose δR hδR_pos hδR using fun r ↦ hterm_delta r false
  have huniv_ne : (Finset.univ : Finset (BlockExt N a K)).Nonempty :=
    ⟨blockLeftIdx ha hN, Finset.mem_univ _⟩
  set δ₀ : ℝ := min ε_target
    (Finset.univ.inf' huniv_ne fun r : BlockExt N a K ↦ min (δL r) (δR r))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min hε ?_
    rw [Finset.lt_inf'_iff]
    exact fun r _ ↦ lt_min (hδL_pos r) (hδR_pos r)
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (1 / δ₀)
  set Q : ℕ := max 1 Q₀
  have hQ_pos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 Q₀)
  have hQ_cast : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hinvQ_lt : (1 : ℝ) / (Q : ℝ) < δ₀ := by
    have h1 : 1 / δ₀ < (Q : ℝ) := lt_of_lt_of_le hQ₀ (Nat.cast_le.mpr (le_max_right 1 Q₀))
    exact (div_lt_iff₀ hQ_cast).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ₀_pos).mp h1)
  have hinvQ_le_eps : (1 : ℝ) / (Q : ℝ) ≤ ε_target :=
    (hinvQ_lt.trans_le (min_le_left _ _)).le
  let badL (r : BlockExt N a K) : Finset ℕ := (Finset.range Q).filter fun i : ℕ ↦
    ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
      ((1 - s) * (y r - y (blockLeftIdx ha hN) + 3 * L_0) +
          s * (y' r - y' (blockLeftIdx ha hN) + 3 * L_0) ≤ 0) ≠
        ((1 - (i : ℝ) / (Q : ℝ)) * (y r - y (blockLeftIdx ha hN) + 3 * L_0) +
          ((i : ℝ) / (Q : ℝ)) * (y' r - y' (blockLeftIdx ha hN) + 3 * L_0) ≤ 0)
  let badR (r : BlockExt N a K) : Finset ℕ := (Finset.range Q).filter fun i : ℕ ↦
    ∃ s ∈ Icc ((i : ℝ) / (Q : ℝ)) (((i : ℝ) + 1) / (Q : ℝ)),
      ((1 - s) * (y (blockRightIdx hN) + 3 * L_0 - y r) +
          s * (y' (blockRightIdx hN) + 3 * L_0 - y' r) ≤ 0) ≠
        ((1 - (i : ℝ) / (Q : ℝ)) * (y (blockRightIdx hN) + 3 * L_0 - y r) +
          ((i : ℝ) / (Q : ℝ)) * (y' (blockRightIdx hN) + 3 * L_0 - y' r) ≤ 0)
  let badIdx : Finset ℕ := Finset.univ.biUnion fun r ↦ badL r ∪ badR r
  refine ⟨Q, badIdx, hQ_pos, ?_, ?_, hinvQ_le_eps, ?_⟩
  · intro i hi
    rw [Finset.mem_biUnion] at hi
    rcases hi with ⟨r, _, hr⟩
    rcases Finset.mem_union.mp hr with hL | hR
    · exact (Finset.mem_filter.mp hL).1
    · exact (Finset.mem_filter.mp hR).1
  · calc badIdx.card
        ≤ ∑ r : BlockExt N a K, (badL r ∪ badR r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : BlockExt N a K, (2 + 2 : ℕ) := Finset.sum_le_sum fun r _ ↦ by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · exact affine_root_interval_bad_count Q hQ_pos _ _
          · exact affine_root_interval_bad_count Q hQ_pos _ _
      _ = 4 * Fintype.card (BlockExt N a K) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; ring
  · intro i hi_range hi_not s hs E hE y_s y_i S_s S_i
    have hi_lt : i < Q := Finset.mem_range.mp hi_range
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by
      have h1 : (0 : ℝ) ≤ (i : ℝ) / (Q : ℝ) := by positivity
      have h2 : ((i : ℝ) + 1) / (Q : ℝ) ≤ 1 := by
        rw [div_le_one hQ_cast]; exact_mod_cast (by omega : i + 1 ≤ Q)
      exact ⟨h1.trans hs.1, hs.2.trans h2⟩
    have hi01 : (i : ℝ) / (Q : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have h1 : (0 : ℝ) ≤ (i : ℝ) / (Q : ℝ) := by positivity
      have h2 : (i : ℝ) / (Q : ℝ) ≤ 1 := by
        rw [div_le_one hQ_cast]; exact_mod_cast (by omega : i ≤ Q)
      exact ⟨h1, h2⟩
    have hdist_se : ∀ r : BlockExt N a K,
        dist (s, E) (((i : ℝ) / (Q : ℝ)), E) < min (δL r) (δR r) := fun r ↦ by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have hab : |s - (i : ℝ) / (Q : ℝ)| ≤ 1 / (Q : ℝ) := by
          rw [abs_le]
          have hadd : ((i : ℝ) + 1) / (Q : ℝ) - (i : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) := by ring
          constructor <;> linarith [hs.1, hs.2]
        have hδr : δ₀ ≤ min (δL r) (δR r) :=
          (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r))
        exact lt_of_le_of_lt hab (hinvQ_lt.trans_le hδr)
    have hL_same : ∀ r : BlockExt N a K,
        (y_s r ≤ y_s (blockLeftIdx ha hN) - 3 * L_0) ↔
          (y_i r ≤ y_i (blockLeftIdx ha hN) - 3 * L_0) := fun r ↦ by
      have hnot : i ∉ badL r := fun hmem ↦
        hi_not (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _ hmem⟩)
      dsimp only [badL] at hnot
      rw [Finset.mem_filter, not_and] at hnot
      have h_eq := hnot hi_range
      push Not at h_eq
      have heq_iff := h_eq s hs
      have hrew : ∀ t : ℝ, (extInterp y y' t r ≤ extInterp y y' t (blockLeftIdx ha hN) - 3 * L_0) ↔
          ((1 - t) * (y r - y (blockLeftIdx ha hN) + 3 * L_0) +
            t * (y' r - y' (blockLeftIdx ha hN) + 3 * L_0) ≤ 0) := fun t ↦ by
        simp only [extInterp_def]
        constructor <;> intro h <;> linarith
      dsimp only [y_s, y_i]
      rw [hrew s, hrew ((i : ℝ) / (Q : ℝ))]
      exact eq_iff_iff.mp heq_iff
    have hR_same : ∀ r : BlockExt N a K,
        (y_s (blockRightIdx hN) + 3 * L_0 ≤ y_s r) ↔
          (y_i (blockRightIdx hN) + 3 * L_0 ≤ y_i r) := fun r ↦ by
      have hnot : i ∉ badR r := fun hmem ↦
        hi_not (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _ hmem⟩)
      dsimp only [badR] at hnot
      rw [Finset.mem_filter, not_and] at hnot
      have h_eq := hnot hi_range
      push Not at h_eq
      have heq_iff := h_eq s hs
      have hrew : ∀ t : ℝ, (extInterp y y' t (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' t r) ↔
          ((1 - t) * (y (blockRightIdx hN) + 3 * L_0 - y r) +
            t * (y' (blockRightIdx hN) + 3 * L_0 - y' r) ≤ 0) := fun t ↦ by
        simp only [extInterp_def]
        constructor <;> intro h <;> linarith
      dsimp only [y_s, y_i]
      rw [hrew s, hrew ((i : ℝ) / (Q : ℝ))]
      exact eq_iff_iff.mp heq_iff
    have hS_eq : S_s = S_i := by
      ext r
      simp only [S_s, S_i, Finset.mem_filter, Finset.mem_univ, true_and, hL_same r, hR_same r]
    rw [hS_eq]
    have hrew_far : ∀ (t : ℝ) (y_t : BlockExt N a K → ℝ),
        farPhi (y_t (blockLeftIdx ha hN) - 2 * L_0)
          (y_t (blockRightIdx hN) + 2 * L_0) S_i y y' y_t E =
        (1 / (N : ℝ)) * ∑ r ∈ S_i, (y' r - y r) *
          (tricomiKernel (y_t (blockLeftIdx ha hN) - 2 * L_0)
            (y_t (blockRightIdx hN) + 2 * L_0) (y_t r) E / stdSemicircleDensity E) := by
      intro t y_t
      rw [farPhi_def, farG_def, mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_div_assoc]
    dsimp only [y_s, y_i]
    rw [hrew_far s _, hrew_far ((i : ℝ) / (Q : ℝ)) _, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)), ← Finset.sum_sub_distrib]
    have hterm_bd : ∀ r ∈ S_i,
        |(y' r - y r) * (tricomiKernel (extInterp y y' s (blockLeftIdx ha hN) - 2 * L_0)
            (extInterp y y' s (blockRightIdx hN) + 2 * L_0) (extInterp y y' s r) E /
            stdSemicircleDensity E) -
          (y' r - y r) * (tricomiKernel
            (extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockLeftIdx ha hN) - 2 * L_0)
            (extInterp y y' ((i : ℝ) / (Q : ℝ)) (blockRightIdx hN) + 2 * L_0)
            (extInterp y y' ((i : ℝ) / (Q : ℝ)) r) E / stdSemicircleDensity E)| ≤
          |y' r - y r| * ε_term := fun r hr ↦ by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hcond := (Finset.mem_filter.mp hr).2
      rcases hcond with hL | hR
      · have hLs : extInterp y y' s r ≤ extInterp y y' s (blockLeftIdx ha hN) - 3 * L_0 :=
          (hL_same r).mpr hL
        exact hδL r (s, E) (((i : ℝ) / (Q : ℝ)), E) hs01 hE (by simpa using hLs)
          hi01 hE (by simpa using hL) ((hdist_se r).trans_le (min_le_left _ _))
      · have hRs : extInterp y y' s (blockRightIdx hN) + 3 * L_0 ≤ extInterp y y' s r :=
          (hR_same r).mpr hR
        exact hδR r (s, E) (((i : ℝ) / (Q : ℝ)), E) hs01 hE (by simpa using hRs)
          hi01 hE (by simpa using hR) ((hdist_se r).trans_le (min_le_right _ _))
    calc (1 / (N : ℝ)) * |∑ r ∈ S_i, _|
        ≤ (1 / (N : ℝ)) * ∑ r ∈ S_i, |y' r - y r| * ε_term := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)) (by positivity)
      _ ≤ 1 * (D_sum * ε_term) := by
          refine mul_le_mul (div_le_one_of_le₀ hN1 (by positivity)) ?_ (by positivity) zero_le_one
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ hε_term.le
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ = D_sum / (1 + D_sum) * ε_target := by dsimp only [ε_term]; ring
      _ ≤ 1 * ε_target := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε_target := one_mul _

lemma exists_nat_rpow_neg_le_cmp {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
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
    _ = C' / (N : ℝ) ^ (-α) := by rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by
        rw [div_le_iff₀ hNα_pos]
        exact (div_le_iff₀ hε).mp hpow |>.trans_eq (mul_comm _ _)

private lemma abs_wallBlockExpect_sub_wallBlockExpect_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    (hZ_pos : 0 < wallBlockZ ha hN Δ₀ y)
    {F G : (Fin K → ℝ) → ℝ} (hFm : Measurable F) (hGm : Measurable G)
    {M_F M_G ε : ℝ} (_hMF : 0 ≤ M_F) (_hMG : 0 ≤ M_G) (_hε : 0 ≤ ε)
    (hF_bd : ∀ u, |F u| ≤ M_F) (hG_bd : ∀ u, |G u| ≤ M_G)
    (hFG : ∀ u, |F u - G u| ≤ ε) :
    |wallBlockExpect ha hN Δ₀ y F - wallBlockExpect ha hN Δ₀ y G| ≤ ε := by
  set box := closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  set w := wallBlockWeight ha hN Δ₀ y
  set Z := wallBlockZ ha hN Δ₀ y
  have hw_int : IntegrableOn w box :=
    (continuous_wallBlockWeight ha hN Δ₀ y).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have hFw_int : IntegrableOn (fun u ↦ F u * w u) box := by
    refine Integrable.mono' (hw_int.const_mul M_F)
      ((hFm.mul (continuous_wallBlockWeight ha hN Δ₀ y).measurable).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
    exact mul_le_mul_of_nonneg_right (hF_bd u) (wallBlockWeight_nonneg ha hN Δ₀ hy u)
  have hGw_int : IntegrableOn (fun u ↦ G u * w u) box := by
    refine Integrable.mono' (hw_int.const_mul M_G)
      ((hGm.mul (continuous_wallBlockWeight ha hN Δ₀ y).measurable).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
    exact mul_le_mul_of_nonneg_right (hG_bd u) (wallBlockWeight_nonneg ha hN Δ₀ hy u)
  have hsub_eq : wallBlockExpect ha hN Δ₀ y F - wallBlockExpect ha hN Δ₀ y G =
      (∫ u in box, (F u - G u) * w u) / Z := by
    rw [wallBlockExpect_def, wallBlockExpect_def, ← sub_div, ← integral_sub hFw_int hGw_int]
    congr 1; refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
    ring
  rw [hsub_eq, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ u in box, (F u - G u) * w u|
      ≤ ∫ u in box, |(F u - G u) * w u| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun u ↦ (F u - G u) * w u)
    _ ≤ ∫ u in box, ε * w u := by
        have hfg_int : IntegrableOn (fun u ↦ (F u - G u) * w u) box :=
          (hFw_int.sub hGw_int).congr_fun
            (fun u _ ↦ by dsimp; ring) (measurableSet_closedBox K _ _)
        refine setIntegral_mono_on hfg_int.norm
          (hw_int.const_mul ε) (measurableSet_closedBox K _ _) fun u _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
        exact mul_le_mul_of_nonneg_right (hFG u) (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    _ = ε * Z := by rw [integral_const_mul]; dsimp only [Z]; rw [wallBlockZ_def]

private lemma continuousOn_wallBlockExpect_with_param {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {t_lo t_hi : ℝ} (ht_sub : Icc t_lo t_hi ⊆ Icc (0 : ℝ) 1)
    (hZ_pos : ∀ s ∈ Icc t_lo t_hi, 0 < wallBlockZ ha hN Δ₀ (extInterp y y' s))
    {F : ℝ → (Fin K → ℝ) → ℝ} {M_F L_F : ℝ} (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F)
    (hF_meas : ∀ t ∈ Icc t_lo t_hi, Measurable (F t))
    (hF_bd : ∀ t ∈ Icc t_lo t_hi, ∀ u, |F t u| ≤ M_F)
    (hF_lip : ∀ t ∈ Icc t_lo t_hi, ∀ s ∈ Icc t_lo t_hi, ∀ u, |F t u - F s u| ≤ L_F * |t - s|) :
    ContinuousOn (fun t : ℝ ↦ wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F t))
      (Icc t_lo t_hi) := by
  intro s₀ hs₀
  have h1 : Tendsto (fun t : ℝ ↦ wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F t) -
      wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F s₀)) (𝓝[Icc t_lo t_hi] s₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ L_F * |t - s₀|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs]
      exact abs_wallBlockExpect_sub_wallBlockExpect_le ha hN
        (extInterp_mem_extWeylChamber hy hy' (ht_sub ht)) (hZ_pos t ht)
        (hF_meas t ht) (hF_meas s₀ hs₀) hMF hMF (mul_nonneg hLF (abs_nonneg _))
        (hF_bd t ht) (hF_bd s₀ hs₀) fun u ↦ hF_lip t ht s₀ hs₀ u
    · have hc_abs : Continuous (fun t : ℝ ↦ |t - s₀|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      have hlim : Tendsto (fun t : ℝ ↦ L_F * |t - s₀|) (𝓝[Icc t_lo t_hi] s₀) (𝓝 (L_F * 0)) :=
        tendsto_const_nhds.mul
          (by simpa using (hc_abs.continuousAt.tendsto (x := s₀)).mono_left nhdsWithin_le_nhds)
      simpa using hlim
  have h2 : Tendsto (fun t : ℝ ↦ wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F s₀))
      (𝓝[Icc t_lo t_hi] s₀)
      (𝓝 (wallBlockExpect ha hN Δ₀ (extInterp y y' s₀) (F s₀))) :=
    (hasDerivAt_wallBlockExpect ha hN hΔ hy hy' (hF_meas s₀ hs₀) hMF (hF_bd s₀ hs₀)
      (ht_sub hs₀) (hZ_pos s₀ hs₀)).continuousAt.continuousWithinAt
  have hadd : Tendsto (fun t : ℝ ↦
      (wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F t) -
        wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F s₀)) +
      wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F s₀))
      (𝓝[Icc t_lo t_hi] s₀)
      (𝓝 (0 + wallBlockExpect ha hN Δ₀ (extInterp y y' s₀) (F s₀))) := h1.add h2
  rw [zero_add] at hadd
  exact hadd.congr (fun t ↦ sub_add_cancel _ _)

lemma wallBlockExpect_piece_diff_le {N a K k : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hK1 : 1 ≤ K) (hk1 : 1 ≤ k) {κ' τ : ℝ} (hΔ_pos : 0 < 10 * bulkRigidityScale N κ' τ)
    {y y' : BlockExt N a K → ℝ}
    (hy_ch : y ∈ extWeylChamber N a K) (hy'_ch : y' ∈ extWeylChamber N a K)
    {x : Fin k → ℝ} {ρ₀ η M R : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M)
    (hx : ∀ r, |x r| ≤ R)
    {t_lo t_hi : ℝ} (ht_lt : t_lo < t_hi) (ht_sub : Icc t_lo t_hi ⊆ Icc (0 : ℝ) 1)
    (E_start E_dot : ℝ)
    {M_φ M_φ' B_int C_wall ε_step : ℝ} (hMφ : 0 ≤ M_φ) (hMφ' : 0 ≤ M_φ')
    (hBint : 0 ≤ B_int) (hCw : 0 ≤ C_wall) (hε_step : 0 ≤ ε_step)
    (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    (hZ_lo : ∀ s ∈ Icc t_lo t_hi,
      (1 / 2 : ℝ) * (condBlockZ ha hN (extInterp y y' s)).toReal ≤
        wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s) ∧
      0 < wallBlockZ ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s))
    (htail : ∀ s ∈ Icc t_lo t_hi,
      (goeCondBlockMeasure ha hN (extInterp y y' s)).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          (10 * bulkRigidityScale N κ' τ) / 2 <
            |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤ (N : ℝ) ^ (-(95 : ℝ)))
    (hbar_s : ∀ s ∈ Ioo t_lo t_hi, ∃ φ φ' φ'' b b' b'' : ℝ → ℝ,
      Measurable φ ∧ Measurable φ' ∧ Measurable b ∧ Measurable b' ∧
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
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s), ∀ j : Fin K,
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
        |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < 10 * bulkRigidityScale N κ' τ →
        |φ t| ≤ M_φ) ∧
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
        ∀ j ∈ blkInSet K, |φ (u j) - E_dot| ≤ M_φ' * |u j - (E_start + (s - t_lo) * E_dot)| +
          ε_step) ∧
      (∀ u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) (extInterp y y' s),
        ∀ j ∈ blkInSet K, b (u j) ≤ B_int)) :
    let Δ₀ := 10 * bulkRigidityScale N κ' τ
    let E_lin : ℝ → ℝ := fun t ↦ E_start + (t - t_lo) * E_dot
    let P_sum : ℝ :=
      2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
        (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          (ρ₀ ^ 2 / η ^ 2) + 8)
    let C_sum : ℝ :=
      (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) +
        8 * (N : ℝ)
    let D_bd : ℝ :=
      (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
        (ε_step + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
      4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (M_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
    |wallBlockExpect ha hN Δ₀ (extInterp y y' t_hi) (blockResProd ρ₀ N K k x η M (E_lin t_hi)) -
     wallBlockExpect ha hN Δ₀ (extInterp y y' t_lo) (blockResProd ρ₀ N K k x η M (E_lin t_lo))| ≤
      (t_hi - t_lo) * D_bd := by
  intro Δ₀ E_lin P_sum C_sum D_bd
  set g : ℝ → ℝ := fun t ↦
    wallBlockExpect ha hN Δ₀ (extInterp y y' t) (blockResProd ρ₀ N K k x η M (E_lin t))
  set g' : ℝ → ℝ := fun s ↦
    let y_s := extInterp y y' s
    let box := closedBox K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN))
    let w := wallBlockWeight ha hN Δ₀ y_s
    let Z := wallBlockZ ha hN Δ₀ y_s
    let F := blockResProd ρ₀ N K k x η M (E_lin s)
    let dF : (Fin K → ℝ) → ℝ := fun u ↦
      -(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M (E_lin s) j u) * E_dot
    (((∫ u in box, dF u * w u) + ∫ u in box, F u * extForce y y' s u * w u) * Z -
      (∫ u in box, F u * w u) * (∫ u in box, extForce y y' s u * w u)) / (Z ^ 2)
  set F_fam : ℝ → (Fin K → ℝ) → ℝ := fun t u ↦ blockResProd ρ₀ N K k x η M (E_lin t) u
  set M_F : ℝ := ((4 / 3 : ℝ) * M) ^ k
  set L_E : ℝ := (K : ℝ) * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2)
  have hMF_nn : 0 ≤ M_F := by positivity
  have hLE_nn : 0 ≤ L_E := by positivity
  have hF_meas : ∀ t ∈ Icc t_lo t_hi, Measurable (F_fam t) := fun t _ ↦
    ((continuous_blockResProd ρ₀ N K k x hη.ne' hM.ne').comp
      (continuous_const.prodMk continuous_id)).measurable
  have hF_bd : ∀ t ∈ Icc t_lo t_hi, ∀ u, |F_fam t u| ≤ M_F := fun t _ u ↦
    abs_blockResProd_le hρ.le hη.le hM N K k x (E_lin t) u
  have hF_lip : ∀ t ∈ Icc t_lo t_hi, ∀ s ∈ Icc t_lo t_hi, ∀ u,
      |F_fam t u - F_fam s u| ≤ (L_E * |E_dot|) * |t - s| := fun t _ s _ u ↦ by
    calc |F_fam t u - F_fam s u|
        ≤ L_E * |E_lin t - E_lin s| :=
          abs_blockResProd_sub_energy_le hρ.le hη hM N K k x u (E_lin t) (E_lin s)
      _ = (L_E * |E_dot|) * |t - s| := by
          have hsub : E_lin t - E_lin s = E_dot * (t - s) := by dsimp only [E_lin]; ring
          rw [hsub, abs_mul]; ring
  have hg_cont : ContinuousOn g (Icc t_lo t_hi) :=
    continuousOn_wallBlockExpect_with_param ha hN hΔ_pos hy_ch hy'_ch ht_sub
      (fun s hs ↦ (hZ_lo s hs).2) hMF_nn (by positivity) hF_meas hF_bd hF_lip
  have hg_deriv : ∀ s ∈ Ioo t_lo t_hi, HasDerivAt g (g' s) s ∧ |g' s| ≤ D_bd := by
    intro s hs
    have hs_cc : s ∈ Icc t_lo t_hi := ⟨hs.1.le, hs.2.le⟩
    have hE_der : HasDerivAt E_lin E_dot s := by
      have heq : E_lin = fun t ↦ E_start + (t - t_lo) * E_dot := rfl
      rw [heq]
      exact ((hasDerivAt_id s).sub_const t_lo |>.mul_const E_dot).const_add E_start |>.congr_deriv
        (by ring)
    have hF_der : ∀ u, HasDerivWithinAt (fun t ↦ F_fam t u)
        (-(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M (E_lin s) j u) * E_dot)
        (Icc t_lo t_hi) s := fun u ↦
      ((hasDerivAt_blockResProd_energy ρ₀ N K k x hη.ne' hM.ne' (E_lin s) u).comp s
        hE_der).hasDerivWithinAt
    have hder := hasDerivAt_wallBlockExpect_with_param ha hN hΔ_pos hy_ch hy'_ch hs ht_sub
      hMF_nn (by positivity) hF_meas hF_bd (fun t ht u ↦ hF_lip t ht s hs_cc u) hF_der
      (hZ_lo s hs_cc).2
    refine ⟨hder, ?_⟩
    · obtain ⟨φ, φ', φ'', b, b', b'', hφm, hφ'm, hbm, hb'm, hcont, hderiv, hdom,
        hφb, hφd, hbi⟩ := hbar_s s hs
      have hcov := abs_cov_deriv_blockResProd_le ha hN hK1 hk1 hΔ_pos hy_ch hy'_ch (ht_sub hs_cc)
        hρ hη hM hx (E_lin s) E_dot hφm hφ'm hbm hb'm
        (fun j ↦ (hcont j).1) (fun j t ht ↦ (hderiv j t ht).1)
        (fun j ↦ (hcont j).2.1) (fun j t ht ↦ (hderiv j t ht).2.1)
        (fun j ↦ (hcont j).2.2.1) (fun j t ht ↦ (hderiv j t ht).2.2.1)
        (fun j ↦ (hcont j).2.2.2) (fun j t ht ↦ (hderiv j t ht).2.2.2)
        hdom hMφ hMφ' hBint hCw hε_step hCw_bd hφb hφd hbi
      have hZ_pos := (hZ_lo s hs_cc).2
      have hZ_half := (hZ_lo s hs_cc).1
      have hZσ_le : (condBlockZ ha hN (extInterp y y' s)).toReal ≤
          2 * wallBlockZ ha hN Δ₀ (extInterp y y' s) := by linarith
      have htail_s := htail s hs_cc
      dsimp only [g']
      rw [div_eq_mul_inv]
      change |_| ≤ D_bd
      have hnum_le : |((∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            (-(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M (E_lin s) j u) * E_dot) *
              wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) +
          ∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            blockResProd ρ₀ N K k x η M (E_lin s) u * extForce y y' s u *
              wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) *
          wallBlockZ ha hN Δ₀ (extInterp y y' s) -
          (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            blockResProd ρ₀ N K k x η M (E_lin s) u *
              wallBlockWeight ha hN Δ₀ (extInterp y y' s) u) *
          (∫ u in closedBox K (extInterp y y' s (blockLeftIdx ha hN))
            (extInterp y y' s (blockRightIdx hN)),
            extForce y y' s u * wallBlockWeight ha hN Δ₀ (extInterp y y' s) u)| ≤
          D_bd * (wallBlockZ ha hN Δ₀ (extInterp y y' s)) ^ 2 := by
        calc _ ≤ (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
                (ε_step + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) *
                (wallBlockZ ha hN Δ₀ (extInterp y y' s)) ^ 2 +
              2 * M_F * wallBlockZ ha hN Δ₀ (extInterp y y' s) *
                ((K : ℝ) * (M_φ / Δ₀) * C_wall *
                  (condBlockZ ha hN (extInterp y y' s)).toReal *
                  (goeCondBlockMeasure ha hN (extInterp y y' s)).real
                    {u : Fin K → ℝ | ∃ j : Fin K,
                      Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) := hcov
          _ ≤ (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
                (ε_step + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) *
                (wallBlockZ ha hN Δ₀ (extInterp y y' s)) ^ 2 +
              2 * M_F * wallBlockZ ha hN Δ₀ (extInterp y y' s) *
                ((K : ℝ) * (M_φ / Δ₀) * C_wall *
                  (2 * wallBlockZ ha hN Δ₀ (extInterp y y' s)) * (N : ℝ) ^ (-(95 : ℝ))) := by
              refine add_le_add_right (mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left hZσ_le (by positivity))
                  htail_s ENNReal.toReal_nonneg (by positivity))
                (by positivity)) _
          _ = D_bd * (wallBlockZ ha hN Δ₀ (extInterp y y' s)) ^ 2 := by dsimp only [D_bd]; ring
      rw [← div_eq_mul_inv, abs_div, abs_of_pos (pow_pos hZ_pos 2), div_le_iff₀ (pow_pos hZ_pos 2)]
      exact hnum_le
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope g g' ht_lt hg_cont fun s hs ↦ (hg_deriv s hs).1
  have hdiff : g t_hi - g t_lo = g' c * (t_hi - t_lo) :=
    (div_eq_iff (sub_pos.mpr ht_lt).ne').mp hslope.symm
  change |g t_hi - g t_lo| ≤ (t_hi - t_lo) * D_bd
  rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr ht_lt), mul_comm]
  exact mul_le_mul_of_nonneg_left (hg_deriv c hc).2 (sub_pos.mpr ht_lt).le

lemma mvt_abs_sub_le {f f' : ℝ → ℝ} {a b M : ℝ} (_hab : a ≤ b) (_hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_der : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t ∧ |f' t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  have haux : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u < v → |f u - f v| ≤ M * |u - v| :=
    fun u v hu hv huv ↦ by
      have hsub : Icc u v ⊆ Icc a b := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have hsubo : Ioo u v ⊆ Ioo a b := fun t ht ↦
        ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' huv (hf_cont.mono hsub)
        fun t ht ↦ (hf_der t (hsubo ht)).1
      have hdiff : f v - f u = f' c * (v - u) :=
        (div_eq_iff (sub_pos.mpr huv).ne').mp hsl.symm
      rw [abs_sub_comm (f u) (f v), abs_sub_comm u v, hdiff, abs_mul,
        abs_of_pos (sub_pos.mpr huv)]
      exact mul_le_mul_of_nonneg_right (hf_der c (hsubo hc)).2 (sub_pos.mpr huv).le
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact haux x y hx hy hlt
  · simp
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]
    exact haux y x hy hx hgt


lemma fixedEnergyCmp_combine {N a K k Q : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hN2 : 2 ≤ N) (hQ_pos : 0 < Q)
    {τ ρ₀ η M Δ₀ B_φ M_φ' B_int C_wall ε_mesh : ℝ}
    (hτ_le : τ ≤ 1 / 1000) (hΔ_pos : 0 < Δ₀) (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hM_pos : 0 < M) {x : Fin k → ℝ} (hBφ_nn : 0 ≤ B_φ) (hMφ'_nn : 0 ≤ M_φ')
    (hBint_nn : 0 ≤ B_int) (hCw_nn : 0 ≤ C_wall)
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hinvQ_eps : 1 / (Q : ℝ) ≤ ε_mesh) (h95_half : (N : ℝ) ^ (-(95 : ℝ)) ≤ 1 / 2)
    (hMk1_bd : ((4 / 3 : ℝ) * M) ^ (k - 1) ≤ ((4 / 3 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (1 / 200 : ℝ))
    (hMk_bd : ((4 / 3 : ℝ) * M) ^ k ≤ ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (1 / 200 : ℝ))
    {P_sum C_sum C_P C_C C_phi0 C_phi1 C_bar C_good1 C_good2 C_tail C_end C_cmp : ℝ}
    (hCphi0_pos : 0 < C_phi0) (hCphi1_pos : 0 < C_phi1) (hCbar_pos : 0 < C_bar)
    (hCP_nn : 0 ≤ C_P) (hCC_nn : 0 ≤ C_C) (hP_nn : 0 ≤ P_sum) (hC_nn : 0 ≤ C_sum)
    (hBφ_div : B_φ / Δ₀ = C_phi0)
    (hMφ'_le : M_φ' ≤ C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)))
    (hBint_le : B_int ≤ C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) / (N : ℝ))
    (hP_bd : P_sum ≤ C_P * (N : ℝ) ^ (4 * τ))
    (hC_bd : C_sum ≤ C_C * (N : ℝ) * (N : ℝ) ^ (4 * τ))
    (hCg1 : C_good1 = C_phi1 * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_P)
    (hCg2 : C_good2 = C_bar * (k : ℝ) * ((4 / 3 : ℝ) ^ (k - 1)) * C_C)
    (hCtail : C_tail = 4 * ((4 / 3 : ℝ) ^ k) * C_phi0 * C_wall)
    (hCend : C_end = 8 * ((4 / 3 : ℝ) ^ k))
    (hCcmp : C_cmp = C_good1 + C_good2 + C_tail + C_end + 1)
    (E₀ : ℝ) (φ_fn : ℝ → ℝ → ℝ) (badIdx : Finset ℕ)
    (hbad_card : badIdx.card ≤ 4 * Fintype.card (BlockExt N a K))
    {y y' : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    (htail_y : (goeCondBlockMeasure ha hN y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      (N : ℝ) ^ (-(95 : ℝ)))
    (htail_y' : (goeCondBlockMeasure ha hN y').real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      (N : ℝ) ^ (-(95 : ℝ)))
    (hstep_bad : ∀ i ∈ Finset.range Q,
      |wallBlockExpect ha hN Δ₀ (extInterp y y' (((i : ℝ) + 1) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ (i + 1))) -
       wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ i))| ≤
        (1 / (Q : ℝ)) *
          ((0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
           4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))))
    (hstep_good : ∀ i ∈ Finset.range Q, i ∉ badIdx →
      |wallBlockExpect ha hN Δ₀ (extInterp y y' (((i : ℝ) + 1) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ (i + 1))) -
       wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
          (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ i))| ≤
        (1 / (Q : ℝ)) *
          ((M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            ((1 + M_φ' * B_φ) * ε_mesh + B_int) *
              ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
           4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))))
    (hε_eq : ε_mesh = (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) /
      (4 * (N : ℝ) *
        ((0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
          (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
         4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))) +
        (1 + M_φ' * B_φ) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) + 1)) :
    |(∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y)) -
     (∫ u, blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ Q) u
        ∂(goeCondBlockMeasure ha hN y'))| ≤
      C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hQ_cast : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  set E₁ := eulerEnergy φ_fn Q E₀ Q
  set D_bad : ℝ :=
    (0 * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
      (2 * B_φ + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
    4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
  set ε_step : ℝ := (1 + M_φ' * B_φ) * ε_mesh
  set D_good : ℝ :=
    (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
      (ε_step + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) +
    4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
  set C_step_fac : ℝ := (1 + M_φ' * B_φ) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)
  have hMk1_nn : 0 ≤ ((4 / 3 : ℝ) * M) ^ (k - 1) :=
    pow_nonneg (mul_nonneg (by norm_num) hM_pos.le) _
  have hMk_nn : 0 ≤ ((4 / 3 : ℝ) * M) ^ k := pow_nonneg (mul_nonneg (by norm_num) hM_pos.le) _
  have h95_nn : 0 ≤ (N : ℝ) ^ (-(95 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hDbad_nn : 0 ≤ D_bad := by
    refine add_nonneg (add_nonneg (by simp) ?_) ?_
    · exact mul_nonneg (add_nonneg (mul_nonneg zero_le_two hBφ_nn) hBint_nn)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hMk1_nn) hC_nn)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn)
        (Nat.cast_nonneg K)) (div_nonneg hBφ_nn hΔ_pos.le)) hCw_nn) h95_nn
  have hCstep_nn : 0 ≤ C_step_fac :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hMφ'_nn hBφ_nn))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hMk1_nn) hC_nn)
  have hden_pos : 0 < 4 * (N : ℝ) * D_bad + C_step_fac + 1 := by
    have h4nD : 0 ≤ 4 * (N : ℝ) * D_bad := mul_nonneg (by positivity) hDbad_nn
    linarith only [h4nD, hCstep_nn]
  have hε_nn : 0 ≤ ε_mesh := le_trans (by positivity) hinvQ_eps
  have hexp_31 : -(1 / 25 : ℝ) + (1 / 200 : ℝ) + 4 * τ ≤ -(1 / 35 : ℝ) := by linarith only [hτ_le]
  have hrp_31 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (4 * τ) ≤
      (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1R hexp_31
  have hDgood_bd : D_good ≤ (C_good1 + C_good2 + C_tail) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    have h1 : M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum ≤
        C_good1 * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
      have ha_ : M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) ≤
          (C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ))) * (k : ℝ) *
            (((4 / 3 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (1 / 200 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hMφ'_le (Nat.cast_nonneg k))
          hMk1_bd hMk1_nn (by positivity)
      calc M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum
          ≤ ((C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ))) * (k : ℝ) *
              (((4 / 3 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (1 / 200 : ℝ))) *
              (C_P * (N : ℝ) ^ (4 * τ)) := mul_le_mul ha_ hP_bd hP_nn (by positivity)
        _ = C_good1 * ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 200 : ℝ) *
              (N : ℝ) ^ (4 * τ)) := by rw [hCg1]; ring
        _ ≤ C_good1 * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp_31 (by rw [hCg1]; positivity)
    have h2 : B_int * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) ≤
        C_good2 * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
      have ha_ : (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum ≤
          (k : ℝ) * (((4 / 3 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (1 / 200 : ℝ)) *
            (C_C * (N : ℝ) * (N : ℝ) ^ (4 * τ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMk1_bd (Nat.cast_nonneg k))
          hC_bd hC_nn (by positivity)
      calc B_int * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)
          ≤ (C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) / (N : ℝ)) *
              ((k : ℝ) * (((4 / 3 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (1 / 200 : ℝ)) *
                (C_C * (N : ℝ) * (N : ℝ) ^ (4 * τ))) :=
            mul_le_mul hBint_le ha_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hMk1_nn) hC_nn)
              (by positivity)
        _ = C_good2 * ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 200 : ℝ) *
              (N : ℝ) ^ (4 * τ)) := by rw [hCg2]; field_simp [hN_pos.ne']
        _ ≤ C_good2 * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp_31 (by rw [hCg2]; positivity)
    have h3 : ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
      have heq : ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) =
          C_step_fac * ε_mesh := by dsimp only [C_step_fac, ε_step]; ring
      have h4nD : 0 ≤ 4 * (N : ℝ) * D_bad := mul_nonneg (by positivity) hDbad_nn
      have hle_den : C_step_fac ≤ 4 * (N : ℝ) * D_bad + C_step_fac + 1 := by linarith only [h4nD]
      rw [heq, hε_eq, mul_div_assoc', div_le_iff₀ hden_pos]
      calc C_step_fac * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)))
          ≤ (4 * (N : ℝ) * D_bad + C_step_fac + 1) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_den (by positivity)
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) * (4 * (N : ℝ) * D_bad + C_step_fac + 1) := by
            ring
    have h4 : 4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ)) ≤
        C_tail * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
      have hrp_tail : (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(95 : ℝ)) ≤
          (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      rw [hBφ_div]
      have ha_ : 4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) ≤
          4 * (((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (1 / 200 : ℝ)) * ((N : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMk_bd (by norm_num)) hK_hi (Nat.cast_nonneg K)
          (by positivity)
      calc 4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * C_phi0 * C_wall * (N : ℝ) ^ (-(95 : ℝ))
          ≤ (4 * (((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (1 / 200 : ℝ)) * ((N : ℝ) ^ (1 / 4 : ℝ))) *
              C_phi0 * C_wall * (N : ℝ) ^ (-(95 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ha_ hCphi0_pos.le) hCw_nn) h95_nn
        _ = C_tail * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(95 : ℝ))) := by
            rw [hCtail]; ring
        _ ≤ C_tail * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp_tail (by rw [hCtail]; positivity)
    calc D_good = M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
          ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) +
          B_int * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) +
          4 * ((4 / 3 : ℝ) * M) ^ k * (K : ℝ) * (B_φ / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ)) := by
          dsimp only [D_good]; ring
      _ ≤ C_good1 * (N : ℝ) ^ (-(1 / 35 : ℝ)) + (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
          C_good2 * (N : ℝ) ^ (-(1 / 35 : ℝ)) + C_tail * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
          add_le_add (add_le_add (add_le_add h1 h3) h2) h4
      _ = (C_good1 + C_good2 + C_tail) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
          (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by ring
  have htel : |wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁) -
      wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀)| ≤
      (C_good1 + C_good2 + C_tail + 1) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    let G : ℕ → ℝ := fun i ↦
      wallBlockExpect ha hN Δ₀ (extInterp y y' ((i : ℝ) / (Q : ℝ)))
        (blockResProd ρ₀ N K k x η M (eulerEnergy φ_fn Q E₀ i))
    have hG0 : G 0 = wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀) := by
      dsimp only [G]; simp
    have hGQ : G Q = wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁) := by
      dsimp only [G, E₁]; rw [div_self hQ_cast.ne', extInterp_one]
    have hsum_tel : G Q - G 0 = ∑ i ∈ Finset.range Q, (G (i + 1) - G i) := by
      simpa using (Finset.sum_range_sub G Q).symm
    have hsplit : ∑ i ∈ Finset.range Q, |G (i + 1) - G i| =
        (∑ i ∈ (Finset.range Q).filter (· ∈ badIdx), |G (i + 1) - G i|) +
        (∑ i ∈ (Finset.range Q).filter (· ∉ badIdx), |G (i + 1) - G i|) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range Q) (· ∈ badIdx)
        fun i ↦ |G (i + 1) - G i|).symm
    have hbad_sum : ∑ i ∈ (Finset.range Q).filter (· ∈ badIdx), |G (i + 1) - G i| ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
      have hcard_N : badIdx.card ≤ 4 * N := by
        have hsub : Fintype.card (BlockExt N a K) ≤ N := by
          simpa using Fintype.card_subtype_le (fun i : Fin N ↦ i.val < a ∨ a + K ≤ i.val)
        omega
      have hfilt_le : ((Finset.range Q).filter (· ∈ badIdx)).card ≤ badIdx.card :=
        Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hcard_real : (((Finset.range Q).filter (· ∈ badIdx)).card : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast hfilt_le.trans hcard_N
      have h1QD_nn : 0 ≤ (1 / (Q : ℝ)) * D_bad := mul_nonneg (by positivity) hDbad_nn
      have hle_den : 4 * (N : ℝ) * D_bad ≤ 4 * (N : ℝ) * D_bad + C_step_fac + 1 := by
        linarith only [hCstep_nn]
      calc ∑ i ∈ (Finset.range Q).filter (· ∈ badIdx), |G (i + 1) - G i|
          ≤ ∑ _i ∈ (Finset.range Q).filter (· ∈ badIdx), (1 / (Q : ℝ)) * D_bad := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := (Finset.mem_filter.mp hi).1
            simpa only [G, Nat.cast_add, Nat.cast_one] using hstep_bad i hi'
        _ = (((Finset.range Q).filter (· ∈ badIdx)).card : ℝ) * ((1 / (Q : ℝ)) * D_bad) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (N : ℝ)) * (ε_mesh * D_bad) :=
            mul_le_mul hcard_real (mul_le_mul_of_nonneg_right hinvQ_eps hDbad_nn)
              h1QD_nn (by positivity)
        _ = (4 * (N : ℝ) * D_bad) * ε_mesh := by ring
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
            rw [hε_eq, mul_div_assoc', div_le_iff₀ hden_pos]
            calc (4 * (N : ℝ) * D_bad) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)))
                ≤ (4 * (N : ℝ) * D_bad + C_step_fac + 1) *
                    ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hle_den (by positivity)
              _ = (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) *
                    (4 * (N : ℝ) * D_bad + C_step_fac + 1) := by ring
    have hgood_sum : ∑ i ∈ (Finset.range Q).filter (· ∉ badIdx), |G (i + 1) - G i| ≤
        (C_good1 + C_good2 + C_tail + 1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
      have hε_step_nn : 0 ≤ ε_step :=
        mul_nonneg (add_nonneg zero_le_one (mul_nonneg hMφ'_nn hBφ_nn)) hε_nn
      have hDgood_nn : 0 ≤ D_good := by
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact mul_nonneg (mul_nonneg (mul_nonneg hMφ'_nn (Nat.cast_nonneg k)) hMk1_nn) hP_nn
        · exact mul_nonneg (add_nonneg hε_step_nn hBint_nn)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hMk1_nn) hC_nn)
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by norm_num) hMk_nn) (Nat.cast_nonneg K)) (div_nonneg hBφ_nn hΔ_pos.le)) hCw_nn)
            h95_nn
      have hcard_le : (((Finset.range Q).filter (· ∉ badIdx)).card : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      calc ∑ i ∈ (Finset.range Q).filter (· ∉ badIdx), |G (i + 1) - G i|
          ≤ ∑ _i ∈ (Finset.range Q).filter (· ∉ badIdx), (1 / (Q : ℝ)) * D_good := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases Finset.mem_filter.mp hi with ⟨hi', hnot⟩
            simpa only [G, Nat.cast_add, Nat.cast_one] using hstep_good i hi' hnot
        _ = (((Finset.range Q).filter (· ∉ badIdx)).card : ℝ) * ((1 / (Q : ℝ)) * D_good) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * ((1 / (Q : ℝ)) * D_good) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity) hDgood_nn)
        _ = D_good := by field_simp [hQ_cast.ne']
        _ ≤ (C_good1 + C_good2 + C_tail + 1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
            calc D_good ≤ (C_good1 + C_good2 + C_tail) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
                  (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := hDgood_bd
              _ = (C_good1 + C_good2 + C_tail + 1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by ring
    rw [← hG0, ← hGQ, hsum_tel]
    calc |∑ i ∈ Finset.range Q, (G (i + 1) - G i)|
        ≤ ∑ i ∈ Finset.range Q, |G (i + 1) - G i| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := hsplit
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
          (C_good1 + C_good2 + C_tail + 1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
          add_le_add hbad_sum hgood_sum
      _ = (C_good1 + C_good2 + C_tail + 1) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by ring
  have hF0_meas : Measurable (blockResProd ρ₀ N K k x η M E₀) :=
    ((continuous_blockResProd ρ₀ N K k x hη.ne' hM_pos.ne').comp
      (continuous_const.prodMk continuous_id)).measurable
  have hF1_meas : Measurable (blockResProd ρ₀ N K k x η M E₁) :=
    ((continuous_blockResProd ρ₀ N K k x hη.ne' hM_pos.ne').comp
      (continuous_const.prodMk continuous_id)).measurable
  have hend_y : |wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀) -
      ∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y)| ≤
      4 * ((4 / 3 : ℝ) * M) ^ k * (N : ℝ) ^ (-(95 : ℝ)) :=
    abs_wallBlockExpect_sub_goeCondBlockMeasure_le ha hN hΔ_pos hy htail_y
      h95_half hF0_meas (by positivity)
      (fun u ↦ abs_blockResProd_le hρ₀.le hη.le hM_pos N K k x E₀ u)
  have hend_y' : |wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁) -
      ∫ u, blockResProd ρ₀ N K k x η M E₁ u ∂(goeCondBlockMeasure ha hN y')| ≤
      4 * ((4 / 3 : ℝ) * M) ^ k * (N : ℝ) ^ (-(95 : ℝ)) :=
    abs_wallBlockExpect_sub_goeCondBlockMeasure_le ha hN hΔ_pos hy' htail_y'
      h95_half hF1_meas (by positivity)
      (fun u ↦ abs_blockResProd_le hρ₀.le hη.le hM_pos N K k x E₁ u)
  have h95_35 : (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    rw [← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  have hend_bd : 4 * ((4 / 3 : ℝ) * M) ^ k * (N : ℝ) ^ (-(95 : ℝ)) ≤
      4 * ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    calc 4 * ((4 / 3 : ℝ) * M) ^ k * (N : ℝ) ^ (-(95 : ℝ))
        ≤ 4 * (((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (1 / 200 : ℝ)) * (N : ℝ) ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMk_bd (by norm_num)) (by positivity)
      _ = 4 * ((4 / 3 : ℝ) ^ k) * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (-(95 : ℝ))) := by ring
      _ ≤ 4 * ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 35 : ℝ)) :=
          mul_le_mul_of_nonneg_left h95_35 (by positivity)
  have h1 : |∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y) -
      wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀)| ≤
      4 * ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    rw [abs_sub_comm]; exact hend_y.trans hend_bd
  have h2 : |wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀) -
      wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁)| ≤
      (C_good1 + C_good2 + C_tail + 1) * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
    rw [abs_sub_comm]; exact htel
  have h3 : |wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁) -
      ∫ u, blockResProd ρ₀ N K k x η M E₁ u ∂(goeCondBlockMeasure ha hN y')| ≤
      4 * ((4 / 3 : ℝ) * M) ^ k * (N : ℝ) ^ (-(95 : ℝ)) := hend_y'
  calc |∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y) -
        ∫ u, blockResProd ρ₀ N K k x η M E₁ u ∂(goeCondBlockMeasure ha hN y')|
      ≤ _ := abs_sub_le _ (wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀)) _
    _ ≤ 4 * ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
        (|wallBlockExpect ha hN Δ₀ y (blockResProd ρ₀ N K k x η M E₀) -
          wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁)| +
         |wallBlockExpect ha hN Δ₀ y' (blockResProd ρ₀ N K k x η M E₁) -
          ∫ u, blockResProd ρ₀ N K k x η M E₁ u ∂(goeCondBlockMeasure ha hN y')|) :=
        add_le_add h1 (abs_sub_le _ _ _)
    _ ≤ 4 * ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
        ((C_good1 + C_good2 + C_tail + 1) * (N : ℝ) ^ (-(1 / 35 : ℝ)) +
         4 * ((4 / 3 : ℝ) ^ k) * (N : ℝ) ^ (-(1 / 35 : ℝ))) :=
        add_le_add le_rfl (add_le_add h2 (h3.trans hend_bd))
    _ = C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) := by rw [hCcmp, hCend]; ring

end ProbabilityTheory
