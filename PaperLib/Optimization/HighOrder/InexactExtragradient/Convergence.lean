/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.InexactExtragradient.EpochBound

/-!
# Optimal Suboptimality Rate and Iteration Complexity of AINE

Epoch-doubling horizon bound, optimal
$O(\beta D_0 / t^2 + L D_0^{3/2} / t^{7/2})$ convergence rate (`Optimization.aine_subopt_le`),
and explicit iteration complexity (`Optimization.aine_complexity_le`,
`Optimization.exists_aine_complexity_le`) for the $p = 2$ Accelerated Inexact Newton Extragradient
(AINE) algorithm.

## Main declarations

* `Optimization.aine_subopt_le`: suboptimality rate
  $O(\beta D_0 / t^2 + L D_0^{3/2} / t^{7/2})$.
* `Optimization.aine_complexity_le`, `Optimization.exists_aine_complexity_le`: explicit iteration
  complexity bounds for $\varepsilon$-accuracy.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace

namespace Optimization

section NumericHelpers

private lemma nat_pow_seven_le_mul_four_pow (r : ℕ) : r ^ 7 ≤ 128 * 4 ^ r := by
  induction r with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> decide
    · have hk6 : 6 ≤ k := le_of_not_gt hk
      have h1 : 6 * (k + 1) ≤ 7 * k := by omega
      have h2 : 6 ^ 7 * (k + 1) ^ 7 ≤ (7 * k) ^ 7 := by
        calc 6 ^ 7 * (k + 1) ^ 7 = (6 * (k + 1)) ^ 7 := by ring
          _ ≤ (7 * k) ^ 7 := Nat.pow_le_pow_left h1 7
      have h3 : (7 * k) ^ 7 = 823543 * k ^ 7 := by ring
      have h4 : 823543 ≤ 4 * 6 ^ 7 := by decide
      have h5 : 6 ^ 7 * (k + 1) ^ 7 ≤ 6 ^ 7 * (4 * (128 * 4 ^ k)) := by
        calc 6 ^ 7 * (k + 1) ^ 7 ≤ 823543 * k ^ 7 := h3 ▸ h2
          _ ≤ (4 * 6 ^ 7) * (128 * 4 ^ k) := Nat.mul_le_mul h4 ih
          _ = 6 ^ 7 * (4 * (128 * 4 ^ k)) := by ring
      have h6 : (k + 1) ^ 7 ≤ 4 * (128 * 4 ^ k) :=
        Nat.le_of_mul_le_mul_left h5 (by decide)
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h6

private lemma nat_cast_le_two_mul_two_rpow {r : ℕ} :
    (r : ℝ) ≤ 2 * ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7) := by
  have hnat : ((r ^ 7 : ℕ) : ℝ) ≤ ((128 * 4 ^ r : ℕ) : ℝ) := by
    exact_mod_cast nat_pow_seven_le_mul_four_pow r
  have hr7 : (r : ℝ) ^ 7 ≤ (2 * ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7)) ^ 7 := by
    calc (r : ℝ) ^ 7 = ((r ^ 7 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((128 * 4 ^ r : ℕ) : ℝ) := hnat
      _ = 2 ^ 7 * (((2 : ℝ) ^ r) ^ 2) := by
          push_cast
          have h42 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
            rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
          rw [h42]; ring
      _ = 2 ^ 7 * ((((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7)) ^ (7 : ℕ)) := by
          rw [← Real.rpow_natCast (((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7)) 7,
            ← Real.rpow_mul (by positivity)]
          norm_num
      _ = (2 * ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7)) ^ 7 := by ring
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg r) (by positivity) (by norm_num : 7 ≠ 0)).mp hr7

private lemma geom_sum_le_inv_one_sub {K : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hneg : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hr1.ne, h1r.ne']; ring
  rw [geom_sum_eq hr1.ne, hneg]
  have hnum : 1 - r ^ K ≤ 1 := sub_le_self 1 (pow_nonneg hr0 K)
  simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hnum h1r.le

private lemma one_sub_inv_sqrt_two_inv_le : (1 - (1 / Real.sqrt 2 : ℝ))⁻¹ ≤ 4 := by
  have hlt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmul : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h14 : (1 / 4 : ℝ) ≤ 1 - (1 / Real.sqrt 2 : ℝ) := by rw [hmul]; linarith
  exact (inv_anti₀ (by norm_num) h14).trans_eq (by norm_num)

private lemma rpow_neg_two_sevenths_lt : (2 : ℝ) ^ (-(2 : ℝ) / 7) < 5 / 6 := by
  have h25 : (2 : ℝ) ^ (-(2 : ℝ) / 7) = ((1 / 4 : ℝ)) ^ ((1 : ℝ) / 7) := by
    rw [show (-(2 : ℝ) / 7) = (-2 : ℝ) * ((1 : ℝ) / 7) by norm_num, Real.rpow_mul (by norm_num)]
    congr 1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [h25]
  have h7 : (1 / 4 : ℝ) < (5 / 6 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlt := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) h7 (by norm_num : (0 : ℝ) < 1 / 7)
  rw [← Real.rpow_natCast (5 / 6 : ℝ) 7, ← Real.rpow_mul (by norm_num)] at hlt
  norm_num at hlt
  exact hlt

private lemma one_sub_two_neg_two_sevenths_inv_le : (1 - (2 : ℝ) ^ (-(2 : ℝ) / 7))⁻¹ ≤ 6 := by
  have h16 : (1 / 6 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(2 : ℝ) / 7) := by linarith [rpow_neg_two_sevenths_lt]
  exact (inv_anti₀ (by norm_num) h16).trans_eq (by norm_num)

end NumericHelpers

/-! ### Main convergence rate and complexity theorems -/

section AineConvergenceProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma aine_horizon_le {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ} {x₀ xStar : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F)
    (hmin : PaperLib.Optimization.IsGlobalMinimizer F xStar)
    (hD₀ : 0 < D₀) (hx₀ : ‖x₀ - xStar‖ ^ 2 / 2 ≤ D₀)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    {t : ℕ} (ht : 1 ≤ t) :
    let A_t := (aineRun F oracle D₀ β L c x₀ t).A
    (t : ℝ) ≤ (17 * Real.sqrt c) * Real.sqrt (β * A_t) +
      (8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) *
        (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
  classical
  intro A_t
  let A := fun j ↦ (aineRun F oracle D₀ β L c x₀ j).A
  have hx₀' : (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 ≤ D₀ := by linarith
  have hA_mono : ∀ {j k}, j ≤ k → A j ≤ A k :=
    fun hjk ↦ aineRun_A_mono hD₀ hβ hL hc horacle x₀ hjk
  have hinv := fun j ↦ aineRun_state_invariants hD₀ hβ hL hc horacle x₀ j
  have hA₁_pos : 0 < A 1 := (hinv 1).2.1 le_rfl
  have hA_t_pos : 0 < A_t := (hinv t).2.1 ht
  have hA_ge1 : ∀ {j}, 1 ≤ j → 0 < A j := fun hj ↦ (hinv _).2.1 hj
  have htel := fun k ↦ aine_lyapunov_telescope_subset (F := F) (oracle := oracle)
    (D₀ := D₀) (β := β) (L := L) (c := c) (x₀ := x₀) (xStar := xStar)
    hF hdF hD₀ hx₀' hβ hL hc horacle k
  have hterm_nn : ∀ j, 0 ≤ (let s := aineRun F oracle D₀ β L c x₀ j
      let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
      let A' := aineAPrime lam' s.A
      let z := aineQuery s lam'
      let (y, lam) := oracle z
      (3 / 8 : ℝ) * A' * min lam lam' * ‖y - z‖ ^ 2) := by
    intro j
    have hj_inv := hinv j
    let s := aineRun F oracle D₀ β L c x₀ j
    let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
    let z := aineQuery s lam'
    have hA' : 0 ≤ aineAPrime lam' s.A := (aineAPrime_pos hj_inv.2.2.1 hj_inv.1).le
    have hmin_lam : 0 ≤ min (oracle z).2 lam' :=
      le_min (horacle z).lam_pos.le hj_inv.2.2.1.le
    change 0 ≤ (3 / 8 : ℝ) * aineAPrime lam' s.A * min (oracle z).2 lam' *
      ‖(oracle z).1 - z‖ ^ 2
    positivity
  have hA1_eq : A 1 = 1 / (oracle x₀).2 := aineRun_one_A (horacle x₀).lam_pos
  have hy0_bound : ‖(oracle x₀).1 - x₀‖ ≤ Real.sqrt ((8 / 3) * D₀) := by
    have h1 := htel 1
    have hpot_nn := ainePot_nonneg hmin (hinv 1).1
    have hz0 : aineQuery (aineInit x₀) (oracle x₀).2 = x₀ :=
      aineQuery_zero (aineInit x₀) rfl rfl (horacle x₀).lam_pos
    have h0 : (3 / 8 : ℝ) * aineAPrime (oracle x₀).2 0 *
        min (oracle x₀).2 (oracle x₀).2 * ‖(oracle x₀).1 - x₀‖ ^ 2 ≤ D₀ := by
      simp only [Finset.sum_range_one, aineRun_zero, aineInit_A, ↓reduceIte, hz0] at h1
      linarith [h1, hpot_nn]
    have hcoef : aineAPrime (oracle x₀).2 0 * min (oracle x₀).2 (oracle x₀).2 = 1 := by
      rw [aineAPrime_def, zero_add, aineStepSizePrime_def, mul_zero, add_zero, Real.sqrt_one,
        min_self]
      have hpos := (horacle x₀).lam_pos
      field_simp [hpos.ne']
      norm_num
    rw [mul_assoc _ _ (min _ _), hcoef, mul_one] at h0
    have hsq : ‖(oracle x₀).1 - x₀‖ ^ 2 ≤ (8 / 3) * D₀ := by linarith
    exact (Real.le_sqrt_of_sq_le hsq)
  have hlam0_bound : 1 / A 1 ≤ c * (β + L * Real.sqrt ((8 / 3) * D₀)) := by
    rw [hA1_eq, one_div_one_div]
    exact (horacle x₀).lam_le.trans (by gcongr)
  have h_one_A1 := aine_one_le_init_bound hc hβ hL hD₀ hA₁_pos hlam0_bound
  have h_one_At : 1 ≤ Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
      2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
    have hA1_le_At : A 1 ≤ A_t := hA_mono ht
    have hX1 : Real.sqrt (β * A 1) ≤ Real.sqrt (β * A_t) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA1_le_At hβ)
    have hY1 : (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7) ≤ (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
    calc 1 ≤ Real.sqrt (2 * c) * Real.sqrt (β * A 1) +
          2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7) := h_one_A1
      _ ≤ Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
          2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by gcongr
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hsqrt2c : Real.sqrt (2 * c) ≤ 17 * Real.sqrt c := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 17 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
        exact Real.sqrt_le_sqrt (by norm_num)
      gcongr
    have h2_8 : (2 : ℝ) * c ^ ((2 : ℝ) / 7) ≤
        8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c := by
      have h1nn : 0 ≤ c ^ ((2 : ℝ) / 7) := Real.rpow_nonneg hc.le _
      have h2nn : 0 ≤ 12 * Real.sqrt c + 6 / c := by positivity
      linarith
    push_cast
    calc (1 : ℝ) ≤ Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
          2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := h_one_At
      _ ≤ (17 * Real.sqrt c) * Real.sqrt (β * A_t) +
          (8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) *
            (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
          gcongr
  · let anchor := aineEpochAnchor F oracle D₀ β L c x₀
    let I := Finset.Ico 1 t
    let S := I.image anchor
    have hmaps : ∀ j ∈ I, anchor j ∈ S := fun j hj ↦ Finset.mem_image_of_mem anchor hj
    let Fib : ℕ → Finset ℕ := fun s ↦ I.filter (fun j ↦ anchor j = s)
    have hF_ne : ∀ s ∈ S, (Fib s).Nonempty := by
      intro s hs
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨j, Finset.mem_filter.mpr ⟨hjI, rfl⟩⟩
    have hF_card : (t : ℝ) = 1 + ∑ s ∈ S, ((Fib s).card : ℝ) := by
      have hsum_I : I.card = ∑ s ∈ S, (Fib s).card := by
        simpa [Fib] using Finset.card_eq_sum_card_fiberwise (f := anchor) (s := I) (t := S) hmaps
      have ht_card : t = 1 + I.card := by simp [I]; omega
      rw [ht_card]; push_cast [hsum_I]; ring
    let jmax : ℕ → ℕ := fun s ↦ if h : (Fib s).Nonempty then (Fib s).max' h else 0
    let Fib' : ℕ → Finset ℕ := fun s ↦ (Fib s).erase (jmax s)
    have hjmax_eq : ∀ s (hs : s ∈ S), jmax s = (Fib s).max' (hF_ne s hs) := fun s hs ↦ by
      dsimp [jmax]
      split_ifs with h
      · rfl
      · exact absurd (hF_ne s hs) h
    have hjmax_mem_fib : ∀ s ∈ S, jmax s ∈ Fib s := fun s hs ↦ by
      rw [hjmax_eq s hs]; exact Finset.max'_mem (Fib s) (hF_ne s hs)
    have hle_jmax_fib : ∀ s ∈ S, ∀ j ∈ Fib s, j ≤ jmax s := fun s hs j hj ↦ by
      rw [hjmax_eq s hs]; exact Finset.le_max' (Fib s) j hj
    have hF_split : ∀ s ∈ S, (Fib s).card = (Fib' s).card + 1 := fun s hs ↦
      (Finset.card_erase_add_one (hjmax_mem_fib s hs)).symm
    let S_last := S.filter (fun s ↦ (Fib' s).card = 0 ∧ s + 1 = t)
    let S_single := S.filter (fun s ↦ (Fib' s).card = 0 ∧ s + 1 < t)
    have hS_single_ge : ∀ s ∈ S_single, 1 ≤ s := by
      intro s hs
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
      exact (aineEpochAnchor_invariants x₀ j (Finset.mem_Ico.mp hjI).1).1
    have hanchor_idem : ∀ m : ℕ, 1 ≤ m → anchor (anchor m) = anchor m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp [anchor]
      | succ k hk ih =>
        change aineEpochAnchor F oracle D₀ β L c x₀
            (aineEpochAnchor F oracle D₀ β L c x₀ (k + 1)) =
          aineEpochAnchor F oracle D₀ β L c x₀ (k + 1)
        have h1 : aineEpochAnchor F oracle D₀ β L c x₀ (k + 1) = k + 1 ∨
            aineEpochAnchor F oracle D₀ β L c x₀ (k + 1) =
              aineEpochAnchor F oracle D₀ β L c x₀ k := by
          rw [aineEpochAnchor_succ]; dsimp only; split_ifs <;> simp
        rcases h1 with h_self | h_prev
        · rw [h_self]; exact h_self
        · rw [h_prev]; exact ih
    have hS_in_I : ∀ s ∈ S, 1 ≤ s ∧ s < t ∧ anchor s = s := by
      intro s hs
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hs
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
      have hjt : j < t := (Finset.mem_Ico.mp hjI).2
      have hinv_j := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
        (L := L) (c := c) x₀ j hj1
      exact ⟨hinv_j.1, lt_of_le_of_lt hinv_j.2.1 hjt, hanchor_idem j hj1⟩
    have hS_last_card : S_last.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hs₁).2.2
      have h2 := (Finset.mem_filter.mp hs₂).2.2
      omega
    have hS_single_double : ∀ s ∈ S_single, 2 * A s < A (s + 1) := by
      intro s hs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hF'0 : (Fib' s).card = 0 := (Finset.mem_filter.mp hs).2.1
      have hF1 : (Fib s).card = 1 := by rw [hF_split s hsS, hF'0]
      have hs_info := hS_in_I s hsS
      have hsF : s ∈ Fib s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs_info.1, hs_info.2.1⟩,
        hs_info.2.2⟩
      have hs1_lt_t : s + 1 < t := (Finset.mem_filter.mp hs).2.2
      have hs1_not_F : s + 1 ∉ Fib s := by
        intro hmem
        have : s = s + 1 := Finset.card_le_one.mp hF1.le s hsF (s + 1) hmem
        omega
      have hanc_ne : anchor (s + 1) ≠ s := by
        intro heq
        exact hs1_not_F (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs1_lt_t⟩, heq⟩)
      have hanc_ge : s ≤ anchor (s + 1) := by
        have h := (aineEpochAnchor_mono F oracle D₀ β L c x₀ hs_info.1 (Nat.le_succ s)).1
        dsimp only [anchor] at hs_info ⊢
        rwa [hs_info.2.2] at h
      have hanc_gt : anchor s < anchor (s + 1) :=
        hs_info.2.2.symm ▸ lt_of_le_of_ne hanc_ge hanc_ne.symm
      have hdoub := aineEpochAnchor_strict_double hD₀ hβ hL hc horacle x₀ hs_info.1
        (by omega : s < s + 1) hanc_gt
      have hanc_le_s1 : anchor (s + 1) ≤ s + 1 :=
        (aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β) (L := L)
          (c := c) x₀ (s + 1) (by omega)).2.1
      have hA_le : A (anchor (s + 1)) ≤ A (s + 1) := hA_mono hanc_le_s1
      dsimp only [anchor] at hs_info
      rw [hs_info.2.2] at hdoub
      exact lt_of_lt_of_le hdoub hA_le
    have hS_single_prod : 2 ^ S_single.card * A 1 ≤ A_t :=
      aine_single_double_prod hA_mono hS_single_double ht
        (fun s hs ↦ (Finset.mem_filter.mp hs).2.2.le) hS_single_ge
    have hS_single_bound : (S_single.card : ℝ) ≤
        2 * Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
          4 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
      set r := S_single.card
      have hr_pow : (r : ℝ) ≤ 2 * ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7) := nat_cast_le_two_mul_two_rpow
      have hpow_le_sqrt : ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7) ≤ ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
          exact this) (by norm_num)
      have hX_part : (r : ℝ) * Real.sqrt (β * A 1) ≤ 2 * Real.sqrt (β * A_t) := by
        calc (r : ℝ) * Real.sqrt (β * A 1)
            ≤ (2 * ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 2)) * Real.sqrt (β * A 1) :=
              mul_le_mul_of_nonneg_right (hr_pow.trans (mul_le_mul_of_nonneg_left hpow_le_sqrt
                (by norm_num))) (Real.sqrt_nonneg _)
          _ = 2 * (Real.sqrt ((2 : ℝ) ^ r) * Real.sqrt (β * A 1)) := by
              rw [← Real.sqrt_eq_rpow]; ring
          _ = 2 * Real.sqrt (((2 : ℝ) ^ r * A 1) * β) := by
              rw [← Real.sqrt_mul (by positivity)]; congr 2; ring
          _ ≤ 2 * Real.sqrt (A_t * β) := by gcongr
          _ = 2 * Real.sqrt (β * A_t) := by rw [mul_comm A_t β]
      have hY_part : (r : ℝ) * (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7) ≤
          2 * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
        calc (r : ℝ) * (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7)
            ≤ (2 * ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 7)) * (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7) :=
              mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg (by positivity) _)
          _ = 2 * ((((2 : ℝ) ^ r) ^ 2) ^ ((1 : ℝ) / 7) *
                (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ r) 2, ← Real.rpow_mul (by positivity)]
              norm_num; ring
          _ = 2 * (D₀ * L ^ 2 * ((2 : ℝ) ^ r * A 1) ^ 2) ^ ((1 : ℝ) / 7) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              congr 2; ring
          _ ≤ 2 * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
              gcongr
      calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
        _ ≤ (r : ℝ) * (Real.sqrt (2 * c) * Real.sqrt (β * A 1) +
              2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7)) :=
            mul_le_mul_of_nonneg_left h_one_A1 (Nat.cast_nonneg r)
        _ = Real.sqrt (2 * c) * ((r : ℝ) * Real.sqrt (β * A 1)) +
              2 * c ^ ((2 : ℝ) / 7) * ((r : ℝ) * (D₀ * L ^ 2 * (A 1) ^ 2) ^ ((1 : ℝ) / 7)) := by
            ring
        _ ≤ Real.sqrt (2 * c) * (2 * Real.sqrt (β * A_t)) +
              2 * c ^ ((2 : ℝ) / 7) * (2 * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) := by gcongr
        _ = 2 * Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
              4 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by ring
    have hS_decomp : ∑ s ∈ S, ((Fib s).card : ℝ) ≤
        (S_last.card : ℝ) + (S_single.card : ℝ) + 2 * ∑ s ∈ S, ((Fib' s).card : ℝ) := by
      have h_each : ∀ s ∈ S, ((Fib s).card : ℝ) ≤
          (if s ∈ S_last then 1 else 0) + (if s ∈ S_single then 1 else 0) +
            2 * ((Fib' s).card : ℝ) := by
        intro s hs
        rw [hF_split s hs]
        by_cases h0 : (Fib' s).card = 0
        · rw [h0]
          have hs_lt : s < t := (hS_in_I s hs).2.1
          have hdisj : s + 1 = t ∨ s + 1 < t := by omega
          rcases hdisj with heq | hlt
          · have hsl : s ∈ S_last := Finset.mem_filter.mpr ⟨hs, h0, heq⟩
            have hnot : s ∉ S_single := fun h ↦ by have := (Finset.mem_filter.mp h).2.2; omega
            simp [hsl, hnot]
          · have hss : s ∈ S_single := Finset.mem_filter.mpr ⟨hs, h0, hlt⟩
            have hnot : s ∉ S_last := fun h ↦ by have := (Finset.mem_filter.mp h).2.2; omega
            simp [hss, hnot]
        · have h1 : 1 ≤ (Fib' s).card := Nat.pos_of_ne_zero h0
          have h1R : (1 : ℝ) ≤ ((Fib' s).card : ℝ) := by exact_mod_cast h1
          have hnn1 : (0 : ℝ) ≤ if s ∈ S_last then 1 else 0 := by split_ifs <;> norm_num
          have hnn2 : (0 : ℝ) ≤ if s ∈ S_single then 1 else 0 := by split_ifs <;> norm_num
          push_cast
          linarith
      calc ∑ s ∈ S, ((Fib s).card : ℝ)
          ≤ ∑ s ∈ S, ((if s ∈ S_last then (1 : ℝ) else 0) +
              (if s ∈ S_single then (1 : ℝ) else 0) +
              2 * ((Fib' s).card : ℝ)) :=
            Finset.sum_le_sum h_each
        _ = ∑ s ∈ S, (if s ∈ S_last then (1 : ℝ) else 0) +
              ∑ s ∈ S, (if s ∈ S_single then (1 : ℝ) else 0) +
              2 * ∑ s ∈ S, ((Fib' s).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = (S_last.card : ℝ) + (S_single.card : ℝ) +
              2 * ∑ s ∈ S, ((Fib' s).card : ℝ) := by
            congr 2
            · rw [← Finset.sum_filter]
              have hsub : S.filter (fun s ↦ s ∈ S_last) = S_last := by
                ext x; simp [S_last]
              rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
            · rw [← Finset.sum_filter]
              have hsub : S.filter (fun s ↦ s ∈ S_single) = S_single := by
                ext x; simp [S_single]
              rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
    let smallSteps : Finset ℕ := I.filter (fun j ↦
      aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j) <
        (oracle (aineQuery (aineRun F oracle D₀ β L c x₀ j)
          (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)))).2)
    let largeSteps : ℕ → Finset ℕ := fun s ↦ (Fib' s).filter (fun j ↦
      (oracle (aineQuery (aineRun F oracle D₀ β L c x₀ j)
        (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)))).2 ≤
          aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j))
    let smallInFiber : ℕ → Finset ℕ := fun s ↦ (Fib' s).filter (fun j ↦
      aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j) <
        (oracle (aineQuery (aineRun F oracle D₀ β L c x₀ j)
          (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)))).2)
    have hF'_split : ∀ s, (Fib' s).card = (largeSteps s).card + (smallInFiber s).card := by
      intro s
      have hdisj : Disjoint (largeSteps s) (smallInFiber s) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h2 h1
      have hunion : largeSteps s ∪ smallInFiber s = Fib' s := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, largeSteps, smallInFiber]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt
            (oracle (aineQuery (aineRun F oracle D₀ β L c x₀ j)
              (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)))).2
            (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)) with hle | hlt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hlt⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsmall_sum : ∑ s ∈ S, ((smallInFiber s).card : ℝ) ≤
        (8 / (3 * c)) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
      have hcard_le : ∑ s ∈ S, (smallInFiber s).card ≤ smallSteps.card := by
        have hsub : ∀ s ∈ S, smallInFiber s ⊆ smallSteps.filter (fun j ↦ anchor j = s) := by
          intro s hs j hj
          have hjF' := (Finset.mem_filter.mp hj).1
          have hjF := (Finset.mem_erase.mp hjF').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hjF).1, (Finset.mem_filter.mp hj).2⟩,
            (Finset.mem_filter.mp hjF).2⟩
        calc ∑ s ∈ S, (smallInFiber s).card
            ≤ ∑ s ∈ S, (smallSteps.filter (fun j ↦ anchor j = s)).card :=
              Finset.sum_le_sum fun s hs ↦ Finset.card_le_card (hsub s hs)
          _ = smallSteps.card := by
              simpa using (Finset.card_eq_sum_card_fiberwise (f := anchor) (s := smallSteps)
                (t := S) fun j hj ↦ hmaps j (Finset.mem_filter.mp hj).1).symm
      by_cases hsm_empty : smallSteps.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hsm_empty
        have hj₀_I : j₀ ∈ I := (Finset.mem_filter.mp hj₀).1
        have hj₀_1 : 1 ≤ j₀ := (Finset.mem_Ico.mp hj₀_I).1
        have hinv_j₀ := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀)
          (β := β) (L := L) (c := c) x₀ j₀ hj₀_1
        have hlow₀ := small_step_lyapunov_lower hD₀ hβ hL hc
          (hA_ge1 hinv_j₀.1)
          (le_aineAPrime (by
            simpa [Nat.ne_of_gt hj₀_1] using (hinv j₀).2.2.1) (hinv j₀).1 |>.trans'
            (hA_mono hinv_j₀.2.1))
          (norm_nonneg _) hinv_j₀.2.2.2.2.1 (Finset.mem_filter.mp hj₀).2
          (horacle _).lam_le
        have hL_pos : 0 < L := hlow₀.1
        have hY_pos : 0 < (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by positivity
        have h_each_small : ∀ j ∈ smallSteps,
            (3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) ≤
              (let s := aineRun F oracle D₀ β L c x₀ j
               let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
               let A' := aineAPrime lam' s.A
               let z := aineQuery s lam'
               let (y, lam) := oracle z
               (3 / 8) * A' * min lam lam' * ‖y - z‖ ^ 2) := by
          intro j hj
          have hjI := (Finset.mem_filter.mp hj).1
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
          have hjt : j ≤ t := (Finset.mem_Ico.mp hjI).2.le
          have hinv_j := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀)
            (β := β) (L := L) (c := c) x₀ j hj1
          have hAe_pos : 0 < A (anchor j) := hA_ge1 hinv_j.1
          have hAe_le_At : A (anchor j) ≤ A_t := hA_mono (hinv_j.2.1.trans hjt)
          have hA'_ge : A (anchor j) ≤
              aineAPrime (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)) (A j) :=
            (hA_mono hinv_j.2.1).trans
              (le_aineAPrime (by simpa [Nat.ne_of_gt hj1] using (hinv j).2.2.1) (hinv j).1)
          have hlow_j := small_step_lyapunov_lower hD₀ hβ hL hc hAe_pos hA'_ge
            (norm_nonneg _) hinv_j.2.2.2.2.1 (Finset.mem_filter.mp hj).2 (horacle _).lam_le
          have hY_mono : (D₀ * L ^ 2 * (A (anchor j)) ^ 2) ^ ((1 : ℝ) / 7) ≤
              (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) :=
            Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
          have hdiv_mono : (3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) ≤
              (3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * (A (anchor j)) ^ 2) ^ ((1 : ℝ) / 7) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hY_mono
          have hj0 : j ≠ 0 := by omega
          simpa [hj0, A] using hdiv_mono.trans hlow_j.2
        have hsum_sm : (smallSteps.card : ℝ) *
            ((3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) ≤ D₀ := by
          have hsub_t : smallSteps ⊆ Finset.range t := fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
          have h1 := Finset.sum_le_sum h_each_small
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have h2 : ∑ j ∈ smallSteps, _ ≤ ∑ j ∈ Finset.range t, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun j _ _ ↦ hterm_nn j
          have h3 := htel t
          have hpot_nn := ainePot_nonneg hmin (hinv t).1
          linarith
        have hsm_le : (smallSteps.card : ℝ) ≤
            (8 / (3 * c)) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
          have hmul := mul_le_mul_of_nonneg_right hsum_sm
            (by positivity : 0 ≤ (8 / (3 * c * D₀)) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7))
          have hlhs : (smallSteps.card : ℝ) *
              ((3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) *
              ((8 / (3 * c * D₀)) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) =
              (smallSteps.card : ℝ) := by
            field_simp [hc.ne', hD₀.ne', hY_pos.ne']
          have hrhs : D₀ * ((8 / (3 * c * D₀)) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) =
              (8 / (3 * c)) * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
            field_simp [hc.ne', hD₀.ne']
          linarith
        have hcast : (∑ s ∈ S, ((smallInFiber s).card : ℝ)) ≤
            (smallSteps.card : ℝ) := by exact_mod_cast hcard_le
        exact hcast.trans hsm_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hsm_empty
        rw [hsm_empty, Finset.card_empty] at hcard_le
        have h0 : ∑ s ∈ S, (smallInFiber s).card = 0 :=
          Nat.eq_zero_of_le_zero hcard_le
        have h0R : (∑ s ∈ S, ((smallInFiber s).card : ℝ)) = 0 := by
          exact_mod_cast h0
        rw [h0R]
        positivity
    have hlarge_each : ∀ s ∈ S, ((largeSteps s).card : ℝ) ≤
        Real.sqrt (2 * c) * Real.sqrt (β * A s) +
          Real.sqrt c * (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7) := by
      intro s hs
      have hs_info := hS_in_I s hs
      have hAs_pos : 0 < A s := hA_ge1 hs_info.1
      set lam_s := 2 * c * β + c * (D₀ * L ^ 2 / (A s) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)
      have hlam_s_pos : 0 < lam_s := by
        have hinv_s := hinv s
        have hgs := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
          (L := L) (c := c) x₀ s hs_info.1
        dsimp only [anchor] at hs_info
        have hguess_s : aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ s) = lam_s := by
          rw [hgs.2.2.2.2.1, hs_info.2.2]
        rw [← hguess_s]
        simpa [Nat.ne_of_gt hs_info.1] using hinv_s.2.2.1
      have hL_step : ∀ j ∈ largeSteps s,
          Real.sqrt (A s / lam_s) ≤ A (j + 1) - A j := by
        intro j hj
        have hjF' := (Finset.mem_filter.mp hj).1
        have hjF := (Finset.mem_erase.mp hjF').2
        have hjI := (Finset.mem_filter.mp hjF).1
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
        have hj_anc : anchor j = s := (Finset.mem_filter.mp hjF).2
        have hinv_j := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀)
          (β := β) (L := L) (c := c) x₀ j hj1
        dsimp only [anchor] at hj_anc
        have hguess_j : aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j) = lam_s := by
          rw [hinv_j.2.2.2.2.1, hj_anc]
        have hsj : s ≤ j := by rw [← hj_anc]; exact hinv_j.2.1
        have hAs_Aj : A s ≤ A j := hA_mono hsj
        have hj_step : (aineRun F oracle D₀ β L c x₀ j).step = j :=
          aineRun_step_eq F oracle D₀ β L c x₀ j
        have hfields := aineNextStep_fields_of_ne_zero (F := F) (oracle := oracle) (D₀ := D₀)
          (β := β) (L := L) (c := c) (s := aineRun F oracle D₀ β L c x₀ j) (by rw [hj_step]; omega)
        have hle_orac := (Finset.mem_filter.mp hj).2
        have hθ1 : min 1 (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j) /
            (oracle (aineQuery (aineRun F oracle D₀ β L c x₀ j)
              (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)))).2) = 1 :=
          min_eq_left ((one_le_div (horacle _).lam_pos).mpr hle_orac)
        have hA_diff : A (j + 1) - A j = aineStepSizePrime lam_s (A j) := by
          dsimp only [A]
          rw [aineRun_succ, hfields.1, hθ1, one_mul, hguess_j]
          ring
        rw [hA_diff]
        exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hAs_Aj hlam_s_pos.le)).trans
          (sqrt_div_le_aineStepSizePrime hlam_s_pos (hinv j).1)
      have hjmax_mem : jmax s ∈ Fib s := hjmax_mem_fib s hs
      have hjmax_I : jmax s ∈ I := (Finset.mem_filter.mp hjmax_mem).1
      have hjmax_anc : anchor (jmax s) = s := (Finset.mem_filter.mp hjmax_mem).2
      have hjmax_ge1 : 1 ≤ jmax s := (Finset.mem_Ico.mp hjmax_I).1
      have hAjmax_le : A (jmax s) ≤ 2 * A s := by
        dsimp only [anchor] at hjmax_anc
        rcases eq_or_lt_of_le (show s ≤ jmax s by
          have h := (aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
            (L := L) (c := c) x₀ (jmax s) hjmax_ge1).2.1
          rwa [hjmax_anc] at h) with h_eq | h_lt
        · rw [← h_eq]; linarith
        · have hjmax_ge2 : 2 ≤ jmax s := by omega
          have hinv_jm := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀)
            (β := β) (L := L) (c := c) x₀ (jmax s) hjmax_ge1
          have h := hinv_jm.2.2.2.2.2 hjmax_ge2 (by rwa [hjmax_anc])
          rwa [hjmax_anc] at h
      have hsum_L : ((largeSteps s).card : ℝ) * Real.sqrt (A s / lam_s) ≤ A s := by
        have h1 : ((largeSteps s).card : ℝ) * Real.sqrt (A s / lam_s) ≤
            ∑ j ∈ largeSteps s, (A (j + 1) - A j) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum hL_step
        have hsub_ico : largeSteps s ⊆ Finset.Ico s (jmax s) := by
          intro j hj
          have hjF' := (Finset.mem_filter.mp hj).1
          have hj_ne : j ≠ jmax s := (Finset.mem_erase.mp hjF').1
          have hjF := (Finset.mem_erase.mp hjF').2
          have hjI := (Finset.mem_filter.mp hjF).1
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
          have hj_anc : anchor j = s := (Finset.mem_filter.mp hjF).2
          have hsj : s ≤ j := by
            dsimp only [anchor] at hj_anc
            rw [← hj_anc]
            exact (aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
              (L := L) (c := c) x₀ j hj1).2.1
          have hj_le_jm : j ≤ jmax s := hle_jmax_fib s hs j hjF
          exact Finset.mem_Ico.mpr ⟨hsj, lt_of_le_of_ne hj_le_jm hj_ne⟩
        have h2 : ∑ j ∈ largeSteps s, (A (j + 1) - A j) ≤
            ∑ j ∈ Finset.Ico s (jmax s), (A (j + 1) - A j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun j _ _ ↦
            sub_nonneg.mpr (hA_mono (Nat.le_succ j))
        have h3 : ∑ j ∈ Finset.Ico s (jmax s), (A (j + 1) - A j) = A (jmax s) - A s := by
          have hs_le_jm : s ≤ jmax s := by
            dsimp only [anchor] at hjmax_anc
            nth_rw 1 [← hjmax_anc]
            exact (aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
              (L := L) (c := c) x₀ (jmax s) hjmax_ge1).2.1
          have htel_Ico : ∀ b : ℕ, s ≤ b →
              ∑ j ∈ Finset.Ico s b, (A (j + 1) - A j) = A b - A s := fun b hb ↦ by
            induction b, hb using Nat.le_induction with
            | base => simp
            | succ m hm ihm =>
              rw [Finset.sum_Ico_succ_top hm, ihm]
              ring
          exact htel_Ico (jmax s) hs_le_jm
        linarith
      have hL_sqrt : ((largeSteps s).card : ℝ) ≤ Real.sqrt (lam_s * A s) := by
        have hmul := mul_le_mul_of_nonneg_right hsum_L (Real.sqrt_nonneg (lam_s / A s))
        have hlhs : Real.sqrt (A s / lam_s) * Real.sqrt (lam_s / A s) = 1 := by
          rw [← Real.sqrt_mul (div_nonneg hAs_pos.le hlam_s_pos.le)]
          have h1 : (A s / lam_s) * (lam_s / A s) = 1 := by
            field_simp [hAs_pos.ne', hlam_s_pos.ne']
          rw [h1, Real.sqrt_one]
        have hrhs : A s * Real.sqrt (lam_s / A s) = Real.sqrt (lam_s * A s) := by
          refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hAs_pos.ne']
        calc ((largeSteps s).card : ℝ)
            = ((largeSteps s).card : ℝ) * (Real.sqrt (A s / lam_s) * Real.sqrt (lam_s / A s)) := by
              rw [hlhs, mul_one]
          _ = ((largeSteps s).card : ℝ) * Real.sqrt (A s / lam_s) * Real.sqrt (lam_s / A s) := by
              ring
          _ ≤ A s * Real.sqrt (lam_s / A s) := hmul
          _ = Real.sqrt (lam_s * A s) := hrhs
      exact hL_sqrt.trans (rpow_lam_eff_mul_A_sqrt hc hβ hD₀ hAs_pos)
    have hS_double : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ < s₂ → 2 * A s₁ < A s₂ := by
      intro s₁ hs₁ s₂ hs₂ hlt
      have h1 := hS_in_I s₁ hs₁
      have h2 := hS_in_I s₂ hs₂
      have hlt' : anchor s₁ < anchor s₂ := by rwa [h1.2.2, h2.2.2]
      have hdoub := aineEpochAnchor_strict_double hD₀ hβ hL hc horacle x₀ h1.1 hlt hlt'
      dsimp only [anchor] at h1 h2
      rwa [h1.2.2, h2.2.2] at hdoub
    have hS_top : ∀ s ∈ S, A s ≤ A_t := fun s hs ↦ hA_mono (hS_in_I s hs).2.1.le
    have hS_prod := aine_filter_double_prod hS_double hS_top
    have hlarge_sum : ∑ s ∈ S, ((largeSteps s).card : ℝ) ≤
        4 * Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
          6 * Real.sqrt c * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
      let idx : ℕ → ℕ := fun s ↦ (S.filter (fun s' ↦ s < s')).card
      have h1 : ∑ s ∈ S, ((largeSteps s).card : ℝ) ≤
          ∑ s ∈ S, (Real.sqrt (2 * c) * Real.sqrt (β * A s) +
            Real.sqrt c * (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7)) :=
        Finset.sum_le_sum hlarge_each
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have hsum_X : ∑ s ∈ S, Real.sqrt (β * A s) ≤ 4 * Real.sqrt (β * A_t) := by
        have h_term : ∀ s ∈ S, Real.sqrt (β * A s) ≤
            Real.sqrt (β * A_t) * (1 / Real.sqrt 2 : ℝ) ^ idx s := by
          intro s hs
          have hps := hS_prod s hs
          have hpow : A s ≤ A_t * (1 / 2 : ℝ) ^ idx s := by
            have : (2 : ℝ) ^ idx s ≠ 0 := by positivity
            calc A s = (2 ^ idx s * A s) * (1 / 2 : ℝ) ^ idx s := by
                  rw [one_div, inv_pow]; field_simp
              _ ≤ A_t * (1 / 2 : ℝ) ^ idx s := mul_le_mul_of_nonneg_right hps (by positivity)
          have hsqrt_pow : Real.sqrt ((1 / 2 : ℝ) ^ idx s) = (1 / Real.sqrt 2 : ℝ) ^ idx s := by
            have h12 : (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
              rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
            rw [h12, ← pow_mul, mul_comm 2 (idx s), pow_mul, Real.sqrt_sq (by positivity)]
          calc Real.sqrt (β * A s) ≤ Real.sqrt ((β * A_t) * (1 / 2 : ℝ) ^ idx s) := by
                refine Real.sqrt_le_sqrt ?_
                calc β * A s ≤ β * (A_t * (1 / 2 : ℝ) ^ idx s) :=
                      mul_le_mul_of_nonneg_left hpow hβ
                  _ = (β * A_t) * (1 / 2 : ℝ) ^ idx s := by ring
            _ = Real.sqrt (β * A_t) * (1 / Real.sqrt 2 : ℝ) ^ idx s := by
                rw [Real.sqrt_mul (by positivity), hsqrt_pow]
        have h_geom : ∑ s ∈ S, (1 / Real.sqrt 2 : ℝ) ^ idx s ≤ 4 := by
          have h12 : (1 / Real.sqrt 2 : ℝ) < 1 := by
            rw [one_div, inv_lt_one_iff₀]
            right
            rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hinj : ∑ s ∈ S, (1 / Real.sqrt 2 : ℝ) ^ idx s =
              ∑ k ∈ S.image idx, (1 / Real.sqrt 2 : ℝ) ^ k :=
            (Finset.sum_image (fun s₁ hs₁ s₂ hs₂ ↦ aine_filter_injOn hs₁ hs₂)).symm
          have hsub : S.image idx ⊆ Finset.range S.card := by
            intro k hk
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
            exact Finset.mem_range.mpr (aine_filter_card_lt hs)
          calc ∑ s ∈ S, (1 / Real.sqrt 2 : ℝ) ^ idx s
              = ∑ k ∈ S.image idx, (1 / Real.sqrt 2 : ℝ) ^ k := hinj
            _ ≤ ∑ k ∈ Finset.range S.card, (1 / Real.sqrt 2 : ℝ) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ ≤ (1 - (1 / Real.sqrt 2 : ℝ))⁻¹ := geom_sum_le_inv_one_sub (by positivity) h12
            _ ≤ 4 := one_sub_inv_sqrt_two_inv_le
        calc ∑ s ∈ S, Real.sqrt (β * A s)
            ≤ ∑ s ∈ S, Real.sqrt (β * A_t) * (1 / Real.sqrt 2 : ℝ) ^ idx s :=
              Finset.sum_le_sum h_term
          _ = Real.sqrt (β * A_t) * ∑ s ∈ S, (1 / Real.sqrt 2 : ℝ) ^ idx s :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Real.sqrt (β * A_t) * 4 := mul_le_mul_of_nonneg_left h_geom (Real.sqrt_nonneg _)
          _ = 4 * Real.sqrt (β * A_t) := by ring
      have hsum_Y : ∑ s ∈ S, (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7) ≤
          6 * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
        have h_term : ∀ s ∈ S, (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7) ≤
            (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) * ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s := by
          intro s hs
          have hps := hS_prod s hs
          have hAs_nn : 0 ≤ A s := (hA_ge1 (hS_in_I s hs).1).le
          have hpow : A s ≤ A_t * (2 : ℝ) ^ (-(idx s : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
            calc A s = (2 ^ idx s * A s) * ((2 : ℝ) ^ idx s)⁻¹ := by
                  have : (2 : ℝ) ^ idx s ≠ 0 := by positivity
                  field_simp
              _ ≤ A_t * ((2 : ℝ) ^ idx s)⁻¹ := mul_le_mul_of_nonneg_right hps (by positivity)
          have hsq_pow : (A s) ^ 2 ≤ A_t ^ 2 * ((2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ))) := by
            have h1 := sq_le_sq₀ hAs_nn (by positivity) |>.mpr hpow
            have h2 : ((2 : ℝ) ^ (-(idx s : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
            calc (A s) ^ 2 ≤ (A_t * (2 : ℝ) ^ (-(idx s : ℝ))) ^ 2 := h1
              _ = A_t ^ 2 * ((2 : ℝ) ^ (-(idx s : ℝ))) ^ 2 := by ring
              _ = A_t ^ 2 * (2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ)) := by rw [h2]
          have h7_pow : ((2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ))) ^ ((1 : ℝ) / 7) =
              ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s := by
            rw [← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 : ℝ) / 7)) (idx s),
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          calc (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7)
              ≤ ((D₀ * L ^ 2 * A_t ^ 2) * (2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ))) ^ ((1 : ℝ) / 7) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                calc D₀ * L ^ 2 * (A s) ^ 2
                    ≤ D₀ * L ^ 2 * (A_t ^ 2 * (2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ))) := by gcongr
                  _ = (D₀ * L ^ 2 * A_t ^ 2) * (2 : ℝ) ^ (-(2 : ℝ) * (idx s : ℝ)) := by ring
            _ = (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) *
                  ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s := by
                rw [Real.mul_rpow (by positivity) (by positivity), h7_pow]
        have h_geom : ∑ s ∈ S, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s ≤ 6 := by
          have hinj : ∑ s ∈ S, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s =
              ∑ k ∈ S.image idx, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ k :=
            (Finset.sum_image (fun s₁ hs₁ s₂ hs₂ ↦ aine_filter_injOn hs₁ hs₂)).symm
          have hsub : S.image idx ⊆ Finset.range S.card := by
            intro k hk
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
            exact Finset.mem_range.mpr (aine_filter_card_lt hs)
          have hr1 : (2 : ℝ) ^ (-(2 : ℝ) / 7) < 1 := by
            linarith [rpow_neg_two_sevenths_lt]
          calc ∑ s ∈ S, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s
              = ∑ k ∈ S.image idx, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ k := hinj
            _ ≤ ∑ k ∈ Finset.range S.card, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ) / 7))⁻¹ := geom_sum_le_inv_one_sub (by positivity) hr1
            _ ≤ 6 := one_sub_two_neg_two_sevenths_inv_le
        calc ∑ s ∈ S, (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7)
            ≤ ∑ s ∈ S, (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) *
                ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s := Finset.sum_le_sum h_term
          _ = (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) *
                ∑ s ∈ S, ((2 : ℝ) ^ (-(2 : ℝ) / 7)) ^ idx s := (Finset.mul_sum _ _ _).symm
          _ ≤ (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) * 6 :=
              mul_le_mul_of_nonneg_left h_geom (Real.rpow_nonneg (by positivity) _)
          _ = 6 * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by ring
      calc ∑ s ∈ S, ((largeSteps s).card : ℝ)
          ≤ Real.sqrt (2 * c) * ∑ s ∈ S, Real.sqrt (β * A s) +
              Real.sqrt c * ∑ s ∈ S, (D₀ * L ^ 2 * (A s) ^ 2) ^ ((1 : ℝ) / 7) := h1
        _ ≤ Real.sqrt (2 * c) * (4 * Real.sqrt (β * A_t)) +
              Real.sqrt c * (6 * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) := by gcongr
        _ = 4 * Real.sqrt (2 * c) * Real.sqrt (β * A_t) +
              6 * Real.sqrt c * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by ring
    have hF'_sum : ∑ s ∈ S, ((Fib' s).card : ℝ) =
        ∑ s ∈ S, ((largeSteps s).card : ℝ) + ∑ s ∈ S, ((smallInFiber s).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact_mod_cast hF'_split s
    have hS_last_le : (S_last.card : ℝ) ≤ 1 := by exact_mod_cast hS_last_card
    have h12_17 : 12 * Real.sqrt (2 * c) ≤ 17 * Real.sqrt c := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsq : 12 * Real.sqrt 2 ≤ 17 := by
        have : (12 * Real.sqrt 2) ^ 2 ≤ 17 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp this
      calc 12 * (Real.sqrt 2 * Real.sqrt c) = (12 * Real.sqrt 2) * Real.sqrt c := by ring
        _ ≤ 17 * Real.sqrt c := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg c)
    have h16_6 : 2 * (8 / (3 * c)) ≤ 6 / c := by
      have : (0 : ℝ) ≤ 2 / (3 * c) := by positivity
      linarith [show 2 * (8 / (3 * c)) + 2 / (3 * c) = 6 / c by field_simp [hc.ne']; ring]
    set X := Real.sqrt (β * A_t)
    set Y := (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)
    have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
    have hY_nn : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
    have hsum_F_le : ∑ s ∈ S, ((Fib s).card : ℝ) ≤
        11 * Real.sqrt (2 * c) * X + (6 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) * Y := by
      calc ∑ s ∈ S, ((Fib s).card : ℝ)
          ≤ (S_last.card : ℝ) + (S_single.card : ℝ) +
              2 * (∑ s ∈ S, ((largeSteps s).card : ℝ) + ∑ s ∈ S, ((smallInFiber s).card : ℝ)) := by
            rw [← hF'_sum]; exact hS_decomp
        _ ≤ 1 + (2 * Real.sqrt (2 * c) * X + 4 * c ^ ((2 : ℝ) / 7) * Y) +
              2 * ((4 * Real.sqrt (2 * c) * X + 6 * Real.sqrt c * Y) + (8 / (3 * c)) * Y) := by
            gcongr
        _ ≤ (Real.sqrt (2 * c) * X + 2 * c ^ ((2 : ℝ) / 7) * Y) +
              (2 * Real.sqrt (2 * c) * X + 4 * c ^ ((2 : ℝ) / 7) * Y) +
              (8 * Real.sqrt (2 * c) * X + 12 * Real.sqrt c * Y + (2 * (8 / (3 * c))) * Y) := by
            have h1 : (1 : ℝ) ≤ Real.sqrt (2 * c) * X + 2 * c ^ ((2 : ℝ) / 7) * Y := h_one_At
            linarith
        _ ≤ 11 * Real.sqrt (2 * c) * X +
              (6 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) * Y := by
            have h_Y16 : 2 * (8 / (3 * c)) * Y ≤ (6 / c) * Y :=
              mul_le_mul_of_nonneg_right h16_6 hY_nn
            linarith
    calc (t : ℝ) = 1 + ∑ s ∈ S, ((Fib s).card : ℝ) := hF_card
      _ ≤ (Real.sqrt (2 * c) * X + 2 * c ^ ((2 : ℝ) / 7) * Y) +
            (11 * Real.sqrt (2 * c) * X +
              (6 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) * Y) :=
          add_le_add h_one_At hsum_F_le
      _ = 12 * Real.sqrt (2 * c) * X +
            (8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) * Y := by ring
      _ ≤ (17 * Real.sqrt c) * X +
            (8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c) * Y := by gcongr

/-- **Chen–Liu–Luo–Lui–Zhang AINE suboptimality convergence bound**: under convexity and global
differentiability of `F`, a global minimizer `xStar` with `‖x₀ - xStar‖ ^ 2 / 2 ≤ D₀` (`0 < D₀`),
`0 ≤ β`, `0 ≤ L`, `0 < c`, and a valid $\beta$-inexact Monteiro–Svaiter oracle, every horizon
`t ≥ 1` satisfies
`F (aineRun ... t).x - F xStar ≤ aineRateConst c * (β * D₀ / t ^ 2 + L * D₀ ^ (3/2) / t ^ (7/2))`.
-/
theorem aine_subopt_le {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ} {x₀ xStar : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F)
    (hmin : PaperLib.Optimization.IsGlobalMinimizer F xStar)
    (hD₀ : 0 < D₀) (hx₀ : ‖x₀ - xStar‖ ^ 2 / 2 ≤ D₀)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    {t : ℕ} (ht : 1 ≤ t) :
    F (aineRun F oracle D₀ β L c x₀ t).x - F xStar ≤
      aineRateConst c *
        (β * D₀ / (t : ℝ) ^ 2 + L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := by
  set A_t := (aineRun F oracle D₀ β L c x₀ t).A
  have hA_t_pos : 0 < A_t := (aineRun_state_invariants hD₀ hβ hL hc horacle x₀ t).2.1 ht
  have htel := aine_lyapunov_telescope_subset (F := F) (oracle := oracle)
    (D₀ := D₀) (β := β) (L := L) (c := c) (x₀ := x₀) (xStar := xStar)
    hF hdF hD₀ (by linarith) hβ hL hc horacle t
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range t,
      (let s := aineRun F oracle D₀ β L c x₀ j
       let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
       let A' := aineAPrime lam' s.A
       let z := aineQuery s lam'
       let (y, lam) := oracle z
       (3 / 8) * A' * min lam lam' * ‖y - z‖ ^ 2) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj_inv := aineRun_state_invariants hD₀ hβ hL hc horacle x₀ j
    let s := aineRun F oracle D₀ β L c x₀ j
    let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
    let z := aineQuery s lam'
    have hA' : 0 ≤ aineAPrime lam' s.A := (aineAPrime_pos hj_inv.2.2.1 hj_inv.1).le
    have hmin_lam : 0 ≤ min (oracle z).2 lam' :=
      le_min (horacle z).lam_pos.le hj_inv.2.2.1.le
    change 0 ≤ (3 / 8 : ℝ) * aineAPrime lam' s.A * min (oracle z).2 lam' *
      ‖(oracle z).1 - z‖ ^ 2
    positivity
  have hpot_le : ainePot F xStar (aineRun F oracle D₀ β L c x₀ t) ≤ D₀ := by linarith
  rw [ainePot_def] at hpot_le
  have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖(aineRun F oracle D₀ β L c x₀ t).v - xStar‖ ^ 2 := by positivity
  have hF_le : F (aineRun F oracle D₀ β L c x₀ t).x - F xStar ≤ D₀ / A_t :=
    (le_div_iff₀ hA_t_pos).mpr (by rw [mul_comm]; linarith)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hhor := aine_horizon_le hF hdF hmin hD₀ hx₀ hβ hL hc horacle ht
  set M₁ : ℝ := 17 * Real.sqrt c
  set M₂ : ℝ := 8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hC1 : 4 * M₁ ^ 2 ≤ aineRateConst c := by
    rw [aineRateConst_def]; exact le_max_left _ _
  have hC2 : (2 * M₂) ^ ((7 : ℝ) / 2) ≤ aineRateConst c := by
    rw [aineRateConst_def]; exact le_max_right _ _
  have hterm1_nn : 0 ≤ β * D₀ / (t : ℝ) ^ 2 := by positivity
  have hterm2_nn : 0 ≤ L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2) := by positivity
  by_cases hbranch : (t : ℝ) / 2 ≤ M₁ * Real.sqrt (β * A_t)
  · have hsq : (t : ℝ) ^ 2 / 4 ≤ M₁ ^ 2 * (β * A_t) := by
      have h1 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hbranch
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    have hA_lb : (t : ℝ) ^ 2 / (4 * M₁ ^ 2) ≤ β * A_t :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hD_le : D₀ / A_t ≤ 4 * M₁ ^ 2 * (β * D₀ / (t : ℝ) ^ 2) := by
      rw [div_le_iff₀ hA_t_pos]
      have hmul := mul_le_mul_of_nonneg_left hA_lb hD₀.le
      calc D₀ = (4 * M₁ ^ 2 * D₀ / (t : ℝ) ^ 2) * ((t : ℝ) ^ 2 / (4 * M₁ ^ 2)) := by
            field_simp [ht_pos.ne', hM₁_pos.ne']
        _ ≤ (4 * M₁ ^ 2 * D₀ / (t : ℝ) ^ 2) * (β * A_t) := by gcongr
        _ = 4 * M₁ ^ 2 * (β * D₀ / (t : ℝ) ^ 2) * A_t := by ring
    calc F (aineRun F oracle D₀ β L c x₀ t).x - F xStar
        ≤ D₀ / A_t := hF_le
      _ ≤ 4 * M₁ ^ 2 * (β * D₀ / (t : ℝ) ^ 2) := hD_le
      _ ≤ aineRateConst c * (β * D₀ / (t : ℝ) ^ 2) := by gcongr
      _ ≤ aineRateConst c *
            (β * D₀ / (t : ℝ) ^ 2 + L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hterm2_nn) (aineRateConst_pos hc).le
  · have hbranch2 : (t : ℝ) / 2 ≤ M₂ * (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by linarith
    have hdiv2 : (t : ℝ) / (2 * M₂) ≤ (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hpow7 : ((t : ℝ) / (2 * M₂)) ^ ((7 : ℝ) / 2) ≤
        ((D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 7)) ^ ((7 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hdiv2 (by positivity)
    rw [← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 7) * ((7 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num,
      Real.div_rpow ht_pos.le (by positivity)] at hpow7
    have hL2 : (L ^ 2) ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hL]
    have hA2 : (A_t ^ 2) ^ ((1 : ℝ) / 2) = A_t := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hA_t_pos.le]
    have hrhs_eq : (D₀ * L ^ 2 * A_t ^ 2) ^ ((1 : ℝ) / 2) =
        L * D₀ ^ ((1 : ℝ) / 2) * A_t := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg A_t),
        Real.mul_rpow hD₀.le (sq_nonneg L), hL2, hA2]
      ring
    rw [hrhs_eq] at hpow7
    have hD32 : D₀ * D₀ ^ ((1 : ℝ) / 2) = D₀ ^ ((3 : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one D₀]
      rw [← Real.rpow_add hD₀]
      norm_num
    have hD_le : D₀ / A_t ≤ (2 * M₂) ^ ((7 : ℝ) / 2) *
        (L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := by
      rw [div_le_iff₀ hA_t_pos]
      have hmul := mul_le_mul_of_nonneg_left hpow7 (by positivity :
        0 ≤ (2 * M₂) ^ ((7 : ℝ) / 2) * D₀ / (t : ℝ) ^ ((7 : ℝ) / 2))
      have ht7_pos : (0 : ℝ) < (t : ℝ) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
      have hM7_pos : (0 : ℝ) < (2 * M₂) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      calc D₀ = ((2 * M₂) ^ ((7 : ℝ) / 2) * D₀ / (t : ℝ) ^ ((7 : ℝ) / 2)) *
              ((t : ℝ) ^ ((7 : ℝ) / 2) / (2 * M₂) ^ ((7 : ℝ) / 2)) := by
            field_simp [ht7_pos.ne', hM7_pos.ne']
        _ ≤ ((2 * M₂) ^ ((7 : ℝ) / 2) * D₀ / (t : ℝ) ^ ((7 : ℝ) / 2)) *
              (L * D₀ ^ ((1 : ℝ) / 2) * A_t) := hmul
        _ = (2 * M₂) ^ ((7 : ℝ) / 2) *
              (L * (D₀ * D₀ ^ ((1 : ℝ) / 2)) / (t : ℝ) ^ ((7 : ℝ) / 2)) * A_t := by ring
        _ = (2 * M₂) ^ ((7 : ℝ) / 2) *
              (L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) * A_t := by rw [hD32]
    calc F (aineRun F oracle D₀ β L c x₀ t).x - F xStar
        ≤ D₀ / A_t := hF_le
      _ ≤ (2 * M₂) ^ ((7 : ℝ) / 2) *
            (L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := hD_le
      _ ≤ aineRateConst c * (L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := by gcongr
      _ ≤ aineRateConst c *
            (β * D₀ / (t : ℝ) ^ 2 + L * D₀ ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hterm1_nn) (aineRateConst_pos hc).le

/-- **AINE iteration complexity bound**: under `‖x₀ - xStar‖ ≤ R₀` (`0 < R₀`) and `D₀ = R₀ ^ 2 / 2`,
every horizon `t ≥ 1` satisfying
`√(2 * aineRateConst c * β * R₀ ^ 2 / ε) + (2 * aineRateConst c * L * R₀ ^ 3 / ε) ^ (2 / 7) ≤ t`
achieves `F (aineRun F oracle (R₀ ^ 2 / 2) β L c x₀ t).x - F xStar ≤ ε`. -/
theorem aine_complexity_le {F : E → ℝ} {oracle : E → E × ℝ} {β L c R₀ ε : ℝ} {x₀ xStar : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F)
    (hmin : PaperLib.Optimization.IsGlobalMinimizer F xStar)
    (hR₀ : 0 < R₀) (hx₀ : ‖x₀ - xStar‖ ≤ R₀) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (hε : 0 < ε)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    {t : ℕ} (ht1 : 1 ≤ t)
    (ht : Real.sqrt (2 * aineRateConst c * β * R₀ ^ 2 / ε) +
        (2 * aineRateConst c * L * R₀ ^ 3 / ε) ^ ((2 : ℝ) / 7) ≤ (t : ℝ)) :
    F (aineRun F oracle (R₀ ^ 2 / 2) β L c x₀ t).x - F xStar ≤ ε := by
  have hD₀_pos : 0 < R₀ ^ 2 / 2 := by positivity
  have hx₀' : ‖x₀ - xStar‖ ^ 2 / 2 ≤ R₀ ^ 2 / 2 := by
    have hsq := sq_le_sq₀ (norm_nonneg _) hR₀.le |>.mpr hx₀
    linarith
  have hsub := aine_subopt_le hF hdF hmin hD₀_pos hx₀' hβ hL hc horacle ht1
  have hC_pos : 0 < aineRateConst c := aineRateConst_pos hc
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hsqrt_le : Real.sqrt (2 * aineRateConst c * β * R₀ ^ 2 / ε) ≤ (t : ℝ) :=
    le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)) ht
  have hpow_le : (2 * aineRateConst c * L * R₀ ^ 3 / ε) ^ ((2 : ℝ) / 7) ≤ (t : ℝ) :=
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) ht
  have hterm1 : aineRateConst c * (β * (R₀ ^ 2 / 2) / (t : ℝ) ^ 2) ≤ ε / 2 := by
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg _) ht_pos.le |>.mpr hsqrt_le
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hmul : 2 * aineRateConst c * β * R₀ ^ 2 ≤ (t : ℝ) ^ 2 * ε :=
      (div_le_iff₀ hε).mp hsq
    have hid : aineRateConst c * (β * (R₀ ^ 2 / 2)) = (2 * aineRateConst c * β * R₀ ^ 2) / 4 := by
      ring
    have heq_rhs : (ε / 2) * (t : ℝ) ^ 2 = ((t : ℝ) ^ 2 * ε) / 2 := by ring
    have hnn : 0 ≤ 2 * aineRateConst c * β * R₀ ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ (by positivity), hid, heq_rhs]
    linarith
  have hD32 : (R₀ ^ 2 / 2) ^ ((3 : ℝ) / 2) ≤ R₀ ^ 3 := by
    have hle : R₀ ^ 2 / 2 ≤ R₀ ^ 2 := by linarith [sq_nonneg R₀]
    calc (R₀ ^ 2 / 2) ^ ((3 : ℝ) / 2) ≤ (R₀ ^ 2) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = R₀ ^ 3 := by
          rw [← Real.rpow_natCast R₀ 2, ← Real.rpow_mul hR₀.le]
          norm_num
  have hterm2 : aineRateConst c * (L * (R₀ ^ 2 / 2) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) ≤
      ε / 2 := by
    have hpow := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 7 / 2)
    rw [← Real.rpow_mul (by positivity), show ((2 : ℝ) / 7) * ((7 : ℝ) / 2) = 1 by norm_num,
      Real.rpow_one] at hpow
    have hmul : 2 * aineRateConst c * L * R₀ ^ 3 ≤ (t : ℝ) ^ ((7 : ℝ) / 2) * ε :=
      (div_le_iff₀ hε).mp hpow
    have ht7_pos : 0 < (t : ℝ) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
    have hle1 : aineRateConst c * (L * (R₀ ^ 2 / 2) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) ≤
        aineRateConst c * (L * R₀ ^ 3 / (t : ℝ) ^ ((7 : ℝ) / 2)) := by gcongr
    have hle2 : aineRateConst c * (L * R₀ ^ 3 / (t : ℝ) ^ ((7 : ℝ) / 2)) ≤ ε / 2 := by
      have hid2 : aineRateConst c * (L * R₀ ^ 3) = (2 * aineRateConst c * L * R₀ ^ 3) / 2 := by
        ring
      have heq_rhs2 : (ε / 2) * (t : ℝ) ^ ((7 : ℝ) / 2) = ((t : ℝ) ^ ((7 : ℝ) / 2) * ε) / 2 := by
        ring
      rw [mul_div_assoc', div_le_iff₀ ht7_pos, hid2, heq_rhs2]
      linarith
    exact hle1.trans hle2
  calc F (aineRun F oracle (R₀ ^ 2 / 2) β L c x₀ t).x - F xStar
      ≤ aineRateConst c * (β * (R₀ ^ 2 / 2) / (t : ℝ) ^ 2 +
          L * (R₀ ^ 2 / 2) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := hsub
    _ = aineRateConst c * (β * (R₀ ^ 2 / 2) / (t : ℝ) ^ 2) +
          aineRateConst c * (L * (R₀ ^ 2 / 2) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := by ring

/-- Existential form of `Optimization.aine_complexity_le` with explicit ceiling bound. -/
theorem exists_aine_complexity_le {F : E → ℝ} {oracle : E → E × ℝ} {β L c R₀ ε : ℝ}
    {x₀ xStar : E} (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F)
    (hmin : PaperLib.Optimization.IsGlobalMinimizer F xStar) (hR₀ : 0 < R₀)
    (hx₀ : ‖x₀ - xStar‖ ≤ R₀)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c) (hε : 0 < ε)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam) :
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ 1 + Real.sqrt (2 * aineRateConst c * β * R₀ ^ 2 / ε) +
        (2 * aineRateConst c * L * R₀ ^ 3 / ε) ^ ((2 : ℝ) / 7) ∧
      F (aineRun F oracle (R₀ ^ 2 / 2) β L c x₀ t).x - F xStar ≤ ε := by
  set B : ℝ := Real.sqrt (2 * aineRateConst c * β * R₀ ^ 2 / ε) +
    (2 * aineRateConst c * L * R₀ ^ 3 / ε) ^ ((2 : ℝ) / 7)
  have hC_pos : 0 < aineRateConst c := aineRateConst_pos hc
  have hB_nn : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨max 1 ⌈B⌉₊, le_max_left _ _, ?_, ?_⟩
  · by_cases hB1 : ⌈B⌉₊ ≤ 1
    · rw [max_eq_left hB1]
      push_cast; linarith
    · have h1B : 1 ≤ ⌈B⌉₊ := by omega
      rw [max_eq_right h1B]
      have hceil := Nat.ceil_lt_add_one hB_nn
      linarith
  · exact aine_complexity_le hF hdF hmin hR₀ hx₀ hβ hL hc hε horacle (le_max_left _ _)
      ((Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊))

end AineConvergenceProof

end Optimization
