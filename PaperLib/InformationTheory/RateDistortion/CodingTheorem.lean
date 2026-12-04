/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.RateDistortion.Achievability
public import PaperLib.InformationTheory.RateDistortion.IndirectReduction

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Direct and Indirect Rate-Distortion Coding Theorems and Strong Converse

Gibbs-duality strong converse, sub-minimum-distortion infeasibility converse, and exact
operational-to-variational characterizations for both direct (noiseless) and indirect
(remote/noisy) lossy source coding under average-distortion and excess-distortion constraints,
proved from first principles under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `InformationTheory.one_sub_directExcessProb_le_strong_converse`: non-asymptotic Gibbs-duality
  strong converse for direct excess-distortion coding.
- `InformationTheory.rdDual_sub_mul_directAvgDistortion_le_rate`: non-asymptotic Gibbs-duality
  converse for direct average-distortion coding.
- `InformationTheory.rateDistortion_le_of_isDirectExcessAchievable`,
  `InformationTheory.rateDistortion_le_of_isDirectAvgAchievable`: asymptotic direct converses.
- `InformationTheory.minExpectedDistortion_le_directAvgDistortion`,
  `InformationTheory.not_isDirectAvgAchievable_of_lt_minExpectedDistortion`,
  `InformationTheory.not_isDirectExcessAchievable_of_lt_minExpectedDistortion`: sub-minimum
  distortion lower bound and infeasibility.
- `InformationTheory.opDirectExcessRDF_eq_rateDistortion`,
  `InformationTheory.opDirectRDF_eq_rateDistortion`,
  `InformationTheory.opDirectExcessRDF_eq_top_of_lt_minExpectedDistortion`,
  `InformationTheory.opDirectRDF_eq_top_of_lt_minExpectedDistortion`,
  `InformationTheory.opDirectRDF_eq_opDirectExcessRDF`: exact single-letter characterizations of
  direct operational rate-distortion functions.
- `InformationTheory.opIndirectExcessRDF_eq_rateDistortion`,
  `InformationTheory.opIndirectRDF_eq_rateDistortion`,
  `InformationTheory.opIndirectExcessRDF_eq_top_of_lt_minExpectedDistortion`,
  `InformationTheory.opIndirectRDF_eq_top_of_lt_minExpectedDistortion`,
  `InformationTheory.opIndirectRDF_eq_opIndirectExcessRDF`: exact single-letter characterizations
  of indirect (remote) operational rate-distortion functions via Dobrushin–Tsybakov reduction.

## References

- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
- V. Kostina and S. Verdú, *Fixed-Length Lossy Compression in the Finite Blocklength Regime*,
  IEEE Trans. Inform. Theory 58 (2012), 3309–3338, doi:10.1109/tit.2012.2186786.

## Tags

rate-distortion theory, coding theorem, strong converse, indirect source coding, Gibbs duality
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set

namespace InformationTheory

/-! ### Gibbs-duality strong converse and sub-`D_min` infeasibility -/

section StrongConverseAndInfeasibility

variable {Z Y : Type*} [Fintype Z] [Fintype Y]

private lemma sum_pi_eval_mul_ct {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ)
    (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  classical
  have hterm : ∀ w : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i) =
        ∏ j : Fin n, if j = i then (μ (w j)).toReal * g (w j) else (μ (w j)).toReal := by
    intro w
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase :
        ∏ j ∈ Finset.univ.erase i,
            (if j = i then (μ (w j)).toReal * g (w j) else (μ (w j)).toReal) =
          ∏ j ∈ Finset.univ.erase i, (μ (w j)).toReal :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [herase]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (j : Fin n) (a : α) ↦
    if j = i then (μ a).toReal * g a else (μ a).toReal]
  have hfactor : ∀ j : Fin n,
      (∑ a : α, if j = i then (μ a).toReal * g a else (μ a).toReal) =
        if j = i then ∑ a : α, (μ a).toReal * g a else 1 := fun j ↦ by
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, μ.sum_toReal_eq_one]
  simp_rw [hfactor]
  simp

private lemma exists_abs_distortion_le_ct {A B : Type*} [Finite A] [Finite B] (d : A → B → ℝ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ a b, |d a b| ≤ Δ := by
  cases nonempty_fintype A
  cases nonempty_fintype B
  refine ⟨∑ ab : A × B, |d ab.1 ab.2|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun a b ↦ ?_⟩
  exact Finset.single_le_sum (f := fun ab : A × B ↦ |d ab.1 ab.2|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (a, b))

private lemma sum_prod_kkt_le_one (n : ℕ) (q : PMF Z) (d : Z → Y → ℝ) (β : ℝ) (qopt : PMF Y)
    (hkkt : ∀ y : Y, ∑ z : Z, (q z).toReal * Real.exp (-β * d z y) / baPartitionFn d β qopt z ≤ 1)
    (y : Fin n → Y) :
    (∑ z : Fin n → Z,
        (iidProdLaw n q z).toReal *
          Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z y) /
          ∏ i : Fin n, baPartitionFn d β qopt (z i)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [separableBlockDistortion_zero]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ z : Fin n → Z,
      (iidProdLaw n q z).toReal *
          Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z y) /
          ∏ i : Fin n, baPartitionFn d β qopt (z i) =
        ∏ i : Fin n,
          ((q (z i)).toReal * Real.exp (-β * d (z i) (y i)) / baPartitionFn d β qopt (z i)) :=
    fun z ↦ by
      have hexp_eq : -(n : ℝ) * β * separableBlockDistortion n d z y =
          ∑ i : Fin n, (-β * d (z i) (y i)) := by
        rw [separableBlockDistortion_def]
        have h1 : -(n : ℝ) * β * ((∑ i : Fin n, d (z i) (y i)) / (n : ℝ)) =
            (-β) * ∑ i : Fin n, d (z i) (y i) := by
          field_simp [hn_ne]
        rw [h1, Finset.mul_sum]
      rw [toReal_iidProdLaw_apply, hexp_eq, Real.exp_sum, ← Finset.prod_mul_distrib,
        Finset.prod_div_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (i : Fin n) (a : Z) ↦
    (q a).toReal * Real.exp (-β * d a (y i)) / baPartitionFn d β qopt a]
  exact Finset.prod_le_one₀
    (fun i _ ↦ Finset.sum_nonneg fun a _ ↦
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
        (baPartitionFn_pos d β qopt a).le)
    (fun i _ ↦ hkkt (y i))

private lemma sum_code_kkt_le_card {n M : ℕ} (q : PMF Z) (d : Z → Y → ℝ) (β : ℝ) {qopt : PMF Y}
    (hkkt : ∀ y : Y, ∑ z : Z, (q z).toReal * Real.exp (-β * d z y) / baPartitionFn d β qopt z ≤ 1)
    (C : LossySourceCode Z Y n M) :
    (∑ z : Fin n → Z,
        (iidProdLaw n q z).toReal *
          Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) /
          ∏ i : Fin n, baPartitionFn d β qopt (z i)) ≤ (M : ℝ) := by
  classical
  let term : (Fin n → Z) → ℝ := fun z ↦
    (iidProdLaw n q z).toReal *
      Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) /
      ∏ i : Fin n, baPartitionFn d β qopt (z i)
  have hpart : (∑ z : Fin n → Z, term z) =
      ∑ m : Fin M, ∑ z : Fin n → Z, if C.encoder z = m then term z else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp
  rw [show (∑ z : Fin n → Z, _) = ∑ z : Fin n → Z, term z from rfl, hpart]
  calc ∑ m : Fin M, ∑ z : Fin n → Z, (if C.encoder z = m then term z else 0)
      ≤ ∑ m : Fin M,
          ∑ z : Fin n → Z,
            (iidProdLaw n q z).toReal *
              Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.decoder m)) /
              ∏ i : Fin n, baPartitionFn d β qopt (z i) := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs with hm
        · dsimp [term]
          rw [LossySourceCode.reconstruct_def, hm]
        · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
            (Finset.prod_nonneg fun i _ ↦ (baPartitionFn_pos d β qopt (z i)).le)
    _ ≤ ∑ _m : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ sum_prod_kkt_le_one n q d β qopt hkkt (C.decoder m)
    _ = (M : ℝ) := by simp

private lemma exists_pos_lt_rateDistortion_add [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ)
    {R D : ℝ} (hD : minExpectedDistortion q d ≤ D) (hlt : R < rateDistortion q d D) :
    ∃ γ : ℝ, 0 < γ ∧ R < rateDistortion q d (D + γ) := by
  have hfeas : (rdFeasibleChannels q d D).Nonempty :=
    (rdFeasibleChannels_nonempty_iff q d D).mpr hD
  have hcont := continuousWithinAt_Ici_rateDistortion q d hfeas
  have hev_nhds := hcont.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_nhds
  obtain ⟨ε, hε, hball⟩ := hev_nhds
  refine ⟨ε / 2, half_pos hε, hball ?_ (le_add_of_nonneg_right (half_pos hε).le)⟩
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private lemma eventually_le_of_limsup_coe_le {f : ℕ → ℝ} {a b : ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (f n : EReal)) atTop ≤ (a : EReal)) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, f n ≤ b :=
  (eventually_lt_of_limsup_lt (hlim.trans_lt (EReal.coe_lt_coe_iff.mpr hab))).mono
    fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le

/-- **Non-asymptotic Gibbs-duality strong converse for direct lossy source coding**: whenever
`minExpectedDistortion q d < D'` and `R < rateDistortion q d D'`, with
`δ := (rateDistortion q d D' - R) / 3 > 0`, there exists a code-independent variance constant
`K ≥ 0` such that every `(n, M)` code with `1 ≤ n`, `1 ≤ M`, and `log M / n ≤ R + δ` satisfies
`1 - directExcessProb q d^n D' C ≤ K / n + exp(-n * δ)`. -/
theorem one_sub_directExcessProb_le_strong_converse [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ)
    {D' R : ℝ} (hD' : minExpectedDistortion q d < D') (hR : R < rateDistortion q d D') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n M : ℕ}, 1 ≤ n → 1 ≤ M →
      Real.log (M : ℝ) / (n : ℝ) ≤ R + (rateDistortion q d D' - R) / 3 →
      ∀ C : LossySourceCode Z Y n M,
        1 - directExcessProb q (separableBlockDistortion n d) D' C ≤
          K / (n : ℝ) + Real.exp (-(n : ℝ) * ((rateDistortion q d D' - R) / 3)) := by
  classical
  obtain ⟨β, qopt, hβ0, hkkt, hdual⟩ := exists_pmf_rdDual_sub_mul_eq_rateDistortion q d hD'
  let δ : ℝ := (rateDistortion q d D' - R) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let h : Z → ℝ := fun a ↦ -Real.log (baPartitionFn d β qopt a)
  have hh_mean : ∑ a : Z, (q a).toReal * h a = rdDual q d β qopt := by
    dsimp [h]
    rw [rdDual_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  let g : Z → ℝ := fun a ↦ h a - rdDual q d β qopt
  have hg_mean : ∑ a : Z, (q a).toReal * g a = 0 := by
    dsimp [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hh_mean, ← Finset.sum_mul, q.sum_toReal_eq_one,
      one_mul, sub_self]
  let V : ℝ := ∑ a : Z, (q a).toReal * (g a) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  let K : ℝ := V / δ ^ 2
  refine ⟨K, div_nonneg hV_nn (sq_pos_of_pos hδ_pos).le, ?_⟩
  intro n M hn hM hrate C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  -- Express the non-excess probability as a sum over `d^n(z, C.reconstruct z) ≤ D'`.
  have hnon_excess :
      1 - directExcessProb q (separableBlockDistortion n d) D' C =
        ∑ z : Fin n → Z,
          if separableBlockDistortion n d z (C.reconstruct z) ≤ D' then
            (iidProdLaw n q z).toReal else 0 := by
    have hsplit :
        (∑ z : Fin n → Z,
            if D' < separableBlockDistortion n d z (C.reconstruct z) then
              (iidProdLaw n q z).toReal else 0) +
          (∑ z : Fin n → Z,
            if separableBlockDistortion n d z (C.reconstruct z) ≤ D' then
              (iidProdLaw n q z).toReal else 0) =
          ∑ z : Fin n → Z, (iidProdLaw n q z).toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hgt : D' < separableBlockDistortion n d z (C.reconstruct z)
      · simp [hgt, not_le.mpr hgt]
      · simp [hgt, not_lt.mp hgt]
    rw [(iidProdLaw n q).sum_toReal_eq_one, ← directExcessProb_def] at hsplit
    linarith
  -- Step 1: Bound the KKT weighted sum over all `z : Fin n → Z` by `M`.
  have hkkt_code := sum_code_kkt_le_card q d β hkkt C
  -- Step 2: Chebyshev bound on `∑ i, h (z i) < n * (rdDual - δ)`.
  have hcheb :
      (∑ z : Fin n → Z,
          if ∑ i : Fin n, h (z i) < (n : ℝ) * (rdDual q d β qopt - δ) then
            (iidProdLaw n q z).toReal else 0) ≤ K / (n : ℝ) := by
    have hvar :
        (∑ z : Fin n → Z, (iidProdLaw n q z).toReal * (∑ i : Fin n, g (z i)) ^ 2) =
          (n : ℝ) * V :=
      sum_pi_centered_sq n q hg_mean
    have hpt : ∀ z : Fin n → Z,
        (if ∑ i : Fin n, h (z i) < (n : ℝ) * (rdDual q d β qopt - δ) then
            (iidProdLaw n q z).toReal else 0) ≤
          (iidProdLaw n q z).toReal * (∑ i : Fin n, g (z i)) ^ 2 / ((n : ℝ) * δ) ^ 2 :=
      fun z ↦ by
        have hqz_nn : 0 ≤ (iidProdLaw n q z).toReal := ENNReal.toReal_nonneg
        have hnδ2_pos : 0 < ((n : ℝ) * δ) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hδ_pos)
        split_ifs with hlt
        · rw [le_div_iff₀ hnδ2_pos]
          have hsum_g : ∑ i : Fin n, g (z i) =
              (∑ i : Fin n, h (z i)) - (n : ℝ) * rdDual q d β qopt := by
            dsimp [g]
            rw [Finset.sum_sub_distrib]
            simp
          have hneg : (n : ℝ) * δ ≤ -(∑ i : Fin n, g (z i)) := by linarith
          have hsq : ((n : ℝ) * δ) ^ 2 ≤ (∑ i : Fin n, g (z i)) ^ 2 := by
            nlinarith [mul_self_le_mul_self (mul_pos hn_pos hδ_pos).le hneg]
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hsq hqz_nn
        · exact div_nonneg (mul_nonneg hqz_nn (sq_nonneg _)) hnδ2_pos.le
    calc ∑ z : Fin n → Z,
            (if ∑ i : Fin n, h (z i) < (n : ℝ) * (rdDual q d β qopt - δ) then
              (iidProdLaw n q z).toReal else 0)
        ≤ ∑ z : Fin n → Z,
            (iidProdLaw n q z).toReal * (∑ i : Fin n, g (z i)) ^ 2 / ((n : ℝ) * δ) ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ hpt z
      _ = ((n : ℝ) * V) / ((n : ℝ) * δ) ^ 2 := by rw [← Finset.sum_div, hvar]
      _ = K / (n : ℝ) := by
          dsimp [K]
          field_simp [hn_pos.ne', hδ_pos.ne']
  -- Step 3: Exponentially small bound on the remaining good event.
  have hgood :
      (∑ z : Fin n → Z,
          if separableBlockDistortion n d z (C.reconstruct z) ≤ D' ∧
              (n : ℝ) * (rdDual q d β qopt - δ) ≤ ∑ i : Fin n, h (z i) then
            (iidProdLaw n q z).toReal else 0) ≤
        Real.exp (-(n : ℝ) * δ) := by
    let Λ : ℝ := (n : ℝ) * (rateDistortion q d D' - δ)
    have hΛ_eq : (n : ℝ) * (rdDual q d β qopt - δ) - (n : ℝ) * β * D' = Λ := by
      dsimp [Λ]
      rw [hdual]
      ring
    have hpt_good : ∀ z : Fin n → Z,
        (if separableBlockDistortion n d z (C.reconstruct z) ≤ D' ∧
            (n : ℝ) * (rdDual q d β qopt - δ) ≤ ∑ i : Fin n, h (z i) then
          (iidProdLaw n q z).toReal else 0) * Real.exp Λ ≤
          (iidProdLaw n q z).toReal *
            Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) /
            ∏ i : Fin n, baPartitionFn d β qopt (z i) := fun z ↦ by
      split_ifs with hg
      · obtain ⟨hd_le, hh_ge⟩ := hg
        have hZ_prod_pos : 0 < ∏ i : Fin n, baPartitionFn d β qopt (z i) :=
          Finset.prod_pos fun i _ ↦ baPartitionFn_pos d β qopt (z i)
        have hlog_prod : -(∑ i : Fin n, h (z i)) =
            Real.log (∏ i : Fin n, baPartitionFn d β qopt (z i)) := by
          dsimp [h]
          rw [Finset.sum_neg_distrib, neg_neg,
            Real.log_prod fun i _ ↦ (baPartitionFn_pos d β qopt (z i)).ne']
        have hexp_prod : Real.exp (∑ i : Fin n, h (z i)) =
            1 / ∏ i : Fin n, baPartitionFn d β qopt (z i) := by
          rw [one_div, ← Real.exp_log hZ_prod_pos, ← hlog_prod, Real.exp_neg, inv_inv]
        have hexp_le : Real.exp Λ ≤
            Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) *
              (1 / ∏ i : Fin n, baPartitionFn d β qopt (z i)) := by
          rw [← hexp_prod, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hβ_le : -(n : ℝ) * β * D' ≤
              -(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z) := by
            have hnn : 0 ≤ (n : ℝ) * β := mul_nonneg hn_pos.le hβ0
            nlinarith
          linarith
        calc (iidProdLaw n q z).toReal * Real.exp Λ
            ≤ (iidProdLaw n q z).toReal *
                (Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) *
                  (1 / ∏ i : Fin n, baPartitionFn d β qopt (z i))) :=
              mul_le_mul_of_nonneg_left hexp_le ENNReal.toReal_nonneg
          _ = (iidProdLaw n q z).toReal *
                Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) /
                ∏ i : Fin n, baPartitionFn d β qopt (z i) := by
              ring
      · rw [zero_mul]
        exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
          (Finset.prod_nonneg fun i _ ↦ (baPartitionFn_pos d β qopt (z i)).le)
    have hsum_mul :
        (∑ z : Fin n → Z,
            if separableBlockDistortion n d z (C.reconstruct z) ≤ D' ∧
                (n : ℝ) * (rdDual q d β qopt - δ) ≤ ∑ i : Fin n, h (z i) then
              (iidProdLaw n q z).toReal else 0) * Real.exp Λ ≤ (M : ℝ) := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun z _ ↦ hpt_good z).trans hkkt_code
    have hM_le_exp : (M : ℝ) ≤ Real.exp ((n : ℝ) * (R + δ)) := by
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      have hlog : Real.log (M : ℝ) ≤ (n : ℝ) * (R + δ) := by
        have hr := (div_le_iff₀ hn_pos).mp hrate
        dsimp [δ]
        nlinarith
      simpa [Real.exp_log hM_pos] using Real.exp_le_exp.mpr hlog
    have hdiv :
        (∑ z : Fin n → Z,
            if separableBlockDistortion n d z (C.reconstruct z) ≤ D' ∧
                (n : ℝ) * (rdDual q d β qopt - δ) ≤ ∑ i : Fin n, h (z i) then
              (iidProdLaw n q z).toReal else 0) ≤
          Real.exp ((n : ℝ) * (R + δ)) * Real.exp (-Λ) := by
      have h1 := mul_le_mul_of_nonneg_right (hsum_mul.trans hM_le_exp) (Real.exp_pos (-Λ)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    refine hdiv.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [Λ, δ]
    ring
  -- Step 4: Combine Chebyshev and good-event bounds.
  rw [hnon_excess]
  have hsplit_ub : ∀ z : Fin n → Z,
      (if separableBlockDistortion n d z (C.reconstruct z) ≤ D' then
          (iidProdLaw n q z).toReal else 0) ≤
        (if ∑ i : Fin n, h (z i) < (n : ℝ) * (rdDual q d β qopt - δ) then
            (iidProdLaw n q z).toReal else 0) +
          (if separableBlockDistortion n d z (C.reconstruct z) ≤ D' ∧
              (n : ℝ) * (rdDual q d β qopt - δ) ≤ ∑ i : Fin n, h (z i) then
            (iidProdLaw n q z).toReal else 0) := fun z ↦ by
    by_cases hd_le : separableBlockDistortion n d z (C.reconstruct z) ≤ D' <;>
      by_cases hh_lt : ∑ i : Fin n, h (z i) < (n : ℝ) * (rdDual q d β qopt - δ)
    · simp [hd_le, hh_lt, not_le.mpr hh_lt]
    · simp [hd_le, hh_lt, not_lt.mp hh_lt]
    · simp only [hd_le, hh_lt, ↓reduceIte, false_and, add_zero]
      exact ENNReal.toReal_nonneg
    · simp [hd_le, hh_lt]
  refine (Finset.sum_le_sum fun z _ ↦ hsplit_ub z).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add hcheb hgood

/-- **Asymptotic direct excess-distortion converse**: whenever `minExpectedDistortion q d ≤ D` and
`(R, D)` is directly excess-distortion achievable, `rateDistortion q d D ≤ R`. -/
theorem rateDistortion_le_of_isDirectExcessAchievable [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ)
    {R D : ℝ} (hD : minExpectedDistortion q d ≤ D)
    (hach : IsDirectExcessAchievable q (fun n ↦ separableBlockDistortion n d) R D) :
    rateDistortion q d D ≤ R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨γ, hγ_pos, hDγ_lt⟩ := exists_pos_lt_rateDistortion_add q d hD hlt
  have hDγ_min : minExpectedDistortion q d < D + γ := by linarith
  obtain ⟨K, _, hsc⟩ := one_sub_directExcessProb_le_strong_converse q d hDγ_min hDγ_lt
  obtain ⟨_, hex⟩ := hach
  obtain ⟨M, C, hM, hRlim, hprob⟩ := hex γ hγ_pos
  let δ : ℝ := (rateDistortion q d (D + γ) - R) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hrate_ev : ∀ᶠ n : ℕ in atTop, Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ :=
    eventually_le_of_limsup_coe_le hRlim (by linarith)
  have hprob_ev := hprob.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hK_ev : ∀ᶠ n : ℕ in atTop, K / (n : ℝ) < 1 / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ K * (1 / (n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul tendsto_one_div_atTop_nhds_zero_nat
    refine (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun n hn ↦ ?_
    rwa [← div_eq_mul_one_div] at hn
  have hexp_ev : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * δ) < 1 / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / δ) * (1 / (n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 1 / δ)).mul tendsto_one_div_atTop_nhds_zero_nat
    refine ((eventually_ge_atTop 1).and
      (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).mono fun n ⟨hn1, hn⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hu_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ_pos
    have hexp_le : Real.exp (-(n : ℝ) * δ) ≤ (1 / δ) * (1 / (n : ℝ)) := by
      have h1 : (n : ℝ) * δ ≤ Real.exp ((n : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * δ)]
      calc Real.exp (-(n : ℝ) * δ)
          = (Real.exp ((n : ℝ) * δ))⁻¹ := by rw [neg_mul, Real.exp_neg]
        _ ≤ ((n : ℝ) * δ)⁻¹ := inv_anti₀ hu_pos h1
        _ = (1 / δ) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne', hδ_pos.ne']
    exact hexp_le.trans_lt hn
  have hall := ((((eventually_ge_atTop 1).and hrate_ev).and hprob_ev).and hK_ev).and hexp_ev
  obtain ⟨n, ⟨⟨⟨⟨hn1, hr_n⟩, hp_n⟩, hK_n⟩, hexp_n⟩⟩ := hall.exists
  have hsc_n := hsc hn1 (hM n hn1) hr_n (C n)
  linarith

/-- **Non-asymptotic Gibbs-duality converse for direct average distortion**: if `qopt : PMF Y`
satisfies the dual KKT condition at slope `β`, then every `(n, M)` code with `1 ≤ n` and `1 ≤ M`
satisfies `rdDual q d β qopt - β * directAvgDistortion q d^n C ≤ Real.log M / n`. -/
theorem rdDual_sub_mul_directAvgDistortion_le_rate (q : PMF Z) (d : Z → Y → ℝ) (β : ℝ)
    {qopt : PMF Y}
    (hkkt : ∀ y : Y, ∑ z : Z, (q z).toReal * Real.exp (-β * d z y) / baPartitionFn d β qopt z ≤ 1)
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (C : LossySourceCode Z Y n M) :
    rdDual q d β qopt - β * directAvgDistortion q (separableBlockDistortion n d) C ≤
      Real.log (M : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  -- Step 1: Bound the KKT weighted sum by `M` and rewrite it as `𝔼[exp U]`.
  have hkkt_code := sum_code_kkt_le_card q d β hkkt C
  let U : (Fin n → Z) → ℝ := fun z ↦
    -(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z) -
      ∑ i : Fin n, Real.log (baPartitionFn d β qopt (z i))
  have hterm_eq : ∀ z : Fin n → Z,
      (iidProdLaw n q z).toReal *
          Real.exp (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z)) /
          ∏ i : Fin n, baPartitionFn d β qopt (z i) =
        (iidProdLaw n q z).toReal * Real.exp (U z) := fun z ↦ by
    have hZ_pos : 0 < ∏ i : Fin n, baPartitionFn d β qopt (z i) :=
      Finset.prod_pos fun i _ ↦ baPartitionFn_pos d β qopt (z i)
    dsimp [U]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      ← Real.log_prod fun i _ ↦ (baPartitionFn_pos d β qopt (z i)).ne',
      Real.exp_log hZ_pos, mul_div_assoc]
    ring
  -- Step 2: Apply Jensen's inequality `exp (𝔼[U]) ≤ 𝔼[exp U] ≤ M`.
  let μ : ℝ := ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * U z
  have hjensen : Real.exp μ ≤ ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * Real.exp (U z) := by
    have hpt : ∀ z : Fin n → Z,
        (iidProdLaw n q z).toReal * (Real.exp μ * (1 + (U z - μ))) ≤
          (iidProdLaw n q z).toReal * Real.exp (U z) := fun z ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc Real.exp μ * (1 + (U z - μ))
          = Real.exp μ * ((U z - μ) + 1) := by ring
        _ ≤ Real.exp μ * Real.exp (U z - μ) :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp (U z - μ)) (Real.exp_pos μ).le
        _ = Real.exp (U z) := by rw [← Real.exp_add, add_sub_cancel]
    calc Real.exp μ
        = Real.exp μ * ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * (1 + (U z - μ)) := by
          have hlin : ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * (1 + (U z - μ)) = 1 := by
            simp_rw [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, (iidProdLaw n q).sum_toReal_eq_one, one_mul]
            dsimp [μ]
            ring
          rw [hlin, mul_one]
      _ = ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * (Real.exp μ * (1 + (U z - μ))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ ≤ ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * Real.exp (U z) :=
          Finset.sum_le_sum fun z _ ↦ hpt z
  simp_rw [hterm_eq] at hkkt_code
  have hμ_le_log : μ ≤ Real.log (M : ℝ) :=
    (Real.le_log_iff_exp_le hM_pos).mpr (hjensen.trans hkkt_code)
  -- Step 3: Evaluate `μ = n * (rdDual - β * directAvgDistortion)`.
  have hμ_eq : μ = (n : ℝ) * (rdDual q d β qopt -
      β * directAvgDistortion q (separableBlockDistortion n d) C) := by
    dsimp [μ, U]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ z : Fin n → Z,
        (iidProdLaw n q z).toReal *
          (-(n : ℝ) * β * separableBlockDistortion n d z (C.reconstruct z))) =
        -(n : ℝ) * β * directAvgDistortion q (separableBlockDistortion n d) C := by
      rw [directAvgDistortion_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have h2 : (∑ z : Fin n → Z,
        (iidProdLaw n q z).toReal * ∑ i : Fin n, Real.log (baPartitionFn d β qopt (z i))) =
        -(n : ℝ) * rdDual q d β qopt := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin n,
          (∑ z : Fin n → Z,
              (iidProdLaw n q z).toReal * Real.log (baPartitionFn d β qopt (z i))) =
            ∑ a : Z, (q a).toReal * Real.log (baPartitionFn d β qopt a) :=
        fun i ↦ sum_pi_eval_mul_ct n q (fun a ↦ Real.log (baPartitionFn d β qopt a)) i
      simp_rw [hcoord]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rdDual_def]
      ring
    rw [h1, h2]
    ring
  rw [le_div_iff₀ hn_pos, mul_comm _ (n : ℝ), ← hμ_eq]
  exact hμ_le_log

/-- **Asymptotic direct average-distortion converse**: whenever `minExpectedDistortion q d ≤ D` and
`(R, D)` is directly average-distortion achievable, `rateDistortion q d D ≤ R`. -/
theorem rateDistortion_le_of_isDirectAvgAchievable [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ)
    {R D : ℝ} (hD : minExpectedDistortion q d ≤ D)
    (hach : IsDirectAvgAchievable q (fun n ↦ separableBlockDistortion n d) R D) :
    rateDistortion q d D ≤ R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨γ, hγ_pos, hDγ_lt⟩ := exists_pos_lt_rateDistortion_add q d hD hlt
  have hDγ_min : minExpectedDistortion q d < D + γ := by linarith
  obtain ⟨β, qopt, hβ0, hkkt, hdual⟩ := exists_pmf_rdDual_sub_mul_eq_rateDistortion q d hDγ_min
  let δ : ℝ := (rateDistortion q d (D + γ) - R) / 2
  obtain ⟨_, M, Dseq, C, hMD, hRlim, hDlim⟩ := hach
  have hr_ev : ∀ᶠ n : ℕ in atTop, Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ :=
    eventually_le_of_limsup_coe_le hRlim (by dsimp [δ]; linarith)
  have hd_ev : ∀ᶠ n : ℕ in atTop, Dseq n ≤ D + γ :=
    eventually_le_of_limsup_coe_le hDlim (by linarith)
  obtain ⟨n, ⟨⟨hn1, hr_n⟩, hd_seq_n⟩⟩ := (((eventually_ge_atTop 1).and hr_ev).and hd_ev).exists
  obtain ⟨hM_n, hd_c_n⟩ := hMD n hn1
  have hd_n : directAvgDistortion q (separableBlockDistortion n d) (C n) ≤ D + γ :=
    hd_c_n.trans hd_seq_n
  have hconv := rdDual_sub_mul_directAvgDistortion_le_rate q d β hkkt hn1 hM_n (C n)
  have hβ_le : β * directAvgDistortion q (separableBlockDistortion n d) (C n) ≤ β * (D + γ) :=
    mul_le_mul_of_nonneg_left hd_n hβ0
  rw [hdual] at hDγ_lt
  dsimp [δ] at hr_n
  nlinarith

/-- Pointwise single-letter minimum distortion lower bound for every `(n, M)` code with `1 ≤ n`. -/
theorem minExpectedDistortion_le_directAvgDistortion [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ)
    {n M : ℕ} (hn : 1 ≤ n) (C : LossySourceCode Z Y n M) :
    minExpectedDistortion q d ≤ directAvgDistortion q (separableBlockDistortion n d) C := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let mZ : Z → ℝ := fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun y ↦ d a y)
  have hmZ_le : ∀ z : Fin n → Z,
      separableBlockDistortion n (fun a _ ↦ mZ a) z (C.reconstruct z) ≤
        separableBlockDistortion n d z (C.reconstruct z) := fun z ↦ by
    rw [separableBlockDistortion_def, separableBlockDistortion_def]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le (fun y ↦ d (z i) y) (Finset.mem_univ _))
      hn_pos.le
  have hlower :
      directAvgDistortion q (separableBlockDistortion n (fun a _ ↦ mZ a)) C =
        minExpectedDistortion q d := by
    rw [directAvgDistortion_def]
    simp_rw [separableBlockDistortion_def, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ z : Fin n → Z, (iidProdLaw n q z).toReal * mZ (z i)) = minExpectedDistortion q d :=
      fun i ↦ sum_pi_eval_mul_ct n q mZ i
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn_pos.ne']
  rw [← hlower, directAvgDistortion_def, directAvgDistortion_def]
  exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hmZ_le z) ENNReal.toReal_nonneg

/-- **Sub-`D_min` average-distortion infeasibility**: when `D < minExpectedDistortion q d`, no
real rate `R` is directly average-distortion achievable. -/
theorem not_isDirectAvgAchievable_of_lt_minExpectedDistortion [Nonempty Y] (q : PMF Z)
    (d : Z → Y → ℝ) {R D : ℝ} (hD : D < minExpectedDistortion q d) :
    ¬ IsDirectAvgAchievable q (fun n ↦ separableBlockDistortion n d) R D := by
  intro hach
  have hach' := (isDirectAvgAchievable_iff_indirect_diagPMF q _ R D).mp hach
  obtain ⟨_, _M, C, _hM, _hR, hDfor⟩ := isIndirectAvgAchievable_iff_forall_pos.mp hach'
  let γ : ℝ := (minExpectedDistortion q d - D) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨n, hn1, hd_n⟩ := ((eventually_ge_atTop 1).and (hDfor γ hγ_pos)).exists
  rw [← directAvgDistortion_eq_indirectAvgDistortion_diagPMF] at hd_n
  have hmin := minExpectedDistortion_le_directAvgDistortion q d hn1 (C n)
  dsimp [γ] at hd_n
  linarith

/-- **Sub-`D_min` excess-distortion infeasibility**: when `D < minExpectedDistortion q d`, no
real rate `R` is directly excess-distortion achievable. -/
theorem not_isDirectExcessAchievable_of_lt_minExpectedDistortion [Nonempty Y] (q : PMF Z)
    (d : Z → Y → ℝ) {R D : ℝ} (hD : D < minExpectedDistortion q d) :
    ¬ IsDirectExcessAchievable q (fun n ↦ separableBlockDistortion n d) R D := by
  intro hach
  obtain ⟨Δ, _, hΔ⟩ := exists_abs_distortion_le_ct d
  have hev : ∀ᶠ n in atTop, ∀ x y, separableBlockDistortion n d x y ≤ Δ := by
    filter_upwards [eventually_ge_atTop 1] with n hn x y
    exact separableBlockDistortion_le_const hn (fun a b ↦ (le_abs_self _).trans (hΔ a b)) x y
  exact not_isDirectAvgAchievable_of_lt_minExpectedDistortion q d hD
    (isDirectAvgAchievable_of_isDirectExcessAchievable q _ hev hach)

end StrongConverseAndInfeasibility

/-! ### Exact single-letter characterizations of direct and indirect operational RDFs -/

section OperationalCharacterizations

/-- **Shannon direct excess-distortion coding theorem**: whenever `minExpectedDistortion q d ≤ D`,
`opDirectExcessRDF q (separableBlockDistortion · d) D = (rateDistortion q d D : EReal)`. -/
theorem opDirectExcessRDF_eq_rateDistortion {Z Y : Type*} [Fintype Z] [Fintype Y] [Nonempty Y]
    (q : PMF Z) (d : Z → Y → ℝ) {D : ℝ} (hD : minExpectedDistortion q d ≤ D) :
    opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d) D =
      (rateDistortion q d D : EReal) := by
  have hfeas : (rdFeasibleChannels q d D).Nonempty :=
    (rdFeasibleChannels_nonempty_iff q d D).mpr hD
  refine le_antisymm (opDirectExcessRDF_le_rateDistortion q d hfeas) (le_sInf ?_)
  rintro _ ⟨R, hR, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (rateDistortion_le_of_isDirectExcessAchievable q d hD hR)

/-- **Shannon direct average-distortion coding theorem**: whenever `minExpectedDistortion q d ≤ D`,
`opDirectRDF q (separableBlockDistortion · d) D = (rateDistortion q d D : EReal)`. -/
theorem opDirectRDF_eq_rateDistortion {Z Y : Type*} [Fintype Z] [Fintype Y] [Nonempty Y]
    (q : PMF Z) (d : Z → Y → ℝ) {D : ℝ} (hD : minExpectedDistortion q d ≤ D) :
    opDirectRDF q (fun n ↦ separableBlockDistortion n d) D =
      (rateDistortion q d D : EReal) := by
  have hfeas : (rdFeasibleChannels q d D).Nonempty :=
    (rdFeasibleChannels_nonempty_iff q d D).mpr hD
  refine le_antisymm (opDirectRDF_le_rateDistortion q d hfeas) (le_sInf ?_)
  rintro _ ⟨R, hR, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (rateDistortion_le_of_isDirectAvgAchievable q d hD hR)

/-- When `D < minExpectedDistortion q d`,
`opDirectExcessRDF q (separableBlockDistortion · d) D = ⊤`. -/
theorem opDirectExcessRDF_eq_top_of_lt_minExpectedDistortion {Z Y : Type*} [Fintype Z] [Fintype Y]
    [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ) {D : ℝ} (hD : D < minExpectedDistortion q d) :
    opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d) D = ⊤ := by
  rw [opDirectExcessRDF_def]
  have hemp : {R : ℝ | IsDirectExcessAchievable q (fun n ↦ separableBlockDistortion n d) R D} =
      ∅ := Set.eq_empty_iff_forall_notMem.mpr fun R ↦
        not_isDirectExcessAchievable_of_lt_minExpectedDistortion q d hD
  simp [hemp]

/-- When `D < minExpectedDistortion q d`, `opDirectRDF q (separableBlockDistortion · d) D = ⊤`. -/
theorem opDirectRDF_eq_top_of_lt_minExpectedDistortion {Z Y : Type*} [Fintype Z] [Fintype Y]
    [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ) {D : ℝ} (hD : D < minExpectedDistortion q d) :
    opDirectRDF q (fun n ↦ separableBlockDistortion n d) D = ⊤ := by
  rw [opDirectRDF_def]
  have hemp : {R : ℝ | IsDirectAvgAchievable q (fun n ↦ separableBlockDistortion n d) R D} =
      ∅ := Set.eq_empty_iff_forall_notMem.mpr fun R ↦
        not_isDirectAvgAchievable_of_lt_minExpectedDistortion q d hD
  simp [hemp]

/-- **Unconditional equality of direct average and excess operational RDFs** for finite alphabets:
`opDirectRDF q d^n D = opDirectExcessRDF q d^n D` for all `D : ℝ` (including `D < D_min`, where
both equal `⊤`). -/
theorem opDirectRDF_eq_opDirectExcessRDF {Z Y : Type*} [Fintype Z] [Finite Y] [Nonempty Y]
    (q : PMF Z) (d : Z → Y → ℝ) (D : ℝ) :
    opDirectRDF q (fun n ↦ separableBlockDistortion n d) D =
      opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d) D := by
  cases nonempty_fintype Y
  rcases lt_or_ge D (minExpectedDistortion q d) with hlt | hge
  · rw [opDirectRDF_eq_top_of_lt_minExpectedDistortion q d hlt,
      opDirectExcessRDF_eq_top_of_lt_minExpectedDistortion q d hlt]
  · rw [opDirectRDF_eq_rateDistortion q d hge, opDirectExcessRDF_eq_rateDistortion q d hge]

/-- **Dobrushin–Tsybakov–Wolf–Ziv indirect excess-distortion coding theorem**: whenever
`minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d) ≤ D`,
`opIndirectExcessRDF p d^n D = rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) D`. -/
theorem opIndirectExcessRDF_eq_rateDistortion {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty Y] (p : PMF (X × Z)) (d : X → Y → ℝ)
    {D : ℝ} (hD : minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d) ≤ D) :
    opIndirectExcessRDF p (fun n ↦ separableBlockDistortion n d) D =
      (rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) D : EReal) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_distortion_le_ct d
  rw [opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd p hB0 hB D]
  exact opDirectExcessRDF_eq_rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) hD

/-- **Dobrushin–Tsybakov–Wolf–Ziv indirect average-distortion coding theorem**: whenever
`minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d) ≤ D`,
`opIndirectRDF p d^n D = rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) D`. -/
theorem opIndirectRDF_eq_rateDistortion {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty Y] (p : PMF (X × Z)) (d : X → Y → ℝ)
    {D : ℝ} (hD : minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d) ≤ D) :
    opIndirectRDF p (fun n ↦ separableBlockDistortion n d) D =
      (rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) D : EReal) := by
  rw [opIndirectRDF_separable_eq_opDirectRDF_map_snd p d D]
  exact opDirectRDF_eq_rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) hD

/-- When `D < minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d)`,
`opIndirectExcessRDF p d^n D = ⊤`. -/
theorem opIndirectExcessRDF_eq_top_of_lt_minExpectedDistortion {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y] (p : PMF (X × Z))
    (d : X → Y → ℝ) {D : ℝ}
    (hD : D < minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d)) :
    opIndirectExcessRDF p (fun n ↦ separableBlockDistortion n d) D = ⊤ := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_distortion_le_ct d
  rw [opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd p hB0 hB D]
  exact opDirectExcessRDF_eq_top_of_lt_minExpectedDistortion (p.map Prod.snd)
    (indirectAmendedDist p d) hD

/-- When `D < minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d)`,
`opIndirectRDF p d^n D = ⊤`. -/
theorem opIndirectRDF_eq_top_of_lt_minExpectedDistortion {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y] (p : PMF (X × Z))
    (d : X → Y → ℝ) {D : ℝ}
    (hD : D < minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d)) :
    opIndirectRDF p (fun n ↦ separableBlockDistortion n d) D = ⊤ := by
  rw [opIndirectRDF_separable_eq_opDirectRDF_map_snd p d D]
  exact opDirectRDF_eq_top_of_lt_minExpectedDistortion (p.map Prod.snd)
    (indirectAmendedDist p d) hD

/-- **Unconditional equality of indirect average and excess operational RDFs** for finite
alphabets: `opIndirectRDF p d^n D = opIndirectExcessRDF p d^n D` for all `D : ℝ`. -/
theorem opIndirectRDF_eq_opIndirectExcessRDF {X Z Y : Type*} [Fintype X] [Fintype Z] [Finite Y]
    [Nonempty Y] (p : PMF (X × Z)) (d : X → Y → ℝ) (D : ℝ) :
    opIndirectRDF p (fun n ↦ separableBlockDistortion n d) D =
      opIndirectExcessRDF p (fun n ↦ separableBlockDistortion n d) D := by
  cases nonempty_fintype Y
  obtain ⟨B, hB0, hB⟩ := exists_abs_distortion_le_ct d
  rw [opIndirectRDF_separable_eq_opDirectRDF_map_snd p d D,
    opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd p hB0 hB D]
  exact opDirectRDF_eq_opDirectExcessRDF (p.map Prod.snd) (indirectAmendedDist p d) D

end OperationalCharacterizations

end InformationTheory

end
