/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.LTRC.IPCWConsistency

/-!
# Uniform Consistency of Empirical Influence Estimators for IPCW LTRC Weights

This module defines the plug-in Kaplan–Meier × Lynden–Bell empirical weight-estimation influence
estimator `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence` and establishes,
unconditionally under standard Lean axioms, uniform consistency in probability over
$(k, x) \in \mathrm{Fin}\, n \times [a, \tau]$ for both the empirical counting-process influence
estimator `ltrcEmpInfluence` and the plug-in product-weight influence estimator.

## Main definitions

* `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence`: plug-in Kaplan–Meier × Lynden–Bell
  empirical weight-estimation influence estimator $\widehat\eta_n(z, \omega, x)$ on $[a, \tau]$.

## Main results

* `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence_def`,
  `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence_apply`: definitional and pointwise
  expansions of `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence`.
* `PaperLib.Statistics.Survival.tendsto_uniform_ltrcEmpInfluence`: uniform convergence in
  probability over $(k, x) \in \mathrm{Fin}\, n \times [a, \tau]$ of $\widehat\xi_n(z, z_k, x)$
  to $\xi(z_k, x)$.
* `PaperLib.Statistics.Survival.tendsto_uniform_ltrcProductWeightEmpInfluence`: uniform convergence
  in probability over $(k, x) \in \mathrm{Fin}\, n \times [a, \tau]$ of
  $\widehat\eta_n(z, z_k, x)$ to $\eta(z_k, x)$.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, Ch. 1, Sections 2--5, doi:10.1002/9780470316962, ISBN 0-471-19745-9,
  MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, Ch. 1--2, Ch. 5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

survival analysis, left truncation, right censoring, IPCW, empirical influence, uniform consistency
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open _root_.ProbabilityTheory
open scoped Topology

namespace PaperLib.Statistics.Survival

/-! ### 1. Empirical Product-Weight Influence Estimator -/

section EmpiricalInfluence

/-- Plug-in Kaplan–Meier × Lynden–Bell empirical weight-estimation influence estimator
`etahat_n(z, ω, x)` for `ltrcProductWeightEst` on `[a, τ]`. -/
@[expose] noncomputable def ltrcProductWeightEmpInfluence {Ω : Type*} {n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (a τ : ℝ) (z : Fin n → Ω) (ω : Ω) (x : ℝ) : ℝ :=
  -lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x *
      (ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
        ltrcEmpInfluence L T (fun ω' ↦ !δ ω') a z ω x) +
    -ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
      (lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x *
        ltrcEmpInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') (fun _ ↦ true) (-τ) z ω (-x))

/-- Definitional expansion of `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence`. -/
theorem ltrcProductWeightEmpInfluence_def {Ω : Type*} {n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (a τ : ℝ) (z : Fin n → Ω) (ω : Ω) (x : ℝ) :
    ltrcProductWeightEmpInfluence L T δ a τ z ω x =
      -lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x *
          (ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
            ltrcEmpInfluence L T (fun ω' ↦ !δ ω') a z ω x) +
        -ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
          (lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x *
            ltrcEmpInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') (fun _ ↦ true) (-τ) z ω (-x)) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Statistics.Survival.ltrcProductWeightEmpInfluence`. -/
theorem ltrcProductWeightEmpInfluence_apply {Ω : Type*} {n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (a τ : ℝ) (z : Fin n → Ω) (ω : Ω) (x : ℝ) :
    ltrcProductWeightEmpInfluence L T δ a τ z ω x =
      -lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x *
          (ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
            ltrcEmpInfluence L T (fun ω' ↦ !δ ω') a z ω x) +
        -ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x *
          (lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x *
            ltrcEmpInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') (fun _ ↦ true) (-τ) z ω (-x)) :=
  rfl

/-! ### 2. Integration, Inverse-Risk, and Product-Perturbation Helpers -/

private lemma integral_indicator_Ioc_mul_eq_ltrcAtRiskProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E T : Ω → ℝ} (hE : Measurable E) (hT : Measurable T)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {Cg a x : ℝ} (hax : a ≤ x)
    (hg_bd : ∀ u ∈ Set.Icc a x, |g u| ≤ Cg) :
    (∫ ω : Ω, (∫ u in a..x, if E ω < u ∧ u ≤ T ω then g u else 0) ∂P) =
      ∫ u in a..x, ltrcAtRiskProb E T P u * g u := by
  have hCg_nn : 0 ≤ Cg := (abs_nonneg (g a)).trans (hg_bd a ⟨le_rfl, hax⟩)
  let g' : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc a x then g u else 0
  have hg'_meas : Measurable g' := Measurable.ite measurableSet_Icc hg_meas measurable_const
  have hg'_bd : ∀ u : ℝ, |g' u| ≤ Cg := fun u ↦ by
    dsimp only [g']; split_ifs with hu
    · exact hg_bd u hu
    · simpa only [abs_zero] using hCg_nn
  let ν : Measure ℝ := volume.restrict (Set.Ioc a x)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : Ω × ℝ → ℝ := fun p ↦ if E p.1 < p.2 ∧ p.2 ≤ T p.1 then g' p.2 else 0
  have hF_meas : Measurable F :=
    Measurable.ite
      ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hT.comp measurable_fst)))
      (hg'_meas.comp measurable_snd) measurable_const
  have hF_int : Integrable F (P.prod ν) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable Cg (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp only [F]; split_ifs
      · exact hg'_bd p.2
      · simpa only [abs_zero] using hCg_nn)
  have hinner_eq : ∀ ω : Ω,
      (∫ u in a..x, if E ω < u ∧ u ≤ T ω then g u else 0) = ∫ u : ℝ, F (ω, u) ∂ν := fun ω ↦ by
    rw [intervalIntegral.integral_of_le hax]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    dsimp only [F, g']
    congr 1
    rw [ite_eq_left (show u ∈ Set.Icc a x from ⟨hu.1.le, hu.2⟩)]
  simp_rw [hinner_eq]
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int, intervalIntegral.integral_of_le hax]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  dsimp only [F, g']
  have hg'_u : ∀ ω : Ω,
      (if E ω < u ∧ u ≤ T ω then if u ∈ Set.Icc a x then g u else 0 else 0) =
      if E ω < u ∧ u ≤ T ω then g u else 0 := fun ω ↦ by
    congr 1; exact ite_eq_left ⟨hu.1.le, hu.2⟩
  simp_rw [hg'_u]
  have hm : MeasurableSet {ω : Ω | E ω < u ∧ u ≤ T ω} :=
    (measurableSet_lt hE measurable_const).inter (measurableSet_le measurable_const hT)
  have hite : (fun ω : Ω ↦ if E ω < u ∧ u ≤ T ω then g u else 0) =
      {ω : Ω | E ω < u ∧ u ≤ T ω}.indicator (fun _ ↦ g u) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.indicator_apply]
  rw [hite, integral_indicator hm, setIntegral_const, smul_eq_mul, ltrcAtRiskProb_def]

private lemma intervalIntegral_indicator_Ioc_sub {E T : ℝ} {f : ℝ → ℝ}
    {a x : ℝ} (hax : a ≤ x) (hf : IntervalIntegrable f volume a x) :
    (∫ u in a..x, if E < u ∧ u ≤ T then f u else 0) =
      if max a E ≤ min x T then
        (∫ u in a..(min x T), f u) - (∫ u in a..(max a E), f u)
      else 0 := by
  rw [intervalIntegral.integral_of_le hax]
  split_ifs with hst
  · set s := max a E
    set t := min x T
    have has : a ≤ s := le_max_left a E
    have htx : t ≤ x := min_le_left x T
    have hsub1 : Set.Ioc s t ⊆ Set.Ioc a x :=
      fun u hu ↦ ⟨has.trans_lt hu.1, hu.2.trans htx⟩
    have h_eq :
        ∀ᵐ u ∂volume.restrict (Set.Ioc a x),
          (if E < u ∧ u ≤ T then f u else 0) = (Set.Ioc s t).indicator f u := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun u hu ↦ ?_
      by_cases hust : u ∈ Set.Ioc s t
      · rw [Set.indicator_of_mem hust, ite_eq_left ⟨(le_max_right a E).trans_lt hust.1,
          hust.2.trans (min_le_right x T)⟩]
      · rw [Set.indicator_of_notMem hust, ite_eq_right]
        intro hET
        exact hust ⟨max_lt hu.1 hET.1, le_min hu.2 hET.2⟩
    rw [integral_congr_ae h_eq, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub1, ← intervalIntegral.integral_of_le hst]
    have ha_mem : a ∈ Set.uIcc a x := by rw [Set.uIcc_of_le hax]; exact ⟨le_rfl, hax⟩
    have hs_mem : s ∈ Set.uIcc a x := by
      rw [Set.uIcc_of_le hax]; exact ⟨has, hst.trans htx⟩
    have ht_mem : t ∈ Set.uIcc a x := by
      rw [Set.uIcc_of_le hax]; exact ⟨has.trans hst, htx⟩
    have h1 := hf.mono_set (Set.uIcc_subset_uIcc ha_mem hs_mem)
    have h3 := hf.mono_set (Set.uIcc_subset_uIcc hs_mem ht_mem)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h3]
    ring
  · have h_zero :
        ∀ᵐ u ∂volume.restrict (Set.Ioc a x),
          (if E < u ∧ u ≤ T then f u else 0) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun u hu ↦ ?_
      rw [ite_eq_right]
      intro hET
      exact hst ((max_lt hu.1 hET.1).le.trans (le_min hu.2 hET.2))
    rw [integral_congr_ae h_zero, integral_zero]

private lemma abs_inv_sub_inv_le {a b cy ε : ℝ} (hcy : 0 < cy)
    (hε_half : ε ≤ cy / 2) (hb : cy ≤ b) (hab : |a - b| ≤ ε) :
    |a⁻¹ - b⁻¹| ≤ 2 * cy⁻¹ ^ 2 * ε := by
  have hb_pos : 0 < b := hcy.trans_le hb
  have ha_lb : cy / 2 ≤ a := by linarith [(abs_le.mp hab).1]
  have ha_pos : 0 < a := (half_pos hcy).trans_le ha_lb
  have heq : a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by
    rw [inv_sub_inv ha_pos.ne' hb_pos.ne']; ring
  rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos ha_pos hb_pos)]
  have hden : cy ^ 2 / 2 ≤ a * b := by
    calc cy ^ 2 / 2 = (cy / 2) * cy := by ring
      _ ≤ a * b := mul_le_mul ha_lb hb hcy.le ha_pos.le
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans hab
  calc |a - b| / (a * b)
      ≤ ε / (cy ^ 2 / 2) := div_le_div₀ hε_nn hab (by positivity) hden
    _ = 2 * cy⁻¹ ^ 2 * ε := by field_simp [hcy.ne']

private lemma abs_inv_sq_sub_inv_sq_le {a b cy ε : ℝ} (hcy : 0 < cy)
    (hε_half : ε ≤ cy / 2) (hb : cy ≤ b) (hab : |a - b| ≤ ε) :
    |a⁻¹ ^ 2 - b⁻¹ ^ 2| ≤ 6 * cy⁻¹ ^ 3 * ε := by
  have hb_pos : 0 < b := hcy.trans_le hb
  have ha_lb : cy / 2 ≤ a := by linarith [(abs_le.mp hab).1]
  have ha_pos : 0 < a := (half_pos hcy).trans_le ha_lb
  have hinv_diff := abs_inv_sub_inv_le hcy hε_half hb hab
  have hinv_sum : |a⁻¹ + b⁻¹| ≤ 3 * cy⁻¹ := by
    rw [abs_of_pos (add_pos (inv_pos.mpr ha_pos) (inv_pos.mpr hb_pos))]
    have h1 : a⁻¹ ≤ 2 * cy⁻¹ := by
      calc a⁻¹ ≤ (cy / 2)⁻¹ := inv_anti₀ (half_pos hcy) ha_lb
        _ = 2 * cy⁻¹ := by field_simp [hcy.ne']
    have h2 : b⁻¹ ≤ cy⁻¹ := inv_anti₀ hcy hb
    linarith
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans hab
  have hsq : a⁻¹ ^ 2 - b⁻¹ ^ 2 = (a⁻¹ - b⁻¹) * (a⁻¹ + b⁻¹) := by ring
  rw [hsq, abs_mul]
  calc |a⁻¹ - b⁻¹| * |a⁻¹ + b⁻¹|
      ≤ (2 * cy⁻¹ ^ 2 * ε) * (3 * cy⁻¹) :=
        mul_le_mul hinv_diff hinv_sum (abs_nonneg _) (by positivity)
    _ = 6 * cy⁻¹ ^ 3 * ε := by ring

private lemma abs_neg_mul_mul_sub_le {Ahat Bhat A B ξhat ξ ε Mξ M_other : ℝ}
    (hAhat : |Ahat| ≤ 1) (hBhat : |Bhat| ≤ 1) (hB : |B| ≤ 1)
    (hA_diff : |Ahat - A| ≤ ε / (8 * (Mξ + M_other + 1)))
    (hB_diff : |Bhat - B| ≤ ε / (8 * (Mξ + M_other + 1)))
    (hξ_diff : |ξhat - ξ| ≤ ε / 4)
    (hξ_bd : |ξ| ≤ Mξ) (hM_other : 0 ≤ M_other) (hε : 0 < ε) :
    |-Ahat * (Bhat * ξhat) - -A * (B * ξ)| ≤ ε / 2 := by
  have hMξ_nn : 0 ≤ Mξ := (abs_nonneg ξ).trans hξ_bd
  have hid : -Ahat * (Bhat * ξhat) - -A * (B * ξ) =
      -(Ahat * Bhat) * (ξhat - ξ) - (Ahat * (Bhat - B) + (Ahat - A) * B) * ξ := by ring
  rw [hid]
  have b1 : |-(Ahat * Bhat) * (ξhat - ξ)| ≤ ε / 4 := by
    rw [abs_mul, abs_neg, abs_mul]
    calc |Ahat| * |Bhat| * |ξhat - ξ|
        ≤ 1 * 1 * (ε / 4) :=
          mul_le_mul (mul_le_mul hAhat hBhat (abs_nonneg _) zero_le_one)
            hξ_diff (abs_nonneg _) (by positivity)
      _ = ε / 4 := by ring
  have b2 : |(Ahat * (Bhat - B) + (Ahat - A) * B) * ξ| ≤ ε / 4 := by
    rw [abs_mul]
    let εS : ℝ := ε / (8 * (Mξ + M_other + 1))
    have hεS_nn : 0 ≤ εS := by positivity
    have hs : |Ahat * (Bhat - B) + (Ahat - A) * B| ≤ 2 * εS := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hAhat hB_diff (abs_nonneg _) zero_le_one,
        mul_le_mul hA_diff hB (abs_nonneg _) hεS_nn]
    have hεS_le : 2 * εS * Mξ ≤ ε / 4 := by
      dsimp only [εS]
      have hpos : (0 : ℝ) < Mξ + M_other + 1 := by positivity
      calc 2 * (ε / (8 * (Mξ + M_other + 1))) * Mξ
          = (ε / 4) * (Mξ / (Mξ + M_other + 1)) := by field_simp; ring
        _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hpos).mpr (by linarith)) (by positivity)
        _ = ε / 4 := mul_one _
    exact (mul_le_mul hs hξ_bd (abs_nonneg _) (by positivity)).trans hεS_le
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  linarith

/-! ### 3. Empirical Influence Rate Helpers and Main Consistency Theorems -/

private lemma isUniformRateOn_ltrcEmpSq_sub_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ}
    {a τ cy Mhaz : ℝ} (haτ : a ≤ τ) (hcy : 0 < cy)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz) (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, cy ≤ ltrcAtRiskProb E T P u)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    let y := ltrcAtRiskProb E T P
    let φ : Ω → ℝ → ℝ := fun ω x ↦
      if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then
        (if T ω ∈ Set.Icc a τ then (y (T ω))⁻¹ ^ 2 else 0)
      else 0
    let G : ℝ → ℝ := fun x ↦ ∫ u in a..x, (y u)⁻¹ * haz u
    IntervalIntegrable (fun u ↦ (y u)⁻¹ * haz u) volume a τ ∧
      (∀ x ∈ Set.Icc a τ, (∫ ω, φ ω x ∂P) = G x) ∧
      IsUniformRateOn P
        (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) x - G x)
        (Set.Icc a τ) (7 / 24 : ℝ) := by
  intro y φ G
  have hy_meas : Measurable y := measurable_ltrcAtRiskProb P hE hT
  have hMhaz_nn : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  let f : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc a τ then (y u)⁻¹ ^ 2 else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Icc (hy_meas.inv.pow_const 2) measurable_const
  have hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ cy⁻¹ ^ 2 := fun u hu ↦ by
    dsimp only [f]
    rw [ite_eq_left hu, abs_of_nonneg (sq_nonneg _)]
    have hypos : 0 < y u := hcy.trans_le (hy_lb u hu)
    exact sq_le_sq' (by linarith [inv_nonneg.mpr hypos.le, inv_nonneg.mpr hcy.le])
      (inv_anti₀ hcy (hy_lb u hu))
  have hφ_bd : ∀ ω x, x ∈ Set.Icc a τ → φ ω x ∈ Set.Icc (0 : ℝ) (cy⁻¹ ^ 2) := fun ω x hx ↦ by
    dsimp only [φ]
    by_cases h : E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true
    · have hmem : T ω ∈ Set.Icc a τ := ⟨h.2.1.le, h.2.2.1.trans hx.2⟩
      have h0 : 0 ≤ f (T ω) := by dsimp only [f]; rw [ite_eq_left hmem]; exact sq_nonneg _
      rw [ite_eq_left h, ite_eq_left hmem]
      have hmem_bd : f (T ω) ≤ cy⁻¹ ^ 2 := (abs_of_nonneg h0) ▸ hf_bd (T ω) hmem
      dsimp only [f] at h0 hmem_bd
      rw [ite_eq_left hmem] at h0 hmem_bd
      exact ⟨h0, hmem_bd⟩
    · rw [ite_eq_right (fun hc ↦ absurd hc h)]
      exact ⟨le_rfl, sq_nonneg _⟩
  have hφ_mono : ∀ ω, MonotoneOn (φ ω) (Set.Icc a τ) := fun ω x₁ _ x₂ _ hle ↦ by
    dsimp only [φ]
    by_cases h1 : E ω < T ω ∧ a < T ω ∧ T ω ≤ x₁ ∧ δ ω = true
    · have h2 : E ω < T ω ∧ a < T ω ∧ T ω ≤ x₂ ∧ δ ω = true :=
        ⟨h1.1, h1.2.1, h1.2.2.1.trans hle, h1.2.2.2⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun hc ↦ absurd hc h1)]
      by_cases h2 : E ω < T ω ∧ a < T ω ∧ T ω ≤ x₂ ∧ δ ω = true
      · rw [ite_eq_left h2]
        by_cases hm : T ω ∈ Set.Icc a τ
        · rw [ite_eq_left hm]; exact sq_nonneg _
        · rw [ite_eq_right (fun hc ↦ absurd hc hm)]
      · rw [ite_eq_right (fun hc ↦ absurd hc h2)]
  have hφ_meas : ∀ x ∈ Set.Icc a τ, Measurable (fun ω ↦ φ ω x) := fun x _ ↦
    Measurable.ite
      ((measurableSet_lt hE hT).inter ((measurableSet_lt measurable_const hT).inter
        ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true)))))
      (hf_meas.comp hT) measurable_const
  have hG_int : IntervalIntegrable (fun u ↦ (y u)⁻¹ * haz u) volume a τ := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ cy⁻¹ * Mhaz)
      intervalIntegrable_const ((hy_meas.inv.mul hhaz_meas).aestronglyMeasurable) ?_
    simp_rw [Set.uIoc_of_le haτ]
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun u hu ↦ ?_
    have hmem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hcy.trans_le (hy_lb u hmem)).le),
      abs_of_nonneg (hhaz_bd u hmem).1]
    exact mul_le_mul (inv_anti₀ hcy (hy_lb u hmem)) (hhaz_bd u hmem).2 (hhaz_bd u hmem).1
      (inv_nonneg.mpr hcy.le)
  have hφ_mean : ∀ x ∈ Set.Icc a τ, (∫ ω, φ ω x ∂P) = G x := fun x hx ↦ by
    have h0 := integral_ltrcCenteredIntegral_eq_zero haτ hE hT hδ hhaz_meas hf_meas
      hhaz_bd hf_bd hA3 hx
    have hdiff :
        (fun ω : Ω ↦ ltrcCenteredIntegral E T δ haz f a x ω) =
        fun ω ↦ φ ω x - ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0) := rfl
    have hint1 : Integrable (fun ω ↦ φ ω x) P :=
      Integrable.of_bound (hφ_meas x hx).aestronglyMeasurable (cy⁻¹ ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd ω x hx).1]; exact (hφ_bd ω x hx).2)
    have hint2 : Integrable
        (fun ω ↦ ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)) P := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      have hjoint : Measurable (fun p : Ω × ℝ ↦
          if E p.1 < p.2 ∧ p.2 ≤ T p.1 then f p.2 * haz p.2 else 0) :=
        Measurable.ite
          ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd (hT.comp measurable_fst)))
          ((hf_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
      refine Integrable.of_bound
        ((hjoint.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Set.Ioc a x))).measurable.aestronglyMeasurable)
        (cy⁻¹ ^ 2 * Mhaz * (τ - a)) (.of_forall fun ω ↦ ?_)
      rw [← intervalIntegral.integral_of_le hx.1, Real.norm_eq_abs]
      have hnorm : ∀ u ∈ Set.uIoc a x,
          ‖if E ω < u ∧ u ≤ T ω then f u * haz u else 0‖ ≤ cy⁻¹ ^ 2 * Mhaz := by
        intro u hu; rw [Set.uIoc_of_le hx.1] at hu
        have hm : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (hhaz_bd u hm).1]
          exact mul_le_mul (hf_bd u hm) (hhaz_bd u hm).2 (hhaz_bd u hm).1 (sq_nonneg _)
        · rw [abs_zero]; exact mul_nonneg (sq_nonneg _) hMhaz_nn
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a)
        (mul_nonneg (sq_nonneg _) hMhaz_nn))
    rw [hdiff, integral_sub hint1 hint2, sub_eq_zero] at h0
    rw [h0, integral_indicator_Ioc_mul_eq_ltrcAtRiskProb hE hT
      (g := fun u ↦ f u * haz u) (hf_meas.mul hhaz_meas) (Cg := cy⁻¹ ^ 2 * Mhaz) hx.1
      (fun u hu ↦ by
        have hm : u ∈ Set.Icc a τ := ⟨hu.1, hu.2.trans hx.2⟩
        rw [abs_mul, abs_of_nonneg (hhaz_bd u hm).1]
        exact mul_le_mul (hf_bd u hm) (hhaz_bd u hm).2 (hhaz_bd u hm).1 (sq_nonneg _))]
    dsimp only [G]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hu
    have hm : u ∈ Set.Icc a τ := ⟨hu.1, hu.2.trans hx.2⟩
    have hypos : 0 < y u := hcy.trans_le (hy_lb u hm)
    dsimp only [f, y]; rw [ite_eq_left hm]; field_simp [hypos.ne']
  have hG_lip : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      (∫ ω, φ ω v ∂P) - (∫ ω, φ ω u ∂P) ≤ (cy⁻¹ * Mhaz) * (v - u) := by
    intro u v hu hv huv
    rw [hφ_mean u hu, hφ_mean v hv]
    dsimp only [G]
    have ha_mem : a ∈ Set.uIcc a τ := by rw [Set.uIcc_of_le haτ]; exact ⟨le_rfl, haτ⟩
    have hu_mem : u ∈ Set.uIcc a τ := by rw [Set.uIcc_of_le haτ]; exact hu
    have hv_mem : v ∈ Set.uIcc a τ := by rw [Set.uIcc_of_le haτ]; exact hv
    have h1 := hG_int.mono_set (Set.uIcc_subset_uIcc ha_mem hu_mem)
    have h3 := hG_int.mono_set (Set.uIcc_subset_uIcc hu_mem hv_mem)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h3, add_sub_cancel_left]
    have hnorm : ∀ w ∈ Set.uIoc u v, ‖(y w)⁻¹ * haz w‖ ≤ cy⁻¹ * Mhaz := fun w hw ↦ by
      rw [Set.uIoc_of_le huv] at hw
      have hm : w ∈ Set.Icc a τ := ⟨hu.1.trans hw.1.le, hw.2.trans hv.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hcy.trans_le (hy_lb w hm)).le),
        abs_of_nonneg (hhaz_bd w hm).1]
      exact mul_le_mul (inv_anti₀ hcy (hy_lb w hm)) (hhaz_bd w hm).2 (hhaz_bd w hm).1
        (inv_nonneg.mpr hcy.le)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hi
    exact (le_abs_self _).trans hi
  have hrate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) x - ∫ ω, φ ω x ∂P)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
    exact isUniformRateOn_monotone_emp_avg haτ (cy⁻¹ ^ 2)
      (mul_nonneg (inv_nonneg.mpr hcy.le) hMhaz_nn)
      (fun ω x hx ↦ (abs_of_nonneg (hφ_bd ω x hx).1).trans_le (hφ_bd ω x hx).2)
      hφ_mono hφ_meas hG_lip
  refine ⟨hG_int, hφ_mean, hrate.congr_on (fun n z x hx ↦ ?_)⟩
  rw [hφ_mean x hx]

private lemma abs_ltrcEmpInfluence_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ}
    {a τ cy ε : ℝ} (haτ : a ≤ τ) (hcy : 0 < cy) (hε : 0 < ε)
    (hy_lb : ∀ u ∈ Set.Icc a τ, cy ≤ ltrcAtRiskProb E T P u)
    (hG_int : IntervalIntegrable (fun u ↦ (ltrcAtRiskProb E T P u)⁻¹ * haz u) volume a τ)
    {n : ℕ} {z : Fin n → Ω}
    (hY_ok : ∀ u ∈ Set.Icc a τ, |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤
      min (cy / 2) (min (ε / (8 * cy⁻¹ ^ 2 + 1)) (ε / (24 * cy⁻¹ ^ 3 + 1))))
    (hG_ok : ∀ u ∈ Set.Icc a τ,
      |(n : ℝ)⁻¹ * ∑ i : Fin n,
          (if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true then
            (if T (z i) ∈ Set.Icc a τ then (ltrcAtRiskProb E T P (T (z i)))⁻¹ ^ 2 else 0)
          else 0) - ∫ w in a..u, (ltrcAtRiskProb E T P w)⁻¹ * haz w| ≤ ε / 8)
    (k : Fin n) {x : ℝ} (hx : x ∈ Set.Icc a τ) :
    |ltrcEmpInfluence E T δ a z (z k) x - ltrcSurvivalInfluence E T P δ haz a x (z k)| ≤ ε := by
  let y := ltrcAtRiskProb E T P
  let G : ℝ → ℝ := fun u ↦ ∫ w in a..u, (y w)⁻¹ * haz w
  let ε₁ : ℝ := min (cy / 2) (min (ε / (8 * cy⁻¹ ^ 2 + 1)) (ε / (24 * cy⁻¹ ^ 3 + 1)))
  have hε₁_nn : 0 ≤ ε₁ := by positivity
  have hε₁_half : ε₁ ≤ cy / 2 := min_le_left _ _
  have hGhat_ok : ∀ u ∈ Set.Icc a τ,
      |((n : ℝ)⁻¹ * ∑ i : Fin n,
          if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true
            then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) - G u| ≤ 3 * ε / 8 := by
    intro u hu
    have hdiff_sum :
        |((n : ℝ)⁻¹ * ∑ i : Fin n,
            if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true
              then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) -
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true then
              (if T (z i) ∈ Set.Icc a τ then (y (T (z i)))⁻¹ ^ 2 else 0)
            else 0)| ≤ ε / 4 := by
      by_cases hn0 : n = 0
      · subst hn0
        simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty,
          sub_self, abs_zero]
        positivity
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hterm : ∀ i : Fin n,
          |(if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true
              then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) -
            (if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true then
              (if T (z i) ∈ Set.Icc a τ then (y (T (z i)))⁻¹ ^ 2 else 0)
            else 0)| ≤ 6 * cy⁻¹ ^ 3 * ε₁ := fun i ↦ by
        by_cases hi : E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true
        · have hm : T (z i) ∈ Set.Icc a τ := ⟨hi.2.1.le, hi.2.2.1.trans hu.2⟩
          rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hm]
          exact abs_inv_sq_sub_inv_sq_le hcy hε₁_half (hy_lb _ hm) (hY_ok _ hm)
        · rw [ite_eq_right (fun hc ↦ absurd hc hi), ite_eq_right (fun hc ↦ absurd hc hi),
            sub_self, abs_zero]
          positivity
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
          ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (6 * cy⁻¹ ^ 3 * ε₁) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ hterm i)) (inv_nonneg.mpr hn_pos.le)
        _ = 6 * cy⁻¹ ^ 3 * ε₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
        _ ≤ ε / 4 := by
            have hε1_b : ε₁ ≤ ε / (24 * cy⁻¹ ^ 3 + 1) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have hpos_d : (0 : ℝ) < 24 * cy⁻¹ ^ 3 + 1 := by positivity
            rw [le_div_iff₀ hpos_d] at hε1_b
            nlinarith [sq_nonneg cy⁻¹, inv_nonneg.mpr hcy.le]
    calc _ =
          |((n : ℝ)⁻¹ * ∑ i : Fin n,
              if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true
                then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) -
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              (if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true then
                (if T (z i) ∈ Set.Icc a τ then (y (T (z i)))⁻¹ ^ 2 else 0)
              else 0) +
            ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ u ∧ δ (z i) = true then
                (if T (z i) ∈ Set.Icc a τ then (y (T (z i)))⁻¹ ^ 2 else 0)
              else 0) - G u)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε / 4 + ε / 8 := add_le_add hdiff_sum (hG_ok u hu)
      _ = 3 * ε / 8 := by ring
  rw [ltrcEmpInfluence_def, ltrcSurvivalInfluence_def, ltrcCenteredIntegral_def]
  have hjump :
      |(if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true
          then (ltrcEmpAtRisk E T z (T (z k)))⁻¹ else 0) -
        (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true
          then (y (T (z k)))⁻¹ else 0)| ≤ ε / 4 := by
    split_ifs with hk
    · have hm : T (z k) ∈ Set.Icc a τ := ⟨hk.2.1.le, hk.2.2.1.trans hx.2⟩
      have hε1_a : ε₁ ≤ ε / (8 * cy⁻¹ ^ 2 + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hpos_d : (0 : ℝ) < 8 * cy⁻¹ ^ 2 + 1 := by positivity
      rw [le_div_iff₀ hpos_d] at hε1_a
      calc |(ltrcEmpAtRisk E T z (T (z k)))⁻¹ - (y (T (z k)))⁻¹|
          ≤ 2 * cy⁻¹ ^ 2 * ε₁ :=
            abs_inv_sub_inv_le hcy hε₁_half (hy_lb _ hm) (hY_ok _ hm)
        _ ≤ ε / 4 := by nlinarith [sq_nonneg cy⁻¹]
    · rw [sub_self, abs_zero]; positivity
  have hint_diff :
      |((n : ℝ)⁻¹ * ∑ i : Fin n,
          if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
              E (z k) < T (z i) ∧ T (z i) ≤ T (z k)
            then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) -
        ∫ u in a..x, (if E (z k) < u ∧ u ≤ T (z k) then (y u)⁻¹ * haz u else 0)| ≤ 3 * ε / 4 := by
    have ha_mem : a ∈ Set.uIcc a τ := by rw [Set.uIcc_of_le haτ]; exact ⟨le_rfl, haτ⟩
    have hx_mem : x ∈ Set.uIcc a τ := by rw [Set.uIcc_of_le haτ]; exact hx
    rw [intervalIntegral_indicator_Ioc_sub hx.1
      (hG_int.mono_set (Set.uIcc_subset_uIcc ha_mem hx_mem))]
    split_ifs with hst
    · set s := max a (E (z k))
      set t := min x (T (z k))
      have hs_mem : s ∈ Set.Icc a τ := ⟨le_max_left a _, hst.trans ((min_le_left x _).trans hx.2)⟩
      have ht_mem : t ∈ Set.Icc a τ := ⟨(le_max_left a _).trans hst, (min_le_left x _).trans hx.2⟩
      set Ghat_t : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n,
        if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ t ∧ δ (z i) = true
          then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0
      set Ghat_s : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n,
        if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ s ∧ δ (z i) = true
          then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0
      have hsum_split :
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
                E (z k) < T (z i) ∧ T (z i) ≤ T (z k)
              then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) = Ghat_t - Ghat_s := by
        dsimp only [Ghat_t, Ghat_s]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hbase : E (z i) < T (z i) ∧ a < T (z i) ∧ δ (z i) = true
        · by_cases ht_i : T (z i) ≤ t
          · by_cases hs_i : T (z i) ≤ s
            · have hnot_E : ¬ E (z k) < T (z i) :=
                not_lt.mpr ((le_max_iff.mp hs_i).resolve_left (not_le.mpr hbase.2.1))
              rw [ite_eq_right (fun h ↦ hnot_E h.2.2.2.2.1),
                ite_eq_left ⟨hbase.1, hbase.2.1, ht_i, hbase.2.2⟩,
                ite_eq_left ⟨hbase.1, hbase.2.1, hs_i, hbase.2.2⟩, sub_self]
            · push Not at hs_i
              have hE_i : E (z k) < T (z i) := (le_max_right a (E (z k))).trans_lt hs_i
              have hx_i : T (z i) ≤ x := ht_i.trans (min_le_left x (T (z k)))
              have hT_i : T (z i) ≤ T (z k) := ht_i.trans (min_le_right x (T (z k)))
              rw [ite_eq_left ⟨hbase.1, hbase.2.1, hx_i, hbase.2.2, hE_i, hT_i⟩,
                ite_eq_left ⟨hbase.1, hbase.2.1, ht_i, hbase.2.2⟩,
                ite_eq_right (fun h ↦ hs_i.not_ge h.2.2.1), sub_zero]
          · push Not at ht_i
            have hnot_xT : ¬ (T (z i) ≤ x ∧ T (z i) ≤ T (z k)) :=
              fun ⟨h1, h2⟩ ↦ ht_i.not_ge (le_min h1 h2)
            have hs_not : ¬ T (z i) ≤ s := fun hs_i ↦ ht_i.not_ge (hs_i.trans hst)
            rw [ite_eq_right (fun h ↦ hnot_xT ⟨h.2.2.1, h.2.2.2.2.2⟩),
              ite_eq_right (fun h ↦ ht_i.not_ge h.2.2.1),
              ite_eq_right (fun h ↦ hs_not h.2.2.1), sub_zero]
        · rw [ite_eq_right (fun h ↦ hbase ⟨h.1, h.2.1, h.2.2.2.1⟩),
            ite_eq_right (fun h ↦ hbase ⟨h.1, h.2.1, h.2.2.2⟩),
            ite_eq_right (fun h ↦ hbase ⟨h.1, h.2.1, h.2.2.2⟩), sub_zero]
      rw [hsum_split]
      have ht_bd := hGhat_ok t ht_mem
      have hs_bd := hGhat_ok s hs_mem
      dsimp only [G] at ht_bd hs_bd
      calc |(Ghat_t - Ghat_s) - ((∫ u in a..t, (y u)⁻¹ * haz u) -
            ∫ u in a..s, (y u)⁻¹ * haz u)|
          = |(Ghat_t - ∫ u in a..t, (y u)⁻¹ * haz u) -
              (Ghat_s - ∫ u in a..s, (y u)⁻¹ * haz u)| := congrArg abs (by ring)
        _ ≤ |Ghat_t - ∫ u in a..t, (y u)⁻¹ * haz u| +
              |Ghat_s - ∫ u in a..s, (y u)⁻¹ * haz u| := abs_sub _ _
        _ ≤ 3 * ε / 8 + 3 * ε / 8 := add_le_add ht_bd hs_bd
        _ = 3 * ε / 4 := by ring
    · have hsum_zero :
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
                E (z k) < T (z i) ∧ T (z i) ≤ T (z k)
              then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) = 0 := by
        have hz_term : ∀ i : Fin n,
            (if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
                E (z k) < T (z i) ∧ T (z i) ≤ T (z k)
              then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) = 0 := fun i ↦ by
          rw [ite_eq_right]
          intro hi
          exact hst ((max_lt hi.2.1 hi.2.2.2.2.1).le.trans (le_min hi.2.2.1 hi.2.2.2.2.2))
        rw [Finset.sum_eq_zero (fun i _ ↦ hz_term i), mul_zero]
      rw [hsum_zero, sub_self, abs_zero]
      positivity
  calc _ =
        |((if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true
              then (ltrcEmpAtRisk E T z (T (z k)))⁻¹ else 0) -
            (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true
              then (y (T (z k)))⁻¹ else 0)) -
          (((n : ℝ)⁻¹ * ∑ i : Fin n,
              if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
                  E (z k) < T (z i) ∧ T (z i) ≤ T (z k)
                then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0) -
            ∫ u in a..x, (if E (z k) < u ∧ u ≤ T (z k) then (y u)⁻¹ * haz u else 0))| :=
          congrArg abs (by ring)
    _ ≤ _ := abs_sub _ _
    _ ≤ ε / 4 + 3 * ε / 4 := add_le_add hjump hint_diff
    _ = ε := by ring

/-- Uniform consistency in probability over `(k, x) ∈ Fin n × [a, τ]` of the empirical
counting-process influence estimator `ltrcEmpInfluence E T δ a z (z k) x` to
`ltrcSurvivalInfluence E T P δ haz a x (z k)`. -/
theorem tendsto_uniform_ltrcEmpInfluence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ}
    {a τ cy Mhaz Ly : ℝ} (haτ : a ≤ τ) (hcy : 0 < cy) (hLy : 0 ≤ Ly)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz) (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, cy ≤ ltrcAtRiskProb E T P u)
    (hLipE : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | E ω < v} - P.real {ω | E ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
          |ltrcEmpInfluence E T δ a z (z k) x -
            ltrcSurvivalInfluence E T P δ haz a x (z k)| ≤ ε})
      atTop (𝓝 0) := by
  intro ε hε
  -- Step 1: Uniform O_P(n^{-7/24}) rates for the risk set and quadratic compensator average
  let y : ℝ → ℝ := ltrcAtRiskProb E T P
  let φ : Ω → ℝ → ℝ := fun ω x ↦
    if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then
      (if T ω ∈ Set.Icc a τ then (y (T ω))⁻¹ ^ 2 else 0)
    else 0
  let G : ℝ → ℝ := fun x ↦ ∫ u in a..x, (y u)⁻¹ * haz u
  obtain ⟨hG_int, _, hrate_G⟩ :=
    isUniformRateOn_ltrcEmpSq_sub_mean haτ hcy hE hT hδ hhaz_meas hhaz_bd hy_lb hA3
  have hrate_Y := isUniformRateOn_ltrcEmpAtRisk hE hT haτ hLy hLipE hLipT
  let ε₁ : ℝ := min (cy / 2) (min (ε / (8 * cy⁻¹ ^ 2 + 1)) (ε / (24 * cy⁻¹ ^ 3 + 1)))
  have hε₁ : 0 < ε₁ := by positivity
  have hlim1 := hrate_Y.tendsto_uniform_in_prob (by norm_num : (0 : ℝ) < 7 / 24) hε₁
  have hlim2 :=
    hrate_G.tendsto_uniform_in_prob (by norm_num : (0 : ℝ) < 7 / 24) (ε := ε / 8) (by positivity)
  -- Step 2: Good-event inclusion for the uniform empirical influence error
  rw [Metric.tendsto_atTop] at hlim1 hlim2 ⊢
  intro δ₀ hδ₀
  obtain ⟨N₁, hN₁⟩ := hlim1 (δ₀ / 2) (half_pos hδ₀)
  obtain ⟨N₂, hN₂⟩ := hlim2 (δ₀ / 2) (half_pos hδ₀)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let B₁ : Set (Fin n → Ω) := {z | ¬ ∀ u ∈ Set.Icc a τ, |ltrcEmpAtRisk E T z u - y u| ≤ ε₁}
  let B₂ : Set (Fin n → Ω) :=
    {z | ¬ ∀ u ∈ Set.Icc a τ, |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) u - G u| ≤ ε / 8}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
        |ltrcEmpInfluence E T δ a z (z k) x -
          ltrcSurvivalInfluence E T P δ haz a x (z k)| ≤ ε} ⊆ B₁ ∪ B₂ := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hY_ok : ∀ u ∈ Set.Icc a τ, |ltrcEmpAtRisk E T z u - y u| ≤ ε₁ := by
      by_contra hb; exact hnot.1 hb
    have hG_ok : ∀ u ∈ Set.Icc a τ,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) u - G u| ≤ ε / 8 := by
      by_contra hb; exact hnot.2 hb
    exact hz fun k x hx ↦
      abs_ltrcEmpInfluence_sub_le haτ hcy hε hy_lb hG_int hY_ok hG_ok k hx
  -- Step 3: Two-event probability union bound
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 h2 ⊢
  calc (Measure.pi fun _ : Fin n ↦ P).real _
      ≤ (Measure.pi fun _ : Fin n ↦ P).real (B₁ ∪ B₂) :=
        measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ P) _)
    _ ≤ (Measure.pi fun _ : Fin n ↦ P).real B₁ +
          (Measure.pi fun _ : Fin n ↦ P).real B₂ := measureReal_union_le B₁ B₂
    _ < δ₀ := by linarith

/-- Uniform consistency in probability over `(k, x) ∈ Fin n × [a, τ]` of the plug-in
Kaplan–Meier × Lynden–Bell empirical weight-estimation influence estimator
`ltrcProductWeightEmpInfluence L T δ a τ z (z k) x` to
`ltrcProductWeightInfluence L T P δ hazC hazRev a τ (z k) x`. -/
theorem tendsto_uniform_ltrcProductWeightEmpInfluence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L T : Ω → ℝ} {δ : Ω → Bool}
    {hazC hazRev : ℝ → ℝ} {a τ cC cL MhazC MhazRev Ly : ℝ}
    (haτ : a ≤ τ) (hcC : 0 < cC) (hcL : 0 < cL) (hLy : 0 ≤ Ly)
    (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ)
    (hhazC_meas : Measurable hazC) (hhazRev_meas : Measurable hazRev)
    (hhazC_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ hazC u ∧ hazC u ≤ MhazC)
    (hhazRev_bd : ∀ u ∈ Set.Icc (-τ) (-a), 0 ≤ hazRev u ∧ hazRev u ≤ MhazRev)
    (hyC_lb : ∀ u ∈ Set.Icc a τ, cC ≤ ltrcAtRiskProb L T P u)
    (hyRev_lb : ∀ u ∈ Set.Icc (-τ) (-a),
      cL ≤ ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)
    (hLipL : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | L ω < v} - P.real {ω | L ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | T ω < v} - P.real {ω | T ω < u} ≤ Ly * (v - u))
    (hLipNegT : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -T ω < v} - P.real {ω | -T ω < u} ≤ Ly * (v - u))
    (hLipNegL : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -L ω < v} - P.real {ω | -L ω < u} ≤ Ly * (v - u))
    (hA3C : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | L ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ (!δ ω) = true} =
        ∫ u in s..t, ltrcAtRiskProb L T P u * hazC u)
    (hEarlyC : P.real {ω | L ω < T ω ∧ T ω ≤ a ∧ (!δ ω) = true} = 0)
    (hA3Rev : ∀ s t, -τ ≤ s → s ≤ t → t ≤ -a →
      P.real {ω | -T ω < -L ω ∧ s < -L ω ∧ -L ω ≤ t ∧ (true : Bool) = true} =
        ∫ u in s..t, ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u * hazRev u)
    (hEarlyRev : P.real {ω | -T ω < -L ω ∧ -L ω ≤ -τ ∧ (true : Bool) = true} = 0) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
          |ltrcProductWeightEmpInfluence L T δ a τ z (z k) x -
            ltrcProductWeightInfluence L T P δ hazC hazRev a τ (z k) x| ≤ ε})
      atTop (𝓝 0) := by
  intro ε hε
  -- Step 1: Uniform bounds on population survival and influence functions
  have hnot_meas : Measurable (fun ω ↦ !δ ω) :=
    (measurable_of_countable (f := fun b : Bool ↦ !b)).comp hδ
  have hMhazC_nn : 0 ≤ MhazC := (hhazC_bd a ⟨le_rfl, haτ⟩).1.trans (hhazC_bd a ⟨le_rfl, haτ⟩).2
  have hMhazRev_nn : 0 ≤ MhazRev :=
    (hhazRev_bd (-τ) ⟨le_rfl, neg_le_neg haτ⟩).1.trans
      (hhazRev_bd (-τ) ⟨le_rfl, neg_le_neg haτ⟩).2
  let MξC : ℝ := cC⁻¹ * (1 + MhazC * (τ - a))
  let MξL : ℝ := cL⁻¹ * (1 + MhazRev * (τ - a))
  have hMξC_nn : 0 ≤ MξC :=
    mul_nonneg (inv_nonneg.mpr hcC.le)
      (add_nonneg zero_le_one (mul_nonneg hMhazC_nn (sub_nonneg.mpr haτ)))
  have hMξL_nn : 0 ≤ MξL :=
    mul_nonneg (inv_nonneg.mpr hcL.le)
      (add_nonneg zero_le_one (mul_nonneg hMhazRev_nn (sub_nonneg.mpr haτ)))
  have hξC_bd : ∀ ω, ∀ x ∈ Set.Icc a τ,
      |ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x ω| ≤ MξC := fun ω x hx ↦
    (measurable_and_abs_ltrcCenteredIntegral_le haτ hL hT hnot_meas hhazC_meas
      ((measurable_ltrcAtRiskProb P hL hT).inv) hhazC_bd
      (fun u hu ↦ by
        change |(ltrcAtRiskProb L T P u)⁻¹| ≤ cC⁻¹
        rw [abs_of_nonneg (inv_nonneg.mpr (hcC.trans_le (hyC_lb u hu)).le)]
        exact inv_anti₀ hcC (hyC_lb u hu)) hx).2 ω
  have hξL_bd : ∀ ω, ∀ x ∈ Set.Icc a τ,
      |ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P (fun _ ↦ true) hazRev
        (-τ) (-x) ω| ≤ MξL := fun ω x hx ↦ by
    have hx_neg : -x ∈ Set.Icc (-τ) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    have hb := (measurable_and_abs_ltrcCenteredIntegral_le (neg_le_neg haτ) hT.neg hL.neg
      (measurable_const : Measurable fun _ : Ω ↦ true) hhazRev_meas
      ((measurable_ltrcAtRiskProb P hT.neg hL.neg).inv) hhazRev_bd
      (fun u hu ↦ by
        change |(ltrcAtRiskProb (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P u)⁻¹| ≤ cL⁻¹
        rw [abs_of_nonneg (inv_nonneg.mpr (hcL.trans_le (hyRev_lb u hu)).le)]
        exact inv_anti₀ hcL (hyRev_lb u hu)) hx_neg).2 ω
    rw [ltrcSurvivalInfluence_def]
    convert hb using 2
    ring
  let SC : ℝ → ℝ := ltrcWindowSurvival a hazC
  let SL : ℝ → ℝ := fun x ↦ ltrcWindowSurvival (-τ) hazRev (-x)
  have hSC_bd : ∀ x ∈ Set.Icc a τ, |SC x| ≤ 1 := fun x hx ↦ by
    dsimp only [SC]; rw [ltrcWindowSurvival_def, ltrcCumHazard_def, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦ (hhazC_bd u ⟨hu.1, hu.2.trans hx.2⟩).1
  have hSL_bd : ∀ x ∈ Set.Icc a τ, |SL x| ≤ 1 := fun x hx ↦ by
    dsimp only [SL]; rw [ltrcWindowSurvival_def, ltrcCumHazard_def, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg (neg_le_neg hx.2) fun u hu ↦
      (hhazRev_bd u ⟨hu.1, hu.2.trans (neg_le_neg hx.1)⟩).1
  -- Step 2: Uniform rates for empirical survival and empirical influence components
  obtain ⟨hSC_rate, _⟩ := ltrc_censoring_pl_asymptotics haτ hcC hLy hL hT hδ
    hhazC_meas hhazC_bd hyC_lb hLipL hLipT hA3C hEarlyC
  obtain ⟨hSL_rate, _⟩ := ltrc_lyndenBell_asymptotics haτ hcL hLy hL hT
    hhazRev_meas hhazRev_bd hyRev_lb hLipNegT hLipNegL hA3Rev hEarlyRev
  let εS : ℝ := ε / (8 * (MξC + MξL + 1))
  have hεS : 0 < εS := by positivity
  have hlim1 := hSC_rate.tendsto_uniform_in_prob (by norm_num : (0 : ℝ) < 7 / 24) hεS
  have hlim2 := hSL_rate.tendsto_uniform_in_prob (by norm_num : (0 : ℝ) < 7 / 24) hεS
  have hlim3 := tendsto_uniform_ltrcEmpInfluence haτ hcC hLy hL hT hnot_meas hhazC_meas
    hhazC_bd hyC_lb hLipL hLipT hA3C (ε / 4) (by positivity)
  have hlim4 := tendsto_uniform_ltrcEmpInfluence (neg_le_neg haτ) hcL hLy hT.neg hL.neg
    measurable_const hhazRev_meas hhazRev_bd hyRev_lb hLipNegT hLipNegL hA3Rev
    (ε / 4) (by positivity)
  -- Step 3: Four-event union bound and bilinear product perturbation
  rw [Metric.tendsto_atTop] at hlim1 hlim2 hlim3 hlim4 ⊢
  intro δ₀ hδ₀
  obtain ⟨N₁, hN₁⟩ := hlim1 (δ₀ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hlim2 (δ₀ / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := hlim3 (δ₀ / 4) (by positivity)
  obtain ⟨N₄, hN₄⟩ := hlim4 (δ₀ / 4) (by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
  let B₁ : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ Set.Icc a τ,
    |ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x - SC x| ≤ εS}
  let B₂ : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ Set.Icc a τ,
    |lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x - SL x| ≤ εS}
  let B₃ : Set (Fin n → Ω) := {z | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
    |ltrcEmpInfluence L T (fun ω' ↦ !δ ω') a z (z k) x -
      ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x (z k)| ≤ ε / 4}
  let B₄ : Set (Fin n → Ω) := {z | ¬ ∀ k : Fin n, ∀ u ∈ Set.Icc (-τ) (-a),
    |ltrcEmpInfluence (-T) (-L) (fun _ ↦ true) (-τ) z (z k) u -
      ltrcSurvivalInfluence (-T) (-L) P (fun _ ↦ true) hazRev
        (-τ) u (z k)| ≤ ε / 4}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
        |ltrcProductWeightEmpInfluence L T δ a τ z (z k) x -
          ltrcProductWeightInfluence L T P δ hazC hazRev a τ (z k) x| ≤ ε} ⊆
      (B₁ ∪ B₂) ∪ (B₃ ∪ B₄) := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or, not_or] at hnot
    have h1ok : ∀ x ∈ Set.Icc a τ,
        |ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k))
          (fun k ↦ δ (z k)) x - SC x| ≤ εS := by by_contra hb; exact hnot.1.1 hb
    have h2ok : ∀ x ∈ Set.Icc a τ,
        |lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x - SL x| ≤ εS := by
      by_contra hb; exact hnot.1.2 hb
    have h3ok : ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
        |ltrcEmpInfluence L T (fun ω' ↦ !δ ω') a z (z k) x -
          ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x (z k)| ≤ ε / 4 := by
      by_contra hb; exact hnot.2.1 hb
    have h4ok : ∀ k : Fin n, ∀ u ∈ Set.Icc (-τ) (-a),
        |ltrcEmpInfluence (-T) (-L) (fun _ ↦ true) (-τ) z (z k) u -
          ltrcSurvivalInfluence (-T) (-L) P (fun _ ↦ true) hazRev
            (-τ) u (z k)| ≤ ε / 4 := by
      by_contra hb; exact hnot.2.2 hb
    refine hz fun k x hx ↦ ?_
    have hx_neg : -x ∈ Set.Icc (-τ) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    set SChat := ltrcCensoringProductLimit (fun k ↦ L (z k)) (fun k ↦ T (z k)) (fun k ↦ δ (z k)) x
    set SLhat := lyndenBellLeftLim (fun k ↦ L (z k)) (fun k ↦ T (z k)) x
    set ξChat := ltrcEmpInfluence L T (fun ω' ↦ !δ ω') a z (z k) x
    set ξC := ltrcSurvivalInfluence L T P (fun ω' ↦ !δ ω') hazC a x (z k)
    set ξLhat :=
      ltrcEmpInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') (fun _ ↦ true) (-τ) z (z k) (-x)
    set ξL := ltrcSurvivalInfluence (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P (fun _ ↦ true) hazRev
      (-τ) (-x) (z k)
    have hSChat_bd : |SChat| ≤ 1 := by
      dsimp only [SChat]
      rw [ltrcCensoringProductLimit_def, abs_of_nonneg (ltrcProductLimit_nonneg _ _ _ _)]
      exact ltrcProductLimit_le_one _ _ _ _
    have hSLhat_bd : |SLhat| ≤ 1 := by
      dsimp only [SLhat]
      rw [lyndenBellLeftLim_def, abs_of_nonneg (ltrcProductLimit_nonneg _ _ _ _)]
      exact ltrcProductLimit_le_one _ _ _ _
    have hterm1 : |-SLhat * (SChat * ξChat) - -SL x * (SC x * ξC)| ≤ ε / 2 :=
      abs_neg_mul_mul_sub_le hSLhat_bd hSChat_bd (hSC_bd x hx) (h2ok x hx) (h1ok x hx)
        (h3ok k x hx) (hξC_bd (z k) x hx) hMξL_nn hε
    have hterm2 : |-SChat * (SLhat * ξLhat) - -SC x * (SL x * ξL)| ≤ ε / 2 :=
      abs_neg_mul_mul_sub_le hSChat_bd hSLhat_bd (hSL_bd x hx)
        (by simpa only [εS, add_comm MξC MξL] using h1ok x hx)
        (by simpa only [εS, add_comm MξC MξL] using h2ok x hx)
        (h4ok k (-x) hx_neg) (hξL_bd (z k) x hx) hMξC_nn hε
    rw [ltrcProductWeightEmpInfluence_def, ltrcProductWeightInfluence_def]
    have hsplit_all :
        (-SLhat * (SChat * ξChat) + -SChat * (SLhat * ξLhat)) -
          (-SL x * (SC x * ξC) + -SC x * (SL x * ξL)) =
        (-SLhat * (SChat * ξChat) - -SL x * (SC x * ξC)) +
          (-SChat * (SLhat * ξLhat) - -SC x * (SL x * ξL)) := by ring
    change |(-SLhat * (SChat * ξChat) + -SChat * (SLhat * ξLhat)) -
      (-SL x * (SC x * ξC) + -SC x * (SL x * ξL))| ≤ ε
    rw [hsplit_all]
    exact (abs_add_le _ _).trans (by linarith)
  have h1 := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have h2 := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have h3 := hN₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h4 := hN₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 h2 h3 h4 ⊢
  let Pn := Measure.pi fun _ : Fin n ↦ P
  calc Pn.real _
      ≤ Pn.real ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) := measureReal_mono hsub (measure_ne_top Pn _)
    _ ≤ Pn.real (B₁ ∪ B₂) + Pn.real (B₃ ∪ B₄) := measureReal_union_le _ _
    _ ≤ (Pn.real B₁ + Pn.real B₂) + (Pn.real B₃ + Pn.real B₄) :=
        add_le_add (measureReal_union_le B₁ B₂) (measureReal_union_le B₃ B₄)
    _ < δ₀ := by linarith

end EmpiricalInfluence

end PaperLib.Statistics.Survival
