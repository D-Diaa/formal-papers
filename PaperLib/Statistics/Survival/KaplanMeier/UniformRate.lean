/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import PaperLib.Probability.Concentration.StochasticLittleO
public import PaperLib.Statistics.Survival.CompetingRisks
public import PaperLib.Statistics.Survival.KaplanMeier.Basic

import PaperLib.Probability.Concentration.KolmogorovSmirnovRate
import PaperLib.Statistics.Survival.KaplanMeier.NelsonAalenRate

/-!
# Uniform `O_P(n^{-1/2})` Rate for the Kaplan–Meier Estimator and Its Reciprocal

Establishes the Gill / Breslow–Crowley uniform `O_P(n_k^{-1/2})` convergence rate and `o_P(1)`
uniform consistency for the Kaplan–Meier product-limit survival estimator on `(-∞, τ]` under
independent right censoring, the high-probability positive lower bound at horizon `τ`, the
uniform `O_P(1)` boundedness and `O_P(n_k^{-1/2})` convergence rate for the reciprocal
Kaplan–Meier estimator on `(-∞, τ]` and `[0, τ]`, and a concrete `[0, 1]` uniform independent
censoring witness. All results are proved unconditionally under standard Lean axioms.

## Main results

- `ProbabilityTheory.isBigOInProbability_sup_kaplanMeier_sub_survivalFun`,
  `ProbabilityTheory.isLittleOInProbability_sup_kaplanMeier_sub_survivalFun`,
  `ProbabilityTheory.eventually_measureReal_kaplanMeier_lt_half_lt`: Gill / Breslow–Crowley
  uniform `O_P(n_k^{-1/2})` rate, `o_P(1)` consistency, and high-probability positive lower bound
  for the Kaplan–Meier estimator on `(-∞, τ]`.
- `ProbabilityTheory.abs_inv_kaplanMeier_sub_inv_survivalFun_le`,
  `ProbabilityTheory.isBigOInProbability_sup_inv_kaplanMeier`,
  `ProbabilityTheory.isBigOInProbability_sup_inv_kaplanMeier_sub`,
  `ProbabilityTheory.isBigOInProbability_sup_Icc_inv_kaplanMeier_sub`: deterministic reciprocal
  Lipschitz inequality, uniform `O_P(1)` boundedness, and `O_P(n_k^{-1/2})` convergence rate for
  the reciprocal Kaplan–Meier estimator on `(-∞, τ]` and `[0, τ]`.
- `ProbabilityTheory.exists_uniformUnitMeasure_kaplanMeier_uniformRate_witness`: concrete
  `[0, 1]` uniform independent censoring witness for the Kaplan–Meier and reciprocal uniform rate
  theorems.

## References

- N. E. Breslow and J. J. Crowley, *A Large Sample Study of the Life Table and Product Limit
  Estimates Under Random Censorship*, Ann. Statist. 2 (1974), 437–453,
  doi:10.1214/aos/1176342705.
- R. D. Gill, *Censoring and Stochastic Integrals*, Statist. Neerlandica 34 (1980), 124,
  doi:10.1111/j.1467-9574.1980.tb00692.x.
- P. K. Andersen, Ø. Borgan, R. D. Gill, and N. Keiding, *Statistical Models Based on Counting
  Processes*, Springer Series in Statistics, Springer, New York, 1993,
  doi:10.1007/978-1-4612-4348-9.

## Tags

survival analysis, Kaplan-Meier estimator, uniform convergence, right censoring
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have haux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| :=
    fun {u v} hu huv ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))), abs_sub_comm u v,
        abs_of_nonneg (sub_nonneg.mpr huv),
        show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
          rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
      nlinarith [Real.exp_pos (-u), Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0),
        Real.add_one_le_exp (-(v - u)),
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith : -(v - u) ≤ 0))]
  rcases le_total a b with hab | hba
  · exact haux ha hab
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]; exact haux hb hba

private lemma inv_kaplanMeier_le_card_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    (kaplanMeier t δ x)⁻¹ ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  let m : ℕ := Fintype.card ι
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  rcases eq_or_lt_of_le (kaplanMeier_nonneg t δ x) with h0 | hpos
  · rw [← h0, inv_zero]; positivity
  · let F : Finset ℝ := (eventTimeFinset t δ).filter (· ≤ x)
    have hcard_le : F.card ≤ m := (Finset.card_filter_le _ _).trans (by
      rw [eventTimeFinset_def]; exact Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hfac_ge : ∀ u ∈ F, (m : ℝ)⁻¹ ≤ 1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) := by
      intro u hu
      have hYr_pos : (0 : ℝ) < atRiskCount t u :=
        Nat.cast_pos.mpr (atRiskCount_pos_of_mem_eventTimeFinset (Finset.mem_filter.mp hu).1)
      have hd_lt : eventCountAt t δ u < atRiskCount t u :=
        lt_of_le_of_ne (eventCountAt_le_atRiskCount t δ u) fun heq ↦ hpos.ne' (by
          rw [kaplanMeier_def]
          exact Finset.prod_eq_zero hu (by rw [heq, div_self hYr_pos.ne', sub_self]))
      have hdiff_ge : (1 : ℝ) ≤ (atRiskCount t u : ℝ) - eventCountAt t δ u := by
        have : (eventCountAt t δ u : ℝ) + 1 ≤ atRiskCount t u := mod_cast hd_lt; linarith
      calc (m : ℝ)⁻¹ ≤ (atRiskCount t u : ℝ)⁻¹ :=
            inv_anti₀ hYr_pos (Nat.cast_le.mpr (atRiskCount_le_card t u))
        _ ≤ ((atRiskCount t u : ℝ) - eventCountAt t δ u) / (atRiskCount t u : ℝ) := by
            rw [← one_div]; exact div_le_div_of_nonneg_right hdiff_ge hYr_pos.le
        _ = 1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) := by field_simp [hYr_pos.ne']
    have hprod_ge : ((m : ℝ) ^ m)⁻¹ ≤ kaplanMeier t δ x := by
      rw [kaplanMeier_def, show (eventTimeFinset t δ).filter (· ≤ x) = F from rfl, ← inv_pow]
      calc ((m : ℝ)⁻¹) ^ m ≤ ((m : ℝ)⁻¹) ^ F.card :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hm1) hcard_le
        _ = ∏ _u ∈ F, (m : ℝ)⁻¹ := (Finset.prod_const _).symm
        _ ≤ ∏ u ∈ F, (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) := by
            gcongr with u hu; exact hfac_ge u hu
    exact inv_le_of_inv_le₀ (by positivity) hprod_ge

private lemma abs_kaplanMeier_sub_survivalFun_le_one {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (δ : ι → Bool) (μT : Measure ℝ) (x : ℝ) :
    |kaplanMeier t δ x - survivalFun μT x| ≤ 1 := by
  have hk0 := kaplanMeier_nonneg t δ x
  have hk1 := kaplanMeier_le_one t δ x
  have hs0 := survivalFun_nonneg μT x
  have hs1 := survivalFun_le_one μT x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_km_diff {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool)
    (μT : Measure ℝ) (τ : ℝ) :
    BddAbove ((fun x : ℝ ↦ |kaplanMeier t δ x - survivalFun μT x|) '' Set.Iic τ) :=
  ⟨1, by rintro _ ⟨x, _, rfl⟩; exact abs_kaplanMeier_sub_survivalFun_le_one t δ μT x⟩

private lemma bddAbove_inv_km {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ)
    (δ : ι → Bool) (τ : ℝ) :
    BddAbove ((fun x : ℝ ↦ (kaplanMeier t δ x)⁻¹) '' Set.Iic τ) :=
  ⟨(Fintype.card ι : ℝ) ^ Fintype.card ι, by
    rintro _ ⟨x, _, rfl⟩; exact inv_kaplanMeier_le_card_pow t δ x⟩

private lemma abs_inv_kaplanMeier_sub_inv_survivalFun_le_card_pow {ι : Type*} [Fintype ι]
    [Nonempty ι] (t : ι → ℝ) (δ : ι → Bool) (μT : Measure ℝ) {τ x : ℝ}
    (hSτ : 0 < survivalFun μT τ) (hx : x ≤ τ) :
    |(kaplanMeier t δ x)⁻¹ - (survivalFun μT x)⁻¹| ≤
      (Fintype.card ι : ℝ) ^ Fintype.card ι + (survivalFun μT τ)⁻¹ := by
  have h1 := inv_kaplanMeier_le_card_pow t δ x
  have h2 := inv_anti₀ hSτ (antitone_survivalFun μT hx)
  have hk0 := inv_nonneg.mpr (kaplanMeier_nonneg t δ x)
  have hs0 := inv_nonneg.mpr (survivalFun_nonneg μT x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_inv_km_diff {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ)
    (δ : ι → Bool) (μT : Measure ℝ) {τ : ℝ} (hSτ : 0 < survivalFun μT τ) :
    BddAbove ((fun x : ℝ ↦ |(kaplanMeier t δ x)⁻¹ - (survivalFun μT x)⁻¹|) '' Set.Iic τ) :=
  ⟨(Fintype.card ι : ℝ) ^ Fintype.card ι + (survivalFun μT τ)⁻¹, by
    rintro _ ⟨x, hx, rfl⟩
    exact abs_inv_kaplanMeier_sub_inv_survivalFun_le_card_pow t δ μT hSτ hx⟩

private lemma abs_sSup_Iic_le {f : ℝ → ℝ} {τ C : ℝ}
    (hbdd : BddAbove (f '' Set.Iic τ)) (hfτ : 0 ≤ f τ) (h : ∀ x ≤ τ, f x ≤ C) :
    |sSup (f '' Set.Iic τ)| ≤ C := by
  rw [abs_of_nonneg (hfτ.trans (le_csSup hbdd ⟨τ, le_rfl, rfl⟩))]
  exact csSup_le ⟨f τ, τ, le_rfl, rfl⟩ fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ h x hx

private lemma measureReal_inv_sqrt_small_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Ω → ℝ} {R M B : ℝ} (hsmall : Real.sqrt (n : ℝ) < R)
    (hBM : max B 0 * (R + 1) ≤ M) (hX : ∀ ω, |X ω| ≤ B) :
    P.real {ω | M * |(Real.sqrt (n : ℝ))⁻¹| < |X ω|} = 0 := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : 1 ≤ (R + 1) * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hsqrt_pos]; linarith
  have hemp : {ω : Ω | M * |(Real.sqrt (n : ℝ))⁻¹| < |X ω|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hlt ↦ by
      rw [mem_ofPred_eq, abs_of_pos (inv_pos.mpr hsqrt_pos)] at hlt
      have hbd := (hX ω).trans ((le_max_left _ _).trans ((le_mul_of_one_le_right
        (le_max_right _ _) h1).trans ((by ring : max B 0 * ((R + 1) * (Real.sqrt (n : ℝ))⁻¹) =
          (max B 0 * (R + 1)) * (Real.sqrt (n : ℝ))⁻¹).trans_le
            (mul_le_mul_of_nonneg_right hBM (inv_nonneg.mpr hsqrt_pos.le)))))
      linarith
  rw [hemp, measureReal_empty]

private lemma isBigOInProbability_of_eventually_tail_and_bdd {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    {X : ∀ k, Ω k → ℝ} {r : ℕ → ℝ} (K₀ : ℕ) {M₀ ε : ℝ}
    (hM₀ : 0 ≤ M₀) (hr : ∀ k, 0 < r k) {B : ℕ → ℝ} (hB_nn : ∀ k, 0 ≤ B k)
    (hB : ∀ k < K₀, ∀ ω, |X k ω| ≤ B k)
    (htail : ∀ k ≥ K₀, (P k).real {ω | M₀ * r k < |X k ω|} ≤ ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, (P k).real {ω | M * |r k| < |X k ω|} ≤ ε := by
  let B_fin : ℝ := ∑ j ∈ Finset.range K₀, B j / r j
  let M : ℝ := M₀ + B_fin + 1
  have hB_fin : 0 ≤ B_fin := Finset.sum_nonneg fun j _ ↦ div_nonneg (hB_nn j) (hr j).le
  refine ⟨M, by positivity, fun k ↦ ?_⟩
  rcases le_or_gt K₀ k with hk | hk
  · refine (measureReal_mono fun ω hω ↦ ?_).trans (htail k hk)
    rw [abs_of_pos (hr k)] at hω
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (hr k).le) hω
  · have hemp : {ω : Ω k | M * |r k| < |X k ω|} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hdiv := (div_le_iff₀ (hr k)).mp (Finset.single_le_sum (f := fun j ↦ B j / r j)
        (fun j _ ↦ div_nonneg (hB_nn j) (hr j).le) (Finset.mem_range.mpr hk))
      rw [abs_of_pos (hr k)]
      exact (hB k hk ω).trans (hdiv.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [M]; linarith) (hr k).le))
    rw [hemp, measureReal_empty]; exact measureReal_nonneg.trans (htail K₀ le_rfl)

private lemma measureReal_two_tail_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E A B : Set Ω} {p : Ω → Prop} {ε : ℝ}
    (hp : ∀ᵐ ω ∂P, p ω) (hsub : ∀ ω, ω ∈ E → p ω → ω ∈ A ∪ B)
    (hA : P.real A ≤ ε / 2) (hB : P.real B ≤ ε / 2) : P.real E ≤ ε := by
  classical
  have hnull : P.real {ω | ¬p ω} = 0 := by simp [Measure.real, ae_iff.mp hp]
  exact ((measureReal_mono (s₂ := (A ∪ B) ∪ {ω | ¬p ω}) fun ω hω ↦
    if h : p ω then Or.inl (hsub ω hω h) else Or.inr h).trans
    (measureReal_union_le (A ∪ B) {ω | ¬p ω})).trans
    (by linarith [measureReal_union_le (μ := P) A B])

/-- **Gill / Breslow–Crowley uniform `O_P(n_k^{-1/2})` rate for the Kaplan–Meier estimator.**
Under independent right censoring with atomless survival law `μT` and positive horizon at-risk
mass `0 < survivalFun μT τ * μC.real (Set.Ici τ)`, the supremum error of `kaplanMeier` on
`(-∞, τ]` satisfies `sup_{x ≤ τ} |kaplanMeier(x) - survivalFun μT x| = O_P(n_k^{-1/2})`. -/
theorem isBigOInProbability_sup_kaplanMeier_sub_survivalFun
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun x : ℝ ↦
        |kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
            (fun i ↦ eventIndicator (T k i) (C k i) ω) x -
          survivalFun μT x|) '' Set.Iic τ))
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := fun ε hε ↦ by
  -- Step 1: Set up the reflected minimum law and obtain Nelson–Aalen and KS tail constants.
  let Yτ : ℝ := survivalFun μT τ * μC.real (Set.Ici τ)
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  let gZ : ℝ × ℝ → ℝ := fun q ↦ -min q.1 q.2
  have hgZ : Measurable gZ := (measurable_fst.min measurable_snd).neg
  let νZ : Measure ℝ := (μT.prod μC).map (fun q : ℝ × ℝ ↦ min q.1 q.2)
  let νZneg : Measure ℝ := (μT.prod μC).map gZ
  have hνZneg_eq : νZneg = νZ.map Neg.neg :=
    (Measure.map_map measurable_neg (measurable_fst.min measurable_snd)).symm
  have hνZneg_prob : IsProbabilityMeasure νZneg :=
    ⟨by rw [Measure.map_apply hgZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hνZ_prob : IsProbabilityMeasure νZ :=
    ⟨by rw [Measure.map_apply (measurable_fst.min measurable_snd) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  obtain ⟨M_na, _, htail_na⟩ :=
    isBigOInProbability_sup_nelsonAalen_sub_cumHazardFun μT μC hn h_indep_pairs h_indep_TC
      h_law_T h_law_C hτ (ε / 2) (half_pos hε)
  obtain ⟨MZ, _, htailZ⟩ := exists_kolmogorovSmirnovDist_tail_le (half_pos hε)
  let R₁ : ℝ := max (2 * MZ / Yτ) (Real.sqrt (2 / Yτ))
  let M : ℝ := M_na + 2 / Yτ ^ 2 + max (1 : ℝ) 0 * (R₁ + 1) + 1
  refine ⟨M, by positivity, fun k ↦ ?_⟩
  let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
  have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
  have hsqrt_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr hnk_pos
  rcases le_or_gt R₁ (Real.sqrt (n k : ℝ)) with hlarge | hsmall
  · -- Step 2: For large n_k, combine the no-ties Breslow gap and Nelson–Aalen rate.
    have hnk_Y : 2 / Yτ ≤ n k := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hlarge) 2
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt hnk_pos.le] at hsq
    refine measureReal_two_tail_union_le (ae_no_uncensored_ties (h_indep_pairs k) (h_law_T k))
      (fun ω hω hties ↦ ?_) (htail_na k)
      (htailZ (P k) νZneg (hn k) ((h_indep_pairs k).comp (fun _ ↦ gZ) fun _ ↦ hgZ)
        (map_pair_comp_hasLaw (h_indep_TC k) (h_law_T k) (h_law_C k) hgZ))
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    let tω := fun i ↦ censoredTime (T k i) (C k i) ω
    let δω := fun i ↦ eventIndicator (T k i) (C k i) ω
    have hZ_le : kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -tω i) : Measure ℝ)
        (νZ.map Neg.neg) ≤ MZ * (Real.sqrt (n k : ℝ))⁻¹ := by
      simpa only [gZ, Function.comp_def, tω, censoredTime_apply, ← hνZneg_eq] using hnot.2
    have hks_τ : |(n k : ℝ)⁻¹ * (atRiskCount tω τ : ℝ) - Yτ| ≤
        MZ * (Real.sqrt (n k : ℝ))⁻¹ := by
      have hb := abs_atRiskCount_div_card_sub_le_kolmogorovSmirnovDist tω νZ τ
      rw [Fintype.card_fin, map_min_measureReal_Ici] at hb; exact hb.trans hZ_le
    have hYhat_ge : (n k : ℝ) * (Yτ / 2) ≤ atRiskCount tω τ := by
      have hMZ_le : MZ * (Real.sqrt (n k : ℝ))⁻¹ ≤ Yτ / 2 := by
        have hR := (le_max_left _ _).trans hlarge
        rw [div_le_iff₀ (show (0 : ℝ) < Yτ from hτ), mul_comm] at hR
        rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
      have hmul := mul_le_mul_of_nonneg_left
        (show Yτ / 2 ≤ (n k : ℝ)⁻¹ * (atRiskCount tω τ : ℝ) by linarith [(abs_le.mp hks_τ).1])
        hnk_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnk_pos.ne', one_mul] at hmul
    have hY_one : 1 ≤ atRiskCount tω τ := by
      have h1_r : (1 : ℝ) ≤ atRiskCount tω τ := by
        have := mul_le_mul_of_nonneg_right hnk_Y (half_pos hτ).le
        have hc : (2 / Yτ) * (Yτ / 2) = 1 := by field_simp [(show Yτ ≠ 0 from hτ.ne')]
        linarith
      exact_mod_cast h1_r
    have hbd := abs_sSup_Iic_le (bddAbove_km_diff tω δω μT τ) (abs_nonneg _)
      (C := (M_na + 2 / Yτ ^ 2) * (Real.sqrt (n k : ℝ))⁻¹) fun x hx ↦ by
        have hgap := abs_exp_neg_nelsonAalen_sub_kaplanMeier_le_of_no_ties hties hY_one hx
        rw [Fintype.card_fin] at hgap
        have hgap_le : (n k : ℝ) / (2 * (atRiskCount tω τ : ℝ) ^ 2) ≤
            (2 / Yτ ^ 2) * (Real.sqrt (n k : ℝ))⁻¹ := by
          have hden := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hYhat_ge 2) (by positivity : (0 : ℝ) ≤ 2)
          have h1 : (n k : ℝ) / (2 * (atRiskCount tω τ : ℝ) ^ 2) ≤
              (2 / Yτ ^ 2) * (n k : ℝ)⁻¹ :=
            (div_le_div_of_nonneg_left hnk_pos.le (by positivity) hden).trans_eq
              (by field_simp [hnk_pos.ne', hτ.ne'])
          have hinv := inv_anti₀ hsqrt_pos (show Real.sqrt (n k : ℝ) ≤ n k by
            nlinarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (hn k)),
              Real.mul_self_sqrt hnk_pos.le])
          exact h1.trans (mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 / Yτ ^ 2))
        have hexp_diff : |Real.exp (-nelsonAalen tω δω x) - survivalFun μT x| ≤
            M_na * (Real.sqrt (n k : ℝ))⁻¹ := by
          rw [survivalFun_eq_exp_neg_cumHazardFun (hS_pos.trans_le (antitone_survivalFun μT hx))]
          have hbdd_na := bddAbove_Iic_abs_nelsonAalen_sub_cumHazardFun tω δω μT hS_pos
          have hna_top := hnot.1; rw [abs_of_pos (inv_pos.mpr hsqrt_pos)] at hna_top
          exact ((abs_exp_neg_sub_exp_neg_le (nelsonAalen_nonneg _ _ x)
            (cumHazardFun_nonneg μT x)).trans (le_csSup hbdd_na ⟨x, hx, rfl⟩)).trans
            ((le_abs_self _).trans hna_top)
        have htri := abs_sub_le (kaplanMeier tω δω x)
          (Real.exp (-nelsonAalen tω δω x)) (survivalFun μT x)
        have hgap' : |kaplanMeier tω δω x - Real.exp (-nelsonAalen tω δω x)| ≤
            (2 / Yτ ^ 2) * (Real.sqrt (n k : ℝ))⁻¹ := by
          rw [abs_sub_comm]; exact hgap.trans hgap_le
        exact (htri.trans (add_le_add hgap' hexp_diff)).trans_eq (by ring)
    simp only [mem_ofPred_eq, abs_of_pos (inv_pos.mpr hsqrt_pos)] at hω
    linarith [mul_le_mul_of_nonneg_right (show M_na + 2 / Yτ ^ 2 ≤ M by
      dsimp only [M]; linarith [show 0 ≤ max (1 : ℝ) 0 * (R₁ + 1) + 1 by positivity])
      (inv_nonneg.mpr hsqrt_pos.le)]
  · -- Step 3: Absorb small sample sizes via the deterministic unit supremum bound.
    refine (measureReal_inv_sqrt_small_zero (hn k) hsmall
      (show max (1 : ℝ) 0 * (R₁ + 1) ≤ M by
        dsimp only [M]; linarith [show 0 ≤ M_na + 2 / Yτ ^ 2 + 1 by positivity])
      fun ω ↦ abs_sSup_Iic_le (bddAbove_km_diff _ _ μT τ) (abs_nonneg _) (C := 1) fun x _ ↦
        abs_kaplanMeier_sub_survivalFun_le_one _ _ μT x).trans_le hε.le

/-- **Uniform `o_P(1)` consistency of the Kaplan–Meier estimator on `(-∞, τ]`.** -/
theorem isLittleOInProbability_sup_kaplanMeier_sub_survivalFun
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hn_top : Tendsto n atTop atTop)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    IsLittleOInProbability P
      (fun k ω ↦ sSup ((fun x : ℝ ↦
        |kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
            (fun i ↦ eventIndicator (T k i) (C k i) ω) x -
          survivalFun μT x|) '' Set.Iic τ))
      (fun _ ↦ 1) :=
  (isBigOInProbability_sup_kaplanMeier_sub_survivalFun μT μC hn h_indep_pairs h_indep_TC
    h_law_T h_law_C hτ).isLittleOInProbability_one_of_tendsto_zero
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_top)))

/-- **High-probability positive lower bound for `kaplanMeier` at horizon `τ`.**
Whenever `n_k → ∞` and `0 < survivalFun μT τ * μC.real (Set.Ici τ)`, for every `ε > 0` there
exists `K₀` such that `P_k(kaplanMeier(τ) < survivalFun μT τ / 2) < ε` for all `k ≥ K₀`. -/
theorem eventually_measureReal_kaplanMeier_lt_half_lt
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hn_top : Tendsto n atTop atTop)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      (P k).real {ω | kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
        (fun i ↦ eventIndicator (T k i) (C k i) ω) τ < survivalFun μT τ / 2} < ε := by
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  have hcons := (isLittleOInProbability_one_iff P _).mp
    (isLittleOInProbability_sup_kaplanMeier_sub_survivalFun μT μC hn hn_top h_indep_pairs
      h_indep_TC h_law_T h_law_C hτ) (survivalFun μT τ / 3) (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hcons) ε hε)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hk0 := hK₀ k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk0
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hk0
  have hlt : kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
      (fun i ↦ eventIndicator (T k i) (C k i) ω) τ < survivalFun μT τ / 2 := hω
  have hbdd := bddAbove_km_diff (fun i ↦ censoredTime (T k i) (C k i) ω)
    (fun i ↦ eventIndicator (T k i) (C k i) ω) μT τ
  have hpt : survivalFun μT τ / 3 < |kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
      (fun i ↦ eventIndicator (T k i) (C k i) ω) τ - survivalFun μT τ| := by
    linarith [neg_le_abs (kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
      (fun i ↦ eventIndicator (T k i) (C k i) ω) τ - survivalFun μT τ)]
  exact lt_of_lt_of_le (hpt.trans_le (le_csSup hbdd ⟨τ, le_rfl, rfl⟩)) (le_abs_self _)

/-- Deterministic Lipschitz bound for the reciprocal Kaplan–Meier error on `(-∞, τ]` whenever
`survivalFun μT τ / 2 ≤ kaplanMeier t δ τ`. -/
theorem abs_inv_kaplanMeier_sub_inv_survivalFun_le
    {ι : Type*} [Fintype ι] {t : ι → ℝ} {δ : ι → Bool}
    (μT : Measure ℝ) {τ x : ℝ}
    (hSτ : 0 < survivalFun μT τ) (hkm : survivalFun μT τ / 2 ≤ kaplanMeier t δ τ)
    (hx : x ≤ τ) :
    |(kaplanMeier t δ x)⁻¹ - (survivalFun μT x)⁻¹| ≤
      (2 / survivalFun μT τ ^ 2) * |kaplanMeier t δ x - survivalFun μT x| := by
  have hSx_ge := antitone_survivalFun μT hx
  have hSx_pos := hSτ.trans_le hSx_ge
  have hKMx_ge := hkm.trans (antitone_kaplanMeier t δ hx)
  have hKMx_pos : 0 < kaplanMeier t δ x := by linarith
  have hden_ge : survivalFun μT τ ^ 2 / 2 ≤ kaplanMeier t δ x * survivalFun μT x := by
    have := mul_le_mul hKMx_ge hSx_ge hSτ.le (by positivity); linarith
  rw [inv_sub_inv hKMx_pos.ne' hSx_pos.ne', abs_div, abs_sub_comm,
    abs_of_pos (mul_pos hKMx_pos hSx_pos)]
  exact ((div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge).trans_eq (by ring))

/-- **Uniform `O_P(1)` boundedness of the reciprocal Kaplan–Meier estimator on `(-∞, τ]`.** -/
theorem isBigOInProbability_sup_inv_kaplanMeier
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hn_top : Tendsto n atTop atTop)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun x : ℝ ↦
        (kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
          (fun i ↦ eventIndicator (T k i) (C k i) ω) x)⁻¹) '' Set.Iic τ))
      (fun _ ↦ 1) := fun ε hε ↦ by
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  obtain ⟨K₀, hK₀⟩ := eventually_measureReal_kaplanMeier_lt_half_lt μT μC hn hn_top
    h_indep_pairs h_indep_TC h_law_T h_law_C hτ hε
  refine isBigOInProbability_of_eventually_tail_and_bdd K₀ (M₀ := 2 / survivalFun μT τ)
    (by positivity) (fun _ ↦ zero_lt_one) (B := fun k ↦ (n k : ℝ) ^ n k) (fun k ↦ by positivity)
    (fun k _ ω ↦ ?_) (fun k hk ↦ ?_)
  · let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
    let tω := fun i ↦ censoredTime (T k i) (C k i) ω
    let δω := fun i ↦ eventIndicator (T k i) (C k i) ω
    exact abs_sSup_Iic_le (by simpa only [Fintype.card_fin] using bddAbove_inv_km tω δω τ)
      (inv_nonneg.mpr (kaplanMeier_nonneg tω δω τ)) fun x _ ↦ by
        simpa only [Fintype.card_fin] using inv_kaplanMeier_le_card_pow tω δω x
  · refine (measureReal_mono fun ω hω ↦ ?_).trans (hK₀ k hk).le
    by_contra hge; simp only [mem_ofPred_eq, not_lt] at hge
    let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
    let tω := fun i ↦ censoredTime (T k i) (C k i) ω
    let δω := fun i ↦ eventIndicator (T k i) (C k i) ω
    have hbd := abs_sSup_Iic_le (bddAbove_inv_km tω δω τ)
      (inv_nonneg.mpr (kaplanMeier_nonneg tω δω τ)) (C := 2 / survivalFun μT τ) fun x hx ↦
        (inv_anti₀ (half_pos hS_pos) (hge.trans (antitone_kaplanMeier tω δω hx))).trans_eq
          (by ring)
    change (2 / survivalFun μT τ) * 1 <
      |sSup ((fun x ↦ (kaplanMeier tω δω x)⁻¹) '' Set.Iic τ)| at hω
    linarith

/-- **Gill / Breslow–Crowley uniform `O_P(n_k^{-1/2})` rate for the reciprocal Kaplan–Meier
estimator on `(-∞, τ]`.** -/
theorem isBigOInProbability_sup_inv_kaplanMeier_sub
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hn_top : Tendsto n atTop atTop)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun x : ℝ ↦
        |(kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
            (fun i ↦ eventIndicator (T k i) (C k i) ω) x)⁻¹ -
          (survivalFun μT x)⁻¹|) '' Set.Iic τ))
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := fun ε hε ↦ by
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  obtain ⟨M₁, _, htail_km⟩ :=
    isBigOInProbability_sup_kaplanMeier_sub_survivalFun μT μC hn h_indep_pairs h_indep_TC
      h_law_T h_law_C hτ (ε / 2) (half_pos hε)
  obtain ⟨K₀, hK₀⟩ := eventually_measureReal_kaplanMeier_lt_half_lt μT μC hn hn_top
    h_indep_pairs h_indep_TC h_law_T h_law_C hτ (half_pos hε)
  refine isBigOInProbability_of_eventually_tail_and_bdd K₀ (M₀ := (2 / survivalFun μT τ ^ 2) * M₁)
    (by positivity) (fun k ↦ inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn k))))
    (B := fun k ↦ (n k : ℝ) ^ n k + (survivalFun μT τ)⁻¹) (fun k ↦ by positivity)
    (fun k _ ω ↦ ?_) (fun k hk ↦ ?_)
  · let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
    let tω := fun i ↦ censoredTime (T k i) (C k i) ω
    let δω := fun i ↦ eventIndicator (T k i) (C k i) ω
    exact abs_sSup_Iic_le (bddAbove_inv_km_diff tω δω μT hS_pos) (abs_nonneg _) fun x hx ↦ by
      simpa only [Fintype.card_fin] using
        abs_inv_kaplanMeier_sub_inv_survivalFun_le_card_pow tω δω μT hS_pos hx
  · refine measureReal_two_tail_union_le (Eventually.of_forall fun _ ↦ trivial)
      (fun ω hω _ ↦ ?_) (hK₀ k hk).le (htail_km k)
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
    have hsqrt_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn k))
    let tω := fun i ↦ censoredTime (T k i) (C k i) ω
    let δω := fun i ↦ eventIndicator (T k i) (C k i) ω
    have hbd := abs_sSup_Iic_le (bddAbove_inv_km_diff tω δω μT hS_pos) (abs_nonneg _)
      (C := (2 / survivalFun μT τ ^ 2) * M₁ * (Real.sqrt (n k : ℝ))⁻¹) fun x hx ↦ by
        have hkm_le := (le_csSup (bddAbove_km_diff tω δω μT τ) ⟨x, hx, rfl⟩).trans
          ((le_abs_self _).trans hnot.2)
        rw [abs_of_pos (inv_pos.mpr hsqrt_pos)] at hkm_le
        exact ((abs_inv_kaplanMeier_sub_inv_survivalFun_le μT hS_pos hnot.1 hx).trans
          (mul_le_mul_of_nonneg_left hkm_le (by positivity))).trans_eq (by ring)
    change (2 / survivalFun μT τ ^ 2) * M₁ * (Real.sqrt (n k : ℝ))⁻¹ <
      |sSup ((fun x ↦ |(kaplanMeier tω δω x)⁻¹ - (survivalFun μT x)⁻¹|) '' Set.Iic τ)| at hω
    linarith

/-- **Uniform `O_P(n_k^{-1/2})` rate for the reciprocal Kaplan–Meier estimator on `[0, τ]`.** -/
theorem isBigOInProbability_sup_Icc_inv_kaplanMeier_sub
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μT μC : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μC]
    [NullSingletonClass μT] {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hn_top : Tendsto n atTop atTop)
    {T C : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k))
    (h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k))
    (h_law_T : ∀ k i, HasLaw (T k i) μT (P k))
    (h_law_C : ∀ k i, HasLaw (C k i) μC (P k))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : 0 < survivalFun μT τ * μC.real (Set.Ici τ)) :
    IsBigOInProbability P
      (fun k ω ↦ sSup ((fun x : ℝ ↦
        |(kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
            (fun i ↦ eventIndicator (T k i) (C k i) ω) x)⁻¹ -
          (survivalFun μT x)⁻¹|) '' Set.Icc 0 τ))
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := fun ε hε ↦ by
  have hS_pos := survivalFun_pos_of_mul_measureReal_Ici_pos μT μC hτ
  obtain ⟨M, hM, htail⟩ :=
    isBigOInProbability_sup_inv_kaplanMeier_sub μT μC hn hn_top h_indep_pairs h_indep_TC
      h_law_T h_law_C hτ ε hε
  refine ⟨M, hM, fun k ↦ (measureReal_mono fun ω hω ↦ ?_).trans (htail k)⟩
  let _inst : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
  let f : ℝ → ℝ := fun x ↦
    |(kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
        (fun i ↦ eventIndicator (T k i) (C k i) ω) x)⁻¹ -
      (survivalFun μT x)⁻¹|
  have hbdd := bddAbove_inv_km_diff (fun i ↦ censoredTime (T k i) (C k i) ω)
    (fun i ↦ eventIndicator (T k i) (C k i) ω) μT hS_pos
  have hnn_Icc : 0 ≤ sSup (f '' Set.Icc 0 τ) := (abs_nonneg _).trans
    (le_csSup (hbdd.mono (Set.image_mono Set.Icc_subset_Iic_self)) ⟨0, ⟨le_rfl, hτ0⟩, rfl⟩)
  have hnn_Iic := (abs_nonneg _).trans (le_csSup hbdd ⟨τ, le_rfl, rfl⟩)
  have hle : sSup (f '' Set.Icc 0 τ) ≤ sSup (f '' Set.Iic τ) :=
    csSup_le_csSup hbdd ⟨f 0, ⟨0, ⟨le_rfl, hτ0⟩, rfl⟩⟩ (Set.image_mono Set.Icc_subset_Iic_self)
  simp only [mem_ofPred_eq] at hω ⊢
  change M * |(Real.sqrt (n k : ℝ))⁻¹| < |sSup (f '' Set.Icc 0 τ)| at hω
  change M * |(Real.sqrt (n k : ℝ))⁻¹| < |sSup (f '' Set.Iic τ)|
  rw [abs_of_nonneg hnn_Icc] at hω; rw [abs_of_nonneg hnn_Iic]; exact hω.trans_le hle

/-- **Concrete `[0, 1]` uniform independent censoring non-vacuity witness.**
On `Ω k := Fin (k + 1) → ℝ × ℝ` with product measure `(uniformUnitMeasure.prod
uniformUnitMeasure)^{\otimes (k + 1)}`, coordinate projections `T`, `C`, and horizon `τ = 1 / 2`,
`uniformUnitMeasure` is atomless, `0 < survivalFun uniformUnitMeasure (1 / 2) *
uniformUnitMeasure.real (Set.Ici (1 / 2))`, all independent censoring hypotheses hold, and both
the Kaplan–Meier and reciprocal `O_P((k + 1)^{-1/2})` rates hold simultaneously. -/
theorem exists_uniformUnitMeasure_kaplanMeier_uniformRate_witness :
    have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
    NullSingletonClass uniformUnitMeasure ∧
      0 < survivalFun uniformUnitMeasure (1 / 2) * uniformUnitMeasure.real (Set.Ici (1 / 2)) ∧
      ∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (P : ∀ k, Measure (Ω k))
        (_ : ∀ k, IsProbabilityMeasure (P k)) (n : ℕ → ℕ) (T C : ∀ k, Fin (n k) → Ω k → ℝ),
        (∀ k, 1 ≤ n k) ∧ Tendsto n atTop atTop ∧
        (∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k)) ∧
        (∀ k i, IndepFun (T k i) (C k i) (P k)) ∧
        (∀ k i, HasLaw (T k i) uniformUnitMeasure (P k)) ∧
        (∀ k i, HasLaw (C k i) uniformUnitMeasure (P k)) ∧
        IsBigOInProbability P
          (fun k ω ↦ sSup ((fun x : ℝ ↦
            |kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
                (fun i ↦ eventIndicator (T k i) (C k i) ω) x -
              survivalFun uniformUnitMeasure x|) '' Set.Iic (1 / 2)))
          (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) ∧
        IsBigOInProbability P
          (fun k ω ↦ sSup ((fun x : ℝ ↦
            |(kaplanMeier (fun i ↦ censoredTime (T k i) (C k i) ω)
                (fun i ↦ eventIndicator (T k i) (C k i) ω) x)⁻¹ -
              (survivalFun uniformUnitMeasure x)⁻¹|) '' Set.Icc 0 (1 / 2)))
          (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  have hprob : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have hnull : NullSingletonClass uniformUnitMeasure := ⟨fun x ↦ by
    rw [uniformUnitMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  have hS_half : survivalFun uniformUnitMeasure (1 / 2) = 1 / 2 := by
    rw [survivalFun_def, cdf_eq_real,
      uniformUnitMeasure_real_Iic_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
  have hC_half : uniformUnitMeasure.real (Set.Ici (1 / 2)) = 1 / 2 := by
    rw [measureReal_def, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc (1 / 2) 1 from Set.ext fun x ↦ by
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hτ : 0 < survivalFun uniformUnitMeasure (1 / 2) *
      uniformUnitMeasure.real (Set.Ici (1 / 2)) := by
    rw [hS_half, hC_half]; norm_num
  let Ω : ℕ → Type := fun k ↦ Fin (k + 1) → ℝ × ℝ
  let P : ∀ k, Measure (Ω k) := fun k ↦
    Measure.pi fun _ : Fin (k + 1) ↦ uniformUnitMeasure.prod uniformUnitMeasure
  let n : ℕ → ℕ := fun k ↦ k + 1
  let T : ∀ k, Fin (n k) → Ω k → ℝ := fun _ i ω ↦ (ω i).1
  let C : ∀ k, Fin (n k) → Ω k → ℝ := fun _ i ω ↦ (ω i).2
  have hn : ∀ k, 1 ≤ n k := fun k ↦ Nat.succ_pos k
  have hn_top : Tendsto n atTop atTop := tendsto_add_atTop_nat 1
  have h_indep_pairs : ∀ k, iIndepFun (fun i ω ↦ (T k i ω, C k i ω)) (P k) := fun k ↦
    iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ uniformUnitMeasure.prod uniformUnitMeasure)
      fun _ ↦ aemeasurable_id
  have h_law_T : ∀ k i, HasLaw (T k i) uniformUnitMeasure (P k) := fun k i ↦
    (measurePreserving_fst.comp (measurePreserving_eval
      (fun _ : Fin (k + 1) ↦ uniformUnitMeasure.prod uniformUnitMeasure) i)).hasLaw
  have h_law_C : ∀ k i, HasLaw (C k i) uniformUnitMeasure (P k) := fun k i ↦
    (measurePreserving_snd.comp (measurePreserving_eval
      (fun _ : Fin (k + 1) ↦ uniformUnitMeasure.prod uniformUnitMeasure) i)).hasLaw
  have h_indep_TC : ∀ k i, IndepFun (T k i) (C k i) (P k) := fun k i ↦
    (indepFun_iff_map_prod_eq_prod_map_map (h_law_T k i).aemeasurable
      (h_law_C k i).aemeasurable).mpr <| by
        rw [(h_law_T k i).map_eq, (h_law_C k i).map_eq]
        exact (measurePreserving_eval
          (fun _ : Fin (k + 1) ↦ uniformUnitMeasure.prod uniformUnitMeasure) i).map_eq
  exact ⟨hnull, hτ, Ω, inferInstance, P, fun _ ↦ inferInstance, n, T, C, hn, hn_top,
    h_indep_pairs, h_indep_TC, h_law_T, h_law_C,
    isBigOInProbability_sup_kaplanMeier_sub_survivalFun uniformUnitMeasure uniformUnitMeasure
      hn h_indep_pairs h_indep_TC h_law_T h_law_C hτ,
    isBigOInProbability_sup_Icc_inv_kaplanMeier_sub uniformUnitMeasure uniformUnitMeasure
      hn hn_top h_indep_pairs h_indep_TC h_law_T h_law_C (by norm_num) hτ⟩

end ProbabilityTheory
