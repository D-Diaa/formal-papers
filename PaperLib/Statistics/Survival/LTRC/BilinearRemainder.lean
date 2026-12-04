module

public import PaperLib.Statistics.Survival.LTRC.Asymptotics

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Pi

/-!
# Breslow Exponential Rate and Bilinear Duhamel Remainder for LTRC Estimators

Uniform $O_{\mathbb{P}}(n^{-1})$ convergence rate for the Breslow exponential approximation
`exp (-ltrcWindowNelsonAalen ...) - ltrcWindowProductLimit ...` on $[a, \tau]$, together with the
four-fold second-moment and grid-approximation proof of the uniform $O_{\mathbb{P}}(n^{-7/12})$
convergence rate for the centered bilinear counting-process remainder in the Duhamel expansion.

## Main declarations

- `ProbabilityTheory.isUniformRateOn_ltrc_breslow_rem`: uniform $O_{\mathbb{P}}(n^{-1})$ rate for
  `exp (-ltrcWindowNelsonAalen ...) - ltrcWindowProductLimit ...` on `[a, τ]`.
- `ProbabilityTheory.isUniformRateOn_ltrc_bilinear_remainder`: uniform $O_{\mathbb{P}}(n^{-7/12})$
  rate for the centered bilinear counting-process remainder on `[a, τ]`.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Uniform $O_{\mathbb{P}}(n^{-1})$ Breslow Approximation Rate -/

section BreslowUniformRate

private lemma intervalIntegral_ltrcAtRiskProb_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ Mhaz s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htτ : t ≤ τ)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz) :
    ∫ w in s..t, ltrcAtRiskProb E T P w * haz w ≤ Mhaz * (t - s) := by
  have hbound : ∀ w ∈ Set.uIoc s t, ‖ltrcAtRiskProb E T P w * haz w‖ ≤ Mhaz := fun w hw ↦ by
    rw [Set.uIoc_of_le hst] at hw
    have hw_mem : w ∈ Set.Icc a τ := ⟨has.trans hw.1.le, hw.2.trans htτ⟩
    rw [ltrcAtRiskProb_def, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg measureReal_nonneg (hhaz_bd w hw_mem).1)]
    have hP1 : P.real {ω | E ω < w ∧ w ≤ T ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    exact (mul_le_mul hP1 (hhaz_bd w hw_mem).2 (hhaz_bd w hw_mem).1
      zero_le_one).trans_eq (one_mul Mhaz)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simp_rw [Real.norm_eq_abs] at hi
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hi
  exact (le_abs_self _).trans hi

private lemma measure_ae_event_eq_u_zero {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ Mhaz : ℝ} (haτ : a ≤ τ)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) (u : ℝ) :
    P {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ τ ∧ δ ω = true ∧ T ω = u} = 0 := by
  let S : Set Ω := {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ τ ∧ δ ω = true ∧ T ω = u}
  change P S = 0
  by_cases hu_mem : a < u ∧ u ≤ τ
  · have hreal_zero : P.real S = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
      let η : ℝ := min (u - a) (ε / (Mhaz + 1))
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hu_mem.1) (by positivity)
      have has : a ≤ u - η := by linarith [min_le_left (u - a) (ε / (Mhaz + 1))]
      have hsu : u - η ≤ u := by linarith
      have hsub : S ⊆ {ω | E ω < T ω ∧ u - η < T ω ∧ T ω ≤ u ∧ δ ω = true} := by
        intro ω hω
        rcases hω with ⟨hET, _, _, hδt, rfl⟩
        exact ⟨hET, by linarith, le_rfl, hδt⟩
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      rw [hA3 (u - η) u has hsu hu_mem.2]
      calc ∫ w in (u - η)..u, ltrcAtRiskProb E T P w * haz w
          ≤ Mhaz * (u - (u - η)) :=
            intervalIntegral_ltrcAtRiskProb_mul_le has hsu hu_mem.2 hhaz_bd
        _ = Mhaz * η := by ring
        _ ≤ Mhaz * (ε / (Mhaz + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hMhaz
        _ ≤ ε := by
          have h1 : Mhaz ≤ Mhaz + 1 := by linarith
          calc Mhaz * (ε / (Mhaz + 1)) = (Mhaz / (Mhaz + 1)) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr h1) hε.le
            _ = ε := one_mul ε
    exact (measureReal_eq_zero_iff (measure_ne_top P S)).mp hreal_zero
  · have hempty : S = ∅ := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, haT, hTτ, _, rfl⟩
      exact hu_mem ⟨haT, hTτ⟩
    rw [hempty, measure_empty]

private lemma measure_pi_pairwise_event_tie_zero {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ Mhaz : ℝ} (haτ : a ≤ τ)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ P)
      {z : Fin n → Ω | ∃ j k : Fin n, j ≠ k ∧
        (E (z j) < T (z j) ∧ a < T (z j) ∧ T (z j) ≤ τ ∧ δ (z j) = true) ∧
        (E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ τ ∧ δ (z k) = true) ∧
        T (z j) = T (z k)} = 0 := by
  let A : Ω → Prop := fun ω ↦ E ω < T ω ∧ a < T ω ∧ T ω ≤ τ ∧ δ ω = true
  have hA_meas : MeasurableSet {ω | A ω} :=
    (measurableSet_lt hE hT).inter
      ((measurableSet_lt measurable_const hT).inter
        ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
  let TiePair : Set (Ω × Ω) := {p | A p.1 ∧ A p.2 ∧ T p.1 = T p.2}
  have hTiePair_meas : MeasurableSet TiePair :=
    (hA_meas.preimage measurable_fst).inter
      ((hA_meas.preimage measurable_snd).inter
        (measurableSet_eq_fun (hT.comp measurable_fst) (hT.comp measurable_snd)))
  have hprod_zero : (P.prod P) TiePair = 0 := by
    rw [Measure.prod_apply hTiePair_meas]
    have hzero_fn : (fun ω₁ : Ω ↦ P (Prod.mk ω₁ ⁻¹' TiePair)) = fun _ ↦ 0 := by
      ext ω₁
      have hsec : Prod.mk ω₁ ⁻¹' TiePair =
          if A ω₁ then {ω₂ | E ω₂ < T ω₂ ∧ a < T ω₂ ∧ T ω₂ ≤ τ ∧ δ ω₂ = true ∧ T ω₂ = T ω₁}
          else ∅ := by
        ext ω₂
        by_cases h1 : A ω₁
        · simp only [TiePair, A, Set.mem_preimage, Set.mem_ofPred_eq, h1, true_and, ite_true]
          simp_rw [and_assoc]
          simp only [eq_comm (a := T ω₁)]
        · simp [TiePair, h1]
      rw [hsec]
      split_ifs
      · exact measure_ae_event_eq_u_zero haτ hhaz_bd hA3 (T ω₁)
      · exact measure_empty
    rw [hzero_fn, lintegral_zero]
  let TieJK : Fin n → Fin n → Set (Fin n → Ω) :=
    fun j k ↦ {z : Fin n → Ω | (z j, z k) ∈ TiePair}
  have hunion_eq :
      {z : Fin n → Ω | ∃ j k : Fin n, j ≠ k ∧ A (z j) ∧ A (z k) ∧ T (z j) = T (z k)} =
        ⋃ j : Fin n, ⋃ k : Fin n, ⋃ (_ : j ≠ k), TieJK j k := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, TieJK, TiePair]
    exact ⟨fun ⟨j, k, hjk, hj, hk, hT⟩ ↦ ⟨j, k, hjk, hj, hk, hT⟩,
      fun ⟨j, k, hjk, hj, hk, hT⟩ ↦ ⟨j, k, hjk, hj, hk, hT⟩⟩
  change (Measure.pi fun _ : Fin n ↦ P)
    {z : Fin n → Ω | ∃ j k : Fin n, j ≠ k ∧ A (z j) ∧ A (z k) ∧ T (z j) = T (z k)} = 0
  rw [hunion_eq]
  refine measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦
    measure_iUnion_null fun hjk ↦ ?_
  have hindep_coord : iIndepFun (fun (i : Fin n) (z : Fin n → Ω) ↦ z i)
      (Measure.pi fun _ : Fin n ↦ P) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw_j : HasLaw (fun z : Fin n → Ω ↦ z j) P (Measure.pi fun _ : Fin n ↦ P) :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval (fun _ : Fin n ↦ P) j).map_eq⟩
  have hlaw_k : HasLaw (fun z : Fin n → Ω ↦ z k) P (Measure.pi fun _ : Fin n ↦ P) :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval (fun _ : Fin n ↦ P) k).map_eq⟩
  have hlaw_jk : HasLaw (fun z : Fin n → Ω ↦ (z j, z k)) (P.prod P)
      (Measure.pi fun _ : Fin n ↦ P) :=
    (hindep_coord.indepFun hjk).hasLaw_prod hlaw_j hlaw_k
  have hm_jk : Measurable (fun z : Fin n → Ω ↦ (z j, z k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have hpre_eq : TieJK j k = (fun z : Fin n → Ω ↦ (z j, z k)) ⁻¹' TiePair := rfl
  rw [hpre_eq, ← Measure.map_apply hm_jk hTiePair_meas, hlaw_jk.map_eq, hprod_zero]

/-- Uniform $O_{\mathbb{P}}(n^{-1})$ Breslow exponential remainder rate for
`exp (-ltrcWindowNelsonAalen ...) - ltrcWindowProductLimit ...` on `[a, τ]`. -/
theorem isUniformRateOn_ltrc_breslow_rem {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hy_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (u : ℝ) ↦ ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
          (fun k ↦ δ (z k)) x) -
        ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k))
          (fun k ↦ δ (z k)) x)
      (Set.Icc a τ) 1 := by
  intro δ₀ hδ₀
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ u ∈ Set.Icc a τ,
          |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2} ≤ δ₀ :=
    hy_rate.eventually_measureReal_le_of_pos (by norm_num) (half_pos hc) hδ₀
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_lb
  refine ⟨2 / c ^ 2, by positivity, max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let E_lb : Set (Fin n → Ω) :=
    {z | ¬ ∀ u ∈ Set.Icc a τ, |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2}
  let E_tie : Set (Fin n → Ω) :=
    {z : Fin n → Ω | ∃ j k : Fin n, j ≠ k ∧
      (E (z j) < T (z j) ∧ a < T (z j) ∧ T (z j) ≤ τ ∧ δ (z j) = true) ∧
      (E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ τ ∧ δ (z k) = true) ∧
      T (z j) = T (z k)}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
        |Real.exp (-ltrcWindowNelsonAalen a (fun k ↦ E (z k)) (fun k ↦ T (z k))
            (fun k ↦ δ (z k)) x) -
          ltrcWindowProductLimit a (fun k ↦ E (z k)) (fun k ↦ T (z k))
            (fun k ↦ δ (z k)) x| ≤ (2 / c ^ 2) * (n : ℝ) ^ (-(1 : ℝ))} ⊆
        E_lb ∪ E_tie := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hok_lb : ∀ u ∈ Set.Icc a τ,
        |ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u| ≤ c / 2 := by
      by_contra hbad; exact hnot.1 hbad
    have hno_tie : ∀ j k : Fin n, j ≠ k →
        (E (z j) < T (z j) ∧ a < T (z j) ∧ T (z j) ≤ τ ∧ δ (z j) = true) →
        (E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ τ ∧ δ (z k) = true) →
        T (z j) ≠ T (z k) := by
      intro j k hjk hj hk heq
      exact hnot.2 ⟨j, k, hjk, hj, hk, heq⟩
    refine hz fun x hx ↦ ?_
    let E' : Fin n → ℝ := fun k ↦ E (z k)
    let T' : Fin n → ℝ := fun k ↦ T (z k)
    let δ' : Fin n → Bool := fun k ↦ δ (z k)
    obtain ⟨h0, hle⟩ := exp_neg_ltrcWindowNelsonAalen_sub_ltrcWindowProductLimit_le a E' T' δ' x
    rw [abs_of_nonneg h0]
    let F := (ltrcEventTimeFinset E' T' δ').filter (fun u ↦ a < u ∧ u ≤ x)
    have hd_le_one : ∀ u ∈ F, ltrcEventCountAt E' T' δ' u ≤ 1 := fun u hu ↦ by
      obtain ⟨_, hau, hux⟩ := Finset.mem_filter.mp hu
      rw [ltrcEventCountAt_def, Finset.card_le_one]
      intro j hj k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      have hTj : T (z j) = u := hj.2.1
      have hTk : T (z k) = u := hk.2.1
      by_contra hjk
      exact hno_tie j k hjk
        ⟨hj.1, hTj ▸ hau, hTj ▸ hux.trans hx.2, hj.2.2⟩
        ⟨hk.1, hTk ▸ hau, hTk ▸ hux.trans hx.2, hk.2.2⟩
        (hTj.trans hTk.symm)
    have hterm_le : ∀ u ∈ F,
        ((ltrcEventCountAt E' T' δ' u : ℝ) / (ltrcAtRiskCount E' T' u : ℝ)) ^ 2 ≤
          (ltrcEventCountAt E' T' δ' u : ℝ) * ((2 / c) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) :=
      fun u hu ↦ by
        obtain ⟨_, hau, hux⟩ := Finset.mem_filter.mp hu
        have hu_mem : u ∈ Set.Icc a τ := ⟨hau.le, hux.trans hx.2⟩
        have hyhat : c / 2 ≤ ltrcEmpAtRisk E T z u := by
          linarith [(abs_le.mp (hok_lb u hu_mem)).1, hy_lb u hu_mem]
        have hY_ge : (n : ℝ) * (c / 2) ≤ (ltrcAtRiskCount E' T' u : ℝ) := by
          rw [ltrcEmpAtRisk_def] at hyhat
          have hmul := mul_le_mul_of_nonneg_left hyhat hn_pos.le
          rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul
        have hY_pos : 0 < (ltrcAtRiskCount E' T' u : ℝ) :=
          lt_of_lt_of_le (by positivity) hY_ge
        have hinv : ((ltrcAtRiskCount E' T' u : ℝ))⁻¹ ≤ (2 / c) * (n : ℝ)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hY_pos]
          calc (1 : ℝ) = (2 / c) * (c / 2) := by field_simp [hc.ne']
            _ = ((2 / c) * (n : ℝ)⁻¹) * ((n : ℝ) * (c / 2)) := by field_simp [hn_pos.ne']
            _ ≤ ((2 / c) * (n : ℝ)⁻¹) * (ltrcAtRiskCount E' T' u : ℝ) :=
              mul_le_mul_of_nonneg_left hY_ge (by positivity)
        have hd_nat : ltrcEventCountAt E' T' δ' u ≤ 1 := hd_le_one u hu
        have hd_sq : (ltrcEventCountAt E' T' δ' u : ℝ) ^ 2 = (ltrcEventCountAt E' T' δ' u : ℝ) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_nat with h | h <;> simp [h]
        rw [div_pow, hd_sq, div_eq_mul_inv, ← inv_pow]
        have hinv2 : ((ltrcAtRiskCount E' T' u : ℝ))⁻¹ ^ 2 ≤
            (2 / c) ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
          have hp := pow_le_pow_left₀ (inv_nonneg.mpr hY_pos.le) hinv 2
          rw [mul_pow, ← Real.rpow_natCast (n : ℝ)⁻¹ 2, Real.inv_rpow hn_pos.le,
            ← Real.rpow_neg hn_pos.le] at hp
          simpa using hp
        exact mul_le_mul_of_nonneg_left hinv2 (Nat.cast_nonneg _)
    have hsum_d : ∑ u ∈ F, (ltrcEventCountAt E' T' δ' u : ℝ) ≤ n := by
      let S_ev := Finset.univ.filter fun k : Fin n ↦
        E' k < T' k ∧ a < T' k ∧ T' k ≤ x ∧ δ' k = true
      have hmaps : ∀ k ∈ S_ev, T' k ∈ F := fun k hk ↦ by
        obtain ⟨_, hET, haT, hTx, hδt⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr
          ⟨mem_ltrcEventTimeFinset_iff.mpr ⟨k, hET, hδt, rfl⟩, haT, hTx⟩
      have hcard_eq : (∑ u ∈ F, ltrcEventCountAt E' T' δ' u) = S_ev.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := T') hmaps]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        obtain ⟨_, hau, hux⟩ := Finset.mem_filter.mp hu
        have hfib : S_ev.filter (fun k ↦ T' k = u) =
            Finset.univ.filter fun k ↦ E' k < T' k ∧ T' k = u ∧ δ' k = true := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_ev]
          exact ⟨fun ⟨⟨hET, _, _, hδt⟩, hTu⟩ ↦ ⟨hET, hTu, hδt⟩,
            fun ⟨hET, hTu, hδt⟩ ↦ ⟨⟨hET, hTu ▸ hau, hTu ▸ hux, hδt⟩, hTu⟩⟩
        rw [hfib, Finset.sum_const, smul_eq_mul, mul_one, ← ltrcEventCountAt_def]
      rw [← Nat.cast_sum, hcard_eq]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
    calc Real.exp (-ltrcWindowNelsonAalen a E' T' δ' x) - ltrcWindowProductLimit a E' T' δ' x
        ≤ (1 / 2 : ℝ) * ∑ u ∈ F,
            ((ltrcEventCountAt E' T' δ' u : ℝ) / (ltrcAtRiskCount E' T' u : ℝ)) ^ 2 := hle
      _ ≤ (1 / 2 : ℝ) * ∑ u ∈ F,
            (ltrcEventCountAt E' T' δ' u : ℝ) * ((2 / c) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (1 / 2 : ℝ) * ((2 / c) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
            ∑ u ∈ F, (ltrcEventCountAt E' T' δ' u : ℝ) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 2 : ℝ) * ((2 / c) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_d (by positivity)
      _ = (2 / c ^ 2) * (n : ℝ) ^ (-(1 : ℝ)) := by
          have hpow1 : (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ)) := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]
            congr 1; norm_num
          calc (1 / 2 : ℝ) * ((2 / c) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) * (n : ℝ)
              = (2 / c ^ 2) * ((n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ)) := by ring
            _ = (2 / c ^ 2) * (n : ℝ) ^ (-(1 : ℝ)) := by rw [hpow1]
  have h1 := hN₁ n (le_trans (le_max_left N₁ 1) hn)
  have h2 : (Measure.pi fun _ : Fin n ↦ P).real E_tie = 0 := by
    rw [measureReal_def, measure_pi_pairwise_event_tie_zero haτ hE hT hδ hhaz_bd hA3 n,
      ENNReal.toReal_zero]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have hu := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P) E_lb E_tie
  linarith

end BreslowUniformRate

/-! ### 2. Uniform $O_{\mathbb{P}}(n^{-7/12})$ Rate for the Bilinear Duhamel Remainder -/

section BilinearRemainderRate

private noncomputable def ltrcBilinearKernel {Ω : Type*} [MeasurableSpace Ω]
    (E T : Ω → ℝ) (P : Measure Ω) (δ : Ω → Bool) (haz : ℝ → ℝ) (a x : ℝ)
    (z₁ z₂ : Ω) : ℝ :=
  -ltrcCenteredIntegral E T δ haz
    (fun u ↦ ((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
      (ltrcAtRiskProb E T P u) ^ 2) a x z₂

private lemma measurable_ltrcBilinearKernel {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} (P : Measure Ω) [IsFiniteMeasure P]
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ) (hhaz_meas : Measurable haz)
    {a x : ℝ} (hax : a ≤ x) :
    Measurable (Function.uncurry (ltrcBilinearKernel E T P δ haz a x)) := by
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  let f : Ω → ℝ → ℝ := fun z₁ u ↦
    ((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
      (ltrcAtRiskProb E T P u) ^ 2
  have hf_joint : Measurable (Function.uncurry f) := by
    have hind : Measurable (fun p : Ω × ℝ ↦
        if E p.1 < p.2 ∧ p.2 ≤ T p.1 then (1 : ℝ) else 0) :=
      Measurable.ite
        ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hT.comp measurable_fst)))
        measurable_const measurable_const
    exact (hind.sub (hy_meas.comp measurable_snd)).div
      ((hy_meas.comp measurable_snd).pow_const 2)
  have hterm1 : Measurable (fun p : Ω × Ω ↦
      if E p.2 < T p.2 ∧ a < T p.2 ∧ T p.2 ≤ x ∧ δ p.2 = true then f p.1 (T p.2) else 0) := by
    have hset : MeasurableSet
        {p : Ω × Ω | E p.2 < T p.2 ∧ a < T p.2 ∧ T p.2 ≤ x ∧ δ p.2 = true} :=
      (measurableSet_lt (hE.comp measurable_snd) (hT.comp measurable_snd)).inter
        ((measurableSet_lt measurable_const (hT.comp measurable_snd)).inter
          ((measurableSet_le (hT.comp measurable_snd) measurable_const).inter
            ((hδ.comp measurable_snd) (measurableSet_singleton true))))
    exact Measurable.ite hset
      (hf_joint.comp (measurable_fst.prodMk (hT.comp measurable_snd))) measurable_const
  have hterm2 : Measurable (fun p : Ω × Ω ↦
      ∫ u in a..x, (if E p.2 < u ∧ u ≤ T p.2 then f p.1 u * haz u else 0)) := by
    have hjoint2 : Measurable (fun q : (Ω × Ω) × ℝ ↦
        if E q.1.2 < q.2 ∧ q.2 ≤ T q.1.2 then f q.1.1 q.2 * haz q.2 else 0) :=
      Measurable.ite
        ((measurableSet_lt (hE.comp (measurable_snd.comp measurable_fst)) measurable_snd).inter
          (measurableSet_le measurable_snd (hT.comp (measurable_snd.comp measurable_fst))))
        ((hf_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hhaz_meas.comp measurable_snd))
        measurable_const
    simp_rw [intervalIntegral.integral_of_le hax]
    exact (hjoint2.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc a x))).measurable
  exact (hterm1.sub hterm2).neg

private lemma abs_ltrcBilinear_weight_le {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c : ℝ} (hc : 0 < c) (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (z₁ : Ω) {u : ℝ} (hu : u ∈ Set.Icc a τ) :
    |((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
        (ltrcAtRiskProb E T P u) ^ 2| ≤ 1 / c ^ 2 := by
  have hy0 : 0 ≤ ltrcAtRiskProb E T P u := measureReal_nonneg
  have hy1 : ltrcAtRiskProb E T P u ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hnum : |(if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u| ≤ 1 := by
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hy_pos : 0 < ltrcAtRiskProb E T P u := hc.trans_le (hy_lb u hu)
  have hden : c ^ 2 ≤ (ltrcAtRiskProb E T P u) ^ 2 :=
    pow_le_pow_left₀ hc.le (hy_lb u hu) 2
  rw [abs_div, abs_of_pos (sq_pos_of_pos hy_pos), one_div]
  exact (div_le_div₀ zero_le_one hnum (sq_pos_of_pos hc) hden).trans_eq (one_div _)

private lemma abs_ltrcBilinearKernel_le {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ) (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) (z₁ z₂ : Ω) :
    |ltrcBilinearKernel E T P δ haz a x z₁ z₂| ≤
      (1 / c ^ 2) * (1 + Mhaz * (τ - a)) := by
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  let f : ℝ → ℝ := fun u ↦
    ((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
      (ltrcAtRiskProb E T P u) ^ 2
  have hf_meas : Measurable f :=
    ((Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const).sub
      hy_meas).div (hy_meas.pow_const 2)
  have hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ 1 / c ^ 2 := fun u hu ↦
    abs_ltrcBilinear_weight_le hc hy_lb z₁ hu
  rw [ltrcBilinearKernel, abs_neg]
  exact (measurable_and_abs_ltrcCenteredIntegral_le haτ hE hT hδ hhaz_meas hf_meas
    hhaz_bd hf_bd hx).2 z₂

private lemma integral_ltrcBilinearKernel_right_zero {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ) (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) (z₁ : Ω) :
    ∫ z₂, ltrcBilinearKernel E T P δ haz a x z₁ z₂ ∂P = 0 := by
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  let f : ℝ → ℝ := fun u ↦
    ((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
      (ltrcAtRiskProb E T P u) ^ 2
  have hf_meas : Measurable f :=
    ((Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const).sub
      hy_meas).div (hy_meas.pow_const 2)
  have hf_bd : ∀ u ∈ Set.Icc a τ, |f u| ≤ 1 / c ^ 2 := fun u hu ↦
    abs_ltrcBilinear_weight_le hc hy_lb z₁ hu
  simp_rw [ltrcBilinearKernel, integral_neg]
  rw [integral_ltrcCenteredIntegral_eq_zero haτ hE hT hδ hhaz_meas hf_meas hhaz_bd hf_bd hA3 hx,
    neg_zero]

private lemma integral_ltrcBilinearKernel_left_zero {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) (z₂ : Ω) :
    ∫ z₁, ltrcBilinearKernel E T P δ haz a x z₁ z₂ ∂P = 0 := by
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hind_zero : ∀ u : ℝ,
      (∫ z₁, ((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) ∂P) = 0 :=
    fun u ↦ by
      have hset : MeasurableSet {z₁ | E z₁ < u ∧ u ≤ T z₁} :=
        (measurableSet_lt hE measurable_const).inter (measurableSet_le measurable_const hT)
      have hint_ind : Integrable (fun z₁ ↦ if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) P :=
        Integrable.of_bound
          (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable
          1 (.of_forall fun _ ↦ by split_ifs <;> norm_num)
      have hpt : (fun z₁ ↦ if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) =
          ({z₁ | E z₁ < u ∧ u ≤ T z₁}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z₁; by_cases h : E z₁ < u ∧ u ≤ T z₁ <;> simp [h]
      rw [integral_sub hint_ind (integrable_const _), hpt, integral_indicator hset,
        integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter, ltrcAtRiskProb_def, integral_const, probReal_univ, one_smul, sub_self]
  let f : Ω → ℝ → ℝ := fun z₁ u ↦
    ((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
      (ltrcAtRiskProb E T P u) ^ 2
  have hf_bd : ∀ z₁, ∀ u ∈ Set.Icc a τ, |f z₁ u| ≤ 1 / c ^ 2 := fun z₁ u hu ↦
    abs_ltrcBilinear_weight_le hc hy_lb z₁ hu
  have ht1 :
      (∫ z₁, (if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then
        f z₁ (T z₂) else 0) ∂P) = 0 := by
    by_cases h2 : E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true
    · simp_rw [ite_eq_left h2, f, div_eq_mul_inv, integral_mul_const,
        hind_zero (T z₂), zero_mul]
    · simp_rw [ite_eq_right h2, integral_zero]
  have ht2 :
      (∫ z₁, (∫ u in a..x, (if E z₂ < u ∧ u ≤ T z₂ then f z₁ u * haz u else 0)) ∂P) = 0 := by
    let Φ : Ω → ℝ → ℝ := fun z₁ u ↦ if E z₂ < u ∧ u ≤ T z₂ then f z₁ u * haz u else 0
    have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have hf_m : Measurable (fun p : Ω × ℝ ↦ f p.1 p.2) :=
        ((Measurable.ite ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hT.comp measurable_fst)))
          measurable_const measurable_const).sub (hy_meas.comp measurable_snd)).div
          ((hy_meas.comp measurable_snd).pow_const 2)
      exact Measurable.ite
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
        (hf_m.mul (hhaz_meas.comp measurable_snd)) measurable_const
    have hΦ_int : Integrable (Function.uncurry Φ) (P.prod (volume.restrict (Set.Ioc a x))) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable ((1 / c ^ 2) * Mhaz) ?_
      have hae_snd :
          ∀ᵐ p : Ω × ℝ ∂(P.prod (volume.restrict (Set.Ioc a x))), p.2 ∈ Set.Ioc a x :=
        (Measure.quasiMeasurePreserving_snd
          (μ := P) (ν := volume.restrict (Set.Ioc a x))).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_snd] with ⟨z₁, u⟩ hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
      dsimp only [Function.uncurry, Φ]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
        exact mul_le_mul (hf_bd z₁ u hu_mem) (hhaz_bd u hu_mem).2
          (hhaz_bd u hu_mem).1 (by positivity)
      · rw [abs_zero]; positivity
    simp_rw [intervalIntegral.integral_of_le hx.1]
    rw [integral_integral_swap hΦ_int]
    refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
    dsimp only [Φ]
    by_cases hu2 : E z₂ < u ∧ u ≤ T z₂
    · simp_rw [ite_eq_left hu2, f, div_eq_mul_inv, integral_mul_const,
        hind_zero u, zero_mul]
      rfl
    · simp_rw [ite_eq_right hu2, integral_zero]
      rfl
  have hint1 : Integrable
      (fun z₁ ↦ if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then
        f z₁ (T z₂) else 0) P := by
    have hm1 : Measurable (fun z₁ ↦
        if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then f z₁ (T z₂) else 0) := by
      by_cases h2 : E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true
      · have heq : (fun z₁ ↦
            if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then f z₁ (T z₂) else 0) =
            fun z₁ ↦ f z₁ (T z₂) := funext fun z₁ ↦ ite_eq_left h2
        rw [heq]
        exact ((Measurable.ite ((measurableSet_lt hE measurable_const).inter
          (measurableSet_le measurable_const hT)) measurable_const measurable_const).sub
          measurable_const).div_const _
      · have heq : (fun z₁ ↦
            if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then f z₁ (T z₂) else 0) =
            fun _ ↦ 0 := funext fun z₁ ↦ ite_eq_right h2
        rw [heq]
        exact measurable_const
    refine Integrable.of_bound hm1.aestronglyMeasurable (1 / c ^ 2) (.of_forall fun z₁ ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs with h2
    · exact hf_bd z₁ (T z₂) ⟨h2.2.1.le, h2.2.2.1.trans hx.2⟩
    · rw [abs_zero]; positivity
  have hint2 : Integrable
      (fun z₁ ↦ ∫ u in a..x, (if E z₂ < u ∧ u ≤ T z₂ then f z₁ u * haz u else 0)) P := by
    have hjoint2 : Measurable (fun p : Ω × ℝ ↦
        if E z₂ < p.2 ∧ p.2 ≤ T z₂ then f p.1 p.2 * haz p.2 else 0) := by
      have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
      have hf_m : Measurable (fun p : Ω × ℝ ↦ f p.1 p.2) :=
        ((Measurable.ite ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hT.comp measurable_fst)))
          measurable_const measurable_const).sub (hy_meas.comp measurable_snd)).div
          ((hy_meas.comp measurable_snd).pow_const 2)
      exact Measurable.ite
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
        (hf_m.mul (hhaz_meas.comp measurable_snd)) measurable_const
    have hm2 : Measurable (fun z₁ ↦
        ∫ u in a..x, (if E z₂ < u ∧ u ≤ T z₂ then f z₁ u * haz u else 0)) := by
      simp_rw [intervalIntegral.integral_of_le hx.1]
      exact (hjoint2.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc a x))).measurable
    refine Integrable.of_bound hm2.aestronglyMeasurable ((1 / c ^ 2) * Mhaz * (τ - a))
      (.of_forall fun z₁ ↦ ?_)
    have hnorm : ∀ u ∈ Set.uIoc a x,
        ‖if E z₂ < u ∧ u ≤ T z₂ then f z₁ u * haz u else 0‖ ≤ (1 / c ^ 2) * Mhaz := by
      intro u hu
      rw [Set.uIoc_of_le hx.1] at hu
      have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hhaz_bd u hu_mem).1]
        exact mul_le_mul (hf_bd z₁ u hu_mem) (hhaz_bd u hu_mem).2
          (hhaz_bd u hu_mem).1 (by positivity)
      · rw [abs_zero]; positivity
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    simp_rw [Real.norm_eq_abs] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (by positivity))
  have hint1' : Integrable
      (fun z₁ ↦ if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then
        ((if E z₁ < T z₂ ∧ T z₂ ≤ T z₁ then (1 : ℝ) else 0) -
          ltrcAtRiskProb E T P (T z₂)) / (ltrcAtRiskProb E T P (T z₂)) ^ 2 else 0) P := hint1
  have hint2' : Integrable
      (fun z₁ ↦ ∫ u in a..x, if E z₂ < u ∧ u ≤ T z₂ then
        (((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) -
          ltrcAtRiskProb E T P u) / (ltrcAtRiskProb E T P u) ^ 2) * haz u else 0) P := hint2
  have ht1' :
      (∫ z₁, (if E z₂ < T z₂ ∧ a < T z₂ ∧ T z₂ ≤ x ∧ δ z₂ = true then
        ((if E z₁ < T z₂ ∧ T z₂ ≤ T z₁ then (1 : ℝ) else 0) -
          ltrcAtRiskProb E T P (T z₂)) / (ltrcAtRiskProb E T P (T z₂)) ^ 2 else 0) ∂P) = 0 := ht1
  have ht2' :
      (∫ z₁, (∫ u in a..x, if E z₂ < u ∧ u ≤ T z₂ then
        (((if E z₁ < u ∧ u ≤ T z₁ then (1 : ℝ) else 0) -
          ltrcAtRiskProb E T P u) / (ltrcAtRiskProb E T P u) ^ 2) * haz u else 0) ∂P) = 0 := ht2
  simp_rw [ltrcBilinearKernel, ltrcCenteredIntegral_def, integral_neg]
  rw [integral_sub hint1' hint2', ht1', ht2', sub_self, neg_zero]

private lemma ltrcBilinearKernel_double_avg_eq {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    {x : ℝ} (hx : x ∈ Set.Icc a τ) {n : ℕ} (hn : 0 < n) (z : Fin n → Ω) :
    (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : Fin n, ltrcBilinearKernel E T P δ haz a x (z j) (z k) =
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        ltrcCenteredIntegral E T δ haz
          (fun u ↦ -(ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) /
            (ltrcAtRiskProb E T P u) ^ 2) a x (z k) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  have hm_piece : ∀ j : Fin n, Measurable (fun u : ℝ ↦
      ((if E (z j) < u ∧ u ≤ T (z j) then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
        (ltrcAtRiskProb E T P u) ^ 2) := fun j ↦
    ((Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const).sub
      hy_meas).div (hy_meas.pow_const 2)
  have hbd_piece : ∀ j : Fin n, ∀ u ∈ Set.Icc a τ,
      |((if E (z j) < u ∧ u ≤ T (z j) then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
        (ltrcAtRiskProb E T P u) ^ 2| ≤ 1 / c ^ 2 := fun j u hu ↦ by
    have hy0 : 0 ≤ ltrcAtRiskProb E T P u := measureReal_nonneg
    have hy1 : ltrcAtRiskProb E T P u ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    have hnum : |(if E (z j) < u ∧ u ≤ T (z j) then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u| ≤
        1 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    have hy_pos : 0 < ltrcAtRiskProb E T P u := hc.trans_le (hy_lb u hu)
    have hden : c ^ 2 ≤ (ltrcAtRiskProb E T P u) ^ 2 :=
      pow_le_pow_left₀ hc.le (hy_lb u hu) 2
    rw [abs_div, abs_of_pos (sq_pos_of_pos hy_pos), one_div]
    exact (div_le_div₀ zero_le_one hnum (sq_pos_of_pos hc) hden).trans_eq (one_div _)
  have hint_j : ∀ k j : Fin n,
      IntervalIntegrable (fun u ↦ if E (z k) < u ∧ u ≤ T (z k) then
        (((if E (z j) < u ∧ u ≤ T (z j) then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
          (ltrcAtRiskProb E T P u) ^ 2) * haz u else 0) volume a x :=
    fun k j ↦ intervalIntegrable_ltrc_indicator E T haz _ (by positivity) hMhaz hhaz_meas
      (hm_piece j) hhaz_bd (hbd_piece j) le_rfl hx.1 hx.2 (z k)
  rw [Finset.sum_comm]
  have hsq : (n : ℝ)⁻¹ ^ 2 = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := sq (n : ℝ)⁻¹
  rw [hsq, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [ltrcBilinearKernel, ltrcCenteredIntegral_def]
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_neg, mul_sub,
    ← intervalIntegral.integral_finsetSum fun j _ ↦ hint_j k j]
  have hpt1 :
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true then
          ((if E (z j) < T (z k) ∧ T (z k) ≤ T (z j) then (1 : ℝ) else 0) -
            ltrcAtRiskProb E T P (T (z k))) / (ltrcAtRiskProb E T P (T (z k))) ^ 2 else 0) =
      if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true then
        (ltrcEmpAtRisk E T z (T (z k)) - ltrcAtRiskProb E T P (T (z k))) /
          (ltrcAtRiskProb E T P (T (z k))) ^ 2 else 0 := by
    by_cases hk : E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true
    · simp_rw [ite_eq_left hk, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ltrcEmpAtRisk_def, ltrcAtRiskCount_def,
        div_eq_inv_mul, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      field_simp [hn_pos.ne']
    · simp_rw [ite_eq_right hk, Finset.sum_const_zero, mul_zero]
  have hpt2 :
      (n : ℝ)⁻¹ * ∫ u in a..x, ∑ j : Fin n,
        (if E (z k) < u ∧ u ≤ T (z k) then
          (((if E (z j) < u ∧ u ≤ T (z j) then (1 : ℝ) else 0) - ltrcAtRiskProb E T P u) /
            (ltrcAtRiskProb E T P u) ^ 2) * haz u else 0) =
      ∫ u in a..x, (if E (z k) < u ∧ u ≤ T (z k) then
        ((ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) /
          (ltrcAtRiskProb E T P u) ^ 2) * haz u else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u _ ↦ ?_)
    by_cases hk : E (z k) < u ∧ u ≤ T (z k)
    · simp_rw [ite_eq_left hk, ← Finset.sum_mul, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ltrcEmpAtRisk_def, ltrcAtRiskCount_def, div_eq_inv_mul, Finset.card_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      field_simp [hn_pos.ne']
    · simp_rw [ite_eq_right hk, Finset.sum_const_zero, mul_zero]
  have hneg_ite : ∀ (P : Prop) [Decidable P] (v : ℝ),
      (if P then -v else 0) = -(if P then v else 0) := fun P _ v ↦ by split_ifs <;> simp
  rw [hpt1, hpt2]
  simp_rw [neg_div, neg_mul, hneg_ite, intervalIntegral.integral_neg]
  ring

private lemma isUniformRateOn_ltrc_event_emp {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ Mhaz : ℝ} (haτ : a ≤ τ)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n,
          (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ x ∧ δ (z k) = true
            then (1 : ℝ) else 0) -
        P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true})
      (Set.Icc a τ) (7 / 24 : ℝ) := by
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  let φN : Ω → ℝ → ℝ :=
    fun ω x ↦ if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true then 1 else 0
  have hset : ∀ w : ℝ,
      MeasurableSet {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true} := fun w ↦
    (measurableSet_lt hE hT).inter ((measurableSet_lt measurable_const hT).inter
      ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
  have hint_eq : ∀ w : ℝ,
      (∫ ω, φN ω w ∂P) = P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true} := fun w ↦ by
    have hpt : (fun ω ↦ φN ω w) =
        ({ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; dsimp only [φN]; split_ifs with h <;> simp [h]
    rw [hpt, integral_indicator (hset w), integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hrate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, φN (z k) x - ∫ ω, φN ω x ∂P)
      (Set.Icc a τ) (7 / 24 : ℝ) := by
    refine IsUniformRateOn.mono_exponent (α₂ := 1 / 3) (by norm_num) ?_
    refine isUniformRateOn_monotone_emp_avg haτ 1 hMhaz
      (fun ω x _ ↦ by dsimp only [φN]; split_ifs <;> norm_num)
      (fun ω x₁ _ x₂ _ hle ↦ by
        dsimp only [φN]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.1.trans hle, h1.2.2.2⟩
        · exact zero_le_one
        · exact le_rfl)
      (fun x _ ↦ Measurable.ite (hset x) measurable_const measurable_const)
      fun u v hu hv huv ↦ by
        rw [hint_eq v, hint_eq u]
        have hsub_set : {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ u ∧ δ ω = true} ⊆
            {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ v ∧ δ ω = true} :=
          fun ω ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.trans huv, h4⟩
        rw [← measureReal_sdiff hsub_set (hset u) (measure_ne_top _ _)]
        have hsdiff_eq :
            {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ v ∧ δ ω = true} \
              {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ u ∧ δ ω = true} =
            {ω | E ω < T ω ∧ u < T ω ∧ T ω ≤ v ∧ δ ω = true} := by
          ext ω
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨hET, haT, hTv, hδt⟩, hnot⟩ ↦
              ⟨hET, lt_of_not_ge fun hTu ↦ hnot ⟨hET, haT, hTu, hδt⟩, hTv, hδt⟩,
            fun ⟨hET, huT, hTv, hδt⟩ ↦
              ⟨⟨hET, lt_of_le_of_lt hu.1 huT, hTv, hδt⟩, fun h ↦ huT.not_ge h.2.2.1⟩⟩
        rw [hsdiff_eq, hA3 u v hu.1 huv hv.2]
        exact intervalIntegral_ltrcAtRiskProb_mul_le hu.1 huv hv.2 hhaz_bd
  exact hrate.congr_on fun n z x _ ↦ by rw [hint_eq x]

private lemma ltrcBilinear_step_bound {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz M_y M_N : ℝ} (haτ : a ≤ τ) (hc : 0 < c) (hM_y : 0 ≤ M_y)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ) (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u)
    {n : ℕ} (hn : 1 ≤ n) (z : Fin n → Ω)
    (hok_y : ∀ w ∈ Set.Icc a τ,
      |ltrcEmpAtRisk E T z w - ltrcAtRiskProb E T P w| ≤ M_y * (n : ℝ) ^ (-(7 / 24 : ℝ)))
    (hok_N : ∀ w ∈ Set.Icc a τ,
      |(n : ℝ)⁻¹ * ∑ k : Fin n,
          (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ w ∧ δ (z k) = true
            then (1 : ℝ) else 0) -
        P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true}| ≤
        M_N * (n : ℝ) ^ (-(7 / 24 : ℝ)))
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htτ : t ≤ τ)
    (hts_len : t - s ≤ (τ - a) * (n : ℝ) ^ (-(3 / 4 : ℝ))) :
    |(n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : Fin n, ltrcBilinearKernel E T P δ haz a t (z j) (z k) -
      (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : Fin n,
        ltrcBilinearKernel E T P δ haz a s (z j) (z k)| ≤
      ((M_y / c ^ 2) * (2 * M_N + 2 * Mhaz * (τ - a))) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hs_mem : s ∈ Set.Icc a τ := ⟨has, hst.trans htτ⟩
  have ht_mem : t ∈ Set.Icc a τ := ⟨has.trans hst, htτ⟩
  rw [ltrcBilinearKernel_double_avg_eq haτ hc hE hT hhaz_meas hhaz_bd hy_lb ht_mem hn z,
    ltrcBilinearKernel_double_avg_eq haτ hc hE hT hhaz_meas hhaz_bd hy_lb hs_mem hn z]
  let g : ℝ → ℝ := fun w ↦
    -(ltrcEmpAtRisk E T z w - ltrcAtRiskProb E T P w) / (ltrcAtRiskProb E T P w) ^ 2
  have hg_bd : ∀ w ∈ Set.Icc a τ, |g w| ≤ (M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ)) :=
    fun w hw ↦ by
      have hy_pos : 0 < ltrcAtRiskProb E T P w := hc.trans_le (hy_lb w hw)
      have hden : c ^ 2 ≤ (ltrcAtRiskProb E T P w) ^ 2 :=
        pow_le_pow_left₀ hc.le (hy_lb w hw) 2
      dsimp only [g]
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hy_pos)]
      calc |ltrcEmpAtRisk E T z w - ltrcAtRiskProb E T P w| / (ltrcAtRiskProb E T P w) ^ 2
          ≤ (M_y * (n : ℝ) ^ (-(7 / 24 : ℝ))) / c ^ 2 :=
            div_le_div₀ (by positivity) (hok_y w hw) (sq_pos_of_pos hc) hden
        _ = (M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by ring
  have hy_meas : Measurable (ltrcAtRiskProb E T P) := measurable_ltrcAtRiskProb P hE hT
  have hg_meas : Measurable g :=
    (measurable_ltrcEmpAtRisk_time E T z).sub hy_meas |>.neg.div (hy_meas.pow_const 2)
  let φN : Ω → ℝ → ℝ :=
    fun ω w ↦ if E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true then 1 else 0
  have hterm_diff : ∀ k : Fin n,
      |ltrcCenteredIntegral E T δ haz g a t (z k) -
        ltrcCenteredIntegral E T δ haz g a s (z k)| ≤
      ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
        ((φN (z k) t - φN (z k) s) + Mhaz * (t - s)) := fun k ↦ by
    simp_rw [ltrcCenteredIntegral_def]
    have hi_a_s := intervalIntegrable_ltrc_indicator E T haz g (by positivity) hMhaz hhaz_meas
      hg_meas hhaz_bd hg_bd le_rfl has (hst.trans htτ) (z k)
    have hi_s_t := intervalIntegrable_ltrc_indicator E T haz g (by positivity) hMhaz hhaz_meas
      hg_meas hhaz_bd hg_bd has hst htτ (z k)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi_a_s hi_s_t
    have hint_st : |∫ w in s..t, (if E (z k) < w ∧ w ≤ T (z k) then g w * haz w else 0)| ≤
        ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) * (Mhaz * (t - s)) := by
      have hnorm : ∀ w ∈ Set.uIoc s t,
          ‖if E (z k) < w ∧ w ≤ T (z k) then g w * haz w else 0‖ ≤
            ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) * Mhaz := by
        intro w hw
        rw [Set.uIoc_of_le hst] at hw
        have hw_mem : w ∈ Set.Icc a τ := ⟨has.trans hw.1.le, hw.2.trans htτ⟩
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (hhaz_bd w hw_mem).1]
          exact mul_le_mul (hg_bd w hw_mem) (hhaz_bd w hw_mem).2
            (hhaz_bd w hw_mem).1 (by positivity)
        · rw [abs_zero]; positivity
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      simp_rw [Real.norm_eq_abs] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hi
      exact hi.trans_eq (by ring)
    have hjump_st :
        |(if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ t ∧ δ (z k) = true then
            g (T (z k)) else 0) -
          (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ s ∧ δ (z k) = true then
            g (T (z k)) else 0)| ≤
        ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) * (φN (z k) t - φN (z k) s) := by
      dsimp only [φN]
      split_ifs with h1 h2 h2
      · simp
      · have hsT : s < T (z k) := by
          by_contra hnot
          exact h2 ⟨h1.1, h1.2.1, not_lt.mp hnot, h1.2.2.2⟩
        have hT_mem : T (z k) ∈ Set.Icc a τ := ⟨h1.2.1.le, h1.2.2.1.trans htτ⟩
        rw [sub_zero, sub_zero, mul_one]
        exact hg_bd (T (z k)) hT_mem
      · exfalso
        exact h1 ⟨h2.1, h2.2.1, h2.2.2.1.trans hst, h2.2.2.2⟩
      · simp
    have hsub_id :
        ((if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ t ∧ δ (z k) = true then
            g (T (z k)) else 0) -
          ∫ w in a..t, (if E (z k) < w ∧ w ≤ T (z k) then g w * haz w else 0)) -
        ((if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ s ∧ δ (z k) = true then
            g (T (z k)) else 0) -
          ∫ w in a..s, (if E (z k) < w ∧ w ≤ T (z k) then g w * haz w else 0)) =
        ((if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ t ∧ δ (z k) = true then
            g (T (z k)) else 0) -
          (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ s ∧ δ (z k) = true then
            g (T (z k)) else 0)) -
        (∫ w in s..t, (if E (z k) < w ∧ w ≤ T (z k) then g w * haz w else 0)) := by
      rw [← hadj]; ring
    rw [hsub_id]
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) * (φN (z k) t - φN (z k) s) +
            ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) * (Mhaz * (t - s)) :=
          add_le_add hjump_st hint_st
      _ = ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
            ((φN (z k) t - φN (z k) s) + Mhaz * (t - s)) := by ring
  let N_pop : ℝ → ℝ := fun w ↦ P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true}
  have hpop_diff : N_pop t - N_pop s ≤ Mhaz * (t - s) := by
    dsimp only [N_pop]
    have hset : ∀ w : ℝ,
        MeasurableSet {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true} := fun w ↦
      (measurableSet_lt hE hT).inter ((measurableSet_lt measurable_const hT).inter
        ((measurableSet_le hT measurable_const).inter (hδ (measurableSet_singleton true))))
    have hsub_s : {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ s ∧ δ ω = true} ⊆
        {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ t ∧ δ ω = true} :=
      fun ω ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.trans hst, h4⟩
    rw [← measureReal_sdiff hsub_s (hset s) (measure_ne_top _ _)]
    have hsdiff_eq :
        {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ t ∧ δ ω = true} \
          {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ s ∧ δ ω = true} =
        {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hET, haT, hTt, hδt⟩, hnot⟩ ↦
          ⟨hET, lt_of_not_ge fun hTs ↦ hnot ⟨hET, haT, hTs, hδt⟩, hTt, hδt⟩,
        fun ⟨hET, hsT, hTt, hδt⟩ ↦
          ⟨⟨hET, lt_of_le_of_lt has hsT, hTt, hδt⟩, fun h ↦ hsT.not_ge h.2.2.1⟩⟩
    rw [hsdiff_eq, hA3 s t has hst htτ]
    exact intervalIntegral_ltrcAtRiskProb_mul_le has hst htτ hhaz_bd
  have hts_pow : t - s ≤ (τ - a) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
    have hp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(7 / 24 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    exact hts_len.trans (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr haτ))
  have hpop_pow : N_pop t - N_pop s ≤ Mhaz * ((τ - a) * (n : ℝ) ^ (-(7 / 24 : ℝ))) :=
    hpop_diff.trans (mul_le_mul_of_nonneg_left hts_pow hMhaz)
  have hN_inc :
      (n : ℝ)⁻¹ * ∑ k : Fin n, (φN (z k) t - φN (z k) s) ≤
        (2 * M_N + Mhaz * (τ - a)) * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
    have h1_emp : (n : ℝ)⁻¹ * ∑ k : Fin n, φN (z k) t - N_pop t ≤
        M_N * (n : ℝ) ^ (-(7 / 24 : ℝ)) :=
      (le_abs_self _).trans (hok_N t ht_mem)
    have h2_emp : -(M_N * (n : ℝ) ^ (-(7 / 24 : ℝ))) ≤
        (n : ℝ)⁻¹ * ∑ k : Fin n, φN (z k) s - N_pop s :=
      neg_le_of_abs_le (hok_N s hs_mem)
    rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← Finset.sum_sub_distrib]
  have hsum_le :
      |∑ k : Fin n, (ltrcCenteredIntegral E T δ haz g a t (z k) -
        ltrcCenteredIntegral E T δ haz g a s (z k))| ≤
      (n : ℝ) * (((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
        ((2 * M_N + 2 * Mhaz * (τ - a)) * (n : ℝ) ^ (-(7 / 24 : ℝ)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ hterm_diff k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hsum_inner :
        ∑ k : Fin n, (φN (z k) t - φN (z k) s) ≤
          (n : ℝ) * ((2 * M_N + Mhaz * (τ - a)) * (n : ℝ) ^ (-(7 / 24 : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hN_inc hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hm
    have hMhaz_term :
        (n : ℝ) * (Mhaz * (t - s)) ≤
          (n : ℝ) * (Mhaz * ((τ - a) * (n : ℝ) ^ (-(7 / 24 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hts_pow hMhaz) hn_pos.le
    calc ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
          ((∑ k : Fin n, (φN (z k) t - φN (z k) s)) + (n : ℝ) * (Mhaz * (t - s)))
        ≤ ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
            ((n : ℝ) * ((2 * M_N + Mhaz * (τ - a)) * (n : ℝ) ^ (-(7 / 24 : ℝ))) +
              (n : ℝ) * (Mhaz * ((τ - a) * (n : ℝ) ^ (-(7 / 24 : ℝ))))) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_inner hMhaz_term) (by positivity)
      _ = (n : ℝ) * (((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
            ((2 * M_N + 2 * Mhaz * (τ - a)) * (n : ℝ) ^ (-(7 / 24 : ℝ)))) := by ring
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hp : (n : ℝ) ^ (-(7 / 24 : ℝ)) * (n : ℝ) ^ (-(7 / 24 : ℝ)) =
      (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; norm_num
  calc ((M_y / c ^ 2) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
        ((2 * M_N + 2 * Mhaz * (τ - a)) * (n : ℝ) ^ (-(7 / 24 : ℝ)))
      = ((M_y / c ^ 2) * (2 * M_N + 2 * Mhaz * (τ - a))) *
          ((n : ℝ) ^ (-(7 / 24 : ℝ)) * (n : ℝ) ^ (-(7 / 24 : ℝ))) := by ring
    _ = ((M_y / c ^ 2) * (2 * M_N + 2 * Mhaz * (τ - a))) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
        rw [hp]

/-- Uniform $O_{\mathbb{P}}(n^{-7/12})$ rate for the centered bilinear counting-process remainder
on `[a, τ]` under (A1)–(A3). -/
theorem isUniformRateOn_ltrc_bilinear_remainder {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a τ c Mhaz : ℝ} (haτ : a ≤ τ) (hc : 0 < c)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz)
    (hhaz_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ haz u ∧ haz u ≤ Mhaz)
    (hy_lb : ∀ u ∈ Set.Icc a τ, c ≤ ltrcAtRiskProb E T P u)
    (hy_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (u : ℝ) ↦ ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hA3 : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | E ω < T ω ∧ s < T ω ∧ T ω ≤ t ∧ δ ω = true} =
        ∫ u in s..t, ltrcAtRiskProb E T P u * haz u) :
    IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n,
          ltrcCenteredIntegral E T δ haz
            (fun u ↦ -(ltrcEmpAtRisk E T z u - ltrcAtRiskProb E T P u) /
              (ltrcAtRiskProb E T P u) ^ 2) a x (z k))
      (Set.Icc a τ) (7 / 24 + 7 / 24 : ℝ) := by
  have hMhaz : 0 ≤ Mhaz := (hhaz_bd a ⟨le_rfl, haτ⟩).1.trans (hhaz_bd a ⟨le_rfl, haτ⟩).2
  have hN_rate := isUniformRateOn_ltrc_event_emp haτ hE hT hδ hhaz_bd hA3
  let B_bil : ℝ := (1 / c ^ 2) * (1 + Mhaz * (τ - a))
  have hB_pos : 0 < B_bil := by positivity
  intro δ₀ hδ₀
  obtain ⟨M_y, hM_y, N_y, hN_y⟩ := hy_rate (δ₀ / 3) (by positivity)
  obtain ⟨M_N, hM_N, N_N, hN_N⟩ := hN_rate (δ₀ / 3) (by positivity)
  let C_step : ℝ := (M_y / c ^ 2) * (2 * M_N + 2 * Mhaz * (τ - a))
  let M₀ : ℝ := max (2 * C_step + 1) (2 * √(9 * B_bil ^ 2 / (δ₀ / 3)) + 1)
  have hM₀_pos : 0 < M₀ := by positivity
  have hlim_grid : Tendsto (fun n : ℕ ↦ (9 * B_bil ^ 2 / (M₀ / 2) ^ 2) * (n : ℝ) ^ (-(1 / 12 : ℝ)))
      atTop (𝓝 0) :=
    mul_zero ((9 * B_bil ^ 2 / (M₀ / 2) ^ 2) : ℝ) ▸
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
        tendsto_natCast_atTop_atTop).const_mul (9 * B_bil ^ 2 / (M₀ / 2) ^ 2)
  obtain ⟨N_g, hN_g⟩ := (Metric.tendsto_atTop.mp hlim_grid) (δ₀ / 3) (by positivity)
  refine ⟨M₀, hM₀_pos, max (max N_y N_N) (max N_g 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right N_g 1) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let Q : (Fin n → Ω) → ℝ → ℝ := fun z x ↦
    (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : Fin n, ltrcBilinearKernel E T P δ haz a x (z j) (z k)
  let M_grid : ℕ := Nat.ceil ((n : ℝ) ^ (3 / 4 : ℝ))
  have hM_pos : 0 < M_grid := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  have hM_ge : (n : ℝ) ^ (3 / 4 : ℝ) ≤ M_grid := Nat.le_ceil _
  have hM1_le : (M_grid : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le (3 / 4 : ℝ))
    linarith
  let u : ℕ → ℝ := fun r ↦ a + ((r : ℝ) / (M_grid : ℝ)) * (τ - a)
  have hu_mem : ∀ r : ℕ, r ≤ M_grid → u r ∈ Set.Icc a τ := fun r hr ↦ by
    have hMp : (0 : ℝ) < M_grid := Nat.cast_pos.mpr hM_pos
    have h0 : 0 ≤ ((r : ℝ) / (M_grid : ℝ)) * (τ - a) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg r) hMp.le) (sub_nonneg.mpr haτ)
    have h1 : ((r : ℝ) / (M_grid : ℝ)) * (τ - a) ≤ τ - a :=
      mul_le_of_le_one_left (sub_nonneg.mpr haτ) ((div_le_one hMp).mpr (Nat.cast_le.mpr hr))
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  let E_y : Set (Fin n → Ω) :=
    {z | ¬ ∀ w ∈ Set.Icc a τ, |ltrcEmpAtRisk E T z w - ltrcAtRiskProb E T P w| ≤
      M_y * (n : ℝ) ^ (-(7 / 24 : ℝ))}
  let E_N : Set (Fin n → Ω) :=
    {z | ¬ ∀ w ∈ Set.Icc a τ,
      |(n : ℝ)⁻¹ * ∑ k : Fin n,
          (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ w ∧ δ (z k) = true
            then (1 : ℝ) else 0) -
        P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true}| ≤
        M_N * (n : ℝ) ^ (-(7 / 24 : ℝ))}
  let E_grid : ℕ → Set (Fin n → Ω) :=
    fun r ↦ {z | (M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) ≤ |Q z (u r)|}
  have hsub :
      {z : Fin n → Ω | ¬ ∀ x ∈ Set.Icc a τ,
        |(n : ℝ)⁻¹ * ∑ k : Fin n,
          ltrcCenteredIntegral E T δ haz
            (fun w ↦ -(ltrcEmpAtRisk E T z w - ltrcAtRiskProb E T P w) /
              (ltrcAtRiskProb E T P w) ^ 2) a x (z k)| ≤
          M₀ * (n : ℝ) ^ (-(7 / 24 + 7 / 24 : ℝ))} ⊆
        E_y ∪ (E_N ∪ (⋃ r ∈ Finset.range (M_grid + 1), E_grid r)) := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_iUnion₂, not_or, not_or, not_exists] at hnot
    have hok_y : ∀ w ∈ Set.Icc a τ,
        |ltrcEmpAtRisk E T z w - ltrcAtRiskProb E T P w| ≤ M_y * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      by_contra hbad; exact hnot.1 hbad
    have hok_N : ∀ w ∈ Set.Icc a τ,
        |(n : ℝ)⁻¹ * ∑ k : Fin n,
            (if E (z k) < T (z k) ∧ a < T (z k) ∧ T (z k) ≤ w ∧ δ (z k) = true
              then (1 : ℝ) else 0) -
          P.real {ω | E ω < T ω ∧ a < T ω ∧ T ω ≤ w ∧ δ ω = true}| ≤
          M_N * (n : ℝ) ^ (-(7 / 24 : ℝ)) := by
      by_contra hbad; exact hnot.2.1 hbad
    have hok_grid : ∀ r : ℕ, r ≤ M_grid →
        |Q z (u r)| ≤ (M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
      intro r hr
      have hnr := hnot.2.2 r
      rw [not_exists] at hnr
      exact (lt_of_not_ge (hnr (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))).le
    refine hz fun x hx ↦ ?_
    rw [← ltrcBilinearKernel_double_avg_eq haτ hc hE hT hhaz_meas hhaz_bd hy_lb hx hn1 z]
    have hpow_eq : (7 / 24 + 7 / 24 : ℝ) = 7 / 12 := by norm_num
    rw [hpow_eq]
    rcases eq_or_lt_of_le haτ with rfl | hlt
    · have hxa : x = u 0 := by
        have : x = a := le_antisymm hx.2 hx.1
        simp [u, this]
      rw [hxa]
      exact (hok_grid 0 (Nat.zero_le M_grid)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _))
    · have hMp : (0 : ℝ) < M_grid := Nat.cast_pos.mpr hM_pos
      have hlen_pos : 0 < τ - a := sub_pos.mpr hlt
      let t : ℝ := (x - a) / (τ - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hlen_pos.le
      have ht1 : t ≤ 1 := (div_le_one hlen_pos).mpr (sub_le_sub_right hx.2 a)
      let r : ℕ := Nat.floor (t * (M_grid : ℝ))
      have hrM : r ≤ M_grid := Nat.floor_le_of_le (mul_le_of_le_one_left hMp.le ht1)
      have hur_mem := hu_mem r hrM
      have hur_x : u r ≤ x := by
        dsimp only [u]
        have hle_r : (r : ℝ) ≤ t * (M_grid : ℝ) := Nat.floor_le (mul_nonneg ht0 hMp.le)
        have h1 : ((r : ℝ) / (M_grid : ℝ)) * (τ - a) ≤ t * (τ - a) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hMp]
          exact (mul_le_mul_of_nonneg_right hle_r hlen_pos.le).trans_eq (by ring)
        have h2 : t * (τ - a) = x - a := div_mul_cancel₀ _ hlen_pos.ne'
        linarith
      have hxr_len : x - u r ≤ (τ - a) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have hle_r : (r : ℝ) ≤ t * (M_grid : ℝ) := Nat.floor_le (mul_nonneg ht0 hMp.le)
        have hdiff_t : t - (r : ℝ) / (M_grid : ℝ) ≤ (M_grid : ℝ)⁻¹ := by
          have h1 : t * (M_grid : ℝ) - (r : ℝ) ≤ 1 := by
            have hlt_r1 := Nat.lt_floor_add_one (t * (M_grid : ℝ))
            linarith
          have h2 : (t - (r : ℝ) / (M_grid : ℝ)) * (M_grid : ℝ) ≤ 1 := by
            have heq : (t - (r : ℝ) / (M_grid : ℝ)) * (M_grid : ℝ) =
                t * (M_grid : ℝ) - (r : ℝ) := by field_simp [hMp.ne']
            linarith
          rw [← one_div, le_div_iff₀ hMp]
          exact h2
        have h2 : t * (τ - a) = x - a := div_mul_cancel₀ _ hlen_pos.ne'
        have hxur : x - u r = (t - (r : ℝ) / (M_grid : ℝ)) * (τ - a) := by
          dsimp only [u]; linarith
        have hinv_M : (M_grid : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le (3 / 4 : ℝ)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hM_ge
        rw [hxur, mul_comm _ (τ - a)]
        exact mul_le_mul_of_nonneg_left (hdiff_t.trans hinv_M) hlen_pos.le
      have hsb := ltrcBilinear_step_bound haτ hc hM_y.le hE hT hδ hhaz_meas hhaz_bd hy_lb hA3
        hn1 z hok_y hok_N hur_mem.1 hur_x hx.2 hxr_len
      have hstep : |Q z x - Q z (u r)| ≤ (M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by
        refine hsb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _))
        have h2C : 2 * C_step + 1 ≤ M₀ := le_max_left _ _
        dsimp only [C_step] at h2C ⊢
        linarith
      have hgrid := hok_grid r hrM
      calc |Q z x| = |(Q z x - Q z (u r)) + Q z (u r)| := by congr 1; ring
        _ ≤ |Q z x - Q z (u r)| + |Q z (u r)| := abs_add_le _ _
        _ ≤ (M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) + (M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) :=
            add_le_add hstep hgrid
        _ = M₀ * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by ring
  have hgrid_meas : ∀ r ∈ Finset.range (M_grid + 1),
      (Measure.pi fun _ : Fin n ↦ P).real (E_grid r) ≤
        (3 * B_bil ^ 2) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ)) := by
    intro r hr
    have hrM : r ≤ M_grid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hur := hu_mem r hrM
    let Φ : Ω → Ω → ℝ := ltrcBilinearKernel E T P δ haz a (u r)
    have hΦ_meas : Measurable (Function.uncurry Φ) :=
      measurable_ltrcBilinearKernel P hE hT hδ hhaz_meas hur.1
    have hΦ_bd : ∀ z₁ z₂, |Φ z₁ z₂| ≤ B_bil :=
      abs_ltrcBilinearKernel_le haτ hc hE hT hδ hhaz_meas hhaz_bd hy_lb hur
    have hΦ_left : ∀ z₁, ∫ z₂, Φ z₁ z₂ ∂P = 0 :=
      integral_ltrcBilinearKernel_right_zero haτ hc hE hT hδ hhaz_meas hhaz_bd hy_lb hA3 hur
    have hΦ_right : ∀ z₂, ∫ z₁, Φ z₁ z₂ ∂P = 0 :=
      integral_ltrcBilinearKernel_left_zero haτ hc hE hT hhaz_meas hhaz_bd hy_lb hur
    have hmom2 := integral_sq_avg2_le_of_centered hB_pos.le hΦ_meas hΦ_bd hΦ_left hΦ_right n hn1
    let Pn := Measure.pi fun _ : Fin n ↦ P
    have hQ_meas : Measurable (fun z : Fin n → Ω ↦ Q z (u r)) := by
      dsimp only [Q]
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun k _ ↦ ?_) _
      have hcomp : Measurable (Function.uncurry Φ ∘ fun z : Fin n → Ω ↦ (z j, z k)) :=
        hΦ_meas.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
      exact hcomp
    have hQ_int : Integrable (fun z : Fin n → Ω ↦ (Q z (u r)) ^ 2) Pn := by
      refine Integrable.of_bound (hQ_meas.pow_const 2).aestronglyMeasurable (B_bil ^ 2)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      dsimp only [Q]
      have havg : |∑ j : Fin n, ∑ k : Fin n, Φ (z j) (z k)| ≤ (n : ℝ) ^ 2 * B_bil := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hrow : ∀ j ∈ Finset.univ, |∑ k : Fin n, Φ (z j) (z k)| ≤ (n : ℝ) * B_bil :=
          fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun k _ ↦ hΦ_bd (z j) (z k)).trans_eq
              (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
        refine (Finset.sum_le_sum hrow).trans_eq ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      have hq_abs : |(n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : Fin n, Φ (z j) (z k)| ≤ B_bil := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hn_pos))]
        refine (mul_le_mul_of_nonneg_left havg (sq_nonneg _)).trans_eq ?_
        field_simp [hn_pos.ne']
      exact sq_le_sq' (by linarith [(abs_le.mp hq_abs).1]) ((abs_le.mp hq_abs).2)
    have hthresh_pos : 0 < (M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ)) := by positivity
    have hmarkov : Pn.real (E_grid r) ≤
        (∫ z, (Q z (u r)) ^ 2 ∂Pn) / ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2 := by
      have hset_eq : E_grid r =
          {z : Fin n → Ω | ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2 ≤ (Q z (u r)) ^ 2} := by
        ext z
        simp only [E_grid, Set.mem_ofPred_eq]
        constructor
        · intro h
          rw [← sq_abs (Q z (u r))]
          exact sq_le_sq' (by linarith [hthresh_pos]) h
        · intro h
          rw [← sq_abs (Q z (u r))] at h
          by_contra! hlt
          exact (sq_lt_sq' (by linarith [abs_nonneg (Q z (u r))]) hlt).not_ge h
      rw [hset_eq, le_div_iff₀ (sq_pos_of_pos hthresh_pos)]
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := Pn) (f := fun z ↦ (Q z (u r)) ^ 2)
        (.of_forall fun z ↦ sq_nonneg (Q z (u r))) hQ_int
        (((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2)
      linarith
    refine hmarkov.trans ?_
    have hdenom :
        (n : ℝ) ^ 2 * ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2 =
          (M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ) := by
      have hp : (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2 = (n : ℝ) ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_two ((n : ℝ) ^ (-(7 / 12 : ℝ))), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (n : ℝ) ^ 2 * ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2
          = (M₀ / 2) ^ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2) := by ring
        _ = (M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ) := by rw [hp]
    calc (∫ z, (Q z (u r)) ^ 2 ∂Pn) / ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2
        ≤ (3 * B_bil ^ 2 / (n : ℝ) ^ 2) / ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_right hmom2 (sq_nonneg _)
      _ = (3 * B_bil ^ 2) / ((n : ℝ) ^ 2 * ((M₀ / 2) * (n : ℝ) ^ (-(7 / 12 : ℝ))) ^ 2) := by ring
      _ = (3 * B_bil ^ 2) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ)) := by rw [hdenom]
  have hunion_grid :
      (Measure.pi fun _ : Fin n ↦ P).real (⋃ r ∈ Finset.range (M_grid + 1), E_grid r) ≤
        δ₀ / 3 := by
    have hun : (Measure.pi fun _ : Fin n ↦ P).real (⋃ r ∈ Finset.range (M_grid + 1), E_grid r) ≤
        ((M_grid : ℝ) + 1) * ((3 * B_bil ^ 2) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ))) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine (measure_biUnion_finset_le (Finset.range (M_grid + 1)) E_grid).trans ?_
      have hsum_le : ∑ r ∈ Finset.range (M_grid + 1), (Measure.pi fun _ : Fin n ↦ P) (E_grid r) ≤
          ∑ _r ∈ Finset.range (M_grid + 1),
            ENNReal.ofReal ((3 * B_bil ^ 2) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ))) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hgrid_meas r hr)
      refine hsum_le.trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Nat.cast_add, Nat.cast_one]
    have hpow_grid : (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (5 / 6 : ℝ) = (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_sub hn_pos]
      congr 1; norm_num
    have h2 : ((M_grid : ℝ) + 1) * ((3 * B_bil ^ 2) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ))) ≤
        (9 * B_bil ^ 2 / (M₀ / 2) ^ 2) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right hM1_le (by positivity)).trans_eq ?_
      calc (3 * (n : ℝ) ^ (3 / 4 : ℝ)) *
            ((3 * B_bil ^ 2) / ((M₀ / 2) ^ 2 * (n : ℝ) ^ (5 / 6 : ℝ)))
          = (9 * B_bil ^ 2 / (M₀ / 2) ^ 2) *
              ((n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (5 / 6 : ℝ)) := by ring
        _ = (9 * B_bil ^ 2 / (M₀ / 2) ^ 2) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by rw [hpow_grid]
    have h3 : (9 * B_bil ^ 2 / (M₀ / 2) ^ 2) * (n : ℝ) ^ (-(1 / 12 : ℝ)) ≤ δ₀ / 3 := by
      have hdist := hN_g n (le_trans (le_trans (le_max_left N_g 1) (le_max_right _ _)) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    exact hun.trans (h2.trans h3)
  have hu1 := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P)
    E_y (E_N ∪ ⋃ r ∈ Finset.range (M_grid + 1), E_grid r)
  have hu2 := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P)
    E_N (⋃ r ∈ Finset.range (M_grid + 1), E_grid r)
  have hy_err := hN_y n (le_trans (le_trans (le_max_left N_y N_N) (le_max_left _ _)) hn)
  have hN_err := hN_N n (le_trans (le_trans (le_max_right N_y N_N) (le_max_left _ _)) hn)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  linarith

end BilinearRemainderRate

end ProbabilityTheory
