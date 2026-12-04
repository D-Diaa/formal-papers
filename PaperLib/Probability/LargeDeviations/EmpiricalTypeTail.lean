module

public import PaperLib.Probability.LargeDeviations.Sanov
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Empirical Type Cardinality, Finite-Alphabet Pinsker Bounds, and Tail Concentration

Tight stars-and-bars bound on the number of empirical $(n + 1)$-types on a nonempty finite
alphabet, finite-alphabet Pinsker $\ell^1$ and $\ell^2$ inequalities against
`InformationTheory.klDiv`, and non-asymptotic polynomial-times-exponential empirical-type tail
concentration bounds combining Csiszár's method of types with Pinsker's inequality.

## Main declarations

- `ProbabilityTheory.ncard_empiricalTypes_le_pow_card_sub_one`
- `ProbabilityTheory.sum_abs_measureReal_sub_le_tvDist`
- `ProbabilityTheory.ofReal_sq_l1_le_two_mul_klDiv`
- `ProbabilityTheory.sq_l1_le_two_mul_toReal_klDiv`
- `ProbabilityTheory.ofReal_sq_l2_le_two_mul_klDiv`
- `ProbabilityTheory.sq_l2_le_two_mul_toReal_klDiv`
- `ProbabilityTheory.sum_pi_typeClass_l1_gt_le`
- `ProbabilityTheory.sum_pi_typeClass_l2_gt_le`
-/

public section

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Tight stars-and-bars cardinality bound for empirical types -/

section TypeCardinality

/-- Tight stars-and-bars bound on the number of `(n + 1)`-types over a nonempty finite
alphabet `α`: `(empiricalTypes α n).ncard ≤ (n + 2) ^ (Fintype.card α - 1)`. -/
theorem ncard_empiricalTypes_le_pow_card_sub_one {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (n : ℕ) :
    (TauCeti.Probability.empiricalTypes α n).ncard ≤ (n + 2) ^ (Fintype.card α - 1) := by
  classical
  let a₀ : α := Classical.arbitrary α
  let S := (TauCeti.Probability.finite_empiricalTypes (α := α) n).toFinset
  rw [Set.ncard_eq_toFinset_card _ (TauCeti.Probability.finite_empiricalTypes (α := α) n)]
  have hchoose : ∀ ν : S, ∃ f : {a : α // a ≠ a₀} → Fin (n + 2),
      ∃ k : α → ℕ, (∑ a : α, k a = n + 1) ∧ (∀ a : {a : α // a ≠ a₀}, (f a : ℕ) = k a.1) ∧
        ∀ a : α, (ν.1 : Measure α) {a} = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (k a : ℝ≥0∞) := by
    rintro ⟨ν, hνS⟩
    obtain ⟨x, hx⟩ := TauCeti.Probability.mem_empiricalTypes_iff.mp
      ((TauCeti.Probability.finite_empiricalTypes (α := α) n).mem_toFinset.mp hνS)
    let k : α → ℕ := fun a ↦ (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card
    have hsum : ∑ a : α, k a = n + 1 := by
      have hu : (Finset.univ.biUnion fun a : α ↦
          Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a) = Finset.univ := by ext i; simp
      have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
          (fun a ↦ Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a) :=
        fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
          hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
      simpa [k, hu] using (Finset.card_biUnion hdisj).symm
    have hlt : ∀ a : α, k a < n + 2 := fun a ↦ by
      have hle : k a ≤ ∑ b : α, k b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    refine ⟨fun a ↦ ⟨k a.1, hlt a.1⟩, k, hsum, fun _ ↦ rfl, fun a ↦ ?_⟩
    change (ν : Measure α) {a} = _
    rw [← hx, TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
      Fintype.card_fin]
    congr 1
    dsimp only [k]
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]
  choose Φ k hk_sum hk_eq hk_meas using hchoose
  have hcard_eq : Fintype.card {x : α // x = a₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a₀, rfl⟩, fun ⟨b, hb⟩ ↦ Subtype.ext hb⟩
  have hcard_ne : Fintype.card {a : α // a ≠ a₀} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl (fun a : α ↦ a = a₀), hcard_eq]
  have hcard : Fintype.card ({a : α // a ≠ a₀} → Fin (n + 2)) =
      (n + 2) ^ (Fintype.card α - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_ne]
  rw [← Fintype.card_coe S, ← hcard]
  refine Fintype.card_le_of_injective Φ fun ν₁ ν₂ h12 ↦ Subtype.ext <|
      ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_singleton fun a ↦ ?_
  have hk_ne : ∀ b : α, b ≠ a₀ → k ν₁ b = k ν₂ b := fun b hb ↦ by
    have hval := congrArg Fin.val (congrFun h12 ⟨b, hb⟩)
    simpa [hk_eq ν₁ ⟨b, hb⟩, hk_eq ν₂ ⟨b, hb⟩] using hval
  have hk_a0 : k ν₁ a₀ = k ν₂ a₀ := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset α) (k ν₁) (Finset.mem_univ a₀)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset α) (k ν₂) (Finset.mem_univ a₀)
    have herase : ∑ b ∈ Finset.univ.erase a₀, k ν₁ b =
        ∑ b ∈ Finset.univ.erase a₀, k ν₂ b :=
      Finset.sum_congr rfl fun b hb ↦ hk_ne b (Finset.mem_erase.mp hb).1
    have h12sum : ∑ b : α, k ν₁ b = ∑ b : α, k ν₂ b := (hk_sum ν₁).trans (hk_sum ν₂).symm
    omega
  have hk_all : k ν₁ a = k ν₂ a := if ha : a = a₀ then ha ▸ hk_a0 else hk_ne a ha
  rw [hk_meas ν₁ a, hk_meas ν₂ a, hk_all]

end TypeCardinality

/-! ### 2. Finite-alphabet Pinsker $\ell^1$ and $\ell^2$ inequalities -/

section FinitePinsker

private lemma sum_sq_le_sq_sum_abs {α : Type*} [Fintype α] (f : α → ℝ) :
    ∑ a : α, (f a) ^ 2 ≤ (∑ a : α, |f a|) ^ 2 := by
  simpa only [sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a ↦ |f a|)
      (fun _ _ ↦ abs_nonneg _)

/-- Total variation distance on a finite measurable space bounds the $\ell^1$ distance between
the singleton mass vectors of two probability measures. -/
theorem sum_abs_measureReal_sub_le_tvDist {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∑ a : α, |μ.real {a} - ν.real {a}| ≤ tvDist μ ν := by
  classical
  let s : Finset α := Finset.univ.filter fun a ↦ ν.real {a} ≤ μ.real {a}
  have hsum_one (ρ : Measure α) [IsProbabilityMeasure ρ] : ∑ a : α, ρ.real {a} = 1 := by
    have h1 : ∑ a : α, ρ {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hdiff_zero : ∑ a : α, (μ.real {a} - ν.real {a}) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_one μ, hsum_one ν, sub_self]
  have hsplit_diff :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ ν.real {a} ≤ μ.real {a})
      (fun a ↦ μ.real {a} - ν.real {a})).trans hdiff_zero
  have hcompl_eq :
      ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
        (ν.real {a} - μ.real {a}) =
      ∑ a ∈ s, (μ.real {a} - ν.real {a}) := by
    have hneg : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
        (ν.real {a} - μ.real {a}) =
        - ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
          (μ.real {a} - ν.real {a}) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hneg]
    change _ = ∑ a ∈ Finset.univ.filter (fun a ↦ ν.real {a} ≤ μ.real {a}),
      (μ.real {a} - ν.real {a})
    linarith
  have hl1_eq : ∑ a : α, |μ.real {a} - ν.real {a}| =
      2 * ∑ a ∈ s, (μ.real {a} - ν.real {a}) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ ν.real {a} ≤ μ.real {a})
      (fun a ↦ |μ.real {a} - ν.real {a}|)]
    have hs_eq : ∑ a ∈ s, |μ.real {a} - ν.real {a}| =
        ∑ a ∈ s, (μ.real {a} - ν.real {a}) :=
      Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg <|
        sub_nonneg.mpr (Finset.mem_filter.mp ha).2
    have hsc_eq : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
          |μ.real {a} - ν.real {a}| =
        ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
          (ν.real {a} - μ.real {a}) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hlt : μ.real {a} < ν.real {a} := not_le.mp (Finset.mem_filter.mp ha).2
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    change (∑ a ∈ s, |μ.real {a} - ν.real {a}|) + _ = _
    rw [hs_eq, hsc_eq, hcompl_eq, two_mul]
  have hmeas_s (ρ : Measure α) [IsProbabilityMeasure ρ] :
      ρ.real (s : Set α) = ∑ a ∈ s, ρ.real {a} := by
    rw [measureReal_def, ← sum_measure_singleton (s := s) (μ := ρ),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hν_le_μ : ν (s : Set α) ≤ μ (s : Set α) := by
    rw [← sum_measure_singleton (s := s) (μ := ν), ← sum_measure_singleton (s := s) (μ := μ)]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    exact (ENNReal.toReal_le_toReal (measure_ne_top ν _) (measure_ne_top μ _)).mp
      (Finset.mem_filter.mp ha).2
  have hetv : 2 * (μ (s : Set α) - ν (s : Set α)) ≤ etvDist μ ν := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]
    gcongr
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A)
      (s : Set α) (s : Set α).toFinite.measurableSet
  have hr := ENNReal.toReal_mono (etvDist_ne_top μ ν) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_sub_of_le hν_le_μ (measure_ne_top μ _),
    ← measureReal_def, ← measureReal_def, hmeas_s μ, hmeas_s ν,
    ← Finset.sum_sub_distrib] at hr
  simpa [hl1_eq, tvDist] using hr

/-- Extended-valued finite-alphabet Pinsker $\ell^1$ inequality, holding unconditionally without
absolute continuity or finiteness of `klDiv μ ν`. -/
theorem ofReal_sq_l1_le_two_mul_klDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ENNReal.ofReal ((∑ a : α, |μ.real {a} - ν.real {a}|) ^ 2) ≤ 2 * klDiv μ ν := by
  have h1 : (∑ a : α, |μ.real {a} - ν.real {a}|) ^ 2 ≤ (tvDist μ ν) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (sum_abs_measureReal_sub_le_tvDist μ ν) 2
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [tvDist, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
  exact TauCeti.etvDist_sq_le_two_mul_klDiv

/-- Real-valued finite-alphabet Pinsker $\ell^1$ inequality when `klDiv μ ν ≠ ∞`. -/
theorem sq_l1_le_two_mul_toReal_klDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    (∑ a : α, |μ.real {a} - ν.real {a}|) ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (ofReal_sq_l1_le_two_mul_klDiv μ ν)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

/-- Extended-valued finite-alphabet Pinsker $\ell^2$ inequality, holding unconditionally without
absolute continuity or finiteness of `klDiv μ ν`. -/
theorem ofReal_sq_l2_le_two_mul_klDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ENNReal.ofReal (∑ a : α, (μ.real {a} - ν.real {a}) ^ 2) ≤ 2 * klDiv μ ν :=
  (ENNReal.ofReal_le_ofReal (sum_sq_le_sq_sum_abs _)).trans
    (ofReal_sq_l1_le_two_mul_klDiv μ ν)

/-- Real-valued finite-alphabet Pinsker $\ell^2$ inequality when `klDiv μ ν ≠ ∞`. -/
theorem sq_l2_le_two_mul_toReal_klDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    ∑ a : α, (μ.real {a} - ν.real {a}) ^ 2 ≤ 2 * (klDiv μ ν).toReal :=
  (sum_sq_le_sq_sum_abs _).trans (sq_l1_le_two_mul_toReal_klDiv μ ν hfin)

end FinitePinsker

/-! ### 3. Non-asymptotic empirical type tail concentration bounds -/

section TypeTail

private lemma card_sub_one_real {α : Type*} [Fintype α] [Nonempty α] :
    ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Non-asymptotic $\ell^1$ empirical-type tail concentration bound: for any nonempty finite
alphabet `α`, probability measure `μ`, sample size `n + 1`, and threshold `a ≥ 0` with
`2 + 2 * |α| ≤ a ^ 2`, the product-measure probability of all `(n + 1)`-types at $\ell^1$ distance
exceeding `a * sqrt (log (n + 1) / (n + 1))` from `μ` is at most `exp (|α| - 1) / (n + 1) ^ 2`. -/
theorem sum_pi_typeClass_l1_gt_le {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : 2 + 2 * (Fintype.card α : ℝ) ≤ a ^ 2) :
    ∑ ν ∈ @Finset.filter (ProbabilityMeasure α)
        (fun ν ↦ a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) <
          ∑ x : α, |(ν : Measure α).real {x} - (μ : Measure α).real {x}|)
        (Classical.decPred _)
        (TauCeti.Probability.finite_empiricalTypes (α := α) n).toFinset,
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α))
        (TauCeti.Probability.typeClass n ν)).toReal ≤
      Real.exp ((Fintype.card α : ℝ) - 1) / ((n + 1 : ℝ) ^ 2) := by
  classical
  let S := (TauCeti.Probability.finite_empiricalTypes (α := α) n).toFinset
  let T := @Finset.filter (ProbabilityMeasure α)
    (fun ν ↦ a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) <
      ∑ x : α, |(ν : Measure α).real {x} - (μ : Measure α).real {x}|)
    (Classical.decPred _) S
  let mμ := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)
  change ∑ ν ∈ T, (mμ (TauCeti.Probability.typeClass n ν)).toReal ≤ _
  rcases n with _ | m
  · have hle1 : ∑ ν ∈ T, (mμ (TauCeti.Probability.typeClass 0 ν)).toReal ≤ 1 := by
      have hsum : ∑ ν ∈ T, mμ (TauCeti.Probability.typeClass 0 ν) ≤ 1 := by
        rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ TauCeti.Probability.disjoint_typeClass hne)
          (fun _ _ ↦ .of_discrete)]
        exact prob_le_one
      have hr := ENNReal.toReal_mono (by simp) hsum
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hr
      simpa using hr
    have hexp1 : (1 : ℝ) ≤ Real.exp ((Fintype.card α : ℝ) - 1) := by
      refine Real.one_le_exp ?_
      have hcard : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
      linarith
    simpa using hle1.trans hexp1
  · let n := m + 1
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n + 1 : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast (by omega : 1 < n + 1)
    have hq_pos : 0 < Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := div_pos hlog_pos hn_pos
    have hterm : ∀ ν ∈ T,
        (mμ (TauCeti.Probability.typeClass n ν)).toReal ≤
          ((n + 1 : ℝ) ^ (1 + Fintype.card α))⁻¹ := by
      intro ν hν
      have hgt : a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) <
          ∑ x : α, |(ν : Measure α).real {x} - (μ : Measure α).real {x}| :=
        (Finset.mem_filter.mp hν).2
      have hthr_nonneg : 0 ≤ a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) :=
        mul_nonneg ha0 (Real.sqrt_nonneg _)
      have hsq_lt : (a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ))) ^ 2 <
          (∑ x : α, |(ν : Measure α).real {x} - (μ : Measure α).real {x}|) ^ 2 := by
        nlinarith
      rw [mul_pow, Real.sq_sqrt hq_pos.le] at hsq_lt
      let c : ℝ := (1 + (Fintype.card α : ℝ)) * (Real.log (n + 1 : ℝ) / (n + 1 : ℝ))
      have hc_nonneg : 0 ≤ c := by positivity
      have h2c_lt : 2 * c <
          (∑ x : α, |(ν : Measure α).real {x} - (μ : Measure α).real {x}|) ^ 2 := by
        have ha_mul : (2 + 2 * (Fintype.card α : ℝ)) * (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) ≤
            a ^ 2 * (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right ha hq_pos.le
        have h2c_eq : 2 * c =
            (2 + 2 * (Fintype.card α : ℝ)) * (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) := by
          dsimp [c]; ring
        linarith
      have hkl : ENNReal.ofReal c ≤ TauCeti.Probability.sanovRate μ ν := by
        have h1 : 2 * ENNReal.ofReal c ≤ 2 * TauCeti.Probability.sanovRate μ ν := by
          rw [show (2 : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal (2 * c) by
            rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]]
          exact (ENNReal.ofReal_le_ofReal h2c_lt.le).trans
            (by rw [TauCeti.Probability.sanovRate_def]
                exact ofReal_sq_l1_le_two_mul_klDiv (ν : Measure α) (μ : Measure α))
        exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h1
      have hpi_le : mμ (TauCeti.Probability.typeClass n ν) ≤
          ENNReal.ofReal (Real.exp (-(1 + (Fintype.card α : ℝ)) * Real.log (n + 1 : ℝ))) := by
        refine (TauCeti.Probability.pi_typeClass_le_exp_neg_mul_sanovRate μ ν n).trans ?_
        have hc_ereal : (c : EReal) ≤ (TauCeti.Probability.sanovRate μ ν : EReal) := by
          have hce : (ENNReal.ofReal c : EReal) ≤ (TauCeti.Probability.sanovRate μ ν : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hkl
          rwa [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hc_nonneg] at hce
        have hmul : -((n + 1 : ℝ) : EReal) * (TauCeti.Probability.sanovRate μ ν : EReal) ≤
            -((n + 1 : ℝ) : EReal) * (c : EReal) := by
          rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ) : EReal))]
          exact EReal.mul_le_mul_of_nonpos_right hc_ereal
            (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
        have hexp_arg : -((n + 1 : ℝ) : EReal) * (c : EReal) =
            ((-(1 + (Fintype.card α : ℝ)) * Real.log (n + 1 : ℝ) : ℝ) : EReal) := by
          rw [← EReal.coe_neg, ← EReal.coe_mul]
          congr 1
          dsimp [c]
          have hne : (n + 1 : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
        refine (EReal.exp_monotone hmul).trans_eq ?_
        rw [hexp_arg, EReal.exp_coe]
      have hexp_eq :
          Real.exp (-(1 + (Fintype.card α : ℝ)) * Real.log (n + 1 : ℝ)) =
            ((n + 1 : ℝ) ^ (1 + Fintype.card α))⁻¹ := by
        rw [show -(1 + (Fintype.card α : ℝ)) * Real.log (n + 1 : ℝ) =
            ((1 + Fintype.card α : ℕ) : ℝ) * Real.log ((n + 1 : ℝ)⁻¹) by
          rw [Real.log_inv]; push_cast; ring]
        rw [Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hn_pos), inv_pow]
      rw [hexp_eq] at hpi_le
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpi_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hsum_le : ∑ ν ∈ T, (mμ (TauCeti.Probability.typeClass n ν)).toReal ≤
        (T.card : ℝ) * ((n + 1 : ℝ) ^ (1 + Fintype.card α))⁻¹ := by
      refine (Finset.sum_le_sum fun ν hν ↦ hterm ν hν).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hT_card : (T.card : ℝ) ≤ (n + 2 : ℝ) ^ (Fintype.card α - 1) := by
      have h1 : T.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
      have h2 : S.card ≤ (n + 2) ^ (Fintype.card α - 1) := by
        rw [← Set.ncard_eq_toFinset_card _ (TauCeti.Probability.finite_empiricalTypes (α := α) n)]
        exact ncard_empiricalTypes_le_pow_card_sub_one n
      exact_mod_cast h1.trans h2
    have hdiv_le : (T.card : ℝ) * ((n + 1 : ℝ) ^ (1 + Fintype.card α))⁻¹ ≤
        ((n + 2 : ℝ) / (n + 1 : ℝ)) ^ (Fintype.card α - 1) / ((n + 1 : ℝ) ^ 2) := by
      refine (mul_le_mul_of_nonneg_right hT_card (by positivity)).trans_eq ?_
      have hpow_eq : 1 + Fintype.card α = (Fintype.card α - 1) + 2 := by
        have := Fintype.card_pos (α := α); omega
      rw [hpow_eq, pow_add, div_pow]
      have hne : (n + 1 : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    have hratio_le : ((n + 2 : ℝ) / (n + 1 : ℝ)) ^ (Fintype.card α - 1) ≤
        Real.exp ((Fintype.card α : ℝ) - 1) := by
      have hbase : (n + 2 : ℝ) / (n + 1 : ℝ) ≤ Real.exp 1 := by
        have h2 : (n + 2 : ℝ) / (n + 1 : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hn_pos]; linarith
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans h2e
      refine (pow_le_pow_left₀ (by positivity) hbase _).trans_eq ?_
      rw [← Real.exp_nat_mul, mul_one, card_sub_one_real]
    exact hsum_le.trans <| hdiv_le.trans <| div_le_div_of_nonneg_right hratio_le (by positivity)

/-- Non-asymptotic $\ell^2$ empirical-type tail concentration bound: for any nonempty finite
alphabet `α`, probability measure `μ`, sample size `n + 1`, and threshold `a ≥ 0` with
`2 + 2 * |α| ≤ a ^ 2`, the product-measure probability of all `(n + 1)`-types at $\ell^2$ distance
exceeding `a * sqrt (log (n + 1) / (n + 1))` from `μ` is at most `exp (|α| - 1) / (n + 1) ^ 2`. -/
theorem sum_pi_typeClass_l2_gt_le {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : 2 + 2 * (Fintype.card α : ℝ) ≤ a ^ 2) :
    ∑ ν ∈ @Finset.filter (ProbabilityMeasure α)
        (fun ν ↦ a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) <
          Real.sqrt (∑ x : α, ((ν : Measure α).real {x} - (μ : Measure α).real {x}) ^ 2))
        (Classical.decPred _)
        (TauCeti.Probability.finite_empiricalTypes (α := α) n).toFinset,
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α))
        (TauCeti.Probability.typeClass n ν)).toReal ≤
      Real.exp ((Fintype.card α : ℝ) - 1) / ((n + 1 : ℝ) ^ 2) := by
  classical
  let S := (TauCeti.Probability.finite_empiricalTypes (α := α) n).toFinset
  have hsub :
      (@Finset.filter (ProbabilityMeasure α)
        (fun ν ↦ a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) <
          Real.sqrt (∑ x : α, ((ν : Measure α).real {x} - (μ : Measure α).real {x}) ^ 2))
        (Classical.decPred _) S) ⊆
      (@Finset.filter (ProbabilityMeasure α)
        (fun ν ↦ a * Real.sqrt (Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) <
          ∑ x : α, |(ν : Measure α).real {x} - (μ : Measure α).real {x}|)
        (Classical.decPred _) S) := by
    intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨hνS, hlt⟩
    refine Finset.mem_filter.mpr ⟨hνS, hlt.trans_le ?_⟩
    have hsq := Real.sqrt_le_sqrt (sum_sq_le_sq_sum_abs
      fun x ↦ (ν : Measure α).real {x} - (μ : Measure α).real {x})
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hsq
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
    (sum_pi_typeClass_l1_gt_le μ n ha0 ha)

end TypeTail

end ProbabilityTheory
