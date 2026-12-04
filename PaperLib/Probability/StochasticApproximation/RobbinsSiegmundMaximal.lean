module

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Maximal Inequality for Robbins–Siegmund Almost-Supermartingales

This file establishes the finite-horizon Robbins–Siegmund maximal inequality (Proposition 2 of
Robbins and Siegmund, 1971) for nonnegative almost-supermartingales on a finite measure space,
together with conditional-expectation and unconditional probability bounds.

## Main declarations

* `MeasureTheory.IsAlmostSupermartingale.setIntegral_max_ge_le`: for a Robbins–Siegmund
  almost-supermartingale `(Z, 0, D, ξ)`, an event `B ∈ ℱ m`, `m ≤ n`, and `a : ℝ`,
  `a * μ.real (B ∩ {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω})` is bounded by
  `∫ ω in B, Z m ω ∂μ + ∑ k ∈ Finset.Ico m n, ∫ ω in B, ξ k ω ∂μ`.
* `MeasureTheory.IsAlmostSupermartingale.measure_max_ge_le`: unconditional maximal probability
  inequality over `B = Set.univ`.
* `MeasureTheory.IsAlmostSupermartingale.condExp_indicator_max_ge_le`: conditional maximal
  inequality in product form `a * μ[1_E | ℱ m] ≤ᵐ[μ] Z m + μ[∑_{k=m}^{n-1} ξ k | ℱ m]`.
* `MeasureTheory.IsAlmostSupermartingale.max_ineq_prob_le`: scaled conditional form dividing by `a`.
-/

public section

open Filter Finset Set
open scoped MeasureTheory

namespace MeasureTheory

section MaximalInequality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {Z D ξ : ℕ → Ω → ℝ}

private def maxHitLevel (Z : ℕ → Ω → ℝ) (a : ℝ) (m k : ℕ) : Set Ω :=
  {ω | ∀ j ∈ Finset.Ico m k, Z j ω < a}

private lemma measurableSet_maxHitLevel (hZ : StronglyAdapted ℱ Z) (a : ℝ) (m k : ℕ) :
    MeasurableSet[ℱ k] (maxHitLevel Z a m k) := by
  have heq : maxHitLevel Z a m k = ⋂ j ∈ Finset.Ico m k, {ω | Z j ω < a} := by
    ext ω; simp [maxHitLevel]
  rw [heq]
  refine Finset.measurableSet_biInter (Finset.Ico m k) fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Ico.mp hj).2.le
  exact ℱ.mono hjk _ (measurableSet_lt (hZ j).measurable measurable_const)

private lemma measurableSet_maxHitLevel_succ (hZ : StronglyAdapted ℱ Z) (a : ℝ) (m k : ℕ)
    (hmk : m ≤ k) : MeasurableSet[ℱ k] (maxHitLevel Z a m (k + 1)) := by
  have heq : maxHitLevel Z a m (k + 1) =
      maxHitLevel Z a m k ∩ {ω | Z k ω < a} := by
    ext ω
    simp only [maxHitLevel, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun j hj ↦ h j ?_, h k ?_⟩
      · exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
          lt_trans (Finset.mem_Ico.mp hj).2 (Nat.lt_succ_self k)⟩
      · exact Finset.mem_Ico.mpr ⟨hmk, Nat.lt_succ_self k⟩
    · rintro ⟨h1, h2⟩ j hj
      rw [Finset.mem_Ico] at hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj.2) with rfl | hlt
      · exact h2
      · exact h1 j (Finset.mem_Ico.mpr ⟨hj.1, hlt⟩)
  rw [heq]
  exact (measurableSet_maxHitLevel hZ a m k).inter
    (measurableSet_lt (hZ k).measurable measurable_const)

private def firstHitAt (Z : ℕ → Ω → ℝ) (a : ℝ) (m k : ℕ) : Set Ω :=
  maxHitLevel Z a m k ∩ {ω | a ≤ Z k ω}

private lemma measurableSet_firstHitAt (hZ : StronglyAdapted ℱ Z) (a : ℝ) (m k : ℕ) :
    MeasurableSet[ℱ k] (firstHitAt Z a m k) :=
  (measurableSet_maxHitLevel hZ a m k).inter (measurableSet_le measurable_const (hZ k).measurable)

private lemma maxHitLevel_partition (Z : ℕ → Ω → ℝ) (a : ℝ) {m k : ℕ} (hmk : m ≤ k) :
    maxHitLevel Z a m k = firstHitAt Z a m k ∪ maxHitLevel Z a m (k + 1) := by
  ext ω
  simp only [firstHitAt, maxHitLevel, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_cases hk : a ≤ Z k ω
    · exact Or.inl ⟨h, hk⟩
    · refine Or.inr fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj.2) with rfl | hlt
      · exact lt_of_not_ge hk
      · exact h j (Finset.mem_Ico.mpr ⟨hj.1, hlt⟩)
  · rintro (⟨h, _⟩ | h) j hj
    · exact h j hj
    · exact h j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        lt_trans (Finset.mem_Ico.mp hj).2 (Nat.lt_succ_self k)⟩)

private lemma disjoint_firstHitAt_maxHitLevel_succ (Z : ℕ → Ω → ℝ) (a : ℝ) {m k : ℕ}
    (hmk : m ≤ k) : Disjoint (firstHitAt Z a m k) (maxHitLevel Z a m (k + 1)) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  have hk : Z k ω < a := h2 k (Finset.mem_Ico.mpr ⟨hmk, Nat.lt_succ_self k⟩)
  exact not_le_of_gt hk h1.2

private lemma pairwiseDisjoint_firstHitAt (Z : ℕ → Ω → ℝ) (a : ℝ) (m : ℕ) :
    Set.PairwiseDisjoint (Set.Ici m) (firstHitAt Z a m) := by
  intro j hj k hk hjk
  rw [Function.onFun, Set.disjoint_left]
  intro ω hω1 hω2
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · exact not_le_of_gt (hω2.1 j (Finset.mem_Ico.mpr ⟨hj, hlt⟩)) hω1.2
  · exact not_le_of_gt (hω1.1 k (Finset.mem_Ico.mpr ⟨hk, hlt⟩)) hω2.2

private lemma biUnion_firstHitAt_eq (Z : ℕ → Ω → ℝ) (a : ℝ) (m n : ℕ) :
    (⋃ k ∈ Finset.Icc m n, firstHitAt Z a m k) = {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω} := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, _, h2⟩
    exact ⟨k, hk, h2⟩
  · rintro ⟨k, hk, hka⟩
    classical
    have hne : ((Finset.Icc m n).filter fun j ↦ a ≤ Z j ω).Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk, hka⟩⟩
    let k0 := ((Finset.Icc m n).filter fun j ↦ a ≤ Z j ω).min' hne
    have hk0_mem := Finset.min'_mem _ hne
    rw [Finset.mem_filter, Finset.mem_Icc] at hk0_mem
    refine ⟨k0, hk0_mem.1, fun j hj ↦ ?_, hk0_mem.2⟩
    rw [Finset.mem_Ico] at hj
    by_contra hnot
    have hj_mem : j ∈ (Finset.Icc m n).filter fun l ↦ a ≤ Z l ω :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj.1, hj.2.le.trans hk0_mem.1.2⟩,
        not_lt.mp hnot⟩
    exact absurd (Finset.min'_le _ _ hj_mem) (not_le_of_gt hj.2)

private lemma setIntegral_step_le [IsFiniteMeasure μ]
    (hZ : IsAlmostSupermartingale Z 0 D ξ ℱ μ)
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (a : ℝ) {m k : ℕ} {B : Set Ω} (hBm : MeasurableSet[ℱ m] B) (hmk : m ≤ k) :
    ∫ ω in B ∩ maxHitLevel Z a m (k + 1), Z (k + 1) ω ∂μ ≤
      ∫ ω in B ∩ maxHitLevel Z a m (k + 1), Z k ω ∂μ + ∫ ω in B, ξ k ω ∂μ := by
  have hE_fk : MeasurableSet[ℱ k] (B ∩ maxHitLevel Z a m (k + 1)) :=
    (ℱ.mono hmk _ hBm).inter (measurableSet_maxHitLevel_succ hZ.stronglyAdapted_V a m k hmk)
  have hcond : ∫ ω in B ∩ maxHitLevel Z a m (k + 1), Z (k + 1) ω ∂μ =
      ∫ ω in B ∩ maxHitLevel Z a m (k + 1), μ[Z (k + 1) | ℱ k] ω ∂μ :=
    (setIntegral_condExp (ℱ.le k) (hZ.integrable_V (k + 1)) hE_fk).symm
  have hle_rhs : μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ Z k ω + ξ k ω := by
    filter_upwards [hZ.condExp_le k, hZ.ae_nonneg_D k] with ω hle hD
    dsimp only [Pi.zero_apply] at hle hD
    linarith
  have hstep1 : ∫ ω in B ∩ maxHitLevel Z a m (k + 1), μ[Z (k + 1) | ℱ k] ω ∂μ ≤
      ∫ ω in B ∩ maxHitLevel Z a m (k + 1), (Z k ω + ξ k ω) ∂μ :=
    setIntegral_mono_ae integrable_condExp.integrableOn
      ((hZ.integrable_V k).add (hξ_int k)).integrableOn hle_rhs
  have hsplit : ∫ ω in B ∩ maxHitLevel Z a m (k + 1), (Z k ω + ξ k ω) ∂μ =
      (∫ ω in B ∩ maxHitLevel Z a m (k + 1), Z k ω ∂μ) +
        ∫ ω in B ∩ maxHitLevel Z a m (k + 1), ξ k ω ∂μ :=
    integral_add (hZ.integrable_V k).integrableOn (hξ_int k).integrableOn
  have hxi_mono : ∫ ω in B ∩ maxHitLevel Z a m (k + 1), ξ k ω ∂μ ≤ ∫ ω in B, ξ k ω ∂μ :=
    setIntegral_mono_set (hξ_int k).integrableOn (ae_restrict_of_ae (hZ.ae_nonneg_ξ k))
      (Eventually.of_forall Set.inter_subset_left)
  linarith [hcond, hstep1, hsplit, hxi_mono]

private lemma sum_firstHitAt_add_tail_le [IsFiniteMeasure μ]
    (hZ : IsAlmostSupermartingale Z 0 D ξ ℱ μ)
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (a : ℝ) (m : ℕ) {B : Set Ω} (hBm : MeasurableSet[ℱ m] B) :
    ∀ k : ℕ, m ≤ k →
      (∑ j ∈ Finset.Ico m k, ∫ ω in B ∩ firstHitAt Z a m j, Z j ω ∂μ) +
          ∫ ω in B ∩ maxHitLevel Z a m k, Z k ω ∂μ ≤
        ∫ ω in B, Z m ω ∂μ + ∑ j ∈ Finset.Ico m k, ∫ ω in B, ξ j ω ∂μ := by
  intro k hmk
  induction k, hmk using Nat.le_induction with
  | base =>
    have hlevel : maxHitLevel Z a m m = Set.univ := by
      ext ω; simp [maxHitLevel]
    simp [hlevel]
  | succ k hmk ih =>
    have hpart : B ∩ maxHitLevel Z a m k =
        (B ∩ firstHitAt Z a m k) ∪ (B ∩ maxHitLevel Z a m (k + 1)) := by
      rw [← Set.inter_union_distrib_left, ← maxHitLevel_partition Z a hmk]
    have hdisj : Disjoint (B ∩ firstHitAt Z a m k) (B ∩ maxHitLevel Z a m (k + 1)) :=
      (disjoint_firstHitAt_maxHitLevel_succ Z a hmk).mono Set.inter_subset_right
        Set.inter_subset_right
    have hm2 : MeasurableSet (B ∩ maxHitLevel Z a m (k + 1)) :=
      (ℱ.le m _ hBm).inter
        (ℱ.le k _ (measurableSet_maxHitLevel_succ hZ.stronglyAdapted_V a m k hmk))
    have hsplit : ∫ ω in B ∩ maxHitLevel Z a m k, Z k ω ∂μ =
        (∫ ω in B ∩ firstHitAt Z a m k, Z k ω ∂μ) +
          ∫ ω in B ∩ maxHitLevel Z a m (k + 1), Z k ω ∂μ := by
      rw [hpart, setIntegral_union hdisj hm2 (hZ.integrable_V k).integrableOn
        (hZ.integrable_V k).integrableOn]
    have hstep := setIntegral_step_le hZ hξ_int a hBm hmk
    have hIco : Finset.Ico m (k + 1) = insert k (Finset.Ico m k) := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    linarith

/-- **Robbins–Siegmund Maximal Inequality (eventwise set-integral form)**:
for a nonnegative almost-supermartingale `(Z, 0, D, ξ)` with `ξ k` integrable, an event
`B ∈ ℱ m`, indices `m ≤ n`, and threshold `a : ℝ`,
`a * μ.real (B ∩ {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω}) ≤
  ∫ ω in B, Z m ω ∂μ + ∑ k ∈ Finset.Ico m n, ∫ ω in B, ξ k ω ∂μ`. -/
theorem IsAlmostSupermartingale.setIntegral_max_ge_le [IsFiniteMeasure μ]
    (hZ : IsAlmostSupermartingale Z 0 D ξ ℱ μ)
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (a : ℝ) {m n : ℕ} {B : Set Ω} (hBm : MeasurableSet[ℱ m] B) (hmn : m ≤ n) :
    a * μ.real (B ∩ {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω}) ≤
      ∫ ω in B, Z m ω ∂μ + ∑ k ∈ Finset.Ico m n, ∫ ω in B, ξ k ω ∂μ := by
  have hmain := sum_firstHitAt_add_tail_le hZ hξ_int a m hBm n hmn
  have hpart : B ∩ maxHitLevel Z a m n =
      (B ∩ firstHitAt Z a m n) ∪ (B ∩ maxHitLevel Z a m (n + 1)) := by
    rw [← Set.inter_union_distrib_left, ← maxHitLevel_partition Z a hmn]
  have hdisj : Disjoint (B ∩ firstHitAt Z a m n) (B ∩ maxHitLevel Z a m (n + 1)) :=
    (disjoint_firstHitAt_maxHitLevel_succ Z a hmn).mono Set.inter_subset_right
      Set.inter_subset_right
  have hm2 : MeasurableSet (B ∩ maxHitLevel Z a m (n + 1)) :=
    (ℱ.le m _ hBm).inter
      (ℱ.le n _ (measurableSet_maxHitLevel_succ hZ.stronglyAdapted_V a m n hmn))
  have hsplit : ∫ ω in B ∩ maxHitLevel Z a m n, Z n ω ∂μ =
      (∫ ω in B ∩ firstHitAt Z a m n, Z n ω ∂μ) +
        ∫ ω in B ∩ maxHitLevel Z a m (n + 1), Z n ω ∂μ := by
    rw [hpart, setIntegral_union hdisj hm2 (hZ.integrable_V n).integrableOn
      (hZ.integrable_V n).integrableOn]
  have htail_nonneg : 0 ≤ ∫ ω in B ∩ maxHitLevel Z a m (n + 1), Z n ω ∂μ :=
    setIntegral_nonneg_of_ae (hZ.ae_nonneg_V n)
  have hIcc : Finset.Icc m n = insert n (Finset.Ico m n) := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hbound : ∑ k ∈ Finset.Icc m n, a * μ.real (B ∩ firstHitAt Z a m k) ≤
      ∑ k ∈ Finset.Icc m n, ∫ ω in B ∩ firstHitAt Z a m k, Z k ω ∂μ := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_m : MeasurableSet (B ∩ firstHitAt Z a m k) :=
      (ℱ.le m _ hBm).inter (ℱ.le k _ (measurableSet_firstHitAt hZ.stronglyAdapted_V a m k))
    calc
      a * μ.real (B ∩ firstHitAt Z a m k)
        = ∫ _ in B ∩ firstHitAt Z a m k, a ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B ∩ firstHitAt Z a m k, Z k ω ∂μ := by
            refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top _ _))
              (hZ.integrable_V k).integrableOn ?_
            filter_upwards [ae_restrict_mem hk_m] with ω hω
            exact hω.2.2
  have hdisj_family : Set.PairwiseDisjoint (↑(Finset.Icc m n) : Set ℕ)
      (fun k ↦ B ∩ firstHitAt Z a m k) := by
    intro j hj k hk hjk
    have hj_ci : j ∈ Set.Ici m := (Finset.mem_Icc.mp hj).1
    have hk_ci : k ∈ Set.Ici m := (Finset.mem_Icc.mp hk).1
    exact (pairwiseDisjoint_firstHitAt Z a m hj_ci hk_ci hjk).mono Set.inter_subset_right
      Set.inter_subset_right
  have hunion_eq : B ∩ {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω} =
      ⋃ k ∈ Finset.Icc m n, B ∩ firstHitAt Z a m k := by
    rw [← biUnion_firstHitAt_eq Z a m n, Set.inter_iUnion₂]
  have hsum_meas : μ.real (B ∩ {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω}) =
      ∑ k ∈ Finset.Icc m n, μ.real (B ∩ firstHitAt Z a m k) := by
    rw [hunion_eq, measureReal_biUnion_finset hdisj_family fun k _ ↦
      (ℱ.le m _ hBm).inter (ℱ.le k _ (measurableSet_firstHitAt hZ.stronglyAdapted_V a m k))]
  rw [hsum_meas, Finset.mul_sum]
  have hsum_split : ∑ k ∈ Finset.Icc m n, ∫ ω in B ∩ firstHitAt Z a m k, Z k ω ∂μ =
      ∫ ω in B ∩ firstHitAt Z a m n, Z n ω ∂μ +
        ∑ k ∈ Finset.Ico m n, ∫ ω in B ∩ firstHitAt Z a m k, Z k ω ∂μ := by
    rw [hIcc, Finset.sum_insert (by simp)]
  linarith

/-- **Robbins–Siegmund Maximal Inequality (unconditional probability form)**:
for a nonnegative almost-supermartingale `(Z, 0, D, ξ)` with `ξ k` integrable, `m ≤ n`,
and threshold `a : ℝ`,
`a * μ.real {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω} ≤
  ∫ ω, Z m ω ∂μ + ∑ k ∈ Finset.Ico m n, ∫ ω, ξ k ω ∂μ`. -/
theorem IsAlmostSupermartingale.measure_max_ge_le [IsFiniteMeasure μ]
    (hZ : IsAlmostSupermartingale Z 0 D ξ ℱ μ)
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (a : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    a * μ.real {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω} ≤
      ∫ ω, Z m ω ∂μ + ∑ k ∈ Finset.Ico m n, ∫ ω, ξ k ω ∂μ := by
  simpa only [Set.univ_inter, Measure.restrict_univ] using
    hZ.setIntegral_max_ge_le hξ_int a MeasurableSet.univ hmn

private lemma integrable_sum_finset {α : Type*} {m₀ : MeasurableSpace α} {ν : Measure α}
    (f : ℕ → α → ℝ) (hf : ∀ k, Integrable (f k) ν) (s : Finset ℕ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k).add ih

private lemma setIntegral_sum_finset {α : Type*} {m₀ : MeasurableSpace α} {ν : Measure α}
    (f : ℕ → α → ℝ) (hf : ∀ k, Integrable (f k) ν) (B : Set α) (s : Finset ℕ) :
    ∫ ω in B, (∑ k ∈ s, f k ω) ∂ν = ∑ k ∈ s, ∫ ω in B, f k ω ∂ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hks ih =>
    simp_rw [Finset.sum_insert hks]
    rw [integral_add (hf k).integrableOn (integrable_sum_finset f hf s').integrableOn, ih]

/-- **Robbins–Siegmund Maximal Inequality (conditional expectation of indicator form)**:
for a nonnegative almost-supermartingale `(Z, 0, D, ξ)` with `ξ k` integrable, `m ≤ n`,
and threshold `a : ℝ`, `a * μ[1_E | ℱ m] ≤ᵐ[μ] Z m + μ[∑_{k=m}^{n-1} ξ k | ℱ m]`. -/
theorem IsAlmostSupermartingale.condExp_indicator_max_ge_le [IsFiniteMeasure μ]
    (hZ : IsAlmostSupermartingale Z 0 D ξ ℱ μ)
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (a : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (fun ω ↦ a * μ[Set.indicator {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω}
        (fun _ ↦ (1 : ℝ)) | ℱ m] ω) ≤ᵐ[μ]
      fun ω ↦ Z m ω + μ[fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω' | ℱ m] ω := by
  let E := {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ k ∈ Finset.Icc m n, {ω | a ≤ Z k ω} := by ext ω; simp [E]
    rw [heq]
    refine Finset.measurableSet_biUnion (Finset.Icc m n) fun k _ ↦
      ℱ.le k _ (measurableSet_le measurable_const (hZ.stronglyAdapted_V k).measurable)
  have hind_int : Integrable (Set.indicator E (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hsum_int : Integrable (fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω') μ :=
    integrable_sum_finset ξ hξ_int (Finset.Ico m n)
  have hL_meas : StronglyMeasurable[ℱ m]
      (fun ω ↦ a * μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ m] ω) :=
    stronglyMeasurable_condExp.const_mul a
  have hR_meas : StronglyMeasurable[ℱ m]
      (fun ω ↦ Z m ω + μ[fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω' | ℱ m] ω) :=
    (hZ.stronglyAdapted_V m).add stronglyMeasurable_condExp
  have hL_int : Integrable
      (fun ω ↦ a * μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ m] ω) μ :=
    integrable_condExp.const_mul a
  have hR_int : Integrable
      (fun ω ↦ Z m ω + μ[fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω' | ℱ m] ω) μ :=
    (hZ.integrable_V m).add integrable_condExp
  have htrim : (fun ω ↦ a * μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ m] ω)
      ≤ᵐ[μ.trim (ℱ.le m)]
      fun ω ↦ Z m ω + μ[fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω' | ℱ m] ω := by
    refine @ae_le_of_forall_setIntegral_le Ω (ℱ m) (μ.trim (ℱ.le m)) _ _
      (hL_int.trim (ℱ.le m) hL_meas) (hR_int.trim (ℱ.le m) hR_meas) ?_
    intro B hBm _
    rw [← setIntegral_trim (ℱ.le m) hL_meas hBm, ← setIntegral_trim (ℱ.le m) hR_meas hBm]
    have hLHS : ∫ ω in B, a * μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ m] ω ∂μ =
        a * μ.real (B ∩ E) := by
      rw [integral_const_mul, setIntegral_condExp (ℱ.le m) hind_int hBm,
        setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hRHS : ∫ ω in B, (Z m ω + μ[fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω' | ℱ m] ω) ∂μ =
        ∫ ω in B, Z m ω ∂μ + ∑ k ∈ Finset.Ico m n, ∫ ω in B, ξ k ω ∂μ := by
      rw [integral_add (hZ.integrable_V m).integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp (ℱ.le m) hsum_int hBm,
        setIntegral_sum_finset ξ hξ_int B (Finset.Ico m n)]
    rw [hLHS, hRHS]
    exact hZ.setIntegral_max_ge_le hξ_int a hBm hmn
  exact ae_of_ae_trim (ℱ.le m) htrim

/-- **Robbins–Siegmund Maximal Inequality (conditional probability form, divided by `a > 0`)**:
`μ[1_{\max_{m \le k \le n} Z_k \ge a} \mid \mathcal{F}_m] \le
  a^{-1}(Z_m + \mu[\sum_{k=m}^{n-1} \xi_k \mid \mathcal{F}_m])` a.e. -/
theorem IsAlmostSupermartingale.max_ineq_prob_le [IsFiniteMeasure μ]
    (hZ : IsAlmostSupermartingale Z 0 D ξ ℱ μ)
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m ≤ n) :
    μ[Set.indicator {ω | ∃ k ∈ Finset.Icc m n, a ≤ Z k ω}
        (fun _ ↦ (1 : ℝ)) | ℱ m] ≤ᵐ[μ]
      fun ω ↦ (Z m ω + μ[fun ω' ↦ ∑ k ∈ Finset.Ico m n, ξ k ω' | ℱ m] ω) / a := by
  filter_upwards [hZ.condExp_indicator_max_ge_le hξ_int a hmn] with ω hω
  exact (le_div_iff₀ ha).mpr (by linarith)

end MaximalInequality

end MeasureTheory
