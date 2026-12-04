module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeBlockEvent

/-!
# Stage 2 Mixture Reduction, Conditional Mean Matrix, and Centered Small-Entry Moments

This module establishes:
1. The master Stage 2 mixture reduction `abs_integral_centeredStage1_sub_le` reducing any bounded
   measurable expectation under `centeredStage1` to the inner `smallComplMeasure` expectation on
   good `(T, gB)` pairs.
2. The conditional mean shift `M₂ := smallComplMeanMatrix` and the exact-mean-zero product law
   `smallComplCenteredMeasure` such that `hermOfCoord gA + hermOfCoord gB` pushes forward from
   `hermOfCoord gA₀ + (hermOfCoord gB + M₂)`.
3. Deterministic operator, Frobenius, diagonal, and off-diagonal row-`ℓ²` bounds on `M₂` (and on
   the combined deterministic perturbation `hermOfCoord gB + M₂`).
4. Support, zero-mean, fourth-moment, and off-diagonal variance-preservation bounds for
   `smallComplCenteredCoord`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Helper wrappers for finite/s-finite probability measures -/

/-- Helper: every probability measure is `SFinite`. -/
private theorem sFinite_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

/-- Helper: product of probability measures on a finite type is a probability measure. -/
private theorem isProbabilityMeasure_pi_prob {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (Measure.pi μ) := by
  have hsf : ∀ i, SigmaFinite (μ i) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(hprob i).measure_univ]; exact ENNReal.one_lt_top⟩
  constructor
  have huniv : (Set.univ : Set (ι → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
  rw [huniv, @Measure.pi_pi _ _ _ _ _ hsf]
  simp [fun i ↦ (hprob i).measure_univ]

/-! ### Section 1: Master mixture reduction to good `(T, gB)` pairs -/

/-- Exact sum of mixture weights equals `1`. -/
theorem sum_mixWeight_toReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ c, IsProbabilityMeasure (μ c)] (τ : ι → ℝ) :
    ∑ T : Finset ι, (mixWeight μ τ T).toReal = 1 := by
  have hpi := @pi_eq_sum_mixture ι _ _ μ inferInstance τ
  have hprob_pi : IsProbabilityMeasure (Measure.pi μ) :=
    isProbabilityMeasure_pi_prob μ inferInstance
  have hpi_eq : (∑ T : Finset ι,
      ((∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
        (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c)))) •
      Measure.pi (fun c ↦ if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c))) =
      ∑ T : Finset ι, mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T) :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [mixWeight_def]
      congr 1
      exact congrArg Measure.pi (funext fun c ↦ (mixCoordMeasure_def μ τ T c).symm)
  have hev : (Measure.pi μ) Set.univ =
      ∑ T : Finset ι, (mixWeight μ τ T) *
        (Measure.pi (mixCoordMeasure μ τ T)) Set.univ := by
    rw [hpi, hpi_eq]
    have hsum_apply : ∀ (S : Finset (Finset ι)),
        (∑ T ∈ S, mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T)) Set.univ =
        ∑ T ∈ S, mixWeight μ τ T * (Measure.pi (mixCoordMeasure μ τ T)) Set.univ := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, add_apply, ih, Finset.sum_cons]
        simp [smul_eq_mul]
    exact hsum_apply Finset.univ
  have h1 : (1 : ℝ≥0∞) = ∑ T : Finset ι, mixWeight μ τ T := by
    rw [← hprob_pi.measure_univ, hev]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hprobT := isProbabilityMeasure_pi_prob (mixCoordMeasure μ τ T)
      (isProbabilityMeasure_mixCoordMeasure μ τ T)
    rw [hprobT.measure_univ, mul_one]
  have hne (T : Finset ι) (_ : T ∈ Finset.univ) : mixWeight μ τ T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mixWeight_le_one μ τ T)
  have htr := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_one, ENNReal.toReal_sum hne] at htr
  exact htr.symm

/-- Measurability of the `GoodBlockNorms N ε T` predicate on coordinate configurations. -/
theorem measurableSet_goodBlockNorms {N : ℕ} (ε : ℝ) (T : Finset (Fin N × Fin N)) :
    MeasurableSet {g : Fin N × Fin N → ℝ | GoodBlockNorms N ε T g} := by
  simp only [goodBlockNorms_def, Set.ofPred_and, Set.ofPred_forall]
  have hbr_m (p : Fin N × Fin N) :
      Measurable (fun g : Fin N × Fin N → ℝ ↦ blockRestrict T g p) := by
    simp only [blockRestrict_def]
    by_cases hp : p ∈ blockCoords T
    · simp only [hp, ↓reduceIte]; exact measurable_pi_apply p
    · simp only [hp, ↓reduceIte]; exact measurable_const
  have hbm_m (i j : Fin N) :
      Measurable (fun g : Fin N × Fin N → ℝ ↦ blockMatrix T g i j) := by
    have hm_br : Measurable (fun g : Fin N × Fin N → ℝ ↦ blockRestrict T g) :=
      measurable_pi_iff.mpr hbr_m
    have heq : (fun g : Fin N × Fin N → ℝ ↦ blockMatrix T g i j) =
        (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) ∘ hermOfCoord ∘ (fun g ↦ blockRestrict T g) := by
      funext g; simp [blockMatrix_def]
    rw [heq]
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
      ((measurable_hermOfCoord N).comp hm_br)
  refine (MeasurableSet.iInter fun p ↦ measurableSet_le
      (continuous_abs.measurable.comp (hbr_m p)) measurable_const).inter ?_
  refine (measurableSet_le ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (continuous_norm.measurable.comp (hbm_m i j)).pow_const 2).div_const _)
      measurable_const).inter ?_
  exact measurableSet_le ((Finset.measurable_sum _ fun i _ ↦
      continuous_norm.measurable.comp (hbm_m i i)).div_const _) measurable_const

/-- Measurability of the Stage 2 good event `{g | GoodStage2 N ε g}`. -/
theorem measurableSet_goodStage2 {N : ℕ} (ε : ℝ) :
    MeasurableSet {g : Fin N × Fin N → ℝ | GoodStage2 N ε g} := by
  classical
  have hpart : {g : Fin N × Fin N → ℝ | GoodStage2 N ε g} =
      ⋃ T ∈ (Finset.univ.filter (GoodGraph N ε)),
        ({g : Fin N × Fin N → ℝ | largeSet N ε g = T} ∩
          {g : Fin N × Fin N → ℝ | GoodBlockNorms N ε T g}) := by
    ext g
    simp only [Set.mem_ofPred_eq, goodStage2_def, Set.mem_iUnion₂, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff]
    constructor
    · rintro ⟨hG, hB⟩; exact ⟨largeSet N ε g, hG, rfl, hB⟩
    · rintro ⟨T, hG, rfl, hB⟩; exact ⟨hG, hB⟩
  rw [hpart]
  refine Finset.measurableSet_biUnion _ fun T _ ↦ MeasurableSet.inter ?_
    (measurableSet_goodBlockNorms ε T)
  have heq : {g : Fin N × Fin N → ℝ | largeSet N ε g = T} =
      Set.univ.pi fun p ↦ if p ∈ T then {x : ℝ | stage2Cutoff N ε p < |x|}
        else {x : ℝ | |x| ≤ stage2Cutoff N ε p} := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_largeSet, Set.mem_univ_pi]
    constructor
    · intro h p; split_ifs with hp
      · exact (h p).mpr hp
      · exact not_lt.mp fun hlt ↦ hp ((h p).mp hlt)
    · intro h p; specialize h p; split_ifs at h with hp
      · exact ⟨fun _ ↦ hp, fun _ ↦ h⟩
      · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr h), fun hp' ↦ absurd hp' hp⟩
  rw [heq]
  refine MeasurableSet.univ_pi fun p ↦ ?_
  split_ifs
  · exact measurableSet_lt measurable_const continuous_abs.measurable
  · exact measurableSet_le continuous_abs.measurable measurable_const

/-- Exact mixture decomposition of the failure probability `(Measure.pi μ).real {g | ¬ GoodStage2}`.
-/
theorem sum_mixWeight_prob_not_goodPair_eq {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (μ : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)] :
    ∑ T : Finset (Fin N × Fin N),
      (mixWeight μ (stage2Cutoff N ε) T).toReal *
        (blockMeasure μ (stage2Cutoff N ε) T).real
          {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)} =
      (Measure.pi μ).real {g | ¬ GoodStage2 N ε g} := by
  set τ := stage2Cutoff N ε
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : ∀ p, 0 ≤ τ p := fun p ↦ by
    dsimp only [τ]; rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  have hmeas_bad : MeasurableSet {g : Fin N × Fin N → ℝ | ¬ GoodStage2 N ε g} :=
    (measurableSet_goodStage2 ε).compl
  have h1 : (Measure.pi μ).real {g | ¬ GoodStage2 N ε g} =
      ∫ g, Set.indicator {g' | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)) g ∂(Measure.pi μ) := by
    rw [integral_indicator_const (1 : ℝ) hmeas_bad, smul_eq_mul, mul_one]
  rw [h1, @pi_eq_sum_mixture _ _ _ μ inferInstance τ]
  have hpi_eq : (∑ T : Finset (Fin N × Fin N),
      ((∏ c ∈ T, ENNReal.ofReal (tailProb (μ c) (τ c))) *
        (∏ c ∈ Tᶜ, ENNReal.ofReal (1 - tailProb (μ c) (τ c)))) •
      Measure.pi (fun c ↦ if c ∈ T then largeCond (μ c) (τ c) else smallCond (μ c) (τ c))) =
      ∑ T : Finset (Fin N × Fin N),
        mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T) :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [mixWeight_def]
      congr 1
      exact congrArg Measure.pi (funext fun c ↦ (mixCoordMeasure_def μ τ T c).symm)
  rw [hpi_eq]
  have hind_meas : Measurable (Set.indicator {g' : Fin N × Fin N → ℝ | ¬ GoodStage2 N ε g'}
      (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hmeas_bad
  have hind_bd (g : Fin N × Fin N → ℝ) :
      ‖Set.indicator {g' : Fin N × Fin N → ℝ | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)) g‖ ≤ 1 := by
    by_cases h : g ∈ {g' | ¬ GoodStage2 N ε g'} <;> simp [Set.indicator, h]
  have hprob_mix (T : Finset (Fin N × Fin N)) :
      IsProbabilityMeasure (Measure.pi (mixCoordMeasure μ τ T)) :=
    isProbabilityMeasure_pi_prob _ (isProbabilityMeasure_mixCoordMeasure μ τ T)
  have hsum_int : ∀ (S : Finset (Finset (Fin N × Fin N))),
      ∫ g, Set.indicator {g' | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)) g
        ∂(∑ T ∈ S, mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T)) =
      ∑ T ∈ S, (mixWeight μ τ T).toReal *
        ∫ g, Set.indicator {g' | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)) g
          ∂(Measure.pi (mixCoordMeasure μ τ T)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hwa : mixWeight μ τ a ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (mixWeight_le_one μ τ a)
      have hfin_a : IsFiniteMeasure (Measure.pi (mixCoordMeasure μ τ a)) :=
        ⟨by rw [(hprob_mix a).measure_univ]; exact ENNReal.one_lt_top⟩
      have hint_a : Integrable
          (Set.indicator {g' : Fin N × Fin N → ℝ | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)))
          (mixWeight μ τ a • Measure.pi (mixCoordMeasure μ τ a)) :=
        (@Integrable.of_bound _ _ _ _ _ hfin_a _ hind_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall hind_bd)).smul_measure hwa
      have hint_s : Integrable
          (Set.indicator {g' : Fin N × Fin N → ℝ | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)))
          (∑ T ∈ s, mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T)) := by
        have hfin_s : IsFiniteMeasure
            (∑ T ∈ s, mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T)) := by
          constructor
          have hsum_u : ∀ (u : Finset (Finset (Fin N × Fin N))),
              (∑ T ∈ u, mixWeight μ τ T • Measure.pi (mixCoordMeasure μ τ T)) Set.univ =
              ∑ T ∈ u, mixWeight μ τ T * (Measure.pi (mixCoordMeasure μ τ T)) Set.univ := by
            intro u
            induction u using Finset.cons_induction with
            | empty => simp
            | cons b t hb iht =>
              rw [Finset.sum_cons, add_apply, iht, Finset.sum_cons]; simp [smul_eq_mul]
          rw [hsum_u]
          exact ENNReal.sum_lt_top.mpr fun T _ ↦ by
            rw [(hprob_mix T).measure_univ, mul_one]
            exact lt_top_iff_ne_top.mpr
              (ne_top_of_le_ne_top ENNReal.one_ne_top (mixWeight_le_one μ τ T))
        exact @Integrable.of_bound _ _ _ _ _ hfin_s _ hind_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall hind_bd)
      rw [integral_add_measure hint_a hint_s, integral_smul_measure, smul_eq_mul, ih]
  rw [hsum_int Finset.univ]
  symm
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hw : mixWeight μ τ T = 0
  · simp [hw]
  · congr 1
    rw [← map_add_blockMeasure_prod_smallComplMeasure μ τ T]
    have hmeas_add : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ p.1 + p.2) :=
      continuous_add.measurable
    rw [integral_map hmeas_add.aemeasurable hind_meas.aestronglyMeasurable]
    have hprobB : IsProbabilityMeasure (blockMeasure μ τ T) :=
      isProbabilityMeasure_blockMeasure μ τ T
    have hprobA : IsProbabilityMeasure (smallComplMeasure μ τ T) :=
      isProbabilityMeasure_smallComplMeasure μ τ T
    have haeB := @ae_blockMeasure_props N μ inferInstance τ hτ T hw
    have haeA := @ae_smallComplMeasure_props N μ inferInstance τ hτ T
    set badB : Set (Fin N × Fin N → ℝ) := {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)}
    have hmeas_pair : MeasurableSet badB := by
      by_cases hG : GoodGraph N ε T
      · have heq : badB = {gB | GoodBlockNorms N ε T gB}ᶜ := by ext gB; simp [badB, hG]
        rw [heq]; exact (measurableSet_goodBlockNorms ε T).compl
      · have heq : badB = Set.univ := by ext gB; simp [badB, hG]
        rw [heq]; exact MeasurableSet.univ
    have hae_eq : ∀ᵐ p ∂((blockMeasure μ τ T).prod (smallComplMeasure μ τ T)),
        Set.indicator {g' | ¬ GoodStage2 N ε g'} (fun _ ↦ (1 : ℝ)) (p.1 + p.2) =
        Set.indicator badB (fun _ ↦ (1 : ℝ)) p.1 := by
      have hae_prod := (Measure.quasiMeasurePreserving_fst.ae haeB).and
        (Measure.quasiMeasurePreserving_snd.ae haeA)
      filter_upwards [hae_prod] with ⟨gB, gA⟩ ⟨⟨hB0, hBT, hBs⟩, ⟨hA0, hAs⟩⟩
      dsimp only at hB0 hBT hBs hA0 hAs
      have hLS : largeSet N ε (gB + gA) = T := by
        ext q; simp only [mem_largeSet, Pi.add_apply]
        by_cases hqB : q ∈ blockCoords T
        · rw [hA0 q hqB, add_zero]
          by_cases hqT : q ∈ T
          · exact ⟨fun _ ↦ hqT, fun _ ↦ hBT q hqT⟩
          · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr (hBs q (Finset.mem_sdiff.mpr ⟨hqB, hqT⟩))),
              fun h ↦ absurd h hqT⟩
        · rw [hB0 q hqB, zero_add]
          have hqT : q ∉ T := fun h ↦ hqB (subset_blockCoords T h)
          exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr (hAs q hqB)), fun h ↦ absurd h hqT⟩
      have hbr_eq : blockRestrict T (gB + gA) = blockRestrict T gB := by
        funext q; simp only [blockRestrict_def, Pi.add_apply]
        split_ifs with hqB
        · rw [hA0 q hqB, add_zero]
        · rfl
      have hG_iff : GoodStage2 N ε (gB + gA) ↔ GoodGraph N ε T ∧ GoodBlockNorms N ε T gB := by
        rw [goodStage2_def, hLS, ← goodBlockNorms_blockRestrict (gB + gA), hbr_eq,
          goodBlockNorms_blockRestrict gB]
      by_cases h : GoodStage2 N ε (gB + gA)
      · have h' := hG_iff.mp h; simp [Set.indicator, badB, h, h']
      · have h' : ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB) := fun x ↦ h (hG_iff.mpr x)
        simp [Set.indicator, badB, h, h']
    rw [integral_congr_ae hae_eq]
    have hsfA : SFinite (smallComplMeasure μ τ T) :=
      ⟨⟨fun n : ℕ ↦ if n = 0 then smallComplMeasure μ τ T else 0,
        fun n ↦ by
          dsimp only; split_ifs
          · exact ⟨by rw [hprobA.measure_univ]; exact ENNReal.one_lt_top⟩
          · infer_instance,
        by
          ext s hs
          rw [Measure.sum_apply _ hs, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp⟩⟩
    have hprod_ind : (fun a : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        Set.indicator badB (fun _ ↦ (1 : ℝ)) a.1) =
        fun a ↦ Set.indicator (badB ×ˢ Set.univ) (fun _ ↦ (1 : ℝ)) a := by
      funext a
      by_cases h : a.1 ∈ badB
      · have h' : a ∈ badB ×ˢ Set.univ := ⟨h, Set.mem_univ _⟩
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
      · have h' : a ∉ badB ×ˢ Set.univ := fun hx ↦ h hx.1
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [hprod_ind, integral_indicator_const (1 : ℝ) (hmeas_pair.prod MeasurableSet.univ),
      smul_eq_mul, mul_one, measureReal_def, @Measure.prod_prod _ _ _ _ _ _ hsfA,
      hprobA.measure_univ, mul_one, ← measureReal_def]

/-- Master Stage 2 mixture reduction: if the inner `smallComplMeasure` expectation of a bounded
measurable observable `F` is within `η` of `L` uniformly over all good `(T, gB)` pairs, then
`|(∫ ω, F (centeredStage1 ε P H ω) ∂P) - L| ≤ η + 2 C * 600100 (M + 1)^3 N^{-min ε 1 / 24}`. -/
theorem abs_integral_centeredStage1_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsym : IsComplexHermitianEnsemble H P)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    {F : Matrix (Fin N) (Fin N) ℂ → ℝ} {C L η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hFm : Measurable F) (hFb : ∀ A, ‖F A‖ ≤ C) (hL : |L| ≤ C)
    (hgood : ∀ (T : Finset (Fin N × Fin N)),
      mixWeight (coordLawStage1 ε P H) (stage2Cutoff N ε) T ≠ 0 →
      GoodGraph N ε T →
      ∀ (gB : Fin N × Fin N → ℝ),
        GoodBlockNorms N ε T gB →
        (∀ p ∉ blockCoords T, gB p = 0) →
        (∀ p ∈ T, stage2Cutoff N ε p < |gB p|) →
        (∀ p ∈ blockCoords T \ T, |gB p| ≤ stage2Cutoff N ε p) →
        |(∫ gA, F (hermOfCoord gA + hermOfCoord gB)
            ∂(smallComplMeasure (coordLawStage1 ε P H) (stage2Cutoff N ε) T)) - L| ≤ η) :
    |(∫ ω, F (centeredStage1 ε P H ω) ∂P) - L| ≤
      η + (2 * C) * (600100 * (M + 1) ^ 3 * (N : ℝ) ^ (-min ε 1 / 24)) := by
  set μ := coordLawStage1 ε P H
  set τ := stage2Cutoff N ε
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : ∀ p, 0 ≤ τ p := fun p ↦ by
    dsimp only [τ]; rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  rw [integral_centeredStage1_eq_sum_mixture ε hW hsym hFm hFb]
  have hsum_w : ∑ T : Finset (Fin N × Fin N), (mixWeight μ τ T).toReal = 1 :=
    @sum_mixWeight_toReal_eq_one _ _ _ μ hprob τ
  have hL_eq : L = ∑ T : Finset (Fin N × Fin N), (mixWeight μ τ T).toReal * L := by
    rw [← Finset.sum_mul, hsum_w, one_mul]
  rw [hL_eq, ← Finset.sum_sub_distrib]
  have hinner_abs_le (T : Finset (Fin N × Fin N)) (gB : Fin N × Fin N → ℝ) :
      |∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T)| ≤ C := by
    have hprobA : IsProbabilityMeasure (smallComplMeasure μ τ T) :=
      @isProbabilityMeasure_smallComplMeasure N μ hprob τ T
    have hfinA : IsFiniteMeasure (smallComplMeasure μ τ T) :=
      ⟨by rw [hprobA.measure_univ]; exact ENNReal.one_lt_top⟩
    have hintA : Integrable (fun gA ↦ |F (hermOfCoord gA + hermOfCoord gB)|)
        (smallComplMeasure μ τ T) :=
      @Integrable.of_bound _ _ _ _ _ hfinA _
        (continuous_abs.measurable.comp (hFm.comp
          ((measurable_hermOfCoord N).add measurable_const))).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun gA ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hFb _)
    calc |∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T)|
        ≤ ∫ gA, |F (hermOfCoord gA + hermOfCoord gB)| ∂(smallComplMeasure μ τ T) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _gA, C ∂(smallComplMeasure μ τ T) :=
          integral_mono hintA (@integrable_const _ _ _ _ _ hfinA C) fun gA ↦ hFb _
      _ = C := by rw [integral_const, measureReal_def, hprobA.measure_univ]; simp
  have hinner_bd (T : Finset (Fin N × Fin N)) (gB : Fin N × Fin N → ℝ) :
      |(∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T)) - L| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hinner_abs_le T gB])
  have hterm (T : Finset (Fin N × Fin N)) :
      |(mixWeight μ τ T).toReal *
          (∫ gB, (∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T))
            ∂(blockMeasure μ τ T)) -
        (mixWeight μ τ T).toReal * L| ≤
      (mixWeight μ τ T).toReal * η +
        (2 * C) * ((mixWeight μ τ T).toReal *
          (blockMeasure μ τ T).real {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)}) := by
    by_cases hw : mixWeight μ τ T = 0
    · simp [hw]
    · rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hprobB : IsProbabilityMeasure (blockMeasure μ τ T) :=
        @isProbabilityMeasure_blockMeasure N μ hprob τ T
      have hprobA : IsProbabilityMeasure (smallComplMeasure μ τ T) :=
        @isProbabilityMeasure_smallComplMeasure N μ hprob τ T
      have hfinB : IsFiniteMeasure (blockMeasure μ τ T) :=
        ⟨by rw [hprobB.measure_univ]; exact ENNReal.one_lt_top⟩
      let inner : (Fin N × Fin N → ℝ) → ℝ :=
        fun gB ↦ ∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T)
      have hmeas_inner : StronglyMeasurable inner := by
        have hmeas_2 : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            F (hermOfCoord p.2 + hermOfCoord p.1)) :=
          hFm.comp (((measurable_hermOfCoord N).comp measurable_snd).add
            ((measurable_hermOfCoord N).comp measurable_fst))
        have hsfA : SFinite (smallComplMeasure μ τ T) :=
          @sFinite_of_prob _ _ (smallComplMeasure μ τ T) hprobA
        exact @StronglyMeasurable.integral_prod_right' _ _ _ _ _ _ _ _ hsfA _
          hmeas_2.stronglyMeasurable
      have hint_inner : Integrable inner (blockMeasure μ τ T) :=
        @Integrable.of_bound _ _ _ _ _ hfinB _ hmeas_inner.aestronglyMeasurable C
          (Filter.Eventually.of_forall fun gB ↦ by
            simpa [Real.norm_eq_abs] using hinner_abs_le T gB)
      set badB : Set (Fin N × Fin N → ℝ) :=
        {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)}
      have hmeas_badB : MeasurableSet badB := by
        by_cases hG : GoodGraph N ε T
        · have heq : badB = {gB | GoodBlockNorms N ε T gB}ᶜ := by ext gB; simp [badB, hG]
          rw [heq]; exact (measurableSet_goodBlockNorms ε T).compl
        · have heq : badB = Set.univ := by ext gB; simp [badB, hG]
          rw [heq]; exact MeasurableSet.univ
      have hdiff_eq : (∫ gB, inner gB ∂(blockMeasure μ τ T)) - L =
          ∫ gB, (inner gB - L) ∂(blockMeasure μ τ T) := by
        rw [integral_sub hint_inner (@integrable_const _ _ _ _ _ hfinB L), integral_const,
          measureReal_def, hprobB.measure_univ]; simp
      have hae_bd : ∀ᵐ gB ∂(blockMeasure μ τ T),
          |inner gB - L| ≤ η + Set.indicator badB (fun _ ↦ 2 * C) gB := by
        filter_upwards [@ae_blockMeasure_props N μ hprob τ hτ T hw] with gB ⟨h0, hT, hs⟩
        by_cases hGB : GoodGraph N ε T ∧ GoodBlockNorms N ε T gB
        · have hnot : gB ∉ badB := fun h ↦ h hGB
          rw [Set.indicator_of_notMem hnot, add_zero]
          exact hgood T hw hGB.1 gB hGB.2 h0 hT hs
        · have hmemB : gB ∈ badB := hGB
          rw [Set.indicator_of_mem hmemB]; linarith [hinner_bd T gB]
      have hinner_abs : |(∫ gB, inner gB ∂(blockMeasure μ τ T)) - L| ≤
          η + (2 * C) * (blockMeasure μ τ T).real badB := by
        rw [hdiff_eq]
        have hint_lhs : Integrable (fun gB ↦ |inner gB - L|) (blockMeasure μ τ T) :=
          (hint_inner.sub (@integrable_const _ _ _ _ _ hfinB L)).abs
        have hint_ind : Integrable (Set.indicator badB (fun _ ↦ 2 * C)) (blockMeasure μ τ T) :=
          (@integrable_const _ _ _ _ _ hfinB (2 * C)).indicator hmeas_badB
        calc |∫ gB, (inner gB - L) ∂(blockMeasure μ τ T)|
            ≤ ∫ gB, |inner gB - L| ∂(blockMeasure μ τ T) := abs_integral_le_integral_abs
          _ ≤ ∫ gB, (η + Set.indicator badB (fun _ ↦ 2 * C) gB) ∂(blockMeasure μ τ T) :=
              integral_mono_ae hint_lhs ((@integrable_const _ _ _ _ _ hfinB η).add hint_ind) hae_bd
          _ = η + (2 * C) * (blockMeasure μ τ T).real badB := by
              rw [integral_add (@integrable_const _ _ _ _ _ hfinB η) hint_ind, integral_const,
                measureReal_def, hprobB.measure_univ, integral_indicator_const _ hmeas_badB]
              simp [smul_eq_mul, mul_comm]
      calc (mixWeight μ τ T).toReal * |(∫ gB, inner gB ∂(blockMeasure μ τ T)) - L|
          ≤ (mixWeight μ τ T).toReal * (η + (2 * C) * (blockMeasure μ τ T).real
              {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)}) :=
            mul_le_mul_of_nonneg_left hinner_abs ENNReal.toReal_nonneg
        _ = (mixWeight μ τ T).toReal * η + (2 * C) * ((mixWeight μ τ T).toReal *
              (blockMeasure μ τ T).real
                {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)}) := by ring
  calc |∑ T : Finset (Fin N × Fin N),
          ((mixWeight μ τ T).toReal *
              (∫ gB, (∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T))
                ∂(blockMeasure μ τ T)) -
            (mixWeight μ τ T).toReal * L)|
      ≤ ∑ T : Finset (Fin N × Fin N),
          |(mixWeight μ τ T).toReal *
              (∫ gB, (∫ gA, F (hermOfCoord gA + hermOfCoord gB) ∂(smallComplMeasure μ τ T))
                ∂(blockMeasure μ τ T)) -
            (mixWeight μ τ T).toReal * L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T : Finset (Fin N × Fin N),
          ((mixWeight μ τ T).toReal * η + (2 * C) * ((mixWeight μ τ T).toReal *
            (blockMeasure μ τ T).real {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)})) :=
        Finset.sum_le_sum fun T _ ↦ hterm T
    _ = (∑ T : Finset (Fin N × Fin N), (mixWeight μ τ T).toReal) * η +
        (2 * C) * ∑ T : Finset (Fin N × Fin N), (mixWeight μ τ T).toReal *
          (blockMeasure μ τ T).real {gB | ¬ (GoodGraph N ε T ∧ GoodBlockNorms N ε T gB)} := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = η + (2 * C) * (Measure.pi μ).real {g | ¬ GoodStage2 N ε g} := by
        rw [hsum_w, one_mul, @sum_mixWeight_prob_not_goodPair_eq N hN ε μ hprob]
    _ ≤ η + (2 * C) * (600100 * (M + 1) ^ 3 * (N : ℝ) ^ (-min ε 1 / 24)) := by
        have hbad := prob_not_goodStage2_le hN hε hM hW hmem hmom
        have h2C : 0 ≤ 2 * C := by linarith
        nlinarith

/-! ### Section 2: Conditional mean shift `M₂` and exact-mean-zero `smallComplCenteredMeasure` -/

/-- Coordinatewise conditional mean of `smallComplMeasure μ τ T`: `0` on `blockCoords T`, and
`∫ x, x ∂(smallCond (μ p) (τ p))` outside `blockCoords T`. -/
def smallComplMeanCoord {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) : ℝ :=
  if p ∈ blockCoords T then 0 else ∫ x, x ∂(smallCond (μ p) (τ p))

/-- Definitional expansion of `smallComplMeanCoord`. -/
@[simp]
theorem smallComplMeanCoord_def {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    smallComplMeanCoord μ τ T p =
      if p ∈ blockCoords T then 0 else ∫ x, x ∂(smallCond (μ p) (τ p)) := by rfl

/-- Deterministic Hermitian conditional-mean matrix `M₂ := hermOfCoord (smallComplMeanCoord μ τ T)`.
-/
def smallComplMeanMatrix {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  hermOfCoord (smallComplMeanCoord μ τ T)

/-- Definitional expansion of `smallComplMeanMatrix`. -/
theorem smallComplMeanMatrix_def {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) :
    smallComplMeanMatrix μ τ T = hermOfCoord (smallComplMeanCoord μ τ T) := by rfl

/-- `smallComplMeanMatrix μ τ T` is Hermitian. -/
theorem isHermitian_smallComplMeanMatrix {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    (smallComplMeanMatrix μ τ T).IsHermitian :=
  isHermitian_hermOfCoord _

/-- Centered coordinate law for the complement of `blockCoords T`: `dirac 0` on `blockCoords T`,
and the zero-mean translate of `smallCond (μ p) (τ p)` outside `blockCoords T`. -/
def smallComplCenteredCoord {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) : Measure ℝ :=
  if p ∈ blockCoords T then Measure.dirac 0
  else Measure.map (fun x : ℝ ↦ x - ∫ y, y ∂(smallCond (μ p) (τ p))) (smallCond (μ p) (τ p))

/-- Definitional expansion of `smallComplCenteredCoord`. -/
theorem smallComplCenteredCoord_def {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    smallComplCenteredCoord μ τ T p =
      if p ∈ blockCoords T then Measure.dirac 0
      else Measure.map (fun x : ℝ ↦ x - ∫ y, y ∂(smallCond (μ p) (τ p)))
        (smallCond (μ p) (τ p)) := by rfl

/-- Each `smallComplCenteredCoord μ τ T p` is a probability measure. -/
theorem isProbabilityMeasure_smallComplCenteredCoord {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    IsProbabilityMeasure (smallComplCenteredCoord μ τ T p) := by
  rw [smallComplCenteredCoord_def]
  split_ifs
  · infer_instance
  · have hprob := isProbabilityMeasure_smallCond (μ p) (τ p)
    have hm : Measurable (fun x : ℝ ↦ x - ∫ y, y ∂(smallCond (μ p) (τ p))) :=
      (continuous_id.sub continuous_const).measurable
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ]

/-- Product law of the exact-mean-zero small complement coordinates `A₀`. -/
def smallComplCenteredMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ) (τ : Fin N × Fin N → ℝ)
    (T : Finset (Fin N × Fin N)) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi (smallComplCenteredCoord μ τ T)

/-- Definitional expansion of `smallComplCenteredMeasure`. -/
theorem smallComplCenteredMeasure_def {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    smallComplCenteredMeasure μ τ T = Measure.pi (smallComplCenteredCoord μ τ T) := by rfl

/-- `smallComplCenteredMeasure μ τ T` is a probability measure. -/
theorem isProbabilityMeasure_smallComplCenteredMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    IsProbabilityMeasure (smallComplCenteredMeasure μ τ T) := by
  rw [smallComplCenteredMeasure_def]
  exact isProbabilityMeasure_pi_prob _ (isProbabilityMeasure_smallComplCenteredCoord μ τ T)

/-- Adding the deterministic mean vector `smallComplMeanCoord μ τ T` pushes
`smallComplCenteredMeasure μ τ T` forward to `smallComplMeasure μ τ T`. -/
theorem map_add_smallComplCenteredMeasure {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N)) :
    Measure.map (fun gA₀ : Fin N × Fin N → ℝ ↦ gA₀ + smallComplMeanCoord μ τ T)
      (smallComplCenteredMeasure μ τ T) = smallComplMeasure μ τ T := by
  set m := smallComplMeanCoord μ τ T
  have hprob0 := isProbabilityMeasure_smallComplCenteredCoord μ τ T
  have hprobA (p : Fin N × Fin N) : IsProbabilityMeasure
      (if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p)) := by
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_smallCond (μ p) (τ p)
  have hsf0 (p : Fin N × Fin N) : SigmaFinite (smallComplCenteredCoord μ τ T p) :=
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(hprob0 p).measure_univ]; exact ENNReal.one_lt_top⟩
  have hsfA (p : Fin N × Fin N) :
      SigmaFinite (if p ∈ blockCoords T then Measure.dirac 0 else smallCond (μ p) (τ p)) :=
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(hprobA p).measure_univ]; exact ENNReal.one_lt_top⟩
  rw [smallComplCenteredMeasure_def, smallComplMeasure_def]
  symm
  refine @Measure.pi_eq _ _ _ _ _ hsfA _ fun s hs ↦ ?_
  have hpre : (fun gA₀ : Fin N × Fin N → ℝ ↦ gA₀ + m) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun p ↦ (fun x : ℝ ↦ x + m p) ⁻¹' (s p) := by
    ext g; simp [Pi.add_apply]
  have hm_add : Measurable (fun gA₀ : Fin N × Fin N → ℝ ↦ gA₀ + m) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_apply hm_add (MeasurableSet.univ_pi hs), hpre, @Measure.pi_pi _ _ _ _ _ hsf0]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [smallComplCenteredCoord_def]
  by_cases hp : p ∈ blockCoords T
  · simp only [hp, ↓reduceIte, m, smallComplMeanCoord_def, add_zero]
    rfl
  · simp only [hp, ↓reduceIte, m, smallComplMeanCoord_def]
    set mp := ∫ y, y ∂(smallCond (μ p) (τ p))
    have hmeas_pre : MeasurableSet ((fun x : ℝ ↦ x + mp) ⁻¹' s p) :=
      (continuous_id.add continuous_const).measurable (hs p)
    have hm_sub : Measurable (fun x : ℝ ↦ x - mp) :=
      (continuous_id.sub continuous_const).measurable
    rw [Measure.map_apply hm_sub hmeas_pre]
    have hcancel : (fun x : ℝ ↦ x - mp) ⁻¹' ((fun x : ℝ ↦ x + mp) ⁻¹' s p) = s p := by
      ext x; simp
    rw [hcancel]

/-- Shifting the inner `smallComplMeasure` expectation to `smallComplCenteredMeasure` absorbs
`smallComplMeanMatrix` into the deterministic Hermitian matrix `B`. -/
theorem integral_smallComplMeasure_eq_centered {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (τ : Fin N × Fin N → ℝ) (T : Finset (Fin N × Fin N))
    {F : Matrix (Fin N) (Fin N) ℂ → ℝ} (hFm : Measurable F) (B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ gA, F (hermOfCoord gA + B) ∂(smallComplMeasure μ τ T) =
      ∫ gA₀, F (hermOfCoord gA₀ + (B + smallComplMeanMatrix μ τ T))
        ∂(smallComplCenteredMeasure μ τ T) := by
  rw [← map_add_smallComplCenteredMeasure μ τ T]
  have hmeas_shift : Measurable (fun gA₀ : Fin N × Fin N → ℝ ↦ gA₀ + smallComplMeanCoord μ τ T) :=
    (continuous_id.add continuous_const).measurable
  have hmeas_F : AEStronglyMeasurable (fun gA : Fin N × Fin N → ℝ ↦ F (hermOfCoord gA + B))
      (Measure.map (fun gA₀ ↦ gA₀ + smallComplMeanCoord μ τ T)
        (smallComplCenteredMeasure μ τ T)) :=
    (hFm.comp ((measurable_hermOfCoord N).add measurable_const)).aestronglyMeasurable
  rw [integral_map hmeas_shift.aemeasurable hmeas_F]
  refine integral_congr_ae (Filter.Eventually.of_forall fun gA₀ ↦ ?_)
  dsimp only
  rw [hermOfCoord_add, smallComplMeanMatrix_def]
  congr 1; abel

/-! ### Section 3: Deterministic norm bounds on `M₂ = smallComplMeanMatrix` -/

/-- For `64 * (M + 1) ≤ N ^ (2 / 3)`, every Stage 2 coordinate tail probability is at most `1 / 2`.
-/
theorem tailProb_coordLawStage1_le_half {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3)) (p : Fin N × Fin N) :
    tailProb (coordLawStage1 ε P H p) (stage2Cutoff N ε p) ≤ 1 / 2 := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hbd := tailProb_coordLawStage1_le hN hε hM hW hmem hmom p
  have hle : tailProb (coordLawStage1 ε P H p) (stage2Cutoff N ε p) ≤
      32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    refine hbd.trans ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
  refine hle.trans ?_
  have hpow : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hhalf : 32 * (M + 1) ≤ (1 / 2) * (N : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  calc 32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3)
      ≤ ((1 / 2) * (N : ℝ) ^ ((2 : ℝ) / 3)) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hNpos.le _)
    _ = (1 / 2) * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
    _ = 1 / 2 := by rw [hpow, mul_one]

/-- Coordinatewise bound on `smallComplMeanCoord` (and on `∫ x, x ∂(smallCond (μ p) (τ p))`):
`≤ 64 (M + 1) N⁻¹` on the diagonal and `≤ 64 (M + 1) N^{-3/2}` off the diagonal. -/
theorem abs_integral_smallCond_coordLawStage1_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3)) (p : Fin N × Fin N) :
    |∫ x, x ∂(smallCond (coordLawStage1 ε P H p) (stage2Cutoff N ε p))| ≤
      if p.1 = p.2 then 64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))
      else 64 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
  set ε₀ := min ε 1
  set r := 4 + ε₀
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hτ_pos : 0 < stage2Cutoff N ε p := by
    rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  have hp_half := tailProb_coordLawStage1_le_half hN hε hM hW hmem hmom hNlarge p
  have ⟨h1_int, h0_eq⟩ := integral_coordLawStage1_eq_zero hN ε hW p
  have ⟨hint_r, hmom_r⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
  have hmean := abs_integral_smallCond_le hτ_pos (by linarith : (1 : ℝ) ≤ r) hp_half
    h1_int h0_eq hint_r
  have hstep : |∫ x, x ∂(smallCond (coordLawStage1 ε P H p) (stage2Cutoff N ε p))| ≤
      2 * ((32 * (M + 1) * (N : ℝ) ^ (-r / 2)) / (stage2Cutoff N ε p) ^ (r - 1)) :=
    hmean.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hmom_r (Real.rpow_pos_of_pos hτ_pos _).le) (by norm_num))
  refine hstep.trans ?_
  rw [stage2Cutoff_def]
  split_ifs
  · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
    have hmul : 2 * (32 * (M + 1) * (N : ℝ) ^ (-r / 2) *
          (N : ℝ) ^ (-(-stage2DiagExp ε * (r - 1)))) =
        64 * (M + 1) * (N : ℝ) ^ (-r / 2 + stage2DiagExp ε * (r - 1)) := by
      have : (N : ℝ) ^ (-r / 2) * (N : ℝ) ^ (-(-stage2DiagExp ε * (r - 1))) =
          (N : ℝ) ^ (-r / 2 + stage2DiagExp ε * (r - 1)) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc _ = 64 * (M + 1) * ((N : ℝ) ^ (-r / 2) * (N : ℝ) ^ (-(-stage2DiagExp ε * (r - 1)))) := by
            ring
        _ = _ := by rw [this]
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
    rw [stage2DiagExp_def, stage2Delta_def]; nlinarith
  · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
    have hmul : 2 * (32 * (M + 1) * (N : ℝ) ^ (-r / 2) *
          (N : ℝ) ^ (-(-stage2OffExp ε * (r - 1)))) =
        64 * (M + 1) * (N : ℝ) ^ (-r / 2 + stage2OffExp ε * (r - 1)) := by
      have : (N : ℝ) ^ (-r / 2) * (N : ℝ) ^ (-(-stage2OffExp ε * (r - 1))) =
          (N : ℝ) ^ (-r / 2 + stage2OffExp ε * (r - 1)) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc _ = 64 * (M + 1) * ((N : ℝ) ^ (-r / 2) * (N : ℝ) ^ (-(-stage2OffExp ε * (r - 1)))) := by
            ring
        _ = _ := by rw [this]
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
    rw [stage2OffExp_def, stage2Delta_def]; nlinarith

/-- Coordinatewise bound on `smallComplMeanCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T p`. -/
theorem abs_smallComplMeanCoord_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    |smallComplMeanCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T p| ≤
      if p.1 = p.2 then 64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))
      else 64 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [smallComplMeanCoord_def]
  by_cases hp : p ∈ blockCoords T
  · simp only [hp, ↓reduceIte, abs_zero]
    split_ifs <;> positivity
  · simp only [hp, ↓reduceIte]
    exact abs_integral_smallCond_coordLawStage1_le hN hε hM hW hmem hmom hNlarge p

/-- Entrywise norm bound on `M₂ = smallComplMeanMatrix`: `‖M₂ i i‖ ≤ 64 (M + 1) N⁻¹` on the
diagonal and `‖M₂ i j‖ ≤ 128 (M + 1) N^{-3/2}` off the diagonal. -/
theorem norm_smallComplMeanMatrix_apply_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) (i j : Fin N) :
    ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ≤
      if i = j then 64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))
      else 128 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
  rw [smallComplMeanMatrix_def]
  split_ifs with hij
  · subst hij
    rw [norm_hermOfCoord_diag]
    simpa using abs_smallComplMeanCoord_le hN hε hM hW hmem hmom hNlarge T (i, i)
  · have h1 := norm_hermOfCoord_apply_le
      (smallComplMeanCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T) i j
    have hb1 := abs_smallComplMeanCoord_le hN hε hM hW hmem hmom hNlarge T (i, j)
    have hb2 := abs_smallComplMeanCoord_le hN hε hM hW hmem hmom hNlarge T (j, i)
    simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij)] at hb1 hb2
    linarith

/-- Off-diagonal row `ℓ²`-norm squared bound for `M₂`: for every row `i`,
`∑_{j ≠ i} ‖M₂ i j‖^2 ≤ 16384 (M + 1)^2 N^{-2}`. -/
theorem sum_offDiag_norm_sq_smallComplMeanMatrix_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i,
      ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ^ 2 ≤
      16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
      ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ^ 2 ≤
        16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ)) := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h1 := norm_smallComplMeanMatrix_apply_le hN hε hM hW hmem hmom hNlarge T i j
    rw [ite_eq_right hij] at h1
    calc _ ≤ (128 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ)) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          have : (128 : ℝ) ^ 2 = 16384 := by norm_num
          rw [this]; congr 2; push_cast; ring
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp : (Finset.univ : Finset (Fin N)).card ≤ N))
  calc ∑ j ∈ Finset.univ.erase i,
        ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ^ 2
      ≤ ∑ _j ∈ Finset.univ.erase i, (16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase i).card : ℝ) * (16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ))) := by simp
    _ ≤ (N : ℝ) * (16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 16384 * (M + 1) ^ 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ))) := by
        rw [Real.rpow_one]; ring
    _ = 16384 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hNpos]; congr 2; ring

/-- Operator norm bound on `M₂ = smallComplMeanMatrix`: `‖M₂‖ ≤ 192 (M + 1) N^{-1/2}`. -/
theorem l2_opNorm_smallComplMeanMatrix_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) :
    ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T‖ ≤
      192 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  refine l2_opNorm_le_of_isHermitian_rowSum (isHermitian_smallComplMeanMatrix _ _ T)
    (by positivity) fun i ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i i‖ ≤
      64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h1 := norm_smallComplMeanMatrix_apply_le hN hε hM hW hmem hmom hNlarge T i i
    simp only [↓reduceIte] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity))
  have hoff : ∑ j ∈ Finset.univ.erase i,
        ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ≤
      128 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast
        (Finset.card_erase_le.trans (by simp : (Finset.univ : Finset (Fin N)).card ≤ N))
    calc ∑ j ∈ Finset.univ.erase i,
          ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖
        ≤ ∑ _j ∈ Finset.univ.erase i, (128 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2)) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simpa [ite_eq_right hij] using
              norm_smallComplMeanMatrix_apply_le hN hε hM hW hmem hmom hNlarge T i j
      _ = ((Finset.univ.erase i).card : ℝ) * (128 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2)) := by simp
      _ ≤ (N : ℝ) * (128 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 128 * (M + 1) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = 128 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
  linarith

/-- Normalized Frobenius squared and diagonal `ℓ¹` bounds on `M₂ = smallComplMeanMatrix`. -/
theorem frobenius_and_diag_smallComplMeanMatrix_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) :
    (∑ i : Fin N, ∑ j : Fin N,
        ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ^ 2) / (N : ℝ) ≤
      20480 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) ∧
    (∑ i : Fin N,
        ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i i‖) / (N : ℝ) ≤
      64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · have hrow (i : Fin N) :
        ∑ j : Fin N, ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ^ 2 ≤
          20480 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag :
          ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i i‖ ^ 2 ≤
            4096 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by
        have h1 := norm_smallComplMeanMatrix_apply_le hN hε hM hW hmem hmom hNlarge T i i
        simp only [↓reduceIte] at h1
        calc _ ≤ (64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = 4096 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by
              rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
              have : (64 : ℝ) ^ 2 = 4096 := by norm_num
              rw [this]; congr 2; push_cast; ring
      have hoff := sum_offDiag_norm_sq_smallComplMeanMatrix_le hN hε hM hW hmem hmom hNlarge T i
      linarith
    have hsum : ∑ i : Fin N, ∑ j : Fin N,
          ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i j‖ ^ 2 ≤
        (N : ℝ) * (20480 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ))) := by
      calc _ ≤ ∑ _i : Fin N, (20480 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (N : ℝ) * (20480 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ))) := by simp
    exact (div_le_div_of_nonneg_right hsum hNpos.le).trans
      (le_of_eq (mul_div_cancel_left₀ _ hNpos.ne'))
  · have hsum : ∑ i : Fin N,
          ‖smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T i i‖ ≤
        (N : ℝ) * (64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))) := by
      calc _ ≤ ∑ _i : Fin N, (64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa using norm_smallComplMeanMatrix_apply_le hN hε hM hW hmem hmom hNlarge T i i
        _ = (N : ℝ) * (64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))) := by simp
    exact (div_le_div_of_nonneg_right hsum hNpos.le).trans
      (le_of_eq (mul_div_cancel_left₀ _ hNpos.ne'))

/-- Combined deterministic perturbation bounds on `D := hermOfCoord gB + smallComplMeanMatrix` for
any good `(T, gB)` pair: vanishing operator norm, `(1/N)‖D‖_F^2 = O(N^{-2/3 - ε₀/24})`, and
`(1/N)∑_i ‖D i i‖ = O(N^{-2/3 - ε₀/24})`. -/
theorem goodDetPerturbation_add_smallComplMeanMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T)
    {gB : Fin N × Fin N → ℝ} (hBN : GoodBlockNorms N ε T gB)
    (hB0 : ∀ p ∉ blockCoords T, gB p = 0) :
    let D := hermOfCoord gB + smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T
    D.IsHermitian ∧
    ‖D‖ ≤ 12 * (N : ℝ) ^ (-stage1OffExp ε) + 192 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2) ∧
    (∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) / (N : ℝ) ≤
      (40 + 40960 * (M + 1) ^ 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ∧
    (∑ i : Fin N, ‖D i i‖) / (N : ℝ) ≤
      (3 + 64 * (M + 1)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
  set ε₀ := min ε 1
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set M₂ := smallComplMeanMatrix (coordLawStage1 ε P H) (stage2Cutoff N ε) T
  have hbr_eq : blockRestrict T gB = gB := by
    funext p; rw [blockRestrict_def]; split_ifs with hp
    · rfl
    · exact (hB0 p hp).symm
  have hbm_eq : blockMatrix T gB = hermOfCoord gB := by
    rw [blockMatrix_def, hbr_eq]
  have hBN' := (goodBlockNorms_def N ε T gB).mp hBN
  have hB_op : ‖hermOfCoord gB‖ ≤ 12 * (N : ℝ) ^ (-stage1OffExp ε) := by
    rw [← hbm_eq]
    exact l2_opNorm_blockMatrix_le hN hε hG fun p ↦ by simpa [hbr_eq] using hBN'.1 p
  have hM₂_op := l2_opNorm_smallComplMeanMatrix_le hN hε hM hW hmem hmom hNlarge T
  have ⟨hM₂_frob, hM₂_diag⟩ :=
    frobenius_and_diag_smallComplMeanMatrix_le hN hε hM hW hmem hmom hNlarge T
  have hpow2 : (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hpow1 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  refine ⟨(isHermitian_hermOfCoord gB).add (isHermitian_smallComplMeanMatrix _ _ T), ?_, ?_, ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add hB_op hM₂_op)
  · have hsum_le : ∑ i : Fin N, ∑ j : Fin N, ‖(hermOfCoord gB + M₂) i j‖ ^ 2 ≤
        2 * (∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T gB i j‖ ^ 2) +
        2 * (∑ i : Fin N, ∑ j : Fin N, ‖M₂ i j‖ ^ 2) := by
      have hpt (i j : Fin N) :
          ‖(hermOfCoord gB + M₂) i j‖ ^ 2 ≤ 2 * ‖blockMatrix T gB i j‖ ^ 2 + 2 * ‖M₂ i j‖ ^ 2 := by
        rw [Matrix.add_apply, hbm_eq]
        have htr : ‖hermOfCoord gB i j + M₂ i j‖ ≤ ‖hermOfCoord gB i j‖ + ‖M₂ i j‖ :=
          norm_add_le _ _
        nlinarith [sq_nonneg (‖hermOfCoord gB i j‖ - ‖M₂ i j‖), norm_nonneg (hermOfCoord gB i j),
          norm_nonneg (M₂ i j), norm_nonneg (hermOfCoord gB i j + M₂ i j)]
      calc ∑ i : Fin N, ∑ j : Fin N, ‖(hermOfCoord gB + M₂) i j‖ ^ 2
          ≤ ∑ i : Fin N, ∑ j : Fin N, (2 * ‖blockMatrix T gB i j‖ ^ 2 + 2 * ‖M₂ i j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
        _ = 2 * (∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T gB i j‖ ^ 2) +
            2 * (∑ i : Fin N, ∑ j : Fin N, ‖M₂ i j‖ ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiv : (∑ i : Fin N, ∑ j : Fin N, ‖(hermOfCoord gB + M₂) i j‖ ^ 2) / (N : ℝ) ≤
        2 * ((∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T gB i j‖ ^ 2) / (N : ℝ)) +
        2 * ((∑ i : Fin N, ∑ j : Fin N, ‖M₂ i j‖ ^ 2) / (N : ℝ)) := by
      calc _ ≤ (2 * (∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T gB i j‖ ^ 2) +
            2 * (∑ i : Fin N, ∑ j : Fin N, ‖M₂ i j‖ ^ 2)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hNpos.le
        _ = _ := by ring
    have hM₂_frob' : (∑ i : Fin N, ∑ j : Fin N, ‖M₂ i j‖ ^ 2) / (N : ℝ) ≤
        20480 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
      hM₂_frob.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    have hB_frob := hBN'.2.1
    linarith
  · have hsum_le : ∑ i : Fin N, ‖(hermOfCoord gB + M₂) i i‖ ≤
        (∑ i : Fin N, ‖blockMatrix T gB i i‖) + (∑ i : Fin N, ‖M₂ i i‖) := by
      calc ∑ i : Fin N, ‖(hermOfCoord gB + M₂) i i‖
          ≤ ∑ i : Fin N, (‖blockMatrix T gB i i‖ + ‖M₂ i i‖) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Matrix.add_apply, hbm_eq]; exact norm_add_le _ _
        _ = _ := Finset.sum_add_distrib
    have hdiv : (∑ i : Fin N, ‖(hermOfCoord gB + M₂) i i‖) / (N : ℝ) ≤
        (∑ i : Fin N, ‖blockMatrix T gB i i‖) / (N : ℝ) +
        (∑ i : Fin N, ‖M₂ i i‖) / (N : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hsum_le hNpos.le
    have hM₂_diag' : (∑ i : Fin N, ‖M₂ i i‖) / (N : ℝ) ≤
        64 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
      hM₂_diag.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have hB_diag := hBN'.2.2
    linarith

/-! ### Section 4: Support, mean-zero, fourth-moment, and variance-mismatch bounds for `A₀` -/

/-- Almost-everywhere support bound for a single centered small coordinate: `|x| ≤ 2 τ p` outside
`blockCoords T`, and `x = 0` on `blockCoords T`. -/
theorem ae_smallComplCenteredCoord_props {N : ℕ} {μ : Fin N × Fin N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {τ : Fin N × Fin N → ℝ} (hτ : ∀ p, 0 ≤ τ p)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    ∀ᵐ x ∂(smallComplCenteredCoord μ τ T p),
      (p ∈ blockCoords T → x = 0) ∧ (p ∉ blockCoords T → |x| ≤ 2 * τ p) := by
  rw [smallComplCenteredCoord_def]
  by_cases hp : p ∈ blockCoords T
  · simp only [hp, ↓reduceIte, not_true_eq_false, IsEmpty.forall_iff, and_true,
      true_imp_iff]
    simp
  · simp only [hp, ↓reduceIte, false_implies, true_and, not_false_eq_true, forall_true_left]
    set ν := smallCond (μ p) (τ p)
    have hprobν : IsProbabilityMeasure ν := isProbabilityMeasure_smallCond (μ p) (τ p)
    have hfinν : IsFiniteMeasure ν :=
      ⟨by rw [hprobν.measure_univ]; exact ENNReal.one_lt_top⟩
    have haeν : ∀ᵐ x ∂ν, |x| ≤ τ p := ae_abs_le_smallCond (hτ p)
    have hm_le : |∫ y, y ∂ν| ≤ τ p := by
      have hint_abs : Integrable (fun y : ℝ ↦ |y|) ν :=
        @Integrable.of_bound _ _ _ _ _ hfinν _ continuous_abs.measurable.aestronglyMeasurable
          (τ p) (by filter_upwards [haeν] with y hy; rwa [Real.norm_of_nonneg (abs_nonneg _)])
      calc |∫ y, y ∂ν| ≤ ∫ y, |y| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _y, τ p ∂ν := integral_mono_ae hint_abs (@integrable_const _ _ _ _ _ hfinν (τ p)) haeν
        _ = τ p := by rw [integral_const, measureReal_def, hprobν.measure_univ]; simp
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - ∫ y, y ∂ν) :=
      (continuous_id.sub continuous_const).measurable
    rw [ae_map_iff hmeas_sub.aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    filter_upwards [haeν] with x hx
    calc |x - ∫ y, y ∂ν| ≤ |x| + |∫ y, y ∂ν| := abs_sub _ _
      _ ≤ 2 * τ p := by linarith

/-- Almost-everywhere support properties of `smallComplCenteredMeasure μ τ T`: zero on
`blockCoords T`, and bounded by `|gA₀ p| ≤ 2 * τ p` outside `blockCoords T`. -/
theorem ae_smallComplCenteredMeasure_props {N : ℕ} {μ : Fin N × Fin N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {τ : Fin N × Fin N → ℝ} (hτ : ∀ p, 0 ≤ τ p)
    (T : Finset (Fin N × Fin N)) :
    ∀ᵐ gA₀ ∂(smallComplCenteredMeasure μ τ T),
      (∀ p ∈ blockCoords T, gA₀ p = 0) ∧
      (∀ p ∉ blockCoords T, |gA₀ p| ≤ 2 * τ p) := by
  have hprob0 := isProbabilityMeasure_smallComplCenteredCoord μ τ T
  have hall : ∀ᵐ gA₀ ∂(smallComplCenteredMeasure μ τ T),
      ∀ p : Fin N × Fin N,
        (p ∈ blockCoords T → gA₀ p = 0) ∧ (p ∉ blockCoords T → |gA₀ p| ≤ 2 * τ p) := by
    refine ae_all_iff.mpr fun p ↦ ?_
    rw [smallComplCenteredMeasure_def]
    exact (@measurePreserving_eval _ _ _ _ _ hprob0 p).quasiMeasurePreserving.ae
      (ae_smallComplCenteredCoord_props hτ T p)
  filter_upwards [hall] with gA₀ h
  exact ⟨fun p hp ↦ (h p).1 hp, fun p hp ↦ (h p).2 hp⟩

/-- Every coordinate under `smallComplCenteredCoord μ τ T p` has exact mean `0`. -/
theorem integral_smallComplCenteredCoord_eq_zero {N : ℕ} {μ : Fin N × Fin N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ p)] {τ : Fin N × Fin N → ℝ} (hτ : ∀ p, 0 ≤ τ p)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    ∫ x, x ∂(smallComplCenteredCoord μ τ T p) = 0 := by
  rw [smallComplCenteredCoord_def]
  split_ifs with hp
  · simp
  · set ν := smallCond (μ p) (τ p)
    have hprobν : IsProbabilityMeasure ν := isProbabilityMeasure_smallCond (μ p) (τ p)
    have hfinν : IsFiniteMeasure ν :=
      ⟨by rw [hprobν.measure_univ]; exact ENNReal.one_lt_top⟩
    have hintν : Integrable (fun x : ℝ ↦ x) ν :=
      @Integrable.of_bound _ _ _ _ _ hfinν _ measurable_id.aestronglyMeasurable (τ p)
        (by
          filter_upwards [ae_abs_le_smallCond (hτ p)] with x hx
          simpa [Real.norm_eq_abs] using hx)
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - ∫ y, y ∂ν) :=
      (continuous_id.sub continuous_const).measurable
    have hid : AEStronglyMeasurable (fun x : ℝ ↦ x) (Measure.map (fun x : ℝ ↦ x - ∫ y, y ∂ν) ν) :=
      measurable_id.aestronglyMeasurable
    rw [integral_map hmeas_sub.aemeasurable hid,
      integral_sub hintν (@integrable_const _ _ _ _ _ hfinν (∫ y, y ∂ν)),
      integral_const, measureReal_def, hprobν.measure_univ]
    simp

/-- Helper: `L^q`–`L^r` moment monotonicity on a probability measure: for `0 < q ≤ r`,
`∫ |x|^q ∂ν ≤ (∫ |x|^r ∂ν)^{q / r}`. -/
private theorem integral_abs_rpow_le_of_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {q r : ℝ}
    (hq : 0 < q) (hqr : q ≤ r)
    (hint_q : Integrable (fun x : ℝ ↦ |x| ^ q) ν)
    (hint_r : Integrable (fun x : ℝ ↦ |x| ^ r) ν) :
    ∫ x : ℝ, |x| ^ q ∂ν ≤ (∫ x : ℝ, |x| ^ r ∂ν) ^ (q / r) := by
  have hr : 0 < r := lt_of_lt_of_le hq hqr
  have h1 : 1 ≤ r / q := (one_le_div hq).mpr hqr
  have hpow : (fun x : ℝ ↦ (|x| ^ q) ^ (r / q)) = fun x : ℝ ↦ |x| ^ r := by
    funext x
    rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ r hq.ne']
  have hj := integral_rpow_le_integral_rpow (P := ν) (f := fun x : ℝ ↦ |x| ^ q) h1
    (fun x ↦ Real.rpow_nonneg (abs_nonneg x) q) hint_q (by rwa [hpow])
  rw [hpow] at hj
  have hnn : 0 ≤ ∫ x : ℝ, |x| ^ q ∂ν :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) q
  calc ∫ x : ℝ, |x| ^ q ∂ν
      = ((∫ x : ℝ, |x| ^ q ∂ν) ^ (r / q)) ^ (q / r) := by
        rw [← Real.rpow_mul hnn,
          show r / q * (q / r) = 1 by field_simp [hq.ne', hr.ne'], Real.rpow_one]
    _ ≤ (∫ x : ℝ, |x| ^ r ∂ν) ^ (q / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hj (by positivity)

/-- Second-moment upper bound for `coordLawStage1 ε P H p` via Jensen's inequality from the
`(4 + min ε 1)`-th moment: `∫ x^2 ≤ 32 (M + 1) N⁻¹`. -/
theorem integral_sq_coordLawStage1_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (p : Fin N × Fin N) :
    ∫ x : ℝ, x ^ 2 ∂(coordLawStage1 ε P H p) ≤ 32 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ)) := by
  set ε₀ := min ε 1
  set r := 4 + ε₀
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hprob : IsProbabilityMeasure (coordLawStage1 ε P H p) :=
    isProbabilityMeasure_coordLawStage1 ε hW p
  have ⟨hint_r, hmom_r⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
  have hrpos : 0 < r := by linarith
  have h2r : (2 : ℝ) ≤ r := by linarith
  have hint_2 : Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) (coordLawStage1 ε P H p) := by
    have hμ2 := (integral_sq_coordLawStage1_sub_le hN hε hM hW hmem hmom p).1
    refine hμ2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hj := @integral_abs_rpow_le_of_le (coordLawStage1 ε P H p) hprob 2 r (by norm_num) h2r
    hint_2 hint_r
  have hsq_eq : ∫ x : ℝ, x ^ 2 ∂(coordLawStage1 ε P H p) =
      ∫ x : ℝ, |x| ^ (2 : ℝ) ∂(coordLawStage1 ε P H p) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hsq_eq]
  refine hj.trans ?_
  have hnn : 0 ≤ ∫ x : ℝ, |x| ^ r ∂(coordLawStage1 ε P H p) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h1 : (∫ x : ℝ, |x| ^ r ∂(coordLawStage1 ε P H p)) ^ ((2 : ℝ) / r) ≤
      (32 * (M + 1) * (N : ℝ) ^ (-r / 2)) ^ ((2 : ℝ) / r) :=
    Real.rpow_le_rpow hnn hmom_r (by positivity)
  refine h1.trans ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le]
  have hexp : (-r / 2) * ((2 : ℝ) / r) = -(1 : ℝ) := by field_simp [hrpos.ne']
  rw [hexp]
  have hc : (32 * (M + 1)) ^ ((2 : ℝ) / r) ≤ 32 * (M + 1) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_one hrpos).mpr (by linarith))).trans_eq
      (Real.rpow_one _)
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hNpos.le _)

/-- Fourth-moment upper bound for `smallComplCenteredCoord`:
`∫ x^4 ≤ 1024 (M + 1) N^{-2}` for every coordinate `p`. -/
theorem integral_fourth_smallComplCenteredCoord_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    Integrable (fun x : ℝ ↦ x ^ 4)
      (smallComplCenteredCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T p) ∧
    ∫ x : ℝ, x ^ 4
      ∂(smallComplCenteredCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T p) ≤
      1024 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ)) := by
  set μ := coordLawStage1 ε P H
  set τ := stage2Cutoff N ε
  set ε₀ := min ε 1
  set r := 4 + ε₀
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_all : ∀ q, 0 ≤ τ q := fun q ↦ by
    dsimp only [τ]; rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  have hτ_nn : 0 ≤ τ p := hτ_all p
  have hprob0 : IsProbabilityMeasure (smallComplCenteredCoord μ τ T p) :=
    @isProbabilityMeasure_smallComplCenteredCoord N μ
      (isProbabilityMeasure_coordLawStage1 ε hW) τ T p
  have hfin0 : IsFiniteMeasure (smallComplCenteredCoord μ τ T p) :=
    ⟨by rw [hprob0.measure_univ]; exact ENNReal.one_lt_top⟩
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (smallComplCenteredCoord μ τ T p) := by
    refine @Integrable.of_bound _ _ _ _ _ hfin0 _ (continuous_pow 4).measurable.aestronglyMeasurable
      ((2 * τ p) ^ 4) ?_
    filter_upwards [@ae_smallComplCenteredCoord_props N μ
      (isProbabilityMeasure_coordLawStage1 ε hW) τ hτ_all T p] with x hx
    have habs : |x| ≤ 2 * τ p := by
      by_cases hp : p ∈ blockCoords T
      · rw [hx.1 hp, abs_zero]; linarith
      · exact hx.2 hp
    rw [Real.norm_of_nonneg (by positivity),
      show x ^ 4 = |x| ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg x) habs 4
  refine ⟨hint4, ?_⟩
  rw [smallComplCenteredCoord_def]
  split_ifs with hp
  · simp only [integral_dirac, zero_pow (by norm_num : 4 ≠ 0)]; positivity
  · set ν := smallCond (μ p) (τ p)
    have hprobμ : IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW p
    have hprobν : IsProbabilityMeasure ν := @isProbabilityMeasure_smallCond (μ p) hprobμ (τ p)
    have hfinν : IsFiniteMeasure ν :=
      ⟨by rw [hprobν.measure_univ]; exact ENNReal.one_lt_top⟩
    have hp_half := tailProb_coordLawStage1_le_half hN hε hM hW hmem hmom hNlarge p
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - ∫ y, y ∂ν) :=
      (continuous_id.sub continuous_const).measurable
    rw [integral_map hmeas_sub.aemeasurable (continuous_pow 4).measurable.aestronglyMeasurable]
    set m := ∫ y, y ∂ν
    have hint_ν4 : Integrable (fun x : ℝ ↦ x ^ 4) ν := by
      refine @Integrable.of_bound _ _ _ _ _ hfinν _
        (continuous_pow 4).measurable.aestronglyMeasurable (τ p ^ 4) ?_
      filter_upwards [ae_abs_le_smallCond hτ_nn] with x hx
      rw [Real.norm_of_nonneg (by positivity), show x ^ 4 = |x| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 4
    have hint_sub4 : Integrable (fun x : ℝ ↦ (x - m) ^ 4) ν := by
      refine @Integrable.of_bound _ _ _ _ _ hfinν _
        ((continuous_pow 4).measurable.comp hmeas_sub).aestronglyMeasurable ((τ p + |m|) ^ 4) ?_
      filter_upwards [ae_abs_le_smallCond hτ_nn] with x hx
      rw [Real.norm_of_nonneg (by positivity), show (x - m) ^ 4 = |x - m| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 4
    have hpt (x : ℝ) : (x - m) ^ 4 ≤ 8 * x ^ 4 + 8 * m ^ 4 := by
      have h1 : (x - m) ^ 2 ≤ 2 * x ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (x + m)]
      have h2 := pow_le_pow_left₀ (sq_nonneg (x - m)) h1 2
      nlinarith [sq_nonneg (x ^ 2 - m ^ 2)]
    have hm4_le : m ^ 4 ≤ ∫ x : ℝ, x ^ 4 ∂ν := by
      have hint_abs1 : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) ν :=
        @Integrable.of_bound _ _ _ _ _ hfinν _
          (continuous_abs.measurable.pow_const 1).aestronglyMeasurable (τ p)
          (by filter_upwards [ae_abs_le_smallCond hτ_nn] with x hx
              rw [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg x)]; exact hx)
      have hint_abs4 : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℝ)) ν := by
        refine hint_ν4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      have hj := @integral_abs_rpow_le_of_le ν hprobν 1 4 zero_lt_one (by norm_num)
        hint_abs1 hint_abs4
      have h1 : |m| ≤ (∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν) ^ ((1 : ℝ) / 4) := by
        calc |m| ≤ ∫ x : ℝ, |x| ∂ν := abs_integral_le_integral_abs
          _ = ∫ x : ℝ, |x| ^ (1 : ℝ) ∂ν := by simp
          _ ≤ (∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν) ^ ((1 : ℝ) / 4) := hj
      have hnn : 0 ≤ ∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have heq4 : ∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν = ∫ x : ℝ, x ^ 4 ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      calc m ^ 4 = |m| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ ((∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν) ^ ((1 : ℝ) / 4)) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg m) h1 4
        _ = ∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν := by
            rw [← Real.rpow_natCast ((∫ x : ℝ, |x| ^ (4 : ℝ) ∂ν) ^ _), ← Real.rpow_mul hnn]
            norm_num
        _ = ∫ x : ℝ, x ^ 4 ∂ν := heq4
    have hstep1 : ∫ x : ℝ, (x - m) ^ 4 ∂ν ≤ 16 * ∫ x : ℝ, x ^ 4 ∂ν := by
      calc ∫ x : ℝ, (x - m) ^ 4 ∂ν
          ≤ ∫ x : ℝ, (8 * x ^ 4 + 8 * m ^ 4) ∂ν :=
            integral_mono hint_sub4 ((hint_ν4.const_mul 8).add
              (@integrable_const _ _ _ _ _ hfinν (8 * m ^ 4))) hpt
        _ = 8 * (∫ x : ℝ, x ^ 4 ∂ν) + 8 * m ^ 4 := by
            rw [integral_add (hint_ν4.const_mul 8) (@integrable_const _ _ _ _ _ hfinν (8 * m ^ 4)),
              integral_const_mul, integral_const, measureReal_def, hprobν.measure_univ]; simp
        _ ≤ 16 * ∫ x : ℝ, x ^ 4 ∂ν := by linarith
    have hint_μ4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ p) := by
      have hfinμ : IsFiniteMeasure (μ p) :=
        ⟨by rw [hprobμ.measure_univ]; exact ENNReal.one_lt_top⟩
      refine @Integrable.of_bound _ _ _ _ _ hfinμ _
        (continuous_pow 4).measurable.aestronglyMeasurable ((2 * stage1Cutoff N ε p) ^ 4) ?_
      filter_upwards [ae_abs_le_coordLawStage1 hN ε hW p] with x hx
      rw [Real.norm_of_nonneg (by positivity), show x ^ 4 = |x| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 4
    have hstep2 : ∫ x : ℝ, x ^ 4 ∂ν ≤ 2 * ∫ x : ℝ, x ^ 4 ∂(μ p) :=
      (integral_nonneg_smallCond_le hp_half (fun x ↦ by positivity) hint_μ4).2
    have hμ4_le : ∫ x : ℝ, x ^ 4 ∂(μ p) ≤ 32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ)) := by
      have ⟨hint_r, hmom_r⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
      have hrpos : 0 < r := by linarith
      have hint_μ_abs4 : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℝ)) (μ p) := by
        refine hint_μ4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      have hj := @integral_abs_rpow_le_of_le (μ p) hprobμ 4 r (by norm_num) (by linarith)
        hint_μ_abs4 hint_r
      have heq4 : ∫ x : ℝ, x ^ 4 ∂(μ p) = ∫ x : ℝ, |x| ^ (4 : ℝ) ∂(μ p) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [heq4]
      refine hj.trans ?_
      have hnn : 0 ≤ ∫ x : ℝ, |x| ^ r ∂(μ p) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h1 : (∫ x : ℝ, |x| ^ r ∂(μ p)) ^ ((4 : ℝ) / r) ≤
          (32 * (M + 1) * (N : ℝ) ^ (-r / 2)) ^ ((4 : ℝ) / r) :=
        Real.rpow_le_rpow hnn hmom_r (by positivity)
      refine h1.trans ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le]
      have hexp : (-r / 2) * ((4 : ℝ) / r) = -(2 : ℝ) := by field_simp [hrpos.ne']; ring
      rw [hexp]
      have hle1 : (4 : ℝ) / r ≤ 1 := (div_le_one hrpos).mpr (by linarith)
      have hc : (32 * (M + 1)) ^ ((4 : ℝ) / r) ≤ 32 * (M + 1) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hle1).trans_eq (Real.rpow_one _)
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hNpos.le _)
    linarith

/-- Second-moment upper bound for `smallComplCenteredCoord`: `∫ x^2 ≤ 64 (M + 1) N⁻¹` for every
coordinate `p`. -/
theorem integral_sq_smallComplCenteredCoord_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    ∫ x : ℝ, x ^ 2
      ∂(smallComplCenteredCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T p) ≤
      64 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ)) := by
  set μ := coordLawStage1 ε P H
  set τ := stage2Cutoff N ε
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ τ p := by
    dsimp only [τ]; rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
  rw [smallComplCenteredCoord_def]
  split_ifs with hp
  · simp only [integral_dirac, zero_pow (by norm_num : 2 ≠ 0)]; positivity
  · set ν := smallCond (μ p) (τ p)
    have hprobμ : IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW p
    have hprobν : IsProbabilityMeasure ν := @isProbabilityMeasure_smallCond (μ p) hprobμ (τ p)
    have hfinν : IsFiniteMeasure ν :=
      ⟨by rw [hprobν.measure_univ]; exact ENNReal.one_lt_top⟩
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - ∫ y, y ∂ν) :=
      (continuous_id.sub continuous_const).measurable
    rw [integral_map hmeas_sub.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
    set m := ∫ y, y ∂ν
    have hint1 : Integrable (fun x : ℝ ↦ x) ν :=
      @Integrable.of_bound _ _ _ _ _ hfinν _ measurable_id.aestronglyMeasurable (τ p)
        (by filter_upwards [ae_abs_le_smallCond hτ_nn] with x hx; simpa [Real.norm_eq_abs] using hx)
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
      @Integrable.of_bound _ _ _ _ _ hfinν _ (continuous_pow 2).measurable.aestronglyMeasurable
        (τ p ^ 2) (by
          filter_upwards [ae_abs_le_smallCond hτ_nn] with x hx
          rw [Real.norm_of_nonneg (sq_nonneg x), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) hx 2)
    have hexp : ∫ x : ℝ, (x - m) ^ 2 ∂ν = (∫ x : ℝ, x ^ 2 ∂ν) - m ^ 2 := by
      have heq : (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦ (x ^ 2 - (2 * m) * x) + m ^ 2 := by
        funext x; ring
      have hsub_int : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * m) * x) ν :=
        hint2.sub (hint1.const_mul (2 * m))
      rw [heq, integral_add hsub_int (@integrable_const _ _ _ _ _ hfinν (m ^ 2)),
        integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul, integral_const,
        measureReal_def, hprobν.measure_univ]
      simp [m]; ring
    rw [hexp]
    have hp_half := tailProb_coordLawStage1_le_half hN hε hM hW hmem hmom hNlarge p
    have hint_μ2 := (integral_sq_coordLawStage1_sub_le hN hε hM hW hmem hmom p).1
    have hstep := (integral_nonneg_smallCond_le hp_half (fun x ↦ sq_nonneg x) hint_μ2).2
    have hμ2 := integral_sq_coordLawStage1_le hN hε hM hW hmem hmom p
    nlinarith [sq_nonneg m]

/-- Off-diagonal variance-preservation bound for `smallComplCenteredCoord`: for every
`p ∉ blockCoords T` with `p.1 ≠ p.2`, the second moment under `smallComplCenteredCoord` matches
the original Wigner coordinate variance `∫ ω, gueHCoord (H ω) p ^ 2 ∂P` up to
`7000 * (M + 1)^2 * N^{-5/3 - min ε 1 / 4}`. -/
theorem abs_integral_sq_smallComplCenteredCoord_sub_orig_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hNlarge : 64 * (M + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (T : Finset (Fin N × Fin N)) {p : Fin N × Fin N}
    (hpB : p ∉ blockCoords T) (hpne : p.1 ≠ p.2) :
    |∫ x : ℝ, x ^ 2 ∂(smallComplCenteredCoord (coordLawStage1 ε P H) (stage2Cutoff N ε) T p) -
      ∫ ω, gueHCoord (H ω) p ^ 2 ∂P| ≤
      7000 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := by
  set μ := coordLawStage1 ε P H
  set τ := stage2Cutoff N ε
  set ε₀ := min ε 1
  set r := 4 + ε₀
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hτ_pos : 0 < τ p := by
    dsimp only [τ]; rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  rw [smallComplCenteredCoord_def, ite_eq_right hpB]
  set ν := smallCond (μ p) (τ p)
  have hprobμ : IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW p
  have hprobν : IsProbabilityMeasure ν := @isProbabilityMeasure_smallCond (μ p) hprobμ (τ p)
  have hfinν : IsFiniteMeasure ν :=
    ⟨by rw [hprobν.measure_univ]; exact ENNReal.one_lt_top⟩
  have hmeas_sub : Measurable (fun x : ℝ ↦ x - ∫ y, y ∂ν) :=
    (continuous_id.sub continuous_const).measurable
  rw [integral_map hmeas_sub.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
  set m := ∫ y, y ∂ν
  have hint1 : Integrable (fun x : ℝ ↦ x) ν :=
    @Integrable.of_bound _ _ _ _ _ hfinν _ measurable_id.aestronglyMeasurable (τ p)
      (by
        filter_upwards [ae_abs_le_smallCond hτ_pos.le] with x hx
        simpa [Real.norm_eq_abs] using hx)
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    @Integrable.of_bound _ _ _ _ _ hfinν _ (continuous_pow 2).measurable.aestronglyMeasurable
      (τ p ^ 2) (by
        filter_upwards [ae_abs_le_smallCond hτ_pos.le] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg x), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hx 2)
  have hexp : ∫ x : ℝ, (x - m) ^ 2 ∂ν = (∫ x : ℝ, x ^ 2 ∂ν) - m ^ 2 := by
    have heq : (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦ (x ^ 2 - (2 * m) * x) + m ^ 2 := by
      funext x; ring
    have hsub_int : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * m) * x) ν :=
      hint2.sub (hint1.const_mul (2 * m))
    rw [heq, integral_add hsub_int (@integrable_const _ _ _ _ _ hfinν (m ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul, integral_const,
      measureReal_def, hprobν.measure_univ]
    simp [m]; ring
  rw [hexp]
  have ⟨hint_μ2, hst1_nn, hst1_le⟩ := integral_sq_coordLawStage1_sub_le hN hε hM hW hmem hmom p
  rw [ite_eq_right hpne] at hst1_le
  have hst1_abs : |∫ x : ℝ, x ^ 2 ∂(μ p) - ∫ ω, gueHCoord (H ω) p ^ 2 ∂P| ≤
      2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := by
    rw [abs_sub_comm, abs_of_nonneg hst1_nn]
    exact hst1_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity))
  have hm_sq : m ^ 2 ≤ 4096 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := by
    have hm1 := abs_integral_smallCond_coordLawStage1_le hN hε hM hW hmem hmom hNlarge p
    rw [ite_eq_right hpne] at hm1
    calc m ^ 2 = |m| ^ 2 := (sq_abs m).symm
      _ ≤ (64 * (M + 1) * (N : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg m) hm1 2
      _ = 4096 * (M + 1) ^ 2 * (N : ℝ) ^ (-(3 : ℝ)) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          have : (64 : ℝ) ^ 2 = 4096 := by norm_num
          rw [this]; congr 2; push_cast; ring
      _ ≤ 4096 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
  have hcond_abs : |∫ x : ℝ, x ^ 2 ∂ν - ∫ x : ℝ, x ^ 2 ∂(μ p)| ≤
      (64 * (M + 1) + 2048 * (M + 1) ^ 2) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := by
    have hp_half := tailProb_coordLawStage1_le_half hN hε hM hW hmem hmom hNlarge p
    have ⟨hint_r, hmom_r⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
    have hdiff := @abs_integral_sq_smallCond_sub_le (μ p) hprobμ (τ p) r hτ_pos
      (by linarith : (2 : ℝ) ≤ r) hp_half hint_μ2 hint_r
    have hterm1 : (∫ x, |x| ^ r ∂(μ p)) / τ p ^ (r - 2) ≤
        32 * (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := by
      refine (div_le_div_of_nonneg_right hmom_r (Real.rpow_pos_of_pos hτ_pos _).le).trans ?_
      rw [show τ p = (N : ℝ) ^ (-stage2OffExp ε) by
            dsimp only [τ]; rw [stage2Cutoff_def, ite_eq_right hpne],
        ← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
        ← Real.rpow_add hNpos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
      rw [stage2OffExp_def, stage2Delta_def]; nlinarith
    have hterm2 : tailProb (μ p) (τ p) * ∫ x, x ^ 2 ∂(μ p) ≤
        1024 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := by
      have htp := tailProb_coordLawStage1_le hN hε hM hW hmem hmom p
      rw [ite_eq_right hpne] at htp
      have hμ2 := integral_sq_coordLawStage1_le hN hε hM hW hmem hmom p
      have hnn_v : 0 ≤ ∫ x, x ^ 2 ∂(μ p) := integral_nonneg fun _ ↦ sq_nonneg _
      calc tailProb (μ p) (τ p) * ∫ x, x ^ 2 ∂(μ p)
          ≤ (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) *
            (32 * (M + 1) * (N : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul htp hμ2 hnn_v (by positivity)
        _ = 1024 * (M + 1) ^ 2 *
              ((N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4) * (N : ℝ) ^ (-(1 : ℝ))) := by ring
        _ = 1024 * (M + 1) ^ 2 * (N : ℝ) ^ (-(7 : ℝ) / 3 - ε₀ / 4) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 1024 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
    linarith
  have hM1 : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
  have hnn_pow : 0 ≤ (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := Real.rpow_nonneg hNpos.le _
  have htri : |((∫ x : ℝ, x ^ 2 ∂ν) - m ^ 2) - ∫ ω, gueHCoord (H ω) p ^ 2 ∂P| ≤
      |∫ x : ℝ, x ^ 2 ∂ν - ∫ x : ℝ, x ^ 2 ∂(μ p)| + m ^ 2 +
      |∫ x : ℝ, x ^ 2 ∂(μ p) - ∫ ω, gueHCoord (H ω) p ^ 2 ∂P| := by
    have h1 := abs_add_le ((∫ x : ℝ, x ^ 2 ∂ν - ∫ x : ℝ, x ^ 2 ∂(μ p)) - m ^ 2)
      (∫ x : ℝ, x ^ 2 ∂(μ p) - ∫ ω, gueHCoord (H ω) p ^ 2 ∂P)
    have h2 := abs_sub (∫ x : ℝ, x ^ 2 ∂ν - ∫ x : ℝ, x ^ 2 ∂(μ p)) (m ^ 2)
    rw [abs_of_nonneg (sq_nonneg m)] at h2
    have hsp : ((∫ x : ℝ, x ^ 2 ∂ν) - m ^ 2) - ∫ ω, gueHCoord (H ω) p ^ 2 ∂P =
        ((∫ x : ℝ, x ^ 2 ∂ν - ∫ x : ℝ, x ^ 2 ∂(μ p)) - m ^ 2) +
        (∫ x : ℝ, x ^ 2 ∂(μ p) - ∫ ω, gueHCoord (H ω) p ^ 2 ∂P) := by ring
    rw [hsp]; linarith
  have h64 : 64 * (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) ≤
      64 * (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn_pow
  have hpos2 : 0 ≤ (M + 1) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 4) := by positivity
  linarith

end

end ProbabilityTheory
