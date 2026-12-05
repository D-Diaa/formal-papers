module

public import PaperLib.Probability.Control.SingularControlStep

/-!
# Singular Control Verification Theorem via Dyadic Heat-Semigroup Telescoping

Dyadic-grid verification theorems for two-sided finite-fuel singular stochastic control and
optimal stopping driven by a continuous filtered pre-Brownian motion $W$
(`IsFilteredPreBrownianReal`), building on `PaperLib.Probability.Control.SingularControlStep` via
dyadic stopping-index calculus, running-cost step approximation, dyadic telescoping over $[0, T]$,
$L^1$ dominated convergence via `ProbabilityTheory.lintegral_iSup_sq_lt_top` as $n \to \infty$,
and $T \to \infty$ transversality.

## Main declarations

* `ProbabilityTheory.twoSided_verification_le_expectedFiniteFuelCostENNReal`,
  `ProbabilityTheory.twoSided_verification_le_finiteFuelValueENNReal`,
  `ProbabilityTheory.twoSided_verification_le_finiteFuelValue`,
  `ProbabilityTheory.twoSided_verification_le_monotoneFiniteFuelValueENNReal`,
  `ProbabilityTheory.twoSided_verification_le_monotoneFiniteFuelValue`: two-sided verification
  lower bounds on expected cost and value functions.
* `ProbabilityTheory.zeroFuel_verification_le_expectedFiniteFuelCostENNReal`,
  `ProbabilityTheory.zeroFuel_verification_le_finiteFuelValueENNReal`,
  `ProbabilityTheory.zeroFuel_verification_le_finiteFuelValue`: zero-fuel verification bounds.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Dyadic Grid, Stopping Index, and Pathwise Convergence Helpers -/

section DyadicGrid

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma tendsto_div_two_pow_zero (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / (2 ^ n : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul a

private def gridTime (T n k : ℕ) : ℝ≥0 := ((k * T : ℕ) : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0)

private lemma gridTime_zero (T n : ℕ) : gridTime T n 0 = 0 := by simp [gridTime]

private lemma gridTime_top (T n : ℕ) : gridTime T n (2 ^ n) = (T : ℝ≥0) := by
  simp only [gridTime, Nat.cast_mul]; exact mul_div_cancel_left₀ (T : ℝ≥0) (by positivity)

private lemma gridTime_coe (T n k : ℕ) :
    (gridTime T n k : ℝ) = (k : ℝ) * (T : ℝ) / (2 ^ n : ℝ) := by simp [gridTime]

private lemma gridTime_mono (T n : ℕ) : Monotone (gridTime T n) := fun _ _ hij ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right T hij)) (by positivity)

private lemma gridTime_sub_succ (T n k : ℕ) :
    (gridTime T n (k + 1) : ℝ) - (gridTime T n k : ℝ) = (T : ℝ) / (2 ^ n : ℝ) := by
  simp only [gridTime_coe, Nat.cast_add, Nat.cast_one]; ring

private lemma gridTime_le_T {T n k : ℕ} (hk : k ≤ 2 ^ n) : gridTime T n k ≤ (T : ℝ≥0) :=
  (gridTime_mono T n hk).trans_eq (gridTime_top T n)

private def gridAlive (τ : Ω → WithTop ℝ≥0) (T n k : ℕ) : Set Ω :=
  {ω | (gridTime T n k : WithTop ℝ≥0) < τ ω}

private lemma measurableSet_gridAlive {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (T n k : ℕ) : MeasurableSet[ℱ (gridTime T n k)] (gridAlive τ T n k) := by
  rw [show gridAlive τ T n k = {ω | τ ω ≤ (gridTime T n k : WithTop ℝ≥0)}ᶜ by
    ext ω; simp only [gridAlive, mem_compl_iff, mem_ofPred_eq, not_le]]
  exact (hτ.measurableSet_le (gridTime T n k)).compl

private def gridIdx (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact ∑ k ∈ Finset.range (2 ^ n), if (gridTime T n k : WithTop ℝ≥0) < τ ω then 1 else 0

private lemma antitone_count_lt_iff {P : ℕ → Prop} [DecidablePred P]
    (hanti : ∀ i j, i ≤ j → P j → P i) :
    ∀ M : ℕ, (∑ k ∈ Finset.range M, if P k then 1 else 0) ≤ M ∧
      ∀ k < M, k < (∑ j ∈ Finset.range M, if P j then 1 else 0) ↔ P k := fun M ↦ by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hPm : P m
    · have hall : ∀ k ∈ Finset.range (m + 1), P k :=
        fun k hk ↦ hanti k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hPm
      have hsum : (∑ k ∈ Finset.range (m + 1), if P k then 1 else 0) = m + 1 := by
        rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (hall k hk)]; simp
      exact ⟨hsum.le, fun k hk ↦ by
        rw [hsum]; exact ⟨fun _ ↦ hall k (Finset.mem_range.mpr hk), fun _ ↦ hk⟩⟩
    · have hsum : (∑ k ∈ Finset.range (m + 1), if P k then 1 else 0) =
          ∑ k ∈ Finset.range m, if P k then 1 else 0 := by
        rw [Finset.sum_range_succ, ite_eq_right hPm, add_zero]
      refine ⟨hsum.symm ▸ ih.1.trans (Nat.le_succ m), fun k hk ↦ ?_⟩
      rw [hsum]; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih.2 k hlt
      · exact ⟨fun h ↦ absurd (lt_of_lt_of_le h ih.1) (lt_irrefl k), fun h ↦ absurd h hPm⟩

private lemma gridIdx_spec (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    gridIdx τ T n ω ≤ 2 ^ n ∧
      ∀ k < 2 ^ n, k < gridIdx τ T n ω ↔ (gridTime T n k : WithTop ℝ≥0) < τ ω := by
  classical
  exact antitone_count_lt_iff (P := fun k ↦ (gridTime T n k : WithTop ℝ≥0) < τ ω)
    (fun _ _ hij h ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (gridTime_mono T n hij)) h) (2 ^ n)

private lemma sum_gridAlive_eq (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ n), (if (gridTime T n k : WithTop ℝ≥0) < τ ω then a k else 0) =
      ∑ k ∈ Finset.range (gridIdx τ T n ω), a k := by
  obtain ⟨hle, hiff⟩ := gridIdx_spec τ T n ω
  have h1 : ∑ k ∈ Finset.range (2 ^ n),
      (if (gridTime T n k : WithTop ℝ≥0) < τ ω then a k else 0) =
      ∑ k ∈ Finset.range (2 ^ n), (if k < gridIdx τ T n ω then a k else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      by_cases h : k < gridIdx τ T n ω
      · rw [ite_eq_left ((hiff k (Finset.mem_range.mp hk)).mp h), ite_eq_left h]
      · rw [ite_eq_right (mt (hiff k (Finset.mem_range.mp hk)).mpr h), ite_eq_right h]
  rw [h1, ← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hle, h⟩⟩

private lemma measurable_eval_gridIdx {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T n : ℕ)
    {F : ℕ → Ω → ℝ} (hF : ∀ k ≤ 2 ^ n, Measurable (F k)) :
    Measurable (fun ω ↦ F (gridIdx τ T n ω) ω) := by
  classical
  have hm_idx : Measurable (gridIdx τ T n) := Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (ℱ.le _ _ (measurableSet_gridAlive hτ T n k)) measurable_const measurable_const
  rw [show (fun ω ↦ F (gridIdx τ T n ω) ω) = fun ω ↦ ∑ k ∈ Finset.range (2 ^ n + 1),
      if gridIdx τ T n ω = k then F k ω else 0 by
    ext ω; rw [Finset.sum_ite_eq (Finset.range (2 ^ n + 1)) (gridIdx τ T n ω) (F · ω),
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (gridIdx_spec τ T n ω).1))]]
  exact Finset.measurable_sum _ fun k hk ↦ Measurable.ite (hm_idx (measurableSet_singleton k))
    (hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) measurable_const

private def cappedTime (τ : Ω → WithTop ℝ≥0) (T : ℕ) (ω : Ω) : ℝ≥0 :=
  match τ ω with | (r : ℝ≥0) => min r (T : ℝ≥0) | ⊤ => (T : ℝ≥0)

private lemma cappedTime_le_T (τ : Ω → WithTop ℝ≥0) (T : ℕ) (ω : Ω) :
    cappedTime τ T ω ≤ (T : ℝ≥0) := by cases h : τ ω <;> simp [cappedTime, h]

private lemma cappedTime_coe_le_tau (τ : Ω → WithTop ℝ≥0) (T : ℕ) (ω : Ω) :
    (cappedTime τ T ω : WithTop ℝ≥0) ≤ τ ω := by
  cases h : τ ω with
  | top => exact le_top
  | coe r => simp only [cappedTime, h]; exact WithTop.coe_le_coe.mpr (min_le_left r _)

private lemma cappedTime_le_gridTime_gridIdx (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    cappedTime τ T ω ≤ gridTime T n (gridIdx τ T n ω) := by
  obtain ⟨hidx, hiff⟩ := gridIdx_spec τ T n ω
  rcases eq_or_lt_of_le hidx with htop | hlt
  · rw [htop, gridTime_top]; exact cappedTime_le_T τ T ω
  · have hle : τ ω ≤ (gridTime T n (gridIdx τ T n ω) : WithTop ℝ≥0) :=
      not_lt.mp <| by rw [← hiff _ hlt]; exact lt_irrefl _
    cases h : τ ω with
    | top => rw [h] at hle; exact absurd hle (WithTop.coe_lt_top _).not_ge
    | coe r =>
      rw [h, WithTop.coe_le_coe] at hle; simp only [cappedTime, h]
      exact (min_le_left r _).trans hle

private lemma tendsto_gridTime_gridIdx (τ : Ω → WithTop ℝ≥0) (T : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ gridTime T n (gridIdx τ T n ω)) atTop (𝓝[≥] cappedTime τ T ω) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ cappedTime_le_gridTime_gridIdx τ T n ω⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_div_two_pow_zero (T : ℝ)))
    (fun n ↦ NNReal.coe_le_coe.mpr (cappedTime_le_gridTime_gridIdx τ T n ω)) fun n ↦ ?_
  rcases eq_or_ne (gridIdx τ T n ω) 0 with h0 | hne
  · rw [h0, gridTime_zero]; positivity
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    obtain ⟨hidx, hiff⟩ := gridIdx_spec τ T n ω
    have hj_lt : j < 2 ^ n := lt_of_lt_of_le (hj ▸ Nat.lt_succ_self j) hidx
    have hlt_tau := (hiff j hj_lt).mp (hj ▸ Nat.lt_succ_self j)
    have hj_le : gridTime T n j ≤ cappedTime τ T ω := by
      cases h : τ ω with
      | top => simp only [cappedTime, h]; exact gridTime_le_T hj_lt.le
      | coe r =>
        rw [h, WithTop.coe_lt_coe] at hlt_tau; simp only [cappedTime, h]
        exact le_min hlt_tau.le (gridTime_le_T hj_lt.le)
    rw [hj]; linarith [gridTime_sub_succ T n j, NNReal.coe_le_coe.mpr hj_le]

private def floorIdx (T n : ℕ) (u : ℝ) : ℕ := Nat.floor (u * (2 ^ n : ℝ) / (T : ℝ))

private lemma measurable_floorIdx (T n : ℕ) : Measurable (floorIdx T n) :=
  (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h ↦ Nat.floor_mono h).measurable.comp
    ((measurable_id.mul_const _).div_const _)

private def runStepIntegrand (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T n : ℕ) (ω : Ω) (u : ℝ) : ℝ :=
  if (gridTime T n (floorIdx T n u) : WithTop ℝ≥0) < τ ω then
    Real.exp (-α * u) * lam * Y (gridTime T n (floorIdx T n u)) ω ^ 2 else 0

private def runSum (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), if (gridTime T n k : WithTop ℝ≥0) < τ ω then
    (∫ u in (gridTime T n k : ℝ)..(gridTime T n (k + 1) : ℝ), Real.exp (-α * u)) *
      lam * Y (gridTime T n k) ω ^ 2 else 0

private lemma floorIdx_bounds {T n : ℕ} (hT : 0 < T) {u : ℝ} (hu0 : 0 ≤ u) (huT : u < (T : ℝ)) :
    floorIdx T n u < 2 ^ n ∧ (gridTime T n (floorIdx T n u) : ℝ) ≤ u ∧
      u - (T : ℝ) / (2 ^ n : ℝ) < (gridTime T n (floorIdx T n u) : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hq_nn : 0 ≤ u * (2 ^ n : ℝ) / (T : ℝ) := by positivity
  refine ⟨by rw [floorIdx, Nat.floor_lt hq_nn, div_lt_iff₀ hTpos]
             simp only [Nat.cast_pow, Nat.cast_ofNat]; nlinarith,
    by rw [gridTime_coe, div_le_iff₀ h2pos]; dsimp only [floorIdx]
       linarith [(le_div_iff₀ hTpos).mp (Nat.floor_le hq_nn)],
    by rw [gridTime_coe, lt_div_iff₀ h2pos]; dsimp only [floorIdx]
       have hfl := (div_lt_iff₀ hTpos).mp (Nat.lt_floor_add_one (u * (2 ^ n : ℝ) / (T : ℝ)))
       have : (u - (T : ℝ) / (2 ^ n : ℝ)) * (2 ^ n : ℝ) = u * (2 ^ n : ℝ) - (T : ℝ) := by
         field_simp [h2pos.ne']
       linarith⟩

private lemma runSum_eq_setIntegral (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    {T : ℕ} (hT : 0 < T) (n : ℕ) (ω : Ω) :
    runSum α lam Y τ T n ω =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), runStepIntegrand α lam Y τ T n ω u := by
  let g := runStepIntegrand α lam Y τ T n ω
  have hfl_eq : ∀ k {u : ℝ}, u ∈ Ico (gridTime T n k : ℝ) (gridTime T n (k + 1) : ℝ) →
      floorIdx T n u = k := fun k u hu ↦ by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [floorIdx, Nat.floor_eq_iff (by have := (NNReal.coe_nonneg _).trans hu.1; positivity)]
    rw [gridTime_coe, gridTime_coe, Nat.cast_add, Nat.cast_one] at hu
    exact ⟨(le_div_iff₀ hTpos).mpr (by linarith [(div_le_iff₀ h2pos).mp hu.1]),
      (div_lt_iff₀ hTpos).mpr (by linarith [(lt_div_iff₀ h2pos).mp hu.2])⟩
  have hpiece : ∀ k : ℕ,
      IntegrableOn g (Ico (gridTime T n k : ℝ) (gridTime T n (k + 1) : ℝ)) volume ∧
      ∫ u in Ico (gridTime T n k : ℝ) (gridTime T n (k + 1) : ℝ), g u =
        if (gridTime T n k : WithTop ℝ≥0) < τ ω then
          (∫ u in (gridTime T n k : ℝ)..(gridTime T n (k + 1) : ℝ), Real.exp (-α * u)) *
            lam * Y (gridTime T n k) ω ^ 2 else 0 := fun k ↦ by
    let f : ℝ → ℝ := fun u ↦ if (gridTime T n k : WithTop ℝ≥0) < τ ω then
      Real.exp (-α * u) * lam * Y (gridTime T n k) ω ^ 2 else 0
    have heq_on : Set.EqOn g f (Ico (gridTime T n k : ℝ) (gridTime T n (k + 1) : ℝ)) :=
      fun u hu ↦ by simp only [g, f, runStepIntegrand, hfl_eq k hu]
    have hci : IntegrableOn f (Ico (gridTime T n k : ℝ) (gridTime T n (k + 1) : ℝ)) volume := by
      by_cases h : (gridTime T n k : WithTop ℝ≥0) < τ ω
      · simp only [f, ite_eq_left h]
        exact ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-α * u) * lam *
          Y (gridTime T n k) ω ^ 2).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
      · simp only [f, ite_eq_right h]; exact integrableOn_zero
    refine ⟨hci.congr_fun heq_on.symm measurableSet_Ico, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ico heq_on]
    by_cases h : (gridTime T n k : WithTop ℝ≥0) < τ ω
    · simp only [f, ite_eq_left h]
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (NNReal.coe_le_coe.mpr (gridTime_mono T n (Nat.le_succ k)))]
      simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
    · simp only [f, ite_eq_right h, integral_zero]
  have hind : ∀ m : ℕ, IntegrableOn g (Ico (0 : ℝ) (gridTime T n m : ℝ)) volume ∧
      ∫ u in Ico (0 : ℝ) (gridTime T n m : ℝ), g u =
        ∑ k ∈ Finset.range m, if (gridTime T n k : WithTop ℝ≥0) < τ ω then
          (∫ u in (gridTime T n k : ℝ)..(gridTime T n (k + 1) : ℝ), Real.exp (-α * u)) *
            lam * Y (gridTime T n k) ω ^ 2 else 0 := fun m ↦ by
    induction m with
    | zero => simp [gridTime_zero]
    | succ m ih =>
      rw [← Set.Ico_union_Ico_eq_Ico (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.mpr (gridTime_mono T n (Nat.le_succ m)))]
      exact ⟨ih.1.union (hpiece m).1, by
        rw [setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico ih.1 (hpiece m).1,
          Finset.sum_range_succ, ih.2, (hpiece m).2]⟩
  have hfin := (hind (2 ^ n)).2
  rw [gridTime_top, NNReal.coe_natCast, integral_Ico_eq_integral_Ioc] at hfin; exact hfin.symm

private lemma tendsto_runStepIntegrand_ae {α lam x : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {T : ℕ} (hT : 0 < T) {ω : Ω} (hcont : Continuous (fun t ↦ W t ω)) :
    let Y := controlledPosition x W ξPos ξNeg
    ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      Tendsto (fun n ↦ runStepIntegrand α lam Y τ T n ω u) atTop
        (𝓝 (if u ≤ (cappedTime τ T ω : ℝ) then
            Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2 else 0)) := by
  intro Y
  have hm1 : Monotone (fun v : ℝ ↦ ξPos ω v.toNNReal) :=
    fun _ _ h ↦ (ξPos ω).mono (Real.toNNReal_le_toNNReal h)
  have hm2 : Monotone (fun v : ℝ ↦ ξNeg ω v.toNNReal) :=
    fun _ _ h ↦ (ξNeg ω).mono (Real.toNNReal_le_toNNReal h)
  have hbad := ((hm1.countable_not_continuousAt.union hm2.countable_not_continuousAt).union
    (Set.countable_singleton (cappedTime τ T ω : ℝ))).union (Set.countable_singleton (T : ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (hbad.ae_notMem volume)] with u hu hgood
  have hcpos : ContinuousAt (fun v : ℝ ↦ ξPos ω v.toNNReal) u :=
    by_contra fun hc ↦ hgood (Or.inl (Or.inl (Or.inl hc)))
  have hcneg : ContinuousAt (fun v : ℝ ↦ ξNeg ω v.toNNReal) u :=
    by_contra fun hc ↦ hgood (Or.inl (Or.inl (Or.inr hc)))
  have hne_cap : u ≠ (cappedTime τ T ω : ℝ) := fun heq ↦ hgood (Or.inl (Or.inr heq))
  have hu_lt : u < (T : ℝ) := lt_of_le_of_ne hu.2 fun heq ↦ hgood (Or.inr heq)
  have htend_r : Tendsto (fun n ↦ (gridTime T n (floorIdx T n u) : ℝ)) atTop (𝓝 u) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (tendsto_div_two_pow_zero (T : ℝ)))
      tendsto_const_nhds (fun n ↦ (floorIdx_bounds hT hu.1.le hu_lt).2.2.le)
      (fun n ↦ (floorIdx_bounds hT hu.1.le hu_lt).2.1)
  have htend_nn : Tendsto (fun n ↦ gridTime T n (floorIdx T n u)) atTop (𝓝 u.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal u hu.1.le]; exact htend_r
  have htend_Y :
      Tendsto (fun n ↦ Y (gridTime T n (floorIdx T n u)) ω) atTop (𝓝 (Y u.toNNReal ω)) :=
    ((tendsto_const_nhds.add (hcont.continuousAt.tendsto.comp htend_nn)).add
      ((hcpos.tendsto.comp htend_r).congr fun _ ↦ by simp [Real.toNNReal_coe])).sub
      ((hcneg.tendsto.comp htend_r).congr fun _ ↦ by simp [Real.toNNReal_coe])
  rcases lt_or_gt_of_ne hne_cap with hlt_cap | hgt_cap
  · have hif : ∀ n, (gridTime T n (floorIdx T n u) : WithTop ℝ≥0) < τ ω := fun n ↦
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp
        ((floorIdx_bounds hT hu.1.le hu_lt).2.1.trans_lt hlt_cap))) (cappedTime_coe_le_tau τ T ω)
    simp only [ite_eq_left hlt_cap.le, runStepIntegrand, hif, ↓reduceIte]
    exact tendsto_const_nhds.mul (htend_Y.pow 2)
  · have htau_eq : τ ω = (cappedTime τ T ω : WithTop ℝ≥0) := by
      cases h : τ ω with
      | top => simp only [cappedTime, h, NNReal.coe_natCast] at hgt_cap; linarith
      | coe r =>
        have hr_lt : r < (T : ℝ≥0) := by
          by_contra hge; push Not at hge
          simp only [cappedTime, h, min_eq_right hge, NNReal.coe_natCast] at hgt_cap; linarith
        simp only [cappedTime, h, min_eq_left hr_lt.le]
    simp only [ite_eq_right hgt_cap.not_ge]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [htend_r.eventually (Ioi_mem_nhds hgt_cap)] with n hn
    have hnot : ¬ (gridTime T n (floorIdx T n u) : WithTop ℝ≥0) < τ ω := by
      rw [htau_eq, WithTop.coe_lt_coe, not_lt, ← NNReal.coe_le_coe]; exact le_of_lt hn
    simp only [runStepIntegrand, ite_eq_right hnot]

private lemma tendsto_runSum_pathwise {α lam x c : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {W : ℝ≥0 → Ω → ℝ} {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {T : ℕ} (hT : 0 < T) {ω : Ω} (hcont : Continuous (fun t ↦ W t ω))
    (hpos0 : 0 ≤ ξPos ω 0) (hneg0 : 0 ≤ ξNeg ω 0)
    (hfuel : ∀ t : ℝ≥0, ξPos ω t + ξNeg ω t ≤ c)
    {B : ℝ} (hB : ∀ t ≤ (T : ℝ≥0), W t ω ^ 2 ≤ B) :
    let Y := controlledPosition x W ξPos ξNeg
    Tendsto (fun n ↦ runSum α lam Y τ T n ω) atTop
      (𝓝 (runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω).toReal) ∧
    ENNReal.ofReal (runningQuadraticCostENNReal α lam Y
        (cappedTime τ T ω : WithTop ℝ≥0) ω).toReal =
      runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω ∧
    ∀ n, |runSum α lam Y τ T n ω| ≤ (T : ℝ) * (lam * (3 * (x ^ 2 + B + c ^ 2))) := by
  intro Y
  have hM : ∀ t ≤ (T : ℝ≥0), Y t ω ^ 2 ≤ 3 * (x ^ 2 + B + c ^ 2) := fun t ht ↦ by
    have hp := hpos0.trans ((ξPos ω).mono (bot_le : (0 : ℝ≥0) ≤ t))
    have hn := hneg0.trans ((ξNeg ω).mono (bot_le : (0 : ℝ≥0) ≤ t))
    exact (controlledPosition_sq_le (c := c) (abs_le.mpr ⟨by linarith [hfuel t],
      by linarith [hfuel t]⟩)).trans (by linarith [hB t ht])
  set Cbound : ℝ := lam * (3 * (x ^ 2 + B + c ^ 2))
  have hB_nn : 0 ≤ B := (sq_nonneg (W 0 ω)).trans (hB 0 (bot_le : (0 : ℝ≥0) ≤ _))
  have hstep_le : ∀ n, ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ‖runStepIntegrand α lam Y τ T n ω u‖ ≤ Cbound := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ u : ℝ ∂volume, u ≠ (T : ℝ))] with u hu hneT
    have hfl := (floorIdx_bounds (n := n) hT hu.1.le (lt_of_le_of_ne hu.2 hneT)).1
    dsimp only [runStepIntegrand]; split_ifs
    · have hexp : Real.exp (-α * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ 1 * lam * (3 * (x ^ 2 + B + c ^ 2)) := by gcongr; exact hM _ (gridTime_le_T hfl.le)
        _ = Cbound := by ring
    · rw [norm_zero]; positivity
  have hstep_meas : ∀ n, AEStronglyMeasurable (runStepIntegrand α lam Y τ T n ω)
      (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := fun n ↦ by
    have hm_fl := measurable_floorIdx T n
    have hset : MeasurableSet {u : ℝ | (gridTime T n (floorIdx T n u) : WithTop ℝ≥0) < τ ω} := by
      cases h : τ ω with
      | top => simp only [WithTop.coe_lt_top]; exact MeasurableSet.univ
      | coe r =>
        simp only [WithTop.coe_lt_coe]
        exact ((measurable_from_nat (f := gridTime T n)).comp hm_fl) measurableSet_Iio
    exact (Measurable.ite hset
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul_const lam)
        |>.mul (((measurable_from_nat (f := fun k ↦ Y (gridTime T n k) ω)).comp hm_fl).pow_const
          2)) measurable_const).aestronglyMeasurable
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ Cbound)
    hstep_meas (integrableOn_const (by simp)) hstep_le (tendsto_runStepIntegrand_ae hT hcont)
  have hlim_eq : ∫ u in Ioc (0 : ℝ) (T : ℝ),
      (if u ≤ (cappedTime τ T ω : ℝ) then
        Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2 else 0) =
      ∫ u in Ioc (0 : ℝ) (cappedTime τ T ω : ℝ),
        Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2 := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]; congr 1
    ext u
    have hsub : Ioc (0 : ℝ) (cappedTime τ T ω : ℝ) ⊆ Ioc (0 : ℝ) (T : ℝ) :=
      fun _ hz ↦ ⟨hz.1, hz.2.trans (by exact_mod_cast cappedTime_le_T τ T ω)⟩
    by_cases h1 : u ∈ Ioc (0 : ℝ) (T : ℝ)
    · by_cases h2 : u ≤ (cappedTime τ T ω : ℝ)
      · simp [h1, h2, mem_Ioc.mpr ⟨h1.1, h2⟩]
      · simp [h1, h2, show u ∉ Ioc (0 : ℝ) (cappedTime τ T ω : ℝ) from fun hu ↦ h2 hu.2]
    · simp [h1, show u ∉ Ioc (0 : ℝ) (cappedTime τ T ω : ℝ) from fun hu ↦ h1 (hsub hu)]
  have hY_meas_u : Measurable (fun u : ℝ ↦ Y u.toNNReal ω) :=
    ((measurable_const.add (hcont.comp continuous_real_toNNReal).measurable).add
      (show Monotone (fun u : ℝ ↦ ξPos ω u.toNNReal) from fun _ _ h ↦
        (ξPos ω).mono (Real.toNNReal_le_toNNReal h)).measurable).sub
      (show Monotone (fun u : ℝ ↦ ξNeg ω u.toNNReal) from fun _ _ h ↦
        (ξNeg ω).mono (Real.toNNReal_le_toNNReal h)).measurable
  have hint_cap : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2)
      (Ioc (0 : ℝ) (cappedTime τ T ω : ℝ)) volume := by
    refine (integrableOn_const (C := Cbound) (by simp)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul_const lam)
        |>.mul (hY_meas_u.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_nn : u.toNNReal ≤ (T : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1.le, NNReal.coe_natCast]
      exact hu.2.trans (by exact_mod_cast cappedTime_le_T τ T ω)
    have hexp : Real.exp (-α * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * lam * (3 * (x ^ 2 + B + c ^ 2)) := by gcongr; exact hM _ hu_nn
      _ = Cbound := by ring
  have henn : ENNReal.ofReal (∫ u in Ioc (0 : ℝ) (cappedTime τ T ω : ℝ),
      Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2) =
      runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω := by
    rw [runningQuadraticCostENNReal_coe,
      ofReal_integral_eq_lintegral_ofReal hint_cap (ae_of_all _ fun _ ↦ by positivity)]
  have htoReal : (runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω).toReal =
      ∫ u in Ioc (0 : ℝ) (cappedTime τ T ω : ℝ), Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2 := by
    rw [← henn, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)]
  refine ⟨by simp_rw [runSum_eq_setIntegral α lam Y τ hT]; rwa [htoReal, ← hlim_eq],
    by rw [htoReal, henn], fun n ↦ ?_⟩
  rw [runSum_eq_setIntegral α lam Y τ hT]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
    (integrableOn_const (C := Cbound) (by simp)) (hstep_le n)).trans_eq
    (by simp [Real.volume_real_Ioc_of_le (Nat.cast_nonneg T)])

end DyadicGrid

/-! ### Unified Verification Core and Main Theorems -/

section Verification

private def fuelSum {Ω : Type*} (α : ℝ) (f : Ω → StieltjesFunction ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) : ℝ :=
  f ω 0 + ∑ k ∈ Finset.range (2 ^ n), if (gridTime T n k : WithTop ℝ≥0) < τ ω then
    Real.exp (-α * (gridTime T n (k + 1) : ℝ)) *
      (f ω (gridTime T n (k + 1)) - f ω (gridTime T n k)) else 0

private lemma fuelSum_nonneg {Ω : Type*} (α : ℝ) {f : Ω → StieltjesFunction ℝ≥0}
    (hf0 : ∀ ω, 0 ≤ f ω 0) (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) : 0 ≤ fuelSum α f τ T n ω :=
  add_nonneg (hf0 ω) <| Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((f ω).mono (gridTime_mono T n
        (Nat.le_succ k))))
    · exact le_rfl

private lemma runSum_nonneg {Ω : Type*} {α lam : ℝ} (hlam : 0 ≤ lam) {Y : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (T n : ℕ) (ω : Ω) : 0 ≤ runSum α lam Y τ T n ω :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr
        (gridTime_mono T n (Nat.le_succ k))) fun _ _ ↦ (Real.exp_pos _).le) hlam) (sq_nonneg _)
    · exact le_rfl

private lemma ofReal_fuelSum_le {Ω : Type*} {α : ℝ} (hα : 0 ≤ α)
    {f : Ω → StieltjesFunction ℝ≥0} (hf0 : ∀ ω, 0 ≤ f ω 0)
    (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    ENNReal.ofReal (fuelSum α f τ T n ω) ≤ stieltjesDiscountedCostENNReal α (f ω) (τ ω) +
      ENNReal.ofReal (f ω (gridTime T n (gridIdx τ T n ω)) - f ω (cappedTime τ T ω)) := by
  have hrew : fuelSum α f τ T n ω = f ω 0 + ∑ k ∈ Finset.range (gridIdx τ T n ω),
      Real.exp (-α * (gridTime T n (k + 1) : ℝ)) *
        (f ω (gridTime T n (k + 1)) - f ω (gridTime T n k)) := by
    dsimp only [fuelSum]; congr 1; exact sum_gridAlive_eq τ T n ω _
  rw [hrew]
  exact (ofReal_sum_le_stieltjesDiscountedCostENNReal hα (hf0 ω) (gridTime_mono T n)
    (gridTime_zero T n) le_rfl).trans ((stieltjesDiscountedCostENNReal_le_add_diff hα (f ω)
      (cappedTime_le_gridTime_gridIdx τ T n ω)).trans
      (add_le_add (stieltjesDiscountedCostENNReal_mono α (f ω) (cappedTime_coe_le_tau τ T ω))
        le_rfl))

private lemma sum_setIntegral_gridAlive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (T n : ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      if (gridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) P ∧
    ∑ k ∈ Finset.range (2 ^ n), ∫ ω in gridAlive τ T n k, f k ω ∂P =
      ∫ ω, ∑ k ∈ Finset.range (2 ^ n),
        (if (gridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) ∂P := by
  have hAk : ∀ k, MeasurableSet (gridAlive τ T n k) := fun k ↦
    ℱ.le _ _ (measurableSet_gridAlive hτ T n k)
  have hind : ∀ k, (fun ω ↦ if (gridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) =
      (gridAlive τ T n k).indicator (f k) := fun k ↦ by
    ext ω; by_cases h : (gridTime T n k : WithTop ℝ≥0) < τ ω
    · rw [ite_eq_left h, Set.indicator_of_mem h]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  have hint : ∀ k,
      Integrable (fun ω ↦ if (gridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) P :=
    fun k ↦ by rw [hind k]; exact (hf k).indicator (hAk k)
  refine ⟨integrable_finsetSum _ fun k _ ↦ hint k, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hind k, integral_indicator (hAk k)]

private lemma tendsto_integral_fuelDiff_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ}
    {f : Ω → StieltjesFunction ℝ≥0} (had : Adapted ℱ (fun t ω ↦ f ω t))
    (hf0 : ∀ ω, 0 ≤ f ω 0) (hle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f ω t ≤ c)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℕ) :
    let d : ℕ → Ω → ℝ := fun n ω ↦ f ω (gridTime T n (gridIdx τ T n ω)) - f ω (cappedTime τ T ω)
    (∀ n, Integrable (d n) P) ∧ Tendsto (fun n ↦ ∫ ω, d n ω ∂P) atTop (𝓝 0) := by
  intro d
  have hmN : ∀ n, Measurable (fun ω ↦ f ω (gridTime T n (gridIdx τ T n ω))) := fun n ↦
    measurable_eval_gridIdx hτ T n (F := fun k ω ↦ f ω (gridTime T n k))
      fun k _ ↦ (had _).mono (ℱ.le _) le_rfl
  have hlim : ∀ ω, Tendsto (fun n ↦ f ω (gridTime T n (gridIdx τ T n ω))) atTop
      (𝓝 (f ω (cappedTime τ T ω))) := fun ω ↦
    ((f ω).right_continuous _).tendsto.comp (tendsto_gridTime_gridIdx τ T ω)
  have hmCap := measurable_of_tendsto_metrizable hmN (tendsto_pi_nhds.mpr hlim)
  have hbd : ∀ n, ∀ᵐ ω ∂P, ‖d n ω‖ ≤ c := fun n ↦ hle.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      ((f ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω)))]
    linarith [hω (gridTime T n (gridIdx τ T n ω)),
      (hf0 ω).trans ((f ω).mono (bot_le : (0 : ℝ≥0) ≤ cappedTime τ T ω))]
  have hint : ∀ n, Integrable (d n) P := fun n ↦
    (integrable_const c).mono' ((hmN n).sub hmCap).aestronglyMeasurable (hbd n)
  refine ⟨hint, ?_⟩
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ c)
    (fun n ↦ (hint n).aestronglyMeasurable) (integrable_const c) hbd (ae_of_all _ fun ω ↦ by
      simpa [d, sub_self] using (hlim ω).sub (tendsto_const_nhds (x := f ω (cappedTime τ T ω))))

private lemma tendsto_integral_abs_diff_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {g D : Ω → ℝ} (hD : Integrable D P)
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : AEStronglyMeasurable g P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hbd : ∀ n, ∀ᵐ ω ∂P, |f n ω - g ω| ≤ D ω) :
    (∀ n, Integrable (fun ω ↦ |f n ω - g ω|) P) ∧
      Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hbn : ∀ n, ∀ᵐ ω ∂P, ‖|f n ω - g ω|‖ ≤ D ω :=
    fun n ↦ (hbd n).mono fun _ h ↦ by simpa only [Real.norm_eq_abs, abs_abs] using h
  have hint := fun n ↦ hD.mono' ((hf n).sub hg).norm (hbn n)
  refine ⟨hint, ?_⟩
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  exact tendsto_integral_of_dominated_convergence D (fun n ↦ (hint n).aestronglyMeasurable) hD hbn
    (hlim.mono fun ω hω ↦ by simpa [sub_self] using (hω.sub (tendsto_const_nhds (x := g ω))).abs)

section Core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {α lam delta x c : ℝ} {I : Set ℝ} {Qtilde : ℝ → ℝ → ℝ}
  {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}

private def gridStopTerm (α delta : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-α * (gridTime T n (gridIdx τ T n ω) : ℝ)) * delta *
    Y (gridTime T n (gridIdx τ T n ω)) ω ^ 2

private def capStopTerm (α delta : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-α * (cappedTime τ T ω : ℝ)) * delta * Y (cappedTime τ T ω) ω ^ 2

private def tailStopTerm (α delta : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T : ℕ) (ω : Ω) : ℝ :=
  if ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω then
    Real.exp (-α * (T : ℝ)) * delta * Y (T : ℝ≥0) ω ^ 2 else 0

private def runCapVal (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T : ℕ) (ω : Ω) : ℝ :=
  (runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω).toReal

private def remTerm (α lam delta : ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) : ℝ :=
  |gridStopTerm α delta Y τ T n ω - capStopTerm α delta Y τ T ω| + tailStopTerm α delta Y τ T ω +
    (ξPos ω (gridTime T n (gridIdx τ T n ω)) - ξPos ω (cappedTime τ T ω)) +
    (ξNeg ω (gridTime T n (gridIdx τ T n ω)) - ξNeg ω (cappedTime τ T ω)) +
    |runSum α lam Y τ T n ω - runCapVal α lam Y τ T ω|

private lemma oneStep_telescoping_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hc0 : 0 ≤ c)
    (hI : MeasurableSet I) (hI_sub : Set.Icc 0 c ⊆ I)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u) (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2)
    (hQ_ctrl : ∀ y u dPos dNeg, 0 ≤ u → u ≤ c → 0 ≤ dPos → 0 ≤ dNeg → dPos + dNeg ≤ u →
      Qtilde y u ≤ Qtilde (y + dPos - dNeg) (u - (dPos + dNeg)) + (dPos + dNeg))
    (hQ_heat : ∀ u ∈ I, ∀ h ≥ 0, ∀ y,
      -lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) ≤
        Real.exp (-α * h) * gaussianHeatSemigroup h (Qtilde · u) y - Qtilde y u)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) (T n : ℕ) :
    let Y := controlledPosition x W ξPos ξNeg
    Integrable (gridStopTerm α delta Y τ T n) P ∧ Integrable (fuelSum α ξPos τ T n) P ∧
      Integrable (fuelSum α ξNeg τ T n) P ∧ Integrable (runSum α lam Y τ T n) P ∧
    Qtilde x c ≤ (∫ ω, gridStopTerm α delta Y τ T n ω ∂P) + (∫ ω, fuelSum α ξPos τ T n ω ∂P) +
      (∫ ω, fuelSum α ξNeg τ T n ω ∂P) + (∫ ω, runSum α lam Y τ T n ω ∂P) +
      lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure; intro Y
  have hY_sq := fun t ↦ integrable_controlledPosition_sq (x := x) hW hξ t
  have hξP := integrable_control_coord hξ.adaptedPos hξ.nonneg_pos hξ.ae_le_fuel_pos
  have hξN := integrable_control_coord hξ.adaptedNeg hξ.nonneg_neg hξ.ae_le_fuel_neg
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (gridTime T n k : ℝ)) *
    sliceExtendZero I Qtilde (Y (gridTime T n k) ω, remainingFuel c ξPos ξNeg (gridTime T n k) ω)
  have hZ_int := fun k ↦ integrable_discounted_sliceExtendZero (x := x) hW hα hdelta hI hQ_cont
    hQ_nn hQ_obs hξ (gridTime T n k)
  have hinit : Qtilde x c ≤ (∫ ω, Z 0 ω ∂P) + (∫ ω, ξPos ω 0 ∂P) + (∫ ω, ξNeg ω 0 ∂P) := by
    have hpt : ∀ᵐ ω ∂P, Qtilde x c ≤ Z 0 ω + ξPos ω 0 + ξNeg ω 0 := by
      filter_upwards [hW.eval_zero_ae_eq_zero, hξ.fuel_bound] with ω hW0 hω
      have hctrl := hQ_ctrl x c (ξPos ω 0) (ξNeg ω 0) hc0 le_rfl
        (hξ.nonneg_pos ω 0) (hξ.nonneg_neg ω 0) (hω 0)
      have hc0_mem : remainingFuel c ξPos ξNeg 0 ω ∈ I := hI_sub ⟨sub_nonneg.mpr (hω 0), by
        simp only [remainingFuel_def]; linarith [hξ.nonneg_pos ω 0, hξ.nonneg_neg ω 0]⟩
      have hZ0 : Z 0 ω = Qtilde (x + ξPos ω 0 - ξNeg ω 0) (remainingFuel c ξPos ξNeg 0 ω) := by
        simp only [Z, gridTime_zero, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul,
          sliceExtendZero_of_mem hc0_mem, Y, controlledPosition_def, hW0, add_zero]
      rw [hZ0]; simp only [remainingFuel_def] at *; linarith
    have h12 : Integrable (fun ω ↦ Z 0 ω + ξPos ω 0) P := (hZ_int 0).add (hξP 0)
    have hint := integral_mono_ae (integrable_const (Qtilde x c)) (h12.add (hξN 0)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const, probReal_univ, one_smul, integral_add h12 (hξN 0),
      integral_add (hZ_int 0) (hξP 0)] at hint; exact hint
  have hstep_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (2 ^ n)) ↦ by
    have hs := finiteFuel_oneStep_le (x := x) hW hα hlam hdelta hI hI_sub hQ_cont hQ_nn hQ_obs
      hQ_ctrl hQ_heat hξ (gridTime_mono T n (Nat.le_succ k)) (measurableSet_gridAlive hτ T n k)
    rwa [gridTime_sub_succ] at hs
  obtain ⟨hZd_int, hZd_eq⟩ := sum_setIntegral_gridAlive hτ T n
    (f := fun k ω ↦ Z k ω - Z (k + 1) ω) (fun k ↦ (hZ_int k).sub (hZ_int (k + 1)))
  obtain ⟨hp_int, hp_eq⟩ := sum_setIntegral_gridAlive hτ T n
    (f := fun k ω ↦ Real.exp (-α * (gridTime T n (k + 1) : ℝ)) *
      (ξPos ω (gridTime T n (k + 1)) - ξPos ω (gridTime T n k)))
    (fun k ↦ ((hξP _).sub (hξP _)).const_mul _)
  obtain ⟨hn_int, hn_eq⟩ := sum_setIntegral_gridAlive hτ T n
    (f := fun k ω ↦ Real.exp (-α * (gridTime T n (k + 1) : ℝ)) *
      (ξNeg ω (gridTime T n (k + 1)) - ξNeg ω (gridTime T n k)))
    (fun k ↦ ((hξN _).sub (hξN _)).const_mul _)
  obtain ⟨hr_int, hr_eq⟩ := sum_setIntegral_gridAlive hτ T n
    (f := fun k ω ↦ (∫ u in (gridTime T n k : ℝ)..(gridTime T n (k + 1) : ℝ),
      Real.exp (-α * u)) * lam * Y (gridTime T n k) ω ^ 2)
    (fun k ↦ ((hY_sq (gridTime T n k)).const_mul
      ((∫ u in (gridTime T n k : ℝ)..(gridTime T n (k + 1) : ℝ), Real.exp (-α * u)) * lam)).congr
        (ae_of_all _ fun _ ↦ by ring))
  have hZ_eq_fun : (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      if (gridTime T n k : WithTop ℝ≥0) < τ ω then Z k ω - Z (k + 1) ω else 0) =
      fun ω ↦ Z 0 ω - Z (gridIdx τ T n ω) ω := by
    ext ω; rw [sum_gridAlive_eq]; simpa using Finset.sum_range_sub' (Z · ω) (gridIdx τ T n ω)
  have hZ_tau_int : Integrable (fun ω ↦ Z (gridIdx τ T n ω) ω) P := by
    rw [hZ_eq_fun] at hZd_int
    exact ((hZ_int 0).sub hZd_int).congr (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.sub_apply, Z, Y]; ring)
  have hterm_int : Integrable (gridStopTerm α delta Y τ T n) P := by
    refine (integrable_finsetSum (Finset.range (2 ^ n + 1)) fun k _ ↦
      (hY_sq (gridTime T n k)).const_mul delta).mono'
      (measurable_eval_gridIdx hτ T n
        (F := fun k ω ↦ Real.exp (-α * (gridTime T n k : ℝ)) * delta * Y (gridTime T n k) ω ^ 2)
        fun k _ ↦ measurable_const.mul
          (((adapted_controlledPosition hW.adapted hξ _).mono (ℱ.le _) le_rfl).pow_const 2)
      ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have he : Real.exp (-α * (gridTime T n (gridIdx τ T n ω) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (gridTime T n (gridIdx τ T n ω))])
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [gridStopTerm]; positivity)]
    exact (show gridStopTerm α delta Y τ T n ω ≤
        delta * Y (gridTime T n (gridIdx τ T n ω)) ω ^ 2 by
      dsimp only [gridStopTerm]; nlinarith [mul_nonneg hdelta (sq_nonneg
        (Y (gridTime T n (gridIdx τ T n ω)) ω))]).trans
      (Finset.single_le_sum (f := fun k ↦ delta * Y (gridTime T n k) ω ^ 2)
        (fun k _ ↦ mul_nonneg hdelta (sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (gridIdx_spec τ T n ω).1)))
  refine ⟨hterm_int, (hξP 0).add hp_int, (hξN 0).add hn_int, hr_int, ?_⟩
  have hZ_le_term : ∫ ω, Z (gridIdx τ T n ω) ω ∂P ≤ ∫ ω, gridStopTerm α delta Y τ T n ω ∂P :=
    integral_mono hZ_tau_int hterm_int fun ω ↦ by
      dsimp only [Z, gridStopTerm]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (sliceExtendZero_bounds hdelta hQ_nn hQ_obs _).2 (Real.exp_pos _).le
  have herr_sum : ∑ _k ∈ Finset.range (2 ^ n), lam * ((T : ℝ) / (2 ^ n : ℝ)) ^ 2 =
      lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h2]
  simp only [Finset.sum_add_distrib] at hstep_sum
  rw [hZd_eq, hZ_eq_fun, integral_sub (hZ_int 0) hZ_tau_int, hp_eq, hn_eq, hr_eq, herr_sum]
    at hstep_sum
  have hfp_sum := integral_add (hξP 0) hp_int; have hfn_sum := integral_add (hξN 0) hn_int
  change ∫ ω, fuelSum α ξPos τ T n ω ∂P = _ at hfp_sum
  change ∫ ω, fuelSum α ξNeg τ T n ω ∂P = _ at hfn_sum
  change _ ≤ _ + _ + (∫ ω, runSum α lam Y τ T n ω ∂P) + _ at hstep_sum
  linarith

private lemma tail_integrable_and_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hdelta : 0 ≤ delta) (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg)
    (hτ : IsStoppingTime ℱ τ) (T : ℕ) :
    let Y := controlledPosition x W ξPos ξNeg
    Integrable (tailStopTerm α delta Y τ T) P ∧ ∫ ω, tailStopTerm α delta Y τ T ω ∂P ≤
      Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure; intro Y
  have hset : MeasurableSet {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
    rw [show {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)}ᶜ by
      ext; simp [not_le]]
    exact (ℱ.le (T : ℝ≥0) _ (hτ.measurableSet_le (T : ℝ≥0))).compl
  have htail_int : Integrable (tailStopTerm α delta Y τ T) P := by
    rw [show tailStopTerm α delta Y τ T = {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω}.indicator
        (fun ω ↦ Real.exp (-α * (T : ℝ)) * delta * Y (T : ℝ≥0) ω ^ 2) by
      ext ω; simp [tailStopTerm, Set.indicator]]
    exact (((integrable_controlledPosition_sq (x := x) hW hξ (T : ℝ≥0)).const_mul
      (Real.exp (-α * (T : ℝ)) * delta)).congr (ae_of_all _ fun _ ↦ by ring)).indicator hset
  obtain ⟨hWT_int, hWT_val⟩ := integrable_sq_of_hasLaw_gaussian (hW.hasLaw_eval (T : ℝ≥0))
  have h1 : Integrable (fun ω ↦ x ^ 2 + W (T : ℝ≥0) ω ^ 2) P := (integrable_const _).add hWT_int
  have h2 : Integrable (fun ω ↦ x ^ 2 + W (T : ℝ≥0) ω ^ 2 + c ^ 2) P := h1.add (integrable_const _)
  refine ⟨htail_int, (integral_mono_ae htail_int ((h2.const_mul 3).const_mul _)
    (hξ.ae_abs_sub_le_fuel.mono fun ω hfuel ↦ by
      dsimp only [tailStopTerm]; split_ifs
      · exact mul_le_mul_of_nonneg_left (controlledPosition_sq_le (hfuel (T : ℝ≥0))) (by positivity)
      · positivity)).trans_eq ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_add h1 (integrable_const (c ^ 2)),
    integral_add (integrable_const (x ^ 2)) hWT_int, integral_const, integral_const, probReal_univ,
    one_smul, one_smul, hWT_val, NNReal.coe_natCast]

private lemma integral_add₄ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) : ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + (∫ ω, f₄ ω ∂P) := by
  simpa only [Pi.add_apply] using (integral_add ((h₁.add h₂).add h₃) h₄).trans <| congrArg (· + _)
    ((integral_add (h₁.add h₂) h₃).trans <| congrArg (· + _) (integral_add h₁ h₂))

private lemma integral_add₅ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + (∫ ω, f₄ ω ∂P) + (∫ ω, f₅ ω ∂P) := by
  simpa only [Pi.add_apply] using (integral_add (((h₁.add h₂).add h₃).add h₄) h₅).trans <|
    congrArg (· + _) (integral_add₄ h₁ h₂ h₃ h₄)

private lemma finite_horizon_step_pt (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω)
    (hrun_enn : ENNReal.ofReal (runCapVal α lam (controlledPosition x W ξPos ξNeg) τ T ω) =
      runningQuadraticCostENNReal α lam (controlledPosition x W ξPos ξNeg)
        (cappedTime τ T ω : WithTop ℝ≥0) ω) :
    let Y := controlledPosition x W ξPos ξNeg
    ENNReal.ofReal (gridStopTerm α delta Y τ T n ω + fuelSum α ξPos τ T n ω +
        fuelSum α ξNeg τ T n ω + runSum α lam Y τ T n ω) ≤
      finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω +
        ENNReal.ofReal (remTerm α lam delta Y ξPos ξNeg τ T n ω) := by
  intro Y
  set tN := gridStopTerm α delta Y τ T n ω; set tC := capStopTerm α delta Y τ T ω
  set tT := tailStopTerm α delta Y τ T ω; set rS := runSum α lam Y τ T n ω
  set rC := runCapVal α lam Y τ T ω
  let termStop := if τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0) then tC else 0
  have hcap_eq : tC = termStop + tT := by
    by_cases h : τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)
    · simp only [termStop, tT, tailStopTerm, ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · have hgt : ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
      have hcap : cappedTime τ T ω = (T : ℝ≥0) := by
        cases hτw : τ ω with
        | top => simp [cappedTime, hτw]
        | coe r =>
          rw [hτw, WithTop.coe_lt_coe] at hgt; simp [cappedTime, hτw, min_eq_right hgt.le]
      simp only [termStop, tT, tC, tailStopTerm, ite_eq_right h, ite_eq_left hgt, zero_add,
        capStopTerm, hcap, NNReal.coe_natCast]
  have hts_nn : 0 ≤ termStop := by dsimp only [termStop, tC, capStopTerm]; split_ifs <;> positivity
  have htt_nn : 0 ≤ tT := by dsimp only [tT, tailStopTerm]; split_ifs <;> positivity
  have htermStop_le :
      ENNReal.ofReal termStop ≤ terminalQuadraticCostENNReal α delta Y (τ ω) ω := by
    by_cases hle : τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)
    · cases hτw : τ ω with
      | top => rw [hτw] at hle; exact absurd hle (WithTop.coe_lt_top _).not_ge
      | coe r =>
        rw [hτw, WithTop.coe_le_coe] at hle
        simp only [termStop, hτw, WithTop.coe_le_coe, hle, ↓reduceIte, tC, capStopTerm, cappedTime,
          min_eq_left hle, terminalQuadraticCostENNReal_coe, le_rfl]
    · simp only [termStop, ite_eq_right hle, ENNReal.ofReal_zero, zero_le]
  have hterm_le : ENNReal.ofReal tN ≤ terminalQuadraticCostENNReal α delta Y (τ ω) ω +
      ENNReal.ofReal |tN - tC| + ENNReal.ofReal tT := by
    refine (ENNReal.ofReal_le_ofReal (q := termStop + tT + |tN - tC|)
      (by rw [← hcap_eq]; linarith [le_abs_self (tN - tC)])).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg hts_nn htt_nn) (abs_nonneg _),
      ENNReal.ofReal_add hts_nn htt_nn]
    exact (add_le_add (add_le_add htermStop_le le_rfl) le_rfl).trans_eq (by ac_rfl)
  have hrun_le : ENNReal.ofReal rS ≤
      runningQuadraticCostENNReal α lam Y (τ ω) ω + ENNReal.ofReal |rS - rC| := by
    refine (ENNReal.ofReal_le_ofReal (q := rC + |rS - rC|)
      (by linarith [le_abs_self (rS - rC)])).trans ?_
    rw [ENNReal.ofReal_add (show 0 ≤ rC from ENNReal.toReal_nonneg) (abs_nonneg _), hrun_enn]
    exact add_le_add (runningQuadraticCostENNReal_mono_horizon α lam Y ω
      (cappedTime_coe_le_tau τ T ω)) le_rfl
  have hdp := sub_nonneg.mpr ((ξPos ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))
  have hdn := sub_nonneg.mpr ((ξNeg ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))
  have hrun_nn : 0 ≤ rS := runSum_nonneg (α := α) (Y := Y) (τ := τ) hlam T n ω
  have hp0 := fuelSum_nonneg α hξ.nonneg_zeroPos τ T n ω
  have hn0 := fuelSum_nonneg α hξ.nonneg_zeroNeg τ T n ω
  have ht0 : 0 ≤ tN := by dsimp only [tN, gridStopTerm]; positivity
  dsimp only [remTerm]; change ENNReal.ofReal (tN + _ + _ + rS) ≤ _ + ENNReal.ofReal
    (|tN - tC| + tT + _ + _ + |rS - rC|)
  rw [ENNReal.ofReal_add (by linarith) hrun_nn, ENNReal.ofReal_add (by linarith) hn0,
    ENNReal.ofReal_add ht0 hp0,
    ENNReal.ofReal_add (by linarith [abs_nonneg (tN - tC)]) (abs_nonneg _),
    ENNReal.ofReal_add (by linarith [abs_nonneg (tN - tC)]) hdn,
    ENNReal.ofReal_add (by linarith [abs_nonneg (tN - tC)]) hdp,
    ENNReal.ofReal_add (abs_nonneg _) htt_nn]
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add hterm_le
        (ofReal_fuelSum_le hα hξ.nonneg_zeroPos τ T n ω))
        (ofReal_fuelSum_le hα hξ.nonneg_zeroNeg τ T n ω)) hrun_le
    _ = _ := by rw [finiteFuelPathCostENNReal_def]; ac_rfl

private lemma finite_horizon_remainder_tendsto (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (hdelta : 0 ≤ delta) (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ)
    {T : ℕ} (hT : 0 < T)
    (hterm_int : ∀ n, Integrable (gridStopTerm α delta (controlledPosition x W ξPos ξNeg) τ T n) P)
    (hrun_int : ∀ n, Integrable (runSum α lam (controlledPosition x W ξPos ξNeg) τ T n) P) :
    let Y := controlledPosition x W ξPos ξNeg
    (∀ᵐ ω ∂P, ENNReal.ofReal (runCapVal α lam Y τ T ω) =
      runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω) ∧
    (∀ n, Integrable (remTerm α lam delta Y ξPos ξNeg τ T n) P) ∧
    Tendsto (fun n ↦ ∫ ω, remTerm α lam delta Y ξPos ξNeg τ T n ω ∂P) atTop
      (𝓝 (∫ ω, tailStopTerm α delta Y τ T ω ∂P)) ∧
    ∫ ω, tailStopTerm α delta Y τ T ω ∂P ≤
      Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure; intro Y
  obtain ⟨hsup_int, hsup_ae⟩ := integrable_brownianRunningSupSq hW (T : ℝ≥0) hcont
  let Mdom : Ω → ℝ := fun ω ↦ 3 * (x ^ 2 + brownianRunningSupSq W (T : ℝ≥0) ω + c ^ 2)
  have hMdom_int : Integrable Mdom P :=
    (((integrable_const (x ^ 2)).add hsup_int).add (integrable_const (c ^ 2))).const_mul 3
  have hM_bd : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), Y t ω ^ 2 ≤ Mdom ω := by
    filter_upwards [hsup_ae, hξ.ae_abs_sub_le_fuel] with ω hB hfuel t ht
    exact (controlledPosition_sq_le (hfuel t)).trans (by dsimp only [Mdom]; linarith [hB t ht])
  have hlim_term : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ gridStopTerm α delta Y τ T n ω) atTop (𝓝 (capStopTerm α delta Y τ T ω)) := by
    filter_upwards [hcont] with ω hcontω
    have ht := (tendsto_gridTime_gridIdx τ T ω).mono_right nhdsWithin_le_nhds
    have hY_t : Tendsto (fun n ↦ Y (gridTime T n (gridIdx τ T n ω)) ω) atTop
        (𝓝 (Y (cappedTime τ T ω) ω)) :=
      ((tendsto_const_nhds.add (hcontω.continuousAt.tendsto.comp ht)).add
        ((ξPos ω).right_continuous _ |>.tendsto.comp (tendsto_gridTime_gridIdx τ T ω))).sub
        ((ξNeg ω).right_continuous _ |>.tendsto.comp (tendsto_gridTime_gridIdx τ T ω))
    exact (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
      |>.continuousAt.tendsto.comp ht).mul_const delta).mul (hY_t.pow 2)
  have hrun_conv : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ runSum α lam Y τ T n ω) atTop (𝓝 (runCapVal α lam Y τ T ω)) ∧
      ENNReal.ofReal (runCapVal α lam Y τ T ω) =
        runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω ∧
      ∀ n, |runSum α lam Y τ T n ω| ≤ (T : ℝ) * (lam * Mdom ω) := by
    filter_upwards [hcont, hξ.fuel_bound, hsup_ae] with ω hcontω hfuel hB
    exact tendsto_runSum_pathwise hα hlam hT hcontω
      (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hfuel hB
  obtain ⟨hdiffTerm_int, htend_diffTerm⟩ := tendsto_integral_abs_diff_zero
    (f := fun n ↦ gridStopTerm α delta Y τ T n) (g := capStopTerm α delta Y τ T)
    (hMdom_int.const_mul (2 * delta)) (fun n ↦ (hterm_int n).aestronglyMeasurable)
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hterm_int n).aestronglyMeasurable)
      hlim_term) hlim_term fun n ↦ by
      filter_upwards [hM_bd] with ω hM
      have hle_t : ∀ t ≤ (T : ℝ≥0), Real.exp (-α * (t : ℝ)) * delta * Y t ω ^ 2 ≤
          delta * Mdom ω := fun t ht ↦ by
        have he : Real.exp (-α * (t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t])
        calc _ ≤ 1 * delta * Mdom ω := by gcongr; exact hM t ht
          _ = delta * Mdom ω := by ring
      exact (abs_sub _ _).trans (by
        dsimp only [gridStopTerm, capStopTerm]
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        linarith [hle_t _ (gridTime_le_T (gridIdx_spec τ T n ω).1),
          hle_t _ (cappedTime_le_T τ T ω)])
  obtain ⟨hdiffPos_int, htend_diffPos⟩ := tendsto_integral_fuelDiff_zero hξ.adaptedPos
    hξ.nonneg_zeroPos hξ.ae_le_fuel_pos hτ T
  obtain ⟨hdiffNeg_int, htend_diffNeg⟩ := tendsto_integral_fuelDiff_zero hξ.adaptedNeg
    hξ.nonneg_zeroNeg hξ.ae_le_fuel_neg hτ T
  obtain ⟨hdiffRun_int, htend_diffRun⟩ := tendsto_integral_abs_diff_zero
    (f := fun n ↦ runSum α lam Y τ T n) (g := runCapVal α lam Y τ T)
    (hMdom_int.const_mul (2 * (T : ℝ) * lam)) (fun n ↦ (hrun_int n).aestronglyMeasurable)
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hrun_int n).aestronglyMeasurable)
      (hrun_conv.mono fun _ h ↦ h.1)) (hrun_conv.mono fun _ h ↦ h.1) fun n ↦ by
      filter_upwards [hrun_conv] with ω ⟨htend, _, hbd⟩
      exact (abs_sub _ _).trans (by
        linarith [hbd n, le_of_tendsto htend.abs (Eventually.of_forall hbd)])
  obtain ⟨htail_int, htail_bound⟩ := tail_integrable_and_bound (x := x) hW hdelta hξ hτ T
  refine ⟨hrun_conv.mono fun _ h ↦ h.2.1, fun n ↦
    ((((hdiffTerm_int n).add htail_int).add (hdiffPos_int n)).add (hdiffNeg_int n)).add
      (hdiffRun_int n), ?_, htail_bound⟩
  simp_rw [show ∀ n, ∫ ω, remTerm α lam delta Y ξPos ξNeg τ T n ω ∂P = _ from fun n ↦
    integral_add₅ (hdiffTerm_int n) htail_int (hdiffPos_int n) (hdiffNeg_int n) (hdiffRun_int n)]
  simpa using (((htend_diffTerm.add tendsto_const_nhds).add htend_diffPos).add
    htend_diffNeg).add htend_diffRun

private lemma verification_core_ennreal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hc0 : 0 ≤ c)
    (hI : MeasurableSet I) (hI_sub : Set.Icc 0 c ⊆ I)
    (hQ_cont : ContinuousOn (Function.uncurry Qtilde) (Set.univ ×ˢ I))
    (hQ_nn : ∀ u ∈ I, ∀ y, 0 ≤ Qtilde y u) (hQ_obs : ∀ u ∈ I, ∀ y, Qtilde y u ≤ delta * y ^ 2)
    (hQ_ctrl : ∀ y u dPos dNeg, 0 ≤ u → u ≤ c → 0 ≤ dPos → 0 ≤ dNeg → dPos + dNeg ≤ u →
      Qtilde y u ≤ Qtilde (y + dPos - dNeg) (u - (dPos + dNeg)) + (dPos + dNeg))
    (hQ_heat : ∀ u ∈ I, ∀ h ≥ 0, ∀ y,
      -lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) ≤
        Real.exp (-α * h) * gaussianHeatSemigroup h (Qtilde · u) y - Qtilde y u)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) :
    ENNReal.ofReal (Qtilde x c) ≤ expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ := by
  let Y := controlledPosition x W ξPos ξNeg
  have hfin : ∀ {T : ℕ}, 0 < T → ENNReal.ofReal (Qtilde x c) ≤
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ +
      ENNReal.ofReal (Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2))) := by
    intro T hT
    have hstep_data := fun n ↦ oneStep_telescoping_bound (x := x) hW hα.le hlam hdelta hc0 hI hI_sub
      hQ_cont hQ_nn hQ_obs hQ_ctrl hQ_heat hξ hτ T n
    obtain ⟨hrun_enn, hrem_int, htend_rem, htail_bound⟩ := finite_horizon_remainder_tendsto (x := x)
      hW hcont hα.le hlam hdelta hξ hτ hT (fun n ↦ (hstep_data n).1)
      (fun n ↦ (hstep_data n).2.2.2.1)
    have hbound_n : ∀ n, ENNReal.ofReal (Qtilde x c) ≤
        expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ +
        ENNReal.ofReal (∫ ω, remTerm α lam delta Y ξPos ξNeg τ T n ω ∂P) +
        ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) := fun n ↦ by
      obtain ⟨ht_int, hfp_int, hfn_int, hrun_int, hineq⟩ := hstep_data n
      let tot : Ω → ℝ := fun ω ↦ gridStopTerm α delta Y τ T n ω + fuelSum α ξPos τ T n ω +
        fuelSum α ξNeg τ T n ω + runSum α lam Y τ T n ω
      have htot_int : Integrable tot P := ((ht_int.add hfp_int).add hfn_int).add hrun_int
      have htot_nn : ∀ ω, 0 ≤ tot ω := fun ω ↦ add_nonneg (add_nonneg (add_nonneg
        (by dsimp only [gridStopTerm]; positivity) (fuelSum_nonneg α hξ.nonneg_zeroPos τ T n ω))
        (fuelSum_nonneg α hξ.nonneg_zeroNeg τ T n ω)) (runSum_nonneg hlam T n ω)
      have hrem_nn : ∀ ω, 0 ≤ remTerm α lam delta Y ξPos ξNeg τ T n ω := fun ω ↦
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
          (by dsimp only [tailStopTerm]; split_ifs <;> positivity))
          (sub_nonneg.mpr ((ξPos ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))))
          (sub_nonneg.mpr ((ξNeg ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω)))) (abs_nonneg _)
      calc ENNReal.ofReal (Qtilde x c)
          ≤ ENNReal.ofReal ((∫ ω, tot ω ∂P) + lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) :=
            ENNReal.ofReal_le_ofReal (by
              rw [integral_add₄ ht_int hfp_int hfn_int hrun_int]; exact hineq)
        _ = (∫⁻ ω, ENNReal.ofReal (tot ω) ∂P) +
              ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) := by
            rw [ENNReal.ofReal_add (integral_nonneg htot_nn) (by positivity),
              ofReal_integral_eq_lintegral_ofReal htot_int (ae_of_all _ htot_nn)]
        _ ≤ (∫⁻ ω, (finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω +
              ENNReal.ofReal (remTerm α lam delta Y ξPos ξNeg τ T n ω)) ∂P) +
              ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) :=
            add_le_add (lintegral_mono_ae (hrun_enn.mono fun ω h ↦
              finite_horizon_step_pt hα.le hlam hdelta hξ τ T n ω h)) le_rfl
        _ = expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ +
              ENNReal.ofReal (∫ ω, remTerm α lam delta Y ξPos ξNeg τ T n ω ∂P) +
              ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) := by
            rw [lintegral_add_right' _ (hrem_int n).aemeasurable.ennreal_ofReal,
              expectedFiniteFuelCostENNReal_def,
              ofReal_integral_eq_lintegral_ofReal (hrem_int n) (ae_of_all _ hrem_nn)]
    have htend_err : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa using (tendsto_div_two_pow_zero ((T : ℝ) ^ 2)).const_mul lam)
    have htend_rhs := ((tendsto_const_nhds
      (x := expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ)).add
      ((ENNReal.continuous_ofReal.tendsto _).comp htend_rem)).add htend_err
    rw [add_zero] at htend_rhs
    exact (ge_of_tendsto htend_rhs (Eventually.of_forall hbound_n)).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail_bound))
  have hnat := tendsto_natCast_atTop_atTop.const_mul_atTop hα
  have h0e : Tendsto (fun T : ℕ ↦ Real.exp (-α * (T : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hnat)).congr fun T ↦ by
      simp only [Function.comp_apply, neg_mul]
  have h1e : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.exp (-α * (T : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_apply, pow_one] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hnat).const_mul α⁻¹).congr
        fun T ↦ by simp only [Function.comp_apply, pow_one]; field_simp [hα.ne']
  have htr : Tendsto (fun T : ℕ ↦
      Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2))) atTop (𝓝 0) := by
    have hsum := (h0e.const_mul (3 * delta * (x ^ 2 + c ^ 2))).add (h1e.const_mul (3 * delta))
    rw [mul_zero, mul_zero, add_zero] at hsum
    exact hsum.congr fun T ↦ by ring
  have htend := (tendsto_const_nhds
    (x := expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ)).add
    (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htr)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (eventually_gt_atTop 0 |>.mono fun _ hT ↦ hfin hT)

end Core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {α lam delta c₀ x c : ℝ} {Qtilde : ℝ → ℝ → ℝ} {Q₀ : ℝ → ℝ}
  {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}

/-- Unconditional two-sided singular verification lower bound on the extended expected cost for
any admissible finite-fuel control `(ξPos, ξNeg)` and arbitrary stopping time `τ` (including
`⊤`). -/
theorem twoSided_verification_le_expectedFiniteFuelCostENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) :
    ENNReal.ofReal (Qtilde x c) ≤
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ :=
  verification_core_ennreal hW hcont hα hlam hQ.delta_nonneg hc.1 measurableSet_Ico
    (fun _ hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hc.2⟩) hQ.cont hQ.nonneg hQ.obstacle
    (fun _ _ _ _ hu0 huc hdP hdN hsum ↦
      twoSided_control_step_le hQ ⟨hu0, lt_of_le_of_lt huc hc.2⟩ hdP hdN hsum)
    (fun _ hu _ hh y ↦ hQ.heatSemigroup_bound hu hh y) hξ hτ

/-- Two-sided verification lower bound on `finiteFuelValueENNReal`. -/
theorem twoSided_verification_le_finiteFuelValueENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde) :
    ENNReal.ofReal (Qtilde x c) ≤ finiteFuelValueENNReal ℱ P W α lam delta x c :=
  le_finiteFuelValueENNReal fun _ _ hξ _ hτ ↦
    twoSided_verification_le_expectedFiniteFuelCostENNReal hW hcont hα hlam hc hQ hξ hτ

/-- Two-sided verification lower bound on the real-valued `finiteFuelValue`. -/
theorem twoSided_verification_le_finiteFuelValue
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde) :
    Qtilde x c ≤ finiteFuelValue ℱ P W α lam delta x c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [finiteFuelValue_def, ← ENNReal.toReal_ofReal (hQ.nonneg c hc x)]
  exact ENNReal.toReal_mono
    ((finiteFuelValueENNReal_le_terminal hW.eval_zero_ae_eq_zero hc.1).trans_lt
      ENNReal.ofReal_lt_top).ne
    (twoSided_verification_le_finiteFuelValueENNReal hW hcont hα hlam hc hQ)

/-- Two-sided verification lower bound on `monotoneFiniteFuelValueENNReal`. -/
theorem twoSided_verification_le_monotoneFiniteFuelValueENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde) :
    ENNReal.ofReal (Qtilde x c) ≤ monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c :=
  (twoSided_verification_le_finiteFuelValueENNReal hW hcont hα hlam hc hQ).trans
    finiteFuelValueENNReal_le_monotoneFiniteFuelValueENNReal

/-- Two-sided verification lower bound on the real-valued `monotoneFiniteFuelValue`. -/
theorem twoSided_verification_le_monotoneFiniteFuelValue
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hc : c ∈ Set.Ico 0 c₀)
    (hQ : IsTwoSidedVerificationCandidate α lam delta c₀ Qtilde) :
    Qtilde x c ≤ monotoneFiniteFuelValue ℱ P W α lam delta x c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (twoSided_verification_le_finiteFuelValue hW hcont hα hlam hc hQ).trans
    (finiteFuelValue_le_monotoneFiniteFuelValue hW.eval_zero_ae_eq_zero hc.1)

/-- Zero-fuel verification lower bound on the extended expected cost at `c = 0`, requiring no
fuel derivative or gradient bound. -/
theorem zeroFuel_verification_le_expectedFiniteFuelCostENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀)
    (hξ : IsFiniteFuelControl ℱ P 0 ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) :
    ENNReal.ofReal (Q₀ x) ≤ expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ :=
  verification_core_ennreal (Qtilde := fun z _ ↦ Q₀ z) hW hcont hα hlam hQ.delta_nonneg le_rfl
    (measurableSet_singleton 0) (fun _ hu ↦ le_antisymm hu.2 hu.1)
    (hQ.diff.continuous.comp continuous_fst).continuousOn
    (fun _ _ z ↦ hQ.nonneg z) (fun _ _ z ↦ hQ.obstacle z)
    (fun _ _ dPos dNeg _ _ _ _ _ ↦ by
      have : dPos = 0 ∧ dNeg = 0 := ⟨by linarith, by linarith⟩; simp [this.1, this.2])
    (fun _ _ _ hh y ↦ hQ.heatSemigroup_bound hh y) hξ hτ

/-- Zero-fuel verification lower bound on `finiteFuelValueENNReal` at `c = 0`. -/
theorem zeroFuel_verification_le_finiteFuelValueENNReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀) :
    ENNReal.ofReal (Q₀ x) ≤ finiteFuelValueENNReal ℱ P W α lam delta x 0 :=
  le_finiteFuelValueENNReal fun _ _ hξ _ hτ ↦
    zeroFuel_verification_le_expectedFiniteFuelCostENNReal hW hcont hα hlam hQ hξ hτ

/-- Zero-fuel verification lower bound on the real-valued `finiteFuelValue` at `c = 0`. -/
theorem zeroFuel_verification_le_finiteFuelValue
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀) :
    Q₀ x ≤ finiteFuelValue ℱ P W α lam delta x 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [finiteFuelValue_def, ← ENNReal.toReal_ofReal (hQ.nonneg x)]
  exact ENNReal.toReal_mono
    ((finiteFuelValueENNReal_le_terminal hW.eval_zero_ae_eq_zero le_rfl).trans_lt
      ENNReal.ofReal_lt_top).ne
    (zeroFuel_verification_le_finiteFuelValueENNReal hW hcont hα hlam hQ)

end Verification

end ProbabilityTheory
