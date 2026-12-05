module

public import PaperLib.Probability.Diffusion.ScaleSpeed

/-!
# Continuous-Time Process Couplings, Harmonic Oscillation Bounds, and Diffusion Survival Estimates

Continuous-time Markovian and coalescent process couplings, harmonic oscillation inequalities and
the coupling Liouville theorem, Wang's one-dimensional constant-drift diffusion scale function and
survival asymptotics bridged to `ProbabilityTheory.scaleFunction`, and Householder
mirror/reflection linear isometries on real inner product spaces.

## Main declarations

* `ProbabilityTheory.couplingTime`, `ProbabilityTheory.couplingTime_eq_top_iff`,
  `ProbabilityTheory.le_couplingTime_iff`, `ProbabilityTheory.couplingTime_symm`,
  `ProbabilityTheory.couplingTime_self`.
* `ProbabilityTheory.IsCoalescent`, `ProbabilityTheory.IsProcessCoupling`,
  `ProbabilityTheory.StartsAt`, `ProbabilityTheory.IsSuccessfulCoupling`,
  `ProbabilityTheory.isSuccessfulCoupling_iff_measure_top_eq_zero`,
  `ProbabilityTheory.isSuccessfulCoupling_iff_tendsto_measure_ge`,
  `ProbabilityTheory.tendsto_measureReal_gt_couplingTime`.
* `ProbabilityTheory.IsMartingaleProblemSolution.integral_comp_eq_of_eq_zero`,
  `ProbabilityTheory.sub_eq_integral_indicator_le_couplingTime`,
  `ProbabilityTheory.norm_sub_le_two_mul_measureReal_gt_couplingTime`,
  `ProbabilityTheory.norm_sub_le_two_mul_measureReal_eq_top`,
  `ProbabilityTheory.abs_sub_le_mul_measureReal_gt_couplingTime`,
  `ProbabilityTheory.abs_sub_le_mul_measureReal_eq_top`,
  `ProbabilityTheory.eq_of_exists_successful_coalescent_coupling`.
* `ProbabilityTheory.diffusionGenerator_const_drift_eq`,
  `ProbabilityTheory.scaleFunction_const_drift_eq`, `ProbabilityTheory.wangConstDriftBound`,
  `ProbabilityTheory.wangConstDriftBound_le_explicit`,
  `ProbabilityTheory.tendsto_wangConstDriftBound`,
  `ProbabilityTheory.le_one_sub_exp_of_forall_le_wangConstDriftBound`,
  `ProbabilityTheory.le_div_mul_of_forall_le_wangConstDriftBound`.
* `ProbabilityTheory.mirrorMap`, `ProbabilityTheory.mirrorMapEquiv`,
  `ProbabilityTheory.mirrorMap_apply_eq`, `ProbabilityTheory.mirrorMap_eq_neg_of_apply`,
  `ProbabilityTheory.mirrorMapEquiv_symm_apply`, `ProbabilityTheory.mirrorMap_of_inner_eq_zero`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Part 1: Coupling Time, Coalescence, and Successful Couplings -/

section CouplingTime
variable {Ω E : Type*}

/-- The coupling time `τ(ω) = inf {t > 0 | X t ω = Y t ω}` in `ℝ≥0∞` for two continuous-time
processes `X, Y : ℝ≥0 → Ω → E`. -/
noncomputable def couplingTime (X Y : ℝ≥0 → Ω → E) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : 0 < t) (_ : X t ω = Y t ω), (t : ℝ≥0∞)

lemma couplingTime_def (X Y : ℝ≥0 → Ω → E) (ω : Ω) :
    couplingTime X Y ω = ⨅ (t : ℝ≥0) (_ : 0 < t) (_ : X t ω = Y t ω), (t : ℝ≥0∞) := rfl

/-- Order characterization of lower bounds on `ProbabilityTheory.couplingTime`. -/
lemma le_couplingTime_iff {X Y : ℝ≥0 → Ω → E} {ω : Ω} {a : ℝ≥0∞} :
    a ≤ couplingTime X Y ω ↔ ∀ t : ℝ≥0, 0 < t → X t ω = Y t ω → a ≤ (t : ℝ≥0∞) := by
  simp only [couplingTime_def, le_iInf_iff]

/-- Strict upper-bound characterization of `ProbabilityTheory.couplingTime`. -/
lemma couplingTime_lt_iff {X Y : ℝ≥0 → Ω → E} {ω : Ω} {a : ℝ≥0∞} :
    couplingTime X Y ω < a ↔ ∃ t : ℝ≥0, 0 < t ∧ X t ω = Y t ω ∧ (t : ℝ≥0∞) < a := by
  simp only [couplingTime_def, iInf_lt_iff, exists_prop]

/-- `couplingTime X Y ω = ⊤` if and only if the trajectories never meet at any positive time. -/
lemma couplingTime_eq_top_iff {X Y : ℝ≥0 → Ω → E} {ω : Ω} :
    couplingTime X Y ω = ⊤ ↔ ∀ t : ℝ≥0, 0 < t → X t ω ≠ Y t ω := by
  simp only [couplingTime_def, iInf_eq_top, ENNReal.coe_ne_top, imp_false]

/-- If `X t ω = Y t ω` at a positive time `t > 0`, then `couplingTime X Y ω ≤ t`. -/
lemma couplingTime_le_of_eq {X Y : ℝ≥0 → Ω → E} {ω : Ω} {t : ℝ≥0} (ht : 0 < t)
    (heq : X t ω = Y t ω) : couplingTime X Y ω ≤ (t : ℝ≥0∞) :=
  le_couplingTime_iff.mp le_rfl t ht heq

/-- Symmetry of `ProbabilityTheory.couplingTime` in the two processes. -/
theorem couplingTime_symm (X Y : ℝ≥0 → Ω → E) (ω : Ω) :
    couplingTime X Y ω = couplingTime Y X ω := by
  refine le_antisymm ?_ ?_ <;>
    exact le_couplingTime_iff.mpr fun t ht heq ↦ couplingTime_le_of_eq ht heq.symm

/-- A process coupled synchronously with itself has coupling time identically `0`. -/
@[simp] theorem couplingTime_self (X : ℝ≥0 → Ω → E) (ω : Ω) : couplingTime X X ω = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]; exact couplingTime_le_of_eq (t := ε) hε rfl

/-- Two processes `X, Y : ℝ≥0 → Ω → E` are coalescent if once strictly past their coupling time
they stay identical forever. -/
def IsCoalescent (X Y : ℝ≥0 → Ω → E) : Prop :=
  ∀ ω (t : ℝ≥0), couplingTime X Y ω < (t : ℝ≥0∞) → X t ω = Y t ω

lemma isCoalescent_def (X Y : ℝ≥0 → Ω → E) :
    IsCoalescent X Y = ∀ ω (t : ℝ≥0), couplingTime X Y ω < (t : ℝ≥0∞) → X t ω = Y t ω := rfl

@[simp, grind =] lemma isCoalescent_iff {X Y : ℝ≥0 → Ω → E} :
    IsCoalescent X Y ↔ ∀ ω (t : ℝ≥0), couplingTime X Y ω < (t : ℝ≥0∞) → X t ω = Y t ω := Iff.rfl

/-- Symmetry of `ProbabilityTheory.IsCoalescent`. -/
theorem IsCoalescent.symm {X Y : ℝ≥0 → Ω → E} (h : IsCoalescent X Y) : IsCoalescent Y X :=
  fun ω t ht ↦ (h ω t (by rwa [couplingTime_symm])).symm

/-- Every process coupled with itself is coalescent. -/
theorem isCoalescent_self (X : ℝ≥0 → Ω → E) : IsCoalescent X X := fun _ _ _ ↦ rfl

/-- Deterministic initial-state predicate `∀ ω, X 0 ω = x`. -/
def StartsAt (X : ℝ≥0 → Ω → E) (x : E) : Prop := ∀ ω, X 0 ω = x

lemma startsAt_def (X : ℝ≥0 → Ω → E) (x : E) : StartsAt X x = ∀ ω, X 0 ω = x := rfl

@[simp, grind =] lemma startsAt_iff {X : ℝ≥0 → Ω → E} {x : E} :
    StartsAt X x ↔ ∀ ω, X 0 ω = x := Iff.rfl

/-- Marginal law coupling predicate for continuous-time processes `X, Y` with prescribed one-time
marginal families `νX, νY`. -/
def IsProcessCoupling [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω)
    (X Y : ℝ≥0 → Ω → E) (νX νY : ℝ≥0 → Measure E) : Prop :=
  ∀ t : ℝ≥0, μ.map (X t) = νX t ∧ μ.map (Y t) = νY t

lemma isProcessCoupling_def [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω)
    (X Y : ℝ≥0 → Ω → E) (νX νY : ℝ≥0 → Measure E) :
    IsProcessCoupling μ X Y νX νY = ∀ t : ℝ≥0, μ.map (X t) = νX t ∧ μ.map (Y t) = νY t := rfl

@[simp, grind =] lemma isProcessCoupling_iff [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X Y : ℝ≥0 → Ω → E} {νX νY : ℝ≥0 → Measure E} :
    IsProcessCoupling μ X Y νX νY ↔ ∀ t : ℝ≥0, μ.map (X t) = νX t ∧ μ.map (Y t) = νY t := Iff.rfl

/-- Symmetry of `ProbabilityTheory.IsProcessCoupling`. -/
theorem IsProcessCoupling.symm [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    {X Y : ℝ≥0 → Ω → E} {νX νY : ℝ≥0 → Measure E} (h : IsProcessCoupling μ X Y νX νY) :
    IsProcessCoupling μ Y X νY νX := fun t ↦ ⟨(h t).2, (h t).1⟩

/-- A coupling `(X, Y)` on `(Ω, μ)` is successful if `μ {ω | couplingTime X Y ω < ⊤} = 1`. -/
def IsSuccessfulCoupling [MeasurableSpace Ω] (μ : Measure Ω) (X Y : ℝ≥0 → Ω → E) : Prop :=
  μ {ω | couplingTime X Y ω < ⊤} = 1

lemma isSuccessfulCoupling_def [MeasurableSpace Ω] (μ : Measure Ω) (X Y : ℝ≥0 → Ω → E) :
    IsSuccessfulCoupling μ X Y = (μ {ω | couplingTime X Y ω < ⊤} = 1) := rfl

@[simp, grind =] lemma isSuccessfulCoupling_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℝ≥0 → Ω → E} :
    IsSuccessfulCoupling μ X Y ↔ μ {ω | couplingTime X Y ω < ⊤} = 1 := Iff.rfl

/-- Symmetry of `ProbabilityTheory.IsSuccessfulCoupling`. -/
theorem IsSuccessfulCoupling.symm [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℝ≥0 → Ω → E}
    (h : IsSuccessfulCoupling μ X Y) : IsSuccessfulCoupling μ Y X := by
  simpa only [isSuccessfulCoupling_iff, couplingTime_symm Y X] using h

private lemma iInter_ge_couplingTime_eq_top (X Y : ℝ≥0 → Ω → E) :
    (⋂ n : ℕ, {ω | ((n : ℝ≥0) : ℝ≥0∞) ≤ couplingTime X Y ω}) = {ω | couplingTime X Y ω = ⊤} := by
  ext ω; simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h n ↦ h ▸ le_top⟩
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (couplingTime X Y ω).toReal
  have htoReal : (n : ℝ) ≤ (couplingTime X Y ω).toReal := by
    simpa using ENNReal.toReal_mono hne (h n)
  linarith

private lemma iInter_gt_couplingTime_eq_top (X Y : ℝ≥0 → Ω → E) :
    (⋂ n : ℕ, {ω | ((n : ℝ≥0) : ℝ≥0∞) < couplingTime X Y ω}) = {ω | couplingTime X Y ω = ⊤} := by
  ext ω; simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h n ↦ h ▸ ENNReal.coe_lt_top⟩
  have hmem : ω ∈ ⋂ n : ℕ, {ω | ((n : ℝ≥0) : ℝ≥0∞) ≤ couplingTime X Y ω} :=
    mem_iInter.mpr fun n ↦ (h n).le
  rwa [iInter_ge_couplingTime_eq_top X Y] at hmem

section CouplingTimeLimits
variable [MeasurableSpace Ω]

/-- On a finite measure space, the survival probability `μ {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}`
converges to `μ {ω | couplingTime X Y ω = ⊤}` as `t → ∞`. -/
theorem tendsto_measure_ge_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℝ≥0 → Ω → E}
    (hmeas : ∀ t : ℝ≥0, NullMeasurableSet {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω} μ) :
    Tendsto (fun t : ℝ≥0 ↦ μ {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω})
      atTop (𝓝 (μ {ω | couplingTime X Y ω = ⊤})) := by
  have hanti : Antitone (fun t : ℝ≥0 ↦ μ {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}) :=
    fun s t hst ↦ measure_mono fun ω hω ↦ (ENNReal.coe_le_coe.mpr hst).trans hω
  have hnat : Tendsto (fun n : ℕ ↦ μ {ω | ((n : ℝ≥0) : ℝ≥0∞) ≤ couplingTime X Y ω})
      atTop (𝓝 (μ {ω | couplingTime X Y ω = ⊤})) := by
    rw [← iInter_ge_couplingTime_eq_top X Y]
    exact tendsto_measure_iInter_atTop (fun n ↦ hmeas (n : ℝ≥0))
      (fun m n hmn ω hω ↦ (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn)).trans hω)
      ⟨0, measure_ne_top μ _⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)))
    (Eventually.of_forall fun t ↦ measure_mono fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢; rw [hω]; exact le_top)
    (Eventually.of_forall fun t ↦ hanti ?_)
  exact_mod_cast Nat.floor_le (NNReal.coe_nonneg t)

/-- On a finite measure space, the strict survival probability
`μ {ω | (t : ℝ≥0∞) < couplingTime X Y ω}` converges to `μ {ω | couplingTime X Y ω = ⊤}` as
`t → ∞`. -/
theorem tendsto_measure_gt_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℝ≥0 → Ω → E}
    (hmeas : ∀ t : ℝ≥0, NullMeasurableSet {ω | (t : ℝ≥0∞) < couplingTime X Y ω} μ) :
    Tendsto (fun t : ℝ≥0 ↦ μ {ω | (t : ℝ≥0∞) < couplingTime X Y ω})
      atTop (𝓝 (μ {ω | couplingTime X Y ω = ⊤})) := by
  have hanti : Antitone (fun t : ℝ≥0 ↦ μ {ω | (t : ℝ≥0∞) < couplingTime X Y ω}) :=
    fun s t hst ↦ measure_mono fun ω hω ↦ lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hω
  have hnat : Tendsto (fun n : ℕ ↦ μ {ω | ((n : ℝ≥0) : ℝ≥0∞) < couplingTime X Y ω})
      atTop (𝓝 (μ {ω | couplingTime X Y ω = ⊤})) := by
    rw [← iInter_gt_couplingTime_eq_top X Y]
    exact tendsto_measure_iInter_atTop (fun n ↦ hmeas (n : ℝ≥0))
      (fun m n hmn ω hω ↦ lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn)) hω)
      ⟨0, measure_ne_top μ _⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)))
    (Eventually.of_forall fun t ↦ measure_mono fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢; rw [hω]; exact ENNReal.coe_lt_top)
    (Eventually.of_forall fun t ↦ hanti ?_)
  exact_mod_cast Nat.floor_le (NNReal.coe_nonneg t)

/-- Real-valued survival limit: `μ.real {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}` converges to
`μ.real {ω | couplingTime X Y ω = ⊤}` as `t → ∞`. -/
theorem tendsto_measureReal_ge_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℝ≥0 → Ω → E}
    (hmeas : ∀ t : ℝ≥0, NullMeasurableSet {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω} μ) :
    Tendsto (fun t : ℝ≥0 ↦ μ.real {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω})
      atTop (𝓝 (μ.real {ω | couplingTime X Y ω = ⊤})) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_ge_couplingTime hmeas)

/-- Real-valued strict survival limit: `μ.real {ω | (t : ℝ≥0∞) < couplingTime X Y ω}` converges to
`μ.real {ω | couplingTime X Y ω = ⊤}` as `t → ∞`. -/
theorem tendsto_measureReal_gt_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℝ≥0 → Ω → E}
    (hmeas : ∀ t : ℝ≥0, NullMeasurableSet {ω | (t : ℝ≥0∞) < couplingTime X Y ω} μ) :
    Tendsto (fun t : ℝ≥0 ↦ μ.real {ω | (t : ℝ≥0∞) < couplingTime X Y ω})
      atTop (𝓝 (μ.real {ω | couplingTime X Y ω = ⊤})) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_gt_couplingTime hmeas)

/-- On a probability space, a coupling is successful if and only if the non-coupling event
`{ω | couplingTime X Y ω = ⊤}` has measure zero. -/
theorem isSuccessfulCoupling_iff_measure_top_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hmeas : NullMeasurableSet {ω | couplingTime X Y ω < ⊤} μ) :
    IsSuccessfulCoupling μ X Y ↔ μ {ω | couplingTime X Y ω = ⊤} = 0 := by
  have hcompl : {ω | couplingTime X Y ω = ⊤} = {ω | couplingTime X Y ω < ⊤}ᶜ := by
    ext ω; simp [lt_top_iff_ne_top]
  rw [isSuccessfulCoupling_iff, hcompl, measure_compl₀ hmeas (measure_ne_top μ _), measure_univ]
  refine ⟨fun h ↦ by rw [h, tsub_self], fun h ↦ ?_⟩
  have hle : μ {ω | couplingTime X Y ω < ⊤} ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := μ) (subset_univ {ω | couplingTime X Y ω < ⊤})
  exact le_antisymm hle (tsub_eq_zero_iff_le.mp h)

/-- On a probability space with measurable coupling time, a coupling is successful if and only if
the tail survival probability `μ {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}` tends to `0` as `t → ∞`. -/
theorem isSuccessfulCoupling_iff_tendsto_measure_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hτ : Measurable (couplingTime X Y)) :
    IsSuccessfulCoupling μ X Y ↔
      Tendsto (fun t : ℝ≥0 ↦ μ {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}) atTop (𝓝 0) := by
  have hlim := tendsto_measure_ge_couplingTime (μ := μ) (X := X) (Y := Y)
    fun _ ↦ (hτ measurableSet_Ici).nullMeasurableSet
  rw [isSuccessfulCoupling_iff_measure_top_eq_zero (hτ measurableSet_Iio).nullMeasurableSet]
  exact ⟨fun h ↦ h ▸ hlim, fun h ↦ tendsto_nhds_unique hlim h⟩
end CouplingTimeLimits
end CouplingTime

/-! ### Part 2: Harmonic Observables under Coalescent Couplings and Liouville Theorem -/

section HarmonicObservables
/-- Bridge from `ProbabilityTheory.IsMartingaleProblemSolution`: if `X` solves the martingale
problem for `(L, 𝒟)` starting deterministically at `x`, and `f ∈ 𝒟` is `L`-harmonic (`L f = 0`)
with `f ∘ X t ∈ L¹(μ)`, then `∫ ω, f (X t ω) ∂μ = f x`. -/
theorem IsMartingaleProblemSolution.integral_comp_eq_of_eq_zero {E Ω : Type*}
    {mΩ : MeasurableSpace Ω} {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X μ) {x : E} (hX0 : StartsAt X x)
    {f : E → ℝ} (hf : f ∈ 𝒟) (hLf : L f = 0) {t : ℝ≥0}
    (hft : Integrable (fun ω ↦ f (X t ω)) μ) : ∫ ω, f (X t ω) ∂μ = f x := by
  have hf0_eq : (fun ω ↦ f (X 0 ω)) = fun _ ↦ f x := funext fun ω ↦ congrArg f (hX0 ω)
  have hdyn := hX.integral_comp_sub_eq hf hft (hf0_eq ▸ integrable_const (f x))
  rw [hf0_eq, integral_const, probReal_univ, one_smul] at hdyn
  simp only [hLf, Pi.zero_apply, intervalIntegral.integral_zero, integral_zero] at hdyn
  linarith

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact indicator representation of `f x - f y` under a coalescent harmonic-preserving coupling
at time `t`: the difference is supported on `{ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}`. -/
theorem sub_eq_integral_indicator_le_couplingTime {μ : Measure Ω} {X Y : ℝ≥0 → Ω → E}
    (hcoal : IsCoalescent X Y) {f : E → F} {x y : E} {t : ℝ≥0}
    (hx : ∫ ω, f (X t ω) ∂μ = f x) (hy : ∫ ω, f (Y t ω) ∂μ = f y)
    (hXi : Integrable (fun ω ↦ f (X t ω)) μ) (hYi : Integrable (fun ω ↦ f (Y t ω)) μ) :
    f x - f y = ∫ ω, Set.indicator {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}
      (fun ω ↦ f (X t ω) - f (Y t ω)) ω ∂μ := by
  rw [← hx, ← hy, ← integral_sub hXi hYi]; congr 1; ext ω
  by_cases hle : (t : ℝ≥0∞) ≤ couplingTime X Y ω
  · rw [Set.indicator_of_mem hle]
  · rw [Set.indicator_of_notMem hle, hcoal ω t (lt_of_not_ge hle), sub_self]

/-- For right-continuous coalescent paths in a Hausdorff state space, the indicator representation
sharpens to the strict survival event `{ω | (t : ℝ≥0∞) < couplingTime X Y ω}`. -/
theorem sub_eq_integral_indicator_gt_couplingTime_of_rightContinuous [TopologicalSpace E]
    [T2Space E] {μ : Measure Ω} {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y)
    {t : ℝ≥0} (hXrc : ∀ ω, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    (hYrc : ∀ ω, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Ici t) t) {f : E → F} {x y : E}
    (hx : ∫ ω, f (X t ω) ∂μ = f x) (hy : ∫ ω, f (Y t ω) ∂μ = f y)
    (hXi : Integrable (fun ω ↦ f (X t ω)) μ) (hYi : Integrable (fun ω ↦ f (Y t ω)) μ) :
    f x - f y = ∫ ω, Set.indicator {ω | (t : ℝ≥0∞) < couplingTime X Y ω}
      (fun ω ↦ f (X t ω) - f (Y t ω)) ω ∂μ := by
  rw [← hx, ← hy, ← integral_sub hXi hYi]; congr 1; ext ω
  by_cases hlt : (t : ℝ≥0∞) < couplingTime X Y ω
  · rw [Set.indicator_of_mem hlt]
  · have hle : couplingTime X Y ω ≤ (t : ℝ≥0∞) := le_of_not_gt hlt
    have hseq : Tendsto (fun n : ℕ ↦ t + (1 / ((n : ℝ≥0) + 1))) atTop (𝓝[≥] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun _ ↦ (le_self_add : t ≤ t + _)⟩
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := t)).add h0
    have hev : ∀ n : ℕ, X (t + 1 / ((n : ℝ≥0) + 1)) ω = Y (t + 1 / ((n : ℝ≥0) + 1)) ω := fun n ↦
      hcoal ω _ (lt_of_le_of_lt hle
        (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t (by positivity))))
    have heq := tendsto_nhds_unique ((hXrc ω).tendsto.comp hseq)
      (((hYrc ω).tendsto.comp hseq).congr fun n ↦ (hev n).symm)
    rw [Set.indicator_of_notMem hlt, heq, sub_self]

/-- Normed-space oscillation bound at time `t`: if `‖f z‖ ≤ M` everywhere, then
`‖f x - f y‖ ≤ 2 * M * μ.real {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}`. -/
theorem norm_sub_le_two_mul_measureReal_le_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y) {f : E → F} {x y : E} {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) {t : ℝ≥0} (hs : MeasurableSet {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω})
    (hx : ∫ ω, f (X t ω) ∂μ = f x) (hy : ∫ ω, f (Y t ω) ∂μ = f y)
    (hXi : Integrable (fun ω ↦ f (X t ω)) μ) (hYi : Integrable (fun ω ↦ f (Y t ω)) μ) :
    ‖f x - f y‖ ≤ 2 * M * μ.real {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω} := by
  set S : Set Ω := {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}
  rw [sub_eq_integral_indicator_le_couplingTime hcoal hx hy hXi hYi]
  have h1 : Integrable (Set.indicator S (fun ω ↦ ‖f (X t ω) - f (Y t ω)‖)) μ :=
    ((hXi.sub hYi).norm).indicator hs
  have h2 : Integrable (Set.indicator S (fun _ ↦ 2 * M)) μ :=
    (integrable_const (2 * M)).indicator hs
  have hpt : ∀ ω, ‖Set.indicator S (fun ω ↦ f (X t ω) - f (Y t ω)) ω‖ ≤
      Set.indicator S (fun _ ↦ 2 * M) ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      calc ‖f (X t ω) - f (Y t ω)‖ ≤ ‖f (X t ω)‖ + ‖f (Y t ω)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM _) (hM _)
        _ = 2 * M := by ring
    · simp [Set.indicator_of_notMem hω]
  have hnorm_eq : (fun ω ↦ ‖Set.indicator S (fun ω ↦ f (X t ω) - f (Y t ω)) ω‖) =
      Set.indicator S (fun ω ↦ ‖f (X t ω) - f (Y t ω)‖) := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  calc ‖∫ ω, Set.indicator S (fun ω ↦ f (X t ω) - f (Y t ω)) ω ∂μ‖
      ≤ ∫ ω, ‖Set.indicator S (fun ω ↦ f (X t ω) - f (Y t ω)) ω‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Set.indicator S (fun _ ↦ 2 * M) ω ∂μ := integral_mono (hnorm_eq ▸ h1) h2 hpt
    _ = 2 * M * μ.real S := by rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]

/-- Normed-space strict-tail oscillation bound: when harmonicity holds at all times,
`‖f x - f y‖ ≤ 2 * M * μ.real {ω | (t : ℝ≥0∞) < couplingTime X Y ω}` for every `t : ℝ≥0`. -/
theorem norm_sub_le_two_mul_measureReal_gt_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y) {f : E → F} {x y : E} {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (hτ : Measurable (couplingTime X Y))
    (hx : ∀ s : ℝ≥0, ∫ ω, f (X s ω) ∂μ = f x) (hy : ∀ s : ℝ≥0, ∫ ω, f (Y s ω) ∂μ = f y)
    (hXi : ∀ s : ℝ≥0, Integrable (fun ω ↦ f (X s ω)) μ)
    (hYi : ∀ s : ℝ≥0, Integrable (fun ω ↦ f (Y s ω)) μ) (t : ℝ≥0) :
    ‖f x - f y‖ ≤ 2 * M * μ.real {ω | (t : ℝ≥0∞) < couplingTime X Y ω} := by
  have hM_nn : 0 ≤ M := (norm_nonneg (f x)).trans (hM x)
  have h1 := norm_sub_le_two_mul_measureReal_le_couplingTime hcoal hM
    (hτ measurableSet_Ici) (hx (t + 1)) (hy (t + 1)) (hXi (t + 1)) (hYi (t + 1))
  have hsub : {ω | ((t + 1 : ℝ≥0) : ℝ≥0∞) ≤ couplingTime X Y ω} ⊆
      {ω | (t : ℝ≥0∞) < couplingTime X Y ω} := fun _ hω ↦
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t zero_lt_one)) hω
  exact h1.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity))

/-- Infinite-horizon normed-space oscillation bound:
`‖f x - f y‖ ≤ 2 * M * μ.real {ω | couplingTime X Y ω = ⊤}`. -/
theorem norm_sub_le_two_mul_measureReal_eq_top {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y) {f : E → F} {x y : E} {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (hτ : Measurable (couplingTime X Y))
    (hx : ∀ s : ℝ≥0, ∫ ω, f (X s ω) ∂μ = f x) (hy : ∀ s : ℝ≥0, ∫ ω, f (Y s ω) ∂μ = f y)
    (hXi : ∀ s : ℝ≥0, Integrable (fun ω ↦ f (X s ω)) μ)
    (hYi : ∀ s : ℝ≥0, Integrable (fun ω ↦ f (Y s ω)) μ) :
    ‖f x - f y‖ ≤ 2 * M * μ.real {ω | couplingTime X Y ω = ⊤} := by
  have hlim := (tendsto_const_nhds (x := 2 * M)).mul (tendsto_measureReal_ge_couplingTime
    (fun _ ↦ (hτ measurableSet_Ici).nullMeasurableSet) (μ := μ) (X := X) (Y := Y))
  exact ge_of_tendsto hlim (Eventually.of_forall fun s ↦
    norm_sub_le_two_mul_measureReal_le_couplingTime hcoal hM (hτ measurableSet_Ici)
      (hx s) (hy s) (hXi s) (hYi s))

/-- Sharp nonnegative real oscillation bound at time `t`: if `0 ≤ u z ≤ M` for all `z`, then
`|u x - u y| ≤ M * μ.real {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}`. -/
theorem abs_sub_le_mul_measureReal_le_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y) {u : E → ℝ} {x y : E} {M : ℝ}
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ M) {t : ℝ≥0}
    (hs : MeasurableSet {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω})
    (hx : ∫ ω, u (X t ω) ∂μ = u x) (hy : ∫ ω, u (Y t ω) ∂μ = u y)
    (hXi : Integrable (fun ω ↦ u (X t ω)) μ) (hYi : Integrable (fun ω ↦ u (Y t ω)) μ) :
    |u x - u y| ≤ M * μ.real {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω} := by
  set S : Set Ω := {ω | (t : ℝ≥0∞) ≤ couplingTime X Y ω}
  rw [sub_eq_integral_indicator_le_couplingTime hcoal hx hy hXi hYi]
  have h1 : Integrable (Set.indicator S (fun ω ↦ ‖u (X t ω) - u (Y t ω)‖)) μ :=
    ((hXi.sub hYi).norm).indicator hs
  have h2 : Integrable (Set.indicator S (fun _ ↦ M)) μ := (integrable_const M).indicator hs
  have hpt : ∀ ω, ‖Set.indicator S (fun ω ↦ u (X t ω) - u (Y t ω)) ω‖ ≤
      Set.indicator S (fun _ ↦ M) ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hu (X t ω)).1, (hu (Y t ω)).2],
        by linarith [(hu (X t ω)).2, (hu (Y t ω)).1]⟩
    · simp [Set.indicator_of_notMem hω]
  have hnorm_eq : (fun ω ↦ ‖Set.indicator S (fun ω ↦ u (X t ω) - u (Y t ω)) ω‖) =
      Set.indicator S (fun ω ↦ ‖u (X t ω) - u (Y t ω)‖) := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  calc |∫ ω, Set.indicator S (fun ω ↦ u (X t ω) - u (Y t ω)) ω ∂μ|
      = ‖∫ ω, Set.indicator S (fun ω ↦ u (X t ω) - u (Y t ω)) ω ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖Set.indicator S (fun ω ↦ u (X t ω) - u (Y t ω)) ω‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Set.indicator S (fun _ ↦ M) ω ∂μ := integral_mono (hnorm_eq ▸ h1) h2 hpt
    _ = M * μ.real S := by rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]

/-- Sharp nonnegative real strict-tail oscillation bound at every `t : ℝ≥0`. -/
theorem abs_sub_le_mul_measureReal_gt_couplingTime {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y) {u : E → ℝ} {x y : E} {M : ℝ}
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ M) (hτ : Measurable (couplingTime X Y))
    (hx : ∀ s : ℝ≥0, ∫ ω, u (X s ω) ∂μ = u x) (hy : ∀ s : ℝ≥0, ∫ ω, u (Y s ω) ∂μ = u y)
    (hXi : ∀ s : ℝ≥0, Integrable (fun ω ↦ u (X s ω)) μ)
    (hYi : ∀ s : ℝ≥0, Integrable (fun ω ↦ u (Y s ω)) μ) (t : ℝ≥0) :
    |u x - u y| ≤ M * μ.real {ω | (t : ℝ≥0∞) < couplingTime X Y ω} := by
  have hM_nn : 0 ≤ M := (hu x).1.trans (hu x).2
  have h1 := abs_sub_le_mul_measureReal_le_couplingTime hcoal hu (hτ measurableSet_Ici)
    (hx (t + 1)) (hy (t + 1)) (hXi (t + 1)) (hYi (t + 1))
  have hsub : {ω | ((t + 1 : ℝ≥0) : ℝ≥0∞) ≤ couplingTime X Y ω} ⊆
      {ω | (t : ℝ≥0∞) < couplingTime X Y ω} := fun _ hω ↦
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t zero_lt_one)) hω
  exact h1.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hM_nn)

/-- Infinite-horizon sharp nonnegative real oscillation bound:
`|u x - u y| ≤ M * μ.real {ω | couplingTime X Y ω = ⊤}`. -/
theorem abs_sub_le_mul_measureReal_eq_top {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℝ≥0 → Ω → E} (hcoal : IsCoalescent X Y) {u : E → ℝ} {x y : E} {M : ℝ}
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ M) (hτ : Measurable (couplingTime X Y))
    (hx : ∀ s : ℝ≥0, ∫ ω, u (X s ω) ∂μ = u x) (hy : ∀ s : ℝ≥0, ∫ ω, u (Y s ω) ∂μ = u y)
    (hXi : ∀ s : ℝ≥0, Integrable (fun ω ↦ u (X s ω)) μ)
    (hYi : ∀ s : ℝ≥0, Integrable (fun ω ↦ u (Y s ω)) μ) :
    |u x - u y| ≤ M * μ.real {ω | couplingTime X Y ω = ⊤} := by
  have hlim := (tendsto_const_nhds (x := M)).mul (tendsto_measureReal_ge_couplingTime
    (fun _ ↦ (hτ measurableSet_Ici).nullMeasurableSet) (μ := μ) (X := X) (Y := Y))
  exact ge_of_tendsto hlim (Eventually.of_forall fun s ↦
    abs_sub_le_mul_measureReal_le_couplingTime hcoal hu (hτ measurableSet_Ici)
      (hx s) (hy s) (hXi s) (hYi s))

/-- **Coupling Liouville theorem**: if every pair `(x, y)` admits a successful coalescent coupling
preserving the expectation of a bounded observable `f : E → F`, then `f` is constant. -/
theorem eq_of_exists_successful_coalescent_coupling {f : E → F} {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M)
    (hcoupl : ∀ x y : E, ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧ ∃ X Y : ℝ≥0 → Ω → E,
      IsCoalescent X Y ∧ IsSuccessfulCoupling μ X Y ∧ Measurable (couplingTime X Y) ∧
      (∀ s : ℝ≥0, ∫ ω, f (X s ω) ∂μ = f x) ∧ (∀ s : ℝ≥0, ∫ ω, f (Y s ω) ∂μ = f y) ∧
      (∀ s : ℝ≥0, Integrable (fun ω ↦ f (X s ω)) μ) ∧
      (∀ s : ℝ≥0, Integrable (fun ω ↦ f (Y s ω)) μ))
    (x y : E) : f x = f y := by
  obtain ⟨μ, hprob, X, Y, hcoal, hsucc, hτ, hx, hy, hXi, hYi⟩ := hcoupl x y
  have htop : μ {ω | couplingTime X Y ω = ⊤} = 0 :=
    (isSuccessfulCoupling_iff_measure_top_eq_zero (hτ measurableSet_Iio).nullMeasurableSet).mp hsucc
  have hbound := norm_sub_le_two_mul_measureReal_eq_top hcoal hM hτ hx hy hXi hYi
  rw [Measure.real, htop, ENNReal.toReal_zero, mul_zero] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)
end HarmonicObservables

/-! ### Part 3: Wang's 1D Constant-Drift Diffusion Scale Function and Survival Bound -/

section WangConstDrift
/-- The 1D diffusion generator with constant drift `b` and constant variance `2 * a` equals
`a * f'' + b * f'`. -/
theorem diffusionGenerator_const_drift_eq (a b : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    diffusionGenerator (fun _ ↦ b) (fun _ ↦ 2 * a) f r =
      a * deriv (deriv f) r + b * deriv f r := by
  rw [diffusionGenerator_apply]; ring

/-- Explicit scale derivative for constant drift `b` and constant variance `2 * a` (`a ≠ 0`). -/
theorem scaleDeriv_const_drift_eq {a : ℝ} (ha : a ≠ 0) (b r : ℝ) :
    scaleDeriv (fun _ ↦ b) (fun _ ↦ 2 * a) 0 r = Real.exp (-(b / a) * r) := by
  rw [scaleDeriv_apply, intervalIntegral.integral_const, smul_eq_mul]
  congr 1; field_simp [ha]; ring

/-- Explicit closed-form Feller scale function for constant drift `b ≠ 0` and variance `2 * a`
(`a ≠ 0`): `S(r) = (a / b) * (1 - exp(-(b / a) * r))`. -/
theorem scaleFunction_const_drift_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℝ) :
    scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 r = (a / b) * (1 - Real.exp (-(b / a) * r)) := by
  rw [scaleFunction_apply]; simp_rw [scaleDeriv_const_drift_eq ha b]
  let F : ℝ → ℝ := fun y ↦ -(a / b) * Real.exp (-(b / a) * y)
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) r, HasDerivAt F (Real.exp (-(b / a) * y)) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun y ↦ -(b / a) * y) (-(b / a)) y := by
      simpa using (hasDerivAt_id y).const_mul (-(b / a))
    exact (((Real.hasDerivAt_exp (-(b / a) * y)).comp y hlin).const_mul
      (-(a / b))).congr_deriv (by field_simp [ha, hb])
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(b / a) * y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := volume) 0 r)]
  dsimp only [F]; rw [mul_zero, Real.exp_zero, mul_one]; ring

/-- Wang's 1D constant-drift diffusion survival bound at distance `r₀` and time `t`:
`S(r₀) * inf_{s > r₀} (S(s)⁻¹ + exp(b * s / a) / √(a * π * t))`, where `S` is
`ProbabilityTheory.scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0`. -/
noncomputable def wangConstDriftBound (a b r₀ t : ℝ) : ℝ :=
  scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 r₀ *
    sInf {v : ℝ | ∃ s > r₀,
      v = (scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 s)⁻¹ +
        Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t)}

lemma wangConstDriftBound_def (a b r₀ t : ℝ) :
    wangConstDriftBound a b r₀ t =
      scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 r₀ *
        sInf {v : ℝ | ∃ s > r₀,
          v = (scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 s)⁻¹ +
            Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t)} := rfl

private lemma wangConstDriftSet_lower {a b r₀ t v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (ht : 0 < t)
    (hv : v ∈ {v : ℝ | ∃ s > r₀,
      v = (scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 s)⁻¹ +
        Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t)}) : b / a ≤ v := by
  rcases hv with ⟨s, hs, rfl⟩
  have hs_pos : 0 < s := lt_of_le_of_lt hr₀ hs
  rw [scaleFunction_const_drift_eq ha.ne' hb.ne' s]
  have hexp_pos : 0 < Real.exp (-(b / a) * s) := Real.exp_pos _
  have hexp_lt : Real.exp (-(b / a) * s) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hb ha)) hs_pos)
  have hS_pos : 0 < (a / b) * (1 - Real.exp (-(b / a) * s)) :=
    mul_pos (div_pos ha hb) (sub_pos.mpr hexp_lt)
  have hinv_ge : b / a ≤ ((a / b) * (1 - Real.exp (-(b / a) * s)))⁻¹ :=
    (inv_div a b).symm.trans_le (inv_anti₀ hS_pos (by nlinarith [div_pos ha hb]))
  linarith [show (0 : ℝ) ≤ Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t) by positivity]

private lemma wangConstDriftSet_bddBelow {a b r₀ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (ht : 0 < t) : BddBelow {v : ℝ | ∃ s > r₀,
      v = (scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 s)⁻¹ +
        Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t)} :=
  ⟨b / a, fun _ hv ↦ wangConstDriftSet_lower ha hb hr₀ ht hv⟩

/-- Lower bound `1 - exp(-(b / a) * r₀) ≤ wangConstDriftBound a b r₀ t`. -/
theorem one_sub_exp_le_wangConstDriftBound {a b r₀ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (ht : 0 < t) :
    1 - Real.exp (-(b / a) * r₀) ≤ wangConstDriftBound a b r₀ t := by
  rw [wangConstDriftBound_def, scaleFunction_const_drift_eq ha.ne' hb.ne' r₀]
  have hge : b / a ≤ sInf {v : ℝ | ∃ s > r₀,
      v = (scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 s)⁻¹ +
        Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t)} :=
    le_csInf ⟨_, r₀ + 1, by linarith, rfl⟩ fun _ hv ↦ wangConstDriftSet_lower ha hb hr₀ ht hv
  have hS0_nn : 0 ≤ (a / b) * (1 - Real.exp (-(b / a) * r₀)) :=
    mul_nonneg (div_pos ha hb).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hb ha).le) hr₀)))
  have hmul := mul_le_mul_of_nonneg_left hge hS0_nn
  rwa [show (a / b) * (1 - Real.exp (-(b / a) * r₀)) * (b / a) =
    1 - Real.exp (-(b / a) * r₀) by field_simp [ha.ne', hb.ne']] at hmul

/-- Any choice `s > r₀` yields an explicit upper bound on `wangConstDriftBound`. -/
theorem wangConstDriftBound_le_of_gt {a b r₀ t s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (ht : 0 < t) (hs : r₀ < s) :
    wangConstDriftBound a b r₀ t ≤
      scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 r₀ *
        ((scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 s)⁻¹ +
          Real.exp (b * s / a) / Real.sqrt (a * Real.pi * t)) := by
  rw [wangConstDriftBound_def]
  have hS0_nn : 0 ≤ scaleFunction (fun _ ↦ b) (fun _ ↦ 2 * a) 0 r₀ := by
    rw [scaleFunction_const_drift_eq ha.ne' hb.ne' r₀]
    exact mul_nonneg (div_pos ha hb).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hb ha).le) hr₀)))
  exact mul_le_mul_of_nonneg_left
    (csInf_le (wangConstDriftSet_bddBelow ha hb hr₀ ht) ⟨s, hs, rfl⟩) hS0_nn

/-- Explicit large-time upper bound on `ProbabilityTheory.wangConstDriftBound` via the optimal
cutoff `s = (a / (4 * b)) * Real.log (a * Real.pi * t)` whenever
`Real.exp (4 * b * r₀ / a) < a * Real.pi * t`. -/
theorem wangConstDriftBound_le_explicit {a b r₀ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (ht : Real.exp (4 * b * r₀ / a) < a * Real.pi * t) :
    wangConstDriftBound a b r₀ t ≤
      (1 - Real.exp (-(b / a) * r₀)) *
        ((1 - (a * Real.pi * t) ^ (-(1 / 4 : ℝ)))⁻¹ +
          (a / b) * (a * Real.pi * t) ^ (-(1 / 4 : ℝ))) := by
  set T : ℝ := a * Real.pi * t
  have hT_pos : 0 < T := lt_trans (Real.exp_pos _) ht
  have ht_pos : 0 < t := pos_of_mul_pos_right hT_pos (mul_pos ha Real.pi_pos).le
  let s : ℝ := (a / (4 * b)) * Real.log T
  have hs_gt : r₀ < s :=
    calc r₀ = (a / (4 * b)) * (4 * b * r₀ / a) := by field_simp [ha.ne', hb.ne']
      _ < (a / (4 * b)) * Real.log T :=
        mul_lt_mul_of_pos_left ((Real.lt_log_iff_exp_lt hT_pos).mpr ht) (by positivity)
  have hbound := wangConstDriftBound_le_of_gt ha hb hr₀ ht_pos hs_gt
  rw [scaleFunction_const_drift_eq ha.ne' hb.ne' r₀,
    scaleFunction_const_drift_eq ha.ne' hb.ne' s] at hbound
  have hexp_neg : Real.exp (-(b / a) * s) = T ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos hT_pos]; congr 1; dsimp only [s]; field_simp [ha.ne', hb.ne']
  have hexp_pos : Real.exp (b * s / a) = T ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hT_pos]; congr 1; dsimp only [s]; field_simp [ha.ne', hb.ne']
  have hdiv_sqrt : Real.exp (b * s / a) / Real.sqrt T = T ^ (-(1 / 4 : ℝ)) := by
    rw [hexp_pos, Real.sqrt_eq_rpow, ← Real.rpow_sub hT_pos]; congr 1; norm_num
  rw [hexp_neg, hdiv_sqrt] at hbound
  refine hbound.trans_eq ?_
  rw [mul_inv, inv_div]
  have hcancel : (a / b) * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
  calc (a / b) * (1 - Real.exp (-(b / a) * r₀)) *
        ((b / a) * (1 - T ^ (-(1 / 4 : ℝ)))⁻¹ + T ^ (-(1 / 4 : ℝ)))
      = (1 - Real.exp (-(b / a) * r₀)) *
          (((a / b) * (b / a)) * (1 - T ^ (-(1 / 4 : ℝ)))⁻¹ + (a / b) * T ^ (-(1 / 4 : ℝ))) := by
        ring
    _ = (1 - Real.exp (-(b / a) * r₀)) *
          ((1 - T ^ (-(1 / 4 : ℝ)))⁻¹ + (a / b) * T ^ (-(1 / 4 : ℝ))) := by
        rw [hcancel, one_mul]

/-- Asymptotic limit of Wang's survival bound: as `t → ∞`,
`wangConstDriftBound a b r₀ t → 1 - Real.exp (-(b / a) * r₀)`. -/
theorem tendsto_wangConstDriftBound {a b r₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hr₀ : 0 ≤ r₀) :
    Tendsto (fun t ↦ wangConstDriftBound a b r₀ t) atTop (𝓝 (1 - Real.exp (-(b / a) * r₀))) := by
  have hapi : 0 < a * Real.pi := mul_pos ha Real.pi_pos
  have hrpow0 : Tendsto (fun t : ℝ ↦ (a * Real.pi * t) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Tendsto.const_mul_atTop hapi tendsto_id)
  have hupper : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(b / a) * r₀)) *
      ((1 - (a * Real.pi * t) ^ (-(1 / 4 : ℝ)))⁻¹ +
        (a / b) * (a * Real.pi * t) ^ (-(1 / 4 : ℝ)))) atTop
      (𝓝 (1 - Real.exp (-(b / a) * r₀))) := by
    have hsub1 : Tendsto (fun t : ℝ ↦ 1 - (a * Real.pi * t) ^ (-(1 / 4 : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow0
    have hinv : Tendsto (fun t : ℝ ↦ (1 - (a * Real.pi * t) ^ (-(1 / 4 : ℝ)))⁻¹) atTop (𝓝 1) := by
      simpa using hsub1.inv₀ (by norm_num)
    have hsec : Tendsto (fun t : ℝ ↦ (a / b) * (a * Real.pi * t) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a / b)).mul hrpow0
    simpa using (tendsto_const_nhds (x := 1 - Real.exp (-(b / a) * r₀))).mul (hinv.add hsec)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact one_sub_exp_le_wangConstDriftBound ha hb hr₀ ht
  · filter_upwards [eventually_gt_atTop (Real.exp (4 * b * r₀ / a) / (a * Real.pi))] with t ht
    exact wangConstDriftBound_le_explicit ha hb hr₀ (by linarith [(div_lt_iff₀ hapi).mp ht])

/-- If `p ≤ wangConstDriftBound a b r₀ t` for all `t > 0`, then
`p ≤ 1 - Real.exp (-(b / a) * r₀)`. -/
theorem le_one_sub_exp_of_forall_le_wangConstDriftBound {a b r₀ p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (hp : ∀ t > 0, p ≤ wangConstDriftBound a b r₀ t) :
    p ≤ 1 - Real.exp (-(b / a) * r₀) :=
  ge_of_tendsto (tendsto_wangConstDriftBound ha hb hr₀)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ hp t ht)

/-- Linear corollary of Wang's survival bound: if `p ≤ wangConstDriftBound a b r₀ t` for all
`t > 0`, then `p ≤ (b / a) * r₀`. -/
theorem le_div_mul_of_forall_le_wangConstDriftBound {a b r₀ p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr₀ : 0 ≤ r₀) (hp : ∀ t > 0, p ≤ wangConstDriftBound a b r₀ t) : p ≤ (b / a) * r₀ := by
  linarith [le_one_sub_exp_of_forall_le_wangConstDriftBound ha hb hr₀ hp,
    add_one_le_exp (-(b / a) * r₀)]
end WangConstDrift

/-! ### Part 4: Mirror / Reflection Linear Isometry on Inner Product Spaces -/

section MirrorIsometry
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The mirror linear isometry `m_{P, u} : V →ₗᵢ[ℝ] W` composing a linear isometry `P : V →ₗᵢ[ℝ] W`
(parallel transport) with orthogonal reflection across the hyperplane `(ℝ ∙ u)ᗮ`. -/
noncomputable def mirrorMap (P : V →ₗᵢ[ℝ] W) (u : W) : V →ₗᵢ[ℝ] W :=
  (Submodule.reflection (ℝ ∙ u)ᗮ).toLinearIsometry.comp P

lemma mirrorMap_def (P : V →ₗᵢ[ℝ] W) (u : W) :
    mirrorMap P u = (Submodule.reflection (ℝ ∙ u)ᗮ).toLinearIsometry.comp P := rfl

@[simp, grind =] lemma mirrorMap_apply (P : V →ₗᵢ[ℝ] W) (u : W) (v : V) :
    mirrorMap P u v = Submodule.reflection (ℝ ∙ u)ᗮ (P v) := rfl

/-- Explicit Householder formula `mirrorMap P u v = P v - (2 * inner ℝ u (P v) / ‖u‖ ^ 2) • u`. -/
theorem mirrorMap_apply_eq (P : V →ₗᵢ[ℝ] W) (u : W) (v : V) :
    mirrorMap P u v = P v - (2 * inner ℝ u (P v) / ‖u‖ ^ 2) • u := by
  rw [mirrorMap_apply, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, neg_sub]
  rw [two_smul, ← add_smul]; congr 2; ring

/-- `ProbabilityTheory.mirrorMap` preserves vector norms. -/
theorem norm_mirrorMap (P : V →ₗᵢ[ℝ] W) (u : W) (v : V) :
    ‖mirrorMap P u v‖ = ‖v‖ := (mirrorMap P u).norm_map v

/-- `ProbabilityTheory.mirrorMap` preserves real inner products. -/
theorem inner_mirrorMap (P : V →ₗᵢ[ℝ] W) (u : W) (v₁ v₂ : V) :
    inner ℝ (mirrorMap P u v₁) (mirrorMap P u v₂) = inner ℝ v₁ v₂ :=
  (mirrorMap P u).inner_map_map v₁ v₂

/-- `ProbabilityTheory.mirrorMap` reverses any tangent vector mapped by `P` to `u`. -/
theorem mirrorMap_eq_neg_of_apply {P : V →ₗᵢ[ℝ] W} {u : W} {v : V} (hv : P v = u) :
    mirrorMap P u v = -u := by
  rw [mirrorMap_apply, hv, Submodule.reflection_orthogonalComplement_singleton_eq_neg]

/-- `ProbabilityTheory.mirrorMap` fixes vectors whose image under `P` is orthogonal to `u`. -/
theorem mirrorMap_of_inner_eq_zero {P : V →ₗᵢ[ℝ] W} {u : W} {v : V} (h : inner ℝ u (P v) = 0) :
    mirrorMap P u v = P v := by
  rw [mirrorMap_apply_eq, h]; simp

/-- Fixed-vector characterization: `mirrorMap P u v = P v ↔ P v ∈ (ℝ ∙ u)ᗮ`. -/
theorem mirrorMap_eq_apply_iff {P : V →ₗᵢ[ℝ] W} {u : W} {v : V} :
    mirrorMap P u v = P v ↔ P v ∈ (ℝ ∙ u)ᗮ := Submodule.reflection_eq_self_iff (P v)

@[simp] theorem mirrorMap_zero_vec (P : V →ₗᵢ[ℝ] W) : mirrorMap P 0 = P := by
  ext v; rw [mirrorMap_apply_eq]; simp

/-- Self-mirror map across a reflection hyperplane is an involution. -/
theorem mirrorMap_id_involutive (u v : W) :
    mirrorMap LinearIsometry.id u (mirrorMap LinearIsometry.id u v) = v := by simp [mirrorMap_apply]

/-- Bundled `LinearIsometryEquiv` mirror map `P.trans (Submodule.reflection (ℝ ∙ u)ᗮ)`. -/
noncomputable def mirrorMapEquiv (P : V ≃ₗᵢ[ℝ] W) (u : W) : V ≃ₗᵢ[ℝ] W :=
  P.trans (Submodule.reflection (ℝ ∙ u)ᗮ)

lemma mirrorMapEquiv_def (P : V ≃ₗᵢ[ℝ] W) (u : W) :
    mirrorMapEquiv P u = P.trans (Submodule.reflection (ℝ ∙ u)ᗮ) := rfl

@[simp, grind =] lemma mirrorMapEquiv_apply (P : V ≃ₗᵢ[ℝ] W) (u : W) (v : V) :
    mirrorMapEquiv P u v = Submodule.reflection (ℝ ∙ u)ᗮ (P v) := rfl

/-- `ProbabilityTheory.mirrorMapEquiv` reverses `P.symm u` to `-u`. -/
theorem mirrorMapEquiv_symm_apply (P : V ≃ₗᵢ[ℝ] W) (u : W) :
    mirrorMapEquiv P u (P.symm u) = -u := by
  simp [mirrorMapEquiv_apply, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
end MirrorIsometry

/-! ### Part 5: Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- Positive `[Nontrivial]` witness: synchronous coupling of the constant `0` process on `ℝ`
under `Measure.dirac 0` has coupling time `0`, is coalescent, and is successful. -/
theorem exists_successful_coalescent_coupling_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ X Y : ℝ≥0 → ℝ → ℝ,
      (∀ ω, couplingTime X Y ω = 0) ∧ IsCoalescent X Y ∧ IsSuccessfulCoupling μ X Y := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, fun _ _ ↦ (0 : ℝ), fun _ _ ↦ (0 : ℝ),
    fun ω ↦ couplingTime_self _ ω, isCoalescent_self _, ?_⟩
  simp [isSuccessfulCoupling_iff]

/-- Negative `[Nontrivial]` witness: separated constant paths `0` and `1` in `ℝ` under
`Measure.dirac 0` have coupling time `⊤` and fail `IsSuccessfulCoupling`. -/
theorem exists_not_isSuccessfulCoupling_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ X Y : ℝ≥0 → ℝ → ℝ,
      (∀ ω, couplingTime X Y ω = ⊤) ∧ ¬ IsSuccessfulCoupling μ X Y := by
  have htop : ∀ ω : ℝ, couplingTime (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ)) ω = ⊤ :=
    fun _ ↦ couplingTime_eq_top_iff.mpr fun _ _ ↦ zero_ne_one
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, fun _ _ ↦ (0 : ℝ), fun _ _ ↦ (1 : ℝ), htop, ?_⟩
  rw [isSuccessfulCoupling_iff]
  have hempty : {ω : ℝ | couplingTime (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ)) ω < ⊤} = ∅ := by
    ext ω; simp [htop ω]
  rw [hempty, measure_empty]; exact zero_ne_one

/-- Separation witness for coalescence: two paths on `ℝ` meeting only at `t = 1` have finite
coupling time `1` yet fail `IsCoalescent`. -/
theorem exists_not_isCoalescent_witness :
    ∃ X Y : ℝ≥0 → ℝ → ℝ, (∀ ω, couplingTime X Y ω = 1) ∧ ¬ IsCoalescent X Y := by
  classical
  let X : ℝ≥0 → ℝ → ℝ := fun _ _ ↦ 0
  let Y : ℝ≥0 → ℝ → ℝ := fun t _ ↦ if t = 1 then 0 else 1
  have hτ : ∀ ω, couplingTime X Y ω = 1 := fun _ ↦ by
    refine le_antisymm (couplingTime_le_of_eq (t := 1) zero_lt_one (by simp [X, Y]))
      (le_couplingTime_iff.mpr fun t _ heq ↦ ?_)
    by_cases ht : t = 1
    · subst ht; exact le_rfl
    · exfalso; simp [X, Y, ht] at heq
  refine ⟨X, Y, hτ, fun hcoal ↦ ?_⟩
  have h2 := hcoal 0 2 (by rw [hτ 0]; exact ENNReal.coe_lt_coe.mpr one_lt_two)
  simp [X, Y] at h2

/-- Positive and negative `[Nontrivial]` witnesses for `StartsAt`: the constant `0` process on `ℝ`
satisfies `StartsAt X 0` and fails `StartsAt X 1`. -/
theorem exists_startsAt_and_not_startsAt_witness :
    ∃ X : ℝ≥0 → ℝ → ℝ, StartsAt X 0 ∧ ¬ StartsAt X 1 := by
  refine ⟨fun _ _ ↦ (0 : ℝ), fun _ ↦ rfl, fun h1 ↦ ?_⟩
  have := h1 0
  norm_num at this

/-- Positive and negative `[Nontrivial]` witnesses for `IsProcessCoupling`: under `Measure.dirac 0`
on `ℝ`, constant processes `(0, 1)` couple `(δ₀, δ₁)` and fail to couple `(δ₀, δ₀)`. -/
theorem exists_isProcessCoupling_and_not_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ X Y : ℝ≥0 → ℝ → ℝ,
      IsProcessCoupling μ X Y (fun _ ↦ Measure.dirac 0) (fun _ ↦ Measure.dirac 1) ∧
      ¬ IsProcessCoupling μ X Y (fun _ ↦ Measure.dirac 0) (fun _ ↦ Measure.dirac 0) := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, fun _ _ ↦ (0 : ℝ), fun _ _ ↦ (1 : ℝ), ?_, ?_⟩
  · intro _
    constructor <;> rw [Measure.map_dirac' measurable_const]
  · intro h
    have hmap : Measure.dirac (1 : ℝ) = Measure.dirac (0 : ℝ) := by
      have h0 := (h 0).2
      rwa [Measure.map_dirac' measurable_const] at h0
    have hval := congrArg (fun ν : Measure ℝ ↦ ν ({1} : Set ℝ)) hmap
    simp at hval
end Witnesses

end ProbabilityTheory
