module

public import PaperLib.Probability.Control.SingularControlStep

/-!
# General-Obstacle Optimal Stopping Verification and Dyadic Telescoping Infrastructure

Shared dyadic-grid stopping-index, running-cost, fuel-sum, and dominated-convergence infrastructure
for unconditional verification lower bounds driven by a continuous filtered pre-Brownian motion $W$
(`TauCeti.Probability.IsFilteredPreBrownianReal`), together with the general-obstacle discounted
optimal stopping verification theorem.

## Main declarations

* `ProbabilityTheory.terminalObstacleCostENNReal` (`_def`, `_coe`, `_top`, `_zero`,
  `terminalObstacleCostENNReal_witness`): pathwise discounted terminal obstacle cost (`0` at `⊤`)
  and nontrivial `Bool` witness.
* `ProbabilityTheory.dyadicGridTime` (`_def`, `_zero`, `_top`, `_coe`, `_mono`, `_sub_succ`,
  `_le_T`), `ProbabilityTheory.dyadicGridAlive` (`_def`, `measurableSet_dyadicGridAlive`),
  `ProbabilityTheory.dyadicGridIdx` (`_def`, `dyadicGridIdx_spec`, `sum_dyadicGridAlive_eq`,
  `sum_setIntegral_dyadicGridAlive`): dyadic partition and discrete stopping-index API.
* `ProbabilityTheory.dyadicObsGridTerm` (`_def`, `integrable_dyadicObsGridTerm`),
  `ProbabilityTheory.dyadicRunSum` (`_def`), `ProbabilityTheory.dyadicFuelSum` (`_def`),
  `ProbabilityTheory.dyadic_running_step_integral_le`,
  `ProbabilityTheory.dyadic_finiteFuel_verification_of_telescoping`: dyadic cost approximations
  and limit passage from finite-horizon telescoping to `expectedFiniteFuelCostENNReal`.
* `ProbabilityTheory.obstacle_stopping_verification_le`: general-obstacle discounted optimal
  stopping verification lower bound over arbitrary stopping times `τ : Ω → WithTop ℝ≥0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Pathwise Terminal Obstacle Cost -/

section TerminalObstacle

/-- Pathwise extended-nonnegative discounted terminal cost for an obstacle `g : ℝ → ℝ`
(`0` when `τ = ⊤`). -/
def terminalObstacleCostENNReal {Ω : Type*} (α : ℝ) (g : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  match τ with
  | (t : ℝ≥0) => ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * g (Y t ω))
  | ⊤ => 0

theorem terminalObstacleCostENNReal_def {Ω : Type*} (α : ℝ) (g : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : WithTop ℝ≥0) (ω : Ω) :
    terminalObstacleCostENNReal α g Y τ ω = match τ with
      | (t : ℝ≥0) => ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * g (Y t ω)) | ⊤ => 0 := rfl

theorem terminalObstacleCostENNReal_coe {Ω : Type*} (α : ℝ) (g : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    terminalObstacleCostENNReal α g Y (t : WithTop ℝ≥0) ω =
      ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * g (Y t ω)) := rfl

@[simp] theorem terminalObstacleCostENNReal_top {Ω : Type*} (α : ℝ) (g : ℝ → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : terminalObstacleCostENNReal α g Y ⊤ ω = 0 := rfl

@[simp] theorem terminalObstacleCostENNReal_zero {Ω : Type*} (α : ℝ) (g : ℝ → ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    terminalObstacleCostENNReal α g Y 0 ω = ENNReal.ofReal (g (Y 0 ω)) := by
  rw [← WithTop.coe_zero, terminalObstacleCostENNReal_coe]; simp

/-- Non-degeneracy witness for `terminalObstacleCostENNReal` on `Bool`, separating positive
finite-time discounted evaluation from zero state and the `⊤` fallback `0`. -/
theorem terminalObstacleCostENNReal_witness :
    let Y : ℝ≥0 → Bool → ℝ := fun _ b ↦ if b then 2 else 0
    let g : ℝ → ℝ := fun z ↦ z ^ 2
    terminalObstacleCostENNReal 1 g Y ((1 : ℝ≥0) : WithTop ℝ≥0) true =
      ENNReal.ofReal (Real.exp (-1) * 4) ∧
    terminalObstacleCostENNReal 1 g Y ((1 : ℝ≥0) : WithTop ℝ≥0) false = 0 ∧
    terminalObstacleCostENNReal 1 g Y ⊤ true = 0 ∧
    terminalObstacleCostENNReal 1 g Y ((1 : ℝ≥0) : WithTop ℝ≥0) true ≠
      terminalObstacleCostENNReal 1 g Y ⊤ true := by
  refine ⟨by rw [terminalObstacleCostENNReal_coe]; norm_num,
    by rw [terminalObstacleCostENNReal_coe]; simp, rfl, ?_⟩
  rw [terminalObstacleCostENNReal_coe, terminalObstacleCostENNReal_top]
  simp only [↓reduceIte, NNReal.coe_one, mul_one, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

end TerminalObstacle

/-! ### Dyadic Grid, Stopping Index, and Pathwise Convergence API -/

section DyadicGrid
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma tendsto_div_two_pow_zero (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / (2 ^ n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simpa [div_eq_mul_inv, inv_pow] using h.const_mul a

private lemma verification_pass_limit {α lam delta x c v : ℝ} {target : ℝ≥0∞}
    {rem : ℕ → ℕ → ℝ} {tailT : ℕ → ℝ} (hα : 0 < α)
    (hbound : ∀ {T : ℕ}, 0 < T → ∀ n, ENNReal.ofReal v ≤
      target + ENNReal.ofReal (rem T n) + ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))))
    (htend_n : ∀ {T : ℕ}, 0 < T → Tendsto (rem T) atTop (𝓝 (tailT T)))
    (htail : ∀ {T : ℕ}, 0 < T →
      tailT T ≤ Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2))) :
    ENNReal.ofReal v ≤ target := by
  let bd : ℕ → ℝ := fun T ↦ Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2))
  have hfin : ∀ {T : ℕ}, 0 < T → ENNReal.ofReal v ≤ target + ENNReal.ofReal (bd T) :=
      fun {T} hT ↦ by
    have herr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa using (tendsto_div_two_pow_zero ((T : ℝ) ^ 2)).const_mul lam)
    have hrhs := ((tendsto_const_nhds (x := target)).add
      ((ENNReal.continuous_ofReal.tendsto _).comp (htend_n hT))).add herr
    rw [add_zero] at hrhs
    exact (ge_of_tendsto hrhs (Eventually.of_forall (hbound hT))).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (htail hT)))
  have hnat := tendsto_natCast_atTop_atTop.const_mul_atTop hα
  have h0e : Tendsto (fun T : ℕ ↦ Real.exp (-α * (T : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hnat)).congr fun T ↦ by
      simp only [Function.comp_apply, neg_mul]
  have h1e : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.exp (-α * (T : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_apply, pow_one] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hnat).const_mul α⁻¹).congr
        fun T ↦ by simp only [Function.comp_apply, pow_one]; field_simp [hα.ne']
  have htr : Tendsto bd atTop (𝓝 0) := by
    have hsum := (h0e.const_mul (3 * delta * (x ^ 2 + c ^ 2))).add (h1e.const_mul (3 * delta))
    rw [mul_zero, mul_zero, add_zero] at hsum; exact hsum.congr fun T ↦ by dsimp [bd]; ring
  have htend := (tendsto_const_nhds (x := target)).add (by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htr)
  rw [add_zero] at htend
  exact ge_of_tendsto htend (eventually_gt_atTop 0 |>.mono fun _ hT ↦ hfin hT)

/-- The `k`-th grid point `k * T / 2 ^ n` of the level-`n` dyadic partition of `[0, T]`. -/
def dyadicGridTime (T n k : ℕ) : ℝ≥0 := ((k * T : ℕ) : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0)

theorem dyadicGridTime_def (T n k : ℕ) :
    dyadicGridTime T n k = ((k * T : ℕ) : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0) := rfl

@[simp] theorem dyadicGridTime_zero (T n : ℕ) : dyadicGridTime T n 0 = 0 := by simp [dyadicGridTime]

@[simp] theorem dyadicGridTime_top (T n : ℕ) : dyadicGridTime T n (2 ^ n) = (T : ℝ≥0) := by
  simp only [dyadicGridTime, Nat.cast_mul]; exact mul_div_cancel_left₀ (T : ℝ≥0) (by positivity)

theorem dyadicGridTime_coe (T n k : ℕ) :
    (dyadicGridTime T n k : ℝ) = (k : ℝ) * (T : ℝ) / (2 ^ n : ℝ) := by simp [dyadicGridTime]

theorem dyadicGridTime_mono (T n : ℕ) : Monotone (dyadicGridTime T n) := fun _ _ hij ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right T hij)) (by positivity)

theorem dyadicGridTime_sub_succ (T n k : ℕ) :
    (dyadicGridTime T n (k + 1) : ℝ) - (dyadicGridTime T n k : ℝ) = (T : ℝ) / (2 ^ n : ℝ) := by
  simp only [dyadicGridTime_coe, Nat.cast_add, Nat.cast_one]; ring

theorem dyadicGridTime_le_T {T n k : ℕ} (hk : k ≤ 2 ^ n) : dyadicGridTime T n k ≤ (T : ℝ≥0) :=
  (dyadicGridTime_mono T n hk).trans_eq (dyadicGridTime_top T n)

/-- Event `{ω | dyadicGridTime T n k < τ ω}` that `τ` is strictly alive at grid point `k`. -/
def dyadicGridAlive (τ : Ω → WithTop ℝ≥0) (T n k : ℕ) : Set Ω :=
  {ω | (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω}

theorem dyadicGridAlive_def (τ : Ω → WithTop ℝ≥0) (T n k : ℕ) :
    dyadicGridAlive τ T n k = {ω | (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω} := rfl

/-- The alive event `dyadicGridAlive τ T n k` is `ℱ (dyadicGridTime T n k)`-measurable. -/
theorem measurableSet_dyadicGridAlive {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (T n k : ℕ) : MeasurableSet[ℱ (dyadicGridTime T n k)] (dyadicGridAlive τ T n k) := by
  have heq : dyadicGridAlive τ T n k = {ω | τ ω ≤ (dyadicGridTime T n k : WithTop ℝ≥0)}ᶜ := by
    ext ω; simp only [dyadicGridAlive, mem_compl_iff, mem_ofPred_eq, not_le]
  rw [heq]; exact (hτ.measurableSet_le (dyadicGridTime T n k)).compl

/-- Discrete stopping index `∑ k < 2 ^ n, 1_{dyadicGridTime T n k < τ ω}` counting active dyadic
intervals prior to `τ`. -/
def dyadicGridIdx (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) : ℕ := by
  classical exact ∑ k ∈ Finset.range (2 ^ n),
    if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then 1 else 0

theorem dyadicGridIdx_def (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    dyadicGridIdx τ T n ω = by
      classical exact ∑ k ∈ Finset.range (2 ^ n),
        if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then 1 else 0 := rfl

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

/-- Bound `dyadicGridIdx τ T n ω ≤ 2 ^ n` and characterization `k < dyadicGridIdx τ T n ω ↔
dyadicGridTime T n k < τ ω` for `k < 2 ^ n`. -/
theorem dyadicGridIdx_spec (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    dyadicGridIdx τ T n ω ≤ 2 ^ n ∧ ∀ k < 2 ^ n,
      k < dyadicGridIdx τ T n ω ↔ (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω := by
  classical exact antitone_count_lt_iff (fun _ _ hij h ↦
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (dyadicGridTime_mono T n hij)) h) (2 ^ n)

/-- Rewriting a dyadic sum gated by `dyadicGridTime T n k < τ ω` as a prefix sum up to
`dyadicGridIdx τ T n ω`. -/
theorem sum_dyadicGridAlive_eq (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ n),
        (if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then a k else 0) =
      ∑ k ∈ Finset.range (dyadicGridIdx τ T n ω), a k := by
  obtain ⟨hle, hiff⟩ := dyadicGridIdx_spec τ T n ω
  have h1 : ∑ k ∈ Finset.range (2 ^ n),
      (if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then a k else 0) =
      ∑ k ∈ Finset.range (2 ^ n), (if k < dyadicGridIdx τ T n ω then a k else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      by_cases h : k < dyadicGridIdx τ T n ω
      · rw [ite_eq_left ((hiff k (Finset.mem_range.mp hk)).mp h), ite_eq_left h]
      · rw [ite_eq_right (mt (hiff k (Finset.mem_range.mp hk)).mpr h), ite_eq_right h]
  rw [h1, ← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hle, h⟩⟩

/-- Interchanging a finite sum of set integrals over `dyadicGridAlive τ T n k` with the integral
of the gated pointwise sum. -/
theorem sum_setIntegral_dyadicGridAlive {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (T n : ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) P ∧
    ∑ k ∈ Finset.range (2 ^ n), ∫ ω in dyadicGridAlive τ T n k, f k ω ∂P =
      ∫ ω, ∑ k ∈ Finset.range (2 ^ n),
        (if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) ∂P := by
  have hAk : ∀ k, MeasurableSet (dyadicGridAlive τ T n k) := fun k ↦
    ℱ.le _ _ (measurableSet_dyadicGridAlive hτ T n k)
  have hind : ∀ k, (fun ω ↦ if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) =
      (dyadicGridAlive τ T n k).indicator (f k) := fun k ↦ by
    ext ω; by_cases h : (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω
    · rw [ite_eq_left h, Set.indicator_of_mem h]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  have hint : ∀ k, Integrable
      (fun ω ↦ if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then f k ω else 0) P :=
    fun k ↦ by rw [hind k]; exact (hf k).indicator (hAk k)
  refine ⟨integrable_finsetSum _ fun k _ ↦ hint k, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hind k, integral_indicator (hAk k)]

private lemma measurable_eval_gridIdx {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (T n : ℕ) {F : ℕ → Ω → ℝ} (hF : ∀ k ≤ 2 ^ n, Measurable (F k)) :
    Measurable (fun ω ↦ F (dyadicGridIdx τ T n ω) ω) := by
  classical
  have hm_idx : Measurable (dyadicGridIdx τ T n) := Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (ℱ.le _ _ (measurableSet_dyadicGridAlive hτ T n k))
      measurable_const measurable_const
  have hrew : (fun ω ↦ F (dyadicGridIdx τ T n ω) ω) = fun ω ↦
      ∑ k ∈ Finset.range (2 ^ n + 1), if dyadicGridIdx τ T n ω = k then F k ω else 0 := by
    ext ω; rw [Finset.sum_ite_eq (Finset.range (2 ^ n + 1)) (dyadicGridIdx τ T n ω) (F · ω),
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (dyadicGridIdx_spec τ T n ω).1))]
  rw [hrew]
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
    cappedTime τ T ω ≤ dyadicGridTime T n (dyadicGridIdx τ T n ω) := by
  obtain ⟨hidx, hiff⟩ := dyadicGridIdx_spec τ T n ω
  rcases eq_or_lt_of_le hidx with htop | hlt
  · rw [htop, dyadicGridTime_top]; exact cappedTime_le_T τ T ω
  · have hle : τ ω ≤ (dyadicGridTime T n (dyadicGridIdx τ T n ω) : WithTop ℝ≥0) :=
      not_lt.mp <| by rw [← hiff _ hlt]; exact lt_irrefl _
    cases h : τ ω with
    | top => rw [h] at hle; exact absurd hle (WithTop.coe_lt_top _).not_ge
    | coe r =>
      rw [h, WithTop.coe_le_coe] at hle; simp only [cappedTime, h]
      exact (min_le_left r _).trans hle

private lemma tendsto_gridTime_gridIdx (τ : Ω → WithTop ℝ≥0) (T : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ dyadicGridTime T n (dyadicGridIdx τ T n ω)) atTop
      (𝓝[≥] cappedTime τ T ω) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ cappedTime_le_gridTime_gridIdx τ T n ω⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_div_two_pow_zero (T : ℝ)))
    (fun n ↦ NNReal.coe_le_coe.mpr (cappedTime_le_gridTime_gridIdx τ T n ω)) fun n ↦ ?_
  rcases eq_or_ne (dyadicGridIdx τ T n ω) 0 with h0 | hne
  · rw [h0, dyadicGridTime_zero]; positivity
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    obtain ⟨hidx, hiff⟩ := dyadicGridIdx_spec τ T n ω
    have hj_lt : j < 2 ^ n := lt_of_lt_of_le (hj ▸ Nat.lt_succ_self j) hidx
    have hlt_tau := (hiff j hj_lt).mp (hj ▸ Nat.lt_succ_self j)
    have hj_le : dyadicGridTime T n j ≤ cappedTime τ T ω := by
      cases h : τ ω with
      | top => simp only [cappedTime, h]; exact dyadicGridTime_le_T hj_lt.le
      | coe r =>
        rw [h, WithTop.coe_lt_coe] at hlt_tau; simp only [cappedTime, h]
        exact le_min hlt_tau.le (dyadicGridTime_le_T hj_lt.le)
    rw [hj]; linarith [dyadicGridTime_sub_succ T n j, NNReal.coe_le_coe.mpr hj_le]

/-- Discounted terminal obstacle evaluation at `dyadicGridTime T n (dyadicGridIdx τ T n ω)`. -/
def dyadicObsGridTerm (α : ℝ) (g : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-α * (dyadicGridTime T n (dyadicGridIdx τ T n ω) : ℝ)) *
    g (Y (dyadicGridTime T n (dyadicGridIdx τ T n ω)) ω)

theorem dyadicObsGridTerm_def (α : ℝ) (g : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    dyadicObsGridTerm α g Y τ T n ω =
      Real.exp (-α * (dyadicGridTime T n (dyadicGridIdx τ T n ω) : ℝ)) *
        g (Y (dyadicGridTime T n (dyadicGridIdx τ T n ω)) ω) := rfl

/-- Left-point dyadic Riemann sum approximating the discounted running quadratic cost up to `τ`. -/
def dyadicRunSum (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
    (∫ u in (dyadicGridTime T n k : ℝ)..(dyadicGridTime T n (k + 1) : ℝ),
      Real.exp (-α * u)) * lam * Y (dyadicGridTime T n k) ω ^ 2 else 0

theorem dyadicRunSum_def (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T n : ℕ) (ω : Ω) :
    dyadicRunSum α lam Y τ T n ω =
      ∑ k ∈ Finset.range (2 ^ n), if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
        (∫ u in (dyadicGridTime T n k : ℝ)..(dyadicGridTime T n (k + 1) : ℝ),
          Real.exp (-α * u)) * lam * Y (dyadicGridTime T n k) ω ^ 2 else 0 := rfl

/-- Right-point dyadic Riemann–Stieltjes sum approximating the discounted fuel expenditure of a
Stieltjes control coordinate `f` up to `τ`. -/
def dyadicFuelSum (α : ℝ) (f : Ω → StieltjesFunction ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (T n : ℕ) (ω : Ω) : ℝ :=
  f ω 0 + ∑ k ∈ Finset.range (2 ^ n), if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
    Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) *
      (f ω (dyadicGridTime T n (k + 1)) - f ω (dyadicGridTime T n k)) else 0

theorem dyadicFuelSum_def (α : ℝ) (f : Ω → StieltjesFunction ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    dyadicFuelSum α f τ T n ω =
      f ω 0 + ∑ k ∈ Finset.range (2 ^ n),
        if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
          Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) *
            (f ω (dyadicGridTime T n (k + 1)) - f ω (dyadicGridTime T n k)) else 0 := rfl

/-- Integrability of `dyadicObsGridTerm` for a continuous nonnegative quadratically bounded
obstacle `g` along a controlled finite-fuel trajectory. -/
theorem integrable_dyadicObsGridTerm {W : ℝ≥0 → Ω → ℝ} {α delta x c : ℝ}
    {g : ℝ → ℝ} {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hα : 0 ≤ α) (hdelta : 0 ≤ delta)
    (hg_cont : Continuous g) (hg_nn : ∀ z, 0 ≤ g z) (hg_quad : ∀ z, g z ≤ delta * z ^ 2)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) (T n : ℕ) :
    Integrable (dyadicObsGridTerm α g (controlledPosition x W ξPos ξNeg) τ T n) P := by
  let Y := controlledPosition x W ξPos ξNeg; let t := dyadicGridTime T n
  refine (integrable_finsetSum (Finset.range (2 ^ n + 1)) fun k _ ↦
    (integrable_controlledPosition_sq (x := x) hW hξ (t k)).const_mul delta).mono'
    (measurable_eval_gridIdx hτ T n (F := fun k ω ↦ Real.exp (-α * (t k : ℝ)) * g (Y (t k) ω))
      fun k _ ↦ measurable_const.mul (hg_cont.measurable.comp
        ((adapted_controlledPosition hW.adapted hξ _).mono (ℱ.le _) le_rfl))
    ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp only [dyadicObsGridTerm]; set s := t (dyadicGridIdx τ T n ω)
  have he : Real.exp (-α * (s : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg s])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn _))]
  exact ((mul_le_mul he (hg_quad _) (hg_nn _) zero_le_one).trans_eq (one_mul _)).trans
    (Finset.single_le_sum (f := fun k ↦ delta * Y (t k) ω ^ 2)
      (fun k _ ↦ mul_nonneg hdelta (sq_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (dyadicGridIdx_spec τ T n ω).1)))

/-- Bounds the one-step running-cost integral over `[dyadicGridTime T n k, dyadicGridTime T n
(k + 1)]` by the left-point discounted integral plus the quadratic mesh error
`lam * (T / 2 ^ n) ^ 2`. -/
theorem dyadic_running_step_integral_le [IsProbabilityMeasure P] {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 ≤ lam) (T n k : ℕ) {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) :
    let t1 := dyadicGridTime T n k; let t2 := dyadicGridTime T n (k + 1)
    lam * ∫ ω in A, (∫ u in (t1 : ℝ)..(t2 : ℝ),
        Real.exp (-α * u) * (f ω ^ 2 + (u - (t1 : ℝ)))) ∂P ≤
      (∫ ω in A, (∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u)) * lam * f ω ^ 2 ∂P) +
      lam * ((T : ℝ) / (2 ^ n : ℝ)) ^ 2 := by
  intro t1 t2
  have ht : t1 ≤ t2 := dyadicGridTime_mono T n (Nat.le_succ k)
  set hstep := (t2 : ℝ) - (t1 : ℝ)
  let ce := ∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u)
  let cerr := ∫ u in (t1 : ℝ)..(t2 : ℝ), Real.exp (-α * u) * (u - (t1 : ℝ))
  have hcerr : cerr ≤ hstep ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (NNReal.coe_le_coe.mpr ht)
      ((by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-α * u) * (u - (t1 : ℝ))).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := hstep)) fun u hu ↦ by
      have he : Real.exp (-α * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hu.1, NNReal.coe_nonneg t1])
      exact (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu.1)).trans (by linarith [hu.2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    calc cerr ≤ hstep * hstep := by simpa [cerr, hstep] using hm
      _ = hstep ^ 2 := (sq hstep).symm
  have hsp : ∀ ω, ∫ u in (t1 : ℝ)..(t2 : ℝ),
      Real.exp (-α * u) * (f ω ^ 2 + (u - (t1 : ℝ))) = ce * f ω ^ 2 + cerr := fun ω ↦ by
    have hfn : (fun u : ℝ ↦ Real.exp (-α * u) * (f ω ^ 2 + (u - (t1 : ℝ)))) =
        fun u ↦ Real.exp (-α * u) * f ω ^ 2 + Real.exp (-α * u) * (u - (t1 : ℝ)) := by
      ext u; ring
    rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const]
  simp_rw [hsp]
  rw [integral_add (hf.const_mul ce).integrableOn (integrableOn_const (by simp)),
    mul_add, setIntegral_const, smul_eq_mul, ← integral_const_mul]
  have h1 : ∫ ω in A, lam * (ce * f ω ^ 2) ∂P = ∫ ω in A, ce * lam * f ω ^ 2 ∂P :=
    setIntegral_congr_fun hA fun _ _ ↦ by ring
  have hcerr_nn : 0 ≤ cerr := intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr ht)
    fun _ hu ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hu.1)
  have hP_le : P.real A ≤ 1 := by
    rw [← probReal_univ (μ := P)]; exact measureReal_mono (subset_univ _)
  have h2 : lam * (P.real A * cerr) ≤ lam * hstep ^ 2 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hP_le hcerr_nn).trans (by rw [one_mul]; exact hcerr)) hlam
  rw [← dyadicGridTime_sub_succ T n k]; linarith

private def floorIdx (T n : ℕ) (u : ℝ) : ℕ := Nat.floor (u * (2 ^ n : ℝ) / (T : ℝ))

private def runStepIntegrand (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) (u : ℝ) : ℝ :=
  if (dyadicGridTime T n (floorIdx T n u) : WithTop ℝ≥0) < τ ω then
    Real.exp (-α * u) * lam * Y (dyadicGridTime T n (floorIdx T n u)) ω ^ 2 else 0

private lemma dyadicRunSum_nonneg {α lam : ℝ} (hlam : 0 ≤ lam) {Y : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (T n : ℕ) (ω : Ω) : 0 ≤ dyadicRunSum α lam Y τ T n ω :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr
        (dyadicGridTime_mono T n (Nat.le_succ k))) fun _ _ ↦ (Real.exp_pos _).le) hlam)
        (sq_nonneg _)
    · exact le_rfl

private lemma dyadicFuelSum_nonneg (α : ℝ) {f : Ω → StieltjesFunction ℝ≥0}
    (hf0 : ∀ ω, 0 ≤ f ω 0) (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    0 ≤ dyadicFuelSum α f τ T n ω :=
  add_nonneg (hf0 ω) <| Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr ((f ω).mono (dyadicGridTime_mono T n (Nat.le_succ k))))
    · exact le_rfl

private lemma ofReal_dyadicFuelSum_le {α : ℝ} (hα : 0 ≤ α) {f : Ω → StieltjesFunction ℝ≥0}
    (hf0 : ∀ ω, 0 ≤ f ω 0) (τ : Ω → WithTop ℝ≥0) (T n : ℕ) (ω : Ω) :
    ENNReal.ofReal (dyadicFuelSum α f τ T n ω) ≤
      stieltjesDiscountedCostENNReal α (f ω) (τ ω) +
      ENNReal.ofReal (f ω (dyadicGridTime T n (dyadicGridIdx τ T n ω)) -
        f ω (cappedTime τ T ω)) := by
  have hrew : dyadicFuelSum α f τ T n ω = f ω 0 + ∑ k ∈ Finset.range (dyadicGridIdx τ T n ω),
      Real.exp (-α * (dyadicGridTime T n (k + 1) : ℝ)) *
        (f ω (dyadicGridTime T n (k + 1)) - f ω (dyadicGridTime T n k)) := by
    dsimp only [dyadicFuelSum]; congr 1; exact sum_dyadicGridAlive_eq τ T n ω _
  rw [hrew]
  exact (ofReal_sum_le_stieltjesDiscountedCostENNReal hα (hf0 ω) (dyadicGridTime_mono T n)
    (dyadicGridTime_zero T n) le_rfl).trans ((stieltjesDiscountedCostENNReal_le_add_diff hα (f ω)
      (cappedTime_le_gridTime_gridIdx τ T n ω)).trans
      (add_le_add (stieltjesDiscountedCostENNReal_mono α (f ω) (cappedTime_coe_le_tau τ T ω))
        le_rfl))

private lemma floorIdx_bounds {T n : ℕ} (hT : 0 < T) {u : ℝ} (hu0 : 0 ≤ u) (huT : u < (T : ℝ)) :
    floorIdx T n u < 2 ^ n ∧ (dyadicGridTime T n (floorIdx T n u) : ℝ) ≤ u ∧
      u - (T : ℝ) / (2 ^ n : ℝ) < (dyadicGridTime T n (floorIdx T n u) : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hq_nn : 0 ≤ u * (2 ^ n : ℝ) / (T : ℝ) := by positivity
  refine ⟨by rw [floorIdx, Nat.floor_lt hq_nn, div_lt_iff₀ hTpos]
             simp only [Nat.cast_pow, Nat.cast_ofNat]; nlinarith,
    by rw [dyadicGridTime_coe, div_le_iff₀ h2pos]; dsimp only [floorIdx]
       linarith [(le_div_iff₀ hTpos).mp (Nat.floor_le hq_nn)],
    by rw [dyadicGridTime_coe, lt_div_iff₀ h2pos]; dsimp only [floorIdx]
       have hfl := (div_lt_iff₀ hTpos).mp (Nat.lt_floor_add_one (u * (2 ^ n : ℝ) / (T : ℝ)))
       have : (u - (T : ℝ) / (2 ^ n : ℝ)) * (2 ^ n : ℝ) = u * (2 ^ n : ℝ) - (T : ℝ) := by
         field_simp [h2pos.ne']
       linarith⟩

private lemma runSum_eq_setIntegral (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) {T : ℕ} (hT : 0 < T) (n : ℕ) (ω : Ω) :
    dyadicRunSum α lam Y τ T n ω =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), runStepIntegrand α lam Y τ T n ω u := by
  let g := runStepIntegrand α lam Y τ T n ω; let t := fun k ↦ (dyadicGridTime T n k : ℝ)
  have hfl_eq : ∀ k {u : ℝ}, u ∈ Ico (t k) (t (k + 1)) → floorIdx T n u = k := by
    intro k u hu
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [floorIdx, Nat.floor_eq_iff (by have := (NNReal.coe_nonneg _).trans hu.1; positivity)]
    simp only [t, dyadicGridTime_coe, Nat.cast_add, Nat.cast_one] at hu
    exact ⟨(le_div_iff₀ hTpos).mpr (by linarith [(div_le_iff₀ h2pos).mp hu.1]),
      (div_lt_iff₀ hTpos).mpr (by linarith [(lt_div_iff₀ h2pos).mp hu.2])⟩
  have hpiece : ∀ k : ℕ, IntegrableOn g (Ico (t k) (t (k + 1))) volume ∧
      ∫ u in Ico (t k) (t (k + 1)), g u =
        if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
          (∫ u in (t k)..(t (k + 1)), Real.exp (-α * u)) * lam *
            Y (dyadicGridTime T n k) ω ^ 2 else 0 := fun k ↦ by
    let f : ℝ → ℝ := fun u ↦ if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
      Real.exp (-α * u) * lam * Y (dyadicGridTime T n k) ω ^ 2 else 0
    have heq_on : Set.EqOn g f (Ico (t k) (t (k + 1))) :=
      fun u hu ↦ by simp only [g, f, runStepIntegrand, hfl_eq k hu]
    have hci : IntegrableOn f (Ico (t k) (t (k + 1))) volume := by
      by_cases h : (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω
      · simp only [f, ite_eq_left h]
        exact ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-α * u) * lam *
          Y (dyadicGridTime T n k) ω ^ 2).continuousOn.integrableOn_Icc).mono_set
            Ico_subset_Icc_self
      · simp only [f, ite_eq_right h]; exact integrableOn_zero
    refine ⟨hci.congr_fun heq_on.symm measurableSet_Ico, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ico heq_on]
    by_cases h : (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω
    · simp only [f, ite_eq_left h]
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (NNReal.coe_le_coe.mpr (dyadicGridTime_mono T n (Nat.le_succ k)))]
      simp_rw [mul_assoc, intervalIntegral.integral_mul_const]; rfl
    · simp only [f, ite_eq_right h, integral_zero]
  have hind : ∀ m : ℕ, IntegrableOn g (Ico (0 : ℝ) (t m)) volume ∧
      ∫ u in Ico (0 : ℝ) (t m), g u =
        ∑ k ∈ Finset.range m, if (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω then
          (∫ u in (t k)..(t (k + 1)), Real.exp (-α * u)) * lam *
            Y (dyadicGridTime T n k) ω ^ 2 else 0 := fun m ↦ by
    induction m with
    | zero => simp [t, dyadicGridTime_zero]
    | succ m ih =>
      rw [← Set.Ico_union_Ico_eq_Ico (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.mpr (dyadicGridTime_mono T n (Nat.le_succ m)))]
      exact ⟨ih.1.union (hpiece m).1, by
        rw [setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico ih.1 (hpiece m).1,
          Finset.sum_range_succ, ih.2, (hpiece m).2]⟩
  have hfin := (hind (2 ^ n)).2
  simp only [t, dyadicGridTime_top, NNReal.coe_natCast] at hfin
  rw [integral_Ico_eq_integral_Ioc] at hfin; exact hfin.symm

private lemma tendsto_runSum_pathwise {α lam x c : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {W : ℝ≥0 → Ω → ℝ} {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} {T : ℕ} (hT : 0 < T) {ω : Ω}
    (hcont : Continuous (fun t ↦ W t ω)) (hpos0 : 0 ≤ ξPos ω 0) (hneg0 : 0 ≤ ξNeg ω 0)
    (hfuel : ∀ t : ℝ≥0, ξPos ω t + ξNeg ω t ≤ c)
    {B : ℝ} (hB : ∀ t ≤ (T : ℝ≥0), W t ω ^ 2 ≤ B) :
    let Y := controlledPosition x W ξPos ξNeg; let cT := cappedTime τ T ω
    Tendsto (fun n ↦ dyadicRunSum α lam Y τ T n ω) atTop
      (𝓝 (runningQuadraticCostENNReal α lam Y (cT : WithTop ℝ≥0) ω).toReal) ∧
    ENNReal.ofReal (runningQuadraticCostENNReal α lam Y (cT : WithTop ℝ≥0) ω).toReal =
      runningQuadraticCostENNReal α lam Y (cT : WithTop ℝ≥0) ω ∧
    ∀ n, |dyadicRunSum α lam Y τ T n ω| ≤ (T : ℝ) * (lam * (3 * (x ^ 2 + B + c ^ 2))) := by
  intro Y cT; let tN := fun n u ↦ dyadicGridTime T n (floorIdx T n u)
  let f : ℝ → ℝ := fun u ↦ Real.exp (-α * u) * lam * Y u.toNNReal ω ^ 2
  have hM : ∀ t ≤ (T : ℝ≥0), Y t ω ^ 2 ≤ 3 * (x ^ 2 + B + c ^ 2) := fun t ht ↦ by
    have hp := hpos0.trans ((ξPos ω).mono (bot_le : (0 : ℝ≥0) ≤ t))
    have hn := hneg0.trans ((ξNeg ω).mono (bot_le : (0 : ℝ≥0) ≤ t))
    exact (controlledPosition_sq_le (c := c) (abs_le.mpr ⟨by linarith [hfuel t],
      by linarith [hfuel t]⟩)).trans (by linarith [hB t ht])
  set Cbound : ℝ := lam * (3 * (x ^ 2 + B + c ^ 2))
  have hB_nn : 0 ≤ B := (sq_nonneg (W 0 ω)).trans (hB 0 (bot_le : (0 : ℝ≥0) ≤ _))
  have hneT_ae : ∀ᵐ u : ℝ ∂volume, u ≠ (T : ℝ) := by rw [ae_iff]; simp
  have hstep_le : ∀ n, ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ‖runStepIntegrand α lam Y τ T n ω u‖ ≤ Cbound := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hneT_ae] with u hu hneT
    have hfl := (floorIdx_bounds (n := n) hT hu.1.le (lt_of_le_of_ne hu.2 hneT)).1
    dsimp only [runStepIntegrand]; split_ifs
    · have hexp : Real.exp (-α * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ 1 * lam * (3 * (x ^ 2 + B + c ^ 2)) := by
            gcongr; exact hM _ (dyadicGridTime_le_T hfl.le)
        _ = Cbound := by ring
    · rw [norm_zero]; positivity
  have hstep_meas : ∀ n, AEStronglyMeasurable (runStepIntegrand α lam Y τ T n ω)
      (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := fun n ↦ by
    have hm_fl : Measurable (floorIdx T n) :=
      (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h ↦ Nat.floor_mono h).measurable.comp
        ((measurable_id.mul_const _).div_const _)
    have hset : MeasurableSet {u : ℝ | (tN n u : WithTop ℝ≥0) < τ ω} := by
      cases h : τ ω with
      | top => simp only [WithTop.coe_lt_top]; exact MeasurableSet.univ
      | coe r =>
        simp only [WithTop.coe_lt_coe]
        exact ((measurable_from_nat (f := dyadicGridTime T n)).comp hm_fl) measurableSet_Iio
    exact (Measurable.ite hset
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul_const lam)
        |>.mul (((measurable_from_nat (f := fun k ↦ Y (dyadicGridTime T n k) ω)).comp
          hm_fl).pow_const 2)) measurable_const).aestronglyMeasurable
  have hae_lim : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      Tendsto (fun n ↦ runStepIntegrand α lam Y τ T n ω u) atTop
        (𝓝 (if u ≤ (cT : ℝ) then f u else 0)) := by
    have hm1 : Monotone (fun v : ℝ ↦ ξPos ω v.toNNReal) :=
      fun _ _ h ↦ (ξPos ω).mono (Real.toNNReal_le_toNNReal h)
    have hm2 : Monotone (fun v : ℝ ↦ ξNeg ω v.toNNReal) :=
      fun _ _ h ↦ (ξNeg ω).mono (Real.toNNReal_le_toNNReal h)
    have hbad := ((hm1.countable_not_continuousAt.union hm2.countable_not_continuousAt).union
      (Set.countable_singleton (cT : ℝ))).union (Set.countable_singleton (T : ℝ))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (hbad.ae_notMem volume)] with u hu hgood
    have hcpos : ContinuousAt (fun v : ℝ ↦ ξPos ω v.toNNReal) u :=
      by_contra fun hc ↦ hgood (Or.inl (Or.inl (Or.inl hc)))
    have hcneg : ContinuousAt (fun v : ℝ ↦ ξNeg ω v.toNNReal) u :=
      by_contra fun hc ↦ hgood (Or.inl (Or.inl (Or.inr hc)))
    have hne_cap : u ≠ (cT : ℝ) := fun heq ↦ hgood (Or.inl (Or.inr heq))
    have hu_lt : u < (T : ℝ) := lt_of_le_of_ne hu.2 fun heq ↦ hgood (Or.inr heq)
    have htend_r : Tendsto (fun n ↦ (tN n u : ℝ)) atTop (𝓝 u) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub (tendsto_div_two_pow_zero (T : ℝ)))
        tendsto_const_nhds (fun n ↦ (floorIdx_bounds hT hu.1.le hu_lt).2.2.le)
        (fun n ↦ (floorIdx_bounds hT hu.1.le hu_lt).2.1)
    have htend_nn : Tendsto (fun n ↦ tN n u) atTop (𝓝 u.toNNReal) := by
      rw [← NNReal.tendsto_coe, Real.coe_toNNReal u hu.1.le]; exact htend_r
    have htend_Y : Tendsto (fun n ↦ Y (tN n u) ω) atTop (𝓝 (Y u.toNNReal ω)) :=
      ((tendsto_const_nhds.add (hcont.continuousAt.tendsto.comp htend_nn)).add
        ((hcpos.tendsto.comp htend_r).congr fun _ ↦ by simp [Real.toNNReal_coe])).sub
        ((hcneg.tendsto.comp htend_r).congr fun _ ↦ by simp [Real.toNNReal_coe])
    rcases lt_or_gt_of_ne hne_cap with hlt_cap | hgt_cap
    · have hif : ∀ n, (tN n u : WithTop ℝ≥0) < τ ω := fun n ↦
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp
          ((floorIdx_bounds hT hu.1.le hu_lt).2.1.trans_lt hlt_cap))) (cappedTime_coe_le_tau τ T ω)
      simp only [ite_eq_left hlt_cap.le, runStepIntegrand, f]
      exact (tendsto_const_nhds.mul (htend_Y.pow 2)).congr fun n ↦ by
        simp only [tN, ite_eq_left (hif n)]
    · have htau_eq : τ ω = (cT : WithTop ℝ≥0) := by
        cases h : τ ω with
        | top => simp only [cT, cappedTime, h, NNReal.coe_natCast] at hgt_cap; linarith
        | coe r =>
          have hr_lt : r < (T : ℝ≥0) := by
            by_contra hge; push Not at hge
            simp only [cT, cappedTime, h, min_eq_right hge, NNReal.coe_natCast] at hgt_cap; linarith
          simp only [cT, cappedTime, h, min_eq_left hr_lt.le]
      simp only [ite_eq_right hgt_cap.not_ge]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [htend_r.eventually (Ioi_mem_nhds hgt_cap)] with n hn
      have hnot : ¬ (tN n u : WithTop ℝ≥0) < τ ω := by
        rw [htau_eq, WithTop.coe_lt_coe, not_lt, ← NNReal.coe_le_coe]; exact le_of_lt hn
      simp only [runStepIntegrand, show ¬ (dyadicGridTime T n (floorIdx T n u) : WithTop ℝ≥0) < τ ω
        from hnot, ↓reduceIte]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ Cbound)
    hstep_meas (integrableOn_const (by simp)) hstep_le hae_lim
  have hlim_eq : ∫ u in Ioc (0 : ℝ) (T : ℝ), (if u ≤ (cT : ℝ) then f u else 0) =
      ∫ u in Ioc (0 : ℝ) (cT : ℝ), f u := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]; congr 1
    ext u
    have hsub : Ioc (0 : ℝ) (cT : ℝ) ⊆ Ioc (0 : ℝ) (T : ℝ) :=
      fun _ hz ↦ ⟨hz.1, hz.2.trans (by exact_mod_cast cappedTime_le_T τ T ω)⟩
    by_cases h1 : u ∈ Ioc (0 : ℝ) (T : ℝ)
    · by_cases h2 : u ≤ (cT : ℝ)
      · simp [h1, h2, mem_Ioc.mpr ⟨h1.1, h2⟩]
      · simp [h1, h2, show u ∉ Ioc (0 : ℝ) (cT : ℝ) from fun hu ↦ h2 hu.2]
    · simp [h1, show u ∉ Ioc (0 : ℝ) (cT : ℝ) from fun hu ↦ h1 (hsub hu)]
  have hY_meas_u : Measurable (fun u : ℝ ↦ Y u.toNNReal ω) :=
    ((measurable_const.add (hcont.comp continuous_real_toNNReal).measurable).add
      (show Monotone (fun u : ℝ ↦ ξPos ω u.toNNReal) from fun _ _ h ↦
        (ξPos ω).mono (Real.toNNReal_le_toNNReal h)).measurable).sub
      (show Monotone (fun u : ℝ ↦ ξNeg ω u.toNNReal) from fun _ _ h ↦
        (ξNeg ω).mono (Real.toNNReal_le_toNNReal h)).measurable
  have hint_cap : IntegrableOn f (Ioc (0 : ℝ) (cT : ℝ)) volume := by
    refine (integrableOn_const (C := Cbound) (by simp)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul_const lam)
        |>.mul (hY_meas_u.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_nn : u.toNNReal ≤ (T : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1.le, NNReal.coe_natCast]
      exact hu.2.trans (by exact_mod_cast cappedTime_le_T τ T ω)
    have hexp : Real.exp (-α * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    dsimp only [f]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * lam * (3 * (x ^ 2 + B + c ^ 2)) := by gcongr; exact hM _ hu_nn
      _ = Cbound := by ring
  have henn : ENNReal.ofReal (∫ u in Ioc (0 : ℝ) (cT : ℝ), f u) =
      runningQuadraticCostENNReal α lam Y (cT : WithTop ℝ≥0) ω := by
    rw [runningQuadraticCostENNReal_coe,
      ofReal_integral_eq_lintegral_ofReal hint_cap (ae_of_all _ fun _ ↦ by positivity)]
  have htoReal : (runningQuadraticCostENNReal α lam Y (cT : WithTop ℝ≥0) ω).toReal =
      ∫ u in Ioc (0 : ℝ) (cT : ℝ), f u := by
    rw [← henn,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)]
  refine ⟨by simp_rw [runSum_eq_setIntegral α lam Y τ hT]; rwa [htoReal, ← hlim_eq],
    by rw [htoReal, henn], fun n ↦ ?_⟩
  rw [runSum_eq_setIntegral α lam Y τ hT]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
    (integrableOn_const (C := Cbound) (by simp)) (hstep_le n)).trans_eq
    (by simp [Real.volume_real_Ioc_of_le (Nat.cast_nonneg T)])

private lemma tendsto_integral_abs_diff_zero {f : ℕ → Ω → ℝ} {g D : Ω → ℝ}
    (hD : Integrable D P) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hg : AEStronglyMeasurable g P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hbd : ∀ n, ∀ᵐ ω ∂P, |f n ω - g ω| ≤ D ω) :
    (∀ n, Integrable (fun ω ↦ |f n ω - g ω|) P) ∧
      Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hbn : ∀ n, ∀ᵐ ω ∂P, ‖|f n ω - g ω|‖ ≤ D ω :=
    fun n ↦ (hbd n).mono fun _ h ↦ by simpa only [Real.norm_eq_abs, abs_abs] using h
  have hint := fun n ↦ hD.mono' ((hf n).sub hg).norm (hbn n)
  refine ⟨hint, ?_⟩
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  exact tendsto_integral_of_dominated_convergence D (fun n ↦ (hint n).aestronglyMeasurable) hD hbn
    (hlim.mono fun ω hω ↦ by
      simpa [sub_self] using (hω.sub (tendsto_const_nhds (x := g ω))).abs)

private def obsCapTerm (α : ℝ) (g : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-α * (cappedTime τ T ω : ℝ)) * g (Y (cappedTime τ T ω) ω)

private def tailStopTerm (α delta : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T : ℕ) (ω : Ω) : ℝ :=
  if ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω then
    Real.exp (-α * (T : ℝ)) * delta * Y (T : ℝ≥0) ω ^ 2 else 0

private def runCapVal (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T : ℕ) (ω : Ω) : ℝ :=
  (runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω).toReal

private lemma cap_obs_step_le {α delta : ℝ} {g : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (hdelta : 0 ≤ delta) (hg_nn : ∀ z, 0 ≤ g z)
    (hg_quad : ∀ z, g z ≤ delta * z ^ 2) (T n : ℕ) (ω : Ω) :
    ENNReal.ofReal (dyadicObsGridTerm α g Y τ T n ω) ≤
      terminalObstacleCostENNReal α g Y (τ ω) ω +
      ENNReal.ofReal |dyadicObsGridTerm α g Y τ T n ω - obsCapTerm α g Y τ T ω| +
      ENNReal.ofReal (tailStopTerm α delta Y τ T ω) := by
  set oN := dyadicObsGridTerm α g Y τ T n ω; set oC := obsCapTerm α g Y τ T ω
  set tT := tailStopTerm α delta Y τ T ω
  let termStop := if τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0) then oC else 0
  have hcap_le : oC ≤ termStop + tT := by
    by_cases h : τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)
    · simp only [termStop, tT, tailStopTerm, ite_eq_left h, ite_eq_right (not_lt.mpr h),
        add_zero, le_rfl]
    · have hgt : ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
      have hcap : cappedTime τ T ω = (T : ℝ≥0) := by
        cases hτw : τ ω with
        | top => simp [cappedTime, hτw]
        | coe r =>
          rw [hτw, WithTop.coe_lt_coe] at hgt; simp [cappedTime, hτw, min_eq_right hgt.le]
      simp only [termStop, tT, oC, tailStopTerm, ite_eq_right h, ite_eq_left hgt, zero_add,
        obsCapTerm, hcap, NNReal.coe_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg_quad _) (Real.exp_pos _).le
  have hts_nn : 0 ≤ termStop := by
    dsimp only [termStop, oC, obsCapTerm]; split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hg_nn _)
    · exact le_rfl
  have htt_nn : 0 ≤ tT := by dsimp only [tT, tailStopTerm]; split_ifs <;> positivity
  have htermStop_le : ENNReal.ofReal termStop ≤ terminalObstacleCostENNReal α g Y (τ ω) ω := by
    by_cases hle : τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)
    · cases hτw : τ ω with
      | top => rw [hτw] at hle; exact absurd hle (WithTop.coe_lt_top _).not_ge
      | coe r =>
        rw [hτw, WithTop.coe_le_coe] at hle
        simp only [termStop, hτw, WithTop.coe_le_coe, hle, ↓reduceIte, oC, obsCapTerm,
          cappedTime, min_eq_left hle, terminalObstacleCostENNReal_coe, le_rfl]
    · simp only [termStop, ite_eq_right hle, ENNReal.ofReal_zero, zero_le]
  refine (ENNReal.ofReal_le_ofReal (q := termStop + tT + |oN - oC|)
    (by linarith [le_abs_self (oN - oC)])).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg hts_nn htt_nn) (abs_nonneg _),
    ENNReal.ofReal_add hts_nn htt_nn]
  exact (add_le_add (add_le_add htermStop_le le_rfl) le_rfl).trans_eq (by ac_rfl)

private lemma tendsto_integral_fuelDiff_zero [IsProbabilityMeasure P] {c : ℝ}
    {f : Ω → StieltjesFunction ℝ≥0} (had : Adapted ℱ (fun t ω ↦ f ω t))
    (hf0 : ∀ ω, 0 ≤ f ω 0) (hle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f ω t ≤ c)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℕ) :
    let d : ℕ → Ω → ℝ :=
      fun n ω ↦ f ω (dyadicGridTime T n (dyadicGridIdx τ T n ω)) - f ω (cappedTime τ T ω)
    (∀ n, Integrable (d n) P) ∧ Tendsto (fun n ↦ ∫ ω, d n ω ∂P) atTop (𝓝 0) := by
  intro d
  have hmN : ∀ n, Measurable (fun ω ↦ f ω (dyadicGridTime T n (dyadicGridIdx τ T n ω))) :=
    fun n ↦ measurable_eval_gridIdx hτ T n (F := fun k ω ↦ f ω (dyadicGridTime T n k))
      fun k _ ↦ (had _).mono (ℱ.le _) le_rfl
  have hlim : ∀ ω, Tendsto (fun n ↦ f ω (dyadicGridTime T n (dyadicGridIdx τ T n ω))) atTop
      (𝓝 (f ω (cappedTime τ T ω))) := fun ω ↦
    ((f ω).right_continuous _).tendsto.comp (tendsto_gridTime_gridIdx τ T ω)
  have hmCap := measurable_of_tendsto_metrizable hmN (tendsto_pi_nhds.mpr hlim)
  have hbd : ∀ n, ∀ᵐ ω ∂P, ‖d n ω‖ ≤ c := fun n ↦ hle.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      ((f ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω)))]
    linarith [hω (dyadicGridTime T n (dyadicGridIdx τ T n ω)),
      (hf0 ω).trans ((f ω).mono (bot_le : (0 : ℝ≥0) ≤ cappedTime τ T ω))]
  have hint : ∀ n, Integrable (d n) P := fun n ↦
    (integrable_const c).mono' ((hmN n).sub hmCap).aestronglyMeasurable (hbd n)
  refine ⟨hint, ?_⟩
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ c)
    (fun n ↦ (hint n).aestronglyMeasurable) (integrable_const c) hbd (ae_of_all _ fun ω ↦ by
      simpa [d, sub_self] using (hlim ω).sub (tendsto_const_nhds (x := f ω (cappedTime τ T ω))))

private lemma dyadic_verification_core {W : ℝ≥0 → Ω → ℝ} {α lam delta x c v : ℝ}
    {g : ℝ → ℝ} {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta)
    (hg_cont : Continuous g) (hg_nn : ∀ z, 0 ≤ g z) (hg_quad : ∀ z, g z ≤ delta * z ^ 2)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ)
    (htel : ∀ T n, 0 < T →
      let Y := controlledPosition x W ξPos ξNeg
      Integrable (dyadicObsGridTerm α g Y τ T n) P ∧
      Integrable (dyadicFuelSum α ξPos τ T n) P ∧
      Integrable (dyadicFuelSum α ξNeg τ T n) P ∧
      Integrable (dyadicRunSum α lam Y τ T n) P ∧
      v ≤ (∫ ω, dyadicObsGridTerm α g Y τ T n ω ∂P) +
        (∫ ω, dyadicFuelSum α ξPos τ T n ω ∂P) +
        (∫ ω, dyadicFuelSum α ξNeg τ T n ω ∂P) +
        (∫ ω, dyadicRunSum α lam Y τ T n ω ∂P) +
        lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) :
    let Y := controlledPosition x W ξPos ξNeg
    ENNReal.ofReal v ≤ ∫⁻ ω, (runningQuadraticCostENNReal α lam Y (τ ω) ω +
      stieltjesDiscountedCostENNReal α (ξPos ω) (τ ω) +
      stieltjesDiscountedCostENNReal α (ξNeg ω) (τ ω) +
      terminalObstacleCostENNReal α g Y (τ ω) ω) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure; intro Y
  let targetCost : Ω → ℝ≥0∞ := fun ω ↦
    runningQuadraticCostENNReal α lam Y (τ ω) ω +
      stieltjesDiscountedCostENNReal α (ξPos ω) (τ ω) +
      stieltjesDiscountedCostENNReal α (ξNeg ω) (τ ω) +
      terminalObstacleCostENNReal α g Y (τ ω) ω
  let dO := fun T n ω ↦ |dyadicObsGridTerm α g Y τ T n ω - obsCapTerm α g Y τ T ω|
  let dR := fun T n ω ↦ |dyadicRunSum α lam Y τ T n ω - runCapVal α lam Y τ T ω|
  let dP := fun T n ω ↦
    ξPos ω (dyadicGridTime T n (dyadicGridIdx τ T n ω)) - ξPos ω (cappedTime τ T ω)
  let dN := fun T n ω ↦
    ξNeg ω (dyadicGridTime T n (dyadicGridIdx τ T n ω)) - ξNeg ω (cappedTime τ T ω)
  let rem := fun T n ω ↦ dO T n ω + tailStopTerm α delta Y τ T ω + dP T n ω + dN T n ω + dR T n ω
  have hdata : ∀ {T : ℕ}, 0 < T →
      (∀ n, ENNReal.ofReal v ≤ (∫⁻ ω, targetCost ω ∂P) + ENNReal.ofReal (∫ ω, rem T n ω ∂P) +
        ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)))) ∧
      Tendsto (fun n ↦ ∫ ω, rem T n ω ∂P) atTop (𝓝 (∫ ω, tailStopTerm α delta Y τ T ω ∂P)) ∧
      ∫ ω, tailStopTerm α delta Y τ T ω ∂P ≤
        Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2)) := by
    intro T hT
    obtain ⟨hsup_int, hsup_ae⟩ := integrable_brownianRunningSupSq hW (T : ℝ≥0) hcontW
    let Mdom : Ω → ℝ := fun ω ↦ 3 * (x ^ 2 + brownianRunningSupSq W (T : ℝ≥0) ω + c ^ 2)
    have hMdom_int : Integrable Mdom P :=
      (((integrable_const (x ^ 2)).add hsup_int).add (integrable_const (c ^ 2))).const_mul 3
    have hM_bd : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0), Y t ω ^ 2 ≤ Mdom ω := by
      filter_upwards [hsup_ae, hξ.ae_abs_sub_le_fuel] with ω hB hfuel t ht
      exact (controlledPosition_sq_le (hfuel t)).trans (by linarith [hB t ht])
    have hlim_obs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ dyadicObsGridTerm α g Y τ T n ω) atTop
        (𝓝 (obsCapTerm α g Y τ T ω)) := by
      filter_upwards [hcontW] with ω hcontω
      have ht := (tendsto_gridTime_gridIdx τ T ω).mono_right nhdsWithin_le_nhds
      have hY_t : Tendsto (fun n ↦ Y (dyadicGridTime T n (dyadicGridIdx τ T n ω)) ω) atTop
          (𝓝 (Y (cappedTime τ T ω) ω)) :=
        ((tendsto_const_nhds.add (hcontω.continuousAt.tendsto.comp ht)).add
          ((ξPos ω).right_continuous _ |>.tendsto.comp (tendsto_gridTime_gridIdx τ T ω))).sub
          ((ξNeg ω).right_continuous _ |>.tendsto.comp (tendsto_gridTime_gridIdx τ T ω))
      exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
        |>.continuousAt.tendsto.comp ht).mul (hg_cont.continuousAt.tendsto.comp hY_t)
    have hrun_conv : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ dyadicRunSum α lam Y τ T n ω) atTop (𝓝 (runCapVal α lam Y τ T ω)) ∧
        ENNReal.ofReal (runCapVal α lam Y τ T ω) =
          runningQuadraticCostENNReal α lam Y (cappedTime τ T ω : WithTop ℝ≥0) ω ∧
        ∀ n, |dyadicRunSum α lam Y τ T n ω| ≤ (T : ℝ) * (lam * Mdom ω) := by
      filter_upwards [hcontW, hξ.fuel_bound, hsup_ae] with ω hcontω hfuel hB
      exact tendsto_runSum_pathwise hα.le hlam hT hcontω
        (hξ.nonneg_zeroPos ω) (hξ.nonneg_zeroNeg ω) hfuel hB
    obtain ⟨hdo_int, htdo⟩ := tendsto_integral_abs_diff_zero (hMdom_int.const_mul (2 * delta))
      (fun n ↦ (htel T n hT).1.aestronglyMeasurable)
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (htel T n hT).1.aestronglyMeasurable)
        hlim_obs) hlim_obs fun n ↦ by
        filter_upwards [hM_bd] with ω hM
        have hle_t : ∀ t ≤ (T : ℝ≥0), Real.exp (-α * (t : ℝ)) * g (Y t ω) ≤
            delta * Mdom ω := fun t ht ↦ by
          have he : Real.exp (-α * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t])
          exact ((mul_le_mul he (hg_quad _) (hg_nn _) zero_le_one).trans_eq (one_mul _)).trans
            (mul_le_mul_of_nonneg_left (hM t ht) hdelta)
        exact (abs_sub _ _).trans (by
          dsimp only [dyadicObsGridTerm, obsCapTerm]
          rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn _)),
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn _))]
          linarith [hle_t _ (dyadicGridTime_le_T (dyadicGridIdx_spec τ T n ω).1),
            hle_t _ (cappedTime_le_T τ T ω)])
    obtain ⟨hdr_int, htdr⟩ := tendsto_integral_abs_diff_zero
      (hMdom_int.const_mul (2 * (T : ℝ) * lam))
      (fun n ↦ (htel T n hT).2.2.2.1.aestronglyMeasurable)
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (htel T n hT).2.2.2.1.aestronglyMeasurable)
        (hrun_conv.mono fun _ h ↦ h.1)) (hrun_conv.mono fun _ h ↦ h.1) fun n ↦ by
        filter_upwards [hrun_conv] with ω ⟨htend, _, hbd⟩
        exact (abs_sub _ _).trans (by
          linarith [hbd n, le_of_tendsto htend.abs (Eventually.of_forall hbd)])
    have hset : MeasurableSet {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
      have heq : {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω} =
          {ω | τ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by ext; simp [not_le]
      rw [heq]; exact (ℱ.le (T : ℝ≥0) _ (hτ.measurableSet_le (T : ℝ≥0))).compl
    have htail_int : Integrable (tailStopTerm α delta Y τ T) P := by
      have heq : tailStopTerm α delta Y τ T = {ω | ((T : ℝ≥0) : WithTop ℝ≥0) < τ ω}.indicator
          (fun ω ↦ Real.exp (-α * (T : ℝ)) * delta * Y (T : ℝ≥0) ω ^ 2) := by
        ext ω; simp [tailStopTerm, Set.indicator]
      rw [heq]
      exact (((integrable_controlledPosition_sq (x := x) hW hξ (T : ℝ≥0)).const_mul
        (Real.exp (-α * (T : ℝ)) * delta)).congr (ae_of_all _ fun _ ↦ by ring)).indicator hset
    obtain ⟨hWT_int, hWT_val⟩ := integrable_sq_of_hasLaw_gaussian (hW.hasLaw_eval (T : ℝ≥0))
    have h1 : Integrable (fun ω ↦ x ^ 2 + W (T : ℝ≥0) ω ^ 2) P :=
      (integrable_const _).add hWT_int
    have h2 : Integrable (fun ω ↦ x ^ 2 + W (T : ℝ≥0) ω ^ 2 + c ^ 2) P :=
      h1.add (integrable_const _)
    have htail_bd : ∫ ω, tailStopTerm α delta Y τ T ω ∂P ≤
        Real.exp (-α * (T : ℝ)) * delta * (3 * (x ^ 2 + (T : ℝ) + c ^ 2)) :=
      (integral_mono_ae htail_int ((h2.const_mul 3).const_mul _)
        (hξ.ae_abs_sub_le_fuel.mono fun ω hfuel ↦ by
          dsimp only [tailStopTerm]; split_ifs
          · exact mul_le_mul_of_nonneg_left
              (controlledPosition_sq_le (hfuel (T : ℝ≥0))) (by positivity)
          · positivity)).trans_eq <| by
        rw [integral_const_mul, integral_const_mul, integral_add h1 (integrable_const (c ^ 2)),
          integral_add (integrable_const (x ^ 2)) hWT_int, integral_const, integral_const,
          probReal_univ, one_smul, one_smul, hWT_val, NNReal.coe_natCast]
    obtain ⟨hdp_int, htdp⟩ := tendsto_integral_fuelDiff_zero hξ.adaptedPos hξ.nonneg_zeroPos
      hξ.ae_le_fuel_pos hτ T
    obtain ⟨hdn_int, htdn⟩ := tendsto_integral_fuelDiff_zero hξ.adaptedNeg hξ.nonneg_zeroNeg
      hξ.ae_le_fuel_neg hτ T
    have hrem_int : ∀ n, Integrable (rem T n) P := fun n ↦
      ((((hdo_int n).add htail_int).add (hdp_int n)).add (hdn_int n)).add (hdr_int n)
    refine ⟨fun n ↦ ?_, ?_, htail_bd⟩
    · obtain ⟨ht_int, hfp_int, hfn_int, hrun_int, hineq⟩ := htel T n hT
      let tot : Ω → ℝ := fun ω ↦ dyadicObsGridTerm α g Y τ T n ω +
        dyadicFuelSum α ξPos τ T n ω + dyadicFuelSum α ξNeg τ T n ω +
        dyadicRunSum α lam Y τ T n ω
      have htot_int : Integrable tot P := ((ht_int.add hfp_int).add hfn_int).add hrun_int
      have htot_nn : ∀ ω, 0 ≤ tot ω := fun ω ↦ add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (Real.exp_pos _).le (hg_nn _))
        (dyadicFuelSum_nonneg α hξ.nonneg_zeroPos τ T n ω))
        (dyadicFuelSum_nonneg α hξ.nonneg_zeroNeg τ T n ω)) (dyadicRunSum_nonneg hlam T n ω)
      have hrem_nn : ∀ ω, 0 ≤ rem T n ω := fun ω ↦ add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (abs_nonneg _) (by dsimp only [tailStopTerm]; split_ifs <;> positivity))
        (sub_nonneg.mpr ((ξPos ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))))
        (sub_nonneg.mpr ((ξNeg ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))))
        (abs_nonneg _)
      have htot_eq : ∫ ω, tot ω ∂P = (∫ ω, dyadicObsGridTerm α g Y τ T n ω ∂P) +
          (∫ ω, dyadicFuelSum α ξPos τ T n ω ∂P) + (∫ ω, dyadicFuelSum α ξNeg τ T n ω ∂P) +
          (∫ ω, dyadicRunSum α lam Y τ T n ω ∂P) := by
        simpa only [Pi.add_apply, tot] using
          (integral_add ((ht_int.add hfp_int).add hfn_int) hrun_int).trans <|
            congrArg (· + _) ((integral_add (ht_int.add hfp_int) hfn_int).trans <|
              congrArg (· + _) (integral_add ht_int hfp_int))
      calc ENNReal.ofReal v
          ≤ ENNReal.ofReal ((∫ ω, tot ω ∂P) + lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) :=
            ENNReal.ofReal_le_ofReal (by rw [htot_eq]; exact hineq)
        _ = (∫⁻ ω, ENNReal.ofReal (tot ω) ∂P) +
              ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) := by
            rw [ENNReal.ofReal_add (integral_nonneg htot_nn) (by positivity),
              ofReal_integral_eq_lintegral_ofReal htot_int (ae_of_all _ htot_nn)]
        _ ≤ (∫⁻ ω, (targetCost ω + ENNReal.ofReal (rem T n ω)) ∂P) +
              ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) := by
            refine add_le_add (lintegral_mono_ae (hrun_conv.mono fun ω h ↦ ?_)) le_rfl
            have hobs := cap_obs_step_le (α := α) (g := g) (Y := Y) (τ := τ) hdelta hg_nn
              hg_quad T n ω
            have hrun : ENNReal.ofReal (dyadicRunSum α lam Y τ T n ω) ≤
                runningQuadraticCostENNReal α lam Y (τ ω) ω + ENNReal.ofReal (dR T n ω) := by
              set rS := dyadicRunSum α lam Y τ T n ω; set rC := runCapVal α lam Y τ T ω
              refine (ENNReal.ofReal_le_ofReal (q := rC + |rS - rC|)
                (by linarith [le_abs_self (rS - rC)])).trans ?_
              rw [ENNReal.ofReal_add (show 0 ≤ rC from ENNReal.toReal_nonneg) (abs_nonneg _),
                h.2.1]
              exact add_le_add (runningQuadraticCostENNReal_mono_horizon α lam Y ω
                (cappedTime_coe_le_tau τ T ω)) le_rfl
            have ho0 : 0 ≤ dyadicObsGridTerm α g Y τ T n ω :=
              mul_nonneg (Real.exp_pos _).le (hg_nn _)
            have hp0 := dyadicFuelSum_nonneg α hξ.nonneg_zeroPos τ T n ω
            have hn0 := dyadicFuelSum_nonneg α hξ.nonneg_zeroNeg τ T n ω
            have hdp0 : 0 ≤ dP T n ω :=
              sub_nonneg.mpr ((ξPos ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))
            have hdn0 : 0 ≤ dN T n ω :=
              sub_nonneg.mpr ((ξNeg ω).mono (cappedTime_le_gridTime_gridIdx τ T n ω))
            have htt0 : 0 ≤ tailStopTerm α delta Y τ T ω := by
              dsimp only [tailStopTerm]; split_ifs <;> positivity
            have ha0 : 0 ≤ dO T n ω := abs_nonneg _
            dsimp only [tot, rem, targetCost]
            rw [ENNReal.ofReal_add (by linarith) (dyadicRunSum_nonneg hlam T n ω),
              ENNReal.ofReal_add (by linarith) hn0, ENNReal.ofReal_add ho0 hp0,
              ENNReal.ofReal_add (by linarith) (abs_nonneg _),
              ENNReal.ofReal_add (by linarith) hdn0, ENNReal.ofReal_add (by linarith) hdp0,
              ENNReal.ofReal_add ha0 htt0]
            exact (add_le_add (add_le_add (add_le_add hobs
              (ofReal_dyadicFuelSum_le hα.le hξ.nonneg_zeroPos τ T n ω))
              (ofReal_dyadicFuelSum_le hα.le hξ.nonneg_zeroNeg τ T n ω)) hrun).trans_eq
              (by dsimp only [dO, dP, dN, dR]; ac_rfl)
        _ = (∫⁻ ω, targetCost ω ∂P) + ENNReal.ofReal (∫ ω, rem T n ω ∂P) +
              ENNReal.ofReal (lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) := by
            rw [lintegral_add_right' _ (hrem_int n).aemeasurable.ennreal_ofReal,
              ofReal_integral_eq_lintegral_ofReal (hrem_int n) (ae_of_all _ hrem_nn)]
    · have hsum : ∀ n, ∫ ω, rem T n ω ∂P = (∫ ω, dO T n ω ∂P) +
          (∫ ω, tailStopTerm α delta Y τ T ω ∂P) + (∫ ω, dP T n ω ∂P) +
          (∫ ω, dN T n ω ∂P) + (∫ ω, dR T n ω ∂P) := fun n ↦ by
        have h1 := integral_add (hdo_int n) htail_int
        have h2 := integral_add ((hdo_int n).add htail_int) (hdp_int n)
        have h3 := integral_add (((hdo_int n).add htail_int).add (hdp_int n)) (hdn_int n)
        have h4 := integral_add
          ((((hdo_int n).add htail_int).add (hdp_int n)).add (hdn_int n)) (hdr_int n)
        simp only [Pi.add_apply] at h1 h2 h3 h4; change _ = _; rw [h4, h3, h2, h1]
      simp_rw [hsum]; simpa using (((htdo.add tendsto_const_nhds).add htdp).add htdn).add htdr
  exact verification_pass_limit (delta := delta) (x := x) (c := c) hα
    (fun hT ↦ (hdata hT).1) (fun hT ↦ (hdata hT).2.1) (fun hT ↦ (hdata hT).2.2)

/-- Passes from a finite-horizon dyadic telescoping inequality to the infinite-horizon lower bound
`ENNReal.ofReal v ≤ expectedFiniteFuelCostENNReal` via `L¹` dominated convergence (`n → ∞`) and
transversality (`T → ∞`). -/
theorem dyadic_finiteFuel_verification_of_telescoping {W : ℝ≥0 → Ω → ℝ}
    {α lam delta x c v : ℝ} {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ)
    (htel : ∀ T n, 0 < T →
      let Y := controlledPosition x W ξPos ξNeg; let gq : ℝ → ℝ := fun z ↦ delta * z ^ 2
      Integrable (dyadicObsGridTerm α gq Y τ T n) P ∧
      Integrable (dyadicFuelSum α ξPos τ T n) P ∧
      Integrable (dyadicFuelSum α ξNeg τ T n) P ∧
      Integrable (dyadicRunSum α lam Y τ T n) P ∧
      v ≤ (∫ ω, dyadicObsGridTerm α gq Y τ T n ω ∂P) +
        (∫ ω, dyadicFuelSum α ξPos τ T n ω ∂P) +
        (∫ ω, dyadicFuelSum α ξNeg τ T n ω ∂P) +
        (∫ ω, dyadicRunSum α lam Y τ T n ω ∂P) +
        lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ))) :
    ENNReal.ofReal v ≤ expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ := by
  have hcore := dyadic_verification_core (g := fun z ↦ delta * z ^ 2) hW hcontW hα hlam hdelta
    (continuous_const.mul (continuous_pow 2)) (fun z ↦ mul_nonneg hdelta (sq_nonneg z))
    (fun _ ↦ le_rfl) hξ hτ htel
  rw [expectedFiniteFuelCostENNReal_def]
  refine hcore.trans_eq (lintegral_congr fun ω ↦ ?_)
  rw [finiteFuelPathCostENNReal_def]; congr 1
  cases hτw : τ ω with
  | top => rfl
  | coe r =>
    simp only [terminalObstacleCostENNReal_coe, terminalQuadraticCostENNReal_coe, mul_assoc]

end DyadicGrid

/-! ### General-Obstacle Optimal Stopping Verification -/

section GeneralObstacle

private lemma obstacle_telescoping_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {α lam delta x : ℝ} {Q₀ g : ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀) (hg_cont : Continuous g)
    (hg_le : ∀ z, Q₀ z ≤ g z) (hg_quad : ∀ z, g z ≤ delta * z ^ 2)
    (hτ : IsStoppingTime ℱ τ) (T n : ℕ) :
    let Y := controlledPosition x W (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes)
    Integrable (dyadicObsGridTerm α g Y τ T n) P ∧ Integrable (dyadicRunSum α lam Y τ T n) P ∧
      Q₀ x ≤ (∫ ω, dyadicObsGridTerm α g Y τ T n ω ∂P) +
        (∫ ω, dyadicRunSum α lam Y τ T n ω ∂P) + lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure; intro Y
  let t := dyadicGridTime T n; let A := dyadicGridAlive τ T n
  let hξ : IsFiniteFuelControl ℱ P 0 (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) :=
    isFiniteFuelControl_zero le_rfl
  have hY_sq := fun s ↦ integrable_controlledPosition_sq (x := x) hW hξ s
  have hobs_int := integrable_dyadicObsGridTerm (x := x) hW hα hQ.delta_nonneg hg_cont
    (fun z ↦ (hQ.nonneg z).trans (hg_le z)) hg_quad hξ hτ T n
  let Zn : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (t k : ℝ)) * Q₀ (Y (t k) ω)
  have hZn_int : ∀ k, Integrable (Zn k) P := fun k ↦
    ((hY_sq (t k)).const_mul delta).mono'
      (measurable_const.mul (hQ.diff.continuous.measurable.comp
        ((adapted_controlledPosition hW.adapted hξ _).mono (ℱ.le _) le_rfl))
      ).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        have he : Real.exp (-α * (t k : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (t k)])
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hQ.nonneg _))]
        exact (mul_le_mul he (hQ.obstacle _) (hQ.nonneg _) zero_le_one).trans_eq (one_mul _))
  have hinit : Q₀ x ≤ ∫ ω, Zn 0 ω ∂P := by
    have hae : (fun _ : Ω ↦ Q₀ x) =ᵐ[P] Zn 0 :=
      hW.eval_zero_ae_eq_zero.mono fun ω hW0 ↦ by
        simp [Zn, t, dyadicGridTime_zero, Y, controlledPosition_zero_controls, hW0]
    rw [← integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hone : ∀ k, ∫ ω in A k, (Zn k ω - Zn (k + 1) ω) ∂P ≤
      (∫ ω in A k, (∫ u in (t k : ℝ)..(t (k + 1) : ℝ), Real.exp (-α * u)) *
        lam * Y (t k) ω ^ 2 ∂P) + lam * ((T : ℝ) / (2 ^ n : ℝ)) ^ 2 := fun k ↦ by
    have hA := measurableSet_dyadicGridAlive hτ T n k
    have hbr := zeroFuel_brownian_step_le hW hQ (dyadicGridTime_mono T n (Nat.le_succ k)) hA
      (adapted_controlledPosition hW.adapted hξ (t k)) (hY_sq (t k))
    have hY_step : ∀ ω, controlledPosition x W (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes)
        (dyadicGridTime T n k) ω +
        (W (dyadicGridTime T n (k + 1)) ω - W (dyadicGridTime T n k) ω) =
        Y (dyadicGridTime T n (k + 1)) ω :=
      fun ω ↦ by simp only [Y, controlledPosition_zero_controls]; ring
    dsimp only [t] at hbr; simp_rw [hY_step] at hbr
    have hrun := dyadic_running_step_integral_le hα hlam T n k (ℱ.le _ _ hA) (hY_sq (t k))
    have hZ_k : ∫ ω in A k, Zn k ω ∂P =
        Real.exp (-α * (t k : ℝ)) * ∫ ω in A k, Q₀ (Y (t k) ω) ∂P := integral_const_mul _ _
    have hZ_s : ∫ ω in A k, Zn (k + 1) ω ∂P =
        Real.exp (-α * (t (k + 1) : ℝ)) * ∫ ω in A k, Q₀ (Y (t (k + 1)) ω) ∂P :=
      integral_const_mul _ _
    rw [integral_sub (hZn_int k).integrableOn (hZn_int (k + 1)).integrableOn, hZ_k, hZ_s]; linarith
  have hstep_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (2 ^ n)) ↦ hone k
  obtain ⟨hZd_int, hZd_eq⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦ Zn k ω - Zn (k + 1) ω) (fun k ↦ (hZn_int k).sub (hZn_int (k + 1)))
  obtain ⟨hr_int, hr_eq⟩ := sum_setIntegral_dyadicGridAlive hτ T n
    (f := fun k ω ↦
      (∫ u in (t k : ℝ)..(t (k + 1) : ℝ), Real.exp (-α * u)) * lam * Y (t k) ω ^ 2)
    (fun k ↦ ((hY_sq (t k)).const_mul ((∫ u in (t k : ℝ)..(t (k + 1) : ℝ),
      Real.exp (-α * u)) * lam)).congr (ae_of_all _ fun _ ↦ by ring))
  have hZ_eq_fun : (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      if (t k : WithTop ℝ≥0) < τ ω then Zn k ω - Zn (k + 1) ω else 0) =
      fun ω ↦ Zn 0 ω - Zn (dyadicGridIdx τ T n ω) ω := by
    ext ω; rw [sum_dyadicGridAlive_eq]
    simpa using Finset.sum_range_sub' (Zn · ω) (dyadicGridIdx τ T n ω)
  have hZ_tau_int : Integrable (fun ω ↦ Zn (dyadicGridIdx τ T n ω) ω) P := by
    rw [hZ_eq_fun] at hZd_int
    exact ((hZn_int 0).sub hZd_int).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hZ_le_obs : ∫ ω, Zn (dyadicGridIdx τ T n ω) ω ∂P ≤
      ∫ ω, dyadicObsGridTerm α g Y τ T n ω ∂P :=
    integral_mono hZ_tau_int hobs_int fun ω ↦
      mul_le_mul_of_nonneg_left (hg_le _) (Real.exp_pos _).le
  have herr : ∑ _k ∈ Finset.range (2 ^ n), lam * ((T : ℝ) / (2 ^ n : ℝ)) ^ 2 =
      lam * ((T : ℝ) ^ 2 / (2 ^ n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h2]
  refine ⟨hobs_int, hr_int, ?_⟩
  simp only [Finset.sum_add_distrib] at hstep_sum
  rw [hZd_eq, hZ_eq_fun, integral_sub (hZn_int 0) hZ_tau_int, hr_eq, herr] at hstep_sum
  change _ ≤ (∫ ω, dyadicRunSum α lam Y τ T n ω ∂P) + _ at hstep_sum; linarith

/-- Unconditional optimal-stopping verification lower bound for a zero-fuel candidate `Q₀`
majorized by a continuous nonnegative quadratically bounded terminal obstacle `g`: for every
stopping time `τ` (including `⊤`), `Q₀ x` bounds the expected discounted running-plus-obstacle
cost from below. -/
theorem obstacle_stopping_verification_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {α lam delta x : ℝ} {Q₀ g : ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcontW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα : 0 < α) (hlam : 0 ≤ lam) (hQ : IsZeroFuelVerificationCandidate α lam delta Q₀)
    (hg_cont : Continuous g) (hg_le : ∀ z, Q₀ z ≤ g z)
    (hg_quad : ∀ z, g z ≤ delta * z ^ 2) (hτ : IsStoppingTime ℱ τ) :
    ENNReal.ofReal (Q₀ x) ≤ ∫⁻ ω, (runningQuadraticCostENNReal α lam
      (fun t ω' ↦ x + W t ω') (τ ω) ω +
        terminalObstacleCostENNReal α g (fun t ω' ↦ x + W t ω') (τ ω) ω) ∂P := by
  have hY_eq : controlledPosition x W (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) =
      fun t ω' ↦ x + W t ω' := by ext t ω'; exact controlledPosition_zero_controls t ω'
  have hfuel0 : ∀ T n, dyadicFuelSum α (fun _ : Ω ↦ zeroStieltjes) τ T n = 0 := fun T n ↦ by
    ext ω; rw [dyadicFuelSum_def, Pi.zero_apply, zeroStieltjes_apply, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [zeroStieltjes_apply, sub_self, mul_zero]
      by_cases h : (dyadicGridTime T n k : WithTop ℝ≥0) < τ ω
      · exact ite_eq_left h
      · exact ite_eq_right h
  have hcore := dyadic_verification_core (x := x) (c := 0) (v := Q₀ x) (g := g)
    hW hcontW hα hlam hQ.delta_nonneg hg_cont (fun z ↦ (hQ.nonneg z).trans (hg_le z)) hg_quad
    (isFiniteFuelControl_zero le_rfl) hτ fun T n _ ↦ by
      obtain ⟨hobs, hrun, hineq⟩ :=
        obstacle_telescoping_bound (x := x) hW hα.le hlam hQ hg_cont hg_le hg_quad hτ T n
      refine ⟨hobs, by rw [hfuel0]; exact integrable_zero _ _ _,
        by rw [hfuel0]; exact integrable_zero _ _ _, hrun, ?_⟩
      simp only [hfuel0, Pi.zero_apply, integral_zero, add_zero]; exact hineq
  simpa only [hY_eq, stieltjesDiscountedCostENNReal_zeroStieltjes, add_zero] using hcore

end GeneralObstacle

end ProbabilityTheory
