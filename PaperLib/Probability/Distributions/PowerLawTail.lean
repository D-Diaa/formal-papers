module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.Weighted

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.PowerTail

/-!
# Discrete Power-Law Tails, Truncation, Binomial Mixtures, and Karamata Moment Asymptotics

Reusable discrete power-law tail theory on `MeasureTheory.Measure ℕ`, including truncated and
conditioned laws, binomial and `Exp(1)`-mixed SIR offspring laws, inverse-degree weighted root
laws, discrete Abel summation, and Karamata truncated first- and second-moment asymptotics.

## Main declarations

- `ProbabilityTheory.HasPowerLawTail`, `hasPowerLawTail_def`,
  `HasPowerLawTail.eventually_tail_bounds`, `HasPowerLawTail.tendsto_tail_zero`,
  `HasPowerLawTail.eventually_tail_real_bounds`, `HasPowerLawTail.integrable_rpow_iff`,
  `HasPowerLawTail.map_add`, `exists_hasPowerLawTail`, `not_hasPowerLawTail_dirac`.
- `ProbabilityTheory.truncNatLaw`, `ProbabilityTheory.condLeLaw` with probability-measure,
  singleton-mass, and integration APIs.
- `ProbabilityTheory.mixedBinomialLaw`, `ProbabilityTheory.sirTransProb`,
  `ProbabilityTheory.sirOffspringLaw` with exact first moment, second moment, and variance laws.
- `ProbabilityTheory.invDegreeRootLaw` with `IsProbabilityMeasure`, singleton masses, and
  `O(k ^ (1 - τ))` tail decay.
- `ProbabilityTheory.sum_natCast_mul_measureReal_singleton`,
  `ProbabilityTheory.sum_sq_mul_measureReal_singleton`, and Karamata truncated moment asymptotics.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Discrete power-law tails -/

/-- A measure `μ` on `ℕ` has a power-law tail with scale `c > 0` and exponent `τ > 2` if
`k ^ (τ - 2) * μ.real (Set.Ici k) → c` as `k → ∞`. -/
def HasPowerLawTail (μ : Measure ℕ) (c τ : ℝ) : Prop :=
  0 < c ∧ 2 < τ ∧
    Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (τ - 2)) * μ.real (Set.Ici k)) atTop (𝓝 c)

/-- Unfolding formula for `ProbabilityTheory.HasPowerLawTail`. -/
lemma hasPowerLawTail_def (μ : Measure ℕ) (c τ : ℝ) :
    HasPowerLawTail μ c τ ↔
      0 < c ∧ 2 < τ ∧
        Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (τ - 2)) * μ.real (Set.Ici k)) atTop (𝓝 c) := Iff.rfl

private lemma tendsto_rpow_one {α : Type*} {l : Filter α} {u : α → ℝ} (a : ℝ)
    (hu : Tendsto u l (𝓝 1)) : Tendsto (fun x ↦ u x ^ a) l (𝓝 1) := by
  simpa [Function.comp_def, one_rpow] using
    ((continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto).comp hu

private lemma eventually_rpow_bounds_of_tendsto {α : Type*} {l : Filter α} {u v : α → ℝ}
    {a c ε : ℝ} (hε : 0 < ε) (hu : ∀ᶠ x in l, 0 < u x)
    (hlim : Tendsto (fun x ↦ u x ^ a * v x) l (𝓝 c)) :
    ∀ᶠ x in l, (c - ε) * u x ^ (-a) ≤ v x ∧ v x ≤ (c + ε) * u x ^ (-a) := by
  filter_upwards [hlim.eventually (Ioo_mem_nhds (sub_lt_self c hε) (lt_add_of_pos_right c hε)),
    hu] with x hx hux
  have hmul : u x ^ (-a) * (u x ^ a * v x) = v x := by
    rw [← mul_assoc, ← rpow_add hux, neg_add_cancel, rpow_zero, one_mul]
  exact ⟨by rw [← hmul, mul_comm (c - ε)]; gcongr; exact hx.1.le,
    by rw [← hmul, mul_comm (c + ε)]; gcongr; exact hx.2.le⟩

section PowerLawTailAPI
variable {μ : Measure ℕ} {c τ : ℝ}

/-- The tail constant `c` of a power-law tail is strictly positive. -/
lemma HasPowerLawTail.c_pos (h : HasPowerLawTail μ c τ) : 0 < c := h.1

/-- The exponent `τ` of a power-law tail satisfies `2 < τ`. -/
lemma HasPowerLawTail.two_lt_tau (h : HasPowerLawTail μ c τ) : 2 < τ := h.2.1

/-- The weighted tail `k ^ (τ - 2) * μ.real (Set.Ici k)` converges to `c`. -/
lemma HasPowerLawTail.tendsto (h : HasPowerLawTail μ c τ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (τ - 2)) * μ.real (Set.Ici k)) atTop (𝓝 c) := h.2.2

private lemma HasPowerLawTail.tendsto_comp_of_div_one {α : Type*} {l : Filter α}
    {u : α → ℝ} {g : α → ℕ} (h : HasPowerLawTail μ c τ) (hg : Tendsto g l atTop)
    (hu : ∀ᶠ x in l, 0 < u x) (hdiv : Tendsto (fun x ↦ u x / (g x : ℝ)) l (𝓝 1)) :
    Tendsto (fun x ↦ u x ^ (τ - 2) * μ.real (Set.Ici (g x))) l (𝓝 c) := by
  have hprod := (tendsto_rpow_one (τ - 2) hdiv).mul (h.tendsto.comp hg)
  rw [one_mul] at hprod
  refine hprod.congr' (hu.and (hg.eventually_ge_atTop 1) |>.mono fun x ⟨hux, hgx⟩ ↦ ?_)
  have hgp : (0 : ℝ) < (g x : ℝ) := by exact_mod_cast hgx
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, div_rpow hux.le hgp.le, div_mul_cancel₀ _ (rpow_pos_of_pos hgp _).ne']

/-- Two-sided asymptotic tail bounds for a discrete power-law tail. -/
theorem HasPowerLawTail.eventually_tail_bounds (h : HasPowerLawTail μ c τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (c - ε) * (k : ℝ) ^ (2 - τ) ≤ μ.real (Set.Ici k) ∧
        μ.real (Set.Ici k) ≤ (c + ε) * (k : ℝ) ^ (2 - τ) := by
  simpa only [show -(τ - 2) = 2 - τ by ring] using eventually_rpow_bounds_of_tendsto hε
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hk ↦ by exact_mod_cast hk) h.tendsto

/-- The tail probability `μ.real (Set.Ici k)` of a power-law tail converges to `0`. -/
theorem HasPowerLawTail.tendsto_tail_zero (h : HasPowerLawTail μ c τ) :
    Tendsto (fun k : ℕ ↦ μ.real (Set.Ici k)) atTop (𝓝 0) := by
  refine (by simpa only [mul_zero, Function.comp_def, show -(τ - 2) = 2 - τ by ring] using
      h.tendsto.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr h.two_lt_tau)).comp
        tendsto_natCast_atTop_atTop) :
      Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (τ - 2) * μ.real (Set.Ici k)) * (k : ℝ) ^ (2 - τ))
        atTop (𝓝 0)).congr' ((eventually_ge_atTop (1 : ℕ)).mono fun k hk1 ↦ ?_)
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  dsimp only
  rw [mul_right_comm, ← rpow_add hk, show (τ - 2) + (2 - τ) = 0 by ring, rpow_zero, one_mul]

private lemma HasPowerLawTail.tendsto_real_tail_of_approx (h : HasPowerLawTail μ c τ)
    (g : ℝ → ℕ) (hge : ∀ x > 0, x ≤ (g x : ℝ)) (hle : ∀ x > 0, (g x : ℝ) ≤ x + 1) :
    Tendsto (fun x : ℝ ↦ x ^ (τ - 2) * μ.real (Set.Ici (g x))) atTop (𝓝 c) := by
  refine h.tendsto_comp_of_div_one (tendsto_atTop_atTop.mpr fun n ↦ ⟨max (n : ℝ) 1, fun x hx ↦ by
      exact_mod_cast le_trans (le_max_left _ _)
        (le_trans hx (hge x (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hx))))⟩)
    (eventually_gt_atTop (0 : ℝ))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).inv₀
          (by norm_num : (1 : ℝ) + 0 ≠ 0)) tendsto_const_nhds
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        rw [← one_div, div_le_div_iff₀ (add_pos zero_lt_one (inv_pos.mpr hx))
          (lt_of_lt_of_le hx (hge x hx)), one_mul,
          show x * (1 + x⁻¹) = x + 1 by field_simp [hx.ne']]
        exact hle x hx)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        (div_le_one (lt_of_lt_of_le hx (hge x hx))).mpr (hge x hx)))

/-- Real-cutoff weighted tail limit `x ^ (τ - 2) * μ.real {k : ℕ | x ≤ (k : ℝ)} → c`. -/
theorem HasPowerLawTail.tendsto_real_tail (h : HasPowerLawTail μ c τ) :
    Tendsto (fun x : ℝ ↦ x ^ (τ - 2) * μ.real {k : ℕ | x ≤ (k : ℝ)}) atTop (𝓝 c) :=
  (h.tendsto_real_tail_of_approx Nat.ceil (fun _ _ ↦ Nat.le_ceil _)
    (fun _ hx ↦ (Nat.ceil_lt_add_one hx.le).le)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by congr 2; ext k; simp [Nat.ceil_le])

/-- Two-sided asymptotic bounds for real cutoffs `x → ∞`. -/
theorem HasPowerLawTail.eventually_tail_real_bounds (h : HasPowerLawTail μ c τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (c - ε) * x ^ (2 - τ) ≤ μ.real {k : ℕ | x ≤ (k : ℝ)} ∧
        μ.real {k : ℕ | x ≤ (k : ℝ)} ≤ (c + ε) * x ^ (2 - τ) := by
  simpa only [show -(τ - 2) = 2 - τ by ring] using
    eventually_rpow_bounds_of_tendsto hε (eventually_gt_atTop (0 : ℝ)) h.tendsto_real_tail

/-- Exact positive real-power moment threshold: `(k : ℝ) ^ p` is `μ`-integrable iff `p < τ - 2`. -/
theorem HasPowerLawTail.integrable_rpow_iff [IsFiniteMeasure μ] (h : HasPowerLawTail μ c τ)
    {p : ℝ} (hp : 0 < p) : Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) μ ↔ p < τ - 2 := by
  have hlt : Tendsto (fun x : ℝ ↦ x ^ (τ - 2) * μ.real {k : ℕ | x < (k : ℝ)}) atTop (𝓝 c) :=
    (h.tendsto_real_tail_of_approx (fun x ↦ ⌊x⌋₊ + 1)
      (fun x _ ↦ by push_cast; exact (Nat.lt_floor_add_one x).le)
      (fun x hx ↦ by push_cast; linarith [Nat.floor_le hx.le])).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        congr 2; ext k; simp only [mem_ofPred_eq, mem_Ici, Nat.succ_le_iff]
        exact Nat.floor_lt hx.le)
  exact TauCeti.integrable_rpow_iff_of_tendsto_weighted_tail
    Measurable.of_discrete.aemeasurable (ae_of_all _ fun k ↦ Nat.cast_nonneg k) hp h.c_pos.ne' hlt

/-- Shifting a measure on `ℕ` by a constant additive offset `m` preserves its power-law tail. -/
theorem HasPowerLawTail.map_add (h : HasPowerLawTail μ c τ) (m : ℕ) :
    HasPowerLawTail (μ.map (· + m)) c τ := by
  refine ⟨h.c_pos, h.two_lt_tau, ?_⟩
  have hsub : Tendsto (fun k : ℕ ↦ k - m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨n + m, fun _ hk ↦ by omega⟩
  have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k - m : ℕ) : ℝ)) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (m : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hsub)) :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) + (m : ℝ) / ((k - m : ℕ) : ℝ)) atTop (𝓝 1)).congr'
      ((eventually_ge_atTop (m + 1)).mono fun k hk ↦ by
        dsimp only
        have hkm : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - m)
        rw [show (k : ℝ) = ((k - m : ℕ) : ℝ) + m by exact_mod_cast (by omega : k = k - m + m),
          add_div, div_self hkm.ne'])
  refine (h.tendsto_comp_of_div_one hsub ((eventually_ge_atTop (1 : ℕ)).mono fun _ hk ↦ by
    exact_mod_cast hk) hdiv).congr fun k ↦ ?_
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Ici,
    show (· + m) ⁻¹' Set.Ici k = Set.Ici (k - m) by ext j; simp]

end PowerLawTailAPI

/-- Existence witness: for every `c > 0` and `τ > 2`, there exists a probability measure `μ` on `ℕ`
satisfying `HasPowerLawTail μ c τ` via telescoping tail masses `p k = min 1 (c * k ^ (2 - τ))`. -/
theorem exists_hasPowerLawTail {c τ : ℝ} (hc : 0 < c) (hτ : 2 < τ) :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ HasPowerLawTail μ c τ := by
  let p : ℕ → ℝ := fun k ↦ if k = 0 then 1 else min 1 (c * (k : ℝ) ^ (2 - τ))
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ by
    rcases k with _ | k
    · simp [p]
    · simp only [p, Nat.succ_ne_zero, ↓reduceIte, le_min_iff]; exact ⟨zero_le_one, by positivity⟩
  have hp_anti : ∀ k, p (k + 1) ≤ p k := fun k ↦ by
    rcases k with _ | k
    · simp [p]
    · simp only [p, Nat.succ_ne_zero, ↓reduceIte]
      exact min_le_min_left 1 (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.le_succ _) (by linarith)) hc.le)
  have hpow : Tendsto (fun k : ℕ ↦ c * (k : ℝ) ^ (2 - τ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, show -(τ - 2) = 2 - τ by ring] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hτ)).comp tendsto_natCast_atTop_atTop).const_mul c
  have hp_ev : ∀ᶠ k : ℕ in atTop, p k = c * (k : ℝ) ^ (2 - τ) :=
    (hpow.eventually (Iio_mem_nhds zero_lt_one)).and (eventually_ge_atTop (1 : ℕ)) |>.mono
      fun k ⟨hk, hk1⟩ ↦ by simp only [p, Nat.ne_of_gt hk1, ↓reduceIte, min_eq_right hk.le]
  let μ : Measure ℕ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p k - p (k + 1)) • Measure.dirac k
  have htail : ∀ m : ℕ, μ (Set.Ici m) = ENNReal.ofReal (p m) := fun m ↦ by
    have hsum : HasSum (fun j : ℕ ↦ p (m + j) - p (m + j + 1)) (p m) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ sub_nonneg.mpr (hp_anti (m + j)))]
      simp_rw [fun n ↦ show ∑ j ∈ Finset.range n, (p (m + j) - p (m + j + 1)) = p m - p (m + n) by
        simpa [add_assoc] using Finset.sum_range_sub' (fun j ↦ p (m + j)) n]
      simpa using tendsto_const_nhds.sub (((hpow.congr' (hp_ev.mono fun _ h ↦ h.symm)).comp
        (tendsto_add_atTop_nat m)).congr fun n ↦ by rw [Function.comp_apply, add_comm])
    rw [show Set.Ici m = ⋃ j : ℕ, {m + j} by
        ext k; simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
        exact ⟨fun _ ↦ ⟨k - m, by omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩,
      measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ measurableSet_singleton _)]
    simp_rw [fun j ↦ show μ {j} = ENNReal.ofReal (p j - p (j + 1)) by
      rw [Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j] <;> simp_all]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sub_nonneg.mpr (hp_anti (m + j))) hsum.summable,
      hsum.tsum_eq]
  refine ⟨μ, ⟨by rw [show (Set.univ : Set ℕ) = Set.Ici 0 by ext; simp, htail 0]; simp [p]⟩,
    hc, hτ, tendsto_const_nhds.congr' (hp_ev.and (eventually_ge_atTop (1 : ℕ)) |>.mono
      fun k ⟨hk, hk1⟩ ↦ ?_)⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  dsimp only; rw [measureReal_def, htail k, ENNReal.toReal_ofReal (hp_nn k), hk, mul_left_comm,
    ← rpow_add hk_pos, show (τ - 2) + (2 - τ) = 0 by ring, rpow_zero, mul_one]

/-- Non-tautology witness: no Dirac point mass `Measure.dirac n` on `ℕ` has a power-law tail. -/
theorem not_hasPowerLawTail_dirac (n : ℕ) (c τ : ℝ) :
    ¬ HasPowerLawTail (Measure.dirac n) c τ := fun h ↦
  h.c_pos.ne' (tendsto_nhds_unique h.tendsto (tendsto_const_nhds.congr'
    ((eventually_gt_atTop n).mono fun k hk ↦ by
      simp [measureReal_def, Measure.dirac_apply' n measurableSet_Ici, not_le.mpr hk])))

/-! ### Truncated and conditioned discrete laws -/

/-- Zero-clamped truncation of `μ` on `ℕ` at threshold `t`: mass above `t` is sent to `0`. -/
noncomputable def truncNatLaw (t : ℕ) (μ : Measure ℕ) : Measure ℕ :=
  μ.map (fun k ↦ if k ≤ t then k else 0)

/-- Unfolding formula for `ProbabilityTheory.truncNatLaw`. -/
lemma truncNatLaw_def (t : ℕ) (μ : Measure ℕ) :
    truncNatLaw t μ = μ.map (fun k ↦ if k ≤ t then k else 0) := rfl

/-- Truncating a probability measure on `ℕ` yields a probability measure. -/
instance isProbabilityMeasure_truncNatLaw (t : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (truncNatLaw t μ) :=
  ⟨by rw [truncNatLaw_def, Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩

/-- Under `truncNatLaw t μ`, the mass at `0` combines `μ {0}` with `μ (Set.Ioi t)`. -/
theorem truncNatLaw_singleton_zero (t : ℕ) (μ : Measure ℕ) :
    truncNatLaw t μ {0} = μ {0} + μ (Set.Ioi t) := by
  rw [truncNatLaw_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    show (fun k ↦ if k ≤ t then k else 0) ⁻¹' {0} = {0} ∪ Set.Ioi t by
      ext k; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_Ioi]
      by_cases hkt : k ≤ t <;> simp [hkt, not_lt, lt_of_not_ge],
    measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi]

/-- Under `truncNatLaw t μ`, positive points `0 < k ≤ t` retain their original singleton mass. -/
theorem truncNatLaw_singleton_of_pos_le {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t) (μ : Measure ℕ) :
    truncNatLaw t μ {k} = μ {k} := by
  rw [truncNatLaw_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  congr 1; ext j; simp only [mem_preimage, mem_singleton_iff]; split_ifs <;> omega

/-- The truncated measure `truncNatLaw t μ` assigns zero mass to `Set.Ioi t`. -/
@[simp, grind =]
theorem truncNatLaw_Ioi_eq_zero (t : ℕ) (μ : Measure ℕ) : truncNatLaw t μ (Set.Ioi t) = 0 := by
  rw [truncNatLaw_def, Measure.map_apply Measurable.of_discrete measurableSet_Ioi,
    show (fun j ↦ if j ≤ t then j else 0) ⁻¹' Set.Ioi t = ∅ by
      ext j; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false]; split_ifs <;> omega,
    measure_empty]

/-- Under `truncNatLaw t μ`, points strictly above `t` have zero mass. -/
theorem truncNatLaw_singleton_of_gt {t k : ℕ} (hkt : t < k) (μ : Measure ℕ) :
    truncNatLaw t μ {k} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr hkt) (truncNatLaw_Ioi_eq_zero t μ)

/-- Expectation under `truncNatLaw t μ` equals expectation of the truncated observable under `μ`. -/
theorem integral_truncNatLaw (t : ℕ) (μ : Measure ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) :
    ∫ k, f k ∂truncNatLaw t μ = ∫ k, f (if k ≤ t then k else 0) ∂μ :=
  integral_map Measurable.of_discrete.aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable

/-- Every function on `ℕ` is integrable against `truncNatLaw t μ` for a finite measure `μ`. -/
theorem integrable_truncNatLaw (t : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] (f : ℕ → E) : Integrable f (truncNatLaw t μ) := by
  have : IsFiniteMeasure (truncNatLaw t μ) := Measure.isFiniteMeasure_map μ _
  refine (integrable_const ((Finset.Iic t).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩
    (fun k ↦ ‖f k‖))).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable
    ((by rw [ae_iff]; convert truncNatLaw_Ioi_eq_zero t μ using 2; ext k; simp :
      ∀ᵐ k ∂truncNatLaw t μ, k ≤ t).mono fun k hk ↦
      Finset.le_sup' (fun j ↦ ‖f j‖) (Finset.mem_Iic.mpr hk))

/-- Every natural power `(k : ℝ) ^ m` is integrable under `truncNatLaw t μ` for finite `μ`. -/
theorem integrable_pow_truncNatLaw (t m : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (truncNatLaw t μ) := integrable_truncNatLaw t μ _

/-- Finite-sum formula for real expectations under `truncNatLaw t μ`. -/
theorem integral_truncNatLaw_eq_sum (t : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] (f : ℕ → ℝ) :
    ∫ k, f k ∂truncNatLaw t μ =
      μ.real (Set.Ioi t) * f 0 + ∑ k ∈ Finset.Iic t, μ.real {k} * f k := by
  have hint : Integrable (fun k : ℕ ↦ f (if k ≤ t then k else 0)) μ :=
    (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mp (integrable_truncNatLaw t μ f)
  rw [integral_truncNatLaw, ← integral_add_compl (Finset.measurableSet (Finset.Iic t)) hint,
    setIntegral_finset (Finset.Iic t) hint.integrableOn,
    show (Finset.Iic t : Set ℕ)ᶜ = Set.Ioi t by ext k; simp,
    setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ f 0) fun k hk ↦ by
      simp [not_le.mpr (mem_Ioi.mp hk)], setIntegral_const, smul_eq_mul, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_Iic.mp hk]

/-- Conditional distribution of `μ` on `ℕ` given the upper-bounded event `Set.Iic t`. -/
noncomputable def condLeLaw (t : ℕ) (μ : Measure ℕ) : Measure ℕ := μ[|Set.Iic t]

/-- Unfolding formula for `ProbabilityTheory.condLeLaw`. -/
lemma condLeLaw_def (t : ℕ) (μ : Measure ℕ) : condLeLaw t μ = μ[|Set.Iic t] := rfl

/-- Conditioning finite `μ` on `Set.Iic t` gives a probability measure when `μ (Set.Iic t) ≠ 0`. -/
theorem isProbabilityMeasure_condLeLaw {t : ℕ} {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h : μ (Set.Iic t) ≠ 0) : IsProbabilityMeasure (condLeLaw t μ) := cond_isProbabilityMeasure h

/-- The conditioned measure `condLeLaw t μ` assigns zero mass to `Set.Ioi t`. -/
@[simp, grind =]
theorem condLeLaw_Ioi_eq_zero (t : ℕ) (μ : Measure ℕ) : condLeLaw t μ (Set.Ioi t) = 0 := by
  rw [condLeLaw_def, cond_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Ioi t = ∅ by ext k; simp, measure_empty, mul_zero]

/-- Exact singleton mass formula for `condLeLaw t μ`. -/
theorem condLeLaw_singleton (t k : ℕ) (μ : Measure ℕ) :
    condLeLaw t μ {k} = if k ≤ t then (μ (Set.Iic t))⁻¹ * μ {k} else 0 := by
  rw [condLeLaw_def, cond_apply measurableSet_Iic]
  by_cases hkt : k ≤ t
  · rw [ite_eq_left hkt, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hkt)]
  · rw [ite_eq_right hkt, show Set.Iic t ∩ {k} = ∅ by ext j; simp; omega, measure_empty, mul_zero]

/-! ### Binomial mixtures and SIR offspring distributions -/

private lemma integrable_and_integral_bind_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (κ : α → Measure ℕ) (hκ : Measurable κ)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hκ_int : ∀ a, Integrable f (κ a))
    (hg_int : Integrable (fun a ↦ ∫ k, f k ∂κ a) μ) :
    Integrable f (μ.bind κ) ∧ ∫ k, f k ∂(μ.bind κ) = ∫ a, (∫ k, f k ∂κ a) ∂μ := by
  have hlint : ∫⁻ k, ENNReal.ofReal (f k) ∂(μ.bind κ) =
      ENNReal.ofReal (∫ a, (∫ k, f k ∂κ a) ∂μ) := by
    rw [Measure.lintegral_bind hκ.aemeasurable Measurable.of_discrete.aemeasurable]
    simp_rw [fun a ↦ (ofReal_integral_eq_lintegral_ofReal (hκ_int a) (ae_of_all _ hf)).symm]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ integral_nonneg hf)).symm
  have hint : Integrable f (μ.bind κ) := ⟨Measurable.of_discrete.aestronglyMeasurable,
    by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf), hlint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf)
    (integral_nonneg fun _ ↦ integral_nonneg hf)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf), hlint]

private lemma integrable_natCast_of_sq_integrable {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k), sq]; exact_mod_cast Nat.le_mul_self k)

/-- Binomial mixture law `μ.bind (fun k ↦ binomial k p)` on `ℕ`. -/
noncomputable def mixedBinomialLaw (μ : Measure ℕ) (p : unitInterval) : Measure ℕ :=
  μ.bind (fun k ↦ binomial k p)

/-- Unfolding formula for `ProbabilityTheory.mixedBinomialLaw`. -/
lemma mixedBinomialLaw_def (μ : Measure ℕ) (p : unitInterval) :
    mixedBinomialLaw μ p = μ.bind (fun k ↦ binomial k p) := rfl

/-- Mixing binomial laws against a probability measure on `ℕ` yields a probability measure. -/
instance isProbabilityMeasure_mixedBinomialLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : unitInterval) : IsProbabilityMeasure (mixedBinomialLaw μ p) :=
  ⟨by rw [mixedBinomialLaw_def, Measure.bind_apply MeasurableSet.univ
      Measurable.of_discrete.aemeasurable]; simp⟩

/-- Set evaluation formula for `mixedBinomialLaw μ p`. -/
@[simp]
theorem mixedBinomialLaw_apply (μ : Measure ℕ) (p : unitInterval) (s : Set ℕ) :
    mixedBinomialLaw μ p s = ∫⁻ k, binomial k p s ∂μ :=
  Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable

private lemma mixedBinomialLaw_bind_natCast {μ : Measure ℕ} (p : unitInterval)
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (mixedBinomialLaw μ p) ∧
      ∫ k : ℕ, (k : ℝ) ∂mixedBinomialLaw μ p = (p : ℝ) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have hint : ∀ k : ℕ, ∫ j : ℕ, (j : ℝ) ∂binomial k p = (p : ℝ) * (k : ℝ) := fun k ↦ by
    have h := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, k, p)))
    rwa [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id] at h
  have h := integrable_and_integral_bind_of_nonneg (fun k ↦ binomial k p) Measurable.of_discrete
    (fun k ↦ Nat.cast_nonneg k) (fun _ ↦ integrable_binomial _)
    (by simp_rw [hint]; exact h1.const_mul _)
  refine ⟨h.1, ?_⟩
  rw [mixedBinomialLaw_def, h.2]; simp_rw [hint, integral_const_mul]

/-- First-moment integrability under `mixedBinomialLaw μ p`. -/
theorem integrable_natCast_mixedBinomialLaw {μ : Measure ℕ} (p : unitInterval)
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (mixedBinomialLaw μ p) :=
  (mixedBinomialLaw_bind_natCast p h1).1

/-- Exact first moment of `mixedBinomialLaw μ p`. -/
theorem integral_natCast_mixedBinomialLaw {μ : Measure ℕ} (p : unitInterval)
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∫ k : ℕ, (k : ℝ) ∂mixedBinomialLaw μ p = (p : ℝ) * ∫ k : ℕ, (k : ℝ) ∂μ :=
  (mixedBinomialLaw_bind_natCast p h1).2

private lemma mixedBinomialLaw_bind_sq {μ : Measure ℕ} (p : unitInterval)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (mixedBinomialLaw μ p) ∧
      ∫ k : ℕ, (k : ℝ) ^ 2 ∂mixedBinomialLaw μ p =
        (p : ℝ) ^ 2 * ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ +
          (p : ℝ) * (1 - (p : ℝ)) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have h1 := integrable_natCast_of_sq_integrable h2
  have hint : ∀ k : ℕ, ∫ j : ℕ, (j : ℝ) ^ 2 ∂binomial k p =
      (p : ℝ) * (1 - (p : ℝ)) * (k : ℝ) + ((p : ℝ) * (k : ℝ)) ^ 2 := fun k ↦ by
    have h := TauCeti.Probability.integral_sq_id_map_cast_binomial k p
    rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
  have h := integrable_and_integral_bind_of_nonneg (fun k ↦ binomial k p) Measurable.of_discrete
    (fun k : ℕ ↦ sq_nonneg (k : ℝ)) (fun _ ↦ integrable_binomial _)
    (by simp_rw [hint, mul_pow]; exact (h1.const_mul _).add (h2.const_mul _))
  refine ⟨h.1, ?_⟩
  rw [mixedBinomialLaw_def, h.2]; simp_rw [hint, mul_pow]
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]; ring

/-- Second-moment integrability under `mixedBinomialLaw μ p`. -/
theorem integrable_sq_mixedBinomialLaw {μ : Measure ℕ} (p : unitInterval)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (mixedBinomialLaw μ p) :=
  (mixedBinomialLaw_bind_sq p h2).1

/-- Exact second moment of `mixedBinomialLaw μ p`. -/
theorem integral_sq_mixedBinomialLaw {μ : Measure ℕ} (p : unitInterval)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂mixedBinomialLaw μ p =
      (p : ℝ) ^ 2 * ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ +
        (p : ℝ) * (1 - (p : ℝ)) * ∫ k : ℕ, (k : ℝ) ∂μ :=
  (mixedBinomialLaw_bind_sq p h2).2

/-- Variance law for `mixedBinomialLaw μ p` (law of total variance). -/
theorem variance_natCast_mixedBinomialLaw {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (p : unitInterval) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Var[(Nat.cast : ℕ → ℝ); mixedBinomialLaw μ p] =
      (p : ℝ) ^ 2 * Var[(Nat.cast : ℕ → ℝ); μ] +
        (p : ℝ) * (1 - (p : ℝ)) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have hm := fun {ν : Measure ℕ} (h : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr h
  rw [variance_eq_sub (hm (integrable_sq_mixedBinomialLaw p h2)), variance_eq_sub (hm h2)]
  simp only [Pi.pow_apply, integral_sq_mixedBinomialLaw p h2,
    integral_natCast_mixedBinomialLaw p (integrable_natCast_of_sq_integrable h2)]; ring

/-- SIR transmission probability `1 - exp (-lam * x)` clamped to `[0, 1]`. -/
noncomputable def sirTransProb (lam x : ℝ) : unitInterval :=
  ⟨1 - Real.exp (-(max 0 lam * max 0 x)),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (le_max_left _ _) (le_max_left _ _)))),
    sub_le_self 1 (Real.exp_nonneg _)⟩

/-- Evaluation of `sirTransProb lam x` when `0 ≤ lam` and `0 ≤ x`. -/
lemma coe_sirTransProb_of_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    (sirTransProb lam x : ℝ) = 1 - Real.exp (-(lam * x)) := by
  simp [sirTransProb, max_eq_right hlam, max_eq_right hx]

private lemma measurable_coe_sirTransProb (lam : ℝ) :
    Measurable (fun x : ℝ ↦ (sirTransProb lam x : ℝ)) :=
  (continuous_const.sub (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.max continuous_id)).neg))).measurable

private lemma measurable_mixedBinomialLaw_sirTransProb (μ : Measure ℕ) (lam : ℝ) :
    Measurable (fun x : ℝ ↦ mixedBinomialLaw μ (sirTransProb lam x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp only [mixedBinomialLaw_apply, lintegral_countable', tsum_eq_iSup_sum, binomial_eq_sum_dirac,
    _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hp := measurable_coe_sirTransProb lam
  refine Measurable.iSup fun t ↦ Finset.measurable_sum t fun k _ ↦ Measurable.mul_const ?_ _
  exact Finset.measurable_sum _ fun j _ ↦
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul (hp.pow_const j)).mul
      ((measurable_const.sub hp).pow_const _))).mul_const _

/-- `Exp(1)`-mixed binomial SIR offspring law `Y | (D, I) ~ Bin(D, 1 - e^{-lam * I})`. -/
noncomputable def sirOffspringLaw (μ : Measure ℕ) (lam : ℝ) : Measure ℕ :=
  (expMeasure 1).bind (fun x ↦ mixedBinomialLaw μ (sirTransProb lam x))

/-- Unfolding formula for `ProbabilityTheory.sirOffspringLaw`. -/
lemma sirOffspringLaw_def (μ : Measure ℕ) (lam : ℝ) :
    sirOffspringLaw μ lam =
      (expMeasure 1).bind (fun x ↦ mixedBinomialLaw μ (sirTransProb lam x)) := rfl

/-- For any probability measure `μ` on `ℕ`, `sirOffspringLaw μ lam` is a probability measure. -/
instance isProbabilityMeasure_sirOffspringLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (lam : ℝ) :
    IsProbabilityMeasure (sirOffspringLaw μ lam) :=
  ⟨by
    have := isProbabilityMeasure_expMeasure one_pos
    rw [sirOffspringLaw_def, Measure.bind_apply MeasurableSet.univ
      (measurable_mixedBinomialLaw_sirTransProb μ lam).aemeasurable]; simp⟩

private lemma integrable_pow_sirTransProb (lam : ℝ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (sirTransProb lam x : ℝ) ^ m) (expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure one_pos
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_coe_sirTransProb lam).pow_const m).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sirTransProb lam x).2.1 m)]
      exact pow_le_one₀ (sirTransProb lam x).2.1 (sirTransProb lam x).2.2)

private lemma integral_sirTransProb_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, (sirTransProb lam x : ℝ) ∂expMeasure 1 = lam / (1 + lam) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hae : (fun x : ℝ ↦ (sirTransProb lam x : ℝ)) =ᵐ[expMeasure 1]
      fun x : ℝ ↦ 1 - Real.exp ((-lam) * x) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦ by
      dsimp only; rw [coe_sirTransProb_of_nonneg hlam.le hx.le, neg_mul]
  have hmgf : ∫ x : ℝ, Real.exp ((-lam) * x) ∂expMeasure 1 = 1 / (1 + lam) := by
    simpa [mgf, show (1 : ℝ) - -lam = 1 + lam by ring] using
      TauCeti.Probability.mgf_id_expMeasure one_pos (by linarith : -lam < 1)
  rw [integral_congr_ae hae, integral_sub (integrable_const 1)
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)),
    integral_const, hmgf, probReal_univ, one_smul]
  field_simp [show (1 : ℝ) + lam ≠ 0 by linarith]; ring

private lemma integral_sq_sirTransProb_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, (sirTransProb lam x : ℝ) ^ 2 ∂expMeasure 1 =
      2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam)) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hi : ∀ a > 0, Integrable (fun x : ℝ ↦ Real.exp ((-a) * x)) (expMeasure 1) := fun a ha ↦
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
  have hm : ∀ a > 0, ∫ x : ℝ, Real.exp ((-a) * x) ∂expMeasure 1 = 1 / (1 + a) := fun a ha ↦ by
    simpa [mgf, show (1 : ℝ) - -a = 1 + a by ring] using
      TauCeti.Probability.mgf_id_expMeasure one_pos (by linarith : -a < 1)
  have hae : (fun x : ℝ ↦ (sirTransProb lam x : ℝ) ^ 2) =ᵐ[expMeasure 1]
      fun x : ℝ ↦ (1 - 2 * Real.exp ((-lam) * x)) + Real.exp ((-(2 * lam)) * x) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦ by
      dsimp only; rw [coe_sirTransProb_of_nonneg hlam.le hx.le, sub_sq, one_pow, mul_one, sq,
        ← Real.exp_add, show -(lam * x) = (-lam) * x by ring,
        show (-lam) * x + (-lam) * x = (-(2 * lam)) * x by ring]
  have hsub : Integrable (fun x : ℝ ↦ 1 - 2 * Real.exp ((-lam) * x)) (expMeasure 1) :=
    (integrable_const 1).sub ((hi lam hlam).const_mul 2)
  rw [integral_congr_ae hae, integral_add hsub (hi (2 * lam) (by linarith)),
    integral_sub (integrable_const 1) ((hi lam hlam).const_mul 2), integral_const,
    integral_const_mul, hm lam hlam, hm (2 * lam) (by linarith), probReal_univ, one_smul]
  field_simp [show (1 : ℝ) + lam ≠ 0 by linarith, show (1 : ℝ) + 2 * lam ≠ 0 by linarith]; ring

private lemma sirOffspringLaw_bind_fn {μ : Measure ℕ} (lam : ℝ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    {a b : ℝ} (hint : ∀ x : ℝ, Integrable f (mixedBinomialLaw μ (sirTransProb lam x)))
    (hval : ∀ x : ℝ, ∫ k : ℕ, f k ∂mixedBinomialLaw μ (sirTransProb lam x) =
      a * (sirTransProb lam x : ℝ) ^ 2 + b * (sirTransProb lam x : ℝ)) :
    Integrable f (sirOffspringLaw μ lam) ∧
      ∫ k : ℕ, f k ∂sirOffspringLaw μ lam =
        a * (∫ x, (sirTransProb lam x : ℝ) ^ 2 ∂expMeasure 1) +
          b * (∫ x, (sirTransProb lam x : ℝ) ∂expMeasure 1) := by
  have h1p : Integrable (fun x : ℝ ↦ (sirTransProb lam x : ℝ)) (expMeasure 1) := by
    simpa only [pow_one] using integrable_pow_sirTransProb lam 1
  have h2p := integrable_pow_sirTransProb lam 2
  have hg : Integrable (fun x ↦ ∫ k : ℕ, f k ∂mixedBinomialLaw μ (sirTransProb lam x))
      (expMeasure 1) := by
    simp_rw [hval]; exact (h2p.const_mul _).add (h1p.const_mul _)
  have h := integrable_and_integral_bind_of_nonneg (fun x ↦ mixedBinomialLaw μ (sirTransProb lam x))
    (measurable_mixedBinomialLaw_sirTransProb μ lam) hf hint hg
  refine ⟨h.1, ?_⟩
  rw [sirOffspringLaw_def, h.2]; simp_rw [hval]
  rw [integral_add (h2p.const_mul _) (h1p.const_mul _), integral_const_mul, integral_const_mul]

/-- First-moment integrability under `sirOffspringLaw μ lam`. -/
theorem integrable_natCast_sirOffspringLaw {μ : Measure ℕ} (lam : ℝ)
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (sirOffspringLaw μ lam) :=
  (sirOffspringLaw_bind_fn lam (fun k ↦ Nat.cast_nonneg k) (a := 0) (b := ∫ k : ℕ, (k : ℝ) ∂μ)
    (fun _ ↦ integrable_natCast_mixedBinomialLaw _ h1) fun x ↦ by
      simp [integral_natCast_mixedBinomialLaw _ h1, mul_comm]).1

/-- Exact first moment of `sirOffspringLaw μ lam` for `0 < lam`. -/
theorem integral_natCast_sirOffspringLaw {μ : Measure ℕ} {lam : ℝ} (hlam : 0 < lam)
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∫ k : ℕ, (k : ℝ) ∂sirOffspringLaw μ lam = (lam / (1 + lam)) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have h := (sirOffspringLaw_bind_fn lam (fun k ↦ Nat.cast_nonneg k) (a := 0)
    (b := ∫ k : ℕ, (k : ℝ) ∂μ) (fun _ ↦ integrable_natCast_mixedBinomialLaw _ h1) fun x ↦ by
      simp [integral_natCast_mixedBinomialLaw _ h1, mul_comm]).2
  simpa [integral_sirTransProb_expMeasure hlam, mul_comm] using h

private lemma integral_sq_mixedBinomial_sirTransProb {μ : Measure ℕ} (lam : ℝ)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (x : ℝ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂mixedBinomialLaw μ (sirTransProb lam x) =
      (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂μ) * (sirTransProb lam x : ℝ) ^ 2 +
        (∫ k : ℕ, (k : ℝ) ∂μ) * (sirTransProb lam x : ℝ) := by
  rw [integral_sq_mixedBinomialLaw _ h2, show (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 - (k : ℝ) by funext k; ring,
    integral_sub h2 (integrable_natCast_of_sq_integrable h2)]; ring

/-- Second-moment integrability under `sirOffspringLaw μ lam`. -/
theorem integrable_sq_sirOffspringLaw {μ : Measure ℕ} (lam : ℝ)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (sirOffspringLaw μ lam) :=
  (sirOffspringLaw_bind_fn lam (fun _ ↦ sq_nonneg _)
    (fun _ ↦ integrable_sq_mixedBinomialLaw _ h2) (integral_sq_mixedBinomial_sirTransProb lam h2)).1

/-- Exact second moment of `sirOffspringLaw μ lam` for `0 < lam`. -/
theorem integral_sq_sirOffspringLaw {μ : Measure ℕ} {lam : ℝ} (hlam : 0 < lam)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂sirOffspringLaw μ lam =
      (2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam))) * ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂μ +
        (lam / (1 + lam)) * ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [(sirOffspringLaw_bind_fn lam (fun _ ↦ sq_nonneg _)
      (fun _ ↦ integrable_sq_mixedBinomialLaw _ h2)
      (integral_sq_mixedBinomial_sirTransProb lam h2)).2,
    integral_sq_sirTransProb_expMeasure hlam, integral_sirTransProb_expMeasure hlam]; ring

/-! ### Inverse-degree weighted shifted root law -/

/-- Inverse-degree weighted shifted measure on `ℕ` via `Measure.weighted` on `μ.map Nat.succ`. -/
noncomputable def invDegreeRootLaw (μ : Measure ℕ) : Measure ℕ :=
  (μ.map Nat.succ).weighted (fun k : ℕ ↦ ((k : ℝ≥0))⁻¹)

/-- Unfolding formula for `ProbabilityTheory.invDegreeRootLaw`. -/
lemma invDegreeRootLaw_def (μ : Measure ℕ) :
    invDegreeRootLaw μ = (μ.map Nat.succ).weighted (fun k : ℕ ↦ ((k : ℝ≥0))⁻¹) := rfl

private lemma lintegral_inv_succ_pos_and_ne_top (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    0 < ∫⁻ k : ℕ, ((((k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) ∂(μ.map Nat.succ) ∧
      (∫⁻ k : ℕ, ((((k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) ∂(μ.map Nat.succ)) ≠ ∞ := by
  rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
  refine ⟨by_contra fun hle ↦ ?_, ne_of_lt (lt_of_le_of_lt (lintegral_mono fun k ↦ by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k))
    (by simp : (∫⁻ _ : ℕ, 1 ∂μ) < ∞))⟩
  have hnull : μ Set.univ = 0 := measure_mono_null (fun k _ ↦ by simp)
    ((lintegral_eq_zero_iff Measurable.of_discrete).mp (nonpos_iff_eq_zero.mp (not_lt.mp hle)))
  simp at hnull

/-- For any probability measure `μ` on `ℕ`, `invDegreeRootLaw μ` is a probability measure. -/
instance isProbabilityMeasure_invDegreeRootLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (invDegreeRootLaw μ) :=
  Measure.isProbabilityMeasure_weighted
    (lintegral_inv_succ_pos_and_ne_top μ).1 (lintegral_inv_succ_pos_and_ne_top μ).2

/-- The inverse-degree weighted root law assigns zero mass to `{0}`. -/
@[simp, grind =]
theorem invDegreeRootLaw_singleton_zero (μ : Measure ℕ) : invDegreeRootLaw μ {0} = 0 := by
  rw [invDegreeRootLaw_def, Measure.weighted_apply _ _ (measurableSet_singleton 0),
    lintegral_singleton]; simp

/-- Exact singleton mass formula for `invDegreeRootLaw μ` at `k + 1`. -/
theorem invDegreeRootLaw_singleton_succ (μ : Measure ℕ) (k : ℕ) :
    invDegreeRootLaw μ {k + 1} =
      (∫⁻ j : ℕ, ((((j + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ)⁻¹ *
        (((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * μ {k}) := by
  rw [invDegreeRootLaw_def, Measure.weighted_apply _ _ (measurableSet_singleton (k + 1)),
    lintegral_singleton, lintegral_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (k + 1)),
    show Nat.succ ⁻¹' {k + 1} = {k} by ext j; simp]

/-- Upper tail decay of `invDegreeRootLaw μ` under `HasPowerLawTail μ c τ`:
`(invDegreeRootLaw μ).real (Set.Ici k) ≤ C * k ^ (1 - τ)` eventually. -/
theorem invDegreeRootLaw_tail_le_of_hasPowerLawTail {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {c τ : ℝ} (hμ : HasPowerLawTail μ c τ) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      (invDegreeRootLaw μ).real (Set.Ici k) ≤ C * (k : ℝ) ^ (1 - τ) := by
  set Z : ℝ≥0∞ := ∫⁻ k : ℕ, ((((k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) ∂(μ.map Nat.succ)
  have hZpos : 0 < Z := (lintegral_inv_succ_pos_and_ne_top μ).1
  have hZreal : 0 < Z.toReal := ENNReal.toReal_pos hZpos.ne' (lintegral_inv_succ_pos_and_ne_top μ).2
  have hshift : HasPowerLawTail (μ.map Nat.succ) c τ := by
    simpa only [show Nat.succ = (· + 1) by rfl] using hμ.map_add 1
  refine ⟨Z.toReal⁻¹ * (c + 1), mul_pos (inv_pos.mpr hZreal) (by linarith [hμ.c_pos]), ?_⟩
  filter_upwards [hshift.eventually_tail_bounds one_pos, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmeas : invDegreeRootLaw μ (Set.Ici k) ≤
      Z⁻¹ * ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * (μ.map Nat.succ) (Set.Ici k)) := by
    rw [invDegreeRootLaw_def, Measure.weighted_apply _ _ measurableSet_Ici]
    exact mul_le_mul_right (le_trans (setLIntegral_mono'
      (g := fun _ ↦ ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞))) measurableSet_Ici fun j hj ↦
        ENNReal.coe_le_coe.mpr (inv_anti₀ (by exact_mod_cast hk1) (by exact_mod_cast hj)))
      (by rw [setLIntegral_const])) _
  calc (invDegreeRootLaw μ).real (Set.Ici k)
      ≤ Z.toReal⁻¹ * ((k : ℝ)⁻¹ * (μ.map Nat.succ).real (Set.Ici k)) := by
        simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal,
          NNReal.coe_inv, NNReal.coe_natCast] using ENNReal.toReal_mono
            (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZpos.ne')
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))) hmeas
    _ ≤ Z.toReal⁻¹ * ((k : ℝ)⁻¹ * ((c + 1) * (k : ℝ) ^ (2 - τ))) := by gcongr; exact hk.2
    _ = Z.toReal⁻¹ * (c + 1) * (k : ℝ) ^ (1 - τ) := by
      rw [mul_left_comm _ (c + 1), ← rpow_neg_one (k : ℝ), ← rpow_add hk_pos,
        show (-1 : ℝ) + (2 - τ) = 1 - τ by ring]; ring

/-! ### Discrete Abel summation and Karamata truncated moment asymptotics -/

private lemma finset_Icc_one_succ (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma measureReal_singleton_eq_sub_Ici (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    μ.real {k} = μ.real (Set.Ici k) - μ.real (Set.Ici (k + 1)) := by
  have hadd : μ.real (Set.Ici k) = μ.real {k} + μ.real (Set.Ici (k + 1)) := by
    rw [show Set.Ici k = {k} ∪ Set.Ici (k + 1) by ext j; simp; omega,
      measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ici]
  linarith

/-- Discrete Abel summation identity for the truncated first moment of a finite measure on `ℕ`. -/
theorem sum_natCast_mul_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, (k : ℝ) * μ.real {k} =
      (∑ j ∈ Finset.Icc 1 t, μ.real (Set.Ici j)) - (t : ℝ) * μ.real (Set.Ici (t + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      measureReal_singleton_eq_sub_Ici μ (t + 1)]; push_cast; ring

/-- Discrete Abel summation identity for the truncated second moment of a finite measure on `ℕ`. -/
theorem sum_sq_mul_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ 2 * μ.real {k} =
      (∑ j ∈ Finset.Icc 1 t, (2 * (j : ℝ) - 1) * μ.real (Set.Ici j)) -
        (t : ℝ) ^ 2 * μ.real (Set.Ici (t + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      measureReal_singleton_eq_sub_Ici μ (t + 1)]; push_cast; ring

private lemma integral_truncNatLaw_of_zero (μ : Measure ℕ) [IsFiniteMeasure μ] (t : ℕ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    ∫ k : ℕ, f k ∂truncNatLaw t μ = ∑ k ∈ Finset.Icc 1 t, f k * μ.real {k} := by
  rw [integral_truncNatLaw_eq_sum, hf0, mul_zero, zero_add,
    show Finset.Iic t = insert 0 (Finset.Icc 1 t) by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), hf0, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma tendsto_sum_rpow_div {α : ℝ} (hα : -1 < α) :
    Tendsto (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ α) / ((t : ℝ) ^ (α + 1)))
      atTop (𝓝 (1 / (α + 1))) := by
  have hbound : ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) ^ (α + 1) - 1) / (α + 1) - (t : ℝ) ^ α ≤ ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ α ∧
        ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ α ≤
          ((t : ℝ) ^ (α + 1) - 1) / (α + 1) + 1 + (t : ℝ) ^ α := fun t ht ↦ by
    have hsplit : ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ α =
        (∑ j ∈ Finset.Ico 1 t, (j : ℝ) ^ α) + (t : ℝ) ^ α := by
      rw [show Finset.Icc 1 t = Finset.Ico 1 (t + 1) by ext j; simp, Finset.sum_Ico_succ_top ht]
    have hshift : ∑ i ∈ Finset.Ico 1 t, ((i + 1 : ℕ) : ℝ) ^ α =
        ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ α - 1 := by
      rw [Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ) ^ α) 1 t 1,
        show Finset.Icc 1 t = Finset.Ico 1 (t + 1) by ext j; simp,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < t + 1)]
      simp
    have hint : ∫ x in ((1 : ℕ) : ℝ)..(t : ℝ), x ^ α = ((t : ℝ) ^ (α + 1) - 1) / (α + 1) := by
      rw [Nat.cast_one, integral_rpow (Or.inr ⟨hα.ne', by simp [ht]⟩), one_rpow]
    have hn : 0 ≤ (t : ℝ) ^ α := rpow_nonneg (Nat.cast_nonneg t) α
    rcases le_or_gt 0 α with hα0 | hα0
    · have hmon : MonotoneOn (fun x : ℝ ↦ x ^ α) (Icc ((1 : ℕ) : ℝ) t) :=
        fun x hx y _ hxy ↦ rpow_le_rpow (le_trans zero_le_one (by simpa using hx.1)) hxy hα0
      have h1 := hmon.sum_le_integral_Ico ht; have h2 := hmon.integral_le_sum_Ico ht
      rw [hint] at h1 h2; exact ⟨by linarith, by linarith⟩
    · have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Icc ((1 : ℕ) : ℝ) t) :=
        fun x hx y _ hxy ↦
          rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (by simpa using hx.1)) hxy hα0.le
      have h1 := hanti.integral_le_sum_Ico ht; have h2 := hanti.sum_le_integral_Ico ht
      rw [hint] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hβ : 0 < α + 1 := by linarith
  have h1_div : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ (α + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)
  have hmain : Tendsto (fun t : ℕ ↦ (((t : ℝ) ^ (α + 1) - 1) / (α + 1)) / (t : ℝ) ^ (α + 1))
      atTop (𝓝 (1 / (α + 1))) :=
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1_div).div_const (α + 1) :
      Tendsto (fun t : ℕ ↦ ((1 : ℝ) - 1 / (t : ℝ) ^ (α + 1)) / (α + 1))
        atTop (𝓝 (1 / (α + 1)))).congr' ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ by
      dsimp only; have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      field_simp [(rpow_pos_of_pos ht_pos _).ne', hβ.ne'])
  have hpow_div : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ α / (t : ℝ) ^ (α + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ by
        dsimp only [Function.comp_apply]; have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        rw [← rpow_sub ht_pos, show α - (α + 1) = -1 by ring, rpow_neg_one])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmain.sub hpow_div)
    (by simpa using (hmain.add h1_div).add hpow_div)
    ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (hbound t ht).1 (rpow_nonneg (Nat.cast_nonneg t) _))
    ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ by
      simpa only [add_div, one_div] using
        div_le_div_of_nonneg_right (hbound t ht).2 (rpow_nonneg (Nat.cast_nonneg t) _))

private lemma tendsto_sum_inv_div_log :
    Tendsto (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, (j : ℝ)⁻¹) / Real.log (t : ℝ)) atTop (𝓝 1) := by
  have hharm : ∀ t : ℕ, (harmonic t : ℝ) = ∑ j ∈ Finset.Icc 1 t, (j : ℝ)⁻¹ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
        finset_Icc_one_succ, Finset.sum_insert (by simp), add_comm]
  have hlog : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (by simpa using tendsto_const_nhds.add (Real.tendsto_harmonic_sub_log.div_atTop hlog) :
      Tendsto (fun t : ℕ ↦ 1 + ((harmonic t : ℝ) - Real.log (t : ℝ)) / Real.log (t : ℝ))
        atTop (𝓝 1)).congr' ((eventually_ge_atTop (2 : ℕ)).mono fun t ht ↦ ?_)
  dsimp only; rw [hharm t, sub_div, div_self
    (Real.log_pos (by exact_mod_cast (by omega : 1 < t))).ne']; ring

private lemma tendsto_sum_div_of_asymp {a b g : ℕ → ℝ} {C L : ℝ}
    (hL : 0 < L) (hg : Tendsto g atTop atTop)
    (hB : Tendsto (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, b j) / g t) atTop (𝓝 L))
    (hab : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, (C - ε) * b j ≤ a j ∧ a j ≤ (C + ε) * b j) :
    Tendsto (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, a j) / g t) atTop (𝓝 (C * L)) := by
  have hupper : ∀ {u : ℕ → ℝ} {K δ : ℝ}, 0 < δ → (∀ᶠ j : ℕ in atTop, u j ≤ K * b j) →
      ∀ᶠ t : ℕ in atTop, (∑ j ∈ Finset.Icc 1 t, u j) / g t < K * L + δ :=
    fun {u K δ} hδ huk ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp huk
    let N₁ : ℕ := max N 1
    let c0 : ℝ := ∑ j ∈ Finset.Icc 1 (N₁ - 1), (u j - K * b j)
    have hhi : Tendsto (fun t : ℕ ↦ c0 / g t + K * ((∑ j ∈ Finset.Icc 1 t, b j) / g t))
        atTop (𝓝 (K * L)) := by
      simpa using ((tendsto_const_nhds (x := c0)).div_atTop hg).add (hB.const_mul K)
    filter_upwards [hhi.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ)),
      hg.eventually_gt_atTop 0, eventually_ge_atTop N₁] with t hlt hgpos hNt
    have hsplit : ∀ w : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 t, w j =
        (∑ j ∈ Finset.Icc 1 (N₁ - 1), w j) + ∑ j ∈ Finset.Icc N₁ t, w j := fun w ↦ by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          simp only [Finset.mem_Icc] at hj1 hj2; omega)]
      congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have htail := Finset.sum_le_sum (s := Finset.Icc N₁ t) fun j hj ↦
      hN j (le_trans (le_max_left N 1) (Finset.mem_Icc.mp hj).1)
    rw [← Finset.mul_sum] at htail
    refine lt_of_le_of_lt ?_ hlt
    rw [← mul_div_assoc, ← add_div]; refine div_le_div_of_nonneg_right ?_ hgpos.le
    simp only [c0, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hsplit u, hsplit b, mul_add]
    linarith
  refine (nhds_basis_Ioo_pos (C * L)).tendsto_right_iff.mpr fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * L)
  have hεL : ε * L = δ / 2 := by dsimp [ε]; field_simp [hL.ne']
  filter_upwards [hupper (half_pos hδ) ((hab ε (by positivity)).mono fun _ hj ↦ hj.2),
    hupper (u := fun j ↦ -a j) (K := -(C - ε)) (half_pos hδ)
      ((hab ε (by positivity)).mono fun _ hj ↦ by linarith [hj.1])] with t h1 h2
  simp only [Finset.sum_neg_distrib, neg_div] at h2; exact ⟨by linarith, by linarith⟩

section KaramataAsymptotics
variable {μ : Measure ℕ} {c τ : ℝ}

private lemma HasPowerLawTail.tendsto_boundary_term (h : HasPowerLawTail μ c τ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (τ - 2) * μ.real (Set.Ici (t + 1))) atTop (𝓝 c) := by
  refine h.tendsto_comp_of_div_one (tendsto_add_atTop_nat 1)
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ ht ↦ by exact_mod_cast ht) ?_
  refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num) :
      Tendsto (fun t : ℕ ↦ (1 + (t : ℝ)⁻¹)⁻¹) atTop (𝓝 1)).congr'
    ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ by
      dsimp only; have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [ht0, (by positivity : (t : ℝ) + 1 ≠ 0)])

private lemma HasPowerLawTail.eventually_linear_tail_bounds (h : HasPowerLawTail μ c τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (2 * c - ε) * (j : ℝ) ^ (3 - τ) ≤ (2 * (j : ℝ) - 1) * μ.real (Set.Ici j) ∧
        (2 * (j : ℝ) - 1) * μ.real (Set.Ici j) ≤ (2 * c + ε) * (j : ℝ) ^ (3 - τ) := by
  have h2 : Tendsto (fun j : ℕ ↦ (2 : ℝ) - (j : ℝ)⁻¹) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (τ - 3) * ((2 * (j : ℝ) - 1) * μ.real (Set.Ici j)))
      atTop (𝓝 (2 * c)) :=
    (h2.mul h.tendsto).congr' ((eventually_ge_atTop (1 : ℕ)).mono fun j hj ↦ by
      dsimp only; have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      have hpow : (j : ℝ) ^ (τ - 3) * (j : ℝ) = (j : ℝ) ^ (τ - 2) := by
        rw [show (j : ℝ) ^ (τ - 3) * (j : ℝ) = (j : ℝ) ^ (τ - 3) * (j : ℝ) ^ (1 : ℝ) by
          rw [rpow_one], ← rpow_add hj_pos]; congr 1; ring
      have h2j : (2 - (j : ℝ)⁻¹) * (j : ℝ) = 2 * (j : ℝ) - 1 := by field_simp [hj_pos.ne']
      rw [← hpow, show (2 - (j : ℝ)⁻¹) * ((j : ℝ) ^ (τ - 3) * (j : ℝ) * μ.real (Set.Ici j)) =
        (j : ℝ) ^ (τ - 3) * (((2 - (j : ℝ)⁻¹) * (j : ℝ)) * μ.real (Set.Ici j)) by ring, h2j])
  simpa only [show -(τ - 3) = 3 - τ by ring] using eventually_rpow_bounds_of_tendsto hε
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hj ↦ by exact_mod_cast hj) hlim

private lemma HasPowerLawTail.tendsto_abel_div_rpow (h : HasPowerLawTail μ c τ)
    {m : ℕ} {a : ℕ → ℝ} {C : ℝ} (hτ : τ < (m : ℝ) + 2)
    (ha : ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
      (C - ε) * (j : ℝ) ^ ((m : ℝ) + 1 - τ) ≤ a j ∧ a j ≤ (C + ε) * (j : ℝ) ^ ((m : ℝ) + 1 - τ))
    (habel : ∀ t : ℕ, ∫ k : ℕ, (k : ℝ) ^ m ∂truncNatLaw t μ =
      (∑ j ∈ Finset.Icc 1 t, a j) - (t : ℝ) ^ m * μ.real (Set.Ici (t + 1))) :
    Tendsto (fun t : ℕ ↦ (∫ k : ℕ, (k : ℝ) ^ m ∂truncNatLaw t μ) /
        ((t : ℝ) ^ ((m : ℝ) + 2 - τ)))
      atTop (𝓝 (C / ((m : ℝ) + 2 - τ) - c)) := by
  have hmτ : 0 < (m : ℝ) + 2 - τ := sub_pos.mpr hτ
  have hsum : Tendsto (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, a j) / ((t : ℝ) ^ ((m : ℝ) + 2 - τ)))
      atTop (𝓝 (C * (1 / ((m : ℝ) + 2 - τ)))) :=
    tendsto_sum_div_of_asymp (b := fun j ↦ (j : ℝ) ^ ((m : ℝ) + 1 - τ)) (by positivity)
      ((tendsto_rpow_atTop hmτ).comp tendsto_natCast_atTop_atTop)
      (by simpa [show (m : ℝ) + 1 - τ + 1 = (m : ℝ) + 2 - τ by ring] using
        tendsto_sum_rpow_div (by linarith : -1 < (m : ℝ) + 1 - τ)) ha
  have hbd : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ m * μ.real (Set.Ici (t + 1)) /
      ((t : ℝ) ^ ((m : ℝ) + 2 - τ))) atTop (𝓝 c) :=
    h.tendsto_boundary_term.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ by
      dsimp only; have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      rw [mul_div_right_comm, show (t : ℝ) ^ m / (t : ℝ) ^ ((m : ℝ) + 2 - τ) = (t : ℝ) ^ (τ - 2) by
        rw [← rpow_natCast (t : ℝ) m, ← rpow_sub ht_pos]; congr 1; ring])
  have hdiff := hsum.sub hbd
  rw [mul_one_div] at hdiff; exact hdiff.congr fun t ↦ by rw [habel t, sub_div]

private lemma HasPowerLawTail.tendsto_abel_div_log {m : ℕ} {a : ℕ → ℝ} {C : ℝ}
    (h : HasPowerLawTail μ c ((m : ℝ) + 2))
    (ha : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, (C - ε) * (j : ℝ)⁻¹ ≤ a j ∧ a j ≤ (C + ε) * (j : ℝ)⁻¹)
    (habel : ∀ t : ℕ, ∫ k : ℕ, (k : ℝ) ^ m ∂truncNatLaw t μ =
      (∑ j ∈ Finset.Icc 1 t, a j) - (t : ℝ) ^ m * μ.real (Set.Ici (t + 1))) :
    Tendsto (fun t : ℕ ↦ (∫ k : ℕ, (k : ℝ) ^ m ∂truncNatLaw t μ) / Real.log (t : ℝ))
      atTop (𝓝 C) := by
  have hlog : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff := (tendsto_sum_div_of_asymp (b := fun j ↦ (j : ℝ)⁻¹) one_pos hlog
    tendsto_sum_inv_div_log ha).sub ((by
      simpa only [add_sub_cancel_right, rpow_natCast] using h.tendsto_boundary_term :
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ m * μ.real (Set.Ici (t + 1))) atTop (𝓝 c)).div_atTop hlog)
  rw [mul_one, sub_zero] at hdiff; exact hdiff.congr fun t ↦ by rw [habel t, sub_div]

variable [IsProbabilityMeasure μ]

/-- Truncated first-moment asymptotic for `2 < τ < 3`. -/
theorem HasPowerLawTail.tendsto_integral_truncNatLaw_div_rpow (h : HasPowerLawTail μ c τ)
    (hτ : τ < 3) :
    Tendsto (fun t : ℕ ↦ (∫ k : ℕ, (k : ℝ) ∂truncNatLaw t μ) / ((t : ℝ) ^ (3 - τ)))
      atTop (𝓝 ((τ - 2) / (3 - τ) * c)) := by
  simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 2 - τ = 3 - τ by ring,
    show c / (3 - τ) - c = (τ - 2) / (3 - τ) * c by
      field_simp [(sub_pos.mpr hτ).ne']; ring] using
    h.tendsto_abel_div_rpow (m := 1) (C := c) (by norm_num; linarith)
      (fun _ hε ↦ by simpa [show (1 : ℝ) + 1 - τ = 2 - τ by ring] using h.eventually_tail_bounds hε)
      (fun t ↦ by
        simp only [pow_one]
        rw [integral_truncNatLaw_of_zero μ t Nat.cast_zero, sum_natCast_mul_measureReal_singleton])

/-- Truncated first-moment logarithmic asymptotic at the critical exponent `τ = 3`. -/
theorem HasPowerLawTail.tendsto_integral_truncNatLaw_div_log (h : HasPowerLawTail μ c 3) :
    Tendsto (fun t : ℕ ↦ (∫ k : ℕ, (k : ℝ) ∂truncNatLaw t μ) / Real.log (t : ℝ)) atTop (𝓝 c) := by
  simpa only [pow_one] using HasPowerLawTail.tendsto_abel_div_log (m := 1) (C := c)
    (by norm_num; exact h) (fun _ hε ↦ (h.eventually_tail_bounds hε).mono fun _ hj ↦ by
      simpa only [show (2 : ℝ) - 3 = -1 by norm_num, rpow_neg_one] using hj)
    (fun t ↦ by
      simp only [pow_one]
      rw [integral_truncNatLaw_of_zero μ t Nat.cast_zero, sum_natCast_mul_measureReal_singleton])

/-- Finite first moment for `3 < τ`: `k ↦ (k : ℝ)` is integrable under `μ`. -/
theorem HasPowerLawTail.integrable_natCast (h : HasPowerLawTail μ c τ) (hτ : 3 < τ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
  simpa only [rpow_one] using (h.integrable_rpow_iff one_pos).mpr (by linarith)

/-- Truncated first-moment convergence for `3 < τ`. -/
theorem HasPowerLawTail.tendsto_integral_truncNatLaw (h : HasPowerLawTail μ c τ) (hτ : 3 < τ) :
    Tendsto (fun t : ℕ ↦ ∫ k : ℕ, (k : ℝ) ∂truncNatLaw t μ)
      atTop (𝓝 (∫ k : ℕ, (k : ℝ) ∂μ)) := by
  simp_rw [integral_truncNatLaw]
  refine tendsto_integral_of_dominated_convergence (fun k : ℕ ↦ (k : ℝ))
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (h.integrable_natCast hτ)
    (fun _ ↦ ae_of_all _ fun k ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
      · simp)
    (ae_of_all _ fun k ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop k).mono fun t ht ↦ by simp [ht]))

/-- Truncated second-moment asymptotic for `2 < τ < 4`. -/
theorem HasPowerLawTail.tendsto_integral_sq_truncNatLaw_div_rpow (h : HasPowerLawTail μ c τ)
    (hτ : τ < 4) :
    Tendsto (fun t : ℕ ↦ (∫ k : ℕ, (k : ℝ) ^ 2 ∂truncNatLaw t μ) / ((t : ℝ) ^ (4 - τ)))
      atTop (𝓝 ((τ - 2) / (4 - τ) * c)) := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) + 2 - τ = 4 - τ by ring,
    show 2 * c / (4 - τ) - c = (τ - 2) / (4 - τ) * c by
      field_simp [(sub_pos.mpr hτ).ne']; ring] using
    h.tendsto_abel_div_rpow (m := 2) (C := 2 * c) (by norm_num; linarith)
      (fun _ hε ↦ by
        simpa [show (2 : ℝ) + 1 - τ = 3 - τ by ring] using h.eventually_linear_tail_bounds hε)
      (fun t ↦ by
        rw [integral_truncNatLaw_of_zero μ t (by norm_num), sum_sq_mul_measureReal_singleton])

/-- Truncated second-moment logarithmic asymptotic at the critical exponent `τ = 4`. -/
theorem HasPowerLawTail.tendsto_integral_sq_truncNatLaw_div_log (h : HasPowerLawTail μ c 4) :
    Tendsto (fun t : ℕ ↦ (∫ k : ℕ, (k : ℝ) ^ 2 ∂truncNatLaw t μ) / Real.log (t : ℝ))
      atTop (𝓝 (2 * c)) :=
  HasPowerLawTail.tendsto_abel_div_log (m := 2) (C := 2 * c) (by norm_num; exact h)
    (fun _ hε ↦ (h.eventually_linear_tail_bounds hε).mono fun _ hj ↦ by
      simpa only [show (3 : ℝ) - 4 = -1 by norm_num, rpow_neg_one] using hj)
    (fun t ↦ by
      rw [integral_truncNatLaw_of_zero μ t (by norm_num), sum_sq_mul_measureReal_singleton])

/-- Logarithmic upper bound on the truncated second moment at the critical exponent `τ = 4`. -/
theorem HasPowerLawTail.eventually_integral_sq_truncNatLaw_le_mul_log (h : HasPowerLawTail μ c 4) :
    ∃ C > 0, ∀ᶠ t : ℕ in atTop,
      ∫ k : ℕ, (k : ℝ) ^ 2 ∂truncNatLaw t μ ≤ C * Real.log (t : ℝ) := by
  refine ⟨2 * c + 1, by linarith [h.c_pos], ?_⟩
  filter_upwards [h.tendsto_integral_sq_truncNatLaw_div_log.eventually
      (Iio_mem_nhds (by linarith : 2 * c < 2 * c + 1)),
    eventually_ge_atTop (2 : ℕ)] with t ht ht2
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < t)))).mp ht.le

/-- Finite second moment for `4 < τ`: `k ↦ (k : ℝ) ^ 2` is integrable under `μ`. -/
theorem HasPowerLawTail.integrable_sq (h : HasPowerLawTail μ c τ) (hτ : 4 < τ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := by
  simpa only [rpow_two] using (h.integrable_rpow_iff two_pos).mpr (by linarith)

end KaramataAsymptotics

end ProbabilityTheory
