module

public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exponential Tail Bounds, Truncated Moments, and Chi-Squared Tails

This module develops exponential upper-tail bounds for real-valued random variables, layer-cake
identities and sharp bounds for truncated excess and upper-tail integrals, exponential tail
bounds and threshold refutations for squared standard Gaussian and one-degree-of-freedom
chi-squared random variables, and `[Nontrivial]` separation witnesses:

1. **Exponential tail predicate (`ProbabilityTheory.HasExpTail`)**: `0 < K`, `0 < β`, and
   `μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-t / β))` for all `t > 0`, avoiding the
   infinite-measure `Measure.real ⊤ = 0` vacuity hazard while giving `Measure.real`,
   weak-exceedance, a.e. monotonicity, scaling, bounded constructors, pushforward, and `0⁺`
   threshold extraction.
2. **Layer-cake excess and truncated tail integrals**: integrability, layer-cake formulas, and
   exponential upper bounds `≤ K * β * exp (-u / β)` for `{u ≤ X}.indicator (X - u)` and
   `≤ K * (a + β) * exp (-a / β)` for `{a < X}.indicator X` (`u, a ≥ 0`) without
   `[IsFiniteMeasure]`, plus the logarithmic truncation bound `≤ K * β * s ^ 2 * (1 + log n) / n`.
3. **Standard Gaussian square and $\chi^2(1)$ tails**: Chernoff bound `exp (-t / 2)` via
   `ProbabilityTheory.gaussianQ`, sharp MGF bound `K = 1 / √(1 - 2 / β)` (`β > 2`) via
   `TauCeti.Probability.mgf_mul_sq_gaussianReal` and `TauCeti.Probability.gaussianReal_map_sq`,
   and refutation of `K = √(1 - 2 / β)` via `t → 0⁺`.
4. **Nontrivial witnesses**: positive witness `(ℝ, gaussianReal 0 1, x ↦ x ^ 2)` and negative
   witness on `ℕ` with `μ {k} = ((k + 1) * (k + 2))⁻¹` and `X k = (k : ℝ)`.

## Main declarations

* `ProbabilityTheory.HasExpTail`, `ProbabilityTheory.hasExpTail_def`,
  `ProbabilityTheory.hasExpTail_iff`, `ProbabilityTheory.hasExpTail_iff_measureReal`,
  `ProbabilityTheory.HasExpTail.pos_const`, `ProbabilityTheory.HasExpTail.pos_scale`,
  `ProbabilityTheory.HasExpTail.measure_gt_le`, `ProbabilityTheory.HasExpTail.measureReal_gt_le`,
  `ProbabilityTheory.HasExpTail.measure_ge_le`, `ProbabilityTheory.HasExpTail.measureReal_ge_le`,
  `ProbabilityTheory.HasExpTail.congr_ae`, `ProbabilityTheory.HasExpTail.mono_fun`,
  `ProbabilityTheory.HasExpTail.mono_params`, `ProbabilityTheory.HasExpTail.const_mul_scale`,
  `ProbabilityTheory.HasExpTail.div_const_scale`, `ProbabilityTheory.hasExpTail_of_le_nonpos`,
  `ProbabilityTheory.hasExpTail_of_ae_le`, `ProbabilityTheory.hasExpTail_map`,
  `ProbabilityTheory.exists_pos_tail_threshold_of_lt_tendsto`,
  `ProbabilityTheory.exists_pos_tail_threshold_of_measureReal_lt_zero_pos`.
* `ProbabilityTheory.integrable_indicator_sub_of_hasExpTail`,
  `ProbabilityTheory.setIntegral_sub_ge_eq_integral_Ioi`,
  `ProbabilityTheory.setIntegral_sub_ge_le_of_hasExpTail`,
  `ProbabilityTheory.integral_indicator_sub_ge_le_of_hasExpTail`,
  `ProbabilityTheory.integrable_indicator_gt_of_hasExpTail`,
  `ProbabilityTheory.setIntegral_gt_eq_add`, `ProbabilityTheory.setIntegral_gt_le_of_hasExpTail`,
  `ProbabilityTheory.integral_indicator_gt_le_of_hasExpTail`,
  `ProbabilityTheory.integral_indicator_sq_gt_log_le`.
* `ProbabilityTheory.measure_sq_gt_gaussianReal_le_exp`,
  `ProbabilityTheory.measureReal_sq_gt_gaussianReal_le_exp`,
  `ProbabilityTheory.hasExpTail_sq_gaussianReal_one`,
  `ProbabilityTheory.hasExpTail_sq_gaussianReal_inv_sqrt`,
  `ProbabilityTheory.hasExpTail_id_chiSquaredMeasure_one`,
  `ProbabilityTheory.hasExpTail_id_chiSquaredMeasure_one_inv_sqrt`,
  `ProbabilityTheory.not_hasExpTail_sq_gaussianReal_sqrt`.
* `ProbabilityTheory.exists_nontrivial_hasExpTail`,
  `ProbabilityTheory.exists_nontrivial_not_hasExpTail`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Exponential tail predicate and basic API -/

/-- A real random variable $X$ has **exponential upper tails** with constant $K > 0$ and scale
$\beta > 0$ under a measure $\mu$ if $\mu(\{X > t\}) \le K e^{-t / \beta}$ for every $t > 0$,
formulated in `ℝ≥0∞` via `ENNReal.ofReal`. -/
def HasExpTail {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (K β : ℝ)
    (μ : Measure Ω := by volume_tac) : Prop :=
  0 < K ∧ 0 < β ∧ ∀ t : ℝ, 0 < t → μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-t / β))

section SetHelpers

variable {Ω : Type*}

private lemma iUnion_gt_nat_inv (X : Ω → ℝ) :
    (⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < X ω}) = {ω | 0 < X ω} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hn⟩ ↦ lt_trans (by positivity) hn, fun h0 ↦ exists_nat_one_div_lt h0⟩

private lemma monotone_gt_nat_inv (X : Ω → ℝ) :
    Monotone (fun n : ℕ ↦ {ω | 1 / ((n : ℝ) + 1) < X ω}) := by
  intro m n hmn ω hω
  have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact hdiv.trans_lt hω

private lemma indicator_sub_ge_eq_max (X : Ω → ℝ) (u : ℝ) :
    {ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u) = fun ω ↦ max (X ω - u) 0 := by
  ext ω
  by_cases h : u ≤ X ω
  · simp [Set.indicator_of_mem (show ω ∈ {ω | u ≤ X ω} from h), sub_nonneg.mpr h]
  · simp [Set.indicator_of_notMem (show ω ∉ {ω | u ≤ X ω} from h),
      sub_nonpos.mpr (le_of_not_ge h)]

private lemma set_gt_indicator_sub_ge (X : Ω → ℝ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    {ω | t < {ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u) ω} = {ω | u + t < X ω} := by
  rw [indicator_sub_ge_eq_max]
  ext ω
  simp only [Set.mem_ofPred_eq, lt_max_iff]
  exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ Or.inl (by linarith)⟩

end SetHelpers

section HasExpTailAPI

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {K β : ℝ} {μ : Measure Ω}

/-- Definitional expansion of `ProbabilityTheory.HasExpTail`. -/
lemma hasExpTail_def (X : Ω → ℝ) (K β : ℝ) (μ : Measure Ω) :
    HasExpTail X K β μ =
      (0 < K ∧ 0 < β ∧
        ∀ t : ℝ, 0 < t → μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-t / β))) :=
  rfl

/-- Characterization of `ProbabilityTheory.HasExpTail` via `ENNReal`-valued tail measures. -/
@[simp, grind =]
theorem hasExpTail_iff (X : Ω → ℝ) (K β : ℝ) (μ : Measure Ω) :
    HasExpTail X K β μ ↔
      0 < K ∧ 0 < β ∧
        ∀ t : ℝ, 0 < t → μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-t / β)) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.HasExpTail` via real-valued tail probabilities
`μ.real` on a finite measure space. -/
theorem hasExpTail_iff_measureReal [IsFiniteMeasure μ] :
    HasExpTail X K β μ ↔
      0 < K ∧ 0 < β ∧ ∀ t : ℝ, 0 < t → μ.real {ω | t < X ω} ≤ K * Real.exp (-t / β) := by
  refine ⟨fun ⟨hK, hβ, h⟩ ↦ ⟨hK, hβ, fun t ht ↦ ?_⟩, fun ⟨hK, hβ, h⟩ ↦ ⟨hK, hβ, fun t ht ↦ ?_⟩⟩
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h t ht)
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h t ht)

/-- Positivity of the multiplicative constant `K` in `HasExpTail X K β μ`. -/
theorem HasExpTail.pos_const (h : HasExpTail X K β μ) : 0 < K := h.1

/-- Positivity of the exponential scale `β` in `HasExpTail X K β μ`. -/
theorem HasExpTail.pos_scale (h : HasExpTail X K β μ) : 0 < β := h.2.1

/-- Strict-exceedance `ENNReal` tail bound at any positive threshold `t > 0`. -/
theorem HasExpTail.measure_gt_le (h : HasExpTail X K β μ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < X ω} ≤ ENNReal.ofReal (K * Real.exp (-t / β)) :=
  h.2.2 t ht

/-- Strict-exceedance real-valued tail bound at any positive threshold `t > 0`, without requiring
`[IsFiniteMeasure μ]`. -/
theorem HasExpTail.measureReal_gt_le (h : HasExpTail X K β μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < X ω} ≤ K * Real.exp (-t / β) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.pos_const.le (Real.exp_nonneg _))
    (h.measure_gt_le ht)

/-- Weak-exceedance `ENNReal` tail bound `μ {ω | t ≤ X ω} ≤ ENNReal.ofReal (K * exp (-t / β))`
at any positive threshold `t > 0`, without measurability or finiteness assumptions. -/
theorem HasExpTail.measure_ge_le (h : HasExpTail X K β μ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω} ≤ ENNReal.ofReal (K * Real.exp (-t / β)) := by
  let s : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ mul_pos ht
    (sub_pos.mpr ((one_div_lt_one_div_of_lt one_pos (by linarith)).trans_eq one_div_one))
  have hs_lt : ∀ n : ℕ, s n < t := fun n ↦
    mul_lt_of_lt_one_right ht (sub_lt_self 1 (by positivity))
  have hle : ∀ n : ℕ, μ {ω | t ≤ X ω} ≤ ENNReal.ofReal (K * Real.exp (-s n / β)) := fun n ↦
    (measure_mono fun ω hω ↦ (hs_lt n).trans_le hω).trans (h.measure_gt_le (hs_pos n))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    rw [← mul_one t, ← sub_zero (1 : ℝ)]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  exact ge_of_tendsto (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul
    (Real.continuous_exp.continuousAt.tendsto.comp (hs_tend.neg.div_const β))))
    (Eventually.of_forall hle)

/-- Weak-exceedance real-valued tail bound `μ.real {ω | t ≤ X ω} ≤ K * exp (-t / β)` at any
positive threshold `t > 0`. -/
theorem HasExpTail.measureReal_ge_le (h : HasExpTail X K β μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} ≤ K * Real.exp (-t / β) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.pos_const.le (Real.exp_nonneg _))
    (h.measure_ge_le ht)

/-- Pointwise a.e.-domination monotonicity for `HasExpTail`: if `Y ≤ᵐ[μ] X`, then `Y` inherits
any exponential tail bound of `X`. -/
theorem HasExpTail.mono_fun (h : HasExpTail X K β μ) (hYX : Y ≤ᵐ[μ] X) : HasExpTail Y K β μ := by
  refine ⟨h.pos_const, h.pos_scale, fun t ht ↦ ?_⟩
  have hsub : {ω | t < Y ω} ≤ᵐ[μ] {ω | t < X ω} := hYX.mono fun ω hω hY ↦ hY.trans_le hω
  exact (measure_mono_ae hsub).trans (h.measure_gt_le ht)

/-- Almost-everywhere equality invariance for `HasExpTail`. -/
theorem HasExpTail.congr_ae (h : HasExpTail X K β μ) (hXY : X =ᵐ[μ] Y) : HasExpTail Y K β μ :=
  h.mono_fun hXY.symm.le

/-- Parameter monotonicity for `HasExpTail`: increasing `K` or `β` preserves the tail bound. -/
theorem HasExpTail.mono_params (h : HasExpTail X K β μ) {K' β' : ℝ}
    (hK : K ≤ K') (hβ : β ≤ β') : HasExpTail X K' β' μ := by
  have hK' : 0 < K' := h.pos_const.trans_le hK
  refine ⟨hK', h.pos_scale.trans_le hβ, fun t ht ↦
    (h.measure_gt_le ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hexp : Real.exp (-t / β) ≤ Real.exp (-t / β') := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht.le h.pos_scale hβ
  exact mul_le_mul hK hexp (Real.exp_nonneg _) hK'.le

/-- Scaling a variable by `c > 0` scales the exponential tail scale `β` to `c * β`. -/
theorem HasExpTail.const_mul_scale (h : HasExpTail X K β μ) {c : ℝ} (hc : 0 < c) :
    HasExpTail (fun ω ↦ c * X ω) K (c * β) μ := by
  refine ⟨h.pos_const, mul_pos hc h.pos_scale, fun t ht ↦ ?_⟩
  have hset : {ω | t < c * X ω} = {ω | t / c < X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; exact (div_lt_iff₀' hc).symm
  rw [hset]
  refine (h.measure_gt_le (div_pos ht hc)).trans_eq ?_
  congr 2
  ring_nf

/-- Dividing a variable by `c > 0` scales the exponential tail scale `β` to `β / c`. -/
theorem HasExpTail.div_const_scale (h : HasExpTail X K β μ) {c : ℝ} (hc : 0 < c) :
    HasExpTail (fun ω ↦ X ω / c) K (β / c) μ := by
  refine ⟨h.pos_const, div_pos h.pos_scale hc, fun t ht ↦ ?_⟩
  have hset : {ω | t < X ω / c} = {ω | c * t < X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [lt_div_iff₀ hc, mul_comm]
  rw [hset]
  refine (h.measure_gt_le (mul_pos hc ht)).trans_eq ?_
  congr 2
  field_simp [hc.ne']

/-- Any nonpositive function satisfies `HasExpTail X K β μ` for every `K > 0` and `β > 0`. -/
theorem hasExpTail_of_le_nonpos (hK : 0 < K) (hβ : 0 < β) (hX : ∀ ω, X ω ≤ 0) :
    HasExpTail X K β μ := by
  refine ⟨hK, hβ, fun t ht ↦ ?_⟩
  have hempty : {ω | t < X ω} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hX ω).trans ht.le
  rw [hempty, measure_empty]
  exact bot_le

/-- On a finite measure space, a random variable bounded above a.e. by `M` satisfies
`HasExpTail X K β μ` for any `K > 0` and `β > 0` with `μ.real Set.univ * exp (M / β) ≤ K`. -/
theorem hasExpTail_of_ae_le [IsFiniteMeasure μ] {M : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hX : ∀ᵐ ω ∂μ, X ω ≤ M) (hKM : μ.real Set.univ * Real.exp (M / β) ≤ K) :
    HasExpTail X K β μ := by
  refine ⟨hK, hβ, fun t _ ↦ ?_⟩
  by_cases htM : M < t
  · have hnull : μ {ω | t < X ω} = 0 :=
      measure_mono_null (t := {ω | M < X ω}) (fun _ hω ↦ htM.trans hω)
        (by rw [ae_iff] at hX; simpa only [not_le] using hX)
    rw [hnull]; exact bot_le
  · push Not at htM
    have hle : μ {ω | t < X ω} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)] at hle
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp1 : 1 ≤ Real.exp (M / β) * Real.exp (-t / β) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (div_nonneg (by linarith) hβ.le |>.trans_eq (add_div M (-t) β))
    calc
      μ.real Set.univ ≤ μ.real Set.univ * (Real.exp (M / β) * Real.exp (-t / β)) :=
        le_mul_of_one_le_right measureReal_nonneg hexp1
      _ = (μ.real Set.univ * Real.exp (M / β)) * Real.exp (-t / β) := by ring
      _ ≤ K * Real.exp (-t / β) := mul_le_mul_of_nonneg_right hKM (Real.exp_nonneg _)

/-- Pushforward invariance of `HasExpTail` under measurable mappings. -/
theorem hasExpTail_map {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω → Ω'} {Y : Ω' → ℝ}
    (hf : AEMeasurable f μ) (hY : AEMeasurable Y (μ.map f)) :
    HasExpTail Y K β (μ.map f) ↔ HasExpTail (fun ω ↦ Y (f ω)) K β μ := by
  have heq : ∀ t : ℝ, (μ.map f) {y | t < Y y} = μ {ω | t < Y (f ω)} := fun t ↦
    Measure.map_apply₀ hf (hY.nullMeasurable measurableSet_Ioi)
  simp only [hasExpTail_iff, heq]

/-- If the real-valued tail probability `t ↦ μ.real {ω | t < X ω}` approaches a limit `L > c` as
`t → 0⁺`, then there exists a positive threshold `t > 0` with `c < μ.real {ω | t < X ω}`. -/
theorem exists_pos_tail_threshold_of_lt_tendsto {c L : ℝ}
    (hc : c < L) (htend : Tendsto (fun t ↦ μ.real {ω | t < X ω}) (𝓝[>] 0) (𝓝 L)) :
    ∃ t, 0 < t ∧ c < μ.real {ω | t < X ω} := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, c < μ.real {ω | t < X ω} := htend (Ioi_mem_nhds hc)
  exact (hpos.and hgt).exists

/-- If `c < μ.real {ω | 0 < X ω}`, then continuity from below yields a positive threshold
`t > 0` with `c < μ.real {ω | t < X ω}`, without measurability or finiteness hypotheses. -/
theorem exists_pos_tail_threshold_of_measureReal_lt_zero_pos {c : ℝ}
    (hc : c < μ.real {ω | 0 < X ω}) :
    ∃ t, 0 < t ∧ c < μ.real {ω | t < X ω} := by
  let s : ℕ → Set Ω := fun n ↦ {ω | 1 / ((n : ℝ) + 1) < X ω}
  have htend : Tendsto (fun n : ℕ ↦ μ (s n)) atTop (𝓝 (μ {ω | 0 < X ω})) := by
    rw [← iUnion_gt_nat_inv X]
    exact tendsto_measure_iUnion_atTop (monotone_gt_nat_inv X)
  by_cases htop : μ {ω | 0 < X ω} = ⊤
  · rw [measureReal_def, htop, ENNReal.toReal_top] at hc
    by_cases hsome : ∃ n : ℕ, μ (s n) = ⊤
    · obtain ⟨n, hn⟩ := hsome
      exact ⟨1 / ((n : ℝ) + 1), by positivity, by rwa [measureReal_def, hn, ENNReal.toReal_top]⟩
    · push Not at hsome
      rw [htop] at htend
      obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_top_iff_nnreal.mp htend) 1).exists
      refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
      have hlt : (1 : ℝ≥0∞) < μ (s n) := by simpa using hn
      have h1 : (1 : ℝ) < μ.real (s n) := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (hsome n)).mpr hlt
      linarith
  · have htend_real : Tendsto (fun n : ℕ ↦ μ.real (s n)) atTop (𝓝 (μ.real {ω | 0 < X ω})) :=
      (ENNReal.tendsto_toReal htop).comp htend
    have hev : ∀ᶠ n : ℕ in atTop, c < μ.real (s n) := htend_real (Ioi_mem_nhds hc)
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

end HasExpTailAPI

/-! ### Layer-cake excess and truncated tail integrals -/

section TruncatedIntegrals

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {K β u a : ℝ} {μ : Measure Ω}

private lemma HasExpTail.measure_gt_le_of_nonneg (h : HasExpTail X K β μ) (ha : 0 ≤ a) :
    μ {ω | a < X ω} ≤ ENNReal.ofReal (K * Real.exp (-a / β)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [← iUnion_gt_nat_inv X, (monotone_gt_nat_inv X).measure_iUnion]
    have hβ : 0 < β := h.pos_scale
    refine iSup_le fun n ↦
      (h.measure_gt_le (by positivity : 0 < 1 / ((n : ℝ) + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h.pos_const.le
    simp only [neg_zero, zero_div, neg_div, Left.neg_nonpos_iff]; positivity
  · exact h.measure_gt_le ha_pos

private lemma HasExpTail.measureReal_gt_le_of_nonneg (h : HasExpTail X K β μ) (ha : 0 ≤ a) :
    μ.real {ω | a < X ω} ≤ K * Real.exp (-a / β) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.pos_const.le (Real.exp_nonneg _))
    (h.measure_gt_le_of_nonneg ha)

private lemma setIntegral_measureReal_gt_Ioi_le (hX : HasExpTail X K β μ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Set.Ioi c, μ.real {ω | t < X ω} ≤ K * β * Real.exp (-c / β) := by
  have hint_exp : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-β⁻¹ * t)) (Set.Ioi c) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hX.pos_scale)) c).const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ μ.real {ω | t < X ω})
      (volume.restrict (Set.Ioi c)) :=
    (Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ hω ↦ hst.trans_lt hω).ennreal_toReal.aestronglyMeasurable
  have hle_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi c),
      μ.real {ω | t < X ω} ≤ K * Real.exp (-β⁻¹ * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (hX.measureReal_gt_le (hc.trans_lt ht)).trans_eq ?_
    congr 2; ring
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ μ.real {ω | t < X ω}) (Set.Ioi c) :=
    hint_exp.mono' hmeas (hle_ae.mono fun t ht ↦ by rwa [Real.norm_of_nonneg measureReal_nonneg])
  calc
    ∫ t in Set.Ioi c, μ.real {ω | t < X ω}
        ≤ ∫ t in Set.Ioi c, K * Real.exp (-β⁻¹ * t) :=
          setIntegral_mono_ae_restrict hint_lhs hint_exp hle_ae
    _ = K * β * Real.exp (-c / β) := by
          rw [integral_const_mul,
            integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hX.pos_scale)) c]
          simp only [neg_div, div_neg]
          field_simp [hX.pos_scale.ne']

private lemma setIntegral_Ioi_zero_add (f : ℝ → ℝ) (c : ℝ) :
    ∫ t in Set.Ioi 0, f (c + t) = ∫ t in Set.Ioi c, f t := by
  symm
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self _ c,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · have hat : c + t ∈ Set.Ioi c := by simp only [Set.mem_Ioi] at ht ⊢; linarith
    rw [Set.indicator_of_mem hat, Set.indicator_of_mem ht]
  · have hat : c + t ∉ Set.Ioi c := by simp only [Set.mem_Ioi] at ht ⊢; linarith
    rw [Set.indicator_of_notMem hat, Set.indicator_of_notMem ht]

/-- For an a.e.-measurable random variable with `HasExpTail X K β μ` and any `u ≥ 0`, the
truncated excess `{ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u)` is `μ`-integrable, without
requiring `[IsFiniteMeasure μ]`. -/
theorem integrable_indicator_sub_of_hasExpTail (hXm : AEMeasurable X μ)
    (hX : HasExpTail X K β μ) (hu : 0 ≤ u) :
    Integrable ({ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u)) μ := by
  let f : Ω → ℝ := {ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u)
  have hf_eq : f = fun ω ↦ max (X ω - u) 0 := indicator_sub_ge_eq_max X u
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by rw [hf_eq]; exact le_max_right _ _
  have hfm : AEMeasurable f μ := hf_eq ▸ (hXm.sub_const u).max measurable_const.aemeasurable
  refine ⟨hfm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn),
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf_nn) hfm]
  have hK : 0 ≤ K := hX.pos_const.le
  have hmono :
      ∫⁻ t in Set.Ioi 0, μ {ω | t < f ω} ≤
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (K * Real.exp (-u / β) * Real.exp (-β⁻¹ * t)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    rw [set_gt_indicator_sub_ge X u ht]
    refine (hX.measure_gt_le (by linarith [ht.out])).trans_eq ?_
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_exp :
      IntegrableOn (fun t : ℝ ↦ K * Real.exp (-u / β) * Real.exp (-β⁻¹ * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hX.pos_scale)) 0).const_mul _
  refine hmono.trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- Layer-cake identity for the truncated excess integral on `{ω | u ≤ X ω}` whenever the
truncated excess indicator is `μ`-integrable. -/
theorem setIntegral_sub_ge_eq_integral_Ioi (hXm : AEMeasurable X μ)
    (hint : Integrable ({ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u)) μ) :
    ∫ ω in {ω | u ≤ X ω}, (X ω - u) ∂μ = ∫ t in Set.Ioi 0, μ.real {ω | u + t < X ω} := by
  have hs : NullMeasurableSet {ω | u ≤ X ω} μ := hXm.nullMeasurable measurableSet_Ici
  have hf_nn : 0 ≤ᵐ[μ] ({ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u)) :=
    ae_of_all _ fun ω ↦ by rw [indicator_sub_ge_eq_max]; exact le_max_right _ _
  rw [← integral_indicator₀ hs, hint.integral_eq_integral_meas_lt hf_nn]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [set_gt_indicator_sub_ge X u ht]

/-- Exponential-tail upper bound on the set integral of the excess `X - u` over `{u ≤ X}`
for `u ≥ 0`. -/
theorem setIntegral_sub_ge_le_of_hasExpTail (hXm : AEMeasurable X μ)
    (hX : HasExpTail X K β μ) (hu : 0 ≤ u) :
    ∫ ω in {ω | u ≤ X ω}, (X ω - u) ∂μ ≤ K * β * Real.exp (-u / β) := by
  rw [setIntegral_sub_ge_eq_integral_Ioi hXm (integrable_indicator_sub_of_hasExpTail hXm hX hu),
    setIntegral_Ioi_zero_add (fun t ↦ μ.real {ω | t < X ω}) u]
  exact setIntegral_measureReal_gt_Ioi_le hX hu

/-- Exponential-tail upper bound on the full-space integral of the truncated excess indicator
`{ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u)` (equivalently `max (X ω - u) 0`) for `u ≥ 0`. -/
theorem integral_indicator_sub_ge_le_of_hasExpTail (hXm : AEMeasurable X μ)
    (hX : HasExpTail X K β μ) (hu : 0 ≤ u) :
    ∫ ω, {ω | u ≤ X ω}.indicator (fun ω ↦ X ω - u) ω ∂μ ≤ K * β * Real.exp (-u / β) := by
  have hs : NullMeasurableSet {ω | u ≤ X ω} μ := hXm.nullMeasurable measurableSet_Ici
  rw [integral_indicator₀ hs]
  exact setIntegral_sub_ge_le_of_hasExpTail hXm hX hu

/-- For `a ≥ 0`, an a.e.-measurable random variable with `HasExpTail X K β μ` satisfies
`Integrable ({ω | a < X ω}.indicator X) μ`, without requiring `[IsFiniteMeasure μ]`. -/
theorem integrable_indicator_gt_of_hasExpTail (ha : 0 ≤ a) (hXm : AEMeasurable X μ)
    (hX : HasExpTail X K β μ) :
    Integrable ({ω | a < X ω}.indicator X) μ := by
  have hs_lt : NullMeasurableSet {ω | a < X ω} μ := hXm.nullMeasurable measurableSet_Ioi
  rw [integrable_indicator_iff₀ hs_lt]
  have hfin : μ {ω | a < X ω} < ⊤ :=
    (hX.measure_gt_le_of_nonneg ha).trans_lt ENNReal.ofReal_lt_top
  have hint_sub : IntegrableOn (fun ω ↦ X ω - a) {ω | a < X ω} μ :=
    ((integrable_indicator_iff₀ (hXm.nullMeasurable measurableSet_Ici)).mp
      (integrable_indicator_sub_of_hasExpTail hXm hX ha)).mono_set
      fun _ (hω : a < X _) ↦ hω.le
  have hint_a : IntegrableOn (fun _ ↦ a) {ω | a < X ω} μ := integrableOn_const hfin.ne
  exact (hint_a.add hint_sub).congr
    (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, add_sub_cancel])

/-- Layer-cake decomposition of the truncated integral `∫ ω in {ω | a < X ω}, X ω ∂μ` for
`a ≥ 0` into `a * μ.real {ω | a < X ω} + ∫ t in Set.Ioi a, μ.real {ω | t < X ω}`. -/
theorem setIntegral_gt_eq_add (hXm : AEMeasurable X μ) (ha : 0 ≤ a)
    (hint : Integrable ({ω | a < X ω}.indicator X) μ) :
    ∫ ω in {ω | a < X ω}, X ω ∂μ =
      a * μ.real {ω | a < X ω} + ∫ t in Set.Ioi a, μ.real {ω | t < X ω} := by
  have hs : NullMeasurableSet {ω | a < X ω} μ := hXm.nullMeasurable measurableSet_Ioi
  have hintOn : IntegrableOn X {ω | a < X ω} μ := (integrable_indicator_iff₀ hs).mp hint
  have hsub_nn : ∀ c : ℝ, 0 ≤ᵐ[μ] ({ω | c < X ω}.indicator (fun ω ↦ X ω - c)) :=
    fun c ↦ ae_of_all _ fun ω ↦ by
      by_cases h : c < X ω
      · simp [h, sub_nonneg.mpr h.le]
      · simp [Set.indicator_of_notMem (show ω ∉ {ω | c < X ω} from h)]
  have hmeas_congr : ∀ c : ℝ,
      ∫ t in Set.Ioi 0, μ.real {ω | t < {ω | c < X ω}.indicator (fun ω ↦ X ω - c) ω} =
        ∫ t in Set.Ioi 0, μ.real {ω | c + t < X ω} := fun c ↦ by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    by_cases h : c < X ω
    · simp [h, lt_sub_iff_add_lt']
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | c < X ω} from h)]
      exact ⟨fun ht0 ↦ absurd ht0 (not_lt.mpr ht.out.le),
        fun hct ↦ absurd (by linarith [ht.out]) h⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul, zero_add, ← integral_indicator₀ hs]
    simpa only [sub_zero] using (hint.integral_eq_integral_meas_lt (by simpa using hsub_nn 0)).trans
      (by simpa using hmeas_congr 0)
  · have hfin : μ {ω | a < X ω} < ⊤ := by
      have hset : {ω | a < X ω} = {ω | a < {ω | a < X ω}.indicator X ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        by_cases h : a < X ω
        · simp [h]
        · simp only [Set.indicator_of_notMem (show ω ∉ {ω | a < X ω} from h)]
          exact ⟨fun h' ↦ absurd h' h, fun ha0 ↦ absurd ha0 (not_lt.mpr ha_pos.le)⟩
      exact hset ▸ hint.measure_gt_lt_top ha_pos
    have hint_a : IntegrableOn (fun _ ↦ a) {ω | a < X ω} μ := integrableOn_const hfin.ne
    have hint_subOn : IntegrableOn (fun ω ↦ X ω - a) {ω | a < X ω} μ := hintOn.sub hint_a
    have hsplit : ∫ ω in {ω | a < X ω}, X ω ∂μ =
        ∫ ω in {ω | a < X ω}, a ∂μ + ∫ ω in {ω | a < X ω}, (X ω - a) ∂μ := by
      rw [← integral_add hint_a hint_subOn]
      exact setIntegral_congr_fun₀ hs fun ω _ ↦ by ring
    rw [hsplit, setIntegral_const, smul_eq_mul, mul_comm a]
    congr 1
    rw [← integral_indicator₀ hs,
      (hint_subOn.integrable_indicator₀ hs).integral_eq_integral_meas_lt (hsub_nn a),
      hmeas_congr a]
    exact setIntegral_Ioi_zero_add (fun t ↦ μ.real {ω | t < X ω}) a

/-- Exponential-tail upper bound on the truncated set integral `∫ ω in {ω | a < X ω}, X ω ∂μ`
for `a ≥ 0`. -/
theorem setIntegral_gt_le_of_hasExpTail (ha : 0 ≤ a) (hXm : AEMeasurable X μ)
    (hX : HasExpTail X K β μ) :
    ∫ ω in {ω | a < X ω}, X ω ∂μ ≤ K * (a + β) * Real.exp (-a / β) := by
  rw [setIntegral_gt_eq_add hXm ha (integrable_indicator_gt_of_hasExpTail ha hXm hX)]
  have hfirst : a * μ.real {ω | a < X ω} ≤ a * (K * Real.exp (-a / β)) :=
    mul_le_mul_of_nonneg_left (hX.measureReal_gt_le_of_nonneg ha) ha
  have hsecond := setIntegral_measureReal_gt_Ioi_le hX ha
  linarith

/-- Exponential-tail upper bound on the full-space truncated integral
`∫ ω, {ω | a < X ω}.indicator X ω ∂μ` for `a ≥ 0`. -/
theorem integral_indicator_gt_le_of_hasExpTail (ha : 0 ≤ a) (hXm : AEMeasurable X μ)
    (hX : HasExpTail X K β μ) :
    ∫ ω, {ω | a < X ω}.indicator X ω ∂μ ≤ K * (a + β) * Real.exp (-a / β) := by
  have hs : NullMeasurableSet {ω | a < X ω} μ := hXm.nullMeasurable measurableSet_Ioi
  rw [integral_indicator₀ hs]
  exact setIntegral_gt_le_of_hasExpTail ha hXm hX

end TruncatedIntegrals

/-- Logarithmic threshold truncation bound for squared random variables: if `Z ^ 2 / s ^ 2` has
exponential tail `(K, β)` with `s > 0`, then for every integer `n ≥ 1`,
`∫ ω, {ω | s ^ 2 * β * Real.log n < (Z ω) ^ 2}.indicator (fun ω ↦ (Z ω) ^ 2) ω ∂μ ≤
  K * β * s ^ 2 * (1 + Real.log n) / n`. -/
theorem integral_indicator_sq_gt_log_le {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    {K β s : ℝ} {n : ℕ} {μ : Measure Ω} (hs : 0 < s) (hn : 1 ≤ n) (hZm : AEMeasurable Z μ)
    (hZ : HasExpTail (fun ω ↦ (Z ω) ^ 2 / s ^ 2) K β μ) :
    ∫ ω, {ω | s ^ 2 * β * Real.log n < (Z ω) ^ 2}.indicator (fun ω ↦ (Z ω) ^ 2) ω ∂μ ≤
      K * β * s ^ 2 * (1 + Real.log n) / (n : ℝ) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hX : HasExpTail (fun ω ↦ (Z ω) ^ 2) K (s ^ 2 * β) μ := by
    have hfun : (fun ω ↦ s ^ 2 * ((Z ω) ^ 2 / s ^ 2)) = fun ω ↦ (Z ω) ^ 2 := by
      funext ω; exact mul_div_cancel₀ _ hs2.ne'
    simpa only [hfun] using hZ.const_mul_scale hs2
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha : 0 ≤ s ^ 2 * β * Real.log n :=
    mul_nonneg (mul_nonneg hs2.le hZ.pos_scale.le) (Real.log_nonneg hn_real)
  have hle := integral_indicator_gt_le_of_hasExpTail ha (hZm.pow_const 2) hX
  have hdiv : -(s ^ 2 * β * Real.log n) / (s ^ 2 * β) = -Real.log n := by
    field_simp [hs2.ne', hZ.pos_scale.ne']
  have hexp : Real.exp (-(s ^ 2 * β * Real.log n) / (s ^ 2 * β)) = (n : ℝ)⁻¹ := by
    rw [hdiv, Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hn_real)]
  refine hle.trans_eq ?_
  rw [hexp]; ring

/-! ### Gaussian square and chi-squared(1) tails -/

section GaussianAndChiSquared

private lemma set_sq_gt_eq_union_Ioi_Iio {t : ℝ} (ht : 0 ≤ t) :
    {x : ℝ | t < x ^ 2} = Set.Ioi (√t) ∪ Set.Iio (-√t) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
  nth_rw 1 [← Real.sq_sqrt ht]
  rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg t), lt_abs]
  exact or_congr_right (by constructor <;> intro <;> linarith)

private lemma measureReal_sq_gt_gaussianReal_eq {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t < x ^ 2} = 2 * gaussianQ (√t) := by
  rw [set_sq_gt_eq_union_Ioi_Iio ht]
  have hdisj : Disjoint (Set.Ioi (√t)) (Set.Iio (-√t)) := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2; linarith [Real.sqrt_nonneg t]
  rw [measureReal_union hdisj measurableSet_Iio, ← gaussianQ_eq_measureReal_Ioi]
  have hioc : (gaussianReal 0 1).real (Set.Iio (-√t)) = gaussianQ (√t) := by
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1) (a := -√t)),
      ← cdf_eq_real, ← gaussianQ_eq_cdf_neg]
  rw [hioc]; ring

/-- Chernoff exponential upper bound on the real-valued tail probability of a squared standard
Gaussian variable: for every `t ≥ 0`, `(gaussianReal 0 1).real {x | t < x ^ 2} ≤ exp (-t / 2)`. -/
theorem measureReal_sq_gt_gaussianReal_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t < x ^ 2} ≤ Real.exp (-t / 2) := by
  rw [measureReal_sq_gt_gaussianReal_eq ht]
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (Real.sqrt_nonneg t)
  rw [Real.sq_sqrt ht] at hq
  linarith

/-- Chernoff exponential upper bound on the `ENNReal`-valued tail probability of a squared
standard Gaussian variable: for every `t ≥ 0`,
`gaussianReal 0 1 {x | t < x ^ 2} ≤ ENNReal.ofReal (exp (-t / 2))`. -/
theorem measure_sq_gt_gaussianReal_le_exp {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {x : ℝ | t < x ^ 2} ≤ ENNReal.ofReal (Real.exp (-t / 2)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _)]
  exact ENNReal.ofReal_le_ofReal (measureReal_sq_gt_gaussianReal_le_exp ht)

/-- For every `β ≥ 2`, the square of a standard Gaussian satisfies `HasExpTail _ 1 β`. -/
theorem hasExpTail_sq_gaussianReal_one {β : ℝ} (hβ : 2 ≤ β) :
    HasExpTail (fun x : ℝ ↦ x ^ 2) 1 β (gaussianReal 0 1) := by
  refine ⟨zero_lt_one, by linarith, fun t ht ↦
    (measure_sq_gt_gaussianReal_le_exp ht.le).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [one_mul, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ht.le two_pos hβ

/-- Sharp MGF-based exponential tail bound for the square of a standard Gaussian: for every
`β > 2`, `HasExpTail (fun x ↦ x ^ 2) (1 / √(1 - 2 / β)) β (gaussianReal 0 1)`. -/
theorem hasExpTail_sq_gaussianReal_inv_sqrt {β : ℝ} (hβ : 2 < β) :
    HasExpTail (fun x : ℝ ↦ x ^ 2) (1 / √(1 - 2 / β)) β (gaussianReal 0 1) := by
  have hβ_pos : 0 < β := by linarith
  have hsub_pos : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβ_pos).mpr hβ)
  rw [hasExpTail_iff_measureReal]
  refine ⟨one_div_pos.mpr (Real.sqrt_pos.mpr hsub_pos), hβ_pos, fun t _ ↦ ?_⟩
  have h2θ : 2 * (1 / β) * 1 < 1 := by rw [mul_one, mul_one_div, div_lt_one hβ_pos]; exact hβ
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((1 / β) * x ^ 2)) (gaussianReal 0 1) := by
    simpa only [integrableExpSet, Set.mem_ofPred_eq, one_mul] using
      (mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / β)).mpr h2θ
  have hmgf : mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) (1 / β) = 1 / √(1 - 2 / β) := by
    have h := mgf_mul_sq_gaussianReal (w := 1) (t := 1 / β) h2θ
    simp only [one_mul, mul_one, mul_one_div] at h
    rw [h, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hsub_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hmarkov := measure_ge_le_exp_mul_mgf (X := fun x : ℝ ↦ x ^ 2)
    (μ := gaussianReal 0 1) t (one_div_nonneg.mpr hβ_pos.le) hint
  rw [hmgf] at hmarkov
  have hsub : {x : ℝ | t < x ^ 2} ⊆ {x : ℝ | t ≤ x ^ 2} := fun _ (hx : t < _ ^ 2) ↦ hx.le
  refine (measureReal_mono hsub).trans (hmarkov.trans_eq ?_)
  rw [mul_comm, show -(1 / β) * t = -t / β by ring]

/-- For every `β ≥ 2`, the chi-squared law with one degree of freedom satisfies
`HasExpTail id 1 β (chiSquaredMeasure 1)`. -/
theorem hasExpTail_id_chiSquaredMeasure_one {β : ℝ} (hβ : 2 ≤ β) :
    HasExpTail id 1 β (chiSquaredMeasure 1) := by
  rw [← gaussianReal_map_sq, hasExpTail_map (by fun_prop) (by fun_prop)]
  exact hasExpTail_sq_gaussianReal_one hβ

/-- For every `β > 2`, the chi-squared law with one degree of freedom satisfies
`HasExpTail id (1 / √(1 - 2 / β)) β (chiSquaredMeasure 1)`. -/
theorem hasExpTail_id_chiSquaredMeasure_one_inv_sqrt {β : ℝ} (hβ : 2 < β) :
    HasExpTail id (1 / √(1 - 2 / β)) β (chiSquaredMeasure 1) := by
  rw [← gaussianReal_map_sq, hasExpTail_map (by fun_prop) (by fun_prop)]
  exact hasExpTail_sq_gaussianReal_inv_sqrt hβ

/-- Refutation of the inverted constant `√(1 - 2 / β)`: for every `β > 2`,
`HasExpTail (fun x ↦ x ^ 2) (√(1 - 2 / β)) β (gaussianReal 0 1)` fails because the tail
probability tends to `1 > √(1 - 2 / β)` as `t → 0⁺`. -/
theorem not_hasExpTail_sq_gaussianReal_sqrt {β : ℝ} (hβ : 2 < β) :
    ¬ HasExpTail (fun x : ℝ ↦ x ^ 2) (√(1 - 2 / β)) β (gaussianReal 0 1) := by
  intro h
  have hβ_pos : 0 < β := by linarith
  have hK_lt : √(1 - 2 / β) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]; exact sub_lt_self 1 (div_pos two_pos hβ_pos)
  have htend :
      Tendsto (fun t : ℝ ↦ (gaussianReal 0 1).real {x : ℝ | t < x ^ 2}) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Tendsto (fun t : ℝ ↦ 2 * gaussianQ (√t)) (𝓝[>] 0) (𝓝 (2 * gaussianQ (√0))) :=
      (continuous_const.mul (continuous_gaussianQ.comp Real.continuous_sqrt)).continuousWithinAt
    rw [Real.sqrt_zero, gaussianQ_zero, show 2 * (1 / 2 : ℝ) = 1 by norm_num] at hcont
    exact hcont.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
      (measureReal_sq_gt_gaussianReal_eq (le_of_lt ht)).symm)
  obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_tail_threshold_of_lt_tendsto hK_lt htend
  have hbound := h.measureReal_gt_le ht_pos
  have hexp_le : Real.exp (-t / β) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) hβ_pos.le)
  have hle_K : √(1 - 2 / β) * Real.exp (-t / β) ≤ √(1 - 2 / β) :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp_le
  linarith

end GaussianAndChiSquared

/-! ### Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive nontrivial witness: `x ↦ x ^ 2` on `(ℝ, gaussianReal 0 1)` is non-constant and
satisfies `HasExpTail` with `K = 1` and `β = 2`. -/
theorem exists_nontrivial_hasExpTail :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ) (K β : ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧ HasExpTail X K β μ := by
  let X : ℝ → ℝ := fun x ↦ x ^ 2
  have hne : X ≠ Function.const ℝ (X (Classical.arbitrary ℝ)) := fun h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    dsimp [X, Function.const] at h0 h1; linarith
  exact ⟨ℝ, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, X, 1, 2,
    by fun_prop, hne, hasExpTail_sq_gaussianReal_one le_rfl⟩

/-- Negative nontrivial witness: `X k = (k : ℝ)` under the discrete probability measure
`μ {k} = ((k + 1) * (k + 2))⁻¹` on `ℕ` fails `HasExpTail X K β μ` for all `K, β : ℝ`. -/
theorem exists_nontrivial_not_hasExpTail :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧
        ∀ K β : ℝ, ¬ HasExpTail X K β μ := by
  let w : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹
  let μ : Measure ℕ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦ by dsimp [w]; positivity
  have hsum_range : ∀ N : ℕ, ∑ k ∈ Finset.range N, w k = 1 - ((N : ℝ) + 1)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; dsimp [w]; push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_eq_iSup_nat]
    have hsum_ofReal : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ENNReal.ofReal (w k) = ENNReal.ofReal (1 - ((N : ℝ) + 1)⁻¹) :=
      fun N ↦ by rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (hw_pos k).le), hsum_range]
    simp_rw [hsum_ofReal]
    refine le_antisymm (iSup_le fun N ↦ ?_) ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (sub_le_self 1 (by positivity))
    · have htend_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend_enn : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 - ((N : ℝ) + 1)⁻¹)) atTop
          (𝓝 (ENNReal.ofReal (1 - 0))) :=
        ENNReal.tendsto_ofReal (tendsto_const_nhds.sub htend_inv)
      rw [sub_zero, ENNReal.ofReal_one] at htend_enn
      exact le_of_tendsto htend_enn (Eventually.of_forall fun N ↦
        le_iSup (fun M : ℕ ↦ ENNReal.ofReal (1 - ((M : ℝ) + 1)⁻¹)) N)
  have hμ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let X : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hne : X ≠ Function.const ℕ (X (Classical.arbitrary ℕ)) := fun h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    dsimp [X, Function.const] at h0 h1
    simp only [Nat.cast_zero, Nat.cast_one] at h0 h1; linarith
  refine ⟨ℕ, inferInstance, inferInstance, μ, hμ, X, measurable_of_countable X, hne,
    fun K β htail ↦ ?_⟩
  have hK : 0 < K := htail.pos_const
  have hβ : 0 < β := htail.pos_scale
  let n : ℕ := max 1 (Nat.ceil (72 * K * β ^ 3) + 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left 1 _
  have hn_gt : 72 * K * β ^ 3 < (n : ℝ) := by
    have hle : 72 * K * β ^ 3 ≤ Nat.ceil (72 * K * β ^ 3) := Nat.le_ceil _
    have hmax : Nat.ceil (72 * K * β ^ 3) + 1 ≤ n := le_max_right _ _
    have hmax_r : ((Nat.ceil (72 * K * β ^ 3) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hmax
    push_cast at hmax_r
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hmem : {n + 1} ⊆ {k : ℕ | (n : ℝ) < X k} := fun k hk ↦ by
    rw [Set.mem_singleton_iff] at hk; subst hk
    simp only [Set.mem_ofPred_eq, X]; push_cast; linarith
  have hμ_sing : μ {n + 1} = ENNReal.ofReal (w (n + 1)) := by
    rw [Measure.sum_apply _ (measurableSet_singleton (n + 1)),
      tsum_eq_single (n + 1) (fun m hm ↦ by simp [hm])]
    simp
  have hle_real : w (n + 1) ≤ K * Real.exp (-(n : ℝ) / β) := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le (Real.exp_nonneg _))).mp ?_
    rw [← hμ_sing]
    exact (measure_mono hmem).trans (htail.measure_gt_le hn_pos)
  have hexp_le : Real.exp ((n : ℝ) / β) ≤ K * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
    have hw_eq : w (n + 1) = (((n : ℝ) + 2) * ((n : ℝ) + 3))⁻¹ := by dsimp [w]; push_cast; ring_nf
    rw [hw_eq, neg_div, Real.exp_neg, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _), one_mul] at hle_real
    linarith
  have hsum_exp : ((n : ℝ) / β) ^ 3 / 6 ≤ Real.exp ((n : ℝ) / β) := by
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hn_pos.le hβ.le) 4
    have hterm : ((n : ℝ) / β) ^ 3 / 6 ≤
        ∑ i ∈ Finset.range 4, ((n : ℝ) / β) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        pow_zero, pow_one, div_one]
      have h0 : 0 ≤ 1 + (n : ℝ) / β + ((n : ℝ) / β) ^ 2 / 2 := by positivity
      have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial_succ]
      rw [hfact3]; linarith
    exact hterm.trans hsum
  have hquad : ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
  have h1 : ((n : ℝ) / β) ^ 3 / 6 ≤ K * (12 * (n : ℝ) ^ 2) :=
    hsum_exp.trans (hexp_le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hquad hK.le))
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 6 * β ^ 3)
  have hlhs : ((n : ℝ) / β) ^ 3 / 6 * (6 * β ^ 3) = (n : ℝ) ^ 3 := by field_simp [hβ.ne']
  rw [hlhs] at h2
  have hlt3 := mul_lt_mul_of_pos_right hn_gt (sq_pos_of_pos hn_pos)
  linarith

end Witnesses

end ProbabilityTheory

end
