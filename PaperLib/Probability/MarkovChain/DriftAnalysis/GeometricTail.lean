module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Cdf
import TauCeti.Probability.Distributions.Sums

/-!
# Shifted Geometric Distributions and Geometric-Sum Chernoff Bounds

This module develops reusable tail estimates for shifted geometric waiting times and hitting-time
thresholds:

1. **Shifted geometric law (`PaperLib.ProbabilityTheory.geomGeOneMeasure`)**:
   the pushforward `(geometricMeasure p).map (· + 1)` counting trials up to and including the first
   success on `ℕ` (supported on `{k | 1 ≤ k}` for `p ≠ 0`, and `Measure.dirac 1` at `p ∈ {0, 1}`),
   with probability-measure instance, singleton and upper-tail formulas, almost-sure `1 ≤ X`
   support, and the Bernoulli-inequality lower-tail bound
   `1 - c ≤ μ.real {ω | c / (p : ℝ) ≤ (X ω : ℝ)}` (`measureReal_ge_div_of_hasLaw_geomGeOne`).
2. **Geometric-sum lower-tail Chernoff inequality**:
   for mutually independent `geomGeOneMeasure p` variables `X : Fin n → Ω → ℕ` with `0 < (p : ℝ)`
   and `δ ∈ [0, 1)`, negative-binomial/incomplete-beta/binomial tail duality identifies
   `P(∑ i, X i ≤ k)` with `Bin(k, p).real {j | n ≤ j}` (`n ≤ k`), yielding
   `μ.real {ω | (∑ i, (X i ω : ℝ)) ≤ (1 - δ) * ((n : ℝ) / (p : ℝ))} ≤
     exp (-(δ ^ 2 / (2 - 4 / 3 * δ)) * n)`
   (`measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne`).
3. **Jump-walk threshold (`PaperLib.ProbabilityTheory.jumpWalkThreshold`)**:
   the guarded time threshold `d ^ 2 / (4 * log 10 * p)` (`q = 0`) and
   `min (1 / (5 * q)) (d ^ 2 * (1 - q) / (4 * log 10 * p))` (`q ≠ 0`) together with its positivity
   and algebraic bounds used in `PaperLib.Probability.MarkovChain.DriftAnalysis.JumpWalk`.

## Main declarations

- `PaperLib.ProbabilityTheory.geomGeOneMeasure`, `PaperLib.ProbabilityTheory.geomGeOneMeasure_def`,
  `PaperLib.ProbabilityTheory.geomGeOneMeasure_singleton`,
  `PaperLib.ProbabilityTheory.geomGeOneMeasure_Ici_real`,
  `PaperLib.ProbabilityTheory.ae_one_le_of_hasLaw_geomGeOne`,
  `PaperLib.ProbabilityTheory.measureReal_ge_div_of_hasLaw_geomGeOne`.
- `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_sub_one_of_geomGeOne`,
  `PaperLib.ProbabilityTheory.measureReal_sum_le_eq_binomial_tail_of_iIndepFun_geomGeOne`,
  `PaperLib.ProbabilityTheory.measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne`,
  `PaperLib.ProbabilityTheory.measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne'`.
- `PaperLib.ProbabilityTheory.jumpWalkThreshold`,
  `PaperLib.ProbabilityTheory.jumpWalkThreshold_def`,
  `PaperLib.ProbabilityTheory.jumpWalkThreshold_zero`,
  `PaperLib.ProbabilityTheory.jumpWalkThreshold_ne_zero`,
  `PaperLib.ProbabilityTheory.jumpWalkThreshold_pos`.

## Implementation notes

- Mathlib's `ProbabilityTheory.geometricMeasure p` counts failures before the first success on `ℕ`
  and is totalized at `p = 0` by `Measure.dirac 0`. Shifting by `(· + 1)` gives the trial-count
  geometric distribution supported on `{k : ℕ | 1 ≤ k}` for all `p : unitInterval`.

## References

- B. Doerr, *Probabilistic Tools for the Analysis of Randomized Optimization Heuristics*, in
  *Theory of Evolutionary Computation*, Springer, 2020, §1.10 (geometric tail & Chernoff bounds).
- C. Witt, *Tight Bounds on the Optimization Time of a Randomized Search Heuristic on Linear
  Functions*, Combinatorics, Probability and Computing 22 (2013), 294–318.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Shifted Geometric Distribution (`geomGeOneMeasure`) -/

section ShiftedGeometric

/-- The shifted geometric distribution on `ℕ` counting trials up to and including the first
success (`(geometricMeasure p).map (· + 1)`), supported on `{k | 1 ≤ k}` for `p ≠ 0` and
`Measure.dirac 1` at `p = 0`. -/
noncomputable def geomGeOneMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map (· + 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.geomGeOneMeasure`. -/
theorem geomGeOneMeasure_def (p : unitInterval) :
    geomGeOneMeasure p = (geometricMeasure p).map (· + 1) := by
  rfl

/-- `geomGeOneMeasure p` is a probability measure on `ℕ` for every `p : unitInterval`. -/
instance isProbabilityMeasure_geomGeOneMeasure (p : unitInterval) :
    IsProbabilityMeasure (geomGeOneMeasure p) := by
  rw [geomGeOneMeasure_def]
  infer_instance

/-- At the totalized zero parameter, `geomGeOneMeasure 0` is `Measure.dirac 1`. -/
@[simp, grind =]
theorem geomGeOneMeasure_zero : geomGeOneMeasure (0 : unitInterval) = Measure.dirac 1 := by
  rw [geomGeOneMeasure_def, TauCeti.Probability.geometricMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete]

/-- At `p = 1`, `geomGeOneMeasure 1` is `Measure.dirac 1`. -/
@[simp, grind =]
theorem geomGeOneMeasure_one : geomGeOneMeasure (1 : unitInterval) = Measure.dirac 1 := by
  rw [geomGeOneMeasure_def, TauCeti.Probability.geometricMeasure_one,
    Measure.map_dirac' Measurable.of_discrete]

/-- `geomGeOneMeasure p` assigns zero mass to `{0}` for every `p : unitInterval`. -/
@[simp, grind =]
theorem geomGeOneMeasure_singleton_zero (p : unitInterval) : geomGeOneMeasure p {0} = 0 := by
  rw [geomGeOneMeasure_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {0}) = ∅ := by
    ext k
    simp
  rw [hpre, measure_empty]

/-- Successor singleton mass of `geomGeOneMeasure p` for `p ≠ 0`. -/
theorem geomGeOneMeasure_singleton_succ {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geomGeOneMeasure p {n + 1} = ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) := by
  rw [geomGeOneMeasure_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' {n + 1}) = {n} := by
    ext k
    simp
  rw [hpre, geometricMeasure_singleton hp]

/-- Positive-index singleton mass of `geomGeOneMeasure p` for `p ≠ 0` and `1 ≤ k`. -/
theorem geomGeOneMeasure_singleton {p : unitInterval} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    geomGeOneMeasure p {k} = ENNReal.ofReal ((1 - (p : ℝ)) ^ (k - 1) * (p : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using geomGeOneMeasure_singleton_succ hp n

/-- Real-valued successor singleton mass of `geomGeOneMeasure p` for `p ≠ 0`. -/
theorem geomGeOneMeasure_real_singleton_succ {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (geomGeOneMeasure p).real {n + 1} = (1 - (p : ℝ)) ^ n * (p : ℝ) := by
  rw [measureReal_def, geomGeOneMeasure_singleton_succ hp n,
    ENNReal.toReal_ofReal (geometricMeasure_nonneg p n)]

/-- Real-valued singleton mass of `geomGeOneMeasure p` for `p ≠ 0` and `1 ≤ k`. -/
theorem geomGeOneMeasure_real_singleton {p : unitInterval} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (geomGeOneMeasure p).real {k} = (1 - (p : ℝ)) ^ (k - 1) * (p : ℝ) := by
  rw [measureReal_def, geomGeOneMeasure_singleton hp hk,
    ENNReal.toReal_ofReal (geometricMeasure_nonneg p (k - 1))]

/-- Almost every sample from `geomGeOneMeasure p` is at least `1`. -/
theorem ae_one_le_geomGeOneMeasure (p : unitInterval) :
    ∀ᵐ k ∂(geomGeOneMeasure p), 1 ≤ k := by
  rw [ae_iff]
  have hcompl : {k : ℕ | ¬ 1 ≤ k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, not_le, Nat.lt_one_iff, Set.mem_singleton_iff]
  rw [hcompl, geomGeOneMeasure_singleton_zero]

/-- Any random variable with law `geomGeOneMeasure p` satisfies `1 ≤ X ω` almost surely. -/
theorem ae_one_le_of_hasLaw_geomGeOne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {p : unitInterval} (hX : HasLaw X (geomGeOneMeasure p) μ) :
    ∀ᵐ ω ∂μ, 1 ≤ X ω :=
  (hX.ae_iff Measurable.of_discrete).mpr (ae_one_le_geomGeOneMeasure p)

/-- Upper-tail probability of `geomGeOneMeasure p`: for `p ≠ 0` and `1 ≤ k`,
`(geomGeOneMeasure p).real (Set.Ici k) = (1 - (p : ℝ)) ^ (k - 1)`. -/
theorem geomGeOneMeasure_Ici_real {p : unitInterval} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (geomGeOneMeasure p).real (Set.Ici k) = (1 - (p : ℝ)) ^ (k - 1) := by
  rw [geomGeOneMeasure_def, map_measureReal_apply Measurable.of_discrete measurableSet_Ici]
  have hpre : ((· + 1 : ℕ → ℕ) ⁻¹' Set.Ici k) = {j : ℕ | k - 1 ≤ j} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hpre, TauCeti.Probability.geometricMeasure_real_Ici hp (k - 1)]

/-- Pushing `geomGeOneMeasure p` back by `(· - 1)` recovers Mathlib's `geometricMeasure p`. -/
theorem geomGeOneMeasure_map_sub_one (p : unitInterval) :
    (geomGeOneMeasure p).map (· - 1) = geometricMeasure p := by
  rw [geomGeOneMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomp : ((· - 1 : ℕ → ℕ) ∘ (· + 1 : ℕ → ℕ)) = id := by
    ext k
    simp
  rw [hcomp, Measure.map_id]

/-- **Shifted geometric lower-tail bound**: if `HasLaw X (geomGeOneMeasure p) μ` with
`0 < (p : ℝ)` and `0 ≤ c`, then `1 - c ≤ μ.real {ω | c / (p : ℝ) ≤ (X ω : ℝ)}`. -/
theorem measureReal_ge_div_of_hasLaw_geomGeOne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {p : unitInterval} (hX : HasLaw X (geomGeOneMeasure p) μ)
    (hp : 0 < (p : ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    1 - c ≤ μ.real {ω | c / (p : ℝ) ≤ (X ω : ℝ)} := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hp_ne : p ≠ 0 := by
    intro hp0
    subst hp0
    simp at hp
  rcases le_or_gt (c / (p : ℝ)) 1 with hcp | hcp
  · have hae : ∀ᵐ ω ∂μ, c / (p : ℝ) ≤ (X ω : ℝ) := by
      filter_upwards [ae_one_le_of_hasLaw_geomGeOne hX] with ω hω
      have h1 : (1 : ℝ) ≤ (X ω : ℝ) := by exact_mod_cast hω
      exact hcp.trans h1
    have hfull : {ω | c / (p : ℝ) ≤ (X ω : ℝ)} =ᵐ[μ] Set.univ := by
      filter_upwards [hae] with ω hω
      exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ hω⟩
    rw [measureReal_congr hfull, probReal_univ]
    linarith
  · set k : ℕ := Nat.ceil (c / (p : ℝ))
    have hk_lt : (1 : ℝ) < (k : ℝ) := hcp.trans_le (Nat.le_ceil _)
    have hk1 : 1 ≤ k := by exact_mod_cast hk_lt.le
    have hk_set : {ω | c / (p : ℝ) ≤ (X ω : ℝ)} = {ω | k ≤ X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact Nat.ceil_le.symm
    rw [hk_set, hX.measureReal_eq (p := fun j : ℕ ↦ k ≤ j) measurableSet_Ici,
      show {j : ℕ | k ≤ j} = Set.Ici k by rfl, geomGeOneMeasure_Ici_real hp_ne hk1]
    have hbern : 1 + ((k - 1 : ℕ) : ℝ) * (-(p : ℝ)) ≤ (1 + (-(p : ℝ))) ^ (k - 1) :=
      one_add_mul_le_pow (by linarith [unitInterval.le_one p] : (-2 : ℝ) ≤ -(p : ℝ)) (k - 1)
    have hceil : ((k - 1 : ℕ) : ℝ) < c / (p : ℝ) := by
      have h1 := Nat.ceil_lt_add_one (div_nonneg hc hp.le)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      linarith
    have hmul : ((k - 1 : ℕ) : ℝ) * (p : ℝ) ≤ c := by
      have hle := (mul_le_mul_of_nonneg_right hceil.le hp.le)
      rwa [div_mul_cancel₀ c hp.ne'] at hle
    have hrew : 1 + (-(p : ℝ)) = 1 - (p : ℝ) := by ring
    rw [hrew] at hbern
    linarith

end ShiftedGeometric

/-! ### 2. Lower-Tail Chernoff Inequality for Independent Geometric Sums -/

section GeometricSumChernoff

/-- Subtracting `1` from a finite family `(X i)_{i : ι}` of mutually independent
`geomGeOneMeasure p` variables (`p ≠ 0`) yields a sum with law
`negativeBinomialMeasure (Fintype.card ι) p`. -/
theorem iIndepFun.hasLaw_sum_sub_one_of_geomGeOne {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℕ} {p : unitInterval} (h_indep : iIndepFun X μ) (hp : p ≠ 0)
    (hX : ∀ i, HasLaw (X i) (geomGeOneMeasure p) μ) :
    HasLaw (fun ω ↦ ∑ i : ι, (X i ω - 1))
      (TauCeti.Probability.negativeBinomialMeasure (Fintype.card ι) p) μ := by
  have hind_sub : iIndepFun (fun i ω ↦ X i ω - 1) μ := by
    simpa [Function.comp_def] using
      h_indep.comp (fun _ k ↦ k - 1) (fun _ ↦ Measurable.of_discrete)
  have hlaw_sub : ∀ i, HasLaw (fun ω ↦ X i ω - 1) (geometricMeasure p) μ := fun i ↦ by
    have hmap : HasLaw (· - 1 : ℕ → ℕ) (geometricMeasure p) (geomGeOneMeasure p) :=
      ⟨Measurable.of_discrete.aemeasurable, geomGeOneMeasure_map_sub_one p⟩
    exact hmap.fun_comp (hX i)
  exact TauCeti.Probability.iIndepFun.hasLaw_sum_geometricMeasure hind_sub hp hlaw_sub

/-- **Geometric-sum / binomial-tail duality**: for a finite family `(X i)_{i : ι}` with
`1 ≤ Fintype.card ι` of mutually independent `geomGeOneMeasure p` variables (`p ≠ 0`) and any
`k ≥ Fintype.card ι`,
`μ.real {ω | ∑ i : ι, X i ω ≤ k} = Bin(k, p).real {j : ℕ | Fintype.card ι ≤ j}`. -/
theorem measureReal_sum_le_eq_binomial_tail_of_iIndepFun_geomGeOne {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {X : ι → Ω → ℕ} {p : unitInterval}
    (h_indep : iIndepFun X μ) (hp : p ≠ 0) (hX : ∀ i, HasLaw (X i) (geomGeOneMeasure p) μ)
    (hn : 1 ≤ Fintype.card ι) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    μ.real {ω | ∑ i : ι, X i ω ≤ k} = Bin(k, p).real {j : ℕ | Fintype.card ι ≤ j} := by
  have _ : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set n : ℕ := Fintype.card ι
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : ι, 1 ≤ X i ω :=
    Filter.eventually_all.2 fun i ↦ ae_one_le_of_hasLaw_geomGeOne (hX i)
  have hcongr : {ω | ∑ i : ι, X i ω ≤ k} =ᵐ[μ] {ω | ∑ i : ι, (X i ω - 1) ≤ k - n} := by
    filter_upwards [hae_all] with ω hω
    have hsum : ∑ i : ι, X i ω = n + ∑ i : ι, (X i ω - 1) := by
      calc
        ∑ i : ι, X i ω = ∑ i : ι, ((X i ω - 1) + 1) :=
          Finset.sum_congr rfl fun i _ ↦ (Nat.sub_add_cancel (hω i)).symm
        _ = (∑ i : ι, (X i ω - 1)) + ∑ _i : ι, (1 : ℕ) := Finset.sum_add_distrib
        _ = (∑ i : ι, (X i ω - 1)) + n := by simp [n]
        _ = n + ∑ i : ι, (X i ω - 1) := add_comm _ _
    rw [hsum]
    omega
  rw [measureReal_congr hcongr,
    (iIndepFun.hasLaw_sum_sub_one_of_geomGeOne h_indep hp hX).measureReal_eq
      (p := fun m : ℕ ↦ m ≤ k - n) MeasurableSet.of_discrete,
    show {m : ℕ | m ≤ k - n} = Set.Iic (k - n) by rfl]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := unitInterval.pos_iff_ne_zero.mpr hp
  rw [TauCeti.Probability.negativeBinomialMeasure_real_Iic hn_pos hp_pos p.2.2 (k - n),
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p]
  have hcast : ((k - n : ℕ) : ℝ) + 1 = (k : ℝ) - (n : ℝ) + 1 := by
    rw [Nat.cast_sub hk]
  rw [hcast]

/-- **Geometric-sum lower-tail multiplicative Chernoff bound** (arbitrary `[Fintype ι]`):
if `(X i)_{i : ι}` are mutually independent with law `geomGeOneMeasure p`, `0 < (p : ℝ)`, and
`0 ≤ δ < 1`, then
`μ.real {ω | (∑ i, (X i ω : ℝ)) ≤ (1 - δ) * ((Fintype.card ι : ℝ) / (p : ℝ))} ≤
  Real.exp (-(δ ^ 2 / (2 - 4 / 3 * δ)) * (Fintype.card ι : ℝ))`. -/
theorem measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne' {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {X : ι → Ω → ℕ} {p : unitInterval}
    (h_indep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (geomGeOneMeasure p) μ)
    (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (∑ i : ι, (X i ω : ℝ)) ≤ (1 - δ) * ((Fintype.card ι : ℝ) / (p : ℝ))} ≤
      Real.exp (-(δ ^ 2 / (2 - 4 / 3 * δ)) * (Fintype.card ι : ℝ)) := by
  have _ : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set n : ℕ := Fintype.card ι
  by_cases hn0 : n = 0
  · rw [hn0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_div, neg_zero, zero_mul, Real.exp_zero]
    exact measureReal_le_one
  have hp_ne : p ≠ 0 := by
    intro hp0
    subst hp0
    simp at hp
  set T : ℝ := (1 - δ) * ((n : ℝ) / (p : ℝ))
  have hT_nonneg : 0 ≤ T :=
    mul_nonneg (sub_nonneg.mpr hδ1.le) (div_nonneg (Nat.cast_nonneg n) hp.le)
  set k : ℕ := Nat.floor T
  have hset_eq : {ω | (∑ i : ι, (X i ω : ℝ)) ≤ T} = {ω | ∑ i : ι, X i ω ≤ k} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← Nat.cast_sum]
    exact Nat.le_floor_iff hT_nonneg |>.symm
  rw [hset_eq]
  rcases lt_or_ge k n with hkn | hnk
  · have hae_all : ∀ᵐ ω ∂μ, ∀ i : ι, 1 ≤ X i ω :=
      Filter.eventually_all.2 fun i ↦ ae_one_le_of_hasLaw_geomGeOne (hX i)
    have hnull : μ {ω | ∑ i : ι, X i ω ≤ k} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_all)
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢
      by_contra hge
      push Not at hge
      have hsum_ge : n ≤ ∑ i : ι, X i ω := by
        calc
          n = ∑ _i : ι, (1 : ℕ) := by simp [n]
          _ ≤ ∑ i : ι, X i ω := Finset.sum_le_sum fun i _ ↦ hge i
      omega
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · rw [measureReal_sum_le_eq_binomial_tail_of_iIndepFun_geomGeOne h_indep hp_ne hX hn hnk]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn.trans hnk
      linarith
    set m : ℝ := (p : ℝ) * (k : ℝ)
    have hm_pos : 0 < m := mul_pos hp hk_pos
    have hk_le_T : (k : ℝ) ≤ T := Nat.floor_le hT_nonneg
    have hm_le : m ≤ (1 - δ) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_le_T hp.le
      have halg : (p : ℝ) * ((1 - δ) * ((n : ℝ) / (p : ℝ))) = (1 - δ) * (n : ℝ) := by
        field_simp [hp.ne']
      rwa [halg] at hmul
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm_lt_n : m < (n : ℝ) := hm_le.trans_lt (by nlinarith)
    set eta : ℝ := (n : ℝ) / m - 1
    have heta_pos : 0 < eta := by
      dsimp only [eta]
      rw [sub_pos, one_lt_div hm_pos]
      exact hm_lt_n
    have hbin_set : {j : ℕ | n ≤ j} = {j : ℕ | (1 + eta) * ((p : ℝ) * (k : ℝ)) ≤ (j : ℝ)} := by
      ext j
      simp only [Set.mem_ofPred_eq]
      have hrew : (1 + eta) * ((p : ℝ) * (k : ℝ)) = (n : ℝ) := by
        dsimp only [eta, m]
        field_simp [hm_pos.ne']
        ring
      rw [hrew]
      exact Nat.cast_le.symm
    rw [hbin_set]
    refine (binomial_real_ge_one_add_mul_le_exp k p heta_pos.le).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hden1 : 0 < 2 - 4 / 3 * δ := by linarith
    have hden2 : 0 < 4 / 3 * m + 2 / 3 * (n : ℝ) := by positivity
    have hden3 : 0 < 2 + 2 * eta / 3 := by positivity
    have halg_lhs :
        -((p : ℝ) * (k : ℝ)) * eta ^ 2 / (2 + 2 * eta / 3) =
          -((n : ℝ) - m) ^ 2 / (4 / 3 * m + 2 / 3 * (n : ℝ)) := by
      change -m * eta ^ 2 / (2 + 2 * eta / 3) = _
      dsimp only [eta]
      field_simp [hm_pos.ne', hden2.ne', hden3.ne']
      ring
    have halg_rhs :
        -(δ ^ 2 / (2 - 4 / 3 * δ)) * (n : ℝ) =
          -(δ * (n : ℝ)) ^ 2 / ((2 - 4 / 3 * δ) * (n : ℝ)) := by
      field_simp [hden1.ne', hn_pos.ne']
    rw [halg_lhs, halg_rhs, neg_div, neg_div, neg_le_neg_iff]
    have hnum_le : (δ * (n : ℝ)) ^ 2 ≤ ((n : ℝ) - m) ^ 2 := by
      have h1 : δ * (n : ℝ) ≤ (n : ℝ) - m := by linarith
      exact pow_le_pow_left₀ (mul_nonneg hδ_pos.le hn_pos.le) h1 2
    have hden_le : 4 / 3 * m + 2 / 3 * (n : ℝ) ≤ (2 - 4 / 3 * δ) * (n : ℝ) := by linarith
    exact div_le_div₀ (sq_nonneg _) hnum_le hden2 hden_le

/-- **Geometric-sum lower-tail multiplicative Chernoff bound** (`Fin n` specialization):
if `X : Fin n → Ω → ℕ` are mutually independent with law `geomGeOneMeasure p`, `0 < (p : ℝ)`,
and `0 ≤ δ < 1`, then
`μ.real {ω | (∑ i : Fin n, (X i ω : ℝ)) ≤ (1 - δ) * ((n : ℝ) / (p : ℝ))} ≤
  Real.exp (-(δ ^ 2 / (2 - 4 / 3 * δ)) * (n : ℝ))`. -/
theorem measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval} (h_indep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (geomGeOneMeasure p) μ) (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    μ.real {ω | (∑ i : Fin n, (X i ω : ℝ)) ≤ (1 - δ) * ((n : ℝ) / (p : ℝ))} ≤
      Real.exp (-(δ ^ 2 / (2 - 4 / 3 * δ)) * (n : ℝ)) := by
  simpa only [Fintype.card_fin] using
    measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne' h_indep hX hp hδ0 hδ1

end GeometricSumChernoff

/-! ### 3. Guarded Jump-Walk Threshold and Elementary Bounds -/

section JumpWalkThreshold

/-- Guarded time threshold for the symmetric jump-walk hitting-time lower bound:
`d ^ 2 / (4 * log 10 * p)` when `q = 0`, and
`min (1 / (5 * q)) (d ^ 2 * (1 - q) / (4 * log 10 * p))` when `q ≠ 0`. -/
noncomputable def jumpWalkThreshold (d : ℕ) (p q : ℝ) : ℝ :=
  if q = 0 then (d : ℝ) ^ 2 / (4 * Real.log 10 * p)
  else min (1 / (5 * q)) ((d : ℝ) ^ 2 * (1 - q) / (4 * Real.log 10 * p))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.jumpWalkThreshold`. -/
theorem jumpWalkThreshold_def (d : ℕ) (p q : ℝ) :
    jumpWalkThreshold d p q =
      if q = 0 then (d : ℝ) ^ 2 / (4 * Real.log 10 * p)
      else min (1 / (5 * q)) ((d : ℝ) ^ 2 * (1 - q) / (4 * Real.log 10 * p)) := by
  rfl

/-- Evaluation of `jumpWalkThreshold` at `q = 0`. -/
@[simp, grind =]
theorem jumpWalkThreshold_zero (d : ℕ) (p : ℝ) :
    jumpWalkThreshold d p 0 = (d : ℝ) ^ 2 / (4 * Real.log 10 * p) := by
  simp [jumpWalkThreshold_def]

/-- Evaluation of `jumpWalkThreshold` when `q ≠ 0`. -/
theorem jumpWalkThreshold_ne_zero (d : ℕ) (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    jumpWalkThreshold d p q =
      min (1 / (5 * q)) ((d : ℝ) ^ 2 * (1 - q) / (4 * Real.log 10 * p)) := by
  simp [jumpWalkThreshold_def, hq]

private lemma nine_lt_four_mul_log_ten : (9 : ℝ) < 4 * Real.log 10 := by
  have hexp : Real.exp 9 < (10 : ℝ) ^ 4 := by
    have hpow : (Real.exp 1) ^ 9 < (272 / 100 : ℝ) ^ 9 := by
      refine pow_lt_pow_left₀ ?_ (Real.exp_pos 1).le (by norm_num)
      exact Real.exp_one_lt_d9.trans (by norm_num)
    have hnum : (272 / 100 : ℝ) ^ 9 < (10 : ℝ) ^ 4 := by norm_num
    rw [← Real.exp_nat_mul, mul_one] at hpow
    exact hpow.trans hnum
  have hlog : (9 : ℝ) < Real.log ((10 : ℝ) ^ 4) := (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
  rwa [Real.log_pow] at hlog

private lemma ten_le_of_four_mul_log_ten_le {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ)) : 10 ≤ d := by
  have hlt : (9 : ℝ) < (d : ℝ) := nine_lt_four_mul_log_ten.trans_le hd
  exact_mod_cast (show (9 : ℕ) < d by exact_mod_cast hlt)

/-- Positivity of `jumpWalkThreshold d p q` in the standard parameter range (`4 * log 10 ≤ d`,
which automatically implies `10 ≤ d`, `0 < p`, and `0 ≤ q < 1`). -/
theorem jumpWalkThreshold_pos {d : ℕ} (hd : 4 * Real.log 10 ≤ (d : ℝ)) {p q : ℝ} (hp : 0 < p)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < jumpWalkThreshold d p q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by norm_num)
    (show (10 : ℝ) ≤ (d : ℝ) by exact_mod_cast ten_le_of_four_mul_log_ten_le hd)
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  by_cases hq : q = 0
  · rw [jumpWalkThreshold_def, ite_eq_left hq]
    exact div_pos (sq_pos_of_pos hd_pos) (mul_pos (mul_pos (by norm_num) hlog) hp)
  · rw [jumpWalkThreshold_ne_zero d p hq]
    have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    exact lt_min
      (div_pos one_pos (mul_pos (by norm_num) hq_pos))
      (div_pos (mul_pos (sq_pos_of_pos hd_pos) h1q) (mul_pos (mul_pos (by norm_num) hlog) hp))

/-- Upper bound comparing `jumpWalkThreshold d p q` against its second branch
`d ^ 2 * (1 - q) / (4 * Real.log 10 * p)` across all `q : ℝ`. -/
theorem jumpWalkThreshold_le_second (d : ℕ) (p : ℝ) {q : ℝ} :
    jumpWalkThreshold d p q ≤ (d : ℝ) ^ 2 * (1 - q) / (4 * Real.log 10 * p) := by
  by_cases hq : q = 0
  · simp [jumpWalkThreshold_def, hq]
  · rw [jumpWalkThreshold_ne_zero d p hq]
    exact min_le_right _ _

end JumpWalkThreshold

/-! ### 4. Non-vacuity Witness for Shifted Geometric Distributions -/

section Witness

/-- **Non-vacuity witness for shifted geometric tails and sums**: on `[Nontrivial ℕ]` and
`[Nontrivial (Fin 2 → ℕ)]` with `p = 1 / 2`, the single-variable lower tail at `c = 3 / 4` equals
`1 / 2 ≥ 1 - 3 / 4` strictly inside `(0, 1)`, and the two-term sum lower tail at `δ = 1 / 2`
equals `1 / 4 < exp (-3 / 8)`. -/
private theorem exists_nontrivial_geomGeOne_witness :
    ∃ p : unitInterval,
      Nontrivial ℕ ∧ Nontrivial (Fin 2 → ℕ) ∧
      (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) = 1 / 2 ∧
      (geomGeOneMeasure p).real {k : ℕ | (3 / 4 : ℝ) / (p : ℝ) ≤ (k : ℝ)} = 1 / 2 ∧
      1 - (3 / 4 : ℝ) < (geomGeOneMeasure p).real {k : ℕ | (3 / 4 : ℝ) / (p : ℝ) ≤ (k : ℝ)} ∧
      (Measure.pi fun _ : Fin 2 ↦ geomGeOneMeasure p).real
        {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤ (1 - 1 / 2) * ((2 : ℝ) / (p : ℝ))} =
        1 / 4 ∧
      (Measure.pi fun _ : Fin 2 ↦ geomGeOneMeasure p).real
        {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤ (1 - 1 / 2) * ((2 : ℝ) / (p : ℝ))} ≤
        Real.exp (-((1 / 2 : ℝ) ^ 2 / (2 - 4 / 3 * (1 / 2))) * 2) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp_eq : (p : ℝ) = 1 / 2 := rfl
  have hp_ne : p ≠ 0 := by intro h; rw [h] at hp_pos; simp at hp_pos
  have hsingle_set : {k : ℕ | (3 / 4 : ℝ) / (p : ℝ) ≤ (k : ℝ)} = Set.Ici 2 := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, hp_eq]
    constructor <;> intro hk
    · have : (1 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast (show (1 : ℕ) < k by exact_mod_cast this)
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
  have hsingle_val :
      (geomGeOneMeasure p).real {k : ℕ | (3 / 4 : ℝ) / (p : ℝ) ≤ (k : ℝ)} = 1 / 2 := by
    rw [hsingle_set, geomGeOneMeasure_Ici_real hp_ne (by norm_num), hp_eq]
    norm_num
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ geomGeOneMeasure p
  have hind : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℕ) ↦ ω i) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℕ ↦ ω i) (geomGeOneMeasure p) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ geomGeOneMeasure p) i).hasLaw
  have hsum_set :
      {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤ (1 - 1 / 2) * ((2 : ℝ) / (p : ℝ))} =
        {ω : Fin 2 → ℕ | ω 0 = 1 ∧ ω 1 = 1} ∪
          {ω : Fin 2 → ℕ | ω 0 = 0 ∨ ω 1 = 0} ∩
            {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤ 2} := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.sum_univ_two, hp_eq]
    have hthr : (1 - 1 / 2 : ℝ) * (2 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hthr]
    constructor
    · intro hle
      have hnat : ω 0 + ω 1 ≤ 2 := by exact_mod_cast hle
      by_cases h0 : ω 0 = 0
      · right; exact ⟨Or.inl h0, by exact_mod_cast hnat⟩
      · by_cases h1 : ω 1 = 0
        · right; exact ⟨Or.inr h1, by exact_mod_cast hnat⟩
        · left; omega
    · rintro (⟨h0, h1⟩ | ⟨_, hle⟩)
      · rw [h0, h1]; norm_num
      · exact hle
  have hnull_zero : μ {ω : Fin 2 → ℕ | ω 0 = 0 ∨ ω 1 = 0} = 0 := by
    have hsub : {ω : Fin 2 → ℕ | ω 0 = 0 ∨ ω 1 = 0} =
        {ω : Fin 2 → ℕ | ω 0 = 0} ∪ {ω : Fin 2 → ℕ | ω 1 = 0} := rfl
    rw [hsub]
    refine measure_union_null ?_ ?_
    · rw [(hlaw 0).measure_eq (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0),
        show {k : ℕ | k = 0} = {0} from rfl, geomGeOneMeasure_singleton_zero]
    · rw [(hlaw 1).measure_eq (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0),
        show {k : ℕ | k = 0} = {0} from rfl, geomGeOneMeasure_singleton_zero]
  have hsum_val :
      μ.real {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤ (1 - 1 / 2) * ((2 : ℝ) / (p : ℝ))} =
        1 / 4 := by
    have hcongr :
        {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤ (1 - 1 / 2) * ((2 : ℝ) / (p : ℝ))} =ᵐ[μ]
          {fun _ : Fin 2 ↦ 1} := by
      have hae : ∀ᵐ ω ∂μ, ¬ (ω 0 = 0 ∨ ω 1 = 0) := ae_iff.2 (by
        have hset : {a : Fin 2 → ℕ | ¬ ¬ (a 0 = 0 ∨ a 1 = 0)} =
            {ω : Fin 2 → ℕ | ω 0 = 0 ∨ ω 1 = 0} := by
          ext ω
          simp only [Set.mem_ofPred_eq, not_not]
        rw [hset]
        exact hnull_zero)
      filter_upwards [hae] with ω hω
      have hmem : ω ∈ {ω : Fin 2 → ℕ | (∑ i : Fin 2, (ω i : ℝ)) ≤
          (1 - 1 / 2) * ((2 : ℝ) / (p : ℝ))} ↔ ω ∈ ({fun _ : Fin 2 ↦ 1} : Set (Fin 2 → ℕ)) := by
        rw [hsum_set]
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          funext_iff, Fin.forall_fin_two]
        exact ⟨fun h ↦ h.elim id (fun ⟨h01, _⟩ ↦ absurd h01 hω), fun h ↦ Or.inl h⟩
      simpa [Set.mem_ofPred_eq] using hmem
    rw [measureReal_congr hcongr, measureReal_def]
    have hsing : μ {fun _ : Fin 2 ↦ 1} =
        ENNReal.ofReal ((1 - (p : ℝ)) ^ 0 * (p : ℝ)) *
          ENNReal.ofReal ((1 - (p : ℝ)) ^ 0 * (p : ℝ)) := by
      change (Measure.pi fun _ : Fin 2 ↦ geomGeOneMeasure p) {fun _ ↦ 1} = _
      rw [Measure.pi_singleton, Fin.prod_univ_two, geomGeOneMeasure_singleton_succ hp_ne 0]
    rw [hsing, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), hp_eq]
    norm_num
  have hsum_chernoff :=
    measureReal_sum_le_mul_div_le_exp_of_iIndepFun_geomGeOne hind hlaw hp_pos
      (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨p, inferInstance, inferInstance, hp_pos, hp_eq, hsingle_val, ?_, hsum_val, ?_⟩
  · rw [hsingle_val]; norm_num
  · simpa using hsum_chernoff

end Witness

end PaperLib.ProbabilityTheory
