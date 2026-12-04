/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.Distributions.SizeBias

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Size-Biased Offspring Laws and the Galton–Watson Many-to-One Theorem

Develops the size-biased spine bridge and the Galton–Watson Many-to-One theorem on the canonical
Ulam–Harris product tree measures `ProbabilityTheory.gwTreeMeasure` and
`ProbabilityTheory.gwTwoStageTreeMeasure`, connecting `ProbabilityTheory.natSizeBias` with
`ProbabilityTheory.offspringMean` and `ProbabilityTheory.ulamHarrisGenFinset`. All results are
proved under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.ancestorOffspringSeq`: ancestor offspring sequence recording the offspring
  counts along the prefixes of an Ulam–Harris word.

## Main results

- `ProbabilityTheory.lintegral_natCast_eq_ofReal_offspringMean`,
  `ProbabilityTheory.natSizeBias_singleton`, `ProbabilityTheory.natSizeBias_real_singleton`,
  `ProbabilityTheory.isProbabilityMeasure_natSizeBias_of_offspringMean_pos`,
  `ProbabilityTheory.integrable_natSizeBias_iff`,
  `ProbabilityTheory.integral_natSizeBias_eq_div_offspringMean`,
  `ProbabilityTheory.offspringMean_mul_integral_natSizeBias`,
  `ProbabilityTheory.natSizeBias_binaryOffspringMeasure`: size-biasing bridges with `offspringMean`
  and exact evaluation on binary offspring laws.
- `ProbabilityTheory.sum_ulamHarrisGenFinset_succ`,
  `ProbabilityTheory.measurable_sum_ulamHarrisGenFinset`,
  `ProbabilityTheory.integrable_sum_ulamHarrisGenFinset_gwTreeMeasure`,
  `ProbabilityTheory.integrable_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure`: top-down
  decomposition, measurability, and integrability of generation-$h$ ancestral sums.
- `ProbabilityTheory.integral_sum_ulamHarrisGenFinset_gwTreeMeasure`,
  `ProbabilityTheory.integral_sum_ulamHarrisGenFinset_gwTreeMeasure_real`,
  `ProbabilityTheory.integral_sum_ulamHarrisGenFinset_gwTreeMeasure_real_map`,
  `ProbabilityTheory.integral_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure`: single-stage and
  two-stage Galton–Watson Many-to-One theorems.

## References

- R. Lyons, R. Pemantle, and Y. Peres, "Conceptual Proofs of $L \log L$ Criteria for Mean Behavior
  of Branching Processes", *Ann. Probab.* **23** (1995), no. 3, 1125–1138,
  doi:10.1214/aop/1176988176.
- J. Bennies and G. Kersting, "A Random Walk Approach to Galton–Watson Trees",
  *J. Theoret. Probab.* **13** (2000), no. 3, 777–803, doi:10.1023/a:1007862612753.
- R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  doi:10.1017/9781316672815.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Bridges between `natSizeBias` and `offspringMean` -/

section SizeBiasBridges

/-- Every count size-biased measure `ProbabilityTheory.natSizeBias μ` is either `0` or a
probability measure on `ℕ` (and in particular finite). -/
instance instIsZeroOrProbabilityMeasureNatSizeBias (μ : Measure ℕ) :
    IsZeroOrProbabilityMeasure (natSizeBias μ) := by
  rw [natSizeBias_def]
  exact Measure.isZeroOrProbabilityMeasure_weighted

/-- Under `HasFiniteOffspringMean μ`, the extended first moment `∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ`
equals `ENNReal.ofReal (offspringMean μ)`. -/
theorem lintegral_natCast_eq_ofReal_offspringMean (μ : Measure ℕ) [HasFiniteOffspringMean μ] :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (offspringMean μ) := by
  have hfun : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
    funext k; simp
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal HasFiniteOffspringMean.integrable_natCast
    (ae_of_all _ fun k ↦ Nat.cast_nonneg k), ← offspringMean_def]

/-- Singleton extended mass of `ProbabilityTheory.natSizeBias μ` under `HasFiniteOffspringMean`. -/
theorem natSizeBias_singleton (μ : Measure ℕ) [HasFiniteOffspringMean μ] (k : ℕ) :
    natSizeBias μ {k} = (ENNReal.ofReal (offspringMean μ))⁻¹ * (k : ℝ≥0∞) * μ {k} := by
  rw [natSizeBias_def, Measure.weighted_apply _ _ (measurableSet_singleton k),
    lintegral_singleton]
  simp only [ENNReal.coe_natCast, lintegral_natCast_eq_ofReal_offspringMean, mul_assoc]

/-- Real singleton mass of `ProbabilityTheory.natSizeBias μ` under `HasFiniteOffspringMean`. -/
theorem natSizeBias_real_singleton (μ : Measure ℕ) [HasFiniteOffspringMean μ] (k : ℕ) :
    (natSizeBias μ).real {k} = (k : ℝ) * μ.real {k} / offspringMean μ := by
  rw [Measure.real, natSizeBias_singleton, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (offspringMean_nonneg μ), ENNReal.toReal_natCast,
    ← measureReal_def]
  ring

/-- When `μ` has finite positive offspring mean, `ProbabilityTheory.natSizeBias μ` is a
probability measure on `ℕ`. -/
theorem isProbabilityMeasure_natSizeBias_of_offspringMean_pos (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm : 0 < offspringMean μ) :
    IsProbabilityMeasure (natSizeBias μ) := by
  refine isProbabilityMeasure_natSizeBias ?_ ?_
  · rw [lintegral_natCast_eq_ofReal_offspringMean]
    exact ENNReal.ofReal_pos.mpr hm
  · rw [lintegral_natCast_eq_ofReal_offspringMean]
    exact ENNReal.ofReal_ne_top

/-- Under `HasFiniteOffspringMean μ`, any bounded observable `g : ℕ → ℝ` satisfies
`Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ`. -/
theorem integrable_natCast_mul_of_bdd (μ : Measure ℕ) [HasFiniteOffspringMean μ] {g : ℕ → ℝ}
    (hg : ∃ C : ℝ, ∀ k : ℕ, |g k| ≤ C) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ := by
  obtain ⟨C, hC⟩ := hg
  refine (HasFiniteOffspringMean.integrable_natCast.mul_const C).mono'
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left (hC k) (Nat.cast_nonneg k)

/-- Under `HasFiniteOffspringMean μ` with positive mean, integrability against `natSizeBias μ` is
equivalent to integrability of `k ↦ (k : ℝ) * g k` against `μ`. -/
theorem integrable_natSizeBias_iff (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm : 0 < offspringMean μ) (g : ℕ → ℝ) :
    Integrable g (natSizeBias μ) ↔ Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ := by
  have hpos : 0 < ∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂μ := by
    simpa only [ENNReal.coe_natCast, lintegral_natCast_eq_ofReal_offspringMean] using
      ENNReal.ofReal_pos.mpr hm
  have hfin : (∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ ∞ := by
    simpa only [ENNReal.coe_natCast, lintegral_natCast_eq_ofReal_offspringMean] using
      ENNReal.ofReal_ne_top
  rw [natSizeBias_def, Measure.integrable_weighted_iff Measurable.of_discrete.aemeasurable
    hpos hfin]
  simp [NNReal.smul_def, smul_eq_mul]

private lemma natSizeBias_eq_zero_of_offspringMean_eq_zero (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (hm0 : offspringMean μ = 0) : natSizeBias μ = 0 := by
  rw [natSizeBias_def]
  exact Measure.weighted_eq_zero_of_lintegral_eq_zero (by
    simp only [ENNReal.coe_natCast, lintegral_natCast_eq_ofReal_offspringMean, hm0,
      ENNReal.ofReal_zero])

/-- Under `HasFiniteOffspringMean μ`, any bounded observable `g : ℕ → ℝ` is integrable against
`ProbabilityTheory.natSizeBias μ`. -/
theorem integrable_natSizeBias_of_bdd (μ : Measure ℕ) [HasFiniteOffspringMean μ] {g : ℕ → ℝ}
    (hg : ∃ C : ℝ, ∀ k : ℕ, |g k| ≤ C) :
    Integrable g (natSizeBias μ) := by
  rcases eq_or_lt_of_le (offspringMean_nonneg μ) with hm0 | hm_pos
  · rw [natSizeBias_eq_zero_of_offspringMean_eq_zero μ hm0.symm]
    exact integrable_zero_measure
  · exact (integrable_natSizeBias_iff μ hm_pos g).mpr (integrable_natCast_mul_of_bdd μ hg)

/-- Expectation identity for `ProbabilityTheory.natSizeBias μ` in terms of `offspringMean μ`:
`∫ k, g k ∂natSizeBias μ = (∫ k, (k : ℝ) * g k ∂μ) / offspringMean μ`. -/
theorem integral_natSizeBias_eq_div_offspringMean (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    {g : ℕ → ℝ} (hg : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ) :
    ∫ k, g k ∂natSizeBias μ = (∫ k, (k : ℝ) * g k ∂μ) / offspringMean μ := by
  rcases eq_or_lt_of_le (offspringMean_nonneg μ) with hm0 | hm_pos
  · rw [natSizeBias_eq_zero_of_offspringMean_eq_zero μ hm0.symm, integral_zero_measure, ← hm0,
      div_zero]
  · have hgsb : Integrable g (natSizeBias μ) := (integrable_natSizeBias_iff μ hm_pos g).mpr hg
    rw [integral_countable hgsb, integral_countable hg, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    rw [natSizeBias_real_singleton, smul_eq_mul, smul_eq_mul]
    ring

/-- Bounded-observable expectation identity for `ProbabilityTheory.natSizeBias μ`. -/
theorem integral_natSizeBias_eq_div_offspringMean_of_bdd (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    {g : ℕ → ℝ} (hg : ∃ C : ℝ, ∀ k : ℕ, |g k| ≤ C) :
    ∫ k, g k ∂natSizeBias μ = (∫ k, (k : ℝ) * g k ∂μ) / offspringMean μ :=
  integral_natSizeBias_eq_div_offspringMean μ (integrable_natCast_mul_of_bdd μ hg)

/-- Multiplicative size-bias identity `offspringMean μ * ∫ k, g k ∂natSizeBias μ =
∫ k, (k : ℝ) * g k ∂μ`, valid unconditionally under `HasFiniteOffspringMean μ` (including when
`offspringMean μ = 0`). -/
theorem offspringMean_mul_integral_natSizeBias (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (g : ℕ → ℝ) :
    offspringMean μ * ∫ k, g k ∂natSizeBias μ = ∫ k, (k : ℝ) * g k ∂μ := by
  rcases eq_or_lt_of_le (offspringMean_nonneg μ) with hm0 | hm_pos
  · have hae_zero : ∀ᵐ k : ℕ ∂μ, (k : ℝ) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun k ↦ Nat.cast_nonneg k)
        HasFiniteOffspringMean.integrable_natCast).mp (by rw [← offspringMean_def, ← hm0])
    have hae_mul : ∀ᵐ k : ℕ ∂μ, (k : ℝ) * g k = 0 :=
      hae_zero.mono fun k hk ↦ by rw [hk, zero_mul]
    rw [← hm0, zero_mul, integral_congr_ae hae_mul, integral_zero]
  · rw [integral_natSizeBias_of_integrable HasFiniteOffspringMean.integrable_natCast,
      ← offspringMean_def, mul_inv_cancel_left₀ hm_pos.ne']

private lemma binaryOffspringMeasure_real_singleton {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (k : ℕ) :
    (binaryOffspringMeasure p₀ p₁ p₂).real {k} =
      if k = 0 then p₀ else if k = 1 then p₁ else if k = 2 then p₂ else 0 := by
  rw [Measure.real, binaryOffspringMeasure_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [ENNReal.toReal_ofReal hp₀]
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp [ENNReal.toReal_ofReal hp₁]
    · rcases eq_or_ne k 2 with rfl | hk2
      · simp [ENNReal.toReal_ofReal hp₂]
      · simp [hk0, hk1, hk2]

/-- Exact count size-biasing formula for `ProbabilityTheory.binaryOffspringMeasure`. -/
theorem natSizeBias_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) (hm : 0 < p₁ + 2 * p₂) :
    natSizeBias (binaryOffspringMeasure p₀ p₁ p₂) =
      binaryOffspringMeasure 0 (p₁ / (p₁ + 2 * p₂)) (2 * p₂ / (p₁ + 2 * p₂)) := by
  have := hasFiniteOffspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [natSizeBias_real_singleton, offspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂,
    binaryOffspringMeasure_real_singleton hp₀ hp₁ hp₂,
    binaryOffspringMeasure_real_singleton le_rfl (div_nonneg hp₁ hm.le)
      (div_nonneg (mul_nonneg (by norm_num) hp₂) hm.le)]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp [div_eq_mul_inv]
    · rcases eq_or_ne k 2 with rfl | hk2
      · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.cast_ofNat]
      · simp [hk0, hk1, hk2]

end SizeBiasBridges

/-! ### 2. Ancestor offspring sequence $\mathcal{A}(u)$ and generation sums -/

section AncestorOffspringSequence

/-- Ancestor offspring sequence $\mathcal{A}_h(\omega, u) \in \mathrm{Fin}\;h \to \mathbb{N}$
recording the offspring counts $\omega(u\rvert_j)$ along the prefixes $u\rvert_j$ ($j < h$) of an
Ulam–Harris word $u$. -/
@[expose] def ancestorOffspringSeq (ω : List ℕ → ℕ) (h : ℕ) (u : List ℕ) : Fin h → ℕ :=
  fun j ↦ ω (u.take j)

/-- Definitional unfolding of `ProbabilityTheory.ancestorOffspringSeq`. -/
theorem ancestorOffspringSeq_def (ω : List ℕ → ℕ) (h : ℕ) (u : List ℕ) :
    ancestorOffspringSeq ω h u = fun j : Fin h ↦ ω (u.take j) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ancestorOffspringSeq`. -/
@[simp, grind =]
theorem ancestorOffspringSeq_apply (ω : List ℕ → ℕ) (h : ℕ) (u : List ℕ) (j : Fin h) :
    ancestorOffspringSeq ω h u j = ω (u.take j) := rfl

/-- At horizon $h = 0$, `ProbabilityTheory.ancestorOffspringSeq` is the empty tuple `Fin.elim0`. -/
@[simp, grind =]
theorem ancestorOffspringSeq_zero (ω : List ℕ → ℕ) (u : List ℕ) :
    ancestorOffspringSeq ω 0 u = Fin.elim0 :=
  Subsingleton.elim _ _

/-- Recursive step of `ProbabilityTheory.ancestorOffspringSeq` on a nonempty word $i :: u$:
prepends the root count $\omega([])$ to the shifted sequence along $u$. -/
@[simp, grind =]
theorem ancestorOffspringSeq_cons (ω : List ℕ → ℕ) (h : ℕ) (i : ℕ) (u : List ℕ) :
    ancestorOffspringSeq ω (h + 1) (i :: u) =
      Fin.cons (ω []) (ancestorOffspringSeq (ulamHarrisShift [i] ω) h u) := by
  ext j
  cases j using Fin.cases with
  | zero => simp
  | succ k => simp [List.take_succ_cons]

/-- Top-down decomposition of the generation-$(h + 1)$ ancestral sum across the root's children. -/
theorem sum_ulamHarrisGenFinset_succ (ω : List ℕ → ℕ) (h : ℕ) (φ : (Fin (h + 1) → ℕ) → ℝ) :
    ∑ u ∈ ulamHarrisGenFinset ω (h + 1), φ (ancestorOffspringSeq ω (h + 1) u) =
      ∑ i ∈ Finset.range (ω []),
        ∑ u ∈ ulamHarrisGenFinset (ulamHarrisShift [i] ω) h,
          φ (Fin.cons (ω []) (ancestorOffspringSeq (ulamHarrisShift [i] ω) h u)) := by
  rw [ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hwi hwj
    rcases hwi with ⟨u, _, rfl⟩
    rcases hwj with ⟨v, _, heq⟩
    exact (List.cons.inj heq).1.symm

/-- Measurability of the generation-$h$ ancestral sum
`ω ↦ ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u)` on `List ℕ → ℕ`. -/
theorem measurable_sum_ulamHarrisGenFinset (h : ℕ) {φ : (Fin h → ℕ) → ℝ} (hφ : Measurable φ) :
    Measurable (fun ω : List ℕ → ℕ ↦
      ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u)) := by
  induction h with
  | zero =>
    simp only [ulamHarrisGenFinset_zero, Finset.sum_singleton, ancestorOffspringSeq_zero]
    exact measurable_const
  | succ h ih =>
    simp_rw [sum_ulamHarrisGenFinset_succ]
    refine (measurable_from_prod_countable_left (f := fun p : (List ℕ → ℕ) × ℕ ↦
      ∑ i ∈ Finset.range p.2,
        ∑ u ∈ ulamHarrisGenFinset (ulamHarrisShift [i] p.1) h,
          φ (Fin.cons p.2 (ancestorOffspringSeq (ulamHarrisShift [i] p.1) h u))) fun k ↦
      Finset.measurable_sum (Finset.range k) fun i _ ↦ ?_).comp
      (measurable_id.prodMk (measurable_pi_apply []))
    exact (ih (hφ.comp_finCons.comp measurable_prodMk_left)).comp (measurable_ulamHarrisShift [i])

private lemma integrable_sum_ulamHarrisGenFinset_of_integrable_genSize (P : Measure (List ℕ → ℕ))
    (h : ℕ) (hZ : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω h : ℝ)) P)
    {φ : (Fin h → ℕ) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Integrable (fun ω : List ℕ → ℕ ↦
      ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u)) P := by
  obtain ⟨C, hC⟩ := hbdd
  refine (hZ.mul_const C).mono' (measurable_sum_ulamHarrisGenFinset h hφ).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  calc
    ‖∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u)‖
        ≤ ∑ u ∈ ulamHarrisGenFinset ω h, ‖φ (ancestorOffspringSeq ω h u)‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ ulamHarrisGenFinset ω h, C :=
        Finset.sum_le_sum fun u _ ↦ by simpa only [Real.norm_eq_abs] using hC _
    _ = (ulamHarrisGenSize ω h : ℝ) * C := by
        rw [Finset.sum_const, nsmul_eq_mul, ulamHarrisGenSize_apply]

/-- Integrability of the generation-$h$ ancestral sum under `ProbabilityTheory.gwTreeMeasure μ`. -/
theorem integrable_sum_ulamHarrisGenFinset_gwTreeMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h : ℕ) {φ : (Fin h → ℕ) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Integrable (fun ω : List ℕ → ℕ ↦
      ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u)) (gwTreeMeasure μ) := by
  have hZ : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω h : ℝ)) (gwTreeMeasure μ) := by
    have hm : Integrable (Nat.cast : ℕ → ℝ) (gwDescendantMeasure μ h) :=
      (instHasFiniteOffspringMeanGwDescendantMeasure μ h).integrable_natCast
    rw [← gwTreeMeasure_map_ulamHarrisGenSize μ h] at hm
    exact (integrable_map_measure (by fun_prop) (measurable_ulamHarrisGenSize h).aemeasurable).mp hm
  exact integrable_sum_ulamHarrisGenFinset_of_integrable_genSize _ h hZ hφ hbdd

/-- Integrability of the generation-$h$ ancestral sum under
`ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ`. -/
theorem integrable_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean μ] (h : ℕ) {φ : (Fin h → ℕ) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Integrable (fun ω : List ℕ → ℕ ↦
      ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u))
      (gwTwoStageTreeMeasure μ₀ μ) := by
  have hZ : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω h : ℝ))
      (gwTwoStageTreeMeasure μ₀ μ) := by
    cases h with
    | zero =>
      simp only [ulamHarrisGenSize_zero, Nat.cast_one]
      exact integrable_const _
    | succ h =>
      have hm : Integrable (Nat.cast : ℕ → ℝ)
          (compoundRandomSumMeasure μ₀ (gwDescendantMeasure μ h)) :=
        (instHasFiniteOffspringMeanCompoundRandomSumMeasure μ₀
          (gwDescendantMeasure μ h)).integrable_natCast
      rw [← gwTwoStageTreeMeasure_map_ulamHarrisGenSize_succ μ₀ μ h] at hm
      exact (integrable_map_measure (by fun_prop)
        (measurable_ulamHarrisGenSize (h + 1)).aemeasurable).mp hm
  exact integrable_sum_ulamHarrisGenFinset_of_integrable_genSize _ h hZ hφ hbdd

end AncestorOffspringSequence

/-! ### 3. Galton–Watson Many-to-One Theorem -/

section ManyToOne

private lemma integral_pi_fin_succ_if_zero (ν₀ ν : Measure ℕ)
    [IsZeroOrProbabilityMeasure ν₀] [IsZeroOrProbabilityMeasure ν] (h : ℕ)
    {φ : (Fin (h + 1) → ℕ) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ x, φ x ∂Measure.pi (fun j : Fin (h + 1) ↦ if j = 0 then ν₀ else ν) =
      ∫ k : ℕ, ∫ w : Fin h → ℕ, φ (Fin.cons k w) ∂Measure.pi (fun _ : Fin h ↦ ν) ∂ν₀ := by
  obtain ⟨C, hC⟩ := hbdd
  let μ : Fin (h + 1) → Measure ℕ := fun j ↦ if j = 0 then ν₀ else ν
  have hμ_inst : ∀ j : Fin (h + 1), IsZeroOrProbabilityMeasure (μ j) := fun j ↦ by
    dsimp [μ]; split_ifs <;> infer_instance
  have hμ0 : μ 0 = ν₀ := by simp [μ]
  have hμtail : (fun i : Fin h ↦ μ (Fin.succAbove (0 : Fin (h + 1)) i)) = fun _ : Fin h ↦ ν := by
    funext i
    simp [μ, Fin.succ_ne_zero]
  have hint : Integrable (fun p : ℕ × (Fin h → ℕ) ↦ φ (Fin.cons p.1 p.2))
      ((μ 0).prod (Measure.pi fun i : Fin h ↦ μ (Fin.succAbove 0 i))) := by
    refine (integrable_const C).mono' hφ.comp_finCons.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    simpa only [Real.norm_eq_abs] using hC (Fin.cons p.1 p.2)
  rw [TauCeti.integral_pi_succ μ φ]
  have hcons : (fun p : ℕ × (Fin h → ℕ) ↦
      φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h + 1) ↦ ℕ) 0).symm p)) =
      fun p ↦ φ (Fin.cons p.1 p.2) := by
    funext p
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  rw [hcons, integral_prod _ hint, hμ0, hμtail]

private lemma integral_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure_succ_of_gwTreeMeasure
    (μ₀ μ : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean μ] (h : ℕ)
    (ih : ∀ {ψ : (Fin h → ℕ) → ℝ}, Measurable ψ → (∃ C : ℝ, ∀ x, |ψ x| ≤ C) →
      ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω h, ψ (ancestorOffspringSeq ω h u) ∂gwTreeMeasure μ =
        offspringMean μ ^ h * ∫ x, ψ x ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ)
    {φ : (Fin (h + 1) → ℕ) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω (h + 1), φ (ancestorOffspringSeq ω (h + 1) u)
        ∂gwTwoStageTreeMeasure μ₀ μ =
      offspringMean μ₀ * offspringMean μ ^ h *
        ∫ x, φ x ∂Measure.pi
          (fun j : Fin (h + 1) ↦ if j = 0 then natSizeBias μ₀ else natSizeBias μ) := by
  -- Step 1: Disintegrate `gwTwoStageTreeMeasure μ₀ μ` along root count and child subtrees.
  let rootShift : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) :=
    fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)
  have hroot_meas : Measurable rootShift :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
  let F : ℕ × (ℕ → List ℕ → ℕ) → ℝ := fun p ↦
    ∑ i ∈ Finset.range p.1,
      ∑ u ∈ ulamHarrisGenFinset (p.2 i) h,
        φ (Fin.cons p.1 (ancestorOffspringSeq (p.2 i) h u))
  have hF_comp : (fun ω ↦ F (rootShift ω)) =
      fun ω ↦ ∑ u ∈ ulamHarrisGenFinset ω (h + 1), φ (ancestorOffspringSeq ω (h + 1) u) := by
    funext ω
    exact (sum_ulamHarrisGenFinset_succ ω h φ).symm
  have hcons_meas (k : ℕ) : Measurable (fun y : Fin h → ℕ ↦ φ (Fin.cons k y)) :=
    hφ.comp_finCons.comp measurable_prodMk_left
  have hF_meas : Measurable F := by
    refine measurable_from_prod_countable_right fun k ↦ Finset.measurable_sum (Finset.range k)
      fun i _ ↦ ?_
    exact (measurable_sum_ulamHarrisGenFinset h (hcons_meas k)).comp (measurable_pi_apply i)
  have hF_int : Integrable F (μ₀.prod (Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ))) := by
    rw [← gwTwoStageTreeMeasure_map_root_shift μ₀ μ]
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hroot_meas.aemeasurable).mpr ?_
    rw [show F ∘ rootShift = fun ω ↦
        ∑ u ∈ ulamHarrisGenFinset ω (h + 1), φ (ancestorOffspringSeq ω (h + 1) u) from hF_comp]
    exact integrable_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure μ₀ μ (h + 1) hφ hbdd
  rw [← hF_comp, ← integral_map hroot_meas.aemeasurable hF_meas.aestronglyMeasurable,
    gwTwoStageTreeMeasure_map_root_shift μ₀ μ, integral_prod _ hF_int]
  -- Step 2: Evaluate the inner integral over independent child subtrees via `ih`.
  obtain ⟨C, hC⟩ := hbdd
  have hinner (k : ℕ) :
      (∫ g : ℕ → List ℕ → ℕ, F (k, g) ∂Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ)) =
        (k : ℝ) * (offspringMean μ ^ h *
          ∫ w : Fin h → ℕ, φ (Fin.cons k w) ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ) := by
    let Q := Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ)
    let ψ : (Fin h → ℕ) → ℝ := fun y ↦ φ (Fin.cons k y)
    let H : (List ℕ → ℕ) → ℝ := fun ω' ↦
      ∑ u ∈ ulamHarrisGenFinset ω' h, ψ (ancestorOffspringSeq ω' h u)
    have hψ_bdd : ∃ C', ∀ y, |ψ y| ≤ C' := ⟨C, fun y ↦ hC (Fin.cons k y)⟩
    have hH_int : Integrable H (gwTreeMeasure μ) :=
      integrable_sum_ulamHarrisGenFinset_gwTreeMeasure μ h (hcons_meas k) hψ_bdd
    have hGi_int (i : ℕ) : Integrable (fun g : ℕ → List ℕ → ℕ ↦ H (g i)) Q :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) i
        ).integrable_comp_of_integrable hH_int
    have hGi_eq (i : ℕ) : (∫ g : ℕ → List ℕ → ℕ, H (g i) ∂Q) = ∫ ω', H ω' ∂gwTreeMeasure μ := by
      rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable
          (measurable_sum_ulamHarrisGenFinset h (hcons_meas k)).aestronglyMeasurable]
    calc
      (∫ g : ℕ → List ℕ → ℕ, F (k, g) ∂Q)
          = ∑ i ∈ Finset.range k, ∫ g : ℕ → List ℕ → ℕ, H (g i) ∂Q :=
            integral_finsetSum (Finset.range k) fun i _ ↦ hGi_int i
      _ = ∑ _i ∈ Finset.range k, ∫ ω', H ω' ∂gwTreeMeasure μ :=
            Finset.sum_congr rfl fun i _ ↦ hGi_eq i
      _ = (k : ℝ) * ∫ ω', H ω' ∂gwTreeMeasure μ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (k : ℝ) * (offspringMean μ ^ h *
            ∫ w : Fin h → ℕ, φ (Fin.cons k w) ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ) := by
            rw [ih (hcons_meas k) hψ_bdd]
  -- Step 3: Size-bias the outer root-count integral and fold back into the product measure.
  simp_rw [hinner]
  let I : ℕ → ℝ := fun k ↦
    ∫ w : Fin h → ℕ, φ (Fin.cons k w) ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ
  have hmul : (fun k : ℕ ↦ (k : ℝ) * (offspringMean μ ^ h * I k)) =
      fun k : ℕ ↦ offspringMean μ ^ h * ((k : ℝ) * I k) := funext fun k ↦ by ring
  rw [hmul, integral_const_mul, ← offspringMean_mul_integral_natSizeBias μ₀ I,
    ← integral_pi_fin_succ_if_zero (natSizeBias μ₀) (natSizeBias μ) h hφ ⟨C, hC⟩]
  ring

/-- **Galton–Watson Many-to-One Theorem**: for any finite-mean offspring law `μ`, generation `h`,
and bounded measurable `φ : (Fin h → ℕ) → ℝ`,
`∫ ω, ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u) ∂gwTreeMeasure μ =
  offspringMean μ ^ h * ∫ x, φ x ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ`. -/
theorem integral_sum_ulamHarrisGenFinset_gwTreeMeasure
    (μ : Measure ℕ) [HasFiniteOffspringMean μ] (h : ℕ) {φ : (Fin h → ℕ) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω h, φ (ancestorOffspringSeq ω h u) ∂gwTreeMeasure μ =
      offspringMean μ ^ h * ∫ x, φ x ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ := by
  induction h with
  | zero =>
    simp only [ulamHarrisGenFinset_zero, Finset.sum_singleton, ancestorOffspringSeq_zero,
      integral_const, probReal_univ, one_smul, pow_zero, one_mul,
      Measure.pi_of_empty _ Fin.elim0, integral_dirac]
  | succ h ih =>
    have hstep := integral_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure_succ_of_gwTreeMeasure
      μ μ h (fun hψ hb ↦ ih hψ hb) hφ hbdd
    simpa [gwTwoStageTreeMeasure_self, pow_succ'] using hstep

/-- Pushforward bridge between the `h`-fold product of `(natSizeBias μ).map (Nat.cast : ℕ → ℝ)`
and the `h`-fold product of `natSizeBias μ`. -/
theorem integral_pi_natSizeBias_map_natCast (μ : Measure ℕ) (h : ℕ) {φ : (Fin h → ℝ) → ℝ}
    (hφ : Measurable φ) :
    ∫ x, φ x ∂Measure.pi (fun _ : Fin h ↦ (natSizeBias μ).map (Nat.cast : ℕ → ℝ)) =
      ∫ x, φ (fun j ↦ (x j : ℝ)) ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hmap : Measure.pi (fun _ : Fin h ↦ (natSizeBias μ).map (Nat.cast : ℕ → ℝ)) =
      (Measure.pi fun _ : Fin h ↦ natSizeBias μ).map (fun x j ↦ (x j : ℝ)) := by
    rw [Measure.pi_map_pi (fun _ ↦ hcast.aemeasurable)]
  rw [hmap]
  exact integral_map
    (measurable_pi_iff.mpr fun j ↦ hcast.comp (measurable_pi_apply j)).aemeasurable
    hφ.aestronglyMeasurable

/-- Real-vector Galton–Watson Many-to-One Theorem for bounded measurable `φ : (Fin h → ℝ) → ℝ`
evaluated on `(fun j ↦ (ancestorOffspringSeq ω h u j : ℝ))`. -/
theorem integral_sum_ulamHarrisGenFinset_gwTreeMeasure_real
    (μ : Measure ℕ) [HasFiniteOffspringMean μ] (h : ℕ) {φ : (Fin h → ℝ) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω h,
        φ (fun j ↦ (ancestorOffspringSeq ω h u j : ℝ)) ∂gwTreeMeasure μ =
      offspringMean μ ^ h *
        ∫ x, φ (fun j ↦ (x j : ℝ)) ∂Measure.pi fun _ : Fin h ↦ natSizeBias μ := by
  obtain ⟨C, hC⟩ := hbdd
  have hcast : Measurable (fun x : Fin h → ℕ ↦ fun j ↦ (x j : ℝ)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_from_top.comp (measurable_pi_apply j)
  exact integral_sum_ulamHarrisGenFinset_gwTreeMeasure μ h (hφ.comp hcast)
    ⟨C, fun x ↦ hC (fun j ↦ (x j : ℝ))⟩

/-- Real-vector Galton–Watson Many-to-One Theorem expressed against the product of the real-cast
pushforward `(natSizeBias μ).map (Nat.cast : ℕ → ℝ)`. -/
theorem integral_sum_ulamHarrisGenFinset_gwTreeMeasure_real_map
    (μ : Measure ℕ) [HasFiniteOffspringMean μ] (h : ℕ) {φ : (Fin h → ℝ) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω h,
        φ (fun j ↦ (ancestorOffspringSeq ω h u j : ℝ)) ∂gwTreeMeasure μ =
      offspringMean μ ^ h *
        ∫ x, φ x ∂Measure.pi fun _ : Fin h ↦ (natSizeBias μ).map (Nat.cast : ℕ → ℝ) := by
  rw [integral_pi_natSizeBias_map_natCast μ h hφ]
  exact integral_sum_ulamHarrisGenFinset_gwTreeMeasure_real μ h hφ hbdd

/-- Two-stage Galton–Watson Many-to-One Theorem at generation `h + 1` under
`ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ`: the zeroth coordinate of the spine follows
`natSizeBias μ₀` while the remaining `h` coordinates follow `natSizeBias μ`. -/
theorem integral_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure
    (μ₀ μ : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean μ] (h : ℕ)
    {φ : (Fin (h + 1) → ℕ) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω (h + 1), φ (ancestorOffspringSeq ω (h + 1) u)
        ∂gwTwoStageTreeMeasure μ₀ μ =
      offspringMean μ₀ * offspringMean μ ^ h *
        ∫ x, φ x ∂Measure.pi
          (fun j : Fin (h + 1) ↦ if j = 0 then natSizeBias μ₀ else natSizeBias μ) :=
  integral_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure_succ_of_gwTreeMeasure μ₀ μ h
    (fun hψ hb ↦ integral_sum_ulamHarrisGenFinset_gwTreeMeasure μ h hψ hb) hφ hbdd

end ManyToOne

/-! ### 4. Concrete non-trivial witnesses on `binaryOffspringMeasure` -/

section Witnesses

/-- Count size-biasing the subcritical law $\pi_{1/2, 1/4, 1/4}$ gives $\pi_{0, 1/3, 2/3}$. -/
theorem natSizeBias_binaryOffspringMeasure_subcritical :
    natSizeBias (binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4)) =
      binaryOffspringMeasure 0 (1 / 3) (2 / 3) := by
  rw [natSizeBias_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Count size-biasing the supercritical law $\pi_{1/4, 0, 3/4}$ gives $\delta_2$. -/
theorem natSizeBias_binaryOffspringMeasure_supercritical :
    natSizeBias (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) = Measure.dirac 2 := by
  rw [natSizeBias_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [binaryOffspringMeasure_def]

private lemma integral_pi_fin2_eq_two (ν : Fin 2 → Measure ℕ)
    [∀ j, IsZeroOrProbabilityMeasure (ν j)] :
    ∫ x : Fin 2 → ℕ, (if x 0 = 2 ∧ x 1 = 2 then (1 : ℝ) else 0) ∂Measure.pi ν =
      (ν 0).real {2} * (ν 1).real {2} := by
  have hφ_ind :
      (fun x : Fin 2 → ℕ ↦ if x 0 = 2 ∧ x 1 = 2 then (1 : ℝ) else 0) =
        Set.indicator ({fun _ : Fin 2 ↦ (2 : ℕ)} : Set (Fin 2 → ℕ)) (fun _ ↦ 1) := by
    ext x
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    have hx : x = (fun _ : Fin 2 ↦ 2) ↔ x 0 = 2 ∧ x 1 = 2 := by
      constructor
      · intro h; simp [h]
      · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> assumption
    simp [hx]
  rw [hφ_ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton _), smul_eq_mul, mul_one,
    Measure.real, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul, ← Measure.real,
    ← Measure.real]

/-- Subcritical Many-to-One witness on $\pi_{1/2, 1/4, 1/4}$ at depth $h = 2$:
$\int \sum_{u \in L_2(\omega)} \mathbf{1}_{\{\mathcal{A}_2(u) = (2, 2)\}}\,
\mathrm{dGW}(\pi_{1/2, 1/4, 1/4}) = (3/4)^2 \cdot (2/3)^2 = 1/4$. -/
theorem manyToOne_witness_subcritical :
    IsSubcriticalOffspring (binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4)) ∧
      offspringMean (natSizeBias (binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4))) = 5 / 3 ∧
      ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω 2,
          (if ancestorOffspringSeq ω 2 u 0 = 2 ∧ ancestorOffspringSeq ω 2 u 1 = 2
            then (1 : ℝ) else 0)
          ∂gwTreeMeasure (binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4)) = 1 / 4 := by
  let μ := binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4)
  have hsub : IsSubcriticalOffspring μ :=
    isSubcriticalOffspring_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hsb : natSizeBias μ = binaryOffspringMeasure 0 (1 / 3) (2 / 3) :=
    natSizeBias_binaryOffspringMeasure_subcritical
  have hsb_mean : offspringMean (natSizeBias μ) = 5 / 3 := by
    rw [hsb, offspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]
    norm_num
  let φ : (Fin 2 → ℕ) → ℝ := fun x ↦ if x 0 = 2 ∧ x 1 = 2 then 1 else 0
  have hmto := integral_sum_ulamHarrisGenFinset_gwTreeMeasure μ 2
    (Measurable.of_discrete : Measurable φ) ⟨1, fun x ↦ by dsimp [φ]; split_ifs <;> norm_num⟩
  refine ⟨hsub, hsb_mean, ?_⟩
  rw [hmto, integral_pi_fin2_eq_two (fun _ : Fin 2 ↦ natSizeBias μ), hsb,
    binaryOffspringMeasure_real_singleton le_rfl (by norm_num) (by norm_num),
    offspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Supercritical real-vector Many-to-One witness on $\pi_{1/4, 0, 3/4}$ at depth $h = 2$:
for $\varphi(x) = (x_0 + x_1)\mathbf{1}_{\{0 \le x_0 \le 2,\, 0 \le x_1 \le 2\}}$,
$\int \sum_{u \in L_2(\omega)} \varphi(\mathcal{A}_2(u))\,\mathrm{dGW}(\pi_{1/4, 0, 3/4}) =
(3/2)^2 \cdot 4 = 9$. -/
theorem manyToOne_witness_supercritical :
    IsSupercriticalOffspring (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) ∧
      let φ : (Fin 2 → ℝ) → ℝ :=
        fun x ↦ if 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 then x 0 + x 1 else 0
      ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω 2,
          φ (fun j ↦ (ancestorOffspringSeq ω 2 u j : ℝ))
          ∂gwTreeMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) = 9 := by
  let μ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  have hsup : IsSupercriticalOffspring μ :=
    isSupercriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
  let φ : (Fin 2 → ℝ) → ℝ :=
    fun x ↦ if 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 then x 0 + x 1 else 0
  have hφ_meas : Measurable φ := by
    have hset : MeasurableSet {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2} :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
          ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
            (measurableSet_le (measurable_pi_apply 1) measurable_const)))
    exact Measurable.ite hset ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const
  have hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C := by
    refine ⟨4, fun x ↦ ?_⟩
    dsimp [φ]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith [h.1, h.2.2.1])]
      linarith [h.2.1, h.2.2.2]
    · norm_num
  have hmto := integral_sum_ulamHarrisGenFinset_gwTreeMeasure_real μ 2 hφ_meas hφ_bdd
  have hpi_dirac : Measure.pi (fun _ : Fin 2 ↦ natSizeBias μ) =
      Measure.dirac (fun _ : Fin 2 ↦ (2 : ℕ)) := by
    rw [natSizeBias_binaryOffspringMeasure_supercritical]
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.pi_singleton, Measure.dirac_apply' _ (measurableSet_singleton x), Fin.prod_univ_two]
    by_cases hx : x = fun _ : Fin 2 ↦ (2 : ℕ)
    · subst hx; simp
    · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm hx))]
      have hne : x 0 ≠ 2 ∨ x 1 ≠ 2 := by
        by_contra h
        push Not at h
        exact hx (funext fun j ↦ by fin_cases j <;> simp [h])
      rcases hne with h | h <;>
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), h]
  refine ⟨hsup, ?_⟩
  change ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω 2,
      φ (fun j ↦ (ancestorOffspringSeq ω 2 u j : ℝ)) ∂gwTreeMeasure μ = 9
  rw [hmto, hpi_dirac, integral_dirac, offspringMean_binaryOffspringMeasure (by norm_num) le_rfl
    (by norm_num)]
  dsimp [φ]
  norm_num

/-- Two-stage Many-to-One witness combining root law $\pi_{1/2, 1/4, 1/4}$ and descendant law
$\pi_{1/4, 0, 3/4}$ at depth $h + 1 = 2$:
$\int \sum_{u \in L_2(\omega)} \mathbf{1}_{\{\mathcal{A}_2(u) = (2, 2)\}}\,
\mathrm{dGW}(\pi_{1/2, 1/4, 1/4}, \pi_{1/4, 0, 3/4}) = (3/4)(3/2)(2/3 \cdot 1) = 3/4$. -/
theorem manyToOne_witness_twoStage :
    ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω 2,
        (if ancestorOffspringSeq ω 2 u 0 = 2 ∧ ancestorOffspringSeq ω 2 u 1 = 2 then (1 : ℝ) else 0)
        ∂gwTwoStageTreeMeasure (binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4))
          (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) = 3 / 4 := by
  let μ₀ := binaryOffspringMeasure (1 / 2) (1 / 4) (1 / 4)
  let μ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  have hμ₀ := hasFiniteOffspringMean_binaryOffspringMeasure (p₀ := 1 / 2) (p₁ := 1 / 4)
    (p₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hμ := hasFiniteOffspringMean_binaryOffspringMeasure (p₀ := 1 / 4) (p₁ := 0) (p₂ := 3 / 4)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  let φ : (Fin 2 → ℕ) → ℝ := fun x ↦ if x 0 = 2 ∧ x 1 = 2 then 1 else 0
  have hmto := integral_sum_ulamHarrisGenFinset_gwTwoStageTreeMeasure μ₀ μ 1
    (Measurable.of_discrete : Measurable φ) ⟨1, fun x ↦ by dsimp [φ]; split_ifs <;> norm_num⟩
  have hinst : ∀ j : Fin 2,
      IsZeroOrProbabilityMeasure (if j = 0 then natSizeBias μ₀ else natSizeBias μ) :=
    fun j ↦ by split_ifs <;> infer_instance
  change ∫ ω, ∑ u ∈ ulamHarrisGenFinset ω 2, φ (ancestorOffspringSeq ω 2 u)
      ∂gwTwoStageTreeMeasure μ₀ μ = 3 / 4
  rw [hmto, integral_pi_fin2_eq_two
    (fun j : Fin 2 ↦ if j = 0 then natSizeBias μ₀ else natSizeBias μ)]
  simp only [↓reduceIte, one_ne_zero]
  rw [natSizeBias_binaryOffspringMeasure_subcritical,
    natSizeBias_binaryOffspringMeasure_supercritical,
    binaryOffspringMeasure_real_singleton le_rfl (by norm_num) (by norm_num),
    Measure.real, Measure.dirac_apply_of_mem (Set.mem_singleton (2 : ℕ)), ENNReal.toReal_one,
    offspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num),
    offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
  norm_num

end Witnesses

end ProbabilityTheory
