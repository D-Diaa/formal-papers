/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Asymptotic.StochasticLandau

/-!
# Outer Stochastic Order Calculus, Moment Criteria, and Exponential Tail Bounds

This module extends `PaperLib.Statistics.Asymptotic.OuterProbability` and
`PaperLib.Statistics.Asymptotic.StochasticLandau` with outer subtraction, domination,
moment, and exponential-tail criteria for outer and ordinary stochastic order
(`o_{ℙ^*}`, `O_{ℙ^*}`, `o_P`, `O_P`) along a filter `l : Filter ι` over possibly varying
measurable spaces `(Ω i, ℱ i, P i)`:

1. **Outer subtraction**: subtraction closure (`IsOuterLittleO.sub`, `IsOuterBigO.sub`)
   complementing the addition, negation, and finite-sum calculus in `StochasticLandau`.
2. **Domination and rate calculus**: a.e. scalar-multiple norm domination (`of_ae_le_mul`),
   max-rate addition (`add_max_rate`), and deterministic index-dependent scaling
   (`smul_deterministic`), building on pointwise norm domination (`of_norm_le`) and rate
   monotonicity (`mono_rate`) from `StochasticLandau`.
3. **Moment and exponential tail criteria**: Markov $L^1$ criteria, Chebyshev $L^2$ criterion, and
   sub-Gaussian exponential tail criteria, handling vanishing rates `a i = 0` via
   `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`.
4. **Concrete Gaussian witnesses**: `exists_outerStochasticOrder_witnesses` under
   `gaussianReal 0 1`.

All results in this module are proved under standard Lean axioms.

## Main results

* `ProbabilityTheory.IsOuterLittleO.sub`, `ProbabilityTheory.IsOuterBigO.sub`:
  subtraction closure for outer stochastic order.
* `ProbabilityTheory.IsStochasticBigO.of_ae_le_mul`,
  `ProbabilityTheory.IsStochasticLittleO.of_ae_le_mul`:
  almost-everywhere scalar-multiple norm domination.
* `ProbabilityTheory.IsOuterBigO.add_max_rate`,
  `ProbabilityTheory.IsStochasticBigO.add_max_rate`,
  `ProbabilityTheory.IsStochasticBigO.smul_deterministic`,
  `ProbabilityTheory.IsStochasticLittleO.smul_deterministic`:
  max-rate addition and deterministic index-dependent scalar multiplication.
* `ProbabilityTheory.isOuterBigO_of_integral_norm_le`,
  `ProbabilityTheory.isStochasticBigO_of_integral_norm_le`,
  `ProbabilityTheory.isStochasticLittleO_of_integral_norm_le`:
  Markov $L^1$ moment criteria for `O_{ℙ^*}`, `O_P`, and `o_P`.
* `ProbabilityTheory.isStochasticBigO_of_integral_norm_sq_le`:
  Chebyshev $L^2$ moment criterion for `O_P`.
* `ProbabilityTheory.isOuterBigO_of_exp_tail`,
  `ProbabilityTheory.isStochasticBigO_of_exp_tail`:
  sub-Gaussian / exponential tail criteria for `O_{ℙ^*}` and `O_P`.
* `ProbabilityTheory.exists_outerStochasticOrder_witnesses`:
  concrete standard normal witnesses separating the criteria.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer Series in Statistics, Springer-Verlag, New York, 1996,
  `doi:10.1007/978-1-4757-2545-2`, ISBN `0-387-94640-3`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`, ISBN `978-0-521-78450-4`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`, ISBN `978-0-19-953525-5`.

## Tags

stochastic order, outer probability, Markov inequality, Chebyshev inequality, sub-Gaussian tail
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

section LinearClosure

/-- Difference of two outer stochastic little-oh sequences at rate `a` is `o_{ℙ^*}(a)`. -/
theorem IsOuterLittleO.sub {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {R₁ R₂ : ∀ i, Ω i → E} {a : ι → ℝ} (h₁ : IsOuterLittleO l P R₁ a)
    (h₂ : IsOuterLittleO l P R₂ a) : IsOuterLittleO l P (fun i ω ↦ R₁ i ω - R₂ i ω) a := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Difference of two outer stochastic big-oh sequences at rate `a` is `O_{ℙ^*}(a)`. -/
theorem IsOuterBigO.sub {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {R₁ R₂ : ∀ i, Ω i → E} {a : ι → ℝ} (h₁ : IsOuterBigO l P R₁ a)
    (h₂ : IsOuterBigO l P R₂ a) : IsOuterBigO l P (fun i ω ↦ R₁ i ω - R₂ i ω) a := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end LinearClosure

section DominationAndRates

private lemma measure_lt_norm_le_of_ae_le_mul {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {μ : Measure Ω} {f : Ω → E₁}
    {g : Ω → E₂} {C t : ℝ} (hC : 0 < C) (h_ae : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C * ‖g ω‖) :
    μ {ω | C * t < ‖f ω‖} ≤ μ {ω | t < ‖g ω‖} := by
  refine measure_mono_ae ?_
  filter_upwards [h_ae] with ω hω hlt
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hω) hC.le

private lemma measure_lt_norm_eq_zero_of_ae_le_nonpos {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {μ : Measure Ω} {f : Ω → E₁}
    {g : Ω → E₂} {C t : ℝ} (hC : C ≤ 0) (ht : 0 ≤ t) (h_ae : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C * ‖g ω‖) :
    μ {ω | t < ‖f ω‖} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp h_ae)
  intro hle
  have hneg : C * ‖g ω‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg _)
  linarith [show t < ‖f ω‖ from hω]

/-- Almost-everywhere constant-multiple norm domination preserves `IsStochasticBigO`. -/
theorem IsStochasticBigO.of_ae_le_mul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [MeasurableSpace E₁] [SeminormedAddCommGroup E₂]
    [MeasurableSpace E₂] {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R₁ : ∀ i, Ω i → E₁}
    {R₂ : ∀ i, Ω i → E₂} {a : ι → ℝ} {C : ℝ} (h : IsStochasticBigO l P R₂ a)
    (hR₁ : ∀ i, Measurable (R₁ i))
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ‖R₁ i ω‖ ≤ C * ‖R₂ i ω‖) :
    IsStochasticBigO l P R₁ a := by
  refine ⟨hR₁, fun ε hε ↦ ?_⟩
  rcases le_or_gt C 0 with hC | hC
  · refine ⟨1, one_pos, hle.mono fun i hi ↦ ?_⟩
    rw [measure_lt_norm_eq_zero_of_ae_le_nonpos hC (mul_nonneg zero_le_one (abs_nonneg (a i))) hi]
    exact zero_le
  · obtain ⟨M, hM, hev⟩ := h.2 ε hε
    refine ⟨C * M, mul_pos hC hM, (hev.and hle).mono fun i ⟨hi, h_ae⟩ ↦ ?_⟩
    simpa only [mul_assoc] using (measure_lt_norm_le_of_ae_le_mul hC h_ae).trans hi

/-- Almost-everywhere constant-multiple norm domination preserves `IsStochasticLittleO`. -/
theorem IsStochasticLittleO.of_ae_le_mul {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [MeasurableSpace E₁] [SeminormedAddCommGroup E₂]
    [MeasurableSpace E₂] {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R₁ : ∀ i, Ω i → E₁}
    {R₂ : ∀ i, Ω i → E₂} {a : ι → ℝ} {C : ℝ} (h : IsStochasticLittleO l P R₂ a)
    (hR₁ : ∀ i, Measurable (R₁ i))
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ‖R₁ i ω‖ ≤ C * ‖R₂ i ω‖) :
    IsStochasticLittleO l P R₁ a := by
  refine ⟨hR₁, fun ε hε ↦ ?_⟩
  rcases le_or_gt C 0 with hC | hC
  · have hzero : ∀ᶠ i in l, P i {ω | ε * |a i| < ‖R₁ i ω‖} = 0 := hle.mono fun i hi ↦
      measure_lt_norm_eq_zero_of_ae_le_nonpos hC (mul_nonneg hε.le (abs_nonneg (a i))) hi
    exact tendsto_const_nhds.congr' (hzero.mono fun _ hi ↦ hi.symm)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.2 (ε / C) (div_pos hε hC)) (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    exact hle.mono fun i hi ↦ by
      simpa only [← mul_assoc, mul_div_cancel₀ _ hC.ne'] using
        measure_lt_norm_le_of_ae_le_mul hC (t := (ε / C) * |a i|) hi

/-- Sum of two outer stochastic big-oh sequences at rates `a₁` and `a₂` is
`O_{ℙ^*}(max |a₁| |a₂|)`. -/
theorem IsOuterBigO.add_max_rate {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {R₁ R₂ : ∀ i, Ω i → E} {a₁ a₂ : ι → ℝ}
    (h₁ : IsOuterBigO l P R₁ a₁) (h₂ : IsOuterBigO l P R₂ a₂) :
    IsOuterBigO l P (fun i ω ↦ R₁ i ω + R₂ i ω) (fun i ↦ max |a₁ i| |a₂ i|) :=
  (h₁.mono_rate <| Filter.Eventually.of_forall fun _ ↦ (le_max_left _ _).trans (le_abs_self _)).add
    (h₂.mono_rate <| Filter.Eventually.of_forall fun _ ↦ (le_max_right _ _).trans (le_abs_self _))

/-- Sum of two ordinary stochastic big-oh sequences at rates `a₁` and `a₂` is
`O_P(max |a₁| |a₂|)`. -/
theorem IsStochasticBigO.add_max_rate {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R₁ R₂ : ∀ i, Ω i → E} {a₁ a₂ : ι → ℝ}
    (h₁ : IsStochasticBigO l P R₁ a₁) (h₂ : IsStochasticBigO l P R₂ a₂) :
    IsStochasticBigO l P (fun i ω ↦ R₁ i ω + R₂ i ω) (fun i ↦ max |a₁ i| |a₂ i|) :=
  ⟨fun i ↦ (h₁.1 i).add (h₂.1 i), h₁.2.add_max_rate h₂.2⟩

private lemma set_smul_deterministic_subset {Ω E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (R : Ω → E) (u a M : ℝ) :
    {ω | M * |(|u| * |a|)| < ‖u • R ω‖} ⊆ {ω | M * |a| < ‖R ω‖} := by
  intro ω hω
  dsimp only [mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg u) (abs_nonneg a)), norm_smul, Real.norm_eq_abs] at hω
  exact lt_of_mul_lt_mul_left (show |u| * (M * |a|) < |u| * ‖R ω‖ by linarith) (abs_nonneg u)

/-- Deterministic index-dependent scalar multiplication of an ordinary stochastic big-oh sequence:
`u i • R i = O_P(|u i| * |a i|)` whenever `R i = O_P(a i)`. -/
theorem IsStochasticBigO.smul_deterministic {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableConstSMul ℝ E] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {R : ∀ i, Ω i → E} {a : ι → ℝ} (h : IsStochasticBigO l P R a) (u : ι → ℝ) :
    IsStochasticBigO l P (fun i ω ↦ u i • R i ω) (fun i ↦ |u i| * |a i|) := by
  refine ⟨fun i ↦ (h.1 i).const_smul (u i), fun ε hε ↦ ?_⟩
  obtain ⟨M, hM, hev⟩ := h.2 ε hε
  exact ⟨M, hM, hev.mono fun i hi ↦
    (measure_mono (set_smul_deterministic_subset (R i) (u i) (a i) M)).trans hi⟩

/-- Deterministic index-dependent scalar multiplication of an ordinary stochastic little-oh
sequence: `u i • R i = o_P(|u i| * |a i|)` whenever `R i = o_P(a i)`. -/
theorem IsStochasticLittleO.smul_deterministic {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableConstSMul ℝ E] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {R : ∀ i, Ω i → E} {a : ι → ℝ} (h : IsStochasticLittleO l P R a) (u : ι → ℝ) :
    IsStochasticLittleO l P (fun i ω ↦ u i • R i ω) (fun i ↦ |u i| * |a i|) :=
  ⟨fun i ↦ (h.1 i).const_smul (u i), fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 ε hε) (fun _ ↦ zero_le)
      fun i ↦ measure_mono (set_smul_deterministic_subset (R i) (u i) (a i) ε)⟩

end DominationAndRates

section MomentAndTailCriteria

private lemma integrable_norm_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun ω ↦ ‖f ω‖) μ := by
  refine ⟨hf.aestronglyMeasurable.norm, ?_⟩
  have heq : (fun ω ↦ ‖‖f ω‖‖ₑ) = fun ω ↦ ‖f ω‖ₑ := by
    ext ω
    simp only [Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]
  rw [hasFiniteIntegral_iff_eNorm, heq]
  exact hf.hasFiniteIntegral

private lemma measure_lt_mul_abs_le_of_integral_norm_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} {a M B : ℝ}
    (hf : Integrable f μ) (hM : 0 < M) (hle : ∫ ω, ‖f ω‖ ∂μ ≤ B * |a|) :
    μ {ω | M * |a| < ‖f ω‖} ≤ ENNReal.ofReal (B / M) := by
  have hfn : Integrable (fun ω ↦ ‖f ω‖) μ := integrable_norm_of_integrable hf
  by_cases ha : a = 0
  · subst ha
    have hint0 : ∫ ω, ‖f ω‖ ∂μ = 0 :=
      le_antisymm (by simpa only [abs_zero, mul_zero] using hle)
        (integral_nonneg fun ω ↦ norm_nonneg _)
    have hae0 : (fun ω ↦ ‖f ω‖) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hfn).mp hint0
    have hnull : μ {ω | M * |(0 : ℝ)| < ‖f ω‖} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae0)
      rw [mem_ofPred_eq, abs_zero, mul_zero] at hω
      rw [mem_ofPred_eq]
      exact hω.ne'
    rw [hnull]
    exact zero_le
  · have hapos : 0 < |a| := abs_pos.mpr ha
    have htpos : 0 < M * |a| := mul_pos hM hapos
    have hsub : {ω | M * |a| < ‖f ω‖} ⊆ {ω | ENNReal.ofReal (M * |a|) ≤ ‖f ω‖ₑ} :=
      fun ω hω ↦ by
        dsimp only [mem_ofPred_eq] at hω ⊢
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hω.le
    have hint_eq : ∫⁻ ω, ‖f ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ∂μ) := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.eNorm_of_nonneg (norm_nonneg _),
        ofReal_norm] using (ofReal_integral_norm_eq_lintegral_eNorm hfn).symm
    calc
      μ {ω | M * |a| < ‖f ω‖} ≤ μ {ω | ENNReal.ofReal (M * |a|) ≤ ‖f ω‖ₑ} := measure_mono hsub
      _ ≤ (∫⁻ ω, ‖f ω‖ₑ ∂μ) / ENNReal.ofReal (M * |a|) := meas_ge_le_lintegral_div
          hf.aestronglyMeasurable.eNorm (ENNReal.ofReal_pos.mpr htpos).ne' ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (∫ ω, ‖f ω‖ ∂μ) / ENNReal.ofReal (M * |a|) := by rw [hint_eq]
      _ ≤ ENNReal.ofReal (B * |a|) / ENNReal.ofReal (M * |a|) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hle) _
      _ = ENNReal.ofReal ((B * |a|) / (M * |a|)) := (ENNReal.ofReal_div_of_pos htpos).symm
      _ = ENNReal.ofReal (B / M) := by rw [mul_div_mul_right _ _ hapos.ne']

/-- Markov $L^1$ criterion for outer stochastic big-oh: if `C ≥ 0` and eventually
`Integrable (R i) (P i)` with `∫ ω, ‖R i ω‖ ∂(P i) ≤ C * |a i|`, then `R = O_{ℙ^*}(a)`. -/
theorem isOuterBigO_of_integral_norm_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᶠ i in l, Integrable (R i) (P i) ∧ ∫ ω, ‖R i ω‖ ∂(P i) ≤ C * |a i|) :
    IsOuterBigO l P R a := by
  intro ε hε
  let M : ℝ := (C + 1) / ε
  refine ⟨M, by positivity, h.mono fun i ⟨hInt, hle⟩ ↦
    (measure_lt_mul_abs_le_of_integral_norm_le hInt (by positivity) hle).trans
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr
        (by rw [mul_div_cancel₀ _ hε.ne']; linarith)))⟩

/-- Markov $L^1$ criterion for ordinary stochastic big-oh. -/
theorem isStochasticBigO_of_integral_norm_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ} {C : ℝ}
    (hR : ∀ i, Measurable (R i)) (hC : 0 ≤ C)
    (h : ∀ᶠ i in l, Integrable (R i) (P i) ∧ ∫ ω, ‖R i ω‖ ∂(P i) ≤ C * |a i|) :
    IsStochasticBigO l P R a :=
  ⟨hR, isOuterBigO_of_integral_norm_le hC h⟩

/-- Markov $L^1$ criterion for ordinary stochastic little-oh: if `b i → 0` and eventually
`Integrable (R i) (P i)` with `∫ ω, ‖R i ω‖ ∂(P i) ≤ b i * |a i|`, then `R = o_P(a)`. -/
theorem isStochasticLittleO_of_integral_norm_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a b : ι → ℝ}
    (hR : ∀ i, Measurable (R i)) (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ i in l, Integrable (R i) (P i) ∧ ∫ ω, ‖R i ω‖ ∂(P i) ≤ b i * |a i|) :
    IsStochasticLittleO l P R a := by
  refine ⟨hR, fun ε hε ↦ ?_⟩
  have htop : Tendsto (fun i ↦ ENNReal.ofReal (b i / ε)) l (𝓝 0) := by
    have hdiv : Tendsto (fun i ↦ b i / ε) l (𝓝 0) := by simpa using hb.div_const ε
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (h.mono fun i ⟨hInt, hle⟩ ↦ measure_lt_mul_abs_le_of_integral_norm_le hInt hε hle)

/-- Chebyshev $L^2$ criterion for ordinary stochastic big-oh: if `C ≥ 0` and eventually
`Integrable (fun ω ↦ ‖R i ω‖ ^ 2) (P i)` with `∫ ω, ‖R i ω‖ ^ 2 ∂(P i) ≤ C * (a i) ^ 2`, then
`R = O_P(a)`. -/
theorem isStochasticBigO_of_integral_norm_sq_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ} {C : ℝ}
    (hR : ∀ i, Measurable (R i)) (hC : 0 ≤ C)
    (h : ∀ᶠ i in l, Integrable (fun ω ↦ ‖R i ω‖ ^ 2) (P i) ∧
      ∫ ω, ‖R i ω‖ ^ 2 ∂(P i) ≤ C * (a i) ^ 2) :
    IsStochasticBigO l P R a := by
  refine ⟨hR, fun ε hε ↦ ?_⟩
  let M : ℝ := Real.sqrt ((C + 1) / ε)
  have hMsq : M ^ 2 = (C + 1) / ε := Real.sq_sqrt (by positivity)
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  refine ⟨M, hM, h.mono fun i ⟨hIntSq, hle⟩ ↦ ?_⟩
  have hle' : ∫ ω, ‖‖R i ω‖ ^ 2‖ ∂(P i) ≤ C * |(a i) ^ 2| := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg (a i))] using hle
  have hm := measure_lt_mul_abs_le_of_integral_norm_le hIntSq (sq_pos_of_pos hM) hle'
  have hsub : {ω | M * |a i| < ‖R i ω‖} ⊆ {ω | M ^ 2 * |(a i) ^ 2| < ‖‖R i ω‖ ^ 2‖} := by
    intro ω hω; dsimp only [mem_ofPred_eq] at hω ⊢
    rw [Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg (a i)), ← sq_abs (a i),
      ← mul_pow]
    nlinarith [mul_nonneg hM.le (abs_nonneg (a i)), norm_nonneg (R i ω)]
  have hbound : C / M ^ 2 ≤ ε := by
    rw [hMsq]
    exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_div_cancel₀ _ hε.ne']; linarith)
  exact ((measure_mono hsub).trans hm).trans (ENNReal.ofReal_le_ofReal hbound)

/-- Exponential / sub-Gaussian tail criterion for outer stochastic big-oh: if
`P i {ω | (C₁ + C₂ * √(log (1 / δ))) * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal (K * δ)` eventually
for every `δ ∈ (0, 1)`, then `R = O_{ℙ^*}(a)`. -/
theorem isOuterBigO_of_exp_tail {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] {l : Filter ι} {P : ∀ i, Measure (Ω i)}
    {R : ∀ i, Ω i → E} {a : ι → ℝ} {C₁ C₂ K : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 < K)
    (htail : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ i in l,
      P i {ω | (C₁ + C₂ * Real.sqrt (Real.log (1 / δ))) * |a i| < ‖R i ω‖} ≤
        ENNReal.ofReal (K * δ)) :
    IsOuterBigO l P R a := by
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / K)
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hK)
  have hδlt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hKδ : K * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (mul_div_cancel₀ ε hK.ne')
  let M₀ : ℝ := C₁ + C₂ * Real.sqrt (Real.log (1 / δ))
  have hM₀ : 0 ≤ M₀ := add_nonneg hC₁ (mul_nonneg hC₂ (Real.sqrt_nonneg _))
  refine ⟨M₀ + 1, by linarith, (htail δ hδpos hδlt).mono fun i hi ↦ ?_⟩
  have hsub : {ω | (M₀ + 1) * |a i| < ‖R i ω‖} ⊆ {ω | M₀ * |a i| < ‖R i ω‖} := fun ω hω ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (a i))) hω
  exact ((measure_mono hsub).trans hi).trans (ENNReal.ofReal_le_ofReal hKδ)

/-- Exponential / sub-Gaussian tail criterion for ordinary stochastic big-oh. -/
theorem isStochasticBigO_of_exp_tail {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {l : Filter ι}
    {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ} {C₁ C₂ K : ℝ}
    (hR : ∀ i, Measurable (R i)) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 < K)
    (htail : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ i in l,
      P i {ω | (C₁ + C₂ * Real.sqrt (Real.log (1 / δ))) * |a i| < ‖R i ω‖} ≤
        ENNReal.ofReal (K * δ)) :
    IsStochasticBigO l P R a :=
  ⟨hR, isOuterBigO_of_exp_tail hC₁ hC₂ hK htail⟩

end MomentAndTailCriteria

section Witnesses

private lemma gaussianReal_abs_tail_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ProbabilityTheory.gaussianReal 0 1
      {ω : ℝ | Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) < |ω|} ≤ ENNReal.ofReal (2 * δ) := by
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let u : ℝ := Real.sqrt (2 * Real.log (1 / δ))
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hmgf : ∀ t : ℝ, mgf id μ₀ t = Real.exp (t ^ 2 / 2) := fun t ↦ by
    simpa [μ₀] using
      congrArg (fun f ↦ f t) (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1))
  have hexp_val : Real.exp (-(u ^ 2) + u ^ 2 / 2) = δ := by
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) hlog_nonneg),
      show -(2 * Real.log (1 / δ)) + 2 * Real.log (1 / δ) / 2 = Real.log δ by
        rw [one_div, Real.log_inv]; ring,
      Real.exp_log hδ0]
  have hright : μ₀ {ω | u ≤ ω} ≤ ENNReal.ofReal δ := by
    rw [← MeasureTheory.ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := id) (μ := μ₀) u hu_nonneg
      (by simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u)
    rwa [hmgf u, ← Real.exp_add, show -u * u + u ^ 2 / 2 = -(u ^ 2) + u ^ 2 / 2 by ring,
      hexp_val] at hch
  have hleft : μ₀ {ω | ω ≤ -u} ≤ ENNReal.ofReal δ := by
    rw [← MeasureTheory.ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf (X := id) (μ := μ₀) (-u)
      (neg_nonpos.mpr hu_nonneg)
      (by simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-u))
    rwa [hmgf (-u), ← Real.exp_add,
      show -(-u) * (-u) + (-u) ^ 2 / 2 = -(u ^ 2) + u ^ 2 / 2 by ring, hexp_val] at hch
  have hsub : {ω : ℝ | u < |ω|} ⊆ {ω | u ≤ ω} ∪ {ω | ω ≤ -u} := fun ω hω ↦ by
    dsimp only [mem_ofPred_eq] at hω
    rcases le_or_gt 0 ω with h0 | h0
    · exact Or.inl (show u ≤ ω by rw [abs_of_nonneg h0] at hω; exact hω.le)
    · exact Or.inr (show ω ≤ -u by rw [abs_of_neg h0] at hω; linarith)
  rw [show Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) = u by
    simp [u, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hright hleft).trans_eq (by rw [← ENNReal.ofReal_add hδ0.le hδ0.le, two_mul]))

/-- Non-degenerate real-domain Gaussian witnesses exercising the first-moment, second-moment, and
exponential-tail stochastic order criteria under `gaussianReal 0 1`. -/
theorem exists_outerStochasticOrder_witnesses :
    let P : ℕ → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ n in atTop,
        P n {ω | (0 + Real.sqrt 2 * Real.sqrt (Real.log (1 / δ))) *
            |(Real.sqrt ((n : ℝ) + 1))⁻¹| <
          ‖ω / Real.sqrt ((n : ℝ) + 1)‖} ≤ ENNReal.ofReal (2 * δ)) ∧
      IsStochasticBigO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1)) (fun n ↦ ((n : ℝ) + 1)⁻¹) ∧
      IsStochasticLittleO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1))
        (fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) ∧
      IsStochasticBigO atTop P (fun n ω ↦ ω / Real.sqrt ((n : ℝ) + 1))
        (fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) ∧
      IsStochasticBigO atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) ∧
      ¬ IsOuterLittleO atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) := by
  intro P
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hIdInt : Integrable (fun ω : ℝ ↦ ω) μ₀ :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hIdSqInt : Integrable (fun ω : ℝ ↦ ‖ω‖ ^ 2) μ₀ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hdiv_int : ∀ c : ℝ, 0 < c →
      ∫ ω : ℝ, ‖ω / c‖ ∂μ₀ = c⁻¹ * ∫ ω : ℝ, ‖ω‖ ∂μ₀ := fun c hc ↦ by
    have hnorm : (fun ω : ℝ ↦ ‖ω / c‖) = fun ω ↦ c⁻¹ * ‖ω‖ := by
      ext ω; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hc, div_eq_inv_mul]
    rw [hnorm, integral_const_mul]
  -- Step 1: Exponential tail witness for `ω / √(n + 1)`
  have hTail : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n in atTop,
        P n {ω | (0 + Real.sqrt 2 * Real.sqrt (Real.log (1 / δ))) *
            |(Real.sqrt ((n : ℝ) + 1))⁻¹| <
          ‖ω / Real.sqrt ((n : ℝ) + 1)‖} ≤ ENNReal.ofReal (2 * δ) := fun δ hδ0 hδ1 ↦
    Filter.Eventually.of_forall fun n ↦ by
      have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hset : {ω : ℝ | (0 + Real.sqrt 2 * Real.sqrt (Real.log (1 / δ))) *
            |(Real.sqrt ((n : ℝ) + 1))⁻¹| < ‖ω / Real.sqrt ((n : ℝ) + 1)‖} =
          {ω : ℝ | Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) < |ω|} := by
        ext ω
        simp only [mem_ofPred_eq, zero_add, Real.norm_eq_abs, abs_div, abs_inv,
          abs_of_pos hspos, ← div_eq_mul_inv]
        exact div_lt_div_iff_of_pos_right hspos
      rw [hset]
      exact gaussianReal_abs_tail_le hδ0 hδ1
  -- Step 2: Markov `L¹` witnesses (`O_P((n + 1)⁻¹)` and `o_P((n + 1)^(-1/2))`)
  have hL1Big : IsStochasticBigO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1))
      (fun n ↦ ((n : ℝ) + 1)⁻¹) := by
    refine isStochasticBigO_of_integral_norm_le (C := ∫ ω : ℝ, ‖ω‖ ∂μ₀)
      (fun n ↦ measurable_id.div_const _) (integral_nonneg fun ω ↦ norm_nonneg ω)
      (Filter.Eventually.of_forall fun n ↦ ⟨hIdInt.div_const _, ?_⟩)
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hdiv_int _ hnpos, abs_of_pos (inv_pos.mpr hnpos), mul_comm]
  have hL1Lit : IsStochasticLittleO atTop P (fun n ω ↦ ω / ((n : ℝ) + 1))
      (fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) := by
    let C₁ : ℝ := ∫ ω : ℝ, ‖ω‖ ∂μ₀
    have hb : Tendsto (fun n : ℕ ↦ C₁ / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine isStochasticLittleO_of_integral_norm_le (fun n ↦ measurable_id.div_const _) hb
      (Filter.Eventually.of_forall fun n ↦ ⟨hIdInt.div_const _, ?_⟩)
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hdiv_int _ hnpos, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hnpos))]
    change ((n : ℝ) + 1)⁻¹ * C₁ ≤ (C₁ / Real.sqrt ((n : ℝ) + 1)) * (Real.sqrt ((n : ℝ) + 1))⁻¹
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hnpos.le, mul_comm]
  -- Step 3: Chebyshev `L²` witness (`O_P((n + 1)^(-1/2))`)
  have hL2Big : IsStochasticBigO atTop P (fun n ω ↦ ω / Real.sqrt ((n : ℝ) + 1))
      (fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) := by
    have hvar : ∫ ω : ℝ, ‖ω‖ ^ 2 ∂μ₀ = 1 := by
      rw [show (fun ω : ℝ ↦ ‖ω‖ ^ 2) = fun ω ↦ id ω ^ 2 by ext ω; simp [Real.norm_eq_abs, sq_abs],
        ← ProbabilityTheory.variance_of_integral_eq_zero measurable_id.aemeasurable
          (ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := 1))]
      simp
    refine isStochasticBigO_of_integral_norm_sq_le (C := 1)
      (fun n ↦ measurable_id.div_const _) zero_le_one (Filter.Eventually.of_forall fun n ↦ ?_)
    have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hfn : (fun ω : ℝ ↦ ‖ω / Real.sqrt ((n : ℝ) + 1)‖ ^ 2) =
        fun ω ↦ ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 * ‖ω‖ ^ 2 := by
      ext ω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hspos, div_eq_inv_mul, mul_pow]
    refine ⟨by rw [hfn]; exact hIdSqInt.const_mul _, ?_⟩
    rw [hfn, integral_const_mul, hvar, mul_one, one_mul]
  -- Step 4: Separation of `O_P(1)` from `o_{ℙ^*}(1)` for unscaled `ω`
  have hExpBig : IsStochasticBigO atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) :=
    isStochasticBigO_of_exp_tail (C₁ := 0) (C₂ := Real.sqrt 2) (K := 2)
      (fun _ ↦ measurable_id) le_rfl (Real.sqrt_nonneg 2) (by norm_num) fun δ hδ0 hδ1 ↦
        Filter.Eventually.of_forall fun _ ↦ by
          simpa only [zero_add, abs_one, mul_one, Real.norm_eq_abs] using
            gaussianReal_abs_tail_le hδ0 hδ1
  have hNotLit : ¬ IsOuterLittleO atTop P (fun _ ω ↦ ω) (fun _ ↦ 1) := fun h ↦ by
    have hzero : μ₀ {ω : ℝ | (1 : ℝ) < |ω|} = 0 := by
      simpa [P, μ₀, Real.norm_eq_abs] using h 1 one_pos
    have hae : ∀ᵐ ω ∂μ₀, |ω| ≤ 1 := by
      rw [ae_iff]
      simpa only [not_le] using hzero
    have hle_exp : ∀ᵐ ω ∂μ₀, Real.exp (3 * ω) ≤ Real.exp 3 := by
      filter_upwards [hae] with ω hω
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).2])
    have hint_le := integral_mono_ae (ProbabilityTheory.integrable_exp_mul_gaussianReal 3)
      (integrable_const _) hle_exp
    have hmgf3 : ∫ ω, Real.exp (3 * ω) ∂μ₀ = Real.exp ((3 : ℝ) ^ 2 / 2) := by
      simpa [μ₀, mgf] using
        congrArg (fun f ↦ f 3) (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1))
    rw [hmgf3, show ∫ _ : ℝ, Real.exp 3 ∂μ₀ = Real.exp 3 by simp [μ₀], Real.exp_le_exp] at hint_le
    norm_num at hint_le
  exact ⟨hTail, hL1Big, hL1Lit, hL2Big, hExpBig, hNotLit⟩

end Witnesses

end ProbabilityTheory
