module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Setwise Fatou–Borel–Cantelli Calculus, Reverse Markov, and Paley–Zygmund Lower Tail Bounds

This module develops monotone continuity of measure along head intersections and tail unions,
forward and reverse setwise Fatou–Borel–Cantelli inequalities in $[0, \infty]$ and $\mathbb{R}$,
Arzelà–Young recurrence lower bounds, the reverse Markov inequality for upper-bounded integrable
random variables, the measure-theoretic Paley–Zygmund second-moment lower tail inequality, and the
shifted interval integral pairing inequality:

- Unconditional monotone continuity along increasing head intersections $\bigcap_{i \ge m} A_i$ and
  the forward setwise Fatou inequality $\mu(\liminf A_m) \le \liminf \mu(A_m)$ on arbitrary measure
  spaces, together with real-measure boundedness, coboundedness, head-intersection continuity, and
  $\mu_{\mathbb{R}}(\liminf A_m) \le \liminf \mu_{\mathbb{R}}(A_m)$ on finite measure spaces.
- Continuity along decreasing $\mu$-null-measurable tail unions $\bigcup_{i \ge m} A_i$ and the
  reverse setwise Fatou–Borel–Cantelli inequality $\limsup \mu(A_m) \le \mu(\limsup A_m)$ under an
  explicit finite-tail-measure guard $\exists m_0, \mu(\bigcup_{i \ge m_0} A_i) \ne \infty$,
  finite-measure specializations in $[0, \infty]$ and $\mathbb{R}$, Arzelà–Young frequent lower
  bounds, and the Lebesgue unit-interval translation counterexample $[m, m + 1]$ witnessing the
  necessity of finite tail measure.
- Finite-measure and probability-space expectation decomposition bounds and reverse Markov lower
  tail inequalities for integrable random variables $H \le B$ almost everywhere (or pointwise),
  together with two-point Bernoulli sharpness on `Bool`.
- Measure-theoretic Paley–Zygmund threshold product inequalities on finite measure spaces,
  fractional-mean product and positivity-guarded ratio inequalities on probability spaces, and
  two-point Bernoulli sharpness at $\theta = 0$ on `Bool`.
- The shifted interval integral pairing inequality
  $\delta (b - a - \varepsilon) \le 2 \int_a^b f(p)\,\mathrm{d}p$ for nonnegative
  interval-integrable profiles on $[a, b]$, together with constant-profile equality at
  $\varepsilon = 0$.

## Main declarations

- `MeasureTheory.tendsto_measure_iInter_atTop_liminf`,
  `MeasureTheory.measure_liminf_le`,
  `ProbabilityTheory.tendsto_measureReal_iInter_atTop_liminf`,
  `ProbabilityTheory.measureReal_liminf_le_liminf_measureReal`: forward head-intersection
  continuity and setwise Fatou inequalities in $[0, \infty]$ and $\mathbb{R}$.
- `MeasureTheory.tendsto_measure_iUnion_atTop_limsup_of_exists_ne_top`,
  `MeasureTheory.limsup_measure_le_of_exists_ne_top`,
  `MeasureTheory.tendsto_measure_iUnion_atTop_limsup`,
  `MeasureTheory.limsup_measure_le`,
  `ProbabilityTheory.tendsto_measureReal_iUnion_atTop_limsup`,
  `ProbabilityTheory.limsup_measureReal_le_measureReal_limsup`,
  `MeasureTheory.le_measure_limsup_of_frequently_le`,
  `ProbabilityTheory.le_measureReal_limsup_of_frequently_le`,
  `MeasureTheory.limsup_volume_Icc_nat_gt_volume_limsup`: decreasing tail-union continuity, reverse
  Fatou–Borel–Cantelli and Arzelà–Young bounds, and infinite-measure sharpness on $\mathbb{R}$.
- `ProbabilityTheory.integral_le_mul_measureReal_univ_add_sub_mul_measureReal_ge`,
  `ProbabilityTheory.integral_le_mul_measureReal_univ_add_sub_mul_measureReal_gt`,
  `ProbabilityTheory.integral_le_add_sub_mul_measureReal_ae`,
  `ProbabilityTheory.integral_le_add_sub_mul_measureReal_gt_ae`,
  `ProbabilityTheory.sub_div_sub_le_measureReal_gt_ae`,
  `ProbabilityTheory.sub_div_sub_le_measureReal_ge_ae`,
  `ProbabilityTheory.integral_le_add_sub_mul_measureReal`,
  `ProbabilityTheory.sub_div_sub_le_measureReal_ge`: reverse Markov inequalities and expectation
  decomposition bounds.
- `ProbabilityTheory.sq_max_sub_mul_measureReal_univ_le_measureReal_gt_mul_integral_sq`,
  `ProbabilityTheory.sq_max_sub_mul_measureReal_univ_le_measureReal_ge_mul_integral_sq`,
  `ProbabilityTheory.sq_one_sub_mul_integral_le_measureReal_gt_mul_integral_sq`,
  `ProbabilityTheory.sq_one_sub_mul_integral_le_measureReal_ge_mul_integral_sq`,
  `ProbabilityTheory.paley_zygmund_gt_of_integral_sq_pos`,
  `ProbabilityTheory.paley_zygmund_ge_of_integral_sq_pos`,
  `ProbabilityTheory.paley_zygmund_gt_of_integral_pos`,
  `ProbabilityTheory.paley_zygmund_ge_of_integral_pos`: measure-theoretic Paley–Zygmund lower tail
  bounds.
- `Real.mul_sub_le_two_mul_integral_of_le_add_shift`,
  `Real.mul_sub_eq_two_mul_integral_const`: shifted interval integral pairing inequality and
  zero-shift constant sharpness.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

section SetwiseFatouBorelCantelli

namespace MeasureTheory

section ArbitraryMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Monotone continuity of outer measure along increasing head intersections
`⋂ i ≥ m, A i` toward `liminf A atTop`, requiring neither measurability of `A m` nor finiteness of
`μ`. -/
theorem tendsto_measure_iInter_atTop_liminf {μ : Measure Ω} (A : ℕ → Set Ω) :
    Tendsto (fun m ↦ μ (⋂ i ≥ m, A i)) atTop (𝓝 (μ (liminf A atTop))) := by
  have hmono : Monotone (fun m : ℕ ↦ ⋂ i ≥ m, A i) := fun m n hmn ω hω ↦
    mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hω i (hmn.trans hi)
  have hlim : liminf A atTop = ⋃ m, ⋂ i ≥ m, A i := by
    rw [liminf_eq_iSup_iInf_of_nat]
    rfl
  rw [hlim]
  exact tendsto_measure_iUnion_atTop hmono

/-- Forward setwise Fatou inequality in `[0, ∞]`: for any measure `μ` and any sequence of subsets
`A : ℕ → Set Ω`, `μ (liminf A atTop) ≤ liminf (fun m ↦ μ (A m)) atTop`. -/
theorem measure_liminf_le {μ : Measure Ω} (A : ℕ → Set Ω) :
    μ (liminf A atTop) ≤ liminf (fun m ↦ μ (A m)) atTop := by
  rw [← (tendsto_measure_iInter_atTop_liminf (μ := μ) A).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun m ↦
    measure_mono fun ω hω ↦ mem_iInter₂.mp hω m le_rfl)

/-- Continuity of measure along decreasing `μ`-null-measurable tail unions `⋃ i ≥ m, A i` toward
`limsup A atTop` whenever at least one tail union has finite measure. -/
theorem tendsto_measure_iUnion_atTop_limsup_of_exists_ne_top {μ : Measure Ω} {A : ℕ → Set Ω}
    (hA : ∀ m, NullMeasurableSet (A m) μ) (hfin : ∃ m₀, μ (⋃ i ≥ m₀, A i) ≠ ∞) :
    Tendsto (fun m ↦ μ (⋃ i ≥ m, A i)) atTop (𝓝 (μ (limsup A atTop))) := by
  have hmeas : ∀ m : ℕ, NullMeasurableSet (⋃ i ≥ m, A i) μ := fun m ↦
    NullMeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hA i
  have hanti : Antitone (fun m : ℕ ↦ ⋃ i ≥ m, A i) := fun m n hmn ω hω ↦ by
    rcases mem_iUnion₂.mp hω with ⟨i, hi, hωi⟩
    exact mem_iUnion₂.mpr ⟨i, hmn.trans hi, hωi⟩
  have hlim : limsup A atTop = ⋂ m, ⋃ i ≥ m, A i := by
    rw [limsup_eq_iInf_iSup_of_nat]
    rfl
  rw [hlim]
  exact tendsto_measure_iInter_atTop hmeas hanti hfin

/-- Reverse setwise Fatou–Borel–Cantelli inequality in `[0, ∞]` under finite tail measure: if every
`A m` is `μ`-null-measurable and `μ (⋃ i ≥ m₀, A i) ≠ ∞` for some `m₀`, then
`limsup (fun m ↦ μ (A m)) atTop ≤ μ (limsup A atTop)`. -/
theorem limsup_measure_le_of_exists_ne_top {μ : Measure Ω} {A : ℕ → Set Ω}
    (hA : ∀ m, NullMeasurableSet (A m) μ) (hfin : ∃ m₀, μ (⋃ i ≥ m₀, A i) ≠ ∞) :
    limsup (fun m ↦ μ (A m)) atTop ≤ μ (limsup A atTop) := by
  rw [← (tendsto_measure_iUnion_atTop_limsup_of_exists_ne_top hA hfin).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun m ↦
    measure_mono fun ω hω ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hω⟩)

/-- Continuity of a finite measure along decreasing `μ`-null-measurable tail unions `⋃ i ≥ m, A i`
toward `limsup A atTop`. -/
theorem tendsto_measure_iUnion_atTop_limsup {μ : Measure Ω} [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ m, NullMeasurableSet (A m) μ) :
    Tendsto (fun m ↦ μ (⋃ i ≥ m, A i)) atTop (𝓝 (μ (limsup A atTop))) :=
  tendsto_measure_iUnion_atTop_limsup_of_exists_ne_top hA ⟨0, measure_ne_top μ _⟩

/-- Reverse Fatou–Borel–Cantelli inequality in `[0, ∞]` on a finite measure space: for any sequence
of `μ`-null-measurable sets `A : ℕ → Set Ω`,
`limsup (fun m ↦ μ (A m)) atTop ≤ μ (limsup A atTop)`. -/
theorem limsup_measure_le {μ : Measure Ω} [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ m, NullMeasurableSet (A m) μ) :
    limsup (fun m ↦ μ (A m)) atTop ≤ μ (limsup A atTop) :=
  limsup_measure_le_of_exists_ne_top hA ⟨0, measure_ne_top μ _⟩

/-- Arzelà–Young recurrence lower bound in `[0, ∞]` on a finite measure space: if every `A m` is
`μ`-null-measurable and `c ≤ μ (A m)` for infinitely many `m`, then `c ≤ μ (limsup A atTop)`. -/
theorem le_measure_limsup_of_frequently_le {μ : Measure Ω} [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ m, NullMeasurableSet (A m) μ) {c : ℝ≥0∞} (hc : ∃ᶠ m in atTop, c ≤ μ (A m)) :
    c ≤ μ (limsup A atTop) :=
  (le_limsup_of_frequently_le hc).trans (limsup_measure_le hA)

end ArbitraryMeasure

/-- Necessity of the finite-tail-measure hypothesis in the reverse Fatou–Borel–Cantelli inequality:
on `ℝ` equipped with Lebesgue `volume`, the measurable unit intervals
`A m = Set.Icc (m : ℝ) (m + 1)` satisfy `limsup (fun m ↦ volume (A m)) atTop = 1` whereas
`volume (limsup A atTop) = 0`. -/
theorem limsup_volume_Icc_nat_gt_volume_limsup :
    let A : ℕ → Set ℝ := fun m ↦ Icc (m : ℝ) (m + 1)
    (∀ m, MeasurableSet (A m)) ∧
      limsup (fun m ↦ volume (A m)) atTop = 1 ∧
      volume (limsup A atTop) = 0 := by
  dsimp only
  refine ⟨fun _ ↦ measurableSet_Icc, ?_, ?_⟩
  · have hvol : ∀ m : ℕ, volume (Icc (m : ℝ) (m + 1)) = 1 := fun m ↦ by
      rw [Real.volume_Icc]
      norm_num
    simp only [hvol, limsup_const]
  · have hempty : limsup (fun m : ℕ ↦ Icc (m : ℝ) (m + 1)) atTop = ∅ := by
      ext x
      simp only [mem_limsup_iff_frequently_mem, mem_empty_iff_false, iff_false, not_frequently,
        mem_Icc, not_and_or, not_le]
      rcases exists_nat_gt x with ⟨N, hN⟩
      exact eventually_atTop.mpr ⟨N, fun m hm ↦ Or.inl (hN.trans_le (Nat.cast_le.mpr hm))⟩
    rw [hempty, measure_empty]

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space, any real-measure sequence `fun m ↦ μ.real (A m)` is bounded above
along `atTop` by `μ.real Set.univ`. -/
theorem isBoundedUnder_le_measureReal {μ : Measure Ω} [IsFiniteMeasure μ] (A : ℕ → Set Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun m ↦ μ.real (A m)) :=
  isBoundedUnder_of ⟨μ.real univ, fun _ ↦ measureReal_mono (subset_univ _) (measure_ne_top μ _)⟩

/-- For any measure `μ`, the real-measure sequence `fun m ↦ μ.real (A m)` is bounded below along
`atTop` by `0`. -/
theorem isBoundedUnder_ge_measureReal {μ : Measure Ω} (A : ℕ → Set Ω) :
    IsBoundedUnder (· ≥ ·) atTop (fun m ↦ μ.real (A m)) :=
  isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩

/-- For any measure `μ`, the real-measure sequence `fun m ↦ μ.real (A m)` is cobounded under
`(· ≤ ·)` along `atTop` (guarding `limsup` in `ℝ`). -/
theorem isCoboundedUnder_le_measureReal {μ : Measure Ω} (A : ℕ → Set Ω) :
    IsCoboundedUnder (· ≤ ·) atTop (fun m ↦ μ.real (A m)) :=
  (isBoundedUnder_ge_measureReal (μ := μ) A).isCobounded_le

/-- On a finite measure space, any real-measure sequence `fun m ↦ μ.real (A m)` is cobounded under
`(· ≥ ·)` along `atTop` (guarding `liminf` in `ℝ`). -/
theorem isCoboundedUnder_ge_measureReal {μ : Measure Ω} [IsFiniteMeasure μ] (A : ℕ → Set Ω) :
    IsCoboundedUnder (· ≥ ·) atTop (fun m ↦ μ.real (A m)) :=
  (isBoundedUnder_le_measureReal (μ := μ) A).isCobounded_ge

/-- Monotone continuity of `μ.real` along increasing head intersections `⋂ i ≥ m, A i` toward
`μ.real (liminf A atTop)` on a finite measure space, without measurability hypotheses on `A`. -/
theorem tendsto_measureReal_iInter_atTop_liminf {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ℕ → Set Ω) :
    Tendsto (fun m ↦ μ.real (⋂ i ≥ m, A i)) atTop (𝓝 (μ.real (liminf A atTop))) := by
  simp only [Measure.real]
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
    (tendsto_measure_iInter_atTop_liminf A)

/-- Forward setwise Fatou inequality in `ℝ` on a finite measure space: for any sequence of subsets
`A : ℕ → Set Ω`, `μ.real (liminf A atTop) ≤ liminf (fun m ↦ μ.real (A m)) atTop`. -/
theorem measureReal_liminf_le_liminf_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ℕ → Set Ω) :
    μ.real (liminf A atTop) ≤ liminf (fun m ↦ μ.real (A m)) atTop := by
  rw [← (tendsto_measureReal_iInter_atTop_liminf (μ := μ) A).liminf_eq]
  exact liminf_le_liminf
    (Eventually.of_forall fun m ↦
      measureReal_mono (fun ω hω ↦ mem_iInter₂.mp hω m le_rfl) (measure_ne_top μ _))
    (isBoundedUnder_ge_measureReal _)
    (isCoboundedUnder_ge_measureReal A)

/-- Continuity of `μ.real` along decreasing `μ`-null-measurable tail unions `⋃ i ≥ m, A i` toward
`μ.real (limsup A atTop)` on a finite measure space. -/
theorem tendsto_measureReal_iUnion_atTop_limsup {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ m, NullMeasurableSet (A m) μ) :
    Tendsto (fun m ↦ μ.real (⋃ i ≥ m, A i)) atTop (𝓝 (μ.real (limsup A atTop))) := by
  simp only [Measure.real]
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
    (tendsto_measure_iUnion_atTop_limsup hA)

/-- Reverse Fatou–Borel–Cantelli inequality in `ℝ` on a finite measure space: for any sequence of
`μ`-null-measurable sets `A : ℕ → Set Ω`,
`limsup (fun m ↦ μ.real (A m)) atTop ≤ μ.real (limsup A atTop)`. -/
theorem limsup_measureReal_le_measureReal_limsup {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ m, NullMeasurableSet (A m) μ) :
    limsup (fun m ↦ μ.real (A m)) atTop ≤ μ.real (limsup A atTop) := by
  rw [← (tendsto_measureReal_iUnion_atTop_limsup hA).limsup_eq]
  exact limsup_le_limsup
    (Eventually.of_forall fun m ↦
      measureReal_mono (fun ω hω ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hω⟩) (measure_ne_top μ _))
    (isCoboundedUnder_le_measureReal _)
    (isBoundedUnder_le_measureReal _)

/-- Arzelà–Young recurrence lower bound in `ℝ` on a finite measure space: if every `A m` is
`μ`-null-measurable and `c ≤ μ.real (A m)` for infinitely many `m`, then
`c ≤ μ.real (limsup A atTop)`. -/
theorem le_measureReal_limsup_of_frequently_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ m, NullMeasurableSet (A m) μ) {c : ℝ}
    (hc : ∃ᶠ m in atTop, c ≤ μ.real (A m)) :
    c ≤ μ.real (limsup A atTop) :=
  (le_limsup_of_frequently_le hc (isBoundedUnder_le_measureReal A)).trans
    (limsup_measureReal_le_measureReal_limsup hA)

end ProbabilityTheory

end SetwiseFatouBorelCantelli

section ReverseMarkovAndPaleyZygmund

namespace ProbabilityTheory

section GeneralOmega

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_le_mul_measureReal_univ_add_sub_mul_measureReal_of_compl_le
    {μ : Measure Ω} [IsFiniteMeasure μ] {H : Ω → ℝ} {a B : ℝ} {A : Set Ω}
    (hA : NullMeasurableSet A μ) (hH : Integrable H μ) (hB : ∀ᵐ ω ∂μ, H ω ≤ B)
    (hcompl : ∀ ω ∈ Aᶜ, H ω ≤ a) :
    (∫ ω, H ω ∂μ) ≤ a * μ.real univ + (B - a) * μ.real A := by
  have hsplit : (∫ ω, H ω ∂μ) = (∫ ω in A, H ω ∂μ) + (∫ ω in Aᶜ, H ω ∂μ) :=
    (integral_add_compl₀ hA hH).symm
  have h1 : (∫ ω in Aᶜ, H ω ∂μ) ≤ a * (μ.real univ - μ.real A) := by
    have hle : (∫ ω in Aᶜ, H ω ∂μ) ≤ ∫ _ω in Aᶜ, a ∂μ :=
      setIntegral_mono_on₀ hH.integrableOn (integrableOn_const (by simp)) hA.compl hcompl
    rw [setIntegral_const, smul_eq_mul, measureReal_compl₀ hA, mul_comm] at hle
    exact hle
  have h2 : (∫ ω in A, H ω ∂μ) ≤ B * μ.real A := by
    have hle : (∫ ω in A, H ω ∂μ) ≤ ∫ _ω in A, B ∂μ :=
      setIntegral_mono_ae_restrict hH.integrableOn (integrableOn_const (by simp))
        (ae_restrict_of_ae hB)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  linarith

/-- Finite-measure expectation decomposition bound across the weak superlevel set
`{ω | a ≤ H ω}`: if `H` is `μ`-integrable and `H ≤ B` `μ`-almost everywhere, then
`(∫ ω, H ω ∂μ) ≤ a * μ.real Set.univ + (B - a) * μ.real {ω | a ≤ H ω}`. -/
theorem integral_le_mul_measureReal_univ_add_sub_mul_measureReal_ge {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → ℝ} {a B : ℝ} (hA : NullMeasurableSet {ω | a ≤ H ω} μ)
    (hH : Integrable H μ) (hB : ∀ᵐ ω ∂μ, H ω ≤ B) :
    (∫ ω, H ω ∂μ) ≤ a * μ.real univ + (B - a) * μ.real {ω | a ≤ H ω} :=
  integral_le_mul_measureReal_univ_add_sub_mul_measureReal_of_compl_le hA hH hB
    fun _ (hω : ¬ a ≤ H _) ↦ le_of_lt (lt_of_not_ge hω)

/-- Finite-measure expectation decomposition bound across the strict superlevel set
`{ω | a < H ω}`: if `H` is `μ`-integrable and `H ≤ B` `μ`-almost everywhere, then
`(∫ ω, H ω ∂μ) ≤ a * μ.real Set.univ + (B - a) * μ.real {ω | a < H ω}`. -/
theorem integral_le_mul_measureReal_univ_add_sub_mul_measureReal_gt {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → ℝ} {a B : ℝ} (hA : NullMeasurableSet {ω | a < H ω} μ)
    (hH : Integrable H μ) (hB : ∀ᵐ ω ∂μ, H ω ≤ B) :
    (∫ ω, H ω ∂μ) ≤ a * μ.real univ + (B - a) * μ.real {ω | a < H ω} :=
  integral_le_mul_measureReal_univ_add_sub_mul_measureReal_of_compl_le hA hH hB
    fun _ (hω : ¬ a < H _) ↦ not_lt.mp hω

/-- Probability-space expectation upper bound across `{ω | a ≤ H ω}` under an almost-everywhere
upper bound `H ≤ᵐ[μ] B` and `μ`-null-measurability of `{ω | a ≤ H ω}`. -/
theorem integral_le_add_sub_mul_measureReal_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {a B : ℝ} (hA : NullMeasurableSet {ω | a ≤ H ω} μ) (hH : Integrable H μ)
    (hB : ∀ᵐ ω ∂μ, H ω ≤ B) :
    (∫ ω, H ω ∂μ) ≤ a + (B - a) * μ.real {ω | a ≤ H ω} := by
  simpa [probReal_univ] using
    integral_le_mul_measureReal_univ_add_sub_mul_measureReal_ge hA hH hB

/-- Probability-space expectation upper bound across `{ω | a < H ω}` under an almost-everywhere
upper bound `H ≤ᵐ[μ] B` and `μ`-null-measurability of `{ω | a < H ω}`. -/
theorem integral_le_add_sub_mul_measureReal_gt_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {a B : ℝ} (hA : NullMeasurableSet {ω | a < H ω} μ) (hH : Integrable H μ)
    (hB : ∀ᵐ ω ∂μ, H ω ≤ B) :
    (∫ ω, H ω ∂μ) ≤ a + (B - a) * μ.real {ω | a < H ω} := by
  simpa [probReal_univ] using
    integral_le_mul_measureReal_univ_add_sub_mul_measureReal_gt hA hH hB

/-- Reverse Markov inequality on the strict superlevel set `{ω | a < H ω}` for an integrable random
variable `H ≤ᵐ[μ] B` on a probability space (`a < B`). -/
theorem sub_div_sub_le_measureReal_gt_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {a B : ℝ} (hab : a < B) (hA : NullMeasurableSet {ω | a < H ω} μ)
    (hH : Integrable H μ) (hB : ∀ᵐ ω ∂μ, H ω ≤ B) :
    ((∫ ω, H ω ∂μ) - a) / (B - a) ≤ μ.real {ω | a < H ω} := by
  rw [div_le_iff₀ (sub_pos.mpr hab)]
  linarith [integral_le_add_sub_mul_measureReal_gt_ae hA hH hB]

/-- Reverse Markov inequality on the weak superlevel set `{ω | a ≤ H ω}` for an integrable random
variable `H ≤ᵐ[μ] B` on a probability space (`a < B`). -/
theorem sub_div_sub_le_measureReal_ge_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {a B : ℝ} (hab : a < B) (hA : NullMeasurableSet {ω | a ≤ H ω} μ)
    (hH : Integrable H μ) (hB : ∀ᵐ ω ∂μ, H ω ≤ B) :
    ((∫ ω, H ω ∂μ) - a) / (B - a) ≤ μ.real {ω | a ≤ H ω} := by
  rw [div_le_iff₀ (sub_pos.mpr hab)]
  linarith [integral_le_add_sub_mul_measureReal_ae hA hH hB]

/-- Combined expectation upper bound on a probability space for a `μ`-integrable random variable
satisfying `H ω ≤ B` everywhere and measurable superlevel set `{ω | a ≤ H ω}`. -/
theorem integral_le_add_sub_mul_measureReal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {a B : ℝ} (hA : MeasurableSet {ω | a ≤ H ω}) (hH : Integrable H μ)
    (hB : ∀ ω, H ω ≤ B) :
    (∫ ω, H ω ∂μ) ≤ a + (B - a) * μ.real {ω | a ≤ H ω} :=
  integral_le_add_sub_mul_measureReal_ae hA.nullMeasurableSet hH (Eventually.of_forall hB)

/-- Reverse Markov inequality on a probability space: if `H : Ω → ℝ` is `μ`-integrable with
`H ω ≤ B` for all `ω` and `a < B`, then
`((∫ ω, H ω ∂μ) - a) / (B - a) ≤ μ.real {ω | a ≤ H ω}`. -/
theorem sub_div_sub_le_measureReal_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → ℝ} {a B : ℝ} (hab : a < B) (hA : MeasurableSet {ω | a ≤ H ω}) (hH : Integrable H μ)
    (hB : ∀ ω, H ω ≤ B) :
    ((∫ ω, H ω ∂μ) - a) / (B - a) ≤ μ.real {ω | a ≤ H ω} :=
  sub_div_sub_le_measureReal_ge_ae hab hA.nullMeasurableSet hH (Eventually.of_forall hB)

/-- Measure-theoretic Paley–Zygmund general threshold product inequality on a finite measure space:
for `0 ≤ᵐ[μ] Z` with `Z` and `Z ^ 2` integrable and `0 ≤ t` such that `{ω | t < Z ω}` is
`μ`-null-measurable,
`max 0 ((∫ ω, Z ω ∂μ) - t * μ.real Set.univ) ^ 2 ≤ μ.real {ω | t < Z ω} * ∫ ω, Z ω ^ 2 ∂μ`. -/
theorem sq_max_sub_mul_measureReal_univ_le_measureReal_gt_mul_integral_sq {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} {t : ℝ} (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (ht : 0 ≤ t)
    (hUt : NullMeasurableSet {ω | t < Z ω} μ) :
    max 0 ((∫ ω, Z ω ∂μ) - t * μ.real univ) ^ 2 ≤
      μ.real {ω | t < Z ω} * ∫ ω, Z ω ^ 2 ∂μ := by
  set U : Set Ω := {ω | t < Z ω}
  set a : ℝ := ∫ ω in U, Z ω ∂μ
  set b : ℝ := μ.real U
  have hsplit : (∫ ω, Z ω ∂μ) = a + ∫ ω in Uᶜ, Z ω ∂μ := (integral_add_compl₀ hUt hZ).symm
  have hUc_le : (∫ ω in Uᶜ, Z ω ∂μ) ≤ t * μ.real univ := by
    have hle : (∫ ω in Uᶜ, Z ω ∂μ) ≤ ∫ _ω in Uᶜ, t ∂μ :=
      setIntegral_mono_on₀ hZ.integrableOn (integrableOn_const (by simp)) hUt.compl
        fun _ (hω : ¬ t < Z _) ↦ not_lt.mp hω
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (subset_univ _) (measure_ne_top μ _)) ht)
  have ha_nn : 0 ≤ a := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hZ_nn)
  have hmax_le : max 0 ((∫ ω, Z ω ∂μ) - t * μ.real univ) ≤ a :=
    max_le ha_nn (by linarith)
  refine (pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2).trans ?_
  by_cases hb : b = 0
  · have hμU : μ U = 0 := (measureReal_eq_zero_iff (measure_ne_top μ U)).mp hb
    have ha0 : a = 0 := by simp [a, Measure.restrict_eq_zero.mpr hμU]
    rw [ha0, hb]
    simp
  · have hb_pos : 0 < b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
    have h_int1 : IntegrableOn (fun ω ↦ b ^ 2 * Z ω ^ 2) U μ :=
      (hZ2.const_mul (b ^ 2)).integrableOn
    have h_int2 : IntegrableOn (fun ω ↦ 2 * a * b * Z ω) U μ :=
      (hZ.const_mul (2 * a * b)).integrableOn
    have h_int12 : IntegrableOn (fun ω ↦ b ^ 2 * Z ω ^ 2 - 2 * a * b * Z ω) U μ :=
      h_int1.sub h_int2
    have h_int3 : IntegrableOn (fun _ω ↦ a ^ 2) U μ := integrableOn_const (by simp)
    have h_ident : (fun ω ↦ (b * Z ω - a) ^ 2) =
        fun ω ↦ (b ^ 2 * Z ω ^ 2 - 2 * a * b * Z ω) + a ^ 2 := by
      ext ω
      ring
    have h_quad_nn : 0 ≤ ∫ ω in U, (b * Z ω - a) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [h_ident, integral_add h_int12 h_int3, integral_sub h_int1 h_int2,
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at h_quad_nn
    have ha_sq_le_U : a ^ 2 ≤ b * ∫ ω in U, Z ω ^ 2 ∂μ := by
      have hmul : 0 ≤ b * (b * (∫ ω in U, Z ω ^ 2 ∂μ) - a ^ 2) := by
        linarith [show a = ∫ ω in U, Z ω ∂μ from rfl, show b = μ.real U from rfl]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hb_pos)
    have hU_le_all : (∫ ω in U, Z ω ^ 2 ∂μ) ≤ ∫ ω, Z ω ^ 2 ∂μ :=
      setIntegral_le_integral hZ2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact ha_sq_le_U.trans (mul_le_mul_of_nonneg_left hU_le_all measureReal_nonneg)

/-- Superset form of the measure-theoretic Paley–Zygmund threshold product inequality on a finite
measure space: any superset `S ⊇ {ω | t < Z ω}` inherits the upper bound
`max 0 ((∫ ω, Z ω ∂μ) - t * μ.real Set.univ) ^ 2 ≤ μ.real S * ∫ ω, Z ω ^ 2 ∂μ`. -/
theorem sq_max_sub_mul_measureReal_univ_le_measureReal_mul_integral_sq_of_subset
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} {t : ℝ} {S : Set Ω}
    (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (ht : 0 ≤ t) (hUt : NullMeasurableSet {ω | t < Z ω} μ) (hsub : {ω | t < Z ω} ⊆ S) :
    max 0 ((∫ ω, Z ω ∂μ) - t * μ.real univ) ^ 2 ≤ μ.real S * ∫ ω, Z ω ^ 2 ∂μ :=
  (sq_max_sub_mul_measureReal_univ_le_measureReal_gt_mul_integral_sq hZ_nn hZ hZ2 ht hUt).trans
    (mul_le_mul_of_nonneg_right (measureReal_mono hsub (measure_ne_top μ S))
      (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Weak-superlevel companion to the Paley–Zygmund threshold product inequality on a finite measure
space: `max 0 ((∫ ω, Z ω ∂μ) - t * μ.real Set.univ) ^ 2 ≤ μ.real {ω | t ≤ Z ω} * ∫ ω, Z ω ^ 2 ∂μ`.
-/
theorem sq_max_sub_mul_measureReal_univ_le_measureReal_ge_mul_integral_sq {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} {t : ℝ} (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (ht : 0 ≤ t)
    (hUt : NullMeasurableSet {ω | t < Z ω} μ) :
    max 0 ((∫ ω, Z ω ∂μ) - t * μ.real univ) ^ 2 ≤
      μ.real {ω | t ≤ Z ω} * ∫ ω, Z ω ^ 2 ∂μ :=
  sq_max_sub_mul_measureReal_univ_le_measureReal_mul_integral_sq_of_subset hZ_nn hZ hZ2 ht hUt
    fun _ (h : t < Z _) ↦ le_of_lt h

/-- Fractional-mean Paley–Zygmund product inequality on the strict superlevel set
`{ω | θ * ∫ Z ∂μ < Z ω}` on a probability space (`0 ≤ θ ≤ 1`). -/
theorem sq_one_sub_mul_integral_le_measureReal_gt_mul_integral_sq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {θ : ℝ} (hZ_meas : Measurable Z)
    (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, Z ω ∂μ) ^ 2 ≤
      μ.real {ω | θ * (∫ ω, Z ω ∂μ) < Z ω} * ∫ ω, Z ω ^ 2 ∂μ := by
  have hint_nn : 0 ≤ ∫ ω, Z ω ∂μ := integral_nonneg_of_ae hZ_nn
  have ht : 0 ≤ θ * ∫ ω, Z ω ∂μ := mul_nonneg hθ0 hint_nn
  have hUt : NullMeasurableSet {ω | θ * (∫ ω, Z ω ∂μ) < Z ω} μ :=
    (measurableSet_lt measurable_const hZ_meas).nullMeasurableSet
  have h := sq_max_sub_mul_measureReal_univ_le_measureReal_gt_mul_integral_sq hZ_nn hZ hZ2 ht hUt
  have hsub : (∫ ω, Z ω ∂μ) - θ * (∫ ω, Z ω ∂μ) * μ.real univ = (1 - θ) * ∫ ω, Z ω ∂μ := by
    rw [probReal_univ]
    ring
  have hsub_nn : 0 ≤ (1 - θ) * ∫ ω, Z ω ∂μ := mul_nonneg (sub_nonneg.mpr hθ1) hint_nn
  rw [hsub, max_eq_right hsub_nn, mul_pow] at h
  exact h

/-- Fractional-mean Paley–Zygmund product inequality on the weak superlevel set
`{ω | θ * ∫ Z ∂μ ≤ Z ω}` on a probability space (`0 ≤ θ ≤ 1`). -/
theorem sq_one_sub_mul_integral_le_measureReal_ge_mul_integral_sq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {θ : ℝ} (hZ_meas : Measurable Z)
    (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, Z ω ∂μ) ^ 2 ≤
      μ.real {ω | θ * (∫ ω, Z ω ∂μ) ≤ Z ω} * ∫ ω, Z ω ^ 2 ∂μ :=
  (sq_one_sub_mul_integral_le_measureReal_gt_mul_integral_sq hZ_meas hZ_nn hZ hZ2 hθ0 hθ1).trans
    (mul_le_mul_of_nonneg_right
      (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))
      (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Ratio form of the strict Paley–Zygmund inequality on a probability space (`0 ≤ θ ≤ 1`),
explicitly guarded by `0 < ∫ ω, Z ω ^ 2 ∂μ`. -/
theorem paley_zygmund_gt_of_integral_sq_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {θ : ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, Z ω ^ 2 ∂μ) :
    (1 - θ) ^ 2 * ((∫ ω, Z ω ∂μ) ^ 2 / ∫ ω, Z ω ^ 2 ∂μ) ≤
      μ.real {ω | θ * (∫ ω, Z ω ∂μ) < Z ω} := by
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  exact sq_one_sub_mul_integral_le_measureReal_gt_mul_integral_sq hZ_meas hZ_nn hZ hZ2 hθ0 hθ1

/-- Ratio form of the weak Paley–Zygmund inequality on a probability space (`0 ≤ θ ≤ 1`),
explicitly guarded by `0 < ∫ ω, Z ω ^ 2 ∂μ`. -/
theorem paley_zygmund_ge_of_integral_sq_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {θ : ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, Z ω ^ 2 ∂μ) :
    (1 - θ) ^ 2 * ((∫ ω, Z ω ∂μ) ^ 2 / ∫ ω, Z ω ^ 2 ∂μ) ≤
      μ.real {ω | θ * (∫ ω, Z ω ∂μ) ≤ Z ω} :=
  (paley_zygmund_gt_of_integral_sq_pos hZ_meas hZ_nn hZ hZ2 hθ0 hθ1 hpos).trans
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))

/-- Ratio form of the strict Paley–Zygmund inequality on a probability space (`0 ≤ θ ≤ 1`),
guarded by positivity of the first moment `0 < ∫ ω, Z ω ∂μ`. -/
theorem paley_zygmund_gt_of_integral_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {θ : ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, Z ω ∂μ) :
    (1 - θ) ^ 2 * ((∫ ω, Z ω ∂μ) ^ 2 / ∫ ω, Z ω ^ 2 ∂μ) ≤
      μ.real {ω | θ * (∫ ω, Z ω ∂μ) < Z ω} := by
  have h0 := sq_one_sub_mul_integral_le_measureReal_gt_mul_integral_sq hZ_meas hZ_nn hZ hZ2
    le_rfl zero_le_one
  simp only [sub_zero, one_pow, one_mul, zero_mul] at h0
  have hsq_pos : 0 < ∫ ω, Z ω ^ 2 ∂μ :=
    pos_of_mul_pos_right ((sq_pos_of_pos hpos).trans_le h0) measureReal_nonneg
  exact paley_zygmund_gt_of_integral_sq_pos hZ_meas hZ_nn hZ hZ2 hθ0 hθ1 hsq_pos

/-- Ratio form of the weak Paley–Zygmund inequality on a probability space (`0 ≤ θ ≤ 1`),
guarded by positivity of the first moment `0 < ∫ ω, Z ω ∂μ`. -/
theorem paley_zygmund_ge_of_integral_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {θ : ℝ} (hZ_meas : Measurable Z) (hZ_nn : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < ∫ ω, Z ω ∂μ) :
    (1 - θ) ^ 2 * ((∫ ω, Z ω ∂μ) ^ 2 / ∫ ω, Z ω ^ 2 ∂μ) ≤
      μ.real {ω | θ * (∫ ω, Z ω ∂μ) ≤ Z ω} :=
  (paley_zygmund_gt_of_integral_pos hZ_meas hZ_nn hZ hZ2 hθ0 hθ1 hpos).trans
    (measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top μ _))

end GeneralOmega

section BernoulliSharpness

/-- Two-point Bernoulli sharpness of the strict reverse Markov inequality on `Bool`: under
`bernoulliMeasure true false p` (`p ∈ [0, 1]`) and `a < B`, `H b = if b then B else a` achieves
`((∫ b, H b ∂μ) - a) / (B - a) = p = μ.real {b | a < H b}`. -/
theorem sub_div_sub_bernoulliMeasure_ite_eq (p : unitInterval) {a B : ℝ} (hab : a < B) :
    ((∫ b, (if b then B else a) ∂bernoulliMeasure true false p) - a) / (B - a) = (p : ℝ) ∧
      (bernoulliMeasure true false p).real {b : Bool | a < (if b then B else a)} = (p : ℝ) := by
  have hne : B - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  refine ⟨?_, ?_⟩
  · rw [integral_bernoulliMeasure]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    field_simp [hne]
    ring
  · have hset : {b : Bool | a < (if b then B else a)} = {true} := by
      ext b
      cases b <;> simp [hab]
    rw [hset]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (mem_singleton true) (by decide)

/-- Two-point Bernoulli perturbation witness for the weak superlevel set in the reverse Markov
inequality on `Bool`: for `H_ε b = if b then B else a - ε` (`0 < ε`, `a < B`),
`{b | a ≤ H_ε b} = {true}` has probability `p`. -/
theorem setOf_le_bernoulliMeasure_ite_sub_eq (p : unitInterval) {a B ε : ℝ} (hab : a < B)
    (hε : 0 < ε) :
    {b : Bool | a ≤ (if b then B else a - ε)} = {true} ∧
      (bernoulliMeasure true false p).real {b : Bool | a ≤ (if b then B else a - ε)} =
        (p : ℝ) := by
  have hset : {b : Bool | a ≤ (if b then B else a - ε)} = {true} := by
    ext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_singleton_iff, iff_false,
        not_le]
      linarith
    · simp [hab.le]
  refine ⟨hset, ?_⟩
  rw [hset]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
    (mem_singleton true) (by decide)

/-- Two-point Bernoulli sharpness of the Paley–Zygmund inequality at `θ = 0` on `Bool`: under
`bernoulliMeasure true false p` with `0 < (p : ℝ)` and `Z b = if b then c else 0` (`0 < c`), both
`(∫ Z ∂μ) ^ 2 / ∫ Z ^ 2 ∂μ` and `μ.real {b | 0 < Z b}` equal `p`. -/
theorem paley_zygmund_bernoulliMeasure_ite_zero_eq (p : unitInterval) {c : ℝ} (hp : 0 < (p : ℝ))
    (hc : 0 < c) :
    ((∫ b, (if b then c else 0) ∂bernoulliMeasure true false p) ^ 2 /
      ∫ b, (if b then c else 0) ^ 2 ∂bernoulliMeasure true false p) = (p : ℝ) ∧
      (bernoulliMeasure true false p).real {b : Bool | 0 < (if b then c else 0)} = (p : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [integral_bernoulliMeasure, integral_bernoulliMeasure]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
      zero_pow two_ne_zero]
    have hc_ne : c ≠ 0 := hc.ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp.ne'
    field_simp [hc_ne, hp_ne]
  · have hset : {b : Bool | 0 < (if b then c else 0)} = {true} := by
      ext b
      cases b <;> simp [hc]
    rw [hset]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (mem_singleton true) (by decide)

end BernoulliSharpness

end ProbabilityTheory

end ReverseMarkovAndPaleyZygmund

section ShiftedIntervalIntegralPairing

namespace Real

/-- Shifted interval integral pairing inequality: if `f : ℝ → ℝ` is Lebesgue interval-integrable
and nonnegative on `[a, b]`, `0 ≤ ε ≤ b - a`, and `δ ≤ f p + f (p + ε)` for all
`p ∈ Set.Icc a (b - ε)`, then `δ * (b - a - ε) ≤ 2 * ∫ p in a..b, f p`. -/
theorem mul_sub_le_two_mul_integral_of_le_add_shift {a b ε δ : ℝ} {f : ℝ → ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ b - a) (hf : IntervalIntegrable f volume a b)
    (hf_nonneg : ∀ p ∈ Icc a b, 0 ≤ f p)
    (hδ : ∀ p ∈ Icc a (b - ε), δ ≤ f p + f (p + ε)) :
    δ * (b - a - ε) ≤ 2 * ∫ p in a..b, f p := by
  have hab : a ≤ b := by linarith
  have h1 : IntervalIntegrable f volume a (b - ε) := hf.mono_set (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl (by linarith))
  have hsub : IntervalIntegrable f volume (a + ε) b := hf.mono_set (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hab]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have h2 : IntervalIntegrable (fun p ↦ f (p + ε)) volume a (b - ε) := by
    simpa using hsub.comp_add_right ε
  have hlow : δ * (b - a - ε) ≤ ∫ p in a..(b - ε), (f p + f (p + ε)) := by
    have hconst : δ * (b - a - ε) = ∫ _p in a..(b - ε), δ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (h1.add h2) hδ
  have heq :
      (∫ p in a..(b - ε), (f p + f (p + ε))) =
        (∫ p in a..(b - ε), f p) + (∫ q in (a + ε)..b, f q) := by
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_comp_add_right,
      sub_add_cancel]
  have hae : 0 ≤ᵐ[volume.restrict (Ioc a b)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun p hp ↦ hf_nonneg p (Ioc_subset_Icc_self hp)
  have hleft : (∫ p in a..(b - ε), f p) ≤ ∫ p in a..b, f p :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) hae hf
  have hright : (∫ p in (a + ε)..b, f p) ≤ ∫ p in a..b, f p :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl hae hf
  linarith

/-- Zero-shift constant-profile sharpness of the shifted interval integral pairing inequality: at
`ε = 0` for any constant profile `f = fun _ ↦ c` (`0 ≤ c`, `a ≤ b`) with `δ = 2 * c`,
`(2 * c) * (b - a - 0) = 2 * ∫ p in a..b, c`. -/
theorem mul_sub_eq_two_mul_integral_const {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    (2 * c) * (b - a - 0) = 2 * ∫ _p in a..b, c := by
  have hle := mul_sub_le_two_mul_integral_of_le_add_shift le_rfl (sub_nonneg.mpr hab)
    (intervalIntegrable_const (μ := volume) (c := c)) (fun _ _ ↦ hc) (δ := 2 * c)
    (fun _ _ ↦ by linarith)
  have hge : 2 * ∫ _p in a..b, c ≤ (2 * c) * (b - a - 0) := by
    simp only [sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  exact le_antisymm hle hge

end Real

end ShiftedIntervalIntegralPairing
