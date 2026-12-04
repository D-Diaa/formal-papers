module

public import PaperLib.Probability.SuperBrownianMotion.CumulantFeynmanKac

/-!
# Super-Brownian Motion, Weighted Occupation Functionals, and Range Radius

This module defines the time-$0$ terminal and weighted-occupation Laplace functional predicate
`ProbabilityTheory.IsSuperBrownianMotion` for finite-measure-valued processes associated with a
continuous-path law family `P` and branching mechanism parameters `(β, α, n)`, together with the
support range radius `ProbabilityTheory.superBrownianRangeRadius`:

1. **Laplace functional predicate (`IsSuperBrownianMotion`)**: a right-continuous
   finite-measure-valued process $\{X_t\}_{t \ge 0}$ with $X_0 = \mu$ a.s. whose joint Laplace
   functional of $X_t(g)$ and the weighted occupation time $\int_0^t X_s(\phi)\,\mathrm{d}s$ is
   $$\mathbb{E}\!\left[\exp\!\left(-X_t(g) - \int_0^t X_s(\phi)\,\mathrm{d}s\right)\right]
     = \exp\!\left(-\int_S \mathrm{cumulantSolution}\;P\;\beta\;\alpha\;n\;g\;\phi\;t\;x\,
       \mathrm{d}\mu(x)\right).$$
   This predicate does not impose the Markov transition-semigroup property or Brownian path-law
   hypotheses on `P`.
2. **Single-time and Dirac initial-measure specializations
   (`IsSuperBrownianMotion.laplace_single`, `IsSuperBrownianMotion.laplace_single_dirac`,
   `IsSuperBrownianMotion.laplace_weighted_occupation_dirac`)**.
3. **Range radius and Laplace tail bridges (`superBrownianRangeRadius`,
   `measureReal_superBrownianRangeRadius_ge_of_pos_integral`,
   `IsSuperBrownianMotion.probReal_pos_integral_ge`,
   `IsSuperBrownianMotion.probReal_rangeRadius_ge_ge_of_pos_integral`,
   `IsSuperBrownianMotion.probReal_rangeRadius_ge_le_of_tendsto`,
   `IsSuperBrownianMotion.probReal_rangeRadius_ge_le_of_forall_nat`)**: relates upper range
   deviations $\{R_t \ge M\}$ to positive terminal integrals and weighted occupation integrals.
4. **Canonical realizations (`isSuperBrownianMotion_zero`,
   `isSuperBrownianMotion_const_zero_branching`)**.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section SuperProcess

/-- Time-$0$ Laplace functional characterization of a finite-measure-valued process
$\{X_t\}_{t \ge 0}$ on a Borel space `S` associated with a continuous-path law family `P`,
branching mechanism parameters `(β, α, n)`, and finite initial measure `μ`.

This predicate enforces measurability, local integrability, right-continuity of test-function
integrals, $X_0 = \mu$ a.s., and the joint terminal and weighted-occupation Laplace functional
from time $0$. It does not impose the Markov transition-semigroup property or specialize `P` to
Brownian motion. -/
structure IsSuperBrownianMotion
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : S → Measure C(ℝ≥0, S)) (β α : ℝ) (n : Measure ℝ)
    (P_meas : Measure Ω) (μ : Measure S) (X : ℝ≥0 → Ω → Measure S) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P_meas
  isFiniteMeasure_init : IsFiniteMeasure μ
  isFiniteMeasure : ∀ (t : ℝ≥0) (ω : Ω), IsFiniteMeasure (X t ω)
  measurable_eval : ∀ (t : ℝ≥0) {B : Set S}, MeasurableSet B → Measurable (fun ω ↦ X t ω B)
  measurable_integral_prod : ∀ {φ : S → ℝ} {Mφ : ℝ}, 0 ≤ Mφ → Measurable φ →
    (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ Mφ) →
    Measurable (fun p : ℝ≥0 × Ω ↦ ∫ x, φ x ∂X p.1 p.2)
  integrableOn_integral : ∀ {φ : S → ℝ} {Mφ : ℝ}, 0 ≤ Mφ → Measurable φ →
    (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ Mφ) → ∀ (t : ℝ≥0) (ω : Ω),
    IntegrableOn (fun r : ℝ ↦ ∫ x, φ x ∂X (Real.toNNReal r) ω) (Ioc (0 : ℝ) (t : ℝ)) volume
  rightContinuous_integral : ∀ (f : S → ℝ), Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
    ∀ (t : ℝ≥0) (ω : Ω),
      ContinuousWithinAt (fun s : ℝ≥0 ↦ ∫ x, f x ∂X s ω) (Set.Ici t) t
  ae_init_eq : ∀ᵐ ω ∂P_meas, X 0 ω = μ
  laplace_weighted_occupation : ∀ {g φ : S → ℝ} {Mg Mφ : ℝ},
    0 ≤ Mg → 0 ≤ Mφ → Measurable g → Measurable φ →
    (∀ x, 0 ≤ g x) → (∀ x, g x ≤ Mg) → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ Mφ) →
    ∀ (t : ℝ≥0),
      ∫ ω, Real.exp (-(∫ x, g x ∂X t ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ x, φ x ∂X (Real.toNNReal s) ω) ∂P_meas =
      Real.exp (-∫ x, cumulantSolution P β α n g φ t x ∂μ)

namespace IsSuperBrownianMotion

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : S → Measure C(ℝ≥0, S)} {β α : ℝ} {n : Measure ℝ}
variable {P_meas : Measure Ω} {μ : Measure S} {X : ℝ≥0 → Ω → Measure S}

/-- **Single-time Laplace functional** of `IsSuperBrownianMotion`: setting $\phi = 0$ yields
$\mathbb{E}[\exp(-X_t(g))] = \exp(-\int_S v_{g,0}(t, x)\,\mathrm{d}\mu(x))$. -/
theorem laplace_single (hX : IsSuperBrownianMotion P β α n P_meas μ X)
    {g : S → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_meas : Measurable g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg) (t : ℝ≥0) :
    ∫ ω, Real.exp (-∫ x, g x ∂X t ω) ∂P_meas =
      Real.exp (-∫ x, cumulantSolution P β α n g 0 t x ∂μ) := by
  have h := hX.laplace_weighted_occupation hMg le_rfl hg_meas measurable_const
    hg_nonneg hg_bdd (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) t
  simp only [integral_zero, intervalIntegral.integral_zero, sub_zero] at h
  exact h

/-- **Weighted occupation Laplace functional** for a Dirac initial measure $\mu = \delta_{x_0}$. -/
theorem laplace_weighted_occupation_dirac [MeasurableSingletonClass S] {x₀ : S}
    (hX : IsSuperBrownianMotion P β α n P_meas (Measure.dirac x₀) X)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) (t : ℝ≥0) :
    ∫ ω, Real.exp (-(∫ x, g x ∂X t ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ x, φ x ∂X (Real.toNNReal s) ω) ∂P_meas =
    Real.exp (-cumulantSolution P β α n g φ t x₀) := by
  rw [hX.laplace_weighted_occupation hMg hMφ hg_meas hφ_meas hg_nonneg hg_bdd
    hφ_nonneg hφ_bdd t, integral_dirac]

/-- **Single-time Laplace functional** for a Dirac initial measure $\mu = \delta_{x_0}$. -/
theorem laplace_single_dirac [MeasurableSingletonClass S] {x₀ : S}
    (hX : IsSuperBrownianMotion P β α n P_meas (Measure.dirac x₀) X)
    {g : S → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_meas : Measurable g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg) (t : ℝ≥0) :
    ∫ ω, Real.exp (-∫ x, g x ∂X t ω) ∂P_meas =
      Real.exp (-cumulantSolution P β α n g 0 t x₀) := by
  rw [hX.laplace_single hMg hg_meas hg_nonneg hg_bdd t, integral_dirac]

/-- **Positivity lower bound from Laplace functional**: for any bounded measurable non-negative
test function $g : S \to \mathbb{R}$,
$$1 - \exp\!\left(-\int_S \mathrm{cumulantSolution}\;P\;\beta\;\alpha\;n\;g\;0\;t\;x\,
  \mathrm{d}\mu(x)\right) \le P_{\mathrm{meas}}.\mathrm{real}\!\left\{\omega \mid
    0 < \int_S g(x)\,\mathrm{d}X_t(\omega)(x)\right\}.$$ -/
theorem probReal_pos_integral_ge (hX : IsSuperBrownianMotion P β α n P_meas μ X)
    {g : S → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_meas : Measurable g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg) (t : ℝ≥0) :
    1 - Real.exp (-∫ x, cumulantSolution P β α n g 0 t x ∂μ) ≤
      P_meas.real {ω | 0 < ∫ x, g x ∂X t ω} := by
  have := hX.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ∫ x, g x ∂X t ω
  have hY_meas : Measurable Y :=
    (hX.measurable_integral_prod hMg hg_meas hg_nonneg hg_bdd).comp
      (measurable_prodMk_left (x := t))
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦ integral_nonneg hg_nonneg
  let E : Set Ω := {ω | 0 < Y ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hY_meas
  have hEc_meas : MeasurableSet Eᶜ := hE_meas.compl
  have hint_E : Integrable (fun ω ↦ Real.exp (-Y ω)) P_meas :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp hY_meas.neg).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        linarith [hY_nonneg ω])
  have hind_le : ∀ ω, Eᶜ.indicator (1 : Ω → ℝ) ω ≤ Real.exp (-Y ω) := fun ω ↦ by
    by_cases hω : ω ∈ Eᶜ
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hY0 : Y ω = 0 := le_antisymm (not_lt.mp hω) (hY_nonneg ω)
      rw [hY0, neg_zero, Real.exp_zero]
    · rw [Set.indicator_of_notMem hω]
      exact Real.exp_nonneg _
  have hEc_le : P_meas.real Eᶜ ≤ ∫ ω, Real.exp (-Y ω) ∂P_meas := by
    calc P_meas.real Eᶜ = ∫ ω, Eᶜ.indicator (1 : Ω → ℝ) ω ∂P_meas := by
          rw [integral_indicator_one hEc_meas]
      _ ≤ ∫ ω, Real.exp (-Y ω) ∂P_meas :=
          integral_mono ((integrable_const (1 : ℝ)).indicator hEc_meas) hint_E hind_le
  have hcompl : P_meas.real E + P_meas.real Eᶜ = 1 := probReal_add_probReal_compl hE_meas
  rw [hX.laplace_single hMg hg_meas hg_nonneg hg_bdd t] at hEc_le
  dsimp only [E, Y] at hcompl hEc_le
  linarith

end IsSuperBrownianMotion

end SuperProcess

/-! ### Range radius of a measure-valued process and occupation/Laplace tail bridges -/

section RangeRadius

/-- The **range radius** up to time `t` around `x₀` of a measure-valued process `X`:
$$R_t(\omega) := \inf\left\{r > 0 : X_s(\omega)(B(x_0, r)^c) = 0,\;\forall\,0 \le s \le t\right\}
  \in \mathbb{R}_{\ge 0}^\infty.$$ -/
noncomputable def superBrownianRangeRadius
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    {Ω : Type*} (X : ℝ≥0 → Ω → Measure S) (x₀ : S) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ R : ℝ, 0 < R ∧ r = ENNReal.ofReal R ∧
    ∀ s ≤ t, X s ω (Metric.ball x₀ R)ᶜ = 0}

namespace IsSuperBrownianMotion

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : S → Measure C(ℝ≥0, S)} {β α : ℝ} {n : Measure ℝ}
variable {P_meas : Measure Ω} {μ : Measure S} {X : ℝ≥0 → Ω → Measure S}

/-- **Lower range-radius bridge**: if $M > 0$ and a non-negative function $g$ vanishes on
$B(x_0, M)$, then positivity of $\int g\,\mathrm{d}X_{s_0}(\omega)$ at any time $s_0 \le t$
implies $R_t(\omega) \ge M$. -/
theorem probReal_rangeRadius_ge_ge_of_pos_integral
    (hX : IsSuperBrownianMotion P β α n P_meas μ X) (x₀ : S) {M : ℝ} (hM : 0 < M)
    {g : S → ℝ} (hg_ball : ∀ x ∈ Metric.ball x₀ M, g x = 0)
    {s₀ t : ℝ≥0} (hs₀ : s₀ ≤ t) :
    P_meas.real {ω | 0 < ∫ x, g x ∂X s₀ ω} ≤
      P_meas.real {ω | ENNReal.ofReal M ≤ superBrownianRangeRadius X x₀ t ω} := by
  have := hX.isProbabilityMeasure
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P_meas _)
  change 0 < ∫ x, g x ∂X s₀ ω at hω
  change ENNReal.ofReal M ≤ superBrownianRangeRadius X x₀ t ω
  refine le_sInf ?_
  rintro r ⟨R, hR, rfl, hvan⟩
  by_contra hlt
  have hRM : R < M := (ENNReal.ofReal_lt_ofReal_iff hM).mp (not_le.mp hlt)
  have hsub : (Metric.ball x₀ M)ᶜ ⊆ (Metric.ball x₀ R)ᶜ :=
    Set.compl_subset_compl.mpr (Metric.ball_subset_ball hRM.le)
  have hzero_M : X s₀ ω (Metric.ball x₀ M)ᶜ = 0 :=
    measure_mono_null hsub (hvan s₀ hs₀)
  have hae_g : g =ᵐ[X s₀ ω] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hzero_M
    intro hball
    exact hx (hg_ball x hball)
  have hint0 : ∫ x, g x ∂X s₀ ω = 0 := integral_eq_zero_of_ae hae_g
  linarith

/-- **Upper range-radius bridge via weighted occupation time**: if $0 < \delta < M$ and $f \ge 0$
is a bounded continuous function bounded below by $c_0 > 0$ outside $B(x_0, M - \delta)$, then
$$P_{\mathrm{meas}}.\mathrm{real}\!\left\{\omega \mid \mathrm{ENNReal.ofReal}\;M \le
    \mathrm{superBrownianRangeRadius}\;X\;x_0\;t\;\omega\right\} \le B$$
whenever $\int_S \mathrm{cumulantSolution}\;P\;\beta\;\alpha\;n\;0\;
  (\lambda y \mapsto ((m : ℝ) + 1) \cdot f(y))\;(t + 1)\;x\,\mathrm{d}\mu(x) \le B$ for every
$m \in \mathbb{N}$. -/
theorem probReal_rangeRadius_ge_le_of_forall_nat
    (hX : IsSuperBrownianMotion P β α n P_meas μ X) (x₀ : S) {M δ c₀ Mf B : ℝ}
    (hδ : 0 < δ) (hδM : δ < M) (hc₀ : 0 < c₀) (hMf : 0 ≤ Mf)
    {f : S → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_bdd : ∀ x, f x ≤ Mf)
    (hf_ext : ∀ x ∈ (Metric.ball x₀ (M - δ))ᶜ, c₀ ≤ f x)
    (t : ℝ≥0)
    (hv_bdd : ∀ m : ℕ,
      (∫ x, cumulantSolution P β α n 0 (fun y ↦ ((m : ℝ) + 1) * f y) (t + 1) x ∂μ) ≤ B) :
    P_meas.real {ω | ENNReal.ofReal M ≤ superBrownianRangeRadius X x₀ t ω} ≤ B := by
  have := hX.isProbabilityMeasure
  have := hX.isFiniteMeasure_init
  let T₁ : ℝ≥0 := t + 1
  let I : Ω → ℝ := fun ω ↦
    ∫ s in (0 : ℝ)..(T₁ : ℝ), ∫ x, f x ∂X (Real.toNNReal s) ω
  have hf_abs : ∀ x, |f x| ≤ Mf := fun x ↦ abs_le.mpr ⟨by linarith [hf_nonneg x], hf_bdd x⟩
  have hF_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ∫ x, f x ∂X p.1 p.2) :=
    hX.measurable_integral_prod hMf hf_cont.measurable hf_nonneg hf_bdd
  have hI_meas : Measurable I := by
    have hm_prod : Measurable (fun p : ℝ × Ω ↦ ∫ x, f x ∂X (Real.toNNReal p.1) p.2) :=
      hF_meas.comp (((ENNReal.measurable_toNNReal.comp ENNReal.measurable_ofReal).comp
        measurable_fst).prodMk measurable_snd)
    have hsm : StronglyMeasurable (fun ω ↦
        ∫ s in Ioc (0 : ℝ) (T₁ : ℝ), ∫ x, f x ∂X (Real.toNNReal s) ω) :=
      hm_prod.stronglyMeasurable.integral_prod_left
    have heq : I = fun ω ↦ ∫ s in Ioc (0 : ℝ) (T₁ : ℝ), ∫ x, f x ∂X (Real.toNNReal s) ω := by
      ext ω
      exact intervalIntegral.integral_of_le (NNReal.coe_nonneg T₁)
    rw [heq]
    exact hsm.measurable
  have hI_nonneg : ∀ ω, 0 ≤ I ω := fun ω ↦ by
    dsimp only [I]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T₁)]
    exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ integral_nonneg hf_nonneg
  let E_occ : Set Ω := {ω | 0 < I ω}
  have hE_occ_meas : MeasurableSet E_occ := measurableSet_lt measurable_const hI_meas
  have hsub_occ : {ω | ENNReal.ofReal M ≤ superBrownianRangeRadius X x₀ t ω} ⊆ E_occ := by
    intro ω hω
    change ENNReal.ofReal M ≤ superBrownianRangeRadius X x₀ t ω at hω
    change 0 < I ω
    have hM_pos : 0 < M := lt_trans hδ hδM
    have hMδ_pos : 0 < M - δ := sub_pos.mpr hδM
    have hnot : ¬(∀ s ≤ t, X s ω (Metric.ball x₀ (M - δ))ᶜ = 0) := by
      intro hall
      have hle : superBrownianRangeRadius X x₀ t ω ≤ ENNReal.ofReal (M - δ) :=
        sInf_le ⟨M - δ, hMδ_pos, rfl, hall⟩
      have hlt : ENNReal.ofReal (M - δ) < ENNReal.ofReal M :=
        (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
      exact not_lt.mpr (hω.trans hle) hlt
    push Not at hnot
    obtain ⟨s₀, hs₀t, hX_ne⟩ := hnot
    have := hX.isFiniteMeasure s₀ ω
    have hX_pos : 0 < (X s₀ ω (Metric.ball x₀ (M - δ))ᶜ).toReal :=
      ENNReal.toReal_pos hX_ne (measure_ne_top _ _)
    have h_int_s₀ : 0 < ∫ x, f x ∂X s₀ ω := by
      have h_ind_le : ∀ x, (Metric.ball x₀ (M - δ))ᶜ.indicator (fun _ ↦ c₀) x ≤ f x := fun x ↦ by
        by_cases hx : x ∈ (Metric.ball x₀ (M - δ))ᶜ
        · rw [Set.indicator_of_mem hx]; exact hf_ext x hx
        · rw [Set.indicator_of_notMem hx]; exact hf_nonneg x
      have hint_ind : Integrable ((Metric.ball x₀ (M - δ))ᶜ.indicator (fun _ ↦ c₀)) (X s₀ ω) :=
        (integrable_const c₀).indicator Metric.isOpen_ball.measurableSet.compl
      have hint_f : Integrable f (X s₀ ω) :=
        (integrable_const Mf).mono' hf_cont.measurable.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_abs x)
      calc 0 < c₀ * (X s₀ ω (Metric.ball x₀ (M - δ))ᶜ).toReal := mul_pos hc₀ hX_pos
        _ = ∫ x, (Metric.ball x₀ (M - δ))ᶜ.indicator (fun _ ↦ c₀) x ∂X s₀ ω := by
            rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet.compl, smul_eq_mul,
              mul_comm, Measure.real]
        _ ≤ ∫ x, f x ∂X s₀ ω := integral_mono hint_ind hint_f h_ind_le
    let g_path : ℝ≥0 → ℝ := fun s ↦ ∫ x, f x ∂X s ω
    have hg_rc : ContinuousWithinAt g_path (Set.Ici s₀) s₀ :=
      hX.rightContinuous_integral f hf_cont ⟨Mf, hf_abs⟩ s₀ ω
    have h_ev : ∀ᶠ s in nhdsWithin s₀ (Set.Ici s₀), g_path s₀ / 2 < g_path s :=
      hg_rc.eventually (Ioi_mem_nhds (half_lt_self h_int_s₀))
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp h_ev
    let δ₁ : ℝ := min (η / 2) (1 / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη_pos) (by norm_num)
    have hδ₁_lt_η : δ₁ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
    have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right _ _
    dsimp only [I]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T₁)]
    have hsub_Ioc : Ioc (s₀ : ℝ) ((s₀ : ℝ) + δ₁) ⊆ Ioc (0 : ℝ) (T₁ : ℝ) := by
      intro r hr
      refine ⟨lt_of_le_of_lt (NNReal.coe_nonneg s₀) hr.1, ?_⟩
      have hs₀_le : (s₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs₀t
      have hT₁_coe : (T₁ : ℝ) = (t : ℝ) + 1 := by simp [T₁]
      linarith [hr.2]
    have h_int_T₁ : IntegrableOn (fun r : ℝ ↦ g_path (Real.toNNReal r))
        (Ioc (0 : ℝ) (T₁ : ℝ)) volume :=
      hX.integrableOn_integral hMf hf_cont.measurable hf_nonneg hf_bdd T₁ ω
    have h_mono_set :
        (∫ r in Ioc (s₀ : ℝ) ((s₀ : ℝ) + δ₁), g_path (Real.toNNReal r)) ≤
          ∫ r in Ioc (0 : ℝ) (T₁ : ℝ), g_path (Real.toNNReal r) :=
      setIntegral_mono_set h_int_T₁
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ integral_nonneg hf_nonneg)
        (Eventually.of_forall hsub_Ioc)
    have h_low_sub :
        (g_path s₀ / 2) * δ₁ ≤
          ∫ r in Ioc (s₀ : ℝ) ((s₀ : ℝ) + δ₁), g_path (Real.toNNReal r) := by
      have hconst : (∫ _ in Ioc (s₀ : ℝ) ((s₀ : ℝ) + δ₁), g_path s₀ / 2) =
          (g_path s₀ / 2) * δ₁ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (h_int_T₁.mono_set hsub_Ioc) measurableSet_Ioc fun r hr ↦ ?_
      have hr_nonneg : 0 ≤ r := le_trans (NNReal.coe_nonneg s₀) hr.1.le
      have hs₀_le_r : s₀ ≤ Real.toNNReal r := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr_nonneg]
        exact hr.1.le
      have hdist : Real.toNNReal r ∈ Metric.ball s₀ η := by
        have h2 : r ≤ (s₀ : ℝ) + δ₁ := hr.2
        rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal r hr_nonneg,
          abs_of_nonneg (by linarith [hr.1])]
        exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr h2) hδ₁_lt_η
      exact (hη_ball ⟨hdist, hs₀_le_r⟩).le
    have hpos_prod : 0 < (g_path s₀ / 2) * δ₁ := mul_pos (half_pos h_int_s₀) hδ₁_pos
    linarith
  let F : ℕ → Ω → ℝ := fun m ω ↦ 1 - Real.exp (-(((m : ℝ) + 1) * I ω))
  have hF_meas_n : ∀ m : ℕ, Measurable (F m) := fun m ↦
    measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_const.mul hI_meas).neg))
  have hF_bdd_n : ∀ m : ℕ, ∀ ω, ‖F m ω‖ ≤ (1 : ℝ) := fun m ω ↦ by
    have harg : 0 ≤ ((m : ℝ) + 1) * I ω := mul_nonneg (by positivity) (hI_nonneg ω)
    have hexp_le : Real.exp (-(((m : ℝ) + 1) * I ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hexp_nn : 0 ≤ Real.exp (-(((m : ℝ) + 1) * I ω)) := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [F]; linarith)]
    dsimp only [F]; linarith
  have hF_lim : ∀ ω, Tendsto (fun m : ℕ ↦ F m ω) atTop
      (nhds (E_occ.indicator (1 : Ω → ℝ) ω)) := fun ω ↦ by
    by_cases hω : ω ∈ E_occ
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      change 0 < I ω at hω
      have h_mul : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * I ω) atTop atTop :=
        Tendsto.atTop_mul_const hω (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h_neg : Tendsto (fun m : ℕ ↦ -(((m : ℝ) + 1) * I ω)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h_mul
      have h_exp : Tendsto (fun m : ℕ ↦ Real.exp (-(((m : ℝ) + 1) * I ω))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h_neg
      simpa [F] using tendsto_const_nhds.sub h_exp
    · rw [Set.indicator_of_notMem hω]
      have hI0 : I ω = 0 := le_antisymm (not_lt.mp hω) (hI_nonneg ω)
      simp [F, hI0]
  have h_tendsto_int :
      Tendsto (fun m : ℕ ↦ ∫ ω, F m ω ∂P_meas) atTop (nhds (P_meas.real E_occ)) := by
    rw [← integral_indicator_one hE_occ_meas]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hF_meas_n m).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun m ↦ Eventually.of_forall (hF_bdd_n m)) (Eventually.of_forall hF_lim)
  have h_le_B : ∀ m : ℕ, ∫ ω, F m ω ∂P_meas ≤ B := fun m ↦ by
    let φm : S → ℝ := fun y ↦ ((m : ℝ) + 1) * f y
    have hφm_meas : Measurable φm := measurable_const.mul hf_cont.measurable
    have hφm_nn : ∀ y, 0 ≤ φm y := fun y ↦ mul_nonneg (by positivity) (hf_nonneg y)
    have hφm_bdd : ∀ y, φm y ≤ ((m : ℝ) + 1) * Mf := fun y ↦
      mul_le_mul_of_nonneg_left (hf_bdd y) (by positivity)
    have hlap := hX.laplace_weighted_occupation le_rfl (by positivity : 0 ≤ ((m : ℝ) + 1) * Mf)
      measurable_const hφm_meas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφm_nn hφm_bdd T₁
    have hint_exp : Integrable (fun ω ↦ Real.exp (-(((m : ℝ) + 1) * I ω))) P_meas :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul hI_meas).neg)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          have := mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1) (hI_nonneg ω)
          linarith)
    have hF_int_eq : (∫ ω, F m ω ∂P_meas) = 1 - ∫ ω, Real.exp (-(((m : ℝ) + 1) * I ω)) ∂P_meas := by
      dsimp only [F]
      rw [integral_sub (integrable_const (1 : ℝ)) hint_exp, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have h_exp_match : (∫ ω, Real.exp (-(((m : ℝ) + 1) * I ω)) ∂P_meas) =
        Real.exp (-∫ x, cumulantSolution P β α n 0 φm T₁ x ∂μ) := by
      change _ = Real.exp (-∫ x, cumulantSolution P β α n (fun _ ↦ 0) φm T₁ x ∂μ)
      rw [← hlap]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [integral_zero, neg_zero, zero_sub, I, φm]
      congr 2
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
      rw [integral_const_mul]
    rw [hF_int_eq, h_exp_match]
    set Vm : ℝ := ∫ x, cumulantSolution P β α n 0 φm T₁ x ∂μ
    have h1_sub : 1 - Real.exp (-Vm) ≤ Vm := by
      have h := Real.add_one_le_exp (-Vm)
      linarith
    exact h1_sub.trans (hv_bdd m)
  have hE_occ_le_B : P_meas.real E_occ ≤ B :=
    le_of_tendsto h_tendsto_int (Eventually.of_forall h_le_B)
  exact (measureReal_mono hsub_occ (measure_ne_top P_meas _)).trans hE_occ_le_B

end IsSuperBrownianMotion

end RangeRadius

/-! ### Canonical realizations under standard Lean axioms -/

section Realizations

/-- **Zero-mass realization**: starting from $\mu = 0$, the identically zero measure-valued
process satisfies `ProbabilityTheory.IsSuperBrownianMotion` under standard Lean axioms. -/
theorem isSuperBrownianMotion_zero
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : S → Measure C(ℝ≥0, S)) (β α : ℝ) (n : Measure ℝ) :
    IsSuperBrownianMotion P β α n (Measure.dirac ()) (0 : Measure S)
      (fun _ _ ↦ (0 : Measure S)) := by
  refine
    { isProbabilityMeasure := inferInstance
      isFiniteMeasure_init := inferInstance
      isFiniteMeasure := fun _ _ ↦ inferInstance
      measurable_eval := fun _ _ _ ↦ measurable_const
      measurable_integral_prod := fun _ _ _ _ ↦ by simp
      integrableOn_integral := fun _ _ _ _ _ _ ↦ by simp
      rightContinuous_integral := fun _ _ _ _ _ ↦ by
        simp only [integral_zero_measure]
        exact continuousWithinAt_const
      ae_init_eq := Eventually.of_forall fun _ ↦ rfl
      laplace_weighted_occupation := fun _ _ _ _ _ _ _ _ _ ↦ by simp }

/-- **Static zero-branching realization**: for zero branching ($\beta = \alpha = 0$, $n = 0$)
and static path law $P_x = \delta_{\mathrm{const}\;x}$, the identically zero measure-valued
process started at $\mu = 0$ satisfies `ProbabilityTheory.IsSuperBrownianMotion`. -/
theorem isSuperBrownianMotion_const_zero_branching
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] :
    IsSuperBrownianMotion (fun x : S ↦ Measure.dirac (ContinuousMap.const ℝ≥0 x))
      0 0 (0 : Measure ℝ) (Measure.dirac ()) (0 : Measure S)
      (fun _ _ ↦ (0 : Measure S)) :=
  isSuperBrownianMotion_zero _ 0 0 0

end Realizations

end ProbabilityTheory
