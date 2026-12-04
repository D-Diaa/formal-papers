module
public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Stub-Count Configuration Models, Erased-Edge Loss, and Power-Law Order Statistics
Layer 3 formalization of $\mathrm{CM}_n(p)$ and $\mathrm{ECM}_n(p)$ on `Fin n` with i.i.d. stub
counts from `p : PMF ℕ` conditioned on even total stub count: parity conditioning, two-stage and
erased graph probabilities, stub sorting, erased-edge loss, and power-law order statistics.

## Main declarations
`iidStubMeasure`, `evenCondStubMeasure`, `cmProb`, `ecmProb`, `sortedEcmProb`, `orderStatEvent`,
`tendsto_cmProb_erasedEdgeLoss_lt`, `tendsto_evenCondStubMeasure_orderStatEvent`.
-/

@[expose] public section

namespace ProbabilityTheory.ConfigurationModel

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Random Stub-Count Laws and Parity Conditioning -/
/-- The i.i.d. product stub-count law $\mathbb{P}_p^{\otimes n}$ on `Fin n → ℕ`. -/
noncomputable def iidStubMeasure (p : PMF ℕ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ : Fin n ↦ p.toMeasure)
theorem iidStubMeasure_def (p : PMF ℕ) (n : ℕ) :
    iidStubMeasure p n = Measure.pi (fun _ : Fin n ↦ p.toMeasure) := rfl
instance instIsProbabilityMeasureIidStubMeasure (p : PMF ℕ) (n : ℕ) :
    IsProbabilityMeasure (iidStubMeasure p n) := by rw [iidStubMeasure_def]; infer_instance
/-- The even-total-stub-count event $\mathcal{E}_n = \{d \in \mathbb{N}^n : 2 \mid \sum d_i\}$. -/
def evenStubEvent (n : ℕ) : Set (Fin n → ℕ) := {d | Even (degreeSequenceSum d)}
theorem evenStubEvent_def (n : ℕ) :
    evenStubEvent n = {d : Fin n → ℕ | Even (degreeSequenceSum d)} := rfl
@[simp] theorem mem_evenStubEvent {n : ℕ} {d : Fin n → ℕ} :
    d ∈ evenStubEvent n ↔ Even (degreeSequenceSum d) := Iff.rfl
/-- Probability $\rho_n(p) = \mathbb{P}_p^{\otimes n}(\mathcal{E}_n)$ of an even stub sum. -/
noncomputable def evenStubProb (p : PMF ℕ) (n : ℕ) : ℝ :=
  (iidStubMeasure p n).real (evenStubEvent n)
theorem evenStubProb_def (p : PMF ℕ) (n : ℕ) :
    evenStubProb p n = (iidStubMeasure p n).real (evenStubEvent n) := rfl
/-- Parity bias $\beta(p) = \sum_{k=0}^\infty (-1)^k p(k) \in [-1, 1]$. -/
noncomputable def parityBias (p : PMF ℕ) : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * (p k).toReal
theorem parityBias_def (p : PMF ℕ) :
    parityBias p = ∑' k : ℕ, (-1 : ℝ) ^ k * (p k).toReal := rfl
private lemma tendsto_probReal_one_of_compl_zero {μ : ∀ n : ℕ, Measure (Fin n → ℕ)}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) {A : ∀ n : ℕ, Set (Fin n → ℕ)}
    (h : Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1) :=
  (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h :
    Tendsto (fun n ↦ 1 - (μ n).real (A n)ᶜ) atTop (𝓝 1)).congr fun n ↦ by
    have := hμ n; rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, sub_sub_cancel]
/-- Exact even-sum probability formula $\rho_n(p) = \frac{1 + \beta(p)^n}{2}$. -/
theorem evenStubProb_eq (p : PMF ℕ) (n : ℕ) :
    evenStubProb p n = (1 + parityBias p ^ n) / 2 := by
  have hneg : Integrable (fun k : ℕ ↦ (-1 : ℝ) ^ k) p.toMeasure :=
    .of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by simp)
  have hind : (evenStubEvent n).indicator (1 : (Fin n → ℕ) → ℝ) =
      fun d ↦ (1 + ∏ i : Fin n, (-1 : ℝ) ^ (d i)) / 2 := by
    ext d; rw [prod_pow_eq_pow_sum, ← degreeSequenceSum_def]
    by_cases he : Even (degreeSequenceSum d)
    · rw [indicator_of_mem he, Pi.one_apply, he.neg_one_pow]; norm_num
    · rw [indicator_of_notMem he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
  have hbias : ∫ k : ℕ, (-1 : ℝ) ^ k ∂p.toMeasure = parityBias p := by
    rw [p.integral_eq_tsum _ hneg, parityBias_def]
    exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]
  have hint_prod : Integrable (fun d : Fin n → ℕ ↦ ∏ i : Fin n, (-1 : ℝ) ^ (d i))
      (iidStubMeasure p n) := by
    rw [iidStubMeasure_def]; exact Integrable.fintype_prod fun _ ↦ hneg
  rw [evenStubProb_def, ← integral_indicator_one MeasurableSet.of_discrete, hind,
    integral_div 2 _, integral_add (integrable_const 1) hint_prod, integral_const, probReal_univ,
    one_smul, iidStubMeasure_def, integral_fintype_prod_eq_pow (fun k : ℕ ↦ (-1 : ℝ) ^ k),
    Fintype.card_fin, hbias]
/-- Nondegeneracy: positive mass on both an even and an odd integer gives $|\beta(p)| < 1$. -/
theorem abs_parityBias_lt_one_of_exists_even_odd {p : PMF ℕ}
    (heven : ∃ k₁ : ℕ, Even k₁ ∧ 0 < (p k₁).toReal)
    (hodd : ∃ k₂ : ℕ, Odd k₂ ∧ 0 < (p k₂).toReal) : |parityBias p| < 1 := by
  obtain ⟨k₁, hk₁, hp₁⟩ := heven; obtain ⟨k₂, hk₂, hp₂⟩ := hodd
  have hsum_p : Summable (fun k : ℕ ↦ (p k).toReal) := ENNReal.summable_toReal p.tsum_coe_ne_top
  have htsum_p : ∑' k : ℕ, (p k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ p.apply_ne_top k), p.tsum_coe, ENNReal.toReal_one]
  have hsum_b : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * (p k).toReal) :=
    hsum_p.of_norm_bounded fun k ↦ by simp [abs_of_nonneg ENNReal.toReal_nonneg]
  rw [parityBias_def, abs_lt]; constructor
  · simpa [tsum_neg, htsum_p] using Summable.tsum_lt_tsum (i := k₁) (fun k ↦ by
      rcases Nat.even_or_odd k with hk | hk <;> rw [hk.neg_one_pow] <;>
        linarith [ENNReal.toReal_nonneg (a := p k)])
      (by rw [hk₁.neg_one_pow]; linarith) hsum_p.neg hsum_b
  · simpa [htsum_p] using Summable.tsum_lt_tsum (i := k₂) (fun k ↦ by
      rcases Nat.even_or_odd k with hk | hk <;> rw [hk.neg_one_pow] <;>
        linarith [ENNReal.toReal_nonneg (a := p k)])
      (by rw [hk₂.neg_one_pow]; linarith) hsum_b hsum_p
/-- Positivity of $\rho_n(p)$ whenever $|\beta(p)| < 1$. -/
theorem evenStubProb_pos {p : PMF ℕ} (hβ : |parityBias p| < 1) (n : ℕ) :
    0 < evenStubProb p n := by
  rw [evenStubProb_eq]; rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · linarith [(abs_lt.mp (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hβ hn :
      |parityBias p ^ n| < 1)).1]
/-- Convergence $\lim_{n \to \infty} \rho_n(p) = 1 / 2$ whenever $|\beta(p)| < 1$. -/
theorem tendsto_evenStubProb {p : PMF ℕ} (hβ : |parityBias p| < 1) :
    Tendsto (evenStubProb p) atTop (𝓝 (1 / 2 : ℝ)) :=
  (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hβ)).div_const 2 :
    Tendsto (fun n : ℕ ↦ (1 + parityBias p ^ n) / 2) atTop (𝓝 (1 / 2 : ℝ))).congr
    fun n ↦ (evenStubProb_eq p n).symm
/-- Even-conditioned stub-count measure $\mathbb{P}_{p,n}^{\mathrm{even}}$ on `Fin n → ℕ`. -/
noncomputable def evenCondStubMeasure (p : PMF ℕ) (n : ℕ) : Measure (Fin n → ℕ) :=
  (iidStubMeasure p n)[|evenStubEvent n]
theorem evenCondStubMeasure_def (p : PMF ℕ) (n : ℕ) :
    evenCondStubMeasure p n = (iidStubMeasure p n)[|evenStubEvent n] := rfl
instance instIsFiniteMeasureEvenCondStubMeasure (p : PMF ℕ) (n : ℕ) :
    IsFiniteMeasure (evenCondStubMeasure p n) := by rw [evenCondStubMeasure_def]; infer_instance
private lemma iidStubMeasure_evenStubEvent_ne_zero {p : PMF ℕ} {n : ℕ}
    (hpos : 0 < evenStubProb p n) : iidStubMeasure p n (evenStubEvent n) ≠ 0 := fun h0 ↦ by
  rw [evenStubProb_def, measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
/-- Whenever $\rho_n(p) > 0$, `evenCondStubMeasure p n` is a probability measure. -/
theorem isProbabilityMeasure_evenCondStubMeasure {p : PMF ℕ} {n : ℕ}
    (hpos : 0 < evenStubProb p n) : IsProbabilityMeasure (evenCondStubMeasure p n) :=
  cond_isProbabilityMeasure (iidStubMeasure_evenStubEvent_ne_zero hpos)
/-- Event-probability domination: $\mathbb{P}_{p,n}^{\mathrm{even}}(A) \le \rho_n(p)^{-1}
\mathbb{P}_p^{\otimes n}(A)$. -/
theorem evenCondStubMeasure_real_le {p : PMF ℕ} {n : ℕ} (hpos : 0 < evenStubProb p n)
    (A : Set (Fin n → ℕ)) :
    (evenCondStubMeasure p n).real A ≤ (evenStubProb p n)⁻¹ * (iidStubMeasure p n).real A := by
  rw [evenCondStubMeasure_def, measureReal_def, cond_apply MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← evenStubProb_def,
    ← measureReal_def]
  exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right) (inv_nonneg.mpr hpos.le)
/-- Expectation domination for nonnegative functions. -/
theorem integral_evenCondStubMeasure_le {p : PMF ℕ} {n : ℕ} (hpos : 0 < evenStubProb p n)
    {g : (Fin n → ℕ) → ℝ} (hg_nn : ∀ d, 0 ≤ g d)
    (hg_int : Integrable g (iidStubMeasure p n)) :
    ∫ d, g d ∂(evenCondStubMeasure p n) ≤
      (evenStubProb p n)⁻¹ * ∫ d, g d ∂(iidStubMeasure p n) := by
  rw [evenCondStubMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, ← evenStubProb_def, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg_int (ae_of_all _ hg_nn))
    (inv_nonneg.mpr hpos.le)
/-- High-probability transfer from $\mathbb{P}_p^{\otimes n}$ to
$\mathbb{P}_{p,n}^{\mathrm{even}}$ whenever $|\beta(p)| < 1$. -/
theorem tendsto_evenCondStubMeasure_one_of_iid {p : PMF ℕ} (hβ : |parityBias p| < 1)
    {A : ∀ n : ℕ, Set (Fin n → ℕ)}
    (hA : Tendsto (fun n ↦ (iidStubMeasure p n).real (A n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (evenCondStubMeasure p n).real (A n)) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun n ↦ (iidStubMeasure p n).real (A n)ᶜ) atTop (𝓝 0) :=
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hA :
      Tendsto (fun n ↦ 1 - (iidStubMeasure p n).real (A n)) atTop (𝓝 0)).congr fun n ↦
      (probReal_compl_eq_one_sub MeasurableSet.of_discrete).symm
  have hprod : Tendsto (fun n ↦ (evenStubProb p n)⁻¹ * (iidStubMeasure p n).real (A n)ᶜ)
      atTop (𝓝 0) := by
    simpa using ((tendsto_evenStubProb hβ).inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)).mul hcompl
  exact tendsto_probReal_one_of_compl_zero
    (fun n ↦ isProbabilityMeasure_evenCondStubMeasure (evenStubProb_pos hβ n))
    (squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ evenCondStubMeasure_real_le (evenStubProb_pos hβ n) (A n)ᶜ) hprod)

/-! ### 2. Two-Stage Configuration Model, Erased Graph, and Canonical Sorting -/
/-- Two-stage configuration model probability $\mathbb{P}_{\mathrm{CM}_n(p)}(P)$. -/
noncomputable def cmProb (p : PMF ℕ) (n : ℕ)
    (P : ∀ d : Fin n → ℕ, Configuration d → Prop) [∀ d, DecidablePred (P d)] : ℝ :=
  ∫ d, configProb d (P d) ∂(evenCondStubMeasure p n)
theorem cmProb_def (p : PMF ℕ) (n : ℕ)
    (P : ∀ d : Fin n → ℕ, Configuration d → Prop) [∀ d, DecidablePred (P d)] :
    cmProb p n P = ∫ d, configProb d (P d) ∂(evenCondStubMeasure p n) := rfl
private lemma configProb_congr_iff {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    {P Q : Configuration d → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ C, P C ↔ Q C) : configProb d P = configProb d Q := by
  rw [configProb_def, configProb_def, show univ.filter P = univ.filter Q by ext C; simp [h C]]
private lemma integrable_configProb (p : PMF ℕ) (n : ℕ)
    (P : ∀ d : Fin n → ℕ, Configuration d → Prop) [∀ d, DecidablePred (P d)] :
    Integrable (fun d : Fin n → ℕ ↦ configProb d (P d)) (evenCondStubMeasure p n) :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun d ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (configProb_nonneg d _)]; exact configProb_le_one d _)
/-- `cmProb` is always nonnegative. -/
theorem cmProb_nonneg (p : PMF ℕ) (n : ℕ)
    (P : ∀ d : Fin n → ℕ, Configuration d → Prop) [∀ d, DecidablePred (P d)] :
    0 ≤ cmProb p n P := integral_nonneg fun d ↦ configProb_nonneg d (P d)
/-- `cmProb` is always at most `1`. -/
theorem cmProb_le_one (p : PMF ℕ) (n : ℕ)
    (P : ∀ d : Fin n → ℕ, Configuration d → Prop) [∀ d, DecidablePred (P d)] :
    cmProb p n P ≤ 1 := by
  rw [cmProb_def]
  have hle := integral_mono (integrable_configProb p n P) (integrable_const (1 : ℝ))
    fun d ↦ configProb_le_one d (P d)
  rw [integral_const, smul_eq_mul, mul_one] at hle
  refine hle.trans ?_; rw [evenCondStubMeasure_def]
  rcases eq_zero_or_isProbabilityMeasure ((iidStubMeasure p n)[|evenStubEvent n]) with h0 | _
  · rw [h0, measureReal_zero_apply]; norm_num
  · rw [probReal_univ]
/-- Monotonicity of `cmProb` with respect to event implication. -/
theorem cmProb_mono {p : PMF ℕ} {n : ℕ} {P Q : ∀ d : Fin n → ℕ, Configuration d → Prop}
    [∀ d, DecidablePred (P d)] [∀ d, DecidablePred (Q d)]
    (hPQ : ∀ d C, P d C → Q d C) : cmProb p n P ≤ cmProb p n Q :=
  integral_mono (integrable_configProb p n P) (integrable_configProb p n Q)
    fun d ↦ configProb_mono (hPQ d)
/-- Finite union bound for `cmProb`. -/
theorem cmProb_union_le (p : PMF ℕ) (n : ℕ)
    (P Q : ∀ d : Fin n → ℕ, Configuration d → Prop)
    [∀ d, DecidablePred (P d)] [∀ d, DecidablePred (Q d)] :
    cmProb p n (fun d C ↦ P d C ∨ Q d C) ≤ cmProb p n P + cmProb p n Q := by
  rw [cmProb_def, cmProb_def, cmProb_def,
    ← integral_add (integrable_configProb p n P) (integrable_configProb p n Q)]
  exact integral_mono (integrable_configProb p n _)
    ((integrable_configProb p n P).add (integrable_configProb p n Q))
    fun d ↦ configProb_union_le d (P d) (Q d)
/-- Complement law for `cmProb` whenever $\rho_n(p) > 0$. -/
theorem cmProb_compl {p : PMF ℕ} {n : ℕ} (hpos : 0 < evenStubProb p n)
    (P : ∀ d : Fin n → ℕ, Configuration d → Prop) [∀ d, DecidablePred (P d)] :
    cmProb p n (fun d C ↦ ¬ P d C) = 1 - cmProb p n P := by
  have := isProbabilityMeasure_evenCondStubMeasure hpos
  have hae : (fun d : Fin n → ℕ ↦ configProb d (fun C ↦ ¬ P d C))
      =ᵐ[evenCondStubMeasure p n] fun d ↦ 1 - configProb d (P d) := by
    rw [evenCondStubMeasure_def]
    exact (ae_cond_mem MeasurableSet.of_discrete).mono fun d hd ↦
      configProb_compl d (P d) (Configuration.nonempty_of_even hd)
  rw [cmProb_def, integral_congr_ae hae,
    integral_sub (integrable_const 1) (integrable_configProb p n P),
    integral_const, probReal_univ, one_smul, cmProb_def]
/-- Conditioning-on-stub-event convergence criterion for `cmProb`. -/
theorem tendsto_cmProb_one_of_cond_event {p : PMF ℕ}
    {P : ∀ n : ℕ, ∀ d : Fin n → ℕ, Configuration d → Prop}
    [∀ n d, DecidablePred (P n d)] {A : ∀ n : ℕ, Set (Fin n → ℕ)} {c : ℕ → ℝ}
    (hA : Tendsto (fun n ↦ (evenCondStubMeasure p n).real (A n)) atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 1))
    (hbound : ∀ᶠ n in atTop,
      ∀ d ∈ A n, Even (degreeSequenceSum d) → c n ≤ configProb d (P n d)) :
    Tendsto (fun n ↦ cmProb p n (P n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hc.mul hA) tendsto_const_nhds
    ?_ (Eventually.of_forall fun n ↦ cmProb_le_one p n _)
  filter_upwards [hbound, hc.eventually (Ici_mem_nhds zero_lt_one)] with n hbn _
  rw [cmProb_def, mul_comm (c n) ((evenCondStubMeasure p n).real (A n)), ← smul_eq_mul,
    ← integral_indicator_const _ MeasurableSet.of_discrete]
  refine integral_mono_ae ((integrable_const (c n)).indicator MeasurableSet.of_discrete)
    (integrable_configProb p n (P n)) ?_
  rw [evenCondStubMeasure_def]
  exact (ae_cond_mem MeasurableSet.of_discrete).mono fun d hd ↦ by
    by_cases hdA : d ∈ A n
    · rw [Set.indicator_of_mem hdA]; exact hbn d hdA hd
    · rw [Set.indicator_of_notMem hdA]; exact configProb_nonneg d (P n d)
/-- Uniform almost-sure stub lower-bound criterion for `cmProb`. -/
theorem tendsto_cmProb_one_of_ae_stub_tendsto {p : PMF ℕ} (hβ : |parityBias p| < 1)
    {P : ∀ n : ℕ, ∀ d : Fin n → ℕ, Configuration d → Prop}
    [∀ n d, DecidablePred (P n d)] {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1))
    (hae : ∀ᶠ n in atTop, ∀ᵐ d ∂(evenCondStubMeasure p n), c n ≤ configProb d (P n d)) :
    Tendsto (fun n ↦ cmProb p n (P n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ cmProb_le_one p n _)
  filter_upwards [hae] with n hn
  have := isProbabilityMeasure_evenCondStubMeasure (evenStubProb_pos hβ n)
  rw [cmProb_def, show c n = ∫ _ : Fin n → ℕ, c n ∂(evenCondStubMeasure p n) by
    rw [integral_const, probReal_univ, one_smul]]
  exact integral_mono_ae (integrable_const (c n)) (integrable_configProb p n (P n)) hn
/-- Erased configuration model probability $\mathbb{P}_{\mathrm{ECM}_n(p)}(E)$ of `E`. -/
noncomputable def ecmProb (p : PMF ℕ) (n : ℕ)
    (E : SimpleGraph (Fin n) → Prop) [DecidablePred E] : ℝ :=
  cmProb p n (fun _ C ↦ E C.toSimpleGraph)
theorem ecmProb_def (p : PMF ℕ) (n : ℕ) (E : SimpleGraph (Fin n) → Prop) [DecidablePred E] :
    ecmProb p n E = cmProb p n (fun _ C ↦ E C.toSimpleGraph) := rfl
/-- Canonical vertex permutation `Fin n ≃ Fin n` mapping rank `i` to the `i`-th largest stub. -/
def sortStubEquiv {n : ℕ} (d : Fin n → ℕ) : Fin n ≃ Fin n := Tuple.sortDesc d
theorem sortStubEquiv_def {n : ℕ} (d : Fin n → ℕ) : sortStubEquiv d = Tuple.sortDesc d := rfl
/-- Non-increasing sorted stub-count sequence $(D_{(1)}, \dots, D_{(n)})$ indexed by `Fin n`. -/
def sortedStubs {n : ℕ} (d : Fin n → ℕ) : Fin n → ℕ := d ∘ sortStubEquiv d
theorem sortedStubs_def {n : ℕ} (d : Fin n → ℕ) : sortedStubs d = d ∘ sortStubEquiv d := rfl
@[simp] theorem sortedStubs_apply {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    sortedStubs d i = d (sortStubEquiv d i) := rfl
/-- `sortedStubs d` is antitone: $D_{(1)} \ge D_{(2)} \ge \dots \ge D_{(n)}$. -/
theorem antitone_sortedStubs {n : ℕ} (d : Fin n → ℕ) : Antitone (sortedStubs d) :=
  Tuple.antitone_sortDesc d
/-- Sorting stub counts preserves the total stub sum. -/
@[simp] theorem degreeSequenceSum_sortedStubs {n : ℕ} (d : Fin n → ℕ) :
    degreeSequenceSum (sortedStubs d) = degreeSequenceSum d := by
  rw [degreeSequenceSum_def, degreeSequenceSum_def]; exact Equiv.sum_comp (sortStubEquiv d) d
/-- Relabeling vertices along `e : W ≃ V` induces a bijection `Stub d ≃ Stub (d ∘ e)`. -/
def stubRelabelEquiv {V W : Type*} (d : V → ℕ) (e : W ≃ V) : Stub d ≃ Stub (d ∘ e) where
  toFun x := ⟨e.symm x.1, ⟨x.2.1, by simp [x.2.2]⟩⟩
  invFun y := ⟨e y.1, y.2⟩
  left_inv := fun ⟨v, ⟨_, _⟩⟩ ↦
    Sigma.ext (e.apply_symm_apply v) ((Fin.heq_ext_iff (by simp)).mpr rfl)
  right_inv := fun ⟨w, ⟨_, _⟩⟩ ↦
    Sigma.ext (e.symm_apply_apply w) ((Fin.heq_ext_iff (by simp)).mpr rfl)
@[simp] theorem stubRelabelEquiv_fst {V W : Type*} (d : V → ℕ) (e : W ≃ V) (x : Stub d) :
    (stubRelabelEquiv d e x).1 = e.symm x.1 := rfl
@[simp] theorem stubRelabelEquiv_symm_fst {V W : Type*} (d : V → ℕ) (e : W ≃ V)
    (y : Stub (d ∘ e)) : ((stubRelabelEquiv d e).symm y).1 = e y.1 := rfl
/-- Conjugating fixed-point-free involutions along an arbitrary bijection `τ : α ≃ β`. -/
def FixedPointFreeInvolution.conjEquiv {α β : Type*} (τ : α ≃ β) :
    FixedPointFreeInvolution α ≃ FixedPointFreeInvolution β where
  toFun σ := FixedPointFreeInvolution.ofFun (fun b ↦ τ (σ (τ.symm b))) (fun b ↦ by simp)
    (fun b h ↦ σ.apply_ne_self (τ.symm b) (τ.injective (h.trans (τ.apply_symm_apply b).symm)))
  invFun σ' := FixedPointFreeInvolution.ofFun (fun a ↦ τ.symm (σ' (τ a))) (fun a ↦ by simp)
    (fun a h ↦ σ'.apply_ne_self (τ a)
      (τ.symm.injective (h.trans (τ.symm_apply_apply a).symm)))
  left_inv _ := FixedPointFreeInvolution.ext fun _ ↦ by
    simp [FixedPointFreeInvolution.ofFun_apply]
  right_inv _ := FixedPointFreeInvolution.ext fun _ ↦ by
    simp [FixedPointFreeInvolution.ofFun_apply]
@[simp] theorem FixedPointFreeInvolution.conjEquiv_apply {α β : Type*} (τ : α ≃ β)
    (σ : FixedPointFreeInvolution α) (b : β) :
    FixedPointFreeInvolution.conjEquiv τ σ b = τ (σ (τ.symm b)) := rfl

namespace Configuration
/-- Relabeling along `e : W ≃ V` induces `Configuration d ≃ Configuration (d ∘ e)`. -/
def relabelEquiv {V W : Type*} (d : V → ℕ) (e : W ≃ V) :
    Configuration d ≃ Configuration (d ∘ e) :=
  FixedPointFreeInvolution.conjEquiv (stubRelabelEquiv d e)
@[simp] theorem relabelEquiv_apply {V W : Type*} (d : V → ℕ) (e : W ≃ V)
    (C : Configuration d) (y : Stub (d ∘ e)) :
    relabelEquiv d e C y = stubRelabelEquiv d e (C ((stubRelabelEquiv d e).symm y)) := rfl
/-- Relabeling a configuration commutes with passing to the erased simple graph via `comap`. -/
theorem toSimpleGraph_relabelEquiv {V W : Type*} (d : V → ℕ) (e : W ≃ V)
    (C : Configuration d) :
    (relabelEquiv d e C).toSimpleGraph = C.toSimpleGraph.comap e := by
  ext u v; simp only [toSimpleGraph_adj, SimpleGraph.comap_adj, ne_eq, e.injective.eq_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨s, by
        simpa [relabelEquiv_apply, stubRelabelEquiv] using congrArg e hs⟩,
     fun ⟨s, hs⟩ ↦ ⟨s, by simp [relabelEquiv_apply, stubRelabelEquiv, hs]⟩⟩
/-- The erased simple graph of `C` relabeled in non-increasing stub-count order. -/
def toSortedSimpleGraph {n : ℕ} {d : Fin n → ℕ} (C : Configuration d) : SimpleGraph (Fin n) :=
  C.toSimpleGraph.comap (sortStubEquiv d)
theorem toSortedSimpleGraph_def {n : ℕ} {d : Fin n → ℕ} (C : Configuration d) :
    C.toSortedSimpleGraph = C.toSimpleGraph.comap (sortStubEquiv d) := rfl
/-- Canonical graph isomorphism between `C.toSortedSimpleGraph` and `C.toSimpleGraph`. -/
def toSortedSimpleGraphIso {n : ℕ} {d : Fin n → ℕ} (C : Configuration d) :
    C.toSortedSimpleGraph ≃g C.toSimpleGraph :=
  SimpleGraph.Iso.comap (sortStubEquiv d) C.toSimpleGraph
/-- `C.toSortedSimpleGraph` equals the erased simple graph of the relabeled configuration. -/
theorem toSortedSimpleGraph_eq_toSimpleGraph_relabel {n : ℕ} {d : Fin n → ℕ}
    (C : Configuration d) :
    C.toSortedSimpleGraph = (relabelEquiv d (sortStubEquiv d) C).toSimpleGraph :=
  (toSimpleGraph_relabelEquiv d (sortStubEquiv d) C).symm
end Configuration
private lemma configProb_eq_of_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {d : V → ℕ} {d' : W → ℕ}
    (e : Configuration d ≃ Configuration d')
    {P : Configuration d → Prop} {Q : Configuration d' → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ C, P C ↔ Q (e C)) :
    configProb d P = configProb d' Q := by
  rw [configProb_def, configProb_def, Fintype.card_congr e]; congr 2
  exact Finset.card_bij (fun C _ ↦ e C)
    (fun C hC ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hPQ C).mp (Finset.mem_filter.mp hC).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun C' hC' ↦ ⟨e.symm C', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hPQ (e.symm C')).mpr (by simpa using (Finset.mem_filter.mp hC').2)⟩,
      e.apply_symm_apply C'⟩)
/-- Relabeling along `sortStubEquiv d` turns `toSortedSimpleGraph` into `toSimpleGraph` on
`sortedStubs d`. -/
theorem configProb_toSortedSimpleGraph_eq {n : ℕ} (d : Fin n → ℕ)
    (E : SimpleGraph (Fin n) → Prop) [DecidablePred E] :
    configProb d (fun C ↦ E C.toSortedSimpleGraph) =
      configProb (sortedStubs d) (fun C' ↦ E C'.toSimpleGraph) := by
  rw [sortedStubs_def]
  exact configProb_eq_of_equiv (Configuration.relabelEquiv d (sortStubEquiv d)) fun C ↦ by
    rw [Configuration.toSortedSimpleGraph_eq_toSimpleGraph_relabel C]
/-- Erased configuration model probability for graphs relabeled in non-increasing stub order. -/
noncomputable def sortedEcmProb (p : PMF ℕ) (n : ℕ)
    (E : SimpleGraph (Fin n) → Prop) [DecidablePred E] : ℝ :=
  cmProb p n (fun _ C ↦ E C.toSortedSimpleGraph)
theorem sortedEcmProb_def (p : PMF ℕ) (n : ℕ)
    (E : SimpleGraph (Fin n) → Prop) [DecidablePred E] :
    sortedEcmProb p n E = cmProb p n (fun _ C ↦ E C.toSortedSimpleGraph) := rfl
/-- For any isomorphism-invariant graph property `E`, `sortedEcmProb p n E = ecmProb p n E`. -/
theorem sortedEcmProb_eq_ecmProb_of_iso (p : PMF ℕ) (n : ℕ)
    (E : SimpleGraph (Fin n) → Prop) [DecidablePred E]
    (hE : ∀ {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) → (E G ↔ E H)) :
    sortedEcmProb p n E = ecmProb p n E :=
  integral_congr_ae (ae_of_all _ fun d ↦
    configProb_congr_iff d fun C ↦ hE ⟨C.toSortedSimpleGraphIso⟩)

/-! ### 3. Deterministic Multi-or-Loop Stub Bound and Sublinear Erased-Edge Loss -/
private lemma card_pair_stub_eq {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) {x y : Stub d} (hxy : x ≠ y) :
    configProb d (fun C ↦ C x = y) = 1 / ((degreeSequenceSum d : ℝ) - 1) := by
  rw [configProb_pair_eq hd hxy, hd]; push_cast; rfl
private lemma configProb_two_pairs_eq {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (hm : 2 ≤ m)
    {x₁ x₂ y₁ y₂ : Stub d} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h11 : x₁ ≠ y₁) (h12 : x₁ ≠ y₂) (h21 : x₂ ≠ y₁) (h22 : x₂ ≠ y₂) :
    configProb d (fun C ↦ C x₁ = y₁ ∧ C x₂ = y₂) =
      1 / (((degreeSequenceSum d : ℝ) - 1) * ((degreeSequenceSum d : ℝ) - 3)) := by
  let f : Fin 2 → Stub d × Stub d := fun k ↦ if k = 0 then (x₁, y₁) else (x₂, y₂)
  have hf : Function.Injective (pairEndpoints f) := by
    rw [injective_pairEndpoints_iff]
    refine ⟨?_, ?_, ?_⟩ <;> (intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f])
  calc configProb d (fun C ↦ C x₁ = y₁ ∧ C x₂ = y₂)
      = @configProb V _ _ d (fun C ↦ ∀ i : Fin 2, C (f i).1 = (f i).2)
          (fun _ ↦ Fintype.decidableForallFintype) :=
        @configProb_congr_iff V _ _ d _ _ _ (fun _ ↦ Fintype.decidableForallFintype) fun C ↦
          ⟨fun h i ↦ by fin_cases i <;> simp [h, f],
           fun h ↦ ⟨by simpa [f] using h 0, by simpa [f] using h 1⟩⟩
    _ = (∏ i ∈ Finset.Icc 1 (Fintype.card (Fin 2)), (2 * (m : ℝ) - 2 * (i : ℝ) + 1))⁻¹ :=
        configProb_prescribed_pairs_eq hd (by simpa using hm) f hf
    _ = 1 / (((degreeSequenceSum d : ℝ) - 1) * ((degreeSequenceSum d : ℝ) - 3)) := by
        rw [Fintype.card_fin, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
          Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hd]
        push_cast; rw [one_div]; congr 1; ring
private lemma configProb_isLostStub_self_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (x : Stub d) :
    configProb d (fun C ↦ (C x).1 = x.1) ≤
      ((d x.1 - 1 : ℕ) : ℝ) / ((degreeSequenceSum d : ℝ) - 1) := by
  let S1 : Finset (Fin (d x.1)) := Finset.univ.erase x.2
  refine ((configProb_mono fun C hC ↦ by
      rcases hCx : C x with ⟨w, t⟩; rw [hCx] at hC; change w = x.1 at hC; subst hC
      exact ⟨t, Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; exact C.apply_ne_self x hCx,
        Finset.mem_univ _⟩, rfl⟩).trans
      (configProb_biUnion_le S1 d (fun s C ↦ C x = ⟨x.1, s⟩))).trans_eq ?_
  have hsum : ∑ s ∈ S1, configProb d (fun C ↦ C x = ⟨x.1, s⟩) =
      ∑ _s ∈ S1, (1 / ((degreeSequenceSum d : ℝ) - 1)) :=
    Finset.sum_congr rfl fun s hs ↦ card_pair_stub_eq (x := x) (y := ⟨x.1, s⟩) hd fun hEq ↦
      (Finset.ne_of_mem_erase hs) (eq_of_heq (Sigma.ext_iff.mp hEq).2).symm
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x.2),
    Finset.card_univ, Fintype.card_fin, mul_one_div]
private lemma configProb_isLostStub_high_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (x : Stub d) (M : ℕ) :
    configProb d (fun C ↦ (C x).1 ≠ x.1 ∧ M < d (C x).1) ≤
      (∑ u ∈ Finset.univ.filter (fun u : V ↦ u ≠ x.1 ∧ M < d u), (d u : ℝ)) /
        ((degreeSequenceSum d : ℝ) - 1) := by
  let U : Finset V := Finset.univ.filter (fun u : V ↦ u ≠ x.1 ∧ M < d u)
  let S2 : Finset (Stub d) := Finset.univ.filter (fun y : Stub d ↦ y.1 ∈ U)
  refine ((configProb_mono fun C hC ↦ ⟨C x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.1, hC.2⟩⟩,
      rfl⟩).trans (configProb_biUnion_le S2 d (fun y C ↦ C x = y))).trans_eq ?_
  have hsum : ∑ y ∈ S2, configProb d (fun C ↦ C x = y) =
      ∑ _y ∈ S2, (1 / ((degreeSequenceSum d : ℝ) - 1)) :=
    Finset.sum_congr rfl fun y hy ↦ card_pair_stub_eq (x := x) (y := y) hd fun hEq ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2.1 (congrArg Sigma.fst hEq).symm
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div, card_filter_stub_fst_mem d U, Nat.cast_sum]
private def lowParallelTriples {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (x : Stub d) (M : ℕ) : Finset (Fin (d x.1) × Stub d × Stub d) :=
  (Finset.univ.erase x.2) ×ˢ
    (((Finset.univ.filter (fun y : Stub d ↦ y.1 ≠ x.1 ∧ d y.1 ≤ M)) ×ˢ
      (Finset.univ.filter (fun y : Stub d ↦ y.1 ≠ x.1 ∧ d y.1 ≤ M))).filter
      (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2))
private lemma card_lowParallelTriples_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (x : Stub d) (M : ℕ) :
    #(lowParallelTriples d x M) ≤ (d x.1 - 1) * (M * degreeSequenceSum d) := by
  let Ulow : Finset V := univ.filter (fun u : V ↦ u ≠ x.1 ∧ d u ≤ M)
  let P := ((univ.filter (fun y : Stub d ↦ y.1 ≠ x.1 ∧ d y.1 ≤ M)) ×ˢ
    (univ.filter (fun y : Stub d ↦ y.1 ≠ x.1 ∧ d y.1 ≤ M))).filter
    (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)
  let box : V → Finset (Stub d × Stub d) := fun u ↦
    (Finset.univ.image (fun t : Fin (d u) ↦ (⟨u, t⟩ : Stub d))) ×ˢ
      (Finset.univ.image (fun t : Fin (d u) ↦ (⟨u, t⟩ : Stub d)))
  have hsub : P ⊆ Ulow.biUnion box := fun ⟨⟨u₁, s₁⟩, ⟨u₂, s₂⟩⟩ hy ↦ by
    simp only [P, mem_filter, mem_product, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨⟨hu1, _⟩, h12, _⟩; subst h12
    exact Finset.mem_biUnion.mpr ⟨u₁, mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩,
      mem_product.mpr ⟨mem_image.mpr ⟨s₁, Finset.mem_univ _, rfl⟩,
        mem_image.mpr ⟨s₂, Finset.mem_univ _, rfl⟩⟩⟩
  have hbox : ∀ u : V, #(box u) = d u * d u := fun u ↦ by
    rw [card_product, Finset.card_image_of_injective _
      (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2), card_univ, Fintype.card_fin]
  have hP_le : #P ≤ M * degreeSequenceSum d :=
    ((Finset.card_le_card hsub).trans card_biUnion_le).trans_eq (sum_congr rfl fun u _ ↦
      hbox u) |>.trans ((sum_le_sum fun u hu ↦ Nat.mul_le_mul_right (d u)
        (mem_filter.mp hu).2.2).trans_eq (mul_sum ..).symm |>.trans
          (Nat.mul_le_mul_left M (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)))
  rw [lowParallelTriples, card_product, card_erase_of_mem (Finset.mem_univ x.2), card_univ,
    Fintype.card_fin]; exact Nat.mul_le_mul_left _ hP_le
private lemma configProb_isLostStub_low_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {m : ℕ} (hd : degreeSequenceSum d = 2 * m) (hm2 : 2 ≤ m)
    (hL4 : 4 ≤ degreeSequenceSum d) (x : Stub d) (M : ℕ) :
    configProb d (fun C ↦ (C x).1 ≠ x.1 ∧ d (C x).1 ≤ M ∧
        ∃ s' : Fin (d x.1), s' ≠ x.2 ∧ (C ⟨x.1, s'⟩).1 = (C x).1) ≤
      (M : ℝ) * ((d x.1 - 1 : ℕ) : ℝ) * (degreeSequenceSum d : ℝ) /
        (((degreeSequenceSum d : ℝ) - 1) * ((degreeSequenceSum d : ℝ) - 3)) := by
  have hL4r : (4 : ℝ) ≤ (degreeSequenceSum d : ℝ) := by exact_mod_cast hL4
  have hcard : (#(lowParallelTriples d x M) : ℝ) ≤
      ((d x.1 - 1 : ℕ) : ℝ) * ((M : ℝ) * (degreeSequenceSum d : ℝ)) := by
    exact_mod_cast card_lowParallelTriples_le d x M
  have hmono := configProb_mono (d := d)
    (P := fun C ↦ (C x).1 ≠ x.1 ∧ d (C x).1 ≤ M ∧
      ∃ s' : Fin (d x.1), s' ≠ x.2 ∧ (C ⟨x.1, s'⟩).1 = (C x).1)
    (Q := fun C ↦ ∃ t ∈ lowParallelTriples d x M, C x = t.2.1 ∧ C ⟨x.1, t.1⟩ = t.2.2)
    fun C ⟨hux, hdM, s', hs', hpar⟩ ↦
      ⟨(s', C x, C ⟨x.1, s'⟩), mem_product.mpr ⟨mem_erase.mpr ⟨hs', Finset.mem_univ _⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨Finset.mem_univ _, hux, hdM⟩,
        mem_filter.mpr ⟨Finset.mem_univ _, hpar.symm ▸ hux, hpar.symm ▸ hdM⟩⟩, hpar.symm,
        fun h ↦ hs' (eq_of_heq (Sigma.ext_iff.mp (C.injective h)).2).symm⟩⟩, rfl, rfl⟩
  have hterm : ∀ t ∈ lowParallelTriples d x M,
      configProb d (fun C ↦ C x = t.2.1 ∧ C ⟨x.1, t.1⟩ = t.2.2) =
        1 / (((degreeSequenceSum d : ℝ) - 1) * ((degreeSequenceSum d : ℝ) - 3)) := by
    rintro ⟨s', y₁, y₂⟩ ht
    rw [lowParallelTriples, mem_product, mem_filter, mem_product] at ht
    obtain ⟨hs', ⟨hy1, hy2⟩, _, hne_y⟩ := ht
    have h1 := (mem_filter.mp hy1).2.1; have h2 := (mem_filter.mp hy2).2.1
    exact configProb_two_pairs_eq hd hm2
      (fun h ↦ (ne_of_mem_erase hs') (eq_of_heq (Sigma.ext_iff.mp h).2).symm) hne_y
      (fun h ↦ h1 (congrArg Sigma.fst h).symm) (fun h ↦ h2 (congrArg Sigma.fst h).symm)
      (fun h ↦ h1 (congrArg Sigma.fst h).symm) (fun h ↦ h2 (congrArg Sigma.fst h).symm)
  exact ((hmono.trans (configProb_biUnion_le _ d _)).trans_eq
    (by rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div])).trans
    (div_le_div_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith)))
/-- Deterministic multi-or-loop stub probability bound for even total stub count $L \ge 4$. -/
theorem configProb_isLostStub_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (heven : Even (degreeSequenceSum d)) (hL4 : 4 ≤ degreeSequenceSum d)
    (x : Stub d) (M : ℕ) :
    configProb d (fun C ↦ C.isLostStub x) ≤
      ((d x.1 - 1 : ℕ) : ℝ) / ((degreeSequenceSum d : ℝ) - 1) +
        (∑ u ∈ Finset.univ.filter (fun u : V ↦ u ≠ x.1 ∧ M < d u), (d u : ℝ)) /
          ((degreeSequenceSum d : ℝ) - 1) +
        (M : ℝ) * ((d x.1 - 1 : ℕ) : ℝ) * (degreeSequenceSum d : ℝ) /
          (((degreeSequenceSum d : ℝ) - 1) * ((degreeSequenceSum d : ℝ) - 3)) := by
  obtain ⟨m, hm⟩ := heven; have hd : degreeSequenceSum d = 2 * m := by omega
  have h1 := configProb_isLostStub_self_le hd x; have h2 := configProb_isLostStub_high_le hd x M
  have h3 := configProb_isLostStub_low_le hd (by omega) hL4 x M
  let P1 : Configuration d → Prop := fun C ↦ (C x).1 = x.1
  let P2 : Configuration d → Prop := fun C ↦ (C x).1 ≠ x.1 ∧ M < d (C x).1
  let P3 : Configuration d → Prop := fun C ↦ (C x).1 ≠ x.1 ∧ d (C x).1 ≤ M ∧
    ∃ s' : Fin (d x.1), s' ≠ x.2 ∧ (C ⟨x.1, s'⟩).1 = (C x).1
  have hmono : configProb d (fun C ↦ C.isLostStub x) ≤
      configProb d (fun C ↦ P1 C ∨ (P2 C ∨ P3 C)) := configProb_mono fun C hC ↦ by
    by_cases hc1 : (C x).1 = x.1
    · exact Or.inl hc1
    · by_cases hc2 : M < d (C x).1
      · exact Or.inr (Or.inl ⟨hc1, hc2⟩)
      · exact Or.inr (Or.inr ⟨hc1, Nat.le_of_not_lt hc2, hC.resolve_left hc1⟩)
  have hprob_le : configProb d (fun C ↦ C.isLostStub x) ≤
      configProb d P1 + (configProb d P2 + configProb d P3) := hmono.trans
    ((configProb_union_le d P1 _).trans (add_le_add le_rfl (configProb_union_le d P2 P3)))
  linarith
/-- Expected erased-edge loss $\mathbb{E}_{\mathrm{CM}_n(p)}[R_n]$ under $\mathrm{CM}_n(p)$. -/
noncomputable def expectedErasedEdgeLoss (p : PMF ℕ) (n : ℕ) : ℝ :=
  ∫ d, (∑ C : Configuration d, (C.erasedEdgeLoss : ℝ)) /
    (Fintype.card (Configuration d) : ℝ) ∂(evenCondStubMeasure p n)
theorem expectedErasedEdgeLoss_def (p : PMF ℕ) (n : ℕ) :
    expectedErasedEdgeLoss p n =
      ∫ d, (∑ C : Configuration d, (C.erasedEdgeLoss : ℝ)) /
        (Fintype.card (Configuration d) : ℝ) ∂(evenCondStubMeasure p n) := rfl
private lemma integrable_tail_nat {p : PMF ℕ}
    (hmean_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure) (K : ℕ) :
    Integrable (fun k : ℕ ↦ if K < k then (k : ℝ) else 0) p.toMeasure :=
  hmean_int.mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun k ↦ by split_ifs <;> simp)
private lemma tendsto_tail_integral_zero {p : PMF ℕ} {f : ℕ → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hf_int : Integrable f p.toMeasure) :
    Tendsto (fun K : ℕ ↦ ∫ k, (if K < k then f k else 0) ∂p.toMeasure) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun (K : ℕ) (k : ℕ) ↦ if K < k then f k else 0) (f := fun _ ↦ (0 : ℝ)) f
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hf_int
    (fun K ↦ ae_of_all _ fun k ↦ by split_ifs <;> simp [abs_of_nonneg (hf_nn k), hf_nn k])
    (ae_of_all _ fun k ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop k).mono fun K hK ↦ by simp [not_lt.mpr hK]))
private lemma integral_sum_eval_iid (p : PMF ℕ) {f : ℕ → ℝ} (hf : Integrable f p.toMeasure)
    {n : ℕ} (s : Finset (Fin n)) :
    Integrable (fun d : Fin n → ℕ ↦ ∑ i ∈ s, f (d i)) (iidStubMeasure p n) ∧
    ∫ d, (∑ i ∈ s, f (d i)) ∂(iidStubMeasure p n) =
      (#s : ℝ) * ∫ k, f k ∂p.toMeasure := by
  rw [iidStubMeasure_def]
  refine ⟨integrable_finsetSum s fun i _ ↦ integrable_comp_eval (i := i) hf, ?_⟩
  rw [integral_finsetSum s fun i _ ↦ integrable_comp_eval (i := i) hf]
  simp_rw [fun i : Fin n ↦
    integral_comp_eval (μ := fun _ : Fin n ↦ p.toMeasure) (i := i) hf.aestronglyMeasurable,
    Finset.sum_const, nsmul_eq_mul]
private lemma weak_law_nonneg_pmf {p : PMF ℕ} {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hf_int : Integrable f p.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (iidStubMeasure p n).real
      {d : Fin n → ℕ | ε * (n : ℝ) ≤
        |∑ i : Fin n, f (d i) - (n : ℝ) * ∫ k, f k ∂p.toMeasure|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_tail_integral_zero hf_nn hf_int).eventually
      (Iio_mem_nhds (lt_min (by linarith : 0 < ε / 4) (by positivity : 0 < δ * ε / 8))))
  have hK' := hK K le_rfl
  let g : ℕ → ℝ := fun k ↦ if k ≤ K then f k else 0
  let h : ℕ → ℝ := fun k ↦ if K < k then f k else 0
  have hf_eq : ∀ k, f k = g k + h k := fun k ↦ by
    by_cases hk : k ≤ K <;> simp [g, h, hk, not_lt.mpr, lt_of_not_ge]
  have hh_nn : ∀ k, 0 ≤ h k := fun k ↦ by dsimp only [h]; split_ifs <;> [exact hf_nn k; rfl]
  have hg_memLp : MemLp g 2 p.toMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one f) (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g]; split_ifs <;> [exact hf_nn k; rfl])]
      dsimp only [g]; split_ifs with hk
      · exact Finset.le_sup' f (Finset.mem_range.mpr (by omega))
      · exact (hf_nn 0).trans (Finset.le_sup' f (Finset.mem_range.mpr (Nat.zero_lt_succ K))))
  have hg_int := hg_memLp.integrable one_le_two
  have hh_int : Integrable h p.toMeasure :=
    (show h = fun k ↦ f k - g k by ext k; linarith [hf_eq k]) ▸ hf_int.sub hg_int
  have hint_split :
      ∫ k, f k ∂p.toMeasure = (∫ k, g k ∂p.toMeasure) + ∫ k, h k ∂p.toMeasure := by
    rw [← integral_add hg_int hh_int]; congr 1; ext k; exact hf_eq k
  let V : ℝ := variance g p.toMeasure; obtain ⟨N, hN⟩ := exists_nat_gt (8 * V / (δ * ε ^ 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn_gt : 8 * V / (δ * ε ^ 2) < n :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let S_g : (Fin n → ℕ) → ℝ := fun d ↦ ∑ i : Fin n, g (d i)
  let S_h : (Fin n → ℕ) → ℝ := fun d ↦ ∑ i : Fin n, h (d i)
  have hsub : {d : Fin n → ℕ | ε * (n : ℝ) ≤
        |∑ i : Fin n, f (d i) - (n : ℝ) * ∫ k, f k ∂p.toMeasure|} ⊆
      {d | (ε / 2) * (n : ℝ) ≤ |S_g d - (n : ℝ) * ∫ k, g k ∂p.toMeasure|} ∪
        {d | (ε / 4) * (n : ℝ) ≤ S_h d} := fun d hd ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra hboth; push Not at hboth
    have hSh_nn : 0 ≤ S_h d := Finset.sum_nonneg fun i _ ↦ hh_nn (d i)
    have hEh_nn : 0 ≤ (n : ℝ) * ∫ k, h k ∂p.toMeasure :=
      mul_nonneg hn_pos.le (integral_nonneg hh_nn)
    have htri : |∑ i : Fin n, f (d i) - (n : ℝ) * ∫ k, f k ∂p.toMeasure| ≤
        |S_g d - (n : ℝ) * ∫ k, g k ∂p.toMeasure| +
          (S_h d + (n : ℝ) * ∫ k, h k ∂p.toMeasure) := by
      rw [show ∑ i : Fin n, f (d i) - (n : ℝ) * ∫ k, f k ∂p.toMeasure =
        (S_g d - (n : ℝ) * ∫ k, g k ∂p.toMeasure) +
          (S_h d - (n : ℝ) * ∫ k, h k ∂p.toMeasure) by
          rw [show ∑ i : Fin n, f (d i) = S_g d + S_h d by
            simp only [S_g, S_h, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ hf_eq (d i), hint_split]; ring]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_le.mpr ⟨by linarith, by linarith⟩) _)
    linarith [mul_lt_mul_of_pos_left (lt_of_lt_of_le hK' (min_le_left _ _)) hn_pos]
  obtain ⟨_, hint_Sg⟩ := integral_sum_eval_iid p hg_int (Finset.univ : Finset (Fin n))
  obtain ⟨hint_Sh, hE_Sh⟩ := integral_sum_eval_iid p hh_int (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hint_Sg hE_Sh
  have hcheb : (iidStubMeasure p n).real
      {d | (ε / 2) * (n : ℝ) ≤ |S_g d - (n : ℝ) * ∫ k, g k ∂p.toMeasure|} < δ / 2 := by
    have hSg_memLp : MemLp S_g 2 (iidStubMeasure p n) := by
      rw [iidStubMeasure_def]
      exact memLp_finsetSum Finset.univ fun i _ ↦
        hg_memLp.comp_measurePreserving (measurePreserving_eval _ i)
    have hch := meas_ge_le_variance_div_sq hSg_memLp (by positivity : 0 < (ε / 2) * (n : ℝ))
    have hpi := variance_sum_pi (μ := fun _ : Fin n ↦ p.toMeasure) (X := fun _ ↦ g)
      (fun _ ↦ hg_memLp)
    rw [show (∑ i : Fin n, fun d : Fin n → ℕ ↦ g (d i)) = S_g by ext d; simp [S_g]] at hpi
    rw [show ∫ d, S_g d ∂iidStubMeasure p n =
          (n : ℝ) * ∫ k, g k ∂p.toMeasure from hint_Sg,
      show variance S_g (iidStubMeasure p n) = (n : ℝ) * V by
        simpa [iidStubMeasure_def, V] using hpi] at hch
    have hV_nn : 0 ≤ V := variance_nonneg g p.toMeasure
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hch
    rw [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at hto
    refine (hto.trans_eq (by have := hn_pos.ne'; have := hε.ne'; field_simp :
      _ = V / ((ε / 2) ^ 2 * (n : ℝ)))).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ * ε ^ 2)).mp hn_gt; nlinarith
  have hmarkov : (iidStubMeasure p n).real {d | (ε / 4) * (n : ℝ) ≤ S_h d} < δ / 2 := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun d ↦ Finset.sum_nonneg fun i _ ↦ hh_nn (d i)) hint_Sh
      ((ε / 4) * (n : ℝ))
    rw [show ∫ d, S_h d ∂iidStubMeasure p n = (n : ℝ) * ∫ k, h k ∂p.toMeasure from hE_Sh,
      ← le_div_iff₀' (by positivity)] at hm
    exact (hm.trans_eq (by have := hn_pos.ne'; have := hε.ne'; field_simp :
      _ = (4 / ε) * ∫ k, h k ∂p.toMeasure)).trans_lt
      ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hK' (min_le_right _ _)) (by positivity)).trans_eq
        (by have := hε.ne'; field_simp; ring))
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt
    ((add_lt_add hcheb hmarkov).trans_eq (by ring))
private lemma configProb_isLostStub_eq_zero_stub {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (v : V) (s : Fin (d v)) :
    configProb d (fun C ↦ C.isLostStub ⟨v, s⟩) =
      configProb d (fun C ↦ C.isLostStub ⟨v, ⟨0, Nat.zero_lt_of_lt s.2⟩⟩) := by
  let s₀ : Fin (d v) := ⟨0, Nat.zero_lt_of_lt s.2⟩
  let swapF : Stub d → Stub d := fun ⟨w, t⟩ ↦
    if h : w = v then ⟨v, Equiv.swap s s₀ (h ▸ t)⟩ else ⟨w, t⟩
  have hsf_inv : ∀ x : Stub d, swapF (swapF x) = x := fun ⟨w, t⟩ ↦ by
    by_cases hw : w = v
    · subst hw; simp [swapF]
    · simp [swapF, hw]
  let τ : Equiv.Perm (Stub d) := ⟨swapF, swapF, hsf_inv, hsf_inv⟩
  have hτ_sv : ∀ t : Fin (d v), τ.symm ⟨v, t⟩ = ⟨v, Equiv.swap s s₀ t⟩ :=
    fun _ ↦ by simp [τ, swapF]
  have hτ_fst : ∀ x : Stub d, (τ x).1 = x.1 := fun ⟨w, t⟩ ↦ by
    by_cases hw : w = v
    · subst hw; simp [τ, swapF]
    · simp [τ, swapF, hw]
  refine configProb_eq_of_equiv (FixedPointFreeInvolution.conjEquiv τ) fun C ↦ ?_
  have h1 : (FixedPointFreeInvolution.conjEquiv τ C ⟨v, s₀⟩).1 = (C ⟨v, s⟩).1 := by
    change (τ (C (τ.symm ⟨v, s₀⟩))).1 = _; rw [hτ_fst, hτ_sv, Equiv.swap_apply_right]
  rw [Configuration.isLostStub_iff, Configuration.isLostStub_iff, h1]
  refine or_congr_right
    ⟨fun ⟨s', hs', hpar⟩ ↦ ⟨Equiv.swap s s₀ s', fun h ↦ hs' ?_, ?_⟩,
     fun ⟨t', ht', hpar⟩ ↦ ⟨Equiv.swap s s₀ t', fun h ↦ ht' ?_, ?_⟩⟩
  · have h' := congrArg (Equiv.swap s s₀) h
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
  · change (τ (C (τ.symm ⟨v, Equiv.swap s s₀ s'⟩))).1 = _
    rw [hτ_fst, hτ_sv, Equiv.swap_apply_self]; exact hpar
  · have h' := congrArg (Equiv.swap s s₀) h
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
  · have hpar' : (τ (C (τ.symm ⟨v, t'⟩))).1 = (C ⟨v, s⟩).1 := by simpa [h1] using hpar
    rwa [hτ_fst, hτ_sv] at hpar'
private noncomputable def zeroStubLossProb {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (v : V) : ℝ :=
  if h : 0 < d v then configProb d (fun C ↦ C.isLostStub ⟨v, ⟨0, h⟩⟩) else 0
private lemma zeroStubLossProb_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (v : V) : 0 ≤ zeroStubLossProb d v ∧ zeroStubLossProb d v ≤ 1 := by
  unfold zeroStubLossProb; split_ifs
  · exact ⟨configProb_nonneg d _, configProb_le_one d _⟩
  · exact ⟨le_rfl, zero_le_one⟩
private lemma two_mul_expected_erasedEdgeLoss_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) :
    2 * ((∑ C : Configuration d, (C.erasedEdgeLoss : ℝ)) /
      (Fintype.card (Configuration d) : ℝ)) ≤ ∑ v, (d v : ℝ) * zeroStubLossProb d v := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Configuration d)) with h0 | _
  · rw [h0, Nat.cast_zero, div_zero, mul_zero]
    exact sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (zeroStubLossProb_bounds d v).1
  · have hsum_lost : (∑ C : Configuration d,
        (#(univ.filter (fun x : Stub d ↦ C.isLostStub x)) : ℝ)) /
        (Fintype.card (Configuration d) : ℝ) = ∑ v : V, (d v : ℝ) * zeroStubLossProb d v := by
      have hswap : ∑ C : Configuration d, (#(univ.filter fun x ↦ C.isLostStub x) : ℝ) =
          ∑ x : Stub d, (#(univ.filter fun C : Configuration d ↦ C.isLostStub x) : ℝ) := by
        simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact sum_comm
      rw [hswap, sum_div, Fintype.sum_sigma]; refine sum_congr rfl fun v _ ↦ ?_
      rcases Nat.eq_zero_or_pos (d v) with hdv | hdv
      · have : IsEmpty (Fin (d v)) := by rw [hdv]; infer_instance
        simp [hdv]
      · trans ∑ _s : Fin (d v), zeroStubLossProb d v
        · refine sum_congr rfl fun s _ ↦ ?_
          rw [← configProb_def, configProb_isLostStub_eq_zero_stub d v s]
          simp [zeroStubLossProb, hdv]
        · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hsum_lost, mul_div_assoc', mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun C _ ↦ ?_) (Nat.cast_nonneg _)
    exact_mod_cast C.two_mul_erasedEdgeLoss_le_card_isLostStub
private lemma zeroStubLossProb_relabel {n : ℕ} (d : Fin n → ℕ) (e : Fin n ≃ Fin n)
    (v : Fin n) : zeroStubLossProb (d ∘ e) v = zeroStubLossProb d (e v) := by
  unfold zeroStubLossProb
  change (if h : 0 < d (e v) then
      configProb (d ∘ e) (fun C ↦ C.isLostStub ⟨v, ⟨0, h⟩⟩) else 0) =
    if h : 0 < d (e v) then configProb d (fun C ↦ C.isLostStub ⟨e v, ⟨0, h⟩⟩) else 0
  split_ifs with h
  · symm; refine configProb_eq_of_equiv (Configuration.relabelEquiv d e) fun C ↦ ?_
    simp only [Configuration.isLostStub_iff, Configuration.relabelEquiv_apply, stubRelabelEquiv,
      Equiv.coe_fn_symm_mk]
    exact or_congr e.symm_apply_eq.symm
      ⟨fun ⟨s', hs', hpar⟩ ↦ ⟨s', hs', congrArg e.symm hpar⟩,
       fun ⟨s', hs', hpar⟩ ↦ ⟨s', hs', e.symm.injective hpar⟩⟩
  · rfl
private lemma integral_evenCond_perm_invariant (p : PMF ℕ) (n : ℕ) (e : Fin n ≃ Fin n)
    (f : (Fin n → ℕ) → ℝ) :
    ∫ d, f (d ∘ e) ∂(evenCondStubMeasure p n) = ∫ d, f d ∂(evenCondStubMeasure p n) := by
  let g : (Fin n → ℕ) ≃ᵐ (Fin n → ℕ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℕ) e.symm
  have hmp_pi : MeasurePreserving g (iidStubMeasure p n) (iidStubMeasure p n) := by
    rw [iidStubMeasure_def]
    exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ p.toMeasure) e.symm
  have hg_apply : ∀ d : Fin n → ℕ, g d = d ∘ e := fun d ↦ by
    ext i; simpa [g, MeasurableEquiv.coe_piCongrLeft, Function.comp_apply] using
      Equiv.piCongrLeft_apply_apply (P := fun _ ↦ ℕ) (e := e.symm) d (e i)
  have hpre : g ⁻¹' evenStubEvent n = evenStubEvent n := by
    ext d; simp only [Set.mem_preimage, mem_evenStubEvent, hg_apply, degreeSequenceSum_def,
      Function.comp_apply]; rw [Equiv.sum_comp e d]
  have hmp_cond : MeasurePreserving g (evenCondStubMeasure p n) (evenCondStubMeasure p n) := by
    refine ⟨g.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply g.measurable hs, evenCondStubMeasure_def,
      cond_apply MeasurableSet.of_discrete, cond_apply MeasurableSet.of_discrete,
      ← hmp_pi.measure_preimage (MeasurableSet.of_discrete.inter hs).nullMeasurableSet,
      Set.preimage_inter, hpre]
  simpa [hg_apply] using hmp_cond.integral_comp' (g := f)
private lemma integrable_erasedEdgeLoss_cond {p : PMF ℕ} {n : ℕ} (hβ : |parityBias p| < 1)
    (hmean_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure) :
    (∀ i : Fin n, Integrable (fun d : Fin n → ℕ ↦ (d i : ℝ) * zeroStubLossProb d i)
      (evenCondStubMeasure p n)) ∧
    Integrable (fun d : Fin n → ℕ ↦
      (∑ C : Configuration d, (C.erasedEdgeLoss : ℝ)) / (Fintype.card (Configuration d) : ℝ))
      (evenCondStubMeasure p n) := by
  have h_int_d : ∀ i : Fin n,
      Integrable (fun d : Fin n → ℕ ↦ (d i : ℝ) * zeroStubLossProb d i)
        (evenCondStubMeasure p n) := fun i ↦ by
    have h_int_cond : Integrable (fun d ↦ (d i : ℝ)) (evenCondStubMeasure p n) := by
      rw [evenCondStubMeasure_def, ProbabilityTheory.cond, iidStubMeasure_def]
      exact ((integrable_comp_eval (i := i) hmean_int).restrict).smul_measure
        (ENNReal.inv_ne_top.mpr (iidStubMeasure_evenStubEvent_ne_zero (evenStubProb_pos hβ n)))
    refine h_int_cond.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zeroStubLossProb_bounds d i).1)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (zeroStubLossProb_bounds d i).2
  refine ⟨h_int_d, ((integrable_finsetSum univ fun i _ ↦ h_int_d i).div_const 2).mono'
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Nat.cast_nonneg _))]
  linarith [two_mul_expected_erasedEdgeLoss_le d]
private lemma zeroStubLossProb_pointwise_bound {n : ℕ} {μ : ℝ} {K1 M : ℕ}
    (hμ_pos : 0 < μ) (hn_pos : (0 : ℝ) < n) (hμn6 : (6 : ℝ) ≤ μ * (n : ℝ) / 2)
    (d : Fin n → ℕ) (i₀ : Fin n) (hev : Even (degreeSequenceSum d))
    (hdK : (d i₀ : ℝ) ≤ (K1 : ℝ))
    (hgeL : μ * (n : ℝ) / 2 ≤ (degreeSequenceSum d : ℝ)) :
    (d i₀ : ℝ) * zeroStubLossProb d i₀ ≤
      ((3 + 8 * (M : ℝ)) * (K1 : ℝ) ^ 2) / (μ * (n : ℝ)) +
        (3 * (K1 : ℝ) / (μ * (n : ℝ))) *
          ∑ u ∈ Finset.univ.erase i₀, (if M < d u then (d u : ℝ) else 0) := by
  set S := ∑ u ∈ Finset.univ.erase i₀, (if M < d u then (d u : ℝ) else 0)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  rcases Nat.eq_zero_or_pos (d i₀) with hd0 | hdpos
  · simp only [hd0, Nat.cast_zero, zero_mul]; positivity
  · have hL6 : (6 : ℝ) ≤ (degreeSequenceSum d : ℝ) := hμn6.trans hgeL
    have hL4 : 4 ≤ degreeSequenceSum d := by
      exact_mod_cast (by linarith : (4 : ℝ) ≤ (degreeSequenceSum d : ℝ))
    have hL1 : 0 < (degreeSequenceSum d : ℝ) - 1 := by linarith
    have hL3 : 0 < (degreeSequenceSum d : ℝ) - 3 := by linarith
    have hinv1 : 1 / ((degreeSequenceSum d : ℝ) - 1) ≤ 3 / (μ * (n : ℝ)) := by
      rw [div_le_div_iff₀ hL1 (by positivity)]; linarith
    have hrat : (degreeSequenceSum d : ℝ) /
        (((degreeSequenceSum d : ℝ) - 1) * ((degreeSequenceSum d : ℝ) - 3)) ≤
        8 / (μ * (n : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hL1 hL3) (by positivity)]; nlinarith
    have hdsub : ((d i₀ - 1 : ℕ) : ℝ) ≤ (K1 : ℝ) :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hdK
    have ht1 := (mul_le_mul hdsub hinv1 (by positivity) (Nat.cast_nonneg K1)).trans_eq
      (by ring : (K1 : ℝ) * (3 / (μ * (n : ℝ))) = 3 * (K1 : ℝ) / (μ * (n : ℝ)))
    have ht2 := mul_le_mul_of_nonneg_left hinv1 hS_nn
    have ht3 := (mul_le_mul (mul_le_mul_of_nonneg_left hdsub (Nat.cast_nonneg M)) hrat
      (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hL1.le hL3.le)) (by positivity)).trans_eq
      (by ring : (M : ℝ) * (K1 : ℝ) * (8 / (μ * (n : ℝ))) =
        8 * (M : ℝ) * (K1 : ℝ) / (μ * (n : ℝ)))
    rw [← div_eq_mul_one_div] at ht1 ht2; rw [← mul_div_assoc] at ht3
    refine (mul_le_mul hdK (show zeroStubLossProb d i₀ ≤
        (3 + 8 * (M : ℝ)) * (K1 : ℝ) / (μ * (n : ℝ)) + 3 / (μ * (n : ℝ)) * S by
      simp only [zeroStubLossProb, hdpos, ↓reduceDIte]
      have hml' := (show ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ u ≠ i₀ ∧ M < d u),
          (d u : ℝ) = S by
        dsimp only [S]; rw [← Finset.sum_filter]; congr 1; ext u; simp [and_comm]) ▸
        configProb_isLostStub_le hev hL4 ⟨i₀, ⟨0, hdpos⟩⟩ M
      linarith [show 3 * (K1 : ℝ) / (μ * (n : ℝ)) + S * (3 / (μ * (n : ℝ))) +
        8 * (M : ℝ) * (K1 : ℝ) / (μ * (n : ℝ)) =
        (3 + 8 * (M : ℝ)) * (K1 : ℝ) / (μ * (n : ℝ)) + 3 / (μ * (n : ℝ)) * S by ring])
      (zeroStubLossProb_bounds d i₀).1 (Nat.cast_nonneg K1)).trans_eq (by ring)
/-- **Sublinear expected erased-edge loss under finite mean**: if `p : PMF ℕ` has finite positive
mean $\mu = \sum_k k p(k) \in (0, \infty)$ and $|\beta(p)| < 1$, then
$\mathbb{E}_{\mathrm{CM}_n(p)}[R_n] / n \to 0$ as $n \to \infty$. -/
theorem tendsto_expectedErasedEdgeLoss_div_zero {p : PMF ℕ} (hβ : |parityBias p| < 1)
    (hmean_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure)
    (hmean_pos : 0 < ∫ k : ℕ, (k : ℝ) ∂p.toMeasure) :
    Tendsto (fun n : ℕ ↦ expectedErasedEdgeLoss p n / (n : ℝ)) atTop (𝓝 0) := by
  set μ : ℝ := ∫ k : ℕ, (k : ℝ) ∂p.toMeasure
  have htail := tendsto_tail_integral_zero (fun k ↦ Nat.cast_nonneg k) hmean_int
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htail.eventually (Iio_mem_nhds (by positivity :
    0 < ε / 4)))
  let K1 : ℕ := max K 1
  have hK1_pos : (0 : ℝ) < (K1 : ℝ) := by exact_mod_cast (le_max_right K 1 : 1 ≤ K1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htail.eventually (Iio_mem_nhds (by positivity :
    0 < μ * ε / (16 * (K1 : ℝ)))))
  have hwlln : Tendsto (fun n : ℕ ↦ (iidStubMeasure p n).real
      {d : Fin n → ℕ | (degreeSequenceSum d : ℝ) < μ * (n : ℝ) / 2}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun d hd ↦ by
      simp only [Set.mem_ofPred_eq, degreeSequenceSum_def, Nat.cast_sum] at hd ⊢
      exact (by linarith : μ / 2 * (n : ℝ) ≤ (n : ℝ) * μ - ∑ i : Fin n, (d i : ℝ)).trans
        (by rw [abs_sub_comm]; exact le_abs_self _))
      (weak_law_nonneg_pmf (fun k ↦ Nat.cast_nonneg k) hmean_int (ε := μ / 2) (by positivity))
  have hinv_tendsto : Tendsto (fun n : ℕ ↦
      ((3 + 8 * (M : ℝ)) * (K1 : ℝ) ^ 2) / (μ * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_mul_eq_div_div] using
      (tendsto_const_nhds (x := ((3 + 8 * (M : ℝ)) * (K1 : ℝ) ^ 2) / μ)).div_atTop
        tendsto_natCast_atTop_atTop
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [(tendsto_evenStubProb hβ).eventually (Ici_mem_nhds (by norm_num :
      (1 / 3 : ℝ) < 1 / 2)),
    (by simpa using hwlln.const_mul (K1 : ℝ) : Tendsto _ atTop (𝓝 (0 : ℝ))).eventually
      (Iio_mem_nhds (by positivity : 0 < ε / 16)),
    hinv_tendsto.eventually (Iio_mem_nhds (by positivity : 0 < ε / 16)),
    ((Tendsto.const_mul_atTop hmean_pos tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop 6,
    eventually_ge_atTop (1 : ℕ)] with n hρ hwl hinv hμn6 hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let i₀ : Fin n := ⟨0, hn1⟩
  have hexp_nn : 0 ≤ expectedErasedEdgeLoss p n := integral_nonneg fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hexp_nn hn_pos.le)]
  obtain ⟨h_int_d, h_int_loss⟩ := integrable_erasedEdgeLoss_cond (n := n) hβ hmean_int
  have hstep1 : 2 * (expectedErasedEdgeLoss p n / (n : ℝ)) ≤
      ∫ d, (d i₀ : ℝ) * zeroStubLossProb d i₀ ∂(evenCondStubMeasure p n) := by
    have h_exch : ∀ i : Fin n,
        ∫ d, (d i : ℝ) * zeroStubLossProb d i ∂(evenCondStubMeasure p n) =
        ∫ d, (d i₀ : ℝ) * zeroStubLossProb d i₀ ∂(evenCondStubMeasure p n) := fun i ↦ by
      rw [← integral_evenCond_perm_invariant p n (Equiv.swap i i₀)]
      exact integral_congr_ae (ae_of_all _ fun d ↦ by
        simp only [Function.comp_apply, Equiv.swap_apply_left]
        rw [zeroStubLossProb_relabel d (Equiv.swap i i₀) i, Equiv.swap_apply_left])
    rw [mul_div_assoc', div_le_iff₀ hn_pos, mul_comm _ (n : ℝ), expectedErasedEdgeLoss_def,
      ← integral_const_mul]
    refine (integral_mono (h_int_loss.const_mul 2)
      (integrable_finsetSum Finset.univ fun i _ ↦ h_int_d i)
      two_mul_expected_erasedEdgeLoss_le).trans_eq ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ h_int_d i]
    simp_rw [h_exch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let qtilde : (Fin n → ℕ) → ℝ := fun d ↦
    if Even (degreeSequenceSum d) then (d i₀ : ℝ) * zeroStubLossProb d i₀ else 0
  have hqt_nn : ∀ d, 0 ≤ qtilde d := fun d ↦ by
    dsimp only [qtilde]; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (zeroStubLossProb_bounds d i₀).1
    · rfl
  have hqt_int : Integrable qtilde (iidStubMeasure p n) := by
    rw [iidStubMeasure_def]
    refine (integrable_comp_eval (i := i₀) hmean_int).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hqt_nn d)]; dsimp only [qtilde]; split_ifs
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (zeroStubLossProb_bounds d i₀).2
    · exact Nat.cast_nonneg _
  have hdom_cond : ∫ d, (d i₀ : ℝ) * zeroStubLossProb d i₀ ∂(evenCondStubMeasure p n) ≤
      3 * ∫ d, qtilde d ∂(iidStubMeasure p n) := by
    have hae : (fun d : Fin n → ℕ ↦ (d i₀ : ℝ) * zeroStubLossProb d i₀)
        =ᵐ[evenCondStubMeasure p n] qtilde := by
      rw [evenCondStubMeasure_def]
      exact (ae_cond_mem MeasurableSet.of_discrete).mono fun d hd ↦ by
        simp [qtilde, mem_evenStubEvent.mp hd]
    rw [integral_congr_ae hae]
    refine (integral_evenCondStubMeasure_le (evenStubProb_pos hβ n) hqt_nn hqt_int).trans
      (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hqt_nn))
    rw [inv_le_comm₀ (evenStubProb_pos hβ n) (by norm_num : (0 : ℝ) < 3)]; linarith
  let g1 : (Fin n → ℕ) → ℝ := fun d ↦ if K1 < d i₀ then (d i₀ : ℝ) else 0
  let g2 : (Fin n → ℕ) → ℝ :=
    fun d ↦ if (degreeSequenceSum d : ℝ) < μ * (n : ℝ) / 2 then (K1 : ℝ) else 0
  let g3 : (Fin n → ℕ) → ℝ := fun d ↦
    ((3 + 8 * (M : ℝ)) * (K1 : ℝ) ^ 2) / (μ * (n : ℝ)) +
      (3 * (K1 : ℝ) / (μ * (n : ℝ))) *
        ∑ u ∈ Finset.univ.erase i₀, (if M < d u then (d u : ℝ) else 0)
  have hpt_bound : ∀ d : Fin n → ℕ, qtilde d ≤ (g1 d + g2 d) + g3 d := fun d ↦ by
    have hg1_nn : 0 ≤ g1 d := by dsimp only [g1]; split_ifs <;> positivity
    have hg2_nn : 0 ≤ g2 d := by dsimp only [g2]; split_ifs <;> positivity
    have hg3_nn : 0 ≤ g3 d := add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
    by_cases hgtK : K1 < d i₀
    · linarith [show qtilde d ≤ g1 d by
        simp only [qtilde, g1, hgtK, ↓reduceIte]; split_ifs
        · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (zeroStubLossProb_bounds d i₀).2
        · exact Nat.cast_nonneg _]
    · have hdK : (d i₀ : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast Nat.le_of_not_lt hgtK
      by_cases hlowL : (degreeSequenceSum d : ℝ) < μ * (n : ℝ) / 2
      · linarith [show qtilde d ≤ g2 d by
          simp only [qtilde, g2, hlowL, ↓reduceIte]; split_ifs
          · exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
              (zeroStubLossProb_bounds d i₀).2).trans hdK
          · positivity]
      · linarith [show qtilde d ≤ g3 d by
          dsimp only [qtilde]; split_ifs with hev_d
          · exact zeroStubLossProb_pointwise_bound hmean_pos hn_pos hμn6 d i₀ hev_d hdK
              (le_of_not_gt hlowL)
          · exact hg3_nn]
  obtain ⟨hg1_int_sum, hg1_eq⟩ :=
    integral_sum_eval_iid p (integrable_tail_nat hmean_int K1) ({i₀} : Finset (Fin n))
  have hg1_int : Integrable g1 (iidStubMeasure p n) := by simpa [g1] using hg1_int_sum
  have hint_g1 : ∫ d, g1 d ∂(iidStubMeasure p n) < ε / 4 :=
    (by simpa [g1] using hg1_eq : ∫ d, g1 d ∂(iidStubMeasure p n) = _).trans_lt
      (hK K1 (le_max_left K 1))
  have hg2_int : Integrable g2 (iidStubMeasure p n) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (K1 : ℝ)
      (ae_of_all _ fun d ↦ by dsimp only [g2]; split_ifs <;> simp)
  have hint_g2 : ∫ d, g2 d ∂(iidStubMeasure p n) < ε / 16 := by
    rw [show g2 = {d : Fin n → ℕ | (degreeSequenceSum d : ℝ) < μ * (n : ℝ) / 2}.indicator
        (fun _ ↦ (K1 : ℝ)) by ext d; simp [g2, Set.indicator],
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]; exact hwl
  obtain ⟨hg3_sum_int, hsum_int⟩ :=
    integral_sum_eval_iid p (integrable_tail_nat hmean_int M) (Finset.univ.erase i₀)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    at hsum_int
  have hg3_int : Integrable g3 (iidStubMeasure p n) :=
    (integrable_const _).add (hg3_sum_int.const_mul _)
  have hint_g3 : ∫ d, g3 d ∂(iidStubMeasure p n) < ε / 16 + 3 * ε / 16 := by
    dsimp only [g3]
    rw [integral_add (integrable_const _) (hg3_sum_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hsum_int]
    set I_M : ℝ := ∫ k : ℕ, (if M < k then (k : ℝ) else 0) ∂p.toMeasure
    have hIM_nn : 0 ≤ I_M := integral_nonneg fun _ ↦ by split_ifs <;> positivity
    have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hterm2 :
        (3 * (K1 : ℝ) / (μ * (n : ℝ))) * (((n - 1 : ℕ) : ℝ) * I_M) < 3 * ε / 16 :=
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_le hIM_nn)
          (by positivity)).trans_eq
        (by have := hn_pos.ne'; have := hmean_pos.ne'; field_simp :
          _ = (3 * (K1 : ℝ) / μ) * I_M)).trans_lt
        ((mul_lt_mul_of_pos_left (hM M le_rfl) (by positivity)).trans_eq
          (by have := hK1_pos.ne'; have := hmean_pos.ne'; field_simp))
    linarith
  have h12 : Integrable (fun d ↦ g1 d + g2 d) (iidStubMeasure p n) := hg1_int.add hg2_int
  have hle : ∫ d, qtilde d ∂iidStubMeasure p n ≤
      ∫ d, (g1 d + g2 d) + g3 d ∂iidStubMeasure p n :=
    integral_mono hqt_int (h12.add hg3_int) hpt_bound
  rw [integral_add h12 hg3_int, integral_add hg1_int hg2_int] at hle; linarith
/-- **Sublinear erased-edge loss in probability under finite mean**: for every $\varepsilon > 0$,
$\lim_{n \to \infty} \mathbb{P}_{\mathrm{CM}_n(p)}(R_n < \varepsilon n) = 1$. -/
theorem tendsto_cmProb_erasedEdgeLoss_lt {p : PMF ℕ} (hβ : |parityBias p| < 1)
    (hmean_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure)
    (hmean_pos : 0 < ∫ k : ℕ, (k : ℝ) ∂p.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ cmProb p n (fun _ C ↦ (C.erasedEdgeLoss : ℝ) < ε * (n : ℝ)))
      atTop (𝓝 1) := by
  have hge_zero : Tendsto (fun n : ℕ ↦
      cmProb p n (fun _ C ↦ ε * (n : ℝ) ≤ (C.erasedEdgeLoss : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ expectedErasedEdgeLoss p n / (n : ℝ) / ε)
        atTop (𝓝 0) := by
      simpa using (tendsto_expectedErasedEdgeLoss_div_zero hβ hmean_int hmean_pos).div_const ε
    refine squeeze_zero' (Eventually.of_forall fun n ↦ cmProb_nonneg p n _) ?_ hdiv
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨_, h_int_loss⟩ := integrable_erasedEdgeLoss_cond (n := n) hβ hmean_int
    refine (show cmProb p n (fun _ C ↦ ε * (n : ℝ) ≤ (C.erasedEdgeLoss : ℝ)) ≤
        expectedErasedEdgeLoss p n / (ε * (n : ℝ)) by
      rw [cmProb_def, expectedErasedEdgeLoss_def, ← integral_div]
      refine integral_mono (integrable_configProb p n _) (h_int_loss.div_const _) fun d ↦ ?_
      rw [configProb_def]; rcases Nat.eq_zero_or_pos (Fintype.card (Configuration d)) with h0 | hpos
      · simp [h0]
      · let F := Finset.univ.filter
          (fun C : Configuration d ↦ ε * (n : ℝ) ≤ (C.erasedEdgeLoss : ℝ))
        rw [le_div_iff₀ (by positivity : 0 < ε * (n : ℝ)), div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right (by exact_mod_cast hpos : (0 : ℝ) < _)]
        exact ((by rw [Finset.sum_const, nsmul_eq_mul] :
          (#F : ℝ) * (ε * (n : ℝ)) = ∑ _C ∈ F, (ε * (n : ℝ))).trans_le
          (Finset.sum_le_sum fun C hC ↦ (Finset.mem_filter.mp hC).2)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _)).trans_eq
      (by rw [div_div, mul_comm ε (n : ℝ)])
  have h1sub : Tendsto (fun n : ℕ ↦
      1 - cmProb p n (fun _ C ↦ ε * (n : ℝ) ≤ (C.erasedEdgeLoss : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hge_zero
  refine h1sub.congr fun n ↦ ?_
  rw [← cmProb_compl (evenStubProb_pos hβ n)
      (fun _ C ↦ ε * (n : ℝ) ≤ (C.erasedEdgeLoss : ℝ)), cmProb_def, cmProb_def]
  exact integral_congr_ae (ae_of_all _ fun d ↦ configProb_congr_iff d fun C ↦ not_le)

/-! ### 4. Simultaneous Order Statistics for Power-Law Stub Counts -/
/-- Survival function $\bar{F}(x) = \mathbb{P}_p(D > x)$ of a `PMF ℕ`. -/
noncomputable def pmfSurvival (p : PMF ℕ) (x : ℝ) : ℝ :=
  p.toMeasure.real {k : ℕ | x < (k : ℝ)}
theorem pmfSurvival_def (p : PMF ℕ) (x : ℝ) :
    pmfSurvival p x = p.toMeasure.real {k : ℕ | x < (k : ℝ)} := rfl
/-- Simultaneous order-statistics event $\mathcal{A}_n(\tau, \alpha_1, \alpha_2)$ on `Fin n → ℕ`
using 1-based rank $r = i + 1 \in \{1, \dots, n\}$ for `sortedStubs d i`. -/
def orderStatEvent (τ α₁ α₂ : ℝ) (n : ℕ) : Set (Fin n → ℕ) :=
  {d | (∀ i : Fin n, i.1 + 1 ≤ Nat.floor ((Real.log n) ^ 2) →
      (Real.log n) ^ (-(3 : ℝ) / (τ - 1)) *
        ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) ≤ (sortedStubs d i : ℝ) ∧
      (sortedStubs d i : ℝ) ≤ (Real.log n) ^ ((3 : ℝ) / (τ - 1)) *
        ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1))) ∧
    (∀ i : Fin n, Nat.floor ((Real.log n) ^ 2) < i.1 + 1 →
      α₁ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) ≤ (sortedStubs d i : ℝ) ∧
      (sortedStubs d i : ℝ) ≤ α₂ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)))}
theorem orderStatEvent_def (τ α₁ α₂ : ℝ) (n : ℕ) :
    orderStatEvent τ α₁ α₂ n =
    {d | (∀ i : Fin n, i.1 + 1 ≤ Nat.floor ((Real.log n) ^ 2) →
      (Real.log n) ^ (-(3 : ℝ) / (τ - 1)) *
        ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) ≤ (sortedStubs d i : ℝ) ∧
      (sortedStubs d i : ℝ) ≤ (Real.log n) ^ ((3 : ℝ) / (τ - 1)) *
        ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1))) ∧
    (∀ i : Fin n, Nat.floor ((Real.log n) ^ 2) < i.1 + 1 →
      α₁ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) ≤ (sortedStubs d i : ℝ) ∧
      (sortedStubs d i : ℝ) ≤
        α₂ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)))} := rfl
private lemma card_gt_iff_sortedStubs_gt {n : ℕ} (d : Fin n → ℕ) (i : Fin n) (x : ℝ) :
    x < (sortedStubs d i : ℝ) ↔ i.1 < #(univ.filter fun j : Fin n ↦ x < (d j : ℝ)) := by
  rw [show #(univ.filter fun j : Fin n ↦ x < (d j : ℝ)) =
      #(univ.filter fun k : Fin n ↦ x < (sortedStubs d k : ℝ)) from
    card_bij (fun j _ ↦ (sortStubEquiv d).symm j)
      (fun j hj ↦ mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [sortedStubs_apply, Equiv.apply_symm_apply]; exact (mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ (sortStubEquiv d).symm.injective h)
      (fun k hk ↦ ⟨sortStubEquiv d k,
        mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hk).2⟩,
        (sortStubEquiv d).symm_apply_apply k⟩)]
  exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone
    (fun _ _ hab ↦ Nat.cast_le.mpr (antitone_sortedStubs d hab))).symm
private lemma iidStubMeasure_eval_pred (p : PMF ℕ) {n : ℕ} (j : Fin n) (P : ℕ → Prop) :
    iidStubMeasure p n {d | P (d j)} = p.toMeasure {k | P k} := by
  rw [iidStubMeasure_def]; exact (measurePreserving_eval (fun _ : Fin n ↦ p.toMeasure) j)
    |>.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet
private lemma iidStubMeasure_count_gt_bounds {p : PMF ℕ} {n : ℕ} {x r : ℝ} :
    (0 < r → r < (n : ℝ) * pmfSurvival p x →
      (iidStubMeasure p n).real {d : Fin n → ℕ |
          (#(Finset.univ.filter (fun j : Fin n ↦ x < (d j : ℝ))) : ℝ) ≤ r} ≤
        Real.exp (-(((n : ℝ) * pmfSurvival p x - r) ^ 2) /
          (2 * ((n : ℝ) * pmfSurvival p x)))) ∧
    ((n : ℝ) * pmfSurvival p x < r →
      (iidStubMeasure p n).real {d : Fin n → ℕ |
          r ≤ (#(Finset.univ.filter (fun j : Fin n ↦ x < (d j : ℝ))) : ℝ)} ≤
        Real.exp (-((r - (n : ℝ) * pmfSurvival p x) ^ 2) /
          (2 * ((n : ℝ) * pmfSurvival p x + (r - (n : ℝ) * pmfSurvival p x) / 3)))) := by
  let X : Fin n → (Fin n → ℕ) → ℝ := fun j d ↦ if x < (d j : ℝ) then 1 else 0
  have hind : iIndepFun X (iidStubMeasure p n) := by
    rw [iidStubMeasure_def]; exact iIndepFun_pi
      (X := fun (_ : Fin n) (k : ℕ) ↦ if x < (k : ℝ) then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_meas : ∀ j ∈ (univ : Finset (Fin n)), AEMeasurable (X j) (iidStubMeasure p n) :=
    fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have h01 : ∀ j ∈ (univ : Finset (Fin n)),
      ∀ᵐ d ∂(iidStubMeasure p n), X j d ∈ Icc (0 : ℝ) 1 :=
    fun _ _ ↦ ae_of_all _ fun d ↦ by dsimp only [X]; split_ifs <;> norm_num
  have hsum_int : ∑ j ∈ (univ : Finset (Fin n)), ∫ d, X j d ∂(iidStubMeasure p n) =
      (n : ℝ) * pmfSurvival p x := by
    have hev : ∀ j : Fin n, ∫ d, X j d ∂(iidStubMeasure p n) = pmfSurvival p x := fun j ↦ by
      rw [iidStubMeasure_def, integral_comp_eval (μ := fun _ : Fin n ↦ p.toMeasure) (i := j)
        (f := fun k : ℕ ↦ if x < (k : ℝ) then (1 : ℝ) else 0)
        Measurable.of_discrete.aestronglyMeasurable,
        show (fun k : ℕ ↦ if x < (k : ℝ) then (1 : ℝ) else 0) =
          {k : ℕ | x < (k : ℝ)}.indicator 1 by ext k; simp [Set.indicator],
        integral_indicator_one MeasurableSet.of_discrete, pmfSurvival_def]
    simp_rw [hev, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard_eq : ∀ d : Fin n → ℕ,
      (#(univ.filter (fun j ↦ x < (d j : ℝ))) : ℝ) = ∑ j ∈ univ, X j d := fun d ↦ by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun j _ ↦ by dsimp only [X]; split_ifs <;> simp
  set u : ℝ := (n : ℝ) * pmfSurvival p x; refine ⟨fun hr hx ↦ ?_, fun hr ↦ ?_⟩
  · have hu_pos : 0 < u := lt_trans hr hx
    have hch := hind.measureReal_sum_le_one_sub_mul_le_exp hX_meas h01
      (div_nonneg (sub_nonneg.mpr hx.le) hu_pos.le : 0 ≤ (u - r) / u)
    rw [hsum_int, show (1 - (u - r) / u) * u = r by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne', sub_sub_cancel]] at hch
    simp_rw [hcard_eq]
    refine hch.trans_eq (congrArg Real.exp ?_); have := hu_pos.ne'; field_simp
  · rcases (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg : 0 ≤ u).eq_or_lt with hu0 | hu_pos
    · suffices (iidStubMeasure p n).real
        {d | r ≤ (#(univ.filter (fun j ↦ x < (d j : ℝ))) : ℝ)} = 0 by rw [this]; positivity
      rcases mul_eq_zero.mp hu0.symm with hn0 | hp0
      · obtain rfl : n = 0 := by exact_mod_cast hn0
        rw [show {d : Fin 0 → ℕ |
            r ≤ (#(univ.filter (fun j ↦ x < (d j : ℝ))) : ℝ)} = ∅ by
          ext d; simp [not_le.mpr (by linarith : 0 < r)], measureReal_empty]
      · have hnull : ∀ j : Fin n, iidStubMeasure p n {d : Fin n → ℕ | x < (d j : ℝ)} = 0 :=
          fun j ↦ by
            rw [pmfSurvival_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at hp0
            rw [iidStubMeasure_eval_pred p j (fun k ↦ x < (k : ℝ))]
            exact hp0.resolve_right (measure_ne_top _ _)
        rw [measureReal_def, measure_mono_null (fun d hd ↦ by
          simp only [mem_ofPred_eq, mem_iUnion] at hd ⊢
          obtain ⟨j, hj⟩ := card_pos.mp (by
            by_contra h0; rw [Nat.eq_zero_of_le_zero (not_lt.mp h0), Nat.cast_zero] at hd; linarith)
          exact ⟨j, (mem_filter.mp hj).2⟩) (measure_iUnion_null hnull), ENNReal.toReal_zero]
    · have hch := hind.measureReal_sum_ge_one_add_mul_le_exp hX_meas h01
        (div_nonneg (sub_nonneg.mpr hr.le) hu_pos.le : 0 ≤ (r - u) / u)
      rw [hsum_int, show (1 + (r - u) / u) * u = r by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne', add_sub_cancel]] at hch
      simp_rw [hcard_eq]; refine hch.trans_eq (congrArg Real.exp ?_)
      have h1 : u ≠ 0 := hu_pos.ne'; have h2 : 2 * (u + (r - u) / 3) ≠ 0 := by linarith
      have h3 : 2 + 2 * ((r - u) / u) / 3 ≠ 0 := by positivity
      rw [div_eq_div_iff h3 h2]; field_simp
private lemma rpow_one_div_neg_cancel {τ a : ℝ} (hτ : 1 < τ) (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / (τ - 1))) ^ (-(τ - 1)) = a⁻¹ := by
  have hτ1 : τ - 1 ≠ 0 := (sub_pos.mpr hτ).ne'
  rw [← Real.rpow_mul ha, show ((1 : ℝ) / (τ - 1)) * -(τ - 1) = -1 by field_simp,
    Real.rpow_neg_one]
private lemma tendsto_mul_exp_neg_sq_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlog))
  filter_upwards [hlog.eventually_ge_atTop (2 / c), eventually_ge_atTop (1 : ℕ)] with n hln hn1
  have hmul : 2 ≤ Real.log (n : ℝ) * c := (div_le_iff₀ hc).mp hln
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans (by positivity) hln
  have hexp_le : Real.exp (Real.log (n : ℝ) + -c * (Real.log (n : ℝ)) ^ 2) ≤
      Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  rwa [Real.exp_add, Real.exp_log (by exact_mod_cast hn1 : (0 : ℝ) < n)] at hexp_le
private lemma orderStat_compl_subset {τ α₁ α₂ : ℝ} {n : ℕ}
    (hτ : 1 < τ) (hα₁_pos : 0 < α₁) (hn2 : 2 ≤ n) (hlog2 : 2 ≤ Real.log (n : ℝ))
    (hi_le_n : Nat.floor ((Real.log (n : ℝ)) ^ 2) + 1 ≤ n)
    (htop_lo : (Nat.floor ((Real.log (n : ℝ)) ^ 2) + 1 : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
      α₁ ^ (τ - 1)) :
    (orderStatEvent τ α₁ α₂ n)ᶜ ⊆
      (⋃ i ∈ Finset.univ.filter
          (fun i : Fin n ↦ Nat.floor ((Real.log (n : ℝ)) ^ 2) < i.1 + 1),
        {d | (sortedStubs d i : ℝ) <
          α₁ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1))}) ∪
      (⋃ i ∈ Finset.univ.filter
          (fun i : Fin n ↦ Nat.floor ((Real.log (n : ℝ)) ^ 2) < i.1 + 1),
        {d | α₂ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) <
          (sortedStubs d i : ℝ)}) ∪
      {d | ((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / (τ - 1)) <
        (sortedStubs d ⟨0, by omega⟩ : ℝ)} := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog3 : (Real.log (n : ℝ)) ^ (3 : ℝ) = (Real.log (n : ℝ)) ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log (n : ℝ)) 3
  set iStar : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ 2); intro d hd; by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
  obtain ⟨⟨hgoodLo, hgoodHi⟩, hgoodMax⟩ := hnot
  have hbulk : ∀ i : Fin n, iStar < i.1 + 1 →
      α₁ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) ≤ (sortedStubs d i : ℝ) ∧
      (sortedStubs d i : ℝ) ≤ α₂ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) :=
    fun i hi ↦ ⟨not_lt.mp (hgoodLo i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)),
      not_lt.mp (hgoodHi i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))⟩
  refine hd ⟨fun i hi ↦ ⟨?_, ?_⟩, hbulk⟩
  · have h2 : ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) ^ ((1 : ℝ) / (τ - 1)) ≤
        α₁ * ((n : ℝ) / ((iStar : ℝ) + 1)) ^ ((1 : ℝ) / (τ - 1)) := by
      rw [show α₁ = (α₁ ^ (τ - 1)) ^ ((1 : ℝ) / (τ - 1)) by
          rw [← Real.rpow_mul hα₁_pos.le, mul_one_div_cancel hτ1.ne', Real.rpow_one],
        ← Real.mul_rpow (Real.rpow_nonneg hα₁_pos.le _) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)] at htop_lo ⊢
      have hi1 : (iStar : ℝ) + 1 ≠ 0 := by positivity
      calc (n : ℝ) = (n : ℝ) / ((iStar : ℝ) + 1) * ((iStar : ℝ) + 1) := by field_simp
        _ ≤ _ := (mul_le_mul_of_nonneg_left htop_lo (by positivity)).trans_eq (by ring)
    have h3 : (Real.log (n : ℝ)) ^ (-(3 : ℝ) / (τ - 1)) * (n : ℝ) ^ ((1 : ℝ) / (τ - 1)) =
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) ^ ((1 : ℝ) / (τ - 1)) := by
      rw [Real.div_rpow hn_pos.le (by positivity),
        show -(3 : ℝ) / (τ - 1) = -((3 : ℝ) * ((1 : ℝ) / (τ - 1))) by ring,
        Real.rpow_neg hlog_pos.le, Real.rpow_mul hlog_pos.le, hlog3, inv_mul_eq_div]
    exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_self hn_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) i.1])) (by positivity))
      (Real.rpow_nonneg hlog_pos.le _)).trans_eq h3).trans
      (h2.trans ((hbulk ⟨iStar, by omega⟩ (by change iStar < iStar + 1; omega)).1.trans
        (Nat.cast_le.mpr (antitone_sortedStubs d (Fin.mk_le_mk.mpr (by omega))))))
  · have heq : (Real.log (n : ℝ)) ^ ((3 : ℝ) / (τ - 1)) *
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ^ ((1 : ℝ) / (τ - 1)) =
        ((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / (τ - 1)) := by
      rw [show (3 : ℝ) / (τ - 1) = (3 : ℝ) * ((1 : ℝ) / (τ - 1)) by ring,
        Real.rpow_mul hlog_pos.le, ← Real.mul_rpow (by positivity) (by positivity), hlog3]
      congr 1; have := hlog_pos.ne'; field_simp
    refine (Nat.cast_le.mpr (antitone_sortedStubs d (Fin.mk_le_mk.mpr (Nat.zero_le _)))).trans
      ((not_lt.mp hgoodMax).trans (heq ▸ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hn_pos.le (by positivity)
          ((show (i.1 : ℝ) + 1 ≤ (iStar : ℝ) by exact_mod_cast hi).trans
            (Nat.floor_le (sq_nonneg _)))) (by positivity)) (Real.rpow_nonneg hlog_pos.le _)))
private lemma iidStubMeasure_sortedStubs_zero_gt_le {p : PMF ℕ} {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (iidStubMeasure p n).real {d | y < (sortedStubs d ⟨0, hn⟩ : ℝ)} ≤
      (n : ℝ) * pmfSurvival p y := by
  have heval : ∀ j : Fin n, (iidStubMeasure p n).real {d | y < (d j : ℝ)} = pmfSurvival p y :=
    fun j ↦ by
      rw [measureReal_def, iidStubMeasure_eval_pred p j (fun k ↦ y < (k : ℝ)),
        ← measureReal_def, pmfSurvival_def]
  have hsub : {d : Fin n → ℕ | y < (sortedStubs d ⟨0, hn⟩ : ℝ)} ⊆
      ⋃ j ∈ (univ : Finset (Fin n)), {d | y < (d j : ℝ)} := fun d hd ↦
    mem_iUnion₂.mpr ⟨sortStubEquiv d ⟨0, hn⟩, mem_univ _, hd⟩
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans_eq (by simp [heval])
private lemma orderStat_badLo_bound {p : PMF ℕ} {τ c₁ α₁ : ℝ} {n : ℕ}
    (hτ : 1 < τ) (hα₁ : 0 < α₁) (hp0 : p 0 = 0)
    (hsurv_lo : ∀ x : ℝ, 1 ≤ x → c₁ * x ^ (-(τ - 1)) ≤ pmfSurvival p x)
    (hA1 : 2 ≤ c₁ * α₁ ^ (-(τ - 1))) (hn_pos : (0 : ℝ) < n)
    {i : Fin n} (hi : Nat.floor ((Real.log (n : ℝ)) ^ 2) < i.1 + 1) :
    (iidStubMeasure p n).real {d | (sortedStubs d i : ℝ) <
      α₁ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1))} ≤
      Real.exp (-(1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  set r : ℝ := (i.1 : ℝ) + 1; have hr_pos : 0 < r := by positivity
  have hi_gt : (Real.log (n : ℝ)) ^ 2 < r :=
    (Nat.lt_floor_add_one _).trans_le (by dsimp only [r]; exact_mod_cast hi)
  set x : ℝ := α₁ * ((n : ℝ) / r) ^ ((1 : ℝ) / (τ - 1))
  by_cases hx1 : x < 1
  · have hsub0 : {d : Fin n → ℕ | (sortedStubs d i : ℝ) < x} ⊆
        ⋃ j : Fin n, {d : Fin n → ℕ | d j = 0} := fun d hd ↦
      mem_iUnion.mpr ⟨sortStubEquiv d i, Nat.lt_one_iff.mp
        (by exact_mod_cast (show (sortedStubs d i : ℝ) < x from hd).trans hx1)⟩
    have hnull : ∀ j : Fin n, iidStubMeasure p n {d | d j = 0} = 0 := fun j ↦ by
      rw [iidStubMeasure_eval_pred p j (fun k ↦ k = 0), show {k : ℕ | k = 0} = {0} from rfl,
        PMF.toMeasure_apply_singleton p 0 (measurableSet_singleton 0), hp0]
    rw [measureReal_def, measure_mono_null hsub0 (measure_iUnion_null hnull), ENNReal.toReal_zero]
    positivity
  · have hxpow : x ^ (-(τ - 1)) = α₁ ^ (-(τ - 1)) * (r / (n : ℝ)) := by
      dsimp only [x]
      rw [Real.mul_rpow hα₁.le (by positivity), rpow_one_div_neg_cancel hτ (by positivity),
        inv_div]
    have hsurv : 2 * r ≤ (n : ℝ) * pmfSurvival p x :=
      ((mul_le_mul_of_nonneg_right hA1 hr_pos.le).trans_eq (by
        rw [hxpow]; have := hn_pos.ne'; field_simp)).trans
        (mul_le_mul_of_nonneg_left (hsurv_lo x (le_of_not_gt hx1)) hn_pos.le)
    have hch := (iidStubMeasure_count_gt_bounds (p := p) (n := n) (x := x) (r := r)).1
      hr_pos (by linarith)
    refine (measureReal_mono fun d hd ↦ ?_).trans (hch.trans (Real.exp_le_exp.mpr ?_))
    · have hle : (#(univ.filter fun j ↦ x < (d j : ℝ)) : ℝ) ≤ (i.1 : ℝ) := by
        exact_mod_cast Nat.le_of_not_lt
          ((card_gt_iff_sortedStubs_gt d i x).not.mp (not_lt.mpr (le_of_lt hd)))
      change (#(univ.filter fun j ↦ x < (d j : ℝ)) : ℝ) ≤ r; dsimp only [r]; linarith
    · set u : ℝ := (n : ℝ) * pmfSurvival p x
      have : r / 4 ≤ (u - r) ^ 2 / (2 * u) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      rw [neg_div]; linarith
private lemma orderStat_badHi_bound {p : PMF ℕ} {τ c₂ α₂ : ℝ} {n : ℕ}
    (hτ : 1 < τ) (hα₂ : 2 ≤ α₂)
    (hsurv_hi : ∀ x : ℝ, 1 ≤ x → pmfSurvival p x ≤ c₂ * x ^ (-(τ - 1)))
    (hA2 : c₂ * α₂ ^ (-(τ - 1)) ≤ 1 / 2) (hn_pos : (0 : ℝ) < n)
    {i : Fin n} (hi : Nat.floor ((Real.log (n : ℝ)) ^ 2) < i.1 + 1) :
    (iidStubMeasure p n).real {d |
      α₂ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) < (sortedStubs d i : ℝ)} ≤
      Real.exp (-(1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  set r : ℝ := (i.1 : ℝ) + 1; have hr_pos : 0 < r := by positivity
  have hi_gt : (Real.log (n : ℝ)) ^ 2 < r :=
    (Nat.lt_floor_add_one _).trans_le (by dsimp only [r]; exact_mod_cast hi)
  set x : ℝ := α₂ * ((n : ℝ) / r) ^ ((1 : ℝ) / (τ - 1))
  have hx_ge : 1 ≤ x := by
    have hr_le_n : r ≤ (n : ℝ) := by dsimp only [r]; exact_mod_cast Nat.succ_le_of_lt i.2
    have := Real.one_le_rpow ((one_le_div hr_pos).mpr hr_le_n)
      (by positivity : 0 ≤ (1 : ℝ) / (τ - 1))
    dsimp only [x]; nlinarith
  have hxpow : x ^ (-(τ - 1)) = α₂ ^ (-(τ - 1)) * (r / (n : ℝ)) := by
    dsimp only [x]
    rw [Real.mul_rpow (by linarith) (by positivity), rpow_one_div_neg_cancel hτ (by positivity),
      inv_div]
  have hsurv : (n : ℝ) * pmfSurvival p x ≤ r / 2 :=
    ((mul_le_mul_of_nonneg_left (hsurv_hi x hx_ge) hn_pos.le).trans_eq (by
      rw [hxpow]; have := hn_pos.ne'; field_simp)).trans
      ((mul_le_mul_of_nonneg_right hA2 hr_pos.le).trans_eq (by ring))
  have hch := (iidStubMeasure_count_gt_bounds (p := p) (n := n) (x := x) (r := r)).2 (by linarith)
  refine (measureReal_mono fun d hd ↦ ?_).trans (hch.trans (Real.exp_le_exp.mpr ?_))
  · change r ≤ (#(univ.filter fun j ↦ x < (d j : ℝ)) : ℝ)
    dsimp only [r]; exact_mod_cast Nat.succ_le_of_lt ((card_gt_iff_sortedStubs_gt d i x).mp hd)
  · set u : ℝ := (n : ℝ) * pmfSurvival p x
    have hu_nn : 0 ≤ u := mul_nonneg hn_pos.le measureReal_nonneg
    have : r / 12 ≤ (r - u) ^ 2 / (2 * (u + (r - u) / 3)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [neg_div]; linarith
/-- **Simultaneous order statistics for power-law stub counts (i.i.d. measure)**: for $\tau > 1$,
$p(0) = 0$, and $c_1 x^{-(\tau-1)} \le \bar{F}(x) \le c_2 x^{-(\tau-1)}$ ($x \ge 1$), there exist
$0 < \alpha_1 \le \alpha_2$ with $\mathbb{P}_p^{\otimes n}(\mathcal{A}_n) \to 1$. -/
theorem tendsto_iidStubMeasure_orderStatEvent {p : PMF ℕ} {τ c₁ c₂ : ℝ}
    (hτ : 1 < τ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hp0 : p 0 = 0)
    (hsurv_lo : ∀ x : ℝ, 1 ≤ x → c₁ * x ^ (-(τ - 1)) ≤ pmfSurvival p x)
    (hsurv_hi : ∀ x : ℝ, 1 ≤ x → pmfSurvival p x ≤ c₂ * x ^ (-(τ - 1))) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ ≤ α₂ ∧
      Tendsto (fun n : ℕ ↦ (iidStubMeasure p n).real (orderStatEvent τ α₁ α₂ n))
        atTop (𝓝 1) := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ; have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  let α₁ : ℝ := min (1 / 2) ((c₁ / 2) ^ ((1 : ℝ) / (τ - 1)))
  let α₂ : ℝ := max 2 ((2 * c₂) ^ ((1 : ℝ) / (τ - 1)))
  have hα₁_pos : 0 < α₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hα₂_ge : 2 ≤ α₂ := le_max_left _ _
  have hA1 : 2 ≤ c₁ * α₁ ^ (-(τ - 1)) := by
    have hpow : α₁ ^ (τ - 1) ≤ c₁ / 2 := (Real.rpow_le_rpow hα₁_pos.le (min_le_right _ _)
      hτ1.le).trans_eq (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ1.ne',
        Real.rpow_one])
    rw [Real.rpow_neg hα₁_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hα₁_pos _)]; linarith
  have hA2 : c₂ * α₂ ^ (-(τ - 1)) ≤ 1 / 2 := by
    have hpow : 2 * c₂ ≤ α₂ ^ (τ - 1) :=
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ1.ne',
        Real.rpow_one] : 2 * c₂ = ((2 * c₂) ^ ((1 : ℝ) / (τ - 1))) ^ (τ - 1)).trans_le
        (Real.rpow_le_rpow (Real.rpow_pos_of_pos (by positivity) _).le (le_max_right _ _) hτ1.le)
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]; linarith
  refine ⟨α₁, α₂, hα₁_pos,
    ((min_le_left _ _).trans (by norm_num : (1 / 2 : ℝ) ≤ 2)).trans hα₂_ge,
    tendsto_probReal_one_of_compl_zero (fun _ ↦ inferInstance) ?_⟩
  have hlog_inf : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_sq_div :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) one_pos).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [Real.rpow_two, Real.rpow_one]
  have hupper_tendsto : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) * Real.exp (-(1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2)) +
        c₂ / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_mul_exp_neg_sq_log (c := (1 / 20 : ℝ)) (by norm_num)).const_mul 2).add
      ((tendsto_const_nhds (x := c₂)).div_atTop hlog_inf)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_tendsto
  filter_upwards [eventually_ge_atTop 2, hlog_inf.eventually_ge_atTop 2,
    hlog_sq_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hlog_inf).eventually
      (Iic_mem_nhds (Real.rpow_pos_of_pos hα₁_pos (τ - 1)))] with n hn2 hlog2 hsq h4n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set iStar : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ 2)
  have hfl : (iStar : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hi_le_n : iStar + 1 ≤ n := by
    rw [div_lt_iff₀ hn_pos] at hsq
    exact_mod_cast (show ((iStar + 1 : ℕ) : ℝ) ≤ (n : ℝ) by
      push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2])
  have htop_lo : ((iStar : ℝ) + 1) / (Real.log (n : ℝ)) ^ 3 ≤ α₁ ^ (τ - 1) :=
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity) :
      _ ≤ (2 * (Real.log (n : ℝ)) ^ 2) / (Real.log (n : ℝ)) ^ 3).trans
      ((by have := hlog_pos.ne'; field_simp : _ = 2 / Real.log (n : ℝ)).trans_le h4n)
  let bulkIdx : Finset (Fin n) := univ.filter (fun i : Fin n ↦ iStar < i.1 + 1)
  have hbound_lo := fun i (hi : i ∈ bulkIdx) ↦
    orderStat_badLo_bound hτ hα₁_pos hp0 hsurv_lo hA1 hn_pos (mem_filter.mp hi).2
  have hbound_hi := fun i (hi : i ∈ bulkIdx) ↦
    orderStat_badHi_bound hτ hα₂_ge hsurv_hi hA2 hn_pos (mem_filter.mp hi).2
  have hbound_max : (iidStubMeasure p n).real
      {d | ((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / (τ - 1)) <
        (sortedStubs d ⟨0, by omega⟩ : ℝ)} ≤ c₂ / Real.log (n : ℝ) :=
    (iidStubMeasure_sortedStubs_zero_gt_le (by omega) _).trans
      ((mul_le_mul_of_nonneg_left (hsurv_hi _ (Real.one_le_rpow
        (by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]) (by positivity)))
        hn_pos.le).trans_eq (by
          rw [rpow_one_div_neg_cancel hτ (by positivity)]
          have := hn_pos.ne'; have := hlog_pos.ne'; field_simp))
  have hcard_bulk : (#bulkIdx : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  have hu_all : (iidStubMeasure p n).real (orderStatEvent τ α₁ α₂ n)ᶜ ≤
      (∑ i ∈ bulkIdx, (iidStubMeasure p n).real {d | (sortedStubs d i : ℝ) <
        α₁ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1))}) +
      (∑ i ∈ bulkIdx, (iidStubMeasure p n).real {d |
        α₂ * ((n : ℝ) / (i.1 + 1 : ℝ)) ^ ((1 : ℝ) / (τ - 1)) < (sortedStubs d i : ℝ)}) +
      (iidStubMeasure p n).real {d | ((n : ℝ) * Real.log (n : ℝ)) ^
        ((1 : ℝ) / (τ - 1)) < (sortedStubs d ⟨0, by omega⟩ : ℝ)} :=
    (measureReal_mono (orderStat_compl_subset hτ hα₁_pos hn2 hlog2 hi_le_n htop_lo)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_biUnion_finset_le _ _)
          (measureReal_biUnion_finset_le _ _))) le_rfl))
  have hsum_lo := (sum_le_sum hbound_lo).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have hsum_hi := (sum_le_sum hbound_hi).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have hexp_nn : 0 ≤ Real.exp (-(1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) := (Real.exp_pos _).le
  nlinarith
/-- **Simultaneous order statistics under the even-conditioned stub law**: for $|\beta(p)| < 1$
and power-law survival bounds ($\tau > 1$), $\mathbb{P}_{p,n}^{\mathrm{even}}(\mathcal{A}_n)$
tends to $1$. -/
theorem tendsto_evenCondStubMeasure_orderStatEvent {p : PMF ℕ} {τ c₁ c₂ : ℝ}
    (hβ : |parityBias p| < 1) (hτ : 1 < τ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hp0 : p 0 = 0)
    (hsurv_lo : ∀ x : ℝ, 1 ≤ x → c₁ * x ^ (-(τ - 1)) ≤ pmfSurvival p x)
    (hsurv_hi : ∀ x : ℝ, 1 ≤ x → pmfSurvival p x ≤ c₂ * x ^ (-(τ - 1))) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ ≤ α₂ ∧
      Tendsto (fun n : ℕ ↦ (evenCondStubMeasure p n).real (orderStatEvent τ α₁ α₂ n))
        atTop (𝓝 1) := by
  obtain ⟨α₁, α₂, hα₁, hα₁₂, hiid⟩ :=
    tendsto_iidStubMeasure_orderStatEvent hτ hc₁ hc₂ hp0 hsurv_lo hsurv_hi
  exact ⟨α₁, α₂, hα₁, hα₁₂, tendsto_evenCondStubMeasure_one_of_iid hβ hiid⟩

/-! ### 5. Small-Set Stub-Volume Upper Bound Under Finite Mean -/
/-- **Small-set stub-volume upper bound under finite mean**: for finite-mean `p : PMF ℕ` with
$|\beta(p)| < 1$ and $\varepsilon > 0$, there is $\eta > 0$ such that w.h.p. under
$\mathbb{P}_{p,n}^{\mathrm{even}}$, $|A| \le \eta n \implies \sum_{A} d_v \le \varepsilon n$. -/
theorem exists_tendsto_evenCondStubMeasure_smallSet_stubVolume_le {p : PMF ℕ}
    (hβ : |parityBias p| < 1) (hmean_int : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      Tendsto (fun n : ℕ ↦ (evenCondStubMeasure p n).real
        {d : Fin n → ℕ | ∀ A : Finset (Fin n), (#A : ℝ) ≤ η * (n : ℝ) →
          (∑ v ∈ A, (d v : ℝ)) ≤ ε * (n : ℝ)}) atTop (𝓝 1) := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_tail_integral_zero (fun k ↦ Nat.cast_nonneg k) hmean_int).eventually
      (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  let M : ℕ := max M₀ 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (le_max_right M₀ 1 : 1 ≤ M)
  refine ⟨ε / (2 * (M : ℝ)), by positivity, tendsto_evenCondStubMeasure_one_of_iid hβ
    (tendsto_probReal_one_of_compl_zero (fun _ ↦ inferInstance) ?_)⟩
  let fM : ℕ → ℝ := fun k ↦ if M < k then (k : ℝ) else 0
  have hfM_nn : ∀ k, 0 ≤ fM k := fun k ↦ by dsimp only [fM]; split_ifs <;> positivity
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (weak_law_nonneg_pmf hfM_nn (integrable_tail_nat hmean_int M)
      (sub_pos.mpr (hM₀ M (le_max_left M₀ 1))))
  intro d hd; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hd ⊢
  obtain ⟨A, hA_card, hA_gt⟩ := hd
  have hsum_le : ∑ v ∈ A, (d v : ℝ) ≤ (#A : ℝ) * (M : ℝ) + ∑ v : Fin n, fM (d v) :=
    ((sum_le_sum (f := fun v ↦ (d v : ℝ)) (g := fun v ↦ (M : ℝ) + fM (d v)) fun v _ ↦ by
        dsimp only [fM]; split_ifs with hgt
        · linarith
        · linarith [show (d v : ℝ) ≤ M by exact_mod_cast Nat.le_of_not_lt hgt]).trans_eq
      (by rw [sum_add_distrib, sum_const, nsmul_eq_mul])).trans
      (add_le_add le_rfl (sum_le_univ_sum_of_nonneg fun v ↦ hfM_nn (d v)))
  have hAM : (#A : ℝ) * (M : ℝ) ≤ (ε / 2) * (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hA_card hM_pos.le).trans_eq (by have := hM_pos.ne'; field_simp)
  exact (show (ε / 2 - ∫ k, fM k ∂p.toMeasure) * n <
    ∑ v : Fin n, fM (d v) - n * ∫ k, fM k ∂p.toMeasure by nlinarith).le.trans (le_abs_self _)

/-! ### 6. Non-Vacuity Witness -/
/-- Non-vacuity witness: the uniform PMF on `{1, 2}` has `parityBias = 0`, `evenStubProb = 1 / 2`
for all `n ≥ 1`, and finite positive mean `3 / 2`. -/
theorem exists_evenStubProb_witness :
    ∃ p : PMF ℕ, |parityBias p| < 1 ∧ (∀ n : ℕ, 1 ≤ n → evenStubProb p n = 1 / 2) ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure ∧
      0 < ∫ k : ℕ, (k : ℝ) ∂p.toMeasure := by
  let p : PMF ℕ := PMF.ofFinset
    (fun k : ℕ ↦ if k = 1 ∨ k = 2 then (1 / 2 : ℝ≥0∞) else 0) ({1, 2} : Finset ℕ)
    (by rw [sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [ENNReal.inv_two_add_inv_two])
    (fun k hk ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk])
  have hp0 : ∀ k : ℕ, k ∉ ({1, 2} : Finset ℕ) → (p k).toReal = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [p, hk]
  have hbias : parityBias p = 0 := by
    rw [parityBias_def, tsum_eq_sum (s := ({1, 2} : Finset ℕ))
      (fun k hk ↦ by rw [hp0 k hk, mul_zero]), sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [p]
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) p.toMeasure := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2 ?_
    rw [ae_iff, PMF.toMeasure_apply p MeasurableSet.of_discrete, tsum_eq_zero_iff]
    intro k; by_cases hk : k ∈ ({k : ℕ | ¬ ‖(k : ℝ)‖ ≤ 2} : Set ℕ)
    · rw [indicator_of_mem hk]
      have hk2 : 2 < k := by
        simp only [mem_ofPred_eq, Real.norm_eq_abs, Nat.abs_cast, not_le] at hk
        exact_mod_cast hk
      simp [p, show k ≠ 1 by omega, show k ≠ 2 by omega]
    · exact indicator_of_notMem hk _
  have hmean : ∫ k : ℕ, (k : ℝ) ∂p.toMeasure = 3 / 2 := by
    rw [p.integral_eq_tsum _ hint, tsum_eq_sum (s := ({1, 2} : Finset ℕ))
      (fun k hk ↦ by rw [hp0 k hk, zero_smul]), sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [p]; norm_num
  exact ⟨p, by rw [hbias]; norm_num,
    fun n hn ↦ by rw [evenStubProb_eq, hbias, zero_pow (by omega)]; norm_num,
    hint, by rw [hmean]; norm_num⟩

end ProbabilityTheory.ConfigurationModel
