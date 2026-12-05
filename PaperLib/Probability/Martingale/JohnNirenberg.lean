module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping

import PaperLib.Probability.Martingale.Transform.Basic
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppedValue

/-!
# Discrete Martingale $\mathrm{BMO}_2$, John--Nirenberg Integrability, and $L \log L$ Bounds

This module develops discrete-time martingale $\mathrm{BMO}_2$ theory, the discrete martingale
John--Nirenberg exponential-integrability theorem, $L \log L$ set-integral bounds from exponential
moments, and the $L^2$ contraction and $\mathrm{BMO}_2$ boundedness of discrete Doob martingale
transforms, together with non-vacuity witnesses on `Fin 2 → Bool`:

1. **Exponential-moment to $L \log L$ set-integral bounds**:
   - `ProbabilityTheory.integrable_of_integral_exp_le`: any nonnegative strongly measurable random
     variable $F$ with $\exp(c F) \in L^1(\mathbb{P})$ for some $c > 0$ belongs to
     $L^1(\mathbb{P})$.
   - `ProbabilityTheory.setIntegral_le_of_integral_exp_le`: if $\int_\Omega \exp(c F)\,d\mathbb{P}
     \le C$ with $c > 0$ and $C \ge 1$, then for every measurable event $A$,
     $\int_A F\,d\mathbb{P} \le \frac{C + 1}{c} \mathbb{P}^{\mathrm{real}}(A)
     \bigl(1 + \log(1 / \mathbb{P}^{\mathrm{real}}(A))\bigr)$.
2. **Discrete-time martingale $\mathrm{BMO}_2$ and John--Nirenberg exponential integrability**:
   - `ProbabilityTheory.IsDiscreteBMO2`: stopping-time $\mathrm{BMO}_2$ predicate requiring
     $\mathbb{E}[(M_k - M_\tau)^2 \mid \mathcal{F}_\tau] \le B^2$ $\mathbb{P}$-a.s.\ for all
     stopping times $\tau \le k$, with equivalent set-integral and deterministic-time
     characterizations (`ProbabilityTheory.isDiscreteBMO2_iff_setIntegral`,
     `ProbabilityTheory.isDiscreteBMO2_iff_const_setIntegral`).
   - `ProbabilityTheory.measureReal_exists_le_abs_gt_le_of_discrete_bmo2`,
     `ProbabilityTheory.integral_exp_le_of_discrete_bmo2`, and
     `ProbabilityTheory.integral_exp_le_of_discrete_bmo2_ae`: geometric tail decay
     $\mathbb{P}^{\mathrm{real}}(\{|M_k| > n(2B + K)\}) \le 4^{-n}$ and exponential integrability
     $\int_\Omega \exp\bigl(\frac{\log 2}{2B + K} |M_k|\bigr)\,d\mathbb{P} \le 4$.
3. **Discrete Doob martingale transforms**:
   - `ProbabilityTheory.doobStep` and `ProbabilityTheory.martingaleTransformSeq`: martingale
     difference sequence
     $d_j = \mathbb{P}[u \mid \mathcal{F}_{j+1}] - \mathbb{P}[u \mid \mathcal{F}_j]$
     and transformed sequence $\sum_{j < n} \theta_j d_j$.
   - `ProbabilityTheory.martingale_martingaleTransformSeq`,
     `ProbabilityTheory.ae_abs_doobStep_le`,
     `ProbabilityTheory.integral_sq_martingaleTransformSeq_le`,
     `ProbabilityTheory.bmo2_martingaleTransformSeq`,
     `ProbabilityTheory.doobMartingaleTransform_bmo2`,
     `ProbabilityTheory.exists_exp_integral_le_martingaleTransformSeq`, and
     `ProbabilityTheory.setIntegral_martingaleTransformSeq_le`: martingale preservation, $L^2$
     contraction, $\mathrm{BMO}_2$ bound with $B = 2$, exponential integrability with rate
     $\log(2)/6$, and $L \log L$ set-integral bound.
4. **Non-vacuity witnesses on `Fin 2 → Bool`**:
   - `ProbabilityTheory.exists_nontrivial_discrete_bmo2_witness` and
     `ProbabilityTheory.exists_nontrivial_doobMartingaleTransform_witness`: explicit two-step
     symmetric random walk and alternating Doob martingale transform witnesses on the two-coin
     product probability space.

## Main declarations

* `ProbabilityTheory.integrable_of_integral_exp_le`,
  `ProbabilityTheory.setIntegral_le_of_integral_exp_le`
* `ProbabilityTheory.IsDiscreteBMO2`, `ProbabilityTheory.isDiscreteBMO2_def`,
  `ProbabilityTheory.isDiscreteBMO2_iff_setIntegral`,
  `ProbabilityTheory.isDiscreteBMO2_iff_const_setIntegral`
* `ProbabilityTheory.measureReal_exists_le_abs_gt_le_of_discrete_bmo2`,
  `ProbabilityTheory.integral_exp_le_of_discrete_bmo2`,
  `ProbabilityTheory.integral_exp_le_of_discrete_bmo2_ae`
* `ProbabilityTheory.doobStep`, `ProbabilityTheory.martingaleTransformSeq`,
  `ProbabilityTheory.martingale_martingaleTransformSeq`,
  `ProbabilityTheory.ae_abs_doobStep_le`,
  `ProbabilityTheory.integral_sq_martingaleTransformSeq_le`,
  `ProbabilityTheory.bmo2_martingaleTransformSeq`,
  `ProbabilityTheory.doobMartingaleTransform_bmo2`,
  `ProbabilityTheory.exists_exp_integral_le_martingaleTransformSeq`,
  `ProbabilityTheory.setIntegral_martingaleTransformSeq_le`
* `ProbabilityTheory.exists_nontrivial_discrete_bmo2_witness`,
  `ProbabilityTheory.exists_nontrivial_doobMartingaleTransform_witness`
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Exponential-moment to $L \log L$ set-integral bounds -/

section ExponentialMomentsToLLogL

/-- A nonnegative strongly measurable random variable $F$ whose exponential $\exp(c F)$ is
integrable for some $c > 0$ is itself integrable. -/
theorem integrable_of_integral_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} (hF_meas : AEStronglyMeasurable F P)
    (hF_nonneg : ∀ ω, 0 ≤ F ω) {c : ℝ} (hc : 0 < c)
    (hexp_int : Integrable (fun ω ↦ Real.exp (c * F ω)) P) :
    Integrable F P := by
  refine (hexp_int.const_mul c⁻¹).mono' hF_meas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hF_nonneg ω)]
  have h1 : c * F ω ≤ Real.exp (c * F ω) := by linarith [Real.add_one_le_exp (c * F ω)]
  have h2 : c⁻¹ * (c * F ω) ≤ c⁻¹ * Real.exp (c * F ω) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2

/-- Exponential-moment to $L \log L$ set-integral bound: on a probability space
$(\Omega, \mathbb{P})$, if $F \ge 0$ satisfies $\int_\Omega \exp(c F)\,d\mathbb{P} \le C$ for
some $c > 0$ and $C \ge 1$, then for every measurable event $A \subseteq \Omega$,
$$\int_A F\,d\mathbb{P} \le \frac{C + 1}{c} \, \mathbb{P}^{\mathrm{real}}(A) \,
\Bigl(1 + \log\frac{1}{\mathbb{P}^{\mathrm{real}}(A)}\Bigr).$$ -/
theorem setIntegral_le_of_integral_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hF_meas : AEStronglyMeasurable F P)
    (hF_nonneg : ∀ ω, 0 ≤ F ω) {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C)
    (hexp_int : Integrable (fun ω ↦ Real.exp (c * F ω)) P)
    (hexp_le : ∫ ω, Real.exp (c * F ω) ∂P ≤ C)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, F ω ∂P ≤
      ((C + 1) / c) * P.real A * (1 + Real.log (1 / P.real A)) := by
  set p : ℝ := P.real A
  by_cases hp0 : p = 0
  · simp [hp0, Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top P A)).mp hp0)]
  · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hlog_nonneg : 0 ≤ Real.log (1 / p) :=
      Real.log_nonneg ((one_le_div hp_pos).mpr measureReal_le_one)
    set T : ℝ := (1 / c) * Real.log (1 / p)
    have hexp_neg_cT : Real.exp (-(c * T)) = p := by
      have hcT : -(c * T) = Real.log p := by simp only [T, one_div, Real.log_inv]; field_simp
      rw [hcT, Real.exp_log hp_pos]
    have hpt : ∀ ω, F ω ≤ T + (p / c) * Real.exp (c * F ω) := fun ω ↦ by
      have hself : c * F ω - c * T ≤ Real.exp (c * F ω - c * T) := by
        linarith [Real.add_one_le_exp (c * F ω - c * T)]
      have hexp_eq : Real.exp (c * F ω - c * T) = p * Real.exp (c * F ω) := by
        rw [sub_eq_add_neg, Real.exp_add, hexp_neg_cT, mul_comm]
      have hmul : c⁻¹ * (c * F ω) ≤ c⁻¹ * (c * T + p * Real.exp (c * F ω)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)
      have hsimp :
          c⁻¹ * (c * T + p * Real.exp (c * F ω)) = T + (p / c) * Real.exp (c * F ω) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]; ring
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, hsimp] at hmul
    have hF_int := integrable_of_integral_exp_le hF_meas hF_nonneg hc hexp_int
    have hT_int : IntegrableOn (fun _ : Ω ↦ T) A P := integrableOn_const (measure_lt_top P A).ne
    have hint_le := setIntegral_mono_on hF_int.integrableOn
      (hT_int.add (hexp_int.const_mul (p / c)).integrableOn) hA fun ω _ ↦ hpt ω
    have hint_rhs : ∫ ω in A, (T + (p / c) * Real.exp (c * F ω)) ∂P =
        T * p + (p / c) * ∫ ω in A, Real.exp (c * F ω) ∂P := by
      rw [integral_add hT_int (hexp_int.const_mul (p / c)).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm p T, integral_const_mul]
    have hexp_set_le : ∫ ω in A, Real.exp (c * F ω) ∂P ≤ C :=
      (setIntegral_le_integral hexp_int (.of_forall fun ω ↦ (Real.exp_pos _).le)).trans hexp_le
    have hterm1 : T * p ≤ ((C + 1) / c) * p * Real.log (1 / p) := by
      rw [show T * p = (1 / c) * p * Real.log (1 / p) by simp only [T]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc.le) hp_pos.le)
        hlog_nonneg
    have hterm2 : (p / c) * ∫ ω in A, Real.exp (c * F ω) ∂P ≤ ((C + 1) / c) * p :=
      (mul_le_mul_of_nonneg_left hexp_set_le (div_nonneg hp_pos.le hc.le)).trans
        ((show (p / c) * C = (C / c) * p by ring) ▸ mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hc.le) hp_pos.le)
    linarith [hint_le.trans_eq hint_rhs,
      show ((C + 1) / c) * p * (1 + Real.log (1 / p)) =
        ((C + 1) / c) * p * Real.log (1 / p) + ((C + 1) / c) * p by ring]

end ExponentialMomentsToLLogL

/-! ### 2. Discrete martingale $\mathrm{BMO}_2$ and John--Nirenberg exponential integrability -/

section DiscreteBMO2AndJohnNirenberg

/-- Discrete-time stopping-time $\mathrm{BMO}_2$ condition up to horizon $k$ with constant $B$:
for every stopping time $\tau \le k$,
$\mathbb{E}[(M_k - M_\tau)^2 \mid \mathcal{F}_\tau] \le B^2$ $\mathbb{P}$-almost everywhere. -/
def IsDiscreteBMO2 {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ), (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
    ∀ᵐ ω ∂P, P[fun ω' ↦ (M k ω' - stoppedValue M τ ω') ^ 2 |
      hτ.measurableSpace] ω ≤ B ^ 2

/-- Definitional equivalence for `IsDiscreteBMO2`. -/
theorem isDiscreteBMO2_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (k : ℕ) (B : ℝ) :
    IsDiscreteBMO2 P ℱ M k B ↔
      ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ), (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
        ∀ᵐ ω ∂P, P[fun ω' ↦ (M k ω' - stoppedValue M τ ω') ^ 2 |
          hτ.measurableSpace] ω ≤ B ^ 2 :=
  Iff.rfl

private lemma ae_condExp_le_of_forall_setIntegral_le
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f P) {C : ℝ}
    (hle : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂P ≤ C * P.real s) :
    P[f | m] ≤ᵐ[P] fun _ ↦ C := by
  refine ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp) (integrable_const C) fun s hs _ ↦ ?_)
  have htrim : ∫ x in s, P[f | m] x ∂P.trim hm = ∫ x in s, P[f | m] x ∂P :=
    (setIntegral_trim (μ := P) hm stronglyMeasurable_condExp hs).symm
  rw [htrim, setIntegral_condExp hm hf hs, setIntegral_const, smul_eq_mul,
    mul_comm ((P.trim hm).real s) C, measureReal_def, trim_measurableSet_eq hm hs,
    ← measureReal_def]
  exact hle s hs

/-- Set-integral characterization of `IsDiscreteBMO2` when stopped squared increments are
integrable. -/
theorem isDiscreteBMO2_iff_setIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {k : ℕ} {B : ℝ}
    (hint : ∀ (τ : Ω → WithTop ℕ), IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      Integrable (fun ω ↦ (M k ω - stoppedValue M τ ω) ^ 2) P) :
    IsDiscreteBMO2 P ℱ M k B ↔
      ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ), (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
        ∀ E : Set Ω, MeasurableSet[hτ.measurableSpace] E →
          ∫ ω in E, (M k ω - stoppedValue M τ ω) ^ 2 ∂P ≤ B ^ 2 * P.real E := by
  constructor
  · intro hbmo τ hτ hτ_le E hE
    rw [← setIntegral_condExp hτ.measurableSpace_le (hint τ hτ hτ_le) hE]
    exact (setIntegral_mono_ae integrable_condExp.integrableOn
      (integrableOn_const (measure_lt_top P E).ne) (hbmo τ hτ hτ_le)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  · exact fun hset τ hτ hτ_le ↦
      ae_condExp_le_of_forall_setIntegral_le hτ.measurableSpace_le
        (hint τ hτ hτ_le) (hset τ hτ hτ_le)

private lemma stoppedValue_eq_sum_of_le_const
    {Ω : Type*} (M : ℕ → Ω → ℝ) {τ : Ω → WithTop ℕ} {k : ℕ}
    (hτ_le : ∀ ω, τ ω ≤ (k : WithTop ℕ)) (ω : Ω) :
    stoppedValue M τ ω =
      ∑ j ∈ Finset.range (k + 1), if τ ω = (j : WithTop ℕ) then M j ω else 0 := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
  have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hm ▸ hτ_le ω)))
  rw [Finset.sum_eq_single m]
  · simp [stoppedValue_of_eq hm.symm, ← hm]
  · intro j _ hjm
    simp [show τ ω ≠ (j : WithTop ℕ) from fun h ↦ hjm (WithTop.coe_injective (hm ▸ h).symm)]
  · exact fun hm_not ↦ absurd hmem hm_not

/-- Deterministic-time set-integral characterization of `IsDiscreteBMO2`: `IsDiscreteBMO2 P ℱ M k B`
holds if and only if for every deterministic index `j ≤ k` and every `ℱ j`-measurable set `E`,
`∫ ω in E, (M k ω - M j ω) ^ 2 ∂P ≤ B ^ 2 * P.real E`. -/
theorem isDiscreteBMO2_iff_const_setIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {k : ℕ} {B : ℝ}
    (hint : ∀ j ≤ k, Integrable (fun ω ↦ (M k ω - M j ω) ^ 2) P) :
    IsDiscreteBMO2 P ℱ M k B ↔
      ∀ j ≤ k, ∀ E : Set Ω, MeasurableSet[ℱ j] E →
        ∫ ω in E, (M k ω - M j ω) ^ 2 ∂P ≤ B ^ 2 * P.real E := by
  have hint_stop : ∀ (τ : Ω → WithTop ℕ), IsStoppingTime ℱ τ →
      (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      Integrable (fun ω ↦ (M k ω - stoppedValue M τ ω) ^ 2) P := fun τ hτ hτ_le ↦ by
    have hpt : (fun ω ↦ (M k ω - stoppedValue M τ ω) ^ 2) = ∑ j ∈ Finset.range (k + 1),
        {ω | τ ω = (j : WithTop ℕ)}.indicator (fun ω ↦ (M k ω - M j ω) ^ 2) := by
      ext ω; simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      obtain ⟨m, hm⟩ :=
        WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
      have hmk := WithTop.coe_le_coe.mp (hm ▸ hτ_le ω)
      rw [Finset.sum_eq_single m]
      · simp [stoppedValue_of_eq hm.symm, ← hm]
      · intro j _ hjm
        simp [show τ ω ≠ (j : WithTop ℕ) from fun h ↦ hjm (WithTop.coe_injective (hm ▸ h).symm)]
      · exact fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) hm_not
    rw [hpt]
    exact integrable_finsetSum' _ fun j hj ↦
      (hint j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).indicator
        (ℱ.le j _ (hτ.measurableSet_eq j))
  rw [isDiscreteBMO2_iff_setIntegral hint_stop]
  constructor
  · intro hstop j hjk E hE
    have hE' : MeasurableSet[(isStoppingTime_const ℱ j).measurableSpace] E := by
      rwa [IsStoppingTime.measurableSpace_const]
    have hres := hstop (fun _ ↦ (j : WithTop ℕ)) (isStoppingTime_const ℱ j)
      (fun _ ↦ WithTop.coe_le_coe.mpr hjk) E hE'
    rwa [show stoppedValue M (fun _ : Ω ↦ (j : WithTop ℕ)) = M j from
      funext fun _ ↦ stoppedValue_of_eq rfl] at hres
  · intro hconst τ hτ hτ_le E hE
    let S : ℕ → Set Ω := fun j ↦ E ∩ {ω | τ ω = (j : WithTop ℕ)}
    have hE_eq : E = ⋃ j ∈ Finset.range (k + 1), S j := by
      ext ω; simp only [S, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
        exists_prop]
      refine ⟨fun hω ↦ ?_, fun ⟨_, _, hω, _⟩ ↦ hω⟩
      obtain ⟨m, hm⟩ :=
        WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
      exact ⟨m, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hm ▸ hτ_le ω)), hω, hm.symm⟩
    have hS_meas_m0 : ∀ j, MeasurableSet (S j) := fun j ↦
      (hτ.measurableSpace_le E hE).inter (ℱ.le j _ (hτ.measurableSet_eq j))
    have hS_disj : PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) S := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro ω hi hj
      exact hij (WithTop.coe_injective (hi.2.symm.trans hj.2))
    have hS_Fj : ∀ j ∈ Finset.range (k + 1), MeasurableSet[ℱ j] (S j) := fun j _ ↦
      (hτ.measurableSet_inter_eq_iff E j).mp (hE.inter (hτ.measurableSet_eq_of_countable' j))
    have hsum_int : ∫ ω in E, (M k ω - stoppedValue M τ ω) ^ 2 ∂P =
        ∑ j ∈ Finset.range (k + 1), ∫ ω in S j, (M k ω - M j ω) ^ 2 ∂P := by
      rw [hE_eq, integral_biUnion_finset (Finset.range (k + 1)) (fun j _ ↦ hS_meas_m0 j)
        hS_disj (fun j _ ↦ (hint_stop τ hτ hτ_le).integrableOn)]
      exact Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_fun (hS_meas_m0 j) fun ω hω ↦
        congrArg (fun x ↦ (M k ω - x) ^ 2) (stoppedValue_of_eq hω.2)
    have hsum_meas : P.real E = ∑ j ∈ Finset.range (k + 1), P.real (S j) := by
      rw [hE_eq, measureReal_biUnion_finset hS_disj (fun j _ ↦ hS_meas_m0 j)]
    rw [hsum_int, hsum_meas, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦
      hconst j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (S j) (hS_Fj j hj)

section FirstExitHelpers
private lemma countable_range_of_le_const {Ω : Type*} {τ : Ω → WithTop ℕ} {k : ℕ}
    (hτ_le : ∀ ω, τ ω ≤ (k : WithTop ℕ)) : (Set.range τ).Countable := by
  have hsub : Set.range τ ⊆ ↑((Finset.range (k + 1)).image (Nat.cast : ℕ → WithTop ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    obtain ⟨m, hm⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hm ▸ hτ_le ω))), hm⟩)
  exact ((Finset.range (k + 1)).image (Nat.cast : ℕ → WithTop ℕ)).countable_toSet.mono hsub

private noncomputable def firstExitNat {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (L : ℝ) (ω : Ω) : ℕ :=
  @Nat.find (fun j ↦ j = k ∨ L < |M j ω|) (Classical.decPred _) ⟨k, Or.inl rfl⟩

private noncomputable def firstExitTime {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (L : ℝ) (ω : Ω) :
    WithTop ℕ := (firstExitNat M k L ω : WithTop ℕ)

private lemma firstExitNat_le {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (L : ℝ) (ω : Ω) :
    firstExitNat M k L ω ≤ k :=
  @Nat.find_min' (fun j ↦ j = k ∨ L < |M j ω|) (Classical.decPred _) ⟨k, Or.inl rfl⟩ k (Or.inl rfl)

private lemma firstExitNat_spec {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (L : ℝ) (ω : Ω) :
    firstExitNat M k L ω = k ∨ L < |M (firstExitNat M k L ω) ω| :=
  @Nat.find_spec (fun j ↦ j = k ∨ L < |M j ω|) (Classical.decPred _) ⟨k, Or.inl rfl⟩

private lemma firstExitNat_min {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (L : ℝ) (ω : Ω) {j : ℕ}
    (hj : j < firstExitNat M k L ω) : j ≠ k ∧ |M j ω| ≤ L := by
  have hnot := @Nat.find_min (fun m ↦ m = k ∨ L < |M m ω|) (Classical.decPred _)
    ⟨k, Or.inl rfl⟩ j hj
  push Not at hnot; exact hnot

private lemma measurableSet_runningMax_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) {i n : ℕ} (hin : i ≤ n)
    (L : ℝ) : MeasurableSet[ℱ n] (⋃ j ∈ Finset.range (i + 1), {ω | L < |M j ω|}) :=
  MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hM j).mono (ℱ.mono ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hin))).measurable)

private lemma isStoppingTime_firstExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (k : ℕ) (L : ℝ) :
    IsStoppingTime ℱ (firstExitTime M k L) := fun i ↦ by
  by_cases hik : k ≤ i
  · have huniv : {ω | firstExitTime M k L ω ≤ (i : WithTop ℕ)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Nat.cast_le.mpr ((firstExitNat_le M k L ω).trans hik)
    exact huniv ▸ MeasurableSet.univ
  · have hik' : i < k := not_le.mp hik
    have heq : {ω | firstExitTime M k L ω ≤ (i : WithTop ℕ)} =
        ⋃ j ∈ Finset.range (i + 1), {ω | L < |M j ω|} := by
      ext ω
      simp only [firstExitTime, Set.mem_ofPred_eq, Nat.cast_le, firstExitNat,
        @Nat.find_le_iff (fun j ↦ j = k ∨ L < |M j ω|) (Classical.decPred _),
        Set.mem_iUnion, Finset.mem_range, exists_prop]
      refine ⟨fun ⟨j, hji, h⟩ ↦ ?_, fun ⟨j, hj, hgt⟩ ↦ ⟨j, Nat.lt_succ_iff.mp hj, Or.inr hgt⟩⟩
      rcases h with rfl | hj
      · omega
      · exact ⟨j, Nat.lt_succ_of_le hji, hj⟩
    exact heq ▸ measurableSet_runningMax_aux hM le_rfl L

private lemma firstExitTime_mono {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    firstExitTime M k L₁ ≤ firstExitTime M k L₂ := fun ω ↦ by
  refine Nat.cast_le.mpr (@Nat.find_min' (fun j ↦ j = k ∨ L₁ < |M j ω|) (Classical.decPred _)
    ⟨k, Or.inl rfl⟩ _ ?_)
  rcases firstExitNat_spec M k L₂ ω with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_le_of_lt hL h)

private lemma mem_runningMax_iff {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (L : ℝ) (ω : Ω) :
    (∃ j ≤ k, L < |M j ω|) ↔ L < |stoppedValue M (firstExitTime M k L) ω| := by
  have hsv : stoppedValue M (firstExitTime M k L) ω = M (firstExitNat M k L ω) ω :=
    stoppedValue_of_eq (rfl : firstExitTime M k L ω = (firstExitNat M k L ω : WithTop ℕ))
  rw [hsv]
  refine ⟨fun ⟨j, hjk, hj_gt⟩ ↦ ?_, fun hgt ↦ ⟨firstExitNat M k L ω, firstExitNat_le M k L ω, hgt⟩⟩
  have hle := @Nat.find_min' (fun m ↦ m = k ∨ L < |M m ω|) (Classical.decPred _)
    ⟨k, Or.inl rfl⟩ j (Or.inr hj_gt)
  rcases firstExitNat_spec M k L ω with hk | hgt
  · have hjk_eq : j = k := le_antisymm hjk (hk ▸ hle); rwa [hk, ← hjk_eq]
  · exact hgt

private lemma measurableSet_runningMax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (k : ℕ) (L : ℝ) :
    MeasurableSet[(isStoppingTime_firstExitTime hM k L).measurableSpace]
      {ω | ∃ j ≤ k, L < |M j ω|} := by
  have hτ := isStoppingTime_firstExitTime hM k L
  let E : Set Ω := {ω | ∃ j ≤ k, L < |M j ω|}
  have hE_Fk : MeasurableSet[ℱ k] E :=
    (show E = ⋃ j ∈ Finset.range (k + 1), {ω | L < |M j ω|} by ext ω; simp [E]) ▸
      measurableSet_runningMax_aux hM le_rfl L
  refine (hτ.measurableSet E).mpr ⟨le_iSup ℱ k E hE_Fk, fun i ↦ ?_⟩
  by_cases hik : k ≤ i
  · convert ℱ.mono hik E hE_Fk using 1
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun _ ↦ Nat.cast_le.mpr ((firstExitNat_le M k L ω).trans hik)
  · have hik' : i < k := not_le.mp hik
    convert hτ i using 1
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hτi; have hnat_lt := lt_of_le_of_lt (Nat.cast_le.mp hτi) hik'
    rcases firstExitNat_spec M k L ω with hk | hgt
    · exact absurd hk hnat_lt.ne
    · exact ⟨firstExitNat M k L ω, firstExitNat_le M k L ω, hgt⟩

private lemma abs_stoppedValue_firstExitTime_le_add
    {Ω : Type*} {M : ℕ → Ω → ℝ} (hM0 : M 0 = 0) {k : ℕ} {K : ℝ}
    (hinc : ∀ j < k, ∀ ω, |M (j + 1) ω - M j ω| ≤ K) {L : ℝ} (hL : 0 ≤ L)
    {ω : Ω} (hω : ∃ j ≤ k, L < |M j ω|) :
    |stoppedValue M (firstExitTime M k L) ω| ≤ L + K := by
  have hsv0 : stoppedValue M (firstExitTime M k L) ω = M (firstExitNat M k L ω) ω :=
    stoppedValue_of_eq (rfl : firstExitTime M k L ω = (firstExitNat M k L ω : WithTop ℕ))
  have hgt : L < |M (firstExitNat M k L ω) ω| := hsv0 ▸ (mem_runningMax_iff M k L ω).mp hω
  have hle_k := firstExitNat_le M k L ω
  cases hnat : firstExitNat M k L ω with
  | zero => rw [hnat, hM0, Pi.zero_apply, abs_zero] at hgt; linarith
  | succ m =>
    have hm_le : |M m ω| ≤ L := (firstExitNat_min M k L ω (by omega)).2
    have hstep := hinc m (by omega) ω
    have htri : |M (m + 1) ω| ≤ |M m ω| + |M (m + 1) ω - M m ω| :=
      (congrArg abs (by ring : M (m + 1) ω = M m ω + (M (m + 1) ω - M m ω))).trans_le
        (abs_add_le _ _)
    rw [hsv0, hnat]; linarith

private lemma abs_martingale_le_mul_of_inc_le
    {Ω : Type*} {M : ℕ → Ω → ℝ} (hM0 : M 0 = 0) {k : ℕ} {K : ℝ} (hK_nn : 0 ≤ K)
    (hinc : ∀ j < k, ∀ ω, |M (j + 1) ω - M j ω| ≤ K) :
    ∀ j ≤ k, ∀ ω, |M j ω| ≤ (k : ℝ) * K := by
  have hbound : ∀ j ≤ k, ∀ ω, |M j ω| ≤ (j : ℝ) * K := fun j ↦ by
    induction j with
    | zero => intro _ ω; simp [hM0]
    | succ m ih =>
      intro hmk ω; have hm_lt : m < k := Nat.lt_of_succ_le hmk
      have hm_le := ih hm_lt.le ω; have hstep := hinc m hm_lt ω
      have htri : |M (m + 1) ω| ≤ |M m ω| + |M (m + 1) ω - M m ω| :=
        (congrArg abs (by ring : M (m + 1) ω = M m ω + (M (m + 1) ω - M m ω))).trans_le
          (abs_add_le _ _)
      push_cast; linarith
  exact fun j hjk ω ↦
    (hbound j hjk ω).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hK_nn)

private lemma integrable_sq_sub_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf_m : StronglyMeasurable f) (hg_m : StronglyMeasurable g)
    {C : ℝ} (hf_b : ∀ ω, |f ω| ≤ C) (hg_b : ∀ ω, |g ω| ≤ C) :
    Integrable (fun ω ↦ (f ω - g ω) ^ 2) P := by
  refine Integrable.of_bound ((hf_m.sub hg_m).pow 2).aestronglyMeasurable
    ((2 * C) ^ 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |f ω - g ω| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hf_b ω, hg_b ω])
  exact sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)

private lemma setIntegral_stoppedValue_pyth
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) {k : ℕ}
    {τ σ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hτ_le : ∀ ω, τ ω ≤ (k : WithTop ℕ)) (hσ_le : ∀ ω, σ ω ≤ (k : WithTop ℕ))
    (hτσ : τ ≤ σ) {C : ℝ} (hC : 0 ≤ C) (hM_b : ∀ ω, |M k ω| ≤ C)
    (hτ_b : ∀ ω, |stoppedValue M τ ω| ≤ C) (hσ_b : ∀ ω, |stoppedValue M σ ω| ≤ C)
    {E : Set Ω} (hE_τ : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E, (M k ω - stoppedValue M τ ω) ^ 2 ∂P =
      ∫ ω in E, (M k ω - stoppedValue M σ ω) ^ 2 ∂P +
        ∫ ω in E, (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2 ∂P := by
  have hτ_m := hM.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
    hτ (countable_range_of_le_const hτ_le)
  have hσ_m := hM.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
    hσ (countable_range_of_le_const hσ_le)
  have hMk_m0 : StronglyMeasurable (M k) := (hM.stronglyMeasurable k).mono (ℱ.le k)
  have hτ_m0 := hτ_m.mono hτ.measurableSpace_le
  have hσ_m0 := hσ_m.mono hσ.measurableSpace_le
  have hE_m0 := hτ.measurableSpace_le E hE_τ
  have hint_kσ := integrable_sq_sub_of_bounded (P := P) hMk_m0 hσ_m0 hM_b hσ_b
  have hint_στ := integrable_sq_sub_of_bounded (P := P) hσ_m0 hτ_m0 hσ_b hτ_b
  let V : Ω → ℝ := E.indicator (fun ω ↦ stoppedValue M σ ω - stoppedValue M τ ω)
  have hV_m : StronglyMeasurable[hσ.measurableSpace] V :=
    (hσ_m.sub (hτ_m.mono (hτ.measurableSpace_mono hσ hτσ))).indicator
      (hτ.measurableSpace_mono hσ hτσ E hE_τ)
  have hσ_int : Integrable (stoppedValue M σ) P :=
    Integrable.of_bound hσ_m0.aestronglyMeasurable C (.of_forall fun ω ↦ by simpa using hσ_b ω)
  have hprod_int : Integrable (V * fun ω ↦ M k ω - stoppedValue M σ ω) P := by
    refine Integrable.of_bound ((hV_m.mono hσ.measurableSpace_le).mul
      (hMk_m0.sub hσ_m0)).aestronglyMeasurable ((2 * C) * (2 * C)) (.of_forall fun ω ↦ ?_)
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hVb : |V ω| ≤ 2 * C := by
      dsimp only [V]; by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]; exact (abs_sub _ _).trans (by linarith [hσ_b ω, hτ_b ω])
      · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
    exact mul_le_mul hVb ((abs_sub _ _).trans (by linarith [hM_b ω, hσ_b ω]))
      (abs_nonneg _) (by positivity)
  have hcond_diff : P[fun ω ↦ M k ω - stoppedValue M σ ω | hσ.measurableSpace] =ᵐ[P] 0 := by
    have hself := condExp_of_stronglyMeasurable hσ.measurableSpace_le hσ_m hσ_int
    filter_upwards [condExp_sub (hM.integrable k) hσ_int hσ.measurableSpace,
      hM.stoppedValue_ae_eq_condExp_of_le_const hσ hσ_le] with ω hs ho
    change P[M k - stoppedValue M σ | hσ.measurableSpace] ω = 0
    rw [hs, Pi.sub_apply, hself, ho]; exact sub_self _
  have hpull : P[V * fun ω ↦ M k ω - stoppedValue M σ ω | hσ.measurableSpace] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hV_m hprod_int
      ((hM.integrable k).sub hσ_int), hcond_diff] with ω hp hd
    rw [Pi.zero_apply] at hd ⊢; rw [hp, Pi.mul_apply, hd, mul_zero]
  have hcross : ∫ ω in E,
      (stoppedValue M σ ω - stoppedValue M τ ω) * (M k ω - stoppedValue M σ ω) ∂P = 0 := by
    have hset_eq : ∫ ω in E,
        (stoppedValue M σ ω - stoppedValue M τ ω) * (M k ω - stoppedValue M σ ω) ∂P =
        ∫ ω, (V * fun ω ↦ M k ω - stoppedValue M σ ω) ω ∂P := by
      rw [← integral_indicator hE_m0]; congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [V, hω]
    rw [hset_eq, ← integral_condExp hσ.measurableSpace_le]; simp [integral_congr_ae hpull]
  have hint_cross : Integrable (fun ω ↦ 2 * ((stoppedValue M σ ω - stoppedValue M τ ω) *
      (M k ω - stoppedValue M σ ω))) P := by
    refine Integrable.of_bound
      (((hσ_m0.sub hτ_m0).mul (hMk_m0.sub hσ_m0)).const_mul 2).aestronglyMeasurable
      (2 * ((2 * C) * (2 * C))) (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((abs_sub _ _).trans (by linarith [hσ_b ω, hτ_b ω]))
        ((abs_sub _ _).trans (by linarith [hM_b ω, hσ_b ω])) (abs_nonneg _) (by positivity))
      (by norm_num)
  have h1 : ∫ ω in E, (M k ω - stoppedValue M τ ω) ^ 2 ∂P = ∫ ω in E, ((M k ω -
      stoppedValue M σ ω) ^ 2 + (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2 +
      2 * ((stoppedValue M σ ω - stoppedValue M τ ω) * (M k ω - stoppedValue M σ ω))) ∂P :=
    setIntegral_congr_fun hE_m0 fun ω _ ↦ by ring
  have h2 : ∫ ω in E, ((M k ω - stoppedValue M σ ω) ^ 2 +
      (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2 + 2 * ((stoppedValue M σ ω -
      stoppedValue M τ ω) * (M k ω - stoppedValue M σ ω))) ∂P =
      ∫ ω in E, ((M k ω - stoppedValue M σ ω) ^ 2 +
        (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2) ∂P +
      ∫ ω in E, 2 * ((stoppedValue M σ ω - stoppedValue M τ ω) *
        (M k ω - stoppedValue M σ ω)) ∂P :=
    integral_add (hint_kσ.add hint_στ).integrableOn hint_cross.integrableOn
  have h3 : ∫ ω in E, ((M k ω - stoppedValue M σ ω) ^ 2 +
      (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2) ∂P =
      ∫ ω in E, (M k ω - stoppedValue M σ ω) ^ 2 ∂P +
      ∫ ω in E, (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2 ∂P :=
    integral_add hint_kσ.integrableOn hint_στ.integrableOn
  rw [h1, h2, h3, integral_const_mul, hcross, mul_zero, add_zero]

end FirstExitHelpers

/-- Running-maximum geometric tail bound for discrete-time $\mathrm{BMO}_2$ martingales:
under the hypotheses of `integral_exp_le_of_discrete_bmo2`, for every $n \in \mathbb{N}$,
$$\mathbb{P}^{\mathrm{real}}\bigl(\{\omega \mid \exists j \le k,\; n(2B + K) < |M_j(\omega)|\}\bigr)
\le \left(\frac{1}{4}\right)^n.$$ -/
theorem measureReal_exists_le_abs_gt_le_of_discrete_bmo2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : ℕ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    {K B : ℝ} (hK_pos : 0 < K) (hB_pos : 0 < B)
    (hinc : ∀ j < k, ∀ ω, |M (j + 1) ω - M j ω| ≤ K)
    (hbmo : ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
      (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      ∀ᵐ ω ∂P, P[fun ω' ↦ (M k ω' - stoppedValue M τ ω') ^ 2 |
        hτ.measurableSpace] ω ≤ B ^ 2) :
    ∀ n : ℕ, P.real {ω | ∃ j ≤ k, (n : ℝ) * (2 * B + K) < |M j ω|} ≤ (1 / 4 : ℝ) ^ n := by
  set Δ : ℝ := 2 * B + K
  have hΔ_pos : 0 < Δ := by positivity
  have hM_bdd := abs_martingale_le_mul_of_inc_le hM0 hK_pos.le hinc
  have hstopped_bdd : ∀ (τ : Ω → WithTop ℕ), (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      ∀ ω, |stoppedValue M τ ω| ≤ (k : ℝ) * K := fun τ hτ_le ω ↦ by
    obtain ⟨m, hm⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
    rw [stoppedValue_of_eq hm.symm]; exact hM_bdd m (Nat.cast_le.mp (hm ▸ hτ_le ω)) ω
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    set L₁ : ℝ := (n : ℝ) * Δ
    set L₂ : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
    have hL₁_nn : 0 ≤ L₁ := mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le
    have hL₁₂ : L₁ ≤ L₂ := by simp only [L₁, L₂, Nat.cast_add, Nat.cast_one]; nlinarith
    let τ := firstExitTime M k L₁; let σ := firstExitTime M k L₂
    have hτ := isStoppingTime_firstExitTime hM.stronglyAdapted k L₁
    have hσ := isStoppingTime_firstExitTime hM.stronglyAdapted k L₂
    have hτ_le : ∀ ω, τ ω ≤ (k : WithTop ℕ) := fun ω ↦ Nat.cast_le.mpr (firstExitNat_le M k L₁ ω)
    have hσ_le : ∀ ω, σ ω ≤ (k : WithTop ℕ) := fun ω ↦ Nat.cast_le.mpr (firstExitNat_le M k L₂ ω)
    have hτσ := firstExitTime_mono M k hL₁₂
    have hMk_m0 : StronglyMeasurable (M k) := (hM.stronglyMeasurable k).mono (ℱ.le k)
    have hτ_m := hM.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      hτ (countable_range_of_le_const hτ_le)
    have hσ_m := hM.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      hσ (countable_range_of_le_const hσ_le)
    let E₁ : Set Ω := {ω | ∃ j ≤ k, L₁ < |M j ω|}
    let E₂ : Set Ω := {ω | ∃ j ≤ k, L₂ < |M j ω|}
    have hE₁_τ := measurableSet_runningMax hM.stronglyAdapted k L₁
    have hE₁_m0 := hτ.measurableSpace_le E₁ hE₁_τ
    have hE₂_m0 := hσ.measurableSpace_le E₂ (measurableSet_runningMax hM.stronglyAdapted k L₂)
    have hE₂_sub : E₂ ⊆ E₁ := fun ω ⟨j, hjk, hj⟩ ↦ ⟨j, hjk, lt_of_le_of_lt hL₁₂ hj⟩
    have hint_kτ := integrable_sq_sub_of_bounded (P := P) hMk_m0
      (hτ_m.mono hτ.measurableSpace_le) (hM_bdd k le_rfl) (hstopped_bdd τ hτ_le)
    have hint_στ := integrable_sq_sub_of_bounded (P := P) (hσ_m.mono hσ.measurableSpace_le)
      (hτ_m.mono hτ.measurableSpace_le) (hstopped_bdd σ hσ_le) (hstopped_bdd τ hτ_le)
    have hpyth := setIntegral_stoppedValue_pyth hM hτ hσ hτ_le hσ_le hτσ
      (mul_nonneg (Nat.cast_nonneg k) hK_pos.le)
      (hM_bdd k le_rfl) (hstopped_bdd τ hτ_le) (hstopped_bdd σ hσ_le) hE₁_τ
    have hlower : 4 * B ^ 2 * P.real E₂ ≤
        ∫ ω in E₁, (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2 ∂P := by
      have hstep1 : 4 * B ^ 2 * P.real E₂ ≤
          ∫ ω in E₂, (stoppedValue M σ ω - stoppedValue M τ ω) ^ 2 ∂P := by
        rw [← show ∫ _ in E₂, (4 * B ^ 2 : ℝ) ∂P = 4 * B ^ 2 * P.real E₂ by
          rw [setIntegral_const, smul_eq_mul, mul_comm]]
        refine setIntegral_mono_on (integrableOn_const (measure_lt_top P E₂).ne)
          hint_στ.integrableOn hE₂_m0 fun ω hω₂ ↦ ?_
        have hτ_upp := abs_stoppedValue_firstExitTime_le_add hM0 hinc hL₁_nn (hE₂_sub hω₂)
        have hσ_low := (mem_runningMax_iff M k L₂ ω).mp hω₂
        have hL_diff : L₂ - (L₁ + K) = 2 * B := by
          simp only [L₁, L₂, Δ, Nat.cast_add, Nat.cast_one]; ring
        have htri : |stoppedValue M σ ω| ≤
            |stoppedValue M σ ω - stoppedValue M τ ω| + |stoppedValue M τ ω| :=
          (congrArg abs (by ring : stoppedValue M σ ω =
            (stoppedValue M σ ω - stoppedValue M τ ω) + stoppedValue M τ ω)).trans_le
            (abs_add_le _ _)
        have hdiff_gt : 2 * B < |stoppedValue M σ ω - stoppedValue M τ ω| := by linarith
        rw [show (4 * B ^ 2 : ℝ) = (2 * B) ^ 2 by ring,
          ← sq_abs (stoppedValue M σ ω - stoppedValue M τ ω)]
        exact sq_le_sq' (by linarith) hdiff_gt.le
      exact hstep1.trans (setIntegral_mono_set hint_στ.integrableOn
        (.of_forall fun ω ↦ sq_nonneg _) hE₂_sub.eventuallySubset)
    have hupper : ∫ ω in E₁, (M k ω - stoppedValue M τ ω) ^ 2 ∂P ≤ B ^ 2 * P.real E₁ := by
      rw [← setIntegral_condExp hτ.measurableSpace_le hint_kτ hE₁_τ]
      exact (setIntegral_mono_ae integrable_condExp.integrableOn
        (integrableOn_const (measure_lt_top P E₁).ne) (hbmo τ hτ hτ_le)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have h_nonneg_rem : 0 ≤ ∫ ω in E₁, (M k ω - stoppedValue M σ ω) ^ 2 ∂P :=
      setIntegral_nonneg hE₁_m0 fun ω _ ↦ sq_nonneg _
    have hE₂_le_quarter : P.real E₂ ≤ (1 / 4 : ℝ) * P.real E₁ :=
      le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 4 * B ^ 2)
    exact (hE₂_le_quarter.trans (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq
      (pow_succ' _ n).symm

private lemma one_add_sum_two_pow_eq (N : ℕ) :
    (1 : ℝ≥0∞) + ∑ n ∈ Finset.range (N + 1), (2 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ (N + 1) := by
  induction N with
  | zero => simp [one_add_one_eq_two]
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih, ← two_mul, ← pow_succ']

private lemma ofReal_exp_le_tsum_of_pos {x Δ : ℝ} (hΔ : 0 < Δ) :
    ENNReal.ofReal (Real.exp ((Real.log 2 / Δ) * x)) ≤ 1 + ∑' n : ℕ,
      (2 : ℝ≥0∞) ^ n * {y : ℝ | (n : ℝ) * Δ < y}.indicator (1 : ℝ → ℝ≥0∞) x := by
  set c : ℝ := Real.log 2 / Δ
  have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) hΔ
  by_cases hx0 : x ≤ 0
  · exact (ENNReal.ofReal_le_ofReal
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hx0))).trans (by simp)
  · have hx_pos : 0 < x := not_le.mp hx0
    obtain ⟨m, hm⟩ := exists_nat_gt (x / Δ)
    have hm_le : x ≤ (m : ℝ) * Δ := ((div_lt_iff₀ hΔ).mp hm).le
    let M : ℕ := @Nat.find (fun r ↦ x ≤ (r : ℝ) * Δ) (Classical.decPred _) ⟨m, hm_le⟩
    have hM_spec : x ≤ (M : ℝ) * Δ :=
      @Nat.find_spec (fun r ↦ x ≤ (r : ℝ) * Δ) (Classical.decPred _) ⟨m, hm_le⟩
    have hM_ne : M ≠ 0 := fun hM0 ↦ by rw [hM0, Nat.cast_zero, zero_mul] at hM_spec; linarith
    obtain ⟨N, hMN⟩ := Nat.exists_eq_succ_of_ne_zero hM_ne
    have hN_lt : (N : ℝ) * Δ < x := not_le.mp (@Nat.find_min
      (fun r ↦ x ≤ (r : ℝ) * Δ) (Classical.decPred _) ⟨m, hm_le⟩ N (by omega))
    have hexp_le_pow : ENNReal.ofReal (Real.exp (c * x)) ≤ (2 : ℝ≥0∞) ^ (N + 1) := by
      have hcx : c * x ≤ ((N + 1 : ℕ) : ℝ) * Real.log 2 :=
        (mul_le_mul_of_nonneg_left (hMN ▸ hM_spec) hc_pos.le).trans_eq
          (by simp only [c]; field_simp)
      have hexp_r : Real.exp (c * x) ≤ (2 : ℝ) ^ (N + 1) :=
        (Real.exp_le_exp.mpr hcx).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)])
      exact (ENNReal.ofReal_le_ofReal hexp_r).trans_eq
        (by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num)
    have hsum_le_tsum : 1 + ∑ n ∈ Finset.range (N + 1), (2 : ℝ≥0∞) ^ n ≤ 1 + ∑' n : ℕ,
        (2 : ℝ≥0∞) ^ n * {y : ℝ | (n : ℝ) * Δ < y}.indicator (1 : ℝ → ℝ≥0∞) x := by
      gcongr
      have hcongr : ∑ n ∈ Finset.range (N + 1), (2 : ℝ≥0∞) ^ n = ∑ n ∈ Finset.range (N + 1),
          (2 : ℝ≥0∞) ^ n * {y : ℝ | (n : ℝ) * Δ < y}.indicator (1 : ℝ → ℝ≥0∞) x := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt : (n : ℝ) * Δ < x := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) hΔ.le) hN_lt
        simp [hlt]
      rw [hcongr]; exact sum_le_tsum (Finset.range (N + 1))
    exact hexp_le_pow.trans ((one_add_sum_two_pow_eq N).symm.trans_le hsum_le_tsum)

private lemma integrable_and_integral_exp_le_of_geom_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {Δ : ℝ} (hΔ : 0 < Δ)
    (htail : ∀ n : ℕ, P.real {ω | (n : ℝ) * Δ < |X ω|} ≤ (1 / 4 : ℝ) ^ n) :
    Integrable (fun ω ↦ Real.exp ((Real.log 2 / Δ) * |X ω|)) P ∧
      ∫ ω, Real.exp ((Real.log 2 / Δ) * |X ω|) ∂P ≤ 4 := by
  set c : ℝ := Real.log 2 / Δ
  let S : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) * Δ < |X ω|}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) :=
    fun n ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (S n).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ n) ω
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ measurable_const.indicator (hS_meas n)
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ≤ 1 + ∑' n : ℕ, g n ω := fun ω ↦ by
    have hg_eq : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n *
        {y : ℝ | (n : ℝ) * Δ < y}.indicator (1 : ℝ → ℝ≥0∞) |X ω| = g n ω := fun n ↦ by
      by_cases hω : (n : ℝ) * Δ < |X ω|
      · have h1' : |X ω| ∈ ({y : ℝ | (n : ℝ) * Δ < y} : Set ℝ) := hω
        have h2' : ω ∈ S n := hω
        dsimp only [g]
        rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2', Pi.one_apply, mul_one]
      · have h1' : |X ω| ∉ ({y : ℝ | (n : ℝ) * Δ < y} : Set ℝ) := hω
        have h2' : ω ∉ S n := hω
        dsimp only [g]; rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', mul_zero]
    exact (ofReal_exp_le_tsum_of_pos (x := |X ω|) hΔ).trans_eq
      (congrArg (1 + ·) (tsum_congr hg_eq))
  have hlint_term : ∀ n : ℕ, ∫⁻ ω, g n ω ∂P ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n; dsimp only [g]
    rw [lintegral_indicator (hS_meas n), lintegral_const, Measure.restrict_apply_univ]
    have hPS : P (S n) ≤ (4 : ℝ≥0∞)⁻¹ ^ n := by
      rw [← ofReal_measureReal (measure_ne_top P (S n))]
      exact (ENNReal.ofReal_le_ofReal (htail n)).trans_eq (by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num)
    refine (mul_le_mul_right hPS ((2 : ℝ≥0∞) ^ n)).trans_eq ?_
    rw [← mul_pow]; congr 1
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ∂P ≤ 3 := by
    calc
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ∂P
          ≤ ∫⁻ ω, (1 + ∑' n : ℕ, g n ω) ∂P := lintegral_mono hpt
      _ = 1 + ∑' n : ℕ, ∫⁻ ω, g n ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]
      _ ≤ 1 + ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := add_le_add_right (tsum_le_tsum hlint_term) 1
      _ = 3 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; norm_num
  have hexp_meas : Measurable (fun ω ↦ Real.exp (c * |X ω|)) :=
    ((continuous_abs.measurable.comp hX).const_mul c).exp
  have hexp_int : Integrable (fun ω ↦ Real.exp (c * |X ω|)) P := by
    refine ⟨hexp_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun ω ↦ ‖Real.exp (c * |X ω|)‖ₑ) =
      fun ω ↦ ENNReal.ofReal (Real.exp (c * |X ω|)) from
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
    exact lt_of_le_of_lt hlint_le (by norm_num)
  have hint_le : ∫ ω, Real.exp (c * |X ω|) ∂P ≤ 4 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun ω ↦ (Real.exp_pos _).le) hexp_meas.aestronglyMeasurable]
    have htoReal : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ∂P).toReal ≤ (3 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono (by norm_num) hlint_le
    norm_num at htoReal; linarith
  exact ⟨hexp_int, hint_le⟩

/-- Discrete-time martingale John--Nirenberg exponential integrability:
let $(M_n)_{n \in \mathbb{N}}$ be a real-valued martingale with $M_0 = 0$, uniform increment bound
$|M_{j+1} - M_j| \le K$ for all $j < k$ ($K > 0$), and stopping-time $\mathrm{BMO}_2$ bound
$\mathbb{E}[(M_k - M_\tau)^2 \mid \mathcal{F}_\tau] \le B^2$ a.s.\ for all stopping times
$\tau \le k$ ($B > 0$). Then for $c = \log(2) / (2B + K)$:
1. For every $n \in \mathbb{N}$,
   $\mathbb{P}^{\mathrm{real}}\bigl(\{\omega \mid n(2B + K) < |M_k(\omega)|\}\bigr) \le (1/4)^n$;
2. $\exp(c |M_k|) \in L^1(\mathbb{P})$ and $\int_\Omega \exp(c |M_k|)\,d\mathbb{P} \le 4$. -/
theorem integral_exp_le_of_discrete_bmo2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : ℕ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    {K B : ℝ} (hK_pos : 0 < K) (hB_pos : 0 < B)
    (hinc : ∀ j < k, ∀ ω, |M (j + 1) ω - M j ω| ≤ K)
    (hbmo : ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
      (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      ∀ᵐ ω ∂P, P[fun ω' ↦ (M k ω' - stoppedValue M τ ω') ^ 2 |
        hτ.measurableSpace] ω ≤ B ^ 2) :
    (∀ n : ℕ, P.real {ω | (n : ℝ) * (2 * B + K) < |M k ω|} ≤ (1 / 4 : ℝ) ^ n) ∧
      Integrable (fun ω ↦ Real.exp ((Real.log 2 / (2 * B + K)) * |M k ω|)) P ∧
      ∫ ω, Real.exp ((Real.log 2 / (2 * B + K)) * |M k ω|) ∂P ≤ 4 := by
  have hrun := measureReal_exists_le_abs_gt_le_of_discrete_bmo2 hM hM0 hK_pos hB_pos hinc hbmo
  have htail : ∀ n : ℕ, P.real {ω | (n : ℝ) * (2 * B + K) < |M k ω|} ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    have hsub : {ω | (n : ℝ) * (2 * B + K) < |M k ω|} ⊆
        {ω | ∃ j ≤ k, (n : ℝ) * (2 * B + K) < |M j ω|} := fun ω hω ↦ ⟨k, le_rfl, hω⟩
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (hrun n)
  obtain ⟨hexp_int, hexp_le⟩ := integrable_and_integral_exp_le_of_geom_tail
    ((hM.stronglyMeasurable k).mono (ℱ.le k)).measurable (by positivity) htail
  exact ⟨htail, hexp_int, hexp_le⟩

private noncomputable def clampedIncrementMartingale
    {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (K : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | j + 1, ω => clampedIncrementMartingale M k K j ω +
      if j < k then max (-K) (min K (M (j + 1) ω - M j ω)) else M (j + 1) ω - M j ω

private lemma stronglyAdapted_clampedIncrementMartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (k : ℕ) (K : ℝ) :
    StronglyAdapted ℱ (clampedIncrementMartingale M k K) := fun n ↦ by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ j ih =>
    change StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ clampedIncrementMartingale M k K j ω +
      if j < k then max (-K) (min K (M (j + 1) ω - M j ω)) else M (j + 1) ω - M j ω)
    refine (ih.mono (ℱ.mono (Nat.le_succ j))).add ?_
    have hdiff : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ M (j + 1) ω - M j ω) :=
      (hM (j + 1)).sub ((hM j).mono (ℱ.mono (Nat.le_succ j)))
    split_ifs
    · exact (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
        hdiff
    · exact hdiff

private lemma ae_eq_clampedIncrementMartingale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℝ} (hM0 : M 0 = 0) {k : ℕ} {K : ℝ}
    (hinc : ∀ j < k, ∀ᵐ ω ∂P, |M (j + 1) ω - M j ω| ≤ K) :
    ∀ n : ℕ, clampedIncrementMartingale M k K n =ᵐ[P] M n := fun n ↦ by
  induction n with
  | zero => exact ae_of_all _ fun ω ↦ by simp [clampedIncrementMartingale, hM0]
  | succ j ih =>
    by_cases hjk : j < k
    · filter_upwards [ih, hinc j hjk] with ω hj_eq hj_le
      rcases abs_le.mp hj_le with ⟨hlo, hhi⟩
      dsimp only [clampedIncrementMartingale]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h), hj_eq, min_eq_right hhi, max_eq_right hlo]
      ring
    · filter_upwards [ih] with ω hj_eq
      dsimp only [clampedIncrementMartingale]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), hj_eq]; ring

/-- Almost-sure increment version of `integral_exp_le_of_discrete_bmo2`: if the uniform increment
bound `|M (j + 1) ω - M j ω| ≤ K` holds $\mathbb{P}$-almost everywhere for each $j < k$, the
same geometric tail decay and exponential integrability bounds hold. -/
theorem integral_exp_le_of_discrete_bmo2_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : ℕ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM0 : M 0 = 0)
    {K B : ℝ} (hK_pos : 0 < K) (hB_pos : 0 < B)
    (hinc : ∀ j < k, ∀ᵐ ω ∂P, |M (j + 1) ω - M j ω| ≤ K)
    (hbmo : ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
      (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      ∀ᵐ ω ∂P, P[fun ω' ↦ (M k ω' - stoppedValue M τ ω') ^ 2 |
        hτ.measurableSpace] ω ≤ B ^ 2) :
    (∀ n : ℕ, P.real {ω | (n : ℝ) * (2 * B + K) < |M k ω|} ≤ (1 / 4 : ℝ) ^ n) ∧
      Integrable (fun ω ↦ Real.exp ((Real.log 2 / (2 * B + K)) * |M k ω|)) P ∧
      ∫ ω, Real.exp ((Real.log 2 / (2 * B + K)) * |M k ω|) ∂P ≤ 4 := by
  let N := clampedIncrementMartingale M k K
  have hN_ae : ∀ n, N n =ᵐ[P] M n := ae_eq_clampedIncrementMartingale hM0 hinc
  have hN_mg : Martingale N ℱ P :=
    hM.congr (stronglyAdapted_clampedIncrementMartingale hM.stronglyAdapted k K)
      (fun n ↦ (hN_ae n).symm)
  have hN_inc : ∀ j < k, ∀ ω, |N (j + 1) ω - N j ω| ≤ K := fun j hjk ω ↦ by
    have hdiff : N (j + 1) ω - N j ω = max (-K) (min K (M (j + 1) ω - M j ω)) := by
      simp [N, clampedIncrementMartingale, hjk]
    rw [hdiff, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hN_bmo : ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
      (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      ∀ᵐ ω ∂P, P[fun ω' ↦ (N k ω' - stoppedValue N τ ω') ^ 2 |
        hτ.measurableSpace] ω ≤ B ^ 2 := fun τ hτ hτ_le ↦ by
    have hstop_ae : stoppedValue N τ =ᵐ[P] stoppedValue M τ := by
      have hall : ∀ᵐ ω ∂P, ∀ j ≤ k, N j ω = M j ω :=
        ae_all_iff.mpr fun j ↦ by filter_upwards [hN_ae j] with ω hω _; exact hω
      filter_upwards [hall] with ω hω
      rw [stoppedValue_eq_sum_of_le_const N hτ_le ω, stoppedValue_eq_sum_of_le_const M hτ_le ω]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs <;> simp [hω j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hsq_ae : (fun ω' ↦ (N k ω' - stoppedValue N τ ω') ^ 2) =ᵐ[P]
        fun ω' ↦ (M k ω' - stoppedValue M τ ω') ^ 2 := by
      filter_upwards [hN_ae k, hstop_ae] with ω' hk hs; rw [hk, hs]
    filter_upwards [condExp_congr_ae hsq_ae, hbmo τ hτ hτ_le] with ω h1 h2; exact h1.trans_le h2
  obtain ⟨htail, hexp_int, hexp_le⟩ :=
    integral_exp_le_of_discrete_bmo2 hN_mg rfl hK_pos hB_pos hN_inc hN_bmo
  have htail' : ∀ n : ℕ, P.real {ω | (n : ℝ) * (2 * B + K) < |M k ω|} ≤ (1 / 4 : ℝ) ^ n :=
    fun n ↦ (measureReal_congr (by filter_upwards [hN_ae k] with ω hω; simp [hω])).trans_le
      (htail n)
  have hexp_ae : (fun ω ↦ Real.exp ((Real.log 2 / (2 * B + K)) * |N k ω|)) =ᵐ[P]
      fun ω ↦ Real.exp ((Real.log 2 / (2 * B + K)) * |M k ω|) := by
    filter_upwards [hN_ae k] with ω hω; rw [hω]
  exact ⟨htail', hexp_int.congr hexp_ae, (integral_congr_ae hexp_ae).symm.trans_le hexp_le⟩

end DiscreteBMO2AndJohnNirenberg

/-! ### 3. Discrete Doob martingale transforms: $L^2$ contraction and $\mathrm{BMO}_2$ -/

section DoobMartingaleTransformBMO2

/-- One-step Doob martingale difference
$d_j = \mathbb{P}[u \mid \mathcal{F}_{j+1}] - \mathbb{P}[u \mid \mathcal{F}_j]$. -/
noncomputable def doobStep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  P[u | ℱ (j + 1)] - P[u | ℱ j]

/-- Definitional identity for `doobStep`. -/
theorem doobStep_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (j : ℕ) :
    doobStep (P := P) ℱ u j = P[u | ℱ (j + 1)] - P[u | ℱ j] := rfl

/-- Pointwise evaluation of `doobStep`. -/
@[simp]
theorem doobStep_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (j : ℕ) (ω : Ω) :
    doobStep (P := P) ℱ u j ω = P[u | ℱ (j + 1)] ω - P[u | ℱ j] ω := rfl

/-- Discrete Doob martingale transform sequence
$T_\theta u(n) = \sum_{j=0}^{n-1} \theta_j \, d_j$. -/
noncomputable def martingaleTransformSeq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (θ : ℕ → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.range n, θ j • doobStep (P := P) ℱ u j

/-- Definitional identity for `martingaleTransformSeq`. -/
theorem martingaleTransformSeq_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (θ : ℕ → ℝ) (n : ℕ) :
    martingaleTransformSeq (P := P) ℱ u θ n =
      ∑ j ∈ Finset.range n, θ j • doobStep (P := P) ℱ u j := rfl

/-- At time `0`, `martingaleTransformSeq` vanishes identically. -/
@[simp, grind =]
theorem martingaleTransformSeq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (θ : ℕ → ℝ) (ω : Ω) :
    martingaleTransformSeq (P := P) ℱ u θ 0 ω = 0 := by
  simp [martingaleTransformSeq_def]

/-- One-step recurrence for `martingaleTransformSeq`. -/
@[simp, grind =]
theorem martingaleTransformSeq_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (θ : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    martingaleTransformSeq (P := P) ℱ u θ (n + 1) ω =
      martingaleTransformSeq (P := P) ℱ u θ n ω + θ n * doobStep (P := P) ℱ u n ω := by
  simp [martingaleTransformSeq_def, Finset.sum_range_succ, smul_eq_mul]

/-- Pointwise sum expansion of `martingaleTransformSeq`. -/
theorem martingaleTransformSeq_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (θ : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    martingaleTransformSeq (P := P) ℱ u θ n ω =
      ∑ j ∈ Finset.range n, θ j * doobStep (P := P) ℱ u j ω := by
  simp [martingaleTransformSeq_def, smul_eq_mul]

private lemma integrable_of_measurable_abs_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → ℝ} (hu_meas : Measurable u) (hu_bdd : ∀ ω, |u ω| ≤ 1) : Integrable u P :=
  Integrable.of_bound hu_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ by simpa using hu_bdd ω)

private lemma ae_abs_condExp_le_one
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {u : Ω → ℝ} (hu_bdd : ∀ ω, |u ω| ≤ 1) : ∀ᵐ ω ∂P, |P[u | m] ω| ≤ 1 := by
  filter_upwards [abs_condExp_ae_le_condExp_abs (μ := P) (m := m) u,
    condExp_le_nonneg_const (μ := P) (m := m) zero_le_one (.of_forall hu_bdd)] with ω ha hb
  exact ha.trans hb

private lemma memLp_two_condExp_of_abs_le_one
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {u : Ω → ℝ} (hu_bdd : ∀ ω, |u ω| ≤ 1) : MemLp (P[u | m]) 2 P :=
  MemLp.of_bound (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable 1
    (by filter_upwards [ae_abs_condExp_le_one hu_bdd] with ω hω; simpa using hω)

private lemma martingaleTransformSeq_eq_martingaleTransform
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (u : Ω → ℝ) (θ : ℕ → ℝ) :
    martingaleTransformSeq (P := P) ℱ u θ =
      MeasureTheory.martingaleTransform (fun j _ ↦ θ (j - 1)) (fun n ↦ P[u | ℱ n]) := by
  ext n ω; simp [martingaleTransformSeq_def, MeasureTheory.martingaleTransform_def, doobStep_def]

/-- The discrete Doob martingale transform `martingaleTransformSeq ℱ u θ` is an `ℱ`-martingale
whenever `u` is measurable and bounded by `1`. -/
theorem martingale_martingaleTransformSeq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) (θ : ℕ → ℝ) :
    Martingale (martingaleTransformSeq (P := P) ℱ u θ) ℱ P := by
  rw [martingaleTransformSeq_eq_martingaleTransform]
  have hu_int : Integrable u P := integrable_of_measurable_abs_le_one hu_meas hu_bdd
  exact MeasureTheory.Martingale.martingaleTransform_of_bdd
    (MeasureTheory.martingale_condExp u ℱ P) (R := fun k ↦ |θ k|)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ .of_forall fun _ ↦ le_rfl)

/-- Almost-sure uniform step bound $|d_j(\omega)| \le 2$ for the Doob martingale differences
$d_j = \mathbb{P}[u \mid \mathcal{F}_{j+1}] - \mathbb{P}[u \mid \mathcal{F}_j]$ when $|u| \le 1$. -/
theorem ae_abs_doobStep_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {u : Ω → ℝ}
    (hu_bdd : ∀ ω, |u ω| ≤ 1) (j : ℕ) :
    ∀ᵐ ω ∂P, |doobStep (P := P) ℱ u j ω| ≤ 2 := by
  filter_upwards [ae_abs_condExp_le_one (m := ℱ (j + 1)) hu_bdd,
    ae_abs_condExp_le_one (m := ℱ j) hu_bdd] with ω h1 h2
  rw [doobStep_apply]; exact (abs_sub _ _).trans (by linarith)

private lemma memLp_two_weighted_condExp_inc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {u : Ω → ℝ} (hu_bdd : ∀ ω, |u ω| ≤ 1)
    (H : ℕ → Ω → ℝ) (hH_meas : ∀ j, StronglyMeasurable[ℱ j] (H (j + 1)))
    (hH_bdd : ∀ j ω, |H (j + 1) ω| ≤ 1) (j : ℕ) :
    MemLp (fun ω ↦ H (j + 1) ω • (P[u | ℱ (j + 1)] ω - P[u | ℱ j] ω)) 2 P := by
  refine ((memLp_two_condExp_of_abs_le_one (ℱ.le (j + 1)) hu_bdd).sub
    (memLp_two_condExp_of_abs_le_one (ℱ.le j) hu_bdd)).of_le_mul (c := 1)
    (((hH_meas j).mono (ℱ.le j)).aestronglyMeasurable.smul
      (((stronglyMeasurable_condExp.mono (ℱ.le (j + 1))).sub
        (stronglyMeasurable_condExp.mono (ℱ.le j))).aestronglyMeasurable))
    (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.sub_apply]; rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hH_bdd j ω) (abs_nonneg (P[u | ℱ (j + 1)] ω - P[u | ℱ j] ω))

private lemma memLp_two_restricted_condExp_inc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {u : Ω → ℝ} (hu_bdd : ∀ ω, |u ω| ≤ 1)
    (G : ℕ → Ω → ℝ) (hG_meas : ∀ j, StronglyMeasurable[ℱ j] (G (j + 1)))
    (hG_bdd : ∀ j ω, |G (j + 1) ω| ≤ 1) (m : ℕ) {E : Set Ω} (hE : MeasurableSet[ℱ m] E) :
    (∀ j, StronglyMeasurable[ℱ j]
      ((fun r ω ↦ if m ≤ r - 1 then E.indicator 1 ω * G r ω else 0) (j + 1))) ∧
    (∀ j, MemLp (fun ω ↦
      (fun r ω ↦ if m ≤ r - 1 then E.indicator 1 ω * G r ω else 0) (j + 1) ω •
        (P[u | ℱ (j + 1)] ω - P[u | ℱ j] ω)) 2 P) := by
  let G' : ℕ → Ω → ℝ := fun r ω ↦ if m ≤ r - 1 then E.indicator 1 ω * G r ω else 0
  have hG'm : ∀ j, StronglyMeasurable[ℱ j] (G' (j + 1)) := fun j ↦ by
    by_cases hmj : m ≤ j
    · exact (show G' (j + 1) = fun ω ↦ E.indicator 1 ω * G (j + 1) ω by
        ext ω; simp [G', hmj]) ▸ (stronglyMeasurable_const.indicator (ℱ.mono hmj E hE)).mul
        (hG_meas j)
    · exact (show G' (j + 1) = 0 by ext ω; simp [G', hmj]) ▸ stronglyMeasurable_zero
  have hG'b : ∀ j ω, |G' (j + 1) ω| ≤ 1 := fun j ω ↦ by
    dsimp only [G']; split_ifs
    · by_cases hω : ω ∈ E <;> simp [hω, hG_bdd j ω]
    · norm_num
  exact ⟨hG'm, memLp_two_weighted_condExp_inc ℱ hu_bdd G' hG'm hG'b⟩

private lemma setIntegral_indicator_martingaleTransform_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) (G : ℕ → Ω → ℝ)
    (hG_meas : ∀ j, StronglyMeasurable[ℱ j] (G (j + 1)))
    (hG_bdd : ∀ j ω, |G (j + 1) ω| ≤ 1)
    {m k : ℕ} (hmk : m ≤ k) {E : Set Ω} (hE : MeasurableSet[ℱ m] E) :
    ∫ ω in E, (MeasureTheory.martingaleTransform G (fun n ↦ P[u | ℱ n]) k ω -
        MeasureTheory.martingaleTransform G (fun n ↦ P[u | ℱ n]) m ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range k, ∫ ω,
        (if m ≤ j then E.indicator 1 ω * G (j + 1) ω else 0) ^ 2 *
          (P[u | ℱ (j + 1)] ω - P[u | ℱ j] ω) ^ 2 ∂P := by
  let Y : ℕ → Ω → ℝ := fun n ↦ P[u | ℱ n]
  have hu_int : Integrable u P := integrable_of_measurable_abs_le_one hu_meas hu_bdd
  have hY_mg : Martingale Y ℱ P := MeasureTheory.martingale_condExp u ℱ P
  let G' : ℕ → Ω → ℝ := fun j ω ↦ if m ≤ j - 1 then E.indicator 1 ω * G j ω else 0
  obtain ⟨hG'_meas, hG'_L2⟩ :=
    memLp_two_restricted_condExp_inc (P := P) ℱ hu_bdd G hG_meas hG_bdd m hE
  have hid : ∀ ω, E.indicator (fun ω ↦ (MeasureTheory.martingaleTransform G Y k ω -
      MeasureTheory.martingaleTransform G Y m ω) ^ 2) ω =
      (MeasureTheory.martingaleTransform G' Y k ω) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; congr 1
      rw [MeasureTheory.martingaleTransform_def, MeasureTheory.martingaleTransform_def,
        MeasureTheory.martingaleTransform_def,
        ← Finset.sum_range_add_sum_Ico (fun j ↦ G (j + 1) ω • (Y (j + 1) ω - Y j ω)) hmk,
        add_sub_cancel_left]
      have hsplit : ∑ j ∈ Finset.range k, G' (j + 1) ω • (Y (j + 1) ω - Y j ω) =
          ∑ j ∈ Finset.range k,
            if m ≤ j then G (j + 1) ω • (Y (j + 1) ω - Y j ω) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [G', hω]
      rw [hsplit, ← Finset.sum_filter]
      congr 1; ext j; simp [Finset.mem_Ico, Finset.mem_filter, and_comm]
    · rw [Set.indicator_of_notMem hω]
      have hzero : MeasureTheory.martingaleTransform G' Y k ω = 0 := by
        rw [MeasureTheory.martingaleTransform_def]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [G', hω]
      simp [hzero]
  have h_lhs : ∫ ω in E, (MeasureTheory.martingaleTransform G (fun n ↦ P[u | ℱ n]) k ω -
      MeasureTheory.martingaleTransform G (fun n ↦ P[u | ℱ n]) m ω) ^ 2 ∂P =
      ∫ ω, (MeasureTheory.martingaleTransform G' Y k ω) ^ 2 ∂P := by
    rw [← integral_indicator (ℱ.le m E hE)]; exact integral_congr_ae (.of_forall hid)
  have hiso := (hY_mg.integral_norm_martingaleTransform_sq_eq (H := G') hG'_meas hG'_L2 k).1
  simp only [Real.norm_eq_abs, sq_abs] at hiso
  exact h_lhs.trans hiso

private lemma setIntegral_martingaleTransform_sub_sq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) (H : ℕ → Ω → ℝ)
    (hH_meas : ∀ j, StronglyMeasurable[ℱ j] (H (j + 1)))
    (hH_bdd : ∀ j ω, |H (j + 1) ω| ≤ 1)
    {m k : ℕ} (hmk : m ≤ k) {E : Set Ω} (hE : MeasurableSet[ℱ m] E) :
    ∫ ω in E, (MeasureTheory.martingaleTransform H (fun n ↦ P[u | ℱ n]) k ω -
        MeasureTheory.martingaleTransform H (fun n ↦ P[u | ℱ n]) m ω) ^ 2 ∂P ≤
      ∫ ω in E, (P[u | ℱ k] ω - P[u | ℱ m] ω) ^ 2 ∂P := by
  let Y : ℕ → Ω → ℝ := fun n ↦ P[u | ℱ n]
  have hid2 : ∀ ω, (MeasureTheory.martingaleTransform (fun _ _ ↦ (1 : ℝ)) Y k ω -
      MeasureTheory.martingaleTransform (fun _ _ ↦ (1 : ℝ)) Y m ω) ^ 2 =
      (Y k ω - Y m ω) ^ 2 := fun ω ↦ by
    simp only [MeasureTheory.martingaleTransform_def, one_smul,
      Finset.sum_range_sub (fun j ↦ Y j ω) k, Finset.sum_range_sub (fun j ↦ Y j ω) m]; ring_nf
  rw [setIntegral_indicator_martingaleTransform_sq ℱ hu_meas hu_bdd H hH_meas hH_bdd hmk hE,
    ← setIntegral_congr_fun (ℱ.le m E hE) (fun ω _ ↦ hid2 ω),
    setIntegral_indicator_martingaleTransform_sq ℱ hu_meas hu_bdd (fun _ _ ↦ 1)
      (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ by norm_num) hmk hE]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hint_fn : ∀ (G : ℕ → Ω → ℝ), (∀ r, StronglyMeasurable[ℱ r] (G (r + 1))) →
      (∀ r ω, |G (r + 1) ω| ≤ 1) →
      Integrable (fun ω ↦ (if m ≤ j then E.indicator 1 ω * G (j + 1) ω else 0) ^ 2 *
        (Y (j + 1) ω - Y j ω) ^ 2) P := fun G hGm hGb ↦ by
    have hL2 := (memLp_two_restricted_condExp_inc (P := P) ℱ hu_bdd G hGm hGb m hE).2 j
    have hpt : (fun ω ↦ (if m ≤ j then E.indicator 1 ω * G (j + 1) ω else 0) ^ 2 *
        (Y (j + 1) ω - Y j ω) ^ 2) = fun ω ↦
        ‖(if m ≤ j + 1 - 1 then E.indicator 1 ω * G (j + 1) ω else 0) •
          (Y (j + 1) ω - Y j ω)‖ ^ 2 := by
      ext ω; rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
        Nat.add_sub_cancel]
    exact hpt ▸ hL2.integrable_norm_pow (by norm_num)
  refine integral_mono (hint_fn H hH_meas hH_bdd)
    (hint_fn (fun _ _ ↦ 1) (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ by norm_num))
    fun ω ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs
  · by_cases hω : ω ∈ E
    · simp only [hω, Set.indicator_of_mem, Pi.one_apply, one_mul, one_pow]
      exact (sq_le_sq' (neg_le_of_abs_le (hH_bdd j ω)) (le_of_abs_le (hH_bdd j ω))).trans_eq
        (one_pow 2)
    · simp [hω]
  · exact le_rfl

/-- $L^2$ contraction for discrete Doob martingale transforms: for $|u| \le 1$ and
$|\theta_j| \le 1$,
$$\int_\Omega \bigl(T_\theta u(k)\bigr)^2 \, d\mathbb{P} \le \int_\Omega u^2 \, d\mathbb{P}.$$ -/
theorem integral_sq_martingaleTransformSeq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) {θ : ℕ → ℝ} (hθ_bdd : ∀ j, |θ j| ≤ 1) :
    ∫ ω, (martingaleTransformSeq (P := P) ℱ u θ k ω) ^ 2 ∂P ≤ ∫ ω, (u ω) ^ 2 ∂P := by
  rw [martingaleTransformSeq_eq_martingaleTransform]
  let H : ℕ → Ω → ℝ := fun j _ ↦ θ (j - 1)
  have hstep1 : ∫ ω, (MeasureTheory.martingaleTransform H (fun n ↦ P[u | ℱ n]) k ω) ^ 2 ∂P ≤
      ∫ ω, (P[u | ℱ k] ω - P[u | ℱ 0] ω) ^ 2 ∂P := by
    simpa [MeasureTheory.martingaleTransform_zero, sub_zero, setIntegral_univ] using
      setIntegral_martingaleTransform_sub_sq_le ℱ hu_meas hu_bdd H
        (fun _ ↦ stronglyMeasurable_const) (fun j _ ↦ hθ_bdd j)
        (Nat.zero_le k) MeasurableSet.univ
  have hu_int : Integrable u P := integrable_of_measurable_abs_le_one hu_meas hu_bdd
  let Y : ℕ → Ω → ℝ := fun n ↦ P[u | ℱ n]
  have hY_mg : Martingale Y ℱ P := MeasureTheory.martingale_condExp u ℱ P
  have hY_L2 : ∀ n, MemLp (Y n) 2 P := fun n ↦ memLp_two_condExp_of_abs_le_one (ℱ.le n) hu_bdd
  have hstep2 : ∫ ω, (Y k ω - Y 0 ω) ^ 2 ∂P ≤ ∫ ω, (Y k ω) ^ 2 ∂P := by
    have hpyth := hY_mg.integral_norm_sq_eq_add_quadraticVariation hY_L2 k
    have hqv := hY_mg.integral_norm_sub_zero_sq_eq_quadraticVariation hY_L2 k
    simp only [Real.norm_eq_abs, sq_abs] at hpyth hqv
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (Y 0 ω)]
  have hstep3 : ∫ ω, (Y k ω) ^ 2 ∂P ≤ ∫ ω, (u ω) ^ 2 ∂P := by
    have hYk_meas : StronglyMeasurable[ℱ k] (Y k) := stronglyMeasurable_condExp
    have hYk_sq_int : Integrable (fun ω ↦ (Y k ω) ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hY_L2 k).integrable_norm_pow (by norm_num)
    have hu_sq_int : Integrable (fun ω ↦ (u ω) ^ 2) P :=
      Integrable.of_bound (hu_meas.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (sq_le_sq' (neg_le_of_abs_le (hu_bdd ω)) (le_of_abs_le (hu_bdd ω))).trans_eq
            (one_pow 2))
    have hYku_int : Integrable (fun ω ↦ Y k ω * u ω) P := by
      refine Integrable.of_bound
        ((hYk_meas.mono (ℱ.le k)).mul hu_meas.stronglyMeasurable).aestronglyMeasurable 1 ?_
      filter_upwards [ae_abs_condExp_le_one (m := ℱ k) hu_bdd] with ω hω
      dsimp only [Y]; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul hω (hu_bdd ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hint_cross : ∫ ω, Y k ω * u ω ∂P = ∫ ω, (Y k ω) ^ 2 ∂P := by
      rw [← integral_condExp (ℱ.le k)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hYk_meas hYku_int hu_int] with ω hω
      change P[Y k * u | ℱ k] ω = (Y k ω) ^ 2; rw [hω, Pi.mul_apply, sq]
    have hnonneg : (0 : ℝ) ≤ ∫ ω, ((u ω ^ 2 - 2 * (Y k ω * u ω)) + Y k ω ^ 2) ∂P :=
      integral_nonneg fun ω ↦ (sq_nonneg (u ω - Y k ω)).trans_eq (by ring)
    have hsub_int : Integrable (fun ω ↦ u ω ^ 2 - 2 * (Y k ω * u ω)) P :=
      hu_sq_int.sub (hYku_int.const_mul 2)
    rw [integral_add hsub_int hYk_sq_int, integral_sub hu_sq_int (hYku_int.const_mul 2),
      integral_const_mul, hint_cross] at hnonneg
    linarith
  exact hstep1.trans (hstep2.trans hstep3)

/-- Stopping-time $\mathrm{BMO}_2$ bound with constant $B = 2$ ($B^2 = 4$) for discrete Doob
martingale transforms when $|u| \le 1$ and $|\theta_j| \le 1$. -/
theorem bmo2_martingaleTransformSeq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) {θ : ℕ → ℝ} (hθ_bdd : ∀ j, |θ j| ≤ 1) :
    ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ), (∀ ω, τ ω ≤ (k : WithTop ℕ)) →
      ∀ᵐ ω ∂P, P[fun ω' ↦ (martingaleTransformSeq (P := P) ℱ u θ k ω' -
        stoppedValue (martingaleTransformSeq (P := P) ℱ u θ) τ ω') ^ 2 |
        hτ.measurableSpace] ω ≤ 4 := by
  let X := martingaleTransformSeq (P := P) ℱ u θ
  have hX_eq : X = MeasureTheory.martingaleTransform (fun j _ ↦ θ (j - 1)) (fun n ↦ P[u | ℱ n]) :=
    martingaleTransformSeq_eq_martingaleTransform ℱ u θ
  have hint_const : ∀ j ≤ k, Integrable (fun ω ↦ (X k ω - X j ω) ^ 2) P := fun j _ ↦ by
    have hH_L2 : ∀ m, MemLp (fun ω ↦ θ m • (P[u | ℱ (m + 1)] ω - P[u | ℱ m] ω)) 2 P :=
      memLp_two_weighted_condExp_inc ℱ hu_bdd (fun j _ ↦ θ (j - 1))
        (fun _ ↦ stronglyMeasurable_const) (fun m _ ↦ hθ_bdd m)
    have hXk_L2 : MemLp (X k) 2 P := hX_eq ▸ Martingale.memLp_two_martingaleTransform hH_L2 k
    have hXj_L2 : MemLp (X j) 2 P := hX_eq ▸ Martingale.memLp_two_martingaleTransform hH_L2 j
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hXk_L2.sub hXj_L2).integrable_norm_pow (by norm_num)
  have hbmo_prop : IsDiscreteBMO2 P ℱ X k 2 := by
    rw [isDiscreteBMO2_iff_const_setIntegral hint_const]
    intro j hjk E hE
    have hstep1 : ∫ ω in E, (X k ω - X j ω) ^ 2 ∂P ≤
        ∫ ω in E, (P[u | ℱ k] ω - P[u | ℱ j] ω) ^ 2 ∂P :=
      hX_eq ▸ setIntegral_martingaleTransform_sub_sq_le ℱ hu_meas hu_bdd
        (fun j _ ↦ θ (j - 1)) (fun _ ↦ stronglyMeasurable_const) (fun m _ ↦ hθ_bdd m) hjk hE
    have hstep2 : ∫ ω in E, (P[u | ℱ k] ω - P[u | ℱ j] ω) ^ 2 ∂P ≤ (2 : ℝ) ^ 2 * P.real E := by
      have hae : ∀ᵐ ω ∂P, (P[u | ℱ k] ω - P[u | ℱ j] ω) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        filter_upwards [ae_abs_condExp_le_one (m := ℱ k) hu_bdd,
          ae_abs_condExp_le_one (m := ℱ j) hu_bdd] with ω hk hj
        have habs : |P[u | ℱ k] ω - P[u | ℱ j] ω| ≤ 2 := (abs_sub _ _).trans (by linarith)
        exact sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
      have hint_Y : Integrable (fun ω ↦ (P[u | ℱ k] ω - P[u | ℱ j] ω) ^ 2) P := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          ((memLp_two_condExp_of_abs_le_one (ℱ.le k) hu_bdd).sub
            (memLp_two_condExp_of_abs_le_one (ℱ.le j) hu_bdd)).integrable_norm_pow (by norm_num)
      exact (setIntegral_mono_ae hint_Y.integrableOn
        (integrableOn_const (measure_lt_top P E).ne) hae).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    exact hstep1.trans hstep2
  intro τ hτ hτ_le; filter_upwards [hbmo_prop τ hτ hτ_le] with ω hω; linarith

/-- Packaged `IsDiscreteBMO2` statement (`B = 2`) for discrete Doob martingale transforms. -/
theorem doobMartingaleTransform_bmo2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) {θ : ℕ → ℝ} (hθ_bdd : ∀ j, |θ j| ≤ 1) :
    IsDiscreteBMO2 P ℱ (martingaleTransformSeq (P := P) ℱ u θ) k 2 := fun τ hτ hτ_le ↦ by
  filter_upwards [bmo2_martingaleTransformSeq ℱ k hu_meas hu_bdd hθ_bdd τ hτ hτ_le] with ω hω
  linarith

private lemma exp_integral_le_martingaleTransformSeq_pair
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) {θ : ℕ → ℝ} (hθ_bdd : ∀ j, |θ j| ≤ 1) :
    Integrable (fun ω ↦ Real.exp ((Real.log 2 / 6) *
        |martingaleTransformSeq (P := P) ℱ u θ k ω|)) P ∧
      ∫ ω, Real.exp ((Real.log 2 / 6) * |martingaleTransformSeq (P := P) ℱ u θ k ω|) ∂P ≤ 4 := by
  let X := martingaleTransformSeq (P := P) ℱ u θ
  have hX_mg : Martingale X ℱ P := martingale_martingaleTransformSeq (P := P) ℱ hu_meas hu_bdd θ
  have hX0 : X 0 = 0 := by ext ω; simp [X]
  have hinc : ∀ j < k, ∀ᵐ ω ∂P, |X (j + 1) ω - X j ω| ≤ 2 := fun j _ ↦ by
    filter_upwards [ae_abs_doobStep_le (P := P) ℱ hu_bdd j] with ω hω
    have hdiff : X (j + 1) ω - X j ω = θ j * doobStep (P := P) ℱ u j ω := by simp [X]
    rw [hdiff, abs_mul]
    exact (mul_le_mul (hθ_bdd j) hω (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hbmo := doobMartingaleTransform_bmo2 (P := P) ℱ k hu_meas hu_bdd hθ_bdd
  have hjn := integral_exp_le_of_discrete_bmo2_ae hX_mg hX0
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hinc hbmo
  have hconst : (Real.log 2 / (2 * 2 + 2) : ℝ) = Real.log 2 / 6 := by norm_num
  simpa [X, hconst] using hjn.2

/-- Exponential integrability for discrete Doob martingale transforms: for $|u| \le 1$ and
$|\theta_j| \le 1$,
$$\int_\Omega \exp\Bigl(\frac{\log 2}{6} \bigl|T_\theta u(k)\bigr|\Bigr) \, d\mathbb{P} \le 4.$$ -/
theorem exists_exp_integral_le_martingaleTransformSeq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) {θ : ℕ → ℝ} (hθ_bdd : ∀ j, |θ j| ≤ 1) :
    ∫ ω, Real.exp ((Real.log 2 / 6) * |martingaleTransformSeq (P := P) ℱ u θ k ω|) ∂P ≤ 4 :=
  (exp_integral_le_martingaleTransformSeq_pair (P := P) ℱ k hu_meas hu_bdd hθ_bdd).2

/-- $L \log L$ set-integral bound for discrete Doob martingale transforms: for $|u| \le 1$,
$|\theta_j| \le 1$, and every measurable event $A \subseteq \Omega$,
$$\int_A \bigl|T_\theta u(k)\bigr| \, d\mathbb{P} \le
\frac{30}{\log 2} \, \mathbb{P}^{\mathrm{real}}(A) \,
\Bigl(1 + \log\frac{1}{\mathbb{P}^{\mathrm{real}}(A)}\Bigr).$$ -/
theorem setIntegral_martingaleTransformSeq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (k : ℕ) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ ω, |u ω| ≤ 1) {θ : ℕ → ℝ} (hθ_bdd : ∀ j, |θ j| ≤ 1)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, |martingaleTransformSeq (P := P) ℱ u θ k ω| ∂P ≤
      (30 / Real.log 2) * P.real A * (1 + Real.log (1 / P.real A)) := by
  obtain ⟨hexp_int, hexp_le⟩ :=
    exp_integral_le_martingaleTransformSeq_pair (P := P) ℱ k hu_meas hu_bdd hθ_bdd
  have hX_meas : AEStronglyMeasurable
      (fun ω ↦ |martingaleTransformSeq (P := P) ℱ u θ k ω|) P :=
    (continuous_abs.measurable.comp
      (((martingale_martingaleTransformSeq (P := P) ℱ hu_meas hu_bdd θ).stronglyMeasurable k).mono
        (ℱ.le k)).measurable).aestronglyMeasurable
  have hllogl := setIntegral_le_of_integral_exp_le hX_meas (fun ω ↦ abs_nonneg _)
    (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (by norm_num : (1 : ℝ) ≤ 4) hexp_int hexp_le hA
  have hcoeff : ((4 + 1 : ℝ) / (Real.log 2 / 6)) = 30 / Real.log 2 := by ring
  simpa [hcoeff] using hllogl

end DoobMartingaleTransformBMO2

/-! ### 4. Non-vacuity witnesses on `Fin 2 → Bool` -/

section NonVacuityWitnesses
private noncomputable abbrev coinBoolProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable abbrev twoCoinProdProb : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ coinBoolProb

private lemma measurableSet_finTwoBool (s : Set (Fin 2 → Bool)) : MeasurableSet s := by
  rw [← Set.biUnion_of_singleton s]
  refine MeasurableSet.biUnion (Set.to_countable s) fun ω₀ _ ↦ ?_
  have heq : ({ω₀} : Set (Fin 2 → Bool)) =
      ((fun ω : Fin 2 → Bool ↦ ω 0) ⁻¹' {ω₀ 0}) ∩
        ((fun ω : Fin 2 → Bool ↦ ω 1) ⁻¹' {ω₀ 1}) := by
    ext ω; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  exact heq ▸ ((measurable_pi_apply 0) (measurableSet_singleton _)).inter
    ((measurable_pi_apply 1) (measurableSet_singleton _))

private lemma measurable_finTwoBool {β : Type*} [MeasurableSpace β] (f : (Fin 2 → Bool) → β) :
    Measurable f := fun s _ ↦ measurableSet_finTwoBool (f ⁻¹' s)

private def dyadicTwoFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
    | _ + 2 => inferInstance
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | exact le_rfl | exact bot_le | omega | exact (measurable_pi_apply (0 : Fin 2)).comap_le
  le' i := by
    rcases i with _ | _ | i
    · exact bot_le
    · exact (measurable_pi_apply (0 : Fin 2)).comap_le
    · exact le_rfl

private lemma integral_twoCoinProdProb (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoCoinProdProb = (1 / 4 : ℝ) *
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  have hcomp : ∫ ω, f ω ∂twoCoinProdProb =
      ∫ p : Bool × Bool, f (MeasurableEquiv.finTwoArrow.symm p)
        ∂(coinBoolProb.prod coinBoolProb) :=
    ((measurePreserving_finTwoArrow coinBoolProb).symm.integral_comp' f).symm
  rw [hcomp, MeasureTheory.integral_prod _ Integrable.of_finite]
  simp only [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul]
  have hpair (a b : Bool) : MeasurableEquiv.finTwoArrow.symm (a, b) = ![a, b] := by
    ext j; fin_cases j <;> rfl
  simp only [hpair]; norm_num; ring

private lemma measureReal_twoCoinProdProb (s : Set (Fin 2 → Bool))
    [DecidablePred (· ∈ s)] :
    twoCoinProdProb.real s = (1 / 4 : ℝ) *
      ((if ![true, true] ∈ s then 1 else 0) + (if ![true, false] ∈ s then 1 else 0) +
       (if ![false, true] ∈ s then 1 else 0) + (if ![false, false] ∈ s then 1 else 0)) := by
  rw [← integral_indicator_one (measurableSet_finTwoBool s), integral_twoCoinProdProb]
  simp [Set.indicator_apply]

private def rademacherCoord (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω i then 1 else -1

private def twoStepRandomWalk : ℕ → (Fin 2 → Bool) → ℝ
  | 0, _ => 0
  | 1, ω => rademacherCoord 0 ω
  | _ + 2, ω => rademacherCoord 0 ω + rademacherCoord 1 ω

private lemma stronglyAdapted_twoStepRandomWalk :
    StronglyAdapted dyadicTwoFiltration twoStepRandomWalk := fun n ↦ by
  rcases n with _ | _ | n
  · change StronglyMeasurable[⊥] (fun _ : Fin 2 → Bool ↦ (0 : ℝ)); exact stronglyMeasurable_const
  · change StronglyMeasurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance]
      (fun ω : Fin 2 → Bool ↦ if ω 0 then (1 : ℝ) else -1)
    exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (comap_measurable (fun ω : Fin 2 → Bool ↦ ω 0)) |>.stronglyMeasurable
  · exact (measurable_finTwoBool _).stronglyMeasurable

private lemma dyadicTwoFiltration_one_cases (E : Set (Fin 2 → Bool))
    (hE : MeasurableSet[dyadicTwoFiltration 1] E) :
    E = ∅ ∨ E = Set.univ ∨ E = {ω | ω 0 = true} ∨ E = {ω | ω 0 = false} := by
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · right; left; ext ω; cases h0 : ω 0 <;> simp [h0, ht, hf]
  · right; right; left; ext ω; cases h0 : ω 0 <;> simp [h0, ht, hf]
  · right; right; right; ext ω; cases h0 : ω 0 <;> simp [h0, ht, hf]
  · left; ext ω; cases h0 : ω 0 <;> simp [h0, ht, hf]

private lemma martingale_twoStepRandomWalk :
    Martingale twoStepRandomWalk dyadicTwoFiltration twoCoinProdProb := by
  refine ⟨stronglyAdapted_twoStepRandomWalk, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (dyadicTwoFiltration.le s)
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn)
    (fun E hE _ ↦ ?_) (stronglyAdapted_twoStepRandomWalk s).aestronglyMeasurable).symm
  rcases s with _ | _ | s
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, integral_twoCoinProdProb]
      rcases t with _ | _ | t <;> simp [twoStepRandomWalk, rademacherCoord]
  · have hE_m0 := dyadicTwoFiltration.le 1 E hE
    rw [← integral_indicator hE_m0, ← integral_indicator hE_m0,
      integral_twoCoinProdProb, integral_twoCoinProdProb]
    rcases dyadicTwoFiltration_one_cases E hE with rfl | rfl | rfl | rfl <;>
      rcases t with _ | _ | t <;> try omega
    all_goals simp only [Set.indicator_apply, twoStepRandomWalk, rademacherCoord]
    all_goals norm_num
  · rcases t with _ | _ | t <;> first | omega | rfl

private lemma twoStepRandomWalk_inc_le :
    ∀ j < 2, ∀ ω, |twoStepRandomWalk (j + 1) ω - twoStepRandomWalk j ω| ≤ 1 := fun j hj ω ↦ by
  rcases j with _ | _ | j
  · simp [twoStepRandomWalk, rademacherCoord]; cases ω 0 <;> norm_num
  · simp [twoStepRandomWalk, rademacherCoord]; cases ω 1 <;> norm_num
  · omega

private lemma bmo2_twoStepRandomWalk :
    IsDiscreteBMO2 twoCoinProdProb dyadicTwoFiltration twoStepRandomWalk 2 (Real.sqrt 2) := by
  rw [isDiscreteBMO2_iff_const_setIntegral (fun _ _ ↦ Integrable.of_finite)]
  intro j hj E hE
  have hE_m0 := dyadicTwoFiltration.le j E hE
  rw [Real.sq_sqrt (by norm_num), ← integral_indicator hE_m0, integral_twoCoinProdProb]
  rcases j with _ | _ | j
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
    · simp
    · simp [measureReal_def, twoStepRandomWalk, rademacherCoord]; norm_num
  · rcases dyadicTwoFiltration_one_cases E hE with rfl | rfl | rfl | rfl
    · simp
    · simp [measureReal_def, twoStepRandomWalk, rademacherCoord]; norm_num
    · rw [measureReal_twoCoinProdProb]
      simp only [Set.indicator_apply, twoStepRandomWalk, rademacherCoord]; norm_num
    · rw [measureReal_twoCoinProdProb]
      simp only [Set.indicator_apply, twoStepRandomWalk, rademacherCoord]; norm_num
  · obtain rfl : j = 0 := by omega
    simp only [twoStepRandomWalk, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [show E.indicator (fun _ : Fin 2 → Bool ↦ (0 : ℝ)) = 0 by ext ω; simp]
    simp only [Pi.zero_apply, add_zero, mul_zero]; exact mul_nonneg (by norm_num) measureReal_nonneg

/-- **Non-vacuity witness for discrete martingale $\mathrm{BMO}_2$ and John--Nirenberg
integrability on `Fin 2 → Bool`**: the two-step symmetric random walk on `(Fin 2 → Bool)` with
product fair-coin measure is a non-constant martingale starting at `0` with uniform step bound
`K = 1` and stopping-time $\mathrm{BMO}_2$ constant `B = Real.sqrt 2`, realizing both the
exponential-moment bound `≤ 4` and the $L \log L$ set-integral bound on `{ω | ω 0 = true}`. -/
theorem exists_nontrivial_discrete_bmo2_witness :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (M : ℕ → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      Martingale M ℱ P ∧ M 0 = 0 ∧
      (∀ j < 2, ∀ ω, |M (j + 1) ω - M j ω| ≤ 1) ∧
      IsDiscreteBMO2 P ℱ M 2 (Real.sqrt 2) ∧
      M 2 ![true, true] ≠ M 2 ![false, false] ∧
      ∫ ω, Real.exp ((Real.log 2 / (2 * Real.sqrt 2 + 1)) * |M 2 ω|) ∂P ≤ 4 ∧
      0 < ∫ ω in {ω : Fin 2 → Bool | ω 0 = true}, |M 2 ω| ∂P := by
  refine ⟨twoCoinProdProb, dyadicTwoFiltration, twoStepRandomWalk, inferInstance, inferInstance,
    martingale_twoStepRandomWalk, rfl, twoStepRandomWalk_inc_le, bmo2_twoStepRandomWalk, ?_,
    (integral_exp_le_of_discrete_bmo2 martingale_twoStepRandomWalk rfl
      (by norm_num : (0 : ℝ) < 1) (Real.sqrt_pos.mpr (by norm_num))
      twoStepRandomWalk_inc_le bmo2_twoStepRandomWalk).2.2, ?_⟩
  · simp [twoStepRandomWalk, rademacherCoord]; norm_num
  · rw [← integral_indicator (measurableSet_finTwoBool _), integral_twoCoinProdProb]
    simp only [Set.indicator_apply, twoStepRandomWalk, rademacherCoord]; norm_num

/-- **Non-vacuity witness for discrete Doob martingale transforms on `Fin 2 → Bool`**:
an alternating-sign Doob martingale transform of a bounded random variable on `(Fin 2 → Bool)` is a
non-constant martingale satisfying the $L^2$ contraction bound, stopping-time $\mathrm{BMO}_2$
bound with constant `2`, and exponential integrability bound `≤ 4`. -/
theorem exists_nontrivial_doobMartingaleTransform_witness :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (u : (Fin 2 → Bool) → ℝ) (θ : ℕ → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      Measurable u ∧ (∀ ω, |u ω| ≤ 1) ∧ (∀ j, |θ j| ≤ 1) ∧
      Martingale (martingaleTransformSeq (P := P) ℱ u θ) ℱ P ∧
      0 < ∫ ω, (martingaleTransformSeq (P := P) ℱ u θ 2 ω) ^ 2 ∂P ∧
      ∫ ω, (martingaleTransformSeq (P := P) ℱ u θ 2 ω) ^ 2 ∂P ≤ ∫ ω, (u ω) ^ 2 ∂P ∧
      IsDiscreteBMO2 P ℱ (martingaleTransformSeq (P := P) ℱ u θ) 2 2 ∧
      ∫ ω, Real.exp ((Real.log 2 / 6) * |martingaleTransformSeq (P := P) ℱ u θ 2 ω|) ∂P ≤ 4 := by
  let u : (Fin 2 → Bool) → ℝ := fun ω ↦ (1 / 2 : ℝ) * twoStepRandomWalk 2 ω
  let θ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else -1
  have hu_meas : Measurable u := measurable_finTwoBool u
  have hu_bdd : ∀ ω, |u ω| ≤ 1 := fun ω ↦ by
    simp only [u, twoStepRandomWalk, rademacherCoord]; cases ω 0 <;> cases ω 1 <;> norm_num
  have hθ_bdd : ∀ j, |θ j| ≤ 1 := fun j ↦ by dsimp only [θ]; split_ifs <;> norm_num
  have hcond0 : twoCoinProdProb[u | dyadicTwoFiltration 0] =ᵐ[twoCoinProdProb] 0 := by
    filter_upwards [condExp_smul (1 / 2 : ℝ) (twoStepRandomWalk 2) (dyadicTwoFiltration 0),
      martingale_twoStepRandomWalk.condExp_ae_eq (Nat.zero_le 2)] with ω hs hm
    rw [show u = (1 / 2 : ℝ) • twoStepRandomWalk 2 from rfl, hs, Pi.smul_apply, hm]
    simp [twoStepRandomWalk]
  have hcond1 : twoCoinProdProb[u | dyadicTwoFiltration 1] =ᵐ[twoCoinProdProb]
      fun ω ↦ (1 / 2 : ℝ) * twoStepRandomWalk 1 ω := by
    filter_upwards [condExp_smul (1 / 2 : ℝ) (twoStepRandomWalk 2) (dyadicTwoFiltration 1),
      martingale_twoStepRandomWalk.condExp_ae_eq (by omega : 1 ≤ 2)] with ω hs hm
    rw [show u = (1 / 2 : ℝ) • twoStepRandomWalk 2 from rfl, hs, Pi.smul_apply, hm, smul_eq_mul]
  have hcond2 : twoCoinProdProb[u | dyadicTwoFiltration 2] =ᵐ[twoCoinProdProb] u :=
    (condExp_of_stronglyMeasurable (dyadicTwoFiltration.le 2)
      hu_meas.stronglyMeasurable Integrable.of_finite).eventuallyEq
  have hT2_ae : martingaleTransformSeq (P := twoCoinProdProb) dyadicTwoFiltration u θ 2 =ᵐ[
      twoCoinProdProb] fun ω ↦ (1 / 2 : ℝ) * rademacherCoord 0 ω -
        (1 / 2 : ℝ) * rademacherCoord 1 ω := by
    filter_upwards [hcond0, hcond1, hcond2] with ω h0 h1 h2
    simp only [martingaleTransformSeq_succ, martingaleTransformSeq_zero, zero_add,
      doobStep_apply, θ, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul]
    rw [h0, h1, h2]; simp only [Pi.zero_apply, sub_zero, u, twoStepRandomWalk]; ring
  have hpos : 0 < ∫ ω, (martingaleTransformSeq (P := twoCoinProdProb)
      dyadicTwoFiltration u θ 2 ω) ^ 2 ∂twoCoinProdProb := by
    have hsq_ae : (fun ω ↦ (martingaleTransformSeq (P := twoCoinProdProb)
        dyadicTwoFiltration u θ 2 ω) ^ 2) =ᵐ[twoCoinProdProb]
        fun ω ↦ ((1 / 2 : ℝ) * rademacherCoord 0 ω -
          (1 / 2 : ℝ) * rademacherCoord 1 ω) ^ 2 := by
      filter_upwards [hT2_ae] with ω hω; rw [hω]
    rw [integral_congr_ae hsq_ae, integral_twoCoinProdProb]; simp [rademacherCoord]; norm_num
  exact ⟨twoCoinProdProb, dyadicTwoFiltration, u, θ, inferInstance, inferInstance, hu_meas, hu_bdd,
    hθ_bdd, martingale_martingaleTransformSeq (P := twoCoinProdProb) dyadicTwoFiltration hu_meas
      hu_bdd θ,
    hpos, integral_sq_martingaleTransformSeq_le (P := twoCoinProdProb) dyadicTwoFiltration 2
      hu_meas hu_bdd hθ_bdd,
    doobMartingaleTransform_bmo2 (P := twoCoinProdProb) dyadicTwoFiltration 2 hu_meas hu_bdd
      hθ_bdd,
    exists_exp_integral_le_martingaleTransformSeq (P := twoCoinProdProb) dyadicTwoFiltration 2
      hu_meas hu_bdd hθ_bdd⟩

end NonVacuityWitnesses

end ProbabilityTheory
