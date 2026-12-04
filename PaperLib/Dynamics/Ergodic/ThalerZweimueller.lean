module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Dynamics.Ergodic.WanderingRate
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Distributions.GeneralizedArcsine
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Portmanteau
import PaperLib.Dynamics.Ergodic.SeraYanoMultiray

/-!
# Thaler–Zweimüller Distributional Limit Laws in Infinite Ergodic Theory

This module formalizes the distributional limit laws of infinite ergodic theory established by
Maximilian Thaler and Roland Zweimüller (*Probability Theory and Related Fields* 135(1):15–52,
2006) on infinite $\sigma$-finite conservative ergodic measure-preserving dynamical systems
$(X, \mathcal{B}, m, \tau)$, together with structural identities, null-set base cases,
hypothesis-sharpness counterexamples under standard Lean axioms, and proofs of both main limit
laws as `@[megatheorem_corollary]` specializations of the Sera–Yano multiray joint limit theorem
(`PaperLib.MeasureTheory.sera_yano_multiray_joint_limit`, Sera & Yano 2019, Theorem 2.5):

1. **Unmarked theorems under standard Lean axioms**:
   - Evaluation `wanderingRate_one` and strict positivity `wanderingRate_pos_of_one_le` of the
     wandering rate on positive finite-measure reference sets.
   - Unit-integral normalization `integral_eq_one_of_tendsto_wanderingRate_lInfty` and
     `integral_eq_one_of_tendsto_separatedWanderingRate_lInfty` for $L^\infty(m|_A)$ renewal
     limits, plus the supremum lower bound `exists_ge_one_of_integral_eq_one_of_measure_le_one`
     when $m(A) \le 1$.
   - Unconditional Darling–Kac null-set base case
     `tendstoStronglyInDistribution_darlingKac_of_measure_zero` under standard Lean axioms when
     $m(E) = 0$.
   - Three hypothesis-sharpness counterexamples proved under standard Lean axioms: boundary
     failure at $\alpha = 0$ (`not_tendstoStronglyInDistribution_generalizedArcsine_alpha_zero`),
     finite-measure failure on conservative ergodic $(\mathrm{Bool}, \mu_{\mathrm{unif}}, \neg)$
     (`tendstoStronglyInDistribution_not_uniformBoolMeasure_singleton_true` and
     `not_tendstoStronglyInDistribution_generalizedArcsine_of_finiteMeasure`), and dissipative
     infinite-measure failure on $(\mathbb{Z}, \mathrm{count}, \cdot + 1)$
     (`not_tendstoStronglyInDistribution_generalizedArcsine_add_one_count`).
2. **`@[megatheorem_corollary]` consequences of
   `PaperLib.MeasureTheory.sera_yano_multiray_joint_limit`**:
   - `thaler_zweimueller_arcsine`: generalized arcsine law (Thaler & Zweimüller 2006, Theorem 3.2)
     for occupation times $N^{-1} \sum_{n=0}^{N-1} \mathbf{1}_B \circ \tau^n$ of sets $B$ with
     $m(B \triangle A_-) < \infty$ across dynamically separated infinite-measure partitions
     $X = A_- \sqcup A \sqcup A_+$, proved from the $d = 2$ specialization of Sera–Yano Theorem 2.5.
   - `thaler_zweimueller_arcsine_right`: complementary generalized arcsine law with asymmetry
     parameter $\beta / (1 - \beta)$ when $m(B \triangle A_+) < \infty$, deduced from
     `thaler_zweimueller_arcsine` via complementation and reflection duality without requiring an
     auxiliary transfer-operator renewal hypothesis on $A_+$.
   - `thaler_zweimueller_darling_kac_half`: Darling–Kac half-normal limit law (Thaler & Zweimüller
     2006, Theorem 3.1 at index $\alpha = 1/2$) for occupation sums normalized by
     $\widehat{a}_N = (4/\pi)\,N / w_N(A)$, proved from the $d = 1$, $\alpha = 1/2$ specialization
     of Sera–Yano Theorem 2.5.
   - `thaler_zweimueller_darling_kac_sqrt`: explicit $\sqrt{N}$-normalized half-normal limit law
     when $w_N(A) \sim c \sqrt{2/\pi}\sqrt{N}$ ($c > 0$).

## Main declarations

- `MeasureTheory.wanderingRate_one`
- `MeasureTheory.wanderingRate_pos_of_one_le`
- `MeasureTheory.integral_eq_one_of_tendsto_wanderingRate_lInfty`
- `MeasureTheory.integral_eq_one_of_tendsto_separatedWanderingRate_lInfty`
- `MeasureTheory.exists_ge_one_of_integral_eq_one_of_measure_le_one`
- `MeasureTheory.tendstoStronglyInDistribution_darlingKac_of_measure_zero`
- `MeasureTheory.not_tendstoStronglyInDistribution_generalizedArcsine_alpha_zero`
- `MeasureTheory.tendstoStronglyInDistribution_not_uniformBoolMeasure_singleton_true`
- `MeasureTheory.not_tendstoStronglyInDistribution_generalizedArcsine_of_finiteMeasure`
- `MeasureTheory.not_tendstoStronglyInDistribution_generalizedArcsine_add_one_count`
- `MeasureTheory.thaler_zweimueller_arcsine`
- `MeasureTheory.thaler_zweimueller_arcsine_right`
- `MeasureTheory.thaler_zweimueller_darling_kac_half`
- `MeasureTheory.thaler_zweimueller_darling_kac_sqrt`
-/

public section

universe u

open Filter Function ProbabilityTheory Set PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Renewal Unit-Integral Identities Under Standard Lean Axioms -/

section RenewalIntegral

variable {X : Type*} [MeasurableSpace X]

/-- At horizon $1$, the wandering rate $w_1(A)$ equals $m(A)$ because every first return time
satisfies $\varphi_A(x) \ge 1 > 0$. -/
@[simp]
theorem wanderingRate_one (τ : X → X) (m : Measure X) (A : Set X) :
    wanderingRate τ m A 1 = m.real A := by
  rw [wanderingRate_succ, wanderingRate_zero, zero_add]
  have hset : {x ∈ A | ((0 : ℕ) : ℕ∞) < firstReturnTime τ A x} = A := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    exact lt_of_lt_of_le (by simp) (one_le_firstReturnTime τ A x)
  rw [hset]

/-- For any set $A$ with $0 < m(A) < \infty$ and any $N \ge 1$, the wandering rate $w_N(A)$ is
strictly positive. -/
theorem wanderingRate_pos_of_one_le {τ : X → X} {m : Measure X} {A : Set X}
    (hmA₀ : m A ≠ 0) (hmA : m A ≠ ⊤) {N : ℕ} (hN : 1 ≤ N) :
    0 < wanderingRate τ m A N := by
  have h1 : 0 < m.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hmA₀ hmA
  exact lt_of_lt_of_le (by simpa [wanderingRate_one] using h1)
    (monotone_wanderingRate τ m A hN)

private lemma integrableOn_finset_range_sum {μ : Measure X} {A : Set X} (f : ℕ → X → ℝ) (N : ℕ)
    (hint : ∀ n < N, IntegrableOn (f n) A μ) :
    IntegrableOn (fun x ↦ ∑ n ∈ Finset.range N, f n x) A μ := by
  induction N with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun n hn ↦ hint n (by omega)).add (hint k (by omega))

private lemma setIntegral_finset_range_sum_eq {μ : Measure X} {A : Set X} (f : ℕ → X → ℝ) (N : ℕ)
    (hint : ∀ n < N, IntegrableOn (f n) A μ) :
    ∫ x in A, (∑ n ∈ Finset.range N, f n x) ∂μ =
      ∑ n ∈ Finset.range N, ∫ x in A, f n x ∂μ := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsum_int : IntegrableOn (fun x ↦ ∑ n ∈ Finset.range k, f n x) A μ :=
      integrableOn_finset_range_sum f k fun n hn ↦ hint n (by omega)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum_int (hint k (Nat.lt_succ_self k)), ih fun n hn ↦ hint n (by omega)]

private lemma integrableOn_transfer_firstReturnLayer_inter {τ : X → X} {m : Measure X}
    [SigmaFinite m] (hmp : MeasurePreserving τ m m) {A S : Set X} (hA : MeasurableSet A)
    (hS : MeasurableSet S) (hmA : m A ≠ ⊤) (n : ℕ) :
    IntegrableOn
      ((transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ))) A m := by
  have hP := isTransferOperator_transferOperator_of_sigmaFinite hmp
  have hLn_meas : MeasurableSet (firstReturnLayer τ A n ∩ S) :=
    (measurableSet_firstReturnLayer hmp.measurable hA n).inter hS
  have hLn_fin : m (firstReturnLayer τ A n ∩ S) ≠ ⊤ := by
    have h1 : m (firstReturnLayer τ A n) ≠ ⊤ := by
      rw [measure_firstReturnLayer_eq hmp hA hmA n]
      exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
    exact ne_top_of_le_ne_top h1 (measure_mono Set.inter_subset_left)
  have hind : Integrable ((firstReturnLayer τ A n ∩ S).indicator (1 : X → ℝ)) m :=
    (integrable_indicator_iff hLn_meas).mpr (integrableOn_const hLn_fin)
  exact ((hP.iterate hmp n).integrable hind).integrableOn

private lemma tendsto_setIntegral_of_tendsto_eLpNorm_top {m : Measure X} {A : Set X}
    (hmA : m A ≠ ⊤) {F : ℕ → X → ℝ} {H : X → ℝ} (hF : ∀ N, IntegrableOn (F N) A m)
    (hH : IntegrableOn H A m)
    (hlim : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ F N x - H x) ∞ (m.restrict A)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ x in A, F N x ∂m) atTop (𝓝 (∫ x in A, H x ∂m)) := by
  have hdiff_zero : Tendsto (fun N : ℕ ↦ ∫ x in A, (F N x - H x) ∂m) atTop (𝓝 0) := by
    have hlt_top : ∀ᶠ N in atTop,
        eLpNorm (fun x ↦ F N x - H x) ∞ (m.restrict A) < ⊤ :=
      hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    have htoReal : Tendsto
        (fun N : ℕ ↦ (eLpNorm (fun x ↦ F N x - H x) ∞ (m.restrict A)).toReal * m.real A)
        atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).mul_const (m.real A)
    refine squeeze_zero_norm' ?_ htoReal
    filter_upwards [hlt_top] with N hN_top
    have hae_le : ∀ᵐ x ∂m.restrict A,
        ‖F N x - H x‖ ≤ (eLpNorm (fun x ↦ F N x - H x) ∞ (m.restrict A)).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ F N x - H x) (μ := m.restrict A)]
        with x hx
      have haesm : AEStronglyMeasurable (fun x ↦ F N x - H x) (m.restrict A) :=
        (hF N).aestronglyMeasurable.sub hH.aestronglyMeasurable
      rw [← eLpNorm_exponent_top haesm] at hx
      rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg _),
        ← Real.eNorm_eq_ofReal_abs]
      exact ENNReal.toReal_mono hN_top.ne hx
    have hfin : IsFiniteMeasure (m.restrict A) := ⟨by simp [hmA.lt_top]⟩
    simpa [measureReal_restrict_apply_univ] using
      norm_integral_le_of_norm_le_const (μ := m.restrict A) hae_le
  have heq : (fun N : ℕ ↦ ∫ x in A, F N x ∂m) =
      fun N : ℕ ↦ (∫ x in A, (F N x - H x) ∂m) + ∫ x in A, H x ∂m := by
    ext N
    rw [integral_sub (hF N) hH, sub_add_cancel]
  rw [heq]
  simpa using hdiff_zero.add_const (∫ x in A, H x ∂m)

/-- **Unit-integral normalization of the wandering-rate renewal limit**: if the normalized
transfer-operator sum $w_N(A)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n}$ converges in
$L^\infty(m|_A)$ to an integrable observable $H$ on a measurable set $A$ with $0 < m(A) < \infty$,
then $\int_A H\,\mathrm{d}m = 1$. -/
theorem integral_eq_one_of_tendsto_wanderingRate_lInfty {τ : X → X} {m : Measure X}
    [SigmaFinite m] (hmp : MeasurePreserving τ m m) {A : Set X} (hA : MeasurableSet A)
    (hmA₀ : m A ≠ 0) (hmA : m A ≠ ⊤) {H : X → ℝ} (hH : IntegrableOn H A m)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0)) :
    ∫ x in A, H x ∂m = 1 := by
  let S : ℕ → X → ℝ := fun N x ↦
    ∑ n ∈ Finset.range N,
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x
  let F : ℕ → X → ℝ := fun N x ↦ (wanderingRate τ m A N)⁻¹ * S N x
  have hS_int : ∀ N, IntegrableOn (S N) A m := fun N ↦
    integrableOn_finset_range_sum _ N fun n _ ↦ by
      simpa using integrableOn_transfer_firstReturnLayer_inter hmp hA MeasurableSet.univ hmA n
  have hF_int : ∀ N, IntegrableOn (F N) A m := fun N ↦ (hS_int N).const_mul _
  have htend_H : Tendsto (fun N : ℕ ↦ ∫ x in A, F N x ∂m) atTop (𝓝 (∫ x in A, H x ∂m)) :=
    tendsto_setIntegral_of_tendsto_eLpNorm_top hmA hF_int hH hC1
  have hP := isTransferOperator_transferOperator_of_sigmaFinite hmp
  have htend_one : Tendsto (fun N : ℕ ↦ ∫ x in A, F N x ∂m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hw_pos : 0 < wanderingRate τ m A N := wanderingRate_pos_of_one_le hmA₀ hmA hN
    dsimp only [F, S]
    rw [integral_const_mul, ← wanderingRate_eq_setIntegral_sum_transferOperator hmp hP hA hmA N,
      inv_mul_cancel₀ hw_pos.ne']
  exact tendsto_nhds_unique htend_H htend_one

/-- **Unit-integral normalization of the separated wandering-rate renewal limit**: under a
conservative measure-preserving map $\tau$, dynamical separation $X = A_- \sqcup A \sqcup A_+$,
and $w_N(A, A_-) \to \infty$, if $w_N(A, A_-)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n
\mathbf{1}_{A_n \cap A_-}$ converges in $L^\infty(m|_A)$ to an integrable observable $H_-$, then
$\int_A H_-\,\mathrm{d}m = 1$. -/
theorem integral_eq_one_of_tendsto_separatedWanderingRate_lInfty {τ : X → X} {m : Measure X}
    [SigmaFinite m] (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m)
    {A A_minus A_plus : Set X} (hA : MeasurableSet A) (hAm : MeasurableSet A_minus)
    (hmA : m A ≠ ⊤) (hpart : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus)
    (hw_top : Tendsto (separatedWanderingRate τ m A A_minus) atTop atTop)
    {H_minus : X → ℝ} (hHm : IntegrableOn H_minus A m)
    (hC3 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A A_minus N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x) -
        H_minus x) ∞ (m.restrict A)) atTop (𝓝 0)) :
    ∫ x in A, H_minus x ∂m = 1 := by
  let S : ℕ → X → ℝ := fun N x ↦
    ∑ n ∈ Finset.range N,
      (transferOperator τ m)^[n] ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x
  let F : ℕ → X → ℝ := fun N x ↦ (separatedWanderingRate τ m A A_minus N)⁻¹ * S N x
  have hF_int : ∀ N, IntegrableOn (F N) A m := fun N ↦
    (integrableOn_finset_range_sum _ N fun n _ ↦
      integrableOn_transfer_firstReturnLayer_inter hmp hA hAm hmA n).const_mul _
  have htend_Hm : Tendsto (fun N : ℕ ↦ ∫ x in A, F N x ∂m) atTop (𝓝 (∫ x in A, H_minus x ∂m)) :=
    tendsto_setIntegral_of_tendsto_eLpNorm_top hmA hF_int hHm hC3
  have hP := isTransferOperator_transferOperator_of_sigmaFinite hmp
  have h0_empty : firstReturnLayer τ A 0 ∩ A_minus = ∅ := by
    rw [firstReturnLayer_zero]
    exact (dynamicallySeparates_iff.mp hsep).1.symm.inter_eq
  have hsum_eq : ∀ {N : ℕ}, 1 ≤ N → ∫ x in A, S N x ∂m =
      separatedWanderingRate τ m A A_minus N - m.real (A ∩ τ ⁻¹' A_minus) := by
    intro N hN
    dsimp only [S]
    rw [setIntegral_finset_range_sum_eq _ N fun n _ ↦
      integrableOn_transfer_firstReturnLayer_inter hmp hA hAm hmA n]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hM1 : 1 + M = M + 1 := Nat.add_comm 1 M
    rw [hM1, Finset.sum_range_succ']
    have hzero_int : ∫ x in A,
        (transferOperator τ m)^[0]
          ((firstReturnLayer τ A 0 ∩ A_minus).indicator (1 : X → ℝ)) x ∂m = 0 := by
      rw [h0_empty]
      simp
    rw [hzero_int, add_zero]
    have hsep_eq := separatedWanderingRate_eq_add_sum_setIntegral hmp hcons hP hA hAm hmA hpart
      hsep (show 1 ≤ M + 1 by omega)
    have hIco : ∑ n ∈ Finset.Ico 1 (M + 1), ∫ x in A,
        (transferOperator τ m)^[n]
          ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x ∂m =
        ∑ k ∈ Finset.range M, ∫ x in A,
          (transferOperator τ m)^[k + 1]
            ((firstReturnLayer τ A (k + 1) ∩ A_minus).indicator (1 : X → ℝ)) x ∂m := by
      simpa [add_comm] using (Finset.sum_Ico_eq_sum_range (fun n ↦ ∫ x in A,
        (transferOperator τ m)^[n]
          ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x ∂m) 1 (M + 1))
    linarith [hsep_eq, hIco]
  have htend_one : Tendsto (fun N : ℕ ↦ ∫ x in A, F N x ∂m) atTop (𝓝 1) := by
    have hrem : Tendsto
        (fun N : ℕ ↦ 1 - (separatedWanderingRate τ m A A_minus N)⁻¹ * m.real (A ∩ τ ⁻¹' A_minus))
        atTop (𝓝 (1 - 0 * m.real (A ∩ τ ⁻¹' A_minus))) :=
      tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hw_top).mul_const _)
    rw [zero_mul, sub_zero] at hrem
    refine hrem.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop 0] with N hN hw_pos
    dsimp only [F]
    rw [integral_const_mul, hsum_eq hN, mul_sub, inv_mul_cancel₀ hw_pos.ne']
  exact tendsto_nhds_unique htend_Hm htend_one

/-- **Supremum lower bound under unit integral**: if $A$ is measurable with $m(A) \le 1$ and an
integrable observable $H$ satisfies $\int_A H\,\mathrm{d}m = 1$, then $H$ cannot satisfy $H(x) < 1$
for every $x \in A$. -/
theorem exists_ge_one_of_integral_eq_one_of_measure_le_one {m : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hmA : m A ≤ 1) {H : X → ℝ} (hH : IntegrableOn H A m)
    (hint : ∫ x in A, H x ∂m = 1) :
    ¬ (∀ x ∈ A, H x < 1) := by
  intro hlt
  have hmA_lt : m A < ⊤ := lt_of_le_of_lt hmA ENNReal.one_lt_top
  have hmA_real : m.real A ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmA)
  have h1_int : IntegrableOn (fun _ : X ↦ (1 : ℝ)) A m := integrableOn_const hmA_lt.ne
  have hnonneg : ∀ᵐ x ∂m.restrict A, 0 ≤ (1 : ℝ) - H x := by
    filter_upwards [ae_restrict_mem hA] with x hx
    linarith [hlt x hx]
  have hint_sub : ∫ x in A, ((1 : ℝ) - H x) ∂m = m.real A - 1 := by
    rw [integral_sub h1_int hH, setIntegral_const, smul_eq_mul, mul_one, hint]
  have hint_nonneg : 0 ≤ ∫ x in A, ((1 : ℝ) - H x) ∂m := integral_nonneg_of_ae hnonneg
  have hint_zero : ∫ x in A, ((1 : ℝ) - H x) ∂m = 0 := by linarith
  have hae_zero : (fun x ↦ (1 : ℝ) - H x) =ᵐ[m.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (h1_int.sub hH)).mp hint_zero
  have hmA_zero : m A = 0 := by
    have hae_false : ∀ᵐ x ∂m.restrict A, False := by
      filter_upwards [ae_restrict_mem hA, hae_zero] with x hx hx0
      change 1 - H x = 0 at hx0
      linarith [hlt x hx]
    simpa [ae_iff] using hae_false
  rw [setIntegral_measure_zero H hmA_zero] at hint
  norm_num at hint

end RenewalIntegral

/-! ### 2. Null-Set Base Case and Hypothesis-Sharpness Counterexamples -/

section BaseCaseAndSharpness

private lemma congr_measure_tendstoStronglyInDistribution {X : Type*} [MeasurableSpace X]
    {m : Measure X} {L : ℕ → X → ℝ} {μ₁ μ₂ : Measure ℝ}
    [inst₁ : IsProbabilityMeasure μ₁] [inst₂ : IsProbabilityMeasure μ₂]
    (h : @TendstoStronglyInDistribution X _ m L μ₁ inst₁) (heq : μ₁ = μ₂) :
    @TendstoStronglyInDistribution X _ m L μ₂ inst₂ := by
  subst heq
  exact Subsingleton.elim inst₁ inst₂ ▸ h

private lemma tendstoStronglyInDistribution_of_tendsto_ae_const {X : Type*} [MeasurableSpace X]
    {m : Measure X} {L : ℕ → X → ℝ} {c : ℝ} (hL : ∀ N, AEMeasurable (L N) m)
    (hae : ∀ᵐ x ∂m, Tendsto (fun N : ℕ ↦ L N x) atTop (𝓝 c)) :
    TendstoStronglyInDistribution m L (Measure.dirac c) := by
  rw [tendstoStronglyInDistribution_iff]
  refine ⟨hL, fun m₁ _ hm₁ ↦ ?_⟩
  have hae₁ : ∀ᵐ x ∂m₁, Tendsto (fun N : ℕ ↦ L N x) atTop (𝓝 ((fun _ : X ↦ c) x)) := hm₁ hae
  have hd : TendstoInDistribution L atTop (fun _ : X ↦ c) (fun _ ↦ m₁) m₁ :=
    tendstoInDistribution_of_ae_tendsto (fun N ↦ (hL N).mono_ac hm₁) aemeasurable_const hae₁
  have hlim : (⟨m₁.map (fun _ : X ↦ c), inferInstance⟩ : ProbabilityMeasure ℝ) =
      (Measure.dirac c).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [Measure.map_const]
  have ht := hd.tendsto
  rw [hlim] at ht
  exact ht.congr fun _ ↦ rfl

private lemma not_tendsto_dirac_and_generalizedArcsineMeasure {μs : ℕ → ProbabilityMeasure ℝ}
    {c α b : ℝ} (hc : c ≤ 1 / 2) (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (ht_dirac : Tendsto μs atTop (𝓝 (Measure.dirac c).toProbabilityMeasure))
    (ht_arc : Tendsto μs atTop (𝓝 (@Measure.toProbabilityMeasure ℝ _
      (ProbabilityTheory.generalizedArcsineMeasure α b)
      (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb)))) :
    False := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.generalizedArcsineMeasure α b) :=
    ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
  have hfront : frontier (Set.Iic (3 / 4 : ℝ)) = {(3 / 4 : ℝ)} := by
    rw [frontier, closure_Iic, interior_Iic]
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun hx ↦ ⟨by linarith, by linarith⟩⟩
  have hbd_dirac : (Measure.dirac c : Measure ℝ) (frontier (Set.Iic (3 / 4 : ℝ))) = 0 := by
    rw [hfront]
    simp [show c ≠ (3 / 4 : ℝ) by linarith]
  have hbd_arc : (ProbabilityTheory.generalizedArcsineMeasure α b)
      (frontier (Set.Iic (3 / 4 : ℝ))) = 0 := by
    rw [hfront, measure_singleton]
  have hm1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht_dirac hbd_dirac
  have hm2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht_arc hbd_arc
  have heq := tendsto_nhds_unique hm2 hm1
  have hdirac_val : (Measure.dirac c : Measure ℝ) (Set.Iic (3 / 4 : ℝ)) = 1 := by
    simp [show c ≤ (3 / 4 : ℝ) by linarith]
  simp only [Measure.coe_toProbabilityMeasure] at heq
  rw [hdirac_val] at heq
  have hcdf_one : ProbabilityTheory.cdf (ProbabilityTheory.generalizedArcsineMeasure α b)
      (3 / 4 : ℝ) = 1 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, heq, ENNReal.toReal_one]
  have hcdf_eq := ProbabilityTheory.cdf_generalizedArcsineMeasure_of_mem_Ioo hα0 hα1 hb
    (show (3 / 4 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  have hlt : ProbabilityTheory.cdf (ProbabilityTheory.generalizedArcsineMeasure α b)
      (3 / 4 : ℝ) < 1 := by
    rw [hcdf_eq]
    have hpa_pos : 0 < Real.pi * α := mul_pos Real.pi_pos hα0
    have harctan := Real.arctan_lt_pi_div_two
      ((b * ((3 / 4 : ℝ) / (1 - 3 / 4)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α))
    have hnum_lt : Real.arctan
        ((b * ((3 / 4 : ℝ) / (1 - 3 / 4)) ^ α + Real.cos (Real.pi * α)) /
          Real.sin (Real.pi * α)) -
        (Real.pi / 2 - Real.pi * α) < Real.pi * α := by linarith
    calc (Real.pi * α)⁻¹ * (Real.arctan
          ((b * ((3 / 4 : ℝ) / (1 - 3 / 4)) ^ α + Real.cos (Real.pi * α)) /
            Real.sin (Real.pi * α)) -
          (Real.pi / 2 - Real.pi * α))
        < (Real.pi * α)⁻¹ * (Real.pi * α) :=
          mul_lt_mul_of_pos_left hnum_lt (inv_pos.mpr hpa_pos)
      _ = 1 := inv_mul_cancel₀ hpa_pos.ne'
  linarith

/-- **Unconditional Darling–Kac null-set base case**: for any quasi-measure-preserving dynamical
system $(X, m, \tau)$, arbitrary scaling sequence $a : \mathbb{N} \to \mathbb{R}$, and $m$-null
set $E \subseteq X$, the normalized occupation sum $a_N^{-1} \sum_{n=0}^{N-1} \mathbf{1}_E \circ
\tau^n$ converges strongly in distribution to the Darling–Kac law
$(z \mapsto \sqrt{\pi/2}\,m(E)\,|z|)_* \mathcal{N}(0, 1) = \delta_0$. -/
theorem tendstoStronglyInDistribution_darlingKac_of_measure_zero {X : Type*} [MeasurableSpace X]
    {m : Measure X} {τ : X → X} (hτ : QuasiMeasurePreserving τ m m) (a : ℕ → ℝ) {E : Set X}
    (hmE : m E = 0) :
    TendstoStronglyInDistribution m
      (fun N x ↦ (a N)⁻¹ * ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x))
      ((ProbabilityTheory.gaussianReal 0 1).map
        (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|)) := by
  have hmE_real : m.real E = 0 := by simp [measureReal_def, hmE]
  have hmap_dirac : (ProbabilityTheory.gaussianReal 0 1).map
      (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|) = Measure.dirac 0 := by
    simp [hmE_real, Measure.map_const]
  have hzero : TendstoStronglyInDistribution m
      (fun N x ↦ (a N)⁻¹ * ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x))
      (Measure.dirac 0) := by
    refine (tendstoStronglyInDistribution_const m 0).congr_ae fun N ↦ ?_
    have hpre : ∀ n : ℕ, m (τ^[n] ⁻¹' E) = 0 := fun n ↦ (hτ.iterate n).preimage_null hmE
    have hunion : m (⋃ n ∈ Finset.range N, τ^[n] ⁻¹' E) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun n _ ↦ hpre n
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hunion
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hx_mem
    refine hx ?_
    have hall : ∀ n ∈ Finset.range N, τ^[n] x ∉ E := by
      simpa [Set.mem_iUnion] using hx_mem
    have hsum : ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (hall n hn) _
    simp [hsum]
  exact congr_measure_tendstoStronglyInDistribution hzero hmap_dirac.symm

/-- **Sharpness of $0 < \alpha$ at the boundary $\alpha = 0$**: for any probability measure $m_1$
and sequence of observables $L_N : X \to \mathbb{R}$, the pushforward laws $(L_N)_* m_1$ cannot
converge weakly in `FiniteMeasure ℝ` to `generalizedArcsineMeasure 0 b`, because every pushforward
has mass $1$ whereas `generalizedArcsineMeasure 0 b = 0` has mass $0$. -/
theorem not_tendstoStronglyInDistribution_generalizedArcsine_alpha_zero {X : Type*}
    [MeasurableSpace X] (m₁ : Measure X) [IsProbabilityMeasure m₁] (L : ℕ → X → ℝ) (b : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure.toFiniteMeasure) atTop
      (𝓝 (⟨ProbabilityTheory.generalizedArcsineMeasure 0 b, inferInstance⟩ : FiniteMeasure ℝ)) := by
  intro ht
  let ν₀ : FiniteMeasure ℝ := ⟨ProbabilityTheory.generalizedArcsineMeasure 0 b, inferInstance⟩
  have hmass : Tendsto
      (fun N : ℕ ↦ ((m₁.map (L N)).toProbabilityMeasure.toFiniteMeasure).mass) atTop
      (𝓝 ν₀.mass) :=
    (FiniteMeasure.continuous_mass.tendsto ν₀).comp ht
  have h1 : ∀ N : ℕ, ((m₁.map (L N)).toProbabilityMeasure.toFiniteMeasure).mass = 1 :=
    fun _ ↦ ProbabilityMeasure.mass_toFiniteMeasure _
  have hlim1 : Tendsto
      (fun N : ℕ ↦ ((m₁.map (L N)).toProbabilityMeasure.toFiniteMeasure).mass) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun N ↦ (h1 N).symm
  have heq : ν₀.mass = 1 := tendsto_nhds_unique hmass hlim1
  have hz : ν₀ = 0 :=
    Subtype.ext (ProbabilityTheory.generalizedArcsineMeasure_of_alpha_nonpos le_rfl b)
  rw [hz] at heq
  simp [FiniteMeasure.mass] at heq

private lemma bool_not_even_sum (k : ℕ) (x : Bool) :
    ∑ n ∈ Finset.range (2 * k),
        ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x) = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    cases Bool.not^[2 * k] x <;> simp

private lemma bool_not_occupation_abs_sub_le {N : ℕ} (hN : 1 ≤ N) (x : Bool) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x) - 1 / 2| ≤
      (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let k := N / 2
  have hdiv : 2 * k + N % 2 = N := Nat.div_add_mod N 2
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · have hNeq : N = 2 * k := by omega
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ n ∈ Finset.range N,
        ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x) = (k : ℝ) := by
      rw [hNeq, bool_not_even_sum]
    have hNcast : (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hNeq
    have hdiff : (N : ℝ)⁻¹ * (k : ℝ) - 1 / 2 = 0 := by
      rw [hNcast, mul_inv, mul_assoc, inv_mul_cancel₀ hk_ne]
      norm_num
    rw [hsum, hdiff, abs_zero]
    exact inv_nonneg.mpr hN_pos.le
  · have hNeq : N = 2 * k + 1 := by omega
    let r : ℝ := ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[2 * k] x)
    have hr : |r - 1 / 2| ≤ 1 := by
      dsimp only [r]
      cases Bool.not^[2 * k] x <;> norm_num
    have hsum : ∑ n ∈ Finset.range N,
        ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x) = (k : ℝ) + r := by
      rw [hNeq, Finset.sum_range_succ, bool_not_even_sum]
    have hNcast : (N : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hNeq
    have halg : (N : ℝ)⁻¹ * ((k : ℝ) + r) - 1 / 2 = (N : ℝ)⁻¹ * (r - 1 / 2) := by
      calc (N : ℝ)⁻¹ * ((k : ℝ) + r) - 1 / 2
          = (N : ℝ)⁻¹ * (((k : ℝ) + r) - (N : ℝ) / 2) := by
            rw [mul_sub, mul_div_assoc', inv_mul_cancel₀ hN_ne, one_div]
        _ = (N : ℝ)⁻¹ * (r - 1 / 2) := by rw [hNcast]; ring
    rw [hsum, halg, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hN_pos.le) hr

/-- On the conservative ergodic probability space $(\mathrm{Bool}, \text{`uniformBoolMeasure`},
\mathrm{Bool}.\mathrm{not})$, the normalized occupation time of $\{\mathrm{true}\}$ converges
strongly in distribution to the point mass $\delta_{1/2}$. -/
theorem tendstoStronglyInDistribution_not_uniformBoolMeasure_singleton_true :
    TendstoStronglyInDistribution uniformBoolMeasure
      (fun N x ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x))
      (Measure.dirac (1 / 2 : ℝ)) := by
  refine tendstoStronglyInDistribution_of_tendsto_ae_const
    (fun N ↦ ((Finset.measurable_sum _ fun n _ ↦
      (measurable_const.indicator (MeasurableSet.singleton true)).comp
        (measurePreserving_not_uniformBoolMeasure.measurable.iterate n)).const_mul _).aemeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      (∑ n ∈ Finset.range N, ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x)) -
      1 / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa [Real.norm_eq_abs] using bool_not_occupation_abs_sub_le hN x
  simpa using hzero.add_const (1 / 2 : ℝ)

/-- **Sharpness of $m(X) = \infty$**: on the conservative ergodic finite-measure dynamical system
$(\mathrm{Bool}, \text{`uniformBoolMeasure`}, \mathrm{Bool}.\mathrm{not})$, the occupation-time
ratio of $\{\mathrm{true}\}$ does not converge strongly in distribution to any generalized arcsine
law $\Lambda_{\alpha, b}$ ($0 < \alpha < 1$, $b > 0$). -/
theorem not_tendstoStronglyInDistribution_generalizedArcsine_of_finiteMeasure
    {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ¬ @TendstoStronglyInDistribution Bool _ uniformBoolMeasure
      (fun N x ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ({true} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[n] x))
      (ProbabilityTheory.generalizedArcsineMeasure α b)
      (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb) := by
  intro h
  have ht_dirac := (tendstoStronglyInDistribution_iff.mp
    tendstoStronglyInDistribution_not_uniformBoolMeasure_singleton_true).2
    uniformBoolMeasure Measure.AbsolutelyContinuous.rfl
  have ht_arc := (@tendstoStronglyInDistribution_iff Bool _ uniformBoolMeasure _
    (ProbabilityTheory.generalizedArcsineMeasure α b)
    (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb)).mp h |>.2
    uniformBoolMeasure Measure.AbsolutelyContinuous.rfl
  exact not_tendsto_dirac_and_generalizedArcsineMeasure le_rfl hα0 hα1 hb ht_dirac ht_arc

/-- **Sharpness of conservativity and ergodicity on infinite measure spaces**: on the infinite
$\sigma$-finite measure-preserving system $(\mathbb{Z}, \mathrm{count}, \cdot + 1)$ dynamically
separated by $\{0\}$ into $\{x < 0\}$ and $\{x > 0\}$, the occupation-time fraction of $\{x < 0\}$
does not converge strongly in distribution to any generalized arcsine law $\Lambda_{\alpha, b}$
($0 < \alpha < 1$, $b > 0$). -/
theorem not_tendstoStronglyInDistribution_generalizedArcsine_add_one_count
    {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ¬ @TendstoStronglyInDistribution ℤ _ (Measure.count : Measure ℤ)
      (fun N x ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, {y : ℤ | y < 0}.indicator (1 : ℤ → ℝ) ((· + 1 : ℤ → ℤ)^[n] x))
      (ProbabilityTheory.generalizedArcsineMeasure α b)
      (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb) := by
  intro h
  let m₁ : Measure ℤ := Measure.dirac (0 : ℤ)
  have hm₁_ac : m₁ ≪ (Measure.count : Measure ℤ) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    by_cases h0 : (0 : ℤ) ∈ s
    · have hle : (1 : ℝ≥0∞) ≤ (Measure.count : Measure ℤ) s := by
        rw [← Measure.count_singleton (0 : ℤ)]
        exact measure_mono (Set.singleton_subset_iff.mpr h0)
      rw [hs] at hle
      exact False.elim (by norm_num at hle)
    · simp [m₁, h0]
  have ht_arc := (@tendstoStronglyInDistribution_iff ℤ _ (Measure.count : Measure ℤ) _
    (ProbabilityTheory.generalizedArcsineMeasure α b)
    (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb)).mp h |>.2
    m₁ hm₁_ac
  have hiter0 : ∀ (n : ℕ) (x : ℤ), ((· + 1 : ℤ → ℤ)^[n]) x = x + (n : ℤ) := by
    intro n x
    induction n generalizing x with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply, ih]; omega
  have hL_meas : ∀ N : ℕ, Measurable (fun x : ℤ ↦ (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, {y : ℤ | y < 0}.indicator (1 : ℤ → ℝ) ((· + 1 : ℤ → ℤ)^[n] x)) :=
    fun _ ↦ measurable_of_countable _
  have ht_dirac : Tendsto (fun N : ℕ ↦
      (m₁.map (fun x : ℤ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N,
          {y : ℤ | y < 0}.indicator (1 : ℤ → ℝ) ((· + 1 : ℤ → ℤ)^[n] x))).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, m₁]
    rw [Measure.map_dirac' (hL_meas N) 0]
    have hsum0 : ∑ n ∈ Finset.range N,
        {y : ℤ | y < 0}.indicator (1 : ℤ → ℝ) ((· + 1 : ℤ → ℤ)^[n] 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem ?_ _
      simp only [hiter0, zero_add, Set.mem_ofPred_eq, not_lt]
      exact Int.natCast_nonneg n
    rw [hsum0, mul_zero]
  exact not_tendsto_dirac_and_generalizedArcsineMeasure (by norm_num) hα0 hα1 hb ht_dirac ht_arc

end BaseCaseAndSharpness

/-! ### 3. Thaler–Zweimüller Generalized Arcsine Law and Right-Ray Corollary -/

section GeneralizedArcsineLaw

/-- **Thaler–Zweimüller Generalized Arcsine Law** (Maximilian Thaler and Roland Zweimüller,
"Distributional limit theorems in infinite ergodic theory", *Probability Theory and Related Fields*
135(1):15–52, 2006, Theorem 3.2).

Let $(X, \mathcal{B}, m)$ be an infinite $\sigma$-finite measure space ($m(X) = \infty$) and let
$\tau : X \to X$ be a conservative ergodic measure-preserving transformation. Suppose
$X = A_- \cup A \cup A_+$ is a measurable partition with $0 < m(A) < \infty$ and
$m(A_-) = m(A_+) = \infty$ such that $A$ dynamically separates $A_-$ and $A_+$. Suppose there exist
uniformly sweeping observables $H, H_- : X \to \mathbb{R}$ on $A$, an exponent $\alpha \in (0, 1)$,
a measurable slowly varying function $\psi : \mathbb{R} \to \mathbb{R}$, and an asymmetry weight
$\beta \in (0, 1)$ such that:
1. $w_N(A)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n} \to H$ in $L^\infty(m|_A)$;
2. $w_N(A) / (N^{1-\alpha} \psi(N)) \to 1$ as $N \to \infty$;
3. $w_N(A, A_-)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n \cap A_-} \to H_-$ in
   $L^\infty(m|_A)$;
4. $w_N(A, A_-) / w_N(A) \to \beta$ as $N \to \infty$.

Then for every measurable set $B \subseteq X$ with $m(B \triangle A_-) < \infty$, the occupation
fraction $N^{-1} \sum_{n=0}^{N-1} \mathbf{1}_B \circ \tau^n$ converges strongly in distribution
with respect to $m$ to Lamperti's generalized arcsine measure
`ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)`. -/
@[megatheorem_corollary]
theorem thaler_zweimueller_arcsine
    {X : Type u} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    (hm_inf : m Set.univ = ⊤)
    {τ : X → X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (herg : Ergodic τ m)
    {A A_minus A_plus : Set X} (hA : MeasurableSet A) (hAm : MeasurableSet A_minus)
    (hAp : MeasurableSet A_plus)
    (hmA_pos : 0 < m A) (hmA_lt : m A < ⊤)
    (hmAm : m A_minus = ⊤) (hmAp : m A_plus = ⊤)
    (hpart : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus)
    {H H_minus : X → ℝ} (hH_sweep : IsUniformlySweeping τ m A H)
    (hHm_sweep : IsUniformlySweeping τ m A H_minus)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ψ : ℝ → ℝ} (hψ_sv : Asymptotics.IsSlowlyVarying ψ) (hψ_meas : Measurable ψ)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 - α) * ψ N)) atTop (𝓝 1))
    (hC3 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A A_minus N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x) -
        H_minus x) ∞ (m.restrict A)) atTop (𝓝 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC4 : Tendsto (fun N : ℕ ↦ separatedWanderingRate τ m A A_minus N / wanderingRate τ m A N)
      atTop (𝓝 β))
    {B : Set X} (hB : MeasurableSet B) (hB_diff : m (symmDiff B A_minus) < ⊤) :
    @TendstoStronglyInDistribution X _ m
      (fun N x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (τ^[n] x))
      (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β))
      (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1
        (div_pos (sub_pos.mpr hβ1) hβ0)) := by
  have hw_top : Tendsto (wanderingRate τ m A) atTop atTop :=
    PaperLib.MeasureTheory.wanderingRate_tendsto_atTop hα1 hψ_sv hψ_meas hC2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let rays : Fin 2 → Set X := ![A_minus, A_plus]
  let H_ray : Fin 2 → X → ℝ := ![H_minus, fun x ↦ (1 - β)⁻¹ * (H x - β * H_minus x)]
  let β_vec : Fin 2 → ℝ := ![β, 1 - β]
  let B_vec : Fin 2 → Set X := ![B, A_plus]
  have hrays : ∀ j : Fin 2, MeasurableSet (rays j) := fun j ↦ by
    fin_cases j
    · exact hAm
    · exact hAp
  have hm_rays : ∀ j : Fin 2, m (rays j) = ⊤ := fun j ↦ by
    fin_cases j
    · exact hmAm
    · exact hmAp
  have hpart' : A ∪ ⋃ j : Fin 2, rays j = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, rays, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_univ, iff_true]
    have hx : x ∈ A_minus ∪ A ∪ A_plus := hpart.symm ▸ Set.mem_univ x
    rcases hx with (hm | hA') | hp
    · exact Or.inr (Or.inl hm)
    · exact Or.inl hA'
    · exact Or.inr (Or.inr hp)
  have hsep' := PaperLib.MeasureTheory.dynamicallySeparatesRays_fin2_of_dynamicallySeparates hsep
  have hH_meas : Measurable H := (isUniformlySweeping_iff.mp hH_sweep).1
  have hHm_meas : Measurable H_minus := (isUniformlySweeping_iff.mp hHm_sweep).1
  have hH_ray_meas : ∀ j : Fin 2, Measurable (H_ray j) := fun j ↦ by
    fin_cases j
    · exact hHm_meas
    · exact (hH_meas.sub (hHm_meas.const_mul β)).const_mul (1 - β)⁻¹
  have hC3_all : ∀ j : Fin 2, Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A (rays j) N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ rays j).indicator (1 : X → ℝ)) x) -
        H_ray j x) ∞ (m.restrict A)) atTop (𝓝 0) := fun j ↦ by
    fin_cases j
    · exact hC3
    · exact PaperLib.MeasureTheory.tendsto_eLpNorm_top_right_of_hC1_hC3 hmp hA hAm hAp hmA_lt.ne
        hpart hsep hw_top hC1 hC3 hβ0 hβ1 hC4
  have hβ_pos : ∀ j : Fin 2, 0 < β_vec j := fun j ↦ by
    fin_cases j
    · exact hβ0
    · exact h1β
  have hβ_sum : ∑ j : Fin 2, β_vec j = 1 := by
    simp [Fin.sum_univ_two, β_vec]
  have hC4_all : ∀ j : Fin 2, Tendsto (fun N : ℕ ↦
      separatedWanderingRate τ m A (rays j) N / wanderingRate τ m A N) atTop (𝓝 (β_vec j)) := by
    intro j
    fin_cases j
    · exact hC4
    · have hlim : Tendsto
          (fun N : ℕ ↦ 1 - m.real (A ∩ τ ⁻¹' A) * (wanderingRate τ m A N)⁻¹ -
            separatedWanderingRate τ m A A_minus N / wanderingRate τ m A N)
          atTop (𝓝 (1 - 0 - β)) :=
        (tendsto_const_nhds.sub
          (by simpa using (tendsto_inv_atTop_zero.comp hw_top).const_mul _)).sub hC4
      rw [sub_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop (0 : ℝ)] with N hN hwpos
      have hdec := PaperLib.MeasureTheory.wanderingRate_eq_self_add_separated_two
        hmp hA hAp hmA_lt.ne hpart hsep hN
      have hr1 : rays ⟨1, by decide⟩ = A_plus := rfl
      rw [hr1]
      field_simp [hwpos.ne']
      linarith
  have hB_all : ∀ j : Fin 2, MeasurableSet (B_vec j) := fun j ↦ by
    fin_cases j
    · exact hB
    · exact hAp
  have hB_diff_all : ∀ j : Fin 2, m (symmDiff (B_vec j) (rays j)) < ⊤ := fun j ↦ by
    fin_cases j
    · exact hB_diff
    · simp [B_vec, rays]
  obtain ⟨ν, hν, hlim⟩ := PaperLib.MeasureTheory.sera_yano_multiray_joint_limit hm_inf hmp hcons
    herg (by norm_num : 0 < (2 : ℕ)) hA hrays hmA_pos hmA_lt hm_rays hpart' hsep' hH_sweep
    hH_ray_meas hC1 hα0 hα1 hψ_sv hψ_meas hC2 hC3_all hβ_pos hβ_sum hC4_all hB_all hB_diff_all
    MeasurableSet.empty (by simp)
  have hproj_cont : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) :=
    (continuous_apply (0 : Fin 2)).comp continuous_fst
  have hscale_meas : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1, m.real (∅ : Set X) * p.2)) :=
    measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hmap_eq : (ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1, m.real (∅ : Set X) * p.2))).map
      (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) =
      ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β) := by
    rw [Measure.map_map hproj_cont.measurable hscale_meas]
    exact hν.map_fst_zero_eq_generalizedArcsineMeasure hα0 hα1 hβ0 hβ1
  let inst_arc : IsProbabilityMeasure
      (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)) :=
    ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1
      (div_pos (sub_pos.mpr hβ1) hβ0)
  exact @PaperLib.MeasureTheory.TendstoStronglyInDistributionIn.continuous_comp_real
    _ _ _ _ _ _ _ _ _ hlim (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) hproj_cont
    (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)) inst_arc hmap_eq

/-- **Complementary Thaler–Zweimüller Generalized Arcsine Law**: under the exact hypotheses of
`MeasureTheory.thaler_zweimueller_arcsine` (requiring one-sided renewal convergence only for
$A_-$), every measurable set $B$ with $m(B \triangle A_+) < \infty$ has occupation fraction
$N^{-1} \sum_{n=0}^{N-1} \mathbf{1}_B \circ \tau^n$ converging strongly in distribution with
respect to $m$ to `ProbabilityTheory.generalizedArcsineMeasure α (β / (1 - β))`. -/
@[megatheorem_corollary]
theorem thaler_zweimueller_arcsine_right
    {X : Type u} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    (hm_inf : m Set.univ = ⊤)
    {τ : X → X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (herg : Ergodic τ m)
    {A A_minus A_plus : Set X} (hA : MeasurableSet A) (hAm : MeasurableSet A_minus)
    (hAp : MeasurableSet A_plus)
    (hmA_pos : 0 < m A) (hmA_lt : m A < ⊤)
    (hmAm : m A_minus = ⊤) (hmAp : m A_plus = ⊤)
    (hpart : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus)
    {H H_minus : X → ℝ} (hH_sweep : IsUniformlySweeping τ m A H)
    (hHm_sweep : IsUniformlySweeping τ m A H_minus)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ψ : ℝ → ℝ} (hψ_sv : Asymptotics.IsSlowlyVarying ψ) (hψ_meas : Measurable ψ)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 - α) * ψ N)) atTop (𝓝 1))
    (hC3 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A A_minus N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ A_minus).indicator (1 : X → ℝ)) x) -
        H_minus x) ∞ (m.restrict A)) atTop (𝓝 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC4 : Tendsto (fun N : ℕ ↦ separatedWanderingRate τ m A A_minus N / wanderingRate τ m A N)
      atTop (𝓝 β))
    {B : Set X} (hB : MeasurableSet B) (hB_diff : m (symmDiff B A_plus) < ⊤) :
    @TendstoStronglyInDistribution X _ m
      (fun N x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (τ^[n] x))
      (ProbabilityTheory.generalizedArcsineMeasure α (β / (1 - β)))
      (ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1
        (div_pos hβ0 (sub_pos.mpr hβ1))) := by
  have hBc_diff : m (symmDiff Bᶜ A_minus) < ⊤ := by
    have hsub : symmDiff Bᶜ A_minus ⊆ symmDiff B A_plus ∪ A := by
      intro x hx
      rcases hx with ⟨hxBc, hxAm⟩ | ⟨hxAm, hxBc⟩
      · have hx_univ : x ∈ A_minus ∪ A ∪ A_plus := hpart.symm ▸ Set.mem_univ x
        rcases hx_univ with (hxAm' | hxA) | hxAp
        · exact False.elim (hxAm hxAm')
        · exact Or.inr hxA
        · exact Or.inl (Or.inr ⟨hxAp, hxBc⟩)
      · have hxB : x ∈ B := not_not.mp hxBc
        have hxAp : x ∉ A_plus :=
          Set.disjoint_left.mp (dynamicallySeparates_iff.mp hsep).2.2.1 hxAm
        exact Or.inl (Or.inl ⟨hxB, hxAp⟩)
    exact lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hB_diff, hmA_lt⟩)
  let inst_left : IsProbabilityMeasure
      (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)) :=
    ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1
      (div_pos (sub_pos.mpr hβ1) hβ0)
  let inst_right : IsProbabilityMeasure
      (ProbabilityTheory.generalizedArcsineMeasure α (β / (1 - β))) :=
    ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1
      (div_pos hβ0 (sub_pos.mpr hβ1))
  have h_compl : @TendstoStronglyInDistribution X _ m
      (fun N x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, Bᶜ.indicator (1 : X → ℝ) (τ^[n] x))
      (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)) inst_left :=
    thaler_zweimueller_arcsine hm_inf hmp hcons herg hA hAm hAp hmA_pos hmA_lt hmAm hmAp hpart
      hsep hH_sweep hHm_sweep hC1 hα0 hα1 hψ_sv hψ_meas hC2 hC3 hβ0 hβ1 hC4 hB.compl hBc_diff
  have h_refl := @TendstoStronglyInDistribution.continuous_comp X _ m _
    (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)) inst_left h_compl
    (fun y : ℝ ↦ 1 - y) (continuous_const.sub continuous_id)
  have hB_meas : ∀ N : ℕ, AEMeasurable
      (fun x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (τ^[n] x)) m :=
    fun N ↦ ((Finset.measurable_sum _ fun n _ ↦
      (measurable_const.indicator hB).comp (hmp.measurable.iterate n)).const_mul _).aemeasurable
  have hev : ∀ᶠ N : ℕ in atTop,
      (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, Bᶜ.indicator (1 : X → ℝ) (τ^[n] x)) =ᵐ[m]
        (fun x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (τ^[n] x)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hsum : (∑ n ∈ Finset.range N, Bᶜ.indicator (1 : X → ℝ) (τ^[n] x)) +
        (∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (τ^[n] x)) = (N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ n : ℕ, Bᶜ.indicator (1 : X → ℝ) (τ^[n] x) +
          B.indicator (1 : X → ℝ) (τ^[n] x) = 1 := fun n ↦ by
        by_cases hm : τ^[n] x ∈ B <;> simp [hm]
      simp [hpt]
    dsimp only
    calc 1 - (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, Bᶜ.indicator (1 : X → ℝ) (τ^[n] x)
        = (N : ℝ)⁻¹ * ((N : ℝ) - ∑ n ∈ Finset.range N, Bᶜ.indicator (1 : X → ℝ) (τ^[n] x)) := by
          rw [mul_sub, inv_mul_cancel₀ hN_ne]
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, B.indicator (1 : X → ℝ) (τ^[n] x) := by
          rw [← hsum, add_sub_cancel_left]
  have h_ev := h_refl.eventually_congr_ae hB_meas hev
  have hmap_eq : (ProbabilityTheory.generalizedArcsineMeasure α ((1 - β) / β)).map
      (fun y : ℝ ↦ 1 - y) = ProbabilityTheory.generalizedArcsineMeasure α (β / (1 - β)) := by
    rw [ProbabilityTheory.map_one_sub_generalizedArcsineMeasure, inv_div]
  exact @congr_measure_tendstoStronglyInDistribution X _ m _ _ _ _ inst_right h_ev hmap_eq

end GeneralizedArcsineLaw

/-! ### 4. Thaler–Zweimüller Darling–Kac Half-Normal Law and $\sqrt{N}$ Corollary -/

section DarlingKacHalf

/-- **Thaler–Zweimüller Darling–Kac Law at Return Index $1/2$** (Maximilian Thaler and Roland
Zweimüller, "Distributional limit theorems in infinite ergodic theory", *Probability Theory and
Related Fields* 135(1):15–52, 2006, Theorem 3.1 specialized to $\alpha = 1/2$).

Let $(X, \mathcal{B}, m)$ be an infinite $\sigma$-finite measure space ($m(X) = \infty$) and let
$\tau : X \to X$ be a conservative ergodic measure-preserving transformation. Suppose $A \in
\mathcal{B}$ satisfies $0 < m(A) < \infty$, $H : X \to \mathbb{R}$ is uniformly sweeping on $A$,
$w_N(A)^{-1} \sum_{n=0}^{N-1} \hat{\tau}^n \mathbf{1}_{A_n} \to H$ in $L^\infty(m|_A)$, and
$w_N(A) / (N^{1/2} \psi(N)) \to 1$ for a measurable slowly varying function
$\psi : \mathbb{R} \to \mathbb{R}$. Then for every measurable set $E \in \mathcal{B}$ with
$m(E) < \infty$, the occupation sum normalized by $\widehat{a}_N = (4/\pi)\,N / w_N(A)$ converges
strongly in distribution with respect to $m$ to the scaled half-normal (Mittag-Leffler($1/2$)) law
$(z \mapsto \sqrt{\pi/2}\,m(E)\,|z|)_* \mathcal{N}(0, 1)$. -/
@[megatheorem_corollary]
theorem thaler_zweimueller_darling_kac_half
    {X : Type u} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    (hm_inf : m Set.univ = ⊤)
    {τ : X → X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (herg : Ergodic τ m)
    {A : Set X} (hA : MeasurableSet A) (hmA_pos : 0 < m A) (hmA_lt : m A < ⊤)
    {H : X → ℝ} (hH_sweep : IsUniformlySweeping τ m A H)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ_sv : Asymptotics.IsSlowlyVarying ψ) (hψ_meas : Measurable ψ)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 / 2 : ℝ) * ψ N))
      atTop (𝓝 1))
    {E : Set X} (hE : MeasurableSet E) (hmE_lt : m E < ⊤) :
    TendstoStronglyInDistribution m
      (fun N x ↦ ((4 / Real.pi) * ((N : ℝ) / wanderingRate τ m A N))⁻¹ *
        ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x))
      ((ProbabilityTheory.gaussianReal 0 1).map
        (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|)) := by
  have hC2' : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N /
      ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) * ψ N)) atTop (𝓝 1) := by
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12]
    exact hC2
  have hw_top : Tendsto (wanderingRate τ m A) atTop atTop :=
    PaperLib.MeasureTheory.wanderingRate_tendsto_atTop (by norm_num : (1 / 2 : ℝ) < 1)
      hψ_sv hψ_meas hC2'
  have hmAc : m Aᶜ = ⊤ := by
    by_contra hne
    have hlt : m Aᶜ < ⊤ := lt_top_iff_ne_top.mpr hne
    have huniv : m Set.univ = m A + m Aᶜ := by
      rw [← measure_union disjoint_compl_right hA.compl, Set.union_compl_self]
    have hfin : m Set.univ < ⊤ := huniv ▸ ENNReal.add_lt_top.mpr ⟨hmA_lt, hlt⟩
    exact hfin.ne hm_inf
  let rays : Fin 1 → Set X := ![Aᶜ]
  let H_ray : Fin 1 → X → ℝ := ![H]
  let β_vec : Fin 1 → ℝ := ![1]
  have hrays : ∀ j : Fin 1, MeasurableSet (rays j) := fun j ↦ by
    fin_cases j; exact hA.compl
  have hm_rays : ∀ j : Fin 1, m (rays j) = ⊤ := fun j ↦ by
    fin_cases j; exact hmAc
  have hpart' : A ∪ ⋃ j : Fin 1, rays j = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_one, rays, Matrix.cons_val_zero,
      Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact em (x ∈ A)
  have hsep' := PaperLib.MeasureTheory.dynamicallySeparatesRays_fin1 τ A
  have hH_meas : Measurable H := (isUniformlySweeping_iff.mp hH_sweep).1
  have hH_ray_meas : ∀ j : Fin 1, Measurable (H_ray j) := fun j ↦ by
    fin_cases j; exact hH_meas
  have hC3_all : ∀ j : Fin 1, Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (separatedWanderingRate τ m A (rays j) N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n]
            ((firstReturnLayer τ A n ∩ rays j).indicator (1 : X → ℝ)) x) -
        H_ray j x) ∞ (m.restrict A)) atTop (𝓝 0) := fun j ↦ by
    fin_cases j
    exact PaperLib.MeasureTheory.tendsto_eLpNorm_top_compl_of_hC1 hmp hA hmA_lt.ne hw_top hC1
  have hβ_pos : ∀ j : Fin 1, 0 < β_vec j := fun j ↦ by
    fin_cases j; exact zero_lt_one
  have hβ_sum : ∑ j : Fin 1, β_vec j = 1 := by
    simp [β_vec]
  have hC4_all : ∀ j : Fin 1, Tendsto (fun N : ℕ ↦
      separatedWanderingRate τ m A (rays j) N / wanderingRate τ m A N) atTop (𝓝 (β_vec j)) := by
    intro j
    fin_cases j
    have hlim : Tendsto (fun N : ℕ ↦ 1 - m.real (A ∩ τ ⁻¹' A) * (wanderingRate τ m A N)⁻¹)
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by simpa using (tendsto_inv_atTop_zero.comp hw_top).const_mul _)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hw_top.eventually_gt_atTop (0 : ℝ)] with N hN hwpos
    have hdec := PaperLib.MeasureTheory.wanderingRate_eq_self_add_separated_compl
      hmp hA hmA_lt.ne hN
    have hr0 : rays ⟨0, by decide⟩ = Aᶜ := rfl
    rw [hr0]
    field_simp [hwpos.ne']
    linarith
  have hB_diff_all : ∀ j : Fin 1, m (symmDiff (rays j) (rays j)) < ⊤ := fun j ↦ by
    simp
  obtain ⟨ν, hν, hlim⟩ := PaperLib.MeasureTheory.sera_yano_multiray_joint_limit hm_inf hmp hcons
    herg zero_lt_one hA hrays hmA_pos hmA_lt hm_rays hpart' hsep' hH_sweep hH_ray_meas hC1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hψ_sv hψ_meas hC2'
    hC3_all hβ_pos hβ_sum hC4_all hrays hB_diff_all hE hmE_lt
  have hscale_meas : Measurable (fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1, m.real E * p.2)) :=
    measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hmap_eq : (ν.map (fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1, m.real E * p.2))).map Prod.snd =
      (ProbabilityTheory.gaussianReal 0 1).map
        (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|) := by
    rw [Measure.map_map measurable_snd hscale_meas]
    have hcomp : (Prod.snd ∘ fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1, m.real E * p.2)) =
        (fun y : ℝ ↦ m.real E * y) ∘ Prod.snd := rfl
    have hhalf_meas : Measurable (fun z : ℝ ↦ √(Real.pi / 2) * |z|) :=
      continuous_const.mul continuous_abs |>.measurable
    rw [hcomp, ← Measure.map_map (measurable_const_mul (m.real E)) measurable_snd,
      hν.map_snd_eq_halfNormal hβ_sum,
      Measure.map_map (measurable_const_mul (m.real E)) hhalf_meas]
    congr 1
    ext z
    dsimp only [Function.comp_apply]
    ring
  have hproj := hlim.continuous_comp_real continuous_snd hmap_eq
  have hgamma : (Real.Gamma (1 + (1 / 2 : ℝ)) * Real.Gamma (2 - (1 / 2 : ℝ)))⁻¹ = 4 / Real.pi := by
    have h32 : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
      have h1 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have h1a : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    have h2a : (2 - (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    rw [h1a, h2a, h32]
    have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi_ne, hsq_ne]
    nlinarith [hpi]
  simpa only [hgamma] using hproj

/-- **Explicit $\sqrt{N}$-Normalized Darling–Kac Half-Normal Law**: under the dynamical renewal
hypotheses of `MeasureTheory.thaler_zweimueller_darling_kac_half`, if
$w_N(A) / (c \sqrt{2/\pi} \sqrt{N}) \to 1$ with $c > 0$, then for every measurable set $E$ with
$m(E) < \infty$, the occupation sum $(\sqrt{N})^{-1} \sum_{n=0}^{N-1} \mathbf{1}_E \circ \tau^n$
converges strongly in distribution with respect to $m$ to
$(z \mapsto (2 m(E) / c)\,|z|)_* \mathcal{N}(0, 1)$. -/
@[megatheorem_corollary]
theorem thaler_zweimueller_darling_kac_sqrt
    {X : Type u} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    (hm_inf : m Set.univ = ⊤)
    {τ : X → X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (herg : Ergodic τ m)
    {A : Set X} (hA : MeasurableSet A) (hmA_pos : 0 < m A) (hmA_lt : m A < ⊤)
    {H : X → ℝ} (hH_sweep : IsUniformlySweeping τ m A H)
    (hC1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
      (wanderingRate τ m A N)⁻¹ *
        (∑ n ∈ Finset.range N,
          (transferOperator τ m)^[n] ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) x) -
        H x) ∞ (m.restrict A)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hC2 : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / (c * √(2 / Real.pi) * √(N : ℝ)))
      atTop (𝓝 1))
    {E : Set X} (hE : MeasurableSet E) (hmE_lt : m E < ⊤) :
    TendstoStronglyInDistribution m
      (fun N x ↦ (√(N : ℝ))⁻¹ * ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x))
      ((ProbabilityTheory.gaussianReal 0 1).map
        (fun z : ℝ ↦ (2 * m.real E / c) * |z|)) := by
  have hs2pi_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)
  let ψ : ℝ → ℝ := fun _ ↦ c * √(2 / Real.pi)
  have hψ_sv : Asymptotics.IsSlowlyVarying ψ :=
    Asymptotics.isSlowlyVarying_const (mul_pos hc hs2pi_pos)
  have hC2_psi : Tendsto (fun N : ℕ ↦ wanderingRate τ m A N / ((N : ℝ) ^ (1 / 2 : ℝ) * ψ N))
      atTop (𝓝 1) := by
    refine hC2.congr fun N ↦ ?_
    dsimp only [ψ]
    rw [← Real.sqrt_eq_rpow, mul_comm]
  have hdk := thaler_zweimueller_darling_kac_half hm_inf hmp hcons herg hA hmA_pos hmA_lt hH_sweep
    hC1 hψ_sv measurable_const hC2_psi hE hmE_lt
  let a : ℕ → ℝ := fun N ↦ (4 / Real.pi) * ((N : ℝ) / wanderingRate τ m A N)
  let S : ℕ → X → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, E.indicator (1 : X → ℝ) (τ^[n] x)
  have hdk_div : TendstoStronglyInDistribution m (fun N x ↦ S N x / a N)
      ((ProbabilityTheory.gaussianReal 0 1).map
        (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|)) :=
    hdk.congr_ae fun N ↦ Filter.Eventually.of_forall fun x ↦ by
      dsimp only [S, a]
      rw [inv_mul_eq_div]
  have hS_meas : ∀ N : ℕ, AEMeasurable (S N) m := fun N ↦
    (Finset.measurable_sum _ fun n _ ↦
      (measurable_const.indicator hE).comp (hmp.measurable.iterate n)).aemeasurable
  have ha_ne : ∀ᶠ N : ℕ in atTop, a N ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hw_pos : 0 < wanderingRate τ m A N :=
      wanderingRate_pos_of_one_le hmA_pos.ne' hmA_lt.ne hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact (mul_pos (div_pos (by norm_num) Real.pi_pos) (div_pos hN_pos hw_pos)).ne'
  have h4pi : 4 / Real.pi = 2 * √(2 / Real.pi) * √(2 / Real.pi) := by
    rw [mul_assoc, Real.mul_self_sqrt (div_nonneg zero_le_two Real.pi_pos.le)]
    ring
  have hr_lim : Tendsto (fun N : ℕ ↦ a N / √(N : ℝ)) atTop (𝓝 (2 * √(2 / Real.pi) / c)) := by
    have hinv : Tendsto
        (fun N : ℕ ↦ (2 * √(2 / Real.pi) / c) *
          (wanderingRate τ m A N / (c * √(2 / Real.pi) * √(N : ℝ)))⁻¹)
        atTop (𝓝 ((2 * √(2 / Real.pi) / c) * 1⁻¹)) :=
      tendsto_const_nhds.mul (hC2.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hsN_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hw_ne : wanderingRate τ m A N ≠ 0 :=
      (wanderingRate_pos_of_one_le hmA_pos.ne' hmA_lt.ne hN).ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hs2pi_ne : √(2 / Real.pi) ≠ 0 := hs2pi_pos.ne'
    have hdivN : (N : ℝ) / √(N : ℝ) = √(N : ℝ) :=
      (div_eq_iff hsN_ne).mpr (Real.mul_self_sqrt hN_pos.le).symm
    have hcalc : a N / √(N : ℝ) = (2 * √(2 / Real.pi) / c) *
        (wanderingRate τ m A N / (c * √(2 / Real.pi) * √(N : ℝ)))⁻¹ := by
      calc a N / √(N : ℝ)
          = (2 * √(2 / Real.pi) * √(2 / Real.pi)) *
              (((N : ℝ) / √(N : ℝ)) / wanderingRate τ m A N) := by
            dsimp only [a]
            rw [h4pi]
            ring
        _ = (2 * √(2 / Real.pi) * √(2 / Real.pi)) * (√(N : ℝ) / wanderingRate τ m A N) := by
            rw [hdivN]
        _ = (2 * √(2 / Real.pi) / c) *
            (wanderingRate τ m A N / (c * √(2 / Real.pi) * √(N : ℝ)))⁻¹ := by
            field_simp [hsN_ne, hw_ne, hc_ne, hs2pi_ne]
    exact hcalc.symm
  have hrescaled := hdk_div.rescale_of_tendsto_div hS_meas ha_ne hr_lim
  have hrescaled' : TendstoStronglyInDistribution m
      (fun N x ↦ (√(N : ℝ))⁻¹ * S N x)
      (((ProbabilityTheory.gaussianReal 0 1).map
        (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|)).map ((2 * √(2 / Real.pi) / c) * ·)) :=
    hrescaled.congr_ae fun N ↦ Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [div_eq_inv_mul]
  have hsqrt_prod : √(2 / Real.pi) * √(Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg zero_le_two Real.pi_pos.le),
      div_mul_div_cancel₀ Real.pi_pos.ne', div_self two_ne_zero, Real.sqrt_one]
  have hmap_eq : ((ProbabilityTheory.gaussianReal 0 1).map
      (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|)).map ((2 * √(2 / Real.pi) / c) * ·) =
      (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ (2 * m.real E / c) * |z|) := by
    have hm_outer : Measurable (fun x : ℝ ↦ (2 * √(2 / Real.pi) / c) * x) :=
      measurable_const_mul _
    have hm_inner : Measurable (fun z : ℝ ↦ √(Real.pi / 2) * m.real E * |z|) :=
      (continuous_const.mul continuous_abs).measurable
    rw [Measure.map_map hm_outer hm_inner]
    congr 1
    ext z
    dsimp only [Function.comp_apply]
    calc (2 * √(2 / Real.pi) / c) * (√(Real.pi / 2) * m.real E * |z|)
        = (2 * m.real E / c) * (√(2 / Real.pi) * √(Real.pi / 2)) * |z| := by ring
      _ = (2 * m.real E / c) * |z| := by rw [hsqrt_prod, mul_one]
  exact congr_measure_tendstoStronglyInDistribution hrescaled' hmap_eq

end DarlingKacHalf

end MeasureTheory
