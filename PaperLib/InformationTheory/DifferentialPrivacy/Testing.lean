module

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Non-Private and Differentially Private Hypothesis Testing Lower Bounds

This module develops information-theoretic lower bounds for simple hypothesis testing on product
spaces under non-private, pure $\varepsilon$-differentially private, and
$(\varepsilon, \delta)$-approximately differentially private binary Markov kernels:

1. **Non-private Le Cam, Kullback--Leibler, Bernoulli, and Hellinger testing bounds**:
   event and Markov-kernel Le Cam total-variation testing error lower bounds, Markov-kernel data
   processing for total variation, $n$-sample product tensorization for `klDiv` and `hellingerSq`,
   the product Kullback--Leibler testing lower bound, the explicit Bernoulli mean-testing lower
   bound around $p \in [0, 1]$, and the $36 n H^2(P, Q)$ sample-complexity lower bound.
2. **Canonne--KMSU pure-privacy testing lower bound**:
   hockey-stick excess mass `InformationTheory.dpExcessMass`, its symmetry and $[0, 1]$ range,
   existence of $(\varepsilon, 0)$-indistinguishable clipped probability measures via the
   intermediate value theorem, the hybrid coordinate-telescoping bound for pure $\varepsilon$-DP
   mechanisms, and the Canonne--KMSU sample-complexity lower bound
   $1 \le 576 n \bigl(\varepsilon \tau_\varepsilon(P, Q) +
   (1 - \tau_\varepsilon(P, Q)) H^2(P', Q')\bigr)$.
3. **Acharya--Sun--Zhang approximate-privacy Le Cam coupling lower bound**:
   telescoping Hamming-chain error bounds for $(\varepsilon, \delta)$-DP learning rules and the
   Acharya--Sun--Zhang coupling lower bound
   $0.9 e^{-10 \varepsilon D} - 10 D \delta \le
   (\mu \circ \kappa)(\{0\}) + (\nu \circ \kappa)(\{1\})$,
   together with separation and non-vacuity witnesses on `Bool`.

## Main declarations

- `InformationTheory.tvDist_bind_le`, `InformationTheory.probTvDist_bind_le`,
  `InformationTheory.testing_error_lower_bound_tv`,
  `InformationTheory.testing_error_lower_bound_tv_kernel`: Markov-kernel data processing for total
  variation and Le Cam two-point testing error lower bounds.
- `InformationTheory.klDiv_pi`, `InformationTheory.hellingerAffinity_pi`,
  `InformationTheory.hellingerSq_pi_le`, `InformationTheory.testing_error_lower_bound_kl_pi`,
  `InformationTheory.bernoulli_testing_error_lower_bound`,
  `InformationTheory.testing_sample_lower_bound_hellinger`: product tensorization, product KL
  testing bound, explicit Bernoulli mean-testing lower bound, and Hellinger sample lower bound.
- `InformationTheory.dpExcessMass`, `InformationTheory.dpExcessMass_def`,
  `InformationTheory.dpExcessMass_nonneg`, `InformationTheory.dpExcessMass_le_one`,
  `InformationTheory.exists_dpTesting_clipped_measures`,
  `InformationTheory.exists_dpTesting_clipped_measures_coupling`,
  `InformationTheory.canonneKMSU_private_testing_lower_bound_of_clipped`,
  `InformationTheory.canonneKMSU_private_testing_lower_bound`: hockey-stick excess mass, clipped
  indistinguishable measures, and Canonne--KMSU pure-privacy testing lower bounds.
- `InformationTheory.dp_leCam_coupling_lower_bound`: Acharya--Sun--Zhang $(\varepsilon, \delta)$-DP
  Le Cam coupling lower bound.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Non-private total variation, Kullback–Leibler, and Hellinger testing bounds -/

section NonPrivateTesting

private lemma bernoulli_one_sub_mul_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have hmul := mul_le_mul_of_nonneg_right
      (bernoulli_one_sub_mul_le_pow hx0 hx1 n) (sub_nonneg.mpr hx1)
    rw [pow_succ]; push_cast; nlinarith [sq_nonneg x]

private lemma prob_bind_apply_bool {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (κ : Kernel Ω Bool) [IsMarkovKernel κ] (b : Bool) :
    (μ.bind κ).real {b} = ∫ x, (κ x).real {b} ∂μ := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable,
    ← integral_toReal (Kernel.measurable_coe κ (measurableSet_singleton b)).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]; rfl

private lemma bool_kernel_real_false_eq {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω Bool)
    [IsMarkovKernel κ] (x : Ω) : (κ x).real {false} = 1 - (κ x).real {true} := by
  rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ from by ext b; cases b <;> simp,
    probReal_compl_eq_one_sub (measurableSet_singleton true)]

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma integrable_kernel_real_true {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (κ : Kernel Ω Bool) [IsMarkovKernel κ] :
    Integrable (fun x ↦ (κ x : Measure Bool).real {true}) μ :=
  Integrable.of_bound
    (Kernel.measurable_coe κ (measurableSet_singleton true)).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one_of_prob (κ x) {true})

/-- Sharp Le Cam two-point testing lower bound in signed-measure total variation: for probability
measures $\mu, \nu$ and measurable event $E$,
$1 - \mathrm{tvDist}(\mu, \nu) / 2 \le \mu.\mathrm{real}(E^c) + \nu.\mathrm{real}(E)$. -/
theorem testing_error_lower_bound_tv_half {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) :
    1 - tvDist μ ν / 2 ≤ μ.real Eᶜ + ν.real E := by
  have hle : μ.real E - ν.real E ≤ probTvDist μ ν :=
    (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist μ ν hE)
  rw [probTvDist_def] at hle
  rw [probReal_compl_eq_one_sub (μ := μ) hE]; linarith

/-- **Le Cam two-point testing lower bound** for measurable events: for probability measures
$\mu, \nu$ and measurable $E$,
$1 - \mathrm{tvDist}(\mu, \nu) \le \mu.\mathrm{real}(E^c) + \nu.\mathrm{real}(E)$. -/
theorem testing_error_lower_bound_tv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) :
    1 - tvDist μ ν ≤ μ.real Eᶜ + ν.real E := by
  linarith [testing_error_lower_bound_tv_half μ ν hE, tvDist_nonneg (μ := μ) (ν := ν)]

/-- **Data processing inequality for `etvDist` under Markov kernels**: for probability measures
$\mu, \nu$ and Markov kernel $\kappa$, $\mathrm{etvDist}(\mu \circ \kappa, \nu \circ \kappa) \le
\mathrm{etvDist}(\mu, \nu)$. -/
theorem etvDist_bind_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    etvDist (μ.bind κ) (ν.bind κ) ≤ etvDist μ ν := by
  obtain ⟨S, hS⟩ := exists_isHahnDecomposition μ ν
  have hS_meas := hS.measurableSet
  have hle1 : μ S ≤ ν S := by simpa [Measure.restrict_apply hS_meas] using hS.le_on S
  have hle2 : ν Sᶜ ≤ μ Sᶜ := by
    simpa [Measure.restrict_apply hS_meas.compl] using hS.ge_on_compl Sᶜ
  have hcompl_eq : ν S - μ S = μ Sᶜ - ν Sᶜ := by
    have hμ_add : μ S + μ Sᶜ = 1 := (measure_add_measure_compl hS_meas).trans measure_univ
    have hν_add : ν S + ν Sᶜ = 1 := (measure_add_measure_compl hS_meas).trans measure_univ
    have hsum : (ν S - μ S) + (μ S + ν Sᶜ) = (μ Sᶜ - ν Sᶜ) + (μ S + ν Sᶜ) := by
      calc (ν S - μ S) + (μ S + ν Sᶜ) = ((ν S - μ S) + μ S) + ν Sᶜ := by ring
        _ = ν S + ν Sᶜ := by rw [tsub_add_cancel_of_le hle1]
        _ = μ S + μ Sᶜ := hν_add.trans hμ_add.symm
        _ = μ S + ((μ Sᶜ - ν Sᶜ) + ν Sᶜ) := by rw [tsub_add_cancel_of_le hle2]
        _ = (μ Sᶜ - ν Sᶜ) + (μ S + ν Sᶜ) := by ring
    exact (ENNReal.add_left_inj
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S, measure_ne_top ν Sᶜ⟩)).mp hsum
  have hetv_half : etvDist μ ν / 2 = μ Sᶜ - ν Sᶜ := by
    rw [hS.etvDist_eq, hcompl_eq, ← mul_two,
      ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  rw [← ENNReal.div_mul_cancel (a := 2) (b := etvDist μ ν) (by norm_num) (by norm_num),
    mul_comm _ 2]
  refine (etvDist_le_two_mul_iff (by norm_num)).mpr fun A hA ↦ ?_
  rw [hetv_half, Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable,
    ← lintegral_add_compl (fun ω ↦ κ ω A) hS_meas (μ := μ),
    ← lintegral_add_compl (fun ω ↦ κ ω A) hS_meas (μ := ν)]
  have hS_le : ∫⁻ ω in S, κ ω A ∂μ ≤ ∫⁻ ω in S, κ ω A ∂ν :=
    lintegral_mono' hS.le_on fun _ ↦ le_rfl
  have hSc_le : ∫⁻ ω in Sᶜ, κ ω A ∂μ ≤ ∫⁻ ω in Sᶜ, κ ω A ∂ν + (μ Sᶜ - ν Sᶜ) := by
    have h_eq (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
        (∫⁻ ω in Sᶜ, (1 - κ ω A) ∂ρ) + ∫⁻ ω in Sᶜ, κ ω A ∂ρ = ρ Sᶜ :=
      (lintegral_add_right _ (Kernel.measurable_coe κ hA)).symm.trans
        ((lintegral_congr fun _ ↦ tsub_add_cancel_of_le prob_le_one).trans (setLIntegral_one _))
    have hle_sum : ∫⁻ ω in Sᶜ, κ ω A ∂μ + ν Sᶜ ≤ ∫⁻ ω in Sᶜ, κ ω A ∂ν + μ Sᶜ := by
      have h1' := add_le_add_left
        (lintegral_mono' hS.ge_on_compl (fun _ ↦ le_rfl : ∀ ω, 1 - κ ω A ≤ 1 - κ ω A))
        (∫⁻ ω in Sᶜ, κ ω A ∂ν + ∫⁻ ω in Sᶜ, κ ω A ∂μ)
      rwa [show (∫⁻ ω in Sᶜ, (1 - κ ω A) ∂ν) +
          (∫⁻ ω in Sᶜ, κ ω A ∂ν + ∫⁻ ω in Sᶜ, κ ω A ∂μ) = ∫⁻ ω in Sᶜ, κ ω A ∂μ + ν Sᶜ by
          rw [← add_assoc, h_eq ν, add_comm],
        show (∫⁻ ω in Sᶜ, (1 - κ ω A) ∂μ) +
          (∫⁻ ω in Sᶜ, κ ω A ∂ν + ∫⁻ ω in Sᶜ, κ ω A ∂μ) = ∫⁻ ω in Sᶜ, κ ω A ∂ν + μ Sᶜ by
          rw [add_comm (∫⁻ ω in Sᶜ, κ ω A ∂ν), ← add_assoc, h_eq μ, add_comm]] at h1'
    exact ENNReal.le_of_add_le_add_left (measure_ne_top ν Sᶜ) <|
      calc ν Sᶜ + ∫⁻ ω in Sᶜ, κ ω A ∂μ = ∫⁻ ω in Sᶜ, κ ω A ∂μ + ν Sᶜ := add_comm _ _
        _ ≤ ∫⁻ ω in Sᶜ, κ ω A ∂ν + μ Sᶜ := hle_sum
        _ = ν Sᶜ + (∫⁻ ω in Sᶜ, κ ω A ∂ν + (μ Sᶜ - ν Sᶜ)) := by
            rw [add_left_comm, add_tsub_cancel_of_le hle2]
  exact (add_le_add hS_le hSc_le).trans_eq (add_assoc _ _ _).symm

/-- **Data processing inequality for `tvDist` under Markov kernels**: for probability measures
$\mu, \nu$ and Markov kernel $\kappa$,
$\mathrm{tvDist}(\mu \circ \kappa, \nu \circ \kappa) \le \mathrm{tvDist}(\mu, \nu)$. -/
theorem tvDist_bind_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    tvDist (μ.bind κ) (ν.bind κ) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_bind_le μ ν κ)

/-- **Data processing inequality for `probTvDist` under Markov kernels**: for probability measures
$\mu, \nu$ and Markov kernel $\kappa$,
$\mathrm{probTvDist}(\mu \circ \kappa, \nu \circ \kappa) \le \mathrm{probTvDist}(\mu, \nu)$. -/
theorem probTvDist_bind_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    probTvDist (μ.bind κ) (ν.bind κ) ≤ probTvDist μ ν := by
  simp only [probTvDist_def]; linarith [tvDist_bind_le μ ν κ]

/-- Sharp Le Cam two-point testing lower bound for binary Markov kernels: for probability measures
$\mu, \nu$ and Markov kernel $\kappa : \Omega \to \mathcal{P}(\mathrm{Bool})$,
$1 - \mathrm{tvDist}(\mu, \nu) / 2 \le
(\mu \circ \kappa).\mathrm{real}\{\mathrm{false}\} +
(\nu \circ \kappa).\mathrm{real}\{\mathrm{true}\}$. -/
theorem testing_error_lower_bound_tv_kernel_half {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Bool) [IsMarkovKernel κ] :
    1 - tvDist μ ν / 2 ≤ (μ.bind κ).real {false} + (ν.bind κ).real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have h := testing_error_lower_bound_tv_half (μ.bind κ) (ν.bind κ) (measurableSet_singleton true)
  rw [hcompl] at h; linarith [tvDist_bind_le μ ν κ]

/-- **Le Cam two-point testing lower bound** for binary Markov kernels: for probability measures
$\mu, \nu$ and Markov kernel $\kappa : \Omega \to \mathcal{P}(\mathrm{Bool})$,
$1 - \mathrm{tvDist}(\mu, \nu) \le
(\mu \circ \kappa).\mathrm{real}\{\mathrm{false}\} +
(\nu \circ \kappa).\mathrm{real}\{\mathrm{true}\}$. -/
theorem testing_error_lower_bound_tv_kernel {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Bool) [IsMarkovKernel κ] :
    1 - tvDist μ ν ≤ (μ.bind κ).real {false} + (ν.bind κ).real {true} := by
  linarith [testing_error_lower_bound_tv_kernel_half μ ν κ, tvDist_nonneg (μ := μ) (ν := ν)]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable)
    (by simpa [Measure.map_map e.symm.measurable e.measurable] using
      klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)

private lemma hellingerIntegral_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (e : α ≃ᵐ β) :
    hellingerIntegral r (μ.map e) (ν.map e) = hellingerIntegral r μ ν :=
  le_antisymm (by simpa [Measure.map_map e.symm.measurable e.measurable] using
      hellingerIntegral_le_map hr₀ hr₁ e.symm.measurable (μ := μ.map e) (ν := ν.map e))
    (hellingerIntegral_le_map hr₀ hr₁ e.measurable)

/-- **Product tensorization of Kullback--Leibler divergence**: for probability measures $P, Q$ on
$X$ and $n \in \mathbb{N}$,
$\mathrm{klDiv}(P^{\otimes n} \Vert Q^{\otimes n}) = n \cdot \mathrm{klDiv}(P \Vert Q)$. -/
theorem klDiv_pi {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    klDiv (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) = n * klDiv P Q := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ P), Measure.pi_of_empty (fun _ : Fin 0 ↦ Q),
      klDiv_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    rw [← klDiv_map_measurableEquiv _ _ e,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq,
      TauCeti.klDiv_prod_prod, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Product multiplicativity of extended Hellinger affinity**: for probability measures $P, Q$ on
$X$ and $n \in \mathbb{N}$,
$H_{1/2}(P^{\otimes n} \Vert Q^{\otimes n}) = H_{1/2}(P \Vert Q)^n$. -/
private theorem ehellingerAffinity_pi {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    ehellingerAffinity (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      ehellingerAffinity P Q ^ n := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ P), Measure.pi_of_empty (fun _ : Fin 0 ↦ Q),
      ehellingerAffinity_self, measure_univ, pow_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    rw [ehellingerAffinity_def, ← hellingerIntegral_map_measurableEquiv _ _
        (by norm_num) (by norm_num) e,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) 0).map_eq,
      hellingerIntegral_prod_of_le_one (by norm_num) (by norm_num),
      ← ehellingerAffinity_def, ← ehellingerAffinity_def, ih, pow_succ']

/-- **Product multiplicativity of real Hellinger affinity**: for probability measures $P, Q$ on $X$
and $n \in \mathbb{N}$,
$\mathrm{hellingerAffinity}(P^{\otimes n}, Q^{\otimes n}) = \mathrm{hellingerAffinity}(P, Q)^n$. -/
theorem hellingerAffinity_pi {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    hellingerAffinity (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      hellingerAffinity P Q ^ n :=
  (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (pow_nonneg (hellingerAffinity_nonneg P Q) n)).mp <| by
      rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_pi,
        ehellingerAffinity_eq_ofReal_hellingerAffinity,
        ENNReal.ofReal_pow (hellingerAffinity_nonneg P Q)]

/-- **Subadditivity of squared Hellinger distance on product probability measures**: for
probability measures $P, Q$ on $X$ and $n \in \mathbb{N}$,
$H^2(P^{\otimes n}, Q^{\otimes n}) \le n \cdot H^2(P, Q)$. -/
theorem hellingerSq_pi_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    hellingerSq (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) ≤
      (n : ℝ) * hellingerSq P Q := by
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity, hellingerAffinity_pi,
    show hellingerAffinity P Q = 1 - hellingerSq P Q / 2 by
      linarith [hellingerSq_eq_two_mul_one_sub_hellingerAffinity P Q]]
  linarith [bernoulli_one_sub_mul_le_pow
    (div_nonneg (hellingerSq_nonneg P Q) (by norm_num))
    (by linarith [hellingerSq_le_two P Q] : hellingerSq P Q / 2 ≤ 1) n]

/-- **Product Kullback--Leibler testing lower bound**: for probability measures $P, Q$ on $X$ with
$\mathrm{klDiv}(P \Vert Q) \ne \infty$, $n \in \mathbb{N}$, and Markov kernel
$\kappa : (\mathrm{Fin}\,n \to X) \to \mathcal{P}(\mathrm{Bool})$,
$\frac{1}{2}\bigl(1 - \sqrt{n \cdot \mathrm{klDiv}(P \Vert Q).\mathrm{toReal}}\bigr) \le
(P^{\otimes n} \circ \kappa).\mathrm{real}\{\mathrm{false}\} +
(Q^{\otimes n} \circ \kappa).\mathrm{real}\{\mathrm{true}\}$. -/
theorem testing_error_lower_bound_kl_pi {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv P Q ≠ ⊤) (n : ℕ)
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ] :
    (1 / 2 : ℝ) * (1 - Real.sqrt ((n : ℝ) * (klDiv P Q).toReal)) ≤
      ((Measure.pi fun _ : Fin n ↦ P).bind κ).real {false} +
        ((Measure.pi fun _ : Fin n ↦ Q).bind κ).real {true} := by
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set Qn := Measure.pi fun _ : Fin n ↦ Q
  set K : ℝ := (n : ℝ) * (klDiv P Q).toReal
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  rcases le_total 1 K with hK1 | hK1
  · have hsqrt : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK1
    exact (by linarith : (1 / 2 : ℝ) * (1 - Real.sqrt K) ≤ 0).trans
      (add_nonneg measureReal_nonneg measureReal_nonneg)
  · have hkl_pi : klDiv Pn Qn = (n : ℝ≥0∞) * klDiv P Q := klDiv_pi P Q n
    have hpinsker := probTvDist_le_sqrt_half_klDiv (μ := Pn) (ν := Qn)
      (hkl_pi ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hkl)
    rw [hkl_pi, ENNReal.toReal_mul, ENNReal.toReal_natCast, probTvDist_def,
      one_div_mul_eq_div] at hpinsker
    have hsqrt_le : Real.sqrt (K / 2) ≤ Real.sqrt K := Real.sqrt_le_sqrt (by linarith)
    have hsqrt1 : Real.sqrt K ≤ 1 := by simpa using Real.sqrt_le_sqrt hK1
    have hhalf : (1 / 2 : ℝ) * (1 - Real.sqrt K) ≤ 1 - Real.sqrt K := by
      rw [mul_sub, mul_one]; linarith
    linarith [testing_error_lower_bound_tv_kernel_half Pn Qn κ]

private lemma sub_sq_div_le_sqrt_sq_sub {u x : ℝ} (hu : 0 < u) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    u - x ^ 2 / u ≤ Real.sqrt (u ^ 2 - x ^ 2) := by
  have h_nn : 0 ≤ u - x ^ 2 / u := by rw [sub_nonneg, div_le_iff₀ hu]; nlinarith
  refine Real.le_sqrt_of_sq_le ?_
  have h4 : x ^ 4 / u ^ 2 ≤ x ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hu)]
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxu) (sq_nonneg x)
  calc (u - x ^ 2 / u) ^ 2 = u ^ 2 - 2 * x ^ 2 + x ^ 4 / u ^ 2 := by field_simp [hu.ne']; ring
    _ ≤ u ^ 2 - x ^ 2 := by linarith

private lemma bernoulli_real_true_false (q : unitInterval) :
    (bernoulliMeasure true false q).real {true} = (q : ℝ) ∧
      (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
  ⟨bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
   bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl⟩

/-- **Explicit Bernoulli mean-testing lower bound**: for $p \in [0, 1]$, $n \in \mathbb{N}$, and
$\alpha \ge 0$ satisfying $2\alpha \le \min\bigl(p(1 - p),\, \sqrt{p(1 - p)/n}\bigr)$, any binary
Markov kernel $\kappa : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathcal{P}(\mathrm{Bool})$ incurs
error sum at least $1 / 4$ between $\mathrm{Ber}(p - \alpha)^{\otimes n}$ and
$\mathrm{Ber}(p + \alpha)^{\otimes n}$. -/
theorem bernoulli_testing_error_lower_bound {n : ℕ} {p α : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α)
    (hα : 2 * α ≤ min (p * (1 - p)) (Real.sqrt (p * (1 - p) / n)))
    (hp_sub : p - α ∈ Set.Icc (0 : ℝ) 1) (hp_add : p + α ∈ Set.Icc (0 : ℝ) 1)
    (κ : Kernel (Fin n → Bool) Bool) [IsMarkovKernel κ] :
    (1 / 4 : ℝ) ≤
      ((Measure.pi fun _ : Fin n ↦
          bernoulliMeasure true false ⟨p - α, hp_sub⟩).bind κ).real {false} +
        ((Measure.pi fun _ : Fin n ↦
          bernoulliMeasure true false ⟨p + α, hp_add⟩).bind κ).real {true} := by
  let q₁ : unitInterval := ⟨p - α, hp_sub⟩
  let q₂ : unitInterval := ⟨p + α, hp_add⟩
  let P := bernoulliMeasure true false q₁
  let Q := bernoulliMeasure true false q₂
  let Pn := Measure.pi fun _ : Fin n ↦ P
  let Qn := Measure.pi fun _ : Fin n ↦ Q
  change (1 / 4 : ℝ) ≤ (Pn.bind κ).real {false} + (Qn.bind κ).real {true}
  rcases hα0.eq_or_lt with rfl | hα_pos
  · have hPnQn : Pn = Qn := by simp [Pn, Qn, P, Q, (Subtype.ext (by simp [q₁, q₂]) : q₁ = q₂)]
    have htv := testing_error_lower_bound_tv_kernel Pn Qn κ
    rw [hPnQn, tvDist_self, sub_zero] at htv; rw [hPnQn]; linarith
  · have hmin1 : 2 * α ≤ p * (1 - p) := hα.trans (min_le_left _ _)
    have hmin2 : 2 * α ≤ Real.sqrt (p * (1 - p) / n) := hα.trans (min_le_right _ _)
    have hp1p_pos : 0 < p * (1 - p) := by linarith
    have hp_pos : 0 < p := hp0.lt_of_ne' (fun h ↦ by simp [h] at hp1p_pos)
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr (hp1.lt_of_ne (fun h ↦ by simp [h] at hp1p_pos))
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
      subst hn0; simp only [Nat.cast_zero, div_zero, Real.sqrt_zero] at hmin2; linarith
    have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
    have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsq_le : (2 * α) ^ 2 ≤ p * (1 - p) / n :=
      (pow_le_pow_left₀ (by linarith : 0 ≤ 2 * α) hmin2 2).trans_eq
        (Real.sq_sqrt (div_nonneg hp1p_pos.le hn_real_pos.le))
    have hα_sq_le : α ^ 2 ≤ p * (1 - p) / (4 * n) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [(le_div_iff₀ hn_real_pos).mp hsq_le])
    have haff_single : 1 - 1 / (4 * (n : ℝ)) ≤ hellingerAffinity P Q := by
      rw [hellingerAffinity_eq_sum_sqrt, Fintype.sum_bool,
        (bernoulli_real_true_false q₁).1, (bernoulli_real_true_false q₁).2,
        (bernoulli_real_true_false q₂).1, (bernoulli_real_true_false q₂).2]
      change 1 - 1 / (4 * (n : ℝ)) ≤
        Real.sqrt ((p - α) * (p + α)) + Real.sqrt ((1 - (p - α)) * (1 - (p + α)))
      rw [show (p - α) * (p + α) = p ^ 2 - α ^ 2 by ring,
        show (1 - (p - α)) * (1 - (p + α)) = (1 - p) ^ 2 - α ^ 2 by ring]
      have hs1 := sub_sq_div_le_sqrt_sq_sub hp_pos hα0 (by nlinarith)
      have hs2 := sub_sq_div_le_sqrt_sq_sub h1mp_pos hα0 (by nlinarith)
      have hdiv_sum : α ^ 2 / p + α ^ 2 / (1 - p) = α ^ 2 / (p * (1 - p)) := by
        field_simp [hp_pos.ne', h1mp_pos.ne']; ring
      have hdiv_le : α ^ 2 / (p * (1 - p)) ≤ 1 / (4 * (n : ℝ)) :=
        (div_le_div_iff₀ hp1p_pos (by positivity)).mpr
          (by linarith [(le_div_iff₀ (by positivity)).mp hα_sq_le])
      linarith
    have hinv_le : 1 / (4 * (n : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hbern : (3 / 4 : ℝ) ≤ (1 - 1 / (4 * (n : ℝ))) ^ n := by
      have hb := bernoulli_one_sub_mul_le_pow (div_nonneg one_pos.le (by positivity)) hinv_le n
      have hmul : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by field_simp [hn_real_pos.ne']
      linarith
    have haff_pi : (3 / 4 : ℝ) ≤ hellingerAffinity Pn Qn :=
      hellingerAffinity_pi P Q n ▸
        hbern.trans (pow_le_pow_left₀ (sub_nonneg.mpr hinv_le) haff_single n)
    have htv_sq := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity Pn Qn
    have haff_sq : (9 / 16 : ℝ) ≤ hellingerAffinity Pn Qn ^ 2 := by nlinarith
    have htv_lt : tvDist Pn Qn < 3 / 2 :=
      (abs_lt_of_sq_lt_sq' (by linarith : tvDist Pn Qn ^ 2 < (3 / 2 : ℝ) ^ 2) (by norm_num)).2
    linarith [testing_error_lower_bound_tv_kernel_half Pn Qn κ]

/-- **Hellinger sample-complexity lower bound** for simple hypothesis testing: if a binary Markov
kernel $\kappa : (\mathrm{Fin}\,n \to X) \to \mathcal{P}(\mathrm{Bool})$ achieves Type~I and Type~II
errors at most $1 / 3$ on $P^{\otimes n}$ and $Q^{\otimes n}$, then
$1 \le 36 \cdot n \cdot H^2(P, Q)$. -/
theorem testing_sample_lower_bound_hellinger {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hP_err : ((Measure.pi fun _ : Fin n ↦ P).bind κ).real {false} ≤ 1 / 3)
    (hQ_err : ((Measure.pi fun _ : Fin n ↦ Q).bind κ).real {true} ≤ 1 / 3) :
    1 ≤ 36 * (n : ℝ) * hellingerSq P Q := by
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set Qn := Measure.pi fun _ : Fin n ↦ Q
  have htv_ge : (1 / 3 : ℝ) ≤ tvDist Pn Qn := by
    linarith [testing_error_lower_bound_tv_kernel Pn Qn κ]
  have hsq_ge : (1 / 9 : ℝ) ≤ tvDist Pn Qn ^ 2 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) htv_ge 2]
  have hle_four : tvDist Pn Qn ^ 2 ≤ 4 * hellingerSq Pn Qn := by
    nlinarith [tvDist_sq_le_hellingerSq_mul_four_sub Pn Qn, hellingerSq_nonneg Pn Qn]
  linarith [hellingerSq_pi_le P Q n]

end NonPrivateTesting

/-! ### Canonne–KMSU pure-privacy testing lower bound via measure clipping -/

section CanonneKMSUTesting

/-- Hockey-stick excess mass $\tau_\varepsilon(P, Q)$ between two measures $P, Q$ at privacy
parameter $\varepsilon \in \mathbb{R}$, defined via Radon--Nikodym densities $p = dP / d(P + Q)$
and $q = dQ / d(P + Q)$ as
$\max\bigl(\int \max(p - e^\varepsilon q, 0)\,d(P + Q),\,
\int \max(q - e^\varepsilon p, 0)\,d(P + Q)\bigr)$. -/
@[expose] noncomputable def dpExcessMass {X : Type*} [MeasurableSpace X]
    (ε : ℝ) (P Q : Measure X) : ℝ :=
  let μ := P + Q
  let p : X → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  max (∫ x, max (p x - Real.exp ε * q x) 0 ∂μ)
      (∫ x, max (q x - Real.exp ε * p x) 0 ∂μ)

/-- Definitional unfolding of `InformationTheory.dpExcessMass`. -/
theorem dpExcessMass_def {X : Type*} [MeasurableSpace X] (ε : ℝ) (P Q : Measure X) :
    dpExcessMass ε P Q =
      let μ := P + Q
      let p : X → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
      let q : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
      max (∫ x, max (p x - Real.exp ε * q x) 0 ∂μ)
          (∫ x, max (q x - Real.exp ε * p x) 0 ∂μ) :=
  rfl

/-- Symmetry of `InformationTheory.dpExcessMass` in its two measure arguments. -/
theorem dpExcessMass_comm {X : Type*} [MeasurableSpace X] (ε : ℝ) (P Q : Measure X) :
    dpExcessMass ε P Q = dpExcessMass ε Q P := by
  simp only [dpExcessMass_def, add_comm P Q, max_comm]

/-- Nonnegativity $0 \le \tau_\varepsilon(P, Q)$. -/
theorem dpExcessMass_nonneg {X : Type*} [MeasurableSpace X] (ε : ℝ) (P Q : Measure X) :
    0 ≤ dpExcessMass ε P Q := by
  rw [dpExcessMass_def]
  exact le_trans (integral_nonneg fun _ ↦ le_max_right _ _) (le_max_left _ _)

private lemma integrable_posPart_rnDeriv_sub_mul {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun x ↦ max ((P.rnDeriv (P + Q) x).toReal -
      γ * (Q.rnDeriv (P + Q) x).toReal) 0) (P + Q) := by
  refine (Measure.integrable_toReal_rnDeriv :
      Integrable (fun x ↦ (P.rnDeriv (P + Q) x).toReal) (P + Q)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le
    (by nlinarith [ENNReal.toReal_nonneg (a := Q.rnDeriv (P + Q) x)]) ENNReal.toReal_nonneg

private lemma integral_posPart_rnDeriv_sub_mul_le {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ x, max ((P.rnDeriv (P + Q) x).toReal - γ * (Q.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q) ≤ 1 :=
  (integral_mono (integrable_posPart_rnDeriv_sub_mul P Q hγ)
    (Measure.integrable_toReal_rnDeriv :
      Integrable (fun x ↦ (P.rnDeriv (P + Q) x).toReal) (P + Q))
    fun x ↦ max_le (by nlinarith [ENNReal.toReal_nonneg (a := Q.rnDeriv (P + Q) x)])
      ENNReal.toReal_nonneg).trans_eq
    ((Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right Q)).trans
      probReal_univ)

/-- Upper bound $\tau_\varepsilon(P, Q) \le 1$ for probability measures $P, Q$. -/
theorem dpExcessMass_le_one {X : Type*} [MeasurableSpace X] (ε : ℝ) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    dpExcessMass ε P Q ≤ 1 := by
  rw [dpExcessMass_def]
  refine max_le (integral_posPart_rnDeriv_sub_mul_le P Q (Real.exp_pos ε).le) ?_
  simpa [add_comm P Q] using integral_posPart_rnDeriv_sub_mul_le Q P (Real.exp_pos ε).le

/-- Self-excess mass vanishes for $\varepsilon \ge 0$: $\tau_\varepsilon(P, P) = 0$. -/
@[simp] theorem dpExcessMass_self {X : Type*} [MeasurableSpace X] {ε : ℝ} (hε : 0 ≤ ε)
    (P : Measure X) : dpExcessMass ε P P = 0 := by
  rw [dpExcessMass_def]
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hzero : ∀ x, max ((P.rnDeriv (P + P) x).toReal -
      Real.exp ε * (P.rnDeriv (P + P) x).toReal) 0 = 0 := fun x ↦
    max_eq_right (by nlinarith [ENNReal.toReal_nonneg (a := P.rnDeriv (P + P) x)])
  simp [hzero]

private lemma integral_posPart_rnDeriv_eq_zero_of_le_smul {X : Type*} [MeasurableSpace X]
    {ε : ℝ} {A B : Measure X} [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hle : A ≤ ENNReal.ofReal (Real.exp ε) • B) :
    ∫ x, max ((A.rnDeriv (A + B) x).toReal -
      Real.exp ε * (B.rnDeriv (A + B) x).toReal) 0 ∂(A + B) = 0 := by
  set μ := A + B
  have hrn_le : A.rnDeriv μ ≤ᵐ[μ] fun x ↦ ENNReal.ofReal (Real.exp ε) * B.rnDeriv μ x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (A.measurable_rnDeriv μ) fun s hs _ ↦ ?_
    have hB := Measure.setLIntegral_rnDeriv' (μ := B) (ν := μ)
      (Measure.AbsolutelyContinuous.rfl.add_right' A) hs
    calc ∫⁻ x in s, A.rnDeriv μ x ∂μ = A s :=
          Measure.setLIntegral_rnDeriv' (Measure.AbsolutelyContinuous.rfl.add_right B) hs
      _ ≤ ENNReal.ofReal (Real.exp ε) * B s := by simpa [smul_eq_mul] using hle s
      _ = ∫⁻ x in s, ENNReal.ofReal (Real.exp ε) * B.rnDeriv μ x ∂μ := by
          rw [lintegral_const_mul _ (B.measurable_rnDeriv μ), hB]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hrn_le, Measure.rnDeriv_ne_top B μ] with x hx_le hx_top
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx_top) hx_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at htr
  exact max_eq_right (sub_nonpos.mpr htr)

/-- Whenever $P \approx_{\varepsilon, 0} Q$ for finite measures $P, Q$,
$\tau_\varepsilon(P, Q) = 0$. -/
theorem dpExcessMass_eq_zero_of_isApproxIndistinguishable {X : Type*} [MeasurableSpace X]
    {ε : ℝ} {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : IsApproxIndistinguishable ε 0 P Q) :
    dpExcessMass ε P Q = 0 := by
  have h1 := integral_posPart_rnDeriv_eq_zero_of_le_smul h.le_smul
  have h2 : ∫ x, max ((Q.rnDeriv (P + Q) x).toReal -
      Real.exp ε * (P.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q) = 0 := by
    simpa only [add_comm P Q] using integral_posPart_rnDeriv_eq_zero_of_le_smul h.symm.le_smul
  dsimp only [dpExcessMass]; rw [h1, h2, max_self]

private lemma measureReal_rnDeriv_setIntegral_eq {X : Type*} [MeasurableSpace X]
    (P μ : Measure X) [IsFiniteMeasure P] [SigmaFinite μ] (hPμ : P ≪ μ)
    (hp_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ) {E : Set X} (hE : MeasurableSet E) :
    P.real E = ∫ x in E, (P.rnDeriv μ x).toReal ∂μ := by
  rw [measureReal_def, ← Measure.setLIntegral_rnDeriv' hPμ hE,
    setLIntegral_congr_fun_ae hE ((Measure.rnDeriv_ne_top P μ).mono fun x hx _ ↦
      (ENNReal.ofReal_toReal hx).symm),
    ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hE fun _ _ ↦ ENNReal.toReal_nonneg)]

private lemma integrable_posPart_rnDeriv_swap {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure Q] {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun x ↦ max ((Q.rnDeriv (P + Q) x).toReal -
      γ * (P.rnDeriv (P + Q) x).toReal) 0) (P + Q) := by
  have h := integrable_posPart_rnDeriv_sub_mul Q P hγ; rwa [add_comm Q P] at h

private lemma continuousOn_excess_sub_mul {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (b : ℝ) :
    ContinuousOn (fun γ : ℝ ↦ ∫ x, max ((Q.rnDeriv (P + Q) x).toReal -
      γ * (P.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q)) (Icc 1 b) := by
  set μ := P + Q
  set p : X → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hp_univ : ∫ x, p x ∂μ = 1 :=
    (Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right Q)).trans
      probReal_univ
  rw [Metric.continuousOn_iff]
  refine fun γ₁ hγ₁ δ hδ ↦ ⟨δ, hδ, fun γ₂ hγ₂ hdist ↦ ?_⟩
  have hg1 := integrable_posPart_rnDeriv_swap P Q (by linarith [hγ₁.1] : 0 ≤ γ₁)
  have hg2 := integrable_posPart_rnDeriv_swap P Q (by linarith [hγ₂.1] : 0 ≤ γ₂)
  have hpt : ∀ x : X, |max (q x - γ₂ * p x) 0 - max (q x - γ₁ * p x) 0| ≤ |γ₂ - γ₁| * p x := by
    intro x; have hp_nn : 0 ≤ p x := ENNReal.toReal_nonneg
    have hmul : (γ₁ - γ₂) * p x ≤ |γ₂ - γ₁| * p x ∧ (γ₂ - γ₁) * p x ≤ |γ₂ - γ₁| * p x :=
      ⟨mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hp_nn,
       mul_le_mul_of_nonneg_right (le_abs_self _) hp_nn⟩
    have hnn : 0 ≤ |γ₂ - γ₁| * p x := mul_nonneg (abs_nonneg _) hp_nn
    exact abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (q x - γ₁ * p x) 0])
         (by linarith [le_max_right (q x - γ₁ * p x) 0])),
       sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (q x - γ₂ * p x) 0])
         (by linarith [le_max_right (q x - γ₂ * p x) 0]))⟩
  exact ((by rw [← integral_sub hg2 hg1]; exact abs_integral_le_integral_abs :
      |∫ x, max (q x - γ₂ * p x) 0 ∂μ - ∫ x, max (q x - γ₁ * p x) 0 ∂μ| ≤
        ∫ x, |max (q x - γ₂ * p x) 0 - max (q x - γ₁ * p x) 0| ∂μ).trans
    ((integral_mono (hg2.sub hg1).abs (hp_int.const_mul _) hpt).trans_eq
      (by rw [integral_const_mul, hp_univ, mul_one]))).trans_lt
    (by simpa [Real.dist_eq] using hdist)

private lemma isProbabilityMeasure_withDensity_of_integral_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_univ : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_univ,
    ENNReal.ofReal_one]⟩

private lemma measureReal_withDensity_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    {E : Set X} (hE : MeasurableSet E) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).real E = ∫ x in E, f x ∂μ := by
  rw [measureReal_def, withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ ↦ hf_nn x)]

private lemma setIntegral_le_exp_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    {E : Set X} (hE : MeasurableSet E) {ε : ℝ} (hpt : ∀ x, f x ≤ Real.exp ε * g x) :
    ∫ x in E, f x ∂μ ≤ Real.exp ε * ∫ x in E, g x ∂μ :=
  (setIntegral_mono_on hf_int.integrableOn (hg_int.const_mul _).integrableOn hE
    fun x _ ↦ hpt x).trans_eq (integral_const_mul _ _)

private lemma integrable_min_left {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} (hf_int : Integrable f μ) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hnn : ∀ x, 0 ≤ min (f x) (g x)) : Integrable (fun x ↦ min (f x) (g x)) μ :=
  hf_int.mono' (hf_meas.min hg_meas).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact min_le_left _ _)

private lemma integral_div_one_sub_of_sub_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p u : X → ℝ} (hp : Integrable p μ) (hu : Integrable u μ) {τ : ℝ} (h1τ : 1 - τ ≠ 0)
    (hp1 : ∫ x, p x ∂μ = 1) (hsub : ∫ x, (p x - u x) ∂μ = τ) :
    ∫ x, u x / (1 - τ) ∂μ = 1 := by
  have h1 : ∫ x, u x ∂μ = 1 - τ := by have := integral_sub hp hu; linarith
  rw [integral_div, h1, div_self h1τ]

private lemma probTvDist_le_clipped_div {X : Type*} [MeasurableSpace X]
    (P μ : Measure X) [IsProbabilityMeasure P] [SigmaFinite μ] (hPμ : P ≪ μ)
    {u : X → ℝ} (hp_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ) (hu_int : Integrable u μ)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_le : ∀ x, u x ≤ (P.rnDeriv μ x).toReal)
    {τ : ℝ} (hτ_nn : 0 ≤ τ) (h1τ : 0 < 1 - τ)
    (hu_eq : ∫ x, ((P.rnDeriv μ x).toReal - u x) ∂μ = τ)
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (u x / (1 - τ))))] :
    probTvDist P (μ.withDensity (fun x ↦ ENNReal.ofReal (u x / (1 - τ)))) ≤ τ := by
  have hc : etvDist P (μ.withDensity (fun x ↦ ENNReal.ofReal (u x / (1 - τ)))) ≤
      2 * ENNReal.ofReal τ := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun E hE ↦ ?_
    have hreal_sub : P.real E -
        (μ.withDensity (fun x ↦ ENNReal.ofReal (u x / (1 - τ)))).real E ≤ τ := by
      rw [measureReal_rnDeriv_setIntegral_eq P μ hPμ hp_int hE,
        measureReal_withDensity_eq μ (hu_int.div_const _) (fun x ↦ div_nonneg (hu_nn x) h1τ.le) hE,
        ← integral_sub hp_int.integrableOn (hu_int.div_const _).integrableOn]
      exact (setIntegral_mono_on (hp_int.sub (hu_int.div_const _)).integrableOn
        (hp_int.sub hu_int).integrableOn hE fun x _ ↦
          show (P.rnDeriv μ x).toReal - u x / (1 - τ) ≤ (P.rnDeriv μ x).toReal - u x by
            linarith [(le_div_iff₀ h1τ).mpr
              (mul_le_of_le_one_right (hu_nn x) (sub_le_self 1 hτ_nn))]).trans
        ((setIntegral_le_integral (hp_int.sub hu_int)
          (ae_of_all _ fun x ↦ sub_nonneg.mpr (hu_le x))).trans_eq hu_eq)
    have hof := ENNReal.ofReal_le_ofReal (by linarith :
      P.real E ≤ (μ.withDensity (fun x ↦ ENNReal.ofReal (u x / (1 - τ)))).real E + τ)
    rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hτ_nn, ofReal_measureReal] at hof
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hc
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hτ_nn, ← tvDist] at htr
  rw [probTvDist_def]; linarith

private lemma exists_clipped_of_right_le_left {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) (hτ : dpExcessMass ε P Q < 1)
    (h_order : ∫ x, max ((Q.rnDeriv (P + Q) x).toReal -
        Real.exp ε * (P.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q) ≤
      ∫ x, max ((P.rnDeriv (P + Q) x).toReal -
        Real.exp ε * (Q.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q)) :
    ∃ P' Q' : Measure X,
      IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      IsApproxIndistinguishable ε 0 P' Q' ∧
      probTvDist P P' ≤ dpExcessMass ε P Q ∧
      probTvDist Q Q' ≤ dpExcessMass ε P Q := by
  set μ := P + Q
  set p : X → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set q : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  set τ := dpExcessMass ε P Q
  have hτ_eq : τ = ∫ x, max (p x - Real.exp ε * q x) 0 ∂μ := by
    dsimp [τ]; rw [dpExcessMass_def]; exact max_eq_left h_order
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hp_univ : ∫ x, p x ∂μ = 1 := (Measure.integral_toReal_rnDeriv hPμ).trans probReal_univ
  have hq_univ : ∫ x, q x ∂μ = 1 := (Measure.integral_toReal_rnDeriv hQμ).trans probReal_univ
  have h_at_one : τ ≤ ∫ x, max (q x - 1 * p x) 0 ∂μ := by
    have hf1_int := integrable_posPart_rnDeriv_sub_mul P Q zero_le_one
    have hg1_eq : ∫ x, max (q x - 1 * p x) 0 ∂μ = ∫ x, max (p x - 1 * q x) 0 ∂μ := by
      have hsub := integral_sub hf1_int (integrable_posPart_rnDeriv_swap P Q zero_le_one)
      rw [show (fun x ↦ max (p x - 1 * q x) 0 - max (q x - 1 * p x) 0) = fun x ↦ p x - q x by
          ext x; rcases le_total (p x) (q x) with h | h
          · simp [max_eq_right (by linarith : p x - q x ≤ 0),
              max_eq_left (by linarith : 0 ≤ q x - p x)]
          · simp [max_eq_left (by linarith : 0 ≤ p x - q x),
              max_eq_right (by linarith : q x - p x ≤ 0)],
        integral_sub hp_int hq_int, hp_univ, hq_univ, sub_self] at hsub
      linarith
    rw [hg1_eq, hτ_eq]
    exact integral_mono (integrable_posPart_rnDeriv_sub_mul P Q (Real.exp_pos ε).le) hf1_int
      fun x ↦ max_le_max
        (by nlinarith [Real.one_le_exp hε, ENNReal.toReal_nonneg (a := Q.rnDeriv μ x)]) le_rfl
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ := isPreconnected_Icc.intermediate_value₂
    (right_mem_Icc.mpr (Real.one_le_exp hε)) (left_mem_Icc.mpr (Real.one_le_exp hε))
    (continuousOn_excess_sub_mul P Q (Real.exp ε)) continuousOn_const
    (hτ_eq ▸ h_order) h_at_one
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ
  let u₁ : X → ℝ := fun x ↦ min (p x) (Real.exp ε * q x)
  let u₂ : X → ℝ := fun x ↦ min (q x) (γ₀ * p x)
  let p' : X → ℝ := fun x ↦ u₁ x / (1 - τ)
  let q' : X → ℝ := fun x ↦ u₂ x / (1 - τ)
  have hu₁_nn : ∀ x, 0 ≤ u₁ x := fun x ↦
    le_min ENNReal.toReal_nonneg (mul_nonneg (Real.exp_pos ε).le ENNReal.toReal_nonneg)
  have hu₂_nn : ∀ x, 0 ≤ u₂ x := fun x ↦
    le_min ENNReal.toReal_nonneg (mul_nonneg (by linarith [hγ₀_mem.1]) ENNReal.toReal_nonneg)
  have hp'_nn : ∀ x, 0 ≤ p' x := fun x ↦ div_nonneg (hu₁_nn x) h1τ_pos.le
  have hq'_nn : ∀ x, 0 ≤ q' x := fun x ↦ div_nonneg (hu₂_nn x) h1τ_pos.le
  have hu₁_int : Integrable u₁ μ := integrable_min_left μ hp_int
    (Measure.measurable_rnDeriv P μ).ennreal_toReal
    (measurable_const.mul (Measure.measurable_rnDeriv Q μ).ennreal_toReal) hu₁_nn
  have hu₂_int : Integrable u₂ μ := integrable_min_left μ hq_int
    (Measure.measurable_rnDeriv Q μ).ennreal_toReal
    (measurable_const.mul (Measure.measurable_rnDeriv P μ).ennreal_toReal) hu₂_nn
  have hmin_eq : ∀ a b : ℝ, min a b = a - max (a - b) 0 := fun a b ↦ by
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hu₁_sub_eq : ∫ x, (p x - u₁ x) ∂μ = τ := by
    rw [show (fun x ↦ p x - u₁ x) = fun x ↦ max (p x - Real.exp ε * q x) 0 by
      ext x; dsimp [u₁]; rw [hmin_eq]; ring, hτ_eq]
  have hu₂_sub_eq : ∫ x, (q x - u₂ x) ∂μ = τ := by
    rw [show (fun x ↦ q x - u₂ x) = fun x ↦ max (q x - γ₀ * p x) 0 by
      ext x; dsimp [u₂]; rw [hmin_eq]; ring]; exact hγ₀_eq
  let P' : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (p' x))
  let Q' : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (q' x))
  have hP'_prob : IsProbabilityMeasure P' := isProbabilityMeasure_withDensity_of_integral_one
    μ (hu₁_int.div_const _) hp'_nn
    (integral_div_one_sub_of_sub_eq μ hp_int hu₁_int h1τ_pos.ne' hp_univ hu₁_sub_eq)
  have hQ'_prob : IsProbabilityMeasure Q' := isProbabilityMeasure_withDensity_of_integral_one
    μ (hu₂_int.div_const _) hq'_nn
    (integral_div_one_sub_of_sub_eq μ hq_int hu₂_int h1τ_pos.ne' hq_univ hu₂_sub_eq)
  have hInd : IsApproxIndistinguishable ε 0 P' Q' := by
    rw [isApproxIndistinguishable_iff_forall]; intro E hE; dsimp only [P', Q', p', q']
    rw [approxIndistinguishableReal_iff, add_zero, add_zero,
      measureReal_withDensity_eq μ (hu₁_int.div_const _)
        (fun x ↦ div_nonneg (hu₁_nn x) h1τ_pos.le) hE,
      measureReal_withDensity_eq μ (hu₂_int.div_const _)
        (fun x ↦ div_nonneg (hu₂_nn x) h1τ_pos.le) hE]
    refine ⟨setIntegral_le_exp_mul μ (hu₁_int.div_const _) (hu₂_int.div_const _) hE fun x ↦ ?_,
      setIntegral_le_exp_mul μ (hu₂_int.div_const _) (hu₁_int.div_const _) hE fun x ↦ ?_⟩
    · have hmul : 1 ≤ Real.exp ε * γ₀ := by nlinarith [Real.one_le_exp hε, hγ₀_mem.1]
      have hmin : u₁ x ≤ Real.exp ε * u₂ x := by
        rw [mul_min_of_nonneg _ _ (Real.exp_pos ε).le]
        exact le_min (min_le_right _ _) ((min_le_left _ _).trans
          (by nlinarith [hmul, ENNReal.toReal_nonneg (a := P.rnDeriv μ x)]))
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hmin h1τ_pos.le
    · have hmul : 1 ≤ Real.exp ε * Real.exp ε := by nlinarith [Real.one_le_exp hε]
      have hmin : u₂ x ≤ Real.exp ε * u₁ x := by
        rw [mul_min_of_nonneg _ _ (Real.exp_pos ε).le]
        exact le_min ((min_le_right _ _).trans
          (mul_le_mul_of_nonneg_right hγ₀_mem.2 ENNReal.toReal_nonneg))
          ((min_le_left _ _).trans
            (by nlinarith [hmul, ENNReal.toReal_nonneg (a := Q.rnDeriv μ x)]))
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hmin h1τ_pos.le
  exact ⟨P', Q', hP'_prob, hQ'_prob, hInd,
    @probTvDist_le_clipped_div _ _ P μ _ _ hPμ u₁ hp_int hu₁_int hu₁_nn
      (fun _ ↦ min_le_left _ _) τ (dpExcessMass_nonneg ε P Q) h1τ_pos hu₁_sub_eq hP'_prob,
    @probTvDist_le_clipped_div _ _ Q μ _ _ hQμ u₂ hq_int hu₂_int hu₂_nn
      (fun _ ↦ min_le_left _ _) τ (dpExcessMass_nonneg ε P Q) h1τ_pos hu₂_sub_eq hQ'_prob⟩

/-- **Existence of $(\varepsilon, 0)$-indistinguishable clipped measures** (Canonne--KMSU): for any
probability measures $P, Q$ on $X$ and $\varepsilon \ge 0$ with $\tau = \tau_\varepsilon(P, Q) < 1$,
there exist probability measures $P', Q'$ on $X$ such that $P' \approx_{\varepsilon, 0} Q'$,
$\mathrm{probTvDist}(P, P') \le \tau$, $\mathrm{probTvDist}(Q, Q') \le \tau$,
$\mathrm{tvDist}(P, P') \le 2\tau$, and $\mathrm{tvDist}(Q, Q') \le 2\tau$. -/
theorem exists_dpTesting_clipped_measures {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) (hτ : dpExcessMass ε P Q < 1) :
    ∃ P' Q' : Measure X,
      IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      IsApproxIndistinguishable ε 0 P' Q' ∧
      probTvDist P P' ≤ dpExcessMass ε P Q ∧
      probTvDist Q Q' ≤ dpExcessMass ε P Q ∧
      tvDist P P' ≤ 2 * dpExcessMass ε P Q ∧
      tvDist Q Q' ≤ 2 * dpExcessMass ε P Q := by
  rcases le_total
      (∫ x, max ((Q.rnDeriv (P + Q) x).toReal - Real.exp ε * (P.rnDeriv (P + Q) x).toReal) 0
        ∂(P + Q))
      (∫ x, max ((P.rnDeriv (P + Q) x).toReal - Real.exp ε * (Q.rnDeriv (P + Q) x).toReal) 0
        ∂(P + Q)) with hRL | hLR
  · obtain ⟨P', Q', hP', hQ', hInd, hp1, hq1⟩ := exists_clipped_of_right_le_left hε hτ hRL
    exact ⟨P', Q', hP', hQ', hInd, hp1, hq1,
      by rw [probTvDist_def] at hp1; linarith, by rw [probTvDist_def] at hq1; linarith⟩
  · have hτ' : dpExcessMass ε Q P < 1 := by rwa [dpExcessMass_comm]
    obtain ⟨Q', P', hQ', hP', hInd, hq1, hp1⟩ :=
      exists_clipped_of_right_le_left hε hτ' (by simpa only [add_comm Q P] using hLR)
    rw [dpExcessMass_comm] at hq1 hp1
    exact ⟨P', Q', hP', hQ', hInd.symm, hp1, hq1,
      by rw [probTvDist_def] at hp1; linarith, by rw [probTvDist_def] at hq1; linarith⟩

/-- **Coupling form of Canonne--KMSU measure clipping**: under
$\tau = \tau_\varepsilon(P, Q) < 1$ ($\varepsilon \ge 0$), there exist
$(\varepsilon, 0)$-indistinguishable probability measures $P', Q'$ together with couplings
$\pi_1$ of $(P, P')$ and $\pi_2$ of $(Q, Q')$ whose off-diagonal mass is at most $\tau$. -/
theorem exists_dpTesting_clipped_measures_coupling {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) (hτ : dpExcessMass ε P Q < 1) :
    ∃ (P' Q' : Measure X) (π₁ π₂ : Measure (X × X)),
      IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      IsApproxIndistinguishable ε 0 P' Q' ∧
      TauCeti.IsCoupling π₁ P P' ∧ TauCeti.IsCoupling π₂ Q Q' ∧
      π₁.real (diagonal X)ᶜ ≤ dpExcessMass ε P Q ∧
      π₂.real (diagonal X)ᶜ ≤ dpExcessMass ε P Q := by
  obtain ⟨P', Q', hP', hQ', hInd, hp1, hq1, -, -⟩ := exists_dpTesting_clipped_measures hε hτ
  exact ⟨P', Q', dobrushinCoupling P P', dobrushinCoupling Q Q',
    hP', hQ', hInd, isCoupling_dobrushinCoupling (by simp), isCoupling_dobrushinCoupling (by simp),
    by rw [probTvDist_def] at hp1
       linarith [two_mul_dobrushinCoupling_real_compl_diagonal (μ := P) (ν := P') (by simp)],
    by rw [probTvDist_def] at hq1
       linarith [two_mul_dobrushinCoupling_real_compl_diagonal (μ := Q) (ν := Q') (by simp)]⟩

private lemma abs_sub_le_of_adjChain {X : Type*} {n : ℕ} {f : (Fin n → X) → ℝ} {c : ℝ}
    (hadj : ∀ x y : Fin n → X, AdjacentDatasets x y → |f x - f y| ≤ c) :
    ∀ {k : ℕ} {u v : Fin n → X}, AdjChain AdjacentDatasets k u v → |f u - f v| ≤ (k : ℝ) * c
  | 0, u, v, huv => by cases huv; simp
  | k + 1, u, v, @AdjChain.succ _ _ _ _ w _ huv' hstep => by
    have h1 := abs_sub_le_of_adjChain hadj huv'
    have h2 := hadj w v hstep
    have htri : |f u - f v| ≤ |f u - f w| + |f w - f v| := abs_sub_le _ _ _
    push_cast; linarith

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  have hu := (inferInstance : IsProbabilityMeasure μ).measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu; exact zero_ne_one hu

private lemma abs_integral_sub_of_osc {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : X → ℝ} (hh : Measurable h) {c : ℝ} (hc : 0 ≤ c) (hosc : ∀ u v : X, |h u - h v| ≤ c) :
    |∫ u, h u ∂μ - ∫ v, h v ∂ν| ≤ c * probTvDist μ ν := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hbdd_above : BddAbove (Set.range h) :=
    ⟨h u₀ + c, fun _ ⟨w, hw⟩ ↦ hw ▸ by linarith [(abs_le.mp (hosc w u₀)).2]⟩
  have hbdd_below : BddBelow (Set.range h) :=
    ⟨h u₀ - c, fun _ ⟨w, hw⟩ ↦ hw ▸ by linarith [(abs_le.mp (hosc w u₀)).1]⟩
  let mid : ℝ := (sSup (Set.range h) + sInf (Set.range h)) / 2
  have hne : (Set.range h).Nonempty := ⟨h u₀, u₀, rfl⟩
  have hdiam : sSup (Set.range h) ≤ sInf (Set.range h) + c := by
    refine csSup_le hne fun _ ⟨w, hw⟩ ↦ ?_; subst hw
    have hle : h w - c ≤ sInf (Set.range h) :=
      le_csInf hne fun _ ⟨v, hv⟩ ↦ by subst hv; linarith [(abs_le.mp (hosc w v)).2]
    linarith
  have hbound_mid : ∀ u : X, |h u - mid| ≤ c / 2 := fun u ↦ by
    have h1 := le_csSup hbdd_above ⟨u, rfl⟩; have h2 := csInf_le hbdd_below ⟨u, rfl⟩
    dsimp [mid]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_h : ∀ (η : Measure X) [IsProbabilityMeasure η], Integrable h η := fun η _ ↦
    Integrable.of_bound hh.aestronglyMeasurable (|mid| + c / 2) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]
      calc |h u| = |mid + (h u - mid)| := by ring_nf
        _ ≤ |mid| + |h u - mid| := abs_add_le _ _
        _ ≤ |mid| + c / 2 := add_le_add le_rfl (hbound_mid u))
  have hshift : (∫ u, h u ∂μ) - (∫ v, h v ∂ν) =
      ∫ u, (h u - mid) ∂μ - ∫ v, (h v - mid) ∂ν := by
    rw [integral_sub (hint_h μ) (integrable_const mid),
      integral_sub (hint_h ν) (integrable_const mid)]; simp
  rw [hshift]
  have htv := abs_integral_sub_integral_le_two_mul_probTvDist μ ν (hh.sub measurable_const)
    (by positivity : 0 ≤ c / 2) (ae_of_all _ hbound_mid) (ae_of_all _ hbound_mid)
  change |∫ u, (h u - mid) ∂μ - ∫ v, (h v - mid) ∂ν| ≤ 2 * (c / 2) * probTvDist μ ν at htv
  linarith

private lemma abs_integral_pi_sub_pi_le_of_eq_ne {X : Type*} [MeasurableSpace X]
    {m : ℕ} (μ ν : Fin (m + 1) → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (i₀ : Fin (m + 1)) (hEq : ∀ j, j ≠ i₀ → μ j = ν j)
    {f : (Fin (m + 1) → X) → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (hadj : ∀ x y : Fin (m + 1) → X, AdjacentDatasets x y → |f x - f y| ≤ c) :
    |∫ x, f x ∂(Measure.pi μ) - ∫ y, f y ∂(Measure.pi ν)| ≤ c * probTvDist (μ i₀) (ν i₀) := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure (μ i₀)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) i₀
  let ρ : Measure (Fin m → X) := Measure.pi fun j : Fin m ↦ μ (i₀.succAbove j)
  have hρ_eq : (Measure.pi fun j : Fin m ↦ ν (i₀.succAbove j)) = ρ :=
    congrArg Measure.pi (funext fun j ↦ (hEq (i₀.succAbove j) (Fin.succAbove_ne i₀ j)).symm)
  have hmp_μ := (measurePreserving_piFinSuccAbove μ i₀).symm
  have hmp_ν : MeasurePreserving e.symm ((ν i₀).prod ρ) (Measure.pi ν) :=
    hρ_eq ▸ (measurePreserving_piFinSuccAbove ν i₀).symm
  let M : ℝ := |f (fun _ ↦ u₀)| + (m + 1 : ℕ) * c
  have hM : ∀ x : Fin (m + 1) → X, |f x| ≤ M := fun x ↦ by
    have hdist := abs_sub_le_of_adjChain hadj (adjChain_adjacentDatasets_full x (fun _ ↦ u₀))
    calc |f x| = |f (fun _ ↦ u₀) + (f x - f (fun _ ↦ u₀))| := by ring_nf
      _ ≤ |f (fun _ ↦ u₀)| + |f x - f (fun _ ↦ u₀)| := abs_add_le _ _
      _ ≤ M := by linarith
  have hint_prod : ∀ (η : Measure X) [IsProbabilityMeasure η],
      Integrable (fun p : X × (Fin m → X) ↦ f (e.symm p)) (η.prod ρ) := fun η _ ↦
    Integrable.of_bound (hf.comp e.symm.measurable).aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hM (e.symm p))
  rw [← hmp_μ.integral_comp', ← hmp_ν.integral_comp',
    integral_prod_symm _ (hint_prod (μ i₀)), integral_prod_symm _ (hint_prod (ν i₀))]
  have hslice_int : ∀ (η : Measure X) [IsProbabilityMeasure η],
      Integrable (fun z : Fin m → X ↦ ∫ u : X, f (e.symm (u, z)) ∂η) ρ := fun η _ ↦ by
    have hsm : StronglyMeasurable
        (Function.uncurry fun (z : Fin m → X) (u : X) ↦ f (e.symm (u, z))) :=
      (hf.comp (e.symm.measurable.comp (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
    refine Integrable.of_bound hsm.integral_prod_right.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans ((integral_mono
      (Integrable.of_bound (hf.comp (e.symm.measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable M
        (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hM (e.symm (u, z)))).abs
      (integrable_const M) (fun u ↦ hM (e.symm (u, z)))).trans_eq (by simp))
  rw [← integral_sub (hslice_int (μ i₀)) (hslice_int (ν i₀))]
  have hpt_z : ∀ z : Fin m → X,
      |(∫ u, f (e.symm (u, z)) ∂(μ i₀)) - (∫ v, f (e.symm (v, z)) ∂(ν i₀))| ≤
        c * probTvDist (μ i₀) (ν i₀) := fun z ↦ by
    refine abs_integral_sub_of_osc (μ i₀) (ν i₀)
      (hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))) hc fun u v ↦ ?_
    have heq_upd : e.symm (v, z) = Function.update (e.symm (u, z)) i₀ v := by
      ext j; by_cases hj : j = i₀
      · subst hj; rw [Function.update_self]; exact congrArg Prod.fst (e.apply_symm_apply (v, z))
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Function.update_of_ne hj]
        exact (congrArg (fun p : X × (Fin m → X) ↦ p.2 k) (e.apply_symm_apply (v, z))).trans
          (congrArg (fun p : X × (Fin m → X) ↦ p.2 k) (e.apply_symm_apply (u, z))).symm
    have hadj_upd := adjacentDatasets_update (e.symm (u, z)) i₀ v
    rw [← heq_upd] at hadj_upd; exact hadj _ _ hadj_upd
  exact abs_integral_le_integral_abs.trans ((integral_mono
    ((hslice_int (μ i₀)).sub (hslice_int (ν i₀))).abs (integrable_const _) hpt_z).trans_eq
    (by simp))

/-- **Hybrid telescoping bound on product spaces**: if $P, P'$ are probability measures on $X$ and
$f : (\mathrm{Fin}\,n \to X) \to \mathbb{R}$ is measurable with $|f(x) - f(y)| \le c$ on all
adjacent datasets ($c \ge 0$), then
$\left|\int f\,dP^{\otimes n} - \int f\,d(P')^{\otimes n}\right| \le
c \cdot n \cdot \mathrm{probTvDist}(P, P')$. -/
theorem abs_integral_pi_sub_pi_le_of_adjacent {X : Type*} [MeasurableSpace X]
    (P P' : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (n : ℕ)
    {f : (Fin n → X) → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (hadj : ∀ x y : Fin n → X, AdjacentDatasets x y → |f x - f y| ≤ c) :
    |∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ P) -
        ∫ y, f y ∂(Measure.pi fun _ : Fin n ↦ P')| ≤
      c * (n : ℝ) * probTvDist P P' := by
  cases n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ P), Measure.pi_of_empty (fun _ : Fin 0 ↦ P'),
      sub_self, abs_zero]; simp
  | succ m =>
    let μseq : ℕ → Fin (m + 1) → Measure X := fun k i ↦ if i.1 < k then P' else P
    have hprob_seq : ∀ k (i : Fin (m + 1)), IsProbabilityMeasure (μseq k i) := fun k i ↦ by
      dsimp [μseq]; split_ifs <;> infer_instance
    let I : ℕ → ℝ := fun k ↦ ∫ x, f x ∂(Measure.pi (μseq k))
    have hstep : ∀ k ∈ Finset.range (m + 1), |I k - I (k + 1)| ≤ c * probTvDist P P' := by
      intro k hk; rw [Finset.mem_range] at hk
      let i₀ : Fin (m + 1) := ⟨k, hk⟩
      have hEq : ∀ j : Fin (m + 1), j ≠ i₀ → μseq k j = μseq (k + 1) j := fun j hj ↦ by
        have hj_ne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
        dsimp [μseq]; split_ifs <;> first | rfl | omega
      simpa [I, μseq, i₀] using
        abs_integral_pi_sub_pi_le_of_eq_ne (μseq k) (μseq (k + 1)) i₀ hEq hf hc hadj
    have h0 : I 0 = ∫ x, f x ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) := by
      dsimp [I]; rw [show μseq 0 = fun _ ↦ P from funext fun i ↦ by simp [μseq]]
    have hm1 : I (m + 1) = ∫ y, f y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P') := by
      dsimp [I]; rw [show μseq (m + 1) = fun _ ↦ P' from funext fun i ↦ by simp [μseq, i.2]]
    rw [← h0, ← hm1, ← Finset.sum_range_sub' I (m + 1)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))

private lemma exp_sub_one_div_exp_add_one_le_all {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.exp ε - 1) / (Real.exp ε + 1) ≤ ε := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · have hexp_inv : 1 - ε ≤ (Real.exp ε)⁻¹ := by
      rw [← Real.exp_neg]; exact (Real.add_one_le_exp (-ε)).trans_eq' (by ring)
    have hprod : (1 - ε) * Real.exp ε ≤ 1 := by
      simpa [mul_inv_cancel₀ (Real.exp_pos ε).ne'] using
        mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos ε).le
    calc (Real.exp ε - 1) / (Real.exp ε + 1)
        ≤ ε / (2 - ε) := by
          rw [div_le_div_iff₀ (by linarith [Real.exp_pos ε]) (by linarith)]; nlinarith
      _ ≤ ε / 1 := div_le_div_of_nonneg_left hε zero_lt_one (by linarith)
      _ = ε := div_one ε
  · exact ((div_le_one (by linarith [Real.exp_pos ε])).mpr (by linarith)).trans hε1

/-- **Pure-DP hybrid stability for binary mechanisms**: for probability measures $P, P'$ on $X$,
$n \in \mathbb{N}$, $\varepsilon \ge 0$, and pure $\varepsilon$-DP Markov kernel
$\kappa : (\mathrm{Fin}\,n \to X) \to \mathcal{P}(\mathrm{Bool})$,
$\bigl|(P^{\otimes n} \circ \kappa).\mathrm{real}\{\mathrm{true}\} -
((P')^{\otimes n} \circ \kappa).\mathrm{real}\{\mathrm{true}\}\bigr| \le
\varepsilon \cdot n \cdot \mathrm{probTvDist}(P, P')$. -/
theorem abs_bind_pi_true_sub_le_of_isDifferentiallyPrivate {X : Type*} [MeasurableSpace X]
    (P P' : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hDP : IsDifferentiallyPrivate (fun x ↦ (κ x : Measure Bool)) ε 0) :
    |((Measure.pi fun _ : Fin n ↦ P).bind κ).real {true} -
        ((Measure.pi fun _ : Fin n ↦ P').bind κ).real {true}| ≤
      ε * (n : ℝ) * probTvDist P P' := by
  rw [prob_bind_apply_bool, prob_bind_apply_bool]
  rw [isDifferentiallyPrivate_iff] at hDP
  have hf_meas : Measurable fun x : Fin n → X ↦ (κ x : Measure Bool).real {true} :=
    (Kernel.measurable_coe κ (measurableSet_singleton true)).ennreal_toReal
  refine abs_integral_pi_sub_pi_le_of_adjacent P P' n hf_meas hε fun x y hAdj ↦ ?_
  have hInd_true := (hDP x y hAdj).approxIndistinguishableReal (measurableSet_singleton true)
  have hInd_false := (hDP x y hAdj).approxIndistinguishableReal (measurableSet_singleton false)
  rw [approxIndistinguishableReal_iff, add_zero, add_zero] at hInd_true hInd_false
  rw [bool_kernel_real_false_eq κ x, bool_kernel_real_false_eq κ y] at hInd_false
  set a := (κ x : Measure Bool).real {true}
  set b := (κ y : Measure Bool).real {true}
  have h2ab : 2 * |a - b| ≤ (Real.exp ε - 1) * (1 - |a - b|) := by
    rcases le_total a b with hab | hab
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]; linarith [hInd_true.2, hInd_false.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith [hInd_true.1, hInd_false.2]
  exact ((le_div_iff₀ (by linarith [Real.exp_pos ε])).mpr (by linarith)).trans
    (exp_sub_one_div_exp_add_one_le_all hε)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_inv : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; exact (Real.add_one_le_exp (-(1 / 4 : ℝ))).trans_eq' (by ring)
  have hprod : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
    simpa [mul_inv_cancel₀ (Real.exp_pos (1 / 4 : ℝ)).ne'] using
      mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos (1 / 4 : ℝ)).le
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr <|
    calc Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (4 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
      _ < 2 := by norm_num

private lemma prob_true_ge_two_thirds (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hfalse : μ.real {false} ≤ 1 / 3) : (2 / 3 : ℝ) ≤ μ.real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have h1 := probReal_compl_eq_one_sub (μ := μ) (measurableSet_singleton true)
  rw [hcompl] at h1; linarith

private lemma half_lt_mul_of_pureDP_test {X : Type*} [MeasurableSpace X]
    (ε : ℝ) (n : ℕ) {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hDP : IsDifferentiallyPrivate (fun x ↦ (κ x : Measure Bool)) ε 0)
    (hP_err : ((Measure.pi fun _ : Fin n ↦ P).bind κ).real {false} ≤ 1 / 3)
    (hQ_err : ((Measure.pi fun _ : Fin n ↦ Q).bind κ).real {true} ≤ 1 / 3) :
    (1 / 2 : ℝ) < (n : ℝ) * ε := by
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set Qn := Measure.pi fun _ : Fin n ↦ Q
  have hpt : ∀ x y : Fin n → X, (κ x : Measure Bool).real {true} ≤
      Real.exp ((n : ℝ) * ε) * (κ y : Measure Bool).real {true} := fun x y ↦ by
    have h := (hDP.isApproxIndistinguishable_all_zero x y).approxIndistinguishableReal
      (measurableSet_singleton true)
    rw [approxIndistinguishableReal_iff, add_zero] at h; exact h.1
  have hfix_y : ∀ y : Fin n → X,
      (Pn.bind κ).real {true} ≤ Real.exp ((n : ℝ) * ε) * (κ y : Measure Bool).real {true} :=
    fun y ↦ by
      rw [prob_bind_apply_bool]
      exact (integral_mono (integrable_kernel_real_true Pn κ) (integrable_const _)
        fun x ↦ hpt x y).trans_eq (by simp)
  have hboth : (Pn.bind κ).real {true} ≤ Real.exp ((n : ℝ) * ε) * (Qn.bind κ).real {true} := by
    rw [prob_bind_apply_bool Qn κ true, ← integral_const_mul]
    exact (by simp : (Pn.bind κ).real {true} = ∫ _, (Pn.bind κ).real {true} ∂Qn).trans_le
      (integral_mono (integrable_const _) ((integrable_kernel_real_true Qn κ).const_mul _) hfix_y)
  have hexp_ge : (2 : ℝ) ≤ Real.exp ((n : ℝ) * ε) := by
    linarith [prob_true_ge_two_thirds _ hP_err,
      hboth.trans (mul_le_mul_of_nonneg_left hQ_err (Real.exp_pos _).le)]
  exact log_two_gt_half.trans_le ((Real.log_le_log (by norm_num) hexp_ge).trans_eq (Real.log_exp _))

/-- **Canonne--KMSU pure-privacy testing lower bound** for any clipped probability measures
$P', Q'$ satisfying $\mathrm{probTvDist}(P, P') \le \tau_\varepsilon(P, Q)$ and
$\mathrm{probTvDist}(Q, Q') \le \tau_\varepsilon(P, Q)$: for $\varepsilon > 0$ and any pure
$\varepsilon$-DP binary Markov kernel achieving errors at most $1 / 3$ on $P^{\otimes n}$ and
$Q^{\otimes n}$,
$1 \le 576 \cdot n \cdot \bigl(\varepsilon \tau_\varepsilon(P, Q) +
(1 - \tau_\varepsilon(P, Q)) H^2(P', Q')\bigr)$. -/
theorem canonneKMSU_private_testing_lower_bound_of_clipped {X : Type*} [MeasurableSpace X]
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) {P Q P' Q' : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP' : probTvDist P P' ≤ dpExcessMass ε P Q)
    (hQ' : probTvDist Q Q' ≤ dpExcessMass ε P Q)
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hDP : IsDifferentiallyPrivate (fun x ↦ (κ x : Measure Bool)) ε 0)
    (hP_err : ((Measure.pi fun _ : Fin n ↦ P).bind κ).real {false} ≤ 1 / 3)
    (hQ_err : ((Measure.pi fun _ : Fin n ↦ Q).bind κ).real {true} ≤ 1 / 3) :
    1 ≤ 576 * (n : ℝ) *
      (ε * dpExcessMass ε P Q + (1 - dpExcessMass ε P Q) * hellingerSq P' Q') := by
  set τ := dpExcessMass ε P Q
  have h1τ_nn : 0 ≤ 1 - τ := sub_nonneg.mpr (dpExcessMass_le_one ε P Q)
  have hhell_nn : 0 ≤ hellingerSq P' Q' := hellingerSq_nonneg P' Q'
  rcases le_total τ (1 / 2) with hτ_half | hτ_half
  · set Pn := Measure.pi fun _ : Fin n ↦ P
    set Qn := Measure.pi fun _ : Fin n ↦ Q
    set P'n := Measure.pi fun _ : Fin n ↦ P'
    set Q'n := Measure.pi fun _ : Fin n ↦ Q'
    have hP_true := prob_true_ge_two_thirds _ hP_err
    have h1 := abs_bind_pi_true_sub_le_of_isDifferentiallyPrivate P P' hε.le n κ hDP
    have h2 : |(P'n.bind κ).real {true} - (Q'n.bind κ).real {true}| ≤
        Real.sqrt (8 * (n : ℝ) * hellingerSq P' Q') := by
      have hev := (abs_measureReal_sub_le_probTvDist (P'n.bind κ) (Q'n.bind κ)
        (measurableSet_singleton true)).trans (probTvDist_bind_le P'n Q'n κ)
      have hsq_tv : tvDist P'n Q'n ^ 2 ≤ 4 * hellingerSq P'n Q'n := by
        nlinarith [tvDist_sq_le_hellingerSq_mul_four_sub P'n Q'n, hellingerSq_nonneg P'n Q'n]
      have hsq_prob : probTvDist P'n Q'n ^ 2 ≤ 8 * (n : ℝ) * hellingerSq P' Q' := by
        rw [probTvDist_def]
        nlinarith [hellingerSq_pi_le P' Q' n, mul_nonneg (Nat.cast_nonneg n) hhell_nn]
      linarith [Real.le_sqrt_of_sq_le hsq_prob]
    have h3 := abs_bind_pi_true_sub_le_of_isDifferentiallyPrivate Q' Q hε.le n κ hDP
    rw [probTvDist_comm Q' Q] at h3
    have hdiff_ge : (1 / 3 : ℝ) ≤ |(Pn.bind κ).real {true} - (Qn.bind κ).real {true}| :=
      (by linarith : (1 / 3 : ℝ) ≤ (Pn.bind κ).real {true} - (Qn.bind κ).real {true}).trans
        (le_abs_self _)
    have hp_bound := mul_le_mul_of_nonneg_left hP' (mul_nonneg hε.le (Nat.cast_nonneg n))
    have hq_bound := mul_le_mul_of_nonneg_left hQ' (mul_nonneg hε.le (Nat.cast_nonneg n))
    have hsum_le : (1 / 3 : ℝ) ≤ 2 * (ε * (n : ℝ) * τ) +
        Real.sqrt (8 * (n : ℝ) * hellingerSq P' Q') := by
      linarith [abs_sub_le ((Pn.bind κ).real {true}) ((P'n.bind κ).real {true})
        ((Qn.bind κ).real {true}), abs_sub_le ((P'n.bind κ).real {true})
        ((Q'n.bind κ).real {true}) ((Qn.bind κ).real {true})]
    rcases le_total (1 / 6 : ℝ) (2 * (ε * (n : ℝ) * τ)) with h_eps | h_hell
    · nlinarith [mul_nonneg h1τ_nn hhell_nn, Nat.cast_nonneg (α := ℝ) n]
    · have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6)
        (by linarith : (1 / 6 : ℝ) ≤ Real.sqrt (8 * (n : ℝ) * hellingerSq P' Q')) 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hprod_nn := mul_nonneg (Nat.cast_nonneg n) hhell_nn
      have h_mul : (n : ℝ) * hellingerSq P' Q' ≤
          2 * ((n : ℝ) * ((1 - τ) * hellingerSq P' Q')) := by nlinarith
      linarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hε.le (dpExcessMass_nonneg ε P Q))]
  · have hnε := half_lt_mul_of_pureDP_test ε n κ hDP hP_err hQ_err
    have hετ : (1 / 2 : ℝ) * ε ≤ ε * τ := by nlinarith
    nlinarith [mul_nonneg h1τ_nn hhell_nn, Nat.cast_nonneg (α := ℝ) n]

/-- **Canonne--KMSU pure-privacy testing lower bound**: for any $\varepsilon > 0$,
$n \in \mathbb{N}$, probability measures $P, Q$ on $X$, and pure $\varepsilon$-DP binary Markov
kernel $\kappa : (\mathrm{Fin}\,n \to X) \to \mathcal{P}(\mathrm{Bool})$ achieving Type~I and
Type~II errors at most $1 / 3$ on $P^{\otimes n}$ and $Q^{\otimes n}$, there exist probability
measures $P', Q'$ on $X$ (satisfying $P' \approx_{\varepsilon, 0} Q'$,
$\mathrm{probTvDist}(P, P') \le \tau_\varepsilon(P, Q)$, and
$\mathrm{probTvDist}(Q, Q') \le \tau_\varepsilon(P, Q)$ whenever $\tau_\varepsilon(P, Q) < 1$) such
that
$1 \le 576 \cdot n \cdot \bigl(\varepsilon \tau_\varepsilon(P, Q) +
(1 - \tau_\varepsilon(P, Q)) H^2(P', Q')\bigr)$. -/
theorem canonneKMSU_private_testing_lower_bound {X : Type*} [MeasurableSpace X]
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hDP : IsDifferentiallyPrivate (fun x ↦ (κ x : Measure Bool)) ε 0)
    (hP_err : ((Measure.pi fun _ : Fin n ↦ P).bind κ).real {false} ≤ 1 / 3)
    (hQ_err : ((Measure.pi fun _ : Fin n ↦ Q).bind κ).real {true} ≤ 1 / 3) :
    ∃ P' Q' : Measure X, IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      (dpExcessMass ε P Q < 1 → IsApproxIndistinguishable ε 0 P' Q' ∧
        probTvDist P P' ≤ dpExcessMass ε P Q ∧ probTvDist Q Q' ≤ dpExcessMass ε P Q) ∧
      1 ≤ 576 * (n : ℝ) *
        (ε * dpExcessMass ε P Q + (1 - dpExcessMass ε P Q) * hellingerSq P' Q') := by
  by_cases hτ : dpExcessMass ε P Q < 1
  · obtain ⟨P', Q', hP', hQ', hInd, hp1, hq1, -, -⟩ := exists_dpTesting_clipped_measures hε.le hτ
    exact ⟨P', Q', hP', hQ', fun _ ↦ ⟨hInd, hp1, hq1⟩,
      canonneKMSU_private_testing_lower_bound_of_clipped hε n hp1 hq1 κ hDP hP_err hQ_err⟩
  · have hτ1 := le_antisymm (dpExcessMass_le_one ε P Q) (not_lt.mp hτ)
    have hnε := half_lt_mul_of_pureDP_test ε n κ hDP hP_err hQ_err
    refine ⟨P, Q, ‹_›, ‹_›, fun hlt ↦ absurd hlt hτ, ?_⟩
    rw [hτ1, sub_self, zero_mul, add_zero, mul_one]; linarith

/-- Discrete `IsPureDP` specialization of `canonneKMSU_private_testing_lower_bound` for discrete
Markov kernels $M : (\mathrm{Fin}\,n \to X) \to \mathrm{Bool} \to \mathbb{R}$. -/
theorem canonneKMSU_private_testing_lower_bound_isPureDP {X : Type*} [MeasurableSpace X]
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : (Fin n → X) → Bool → ℝ) (hM : IsDiscreteMarkovKernel M)
    (hDP : IsPureDP AdjacentDatasets M ε) (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hκ : ∀ x, (κ x : Measure Bool) = hM.toMeasure x)
    (hP_err : ((Measure.pi fun _ : Fin n ↦ P).bind κ).real {false} ≤ 1 / 3)
    (hQ_err : ((Measure.pi fun _ : Fin n ↦ Q).bind κ).real {true} ≤ 1 / 3) :
    ∃ P' Q' : Measure X, IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      (dpExcessMass ε P Q < 1 → IsApproxIndistinguishable ε 0 P' Q' ∧
        probTvDist P P' ≤ dpExcessMass ε P Q ∧ probTvDist Q Q' ≤ dpExcessMass ε P Q) ∧
      1 ≤ 576 * (n : ℝ) *
        (ε * dpExcessMass ε P Q + (1 - dpExcessMass ε P Q) * hellingerSq P' Q') :=
  canonneKMSU_private_testing_lower_bound hε n κ
    (by simpa [hκ] using hDP.isDifferentiallyPrivate_toMeasure hM) hP_err hQ_err

end CanonneKMSUTesting

/-! ### Acharya–Sun--Zhang approximate-privacy Le Cam coupling lower bound -/

section AcharyaSunZhangTesting

/-- Telescoping Hamming-chain probability inequality for $(\varepsilon, \delta)$-differentially
private learning rules ($\varepsilon, \delta \ge 0$): along any $k$-step `AdjacentDatasets` chain
from $x$ to $y$ and measurable event $E$,
$e^{-k\varepsilon} A(x).\mathrm{real}(E) \le A(y).\mathrm{real}(E) + k\delta$. -/
theorem IsDifferentiallyPrivate.exp_neg_mul_measureReal_le_of_adjChain {X Y : Type*}
    [MeasurableSpace Y] {n : ℕ} {A : (Fin n → X) → Measure Y} {ε δ : ℝ}
    (hA : IsDifferentiallyPrivate A ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∀ {k : ℕ} {x y : Fin n → X}, AdjChain AdjacentDatasets k x y →
      ∀ {E : Set Y}, MeasurableSet E →
        Real.exp (-(k : ℝ) * ε) * (A x).real E ≤ (A y).real E + (k : ℝ) * δ
  | 0, x, y, hchain, E, _ => by cases hchain; simp
  | k + 1, x, y, @AdjChain.succ _ _ _ _ z _ hxz hzy, E, hE => by
    have ih := hA.exp_neg_mul_measureReal_le_of_adjChain hε hδ hxz hE
    have hstep :=
      ((isDifferentiallyPrivate_iff A ε δ).mp hA z y hzy).approxIndistinguishableReal hE |>.1
    have hexp_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
    have h1 := mul_le_mul_of_nonneg_left hstep hexp_pos.le
    have h2 := mul_le_mul_of_nonneg_left ih hexp_pos.le
    rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    push_cast; rw [show -((k : ℝ) + 1) * ε = -ε + -(k : ℝ) * ε by ring, Real.exp_add, mul_assoc]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ]

/-- Pointwise Hamming-distance error lower bound for $(\varepsilon, \delta)$-differentially private
probability rules ($\varepsilon, \delta \ge 0$): for any $x, y \in X^n$ and measurable event $E$,
$e^{-d_H(x, y)\varepsilon} - d_H(x, y)\delta \le
(1 - A(x).\mathrm{real}(E)) + A(y).\mathrm{real}(E)$. -/
theorem IsDifferentiallyPrivate.one_sub_measureReal_add_le_of_hammingDist {X Y : Type*}
    [DecidableEq X] [MeasurableSpace Y] {n : ℕ} {A : (Fin n → X) → Measure Y}
    [∀ x, IsProbabilityMeasure (A x)] {ε δ : ℝ}
    (hA : IsDifferentiallyPrivate A ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (x y : Fin n → X) {E : Set Y} (hE : MeasurableSet E) :
    Real.exp (-(hammingDist x y : ℝ) * ε) - (hammingDist x y : ℝ) * δ ≤
      (1 - (A x).real E) + (A y).real E := by
  have hchain := hA.exp_neg_mul_measureReal_le_of_adjChain hε hδ
    (adjChain_adjacentDatasets_hammingDist x y) hE
  have hexp_le : Real.exp (-(hammingDist x y : ℝ) * ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (hammingDist x y)])
  nlinarith [Real.exp_pos (-(hammingDist x y : ℝ) * ε),
    sub_nonneg.mpr (measureReal_le_one_of_prob (A x) E)]

/-- **Acharya--Sun--Zhang $(\varepsilon, \delta)$-DP Le Cam coupling lower bound**: for any
$n \in \mathbb{N}$, $\varepsilon, \delta, D \ge 0$, probability measures $\mu, \nu$ on
$\mathrm{Fin}\,n \to X$ coupled by $\pi$ with $\pi$-integrable Hamming distance and
$\int d_H(z_1, z_2)\,d\pi(z) \le D$, and any $(\varepsilon, \delta)$-DP binary Markov kernel
$\kappa : (\mathrm{Fin}\,n \to X) \to \mathcal{P}(\mathrm{Bool})$,
$0.9 e^{-10\varepsilon D} - 10 D \delta \le
(\mu \circ \kappa).\mathrm{real}\{\mathrm{false}\} +
(\nu \circ \kappa).\mathrm{real}\{\mathrm{true}\}$. -/
theorem dp_leCam_coupling_lower_bound {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (n : ℕ) {ε δ D : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    {μ ν : Measure (Fin n → X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π_coup : Measure ((Fin n → X) × (Fin n → X))} (hπ : TauCeti.IsCoupling π_coup μ ν)
    (hint : Integrable (fun z : (Fin n → X) × (Fin n → X) ↦ (hammingDist z.1 z.2 : ℝ)) π_coup)
    (hdist : ∫ z : (Fin n → X) × (Fin n → X), (hammingDist z.1 z.2 : ℝ) ∂π_coup ≤ D)
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hDP : IsDifferentiallyPrivate (fun x ↦ (κ x : Measure Bool)) ε δ) :
    0.9 * Real.exp (-10 * ε * D) - 10 * D * δ ≤
      (μ.bind κ).real {false} + (ν.bind κ).real {true} := by
  have hπ_prob : IsProbabilityMeasure π_coup := hπ.isProbabilityMeasure
  let p : (Fin n → X) → ℝ := fun x ↦ (κ x : Measure Bool).real {true}
  have hp_int_μ := integrable_kernel_real_true μ κ
  have hp_int_ν := integrable_kernel_real_true ν κ
  have hp1_int : Integrable (fun x ↦ 1 - p x) μ := (integrable_const 1).sub hp_int_μ
  have hint1 : Integrable (fun z ↦ 1 - p z.1) π_coup := hπ.integrable_comp_fst hp1_int
  have hint2 : Integrable (fun z ↦ p z.2) π_coup := hπ.integrable_comp_snd hp_int_ν
  have h_err_eq : (μ.bind κ).real {false} + (ν.bind κ).real {true} =
      ∫ z : (Fin n → X) × (Fin n → X), ((1 - p z.1) + p z.2) ∂π_coup := by
    have hμ_false : (μ.bind κ).real {false} = ∫ x, (1 - p x) ∂μ :=
      (prob_bind_apply_bool μ κ false).trans
        (integral_congr_ae (ae_of_all _ fun x ↦ bool_kernel_real_false_eq κ x))
    rw [integral_add hint1 hint2, hπ.integral_comp_fst hp1_int.aestronglyMeasurable,
      hπ.integral_comp_snd hp_int_ν.aestronglyMeasurable, hμ_false, prob_bind_apply_bool ν κ true]
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hae_zero : (fun z : (Fin n → X) × (Fin n → X) ↦ (hammingDist z.1 z.2 : ℝ)) =ᵐ[π_coup] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hint).mp
        (le_antisymm hdist (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
    have hae_one : ∀ᵐ z : (Fin n → X) × (Fin n → X) ∂π_coup, (1 - p z.1) + p z.2 = 1 := by
      filter_upwards [hae_zero] with z hz
      rw [hammingDist_eq_zero.mp (Nat.cast_eq_zero.mp hz)]; ring
    rw [h_err_eq, integral_congr_ae hae_one]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero,
      Real.exp_zero, zero_mul, sub_zero]; norm_num
  · let E : ℝ := Real.exp (-10 * ε * D)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpt : ∀ z : (Fin n → X) × (Fin n → X),
        E * (1 - (hammingDist z.1 z.2 : ℝ) / (10 * D)) - 10 * D * δ ≤
          (1 - p z.1) + p z.2 := fun z ↦ by
      set k : ℕ := hammingDist z.1 z.2
      rcases le_total (k : ℝ) (10 * D) with hkD | hkD
      · have hchain := hDP.one_sub_measureReal_add_le_of_hammingDist hε hδ z.1 z.2
          (measurableSet_singleton true)
        have hexp_le : E ≤ Real.exp (-(k : ℝ) * ε) := Real.exp_le_exp.mpr (by nlinarith)
        have hδ_le : (k : ℝ) * δ ≤ 10 * D * δ := mul_le_mul_of_nonneg_right hkD hδ
        have hfrac_nn : 0 ≤ (k : ℝ) / (10 * D) := div_nonneg (Nat.cast_nonneg k) (by positivity)
        nlinarith
      · have h_rhs_nn : 0 ≤ (1 - p z.1) + p z.2 :=
          add_nonneg (sub_nonneg.mpr (measureReal_le_one_of_prob (κ z.1) {true})) measureReal_nonneg
        have hmul_nonpos : E * (1 - (k : ℝ) / (10 * D)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hE_pos.le
            (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hkD))
        linarith [show 0 ≤ 10 * D * δ by positivity]
    have hint_const : Integrable (fun _ : (Fin n → X) × (Fin n → X) ↦ (1 : ℝ)) π_coup :=
      integrable_const 1
    have hint_div : Integrable (fun z ↦ (hammingDist z.1 z.2 : ℝ) / (10 * D)) π_coup :=
      hint.div_const (10 * D)
    have hint_sub : Integrable (fun z ↦ 1 - (hammingDist z.1 z.2 : ℝ) / (10 * D)) π_coup :=
      hint_const.sub hint_div
    have h_int_lb : ∫ z : (Fin n → X) × (Fin n → X),
        (E * (1 - (hammingDist z.1 z.2 : ℝ) / (10 * D)) - 10 * D * δ) ∂π_coup =
        E * (1 - (∫ z, (hammingDist z.1 z.2 : ℝ) ∂π_coup) / (10 * D)) - 10 * D * δ := by
      rw [integral_sub (hint_sub.const_mul E) (integrable_const (10 * D * δ)),
        integral_const_mul, integral_sub hint_const hint_div, integral_div]; simp
    have h_mono := (integral_mono ((hint_sub.const_mul E).sub (integrable_const (10 * D * δ)))
      (hint1.add hint2) hpt).trans_eq' h_int_lb
    change E * (1 - (∫ z, (hammingDist z.1 z.2 : ℝ) ∂π_coup) / (10 * D)) - 10 * D * δ ≤
      ∫ z, ((1 - p z.1) + p z.2) ∂π_coup at h_mono
    rw [← h_err_eq] at h_mono
    have h_frac : (∫ z, (hammingDist z.1 z.2 : ℝ) ∂π_coup) / (10 * D) ≤ 1 / 10 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    exact (by nlinarith : 0.9 * E - 10 * D * δ ≤
      E * (1 - (∫ z, (hammingDist z.1 z.2 : ℝ) ∂π_coup) / (10 * D)) - 10 * D * δ).trans h_mono

/-- Discrete `IsApproxDP` specialization of `dp_leCam_coupling_lower_bound`. -/
theorem dp_leCam_coupling_lower_bound_isApproxDP {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (n : ℕ) {ε δ D : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    {μ ν : Measure (Fin n → X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π_coup : Measure ((Fin n → X) × (Fin n → X))} (hπ : TauCeti.IsCoupling π_coup μ ν)
    (hint : Integrable (fun z : (Fin n → X) × (Fin n → X) ↦ (hammingDist z.1 z.2 : ℝ)) π_coup)
    (hdist : ∫ z : (Fin n → X) × (Fin n → X), (hammingDist z.1 z.2 : ℝ) ∂π_coup ≤ D)
    (M : (Fin n → X) → Bool → ℝ) (hM : IsDiscreteMarkovKernel M)
    (hDP : IsApproxDP AdjacentDatasets M ε δ) (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ]
    (hκ : ∀ x, (κ x : Measure Bool) = hM.toMeasure x) :
    0.9 * Real.exp (-10 * ε * D) - 10 * D * δ ≤
      (μ.bind κ).real {false} + (ν.bind κ).real {true} :=
  dp_leCam_coupling_lower_bound n hε hδ hD hπ hint hdist κ
    (by simpa [hκ] using (isDifferentiallyPrivate_toMeasure_iff hM ε δ).mpr hDP)

end AcharyaSunZhangTesting

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private lemma integral_bool_eq (μ : Measure Bool) [IsFiniteMeasure μ] (f : Bool → ℝ) :
    ∫ x, f x ∂μ = μ.real {true} * f true + μ.real {false} * f false := by
  have hind (b : Bool) : ({b} : Set Bool).indicator f =
      ({b} : Set Bool).indicator (fun _ ↦ f b) := by ext x; by_cases hx : x = b <;> simp [hx]
  have hval (b : Bool) : ∫ x, ({b} : Set Bool).indicator f x ∂μ = μ.real {b} * f b := by
    rw [hind b, integral_indicator_const (f b) (measurableSet_singleton b),
      Measure.real, smul_eq_mul]
  rw [show f = fun b ↦ ({true} : Set Bool).indicator f b +
      ({false} : Set Bool).indicator f b from funext fun b ↦ by cases b <;> simp,
    integral_add (hind true ▸ (integrable_const _).indicator (measurableSet_singleton true))
      (hind false ▸ (integrable_const _).indicator (measurableSet_singleton false)),
    hval true, hval false]
  simp

private lemma term_rnDeriv_bool (A B : Measure Bool) [IsFiniteMeasure A] [IsFiniteMeasure B]
    (ε : ℝ) (b : Bool) :
    (A + B).real {b} *
        max ((A.rnDeriv (A + B) b).toReal - Real.exp ε * (B.rnDeriv (A + B) b).toReal) 0 =
      max (A.real {b} - Real.exp ε * B.real {b}) 0 := by
  set μ := A + B
  by_cases hμb : μ {b} = 0
  · simp [Measure.real, hμb,
      nonpos_iff_eq_zero.mp ((Measure.le_add_right le_rfl {b}).trans_eq hμb),
      nonpos_iff_eq_zero.mp ((Measure.le_add_left le_rfl {b}).trans_eq hμb)]
  · have hμ_pos : 0 < μ.real {b} := ENNReal.toReal_pos hμb (measure_ne_top μ {b})
    rw [Measure.rnDeriv_eq_measure_singleton_div hμb (measure_ne_top μ {b}),
      Measure.rnDeriv_eq_measure_singleton_div hμb (measure_ne_top μ {b}),
      ENNReal.toReal_div, ENNReal.toReal_div, ← Measure.real, ← Measure.real, ← Measure.real,
      mul_max_of_nonneg _ _ hμ_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hμ_pos.ne',
      mul_left_comm, mul_div_cancel₀ _ hμ_pos.ne']

/-- Exact closed-form evaluation of `dpExcessMass ε P Q` for finite measures $P, Q$ on `Bool`. -/
theorem dpExcessMass_bool_eq (ε : ℝ) (P Q : Measure Bool)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    dpExcessMass ε P Q =
      max (max (P.real {true} - Real.exp ε * Q.real {true}) 0 +
           max (P.real {false} - Real.exp ε * Q.real {false}) 0)
          (max (Q.real {true} - Real.exp ε * P.real {true}) 0 +
           max (Q.real {false} - Real.exp ε * P.real {false}) 0) := by
  dsimp only [dpExcessMass]
  rw [integral_bool_eq (P + Q), integral_bool_eq (P + Q),
    term_rnDeriv_bool P Q ε true, term_rnDeriv_bool P Q ε false]
  have h1 := term_rnDeriv_bool Q P ε true; have h2 := term_rnDeriv_bool Q P ε false
  simp only [add_comm Q P] at h1 h2; rw [h1, h2]

/-- Saturation witness on `Bool`: orthogonal Dirac measures $\delta_{\mathrm{true}}$ and
$\delta_{\mathrm{false}}$ achieve $\tau_\varepsilon(\delta_{\mathrm{true}},
\delta_{\mathrm{false}}) = 1$ for every $\varepsilon \in \mathbb{R}$. -/
theorem dpExcessMass_dirac_bool (ε : ℝ) :
    dpExcessMass ε (Measure.dirac true) (Measure.dirac false) = 1 := by
  rw [dpExcessMass_bool_eq]
  simp [Measure.real, max_eq_right (neg_nonpos.mpr (Real.exp_pos ε).le)]

/-- Non-trivial interior witness on `Bool`: at $\varepsilon = 0$,
$\tau_0(\mathrm{Ber}(3/4), \mathrm{Ber}(1/4)) = 1 / 2 \in (0, 1)$. -/
theorem dpExcessMass_bernoulli_bool :
    dpExcessMass 0
      (bernoulliMeasure true false ⟨3 / 4, by norm_num⟩)
      (bernoulliMeasure true false ⟨1 / 4, by norm_num⟩) = 1 / 2 := by
  rw [dpExcessMass_bool_eq,
    (bernoulli_real_true_false _).1, (bernoulli_real_true_false _).2,
    (bernoulli_real_true_false _).1, (bernoulli_real_true_false _).2]
  norm_num

/-- Joint non-vacuity witness on `Bool` for the Bernoulli, Canonne--KMSU, and Acharya--Sun--Zhang
hypothesis testing lower bounds using a constant coin-flip Markov kernel. -/
theorem exists_canonneKMSU_and_leCam_witness_bool :
    ∃ (κ : Kernel (Fin 1 → Bool) Bool),
      IsMarkovKernel κ ∧
      IsDifferentiallyPrivate (fun x ↦ (κ x : Measure Bool)) 1 0 ∧
      ((Measure.pi fun _ : Fin 1 ↦
          bernoulliMeasure true false ⟨5 / 8, by norm_num⟩).bind κ).real {false} +
        ((Measure.pi fun _ : Fin 1 ↦
          bernoulliMeasure true false ⟨3 / 8, by norm_num⟩).bind κ).real {true} = 1 ∧
      (1 / 4 : ℝ) ≤
        ((Measure.pi fun _ : Fin 1 ↦
            bernoulliMeasure true false ⟨3 / 8, by norm_num⟩).bind κ).real {false} +
          ((Measure.pi fun _ : Fin 1 ↦
            bernoulliMeasure true false ⟨5 / 8, by norm_num⟩).bind κ).real {true} := by
  let coin : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let κ : Kernel (Fin 1 → Bool) Bool := Kernel.const (Fin 1 → Bool) coin
  refine ⟨κ, inferInstance, (isDifferentiallyPrivate_const coin).mono zero_le_one le_rfl, ?_, ?_⟩
  · have h_eval (p : unitInterval) (b : Bool) :
        ((Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false p).bind κ).real {b} =
          coin.real {b} := by rw [prob_bind_apply_bool]; simp [κ]
    rw [h_eval _ false, h_eval _ true,
      (bernoulli_real_true_false ⟨1 / 2, by norm_num⟩).1,
      (bernoulli_real_true_false ⟨1 / 2, by norm_num⟩).2]
    norm_num
  · have hmin : 2 * (1 / 8 : ℝ) ≤ min ((1 / 2 : ℝ) * (1 - 1 / 2))
        (Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2) / (1 : ℕ))) := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / (1 : ℕ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    convert bernoulli_testing_error_lower_bound (n := 1) (p := 1 / 2) (α := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) hmin (by norm_num) (by norm_num) κ
      using 4 <;> ext1 <;> congr 1 <;> ext <;> norm_num

end Witnesses

end InformationTheory
