module

public import PaperLib.InformationTheory.ChannelCapacity.DeterministicIdentification.Defs
public import PaperLib.InformationTheory.ChannelCapacity.DeterministicIdentification.Channels
public import PaperLib.InformationTheory.Renyi.Hellinger

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Hellinger-Affinity Converse Bounds and Canonical Channel Converses

Product tensorization of Hellinger integrals and Hellinger affinity across finite product measures
and $n$-fold memoryless channels (`diKernelProduct`), pairwise Hellinger-affinity and
single-letter affinity partition converse bounds for deterministic identification codes, closed-form
single-letter Hellinger affinities for Bernoulli, Poisson, and univariate Gaussian distributions,
and unconditional linearithmic capacity upper bounds ($\dot{C}_{\mathrm{DI}} \le 0$ for
finite-image channels and $\dot{C}_{\mathrm{DI}} \le \frac{1}{2}$ for Bernoulli, peak-constrained
Poisson, power-constrained AWGN, and peak-constrained AWGN channels) under standard Lean axioms.

## Main declarations

- `PaperLib.InformationTheory.hellingerIntegral_pi_of_le_one`,
  `PaperLib.InformationTheory.ehellingerAffinity_diKernelProduct`,
  `PaperLib.InformationTheory.hellingerAffinity_diKernelProduct`: finite-product multiplicativity of
  Hellinger integrals ($0 \le \alpha \le 1$) and $n$-fold product multiplicativity of Hellinger
  affinity for memoryless channel kernels.
- `PaperLib.InformationTheory.one_sub_err_sq_add_prod_hellingerAffinity_sq_le_one`,
  `PaperLib.InformationTheory.card_le_pow_of_hellingerAffinity_partition`: pairwise
  Hellinger-affinity converse inequality and single-letter Hellinger-affinity partition upper bound
  $N \le M^n$.
- `PaperLib.InformationTheory.hellingerAffinity_bernoulli`,
  `PaperLib.InformationTheory.hellingerAffinity_bernoulli_eq_cos`,
  `PaperLib.InformationTheory.hellingerAffinity_poissonMeasure`,
  `PaperLib.InformationTheory.hellingerAffinity_gaussianReal`: closed-form single-letter Hellinger
  affinities for Bernoulli, Poisson, and equal-variance univariate Gaussian distributions.
- `PaperLib.InformationTheory.awgnPeakKernel`, `PaperLib.InformationTheory.awgnPeakKernel_apply`,
  `PaperLib.InformationTheory.isMarkovKernel_awgnPeakKernel`: peak-constrained AWGN Markov kernel on
  `Set.Icc (-Real.sqrt A) (Real.sqrt A)`.
- `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_le_zero_of_finite_range`,
  `PaperLib.InformationTheory.linearithmicDICapacity_le_zero_of_finite_range`,
  `PaperLib.InformationTheory.linearithmicDICapacity_bernoulliRestricted_le_half`,
  `PaperLib.InformationTheory.linearithmicDICapacity_bernoulli_le_half`,
  `PaperLib.InformationTheory.linearithmicDICapacity_poissonPeak_le_half`,
  `PaperLib.InformationTheory.rate_le_half_of_awgn_power_constrained`,
  `PaperLib.InformationTheory.linearithmicDICapacity_awgnPeak_le_half`: unconditional linearithmic
  DI converses for finite-image, Bernoulli, peak-constrained Poisson, power-constrained AWGN, and
  peak-constrained AWGN channels.

## References

- Mohammad J. Salariseddigh, Uzi Pereg, Holger Boche, and Christian Deppe, *Deterministic
  Identification Over Channels With Power Constraints*, IEEE ICC 2021,
  DOI `10.1109/icc42927.2021.9500406`.
- Mohammad J. Salariseddigh, Uzi Pereg, Holger Boche, and Christian Deppe, *Deterministic
  Identification Over Fading Channels*, IEEE ITW 2021, DOI `10.1109/itw46852.2021.9457587`.
- Pau Colomer, Christian Deppe, Holger Boche, and Andreas Winter, *Deterministic Identification
  Over Channels With Finite Output: A Dimensional Perspective on Superlinear Rates*, IEEE Trans.
  Inform. Theory (2025), DOI `10.1109/tit.2025.3531301`.
-/

public section

open scoped Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### Finite-product multiplicativity of Hellinger integrals and affinity -/

section ProductTensorization

private lemma hellingerIntegral_map_measurableEquiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (e : X ≃ᵐ Y) :
    hellingerIntegral α (μ.map e) (ν.map e) = hellingerIntegral α μ ν := by
  let _ : IsProbabilityMeasure (μ.map e) := ⟨by simp [Measure.map_apply e.measurable .univ]⟩
  let _ : IsProbabilityMeasure (ν.map e) := ⟨by simp [Measure.map_apply e.measurable .univ]⟩
  apply le_antisymm _ (hellingerIntegral_le_map hα₀ hα₁ e.measurable)
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    hellingerIntegral_le_map (μ := μ.map e) (ν := ν.map e) hα₀ hα₁ e.symm.measurable

private lemma ofReal_prod_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Finite-product multiplicativity of Hellinger integrals ($0 \le \alpha \le 1$)**: for any
finite index type `ι`, measurable spaces `Y i`, probability measures `μ i` and `ν i` on `Y i`,
and real order `0 ≤ α ≤ 1`,
`hellingerIntegral α (Measure.pi μ) (Measure.pi ν) = ∏ i, hellingerIntegral α (μ i) (ν i)`. -/
theorem hellingerIntegral_pi_of_le_one.{u, v} {ι : Type u} [Fintype ι] {Y : ι → Type v}
    [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    hellingerIntegral α (Measure.pi μ) (Measure.pi ν) = ∏ i, hellingerIntegral α (μ i) (ν i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (β : Type u) [Fintype β] ↦ ∀ {Z : β → Type v} [∀ i, MeasurableSpace (Z i)]
      (μ' ν' : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μ' i)]
      [∀ i, IsProbabilityMeasure (ν' i)],
      hellingerIntegral α (Measure.pi μ') (Measure.pi ν') =
        ∏ i : β, hellingerIntegral α (μ' i) (ν' i))
    ?_ ?_ ?_ ι μ ν
  · intro β γ _ e ih Z _ μ' ν' _ _
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    let e_meas : (∀ j, Z (e j)) ≃ᵐ (∀ i, Z i) := MeasurableEquiv.piCongrLeft Z e
    have hμ := Measure.pi_map_piCongrLeft e μ'
    have hν := Measure.pi_map_piCongrLeft e ν'
    rw [← hμ, ← hν, hellingerIntegral_map_measurableEquiv hα₀ hα₁ e_meas,
      ih (fun j ↦ μ' (e j)) (fun j ↦ ν' (e j))]
    exact e.prod_comp (fun i ↦ hellingerIntegral α (μ' i) (ν' i))
  · intro Z _ μ' ν' _ _
    have heq : Measure.pi μ' = Measure.pi ν' := Measure.ext fun s _ ↦ by
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        rw [hs, measure_univ, measure_univ]
    rw [heq, hellingerIntegral_self (Measure.pi ν') hα₀, measure_univ, Finset.univ_eq_empty,
      Finset.prod_empty]
  · intro β _ ih Z _ μ' ν' _ _
    let e_meas := (MeasurableEquiv.piOptionEquivProd Z).symm
    have hμ := Measure.pi_map_piOptionEquivProd μ'
    have hν := Measure.pi_map_piOptionEquivProd ν'
    rw [← hμ, ← hν, hellingerIntegral_map_measurableEquiv hα₀ hα₁ e_meas,
      hellingerIntegral_prod_of_le_one hα₀ hα₁,
      ih (fun i ↦ μ' (some i)) (fun i ↦ ν' (some i)), Fintype.prod_option, mul_comm]

/-- Multiplicativity of extended Hellinger affinity across $n$-fold memoryless kernel product
measures. -/
theorem ehellingerAffinity_diKernelProduct {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    (n : ℕ) (u v : Fin n → X) :
    ehellingerAffinity (diKernelProduct W n u) (diKernelProduct W n v) =
      ∏ t : Fin n, ehellingerAffinity (W (u t)) (W (v t)) := by
  rw [ehellingerAffinity_def, diKernelProduct_def, diKernelProduct_def,
    hellingerIntegral_pi_of_le_one _ _ (by norm_num) (by norm_num)]
  simp_rw [← ehellingerAffinity_def]

/-- Multiplicativity of real-valued Hellinger affinity across $n$-fold memoryless kernel product
measures. -/
theorem hellingerAffinity_diKernelProduct {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    (n : ℕ) (u v : Fin n → X) :
    hellingerAffinity (diKernelProduct W n u) (diKernelProduct W n v) =
      ∏ t : Fin n, hellingerAffinity (W (u t)) (W (v t)) := by
  have hlhs : 0 ≤ hellingerAffinity (diKernelProduct W n u) (diKernelProduct W n v) :=
    hellingerAffinity_nonneg _ _
  have hrhs : 0 ≤ ∏ t : Fin n, hellingerAffinity (W (u t)) (W (v t)) :=
    Finset.prod_nonneg fun t _ ↦ hellingerAffinity_nonneg _ _
  apply (ENNReal.ofReal_eq_ofReal_iff hlhs hrhs).mp
  rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_diKernelProduct,
    ofReal_prod_of_nonneg Finset.univ (fun t _ ↦ hellingerAffinity_nonneg _ _)]
  simp_rw [ehellingerAffinity_eq_ofReal_hellingerAffinity]

end ProductTensorization

/-! ### Hellinger-affinity product converse and partition bound -/

section ConverseBounds

/-- **Hellinger-affinity product converse inequality**: for any $(n, N, \lambda_1, \lambda_2)$ DI
code `C` for a Markov kernel `W` with $\lambda_1, \lambda_2 \ge 0$, $\lambda_1 + \lambda_2 \le 1$,
and any distinct messages `i ≠ j`, the sum of $(1 - \lambda_1 - \lambda_2)^2$ and the squared
$n$-fold product of single-letter Hellinger affinities is at most $1$. -/
theorem one_sub_err_sq_add_prod_hellingerAffinity_sq_le_one {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {n N : ℕ} {C : DICode X Y n N} {lam₁ lam₂ : ℝ}
    (hC : IsDICode W C lam₁ lam₂) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ ≤ 1) {i j : Fin N} (hij : i ≠ j) :
    (1 - lam₁ - lam₂) ^ 2 +
      (∏ t : Fin n, hellingerAffinity (W (C.codeword i t)) (W (C.codeword j t))) ^ 2 ≤ 1 := by
  let Pᵢ := diKernelProduct W n (C.codeword i)
  let Pⱼ := diKernelProduct W n (C.codeword j)
  rcases (isDICode_iff W C lam₁ lam₂).mp hC with ⟨hmeas, h1, h2⟩
  have hPi_ge : 1 - ENNReal.ofReal lam₁ ≤ Pᵢ (C.region i) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hlam₁,
      ← ENNReal.ofReal_toReal (measure_ne_top Pᵢ (C.region i)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (h1 i)
  have hPj_le : Pⱼ (C.region i) ≤ ENNReal.ofReal lam₂ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Pⱼ (C.region i)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (h2 j i hij.symm)
  have hexcess : ENNReal.ofReal (1 - lam₁ - lam₂) ≤
      ⨆ (A : Set (Fin n → Y)) (_ : MeasurableSet A), Pᵢ A - Pⱼ A := by
    refine le_trans ?_
      (le_iSup₂ (f := fun (A : Set (Fin n → Y)) (_ : MeasurableSet A) ↦ Pᵢ A - Pⱼ A)
        (C.region i) (hmeas i))
    rw [ENNReal.ofReal_sub (1 - lam₁) hlam₂, ENNReal.ofReal_sub 1 hlam₁, ENNReal.ofReal_one]
    exact tsub_le_tsub hPi_ge hPj_le
  have hetv : ENNReal.ofReal (2 * (1 - lam₁ - lam₂)) ≤ etvDist Pᵢ Pⱼ := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hexcess 2
  have hsq_enn : ENNReal.ofReal ((2 * (1 - lam₁ - lam₂)) ^ 2) ≤
      ENNReal.ofReal (4 * (1 - hellingerAffinity Pᵢ Pⱼ ^ 2)) := by
    have hnonneg : 0 ≤ 2 * (1 - lam₁ - lam₂) := by linarith
    rw [ENNReal.ofReal_pow hnonneg 2]
    refine (pow_le_pow_left' hetv 2).trans ?_
    refine etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq.trans_eq ?_
    rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ← ENNReal.ofReal_pow (hellingerAffinity_nonneg Pᵢ Pⱼ) 2,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sq_nonneg _),
      ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  have haff_le : hellingerAffinity Pᵢ Pⱼ ≤ 1 := hellingerAffinity_le_one Pᵢ Pⱼ
  have hrhs_nn : 0 ≤ 4 * (1 - hellingerAffinity Pᵢ Pⱼ ^ 2) := by
    nlinarith [hellingerAffinity_nonneg Pᵢ Pⱼ]
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hsq_enn
  rw [← hellingerAffinity_diKernelProduct W n (C.codeword i) (C.codeword j)]
  change (1 - lam₁ - lam₂) ^ 2 + hellingerAffinity Pᵢ Pⱼ ^ 2 ≤ 1
  linarith

/-- **Single-letter Hellinger-affinity partition bound**: if `β : X → Fin M` (`1 ≤ M`) partitions
`X` into cells of single-letter Hellinger affinity at least `η > 0` and
`1 < (1 - lam₁ - lam₂) ^ 2 + η ^ (2 * n)`, then any `(n, N, lam₁, lam₂)` DI code with
`0 ≤ lam₁`, `0 ≤ lam₂`, and `lam₁ + lam₂ ≤ 1` satisfies `N ≤ M ^ n`. -/
theorem card_le_pow_of_hellingerAffinity_partition {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {n N : ℕ} {C : DICode X Y n N} {lam₁ lam₂ : ℝ}
    (hC : IsDICode W C lam₁ lam₂) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη₀ : 0 < η) (β : X → Fin M)
    (hβ : ∀ x x', β x = β x' → η ≤ hellingerAffinity (W x) (W x'))
    (hsep : 1 < (1 - lam₁ - lam₂) ^ 2 + η ^ (2 * n)) :
    N ≤ M ^ n := by
  rcases le_or_gt N 1 with hN1 | _
  · exact hN1.trans (Nat.one_le_pow n M hM)
  · by_contra! hlt
    have hcard : Fintype.card (Fin n → Fin M) < Fintype.card (Fin N) := by
      simpa [Fintype.card_pi] using hlt
    obtain ⟨i, j, hij, hβij⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin N ↦ fun t : Fin n ↦ β (C.codeword k t))
        hcard
    have hη_le_prod : η ^ n ≤
        ∏ t : Fin n, hellingerAffinity (W (C.codeword i t)) (W (C.codeword j t)) := by
      calc η ^ n
          = ∏ _t : Fin n, η := by simp
        _ ≤ ∏ t : Fin n, hellingerAffinity (W (C.codeword i t)) (W (C.codeword j t)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hη₀.le) fun t _ ↦
              hβ _ _ (congrFun hβij t)
    have hη_sq : η ^ (2 * n) ≤
        (∏ t : Fin n, hellingerAffinity (W (C.codeword i t)) (W (C.codeword j t))) ^ 2 := by
      rw [mul_comm 2 n, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hη₀.le n) hη_le_prod 2
    have hconv := one_sub_err_sq_add_prod_hellingerAffinity_sq_le_one W hC hlam₁ hlam₂ hsum hij
    linarith

end ConverseBounds

/-! ### Closed-form single-letter Hellinger affinities -/

section SingleLetterAffinities

private lemma absolutelyContinuous_count (μ : Measure ℕ) : μ ≪ Measure.count :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [Measure.count_eq_zero_iff.mp hs, measure_empty]

private lemma rnDeriv_count_apply (μ : Measure ℕ) (n : ℕ) :
    μ.rnDeriv Measure.count n = μ {n} := by
  have hμ : μ = Measure.count.withDensity (fun k : ℕ ↦ μ {k}) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count]
    have hcnt := lintegral_countable' (μ := μ) (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs, setLIntegral_one] at hcnt
    rw [hcnt]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  have hrn := Measure.rnDeriv_withDensity Measure.count
    (Measurable.of_discrete (f := fun k : ℕ ↦ μ {k}))
  rw [← hμ] at hrn
  exact Measure.ae_count_iff.mp hrn n

/-- Closed-form Hellinger affinity for binary Bernoulli distributions on `Fin 2`. -/
theorem hellingerAffinity_bernoulli {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    hellingerAffinity (PaperLib.InformationTheory.bernoulliMeasure p)
        (PaperLib.InformationTheory.bernoulliMeasure q) =
      Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) := by
  let _ : IsProbabilityMeasure (PaperLib.InformationTheory.bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp
  let _ : IsProbabilityMeasure (PaperLib.InformationTheory.bernoulliMeasure q) :=
    isProbabilityMeasure_bernoulliMeasure hq
  apply (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _) (by positivity)).mp
  rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
    hellingerIntegral_fintype (PaperLib.InformationTheory.bernoulliMeasure p)
      (by norm_num) (by norm_num),
    Fin.sum_univ_two]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12, bernoulliMeasure_singleton_zero, bernoulliMeasure_singleton_zero,
    bernoulliMeasure_singleton_one, bernoulliMeasure_singleton_one,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hp.2) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hq.2) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hp.1 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hq.1 (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (sub_nonneg.mpr hp.2), ← Real.sqrt_mul hp.1,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), add_comm]

/-- Trigonometric form of the Bernoulli Hellinger affinity in terms of `Real.arcsin (Real.sqrt p)`
and `Real.arcsin (Real.sqrt q)`. -/
theorem hellingerAffinity_bernoulli_eq_cos {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    hellingerAffinity (PaperLib.InformationTheory.bernoulliMeasure p)
        (PaperLib.InformationTheory.bernoulliMeasure q) =
      Real.cos (Real.arcsin (Real.sqrt p) - Real.arcsin (Real.sqrt q)) := by
  rw [hellingerAffinity_bernoulli hp hq, Real.cos_sub,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp.2),
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg q]) (Real.sqrt_le_one.mpr hq.2),
    Real.cos_arcsin, Real.cos_arcsin, Real.sq_sqrt hp.1, Real.sq_sqrt hq.1,
    ← Real.sqrt_mul (sub_nonneg.mpr hp.2), ← Real.sqrt_mul hp.1, add_comm]

/-- Closed-form Hellinger affinity between Poisson distributions `poissonMeasure r₁` and
`poissonMeasure r₂`. -/
theorem hellingerAffinity_poissonMeasure (r₁ r₂ : ℝ≥0) :
    hellingerAffinity (ProbabilityTheory.poissonMeasure r₁)
        (ProbabilityTheory.poissonMeasure r₂) =
      Real.exp (-((Real.sqrt r₁ - Real.sqrt r₂) ^ 2 / 2)) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _) (Real.exp_nonneg _)).mp
  rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
    hellingerIntegral_eq_lintegral_rnDeriv_mul (absolutelyContinuous_count _)
      (by norm_num) (by norm_num),
    lintegral_count]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  let term : ℕ → ℝ := fun n ↦
    Real.exp (-((r₁ : ℝ) + (r₂ : ℝ)) / 2) *
      ((Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ)) ^ n / (n.factorial : ℝ))
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := fun n ↦ by
    dsimp [term]
    positivity
  have hcongr :
      (fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure r₁).rnDeriv Measure.count n ^ (1 / 2 : ℝ) *
        (ProbabilityTheory.poissonMeasure r₂).rnDeriv Measure.count n ^ (1 - 1 / 2 : ℝ)) =
      fun n : ℕ ↦ ENNReal.ofReal (term n) := by
    ext n
    rw [h12, rnDeriv_count_apply, rnDeriv_count_apply,
      ProbabilityTheory.poissonMeasure_singleton, ProbabilityTheory.poissonMeasure_singleton]
    set a₁ : ℝ := Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ n / (n.factorial : ℝ)
    set a₂ : ℝ := Real.exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ n / (n.factorial : ℝ)
    have ha₁ : 0 ≤ a₁ := by positivity
    have ha₂ : 0 ≤ a₂ := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg ha₁ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg ha₂ (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul ha₁]
    congr 1
    have hsq : term n ^ 2 = a₁ * a₂ := by
      dsimp [term, a₁, a₂]
      rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm n 2, pow_mul,
        mul_pow, Real.sq_sqrt r₁.coe_nonneg, Real.sq_sqrt r₂.coe_nonneg, mul_pow]
      have hexp : ((2 : ℕ) : ℝ) * (-((r₁ : ℝ) + (r₂ : ℝ)) / 2) = -(r₁ : ℝ) + -(r₂ : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.exp_add]
      ring
    rw [← hsq, Real.sqrt_sq (hterm_nn n)]
  rw [hcongr]
  have hsum : HasSum term
      (Real.exp (-((r₁ : ℝ) + (r₂ : ℝ)) / 2) *
        Real.exp (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ))) := by
    rw [congrFun Real.exp_eq_exp_ℝ (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ))]
    exact (NormedSpace.expSeries_div_hasSum_exp
      (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ))).mul_left
      (Real.exp (-((r₁ : ℝ) + (r₂ : ℝ)) / 2))
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum.summable, hsum.tsum_eq]
  congr 1
  rw [← Real.exp_add]
  congr 1
  nlinarith [Real.sq_sqrt r₁.coe_nonneg, Real.sq_sqrt r₂.coe_nonneg]

/-- Closed-form Hellinger affinity between equal-variance univariate Gaussian distributions
`gaussianReal x v` and `gaussianReal y v` for `0 < v`. -/
theorem hellingerAffinity_gaussianReal (x y : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    hellingerAffinity (ProbabilityTheory.gaussianReal x v)
        (ProbabilityTheory.gaussianReal y v) =
      Real.exp (-(x - y) ^ 2 / (8 * (v : ℝ))) := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  apply (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _) (Real.exp_nonneg _)).mp
  rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
    hellingerIntegral_gaussianReal_of_pos x y hv.ne' hv.ne' (by norm_num) (by linarith)]
  congr 1
  have hs : (1 - (1 / 2 : ℝ)) * (v : ℝ) + (1 / 2 : ℝ) * (v : ℝ) = (v : ℝ) := by ring
  have hpref : (v : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) * (v : ℝ) ^ ((1 / 2 : ℝ) / 2) /
      Real.sqrt ((1 - (1 / 2 : ℝ)) * (v : ℝ) + (1 / 2 : ℝ) * (v : ℝ)) = 1 := by
    rw [hs, ← Real.rpow_add hv']
    have hexp : (1 - (1 / 2 : ℝ)) / 2 + (1 / 2 : ℝ) / 2 = 1 / 2 := by ring
    rw [hexp, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.mpr hv').ne']
  rw [hpref, one_mul, hs]
  congr 1
  ring

end SingleLetterAffinities

/-! ### Peak-constrained AWGN channel kernel -/

section AWGNPeak

/-- Peak-constrained additive white Gaussian noise (AWGN) Markov kernel on
`Set.Icc (-Real.sqrt A) (Real.sqrt A)` sending `x ↦ ProbabilityTheory.gaussianReal x.1 v`. -/
noncomputable def awgnPeakKernel (A : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.Kernel (Set.Icc (-Real.sqrt A) (Real.sqrt A)) ℝ where
  toFun x := ProbabilityTheory.gaussianReal x.1 v
  measurable' := by
    exact ProbabilityTheory.measurable_gaussianReal.comp
      (measurable_subtype_coe.prodMk measurable_const)

/-- Application formula for `awgnPeakKernel`. -/
@[simp]
theorem awgnPeakKernel_apply (A : ℝ) (v : ℝ≥0) (x : Set.Icc (-Real.sqrt A) (Real.sqrt A)) :
    awgnPeakKernel A v x = ProbabilityTheory.gaussianReal x.1 v := by
  rfl

instance isMarkovKernel_awgnPeakKernel (A : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.IsMarkovKernel (awgnPeakKernel A v) where
  isProbabilityMeasure x := by
    rw [awgnPeakKernel_apply]
    infer_instance

end AWGNPeak

/-! ### Canonical linearithmic converse bounds -/

section CanonicalConverses

private lemma exists_interval_partition {X : Type*} (θ : X → ℝ) {L : ℝ} (hL : 0 < L)
    (hθ : ∀ x : X, θ x ∈ Set.Icc 0 L) (m : ℕ) (hm : 1 ≤ m) :
    ∃ β : X → Fin (m + 1), ∀ x x' : X, β x = β x' → |θ x - θ x'| ≤ L / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hk_lt : ∀ x : X, ⌊(m : ℝ) * (θ x / L)⌋₊ < m + 1 := fun x ↦ by
    have hdiv : θ x / L ≤ 1 := (div_le_one hL).mpr (hθ x).2
    have hmul : (m : ℝ) * (θ x / L) ≤ (m : ℝ) := mul_le_of_le_one_right hm_pos.le hdiv
    have hfl : (⌊(m : ℝ) * (θ x / L)⌋₊ : ℝ) ≤ (m : ℝ) :=
      (Nat.floor_le (by have := (hθ x).1; positivity)).trans hmul
    exact Nat.lt_succ_of_le (Nat.cast_le.mp hfl)
  refine ⟨fun x ↦ ⟨⌊(m : ℝ) * (θ x / L)⌋₊, hk_lt x⟩, fun x x' hβ ↦ ?_⟩
  have hfeq : ⌊(m : ℝ) * (θ x / L)⌋₊ = ⌊(m : ℝ) * (θ x' / L)⌋₊ := congrArg Fin.val hβ
  have h1 : (⌊(m : ℝ) * (θ x / L)⌋₊ : ℝ) ≤ (m : ℝ) * (θ x / L) :=
    Nat.floor_le (by have := (hθ x).1; positivity)
  have h2 : (m : ℝ) * (θ x / L) < (⌊(m : ℝ) * (θ x / L)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (⌊(m : ℝ) * (θ x / L)⌋₊ : ℝ) ≤ (m : ℝ) * (θ x' / L) := by
    rw [hfeq]
    exact Nat.floor_le (by have := (hθ x').1; positivity)
  have h4 : (m : ℝ) * (θ x' / L) < (⌊(m : ℝ) * (θ x / L)⌋₊ : ℝ) + 1 := by
    rw [hfeq]
    exact Nat.lt_floor_add_one _
  have habs : |(m : ℝ) * (θ x / L) - (m : ℝ) * (θ x' / L)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hfac : (m : ℝ) * (θ x / L) - (m : ℝ) * (θ x' / L) = ((m : ℝ) / L) * (θ x - θ x') := by
    ring
  rw [hfac, abs_mul, abs_of_pos (div_pos hm_pos hL)] at habs
  calc |θ x - θ x'|
      ≤ 1 / ((m : ℝ) / L) := (le_div_iff₀' (div_pos hm_pos hL)).mpr habs
    _ = L / (m : ℝ) := one_div_div (m : ℝ) L

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h2 : (1 - u) * (1 + 2 * u) ≤ (1 - u) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * u)]) (by linarith)
  have h3 : 1 ≤ (1 - u) * Real.exp (2 * u) := h1.trans h2
  calc Real.exp (-2 * u)
      ≤ ((1 - u) * Real.exp (2 * u)) * Real.exp (-2 * u) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) h3
    _ = (1 - u) * (Real.exp (2 * u) * Real.exp (-2 * u)) := by ring
    _ = 1 - u := by
        rw [← Real.exp_add]
        have hzero : 2 * u + -2 * u = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]

private lemma tendsto_log_const_mul_sqrt_div_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (c * Real.sqrt (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv0 : Filter.Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) + 1 / 2)
      Filter.atTop (nhds (1 / 2)) := by
    simpa using hdiv0.add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hn2)).ne'
  rw [Real.log_mul hc.ne' (Real.sqrt_pos.mpr hn_pos).ne', Real.log_sqrt hn_pos.le]
  field_simp [hlog_ne]

private lemma rate_le_half_of_eventually_card_le_pow_const_mul_sqrt
    {N : ℕ → ℕ} {R c : ℝ} (hc : 0 < c)
    (hN : ∀ᶠ n in Filter.atTop, 1 ≤ N n)
    (hcard : ∀ᶠ n in Filter.atTop, (N n : ℝ) ≤ (c * Real.sqrt (n : ℝ)) ^ n)
    (hlimR : Filter.Tendsto (fun n ↦ linearithmicDIRate (N n) n) Filter.atTop (nhds R)) :
    R ≤ 1 / 2 := by
  refine le_of_tendsto_of_tendsto hlimR (tendsto_log_const_mul_sqrt_div_log hc) ?_
  filter_upwards [hN, hcard, eventually_ge_atTop 2] with n hNn hcn hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hn2)
  have hNn_pos : (0 : ℝ) < N n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNn
  have hlog_le : Real.log (N n : ℝ) ≤ (n : ℝ) * Real.log (c * Real.sqrt (n : ℝ)) := by
    calc Real.log (N n : ℝ)
        ≤ Real.log ((c * Real.sqrt (n : ℝ)) ^ n) := Real.log_le_log hNn_pos hcn
      _ = (n : ℝ) * Real.log (c * Real.sqrt (n : ℝ)) := Real.log_pow _ n
  rw [linearithmicDIRate_def, div_le_div_iff₀ (mul_pos hn_pos hlog_pos) hlog_pos]
  calc Real.log (N n : ℝ) * Real.log (n : ℝ)
      ≤ ((n : ℝ) * Real.log (c * Real.sqrt (n : ℝ))) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le hlog_pos.le
    _ = Real.log (c * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) := by ring

private lemma ceil_sqrt_add_one_le_three_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ((⌈Real.sqrt (n : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn1
  have hceil : (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) ≤ Real.sqrt (n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  push_cast
  linarith

/-- **(a) Finite-image channel converse (achievable rates)**: if the image
`Set.range (fun x : X ↦ W x)` of a Markov kernel `W` is finite, then every achievable linearithmic
DI rate `R` satisfies `R ≤ 0`. -/
theorem isAchievableLinearithmicDIRate_le_zero_of_finite_range {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {W : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel W]
    (hfin : (Set.range (fun x : X ↦ W x)).Finite) {R : ℝ}
    (hR : IsAchievableLinearithmicDIRate W R) :
    R ≤ 0 := by
  obtain ⟨N, lam₁, lam₂, C, hN, hlam₁, hlam₂, hC, hlim₁, hlim₂, hlimR⟩ :=
    (isAchievableLinearithmicDIRate_iff _ _).mp hR
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
  let x₀ : X := (C (n₀ + 1)).codeword
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
    ⟨0, Nat.zero_lt_succ n₀⟩
  let F : Finset (Measure Y) := hfin.toFinset
  let M : ℕ := F.card
  have hM : 1 ≤ M := Finset.Nonempty.card_pos ⟨W x₀, hfin.mem_toFinset.mpr ⟨x₀, rfl⟩⟩
  let β : X → Fin M := fun x ↦ F.equivFin ⟨W x, hfin.mem_toFinset.mpr ⟨x, rfl⟩⟩
  have hβ : ∀ x x' : X, β x = β x' → 1 ≤ hellingerAffinity (W x) (W x') := fun x x' h ↦ by
    have hWx : W x = W x' := Subtype.ext_iff.mp (F.equivFin.injective h)
    rw [hWx, hellingerAffinity_self, probReal_univ]
  have hsum_lim : Filter.Tendsto (fun n ↦ lam₁ n + lam₂ n) Filter.atTop (nhds 0) := by
    simpa using hlim₁.add hlim₂
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Filter.Tendsto (fun n : ℕ ↦ Real.log (M : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine le_of_tendsto_of_tendsto hlimR hzero ?_
  filter_upwards [hN, hsum_lim.eventually (Iio_mem_nhds zero_lt_one),
    eventually_ge_atTop 2] with n hNn hsum_lt hn2
  have hsep : 1 < (1 - lam₁ n - lam₂ n) ^ 2 + (1 : ℝ) ^ (2 * n) := by
    have : 0 < 1 - lam₁ n - lam₂ n := by linarith
    rw [one_pow]
    nlinarith
  have hcard : N n ≤ M ^ n :=
    card_le_pow_of_hellingerAffinity_partition W (hC n) (hlam₁ n).le (hlam₂ n).le
      hsum_lt.le hM zero_lt_one β hβ hsep
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hn2)
  have hNn_pos : (0 : ℝ) < N n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNn
  have hlogN : Real.log (N n : ℝ) ≤ (n : ℝ) * Real.log (M : ℝ) := by
    calc Real.log (N n : ℝ)
        ≤ Real.log ((M : ℝ) ^ n) := Real.log_le_log hNn_pos (by exact_mod_cast hcard)
      _ = (n : ℝ) * Real.log (M : ℝ) := Real.log_pow _ n
  rw [linearithmicDIRate_def, div_le_div_iff₀ (mul_pos hn_pos hlog_pos) hlog_pos]
  calc Real.log (N n : ℝ) * Real.log (n : ℝ)
      ≤ ((n : ℝ) * Real.log (M : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlogN hlog_pos.le
    _ = Real.log (M : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by ring

/-- **(a) Finite-image channel converse (capacity)**: if `Set.range (fun x : X ↦ W x)` is finite,
then `linearithmicDICapacity W ≤ 0`. -/
theorem linearithmicDICapacity_le_zero_of_finite_range {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    (hfin : (Set.range (fun x : X ↦ W x)).Finite) :
    linearithmicDICapacity W ≤ 0 := by
  rw [linearithmicDICapacity_def]
  exact Real.sSup_nonpos fun _ hR ↦ isAchievableLinearithmicDIRate_le_zero_of_finite_range hfin hR

/-- **(b) Restricted Bernoulli channel converse**: for `0 ≤ a` and `b ≤ 1`,
`linearithmicDICapacity (bernoulliRestrictedKernel a b) ≤ 1 / 2`. -/
theorem linearithmicDICapacity_bernoulliRestricted_le_half {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    linearithmicDICapacity (bernoulliRestrictedKernel a b) ≤ 1 / 2 := by
  rcases lt_or_ge b a with hba | hab
  · have hemp :
        { R : ℝ | IsAchievableLinearithmicDIRate (bernoulliRestrictedKernel a b) R } = ∅ := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hR
      obtain ⟨N, _, _, C, hN, _, _, _, _, _, _⟩ :=
        (isAchievableLinearithmicDIRate_iff _ _).mp hR
      obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
      have hx := (C (n₀ + 1)).codeword
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
        ⟨0, Nat.zero_lt_succ n₀⟩
      linarith [hx.2.1, hx.2.2]
    rw [linearithmicDICapacity_def, hemp, Real.sSup_empty]
    norm_num
  · let _ : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    let _ : ProbabilityTheory.IsMarkovKernel (bernoulliRestrictedKernel a b) :=
      isMarkovKernel_bernoulliRestrictedKernel ha hb
    refine linearithmicDICapacity_le (bernoulliRestrictedKernel a b) fun R hR ↦ ?_
    obtain ⟨N, lam₁, lam₂, C, hN, hlam₁, hlam₂, hC, hlim₁, hlim₂, hlimR⟩ :=
      (isAchievableLinearithmicDIRate_iff _ _).mp hR
    let θ : Set.Icc a b → ℝ := fun x ↦ Real.arcsin (Real.sqrt x.1)
    have hθ : ∀ x : Set.Icc a b, θ x ∈ Set.Icc 0 (Real.pi / 2) := fun x ↦
      ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩
    have hsum_lim : Filter.Tendsto (fun n ↦ lam₁ n + lam₂ n) Filter.atTop (nhds 0) := by
      simpa using hlim₁.add hlim₂
    have hsep_ev : ∀ᶠ n : ℕ in Filter.atTop,
        1 < (1 - lam₁ n - lam₂ n) ^ 2 + Real.exp (-8) ∧ lam₁ n + lam₂ n ≤ 1 := by
      have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
          1 - Real.exp (-8) / 2 < (1 - lam₁ n - lam₂ n) ^ 2 := by
        have hsq_lim : Filter.Tendsto (fun n ↦ (1 - lam₁ n - lam₂ n) ^ 2)
            Filter.atTop (nhds 1) := by
          have : Filter.Tendsto (fun n ↦ (1 - (lam₁ n + lam₂ n)) ^ 2)
              Filter.atTop (nhds ((1 - 0) ^ 2)) :=
            (tendsto_const_nhds.sub hsum_lim).pow 2
          simpa [sub_sub] using this
        exact hsq_lim.eventually (Ioi_mem_nhds (by linarith [Real.exp_pos (-8)]))
      filter_upwards [hev1, hsum_lim.eventually (Iio_mem_nhds zero_lt_one)] with n hn1 hn2
      exact ⟨by linarith [Real.exp_pos (-8)], hn2.le⟩
    refine rate_le_half_of_eventually_card_le_pow_const_mul_sqrt (by norm_num : (0 : ℝ) < 3) hN ?_
      hlimR
    filter_upwards [hsep_ev, eventually_ge_atTop 4] with n ⟨hsep_n, hsum_n⟩ hn4
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 4) hn4
    let m : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊
    have hm1 : 1 ≤ m :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne'
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
    have hsqrt_le_m : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    obtain ⟨β, hβ_dist⟩ := exists_interval_partition θ Real.pi_div_two_pos hθ m hm1
    let η : ℝ := Real.exp (-4 / (n : ℝ))
    have hη₀ : 0 < η := Real.exp_pos _
    have hη_pow : η ^ (2 * n) = Real.exp (-8) := by
      dsimp [η]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hn_pos.ne']
      ring
    have hβ : ∀ x x' : Set.Icc a b, β x = β x' →
        η ≤ hellingerAffinity (bernoulliRestrictedKernel a b x)
          (bernoulliRestrictedKernel a b x') := fun x x' hxx' ↦ by
      have hx_mem : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans x.2.1, x.2.2.trans hb⟩
      have hx'_mem : x'.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans x'.2.1, x'.2.2.trans hb⟩
      rw [bernoulliRestrictedKernel_apply, bernoulliRestrictedKernel_apply,
        hellingerAffinity_bernoulli_eq_cos hx_mem hx'_mem]
      have hd : |θ x - θ x'| ≤ 2 / Real.sqrt (n : ℝ) := by
        calc |θ x - θ x'|
            ≤ (Real.pi / 2) / (m : ℝ) := hβ_dist x x' hxx'
          _ ≤ 2 / (m : ℝ) := div_le_div_of_nonneg_right (by linarith [Real.pi_le_four]) hm_pos.le
          _ ≤ 2 / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hn_pos) hsqrt_le_m
      have hsq_le : (θ x - θ x') ^ 2 ≤ 4 / (n : ℝ) := by
        rw [← sq_abs]
        calc |θ x - θ x'| ^ 2
            ≤ (2 / Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
          _ = 4 / (n : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
      have hhalf : (θ x - θ x') ^ 2 / 2 ≤ 2 / (n : ℝ) := by
        calc (θ x - θ x') ^ 2 / 2
            ≤ (4 / (n : ℝ)) / 2 := div_le_div_of_nonneg_right hsq_le (by norm_num)
          _ = 2 / (n : ℝ) := by ring
      have hn4_real : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hu_le : 2 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith
      calc η
          = Real.exp (-2 * (2 / (n : ℝ))) := by dsimp [η]; congr 1; ring
        _ ≤ 1 - 2 / (n : ℝ) := exp_neg_two_mul_le_one_sub (by positivity) hu_le
        _ ≤ 1 - (θ x - θ x') ^ 2 / 2 := by linarith
        _ ≤ Real.cos (θ x - θ x') := Real.one_sub_sq_div_two_le_cos
    have hcard : N n ≤ (m + 1) ^ n :=
      card_le_pow_of_hellingerAffinity_partition (bernoulliRestrictedKernel a b)
        (hC n) (hlam₁ n).le (hlam₂ n).le hsum_n (by omega) hη₀ β hβ
        (hη_pow ▸ hsep_n)
    calc (N n : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hcard
      _ ≤ (3 * Real.sqrt (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            (ceil_sqrt_add_one_le_three_mul_sqrt (by omega)) n

/-- **(b) Full Bernoulli channel converse**:
`linearithmicDICapacity bernoulliKernel ≤ 1 / 2`. -/
theorem linearithmicDICapacity_bernoulli_le_half :
    linearithmicDICapacity bernoulliKernel ≤ 1 / 2 := by
  rw [bernoulliKernel_def]
  exact linearithmicDICapacity_bernoulliRestricted_le_half le_rfl le_rfl

/-- **(c) Peak-constrained Poisson channel converse**: for `0 ≤ A`,
`linearithmicDICapacity (poissonPeakKernel A) ≤ 1 / 2`. -/
theorem linearithmicDICapacity_poissonPeak_le_half {A : ℝ} (hA : 0 ≤ A) :
    linearithmicDICapacity (poissonPeakKernel A) ≤ 1 / 2 := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · let _ : Subsingleton (Set.Icc (0 : ℝ) 0) :=
      ⟨fun x y ↦ Subtype.ext (by linarith [x.2.1, x.2.2, y.2.1, y.2.2])⟩
    exact (linearithmicDICapacity_le_zero_of_subsingleton_input (poissonPeakKernel 0)).trans
      (by norm_num)
  · let _ : Nonempty (Set.Icc (0 : ℝ) A) := ⟨⟨0, le_rfl, hA_pos.le⟩⟩
    refine linearithmicDICapacity_le (poissonPeakKernel A) fun R hR ↦ ?_
    obtain ⟨N, lam₁, lam₂, C, hN, hlam₁, hlam₂, hC, hlim₁, hlim₂, hlimR⟩ :=
      (isAchievableLinearithmicDIRate_iff _ _).mp hR
    let θ : Set.Icc (0 : ℝ) A → ℝ := fun x ↦ Real.sqrt x.1
    have hθ : ∀ x : Set.Icc (0 : ℝ) A, θ x ∈ Set.Icc 0 (Real.sqrt A) := fun x ↦
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt x.2.2⟩
    have hsum_lim : Filter.Tendsto (fun n ↦ lam₁ n + lam₂ n) Filter.atTop (nhds 0) := by
      simpa using hlim₁.add hlim₂
    have hsep_ev : ∀ᶠ n : ℕ in Filter.atTop,
        1 < (1 - lam₁ n - lam₂ n) ^ 2 + Real.exp (-A) ∧ lam₁ n + lam₂ n ≤ 1 := by
      have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
          1 - Real.exp (-A) / 2 < (1 - lam₁ n - lam₂ n) ^ 2 := by
        have hsq_lim : Filter.Tendsto (fun n ↦ (1 - lam₁ n - lam₂ n) ^ 2)
            Filter.atTop (nhds 1) := by
          have : Filter.Tendsto (fun n ↦ (1 - (lam₁ n + lam₂ n)) ^ 2)
              Filter.atTop (nhds ((1 - 0) ^ 2)) :=
            (tendsto_const_nhds.sub hsum_lim).pow 2
          simpa [sub_sub] using this
        exact hsq_lim.eventually (Ioi_mem_nhds (by linarith [Real.exp_pos (-A)]))
      filter_upwards [hev1, hsum_lim.eventually (Iio_mem_nhds zero_lt_one)] with n hn1 hn2
      exact ⟨by linarith [Real.exp_pos (-A)], hn2.le⟩
    refine rate_le_half_of_eventually_card_le_pow_const_mul_sqrt (by norm_num : (0 : ℝ) < 3) hN ?_
      hlimR
    filter_upwards [hsep_ev, eventually_ge_atTop 1] with n ⟨hsep_n, hsum_n⟩ hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let m : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊
    have hm1 : 1 ≤ m :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne'
    have hsqrt_le_m : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    obtain ⟨β, hβ_dist⟩ := exists_interval_partition θ (Real.sqrt_pos.mpr hA_pos) hθ m hm1
    let η : ℝ := Real.exp (-(A / (2 * (n : ℝ))))
    have hη₀ : 0 < η := Real.exp_pos _
    have hη_pow : η ^ (2 * n) = Real.exp (-A) := by
      dsimp [η]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hn_pos.ne']
    have hβ : ∀ x x' : Set.Icc (0 : ℝ) A, β x = β x' →
        η ≤ hellingerAffinity (poissonPeakKernel A x) (poissonPeakKernel A x') :=
      fun x x' hxx' ↦ by
        have hd : |Real.sqrt x.1 - Real.sqrt x'.1| ≤ Real.sqrt A / Real.sqrt (n : ℝ) :=
          (hβ_dist x x' hxx').trans
            (div_le_div_of_nonneg_left (Real.sqrt_nonneg A) (Real.sqrt_pos.mpr hn_pos)
              hsqrt_le_m)
        have hsq_le : (Real.sqrt x.1 - Real.sqrt x'.1) ^ 2 ≤ A / (n : ℝ) := by
          rw [← sq_abs]
          calc |Real.sqrt x.1 - Real.sqrt x'.1| ^ 2
              ≤ (Real.sqrt A / Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
            _ = A / (n : ℝ) := by
                rw [div_pow, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hn_pos.le]
        have hhalf : (Real.sqrt x.1 - Real.sqrt x'.1) ^ 2 / 2 ≤ A / (2 * (n : ℝ)) := by
          calc (Real.sqrt x.1 - Real.sqrt x'.1) ^ 2 / 2
              ≤ (A / (n : ℝ)) / 2 := div_le_div_of_nonneg_right hsq_le (by norm_num)
            _ = A / (2 * (n : ℝ)) := by ring
        calc η
            ≤ Real.exp (-((Real.sqrt x.1 - Real.sqrt x'.1) ^ 2 / 2)) :=
              Real.exp_le_exp.mpr (neg_le_neg hhalf)
          _ = hellingerAffinity (poissonPeakKernel A x) (poissonPeakKernel A x') := by
              rw [poissonPeakKernel_apply, poissonPeakKernel_apply]
              exact (hellingerAffinity_poissonMeasure ⟨x.1, x.2.1⟩ ⟨x'.1, x'.2.1⟩).symm
    have hcard : N n ≤ (m + 1) ^ n :=
      card_le_pow_of_hellingerAffinity_partition (poissonPeakKernel A)
        (hC n) (hlam₁ n).le (hlam₂ n).le hsum_n (by omega) hη₀ β hβ
        (hη_pow ▸ hsep_n)
    calc (N n : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hcard
      _ ≤ (3 * Real.sqrt (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_sqrt_add_one_le_three_mul_sqrt hn1) n

/-- **(d) Power-constrained AWGN channel converse**: for `A > 0` and noise variance `v > 0`,
any sequence of `(n, N n, lam₁ n, lam₂ n)` DI codes for `awgnRealKernel v` whose codewords satisfy
the average-power constraint `∑ t : Fin n, ((C n).codeword i t) ^ 2 ≤ n * A` with
`lam₁ n, lam₂ n → 0` has limiting linearithmic rate `R ≤ 1 / 2`. -/
theorem rate_le_half_of_awgn_power_constrained {A : ℝ} (hA : 0 < A) {v : ℝ≥0} (hv : 0 < v)
    {R : ℝ} (N : ℕ → ℕ) (lam₁ lam₂ : ℕ → ℝ) (C : ∀ n, DICode ℝ ℝ n (N n))
    (hN : ∀ᶠ n in Filter.atTop, 1 ≤ N n)
    (hlam₁ : ∀ n, 0 < lam₁ n) (hlam₂ : ∀ n, 0 < lam₂ n)
    (hC : ∀ n, IsDICode (awgnRealKernel v) (C n) (lam₁ n) (lam₂ n))
    (hpow : ∀ n (i : Fin (N n)), ∑ t : Fin n, ((C n).codeword i t) ^ 2 ≤ (n : ℝ) * A)
    (hlim₁ : Filter.Tendsto lam₁ Filter.atTop (nhds 0))
    (hlim₂ : Filter.Tendsto lam₂ Filter.atTop (nhds 0))
    (hlimR : Filter.Tendsto (fun n ↦ linearithmicDIRate (N n) n) Filter.atTop (nhds R)) :
    R ≤ 1 / 2 := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hexp_pos : 0 < Real.exp (-(1 / (v : ℝ))) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(1 / (v : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let δ : ℝ := 1 - Real.sqrt (1 - Real.exp (-(1 / (v : ℝ))))
  have hδ_pos : 0 < δ := by
    have hsqrt_lt : Real.sqrt (1 - Real.exp (-(1 / (v : ℝ)))) < 1 := by
      calc Real.sqrt (1 - Real.exp (-(1 / (v : ℝ))))
          < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = 1 := Real.sqrt_one
    dsimp [δ]
    linarith
  have hsum_lim : Filter.Tendsto (fun n ↦ lam₁ n + lam₂ n) Filter.atTop (nhds 0) := by
    simpa using hlim₁.add hlim₂
  have hc_pos : 0 < 1 + 2 * Real.sqrt A := by positivity
  refine rate_le_half_of_eventually_card_le_pow_const_mul_sqrt hc_pos hN ?_ hlimR
  filter_upwards [hN, hsum_lim.eventually (Iio_mem_nhds hδ_pos), eventually_ge_atTop 1] with
    n hNn hsum_δ hn1
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - Real.exp (-(1 / (v : ℝ)))) := Real.sqrt_nonneg _
  have hsum_le1 : lam₁ n + lam₂ n ≤ 1 := by
    dsimp [δ] at hsum_δ
    linarith
  have hsep : 1 < (1 - lam₁ n - lam₂ n) ^ 2 + Real.exp (-(1 / (v : ℝ))) := by
    have hgt : Real.sqrt (1 - Real.exp (-(1 / (v : ℝ)))) < 1 - lam₁ n - lam₂ n := by
      dsimp [δ] at hsum_δ
      linarith
    have hsq : 1 - Real.exp (-(1 / (v : ℝ))) < (1 - lam₁ n - lam₂ n) ^ 2 := by
      calc 1 - Real.exp (-(1 / (v : ℝ)))
          = Real.sqrt (1 - Real.exp (-(1 / (v : ℝ)))) ^ 2 :=
            (Real.sq_sqrt (by linarith)).symm
        _ < (1 - lam₁ n - lam₂ n) ^ 2 := pow_lt_pow_left₀ hgt hsqrt_nn (by decide)
    linarith
  let r : ℝ≥0 := ⟨Real.sqrt ((n : ℝ) * A), Real.sqrt_nonneg _⟩
  let x_euclid : Fin (N n) → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 ((C n).codeword i)
  have hx_mem : ∀ i : Fin (N n), x_euclid i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r :=
    fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm_sq : ‖x_euclid i‖ ^ 2 ≤ (n : ℝ) * A := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simpa [x_euclid, Real.norm_eq_abs, sq_abs] using hpow n i
      have hnorm : ‖x_euclid i‖ ≤ Real.sqrt ((n : ℝ) * A) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hnorm_sq
      exact hnorm
  obtain ⟨Net, _, hcov, hNet_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ (Fin n))
      (x := 0) (r := r) (ε := (1 : ℝ≥0)) one_ne_zero Subset.rfl
  have hNet_ne : Net.Nonempty := by
    have hi₀ : Fin (N n) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hNn⟩
    exact hcov.nonempty ⟨x_euclid hi₀, hx_mem hi₀⟩
  have hcard_bound : (N n : ℝ) ≤ (1 + 2 * Real.sqrt ((n : ℝ) * A)) ^ n := by
    by_contra! hN_gt
    have hNet_le : (Net.card : ℝ) ≤ (1 + 2 * Real.sqrt ((n : ℝ) * A)) ^ n := by
      rw [finrank_euclideanSpace_fin, NNReal.coe_one, div_one] at hNet_card
      exact hNet_card
    have hlt_card : Fintype.card Net < Fintype.card (Fin (N n)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact Nat.cast_lt.mp (hNet_le.trans_lt hN_gt)
    have hchoose : ∀ i : Fin (N n), ∃ y : Net, dist (x_euclid i) y.1 ≤ 1 := fun i ↦ by
      obtain ⟨y, hy_mem, hy_edist⟩ := hcov (hx_mem i)
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      change edist (x_euclid i) y ≤ (1 : ℝ≥0) at hy_edist
      rw [edist_dist] at hy_edist
      dsimp only
      have h1 : ENNReal.ofReal (dist (x_euclid i) y) ≤ ENNReal.ofReal 1 := by
        simpa using hy_edist
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
    let φ : Fin (N n) → Net := fun i ↦ Classical.choose (hchoose i)
    obtain ⟨i, j, hij, hφij⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt_card
    let y : Net := φ i
    have hdi : dist (x_euclid i) y.1 ≤ 1 := Classical.choose_spec (hchoose i)
    have hdj : dist (x_euclid j) y.1 ≤ 1 := by
      have hspec := Classical.choose_spec (hchoose j)
      simpa [y, φ, hφij] using hspec
    have hdij : dist (x_euclid i) (x_euclid j) ≤ 2 := by
      calc dist (x_euclid i) (x_euclid j)
          ≤ dist (x_euclid i) y.1 + dist y.1 (x_euclid j) := dist_triangle _ _ _
        _ = dist (x_euclid i) y.1 + dist (x_euclid j) y.1 := by rw [dist_comm y.1 (x_euclid j)]
        _ ≤ 1 + 1 := add_le_add hdi hdj
        _ = 2 := by norm_num
    have hsum_sq : ∑ t : Fin n, ((C n).codeword i t - (C n).codeword j t) ^ 2 ≤ 4 := by
      have hnsq : ‖x_euclid i - x_euclid j‖ ^ 2 ≤ 4 := by
        rw [← dist_eq_norm]
        calc dist (x_euclid i) (x_euclid j) ^ 2
            ≤ 2 ^ 2 := pow_le_pow_left₀ dist_nonneg hdij 2
          _ = 4 := by norm_num
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        at hnsq
      simpa [x_euclid, Real.norm_eq_abs, sq_abs] using hnsq
    have hprod_aff :
        ∏ t : Fin n, hellingerAffinity (awgnRealKernel v ((C n).codeword i t))
          (awgnRealKernel v ((C n).codeword j t)) =
        Real.exp (-(∑ t : Fin n, ((C n).codeword i t - (C n).codeword j t) ^ 2) /
          (8 * (v : ℝ))) := by
      simp_rw [awgnRealKernel_apply, hellingerAffinity_gaussianReal _ _ hv]
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    have haff_ge : Real.exp (-(1 / (2 * (v : ℝ)))) ≤
        ∏ t : Fin n, hellingerAffinity (awgnRealKernel v ((C n).codeword i t))
          (awgnRealKernel v ((C n).codeword j t)) := by
      rw [hprod_aff]
      apply Real.exp_le_exp.mpr
      have hdiv_le : (∑ t : Fin n, ((C n).codeword i t - (C n).codeword j t) ^ 2) /
          (8 * (v : ℝ)) ≤ 1 / (2 * (v : ℝ)) := by
        calc (∑ t : Fin n, ((C n).codeword i t - (C n).codeword j t) ^ 2) / (8 * (v : ℝ))
            ≤ 4 / (8 * (v : ℝ)) := div_le_div_of_nonneg_right hsum_sq (by positivity)
          _ = 1 / (2 * (v : ℝ)) := by ring
      rw [neg_div]
      exact neg_le_neg hdiv_le
    have haff_sq : Real.exp (-(1 / (v : ℝ))) ≤
        (∏ t : Fin n, hellingerAffinity (awgnRealKernel v ((C n).codeword i t))
          (awgnRealKernel v ((C n).codeword j t))) ^ 2 := by
      have hexp2 : (Real.exp (-(1 / (2 * (v : ℝ))))) ^ 2 = Real.exp (-(1 / (v : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp [hv'.ne']
      rw [← hexp2]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) haff_ge 2
    have hconv := one_sub_err_sq_add_prod_hellingerAffinity_sq_le_one (awgnRealKernel v)
      (hC n) (hlam₁ n).le (hlam₂ n).le hsum_le1 hij
    linarith
  have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsqrt_n1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn1_real
  have hbase_le : 1 + 2 * Real.sqrt ((n : ℝ) * A) ≤ (1 + 2 * Real.sqrt A) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n) A]
    have : (1 + 2 * Real.sqrt A) * Real.sqrt (n : ℝ) =
        Real.sqrt (n : ℝ) + 2 * (Real.sqrt (n : ℝ) * Real.sqrt A) := by ring
    linarith
  exact hcard_bound.trans (pow_le_pow_left₀ (by positivity) hbase_le n)

/-- **(d) Peak-constrained AWGN channel converse**: for `0 ≤ A` and noise variance `v > 0`,
`linearithmicDICapacity (awgnPeakKernel A v) ≤ 1 / 2`. -/
theorem linearithmicDICapacity_awgnPeak_le_half {A : ℝ} (hA : 0 ≤ A) {v : ℝ≥0} (hv : 0 < v) :
    linearithmicDICapacity (awgnPeakKernel A v) ≤ 1 / 2 := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · let _ : Subsingleton (Set.Icc (-Real.sqrt 0) (Real.sqrt 0)) :=
      ⟨fun x y ↦ Subtype.ext (by
        have hx := x.2
        have hy := y.2
        simp only [Real.sqrt_zero, neg_zero] at hx hy
        linarith [hx.1, hx.2, hy.1, hy.2])⟩
    exact (linearithmicDICapacity_le_zero_of_subsingleton_input (awgnPeakKernel 0 v)).trans
      (by norm_num)
  · let _ : Nonempty (Set.Icc (-Real.sqrt A) (Real.sqrt A)) :=
      ⟨⟨0, neg_nonpos.mpr (Real.sqrt_nonneg A), Real.sqrt_nonneg A⟩⟩
    refine linearithmicDICapacity_le (awgnPeakKernel A v) fun R hR ↦ ?_
    obtain ⟨N, lam₁, lam₂, C, hN, hlam₁, hlam₂, hC, hlim₁, hlim₂, hlimR⟩ :=
      (isAchievableLinearithmicDIRate_iff _ _).mp hR
    let C' : ∀ n, DICode ℝ ℝ n (N n) := fun n ↦ (C n).compDeterministic Subtype.val id
    have hC' : ∀ n, IsDICode (awgnRealKernel v) (C' n) (lam₁ n) (lam₂ n) := fun n ↦
      isDICode_compDeterministic (awgnRealKernel v) (awgnPeakKernel A v) Subtype.val id
        measurable_id (fun x ↦ by simp [awgnRealKernel_apply, awgnPeakKernel_apply]) (hC n)
    have hpow : ∀ n (i : Fin (N n)), ∑ t : Fin n, ((C' n).codeword i t) ^ 2 ≤ (n : ℝ) * A :=
      fun n i ↦ by
        calc ∑ t : Fin n, ((C' n).codeword i t) ^ 2
            ≤ ∑ _t : Fin n, A := Finset.sum_le_sum fun t _ ↦ by
              have hmem := ((C n).codeword i t).2
              have habs : |((C n).codeword i t).1| ≤ Real.sqrt A := abs_le.mpr hmem
              calc ((C' n).codeword i t) ^ 2
                  = |((C n).codeword i t).1| ^ 2 := by
                      simp [C', DICode.compDeterministic_codeword]
                _ ≤ (Real.sqrt A) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
                _ = A := Real.sq_sqrt hA_pos.le
          _ = (n : ℝ) * A := by simp
    exact rate_le_half_of_awgn_power_constrained hA_pos hv N lam₁ lam₂ C' hN hlam₁ hlam₂
      hC' hpow hlim₁ hlim₂ hlimR

end CanonicalConverses

end PaperLib.InformationTheory
