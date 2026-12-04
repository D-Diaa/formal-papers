module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.PopulationSampling.Finite
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Simple Random Sampling Without Replacement (SRSWOR): Indicators and Horvitz--Thompson Moments

This module develops finite-population design-based moments for simple random sampling without
replacement (SRSWOR), modeled via Mathlib's uniform measure
`ProbabilityTheory.uniformOn {k : ι → κ | Function.Injective k}` and bridged to
`TauCeti.Probability.sampleWithoutReplacement`:

- `PaperLib.ProbabilityTheory.srsworIndicator`: the sample-membership indicator
  $\delta_j(k) = \mathbf{1}\{j \in \mathrm{range}(k)\}$ for a selection $k : \iota \to \kappa$ and
  population index $j \in \kappa$.
- `PaperLib.ProbabilityTheory.srsworFraction`: the finite-population sampling fraction
  $f = |\iota| / |\kappa|$.
- `PaperLib.ProbabilityTheory.htMean`: the Horvitz--Thompson sample mean estimator
  $\frac{1}{|\iota|}\sum_{i \in \iota} x(k(i))$ on any real normed vector space, together with its
  indicator representation $\frac{1}{|\kappa|} \sum_{j \in \kappa} (\delta_j(k) / f)\, x_j$.
- Permutation-symmetry invariance of `uniformOn {k | Function.Injective k}` under `Equiv.Perm κ`:
  $\mathbb{E}[\delta_j] = f$, $\mathrm{Var}(\delta_j) = f(1 - f)$,
  $\mathbb{E}[\delta_{j_1}\delta_{j_2}] = f\,\frac{|\iota| - 1}{|\kappa| - 1}$, and
  $\mathrm{Cov}(\delta_{j_1}, \delta_{j_2}) = -\frac{f(1 - f)}{|\kappa| - 1}$ ($j_1 \neq j_2$).
- Design-unbiasedness of `htMean`, exact scalar and matrix/outer-product Horvitz--Thompson design
  variances under SRSWOR, and conditional-expectation bridges to
  `TauCeti.Probability.sampleWithoutReplacement`.

## Main declarations

- `PaperLib.ProbabilityTheory.srsworIndicator`, `PaperLib.ProbabilityTheory.srsworFraction`,
  `PaperLib.ProbabilityTheory.htMean`, `PaperLib.ProbabilityTheory.popMean`: core SRSWOR indicators
  and estimators.
- `PaperLib.ProbabilityTheory.integral_srsworIndicator`,
  `PaperLib.ProbabilityTheory.variance_srsworIndicator`,
  `PaperLib.ProbabilityTheory.integral_srsworIndicator_mul`,
  `PaperLib.ProbabilityTheory.covariance_srsworIndicator`: exact first- and second-order indicator
  moments.
- `PaperLib.ProbabilityTheory.htMean_eq_horvitzThompson`,
  `PaperLib.ProbabilityTheory.integral_htMean`, `PaperLib.ProbabilityTheory.variance_htMean`,
  `PaperLib.ProbabilityTheory.integral_htMean_sub_mul_sub`: Horvitz--Thompson representation,
  design-unbiasedness, and scalar/outer-product variance formulas.
- `PaperLib.ProbabilityTheory.integral_sampleWithoutReplacement_dirac_mean`,
  `PaperLib.ProbabilityTheory.variance_sampleWithoutReplacement_dirac_mean`,
  `PaperLib.ProbabilityTheory.integral_sampleWithoutReplacement_mean`: bridges to
  `TauCeti.Probability.sampleWithoutReplacement`.
-/

public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

section Definitions

variable {ι κ : Type*}

/-- Sample-membership indicator $\delta_j(k) = \mathbf{1}\{j \in \mathrm{range}(k)\}$ for a
selection map $k : \iota \to \kappa$ and population unit $j \in \kappa$. -/
@[expose] def srsworIndicator (k : ι → κ) (j : κ) : ℝ :=
  (Set.range k).indicator (fun _ ↦ (1 : ℝ)) j

/-- Unfolding lemma for `srsworIndicator`. -/
lemma srsworIndicator_def (k : ι → κ) :
    srsworIndicator k = (Set.range k).indicator (fun _ ↦ (1 : ℝ)) := rfl

/-- Evaluation of `srsworIndicator` as an indicator of `Set.range k`. -/
@[grind =]
lemma srsworIndicator_apply (k : ι → κ) (j : κ) :
    srsworIndicator k j = (Set.range k).indicator (fun _ ↦ (1 : ℝ)) j := rfl

/-- When $j$ is in the range of $k$, `srsworIndicator k j = 1`. -/
@[simp]
lemma srsworIndicator_of_mem {k : ι → κ} {j : κ} (hj : j ∈ Set.range k) :
    srsworIndicator k j = 1 := Set.indicator_of_mem hj _

/-- When $j$ is not in the range of $k$, `srsworIndicator k j = 0`. -/
@[simp]
lemma srsworIndicator_of_notMem {k : ι → κ} {j : κ} (hj : j ∉ Set.range k) :
    srsworIndicator k j = 0 := Set.indicator_of_notMem hj _

/-- `srsworIndicator` is `{0, 1}`-valued, hence idempotent. -/
@[simp]
lemma srsworIndicator_sq (k : ι → κ) (j : κ) :
    srsworIndicator k j ^ 2 = srsworIndicator k j := by
  by_cases hj : j ∈ Set.range k <;> simp [hj]

/-- `srsworIndicator` takes values in `[0, 1]`. -/
lemma srsworIndicator_nonneg (k : ι → κ) (j : κ) : 0 ≤ srsworIndicator k j := by
  by_cases hj : j ∈ Set.range k <;> simp [hj]

/-- `srsworIndicator` is bounded above by `1`. -/
lemma srsworIndicator_le_one (k : ι → κ) (j : κ) : srsworIndicator k j ≤ 1 := by
  by_cases hj : j ∈ Set.range k <;> simp [hj]

/-- Composing a selection with a permutation of the population acts on the indicator by the
permutation. -/
@[simp]
lemma srsworIndicator_comp_perm (e : Equiv.Perm κ) (k : ι → κ) (j : κ) :
    srsworIndicator (e ∘ k) (e j) = srsworIndicator k j := by
  by_cases hj : j ∈ Set.range k
  · obtain ⟨i, rfl⟩ := hj
    have hmem : e (k i) ∈ Set.range (e ∘ k) := ⟨i, rfl⟩
    rw [srsworIndicator_of_mem hmem, srsworIndicator_of_mem ⟨i, rfl⟩]
  · have hnot : e j ∉ Set.range (e ∘ k) := by
      rintro ⟨i, hi⟩
      exact hj ⟨i, e.injective hi⟩
    rw [srsworIndicator_of_notMem hnot, srsworIndicator_of_notMem hj]

/-- For an injective selection $k : \iota \to \kappa$ between finite types, the sum of all
inclusion indicators equals $|\iota|$. -/
lemma sum_srsworIndicator [Fintype ι] [Fintype κ] {k : ι → κ} (hk : Function.Injective k) :
    ∑ j : κ, srsworIndicator k j = (Fintype.card ι : ℝ) := by
  classical
  have h1 : ∀ j : κ, srsworIndicator k j = if j ∈ Finset.univ.image k then (1 : ℝ) else 0 := by
    intro j
    split_ifs with hj
    · rw [Finset.mem_image] at hj
      obtain ⟨i, _, rfl⟩ := hj
      exact srsworIndicator_of_mem ⟨i, rfl⟩
    · have hj' : j ∉ Set.range k := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_image_of_mem k (Finset.mem_univ i))
      exact srsworIndicator_of_notMem hj'
  simp_rw [h1, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ Finset.univ.image k) = Finset.univ.image k := by
    ext j; simp
  rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ hk, Finset.card_univ, nsmul_eq_mul,
    mul_one]

/-- The finite-population sampling fraction $f = |\iota| / |\kappa|$. -/
@[expose] def srsworFraction (ι κ : Type*) [Fintype ι] [Fintype κ] : ℝ :=
  (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)

/-- Unfolding lemma for `srsworFraction`. -/
lemma srsworFraction_def (ι κ : Type*) [Fintype ι] [Fintype κ] :
    srsworFraction ι κ = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) := rfl

section Estimators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite-population mean $\bar{x}_N = |\kappa|^{-1} \sum_{j \in \kappa} x_j$. -/
@[expose] def popMean [Fintype κ] (x : κ → E) : E :=
  ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, x j

/-- Unfolding lemma for `popMean`. -/
lemma popMean_def [Fintype κ] (x : κ → E) :
    popMean x = ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, x j := rfl

/-- The Horvitz--Thompson sample mean estimator
$\bar{x}_S(k) = |\iota|^{-1} \sum_{i \in \iota} x(k(i))$ for a selection $k : \iota \to \kappa$. -/
@[expose] def htMean [Fintype ι] (k : ι → κ) (x : κ → E) : E :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, x (k i)

/-- Unfolding lemma for `htMean`. -/
lemma htMean_def [Fintype ι] (k : ι → κ) (x : κ → E) :
    htMean k x = ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, x (k i) := rfl

/-- **Horvitz--Thompson indicator identity**: for an injective selection $k : \iota \to \kappa$
with $|\iota| > 0$ and $|\kappa| > 0$,
`htMean k x = (|\kappa|)⁻¹ • ∑ j, (srsworIndicator k j / srsworFraction ι κ) • x j`. -/
theorem htMean_eq_horvitzThompson [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {k : ι → κ} (hk : Function.Injective k) (x : κ → E) :
    htMean k x = ((Fintype.card κ : ℝ)⁻¹) •
      ∑ j : κ, (srsworIndicator k j / srsworFraction ι κ) • x j := by
  classical
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : srsworFraction ι κ = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) := rfl
  have hsum : ∑ j : κ, (srsworIndicator k j / srsworFraction ι κ) • x j =
      ((Fintype.card κ : ℝ) / (Fintype.card ι : ℝ)) • ∑ i : ι, x (k i) := by
    have h1 : ∑ j : κ, (srsworIndicator k j / srsworFraction ι κ) • x j =
        ∑ j : κ, (if j ∈ Finset.univ.image k then
          ((Fintype.card κ : ℝ) / (Fintype.card ι : ℝ)) • x j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [Finset.mem_image] at hj
        obtain ⟨i, _, rfl⟩ := hj
        rw [srsworIndicator_of_mem ⟨i, rfl⟩, one_div, hf, inv_div]
      · have hj' : j ∉ Set.range k := by
          rintro ⟨i, rfl⟩
          exact hj (Finset.mem_image_of_mem k (Finset.mem_univ i))
        rw [srsworIndicator_of_notMem hj', zero_div, zero_smul]
    rw [h1, ← Finset.sum_filter, show Finset.univ.filter (· ∈ Finset.univ.image k) =
      Finset.univ.image k by ext; simp, Finset.sum_image (by intro a _ b _ hab; exact hk hab),
      ← Finset.smul_sum]
  rw [hsum, smul_smul, htMean_def]
  congr 1
  field_simp [hι, hκ]

end Estimators

end Definitions

section IndicatorMoments

private noncomputable def srsworSelMeasure (ι κ : Type*) [MeasurableSpace κ] : Measure (ι → κ) :=
  uniformOn {k : ι → κ | Function.Injective k}

variable {ι κ : Type*} [Finite ι] [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

private lemma isProbabilityMeasure_srsworSel (e : ι ↪ κ) :
    IsProbabilityMeasure (srsworSelMeasure ι κ) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨(e : ι → κ), e.injective⟩

private lemma srsworSelMeasure_ae_injective (e : ι ↪ κ) :
    ∀ᵐ k ∂(srsworSelMeasure ι κ), Function.Injective k := by
  let _ := isProbabilityMeasure_srsworSel e
  have h := ae_cond_mem (μ := Measure.count)
    (Set.toFinite {k : ι → κ | Function.Injective k}).measurableSet
  filter_upwards [h] with k hk
  exact hk

private lemma memLp_srsworIndicator (e : ι ↪ κ) (j : κ) :
    MemLp (fun k : ι → κ ↦ srsworIndicator k j) 2 (srsworSelMeasure ι κ) := by
  classical
  let _ := isProbabilityMeasure_srsworSel e
  have hmeas : Measurable (fun k : ι → κ ↦ srsworIndicator k j) := .of_discrete
  exact MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (srsworIndicator_nonneg k j)]
    exact srsworIndicator_le_one k j)

private lemma integral_srsworSel_comp_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (σ : Equiv.Perm κ) (g : (ι → κ) → E) :
    ∫ k, g (σ ∘ k) ∂(srsworSelMeasure ι κ) = ∫ k, g k ∂(srsworSelMeasure ι κ) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let E_set : Finset (ι → κ) := ({k : ι → κ | Function.Injective k}).toFinite.toFinset
  have hE_eq : (E_set : Set (ι → κ)) = {k : ι → κ | Function.Injective k} := by
    simp [E_set]
  by_cases hE_ne : E_set.Nonempty
  · have hprob : IsProbabilityMeasure (srsworSelMeasure ι κ) :=
      isProbabilityMeasure_uniformOn (Set.toFinite _) (by
        obtain ⟨k₀, hk₀⟩ := hE_ne
        exact ⟨k₀, by simpa [E_set] using hk₀⟩)
    let _ := hprob
    have h_count (k : ι → κ) (hk : k ∈ E_set) :
        (srsworSelMeasure ι κ).real {k} = (E_set.card : ℝ)⁻¹ := by
      rw [srsworSelMeasure, ← hE_eq, Measure.real_def, ← Finset.coe_singleton,
        uniformOn_apply_finset, ENNReal.toReal_div]
      have hinter : E_set ∩ {k} = {k} := by ext x; simp [hk]
      rw [hinter, Finset.card_singleton, Nat.cast_one, ENNReal.toReal_one,
        ENNReal.toReal_natCast, one_div]
    have h_out (k : ι → κ) (hk : k ∉ E_set) : (srsworSelMeasure ι κ).real {k} = 0 := by
      rw [srsworSelMeasure, ← hE_eq, Measure.real_def, ← Finset.coe_singleton,
        uniformOn_apply_finset]
      have hinter : E_set ∩ {k} = ∅ := by ext x; simp [hk]
      simp [hinter]
    have hsum_eq (F : (ι → κ) → E) :
        ∫ k, F k ∂(srsworSelMeasure ι κ) = ((E_set.card : ℝ)⁻¹) • ∑ k ∈ E_set, F k := by
      have huniv : (Set.univ : Set (ι → κ)) =
          ⋃ k ∈ (Finset.univ : Finset (ι → κ)), ({k} : Set (ι → κ)) := by
        ext k; simp
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ι → κ)) : Set (ι → κ))
          fun k : ι → κ ↦ ({k} : Set (ι → κ)) := fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
      rw [← setIntegral_univ, huniv,
        integral_biUnion_finset Finset.univ (fun _ _ ↦ .of_discrete) hdisj
          fun k _ ↦ IntegrableOn.of_finite (Set.finite_singleton k)]
      have hterm : ∀ k : ι → κ, ∫ x in ({k} : Set (ι → κ)), F x ∂(srsworSelMeasure ι κ) =
          (srsworSelMeasure ι κ).real {k} • F k := fun k ↦ integral_singleton F k
      simp_rw [hterm]
      calc ∑ k : ι → κ, (srsworSelMeasure ι κ).real {k} • F k
          = ∑ k ∈ Finset.univ, if k ∈ E_set then ((E_set.card : ℝ)⁻¹) • F k else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hk
            · rw [h_count k hk]
            · rw [h_out k hk, zero_smul]
        _ = ∑ k ∈ E_set, ((E_set.card : ℝ)⁻¹) • F k := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ((E_set.card : ℝ)⁻¹) • ∑ k ∈ E_set, F k := by
            rw [← Finset.smul_sum]
    rw [hsum_eq (fun k ↦ g (σ ∘ k)), hsum_eq g]
    congr 1
    let φ : (ι → κ) ≃ (ι → κ) := Equiv.piCongrRight fun _ ↦ σ
    refine Finset.sum_equiv φ (fun k ↦ ?_) (fun k _ ↦ rfl)
    simp only [E_set, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, φ]
    exact ⟨fun h ↦ σ.injective.comp h, fun h a b hab ↦ h (congrArg σ hab)⟩
  · have hE_empty : {k : ι → κ | Function.Injective k} = ∅ := by
      rw [← hE_eq, Finset.not_nonempty_iff_eq_empty.mp hE_ne, Finset.coe_empty]
    have h0 : uniformOn (∅ : Set (ι → κ)) = 0 := by simp [uniformOn]
    rw [srsworSelMeasure, hE_empty, h0, integral_zero_measure, integral_zero_measure]

end IndicatorMoments

section IndicatorMomentTheorems

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Under SRSWOR, the inclusion probability of every population unit $j \in \kappa$ equals
$f = |\iota| / |\kappa|$. -/
theorem integral_srsworIndicator (e : ι ↪ κ) (j : κ) :
    ∫ k, srsworIndicator k j ∂(uniformOn {k : ι → κ | Function.Injective k}) =
      srsworFraction ι κ := by
  classical
  let _ := isProbabilityMeasure_srsworSel e
  have hconst : ∀ j₁ j₂ : κ,
      ∫ k, srsworIndicator k j₁ ∂(srsworSelMeasure ι κ) =
        ∫ k, srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) := by
    intro j₁ j₂
    let σ := Equiv.swap j₁ j₂
    calc ∫ k, srsworIndicator k j₁ ∂(srsworSelMeasure ι κ)
        = ∫ k, srsworIndicator (σ ∘ k) (σ j₁) ∂(srsworSelMeasure ι κ) := by
          simp_rw [srsworIndicator_comp_perm]
      _ = ∫ k, srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) := by
          rw [show σ j₁ = j₂ by simp [σ]]
          exact integral_srsworSel_comp_perm σ (fun k ↦ srsworIndicator k j₂)
  have hsum : ∑ j' : κ, ∫ k, srsworIndicator k j' ∂(srsworSelMeasure ι κ) =
      (Fintype.card ι : ℝ) := by
    rw [← integral_finsetSum _ fun _ _ ↦ .of_finite]
    have hae : (fun k ↦ ∑ j' : κ, srsworIndicator k j') =ᵐ[srsworSelMeasure ι κ]
        fun _ ↦ (Fintype.card ι : ℝ) := by
      filter_upwards [srsworSelMeasure_ae_injective e] with k hk
      exact sum_srsworIndicator hk
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hsum2 : ∑ j' : κ, ∫ k, srsworIndicator k j' ∂(srsworSelMeasure ι κ) =
      (Fintype.card κ : ℝ) * ∫ k, srsworIndicator k j ∂(srsworSelMeasure ι κ) := by
    simp_rw [hconst _ j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hκ_pos : (0 : ℝ) < Fintype.card κ :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  rw [srsworFraction_def, ← srsworSelMeasure]
  have hmul : (Fintype.card κ : ℝ) * ∫ k, srsworIndicator k j ∂(srsworSelMeasure ι κ) =
      (Fintype.card ι : ℝ) := hsum2.symm.trans hsum
  exact eq_div_of_mul_eq hκ_pos.ne' (by linarith)

/-- Under SRSWOR, the variance of each inclusion indicator $\delta_j$ is $f(1 - f)$. -/
theorem variance_srsworIndicator (e : ι ↪ κ) (j : κ) :
    variance (fun k ↦ srsworIndicator k j)
      (uniformOn {k : ι → κ | Function.Injective k}) =
      srsworFraction ι κ * (1 - srsworFraction ι κ) := by
  let _ := isProbabilityMeasure_srsworSel e
  rw [show uniformOn {k : ι → κ | Function.Injective k} = srsworSelMeasure ι κ from rfl,
    variance_eq_sub (memLp_srsworIndicator e j)]
  have hsq : ∫ x, ((fun k ↦ srsworIndicator k j) ^ 2) x ∂(srsworSelMeasure ι κ) =
      srsworFraction ι κ := by
    simp_rw [Pi.pow_apply, srsworIndicator_sq]
    exact integral_srsworIndicator e j
  rw [hsq, show srsworSelMeasure ι κ = uniformOn {k : ι → κ | Function.Injective k} from rfl,
    integral_srsworIndicator e j]
  ring

/-- Under SRSWOR with $|\kappa| \ge 2$, the joint inclusion probability of two distinct units
$j_1 \neq j_2$ is $f \cdot \frac{|\iota| - 1}{|\kappa| - 1}$. -/
theorem integral_srsworIndicator_mul (e : ι ↪ κ) {j₁ j₂ : κ} (hne : j₁ ≠ j₂) :
    ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂
      ∂(uniformOn {k : ι → κ | Function.Injective k}) =
      srsworFraction ι κ * ((Fintype.card ι : ℝ) - 1) / ((Fintype.card κ : ℝ) - 1) := by
  classical
  let _ := isProbabilityMeasure_srsworSel e
  have hconst : ∀ a₁ a₂ b₁ b₂ : κ, a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∫ k, srsworIndicator k a₁ * srsworIndicator k a₂ ∂(srsworSelMeasure ι κ) =
        ∫ k, srsworIndicator k b₁ * srsworIndicator k b₂ ∂(srsworSelMeasure ι κ) := by
    intro a₁ a₂ b₁ b₂ ha hb
    let σ₁ : Equiv.Perm κ := Equiv.swap a₁ b₁
    let σ₂ : Equiv.Perm κ := Equiv.swap (σ₁ a₂) b₂
    let σ : Equiv.Perm κ := σ₂ * σ₁
    have hσ1_ne : σ₁ a₂ ≠ b₁ := by
      intro h
      exact ha (σ₁.injective (h.trans (Equiv.swap_apply_left a₁ b₁).symm)).symm
    have hσ1 : σ a₁ = b₁ := by
      simp only [σ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hσ1_ne.symm hb
    have hσ2 : σ a₂ = b₂ := by
      simp [σ, σ₂]
    calc ∫ k, srsworIndicator k a₁ * srsworIndicator k a₂ ∂(srsworSelMeasure ι κ)
        = ∫ k, srsworIndicator (σ ∘ k) (σ a₁) * srsworIndicator (σ ∘ k) (σ a₂)
            ∂(srsworSelMeasure ι κ) := by
          simp_rw [srsworIndicator_comp_perm]
      _ = ∫ k, srsworIndicator k b₁ * srsworIndicator k b₂ ∂(srsworSelMeasure ι κ) := by
          rw [hσ1, hσ2]
          exact integral_srsworSel_comp_perm σ
            (fun k ↦ srsworIndicator k b₁ * srsworIndicator k b₂)
  have hsum_all : ∑ a : κ, ∑ b : κ,
      ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ) =
      (Fintype.card ι : ℝ) ^ 2 := by
    have h1 : ∀ a : κ, ∑ b : κ,
        ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ) =
        ∫ k, (srsworIndicator k a * ∑ b : κ, srsworIndicator k b) ∂(srsworSelMeasure ι κ) := by
      intro a
      rw [← integral_finsetSum _ fun _ _ ↦ .of_finite]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      simp only [Finset.mul_sum]
    simp_rw [h1]
    rw [← integral_finsetSum _ fun _ _ ↦ .of_finite]
    have hae : (fun k ↦ ∑ a : κ, srsworIndicator k a * ∑ b : κ, srsworIndicator k b)
        =ᵐ[srsworSelMeasure ι κ] fun _ ↦ (Fintype.card ι : ℝ) ^ 2 := by
      filter_upwards [srsworSelMeasure_ae_injective e] with k hk
      rw [← Finset.sum_mul, sum_srsworIndicator hk, sq]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hsplit : ∑ a : κ, ∑ b : κ,
      ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ) =
      (∑ a : κ, ∫ k, srsworIndicator k a ^ 2 ∂(srsworSelMeasure ι κ)) +
        ∑ a : κ, ∑ b ∈ Finset.univ.erase a,
          ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp_rw [sq]
  have hdiag : ∑ a : κ, ∫ k, srsworIndicator k a ^ 2 ∂(srsworSelMeasure ι κ) =
      (Fintype.card ι : ℝ) := by
    have : ∀ a : κ, ∫ k, srsworIndicator k a ^ 2 ∂(srsworSelMeasure ι κ) = srsworFraction ι κ :=
      fun a ↦ by simp_rw [srsworIndicator_sq]; exact integral_srsworIndicator e a
    simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, srsworFraction_def]
    have hκ : (Fintype.card κ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j₁⟩).ne'
    field_simp [hκ]
  have hoff : ∑ a : κ, ∑ b ∈ Finset.univ.erase a,
      ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ) =
      (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) *
        ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) := by
    have hinner : ∀ a : κ, ∑ b ∈ Finset.univ.erase a,
        ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ) =
        ((Fintype.card κ : ℝ) - 1) *
          ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) := by
      intro a
      calc ∑ b ∈ Finset.univ.erase a,
              ∫ k, srsworIndicator k a * srsworIndicator k b ∂(srsworSelMeasure ι κ)
          = ∑ _b ∈ Finset.univ.erase a,
              ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) :=
            Finset.sum_congr rfl fun b hb ↦ hconst a b j₁ j₂ (Finset.ne_of_mem_erase hb).symm hne
        _ = ((Finset.univ.erase a).card : ℝ) *
              ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card κ : ℝ) - 1) *
              ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a⟩), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hκ_ge : 2 ≤ Fintype.card κ := Fintype.one_lt_card_iff.mpr ⟨j₁, j₂, hne⟩
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  have hκ1 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ_ge
    linarith
  have hprod : (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) *
      ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂(srsworSelMeasure ι κ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    linarith [hsum_all, hsplit, hdiag, hoff]
  rw [← srsworSelMeasure, srsworFraction_def]
  rw [eq_div_iff hκ1]
  field_simp [hκ0, hκ1]
  linarith [hprod]

/-- Under SRSWOR with $|\kappa| \ge 2$, the pairwise covariance of two distinct inclusion
indicators $\delta_{j_1}, \delta_{j_2}$ ($j_1 \neq j_2$) is $-\frac{f(1 - f)}{|\kappa| - 1}$. -/
theorem covariance_srsworIndicator (e : ι ↪ κ) {j₁ j₂ : κ} (hne : j₁ ≠ j₂) :
    covariance (fun k ↦ srsworIndicator k j₁) (fun k ↦ srsworIndicator k j₂)
      (uniformOn {k : ι → κ | Function.Injective k}) =
      -(srsworFraction ι κ * (1 - srsworFraction ι κ)) / ((Fintype.card κ : ℝ) - 1) := by
  let _ := isProbabilityMeasure_srsworSel e
  rw [show uniformOn {k : ι → κ | Function.Injective k} = srsworSelMeasure ι κ from rfl,
    covariance_eq_sub (memLp_srsworIndicator e j₁) (memLp_srsworIndicator e j₂)]
  have hκ_ge : 2 ≤ Fintype.card κ := Fintype.one_lt_card_iff.mpr ⟨j₁, j₂, hne⟩
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  have hκ1 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ_ge
    linarith
  simp only [Pi.mul_apply]
  rw [show srsworSelMeasure ι κ = uniformOn {k : ι → κ | Function.Injective k} from rfl,
    integral_srsworIndicator_mul e hne, integral_srsworIndicator e j₁,
    integral_srsworIndicator e j₂, srsworFraction_def]
  field_simp [hκ0, hκ1]
  ring

end IndicatorMomentTheorems

section HorvitzThompson

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **Design-unbiasedness of the Horvitz--Thompson sample mean**: for any population vector
$x : \kappa \to E$ in a real Banach space, the SRSWOR expectation of `htMean k x` equals
`popMean x`. -/
theorem integral_htMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nonempty ι] [Nonempty κ] (e : ι ↪ κ) (x : κ → E) :
    ∫ k, htMean k x ∂(uniformOn {k : ι → κ | Function.Injective k}) = popMean x := by
  let _ := isProbabilityMeasure_srsworSel e
  have hae : (fun k ↦ htMean k x) =ᵐ[uniformOn {k : ι → κ | Function.Injective k}]
      fun k ↦ ((Fintype.card κ : ℝ)⁻¹) •
        ∑ j : κ, (srsworIndicator k j / srsworFraction ι κ) • x j := by
    filter_upwards [srsworSelMeasure_ae_injective e] with k hk
    exact htMean_eq_horvitzThompson hk x
  rw [integral_congr_ae hae, integral_smul, integral_finsetSum _ fun _ _ ↦ .of_finite]
  rw [popMean_def]
  congr 1
  have hf : srsworFraction ι κ ≠ 0 := by
    rw [srsworFraction_def]
    exact div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [div_eq_inv_mul, mul_smul]
  rw [integral_smul, integral_smul_const, integral_srsworIndicator e j, smul_smul,
    inv_mul_cancel₀ hf, one_smul]

/-- **Outer-product / bilinear design covariance of the Horvitz--Thompson mean**: for any
`x : κ → α → ℝ` (e.g., coordinate functions of `EuclideanSpace ℝ (Fin p)` or `Fin p → ℝ`) and
coordinates `r s : α`, when $|\iota| \ge 1$ and $|\kappa| \ge 2$,
$$\mathbb{E}\big[(\bar{x}_S - \bar{x}_N)_r (\bar{x}_S - \bar{x}_N)_s\big]
  = \frac{1 - f}{|\iota|\,(|\kappa| - 1)}
    \sum_{j \in \kappa} (x_{j,r} - \bar{x}_{N,r})(x_{j,s} - \bar{x}_{N,s}).$$ -/
theorem integral_htMean_sub_mul_sub {α : Type*} [Nonempty ι] (e : ι ↪ κ)
    (hne : 2 ≤ Fintype.card κ) (x : κ → α → ℝ) (r s : α) :
    ∫ k, (htMean k x r - popMean x r) * (htMean k x s - popMean x s)
      ∂(uniformOn {k : ι → κ | Function.Injective k}) =
      ((1 - srsworFraction ι κ) / (Fintype.card ι : ℝ)) * ((Fintype.card κ : ℝ) - 1)⁻¹ *
        ∑ j : κ, (x j r - popMean x r) * (x j s - popMean x s) := by
  classical
  let μ := uniformOn {k : ι → κ | Function.Injective k}
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let _ := isProbabilityMeasure_srsworSel e
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ1 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hne
    linarith
  let d : κ → α → ℝ := fun j t ↦ x j t - popMean x t
  have hd_sum : ∀ t, ∑ j : κ, d j t = 0 := fun t ↦ by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      popMean_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    field_simp [hκ0]
    ring
  have hdiff_ae : ∀ t, (fun k ↦ htMean k x t - popMean x t) =ᵐ[μ]
      fun k ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : κ, srsworIndicator k j * d j t := by
    intro t
    filter_upwards [srsworSelMeasure_ae_injective e] with k hk
    rw [htMean_eq_horvitzThompson hk x, Pi.smul_apply, Finset.sum_apply]
    have hsum1 : ∑ j : κ, srsworIndicator k j = (Fintype.card ι : ℝ) := sum_srsworIndicator hk
    have hcoeff : ∀ j : κ, (Fintype.card κ : ℝ)⁻¹ *
        ((srsworIndicator k j / srsworFraction ι κ) * x j t) =
        (Fintype.card ι : ℝ)⁻¹ * (srsworIndicator k j * x j t) := fun j ↦ by
      rw [srsworFraction_def]
      field_simp [hι, hκ0]
    simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hcoeff, ← Finset.mul_sum]
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1]
    field_simp [hι]
  have hae_prod : (fun k ↦ (htMean k x r - popMean x r) * (htMean k x s - popMean x s)) =ᵐ[μ]
      fun k ↦ ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
        ∑ j₁ : κ, ∑ j₂ : κ,
          (d j₁ r * d j₂ s) * (srsworIndicator k j₁ * srsworIndicator k j₂) := by
    filter_upwards [hdiff_ae r, hdiff_ae s] with k hr hs
    rw [hr, hs, sq, mul_mul_mul_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [integral_congr_ae hae_prod, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ .of_finite]
  simp_rw [integral_finsetSum _ fun _ _ ↦ .of_finite, integral_const_mul]
  have hdiag_off : ∑ j₁ : κ, ∑ j₂ : κ,
      (d j₁ r * d j₂ s) * ∫ k, srsworIndicator k j₁ * srsworIndicator k j₂ ∂μ =
      ∑ j₁ : κ, ((d j₁ r * d j₁ s) * srsworFraction ι κ +
        ∑ j₂ ∈ Finset.univ.erase j₁, (d j₁ r * d j₂ s) *
          (srsworFraction ι κ * ((Fintype.card ι : ℝ) - 1) / ((Fintype.card κ : ℝ) - 1))) := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
    congr 1
    · congr 1
      simp_rw [← sq, srsworIndicator_sq]
      exact integral_srsworIndicator e j₁
    · refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      rw [integral_srsworIndicator_mul e (Finset.ne_of_mem_erase hj₂).symm]
  rw [hdiag_off, Finset.sum_add_distrib]
  have hsum_erase : ∀ j₁ : κ,
      ∑ j₂ ∈ Finset.univ.erase j₁, d j₁ r * d j₂ s = -(d j₁ r * d j₁ s) := by
    intro j₁
    have := hd_sum s
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ d j s) (Finset.mem_univ j₁)] at this
    have hsum_d : ∑ j₂ ∈ Finset.univ.erase j₁, d j₂ s = -d j₁ s := by linarith
    rw [← Finset.mul_sum, hsum_d, mul_neg]
  let c : ℝ := srsworFraction ι κ * ((Fintype.card ι : ℝ) - 1) / ((Fintype.card κ : ℝ) - 1)
  have h2 : ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, (d j₁ r * d j₂ s) * c =
      -c * ∑ j₁ : κ, d j₁ r * d j₁ s := by
    calc ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, (d j₁ r * d j₂ s) * c
        = ∑ j₁ : κ, -(d j₁ r * d j₁ s) * c := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [← Finset.sum_mul, hsum_erase]
      _ = -(∑ j₁ : κ, (d j₁ r * d j₁ s) * c) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib]
      _ = -c * ∑ j₁ : κ, d j₁ r * d j₁ s := by
          rw [← Finset.sum_mul]
          ring
  rw [← Finset.sum_mul, show ∑ j₁ : κ, ∑ j₂ ∈ Finset.univ.erase j₁, (d j₁ r * d j₂ s) *
      (srsworFraction ι κ * ((Fintype.card ι : ℝ) - 1) / ((Fintype.card κ : ℝ) - 1)) =
      -c * ∑ j₁ : κ, d j₁ r * d j₁ s from h2]
  have hf : srsworFraction ι κ = (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) := rfl
  have hwrap :
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
        ((∑ j₁ : κ, d j₁ r * d j₁ s) * srsworFraction ι κ +
          -c * ∑ j₁ : κ, d j₁ r * d j₁ s) =
      ((1 - srsworFraction ι κ) / (Fintype.card ι : ℝ)) * ((Fintype.card κ : ℝ) - 1)⁻¹ *
        ∑ j : κ, d j r * d j s := by
    rw [hf]
    dsimp only [c]
    rw [hf]
    field_simp [hι, hκ0, hκ1]
    ring
  exact hwrap

/-- **Scalar Horvitz--Thompson design variance under SRSWOR**: for $x : \kappa \to \mathbb{R}$,
$|\iota| \ge 1$, and $|\kappa| \ge 2$,
$$\mathrm{Var}(\bar{x}_S) = \frac{1 - f}{|\iota|\,(|\kappa| - 1)}
  \sum_{j \in \kappa} (x_j - \bar{x}_N)^2.$$ -/
theorem variance_htMean [Nonempty ι] (e : ι ↪ κ) (hne : 2 ≤ Fintype.card κ) (x : κ → ℝ) :
    variance (fun k ↦ htMean k x) (uniformOn {k : ι → κ | Function.Injective k}) =
      ((1 - srsworFraction ι κ) / (Fintype.card ι : ℝ)) * ((Fintype.card κ : ℝ) - 1)⁻¹ *
        ∑ j : κ, (x j - popMean x) ^ 2 := by
  classical
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let _ := isProbabilityMeasure_srsworSel e
  have hmeas : Measurable (fun k : ι → κ ↦ htMean k x) := .of_discrete
  rw [show uniformOn {k : ι → κ | Function.Injective k} = srsworSelMeasure ι κ from rfl,
    variance_eq_integral hmeas.aemeasurable,
    show srsworSelMeasure ι κ = uniformOn {k : ι → κ | Function.Injective k} from rfl,
    integral_htMean e x]
  have h := integral_htMean_sub_mul_sub e hne (fun j (_ : Unit) ↦ x j) () ()
  simpa only [htMean_def, popMean_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sq] using h

end HorvitzThompson

section SampleWithoutReplacementBridge

variable {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **Deterministic-population bridge to `TauCeti.Probability.sampleWithoutReplacement`**:
for a fixed population $x : \kappa \to \alpha$ and measurable $g : \alpha \to E$ into a real Banach
space, the expectation of the sample mean under `sampleWithoutReplacement (Measure.dirac x)` equals
the finite-population mean $|\kappa|^{-1} \sum_{j \in \kappa} g(x_j)$. -/
theorem integral_sampleWithoutReplacement_dirac_mean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty ι] [Nonempty κ]
    (e : ι ↪ κ) (x : κ → α) {g : α → E} (hg : Measurable g) :
    ∫ y, ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, g (y i)
      ∂(TauCeti.Probability.sampleWithoutReplacement (ι := ι) (Measure.dirac x)) =
      popMean (g ∘ x) := by
  rw [TauCeti.Probability.sampleWithoutReplacement_dirac]
  have hmeas : Measurable (fun k : ι → κ ↦ fun i : ι ↦ x (k i)) :=
    TauCeti.Probability.measurable_readPopulation x
  have hmeas_g : AEStronglyMeasurable
      (fun y : ι → α ↦ ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, g (y i))
      ((uniformOn {k : ι → κ | Function.Injective k}).map (fun k i ↦ x (k i))) := by
    have hm : Measurable (fun y : ι → α ↦ ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, g (y i)) :=
      (continuous_const_smul (Fintype.card ι : ℝ)⁻¹).measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i))
    exact hm.aestronglyMeasurable
  rw [integral_map hmeas.aemeasurable hmeas_g]
  simpa only [htMean_def, Function.comp_def] using integral_htMean e (g ∘ x)

/-- **Deterministic-population variance bridge**: for $x : \kappa \to \alpha$ and measurable
$g : \alpha \to \mathbb{R}$, the variance of the sample mean under
`sampleWithoutReplacement (Measure.dirac x)` equals the Horvitz--Thompson SRSWOR variance. -/
theorem variance_sampleWithoutReplacement_dirac_mean [Nonempty ι] (e : ι ↪ κ)
    (hne : 2 ≤ Fintype.card κ) (x : κ → α) {g : α → ℝ} (hg : Measurable g) :
    variance (fun y : ι → α ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g (y i))
      (TauCeti.Probability.sampleWithoutReplacement (ι := ι) (Measure.dirac x)) =
      ((1 - srsworFraction ι κ) / (Fintype.card ι : ℝ)) * ((Fintype.card κ : ℝ) - 1)⁻¹ *
        ∑ j : κ, (g (x j) - popMean (g ∘ x)) ^ 2 := by
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let _ := isProbabilityMeasure_srsworSel e
  rw [TauCeti.Probability.sampleWithoutReplacement_dirac]
  have hmeas : Measurable (fun k : ι → κ ↦ fun i : ι ↦ x (k i)) :=
    TauCeti.Probability.measurable_readPopulation x
  have hmeas_g : Measurable (fun y : ι → α ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g (y i)) :=
    (Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)).const_mul _
  rw [variance_map hmeas_g.aemeasurable hmeas.aemeasurable]
  simpa only [htMean_def, smul_eq_mul, Function.comp_def] using variance_htMean e hne (g ∘ x)

/-- **Random-population unbiasedness bridge**: for any probability population law
$\rho : \mathrm{Measure}\ (\kappa \to \alpha)$ and integrable joint sample mean functional, the
expectation of the SRSWOR sample mean under `sampleWithoutReplacement ρ` equals the population
average expectation $\mathbb{E}_{X \sim \rho}[|\kappa|^{-1} \sum_{j \in \kappa} g(X_j)]$. -/
theorem integral_sampleWithoutReplacement_mean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty ι] [Nonempty κ]
    (e : ι ↪ κ) (ρ : Measure (κ → α)) [IsProbabilityMeasure ρ] {g : α → E} (hg : Measurable g)
    (hint_joint : Integrable
      (fun p : (ι → κ) × (κ → α) ↦ ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, g (p.2 (p.1 i)))
      ((uniformOn {k : ι → κ | Function.Injective k}).prod ρ)) :
    ∫ y, ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, g (y i)
      ∂(TauCeti.Probability.sampleWithoutReplacement (ι := ι) ρ) =
      ∫ x, popMean (g ∘ x) ∂ρ := by
  let _ := isProbabilityMeasure_srsworSel e
  have hmeas_reidx : Measurable (fun p : (ι → κ) × (κ → α) ↦ fun i : ι ↦ p.2 (p.1 i)) :=
    TauCeti.Probability.measurable_reindexPopulation
  have hmeas_sum : Measurable (fun y : ι → α ↦ ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, g (y i)) :=
    (continuous_const_smul (Fintype.card ι : ℝ)⁻¹).measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i))
  rw [TauCeti.Probability.sampleWithoutReplacement_def,
    TauCeti.Probability.samplePopulation_def,
    integral_map hmeas_reidx.aemeasurable hmeas_sum.aestronglyMeasurable,
    MeasureTheory.integral_prod_symm _ hint_joint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simpa only [htMean_def, Function.comp_def] using integral_htMean e (g ∘ x)

end SampleWithoutReplacementBridge

section Witness

/-- Concrete non-vacuity witness: for $n = 2$ sampled without replacement from $N = 4$ units,
$f = 1/2$, $\mathrm{Var}(\delta_0) = 1/4$, $\mathrm{Cov}(\delta_0, \delta_1) = -1/12$, and the
Horvitz--Thompson mean on $x = (0, 2, 4, 6)$ has mean $3$ and variance $5/3$. -/
private theorem exists_srswor_moments_witness :
    let _e : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
    let μ := uniformOn {k : Fin 2 → Fin 4 | Function.Injective k}
    let x : Fin 4 → ℝ := fun j ↦ 2 * (j : ℝ)
    srsworFraction (Fin 2) (Fin 4) = 1 / 2 ∧
      variance (fun k ↦ srsworIndicator k (0 : Fin 4)) μ = 1 / 4 ∧
      covariance (fun k ↦ srsworIndicator k (0 : Fin 4))
        (fun k ↦ srsworIndicator k (1 : Fin 4)) μ = -1 / 12 ∧
      ∫ k, htMean k x ∂μ = 3 ∧
      variance (fun k ↦ htMean k x) μ = 5 / 3 := by
  intro _e μ x
  have e : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
  have hf : srsworFraction (Fin 2) (Fin 4) = 1 / 2 := by
    rw [srsworFraction_def]
    norm_num
  have hpop : popMean x = 3 := by
    rw [popMean_def]
    simp only [Fintype.card_fin, Fin.sum_univ_four, x]
    norm_num
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · rw [variance_srsworIndicator e 0, hf]
    norm_num
  · rw [covariance_srsworIndicator e (by decide : (0 : Fin 4) ≠ 1), hf]
    norm_num
  · rw [integral_htMean e x, hpop]
  · rw [variance_htMean e (by decide) x, hf, hpop]
    simp only [Fintype.card_fin, Fin.sum_univ_four, x]
    norm_num

end Witness

end PaperLib.ProbabilityTheory
