module

public import PaperLib.Probability.Concentration.SubWeibullBernstein

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Sub-Gamma Finite Maxima and Even-Moment / Variance Inequalities

This module extends `PaperLib.Probability.Concentration.SubGamma` and
`PaperLib.Probability.Concentration.SubWeibullBernstein` with finite-maximum inequalities
(requiring no independence assumption) and Boucheron–Lugosi–Massart even-moment and variance
bounds for two-sided sub-gamma random variables:

1. **Finite maxima without independence**: integrability of `s.sup' hs (fun i ↦ |X i ω|)`,
   expectation bound `√(2 * v * log (2 * |s|)) + c * log (2 * |s|)` (homogeneous, heterogeneous,
   and `Fin n` forms), and union-bound quantile tail estimates.
2. **Even-moment and variance bounds**: layer-cake proof via exact quantile inversion of
   `∫ X^(2k) ∂μ ≤ k! (8v)^k + (2k)! (2c)^(2k) ≤ k! (8v)^k + (2k)! (4c)^(2k)` (`k ≥ 1`) and
   variance bound `Var[X; μ] ≤ 8 * (v + c ^ 2)`.
3. **Bernstein, sub-Weibull, and sub-Gaussian bridges**: bidirectional bridges with
   `HasBernsteinMomentBound`, finite-maximum bounds for `HasSubWeibullTail` (`1 ≤ r`), and
   Massart's finite lemma for `HasSubgaussianMGF`.
4. **Non-vacuity and sharpness witnesses**: finite maxima of two-sided Laplace coordinates on
   `Fin 2 → ℝ` and exact variance and factorial-moment comparison on `laplaceMeasure 0 1`.

## Main declarations

* `ProbabilityTheory.HasTwoSidedSubGammaMGF.integrable_sup'_abs`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.integral_sup'_abs_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.integral_sup'_abs_le_sup'`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.integral_sup'_abs_fin_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_sup'_abs_gt_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le_sup'`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_sup'_abs_fin_ge_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.integral_pow_two_mul_le_two_mul`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.integral_pow_two_mul_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.variance_le`
* `ProbabilityTheory.HasTwoSidedSubGammaMGF.hasBernsteinMomentBound`
* `ProbabilityTheory.HasBernsteinMomentBound.integrable_sup'_abs`
* `ProbabilityTheory.HasBernsteinMomentBound.integral_sup'_abs_le`
* `ProbabilityTheory.HasBernsteinMomentBound.measureReal_sup'_abs_ge_le`
* `ProbabilityTheory.HasSubgaussianMGF.integral_sup'_abs_le`
* `ProbabilityTheory.HasSubWeibullTail.integral_sup'_abs_sub_mean_le`
* `ProbabilityTheory.exists_nontrivial_subGammaMax_laplace`
* `ProbabilityTheory.exists_nontrivial_subGamma_variance_witness`
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite maxima of two-sided sub-gamma random variables -/

section FiniteMaxima

/-- The pointwise finite maximum `ω ↦ s.sup' hs (fun i ↦ |X i ω|)` of two-sided sub-gamma
random variables (with possibly heterogeneous parameters) is `μ`-integrable, without assuming
independence. -/
theorem HasTwoSidedSubGammaMGF.integrable_sup'_abs {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v c : ι → ℝ≥0} {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (v i) (c i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ |X i ω|)) μ :=
  integrable_finset_sup' hs fun i hi ↦ (hX i hi).integrable.abs

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  have hle : μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := measure_biUnion_finset_le s A
  have hsum_ne : ∑ i ∈ s, μ (A i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (A i)
  refine (ENNReal.toReal_mono hsum_ne hle).trans_eq ?_
  exact ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (A i)

private lemma integral_sup'_abs_le_tilt {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v c : ℝ≥0} {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) v c μ) {t : ℝ} (ht : 0 < t)
    (hct : (c : ℝ) * t < 1) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤
      Real.log (2 * (s.card : ℝ)) / t + (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) := by
  set M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ |X i ω|)
  have hM_int : Integrable M μ := HasTwoSidedSubGammaMGF.integrable_sup'_abs hs hX
  have hcard_pos : (0 : ℝ) < 2 * (s.card : ℝ) := by
    have hsc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    positivity
  have hpw (ω : Ω) : Real.exp (t * M ω) ≤
      ∑ i ∈ s, (Real.exp (t * X i ω) + Real.exp ((-t) * X i ω)) := by
    obtain ⟨i₀, hi₀, hM_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |X i ω|)
    have hle_sum : Real.exp (t * X i₀ ω) + Real.exp ((-t) * X i₀ ω) ≤
        ∑ i ∈ s, (Real.exp (t * X i ω) + Real.exp ((-t) * X i ω)) :=
      Finset.single_le_sum (f := fun i ↦ Real.exp (t * X i ω) + Real.exp ((-t) * X i ω))
        (fun i _ ↦ by positivity) hi₀
    refine le_trans ?_ hle_sum
    change Real.exp (t * s.sup' hs (fun i ↦ |X i ω|)) ≤ _
    rw [hM_eq]
    rcases le_total 0 (X i₀ ω) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hneg, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hterm_int (i : ι) (hi : i ∈ s) :
      Integrable (fun ω ↦ Real.exp (t * X i ω) + Real.exp ((-t) * X i ω)) μ :=
    ((hX i hi).integrable_exp_mul (by rwa [abs_of_pos ht])).add
      ((hX i hi).integrable_exp_mul (by rwa [abs_neg, abs_of_pos ht]))
  have hsum_int : Integrable
      (fun ω ↦ ∑ i ∈ s, (Real.exp (t * X i ω) + Real.exp ((-t) * X i ω))) μ :=
    integrable_finsetSum s hterm_int
  have hExp_int : Integrable (fun ω ↦ Real.exp (t * M ω)) μ :=
    hsum_int.mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable
        (hM_int.aemeasurable.const_mul t)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact hpw ω)
  have hjensen : Real.exp (t * ∫ ω, M ω ∂μ) ≤ ∫ ω, Real.exp (t * M ω) ∂μ := by
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (by simp) (hM_int.const_mul t) hExp_int
  have hint_le : ∫ ω, Real.exp (t * M ω) ∂μ ≤
      2 * (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
    refine (integral_mono hExp_int hsum_int hpw).trans ?_
    rw [integral_finsetSum s hterm_int]
    have hterm (i : ι) (hi : i ∈ s) :
        ∫ ω, (Real.exp (t * X i ω) + Real.exp ((-t) * X i ω)) ∂μ ≤
          2 * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
      rw [integral_add
        ((hX i hi).integrable_exp_mul (by rwa [abs_of_pos ht]))
        ((hX i hi).integrable_exp_mul (by rwa [abs_neg, abs_of_pos ht]))]
      have h1 := (hX i hi).mgf_le (t := t) (by rwa [abs_of_pos ht])
      have h2 := (hX i hi).mgf_le (t := -t) (by rwa [abs_neg, abs_of_pos ht])
      simp only [abs_of_pos ht, abs_neg, neg_sq] at h1 h2
      exact (add_le_add h1 h2).trans_eq (by ring)
    exact (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hexp_rhs :
      2 * (s.card : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) =
        Real.exp (Real.log (2 * (s.card : ℝ)) + (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
    rw [Real.exp_add, Real.exp_log hcard_pos]
  have hlin : t * ∫ ω, M ω ∂μ ≤
      Real.log (2 * (s.card : ℝ)) + (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)) :=
    Real.exp_le_exp.mp ((hjensen.trans hint_le).trans_eq hexp_rhs)
  calc ∫ ω, M ω ∂μ = (t * ∫ ω, M ω ∂μ) / t := by field_simp
    _ ≤ (Real.log (2 * (s.card : ℝ)) + (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) / t := by
        gcongr
    _ = Real.log (2 * (s.card : ℝ)) / t + (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) := by
        field_simp

/-- **Sub-gamma finite maximum expectation inequality**: on a probability space, without any
independence assumption, if each `X i` (`i ∈ s`) has a two-sided sub-gamma MGF with parameters
`(v, c)`, then
`∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ √(2 * v * log (2 * |s|)) + c * log (2 * |s|)`. -/
theorem HasTwoSidedSubGammaMGF.integral_sup'_abs_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v c : ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) v c μ) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤
      √(2 * (v : ℝ) * Real.log (2 * (s.card : ℝ))) + (c : ℝ) * Real.log (2 * (s.card : ℝ)) := by
  set L : ℝ := Real.log (2 * (s.card : ℝ))
  have hL_pos : 0 < L := Real.log_pos (by
    have h1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
    linarith)
  by_cases hv0 : v = 0
  · by_cases hc0 : c = 0
    · subst hv0 hc0
      have hzero : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦
        (hasTwoSidedSubGammaMGF_zero_right_iff.mp (hX i hi)).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hae_all : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 0 :=
        (ae_ball_iff s.countable_toSet).mpr hzero
      have hM_zero : (fun ω ↦ s.sup' hs (fun i ↦ |X i ω|)) =ᵐ[μ] 0 :=
        hae_all.mono fun ω hω ↦ le_antisymm
          (Finset.sup'_le hs _ fun i hi ↦ by simp [hω i hi])
          ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |X i ω|) hs.choose_spec))
      rw [integral_congr_ae hM_zero]
      simp only [Pi.zero_apply, integral_zero, NNReal.coe_zero, mul_zero, zero_mul,
        Real.sqrt_zero, add_zero, le_refl]
    · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      have h_tilt : ∀ t ∈ Ioo (0 : ℝ) ((c : ℝ)⁻¹),
          ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ L / t := fun t ht ↦ by
        have hct : (c : ℝ) * t < 1 := (lt_div_iff₀' hc_pos).mp (by simpa only [one_div] using ht.2)
        simpa [hv0, L] using integral_sup'_abs_le_tilt hs hX ht.1 hct
      have htend : Tendsto (fun t : ℝ ↦ L / t) (𝓝[<] ((c : ℝ)⁻¹)) (𝓝 ((c : ℝ) * L)) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ L / t) ((c : ℝ)⁻¹) :=
          continuousAt_const.div continuousAt_id (inv_pos.mpr hc_pos).ne'
        simpa [div_inv_eq_mul, mul_comm] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hres : ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ (c : ℝ) * L :=
        ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT (inv_pos.mpr hc_pos)) h_tilt)
      simpa [hv0, L] using hres
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    set u : ℝ := √(2 * L / (v : ℝ))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    set t : ℝ := u / (1 + (c : ℝ) * u)
    have hden_pos : 0 < 1 + (c : ℝ) * u := by positivity
    have ht_pos : 0 < t := div_pos hu_pos hden_pos
    have hct : (c : ℝ) * t < 1 := by
      rw [show (c : ℝ) * t = ((c : ℝ) * u) / (1 + (c : ℝ) * u) by dsimp [t]; ring,
        div_lt_one hden_pos]
      linarith
    have hdiv := integral_sup'_abs_le_tilt hs hX ht_pos hct
    have h1ct : 1 - (c : ℝ) * t = 1 / (1 + (c : ℝ) * u) := by
      dsimp [t]; field_simp; ring
    have ht_div : t / (1 - (c : ℝ) * t) = u := by
      rw [h1ct]; dsimp [t]; field_simp
    have hu_sq : u ^ 2 = 2 * L / (v : ℝ) := Real.sq_sqrt (by positivity)
    have hL_eq : L = (v : ℝ) * u ^ 2 / 2 := by rw [hu_sq]; field_simp
    have hvu : (v : ℝ) * u = √(2 * (v : ℝ) * L) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (v : ℝ) * u), mul_pow, hu_sq]
      congr 1; field_simp
    refine hdiv.trans_eq ?_
    have hL_div : L / t = L * (1 + (c : ℝ) * u) / u := by dsimp [t]; field_simp
    have hv_term : (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) = (v : ℝ) * u / 2 := by
      have h1 : (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) = (v : ℝ) * (t / (1 - (c : ℝ) * t)) / 2 := by
        field_simp
      rw [h1, ht_div]
    rw [hL_div, hv_term]
    calc L * (1 + (c : ℝ) * u) / u + (v : ℝ) * u / 2
        = (v : ℝ) * u / 2 + (c : ℝ) * L + (v : ℝ) * u / 2 := by rw [hL_eq]; field_simp
      _ = √(2 * (v : ℝ) * L) + (c : ℝ) * L := by rw [← hvu]; ring

/-- **Heterogeneous sub-gamma finite maximum expectation inequality**: for any nonempty finite
family `s` of two-sided sub-gamma random variables with possibly distinct parameters `(v i, c i)`,
`∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ √(2 * V * log (2 * |s|)) + C * log (2 * |s|)` where
`V = s.sup' hs v` and `C = s.sup' hs c`. -/
theorem HasTwoSidedSubGammaMGF.integral_sup'_abs_le_sup' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v c : ι → ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (v i) (c i) μ) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤
      √(2 * ((s.sup' hs v : ℝ≥0) : ℝ) * Real.log (2 * (s.card : ℝ))) +
        ((s.sup' hs c : ℝ≥0) : ℝ) * Real.log (2 * (s.card : ℝ)) :=
  HasTwoSidedSubGammaMGF.integral_sup'_abs_le hs fun i hi ↦
    (hX i hi).mono (Finset.le_sup' v hi) (Finset.le_sup' c hi)

/-- **`Fin n` specialization of the sub-gamma finite maximum expectation inequality** (`1 ≤ n`). -/
theorem HasTwoSidedSubGammaMGF.integral_sup'_abs_fin_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} {v c : ℝ≥0} (hX : ∀ i : Fin n, HasTwoSidedSubGammaMGF (X i) v c μ) :
    ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |X i ω|) ∂μ ≤
      √(2 * (v : ℝ) * Real.log (2 * (n : ℝ))) + (c : ℝ) * Real.log (2 * (n : ℝ)) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    HasTwoSidedSubGammaMGF.integral_sup'_abs_le (s := (Finset.univ : Finset (Fin n)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ hX i

/-- **Sub-gamma finite maximum quantile tail bound (weak threshold)**: for any nonempty finite
family `s` of two-sided sub-gamma variables with parameters `(v, c)` satisfying `0 < v ∨ 0 < c`
and any `t ≥ 0`,
`μ.real {ω | √(2 * v * (log (2 * |s|) + t)) + c * (log (2 * |s|) + t) ≤ s.sup' hs |X|} ≤ e^(-t)`.
-/
theorem HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v c : ℝ≥0} {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) v c μ) (hvc : 0 < v ∨ 0 < c)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * (v : ℝ) * (Real.log (2 * (s.card : ℝ)) + t)) +
        (c : ℝ) * (Real.log (2 * (s.card : ℝ)) + t) ≤
      s.sup' hs (fun i ↦ |X i ω|)} ≤ Real.exp (-t) := by
  let _ := (hX hs.choose hs.choose_spec).right.isFiniteMeasure
  have hcard_pos : (0 : ℝ) < 2 * (s.card : ℝ) := by
    have hsc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    positivity
  have hL_nonneg : 0 ≤ Real.log (2 * (s.card : ℝ)) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
    linarith)
  set u : ℝ := Real.log (2 * (s.card : ℝ)) + t
  have hu : 0 ≤ u := add_nonneg hL_nonneg ht
  set q : ℝ := √(2 * (v : ℝ) * u) + (c : ℝ) * u
  have hunion : {ω | q ≤ s.sup' hs (fun i ↦ |X i ω|)} = ⋃ i ∈ s, {ω | q ≤ |X i ω|} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hunion]
  refine (measureReal_biUnion_finset_le s fun i ↦ {ω | q ≤ |X i ω|}).trans ?_
  have hterm : ∀ i ∈ s, μ.real {ω | q ≤ |X i ω|} ≤ 2 * Real.exp (-u) := fun i hi ↦
    (hX i hi).measureReal_abs_ge_quantile_le hvc hu
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * (2 * Real.exp (-u))
      = (2 * (s.card : ℝ)) * (Real.exp (-Real.log (2 * (s.card : ℝ))) * Real.exp (-t)) := by
        dsimp [u]; rw [neg_add, Real.exp_add]; ring
    _ = (2 * (s.card : ℝ)) * ((2 * (s.card : ℝ))⁻¹ * Real.exp (-t)) := by
        rw [Real.exp_neg, Real.exp_log hcard_pos]
    _ = Real.exp (-t) := by field_simp

/-- **Sub-gamma finite maximum quantile tail bound (strict threshold)**: valid for all parameters
`(v, c) : ℝ≥0 × ℝ≥0` (including `(0, 0)`). -/
theorem HasTwoSidedSubGammaMGF.measureReal_sup'_abs_gt_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v c : ℝ≥0} {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) v c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * (v : ℝ) * (Real.log (2 * (s.card : ℝ)) + t)) +
        (c : ℝ) * (Real.log (2 * (s.card : ℝ)) + t) <
      s.sup' hs (fun i ↦ |X i ω|)} ≤ Real.exp (-t) := by
  let _ := (hX hs.choose hs.choose_spec).right.isFiniteMeasure
  have hcard_pos : (0 : ℝ) < 2 * (s.card : ℝ) := by
    have hsc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    positivity
  have hL_nonneg : 0 ≤ Real.log (2 * (s.card : ℝ)) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
    linarith)
  set u : ℝ := Real.log (2 * (s.card : ℝ)) + t
  have hu : 0 ≤ u := add_nonneg hL_nonneg ht
  set q : ℝ := √(2 * (v : ℝ) * u) + (c : ℝ) * u
  have hunion : {ω | q < s.sup' hs (fun i ↦ |X i ω|)} = ⋃ i ∈ s, {ω | q < |X i ω|} := by
    ext ω
    simp [Finset.lt_sup'_iff]
  rw [hunion]
  refine (measureReal_biUnion_finset_le s fun i ↦ {ω | q < |X i ω|}).trans ?_
  have hterm : ∀ i ∈ s, μ.real {ω | q < |X i ω|} ≤ 2 * Real.exp (-u) := fun i hi ↦
    (hX i hi).measureReal_abs_gt_quantile_le hu
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * (2 * Real.exp (-u))
      = (2 * (s.card : ℝ)) * (Real.exp (-Real.log (2 * (s.card : ℝ))) * Real.exp (-t)) := by
        dsimp [u]; rw [neg_add, Real.exp_add]; ring
    _ = (2 * (s.card : ℝ)) * ((2 * (s.card : ℝ))⁻¹ * Real.exp (-t)) := by
        rw [Real.exp_neg, Real.exp_log hcard_pos]
    _ = Real.exp (-t) := by field_simp

/-- **Heterogeneous sub-gamma finite maximum quantile tail bound**: uses `V = s.sup' hs v` and
`C = s.sup' hs c` whenever `0 < V ∨ 0 < C`. -/
theorem HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le_sup' {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} {v c : ι → ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (v i) (c i) μ)
    (hvc : 0 < s.sup' hs v ∨ 0 < s.sup' hs c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * ((s.sup' hs v : ℝ≥0) : ℝ) * (Real.log (2 * (s.card : ℝ)) + t)) +
        ((s.sup' hs c : ℝ≥0) : ℝ) * (Real.log (2 * (s.card : ℝ)) + t) ≤
      s.sup' hs (fun i ↦ |X i ω|)} ≤ Real.exp (-t) :=
  HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le hs
    (fun i hi ↦ (hX i hi).mono (Finset.le_sup' v hi) (Finset.le_sup' c hi)) hvc ht

/-- **`Fin n` specialization of the sub-gamma finite maximum tail bound** (`1 ≤ n`). -/
theorem HasTwoSidedSubGammaMGF.measureReal_sup'_abs_fin_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {v c : ℝ≥0}
    (hX : ∀ i : Fin n, HasTwoSidedSubGammaMGF (X i) v c μ) (hvc : 0 < v ∨ 0 < c)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * (v : ℝ) * (Real.log (2 * (n : ℝ)) + t)) +
        (c : ℝ) * (Real.log (2 * (n : ℝ)) + t) ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |X i ω|)} ≤ Real.exp (-t) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le (s := (Finset.univ : Finset (Fin n)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hX i) hvc ht

end FiniteMaxima

/-! ### 2. Sub-gamma even-moment and variance bounds (BLM Theorem 2.3) -/

section MomentsAndVariance

private noncomputable def subGammaQuantileInv (v c : ℝ≥0) (y : ℝ) : ℝ :=
  (2 * y / (√(2 * (v : ℝ) + 4 * (c : ℝ) * y) + √(2 * (v : ℝ)))) ^ 2

private lemma subGammaQuantileInv_nonneg (v c : ℝ≥0) (y : ℝ) : 0 ≤ subGammaQuantileInv v c y :=
  sq_nonneg _

private lemma measurable_subGammaQuantileInv (v c : ℝ≥0) :
    Measurable (subGammaQuantileInv v c) := by
  unfold subGammaQuantileInv
  fun_prop

private lemma subGammaQuantileInv_cancel {v c : ℝ≥0} (hvc : 0 < v ∨ 0 < c) {y : ℝ} (hy : 0 ≤ y) :
    √(2 * (v : ℝ) * subGammaQuantileInv v c y) + (c : ℝ) * subGammaQuantileInv v c y = y := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [subGammaQuantileInv]
  let a : ℝ := (v : ℝ)
  let b : ℝ := (c : ℝ)
  have ha : 0 ≤ a := v.coe_nonneg
  have hb : 0 ≤ b := c.coe_nonneg
  have hab : 0 < a ∨ 0 < b := hvc.imp NNReal.coe_pos.mpr NNReal.coe_pos.mpr
  let R : ℝ := √(2 * a + 4 * b * y)
  let A : ℝ := √(2 * a)
  let D : ℝ := R + A
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    rcases hab with ha_pos | hb_pos
    · positivity
    · have : 0 < 4 * b * y := by positivity
      linarith)
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hR_pos (Real.sqrt_nonneg _)
  let u : ℝ := 2 * y / D
  have hu_nn : 0 ≤ u := div_nonneg (by positivity) hD_pos.le
  have hq_eq : subGammaQuantileInv v c y = u ^ 2 := rfl
  rw [hq_eq, show 2 * (v : ℝ) * u ^ 2 = (A * u) ^ 2 by
    dsimp [A, a]; rw [mul_pow, Real.sq_sqrt (by positivity)],
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hu_nn)]
  have hRA : R ^ 2 - A ^ 2 = 4 * b * y := by
    dsimp [R, A]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  change A * u + b * u ^ 2 = y
  have hkey : 2 * (A * D + 2 * b * y) = D ^ 2 := by
    dsimp [D]; linear_combination -hRA
  dsimp [u]
  have hden : D ≠ 0 := hD_pos.ne'
  calc A * (2 * y / D) + b * (2 * y / D) ^ 2
      = y * (2 * (A * D + 2 * b * y)) / D ^ 2 := by field_simp
    _ = y * D ^ 2 / D ^ 2 := by rw [hkey]
    _ = y := by field_simp

private lemma subGammaQuantile_strictMonoOn {v c : ℝ≥0} (hvc : 0 < v ∨ 0 < c) :
    StrictMonoOn (fun s : ℝ ↦ √(2 * (v : ℝ) * s) + (c : ℝ) * s) (Ici 0) := by
  intro s₁ (hs₁ : 0 ≤ s₁) s₂ (hs₂ : 0 ≤ s₂) hlt
  rcases hvc with hv | hc
  · have hv' : (0 : ℝ) < v := hv
    have h1 : √(2 * (v : ℝ) * s₁) < √(2 * (v : ℝ) * s₂) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have h2 : (c : ℝ) * s₁ ≤ (c : ℝ) * s₂ := mul_le_mul_of_nonneg_left hlt.le c.coe_nonneg
    linarith
  · have hc' : (0 : ℝ) < c := hc
    have h1 : √(2 * (v : ℝ) * s₁) ≤ √(2 * (v : ℝ) * s₂) :=
      Real.sqrt_le_sqrt (by gcongr)
    have h2 : (c : ℝ) * s₁ < (c : ℝ) * s₂ := mul_lt_mul_of_pos_left hlt hc'
    linarith

private lemma le_subGammaQuantileInv_iff {v c : ℝ≥0} (hvc : 0 < v ∨ 0 < c) {s y : ℝ}
    (hs : 0 ≤ s) (hy : 0 ≤ y) :
    s ≤ subGammaQuantileInv v c y ↔ √(2 * (v : ℝ) * s) + (c : ℝ) * s ≤ y := by
  have hsm := subGammaQuantile_strictMonoOn hvc
  have hq_nn : subGammaQuantileInv v c y ∈ Ici 0 := subGammaQuantileInv_nonneg v c y
  rw [← hsm.le_iff_le hs hq_nn, subGammaQuantileInv_cancel hvc hy]

private lemma lintegral_rpow_le_of_exp_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → ℝ} (hS0 : ∀ ω, 0 ≤ S ω) (hSm : AEMeasurable S μ)
    (htail : ∀ s : ℝ, 0 ≤ s → μ.real {ω | s ≤ S ω} ≤ 2 * Real.exp (-s))
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (S ω ^ p) ∂μ ≤ ENNReal.ofReal (2 * Real.Gamma (p + 1)) := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ hS0) hSm hp]
  have hmono : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ S ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.exp (-t)) * ENNReal.ofReal (t ^ (p - 1)) := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
    gcongr
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (htail t (mem_Ioi.mp ht).le)
  have hlin : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * Real.exp (-t)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (2 * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-1 * t)) := by
    have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-1 * t)) (Ioi 0) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := p - 1) (b := 1)
          (by linarith) one_pos one_pos
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp (-t)),
          show (2 * Real.exp (-t)) * t ^ (p - 1) = 2 * (t ^ (p - 1) * Real.exp (-1 * t)) by
            rw [neg_one_mul]; ring],
      ← ofReal_integral_eq_lintegral_ofReal (hint_on.const_mul 2)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
            (Real.exp_nonneg _))),
      integral_const_mul]
  have hgamma : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-1 * t) = Real.Gamma p := by
    simpa [Real.rpow_one, one_mul, sub_add_cancel] using
      integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := p - 1) (b := 1)
        one_pos (by linarith) one_pos
  calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ S ω} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * Real.exp (-t)) * ENNReal.ofReal (t ^ (p - 1)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.Gamma (p + 1)) := by
        rw [hlin, hgamma, ← ENNReal.ofReal_mul hp.le, Real.Gamma_add_one hp.ne']
        congr 1; ring

private lemma integrable_and_integral_pow_le_of_exp_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → ℝ} (hS0 : ∀ ω, 0 ≤ S ω)
    (hSm : AEMeasurable S μ) (htail : ∀ s : ℝ, 0 ≤ s → μ.real {ω | s ≤ S ω} ≤ 2 * Real.exp (-s))
    {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun ω ↦ S ω ^ m) μ ∧ ∫ ω, S ω ^ m ∂μ ≤ 2 * (m ! : ℝ) := by
  have hlin : ∫⁻ ω, ENNReal.ofReal (S ω ^ m) ∂μ ≤ ENNReal.ofReal (2 * (m ! : ℝ)) := by
    have h := lintegral_rpow_le_of_exp_tail hS0 hSm htail (Nat.cast_pos.mpr hm)
    have hgm : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial m
    simpa only [Real.rpow_natCast, hgm] using h
  have hmeas : AEStronglyMeasurable (fun ω ↦ S ω ^ m) μ := (hSm.pow_const m).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ S ω ^ m) μ := ⟨hmeas, by
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (pow_nonneg (hS0 _) m)] using
      hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ pow_nonneg (hS0 ω) m) hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

private lemma add_pow_le_two_pow_sub_one_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {m : ℕ} (hm : 1 ≤ m) :
    (a + b) ^ m ≤ (2 : ℝ) ^ (m - 1) * (a ^ m + b ^ m) := by
  have hcv := (convexOn_pow m).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcv
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring, div_pow] at hcv
  have hm' := mul_le_mul_of_nonneg_left hcv (pow_nonneg zero_le_two m)
  rw [mul_div_cancel₀ _ (pow_ne_zero m two_ne_zero),
    show (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hm]] at hm'
  linarith

private lemma hasTwoSidedSubGammaMGF_quantileInv_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0} (h : HasTwoSidedSubGammaMGF X v c μ)
    (hvc : 0 < v ∨ 0 < c) :
    (∀ ω, 0 ≤ subGammaQuantileInv v c |X ω|) ∧
      AEMeasurable (fun ω ↦ subGammaQuantileInv v c |X ω|) μ ∧
      ∀ s : ℝ, 0 ≤ s → μ.real {ω | s ≤ subGammaQuantileInv v c |X ω|} ≤ 2 * Real.exp (-s) := by
  refine ⟨fun ω ↦ subGammaQuantileInv_nonneg v c |X ω|,
    (measurable_subGammaQuantileInv v c).comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable h.right.aemeasurable),
    fun s hs ↦ ?_⟩
  have hset : {ω | s ≤ subGammaQuantileInv v c |X ω|} =
      {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s ≤ |X ω|} := by
    ext ω
    exact le_subGammaQuantileInv_iff hvc hs (abs_nonneg _)
  rw [hset]
  exact h.measureReal_abs_ge_quantile_le hvc hs

/-- **Sharper sub-gamma even-moment bound (Boucheron–Lugosi–Massart Theorem 2.3)**:
for any two-sided sub-gamma variable `X` with parameters `(v, c)` and any `k ≥ 1`,
`∫ ω, X ω ^ (2 * k) ∂μ ≤ (k ! : ℝ) * (8 * (v : ℝ)) ^ k + ((2 * k)! : ℝ) * (2 * (c : ℝ)) ^ (2 * k)`.
-/
theorem HasTwoSidedSubGammaMGF.integral_pow_two_mul_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0} (h : HasTwoSidedSubGammaMGF X v c μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, X ω ^ (2 * k) ∂μ ≤
      (k ! : ℝ) * (8 * (v : ℝ)) ^ k + ((2 * k)! : ℝ) * (2 * (c : ℝ)) ^ (2 * k) := by
  by_cases hvc : 0 < v ∨ 0 < c
  · let _ := h.right.isFiniteMeasure
    set S : Ω → ℝ := fun ω ↦ subGammaQuantileInv v c |X ω|
    obtain ⟨hS0, hSm, htail⟩ := hasTwoSidedSubGammaMGF_quantileInv_tail h hvc
    obtain ⟨hSk_int, hSk_le⟩ := integrable_and_integral_pow_le_of_exp_tail hS0 hSm htail hk
    obtain ⟨hS2k_int, hS2k_le⟩ :=
      integrable_and_integral_pow_le_of_exp_tail hS0 hSm htail (by omega : 1 ≤ 2 * k)
    have hpw (ω : Ω) :
        X ω ^ (2 * k) ≤
          (2 : ℝ) ^ (2 * k - 1) *
            ((2 * (v : ℝ)) ^ k * S ω ^ k + (c : ℝ) ^ (2 * k) * S ω ^ (2 * k)) := by
      have hX_eq : |X ω| = √(2 * (v : ℝ) * S ω) + (c : ℝ) * S ω :=
        (subGammaQuantileInv_cancel hvc (abs_nonneg _)).symm
      have hpow_abs : X ω ^ (2 * k) = |X ω| ^ (2 * k) := by
        rw [pow_mul, ← sq_abs, ← pow_mul]
      rw [hpow_abs, hX_eq]
      refine (add_pow_le_two_pow_sub_one_mul (Real.sqrt_nonneg _)
        (mul_nonneg c.coe_nonneg (hS0 ω)) (by omega)).trans_eq ?_
      rw [pow_mul (√(2 * (v : ℝ) * S ω)) 2 k,
        Real.sq_sqrt (mul_nonneg (by positivity) (hS0 ω)),
        mul_pow (2 * (v : ℝ)) (S ω) k, mul_pow (c : ℝ) (S ω) (2 * k)]
    have hdom_int : Integrable (fun ω ↦
        (2 : ℝ) ^ (2 * k - 1) *
          ((2 * (v : ℝ)) ^ k * S ω ^ k + (c : ℝ) ^ (2 * k) * S ω ^ (2 * k))) μ :=
      ((hSk_int.const_mul _).add (hS2k_int.const_mul _)).const_mul _
    have hX2k_int : Integrable (fun ω ↦ X ω ^ (2 * k)) μ :=
      hdom_int.mono' (h.right.aemeasurable.pow_const (2 * k)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have hnn : 0 ≤ X ω ^ (2 * k) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hpw ω)
    refine (integral_mono hX2k_int hdom_int hpw).trans ?_
    rw [integral_const_mul, integral_add (hSk_int.const_mul _) (hS2k_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hlin_le : (2 : ℝ) ^ (2 * k - 1) *
        ((2 * (v : ℝ)) ^ k * ∫ ω, S ω ^ k ∂μ + (c : ℝ) ^ (2 * k) * ∫ ω, S ω ^ (2 * k) ∂μ) ≤
        (2 : ℝ) ^ (2 * k - 1) *
          ((2 * (v : ℝ)) ^ k * (2 * (k ! : ℝ)) +
            (c : ℝ) ^ (2 * k) * (2 * ((2 * k)! : ℝ))) := by gcongr
    refine hlin_le.trans_eq ?_
    have h2 : (2 : ℝ) ^ (2 * k - 1) * 2 = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hv8 : (2 : ℝ) ^ (2 * k) * (2 * (v : ℝ)) ^ k = (8 * (v : ℝ)) ^ k := by
      rw [pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow, ← mul_assoc]
      rw [show (4 : ℝ) * 2 * (v : ℝ) = 8 * (v : ℝ) by ring]
    have hc2 : (2 : ℝ) ^ (2 * k) * (c : ℝ) ^ (2 * k) = (2 * (c : ℝ)) ^ (2 * k) := by
      rw [← mul_pow]
    calc (2 : ℝ) ^ (2 * k - 1) *
          ((2 * (v : ℝ)) ^ k * (2 * (k ! : ℝ)) + (c : ℝ) ^ (2 * k) * (2 * ((2 * k)! : ℝ)))
        = ((2 : ℝ) ^ (2 * k - 1) * 2) * (2 * (v : ℝ)) ^ k * (k ! : ℝ) +
            ((2 : ℝ) ^ (2 * k - 1) * 2) * (c : ℝ) ^ (2 * k) * ((2 * k)! : ℝ) := by ring
      _ = ((2 : ℝ) ^ (2 * k) * (2 * (v : ℝ)) ^ k) * (k ! : ℝ) +
            ((2 : ℝ) ^ (2 * k) * (c : ℝ) ^ (2 * k)) * ((2 * k)! : ℝ) := by rw [h2]
      _ = (k ! : ℝ) * (8 * (v : ℝ)) ^ k + ((2 * k)! : ℝ) * (2 * (c : ℝ)) ^ (2 * k) := by
          rw [hv8, hc2]; ring
  · push Not at hvc
    have hv0 : v = 0 := le_antisymm hvc.1 bot_le
    have hc0 : c = 0 := le_antisymm hvc.2 bot_le
    subst hv0 hc0
    have hzero : X =ᵐ[μ] 0 :=
      (hasTwoSidedSubGammaMGF_zero_right_iff.mp h).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hpow_zero : (fun ω ↦ X ω ^ (2 * k)) =ᵐ[μ] 0 := hzero.mono fun ω hω ↦ by
      simp [hω, show 2 * k ≠ 0 by omega]
    rw [integral_congr_ae hpow_zero]
    simp only [Pi.zero_apply, integral_zero, NNReal.coe_zero, mul_zero]
    simp [show k ≠ 0 by omega, show 2 * k ≠ 0 by omega]

/-- **Sub-gamma even-moment bound (Boucheron–Lugosi–Massart Theorem 2.3)**: for any two-sided
sub-gamma variable `X` with parameters `(v, c)` and any `k ≥ 1`,
`∫ ω, X ω ^ (2 * k) ∂μ ≤ (k ! : ℝ) * (8 * (v : ℝ)) ^ k + ((2 * k)! : ℝ) * (4 * (c : ℝ)) ^ (2 * k)`.
-/
theorem HasTwoSidedSubGammaMGF.integral_pow_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0} (h : HasTwoSidedSubGammaMGF X v c μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, X ω ^ (2 * k) ∂μ ≤
      (k ! : ℝ) * (8 * (v : ℝ)) ^ k + ((2 * k)! : ℝ) * (4 * (c : ℝ)) ^ (2 * k) := by
  refine (h.integral_pow_two_mul_le_two_mul hk).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by linarith [c.coe_nonneg]) _

/-- **Sub-gamma variance bound (Boucheron–Lugosi–Massart Theorem 2.3)**: on a probability space,
any two-sided sub-gamma random variable with parameters `(v, c)` has variance
`variance X μ ≤ 8 * ((v : ℝ) + (c : ℝ) ^ 2)`. -/
theorem HasTwoSidedSubGammaMGF.variance_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF X v c μ) :
    variance X μ ≤ 8 * ((v : ℝ) + (c : ℝ) ^ 2) := by
  rw [variance_of_integral_eq_zero h.right.aemeasurable h.integral_eq_zero]
  simpa using (h.integral_pow_two_mul_le_two_mul (k := 1) le_rfl).trans_eq (by ring)

end MomentsAndVariance

/-! ### 3. Bridges with Bernstein moments, sub-Weibull tails, and sub-Gaussian maxima -/

section Bridges

/-- **Sub-gamma to Bernstein moment bridge**: every two-sided sub-gamma random variable with
parameters `(v, c)` satisfies `HasBernsteinMomentBound` with parameters
`(8 * (√(2 * v) + c) ^ 2, 2 * (√(2 * v) + c))`. -/
theorem HasTwoSidedSubGammaMGF.hasBernsteinMomentBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0} (h : HasTwoSidedSubGammaMGF X v c μ) :
    HasBernsteinMomentBound X
      (Real.toNNReal (8 * (√(2 * (v : ℝ)) + (c : ℝ)) ^ 2))
      (Real.toNNReal (2 * (√(2 * (v : ℝ)) + (c : ℝ)))) μ := by
  rw [hasBernsteinMomentBound_iff]
  intro m hm
  by_cases hvc : 0 < v ∨ 0 < c
  · let _ := h.right.isFiniteMeasure
    set S : Ω → ℝ := fun ω ↦ subGammaQuantileInv v c |X ω|
    obtain ⟨hS0, hSm, htail⟩ := hasTwoSidedSubGammaMGF_quantileInv_tail h hvc
    have hrpow_half := lintegral_rpow_le_of_exp_tail hS0 hSm htail
      (p := (m : ℝ) / 2) (by positivity [show (0 : ℝ) < m by exact_mod_cast (by omega : 0 < m)])
    have hrpow_full := lintegral_rpow_le_of_exp_tail hS0 hSm htail
      (p := (m : ℝ)) (Nat.cast_pos.mpr (by omega))
    have hgamma_half : Real.Gamma ((m : ℝ) / 2 + 1) ≤ (m ! : ℝ) :=
      gamma_div_add_one_le_factorial (r := 2) (by norm_num) m
    have hgamma_full : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial m
    have hpw (ω : Ω) : ENNReal.ofReal (|X ω| ^ m) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (√(2 * (v : ℝ))) ^ m) *
          ENNReal.ofReal (S ω ^ ((m : ℝ) / 2)) +
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (c : ℝ) ^ m) * ENNReal.ofReal (S ω ^ (m : ℝ)) := by
      have hX_eq : |X ω| = √(2 * (v : ℝ) * S ω) + (c : ℝ) * S ω :=
        (subGammaQuantileInv_cancel hvc (abs_nonneg _)).symm
      have hsqrt_mul : √(2 * (v : ℝ) * S ω) = √(2 * (v : ℝ)) * S ω ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (S ω)]
      have hrpow_m : (S ω ^ (1 / 2 : ℝ)) ^ m = S ω ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hS0 ω)]; congr 1; ring
      have hreal : |X ω| ^ m ≤
          (2 : ℝ) ^ (m - 1) * (√(2 * (v : ℝ))) ^ m * S ω ^ ((m : ℝ) / 2) +
            (2 : ℝ) ^ (m - 1) * (c : ℝ) ^ m * S ω ^ (m : ℝ) := by
        rw [hX_eq]
        refine (add_pow_le_two_pow_sub_one_mul (Real.sqrt_nonneg _)
          (mul_nonneg c.coe_nonneg (hS0 ω)) (by omega)).trans_eq ?_
        rw [hsqrt_mul, mul_pow, hrpow_m, mul_pow, Real.rpow_natCast]
        ring
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hS0 ω) _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg (hS0 ω) _))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hadd_le : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ m) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (√(2 * (v : ℝ))) ^ m) *
          ∫⁻ ω, ENNReal.ofReal (S ω ^ ((m : ℝ) / 2)) ∂μ +
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (c : ℝ) ^ m) *
          ∫⁻ ω, ENNReal.ofReal (S ω ^ (m : ℝ)) ∂μ := by
      refine (lintegral_mono hpw).trans_eq ?_
      have hm1 : AEMeasurable
          (fun ω ↦ ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (√(2 * (v : ℝ))) ^ m) *
            ENNReal.ofReal (S ω ^ ((m : ℝ) / 2))) μ :=
        (ENNReal.measurable_ofReal.comp_aemeasurable (hSm.pow_const _)).const_mul _
      have ha1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (S ω ^ ((m : ℝ) / 2))) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hSm.pow_const _)
      have ha2 : AEMeasurable (fun ω ↦ ENNReal.ofReal (S ω ^ (m : ℝ))) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hSm.pow_const _)
      rw [lintegral_add_left' hm1, lintegral_const_mul'' _ ha1, lintegral_const_mul'' _ ha2]
    refine hadd_le.trans ?_
    have hmul_le :
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (√(2 * (v : ℝ))) ^ m) *
            ∫⁻ ω, ENNReal.ofReal (S ω ^ ((m : ℝ) / 2)) ∂μ +
          ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (c : ℝ) ^ m) *
            ∫⁻ ω, ENNReal.ofReal (S ω ^ (m : ℝ)) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (√(2 * (v : ℝ))) ^ m) *
            ENNReal.ofReal (2 * (m ! : ℝ)) +
          ENNReal.ofReal ((2 : ℝ) ^ (m - 1) * (c : ℝ) ^ m) *
            ENNReal.ofReal (2 * (m ! : ℝ)) := by
      gcongr
      · exact hrpow_half.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      · exact hrpow_full.trans_eq (by rw [hgamma_full])
    refine hmul_le.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set A : ℝ := √(2 * (v : ℝ))
    set B : ℝ := (c : ℝ)
    set K : ℝ := 2 * (A + B)
    have hA : 0 ≤ A := Real.sqrt_nonneg _
    have hB : 0 ≤ B := c.coe_nonneg
    have hK : 0 ≤ K := by positivity
    have h2m : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow_sum : A ^ m + B ^ m ≤ (A + B) ^ m := by
      have hsum_le : (A + B) ^ m = ∑ i ∈ Finset.range (m + 1), A ^ i * B ^ (m - i) * (m.choose i) :=
        add_pow A B m
      have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hm_mem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have h0m : (0 : ℕ) ≠ m := by omega
      have hpair := Finset.add_sum_erase (Finset.range (m + 1))
        (fun i ↦ A ^ i * B ^ (m - i) * (m.choose i)) h0
      have hm_in_erase : m ∈ (Finset.range (m + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨h0m.symm, hm_mem⟩
      have hrest : B ^ m + A ^ m ≤
          ∑ i ∈ Finset.range (m + 1), A ^ i * B ^ (m - i) * (m.choose i) := by
        rw [← hpair]
        have hpair2 := Finset.add_sum_erase ((Finset.range (m + 1)).erase 0)
          (fun i ↦ A ^ i * B ^ (m - i) * (m.choose i)) hm_in_erase
        rw [← hpair2]
        have hnonneg : 0 ≤ ∑ i ∈ ((Finset.range (m + 1)).erase 0).erase m,
            A ^ i * B ^ (m - i) * (m.choose i) :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, Nat.sub_self, Nat.choose_self]
        linarith
      linarith [hsum_le, hrest]
    calc (2 : ℝ) ^ (m - 1) * A ^ m * (2 * (m ! : ℝ)) +
          (2 : ℝ) ^ (m - 1) * B ^ m * (2 * (m ! : ℝ))
        = (2 : ℝ) ^ m * (A ^ m + B ^ m) * (m ! : ℝ) := by rw [← h2m]; ring
      _ ≤ (2 : ℝ) ^ m * (A + B) ^ m * (m ! : ℝ) := by gcongr
      _ = K ^ m * (m ! : ℝ) := by dsimp [K]; rw [mul_pow]
      _ = (m ! : ℝ) / 2 * (Real.toNNReal K : ℝ) ^ (m - 2) *
            (Real.toNNReal (8 * (A + B) ^ 2) : ℝ) := by
          rw [Real.coe_toNNReal K hK, Real.coe_toNNReal _ (by positivity),
            show K ^ m = K ^ (m - 2) * K ^ 2 by rw [← pow_add, Nat.sub_add_cancel hm],
            show K ^ 2 = 4 * (A + B) ^ 2 by dsimp [K]; ring]
          ring
  · push Not at hvc
    have hv0 : v = 0 := le_antisymm hvc.1 bot_le
    have hc0 : c = 0 := le_antisymm hvc.2 bot_le
    subst hv0 hc0
    have hzero : X =ᵐ[μ] 0 :=
      (hasTwoSidedSubGammaMGF_zero_right_iff.mp h).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae : (fun ω ↦ ENNReal.ofReal (|X ω| ^ m)) =ᵐ[μ] 0 := hzero.mono fun ω hω ↦ by
      simp [hω, show m ≠ 0 by omega]
    rw [lintegral_congr_ae hae]
    simp only [Pi.zero_apply, lintegral_zero]
    exact bot_le

/-- Integrability of the finite maximum `s.sup' hs (fun i ↦ |X i ω|)` under centered Bernstein
moment bounds. -/
theorem HasBernsteinMomentBound.integrable_sup'_abs {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v M : ι → ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hmom : ∀ i ∈ s, HasBernsteinMomentBound (X i) (v i) (M i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ |X i ω|)) μ :=
  HasTwoSidedSubGammaMGF.integrable_sup'_abs hs fun i hi ↦
    (hmom i hi).hasTwoSidedSubGammaMGF (hX i hi) (hmean i hi)

/-- **Bernstein-moment finite maximum expectation inequality**: for any nonempty finite family of
centered variables satisfying `HasBernsteinMomentBound (X i) v M μ`,
`∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ √(2 * v * log (2 * |s|)) + M * log (2 * |s|)`. -/
theorem HasBernsteinMomentBound.integral_sup'_abs_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v M : ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hmom : ∀ i ∈ s, HasBernsteinMomentBound (X i) v M μ) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤
      √(2 * (v : ℝ) * Real.log (2 * (s.card : ℝ))) + (M : ℝ) * Real.log (2 * (s.card : ℝ)) :=
  HasTwoSidedSubGammaMGF.integral_sup'_abs_le hs fun i hi ↦
    (hmom i hi).hasTwoSidedSubGammaMGF (hX i hi) (hmean i hi)

/-- **Bernstein-moment finite maximum tail bound**: union-bound quantile tail for centered
variables satisfying `HasBernsteinMomentBound (X i) v M μ`. -/
theorem HasBernsteinMomentBound.measureReal_sup'_abs_ge_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v M : ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hmom : ∀ i ∈ s, HasBernsteinMomentBound (X i) v M μ) (hvM : 0 < v ∨ 0 < M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * (v : ℝ) * (Real.log (2 * (s.card : ℝ)) + t)) +
        (M : ℝ) * (Real.log (2 * (s.card : ℝ)) + t) ≤
      s.sup' hs (fun i ↦ |X i ω|)} ≤ Real.exp (-t) :=
  HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le hs
    (fun i hi ↦ (hmom i hi).hasTwoSidedSubGammaMGF (hX i hi) (hmean i hi)) hvM ht

/-- **Massart's finite lemma for sub-Gaussian maxima**: if each `X i` (`i ∈ s`) satisfies
`HasSubgaussianMGF (X i) v μ`, then
`∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ √(2 * v * log (2 * |s|))`. -/
theorem HasSubgaussianMGF.integral_sup'_abs_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v : ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) v μ) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω|) ∂μ ≤ √(2 * (v : ℝ) * Real.log (2 * (s.card : ℝ))) := by
  simpa only [NNReal.coe_zero, zero_mul, add_zero] using
    HasTwoSidedSubGammaMGF.integral_sup'_abs_le hs (c := 0) fun i hi ↦
      (hX i hi).hasTwoSidedSubGammaMGF

/-- **Centered sub-Weibull (`1 ≤ r`) finite maximum expectation inequality**: if each `X i`
(`i ∈ s`) satisfies `HasSubWeibullTail (X i) μ c K r` with `1 ≤ r`, then the maximum of the
centered absolute deviations `|X i ω - μ[X i]|` satisfies
`∫ ω, s.sup' hs (fun i ↦ |X i ω - μ[X i]|) ∂μ ≤`
`√(16 * c * K ^ 2 * log (2 * |s|)) + 2 * K * log (2 * |s|)`. -/
theorem HasSubWeibullTail.integral_sup'_abs_sub_mean_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {c K r : ℝ} {s : Finset ι}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hsw : ∀ i ∈ s, HasSubWeibullTail (X i) μ c K r) (hr : 1 ≤ r) :
    ∫ ω, s.sup' hs (fun i ↦ |X i ω - μ[X i]|) ∂μ ≤
      √(2 * (8 * c * K ^ 2) * Real.log (2 * (s.card : ℝ))) +
        (2 * K) * Real.log (2 * (s.card : ℝ)) := by
  have hsw0 := (hasSubWeibullTail_iff _ _ _ _ _).mp (hsw hs.choose hs.choose_spec)
  have hc : 0 < c := hsw0.1
  have hK : 0 < K := hsw0.2.1
  have hmean (i : ι) (hi : i ∈ s) : μ[fun ω ↦ X i ω - μ[X i]] = 0 := by
    rw [integral_sub ((hsw i hi).integrable (hX i hi)) (integrable_const _)]
    simp [integral_const]
  have hle := HasBernsteinMomentBound.integral_sup'_abs_le hs
    (X := fun i ω ↦ X i ω - μ[X i])
    (v := Real.toNNReal (8 * c * K ^ 2)) (M := Real.toNNReal (2 * K))
    (fun i hi ↦ (hX i hi).sub aemeasurable_const) hmean
    (fun i hi ↦ (hsw i hi).hasBernsteinMomentBound_sub_mean (hX i hi) hr)
  rwa [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at hle

end Bridges

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for sub-gamma finite maxima**: on `Fin 2 → ℝ` equipped with the
product Laplace law `Measure.pi (fun _ ↦ laplaceMeasure 0 1)`, the two coordinate projections
are two-sided sub-gamma with parameters `(2, 1)`, fail sub-Gaussianity for every variance proxy,
and their maximum is integrable with expectation strictly between `1` and `√(4 * log 4) + log 4`
while satisfying the union-bound tail `exp (-t)`. -/
theorem exists_nontrivial_subGammaMax_laplace :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 2 → Ω → ℝ),
      (∀ i : Fin 2, Measurable (X i) ∧ HasTwoSidedSubGammaMGF (X i) 2 1 μ ∧
        ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF (X i) σ μ) ∧
        Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|)) μ ∧
        1 ≤ ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|) ∂μ ∧
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|) ∂μ ≤
          √(2 * (2 : ℝ) * Real.log (2 * 2)) + (1 : ℝ) * Real.log (2 * 2) ∧
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | √(2 * (2 : ℝ) * (Real.log (2 * 2) + t)) +
              (1 : ℝ) * (Real.log (2 * 2) + t) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|)} ≤ Real.exp (-t) := by
  let ν : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ ν
  have hμ : IsProbabilityMeasure μ := inferInstance
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hsg_raw := hasTwoSidedSubGammaMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one
  have hsg0 : HasTwoSidedSubGammaMGF id 2 1 ν := by
    have h1 := hsg_raw.congr (.of_forall fun _ ↦ sub_zero _)
    rw [show (2 * (1 : ℝ≥0) ^ 2 : ℝ≥0) = 2 by norm_num] at h1
    exact h1
  have hnsg0 : ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF id σ ν := fun σ hsub ↦
    not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one σ
      (hsub.congr (.of_forall fun _ ↦ (sub_zero _).symm))
  have hcoord (i : Fin 2) : Measurable (X i) ∧ HasTwoSidedSubGammaMGF (X i) 2 1 μ ∧
      ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF (X i) σ μ := by
    have hmp : MeasurePreserving (Function.eval i) μ ν := measurePreserving_eval _ i
    have hm : Measurable (X i) := measurable_pi_apply i
    refine ⟨hm, ?_, fun σ hsub ↦ ?_⟩
    · have hmap := hsg0
      rw [← hmp.map_eq] at hmap
      exact hmap.of_map hm.aemeasurable
    · have hid := (HasSubgaussianMGF.id_map_iff hm.aemeasurable).mpr hsub
      rw [hmp.map_eq] at hid
      exact hnsg0 σ hid
  have hint := HasTwoSidedSubGammaMGF.integrable_sup'_abs
    (s := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty fun i _ ↦ (hcoord i).2.1
  have h0_int : Integrable (fun ω ↦ |X 0 ω|) μ := (hcoord 0).2.1.integrable.abs
  have h1_eq : (1 : ℝ) = ∫ ω, |X 0 ω| ∂μ := by
    have hmp0 : MeasurePreserving (Function.eval (0 : Fin 2)) μ ν := measurePreserving_eval _ 0
    have hcomp : ∫ ω, |X 0 ω| ∂μ = ∫ y : ℝ, |y - 0| ∂ν := by
      have hmap : ∫ ω, |X 0 ω| ∂μ = ∫ y : ℝ, |y| ∂(μ.map (Function.eval (0 : Fin 2))) :=
        (integral_map (μ := μ) (measurable_pi_apply (0 : Fin 2)).aemeasurable
          continuous_abs.measurable.aestronglyMeasurable).symm
      rw [hmap, hmp0.map_eq]
      simp [sub_zero]
    have hval := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure zero_lt_one 0 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hval
    linarith
  have hlow : 1 ≤ ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|) ∂μ := by
    rw [h1_eq]
    exact integral_mono h0_int hint fun ω ↦
      Finset.le_sup' (fun i ↦ |X i ω|) (Finset.mem_univ 0)
  have hupp : ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|) ∂μ ≤
      √(2 * (2 : ℝ) * Real.log (2 * 2)) + (1 : ℝ) * Real.log (2 * 2) := by
    simpa only [Nat.cast_ofNat, NNReal.coe_ofNat, NNReal.coe_one] using
      HasTwoSidedSubGammaMGF.integral_sup'_abs_fin_le (n := 2) (by omega) fun i ↦ (hcoord i).2.1
  have htail : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | √(2 * (2 : ℝ) * (Real.log (2 * 2) + t)) +
          (1 : ℝ) * (Real.log (2 * 2) + t) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i ω|)} ≤ Real.exp (-t) := fun t ht ↦ by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_ofNat,
      NNReal.coe_one] using
      HasTwoSidedSubGammaMGF.measureReal_sup'_abs_ge_le
        (s := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty
        (fun i _ ↦ (hcoord i).2.1) (Or.inl zero_lt_two) ht
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, hμ, X, hcoord, hint, hlow, hupp, htail⟩

/-- **Non-vacuity and factorial-moment witness for sub-gamma variance and moments**: under
`laplaceMeasure 0 1`, `id` is two-sided sub-gamma with `(2, 1)`, fails `HasSubgaussianMGF` for
all variance proxies, has strictly positive variance `2 ≤ 8 * (2 + 1 ^ 2)`, and has exact
even moments `(2 * k)!` satisfying `integral_pow_two_mul_le`. -/
theorem exists_nontrivial_subGamma_variance_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      HasTwoSidedSubGammaMGF X 2 1 μ ∧
      (∀ σ : ℝ≥0, ¬ HasSubgaussianMGF X σ μ) ∧
      variance X μ = 2 ∧
      0 < variance X μ ∧
      variance X μ ≤ 8 * ((2 : ℝ) + (1 : ℝ) ^ 2) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∫ ω, X ω ^ (2 * k) ∂μ = ((2 * k)! : ℝ) ∧
        ∫ ω, X ω ^ (2 * k) ∂μ ≤
          (k ! : ℝ) * (8 * (2 : ℝ)) ^ k + ((2 * k)! : ℝ) * (4 * (1 : ℝ)) ^ (2 * k) := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hsg_raw := hasTwoSidedSubGammaMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one
  have hsg : HasTwoSidedSubGammaMGF id 2 1 μ := by
    have h1 := hsg_raw.congr (.of_forall fun _ ↦ sub_zero _)
    rw [show (2 * (1 : ℝ≥0) ^ 2 : ℝ≥0) = 2 by norm_num] at h1
    exact h1
  have hnsg : ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF id σ μ := fun σ hsub ↦
    not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one σ
      (hsub.congr (.of_forall fun _ ↦ (sub_zero _).symm))
  have hvar : variance id μ = 2 := by
    simpa using TauCeti.Probability.variance_id_laplaceMeasure zero_lt_one 0
  have hmom (k : ℕ) (hk : 1 ≤ k) :
      ∫ ω, (id ω) ^ (2 * k) ∂μ = ((2 * k)! : ℝ) ∧
      ∫ ω, (id ω) ^ (2 * k) ∂μ ≤
        (k ! : ℝ) * (8 * (2 : ℝ)) ^ k + ((2 * k)! : ℝ) * (4 * (1 : ℝ)) ^ (2 * k) := by
    have heq : ∫ ω, (id ω) ^ (2 * k) ∂μ = ((2 * k)! : ℝ) := by
      have hpow : (fun ω : ℝ ↦ (id ω) ^ (2 * k)) = fun ω ↦ |ω - 0| ^ (2 * k) := by
        ext ω; simp [pow_mul, sq_abs]
      rw [hpow]
      simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure zero_lt_one 0 (2 * k)
    exact ⟨heq, by
      simpa only [NNReal.coe_ofNat, NNReal.coe_one] using hsg.integral_pow_two_mul_le hk⟩
  exact ⟨ℝ, inferInstance, inferInstance, μ, hμ, id, hsg, hnsg, hvar, by linarith,
    by simpa only [NNReal.coe_ofNat, NNReal.coe_one] using hsg.variance_le, hmom⟩

end Witnesses

end ProbabilityTheory
end
