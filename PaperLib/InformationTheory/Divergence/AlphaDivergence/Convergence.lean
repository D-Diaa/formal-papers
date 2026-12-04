module

public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic
public import PaperLib.InformationTheory.Renyi.MixtureConvexity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convergence Equivalences, TV/Hellinger Bounds, and Mixture Convexity of $\delta$-Divergences

Quantitative total-variation and squared-Hellinger comparisons for Amari's canonical
$\delta$-information separation `PaperLib.InformationTheory.deltaDiv` ($\delta \in (0, 1)$),
topological equivalence of squared Hellinger, total variation, and subcritical $\delta$-divergence
convergence along arbitrary filters together with boundary failure witnesses at the Kullback–Leibler
endpoints $\delta \in \{0, 1\}$, and Markov-kernel and finite-sum mixture convexity.

## Main results

* `PaperLib.InformationTheory.deltaDiv_eq_one_sub_integral_rnDeriv_div`,
  `PaperLib.InformationTheory.deltaDiv_fintype`: dominating-measure integral and finite-alphabet
  formulas for probability measures.
* `PaperLib.InformationTheory.one_sub_toReal_hellingerIntegral_le_tvDist_div`,
  `PaperLib.InformationTheory.deltaDiv_le_tvDist_div`,
  `PaperLib.InformationTheory.hellingerIntegral_le_ehellingerAffinity_rpow`,
  `PaperLib.InformationTheory.max_inv_mul_hellingerSq_le_deltaDiv`,
  `PaperLib.InformationTheory.hellingerSq_le_deltaDiv`,
  `PaperLib.InformationTheory.tvDist_sq_le_four_mul_deltaDiv`: two-sided quantitative comparisons
  with total variation and squared Hellinger distance.
* `PaperLib.InformationTheory.tendsto_deltaDiv_of_tendsto_tvDist`,
  `PaperLib.InformationTheory.tendsto_tvDist_of_tendsto_deltaDiv`,
  `PaperLib.InformationTheory.tendsto_deltaDiv_iff_tendsto_tvDist`,
  `PaperLib.InformationTheory.tfae_tendsto_zero_hellingerSq_tvDist_deltaDiv`: equivalence of
  convergence in squared Hellinger distance, total variation, and `deltaDiv δ` for all
  $\delta \in (0, 1)$.
* `PaperLib.InformationTheory.exists_bool_tendsto_tvDist_klDiv_eq_top`,
  `PaperLib.InformationTheory.exists_nat_tendsto_tvDist_klDiv_tendsto_atTop`,
  `PaperLib.InformationTheory.exists_nat_tendsto_tvDist_klDiv_rev_tendsto_atTop`: counterexamples at
  the boundary orders $\delta = 1$ and $\delta = 0$ even under mutual absolute continuity and
  finite Kullback–Leibler divergence.
* `PaperLib.InformationTheory.deltaDiv_comp_le_integral`,
  `PaperLib.InformationTheory.deltaDiv_comp_const_le_integral`,
  `PaperLib.InformationTheory.deltaDiv_sum_le_sum`,
  `PaperLib.InformationTheory.deltaDiv_sum_const_le_sum`: Markov-kernel and finite-sum mixture
  convexity of `deltaDiv`.
* `PaperLib.InformationTheory.exists_bool_deltaDiv_pos_lt`: strict sandwich non-vacuity witness on
  `Bool`.

## References

* F. Liese and I. Vajda, *On Divergences and Informations in Statistics and Information Theory*,
  IEEE Transactions on Information Theory **52** (2006), no. 10, 4394–4412
  (DOI `10.1109/tit.2006.881731`).
* L. Pardo, *Statistical Inference Based on Divergence Measures*, Chapman and Hall/CRC, 2010
  (DOI `10.1201/9781420034813`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### Radon–Nikodym and finite-alphabet evaluations of `deltaDiv` -/

section Evaluations

variable {X : Type*} [MeasurableSpace X]

/-- **Dominating-measure integral representation of `deltaDiv` for probability measures**:
when $P, Q$ are probability measures both absolutely continuous with respect to a $\sigma$-finite
measure $\xi$ and $\delta \in (0, 1)$,
`deltaDiv δ P Q = (1 - ∫ x, (dP/dξ)^δ * (dQ/dξ)^(1 - δ) ∂ξ) / (δ * (1 - δ))`. -/
theorem deltaDiv_eq_one_sub_integral_rnDeriv_div {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {P Q ξ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite ξ]
    (hP : P ≪ ξ) (hQ : Q ≪ ξ) :
    deltaDiv δ P Q =
      (1 - ∫ x, (P.rnDeriv ξ x).toReal ^ δ * (Q.rnDeriv ξ x).toReal ^ (1 - δ) ∂ξ) /
        (δ * (1 - δ)) := by
  rw [deltaDiv_eq_deltaDivDensity hδ hP hQ]
  exact deltaDivDensity_eq_one_sub_integral_div hδ
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    (by simpa using Measure.integral_toReal_rnDeriv hP)
    (by simpa using Measure.integral_toReal_rnDeriv hQ)

/-- **Finite-alphabet formula for `deltaDiv`**: on a finite measurable space with measurable
singletons, for probability measures $P, Q$ and $\delta \in (0, 1)$,
`deltaDiv δ P Q = (1 - ∑ x, (P {x}).toReal ^ δ * (Q {x}).toReal ^ (1 - δ)) / (δ * (1 - δ))`. -/
theorem deltaDiv_fintype {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P Q : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    deltaDiv δ P Q =
      (1 - ∑ x : Y, (P {x}).toReal ^ δ * (Q {x}).toReal ^ (1 - δ)) / (δ * (1 - δ)) := by
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ P Q, hellingerIntegral_fintype P hδ.1 hδ.2,
    ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hδ.1.le (measure_ne_top P {x}))
        (ENNReal.rpow_ne_top_of_nonneg (sub_pos.2 hδ.2).le (measure_ne_top Q {x}))]
  congr 2; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]

end Evaluations

/-! ### Quantitative Hellinger/TV bounds and convergence equivalence -/

section BoundsAndEquivalence

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_rnDeriv_rpow_mul {μ ν ξ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Integrable (fun x ↦ (μ.rnDeriv ξ x).toReal ^ α * (ν.rnDeriv ξ x).toReal ^ (1 - α)) ξ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (μ.rnDeriv ξ x).toReal ^ α * (ν.rnDeriv ξ x).toReal ^ (1 - α)) ξ := by fun_prop
  refine (((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ξ)).const_mul α).add
    ((Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ξ)).const_mul (1 - α))).mono' hmeas ?_
  filter_upwards with x
  have hp : 0 ≤ (μ.rnDeriv ξ x).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (ν.rnDeriv ξ x).toReal := ENNReal.toReal_nonneg
  rw [Pi.add_apply, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hq _))]
  exact rpow_mul_rpow_le_linear_comb ⟨hα₀, hα₁⟩ hp hq

private lemma toReal_hellingerIntegral_of_ac {μ ν ξ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (_hμ : μ ≪ ξ) (hν : ν ≪ ξ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (hellingerIntegral α μ ν).toReal =
      ∫ x, (μ.rnDeriv ξ x).toReal ^ α * (ν.rnDeriv ξ x).toReal ^ (1 - α) ∂ξ := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hν hα₀ hα₁]
  have hae : (fun x ↦ μ.rnDeriv ξ x ^ α * ν.rnDeriv ξ x ^ (1 - α)) =ᵐ[ξ]
      fun x ↦ ENNReal.ofReal ((μ.rnDeriv ξ x).toReal ^ α * (ν.rnDeriv ξ x).toReal ^ (1 - α)) := by
    filter_upwards [Measure.rnDeriv_ne_top μ ξ, Measure.rnDeriv_ne_top ν ξ] with x hμx hνx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.2 hα₁).le,
      ENNReal.ofReal_toReal hμx, ENNReal.ofReal_toReal hνx]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_rnDeriv_rpow_mul hα₀ hα₁) (ae_of_all _ fun _ ↦
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))]

private lemma tvDist_eq_integral_abs_rnDeriv {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
  set ρ := μ + ν
  have hint : Integrable (fun x ↦ |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal|) ρ :=
    ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ρ)).sub
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ρ))).abs
  rw [tvDist, etvDist_eq_lintegral_rnDeriv,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- For probability measures $\mu, \nu$ and $0 < \alpha < 1$,
$1 - H_\alpha(\mu \Vert \nu) \le \frac{1}{2}\lVert \mu - \nu \rVert_{\mathrm{TV}}$. -/
theorem one_sub_toReal_hellingerIntegral_le_tvDist_div {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    1 - (hellingerIntegral α μ ν).toReal ≤ tvDist μ ν / 2 := by
  set ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  let p : X → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal
  let q : X → ℝ := fun x ↦ (ν.rnDeriv ρ x).toReal
  have hp_int : Integrable p ρ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q ρ := Measure.integrable_toReal_rnDeriv
  have hmin_eq : (fun x ↦ min (p x) (q x)) = fun x ↦ (p x + q x - |p x - q x|) / 2 := by
    ext x; rw [min_def]
    split_ifs <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> ring
  have hmin_val : ∫ x, min (p x) (q x) ∂ρ = 1 - tvDist μ ν / 2 := by
    have hadd_sub : ∫ x, (p x + q x - |p x - q x|) ∂ρ =
        (∫ x, (p x + q x) ∂ρ) - ∫ x, |p x - q x| ∂ρ :=
      integral_sub (hp_int.add hq_int) (hp_int.sub hq_int).abs
    rw [hmin_eq, integral_div, hadd_sub, integral_add hp_int hq_int,
      Measure.integral_toReal_rnDeriv hμρ, Measure.integral_toReal_rnDeriv hνρ,
      probReal_univ, probReal_univ, ← tvDist_eq_integral_abs_rnDeriv]; ring
  have hmin_le : ∫ x, min (p x) (q x) ∂ρ ≤ (hellingerIntegral α μ ν).toReal := by
    rw [toReal_hellingerIntegral_of_ac hμρ hνρ hα₀ hα₁]
    have hmin_int : Integrable (fun x ↦ min (p x) (q x)) ρ := by
      rw [hmin_eq]; exact ((hp_int.add hq_int).sub (hp_int.sub hq_int).abs).div_const 2
    refine integral_mono hmin_int (integrable_rnDeriv_rpow_mul hα₀ hα₁) fun x ↦ ?_
    have hm_nn : 0 ≤ min (p x) (q x) := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc min (p x) (q x)
        = min (p x) (q x) ^ (α + (1 - α)) := by rw [add_sub_cancel, Real.rpow_one]
      _ = min (p x) (q x) ^ α * min (p x) (q x) ^ (1 - α) := by
          rcases hm_nn.eq_or_lt with hm0 | hm_pos
          · rw [← hm0, Real.zero_rpow hα₀.ne', zero_mul, add_sub_cancel, Real.zero_rpow one_ne_zero]
          · exact Real.rpow_add hm_pos _ _
      _ ≤ p x ^ α * q x ^ (1 - α) :=
          mul_le_mul (Real.rpow_le_rpow hm_nn (min_le_left _ _) hα₀.le)
            (Real.rpow_le_rpow hm_nn (min_le_right _ _) (sub_pos.2 hα₁).le)
            (Real.rpow_nonneg hm_nn _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  linarith

/-- **Total-variation upper bound on `deltaDiv`**: for probability measures $\mu, \nu$ and
$\delta \in (0, 1)$, `deltaDiv δ μ ν ≤ (tvDist μ ν / 2) / (δ * (1 - δ))`. -/
theorem deltaDiv_le_tvDist_div {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    deltaDiv δ μ ν ≤ (tvDist μ ν / 2) / (δ * (1 - δ)) := by
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ]
  exact div_le_div_of_nonneg_right (one_sub_toReal_hellingerIntegral_le_tvDist_div hδ.1 hδ.2)
    (mul_pos hδ.1 (sub_pos.2 hδ.2)).le

/-- For probability measures $\mu, \nu$ and $0 < \alpha \le \frac{1}{2}$,
$H_\alpha(\mu \Vert \nu) \le H_{1/2}(\mu \Vert \nu)^{2\alpha}$. -/
theorem hellingerIntegral_le_ehellingerAffinity_rpow {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) :
    hellingerIntegral α μ ν ≤ ehellingerAffinity μ ν ^ (2 * α) := by
  rcases hα₁.eq_or_lt with rfl | hα_lt
  · simp [ehellingerAffinity_def]
  have h2α₀ : 0 < 2 * α := by positivity
  have h2α₁ : 0 < 1 - 2 * α := by linarith
  have hν_ac : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hν_ac hα₀ (hα_lt.trans (by norm_num)),
    ehellingerAffinity_def,
    hellingerIntegral_eq_lintegral_rnDeriv_mul (α := 1 / 2) hν_ac (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  have hpt : ∀ᵐ x ∂(μ + ν),
      μ.rnDeriv (μ + ν) x ^ α * ν.rnDeriv (μ + ν) x ^ (1 - α) =
        (μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ)) ^ (2 * α) *
          ν.rnDeriv (μ + ν) x ^ (1 - 2 * α) := by
    filter_upwards [Measure.rnDeriv_ne_top ν (μ + ν)] with x hνx
    rcases eq_or_ne (ν.rnDeriv (μ + ν) x) 0 with hν0 | hν0
    · simp [hν0, ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 - α),
        ENNReal.zero_rpow_of_pos h2α₀, ENNReal.zero_rpow_of_pos h2α₁]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ h2α₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 * α) = α by ring, mul_assoc, ← ENNReal.rpow_add _ _ hν0 hνx,
        show α + (1 - 2 * α) = 1 - α by ring]
  rw [lintegral_congr_ae hpt]
  refine (ENNReal.lintegral_mul_norm_pow_le (by fun_prop) (by fun_prop)
    h2α₀.le h2α₁.le (add_sub_cancel (2 * α) 1)).trans ?_
  rw [Measure.lintegral_rnDeriv hν_ac, measure_univ, ENNReal.one_rpow, mul_one]

/-- **Sharp Hellinger lower bound on `deltaDiv`**: for probability measures $\mu, \nu$ and
$\delta \in (0, 1)$,
$(\max(\delta, 1 - \delta))^{-1} H^2(\mu, \nu) \le D^{(\delta)}(\mu \Vert \nu)$. -/
theorem max_inv_mul_hellingerSq_le_deltaDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (max δ (1 - δ))⁻¹ * hellingerSq μ ν ≤ deltaDiv δ μ ν := by
  have hle_half : ∀ {β : ℝ}, 0 < β → β ≤ 1 / 2 → ∀ (P Q : Measure X)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      (1 - β)⁻¹ * hellingerSq P Q ≤ deltaDiv β P Q := fun {β} hβ₀ hβ₁ P Q _ _ ↦ by
    have hβ_lt : β < 1 := hβ₁.trans_lt (by norm_num)
    have hH_le : (hellingerIntegral β P Q).toReal ≤ (ehellingerAffinity P Q).toReal ^ (2 * β) := by
      have htop : ehellingerAffinity P Q ^ (2 * β) ≠ ∞ := by
        rw [ehellingerAffinity_def]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ((hellingerIntegral_le_one (by norm_num)).trans_lt ENNReal.one_lt_top).ne
      simpa [ENNReal.toReal_rpow] using
        ENNReal.toReal_mono htop (hellingerIntegral_le_ehellingerAffinity_rpow hβ₀ hβ₁)
    have hgm : (ehellingerAffinity P Q).toReal ^ (2 * β) ≤ 2 * β * (ehellingerAffinity P Q).toReal +
        (1 - 2 * β) * 1 := by
      simpa using Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 2 * β)
        (by linarith : 0 ≤ 1 - 2 * β) ENNReal.toReal_nonneg zero_le_one
        (add_sub_cancel (2 * β) 1)
    have haff : (ehellingerAffinity P Q).toReal = hellingerAffinity P Q := by
      rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
        ENNReal.toReal_ofReal (hellingerAffinity_nonneg P Q)]
    rw [deltaDiv_eq_one_sub_hellingerIntegral_div ⟨hβ₀, hβ_lt⟩,
      hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
    have h1 : (hellingerIntegral β P Q).toReal ≤ 2 * β * hellingerAffinity P Q + (1 - 2 * β) := by
      simpa only [mul_one, haff] using hH_le.trans hgm
    have hnum : β * (2 * (1 - hellingerAffinity P Q)) ≤ 1 - (hellingerIntegral β P Q).toReal := by
      linarith
    calc (1 - β)⁻¹ * (2 * (1 - hellingerAffinity P Q))
        = (β * (2 * (1 - hellingerAffinity P Q))) / (β * (1 - β)) := by
            field_simp [hβ₀.ne', (sub_pos.2 hβ_lt).ne']
      _ ≤ (1 - (hellingerIntegral β P Q).toReal) / (β * (1 - β)) :=
            div_le_div_of_nonneg_right hnum (mul_pos hβ₀ (sub_pos.2 hβ_lt)).le
  rcases le_total δ (1 / 2) with hδ_le | hδ_ge
  · rw [max_eq_right (by linarith)]; exact hle_half hδ.1 hδ_le μ ν
  · rw [max_eq_left (by linarith), ← deltaDiv_one_sub hδ, hellingerSq_comm μ ν]
    simpa [sub_sub_cancel] using hle_half (sub_pos.2 hδ.2) (by linarith) ν μ

/-- For probability measures $\mu, \nu$ and $\delta \in (0, 1)$,
`hellingerSq μ ν ≤ deltaDiv δ μ ν`. -/
theorem hellingerSq_le_deltaDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    hellingerSq μ ν ≤ deltaDiv δ μ ν := by
  have hm_pos : 0 < max δ (1 - δ) := lt_max_of_lt_left hδ.1
  have hm_le : max δ (1 - δ) ≤ 1 := max_le hδ.2.le (sub_le_self 1 hδ.1.le)
  calc hellingerSq μ ν
      ≤ (max δ (1 - δ))⁻¹ * hellingerSq μ ν :=
        le_mul_of_one_le_left (hellingerSq_nonneg μ ν) ((one_le_inv₀ hm_pos).2 hm_le)
    _ ≤ deltaDiv δ μ ν := max_inv_mul_hellingerSq_le_deltaDiv hδ

/-- **Total-variation squared lower bound on `deltaDiv`**: for probability measures $\mu, \nu$ and
$\delta \in (0, 1)$, `tvDist μ ν ^ 2 ≤ 4 * deltaDiv δ μ ν`. -/
theorem tvDist_sq_le_four_mul_deltaDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    tvDist μ ν ^ 2 ≤ 4 * deltaDiv δ μ ν := by
  have htv : tvDist μ ν ^ 2 ≤ 4 * hellingerSq μ ν := by
    refine (tvDist_sq_le_hellingerSq_mul_four_sub μ ν).trans ?_
    exact (mul_le_mul_of_nonneg_left (sub_le_self 4 (hellingerSq_nonneg μ ν))
      (hellingerSq_nonneg μ ν)).trans_eq (mul_comm _ _)
  exact htv.trans (mul_le_mul_of_nonneg_left (hellingerSq_le_deltaDiv hδ) (by norm_num))

/-- Total-variation convergence implies $\delta$-divergence convergence for every
$\delta \in (0, 1)$. -/
theorem tendsto_deltaDiv_of_tendsto_tvDist {ι : Type*} {l : Filter ι}
    {P : ι → Measure X} {Q : Measure X} [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure Q] (hTV : Tendsto (fun i ↦ tvDist (P i) Q) l (𝓝 0))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ deltaDiv δ (P i) Q) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hTV.div_const 2).div_const (δ * (1 - δ)))
    (fun i ↦ deltaDiv_nonneg hδ (P i) Q) (fun i ↦ deltaDiv_le_tvDist_div hδ)

/-- For any fixed $\delta \in (0, 1)$, $\delta$-divergence convergence implies total-variation
convergence. -/
theorem tendsto_tvDist_of_tendsto_deltaDiv {ι : Type*} {l : Filter ι}
    {P : ι → Measure X} {Q : Measure X} [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure Q] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hD : Tendsto (fun i ↦ deltaDiv δ (P i) Q) l (𝓝 0)) :
    Tendsto (fun i ↦ tvDist (P i) Q) l (𝓝 0) := by
  have hsq : Tendsto (fun i ↦ tvDist (P i) Q ^ 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hD.const_mul 4)
      (fun _ ↦ sq_nonneg _) (fun i ↦ tvDist_sq_le_four_mul_deltaDiv hδ)
  have hsqrt : Tendsto (fun i ↦ √(tvDist (P i) Q ^ 2)) l (𝓝 0) := by
    have hcomp : Tendsto (fun i ↦ √(tvDist (P i) Q ^ 2)) l (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa using hcomp
  exact hsqrt.congr fun i ↦ Real.sqrt_sq tvDist_nonneg

/-- For any fixed $\delta \in (0, 1)$, convergence in $\delta$-divergence is equivalent to
convergence in total variation. -/
theorem tendsto_deltaDiv_iff_tendsto_tvDist {ι : Type*} {l : Filter ι}
    {P : ι → Measure X} {Q : Measure X} [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure Q] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ deltaDiv δ (P i) Q) l (𝓝 0) ↔
      Tendsto (fun i ↦ tvDist (P i) Q) l (𝓝 0) :=
  ⟨tendsto_tvDist_of_tendsto_deltaDiv hδ, fun h ↦ tendsto_deltaDiv_of_tendsto_tvDist h hδ⟩

/-- **Topological equivalence of squared Hellinger, total variation, and subcritical
$\delta$-divergence convergence**: for probability measures $(P_i)$ and $Q$ along any filter $l$,
convergence to $0$ in $H^2$, in total variation, in `deltaDiv δ` for all $\delta \in (0, 1)$, and
in `deltaDiv δ` for some $\delta \in (0, 1)$ are mutually equivalent. -/
theorem tfae_tendsto_zero_hellingerSq_tvDist_deltaDiv {ι : Type*} {l : Filter ι}
    (P : ι → Measure X) (Q : Measure X) [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure Q] :
    List.TFAE [
      Tendsto (fun i ↦ hellingerSq (P i) Q) l (𝓝 0),
      Tendsto (fun i ↦ tvDist (P i) Q) l (𝓝 0),
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun i ↦ deltaDiv δ (P i) Q) l (𝓝 0),
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun i ↦ deltaDiv δ (P i) Q) l (𝓝 0)
    ] := by
  tfae_have 1 → 2 := fun hH ↦ by
    have h2 : Tendsto (fun i ↦ deltaDiv (1 / 2) (P i) Q) l (𝓝 0) := by
      have hmul : Tendsto (fun i ↦ 2 * hellingerSq (P i) Q) l (𝓝 0) := by
        simpa using hH.const_mul 2
      have heq : (fun i ↦ deltaDiv (1 / 2) (P i) Q) = fun i ↦ 2 * hellingerSq (P i) Q := by
        ext i; exact deltaDiv_half_eq_two_mul_hellingerSq (P i) Q
      simpa only [heq] using hmul
    exact tendsto_tvDist_of_tendsto_deltaDiv ⟨by norm_num, by norm_num⟩ h2
  tfae_have 2 → 3 := fun hTV δ hδ ↦ tendsto_deltaDiv_of_tendsto_tvDist hTV hδ
  tfae_have 3 → 4 :=
    fun h ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  tfae_have 4 → 1 := fun ⟨δ, hδ, hD⟩ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
      (fun i ↦ hellingerSq_nonneg (P i) Q) (fun i ↦ hellingerSq_le_deltaDiv hδ)
  tfae_finish

end BoundsAndEquivalence

/-! ### Boundary failure witnesses at $\delta = 1$ and $\delta = 0$ -/

section BoundaryFailureWitnesses

/-- **Failure of TV-controlled convergence at $\delta = 1$ on `Bool`**: there exist probability
measures $P_n \to Q$ in total variation such that $D_{\mathrm{KL}}(P_n \Vert Q) = \infty$ for all
$n$. -/
theorem exists_bool_tendsto_tvDist_klDiv_eq_top :
    ∃ (P : ℕ → Measure Bool) (Q : Measure Bool),
      (∀ n, IsProbabilityMeasure (P n)) ∧ IsProbabilityMeasure Q ∧
      Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) ∧ ∀ n, klDiv (P n) Q = ∞ := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let P : ℕ → Measure Bool := fun n ↦
    ENNReal.ofReal (1 - ε n) • Measure.dirac false + ENNReal.ofReal (ε n) • Measure.dirac true
  let Q : Measure Bool := Measure.dirac false
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_lt : ∀ n, ε n < 1 :=
    fun n ↦ inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ ⟨by
    simp only [P, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 (hε_lt n).le) (hε_pos n).le]
    norm_num⟩
  have htv : Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) := by
    have hε_lim : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).const_mul 2
    refine hε_lim.congr' (Eventually.of_forall fun n ↦ ?_)
    have := hP n; dsimp only
    rw [tvDist_comm, show Q = Measure.dirac false from rfl, tvDist_dirac_left,
      Measure.real, show P n {false} = ENNReal.ofReal (1 - ε n) by simp [P],
      ENNReal.toReal_ofReal (sub_nonneg.2 (hε_lt n).le)]; ring
  refine ⟨P, Q, hP, inferInstance, htv, fun n ↦ klDiv_of_not_ac fun hac ↦ ?_⟩
  have ht : P n {true} = 0 := hac (by simp [Q])
  simp only [P, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton true), mem_singleton_iff,
    Bool.false_eq_true, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
    Pi.one_apply, mul_zero, mul_one, zero_add, ENNReal.ofReal_eq_zero] at ht
  linarith [hε_pos n]

private lemma isProb_count_withDensity {r : ℕ → ℝ} (hr_nn : ∀ k, 0 ≤ r k) (hr_sum : HasSum r 1) :
    IsProbabilityMeasure (Measure.count.withDensity (fun k ↦ ENNReal.ofReal (r k))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg hr_nn hr_sum.summable, hr_sum.tsum_eq, ENNReal.ofReal_one]⟩

private lemma tvDist_count_withDensity_le {p q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k)
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1) (hq_sum : HasSum q 1)
    {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ k, p k ≤ q k + if k = m then ε else 0) :
    tvDist (Measure.count.withDensity (fun k ↦ ENNReal.ofReal (p k)))
      (Measure.count.withDensity (fun k ↦ ENNReal.ofReal (q k))) ≤ 2 * ε := by
  have := isProb_count_withDensity hp_nn hp_sum
  have := isProb_count_withDensity (fun k ↦ (hq_pos k).le) hq_sum
  have hetv : etvDist (Measure.count.withDensity (fun k ↦ ENNReal.ofReal (p k)))
      (Measure.count.withDensity (fun k ↦ ENNReal.ofReal (q k))) ≤ 2 * ENNReal.ofReal ε := by
    refine (etvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
    rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_indicator hA, lintegral_count, lintegral_count]
    have hpt : ∀ k : ℕ, A.indicator (fun j ↦ ENNReal.ofReal (p j)) k ≤
        A.indicator (fun j ↦ ENNReal.ofReal (q j)) k +
          if k = m then ENNReal.ofReal ε else 0 := fun k ↦ by
      by_cases hk : k ∈ A
      · rw [indicator_of_mem hk, indicator_of_mem hk]
        refine (ENNReal.ofReal_le_ofReal (hdiff k)).trans (ENNReal.ofReal_add_le.trans ?_)
        split_ifs <;> simp
      · rw [indicator_of_notMem hk, indicator_of_notMem hk]; simp
    have hle := tsum_le_tsum hpt
    have hadd : ∑' k : ℕ, (A.indicator (fun j ↦ ENNReal.ofReal (q j)) k +
        if k = m then ENNReal.ofReal ε else 0) =
        (∑' k : ℕ, A.indicator (fun j ↦ ENNReal.ofReal (q j)) k) +
          ∑' k : ℕ, (if k = m then ENNReal.ofReal ε else 0) := tsum_add
    exact hle.trans_eq (by rw [hadd, tsum_ite_eq])
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hε] at hreal

private lemma klDiv_count_withDensity_pair {p q : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hq_pos : ∀ k, 0 < q k) (hp_sum : HasSum p 1) (hq_sum : HasSum q 1)
    {m : ℕ} (hm0 : m ≠ 0) (heq : ∀ k, k ≠ 0 → k ≠ m → p k = q k) :
    let P := Measure.count.withDensity (fun k ↦ ENNReal.ofReal (p k))
    let Q := Measure.count.withDensity (fun k ↦ ENNReal.ofReal (q k))
    P ≪ Q ∧ Q ≪ P ∧
    klDiv P Q = ENNReal.ofReal (q 0 * klFun (p 0 / q 0)) +
      ENNReal.ofReal (q m * klFun (p m / q m)) := by
  intro P Q
  have : IsProbabilityMeasure P := isProb_count_withDensity (fun k ↦ (hp_pos k).le) hp_sum
  have : IsProbabilityMeasure Q := isProb_count_withDensity (fun k ↦ (hq_pos k).le) hq_sum
  have h_ac : ∀ {a b : ℕ → ℝ}, (∀ k, 0 < a k) → (∀ k, 0 < b k) →
      Measure.count.withDensity (fun k ↦ ENNReal.ofReal (a k)) ≪
        Measure.count.withDensity (fun k ↦ ENNReal.ofReal (b k)) := fun {a b} _ hb ↦
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      have hsA : MeasurableSet s := MeasurableSet.of_discrete
      rw [withDensity_apply _ hsA, ← lintegral_indicator hsA, lintegral_count] at hs ⊢
      have h0 : ∀ k, s.indicator (fun j ↦ ENNReal.ofReal (b j)) k = 0 := tsum_eq_zero_iff.1 hs
      refine tsum_eq_zero_iff.2 fun k ↦ ?_
      by_cases hk : k ∈ s
      · exfalso; have hbk := h0 k; rw [indicator_of_mem hk] at hbk
        exact (ENNReal.ofReal_pos.2 (hb k)).ne' hbk
      · simp [indicator_of_notMem hk]
  have hPQ := h_ac hp_pos hq_pos
  refine ⟨hPQ, h_ac hq_pos hp_pos, ?_⟩
  have hwd : P = Q.withDensity (fun k ↦ ENNReal.ofReal (p k / q k)) := by
    dsimp [P, Q]; rw [← withDensity_mul₀ (by fun_prop) (by fun_prop)]
    congr 1; ext k; rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq_pos k).le,
      mul_div_cancel₀ _ (hq_pos k).ne']
  have hkl : klDiv P Q = ∫⁻ k, ENNReal.ofReal (q k * klFun (p k / q k)) ∂Measure.count := by
    have hae : (fun k ↦ ENNReal.ofReal (klFun (P.rnDeriv Q k).toReal)) =ᵐ[Q]
        fun k ↦ ENNReal.ofReal (klFun (p k / q k)) := by
      have hrn : P.rnDeriv Q =ᵐ[Q] fun k ↦ ENNReal.ofReal (p k / q k) :=
        hwd ▸ Measure.rnDeriv_withDensity₀ Q (by fun_prop)
      exact hrn.mono fun k hk ↦ by
        dsimp only; rw [hk, ENNReal.toReal_ofReal (div_pos (hp_pos k) (hq_pos k)).le]
    rw [klDiv_eq_lintegral_klFun_of_ac hPQ, lintegral_congr_ae hae,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun k ↦ by rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq_pos k).le]
  rw [hkl, lintegral_count]
  have hsingle : ∀ k : ℕ, k ∉ ({0, m} : Finset ℕ) →
      ENNReal.ofReal (q k * klFun (p k / q k)) = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [heq k hk.1 hk.2, div_self (hq_pos k).ne', klFun_one, mul_zero, ENNReal.ofReal_zero]
  rw [tsum_eq_sum (s := ({0, m} : Finset ℕ)) hsingle, Finset.sum_pair hm0.symm]

private lemma hasSum_geom_half : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) 1 := by
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
  simpa [pow_succ', show (2⁻¹ : ℝ) * (1 - 2⁻¹)⁻¹ = 1 by norm_num] using hs.mul_left (2⁻¹ : ℝ)

/-- **Failure of TV-controlled convergence at $\delta = 1$ even under mutual absolute continuity and
finite KL divergence**: there exist probability measures $P_n$ and $Q$ on $\mathbb{N}$ such that
$P_n \ll Q$, $Q \ll P_n$, $D_{\mathrm{KL}}(P_n \Vert Q) < \infty$ for all $n$,
$\lVert P_n - Q \rVert_{\mathrm{TV}} \to 0$, and $D_{\mathrm{KL}}(P_n \Vert Q) \to \infty$. -/
theorem exists_nat_tendsto_tvDist_klDiv_tendsto_atTop :
    ∃ (P : ℕ → Measure ℕ) (Q : Measure ℕ),
      (∀ n, IsProbabilityMeasure (P n)) ∧ IsProbabilityMeasure Q ∧
      (∀ n, P n ≪ Q ∧ Q ≪ P n) ∧ (∀ n, klDiv (P n) Q < ∞) ∧
      Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (klDiv (P n) Q).toReal) atTop atTop := by
  let q : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)
  let m : ℕ → ℕ := fun n ↦ 4 * (n + 3) ^ 2
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
  let p : ℕ → ℕ → ℝ := fun n k ↦
    if k = 0 then q 0 - ε n else if k = m n then q (m n) + ε n else q k
  let Q : Measure ℕ := Measure.count.withDensity (fun k ↦ ENNReal.ofReal (q k))
  let P : ℕ → Measure ℕ := fun n ↦ Measure.count.withDensity (fun k ↦ ENNReal.ofReal (p n k))
  have hq_pos : ∀ k, 0 < q k := fun k ↦ pow_pos (by norm_num) _
  have hm0 : ∀ n, m n ≠ 0 := fun n ↦ by dsimp [m]; positivity
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_lt : ∀ n, ε n < q 0 := fun n ↦ by
    dsimp [q, ε]; rw [pow_one, inv_lt_inv₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp_pos : ∀ n k, 0 < p n k := fun n k ↦ by
    dsimp [p]; split_ifs <;>
      [exact sub_pos.2 (hε_lt n); exact add_pos (hq_pos _) (hε_pos n); exact hq_pos k]
  have hp_sum : ∀ n, HasSum (p n) 1 := fun n ↦ by
    have hpert : p n = fun k ↦ q k +
        ((if k = m n then ε n else 0) - (if k = 0 then ε n else 0)) := by
      ext k; dsimp only [p]
      by_cases h0 : k = 0
      · subst h0; simp [(hm0 n).symm]; ring
      · by_cases hm : k = m n
        · subst hm; simp [h0]
        · simp [h0, hm]
    rw [hpert]
    have hs := hasSum_geom_half.add ((hasSum_ite_eq (m n) (ε n)).sub (hasSum_ite_eq 0 (ε n)))
    simpa [q] using hs
  have htv_le : ∀ n, tvDist (P n) Q ≤ 2 * ε n := fun n ↦
    tvDist_count_withDensity_le (m := m n) hq_pos (fun k ↦ (hp_pos n k).le) (hp_sum n)
      hasSum_geom_half (hε_pos n).le fun k ↦ by
        dsimp only [p]
        by_cases h0 : k = 0
        · subst h0; simp [(hm0 n).symm]; linarith [hε_pos n]
        · by_cases hm : k = m n
          · subst hm; simp [h0]
          · simp [h0, hm]
  have hkl_all : ∀ n, P n ≪ Q ∧ Q ≪ P n ∧
      klDiv (P n) Q = ENNReal.ofReal (q 0 * klFun (p n 0 / q 0)) +
        ENNReal.ofReal (q (m n) * klFun (p n (m n) / q (m n))) := fun n ↦
    klDiv_count_withDensity_pair (hp_pos n) hq_pos (hp_sum n) hasSum_geom_half (hm0 n)
      fun k hk0 hkm ↦ by simp [p, hk0, hkm]
  have htv_lim : Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) := by
    have hε_lim : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_lim
      (fun _ ↦ tvDist_nonneg) htv_le
  have hlog2 : 1 / 2 < Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2 ^ 2)
    rw [Real.log_exp, Real.log_pow, Nat.cast_two] at h; linarith
  have hkl_lim : Tendsto (fun n ↦ (klDiv (P n) Q).toReal) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    rw [(hkl_all n).2.2, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (hq_pos 0).le (klFun_nonneg (div_pos (hp_pos n 0)
        (hq_pos 0)).le)),
      ENNReal.toReal_ofReal (mul_nonneg (hq_pos _).le (klFun_nonneg (div_pos (hp_pos n _)
        (hq_pos _)).le))]
    have h0_nn : 0 ≤ q 0 * klFun (p n 0 / q 0) :=
      mul_nonneg (hq_pos 0).le (klFun_nonneg (div_pos (hp_pos n 0) (hq_pos 0)).le)
    have hm_val : q (m n) * klFun (p n (m n) / q (m n)) =
        p n (m n) * Real.log (p n (m n) / q (m n)) + q (m n) - p n (m n) := by
      rw [klFun_apply]; field_simp [(hq_pos (m n)).ne']
    have hm_pos : p n (m n) = q (m n) + ε n := by simp [p, hm0 n]
    have hratio : Real.exp ((m n + 1 : ℝ) * (1 / 2)) / ((n : ℝ) + 3) ≤ p n (m n) / q (m n) := by
      rw [hm_pos]
      have h2pow : Real.exp ((m n + 1 : ℝ) * (1 / 2)) ≤ (2 : ℝ) ^ (m n + 1) := by
        have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog2.le
          (by positivity : 0 ≤ (m n + 1 : ℝ)))
        refine h.trans_eq ?_
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          show (m n : ℝ) + 1 = ((m n + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
      calc Real.exp ((m n + 1 : ℝ) * (1 / 2)) / ((n : ℝ) + 3)
          ≤ (2 : ℝ) ^ (m n + 1) * ε n := by rw [div_eq_mul_inv]; gcongr
        _ = ε n / q (m n) := by
            rw [show q (m n) = (2 : ℝ)⁻¹ ^ (m n + 1) from rfl, inv_pow, div_inv_eq_mul, mul_comm]
        _ ≤ (q (m n) + ε n) / q (m n) :=
            div_le_div_of_nonneg_right (by linarith [hq_pos (m n)]) (hq_pos _).le
    have hlog_ge : (m n + 1 : ℝ) * (1 / 2) - Real.log ((n : ℝ) + 3) ≤
        Real.log (p n (m n) / q (m n)) := by
      have h := Real.log_le_log (by positivity) hratio
      rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
    have hlog_n : Real.log ((n : ℝ) + 3) ≤ (n : ℝ) + 3 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
    have hlog_ge2 : 2 * ((n : ℝ) + 3) ^ 2 - ((n : ℝ) + 3) ≤ Real.log (p n (m n) / q (m n)) := by
      have hm_cast : (m n : ℝ) = 4 * ((n : ℝ) + 3) ^ 2 := by simp [m]
      linarith
    have hterm_ge : ε n * (2 * ((n : ℝ) + 3) ^ 2 - ((n : ℝ) + 3)) ≤
        p n (m n) * Real.log (p n (m n) / q (m n)) := by
      have hlog_nn : 0 ≤ 2 * ((n : ℝ) + 3) ^ 2 - ((n : ℝ) + 3) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (mul_le_mul_of_nonneg_right (by linarith [hq_pos (m n)]) hlog_nn).trans
        (mul_le_mul_of_nonneg_left hlog_ge2 (hp_pos n (m n)).le)
    have hleft : ε n * (2 * ((n : ℝ) + 3) ^ 2 - ((n : ℝ) + 3)) = 2 * ((n : ℝ) + 3) - 1 := by
      dsimp [ε]; field_simp [(by positivity : (n : ℝ) + 3 ≠ 0)]
    have hdiff_ge : -(1 : ℝ) ≤ q (m n) - p n (m n) := by
      have hε1 : ε n ≤ 1 := (hε_lt n).le.trans (by norm_num [q])
      linarith
    linarith
  exact ⟨P, Q, fun n ↦ isProb_count_withDensity (fun k ↦ (hp_pos n k).le) (hp_sum n),
    isProb_count_withDensity (fun k ↦ (hq_pos k).le) hasSum_geom_half,
    fun n ↦ ⟨(hkl_all n).1, (hkl_all n).2.1⟩,
    fun n ↦ (hkl_all n).2.2 ▸ ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
    htv_lim, hkl_lim⟩

/-- **Failure of TV-controlled convergence at $\delta = 0$ even under mutual absolute continuity and
finite reverse KL divergence**: there exist probability measures $P_n$ and $Q$ on $\mathbb{N}$ such
that $P_n \ll Q$, $Q \ll P_n$, $D_{\mathrm{KL}}(Q \Vert P_n) < \infty$ for all $n$,
$\lVert P_n - Q \rVert_{\mathrm{TV}} \to 0$, and $D_{\mathrm{KL}}(Q \Vert P_n) \to \infty$. -/
theorem exists_nat_tendsto_tvDist_klDiv_rev_tendsto_atTop :
    ∃ (P : ℕ → Measure ℕ) (Q : Measure ℕ),
      (∀ n, IsProbabilityMeasure (P n)) ∧ IsProbabilityMeasure Q ∧
      (∀ n, P n ≪ Q ∧ Q ≪ P n) ∧ (∀ n, klDiv Q (P n) < ∞) ∧
      Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (klDiv Q (P n)).toReal) atTop atTop := by
  let q : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)
  let δ : ℕ → ℝ := fun n ↦ q (n + 1) * (1 - Real.exp (-((n + 2 : ℝ) * 2 ^ (n + 2))))
  let p : ℕ → ℕ → ℝ := fun n k ↦
    if k = 0 then q 0 + δ n else if k = n + 1 then q (n + 1) - δ n else q k
  let Q : Measure ℕ := Measure.count.withDensity (fun k ↦ ENNReal.ofReal (q k))
  let P : ℕ → Measure ℕ := fun n ↦ Measure.count.withDensity (fun k ↦ ENNReal.ofReal (p n k))
  have hq_pos : ∀ k, 0 < q k := fun k ↦ pow_pos (by norm_num) _
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦
    mul_pos (hq_pos _) (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))))
  have hδ_lt : ∀ n, δ n < q (n + 1) := fun n ↦ by
    dsimp [δ]; nlinarith [hq_pos (n + 1), Real.exp_pos (-((n + 2 : ℝ) * 2 ^ (n + 2)))]
  have hp_pos : ∀ n k, 0 < p n k := fun n k ↦ by
    dsimp [p]; split_ifs <;>
      [exact add_pos (hq_pos 0) (hδ_pos n); exact sub_pos.2 (hδ_lt n); exact hq_pos k]
  have hp_sum : ∀ n, HasSum (p n) 1 := fun n ↦ by
    have hpert : p n = fun k ↦ q k +
        ((if k = 0 then δ n else 0) - (if k = n + 1 then δ n else 0)) := by
      ext k; dsimp only [p]
      by_cases h0 : k = 0
      · subst h0; simp
      · by_cases h1 : k = n + 1
        · subst h1; simp; ring
        · simp [h0, h1]
    rw [hpert]
    have h1 := hasSum_geom_half.add ((hasSum_ite_eq 0 (δ n)).sub (hasSum_ite_eq (n + 1) (δ n)))
    simpa [q] using h1
  have htv_le : ∀ n, tvDist (P n) Q ≤ 2 * δ n := fun n ↦
    tvDist_count_withDensity_le (m := 0) hq_pos (fun k ↦ (hp_pos n k).le) (hp_sum n)
      hasSum_geom_half (hδ_pos n).le fun k ↦ by
        dsimp only [p]
        by_cases h0 : k = 0
        · subst h0; simp
        · by_cases h1 : k = n + 1
          · subst h1; simp; linarith [hδ_pos n]
          · simp [h0, h1]
  have hkl_all : ∀ n, Q ≪ P n ∧ P n ≪ Q ∧
      klDiv Q (P n) = ENNReal.ofReal (p n 0 * klFun (q 0 / p n 0)) +
        ENNReal.ofReal (p n (n + 1) * klFun (q (n + 1) / p n (n + 1))) := fun n ↦
    klDiv_count_withDensity_pair hq_pos (hp_pos n) hasSum_geom_half (hp_sum n)
      (Nat.succ_ne_zero n) fun k hk0 hkm ↦ by simp [p, hk0, hkm]
  have htv_lim : Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) := by
    have hq_lim : Tendsto (fun n ↦ 2 * q (n + 1)) atTop (𝓝 0) := by
      have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)
      have h1 := (hgeo.const_mul ((2⁻¹ : ℝ) ^ 2)).const_mul 2
      have heq : (fun n ↦ 2 * ((2⁻¹ : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ n)) = fun n ↦ 2 * q (n + 1) := by
        ext n; dsimp [q]; rw [show n + 1 + 1 = n + 2 by ring, pow_add]; ring
      rw [← heq]; simpa using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_lim
      (fun _ ↦ tvDist_nonneg) fun n ↦ (htv_le n).trans
        (mul_le_mul_of_nonneg_left (hδ_lt n).le zero_le_two)
  have hkl_lim : Tendsto (fun n ↦ (klDiv Q (P n)).toReal) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    rw [(hkl_all n).2.2, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (hp_pos n 0).le (klFun_nonneg (div_pos (hq_pos 0)
        (hp_pos n 0)).le)),
      ENNReal.toReal_ofReal (mul_nonneg (hp_pos n _).le (klFun_nonneg (div_pos (hq_pos _)
        (hp_pos n _)).le))]
    have h0_nn : 0 ≤ p n 0 * klFun (q 0 / p n 0) :=
      mul_nonneg (hp_pos n 0).le (klFun_nonneg (div_pos (hq_pos 0) (hp_pos n 0)).le)
    have hm_val : p n (n + 1) * klFun (q (n + 1) / p n (n + 1)) =
        q (n + 1) * Real.log (q (n + 1) / p n (n + 1)) + p n (n + 1) - q (n + 1) := by
      rw [klFun_apply]; field_simp [(hp_pos n (n + 1)).ne']
    have hp_eq : p n (n + 1) = q (n + 1) * Real.exp (-((n + 2 : ℝ) * 2 ^ (n + 2))) := by
      simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, δ]; ring
    have hlog_eq : Real.log (q (n + 1) / p n (n + 1)) = (n + 2 : ℝ) * 2 ^ (n + 2) := by
      rw [hp_eq, div_mul_cancel_left₀ (hq_pos _).ne', ← Real.exp_neg, Real.log_exp, neg_neg]
    have hprod_eq : q (n + 1) * Real.log (q (n + 1) / p n (n + 1)) = (n : ℝ) + 2 := by
      rw [hlog_eq]; dsimp [q]; rw [inv_pow, show n + 1 + 1 = n + 2 by ring]
      field_simp [(by positivity : (2 : ℝ) ^ (n + 2) ≠ 0)]
    have hdiff_ge : -(1 : ℝ) ≤ p n (n + 1) - q (n + 1) := by
      have hq1 : q (n + 1) ≤ 1 := by dsimp [q]; exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith [(hp_pos n (n + 1)).le]
    linarith
  exact ⟨P, Q, fun n ↦ isProb_count_withDensity (fun k ↦ (hp_pos n k).le) (hp_sum n),
    isProb_count_withDensity (fun k ↦ (hq_pos k).le) hasSum_geom_half,
    fun n ↦ ⟨(hkl_all n).2.1, (hkl_all n).1⟩,
    fun n ↦ (hkl_all n).2.2 ▸ ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
    htv_lim, hkl_lim⟩

end BoundaryFailureWitnesses

/-! ### Mixture convexity of `deltaDiv` across kernels and finite sums -/

section DeltaMixtureConvexity

private lemma integrable_toReal_hellingerIntegral_kernel' {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (κ η : Kernel Ω X) [IsMarkovKernel κ]
    [IsMarkovKernel η] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Integrable (fun ω ↦ (hellingerIntegral δ (κ ω) (η ω)).toReal) ρ :=
  Integrable.of_mem_Icc 0 1
    (measurable_hellingerIntegral_kernel κ η hδ₀ hδ₁).ennreal_toReal.aemeasurable
    (ae_of_all _ fun _ ↦ ⟨ENNReal.toReal_nonneg,
      by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hellingerIntegral_le_one hδ₁)⟩)

private lemma toReal_lintegral_hellingerIntegral_kernel' {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (κ η : Kernel Ω X) [IsMarkovKernel κ]
    [IsMarkovKernel η] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (∫⁻ ω, hellingerIntegral δ (κ ω) (η ω) ∂ρ).toReal =
      ∫ ω, (hellingerIntegral δ (κ ω) (η ω)).toReal ∂ρ := by
  have hae : (fun ω ↦ hellingerIntegral δ (κ ω) (η ω)) =
      fun ω ↦ ENNReal.ofReal ((hellingerIntegral δ (κ ω) (η ω)).toReal) := by
    ext ω; rw [ENNReal.ofReal_toReal
      ((hellingerIntegral_le_one (μ := κ ω) (ν := η ω) hδ₁).trans_lt ENNReal.one_lt_top).ne]
  rw [hae, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_toReal_hellingerIntegral_kernel' ρ κ η hδ₀ hδ₁)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

/-- **Markov-kernel mixture convexity of `deltaDiv` ($\delta \in (0, 1)$)**:
$D^{(\delta)}(\kappa \circ \rho \Vert \eta \circ \rho) \le
\int D^{(\delta)}(\kappa(\omega) \Vert \eta(\omega)) \, d\rho(\omega)$. -/
theorem deltaDiv_comp_le_integral {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (κ η : Kernel Ω X) [IsMarkovKernel κ] [IsMarkovKernel η] {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    deltaDiv δ (κ ∘ₘ ρ) (η ∘ₘ ρ) ≤ ∫ ω, deltaDiv δ (κ ω) (η ω) ∂ρ := by
  have hint := integrable_toReal_hellingerIntegral_kernel' ρ κ η hδ.1.le hδ.2.le
  have hle := ENNReal.toReal_mono
    ((hellingerIntegral_le_one (μ := κ ∘ₘ ρ) (ν := η ∘ₘ ρ) hδ.2.le).trans_lt
      ENNReal.one_lt_top).ne
    (lintegral_hellingerIntegral_le_hellingerIntegral_comp ρ κ η hδ.1.le hδ.2.le)
  rw [toReal_lintegral_hellingerIntegral_kernel' ρ κ η hδ.1.le hδ.2.le] at hle
  have hcr : (fun ω ↦ deltaDiv δ (κ ω) (η ω)) =
      fun ω ↦ (1 - (hellingerIntegral δ (κ ω) (η ω)).toReal) / (δ * (1 - δ)) := by
    ext ω; exact deltaDiv_eq_one_sub_hellingerIntegral_div hδ _ _
  rw [hcr, integral_div, integral_sub (integrable_const 1) hint, integral_const, probReal_univ,
    smul_eq_mul, mul_one, deltaDiv_eq_one_sub_hellingerIntegral_div hδ]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hle 1) (mul_pos hδ.1 (sub_pos.2 hδ.2)).le

/-- **Posterior-mixture convexity of `deltaDiv` against a fixed law**:
$D^{(\delta)}(\kappa \circ \rho \Vert \nu) \le
\int D^{(\delta)}(\kappa(\omega) \Vert \nu) \, d\rho(\omega)$. -/
theorem deltaDiv_comp_const_le_integral {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Ω X] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (κ : Kernel Ω X) [IsMarkovKernel κ] (ν : Measure X) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    deltaDiv δ (κ ∘ₘ ρ) ν ≤ ∫ ω, deltaDiv δ (κ ω) ν ∂ρ := by
  simpa [Kernel.const_apply] using deltaDiv_comp_le_integral ρ κ (Kernel.const Ω ν) hδ

private lemma isProb_finset_sum_smul {X ι : Type*} [MeasurableSpace X] {s : Finset ι}
    {w : ι → ℝ} {P : ι → Measure X} (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • P i) := ⟨by
  classical
  have hsum : ∀ (t : Finset ι) (M : ι → Measure X),
      (∑ i ∈ t, M i) Set.univ = ∑ i ∈ t, M i Set.univ := fun t M ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, _root_.add_apply, ih]
  rw [hsum s _]
  have hterm : ∀ i ∈ s, (ENNReal.ofReal (w i) • P i) Set.univ = ENNReal.ofReal (w i) :=
    fun i hi ↦ by have := hP i hi; simp
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hw_nn, hw_sum, ENNReal.ofReal_one]⟩

/-- **Finite-sum mixture convexity of `deltaDiv` ($\delta \in (0, 1)$)**:
$D^{(\delta)}\bigl(\sum_{i \in s} w_i P_i \big\Vert \sum_{i \in s} w_i Q_i\bigr) \le
\sum_{i \in s} w_i D^{(\delta)}(P_i \Vert Q_i)$. -/
theorem deltaDiv_sum_le_sum {X ι : Type*} [MeasurableSpace X] (s : Finset ι) (w : ι → ℝ)
    (P Q : ι → Measure X) (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsProbabilityMeasure (P i)) (hQ : ∀ i ∈ s, IsProbabilityMeasure (Q i))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    deltaDiv δ (∑ i ∈ s, ENNReal.ofReal (w i) • P i) (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) ≤
      ∑ i ∈ s, w i * deltaDiv δ (P i) (Q i) := by
  have := isProb_finset_sum_smul hw_nn hw_sum hP
  have := isProb_finset_sum_smul hw_nn hw_sum hQ
  have hH_raw := sum_mul_hellingerIntegral_le_sum s w P Q hw_nn hw_sum hP hQ hδ.1.le hδ.2.le
  have htop : hellingerIntegral δ (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
      (∑ i ∈ s, ENNReal.ofReal (w i) • Q i) ≠ ∞ :=
    ((hellingerIntegral_le_one hδ.2.le).trans_lt ENNReal.one_lt_top).ne
  have hreal := ENNReal.toReal_mono htop hH_raw
  have hne : ∀ i ∈ s, ENNReal.ofReal (w i) * hellingerIntegral δ (P i) (Q i) ≠ ∞ :=
    fun i hi ↦ by
      have := hP i hi; have := hQ i hi
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((hellingerIntegral_le_one hδ.2.le).trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.toReal_sum hne] at hreal
  have hH : ∑ i ∈ s, w i * (hellingerIntegral δ (P i) (Q i)).toReal ≤
      (hellingerIntegral δ (∑ i ∈ s, ENNReal.ofReal (w i) • P i)
        (∑ i ∈ s, ENNReal.ofReal (w i) • Q i)).toReal := by
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) hreal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_nn i hi)]
  have hcr : ∑ i ∈ s, w i * deltaDiv δ (P i) (Q i) =
      (1 - ∑ i ∈ s, w i * (hellingerIntegral δ (P i) (Q i)).toReal) / (δ * (1 - δ)) := by
    have hterm : ∀ i ∈ s, w i * deltaDiv δ (P i) (Q i) =
        (w i - w i * (hellingerIntegral δ (P i) (Q i)).toReal) / (δ * (1 - δ)) := fun i hi ↦ by
      have := hP i hi; have := hQ i hi
      rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hw_sum]
  rw [hcr, deltaDiv_eq_one_sub_hellingerIntegral_div hδ]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hH 1) (mul_pos hδ.1 (sub_pos.2 hδ.2)).le

/-- **Finite-sum mixture convexity of `deltaDiv` against a fixed law**:
$D^{(\delta)}\bigl(\sum_{i \in s} w_i P_i \big\Vert \nu\bigr) \le
\sum_{i \in s} w_i D^{(\delta)}(P_i \Vert \nu)$. -/
theorem deltaDiv_sum_const_le_sum {X ι : Type*} [MeasurableSpace X] (s : Finset ι) (w : ι → ℝ)
    (P : ι → Measure X) (ν : Measure X) (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1) (hP : ∀ i ∈ s, IsProbabilityMeasure (P i))
    [IsProbabilityMeasure ν] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    deltaDiv δ (∑ i ∈ s, ENNReal.ofReal (w i) • P i) ν ≤ ∑ i ∈ s, w i * deltaDiv δ (P i) ν := by
  have hν_sum : ∑ i ∈ s, ENNReal.ofReal (w i) • ν = ν := by
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg hw_nn, hw_sum, ENNReal.ofReal_one,
      one_smul]
  simpa [hν_sum] using deltaDiv_sum_le_sum s w P (fun _ ↦ ν) hw_nn hw_sum hP
    (fun _ _ ↦ inferInstance) hδ

end DeltaMixtureConvexity

/-! ### Non-vacuity witness on `Bool` -/

section Witness

/-- Non-vacuity witness on `Bool`: distinct probability measures with strictly positive finite
`deltaDiv`, strictly positive squared Hellinger distance, and `tvDist < 2`. -/
theorem exists_bool_deltaDiv_pos_lt :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < hellingerSq μ ν ∧ hellingerSq μ ν < deltaDiv (1 / 3) μ ν ∧
      deltaDiv (1 / 3) μ ν < (tvDist μ ν / 2) / ((1 / 3 : ℝ) * (1 - 1 / 3)) := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hμt : μ {true} = 1 := by simp [μ]
  have hμf : μ {false} = 0 := by simp [μ]
  have hνt : ν {true} = 2⁻¹ := by simp [ν]
  have htv : tvDist μ ν = 1 := by
    rw [show μ = Measure.dirac true from rfl, tvDist_dirac_left, Measure.real, hνt]; norm_num
  have haff : hellingerAffinity μ ν = (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.toReal_ofReal (hellingerAffinity_nonneg μ ν),
      ← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
      hellingerIntegral_fintype μ (by norm_num) (by norm_num), Fintype.sum_bool,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hμt, hμf, hνt, ENNReal.one_rpow, one_mul,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul, add_zero]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by simp
    have hpow : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (1 / 2 : ℝ)) = ENNReal.ofReal 2⁻¹ ^ (1 / 2 : ℝ) :=
      (ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).symm
    rw [h2, ← hpow, ENNReal.toReal_ofReal (by positivity)]
  have hsq : hellingerSq μ ν = 2 * (1 - (2⁻¹ : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity, haff]
  have hdd : deltaDiv (1 / 3) μ ν = 9 / 2 * (1 - (2⁻¹ : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [deltaDiv_fintype μ ν ⟨by norm_num, by norm_num⟩, Fintype.sum_bool, hμt, hμf, hνt,
      ENNReal.toReal_one, ENNReal.toReal_zero, Real.one_rpow,
      Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), one_mul, zero_mul, add_zero,
      show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by simp, show (1 : ℝ) - 1 / 3 = 2 / 3 by ring]; ring
  have h2pow : (2⁻¹ : ℝ) ^ (2 / 3 : ℝ) < (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) < 2 / 3)
  have h2pow_gt : (1 / 2 : ℝ) < (2⁻¹ : ℝ) ^ (2 / 3 : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1) (by norm_num : (2 / 3 : ℝ) < 1)
  have haff_lt : (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨μ, ν, inferInstance, hν, ?_, ?_, ?_⟩ <;> [rw [hsq]; rw [hsq, hdd]; rw [hdd, htv]] <;>
    linarith

end Witness

end PaperLib.InformationTheory
