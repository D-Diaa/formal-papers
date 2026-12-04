module

public import PaperLib.Statistics.GaussianProcess.IsotropicCorrelation

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Compactly Supported Isotropic Correlation Families (Spherical and Askey)

This module develops two classical compactly supported isotropic correlation families on Euclidean
spaces $\mathbb{R}^d$:

1. **Spherical correlation family (`ProbabilityTheory.sphericalCorrelation`)**:
   $$\varphi(r) =
     \left(1 - \frac{3}{2}\frac{r}{a} + \frac{1}{2}\left(\frac{r}{a}\right)^3\right)_+,$$
   proved to belong to $\Phi_d$ for $d \le 3$ and $a > 0$ via the three-dimensional turning-bands
   representation of the polynomial autocorrelation
   $r \mapsto (1 - 3|r| + 2|r|^3)\mathbf{1}_{|r| \le 1}$.
2. **Askey (truncated power) correlation family (`ProbabilityTheory.askeyCorrelation`)**:
   $$\varphi(r) = \left(1 - \frac{r}{a}\right)_+^\tau,$$
   proved monotone in the shape exponent $\tau$ via Beta-scale mixtures
   (`ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_of_le`), valid in $\Phi_1$ for
   $a > 0$ and $\tau \ge 1$, and valid in $\Phi_d$ for $d \le 3$, $a > 0$, and $\tau \ge 2$ via
   the Beta-$(2, 1)$ scale-mixture decomposition of $(1 - r)_+^2$ in terms of the spherical
   correlation.

## Main declarations

* `ProbabilityTheory.sphericalCorrelation`,
  `ProbabilityTheory.isIsotropicCorrelation_sphericalCorrelation`: spherical correlation family in
  $\Phi_d$ ($d \le 3$, $a > 0$).
* `ProbabilityTheory.askeyCorrelation`,
  `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_of_le`,
  `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_one`,
  `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation`: Askey truncated-power correlation
  family in $\Phi_1$ ($\tau \ge 1$) and $\Phi_d$ ($d \le 3$, $\tau \ge 2$).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Helpers

private lemma posSemidef_congr_entry {X : Type*} {K L : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (h : ∀ x y, K x y = L x y) :
    Matrix.PosSemidef L := by
  have heq : K = L := funext fun x ↦ funext fun y ↦ h x y
  exact heq ▸ hK

private lemma posSemidef_mul_self {X : Type*} (f : X → ℝ) :
    Matrix.PosSemidef (fun x y ↦ f x * f y) := by
  refine ⟨by ext x y; exact mul_comm (f y) (f x), fun v ↦ ?_⟩
  have hsq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (f i * f j) * vj) =
      (v.sum fun i vi ↦ vi * f i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

private lemma posSemidef_integral {X Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Ω → X → X → ℝ} (hK : ∀ᵐ ω ∂μ, Matrix.PosSemidef (K ω))
    (hint : ∀ x y, Integrable (fun ω ↦ K ω x y) μ) :
    Matrix.PosSemidef (fun x y ↦ ∫ ω, K ω x y ∂μ) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    change (∫ ω, K ω y x ∂μ) = ∫ ω, K ω x y ∂μ
    refine integral_congr_ae ?_
    filter_upwards [hK] with ω hω
    exact congrFun (congrFun hω.1 x) y
  · have hsum_eq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (∫ ω, K ω i j ∂μ) * vj) =
        ∫ ω, v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * K ω i j * vj ∂μ := by
      simp only [Finsupp.sum, star_trivial]
      have hint_term (i j : X) : Integrable (fun ω ↦ v i * K ω i j * v j) μ := by
        have h1 : Integrable (fun ω ↦ v i * (K ω i j * v j)) μ :=
          ((hint i j).mul_const (v j)).const_mul (v i)
        exact h1.congr (Eventually.of_forall fun ω ↦ by ring)
      have h_inner (i : X) :
          (∑ j ∈ v.support, v i * (∫ ω, K ω i j ∂μ) * v j) =
            ∫ ω, ∑ j ∈ v.support, v i * K ω i j * v j ∂μ := by
        rw [integral_finsetSum v.support fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpull : (∫ ω, v i * K ω i j * v j ∂μ) = v i * (∫ ω, K ω i j ∂μ) * v j := by
          have : (fun ω ↦ v i * K ω i j * v j) = fun ω ↦ (v i * v j) * K ω i j := by
            ext ω; ring
          rw [this, integral_const_mul]; ring
        exact hpull.symm
      simp_rw [h_inner]
      rw [integral_finsetSum v.support fun i _ ↦
        integrable_finsetSum v.support fun j _ ↦ hint_term i j]
    rw [hsum_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hK] with ω hω
    exact hω.2 v

private noncomputable def sphPre (r : ℝ) : ℝ :=
  if |r| ≤ 1 then 1 - 3 * |r| + 2 * |r| ^ 3 else 0

private noncomputable def sphBasis (u : ℝ) : ℝ :=
  if |u| ≤ 1 / 2 then 2 * Real.sqrt 3 * u else 0

private lemma integral_sphBasis_mul_nonneg {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ u : ℝ, sphBasis (u - r) * sphBasis u = sphPre r := by
  have hIcc : (∫ u : ℝ in Set.Icc (r - 1 / 2 : ℝ) (r + 1 / 2), sphBasis (u - r) * sphBasis u) =
      ∫ u : ℝ, sphBasis (u - r) * sphBasis u := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    rw [Set.mem_Icc, not_and_or, not_le] at hu
    simp only [sphBasis, mul_eq_zero, ite_eq_right_iff]
    exact Or.inl (fun h1 : |u - r| ≤ 1 / 2 ↦ False.elim (by
      obtain ⟨hb1_lo, hb1_hi⟩ := abs_le.mp h1
      rcases hu with h | h <;> linarith))
  rw [← hIcc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont_lin : Continuous (fun u : ℝ ↦ (2 * Real.sqrt 3 * (u - r)) * (2 * Real.sqrt 3 * u)) :=
    by fun_prop
  by_cases hr1 : r ≤ 1
  · have hsplit :
        (∫ u : ℝ in (r - 1 / 2 : ℝ)..(r + 1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) =
        (∫ u : ℝ in (r - 1 / 2 : ℝ)..(1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) +
          (∫ u : ℝ in (1 / 2 : ℝ)..(r + 1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · refine IntervalIntegrable.congr_ae
          (hcont_lin.intervalIntegrable (r - 1 / 2) (1 / 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have h1 : |u - r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h2 : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simp only [sphBasis, h1, h2, ↓reduceIte]
      · refine IntervalIntegrable.congr_ae
          (intervalIntegrable_const (c := (0 : ℝ))) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        symm
        simp only [sphBasis, mul_eq_zero, ite_eq_right_iff]
        exact Or.inr (fun h1 : |u| ≤ 1 / 2 ↦ False.elim (by
          have hb1 := abs_le.mp h1
          norm_num at hb1 hu
          linarith [hb1.2, hu.1]))
    have hzero_right :
        (∫ u : ℝ in (1 / 2 : ℝ)..(r + 1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) = 0 := by
      have hcongr :
          (∫ u : ℝ in (1 / 2 : ℝ)..(r + 1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) =
          ∫ _ : ℝ in (1 / 2 : ℝ)..(r + 1 / 2 : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        simp only [sphBasis, mul_eq_zero, ite_eq_right_iff]
        exact Or.inr (fun h1 : |u| ≤ 1 / 2 ↦ False.elim (by
          obtain ⟨_, hb1_hi⟩ := abs_le.mp h1
          linarith [hb1_hi, hu.1]))
      rw [hcongr, intervalIntegral.integral_zero]
    have hleft_congr :
        (∫ u : ℝ in (r - 1 / 2 : ℝ)..(1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) =
        ∫ u : ℝ in (r - 1 / 2 : ℝ)..(1 / 2 : ℝ),
          12 * (u ^ 2 - r * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have h1 : |u - r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [sphBasis, h1, h2, ↓reduceIte]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt zero_le_three
      linear_combination (4 * (u - r) * u) * hsq3
    have hderiv : ∀ u ∈ Set.uIcc (r - 1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ 12 * (x ^ 3 / 3 - r * x ^ 2 / 2))
          (12 * (u ^ 2 - r * u)) u := by
      intro u _
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      refine (((h3.div_const 3).sub ((h2.const_mul r).div_const 2)).const_mul 12).congr_deriv ?_
      ring
    rw [hsplit, hzero_right, add_zero, hleft_congr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ ↦ 12 * (x ^ 2 - r * x)).intervalIntegrable _ _)]
    have habs : |r| = r := abs_of_nonneg hr0
    simp only [sphPre, habs, hr1, ↓reduceIte]
    ring
  · push Not at hr1
    have hcongr :
        (∫ u : ℝ in (r - 1 / 2 : ℝ)..(r + 1 / 2 : ℝ), sphBasis (u - r) * sphBasis u) =
        ∫ _ : ℝ in (r - 1 / 2 : ℝ)..(r + 1 / 2 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hnot : ¬ |u| ≤ 1 / 2 := fun h1 ↦ by linarith [(abs_le.mp h1).2, hu.1]
      simp only [sphBasis, hnot, ↓reduceIte, mul_zero]
    have habs : |r| = r := abs_of_nonneg hr0
    rw [hcongr, intervalIntegral.integral_zero]
    simp [sphPre, habs, not_le.mpr hr1]

private lemma isIsotropicCorrelation_one_sphPre :
    ProbabilityTheory.IsIsotropicCorrelation 1 sphPre := by
  have hcont : Continuous sphPre := by
    unfold sphPre
    refine continuous_if_le continuous_abs continuous_const
      (by fun_prop : Continuous fun r : ℝ ↦ 1 - 3 * |r| + 2 * |r| ^ 3).continuousOn
      continuousOn_const fun r hr ↦ ?_
    rw [hr]; norm_num
  refine ⟨hcont.continuousOn, by simp [sphPre], ?_⟩
  have hpsd_real : Matrix.PosSemidef (fun s t : ℝ ↦ sphPre (s - t)) := by
    have hK_psd : ∀ u : ℝ, Matrix.PosSemidef (fun s t : ℝ ↦ sphBasis (u - s) * sphBasis (u - t)) :=
      fun u ↦ posSemidef_mul_self fun s : ℝ ↦ sphBasis (u - s)
    have hK_int : ∀ s t : ℝ, Integrable (fun u : ℝ ↦ sphBasis (u - s) * sphBasis (u - t)) := by
      intro s t
      have hmeas : Measurable sphBasis :=
        Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
          (by fun_prop) measurable_const
      have heq_ind : (fun u : ℝ ↦ sphBasis (u - s) * sphBasis (u - t)) =
          (Set.Icc (s - 1 / 2) (s + 1 / 2)).indicator
            (fun u : ℝ ↦ sphBasis (u - s) * sphBasis (u - t)) := by
        ext u
        rw [Set.indicator_apply]
        split_ifs with hu
        · rfl
        · rw [Set.mem_Icc, not_and_or, not_le] at hu
          simp only [sphBasis, mul_eq_zero, ite_eq_right_iff]
          exact Or.inl (fun h1 : |u - s| ≤ 1 / 2 ↦ False.elim (by
            have hb1 := abs_le.mp h1
            have hhalf : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 := by norm_num
            rcases hu with h | h <;> linarith [hb1.1, hb1.2, hhalf]))
      rw [heq_ind, integrable_indicator_iff measurableSet_Icc]
      refine (integrableOn_const (C := (12 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        ((hmeas.comp (measurable_id.sub measurable_const)).mul
          (hmeas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      have hbd (x : ℝ) : |sphBasis x| ≤ 2 * Real.sqrt 3 * (1 / 2) := by
        unfold sphBasis
        split_ifs with hx
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hx (by positivity)
        · simp
      rw [Real.norm_eq_abs]
      calc |sphBasis (u - s) * sphBasis (u - t)|
          = |sphBasis (u - s)| * |sphBasis (u - t)| := abs_mul _ _
        _ ≤ (2 * Real.sqrt 3 * (1 / 2)) * (2 * Real.sqrt 3 * (1 / 2)) :=
          mul_le_mul (hbd (u - s)) (hbd (u - t)) (abs_nonneg _) (by positivity)
        _ ≤ 12 := by
          have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt zero_le_three
          nlinarith
    refine posSemidef_congr_entry (posSemidef_integral (Eventually.of_forall hK_psd) hK_int)
      fun s t ↦ ?_
    wlog hst : t ≤ s generalizing s t
    · push Not at hst
      have hsym_lhs : (∫ u : ℝ, sphBasis (u - s) * sphBasis (u - t)) =
          ∫ u : ℝ, sphBasis (u - t) * sphBasis (u - s) :=
        integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)
      have hsym_rhs : sphPre (s - t) = sphPre (t - s) := by
        simp [sphPre, abs_sub_comm]
      rw [hsym_lhs, hsym_rhs]
      exact this t s hst.le
    have hshift : (∫ u : ℝ, sphBasis (u - s) * sphBasis (u - t)) =
        ∫ v : ℝ, sphBasis (v - (s - t)) * sphBasis v := by
      have heq : (fun u : ℝ ↦ sphBasis (u - s) * sphBasis (u - t)) =
          fun u : ℝ ↦ sphBasis ((u - t) - (s - t)) * sphBasis (u - t) := by
        ext u; ring_nf
      rw [heq]
      exact MeasureTheory.integral_sub_right_eq_self
        (fun v : ℝ ↦ sphBasis (v - (s - t)) * sphBasis v) t
    rw [hshift, integral_sphBasis_mul_nonneg (sub_nonneg.mpr hst)]
  exact posSemidef_congr_entry (hpsd_real.submatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0))
    fun x y ↦ by
      have hnorm : ‖x - y‖ = |x.ofLp 0 - y.ofLp 0| := by
        have hsq : ‖x - y‖ ^ 2 = |x.ofLp 0 - y.ofLp 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (x - y), abs_nonneg (x.ofLp 0 - y.ofLp 0)]
      change sphPre (x.ofLp 0 - y.ofLp 0) = sphPre ‖x - y‖
      rw [hnorm]
      simp [sphPre]

private noncomputable def tentIndicator (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ 1 then 1 else 0

private lemma integral_tentIndicator_mul_nonneg {r : ℝ} (hr0 : 0 ≤ r) :
    ∫ u : ℝ, tentIndicator (u - r) * tentIndicator u = max (1 - r) 0 := by
  have hIcc :
      (∫ u : ℝ in Set.Icc (0 : ℝ) 1, tentIndicator (u - r) * tentIndicator u) =
      ∫ u : ℝ, tentIndicator (u - r) * tentIndicator u := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    rw [Set.mem_Icc, not_and_or, not_le] at hu
    simp only [tentIndicator, mul_eq_zero, ite_eq_right_iff]
    exact Or.inr (fun h : 0 ≤ u ∧ u ≤ 1 ↦ False.elim (by
      obtain ⟨h0, h1⟩ := h
      rcases hu with h' | h' <;> linarith))
  rw [← hIcc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hae_ne : ∀ᵐ u ∂volume, u ≠ r := ae_iff.mpr (by simp)
  by_cases hr1 : r ≤ 1
  · have hsplit :
        (∫ u : ℝ in (0 : ℝ)..1, tentIndicator (u - r) * tentIndicator u) =
        (∫ u : ℝ in (0 : ℝ)..r, tentIndicator (u - r) * tentIndicator u) +
          (∫ u : ℝ in r..1, tentIndicator (u - r) * tentIndicator u) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · refine IntervalIntegrable.congr_ae
          (intervalIntegrable_const (c := (0 : ℝ))) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_ne] with u hu hne
        rw [Set.uIoc_of_le hr0] at hu
        symm
        simp only [tentIndicator, mul_eq_zero, ite_eq_right_iff]
        exact Or.inl (fun h : 0 ≤ u - r ∧ u - r ≤ 1 ↦ False.elim (by
          linarith [h.1, lt_of_le_of_ne hu.2 hne]))
      · refine IntervalIntegrable.congr_ae
          (intervalIntegrable_const (c := (1 : ℝ))) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [Set.uIoc_of_le hr1] at hu
        have h1 : 0 ≤ u - r ∧ u - r ≤ 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h2 : 0 ≤ u ∧ u ≤ 1 := ⟨by linarith [hu.1], hu.2⟩
        simp [tentIndicator, h1, h2]
    have hleft : (∫ u : ℝ in (0 : ℝ)..r, tentIndicator (u - r) * tentIndicator u) = 0 := by
      have hcongr :
          (∫ u : ℝ in (0 : ℝ)..r, tentIndicator (u - r) * tentIndicator u) =
          ∫ _ : ℝ in (0 : ℝ)..r, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_ne] with u hne hu
        rw [Set.uIoc_of_le hr0] at hu
        simp only [tentIndicator, mul_eq_zero, ite_eq_right_iff]
        exact Or.inl (fun h : 0 ≤ u - r ∧ u - r ≤ 1 ↦ False.elim (by
          linarith [h.1, lt_of_le_of_ne hu.2 hne]))
      rw [hcongr, intervalIntegral.integral_zero]
    have hright : (∫ u : ℝ in r..1, tentIndicator (u - r) * tentIndicator u) = 1 - r := by
      have hcongr :
          (∫ u : ℝ in r..1, tentIndicator (u - r) * tentIndicator u) =
          ∫ _ : ℝ in r..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u hu
        rw [Set.uIoc_of_le hr1] at hu
        have h1 : 0 ≤ u - r ∧ u - r ≤ 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h2 : 0 ≤ u ∧ u ≤ 1 := ⟨by linarith [hu.1], hu.2⟩
        simp [tentIndicator, h1, h2]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hsplit, hleft, hright, zero_add, max_eq_left (sub_nonneg.mpr hr1)]
  · push Not at hr1
    have hcongr :
        (∫ u : ℝ in (0 : ℝ)..1, tentIndicator (u - r) * tentIndicator u) =
        ∫ _ : ℝ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [tentIndicator, mul_eq_zero, ite_eq_right_iff]
      exact Or.inl (fun h : 0 ≤ u - r ∧ u - r ≤ 1 ↦ False.elim (by linarith [h.1, hu.2]))
    rw [hcongr, intervalIntegral.integral_zero, max_eq_right (sub_nonpos.mpr hr1.le)]

end Helpers

namespace ProbabilityTheory

/-! ### 1. Spherical correlation family -/

/-- Spherical radial correlation function
$\varphi(r) = (1 - \frac{3}{2}(r / a) + \frac{1}{2}(r / a)^3)_+$ for $r \ge 0$, supported on
$[0, a]$ and vanishing for $r > a$. -/
@[expose]
noncomputable def sphericalCorrelation (a r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ a then 1 - 3 * (r / a) / 2 + (r / a) ^ 3 / 2 else 0

/-- Definitional unfolding of `ProbabilityTheory.sphericalCorrelation`. -/
theorem sphericalCorrelation_def (a r : ℝ) :
    sphericalCorrelation a r =
      if 0 ≤ r ∧ r ≤ a then 1 - 3 * (r / a) / 2 + (r / a) ^ 3 / 2 else 0 := rfl

/-- Evaluation of `ProbabilityTheory.sphericalCorrelation` on $[0, a]$. -/
@[simp, grind =]
theorem sphericalCorrelation_of_mem_Icc {a r : ℝ} (hr : r ∈ Set.Icc 0 a) :
    sphericalCorrelation a r = 1 - 3 * (r / a) / 2 + (r / a) ^ 3 / 2 := by
  simp [sphericalCorrelation_def, hr.1, hr.2]

/-- Evaluation of `ProbabilityTheory.sphericalCorrelation` beyond the range $a$. -/
theorem sphericalCorrelation_of_gt {a r : ℝ} (hr : a < r) :
    sphericalCorrelation a r = 0 := by
  simp [sphericalCorrelation_def, not_le.mpr hr]

/-- At $r = 0$, the spherical correlation with $a \ge 0$ equals $1$. -/
theorem sphericalCorrelation_zero {a : ℝ} (ha : 0 ≤ a) :
    sphericalCorrelation a 0 = 1 := by
  simp [ha]

/-- For $a > 0$, the spherical correlation is nonnegative everywhere. -/
theorem sphericalCorrelation_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 ≤ sphericalCorrelation a r := by
  unfold sphericalCorrelation
  split_ifs with hr
  · have hq : 0 ≤ r / a := div_nonneg hr.1 ha.le
    have hq1 : r / a ≤ 1 := (div_le_one ha).mpr hr.2
    have hfac : 1 - 3 * (r / a) / 2 + (r / a) ^ 3 / 2 =
        (1 - r / a) ^ 2 * (1 + (r / a) / 2) := by ring
    rw [hfac]
    positivity
  · exact le_rfl

/-- For $a > 0$, the spherical correlation is bounded above by $1$. -/
theorem sphericalCorrelation_le_one {a : ℝ} (ha : 0 < a) (r : ℝ) :
    sphericalCorrelation a r ≤ 1 := by
  unfold sphericalCorrelation
  split_ifs with hr
  · have hq : 0 ≤ r / a := div_nonneg hr.1 ha.le
    have hq1 : r / a ≤ 1 := (div_le_one ha).mpr hr.2
    have hcube : (r / a) ^ 3 ≤ r / a := by nlinarith [sq_nonneg (r / a)]
    linarith
  · exact zero_le_one

/-- Continuity of `ProbabilityTheory.sphericalCorrelation` on $[0, \infty)$ for $a > 0$. -/
theorem continuousOn_sphericalCorrelation {a : ℝ} (ha : 0 < a) :
    ContinuousOn (sphericalCorrelation a) (Set.Ici 0) := by
  have hpiece : ContinuousOn
      (fun r : ℝ ↦ if r ≤ a then 1 - 3 * (r / a) / 2 + (r / a) ^ 3 / 2 else 0) (Set.Ici 0) := by
    refine (continuous_if_le continuous_id continuous_const
      (by fun_prop : Continuous fun r : ℝ ↦ 1 - 3 * (r / a) / 2 + (r / a) ^ 3 / 2).continuousOn
      continuousOn_const fun r hr ↦ ?_).continuousOn
    dsimp at hr
    rw [hr, div_self ha.ne']
    ring
  refine hpiece.congr fun r (hr : 0 ≤ r) ↦ ?_
  simp [sphericalCorrelation_def, hr]

/-- **Spherical correlation in $\Phi_d$ ($d \le 3$)**: for $d \le 3$ and $a > 0$,
`sphericalCorrelation a` belongs to $\Phi_d$. -/
theorem isIsotropicCorrelation_sphericalCorrelation {d : ℕ} (hd : d ≤ 3)
    {a : ℝ} (ha : 0 < a) :
    IsIsotropicCorrelation d (sphericalCorrelation a) := by
  have hunit3 : IsIsotropicCorrelation 3 (sphericalCorrelation 1) := by
    have htb := isIsotropicCorrelation_one_sphPre.turningBandsThree
    refine ⟨continuousOn_sphericalCorrelation zero_lt_one,
      sphericalCorrelation_zero zero_le_one, ?_⟩
    refine posSemidef_congr_entry htb.posSemidef fun x y ↦ ?_
    set r : ℝ := ‖x - y‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hcont_sph : Continuous (fun t : ℝ ↦ sphPre (r * t)) :=
      (isIsotropicCorrelation_one_sphPre.continuousOn.comp_continuous
        (continuous_abs.comp (continuous_const.mul continuous_id))
        fun t ↦ abs_nonneg (r * t)).congr fun t ↦ by
          simp only [Function.comp_apply, Pi.mul_apply, id_eq, sphPre, abs_mul, abs_abs,
            abs_norm]
          rw [abs_of_nonneg hr0]
    by_cases hr1 : r ≤ 1
    · have hcongr : (∫ t : ℝ in (0 : ℝ)..1, sphPre (r * t)) =
          ∫ t : ℝ in (0 : ℝ)..1, (1 - 3 * r * t + 2 * r ^ 3 * t ^ 3) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hrt0 : 0 ≤ r * t := mul_nonneg hr0 ht.1
        have hrt1 : r * t ≤ 1 := by
          calc r * t ≤ r * 1 := mul_le_mul_of_nonneg_left ht.2 hr0
            _ = r := mul_one r
            _ ≤ 1 := hr1
        simp only [sphPre, abs_of_nonneg hrt0, hrt1, ↓reduceIte]
        ring
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s - 3 * r * s ^ 2 / 2 + 2 * r ^ 3 * s ^ 4 / 4)
            (1 - 3 * r * t + 2 * r ^ 3 * t ^ 3) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
        refine ((h1.sub ((h2.const_mul (3 * r)).div_const 2)).add
          ((h4.const_mul (2 * r ^ 3)).div_const 4)).congr_deriv ?_
        ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun s : ℝ ↦ 1 - 3 * r * s + 2 * r ^ 3 * s ^ 3).intervalIntegrable
          _ _),
        sphericalCorrelation_of_mem_Icc ⟨hr0, hr1⟩]
      ring
    · push Not at hr1
      have hr_pos : 0 < r := by linarith
      have hsplit : (∫ t : ℝ in (0 : ℝ)..1, sphPre (r * t)) =
          (∫ t : ℝ in (0 : ℝ)..(1 / r), sphPre (r * t)) +
            (∫ t : ℝ in (1 / r)..1, sphPre (r * t)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_sph.intervalIntegrable 0 (1 / r))
          (hcont_sph.intervalIntegrable (1 / r) 1)).symm
      have hleft : (∫ t : ℝ in (0 : ℝ)..(1 / r), sphPre (r * t)) =
          ∫ t : ℝ in (0 : ℝ)..(1 / r), (1 - 3 * r * t + 2 * r ^ 3 * t ^ 3) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (one_div_nonneg.mpr hr0)] at ht
        have hrt0 : 0 ≤ r * t := mul_nonneg hr0 ht.1
        have hrt1 : r * t ≤ 1 := by
          calc r * t ≤ r * (1 / r) := mul_le_mul_of_nonneg_left ht.2 hr0
            _ = 1 := mul_one_div_cancel hr_pos.ne'
        simp only [sphPre, abs_of_nonneg hrt0, hrt1, ↓reduceIte]
        ring
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / r),
          HasDerivAt (fun s : ℝ ↦ s - 3 * r * s ^ 2 / 2 + 2 * r ^ 3 * s ^ 4 / 4)
            (1 - 3 * r * t + 2 * r ^ 3 * t ^ 3) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
        refine ((h1.sub ((h2.const_mul (3 * r)).div_const 2)).add
          ((h4.const_mul (2 * r ^ 3)).div_const 4)).congr_deriv ?_
        ring
      have hleft_val : (∫ t : ℝ in (0 : ℝ)..(1 / r), (1 - 3 * r * t + 2 * r ^ 3 * t ^ 3)) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun s : ℝ ↦
            1 - 3 * r * s + 2 * r ^ 3 * s ^ 3).intervalIntegrable _ _)]
        field_simp [hr_pos.ne']
        ring
      have hright : (∫ t : ℝ in (1 / r)..1, sphPre (r * t)) = 0 := by
        have hcongr : (∫ t : ℝ in (1 / r)..1, sphPre (r * t)) =
            ∫ _ : ℝ in (1 / r)..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t
          intro hu
          have h1r_le : 1 / r ≤ 1 := by
            rw [div_le_one hr_pos]; exact hr1.le
          rw [Set.uIoc_of_le h1r_le] at hu
          have hrt0 : 0 ≤ r * t := mul_nonneg hr0 ((one_div_nonneg.mpr hr0).trans hu.1.le)
          have hrt_gt : 1 < r * t := by
            calc 1 = r * (1 / r) := (mul_one_div_cancel hr_pos.ne').symm
              _ < r * t := mul_lt_mul_of_pos_left hu.1 hr_pos
          simp [sphPre, abs_of_nonneg hrt0, not_le.mpr hrt_gt]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hsplit, hleft, hleft_val, hright, add_zero, sphericalCorrelation_of_gt hr1]
  have heq : sphericalCorrelation a = fun r ↦ sphericalCorrelation 1 (r / a) := by
    ext r
    simp only [sphericalCorrelation_def, div_one]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; exact h2 ⟨div_nonneg h1.1 ha.le, (div_le_one ha).mpr h1.2⟩
    · exfalso; exact h1 ⟨(div_nonneg_iff.mp h3.1).resolve_right
        (fun ⟨_, ha'⟩ ↦ not_lt.mpr ha' ha) |>.1, (div_le_one ha).mp h3.2⟩
    · rfl
  rw [heq]
  exact (hunit3.comp_div_const ha).mono_dim hd

/-! ### 2. Askey (truncated power) correlation family -/

/-- Askey (truncated power) radial correlation function
$\varphi(r) = (1 - \max(r, 0) / a)_+^\tau$, equal to $(1 - r / a)^\tau$ on $[0, a]$ and $0$ for
$r \ge a$. -/
@[expose]
noncomputable def askeyCorrelation (a τ r : ℝ) : ℝ :=
  (max (1 - max r 0 / a) 0) ^ τ

/-- Definitional unfolding of `ProbabilityTheory.askeyCorrelation`. -/
theorem askeyCorrelation_def (a τ r : ℝ) :
    askeyCorrelation a τ r = (max (1 - max r 0 / a) 0) ^ τ := rfl

/-- Evaluation of `ProbabilityTheory.askeyCorrelation` on $[0, a]$. -/
@[simp, grind =]
theorem askeyCorrelation_of_mem_Icc {a : ℝ} (ha : 0 < a) (τ : ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 a) :
    askeyCorrelation a τ r = (1 - r / a) ^ τ := by
  have h1 : r / a ≤ 1 := (div_le_one ha).mpr hr.2
  simp [askeyCorrelation_def, max_eq_left hr.1, max_eq_left (sub_nonneg.mpr h1)]

/-- Evaluation of `ProbabilityTheory.askeyCorrelation` for $r \ge a > 0$ when $\tau > 0$. -/
theorem askeyCorrelation_of_gt {a : ℝ} (ha : 0 < a) {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : a ≤ r) :
    askeyCorrelation a τ r = 0 := by
  have hr0 : 0 ≤ r := ha.le.trans hr
  have h1 : 1 ≤ r / a := (one_le_div ha).mpr hr
  simp [askeyCorrelation_def, max_eq_left hr0, max_eq_right (sub_nonpos.mpr h1),
    Real.zero_rpow hτ.ne']

/-- At $r = 0$, the Askey correlation equals $1$. -/
theorem askeyCorrelation_zero (a τ : ℝ) : askeyCorrelation a τ 0 = 1 := by
  simp [askeyCorrelation_def]

/-- The Askey correlation is nonnegative everywhere. -/
theorem askeyCorrelation_nonneg (a τ r : ℝ) : 0 ≤ askeyCorrelation a τ r :=
  Real.rpow_nonneg (le_max_right _ 0) τ

/-- For $a > 0$ and $\tau \ge 0$, the Askey correlation is bounded above by $1$. -/
theorem askeyCorrelation_le_one {a : ℝ} (ha : 0 < a) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) :
    askeyCorrelation a τ r ≤ 1 := by
  rw [askeyCorrelation_def]
  have hbase : max (1 - max r 0 / a) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    have : 0 ≤ max r 0 / a := div_nonneg (le_max_right r 0) ha.le
    linarith
  exact Real.rpow_le_one (le_max_right _ 0) hbase hτ

/-- Continuity of `ProbabilityTheory.askeyCorrelation` on $\mathbb{R}$ for $\tau > 0$. -/
theorem continuous_askeyCorrelation (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (askeyCorrelation a τ) := by
  unfold askeyCorrelation
  refine ((continuous_const.sub ((continuous_id.max continuous_const).div_const a)).max
    continuous_const).rpow_const fun _ ↦ Or.inr hτ.le

/-- Continuity of `ProbabilityTheory.askeyCorrelation` on $[0, \infty)$ for $\tau > 0$. -/
theorem continuousOn_askeyCorrelation (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (askeyCorrelation a τ) (Set.Ici 0) :=
  (continuous_askeyCorrelation a hτ).continuousOn

/-- **Beta-scale mixture monotonicity of Askey correlations**: if `askeyCorrelation a τ₀ ∈ Φ_d`
($a > 0$, $\tau_0 > 0$) and $\tau_0 \le \tau$, then `askeyCorrelation a τ ∈ Φ_d`. -/
theorem isIsotropicCorrelation_askeyCorrelation_of_le {d : ℕ} {a τ₀ τ : ℝ}
    (ha : 0 < a) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (hbase : IsIsotropicCorrelation d (askeyCorrelation a τ₀)) :
    IsIsotropicCorrelation d (askeyCorrelation a τ) := by
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · exact hbase
  · have hδ : 0 < τ - τ₀ := sub_pos.mpr hlt
    have hτ_pos : 0 < τ := lt_trans hτ₀ hlt
    have hunit_base : IsIsotropicCorrelation d (askeyCorrelation 1 τ₀) := by
      have heq : askeyCorrelation 1 τ₀ = fun r ↦ askeyCorrelation a τ₀ (r / (1 / a)) := by
        ext r
        simp only [askeyCorrelation_def, div_one, one_div, div_inv_eq_mul]
        congr 3
        rcases le_total r 0 with hr | hr
        · rw [max_eq_right hr, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hr ha.le), zero_div]
        · rw [max_eq_left hr, max_eq_left (mul_nonneg hr ha.le), mul_div_cancel_right₀ r ha.ne']
      rw [heq]
      exact hbase.comp_div_const (one_div_pos.mpr ha)
    let μ : Measure ℝ := ProbabilityTheory.betaMeasure (τ₀ + 1) (τ - τ₀)
    have : IsProbabilityMeasure μ :=
      ProbabilityTheory.isProbabilityMeasureBeta (by positivity) hδ
    have hbeta_pos : 0 < ProbabilityTheory.beta (τ₀ + 1) (τ - τ₀) :=
      ProbabilityTheory.beta_pos (by positivity) hδ
    have hK_psd : ∀ u : ℝ,
        Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦
          if 0 < u then askeyCorrelation 1 τ₀ (‖x - y‖ / u) else 0) := by
      intro u
      by_cases hu : 0 < u
      · refine posSemidef_congr_entry (hunit_base.comp_div_const hu).posSemidef fun x y ↦ ?_
        simp [hu]
      · refine posSemidef_congr_entry (Matrix.PosSemidef.zero (n := EuclideanSpace ℝ (Fin d))
          (R := ℝ)) fun x y ↦ ?_
        simp [hu]
    have hK_int : ∀ x y : EuclideanSpace ℝ (Fin d),
        Integrable (fun u : ℝ ↦
          if 0 < u then askeyCorrelation 1 τ₀ (‖x - y‖ / u) else 0) μ := by
      intro x y
      have hmeas : Measurable (fun u : ℝ ↦
          if 0 < u then askeyCorrelation 1 τ₀ (‖x - y‖ / u) else 0) :=
        Measurable.ite measurableSet_Ioi
          ((continuous_askeyCorrelation 1 hτ₀).measurable.comp
            (measurable_const.div measurable_id)) measurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs]
      split_ifs with hu
      · rw [abs_of_nonneg (askeyCorrelation_nonneg 1 τ₀ _)]
        exact askeyCorrelation_le_one zero_lt_one hτ₀.le _
      · simp
    have hpsd1 : Matrix.PosSemidef
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ askeyCorrelation 1 τ ‖x - y‖) := by
      refine posSemidef_congr_entry (posSemidef_integral (Eventually.of_forall hK_psd) hK_int)
        fun x y ↦ ?_
      set r : ℝ := ‖x - y‖
      have hr0 : 0 ≤ r := norm_nonneg _
      have hae_u : ∀ᵐ u ∂μ,
          (if 0 < u then askeyCorrelation 1 τ₀ (r / u) else 0) =
            askeyCorrelation 1 τ₀ (r / u) := by
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (τ₀ + 1) (τ - τ₀)] with u hu
        simp [hu.1]
      rw [integral_congr_ae hae_u,
        TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by positivity) hδ,
        smul_eq_mul]
      rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
      · rw [← hr_eq0, askeyCorrelation_zero 1 τ]
        have hcongr0 : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
            (u ^ (τ₀ + 1 - 1) * (1 - u) ^ (τ - τ₀ - 1)) • askeyCorrelation 1 τ₀ (0 / u)) =
            ∫ u : ℝ in Set.Ioo (0 : ℝ) 1, u ^ (τ₀ + 1 - 1) * (1 - u) ^ (τ - τ₀ - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          simp
        rw [hcongr0, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hδ,
          one_div_mul_cancel hbeta_pos.ne']
      · by_cases hr1 : 1 ≤ r
        · rw [askeyCorrelation_of_gt zero_lt_one hτ_pos hr1]
          have hcongr_gt : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
              (u ^ (τ₀ + 1 - 1) * (1 - u) ^ (τ - τ₀ - 1)) • askeyCorrelation 1 τ₀ (r / u)) = 0 := by
            refine MeasureTheory.integral_eq_zero_of_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            have hle : 1 ≤ r / u := (one_le_div hu.1).mpr (hu.2.le.trans hr1)
            simp [askeyCorrelation_of_gt zero_lt_one hτ₀ hle]
          rw [hcongr_gt, mul_zero]
        · push Not at hr1
          rw [askeyCorrelation_of_mem_Icc zero_lt_one τ ⟨hr0, hr1.le⟩]
          have h1r : 0 < 1 - r := sub_pos.mpr hr1
          let f : ℝ → ℝ := fun u ↦
            (u ^ (τ₀ + 1 - 1) * (1 - u) ^ (τ - τ₀ - 1)) * askeyCorrelation 1 τ₀ (r / u)
          let g : ℝ → ℝ := fun s ↦
            (1 - r) ^ τ * (s ^ (τ₀ + 1 - 1) * (1 - s) ^ (τ - τ₀ - 1))
          have hg_int : IntervalIntegrable g volume 0 1 := by
            have hbi : IntervalIntegrable
                (fun t : ℝ ↦ t ^ (τ₀ + 1 - 1) * (1 - t) ^ (τ - τ₀ - 1)) volume 0 1 :=
              TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by positivity) hδ
                ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            exact hbi.const_mul ((1 - r) ^ τ)
          have hf_r1_eq : ∀ u ∈ Set.Icc r 1, f u = (1 - r)⁻¹ * g ((u - r) / (1 - r)) := by
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le hr_pos hu.1
            have hru : r / u ∈ Set.Icc 0 1 :=
              ⟨div_nonneg hr0 hu_pos.le, (div_le_one hu_pos).mpr hu.1⟩
            simp only [f, g, askeyCorrelation_of_mem_Icc zero_lt_one τ₀ hru, div_one,
              add_sub_cancel_right]
            have h1 : u ^ τ₀ * (1 - r / u) ^ τ₀ = (u - r) ^ τ₀ := by
              rw [← Real.mul_rpow hu_pos.le (sub_nonneg.mpr hru.2)]
              congr 1; field_simp [hu_pos.ne']
            have h2 : (u - r) ^ τ₀ = (1 - r) ^ τ₀ * ((u - r) / (1 - r)) ^ τ₀ := by
              rw [← Real.mul_rpow h1r.le (div_nonneg (sub_nonneg.mpr hu.1) h1r.le),
                mul_div_cancel₀ _ h1r.ne']
            have h3 : (1 - u) ^ (τ - τ₀ - 1) =
                (1 - r) ^ (τ - τ₀ - 1) * (1 - (u - r) / (1 - r)) ^ (τ - τ₀ - 1) := by
              rw [← Real.mul_rpow h1r.le
                (sub_nonneg.mpr ((div_le_one h1r).mpr (by linarith [hu.2])))]
              congr 1; field_simp [h1r.ne']; ring
            have hpow : (1 - r) ^ τ₀ * (1 - r) ^ (τ - τ₀ - 1) = (1 - r)⁻¹ * (1 - r) ^ τ := by
              rw [← Real.rpow_add h1r, show τ₀ + (τ - τ₀ - 1) = -1 + τ by ring,
                Real.rpow_add h1r, Real.rpow_neg_one]
            calc u ^ τ₀ * (1 - u) ^ (τ - τ₀ - 1) * (1 - r / u) ^ τ₀
                = (u ^ τ₀ * (1 - r / u) ^ τ₀) * (1 - u) ^ (τ - τ₀ - 1) := by ring
              _ = ((1 - r) ^ τ₀ * (1 - r) ^ (τ - τ₀ - 1)) *
                    (((u - r) / (1 - r)) ^ τ₀ * (1 - (u - r) / (1 - r)) ^ (τ - τ₀ - 1)) := by
                  rw [h1, h2, h3]; ring
              _ = (1 - r)⁻¹ * ((1 - r) ^ τ *
                    (((u - r) / (1 - r)) ^ τ₀ * (1 - (u - r) / (1 - r)) ^ (τ - τ₀ - 1))) := by
                  rw [hpow]; ring
          have hf_r1_int : IntervalIntegrable f volume r 1 := by
            have hmul : IntervalIntegrable (fun s : ℝ ↦ g ((1 - r)⁻¹ * s))
                volume (0 / (1 - r)⁻¹) (1 / (1 - r)⁻¹) :=
              hg_int.comp_mul_left
            rw [zero_div, one_div, inv_inv] at hmul
            have hshift : IntervalIntegrable (fun u : ℝ ↦ g ((1 - r)⁻¹ * (u - r)))
                volume (0 + r) (1 - r + r) :=
              hmul.comp_sub_right r
            rw [zero_add, sub_add_cancel] at hshift
            have hcomp : IntervalIntegrable (fun u : ℝ ↦ (1 - r)⁻¹ * g ((u - r) / (1 - r)))
                volume r 1 :=
              IntervalIntegrable.congr
                (fun u _ ↦ by simp only [div_eq_mul_inv, mul_comm (u - r)])
                (hshift.const_mul (1 - r)⁻¹)
            exact IntervalIntegrable.congr
              (fun u hu ↦ by
                rw [Set.uIoc_of_le hr1.le] at hu
                exact (hf_r1_eq u ⟨hu.1.le, hu.2⟩).symm)
              hcomp
          have h0r_int : IntervalIntegrable f volume 0 r := by
            refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
            rw [Set.uIoc_of_le hr0] at hu
            have hle : 1 ≤ r / u := (one_le_div hu.1).mpr hu.2
            simp [f, askeyCorrelation_of_gt zero_lt_one hτ₀ hle]
          have h0r_val : (∫ u : ℝ in (0 : ℝ)..r, f u) = 0 := by
            have hcongr : (∫ u : ℝ in (0 : ℝ)..r, f u) = ∫ _ : ℝ in (0 : ℝ)..r, (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards with u hu
              rw [Set.uIoc_of_le hr0] at hu
              have hle : 1 ≤ r / u := (one_le_div hu.1).mpr hu.2
              simp [f, askeyCorrelation_of_gt zero_lt_one hτ₀ hle]
            rw [hcongr, intervalIntegral.integral_zero]
          have hr1_val : (∫ u : ℝ in r..1, f u) =
              (1 - r) ^ τ * beta (τ₀ + 1) (τ - τ₀) := by
            have hcongr : (∫ u : ℝ in r..1, f u) =
                ∫ u : ℝ in r..1, (1 - r)⁻¹ * g ((u - r) / (1 - r)) := by
              refine intervalIntegral.integral_congr fun u hu ↦ ?_
              rw [Set.uIcc_of_le hr1.le] at hu
              exact hf_r1_eq u hu
            have hshift_int : (∫ u : ℝ in r..1, g ((u - r) / (1 - r))) =
                ∫ v : ℝ in (0 : ℝ)..(1 - r), g (v / (1 - r)) := by
              have h := intervalIntegral.integral_comp_sub_right (a := r) (b := 1)
                (fun v ↦ g (v / (1 - r))) r
              simpa [sub_self] using h
            rw [hcongr, intervalIntegral.integral_const_mul, hshift_int,
              intervalIntegral.integral_comp_div g h1r.ne', zero_div, div_self h1r.ne',
              smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul]
            simp only [g, intervalIntegral.integral_const_mul]
            rw [TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hδ]
          have h01_val : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
              (u ^ (τ₀ + 1 - 1) * (1 - u) ^ (τ - τ₀ - 1)) • askeyCorrelation 1 τ₀ (r / u)) =
              (1 - r) ^ τ * beta (τ₀ + 1) (τ - τ₀) := by
            change (∫ u : ℝ in Set.Ioo (0 : ℝ) 1, f u) = _
            rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le zero_le_one,
              ← intervalIntegral.integral_add_adjacent_intervals h0r_int hf_r1_int,
              h0r_val, zero_add, hr1_val]
          rw [h01_val, div_one]
          field_simp [hbeta_pos.ne']
    have heq : askeyCorrelation a τ = fun r ↦ askeyCorrelation 1 τ (r / a) := by
      ext r
      simp only [askeyCorrelation_def, div_one]
      congr 3
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, max_eq_right (div_nonpos_of_nonpos_of_nonneg hr ha.le), zero_div]
      · rw [max_eq_left hr, max_eq_left (div_nonneg hr ha.le)]
    rw [heq]
    have h1τ : IsIsotropicCorrelation d (askeyCorrelation 1 τ) :=
      ⟨continuousOn_askeyCorrelation 1 hτ_pos, askeyCorrelation_zero 1 τ, hpsd1⟩
    exact h1τ.comp_div_const ha

/-- **One-dimensional Askey correlation in $\Phi_1$**: for $a > 0$ and $\tau \ge 1$,
`askeyCorrelation a τ` belongs to $\Phi_1$. -/
theorem isIsotropicCorrelation_askeyCorrelation_one {a τ : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ) :
    IsIsotropicCorrelation 1 (askeyCorrelation a τ) := by
  have h1 : IsIsotropicCorrelation 1 (askeyCorrelation 1 1) := by
    refine ⟨continuousOn_askeyCorrelation 1 zero_lt_one, askeyCorrelation_zero 1 1, ?_⟩
    have hpsd_real : Matrix.PosSemidef (fun s t : ℝ ↦ askeyCorrelation 1 1 |s - t|) := by
      have hK_psd : ∀ u : ℝ,
          Matrix.PosSemidef (fun s t : ℝ ↦ tentIndicator (u - s) * tentIndicator (u - t)) :=
        fun u ↦ posSemidef_mul_self fun s : ℝ ↦ tentIndicator (u - s)
      have hK_int : ∀ s t : ℝ,
          Integrable (fun u : ℝ ↦ tentIndicator (u - s) * tentIndicator (u - t)) := by
        intro s t
        have hmeas : Measurable tentIndicator :=
          Measurable.ite measurableSet_Icc measurable_const measurable_const
        have heq_ind : (fun u : ℝ ↦ tentIndicator (u - s) * tentIndicator (u - t)) =
            (Set.Icc s (s + 1)).indicator
              (fun u : ℝ ↦ tentIndicator (u - s) * tentIndicator (u - t)) := by
          ext u
          rw [Set.indicator_apply]
          split_ifs with hu
          · rfl
          · rw [Set.mem_Icc, not_and_or, not_le] at hu
            simp only [tentIndicator, mul_eq_zero, ite_eq_right_iff]
            exact Or.inl (fun h : 0 ≤ u - s ∧ u - s ≤ 1 ↦ False.elim (by
              rcases hu with h' | h' <;> linarith [h.1, h.2]))
        rw [heq_ind, integrable_indicator_iff measurableSet_Icc]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          ((hmeas.comp (measurable_id.sub measurable_const)).mul
            (hmeas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hbd (x : ℝ) : |tentIndicator x| ≤ 1 := by
          unfold tentIndicator; split_ifs <;> simp
        nlinarith [hbd (u - s), hbd (u - t), abs_nonneg (tentIndicator (u - s)),
          abs_nonneg (tentIndicator (u - t))]
      refine posSemidef_congr_entry (posSemidef_integral (Eventually.of_forall hK_psd) hK_int)
        fun s t ↦ ?_
      wlog hst : t ≤ s generalizing s t
      · push Not at hst
        have hsym_lhs : (∫ u : ℝ, tentIndicator (u - s) * tentIndicator (u - t)) =
            ∫ u : ℝ, tentIndicator (u - t) * tentIndicator (u - s) :=
          integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)
        rw [hsym_lhs, abs_sub_comm]
        exact this t s hst.le
      have hshift : (∫ u : ℝ, tentIndicator (u - s) * tentIndicator (u - t)) =
          ∫ v : ℝ, tentIndicator (v - (s - t)) * tentIndicator v := by
        have heq : (fun u : ℝ ↦ tentIndicator (u - s) * tentIndicator (u - t)) =
            fun u : ℝ ↦ tentIndicator ((u - t) - (s - t)) * tentIndicator (u - t) := by
          ext u; ring_nf
        rw [heq]
        exact MeasureTheory.integral_sub_right_eq_self
          (fun v : ℝ ↦ tentIndicator (v - (s - t)) * tentIndicator v) t
      rw [hshift, integral_tentIndicator_mul_nonneg (sub_nonneg.mpr hst),
        abs_of_nonneg (sub_nonneg.mpr hst), askeyCorrelation_def,
        max_eq_left (sub_nonneg.mpr hst), div_one, Real.rpow_one]
    exact posSemidef_congr_entry (hpsd_real.submatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0))
      fun x y ↦ by
        have hnorm : ‖x - y‖ = |x.ofLp 0 - y.ofLp 0| := by
          have hsq : ‖x - y‖ ^ 2 = |x.ofLp 0 - y.ofLp 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
            simp [Real.norm_eq_abs]
          nlinarith [norm_nonneg (x - y), abs_nonneg (x.ofLp 0 - y.ofLp 0)]
        change askeyCorrelation 1 1 |x.ofLp 0 - y.ofLp 0| = askeyCorrelation 1 1 ‖x - y‖
        rw [hnorm]
  have ha1 : IsIsotropicCorrelation 1 (askeyCorrelation a 1) := by
    have heq : askeyCorrelation a 1 = fun r ↦ askeyCorrelation 1 1 (r / a) := by
      ext r
      simp only [askeyCorrelation_def, div_one]
      congr 3
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, max_eq_right (div_nonpos_of_nonpos_of_nonneg hr ha.le), zero_div]
      · rw [max_eq_left hr, max_eq_left (div_nonneg hr ha.le)]
    rw [heq]
    exact h1.comp_div_const ha
  exact isIsotropicCorrelation_askeyCorrelation_of_le ha zero_lt_one hτ ha1

private lemma isIsotropicCorrelation_askeyCorrelation_two :
    IsIsotropicCorrelation 3 (askeyCorrelation 1 2) := by
  have hsph3 := isIsotropicCorrelation_sphericalCorrelation (d := 3) le_rfl zero_lt_one
  let μ : Measure ℝ := ProbabilityTheory.betaMeasure 2 1
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_two zero_lt_one
  have hK_psd : ∀ u : ℝ,
      Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin 3) ↦
        if 0 < u then sphericalCorrelation 1 (‖x - y‖ / u) else 0) := by
    intro u
    by_cases hu : 0 < u
    · refine posSemidef_congr_entry (hsph3.comp_div_const hu).posSemidef fun x y ↦ ?_
      simp [hu]
    · refine posSemidef_congr_entry (Matrix.PosSemidef.zero (n := EuclideanSpace ℝ (Fin 3))
        (R := ℝ)) fun x y ↦ ?_
      simp [hu]
  have hK_int : ∀ x y : EuclideanSpace ℝ (Fin 3),
      Integrable (fun u : ℝ ↦
        if 0 < u then sphericalCorrelation 1 (‖x - y‖ / u) else 0) μ := by
    intro x y
    have hmeas : Measurable (fun u : ℝ ↦
        if 0 < u then sphericalCorrelation 1 (‖x - y‖ / u) else 0) := by
      unfold sphericalCorrelation
      refine Measurable.ite measurableSet_Ioi ?_ measurable_const
      exact Measurable.ite
        (measurableSet_Icc.preimage (measurable_const.div measurable_id))
        (by fun_prop) measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs with hu
    · rw [abs_of_nonneg (sphericalCorrelation_nonneg zero_lt_one _)]
      exact sphericalCorrelation_le_one zero_lt_one _
    · simp
  have hmix_psd := (hsph3.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2 / 3)).add
    ((posSemidef_integral (Eventually.of_forall hK_psd) hK_int).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 3))
  refine ⟨continuousOn_askeyCorrelation 1 zero_lt_two, askeyCorrelation_zero 1 2, ?_⟩
  refine posSemidef_congr_entry hmix_psd fun x y ↦ ?_
  set r : ℝ := ‖x - y‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hae_u : ∀ᵐ u ∂μ,
      (if 0 < u then sphericalCorrelation 1 (r / u) else 0) =
        sphericalCorrelation 1 (r / u) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 2 1] with u hu
    simp [hu.1]
  change (2 / 3 : ℝ) * sphericalCorrelation 1 r +
      (1 / 3 : ℝ) * ∫ u : ℝ, (if 0 < u then sphericalCorrelation 1 (r / u) else 0) ∂μ =
    askeyCorrelation 1 2 r
  rw [integral_congr_ae hae_u,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_two zero_lt_one,
    smul_eq_mul]
  have hbeta21 : ProbabilityTheory.beta 2 1 = 1 / 2 :=
    ProbabilityTheory.beta_one_right zero_lt_two
  rw [hbeta21]
  by_cases hr1 : 1 ≤ r
  · rw [askeyCorrelation_of_gt zero_lt_one zero_lt_two hr1]
    have hsph_r : sphericalCorrelation 1 r = 0 := by
      unfold sphericalCorrelation
      split_ifs with h
      · have hr_eq1 : r = 1 := le_antisymm h.2 hr1
        rw [hr_eq1]; norm_num
      · rfl
    have hint0 : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
        (u ^ ((2 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) • sphericalCorrelation 1 (r / u)) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hgt : 1 < r / u := (one_lt_div hu.1).mpr (lt_of_lt_of_le hu.2 hr1)
      simp [sphericalCorrelation_of_gt hgt]
    rw [hsph_r]
    have h_eq : (2 / 3 : ℝ) * 0 +
        (1 / 3 : ℝ) * (1 / (1 / 2) * ∫ x : ℝ in Set.Ioo (0 : ℝ) 1,
          (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) • sphericalCorrelation 1 (r / x)) =
        (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * (1 / (1 / 2) * 0) := by
      congr 3
    exact h_eq.trans (by norm_num)
  · push Not at hr1
    rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
    · rw [← hr_eq0, sphericalCorrelation_zero zero_le_one, askeyCorrelation_zero 1 2]
      have hcongr0 : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
          (u ^ ((2 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) • sphericalCorrelation 1 (0 / u)) =
          ∫ u : ℝ in (0 : ℝ)..1, u := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp; norm_num
      have h_eq : (2 / 3 : ℝ) * 1 +
          (1 / 3 : ℝ) * (1 / (1 / 2) * ∫ x : ℝ in Set.Ioo (0 : ℝ) 1,
            (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) • sphericalCorrelation 1 (0 / x)) =
          (2 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * (1 / (1 / 2) * ∫ u : ℝ in (0 : ℝ)..1, u) := by
        congr 3
      have h_id : (∫ u : ℝ in (0 : ℝ)..1, u) = 1 / 2 := by
        rw [integral_id]; norm_num
      rw [h_eq, h_id]
      norm_num
    · rw [sphericalCorrelation_of_mem_Icc ⟨hr0, hr1.le⟩,
        askeyCorrelation_of_mem_Icc zero_lt_one 2 ⟨hr0, hr1.le⟩]
      let f : ℝ → ℝ := fun u ↦ (u ^ (2 - 1) * (1 - u) ^ (1 - 1)) * sphericalCorrelation 1 (r / u)
      let g : ℝ → ℝ := fun u ↦ u - (3 / 2 : ℝ) * r + (1 / 2 : ℝ) * r ^ 3 * (u ^ 2)⁻¹
      have hg_cont : ContinuousOn g (Set.Icc r 1) := by
        refine ((continuous_id.sub continuous_const).continuousOn).add
          (continuousOn_const.mul ((continuous_pow 2).continuousOn.inv₀ fun u hu ↦ ?_))
        have hu_pos : 0 < u := lt_of_lt_of_le hr_pos hu.1
        exact pow_ne_zero 2 hu_pos.ne'
      have hfg_Icc : Set.EqOn f g (Set.Icc r 1) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hr_pos hu.1
        have hru : r / u ∈ Set.Icc 0 1 :=
          ⟨div_nonneg hr0 hu_pos.le, (div_le_one hu_pos).mpr hu.1⟩
        simp only [f, g, sphericalCorrelation_of_mem_Icc hru, div_one]
        field_simp [hu_pos.ne']
        ring
      have h0r_val : (∫ u : ℝ in (0 : ℝ)..r, f u) = 0 := by
        have hcongr : (∫ u : ℝ in (0 : ℝ)..r, f u) = ∫ _ : ℝ in (0 : ℝ)..r, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with u hu
          rw [Set.uIoc_of_le hr0] at hu
          by_cases hur : u = r
          · dsimp only [f]
            rw [hur, div_self hr_pos.ne']
            simp only [sphericalCorrelation_def, zero_le_one, le_rfl, and_self, ↓reduceIte]
            ring
          · have hgt : 1 < r / u := (one_lt_div hu.1).mpr (lt_of_le_of_ne hu.2 hur)
            simp [f, sphericalCorrelation_of_gt hgt]
        rw [hcongr, intervalIntegral.integral_zero]
      have hderiv : ∀ u ∈ Set.uIcc r 1,
          HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - (3 / 2 : ℝ) * r * x - (1 / 2 : ℝ) * r ^ 3 * x⁻¹)
            (g u) u := by
        intro u hu
        rw [Set.uIcc_of_le hr1.le] at hu
        have hu_ne : u ≠ 0 := (lt_of_lt_of_le hr_pos hu.1).ne'
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
        have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_ne
        refine (((h2.div_const 2).sub (h1.const_mul ((3 / 2 : ℝ) * r))).sub
          (hinv.const_mul ((1 / 2 : ℝ) * r ^ 3))).congr_deriv ?_
        dsimp only [g]
        ring
      have hr1_val : (∫ u : ℝ in r..1, f u) =
          (1 ^ 2 / 2 - (3 / 2 : ℝ) * r * 1 - (1 / 2 : ℝ) * r ^ 3 * (1 : ℝ)⁻¹) -
            (r ^ 2 / 2 - (3 / 2 : ℝ) * r * r - (1 / 2 : ℝ) * r ^ 3 * r⁻¹) := by
        have hcongr : (∫ u : ℝ in r..1, f u) = ∫ u : ℝ in r..1, g u :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [Set.uIcc_of_le hr1.le] at hu; exact hfg_Icc hu
        have hg_sub : (∫ u : ℝ in r..1, g u) =
            (1 ^ 2 / 2 - (3 / 2 : ℝ) * r * 1 - (1 / 2 : ℝ) * r ^ 3 * (1 : ℝ)⁻¹) -
              (r ^ 2 / 2 - (3 / 2 : ℝ) * r * r - (1 / 2 : ℝ) * r ^ 3 * r⁻¹) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hg_cont.intervalIntegrable_of_Icc hr1.le)
        exact hcongr.trans hg_sub
      have h01_val : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
          (u ^ ((2 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) * sphericalCorrelation 1 (r / u)) =
          (∫ u : ℝ in r..1, f u) := by
        have hcongr_f : (∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
            (u ^ ((2 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) * sphericalCorrelation 1 (r / u)) =
            ∫ u : ℝ in Set.Ioo (0 : ℝ) 1, f u := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          dsimp only [f]
          norm_num
        rw [hcongr_f]
        have h0r_int : IntervalIntegrable f volume 0 r := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
          rw [Set.uIoc_of_le hr0] at hu
          by_cases hur : u = r
          · dsimp only [f]
            rw [hur, div_self hr_pos.ne']
            simp only [sphericalCorrelation_def, zero_le_one, le_rfl, and_self, ↓reduceIte]
            ring
          · have hgt : 1 < r / u := (one_lt_div hu.1).mpr (lt_of_le_of_ne hu.2 hur)
            simp [f, sphericalCorrelation_of_gt hgt]
        have hr1_int : IntervalIntegrable f volume r 1 :=
          IntervalIntegrable.congr
            (fun u hu ↦ by
              rw [Set.uIoc_of_le hr1.le] at hu; exact (hfg_Icc ⟨hu.1.le, hu.2⟩).symm)
            (hg_cont.intervalIntegrable_of_Icc hr1.le)
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_add_adjacent_intervals h0r_int hr1_int,
          h0r_val, zero_add]
      simp only [smul_eq_mul]
      have h_eq : (2 / 3 : ℝ) * (1 - 3 * (r / 1) / 2 + (r / 1) ^ 3 / 2) +
          (1 / 3 : ℝ) * (1 / (1 / 2) * ∫ x : ℝ in Set.Ioo (0 : ℝ) 1,
            (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) * sphericalCorrelation 1 (r / x)) =
          (2 / 3 : ℝ) * (1 - 3 * (r / 1) / 2 + (r / 1) ^ 3 / 2) +
          (1 / 3 : ℝ) * (1 / (1 / 2) * ∫ u : ℝ in r..1, f u) := by
        congr 3
      refine h_eq.trans ?_
      rw [hr1_val]
      have hcube : (1 / 2 : ℝ) * r ^ 3 * r⁻¹ = (1 / 2 : ℝ) * r ^ 2 := by
        field_simp [hr_pos.ne']
      rw [hcube]
      norm_num
      ring

/-- **Askey correlation in $\Phi_d$ ($d \le 3$)**: for $d \le 3$, $a > 0$, and $\tau \ge 2$,
`askeyCorrelation a τ` belongs to $\Phi_d$. -/
theorem isIsotropicCorrelation_askeyCorrelation {d : ℕ} (hd : d ≤ 3)
    {a τ : ℝ} (ha : 0 < a) (hτ : 2 ≤ τ) :
    IsIsotropicCorrelation d (askeyCorrelation a τ) := by
  have heq : askeyCorrelation a τ = fun r ↦ askeyCorrelation 1 τ (r / a) := by
    ext r
    simp only [askeyCorrelation_def, div_one]
    congr 3
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_right (div_nonpos_of_nonpos_of_nonneg hr ha.le), zero_div]
    · rw [max_eq_left hr, max_eq_left (div_nonneg hr ha.le)]
  rw [heq]
  exact ((isIsotropicCorrelation_askeyCorrelation_of_le zero_lt_one zero_lt_two hτ
    isIsotropicCorrelation_askeyCorrelation_two).comp_div_const ha).mono_dim hd

end ProbabilityTheory
