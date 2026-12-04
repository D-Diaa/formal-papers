module

public import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Thinned Bernoulli Convolutions and Dyadic Disagreement Decompositions

This module introduces digit-thinned infinite Bernoulli convolutions $\mu_{p, r}$ for an arbitrary
Boolean digit mask $p : \mathbb{N} \to \mathrm{Bool}$, establishing:

1. **Thinned coding map and measure**: `PaperLib.Dynamics.thinnedBernoulliCodingMap` and its
   pushforward
   `PaperLib.Dynamics.thinnedBernoulliConvolution p r` under
   `PaperLib.Dynamics.fairBernoulliSeqMeasure`, with
   probability-measure instance, joint Borel measurability, and uniform coding bound
   $|X_p(r, \omega)| \le (1 - r)^{-1}$.
2. **Fourier infinite-product domination**: closed-form infinite cosine product
   `PaperLib.Dynamics.charFun_thinnedBernoulliConvolution` and pointwise characteristic-function
   norm
   domination $|\widehat{\mu}_r(\xi)| \le |\widehat{\mu}_{p, r}(\xi)|$
   (`PaperLib.Dynamics.norm_charFun_bernoulliConvolution_le_thinned`).
3. **First-disagreement partition of sequence pairs**: the pairwise-disjoint measurable cylinders
   `PaperLib.Dynamics.thinnedDisagreeSet p j` of pairs $(\omega_1, \omega_2)$ disagreeing for the
   first
   active time at index $j$, full-measure exhaustion when $p$ is infinite, the exact algebraic
   factorization of $X_p(r, \omega_1) - X_p(r, \omega_2)$ on `thinnedDisagreeSet p j`, and the
   product-measure bound $2^{-\#\{k < j : p(k) = \mathrm{true}\}}$ alongside periodic mask count
   lower bounds (`PaperLib.Dynamics.card_filter_periodic_ge`).

## Main declarations

- `PaperLib.Dynamics.thinnedBernoulliCodingMap`, `PaperLib.Dynamics.thinnedBernoulliCodingMap_def`,
  `PaperLib.Dynamics.summable_thinnedBernoulliCoding`,
  `PaperLib.Dynamics.measurable_uncurry_thinnedBernoulliCodingMap`,
  `PaperLib.Dynamics.measurable_thinnedBernoulliCodingMap`,
  `PaperLib.Dynamics.abs_thinnedBernoulliCodingMap_le`.
- `PaperLib.Dynamics.thinnedBernoulliConvolution`,
  `PaperLib.Dynamics.thinnedBernoulliConvolution_def`,
  `PaperLib.Dynamics.instIsProbabilityMeasureThinnedBernoulliConvolution`,
  `PaperLib.Dynamics.integral_thinnedBernoulliConvolution`.
- `PaperLib.Dynamics.multipliable_cos_thinned`,
  `PaperLib.Dynamics.charFun_thinnedBernoulliConvolution`,
  `PaperLib.Dynamics.norm_charFun_bernoulliConvolution_le_thinned`,
  `PaperLib.Dynamics.norm_charFun_bernoulliConvolution_sq_le_thinned`.
- `PaperLib.Dynamics.thinnedDisagreeSet`, `PaperLib.Dynamics.measurableSet_thinnedDisagreeSet`,
  `PaperLib.Dynamics.pairwise_disjoint_thinnedDisagreeSet`,
  `PaperLib.Dynamics.fairBernoulliSeqMeasure_prod_compl_iUnion_thinnedDisagreeSet_eq_zero`,
  `PaperLib.Dynamics.fairBernoulliSeqMeasure_prod_thinnedDisagreeSet_le`,
  `PaperLib.Dynamics.thinnedDisagreeSign`, `PaperLib.Dynamics.thinnedDisagreeCoeff`,
  `PaperLib.Dynamics.thinnedBernoulliCodingMap_sub_of_mem_thinnedDisagreeSet`,
  `PaperLib.Dynamics.card_filter_periodic_ge`.
-/

public section

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Thinned Coding Map and Probability Measure -/

/-- The digit-thinned Bernoulli coding series
$X_p(r, \omega) = \sum_{n=0}^{\infty} \mathbf{1}_{p(n)} \varepsilon(\omega_n) r^n$. -/
noncomputable def thinnedBernoulliCodingMap (p : ℕ → Bool) (r : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if p n then bernoulliSign (ω n) * r ^ n else 0

/-- Definitional equation for `PaperLib.Dynamics.thinnedBernoulliCodingMap`. -/
lemma thinnedBernoulliCodingMap_def (p : ℕ → Bool) (r : ℝ) (ω : ℕ → Bool) :
    thinnedBernoulliCodingMap p r ω =
      ∑' n : ℕ, if p n then bernoulliSign (ω n) * r ^ n else 0 := by rfl

/-- Vanishing of `PaperLib.Dynamics.thinnedBernoulliCodingMap` on the identically false mask. -/
@[simp]
lemma thinnedBernoulliCodingMap_false (r : ℝ) (ω : ℕ → Bool) :
    thinnedBernoulliCodingMap (fun _ ↦ false) r ω = 0 := by
  simp [thinnedBernoulliCodingMap_def]

/-- For $|r| < 1$, the thinned coding series is summable for every mask `p` and sequence `ω`. -/
theorem summable_thinnedBernoulliCoding (p : ℕ → Bool) {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    Summable (fun n : ℕ ↦ if p n then bernoulliSign (ω n) * r ^ n else 0) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg r) hr) fun n ↦ ?_
  by_cases hp : p n
  · simp [hp]
  · simp [hp]

private lemma not_summable_thinned_of_infinite {p : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ n ≥ N, p n = true) {r : ℝ} (hr : 1 ≤ |r|) (ω : ℕ → Bool) :
    ¬ Summable (fun n : ℕ ↦ if p n then bernoulliSign (ω n) * r ^ n else 0) := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.norm.tendsto_atTop_zero (1 / 2) (by norm_num)
  obtain ⟨n, hnN, hpn⟩ := hinf N
  have h1 := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h1
  have hterm : |if p n then bernoulliSign (ω n) * r ^ n else 0| = |r| ^ n := by
    simp [hpn]
  have hge : (1 : ℝ) ≤ |r| ^ n := one_le_pow₀ hr
  linarith

/-- Joint Borel measurability of `(r, ω) ↦ thinnedBernoulliCodingMap p r ω` on
$\mathbb{R} \times (\mathbb{N} \to \mathrm{Bool})$ for every Boolean mask `p`. -/
theorem measurable_uncurry_thinnedBernoulliCodingMap (p : ℕ → Bool) :
    Measurable (fun q : ℝ × (ℕ → Bool) ↦ thinnedBernoulliCodingMap p q.1 q.2) := by
  have hterm : ∀ n : ℕ,
      Measurable (fun q : ℝ × (ℕ → Bool) ↦
        if p n then bernoulliSign (q.2 n) * q.1 ^ n else 0) := fun n ↦ by
    by_cases hp : p n
    · simp only [hp, ↓reduceIte]
      exact ((Measurable.of_discrete (f := bernoulliSign)).comp
        ((measurable_pi_apply n).comp measurable_snd)).mul (measurable_fst.pow_const n)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact measurable_const
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, p n = true
  · let S : Set (ℝ × (ℕ → Bool)) := {q | |q.1| < 1}
    have hS : MeasurableSet S := (measurable_norm.comp measurable_fst) measurableSet_Iio
    let g : ℕ → ℝ × (ℕ → Bool) → ℝ := fun N q ↦
      S.indicator (fun u ↦ ∑ n ∈ Finset.range N,
        if p n then bernoulliSign (u.2 n) * u.1 ^ n else 0) q
    have hg_meas : ∀ N, Measurable (g N) := fun N ↦
      Measurable.indicator (Finset.measurable_sum _ fun n _ ↦ hterm n) hS
    refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun q ↦ ?_)
    by_cases hq : |q.1| < 1
    · simp only [g, Set.indicator_of_mem (show q ∈ S from hq)]
      exact (summable_thinnedBernoulliCoding p hq q.2).hasSum.tendsto_sum_nat
    · simp only [g, Set.indicator_of_notMem (show q ∉ S from hq)]
      have hzero : thinnedBernoulliCodingMap p q.1 q.2 = 0 :=
        tsum_eq_zero_of_not_summable (not_summable_thinned_of_infinite hinf (not_lt.mp hq) q.2)
      rw [hzero]
      exact tendsto_const_nhds
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have heq : (fun q : ℝ × (ℕ → Bool) ↦ thinnedBernoulliCodingMap p q.1 q.2) =
        fun q : ℝ × (ℕ → Bool) ↦ ∑ n ∈ Finset.range N,
          if p n then bernoulliSign (q.2 n) * q.1 ^ n else 0 := by
      ext q
      rw [thinnedBernoulliCodingMap_def]
      refine tsum_eq_sum fun n hn ↦ ?_
      have hge : N ≤ n := by simpa [Finset.mem_range] using hn
      simp [hN n hge]
    rw [heq]
    exact Finset.measurable_sum _ fun n _ ↦ hterm n

/-- Borel measurability of `PaperLib.Dynamics.thinnedBernoulliCodingMap p r` for all
$r \in \mathbb{R}$. -/
theorem measurable_thinnedBernoulliCodingMap (p : ℕ → Bool) (r : ℝ) :
    Measurable (thinnedBernoulliCodingMap p r) :=
  (measurable_uncurry_thinnedBernoulliCodingMap p).comp (measurable_const.prodMk measurable_id)

/-- Uniform bound $|X_p(r, \omega)| \le (1 - r)^{-1}$ for $0 \le r < 1$. -/
theorem abs_thinnedBernoulliCodingMap_le (p : ℕ → Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ω : ℕ → Bool) :
    |thinnedBernoulliCodingMap p r ω| ≤ (1 - r)⁻¹ := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  rw [thinnedBernoulliCodingMap_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, if p n then bernoulliSign (ω n) * r ^ n else 0‖
      ≤ ∑' n : ℕ, ‖if p n then bernoulliSign (ω n) * r ^ n else 0‖ :=
        norm_tsum_le_tsum_norm (summable_thinnedBernoulliCoding p hr ω).norm
    _ ≤ ∑' n : ℕ, r ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_)
          (summable_thinnedBernoulliCoding p hr ω).norm
          (summable_geometric_of_lt_one hr0 hr1)
        by_cases hp : p n
        · simp [hp, abs_of_nonneg hr0]
        · simp [hp, pow_nonneg hr0 n]
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1

/-- The digit-thinned infinite Bernoulli convolution $\mu_{p, r} = (X_p(r, \cdot))_{*} \mathbb{P}$
on $\mathbb{R}$. -/
noncomputable def thinnedBernoulliConvolution (p : ℕ → Bool) (r : ℝ) : Measure ℝ :=
  fairBernoulliSeqMeasure.map (thinnedBernoulliCodingMap p r)

/-- Definitional equation for `PaperLib.Dynamics.thinnedBernoulliConvolution`. -/
lemma thinnedBernoulliConvolution_def (p : ℕ → Bool) (r : ℝ) :
    thinnedBernoulliConvolution p r =
      fairBernoulliSeqMeasure.map (thinnedBernoulliCodingMap p r) := by rfl

/-- `PaperLib.Dynamics.thinnedBernoulliConvolution p r` is a Borel probability measure for every
mask `p`
and every parameter $r \in \mathbb{R}$. -/
instance instIsProbabilityMeasureThinnedBernoulliConvolution (p : ℕ → Bool) (r : ℝ) :
    IsProbabilityMeasure (thinnedBernoulliConvolution p r) := by
  rw [thinnedBernoulliConvolution_def,
    Measure.isProbabilityMeasure_map_iff (measurable_thinnedBernoulliCodingMap p r).aemeasurable]
  infer_instance

/-- Change-of-variables formula for integrating against
`PaperLib.Dynamics.thinnedBernoulliConvolution`. -/
theorem integral_thinnedBernoulliConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → Bool) (r : ℝ) {φ : ℝ → E}
    (hφ : AEStronglyMeasurable φ (thinnedBernoulliConvolution p r)) :
    ∫ x, φ x ∂thinnedBernoulliConvolution p r =
      ∫ ω, φ (thinnedBernoulliCodingMap p r ω) ∂fairBernoulliSeqMeasure :=
  integral_map (measurable_thinnedBernoulliCodingMap p r).aemeasurable hφ

/-! ### Section 2: Fourier Infinite-Product Representation and Domination -/

private lemma one_sub_cos_le_sq_thinned (u : ℝ) : 0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 := by
  refine ⟨by linarith [Real.cos_le_one u], ?_⟩
  have hc := Real.cos_two_mul_eq_one_sub (u / 2)
  rw [show 2 * (u / 2) = u by ring] at hc
  nlinarith [sq_le_sq.mpr (Real.abs_sin_le_abs (x := u / 2))]

/-- Unconditional multipliability of the thinned cosine infinite product for $|r| < 1$. -/
theorem multipliable_cos_thinned (p : ℕ → Bool) {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    Multipliable (fun n : ℕ ↦ if p n then Real.cos (r ^ n * ξ) else 1) := by
  have hr2 : r ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
  have hsum : Summable (fun n : ℕ ↦ ‖1 - (if p n then Real.cos (r ^ n * ξ) else 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (ξ ^ 2))
    by_cases hp : p n
    · obtain ⟨h0, hle⟩ := one_sub_cos_le_sq_thinned (r ^ n * ξ)
      simp only [hp, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle.trans_eq (by ring)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero]
      positivity
  simpa using multipliable_one_sub_of_summable (R := ℝ) hsum

private lemma integral_bernoulliSign_cexp_thinned (n : ℕ) (u : ℝ) :
    ∫ ω, Complex.exp (((bernoulliSign (ω n) * u : ℝ) : ℂ) * Complex.I)
      ∂fairBernoulliSeqMeasure = (Real.cos u : ℂ) := by
  let g : (ℕ → Bool) → ℂ := fun ω ↦
    Complex.exp (((bernoulliSign (ω n) * u : ℝ) : ℂ) * Complex.I)
  have hg_cos : ∀ ω : ℕ → Bool,
      g ω = (Real.cos u : ℂ) +
        Complex.I * (Real.sin u : ℂ) * (bernoulliSign (ω n) : ℂ) := fun ω ↦ by
    dsimp [g]
    cases hω : ω n
    · simp only [bernoulliSign_false, neg_mul, one_mul, Complex.ofReal_neg,
        Complex.ofReal_one, mul_neg, mul_one]
      rw [show -((u : ℂ) * Complex.I) = ((-u : ℂ) * Complex.I) by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    · simp only [bernoulliSign_true, one_mul, Complex.ofReal_one, mul_one]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
  change ∫ ω, g ω ∂fairBernoulliSeqMeasure = (Real.cos u : ℂ)
  simp_rw [hg_cos]
  have hint_const : Integrable (fun _ : ℕ → Bool ↦ (Real.cos u : ℂ)) fairBernoulliSeqMeasure :=
    integrable_const _
  have hint_sin : Integrable (fun ω : ℕ → Bool ↦
      Complex.I * (Real.sin u : ℂ) * (bernoulliSign (ω n) : ℂ)) fairBernoulliSeqMeasure :=
    (integrable_const |Real.sin u|).mono' (by
      refine aestronglyMeasurable_const.mul ?_
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Measurable.of_discrete (f := bernoulliSign)).comp
          (measurable_pi_apply n)).aestronglyMeasurable))
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, norm_bernoulliSign, mul_one])
  rw [integral_add hint_const hint_sin, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  have hzero : ∫ ω : ℕ → Bool, (bernoulliSign (ω n) : ℂ) ∂fairBernoulliSeqMeasure = 0 := by
    rw [show (∫ ω : ℕ → Bool, (bernoulliSign (ω n) : ℂ) ∂fairBernoulliSeqMeasure) =
        ((∫ ω : ℕ → Bool, bernoulliSign (ω n) ∂fairBernoulliSeqMeasure : ℝ) : ℂ) from
      integral_ofReal, integral_bernoulliSign_coord n, Complex.ofReal_zero]
  rw [hzero, mul_zero, add_zero]

private lemma integral_prod_coord_thinned {s : Finset ℕ} (g : ℕ → ℝ → ℂ)
    (hg : ∀ k, Measurable (g k)) :
    ∫ ω, (∏ k ∈ s, g k (bernoulliSign (ω k))) ∂fairBernoulliSeqMeasure =
      ∏ k ∈ s, ∫ ω, g k (bernoulliSign (ω k)) ∂fairBernoulliSeqMeasure := by
  have hind : ProbabilityTheory.iIndepFun
      (fun (k : s) (ω : ℕ → Bool) ↦ g k.1 (bernoulliSign (ω k.1))) fairBernoulliSeqMeasure :=
    (iIndepFun_bernoulliSign_coord.precomp Subtype.coe_injective).comp (fun k ↦ g k.1)
      (fun k ↦ hg k.1)
  have hm : ∀ k : s, AEStronglyMeasurable (fun ω : ℕ → Bool ↦ g k.1 (bernoulliSign (ω k.1)))
      fairBernoulliSeqMeasure := fun k ↦ ((hg k.1).comp ((Measurable.of_discrete
        (f := bernoulliSign)).comp (measurable_pi_apply k.1))).aestronglyMeasurable
  have hprod := hind.integral_fun_prod_eq_prod_integral hm
  have hlhs : (fun ω : ℕ → Bool ↦ ∏ k : s, g k.1 (bernoulliSign (ω k.1))) =
      fun ω ↦ ∏ k ∈ s, g k (bernoulliSign (ω k)) := by
    ext ω
    rw [Finset.univ_eq_attach, Finset.prod_attach s (fun k ↦ g k (bernoulliSign (ω k)))]
  have hrhs : (∏ k : s, ∫ ω, g k.1 (bernoulliSign (ω k.1)) ∂fairBernoulliSeqMeasure) =
      ∏ k ∈ s, ∫ ω, g k (bernoulliSign (ω k)) ∂fairBernoulliSeqMeasure := by
    rw [Finset.univ_eq_attach,
      Finset.prod_attach s (fun k ↦ ∫ ω, g k (bernoulliSign (ω k)) ∂fairBernoulliSeqMeasure)]
  rwa [hlhs, hrhs] at hprod

/-- Closed-form infinite cosine product for `charFun (thinnedBernoulliConvolution p r) ξ` when
$|r| < 1$. -/
theorem charFun_thinnedBernoulliConvolution (p : ℕ → Bool) {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    charFun (thinnedBernoulliConvolution p r) ξ =
      ((∏' n : ℕ, if p n then Real.cos (r ^ n * ξ) else 1 : ℝ) : ℂ) := by
  have hc_hasProd : HasProd (fun n : ℕ ↦ ((if p n then Real.cos (r ^ n * ξ) else 1 : ℝ) : ℂ))
      ((∏' n : ℕ, if p n then Real.cos (r ^ n * ξ) else 1 : ℝ) : ℂ) :=
    (multipliable_cos_thinned p hr ξ).hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have hcf_eq : charFun (thinnedBernoulliConvolution p r) ξ =
      ∫ ω, Complex.exp (((thinnedBernoulliCodingMap p r ω * ξ : ℝ) : ℂ) * Complex.I)
        ∂fairBernoulliSeqMeasure := by
    rw [charFun_apply_real, integral_thinnedBernoulliConvolution p r (by fun_prop)]
    congr 1; ext ω; push_cast; ring_nf
  let F : ℕ → (ℕ → Bool) → ℂ := fun N ω ↦
    Complex.exp ((((∑ n ∈ Finset.range N,
      (if p n then bernoulliSign (ω n) * r ^ n else 0)) * ξ : ℝ) : ℂ) * Complex.I)
  have hF_int : ∀ N : ℕ, ∫ ω, F N ω ∂fairBernoulliSeqMeasure =
      ∏ n ∈ Finset.range N, ((if p n then Real.cos (r ^ n * ξ) else 1 : ℝ) : ℂ) := by
    intro N
    let g : ℕ → ℝ → ℂ := fun n x ↦
      if p n then Complex.exp (((x * (r ^ n * ξ) : ℝ) : ℂ) * Complex.I) else 1
    have hF_prod : ∀ ω, F N ω = ∏ n ∈ Finset.range N, g n (bernoulliSign (ω n)) := fun ω ↦ by
      dsimp [F]
      rw [Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      by_cases hp : p n
      · simp only [g, hp, ↓reduceIte]
        push_cast; ring_nf
      · simp [g, hp]
    simp_rw [hF_prod]
    rw [integral_prod_coord_thinned g fun n ↦ by dsimp [g]; split_ifs <;> fun_prop]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    by_cases hp : p n
    · simp only [g, hp, ↓reduceIte]
      exact integral_bernoulliSign_cexp_thinned n (r ^ n * ξ)
    · simp [g, hp]
  have htend_int : Tendsto (fun N ↦ ∫ ω, F N ω ∂fairBernoulliSeqMeasure) atTop
      (𝓝 (charFun (thinnedBernoulliConvolution p r) ξ)) := by
    rw [hcf_eq]
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun N ↦ ?_)
      ⟨1, Eventually.of_forall fun N ↦ Eventually.of_forall fun ω ↦ ?_⟩
      (Eventually.of_forall fun ω ↦ ?_)
    · dsimp [F]
      have hm2 : Measurable (fun ω : ℕ → Bool ↦ ∑ n ∈ Finset.range N,
          if p n then bernoulliSign (ω n) * r ^ n else 0) := by
        refine Finset.measurable_sum _ fun n _ ↦ ?_
        by_cases hp : p n
        · simp only [hp, ↓reduceIte]
          exact ((Measurable.of_discrete (f := bernoulliSign)).comp
            (measurable_pi_apply n)).mul measurable_const
        · simp [hp]
      exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (hm2.mul measurable_const)).mul measurable_const)).aestronglyMeasurable
    · dsimp [F]; rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal]
    · dsimp [F]
      exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp
        (((summable_thinnedBernoulliCoding p hr ω).hasSum.tendsto_sum_nat).mul_const ξ)).mul_const
        Complex.I)
  exact tendsto_nhds_unique htend_int (by simpa only [hF_int] using hc_hasProd.tendsto_prod_nat)

/-- Pointwise characteristic-function domination: $|\widehat{\mu}_r(\xi)| \le
|\widehat{\mu}_{p, r}(\xi)|$ for every mask `p`, $|r| < 1$, and $\xi \in \mathbb{R}$. -/
theorem norm_charFun_bernoulliConvolution_le_thinned (p : ℕ → Bool) {r : ℝ} (hr : |r| < 1)
    (ξ : ℝ) :
    ‖charFun (bernoulliConvolution r) ξ‖ ≤ ‖charFun (thinnedBernoulliConvolution p r) ξ‖ := by
  rw [charFun_bernoulliConvolution hr ξ, charFun_thinnedBernoulliConvolution p hr ξ,
    Complex.norm_real, Complex.norm_real]
  have h1 : ‖∏' n : ℕ, Real.cos (r ^ n * ξ)‖ = ∏' n : ℕ, ‖Real.cos (r ^ n * ξ)‖ :=
    (multipliable_cos_bernoulli hr ξ).norm_tprod
  have h2 : ‖∏' n : ℕ, (if p n then Real.cos (r ^ n * ξ) else 1)‖ =
      ∏' n : ℕ, ‖if p n then Real.cos (r ^ n * ξ) else 1‖ :=
    (multipliable_cos_thinned p hr ξ).norm_tprod
  rw [h1, h2]
  have ht1 := (multipliable_cos_bernoulli hr ξ).norm.hasProd.tendsto_prod_nat
  have ht2 := (multipliable_cos_thinned p hr ξ).norm.hasProd.tendsto_prod_nat
  refine le_of_tendsto_of_tendsto' ht1 ht2 fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    by_cases hp : p N
    · simp [hp]
    · simpa [hp] using Real.abs_cos_le_one (r ^ N * ξ)

/-- Squared characteristic-function domination: $|\widehat{\mu}_r(\xi)|^2 \le
|\widehat{\mu}_{p, r}(\xi)|^2$. -/
theorem norm_charFun_bernoulliConvolution_sq_le_thinned (p : ℕ → Bool) {r : ℝ} (hr : |r| < 1)
    (ξ : ℝ) :
    ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤
      ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_bernoulliConvolution_le_thinned p hr ξ) 2

/-! ### Section 3: First-Disagreement Partition and Product-Measure Bounds -/

/-- The set of symbol pairs $(\omega_1, \omega_2)$ whose first active disagreement along the mask
`p` occurs at coordinate $j \in \mathbb{N}$. -/
def thinnedDisagreeSet (p : ℕ → Bool) (j : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {q | p j = true ∧ q.1 j ≠ q.2 j ∧ ∀ k < j, p k = true → q.1 k = q.2 k}

/-- Membership characterization of `PaperLib.Dynamics.thinnedDisagreeSet`. -/
lemma mem_thinnedDisagreeSet_iff {p : ℕ → Bool} {j : ℕ} {q : (ℕ → Bool) × (ℕ → Bool)} :
    q ∈ thinnedDisagreeSet p j ↔
      p j = true ∧ q.1 j ≠ q.2 j ∧ ∀ k < j, p k = true → q.1 k = q.2 k := Iff.rfl

/-- Borel measurability of `PaperLib.Dynamics.thinnedDisagreeSet p j`. -/
theorem measurableSet_thinnedDisagreeSet (p : ℕ → Bool) (j : ℕ) :
    MeasurableSet (thinnedDisagreeSet p j) := by
  have heq : thinnedDisagreeSet p j =
      {q : (ℕ → Bool) × (ℕ → Bool) | p j = true} ∩
        {q : (ℕ → Bool) × (ℕ → Bool) | q.1 j ≠ q.2 j} ∩
        ⋂ k ∈ Finset.range j, {q : (ℕ → Bool) × (ℕ → Bool) | p k = true → q.1 k = q.2 k} := by
    ext q
    simp [thinnedDisagreeSet, Finset.mem_range, and_assoc]
  rw [heq]
  have hpj : MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | p j = true} := by
    by_cases h : p j = true <;> simp [h]
  have hne : MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | q.1 j ≠ q.2 j} := by
    have hm : Measurable (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ (q.1 j, q.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    exact hm (MeasurableSet.of_discrete (s := {x : Bool × Bool | x.1 ≠ x.2}))
  refine (hpj.inter hne).inter (Finset.measurableSet_biInter (Finset.range j) fun k _ ↦ ?_)
  have hm : Measurable (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ (q.1 k, q.2 k)) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  exact hm (MeasurableSet.of_discrete (s := {x : Bool × Bool | p k = true → x.1 = x.2}))

/-- Distinct first-disagreement indices define pairwise disjoint sets. -/
theorem pairwise_disjoint_thinnedDisagreeSet (p : ℕ → Bool) :
    Pairwise (Disjoint on thinnedDisagreeSet p) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (thinnedDisagreeSet p i) (thinnedDisagreeSet p j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro q ⟨hpi, hneq, _⟩ ⟨_, _, hagree⟩
    exact hneq (hagree i hij hpi)
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact (hij rfl).elim
  · exact (hlt h).symm

private noncomputable def coinSingleMeasure : Measure Bool :=
  ∑ b : Bool, ENNReal.ofReal (fairCoinWeights b) • Measure.dirac b

private instance instIsProbabilityMeasureCoinSingle : IsProbabilityMeasure coinSingleMeasure := by
  refine ⟨?_⟩
  rw [coinSingleMeasure, Fintype.sum_bool, add_comm]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    fairCoinWeights_apply, ← two_mul]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  norm_num

private lemma coinSingleMeasure_singleton_eq (a : Bool) :
    coinSingleMeasure ({a} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
  rw [coinSingleMeasure, Fintype.sum_bool, add_comm]
  have h0 : MeasurableSet ({a} : Set Bool) := MeasurableSet.singleton a
  cases a <;> simp [Measure.dirac_apply' _ h0, ENNReal.ofReal_inv_of_pos zero_lt_two]

private lemma fairBernoulliSeqMeasure_prod_eqOn_finset (s : Finset ℕ) :
    (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
        {q : (ℕ → Bool) × (ℕ → Bool) | ∀ k ∈ s, q.1 k = q.2 k} =
      (2 : ℝ≥0∞)⁻¹ ^ s.card := by
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) := {q | ∀ k ∈ s, q.1 k = q.2 k}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ k ∈ s, {q : (ℕ → Bool) × (ℕ → Bool) | q.1 k = q.2 k} by
      ext q; simp [S]]
    refine Finset.measurableSet_biInter s fun k _ ↦ ?_
    have hm : Measurable (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ (q.1 k, q.2 k)) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    exact hm (MeasurableSet.of_discrete (s := {x : Bool × Bool | x.1 = x.2}))
  rw [Measure.prod_apply hS_meas]
  have hslice : ∀ ω₁ : ℕ → Bool,
      fairBernoulliSeqMeasure (Prod.mk ω₁ ⁻¹' S) = (2 : ℝ≥0∞)⁻¹ ^ s.card := by
    intro ω₁
    have hpre : Prod.mk ω₁ ⁻¹' S = Set.pi (s : Set ℕ) (fun k ↦ {ω₁ k}) := by
      ext ω₂
      simp [S, Set.mem_pi, eq_comm]
    have hmeas_eq :
        fairBernoulliSeqMeasure = Measure.infinitePi (fun _ : ℕ ↦ coinSingleMeasure) := by
      rw [fairBernoulliSeqMeasure_def, bernoulliSymMeasure_def]
      rfl
    rw [hpre, hmeas_eq,
      Measure.infinitePi_pi _ (fun k _ ↦ MeasurableSet.singleton (ω₁ k))]
    have hprod : (∏ k ∈ s, coinSingleMeasure {ω₁ k}) = ∏ _k ∈ s, (2 : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun k _ ↦ coinSingleMeasure_singleton_eq (ω₁ k)
    rw [hprod, Finset.prod_const]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

/-- When `p` is true at infinitely many indices, the complement of $\bigcup_j D_j(p)$ is null
under `fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure`. -/
theorem fairBernoulliSeqMeasure_prod_compl_iUnion_thinnedDisagreeSet_eq_zero {p : ℕ → Bool}
    (hinf : ∀ N : ℕ, ∃ j ≥ N, p j = true) :
    (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
        (⋃ j : ℕ, thinnedDisagreeSet p j)ᶜ = 0 := by
  classical
  have hsub : (⋃ j : ℕ, thinnedDisagreeSet p j)ᶜ ⊆
      {q : (ℕ → Bool) × (ℕ → Bool) | ∀ k : ℕ, p k = true → q.1 k = q.2 k} := by
    intro q hq k hpk
    by_contra hne
    have hex : ∃ j : ℕ, p j = true ∧ q.1 j ≠ q.2 j := ⟨k, hpk, hne⟩
    let j₀ : ℕ := Nat.find hex
    have hj₀ := Nat.find_spec hex
    have hmin : ∀ m < j₀, p m = true → q.1 m = q.2 m := fun m hm hpm ↦ by
      by_contra hm_ne
      exact Nat.find_min hex hm ⟨hpm, hm_ne⟩
    exact hq (Set.mem_iUnion.mpr ⟨j₀, hj₀.1, hj₀.2, hmin⟩)
  have hle : ∀ N : ℕ,
      (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
          (⋃ j : ℕ, thinnedDisagreeSet p j)ᶜ ≤ (2 : ℝ≥0∞)⁻¹ ^ N := by
    intro N
    have hex_fin : ∃ s : Finset ℕ, s.card = N ∧ ∀ k ∈ s, p k = true := by
      induction N with
      | zero => exact ⟨∅, rfl, fun _ h ↦ by simp at h⟩
      | succ n ih =>
        obtain ⟨s, hs_card, hs_p⟩ := ih
        let M : ℕ := s.sup id + 1
        obtain ⟨j, hjM, hpj⟩ := hinf M
        have hj_not : j ∉ s := fun hjs ↦ by
          have h1 : j ≤ s.sup id := Finset.le_sup (f := id) hjs
          omega
        refine ⟨insert j s, by simp [hs_card, hj_not], fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact hpj
        · exact hs_p k hks
    obtain ⟨s, hs_card, hs_p⟩ := hex_fin
    calc (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
          (⋃ j : ℕ, thinnedDisagreeSet p j)ᶜ
        ≤ (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
            {q : (ℕ → Bool) × (ℕ → Bool) | ∀ k : ℕ, p k = true → q.1 k = q.2 k} :=
          measure_mono hsub
      _ ≤ (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
            {q : (ℕ → Bool) × (ℕ → Bool) | ∀ k ∈ s, q.1 k = q.2 k} :=
          measure_mono fun q hq k hk ↦ hq k (hs_p k hk)
      _ = (2 : ℝ≥0∞)⁻¹ ^ N := by rw [fairBernoulliSeqMeasure_prod_eqOn_finset s, hs_card]
  have htend : Tendsto (fun N : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

/-- Upper bound on the product measure of `PaperLib.Dynamics.thinnedDisagreeSet p j`. -/
theorem fairBernoulliSeqMeasure_prod_thinnedDisagreeSet_le (p : ℕ → Bool) (j : ℕ) :
    (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure) (thinnedDisagreeSet p j) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ((Finset.range j).filter (fun k ↦ p k)).card := by
  let s : Finset ℕ := (Finset.range j).filter (fun k ↦ p k)
  calc (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure) (thinnedDisagreeSet p j)
      ≤ (fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure)
          {q : (ℕ → Bool) × (ℕ → Bool) | ∀ k ∈ s, q.1 k = q.2 k} := by
        refine measure_mono fun q hq k hk ↦ ?_
        simp only [s, Finset.mem_filter, Finset.mem_range] at hk
        exact hq.2.2 k hk.1 hk.2
    _ = (2 : ℝ≥0∞)⁻¹ ^ s.card := fairBernoulliSeqMeasure_prod_eqOn_finset s

/-- The first-disagreement sign $s_j(\omega_1, \omega_2) = (\varepsilon(\omega_{1,j}) -
\varepsilon(\omega_{2,j})) / 2 \in \{-1, 0, +1\}$. -/
noncomputable def thinnedDisagreeSign (ω₁ ω₂ : ℕ → Bool) (j : ℕ) : ℝ :=
  (bernoulliSign (ω₁ j) - bernoulliSign (ω₂ j)) / 2

/-- Definitional equation for `PaperLib.Dynamics.thinnedDisagreeSign`. -/
lemma thinnedDisagreeSign_def (ω₁ ω₂ : ℕ → Bool) (j : ℕ) :
    thinnedDisagreeSign ω₁ ω₂ j = (bernoulliSign (ω₁ j) - bernoulliSign (ω₂ j)) / 2 := by rfl

/-- Diagonal vanishing of `PaperLib.Dynamics.thinnedDisagreeSign`. -/
@[simp]
lemma thinnedDisagreeSign_self (ω : ℕ → Bool) (j : ℕ) :
    thinnedDisagreeSign ω ω j = 0 := by
  simp [thinnedDisagreeSign_def]

/-- On `PaperLib.Dynamics.thinnedDisagreeSet p j`, `thinnedDisagreeSign` takes values in
$\{-1, +1\}$. -/
lemma thinnedDisagreeSign_sq_eq_one {p : ℕ → Bool} {j : ℕ} {q : (ℕ → Bool) × (ℕ → Bool)}
    (hq : q ∈ thinnedDisagreeSet p j) :
    thinnedDisagreeSign q.1 q.2 j ^ 2 = 1 := by
  have hne : q.1 j ≠ q.2 j := hq.2.1
  rw [thinnedDisagreeSign_def]
  cases h1 : q.1 j <;> cases h2 : q.2 j
  · exact (hne (h1.trans h2.symm)).elim
  · simp only [bernoulliSign_false, bernoulliSign_true]; norm_num
  · simp only [bernoulliSign_false, bernoulliSign_true]; norm_num
  · exact (hne (h1.trans h2.symm)).elim

/-- Normalized tail coefficient $c_k \in \{-1, 0, +1\}$ arising in the first-disagreement
factorization of $X_p(r, \omega_1) - X_p(r, \omega_2)$. -/
noncomputable def thinnedDisagreeCoeff (p : ℕ → Bool) (ω₁ ω₂ : ℕ → Bool) (j k : ℕ) : ℝ :=
  if p (j + k) then
    thinnedDisagreeSign ω₁ ω₂ j * ((bernoulliSign (ω₁ (j + k)) - bernoulliSign (ω₂ (j + k))) / 2)
  else 0

/-- Definitional equation for `PaperLib.Dynamics.thinnedDisagreeCoeff`. -/
lemma thinnedDisagreeCoeff_def (p : ℕ → Bool) (ω₁ ω₂ : ℕ → Bool) (j k : ℕ) :
    thinnedDisagreeCoeff p ω₁ ω₂ j k =
      if p (j + k) then
        thinnedDisagreeSign ω₁ ω₂ j *
          ((bernoulliSign (ω₁ (j + k)) - bernoulliSign (ω₂ (j + k))) / 2)
      else 0 := by rfl

/-- Diagonal vanishing of `PaperLib.Dynamics.thinnedDisagreeCoeff`. -/
@[simp]
lemma thinnedDisagreeCoeff_self (p : ℕ → Bool) (ω : ℕ → Bool) (j k : ℕ) :
    thinnedDisagreeCoeff p ω ω j k = 0 := by
  simp [thinnedDisagreeCoeff_def]

/-- Uniform coefficient bound $|c_k| \le 1$ for `PaperLib.Dynamics.thinnedDisagreeCoeff`. -/
lemma abs_thinnedDisagreeCoeff_le_one (p : ℕ → Bool) (ω₁ ω₂ : ℕ → Bool) (j k : ℕ) :
    |thinnedDisagreeCoeff p ω₁ ω₂ j k| ≤ 1 := by
  rw [thinnedDisagreeCoeff_def]
  by_cases hp : p (j + k)
  · simp only [hp, ↓reduceIte, thinnedDisagreeSign_def]
    cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> cases h3 : ω₁ (j + k) <;> cases h4 : ω₂ (j + k) <;>
      simp only [bernoulliSign_false, bernoulliSign_true] <;> norm_num
  · simp [hp]

/-- Vanishing of `PaperLib.Dynamics.thinnedDisagreeCoeff` at inactive shifted coordinates. -/
lemma thinnedDisagreeCoeff_eq_zero_of_false {p : ℕ → Bool} {ω₁ ω₂ : ℕ → Bool} {j k : ℕ}
    (hp : p (j + k) = false) :
    thinnedDisagreeCoeff p ω₁ ω₂ j k = 0 := by
  simp [thinnedDisagreeCoeff_def, hp]

/-- Exact first-disagreement factorization of $X_p(r, \omega_1) - X_p(r, \omega_2)$ on
`PaperLib.Dynamics.thinnedDisagreeSet p j` for $|r| < 1$. -/
theorem thinnedBernoulliCodingMap_sub_of_mem_thinnedDisagreeSet {p : ℕ → Bool} {j : ℕ}
    {q : (ℕ → Bool) × (ℕ → Bool)} (hq : q ∈ thinnedDisagreeSet p j) {r : ℝ} (hr : |r| < 1) :
    thinnedBernoulliCodingMap p r q.1 - thinnedBernoulliCodingMap p r q.2 =
      2 * thinnedDisagreeSign q.1 q.2 j * r ^ j *
        (1 + ∑' n : ℕ, thinnedDisagreeCoeff p q.1 q.2 j (n + 1) * r ^ (n + 1)) := by
  have hs1 := summable_thinnedBernoulliCoding p hr q.1
  have hs2 := summable_thinnedBernoulliCoding p hr q.2
  have hsub := hs1.sub hs2
  rw [thinnedBernoulliCodingMap_def, thinnedBernoulliCodingMap_def, ← hs1.tsum_sub hs2]
  rw [← hsub.sum_add_tsum_nat_add (j + 1)]
  have hprefix : (∑ n ∈ Finset.range (j + 1),
      ((if p n then bernoulliSign (q.1 n) * r ^ n else 0) -
        (if p n then bernoulliSign (q.2 n) * r ^ n else 0))) =
      2 * thinnedDisagreeSign q.1 q.2 j * r ^ j := by
    rw [Finset.sum_range_succ]
    have hzero : (∑ n ∈ Finset.range j,
        ((if p n then bernoulliSign (q.1 n) * r ^ n else 0) -
          (if p n then bernoulliSign (q.2 n) * r ^ n else 0))) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      by_cases hpn : p n
      · have heq := hq.2.2 n (Finset.mem_range.mp hn) hpn
        simp [hpn, heq]
      · simp [hpn]
    rw [hzero, zero_add]
    simp only [hq.1, ↓reduceIte, thinnedDisagreeSign_def]
    ring
  have htail : (∑' n : ℕ,
      ((if p (n + (j + 1)) then bernoulliSign (q.1 (n + (j + 1))) * r ^ (n + (j + 1)) else 0) -
        (if p (n + (j + 1)) then
          bernoulliSign (q.2 (n + (j + 1))) * r ^ (n + (j + 1)) else 0))) =
      2 * thinnedDisagreeSign q.1 q.2 j * r ^ j *
        ∑' n : ℕ, thinnedDisagreeCoeff p q.1 q.2 j (n + 1) * r ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hidx : n + (j + 1) = j + (n + 1) := by omega
    rw [hidx, thinnedDisagreeCoeff_def]
    by_cases hp : p (j + (n + 1))
    · simp only [hp, ↓reduceIte]
      have hsq : thinnedDisagreeSign q.1 q.2 j * thinnedDisagreeSign q.1 q.2 j = 1 := by
        simpa [sq] using thinnedDisagreeSign_sq_eq_one hq
      have hpow : r ^ (j + (n + 1)) = r ^ j * r ^ (n + 1) := pow_add r j (n + 1)
      rw [hpow]
      linear_combination (bernoulliSign (q.1 (j + (n + 1))) - bernoulliSign (q.2 (j + (n + 1)))) *
        r ^ j * r ^ (n + 1) * hsq.symm
    · simp [hp]
  rw [hprefix, htail, mul_add, mul_one]

/-- Periodic mask count lower bound: if $p$ has period $P$ with $K$ active residues in
`Finset.range P`, then at least $K \lfloor j / P \rfloor$ coordinates below $j$ are active. -/
theorem card_filter_periodic_ge {p : ℕ → Bool} {P : ℕ}
    (hper : ∀ n : ℕ, p (n + P) = p n) (j : ℕ) :
    ((Finset.range P).filter (fun i ↦ p i)).card * (j / P) ≤
      ((Finset.range j).filter (fun k ↦ p k)).card := by
  let K : ℕ := ((Finset.range P).filter (fun i ↦ p i)).card
  have hper_m : ∀ q i : ℕ, p (P * q + i) = p i := fun q i ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_assoc, add_comm P i, ← add_assoc, hper, ih]
  have hmul : ∀ m : ℕ, ((Finset.range (P * m)).filter (fun k ↦ p k)).card = K * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.card_filter, Nat.mul_succ, Finset.sum_range_add]
      have h1 : (∑ x ∈ Finset.range (P * m), if p x = true then 1 else 0) = K * m := by
        rw [← Finset.card_filter]
        exact ih
      have h2 : (∑ x ∈ Finset.range P, if p (P * m + x) = true then 1 else 0) = K := by
        dsimp [K]
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hper_m m x]
      rw [h1, h2, Nat.mul_succ]
  calc K * (j / P)
      = ((Finset.range (P * (j / P))).filter (fun k ↦ p k)).card := (hmul (j / P)).symm
    _ ≤ ((Finset.range j).filter (fun k ↦ p k)).card := by
        refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ?_))
        exact Nat.mul_div_le j P

end PaperLib.Dynamics
