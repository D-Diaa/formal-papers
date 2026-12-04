module

public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import PaperLib.Probability.LargeDeviations.QuadraticRate
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Variance
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Euclidean Moderate Deviation Principle (Dembo–Zeitouni Theorem 3.7.1)

Moderate deviation principles on finite-dimensional real inner product spaces `E` at subexponential
diverging speeds `a : ℕ → ℝ` satisfying `a n → +∞` and `a n / (n + 1) → 0`:

1. **Upper bound and exponential tightness**: non-asymptotic Chernoff bound for
   `scaledSampleMean a n`, compact-set upper bound `limsup_scaledSampleMean_isCompact_le`, and
   `isExponentiallyTight_scaledSampleMean`.
2. **Lower bound and full LDP**: tilted second-moment Chebyshev localization
   (`tilted_scaledBall_lower_bound`), open-set lower bound `le_liminf_scaledSampleMean_isOpen`,
   `hasWeakLDP_scaledSampleMean`, centered `hasLDP_scaledSampleMean`, arbitrary-mean
   `hasLDP_scaledSampleMean_sub_integral`, i.i.d. sequence `hasLDP_scaledSampleMean_of_iIndepFun`,
   and `EuclideanSpace ℝ (Fin d)` specialization `hasLDP_mvScaledMean`.
3. **Witnesses**: positive witness for standard Gaussian on `EuclideanSpace ℝ (Fin 1)` at speed
   `a n = Real.sqrt (n + 1)`, and negative exponential-moment witness for the Cauchy law.

## Main declarations

- `ProbabilityTheory.limsup_scaledSampleMean_isCompact_le`,
  `ProbabilityTheory.isExponentiallyTight_scaledSampleMean`,
  `ProbabilityTheory.le_liminf_scaledSampleMean_isOpen`,
  `ProbabilityTheory.hasWeakLDP_scaledSampleMean`
- `ProbabilityTheory.hasLDP_scaledSampleMean`,
  `ProbabilityTheory.hasLDP_scaledSampleMean_sub_integral`,
  `ProbabilityTheory.hasLDP_scaledSampleMean_of_iIndepFun`,
  `ProbabilityTheory.hasLDP_mvScaledMean`
- `ProbabilityTheory.hasLDP_mvScaledMean_gaussianReal`,
  `ProbabilityTheory.not_zero_mem_interior_integrableExp_cauchyMeasure`
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section EuclideanMDP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Non-asymptotic Chernoff bound for `scaledSampleMean a n`. -/
private theorem prob_scaledSampleMean_inner_ge_le {μ : Measure E} [IsProbabilityMeasure μ]
    {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) {θ : E}
    (hθ : Integrable (fun y : E ↦ Real.exp (Real.sqrt (a n / (n + 1 : ℝ)) * ⟪θ, y⟫_ℝ)) μ)
    (c : ℝ) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)) {y | c ≤ ⟪θ, y⟫_ℝ} ≤
      ENNReal.ofReal (Real.exp (-a n * c +
        (n + 1 : ℝ) * Real.log (∫ y : E,
          Real.exp (Real.sqrt (a n / (n + 1 : ℝ)) * ⟪θ, y⟫_ℝ) ∂μ))) := by
  have hmeas : MeasurableSet {y : E | c ≤ ⟪θ, y⟫_ℝ} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [Measure.map_apply (measurable_scaledSampleMean a n) hmeas]
  let Q := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let A := scaledSampleMean a n ⁻¹' {y | c ≤ ⟪θ, y⟫_ℝ}
  let εn : ℝ := Real.sqrt (a n / (n + 1 : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hZ_pos : 0 < ∫ y : E, Real.exp (εn * ⟪θ, y⟫_ℝ) ∂μ := integral_exp_pos hθ
  have hmarkov : ENNReal.ofReal (Real.exp (a n * c)) * Q A ≤
      ENNReal.ofReal (Real.exp ((n + 1 : ℝ) *
        Real.log (∫ y : E, Real.exp (εn * ⟪θ, y⟫_ℝ) ∂μ))) := by
    calc ENNReal.ofReal (Real.exp (a n * c)) * Q A
        = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (a n * c)) ∂Q := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in A, ∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (εn * ⟪θ, y i⟫_ℝ)) ∂Q :=
          setLIntegral_mono' (measurable_scaledSampleMean a n hmeas) fun y hy ↦ by
            rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hy' : c ≤ Real.sqrt ((n + 1 : ℝ) / a n) *
                (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), ⟪θ, y i⟫_ℝ) := by
              simpa [A, inner_scaledSampleMean] using hy
            have hscale : a n * Real.sqrt ((n + 1 : ℝ) / a n) * ((n + 1 : ℝ))⁻¹ = εn := by
              have h1 : 0 ≤ a n * Real.sqrt ((n + 1 : ℝ) / a n) * ((n + 1 : ℝ))⁻¹ := by
                positivity
              rw [← Real.sqrt_sq h1]
              congr 1
              rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le ha.le)]
              field_simp [ha.ne', hn_pos.ne']
            have hmul : a n * c ≤ a n * (Real.sqrt ((n + 1 : ℝ) / a n) *
                (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), ⟪θ, y i⟫_ℝ)) :=
              mul_le_mul_of_nonneg_left hy' ha.le
            rw [← Finset.mul_sum]
            calc a n * c ≤ (a n * Real.sqrt ((n + 1 : ℝ) / a n) * ((n + 1 : ℝ))⁻¹) *
                  ∑ i : Fin (n + 1), ⟪θ, y i⟫_ℝ := by nlinarith
              _ = εn * ∑ i : Fin (n + 1), ⟪θ, y i⟫_ℝ := by rw [hscale]
      _ ≤ ∫⁻ y, ∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (εn * ⟪θ, y i⟫_ℝ)) ∂Q :=
          setLIntegral_le_lintegral A _
      _ = ENNReal.ofReal
            (Real.exp ((n + 1 : ℝ) * Real.log (∫ y : E, Real.exp (εn * ⟪θ, y⟫_ℝ) ∂μ))) := by
          have hmeas_f : ∀ _i : Fin (n + 1),
              AEMeasurable (fun u : E ↦ ENNReal.ofReal (Real.exp (εn * ⟪θ, u⟫_ℝ))) μ :=
            fun _ ↦ (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
              (by fun_prop : Continuous fun u : E ↦ εn * ⟪θ, u⟫_ℝ))).measurable.aemeasurable
          dsimp only [Q]
          rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin (n + 1) ↦ μ) hmeas_f,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ofReal_integral_eq_lintegral_ofReal hθ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
          congr 1; conv_lhs => rw [← Real.exp_log hZ_pos, ← Real.exp_nat_mul]
          simp only [Nat.cast_add, Nat.cast_one]
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top]
  refine hmarkov.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

private lemma limsup_scaledSampleMean_inner_ge_le {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0))
    (θ : E) (c : ℝ) :
    limsup (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
      ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n))
        {y | c ≤ ⟪θ, y⟫_ℝ})) atTop ≤
      -((c - (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ] : ℝ) : EReal) := by
  let ε : ℕ → ℝ := fun n ↦ Real.sqrt (a n / (n + 1 : ℝ))
  have ha_pos : ∀ᶠ n in atTop, 0 < a n := ha_top.eventually_gt_atTop 0
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n :=
    ha_pos.mono fun n hn ↦ Real.sqrt_pos.mpr (div_pos hn (by positivity))
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ha_div
  have hev_le : ∀ᶠ n in atTop, |ε n| * ‖θ‖ ≤ r₀ := by
    have hnorm : Tendsto (fun n ↦ |ε n| * ‖θ‖) atTop (𝓝 0) := by
      simpa using hε0.abs.mul_const ‖θ‖
    exact hnorm.eventually_le_const hr₀
  have hcgf : Tendsto (fun n : ℕ ↦
      Real.log (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) / (ε n) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ])) :=
    tendsto_cgf_div_sq hmean hμ hr₀ hsq hexp hε_pos hε0 θ
  have hbound : ∀ᶠ n in atTop,
      ((invSpeed a n : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n))
          {y | c ≤ ⟪θ, y⟫_ℝ}) ≤
        ((-(c - Real.log (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) / (ε n) ^ 2) : ℝ) : EReal) := by
    filter_upwards [ha_pos, hev_le] with n hn_pos hn_le
    have hθn : Integrable (fun y : E ↦ Real.exp (ε n * ⟪θ, y⟫_ℝ)) μ := by
      have hnorm_le : ‖ε n • θ‖ ≤ r₀ := by rw [norm_smul, Real.norm_eq_abs]; exact hn_le
      simpa [inner_smul_left] using integrable_exp_of_norm_le hexp hnorm_le
    have hlog := ENNReal.log_monotone (prob_scaledSampleMean_inner_ge_le hn_pos hθn c)
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    rw [invSpeed_mul_log_eq_of_pos hn_pos]
    refine (mul_le_mul_of_nonneg_left hlog
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))).trans_eq ?_
    rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have hε_sq : (ε n) ^ 2 = a n / (n + 1 : ℝ) :=
      Real.sq_sqrt (div_nonneg hn_pos.le (by positivity))
    have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hε_sq]
    field_simp [hn_pos.ne', hn_ne]
    ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ((-(c - Real.log (∫ y : E, Real.exp (ε n * ⟪θ, y⟫_ℝ) ∂μ) / (ε n) ^ 2) : ℝ) : EReal)) atTop
      (𝓝 (-((c - (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ] : ℝ) : EReal))) := by
    rw [← EReal.coe_neg]
    exact EReal.tendsto_coe.mpr (tendsto_const_nhds.sub hcgf).neg
  exact (limsup_le_limsup hbound).trans_eq hlim_rhs.limsup_eq

private lemma memLp_two_of_integrable_exp_mul_norm {μ : Measure E} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ) :
    MemLp id 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  refine (hsq.const_mul 1).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (mul_nonneg hr₀.le (norm_nonneg y)))

/-- Compact-set moderate deviation upper bound on finite-dimensional inner product spaces. -/
theorem limsup_scaledSampleMean_isCompact_le {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0)
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
      ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)) K)) atTop ≤
      -(↑(⨅ x ∈ K, quadraticRate μ x) : EReal) := by
  obtain ⟨r₀, hr₀, _, hexp, _, hsq⟩ := integrable_exp_mul_norm_of_zero_mem_interior h0
  have hμ : MemLp id 2 μ := memLp_two_of_integrable_exp_mul_norm hr₀ hsq
  let ν : ℕ → Measure E := fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaledSampleMean a n).aemeasurable).mpr
      inferInstance
  rw [← sInf_image]
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzneg
  · exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (invSpeed a n).coe_nonneg)
        (ENNReal.log_le_zero_iff.mpr (prob_le_one (μ := ν n))))).trans (EReal.coe_nonneg.mpr hz0)
  · let α : ℝ := -z; have hα_pos : 0 < α := neg_pos.mpr hzneg
    have hα_lt : ENNReal.ofReal α < sInf (quadraticRate μ '' K) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hα_pos.le]
      exact EReal.neg_lt_neg_iff.mp (by simpa [α, EReal.coe_neg] using hz)
    have hex (x : E) (hx : x ∈ K) :
        ∃ θ : E, α < ⟪θ, x⟫_ℝ - (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ, y⟫_ℝ; μ] := by
      have hlt :=
        lt_iSup_iff.mp (quadraticRate_def μ x ▸ hα_lt.trans_le (sInf_le (mem_image_of_mem _ hx)))
      obtain ⟨θ, hθ⟩ := hlt
      exact ⟨θ, by_contra fun hle ↦ hθ.not_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hle))⟩
    classical
    choose θ hθ_gt using hex
    let U : E → Set E := fun x ↦
      if hx : x ∈ K then
        {y | α < ⟪θ x hx, y⟫_ℝ - (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ x hx, u⟫_ℝ; μ]}
      else ∅
    have hU_open (x : E) : IsOpen (U x) := by
      dsimp only [U]; split_ifs
      · exact isOpen_lt continuous_const
          ((continuous_const.inner continuous_id).sub continuous_const)
      · exact isOpen_empty
    obtain ⟨t, htK, ht_fin, ht_cover⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hU_open x)
      fun x hx ↦ mem_biUnion hx (by simp only [U, dite_eq_left hx, mem_ofPred_eq]; exact hθ_gt x hx)
    have hbi := limsup_mul_log_measure_biUnion_finset (tendsto_invSpeed_zero ha_top)
      (eventually_invSpeed_pos ha_top) ν ht_fin.toFinset U
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (by simpa using ht_cover)))
      (EReal.coe_nonneg.mpr (invSpeed a n).coe_nonneg))).trans
      (hbi.le.trans (Finset.sup_le fun x hx ↦ ?_))
    have hxK : x ∈ K := htK (ht_fin.mem_toFinset.mp hx)
    have hsub : U x ⊆
        {y : E | α + (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ x hxK, u⟫_ℝ; μ] ≤ ⟪θ x hxK, y⟫_ℝ} := by
      intro y hy
      simp only [U, dite_eq_left hxK, mem_ofPred_eq] at hy
      change α + (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ x hxK, u⟫_ℝ; μ] ≤ ⟪θ x hxK, y⟫_ℝ; linarith
    have hsimp : -((α + (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ x hxK, u⟫_ℝ; μ] -
        (1 / 2 : ℝ) * Var[fun u ↦ ⟪θ x hxK, u⟫_ℝ; μ] : ℝ) : EReal) = (z : EReal) := by
      rw [add_sub_cancel_right, ← EReal.coe_neg]; simp [α]
    exact (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub))
      (EReal.coe_nonneg.mpr (invSpeed a n).coe_nonneg))).trans
      ((limsup_scaledSampleMean_inner_ge_le hmean hμ hr₀ hsq hexp ha_top ha_div
        (θ x hxK) _).trans_eq hsimp)

/-- Exponential tightness of `scaledSampleMean a n` on finite-dimensional inner product spaces. -/
theorem isExponentiallyTight_scaledSampleMean {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0)
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    IsExponentiallyTight atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)) := by
  obtain ⟨r₀, hr₀, _, hexp, _, hsq⟩ := integrable_exp_mul_norm_of_zero_mem_interior h0
  have hμ : MemLp id 2 μ := memLp_two_of_integrable_exp_mul_norm hr₀ hsq
  rw [isExponentiallyTight_def]
  let ν : ℕ → Measure E := fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  intro M
  let C : ℝ := ∑ i : Fin d, Var[fun y ↦ ⟪b i, y⟫_ℝ; μ]
  let L : ℝ := (M : ℝ) + 1 + (1 / 2 : ℝ) * C
  let R : ℝ := (d : ℝ) * L
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  let A : Fin d ⊕ Fin d → Set E
    | Sum.inl i => {y | L ≤ ⟪b i, y⟫_ℝ}
    | Sum.inr i => {y | L ≤ ⟪-b i, y⟫_ℝ}
  have hsub : (Metric.closedBall (0 : E) R)ᶜ ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)), A s := fun y hy ↦ by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hnorm_le : ‖y‖ ≤ ∑ i : Fin d, |⟪b i, y⟫_ℝ| := by
      refine (sq_le_sq₀ (norm_nonneg y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
      calc ‖y‖ ^ 2 = ∑ i : Fin d, ‖⟪b i, y⟫_ℝ‖ ^ 2 := by rw [← b.sum_sq_norm_inner_right]
        _ = ∑ i : Fin d, |⟪b i, y⟫_ℝ| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ (∑ i : Fin d, |⟪b i, y⟫_ℝ|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨i, hi⟩ : ∃ i : Fin d, L < |⟪b i, y⟫_ℝ| := by
      by_contra hall; push Not at hall
      exact hy.not_ge (hnorm_le.trans ((Finset.sum_le_sum fun i _ ↦ hall i).trans_eq (by simp [R])))
    rcases le_total 0 ⟪b i, y⟫_ℝ with hyi | hyi
    · refine mem_biUnion (Finset.mem_univ (Sum.inl i)) ?_
      simp only [A, mem_ofPred_eq]; rw [abs_of_nonneg hyi] at hi; exact hi.le
    · refine mem_biUnion (Finset.mem_univ (Sum.inr i)) ?_
      simp only [A, mem_ofPred_eq, inner_neg_left]; rw [abs_of_nonpos hyi] at hi; exact hi.le
  have hbi := limsup_mul_log_measure_biUnion_finset (tendsto_invSpeed_zero ha_top)
    (eventually_invSpeed_pos ha_top) ν Finset.univ A
  refine lt_of_le_of_lt ((limsup_le_limsup (Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (EReal.coe_nonneg.mpr (invSpeed a n).coe_nonneg))).trans (hbi.le.trans ?_)) (by
    rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith) :
      ((-((M : ℝ) + 1) : ℝ) : EReal) < -((M : ℝ) : EReal))
  refine Finset.sup_le fun s _ ↦ ?_
  cases s with
  | inl i =>
    refine (limsup_scaledSampleMean_inner_ge_le hmean hμ hr₀ hsq hexp ha_top ha_div (b i) L).trans
      ?_
    rw [← EReal.coe_neg]; refine EReal.coe_le_coe_iff.mpr ?_
    have hle : Var[fun y ↦ ⟪b i, y⟫_ℝ; μ] ≤ C :=
      Finset.single_le_sum (fun j _ ↦ variance_nonneg (fun y ↦ ⟪b j, y⟫_ℝ) μ) (Finset.mem_univ i)
    dsimp only [L]; linarith
  | inr i =>
    refine (limsup_scaledSampleMean_inner_ge_le hmean hμ hr₀ hsq hexp ha_top ha_div (-b i) L).trans
      ?_
    rw [← EReal.coe_neg]; refine EReal.coe_le_coe_iff.mpr ?_
    have hvar_neg : Var[fun y ↦ ⟪-b i, y⟫_ℝ; μ] = Var[fun y ↦ ⟪b i, y⟫_ℝ; μ] := by
      simp_rw [inner_neg_left]; exact variance_fun_neg
    have hle : Var[fun y ↦ ⟪b i, y⟫_ℝ; μ] ≤ C :=
      Finset.single_le_sum (fun j _ ↦ variance_nonneg (fun y ↦ ⟪b j, y⟫_ℝ) μ) (Finset.mem_univ i)
    rw [hvar_neg]; dsimp only [L]; linarith

private lemma tilted_scaledBall_lower_bound {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0) (hμ : MemLp id 2 μ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlin : Integrable (fun y : E ↦ ‖y‖ * Real.exp (r₀ * ‖y‖)) μ)
    (hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖)) μ)
    (hexp : Integrable (fun y : E ↦ Real.exp (r₀ * ‖y‖)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0))
    {x : E} (hx : quadraticRate μ x < ∞) {δ : ℝ} (hδ : 0 < δ) :
    -(quadraticRate μ x : EReal) ≤
      liminf (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n))
          (Metric.ball x δ))) atTop := by
  obtain ⟨θ₀, hcov, hrate⟩ := exists_dual_eq_and_quadraticRate_eq hmean hμ hx
  let I₀ : ℝ := (1 / 2 : ℝ) * ⟪θ₀, x⟫_ℝ
  have hI₀_nn : 0 ≤ I₀ := by
    have hT : ⟪covarianceOperator μ θ₀, θ₀⟫_ℝ = ⟪θ₀, x⟫_ℝ := by
      rw [covarianceOperator_apply hμ θ₀, hcov, real_inner_comm]
    have hnn := hT ▸ isPositive_covarianceOperator.inner_nonneg_left θ₀
    exact mul_nonneg (by positivity) hnn
  have hrate_eq : -(quadraticRate μ x : EReal) = ((-I₀ : ℝ) : EReal) := by
    rw [hrate, EReal.coe_ennreal_ofReal, max_eq_left hI₀_nn, EReal.coe_neg]
  rw [hrate_eq]
  let L := liminf (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
    ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n))
      (Metric.ball x δ))) atTop
  suffices hforall : ∀ r : ℝ, r < -I₀ → (r : EReal) ≤ L by
    by_contra! hlt
    change L < ((-I₀ : ℝ) : EReal) at hlt
    have hL_ne_top : L ≠ ⊤ := hlt.ne_top
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have h0 := hforall (-I₀ - 1) (by linarith)
      rw [hbot] at h0
      exact not_lt.mpr h0 (EReal.bot_lt_coe _)
    have hL_coe : L = (L.toReal : EReal) := (EReal.coe_toReal hL_ne_top hL_ne_bot).symm
    have hlt_real : L.toReal < -I₀ := EReal.coe_lt_coe_iff.mp (hL_coe ▸ hlt)
    have hle := hforall ((L.toReal - I₀) / 2) (by linarith)
    have hle_real : (L.toReal - I₀) / 2 ≤ L.toReal := EReal.coe_le_coe_iff.mp (hL_coe ▸ hle)
    linarith
  intro r hr
  let η : ℝ := (-I₀ - r) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let ρ : ℝ := min δ (η / (2 * (‖θ₀‖ + 1)))
  have hρ_pos : 0 < ρ := lt_min hδ (by positivity)
  have hρ_le_δ : ρ ≤ δ := min_le_left _ _
  have hθρ_le : ‖θ₀‖ * ρ ≤ η / 2 := by
    have h1 : ρ ≤ η / (2 * (‖θ₀‖ + 1)) := min_le_right _ _
    calc ‖θ₀‖ * ρ ≤ ‖θ₀‖ * (η / (2 * (‖θ₀‖ + 1))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (η / 2) * (‖θ₀‖ / (‖θ₀‖ + 1)) := by field_simp
      _ ≤ (η / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith [norm_nonneg θ₀]
      _ = η / 2 := mul_one _
  let ε : ℕ → ℝ := fun n ↦ Real.sqrt (a n / (n + 1 : ℝ))
  have ha_pos : ∀ᶠ n in atTop, 0 < a n := ha_top.eventually_gt_atTop 0
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n :=
    ha_pos.mono fun n hn ↦ Real.sqrt_pos.mpr (div_pos hn (by positivity))
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ha_div
  have hev_le : ∀ᶠ n in atTop, |ε n| * ‖θ₀‖ ≤ r₀ := by
    have hnorm : Tendsto (fun n ↦ |ε n| * ‖θ₀‖) atTop (𝓝 0) := by
      simpa using hε0.abs.mul_const ‖θ₀‖
    exact hnorm.eventually_le_const hr₀
  let τ : ℕ → Measure E := fun n ↦ μ.tilted (fun y ↦ ε n * ⟪θ₀, y⟫_ℝ)
  let m : ℕ → E := fun n ↦ (ε n)⁻¹ • ∫ y : E, y ∂(τ n)
  have hm_lim : Tendsto m atTop (𝓝 x) :=
    hcov ▸ tendsto_inv_smul_integral_tilted hmean hμ hr₀ hlin hsq hexp hε_pos hε0 θ₀
  have hm_close : ∀ᶠ n in atTop, ‖m n - x‖ < ρ / 2 := by
    have hmem : Metric.ball x (ρ / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hρ_pos)
    filter_upwards [hm_lim.eventually hmem] with n hn
    simpa [Metric.mem_ball, dist_eq_norm] using hn
  let Λ : ℕ → ℝ := fun n ↦ Real.log (∫ y : E, Real.exp (ε n * ⟪θ₀, y⟫_ℝ) ∂μ)
  have hcgf_lim : Tendsto (fun n ↦ Λ n / (ε n) ^ 2) atTop (𝓝 I₀) := by
    have hvar_eq : (1 / 2 : ℝ) * Var[fun y ↦ ⟪θ₀, y⟫_ℝ; μ] = I₀ := by
      rw [variance_inner_eq_inner_covarianceOperator hmean hμ,
        covarianceOperator_apply hμ θ₀, hcov, real_inner_comm]
    simpa only [Λ, hvar_eq] using tendsto_cgf_div_sq hmean hμ hr₀ hsq hexp hε_pos hε0 θ₀
  have hcgf_close : ∀ᶠ n in atTop, I₀ - η / 2 ≤ Λ n / (ε n) ^ 2 :=
    hcgf_lim.eventually (Ici_mem_nhds (by linarith : I₀ - η / 2 < I₀))
  let C₂ : ℝ := ∫ y : E, ‖y‖ ^ 2 * Real.exp (r₀ * ‖y‖) ∂μ
  have ha_large : ∀ᶠ n in atTop, C₂ / (ρ / 2) ^ 2 / (1 / 2 : ℝ) ≤ a n :=
    ha_top.eventually_ge_atTop _
  have ha_log_half : ∀ᶠ n in atTop, -η ≤ (a n)⁻¹ * Real.log (1 / 2 : ℝ) := by
    have hlim : Tendsto (fun n ↦ (a n)⁻¹ * Real.log (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp ha_top).mul_const (Real.log (1 / 2 : ℝ))
    exact hlim.eventually (Ici_mem_nhds (by linarith))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [ha_pos, hε_pos, hev_le, hm_close, hcgf_close, ha_large, ha_log_half] with
    n hn_pos hεn_pos hn_le hmn hΛn ha_big hlog_half
  have hθn_norm : ‖ε n • θ₀‖ ≤ r₀ := by rw [norm_smul, Real.norm_eq_abs]; exact hn_le
  have hexp_n : Integrable (fun y : E ↦ Real.exp (ε n * ⟪θ₀, y⟫_ℝ)) μ := by
    simpa [inner_smul_left] using integrable_exp_of_norm_le hexp hθn_norm
  have hprob_τ : IsProbabilityMeasure (τ n) := isProbabilityMeasure_tilted hexp_n
  have hZ_pos : 0 < ∫ y : E, Real.exp (ε n * ⟪θ₀, y⟫_ℝ) ∂μ := integral_exp_pos hexp_n
  have hμ_wd : μ = (τ n).withDensity
      (fun u ↦ ENNReal.ofReal (Real.exp (-(ε n * ⟪θ₀, u⟫_ℝ - Λ n)))) := by
    ext A hA
    have hneg_fn : (fun y : E ↦ -(ε n * ⟪θ₀, y⟫_ℝ)) = -(fun y : E ↦ ε n * ⟪θ₀, y⟫_ℝ) := rfl
    rw [show μ A = ((τ n).tilted (fun y ↦ -(ε n * ⟪θ₀, y⟫_ℝ))) A from by
        dsimp only [τ]; rw [hneg_fn, tilted_neg_same hexp_n],
      tilted_apply' _ _ hA, withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun u _ ↦ ?_
    have hint_neg : ∫ v : E, Real.exp (-(ε n * ⟪θ₀, v⟫_ℝ)) ∂(τ n) =
        (∫ v : E, Real.exp (ε n * ⟪θ₀, v⟫_ℝ) ∂μ)⁻¹ := by
      dsimp only [τ]; rw [integral_exp_tilted]; simp [add_neg_cancel]
    rw [hint_neg, div_inv_eq_mul]
    conv_lhs => arg 1; arg 2; rw [← Real.exp_log hZ_pos]
    rw [← Real.exp_add]
    congr 2; dsimp only [Λ]; ring
  have hpi_wd : Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      (Measure.pi (fun _ : Fin (n + 1) ↦ τ n)).withDensity
        (fun y ↦ ∏ i : Fin (n + 1),
          ENNReal.ofReal (Real.exp (-(ε n * ⟪θ₀, y i⟫_ℝ - Λ n)))) := by
    have : SigmaFinite ((τ n).withDensity
        (fun u ↦ ENNReal.ofReal (Real.exp (-(ε n * ⟪θ₀, u⟫_ℝ - Λ n))))) := by
      rw [← hμ_wd]; infer_instance
    conv_lhs => rw [hμ_wd]
    exact TauCeti.pi_withDensity (fun _ : Fin (n + 1) ↦ τ n) (fun _ ↦ by fun_prop)
  let B : Set (Fin (n + 1) → E) := {y | ‖scaledSampleMean a n y - x‖ < ρ}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt (((continuous_scaledSampleMean a n).sub continuous_const).norm)
      continuous_const).measurableSet
  have hτ_sq : ∫ u : E, ‖u‖ ^ 2 ∂(τ n) ≤ C₂ := by
    simpa [τ, inner_smul_left] using
      integral_norm_sq_tilted_le hmean hμ hsq hexp hθn_norm
  have hτ_memLp : MemLp (id : E → E) 2 (τ n) := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    refine (integrable_tilted_iff hexp_n (fun u : E ↦ ‖u‖ ^ 2)).mpr ?_
    refine hsq.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Real.exp_le_exp]
    calc ε n * ⟪θ₀, u⟫_ℝ ≤ |ε n * ⟪θ₀, u⟫_ℝ| := le_abs_self _
      _ = |ε n| * |⟪θ₀, u⟫_ℝ| := abs_mul _ _
      _ ≤ |ε n| * (‖θ₀‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ₀ u) (abs_nonneg _)
      _ = (|ε n| * ‖θ₀‖) * ‖u‖ := by ring
      _ ≤ r₀ * ‖u‖ := mul_le_mul_of_nonneg_right hn_le (norm_nonneg u)
  let Q_τ := Measure.pi (fun _ : Fin (n + 1) ↦ τ n)
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let c_n : ℝ := Real.sqrt (((n + 1 : ℝ) * a n)⁻¹)
  have hnc_eq : (n + 1 : ℝ) * c_n = (ε n)⁻¹ := by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have h1 : 0 ≤ (n + 1 : ℝ) * c_n := by positivity
    rw [← Real.sqrt_sq h1, ← Real.sqrt_inv]
    congr 1; dsimp only [c_n]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hn_pos.ne']
  have hnc_sq : (n + 1 : ℝ) * c_n ^ 2 = (a n)⁻¹ := by
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    dsimp only [c_n]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hn_pos.ne']
  have hY_int : Integrable (fun y : Fin (n + 1) → E ↦ ‖scaledSampleMean a n y - m n‖ ^ 2) Q_τ := by
    have hcomp : ∀ i : Fin (n + 1), MemLp (fun y : Fin (n + 1) → E ↦ y i) 2 Q_τ := fun i ↦
      hτ_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (n + 1) ↦ τ n) i)
    have hsum : MemLp (fun y : Fin (n + 1) → E ↦ ∑ i : Fin (n + 1), y i) 2 Q_τ := by
      have heq : (fun y : Fin (n + 1) → E ↦ ∑ i : Fin (n + 1), y i) =
          ∑ i : Fin (n + 1), fun y ↦ y i := by ext y; simp
      rw [heq]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hcomp i
    have hscaled : MemLp (scaledSampleMean a n) 2 Q_τ :=
      (hsum.const_smul c_n).ae_eq (ae_of_all _ fun y ↦
        (scaledSampleMean_eq_inv_sqrt_smul_sum hn_pos.le y).symm)
    exact ((hscaled.sub (memLp_const (m n))).norm).integrable_sq
  have hQτ_int_le : ∫ y, ‖scaledSampleMean a n y - m n‖ ^ 2 ∂Q_τ ≤ C₂ / a n := by
    have hsq_sum : ∀ y : Fin (n + 1) → E,
        ‖scaledSampleMean a n y - m n‖ ^ 2 =
          ∑ k : Fin d, (⟪b k, scaledSampleMean a n y⟫_ℝ - ⟪b k, m n⟫_ℝ) ^ 2 := fun y ↦ by
      rw [← b.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, inner_sub_right]
    simp_rw [hsq_sum]
    have hcoord_int : ∀ k : Fin d,
        Integrable (fun y : Fin (n + 1) → E ↦
          (⟪b k, scaledSampleMean a n y⟫_ℝ - ⟪b k, m n⟫_ℝ) ^ 2) Q_τ := fun k ↦ by
      have hmeas_k : AEStronglyMeasurable
          (fun y : Fin (n + 1) → E ↦ (⟪b k, scaledSampleMean a n y⟫_ℝ - ⟪b k, m n⟫_ℝ) ^ 2) Q_τ :=
        ((Continuous.sub (continuous_const.inner (continuous_scaledSampleMean a n))
          continuous_const).pow 2).aestronglyMeasurable
      refine hY_int.mono' hmeas_k (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hsq_sum y]
      exact Finset.single_le_sum
        (f := fun j : Fin d ↦ (⟪b j, scaledSampleMean a n y⟫_ℝ - ⟪b j, m n⟫_ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    rw [integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k]
    have hvar_k : ∀ k : Fin d,
        ∫ y : Fin (n + 1) → E, (⟪b k, scaledSampleMean a n y⟫_ℝ - ⟪b k, m n⟫_ℝ) ^ 2 ∂Q_τ =
          (a n)⁻¹ * Var[fun u : E ↦ ⟪b k, u⟫_ℝ; τ n] := fun k ↦ by
      let fk : E → ℝ := fun u ↦ ⟪b k, u⟫_ℝ
      have hfk_mem : MemLp fk 2 (τ n) := (innerSL ℝ (b k)).comp_memLp' hτ_memLp
      let Xk : Fin (n + 1) → E → ℝ := fun _ u ↦ c_n * fk u
      have hXk_mem : ∀ i, MemLp (Xk i) 2 (τ n) := fun _ ↦ hfk_mem.const_mul c_n
      have hYk_eq : (fun y : Fin (n + 1) → E ↦ ⟪b k, scaledSampleMean a n y⟫_ℝ) =
          ∑ i : Fin (n + 1), fun y ↦ Xk i (y i) := by
        ext y
        rw [scaledSampleMean_eq_inv_sqrt_smul_sum hn_pos.le y, inner_smul_right, inner_sum,
          Finset.mul_sum, Finset.sum_apply]
      have hYk_mem :
          MemLp (fun y : Fin (n + 1) → E ↦ ⟪b k, scaledSampleMean a n y⟫_ℝ) 2 Q_τ := by
        rw [hYk_eq]
        exact memLp_finsetSum' Finset.univ fun i _ ↦
          (hXk_mem i).comp_measurePreserving (measurePreserving_eval (fun _ ↦ τ n) i)
      have hYk_mean :
          ∫ y : Fin (n + 1) → E, ⟪b k, scaledSampleMean a n y⟫_ℝ ∂Q_τ = ⟪b k, m n⟫_ℝ := by
        have hint_eq : (fun y : Fin (n + 1) → E ↦ ⟪b k, scaledSampleMean a n y⟫_ℝ) =
            fun y ↦ ∑ i : Fin (n + 1), Xk i (y i) := by
          ext y; rw [congrFun hYk_eq y, Finset.sum_apply]
        rw [hint_eq]
        have hint_sum : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
            Integrable (fun y : Fin (n + 1) → E ↦ Xk i (y i)) Q_τ := fun i _ ↦
          ((hXk_mem i).comp_measurePreserving (measurePreserving_eval (fun _ ↦ τ n) i)).integrable
            one_le_two
        rw [integral_finsetSum Finset.univ hint_sum]
        have hterm : ∀ i : Fin (n + 1),
            ∫ y : Fin (n + 1) → E, Xk i (y i) ∂Q_τ = c_n * ∫ u : E, fk u ∂(τ n) := fun i ↦ by
          have hmp : Q_τ.map (Function.eval i) = τ n :=
            (measurePreserving_eval (fun _ : Fin (n + 1) ↦ τ n) i).map_eq
          have hcont : Continuous (Xk i) := by dsimp only [Xk, fk]; fun_prop
          have hint_i : ∫ y : Fin (n + 1) → E, Xk i (y i) ∂Q_τ =
              ∫ u : E, Xk i u ∂(Q_τ.map (Function.eval i)) :=
            (integral_map (measurable_pi_apply i).aemeasurable
              hcont.aestronglyMeasurable).symm
          rw [hint_i, hmp]
          exact integral_const_mul c_n fk
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, Nat.cast_add, Nat.cast_one, hnc_eq]
        have hτ_int1 : Integrable (id : E → E) (τ n) := hτ_memLp.integrable one_le_two
        dsimp only [m, fk]
        rw [inner_smul_right]
        change (ε n)⁻¹ * ∫ u : E, ⟪b k, id u⟫_ℝ ∂τ n = (ε n)⁻¹ * ⟪b k, ∫ y : E, y ∂τ n⟫_ℝ
        rw [integral_inner hτ_int1 (b k)]
        rfl
      rw [← hYk_mean, ← variance_eq_integral hYk_mem.aestronglyMeasurable.aemeasurable, hYk_eq,
        variance_sum_pi hXk_mem]
      have hvar_each : ∀ i : Fin (n + 1), Var[Xk i; τ n] = c_n ^ 2 * Var[fk; τ n] := fun i ↦ by
        dsimp only [Xk]; exact variance_const_mul c_n fk (τ n)
      rw [show (∑ i : Fin (n + 1), Var[Xk i; τ n]) =
          ∑ _ : Fin (n + 1), (c_n ^ 2 * Var[fk; τ n]) from
        Finset.sum_congr rfl fun i _ ↦ hvar_each i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        Nat.cast_add, Nat.cast_one, hnc_sq]
    simp_rw [hvar_k, ← Finset.mul_sum]
    have hvar_le : ∑ k : Fin d, Var[fun u : E ↦ ⟪b k, u⟫_ℝ; τ n] ≤ C₂ := by
      have hle_k : ∀ k : Fin d,
          Var[fun u : E ↦ ⟪b k, u⟫_ℝ; τ n] ≤ ∫ u : E, ⟪b k, u⟫_ℝ ^ 2 ∂(τ n) := fun k ↦ by
        have hfk_mem : MemLp (fun u : E ↦ ⟪b k, u⟫_ℝ) 2 (τ n) :=
          (innerSL ℝ (b k)).comp_memLp' hτ_memLp
        rw [variance_eq_sub hfk_mem]
        exact sub_le_self _ (sq_nonneg _)
      calc ∑ k : Fin d, Var[fun u : E ↦ ⟪b k, u⟫_ℝ; τ n]
          ≤ ∑ k : Fin d, ∫ u : E, ⟪b k, u⟫_ℝ ^ 2 ∂(τ n) := Finset.sum_le_sum fun k _ ↦ hle_k k
        _ = ∫ u : E, ∑ k : Fin d, ⟪b k, u⟫_ℝ ^ 2 ∂(τ n) := by
            refine (integral_finsetSum Finset.univ fun k _ ↦ ?_).symm
            exact ((innerSL ℝ (b k)).comp_memLp' hτ_memLp).integrable_sq
        _ = ∫ u : E, ‖u‖ ^ 2 ∂(τ n) := by
            refine integral_congr_ae (.of_forall fun u ↦ ?_)
            dsimp only [d]
            rw [← b.sum_sq_norm_inner_right]
            simp [Real.norm_eq_abs, sq_abs]
        _ ≤ C₂ := hτ_sq
    calc (a n)⁻¹ * ∑ k : Fin d, Var[fun u : E ↦ ⟪b k, u⟫_ℝ; τ n]
        ≤ (a n)⁻¹ * C₂ := mul_le_mul_of_nonneg_left hvar_le (inv_nonneg.mpr hn_pos.le)
      _ = C₂ / a n := (div_eq_inv_mul C₂ (a n)).symm
  let B' : Set (Fin (n + 1) → E) := {y | ‖scaledSampleMean a n y - m n‖ < ρ / 2}
  have hB'_meas : MeasurableSet B' :=
    (isOpen_lt (((continuous_scaledSampleMean a n).sub continuous_const).norm)
      continuous_const).measurableSet
  have hB'_sub : B' ⊆ B := fun y hy ↦ by
    have htri := norm_add_le (scaledSampleMean a n y - m n) (m n - x)
    rw [show (scaledSampleMean a n y - m n) + (m n - x) = scaledSampleMean a n y - x by abel]
      at htri
    change ‖scaledSampleMean a n y - x‖ < ρ
    have hy' : ‖scaledSampleMean a n y - m n‖ < ρ / 2 := hy
    linarith
  have hQτ_compl : Q_τ B'ᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    have hcompl_eq : B'ᶜ = {y | ρ / 2 ≤ ‖scaledSampleMean a n y - m n‖} := by
      ext y; simp [B']
    rw [hcompl_eq]
    refine (TauCeti.meas_ge_le_integral_norm_sq_div_sq hY_int (half_pos hρ_pos)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hden : 0 < (ρ / 2) ^ 2 := sq_pos_of_pos (half_pos hρ_pos)
    calc (∫ y, ‖scaledSampleMean a n y - m n‖ ^ 2 ∂Q_τ) / (ρ / 2) ^ 2
        ≤ (C₂ / a n) / (ρ / 2) ^ 2 := div_le_div_of_nonneg_right hQτ_int_le hden.le
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hden]
          have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mp ha_big
          have h2 : C₂ / (ρ / 2) ^ 2 ≤ a n * (1 / 2 : ℝ) := by linarith
          calc C₂ / a n = (C₂ / (ρ / 2) ^ 2 / a n) * (ρ / 2) ^ 2 := by
                field_simp [hn_pos.ne', hden.ne']
            _ ≤ (1 / 2 : ℝ) * (ρ / 2) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ hden.le
                rw [div_le_iff₀ hn_pos]; linarith
  have hQτ_B : ENNReal.ofReal (1 / 2 : ℝ) ≤ Q_τ B := by
    refine le_trans ?_ (measure_mono hB'_sub)
    have hsum : Q_τ B' + Q_τ B'ᶜ = 1 := (measure_add_measure_compl hB'_meas).trans measure_univ
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h1] at hsum
    have hle_sum : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) ≤
        Q_τ B' + ENNReal.ofReal (1 / 2 : ℝ) :=
      hsum ▸ add_le_add_right hQτ_compl _
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle_sum
  have hn_pos' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε_sq : (ε n) ^ 2 = a n / (n + 1 : ℝ) :=
    Real.sq_sqrt (div_nonneg hn_pos.le hn_pos'.le)
  have hscale_sum : ∀ y : Fin (n + 1) → E,
      (∑ i : Fin (n + 1), -(ε n * ⟪θ₀, y i⟫_ℝ - Λ n)) =
        -a n * ⟪θ₀, scaledSampleMean a n y⟫_ℝ + (n + 1 : ℝ) * Λ n := fun y ↦ by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inner_scaledSampleMean, ← Finset.mul_sum]
    have hscale : a n * Real.sqrt ((n + 1 : ℝ) / a n) * ((n + 1 : ℝ))⁻¹ = ε n := by
      have h1 : 0 ≤ a n * Real.sqrt ((n + 1 : ℝ) / a n) * ((n + 1 : ℝ))⁻¹ := by positivity
      rw [← Real.sqrt_sq h1, ← Real.sqrt_sq hεn_pos.le]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hn_pos'.le hn_pos.le)]
      dsimp only [ε]
      rw [Real.sq_sqrt (div_nonneg hn_pos.le hn_pos'.le)]
      field_simp [hn_pos.ne', hn_pos'.ne']
    rw [← hscale]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hmeas_ball :
      ENNReal.ofReal (Real.exp (-a n * (I₀ + η)) * (1 / 2 : ℝ)) ≤
        ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)) (Metric.ball x δ) := by
    have hsub_ball : B ⊆ scaledSampleMean a n ⁻¹' Metric.ball x δ := fun y hy ↦ by
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hy hρ_le_δ
    rw [Measure.map_apply (measurable_scaledSampleMean a n) Metric.isOpen_ball.measurableSet]
    refine le_trans ?_ (measure_mono hsub_ball)
    rw [hpi_wd, withDensity_apply _ hB_meas]
    calc ENNReal.ofReal (Real.exp (-a n * (I₀ + η)) * (1 / 2 : ℝ))
        = ENNReal.ofReal (Real.exp (-a n * (I₀ + η))) * ENNReal.ofReal (1 / 2 : ℝ) :=
            ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ ENNReal.ofReal (Real.exp (-a n * (I₀ + η))) * Q_τ B :=
            mul_le_mul_right hQτ_B _
      _ = ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-a n * (I₀ + η))) ∂Q_τ :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in B, ∏ i : Fin (n + 1),
            ENNReal.ofReal (Real.exp (-(ε n * ⟪θ₀, y i⟫_ℝ - Λ n))) ∂Q_τ := by
            refine setLIntegral_mono' hB_meas fun y hy ↦ ?_
            rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
              hscale_sum]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hcs : ⟪θ₀, scaledSampleMean a n y⟫_ℝ - ⟪θ₀, x⟫_ℝ ≤ ‖θ₀‖ * ρ := by
              rw [← inner_sub_right]
              exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (le_of_lt hy) (norm_nonneg θ₀)))
            have hΛ_ge : (n + 1 : ℝ) * Λ n ≥ a n * (I₀ - η / 2) := by
              have h1 := mul_le_mul_of_nonneg_left hΛn (sq_nonneg (ε n))
              rw [mul_div_cancel₀ _ (sq_pos_of_ne_zero hεn_pos.ne').ne', hε_sq] at h1
              calc (n + 1 : ℝ) * Λ n ≥ (n + 1 : ℝ) * (a n / (n + 1 : ℝ) * (I₀ - η / 2)) :=
                    mul_le_mul_of_nonneg_left h1 hn_pos'.le
                _ = a n * (I₀ - η / 2) := by field_simp [hn_pos'.ne']
            have h2I₀ : ⟪θ₀, x⟫_ℝ = 2 * I₀ := by dsimp only [I₀]; ring
            nlinarith [hn_pos, hcs, hΛ_ge, hθρ_le, h2I₀]
  have hlog_ge := ENNReal.log_monotone hmeas_ball
  rw [ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos _) (by norm_num)),
    Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_ge
  rw [invSpeed_mul_log_eq_of_pos hn_pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_ge
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hr_eq : r = -(I₀ + η) - η := by dsimp only [η]; ring
  calc r = -(I₀ + η) - η := hr_eq
    _ ≤ -(I₀ + η) + (a n)⁻¹ * Real.log (1 / 2 : ℝ) := by linarith
    _ = (a n)⁻¹ * (-a n * (I₀ + η) + Real.log (1 / 2 : ℝ)) := by
        field_simp [hn_pos.ne']

/-- Open-set moderate deviation lower bound on finite-dimensional inner product spaces. -/
theorem le_liminf_scaledSampleMean_isOpen {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0)
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0))
    {G : Set E} (hG : IsOpen G) :
    -(↑(⨅ x ∈ G, quadraticRate μ x) : EReal) ≤
      liminf (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n)) G))
        atTop := by
  obtain ⟨r₀, hr₀, _, hexp, hlin, hsq⟩ := integrable_exp_mul_norm_of_zero_mem_interior h0
  have hμ : MemLp id 2 μ := memLp_two_of_integrable_exp_mul_norm hr₀ hsq
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  refine le_iInf fun x ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hxG ↦ EReal.neg_le.mp ?_
  by_cases hx_top : quadraticRate μ x = ∞
  · rw [hx_top]; exact bot_le
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG x hxG
    refine (tilted_scaledBall_lower_bound hmean hμ hr₀ hlin hsq hexp ha_top ha_div
      (lt_top_iff_ne_top.mpr hx_top) hδ).trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (invSpeed a n).coe_nonneg)
    rw [Measure.map_apply (measurable_scaledSampleMean a n) Metric.isOpen_ball.measurableSet,
      Measure.map_apply (measurable_scaledSampleMean a n) hG.measurableSet]
    exact measure_mono fun y hy ↦ hball hy

/-- Weak Moderate Deviation Principle on finite-dimensional inner product spaces. -/
theorem hasWeakLDP_scaledSampleMean {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0)
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasWeakLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n))
      (quadraticRate μ) where
  lowerSemicontinuous := lowerSemicontinuous_quadraticRate μ
  lower_bound _ hG := by
    simpa only [sInf_image] using le_liminf_scaledSampleMean_isOpen hmean h0 ha_top ha_div hG
  upper_bound _ hK := by
    simpa only [sInf_image] using limsup_scaledSampleMean_isCompact_le hmean h0 ha_top ha_div hK

/-- **Dembo–Zeitouni Theorem 3.7.1 (Euclidean Moderate Deviation Principle)**: for any probability
measure `μ` on a finite-dimensional real inner product space `E` with `∫ y, y ∂μ = 0` and
`0 ∈ interior {θ | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ}`, and any speed `a : ℕ → ℝ`
satisfying `a n → +∞` and `a n / (n + 1) → 0`, the scaled empirical means satisfy a full LDP at
speed `invSpeed a` with good quadratic rate function `quadraticRate μ`. -/
theorem hasLDP_scaledSampleMean {μ : Measure E} [IsProbabilityMeasure μ]
    (hmean : ∫ y, y ∂μ = 0)
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (scaledSampleMean a n))
      (quadraticRate μ) :=
  (hasWeakLDP_scaledSampleMean hmean h0 ha_top ha_div).hasLDP_of_isExponentiallyTight
    (tendsto_invSpeed_zero ha_top)
    (isExponentiallyTight_scaledSampleMean hmean h0 ha_top ha_div)

/-- Centered Euclidean Moderate Deviation Principle for arbitrary mean `m := ∫ y, y ∂μ`. -/
theorem hasLDP_scaledSampleMean_sub_integral {μ : Measure E} [IsProbabilityMeasure μ]
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map
        (fun x ↦ scaledSampleMean a n (fun i ↦ x i - ∫ y, y ∂μ)))
      (quadraticRate μ) := by
  let m : E := ∫ y, y ∂μ
  let ν : Measure E := μ.map (fun y ↦ y - m)
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      ((by fun_prop : Continuous fun y : E ↦ y - m).measurable.aemeasurable)).mpr inferInstance
  obtain ⟨r₀, _, _, hexp, hlin, _⟩ := integrable_exp_mul_norm_of_zero_mem_interior h0
  have hint_id : Integrable (id : E → E) μ := by
    refine hlin.mono' aestronglyMeasurable_id (ae_of_all _ fun y ↦ ?_)
    exact le_mul_of_one_le_right (norm_nonneg y) (Real.one_le_exp (by positivity))
  have hmean_ν : ∫ y, y ∂ν = 0 := by
    dsimp only [ν]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hsub : ∫ y, (y - m) ∂μ = (∫ y, y ∂μ) - m := by
      change ∫ y, (id y - m) ∂μ = (∫ y, id y ∂μ) - m
      rw [integral_sub hint_id (integrable_const m), integral_const]
      simp [m]
    simpa [m] using hsub
  have h0_ν : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) ν} := by
    have hset : {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) ν} =
        {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ} := by
      ext θ; dsimp only [Set.mem_ofPred_eq, ν]
      conv_lhs =>
        rw [integrable_map_measure (g := fun y : E ↦ Real.exp ⟪θ, y⟫_ℝ)
          (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
          (by fun_prop : Continuous fun y : E ↦ y - m).measurable.aemeasurable]
      have heq : (fun y : E ↦ Real.exp ⟪θ, y - m⟫_ℝ) =
          fun y : E ↦ Real.exp (-⟪θ, m⟫_ℝ) * Real.exp ⟪θ, y⟫_ℝ := by
        ext y; rw [inner_sub_right, sub_eq_neg_add, Real.exp_add, mul_comm]
      change Integrable (fun y ↦ Real.exp ⟪θ, y - m⟫_ℝ) μ ↔ _
      rw [heq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne')]
    rwa [hset]
  have hLDP_ν := hasLDP_scaledSampleMean hmean_ν h0_ν ha_top ha_div
  have hrate_ν : quadraticRate ν = quadraticRate μ := by
    ext x; exact quadraticRate_map_sub_const μ m x
  rw [hrate_ν] at hLDP_ν
  have hmap_eq : ∀ n : ℕ,
      (Measure.pi fun _ : Fin (n + 1) ↦ ν).map (scaledSampleMean a n) =
        (Measure.pi fun _ : Fin (n + 1) ↦ μ).map
          (fun x ↦ scaledSampleMean a n (fun i ↦ x i - m)) := fun n ↦ by
    have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun x i ↦ x i - m) =
        Measure.pi fun _ : Fin (n + 1) ↦ ν := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have hpre : (fun x : Fin (n + 1) → E ↦ fun i ↦ x i - m) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i ↦ (fun y ↦ y - m) ⁻¹' s i) := by
        ext x; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply (by fun_prop) (hs i)]
    rw [← hpi, Measure.map_map (measurable_scaledSampleMean a n) (by fun_prop)]
    rfl
  simpa only [hmap_eq] using hLDP_ν

/-- I.i.d. random sequence form of the centered Euclidean Moderate Deviation Principle. -/
theorem hasLDP_scaledSampleMean_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) μ P)
    (h0 : (0 : E) ∈ interior {θ : E | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ})
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ P.map (fun ω ↦ scaledSampleMean a n (fun i : Fin (n + 1) ↦ X i ω - ∫ y, y ∂μ)))
      (quadraticRate μ) := by
  have hpi : ∀ n : ℕ, P.map (fun ω (i : Fin (n + 1)) ↦ X i ω) =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ) := fun n ↦ by
    have hind_fin : iIndepFun (fun i : Fin (n + 1) ↦ X i) P :=
      hind.precomp Fin.val_injective
    have hm_fin : ∀ i : Fin (n + 1), AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
    have hpi' := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm_fin).mp hind_fin
    refine hpi'.trans ?_
    congr 1; funext i; exact (hX i).map_eq
  have hmap : ∀ n : ℕ,
      P.map (fun ω ↦ scaledSampleMean a n (fun i : Fin (n + 1) ↦ X i ω - ∫ y, y ∂μ)) =
        (Measure.pi fun _ : Fin (n + 1) ↦ μ).map
          (fun x ↦ scaledSampleMean a n (fun i ↦ x i - ∫ y, y ∂μ)) := fun n ↦ by
    have hg : Measurable (fun x : Fin (n + 1) → E ↦
        scaledSampleMean a n (fun i ↦ x i - ∫ y, y ∂μ)) :=
      (measurable_scaledSampleMean a n).comp (by fun_prop)
    have hf : AEMeasurable (fun ω (i : Fin (n + 1)) ↦ X i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
    rw [← hpi n, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf]
    rfl
  simpa only [hmap] using hasLDP_scaledSampleMean_sub_integral h0 ha_top ha_div

/-- Specialization of Dembo–Zeitouni Theorem 3.7.1 to `EuclideanSpace ℝ (Fin d)` using
`mvIntegrableExpSet` and `mvSampleMean`. -/
theorem hasLDP_mvScaledMean {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hmean : ∫ y, y ∂μ = 0)
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ))
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map
        (fun x ↦ Real.sqrt ((n + 1 : ℝ) / a n) • mvSampleMean n x))
      (quadraticRate μ) := by
  have h0' : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior {θ | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ} := by
    simpa [mvIntegrableExpSet_def] using h0
  convert hasLDP_scaledSampleMean hmean h0' ha_top ha_div using 3
  ext x; rw [scaledSampleMean_def, mvSampleMean_def]

end EuclideanMDP

section Witnesses

/-- Positive witness of the Euclidean Moderate Deviation Principle on `EuclideanSpace ℝ (Fin 1)`
for standard Gaussian at speed `a n = Real.sqrt (n + 1)`. -/
theorem hasLDP_mvScaledMean_gaussianReal :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (gaussianReal 0 1).map euclideanFinOneEquiv
    let a : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1 : ℝ)
    IsProbabilityMeasure μ ∧ (∫ y, y ∂μ = 0) ∧ 0 ∈ interior (mvIntegrableExpSet μ) ∧
      HasLDP atTop (invSpeed a)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map
          (fun x ↦ Real.sqrt ((n + 1 : ℝ) / a n) • mvSampleMean n x))
        (quadraticRate μ) := by
  intro μ a
  have hprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    euclideanFinOneEquiv.continuous.measurable.aemeasurable).mpr inferInstance
  have hmean : ∫ y, y ∂μ = 0 := by
    dsimp only [μ]
    have hmap : ∫ y, y ∂(gaussianReal 0 1).map euclideanFinOneEquiv =
        ∫ t : ℝ, euclideanFinOneEquiv t ∂gaussianReal 0 1 :=
      integral_map euclideanFinOneEquiv.continuous.measurable.aemeasurable
        aestronglyMeasurable_id
    have hid : ∫ t : ℝ, euclideanFinOneEquiv t ∂gaussianReal 0 1 = 0 := by
      simpa using euclideanFinOneEquiv.toLinearMap.toContinuousLinearMap.integral_comp_comm
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
    rw [hmap, hid]
  have hdom : mvIntegrableExpSet μ = univ := eq_univ_of_forall fun θ ↦ by
    rw [← euclideanFinOneEquiv_apply_zero_eq θ, mem_mvIntegrableExpSet_map_euclideanFinOneEquiv_iff]
    simp [integrableExpSet_id_gaussianReal]
  have h0 : 0 ∈ interior (mvIntegrableExpSet μ) := by simp [hdom]
  have ha_top : Tendsto a atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.congr fun n ↦
        (Real.sqrt_eq_rpow (n + 1 : ℝ)).symm
  have ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ha_top
    refine hinv.congr fun n ↦ ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    dsimp only [a]
    rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' hn.ne',
      one_mul, Real.mul_self_sqrt hn.le]
  exact ⟨hprob, hmean, h0, hasLDP_mvScaledMean hmean h0 ha_top ha_div⟩

/-- Negative sharpness witness: Cauchy law mapped to `EuclideanSpace ℝ (Fin 1)` fails the
exponential-moment condition `0 ∈ interior {θ | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ}`. -/
theorem not_zero_mem_interior_integrableExp_cauchyMeasure :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (cauchyMeasure 0 1).map euclideanFinOneEquiv
    (0 : EuclideanSpace ℝ (Fin 1)) ∉
      interior {θ : EuclideanSpace ℝ (Fin 1) | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) μ} := by
  intro μ
  simpa only [mvIntegrableExpSet_def] using
    not_zero_mem_interior_mvIntegrableExpSet_cauchyMeasure

end Witnesses

end ProbabilityTheory
