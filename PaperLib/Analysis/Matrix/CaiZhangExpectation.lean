module

public import PaperLib.Analysis.Matrix.CaiZhangGram
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Cai–Zhang Expectation Singular Subspace Perturbation Bounds

Expectation-squared $\sin \Theta$ subspace perturbation theorems of Cai and Zhang (2018) for a
low-rank signal matrix perturbed by independent zero-mean sub-Gaussian (and in particular standard
Gaussian) entrywise noise, building on `PaperLib.Analysis.Matrix.CaiZhangGram` and
`PaperLib.Analysis.Matrix.SubGaussianGram` inside `namespace Matrix`:

1. **Cai–Zhang (2018) expectation theorems**:
   `Matrix.caiZhang_expectation_leftSingularSubspace_bound` and
   `Matrix.caiZhang_expectation_rightSingularSubspace_bound`, giving the rate-optimal bound
   `𝔼[sinThetaSpectralNorm U (Uhat ω) ^ 2] ≤ min (2^32 * (τ^2 * N * σ_r^2 + τ^4 * N * p) /`
   `σ_r^4) 1` and its transpose counterpart, together with unit-variance Gaussian specializations
   `Matrix.caiZhang_expectation_leftSingularSubspace_gaussian` and
   `Matrix.caiZhang_expectation_rightSingularSubspace_gaussian`.
2. **Concrete `Fin 2` witnesses and non-vacuity inhabitation**: deterministic subspace witnesses
   and a measurable rank-`1` i.i.d. `gaussianReal 0 1` ensemble jointly inhabiting all hypotheses
   of `Matrix.caiZhang_expectation_leftSingularSubspace_gaussian`.

## Main declarations

* `Matrix.caiZhang_expectation_leftSingularSubspace_bound`,
  `Matrix.caiZhang_expectation_rightSingularSubspace_bound`,
  `Matrix.caiZhang_expectation_leftSingularSubspace_gaussian`,
  `Matrix.caiZhang_expectation_rightSingularSubspace_gaussian`.
* `Matrix.sinThetaSpectralNorm_diag_fin_two_witness`,
  `Matrix.sinThetaSpectralNorm_orth_fin_two_witness`,
  `Matrix.caiZhang_expectation_gaussian_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace Matrix NNReal

namespace Matrix

/-! ### Private Moment and Tail-Integration Helpers -/

section PrivateHelpers

private theorem toEuclideanLin_coord' {a b : Type*} [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) (x : EuclideanSpace ℝ b) (i : a) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma sq_add_two_le_exp_add_exp_neg (x : ℝ) : x ^ 2 + 2 ≤ exp x + exp (-x) := by
  let g : ℝ → ℝ := fun t ↦ exp t + exp (-t) - t ^ 2 - 2
  let g' : ℝ → ℝ := fun t ↦ exp t - exp (-t) - 2 * t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s ↦ exp (-s)) (exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 := hasDerivAt_pow 2 t
    have hd := ((h1.fun_add h2).fun_sub h3).fun_sub (hasDerivAt_const t (2 : ℝ))
    exact hd.congr_deriv (by dsimp [g']; ring)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (exp t + exp (-t) - 2) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s ↦ exp (-s)) (exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 := (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd := (h1.fun_sub h2).fun_sub h3
    exact hd.congr_deriv (by ring)
  have hg''_nn : ∀ t : ℝ, 0 ≤ exp t + exp (-t) - 2 := fun t ↦ by
    have hmul : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [sq_nonneg (exp t - 1), (exp_pos t).le, (exp_pos (-t)).le]
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun t ↦ (hg'_deriv t).differentiableAt)
      (fun t ↦ by rw [(hg'_deriv t).deriv]; exact hg''_nn t)
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · have hm : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hg_deriv s).deriv]
            have h := hg'_mono (Set.mem_Ici.mp (interior_subset hs))
            simpa [g'] using h)
      have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      linarith [h0, hg0]
    · have hm : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hg_deriv s).deriv]
            have h := hg'_mono (Set.mem_Iic.mp (interior_subset hs))
            simpa [g'] using h)
      have h0 := hm (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
      linarith [h0, hg0]
  linarith [hg_nonneg x]

private lemma integral_sq_le_two_mul_sq_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {τ : ℝ≥0}
    (hX : HasSubgaussianMGF X (τ ^ 2) P) :
    ∫ ω, X ω ^ 2 ∂P ≤ 2 * (τ : ℝ) ^ 2 := by
  by_cases hτ : τ = 0
  · subst hτ
    have hz := (by simpa using hX : HasSubgaussianMGF X 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hz2 : (fun ω ↦ X ω ^ 2) =ᵐ[P] 0 :=
      hz.mono fun ω hω ↦ by dsimp; rw [show X ω = 0 from hω]; ring
    rw [integral_congr_ae hz2]
    simp
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast pos_iff_ne_zero.mpr hτ
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) P := (hX.memLp 2).integrable_sq
  have hint_pos : Integrable (fun ω ↦ exp ((τ : ℝ)⁻¹ * X ω)) P := hX.integrable_exp_mul _
  have hint_neg : Integrable (fun ω ↦ exp (-(τ : ℝ)⁻¹ * X ω)) P := hX.integrable_exp_mul _
  have hpt : ∀ ω, ((τ : ℝ)⁻¹ * X ω) ^ 2 + 2 ≤
      exp ((τ : ℝ)⁻¹ * X ω) + exp (-(τ : ℝ)⁻¹ * X ω) := fun ω ↦ by
    simpa [neg_mul] using sq_add_two_le_exp_add_exp_neg ((τ : ℝ)⁻¹ * X ω)
  have hint := integral_mono ((hint_sq.const_mul ((τ : ℝ)⁻¹ ^ 2)).add (integrable_const 2))
    (hint_pos.add hint_neg) (fun ω ↦ by simpa [mul_pow] using hpt ω)
  simp only [Pi.add_apply] at hint
  rw [integral_add (hint_sq.const_mul _) (integrable_const 2), integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_add hint_pos hint_neg] at hint
  have hm1 : ∫ ω, exp ((τ : ℝ)⁻¹ * X ω) ∂P ≤ exp (1 / 2 : ℝ) := by
    have h := hX.mgf_le (τ : ℝ)⁻¹
    rwa [mgf, NNReal.coe_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hτ_pos.ne')] at h
  have hm2 : ∫ ω, exp (-(τ : ℝ)⁻¹ * X ω) ∂P ≤ exp (1 / 2 : ℝ) := by
    have h := hX.mgf_le (-(τ : ℝ)⁻¹)
    rwa [mgf, NNReal.coe_pow, neg_sq, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hτ_pos.ne')] at h
  have hexp : exp (1 / 2 : ℝ) ≤ 2 := by
    refine (sq_le_sq₀ (exp_pos _).le zero_le_two).mp ?_
    rw [← exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hle2 : (τ : ℝ)⁻¹ ^ 2 * ∫ ω, X ω ^ 2 ∂P ≤ 2 := by linarith
  calc ∫ ω, X ω ^ 2 ∂P = (τ : ℝ) ^ 2 * ((τ : ℝ)⁻¹ ^ 2 * ∫ ω, X ω ^ 2 ∂P) := by
        field_simp [hτ_pos.ne']
    _ ≤ (τ : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left hle2 (sq_nonneg _)
    _ = 2 * (τ : ℝ) ^ 2 := mul_comm _ _

private lemma succ_sq_le_five_mul_three_halves_pow (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 ≤ 5 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num
    · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hstep : ((k : ℝ) + 2) ^ 2 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ 2 := by nlinarith
      calc (((k + 1 : ℕ) : ℝ) + 1) ^ 2 = ((k : ℝ) + 2) ^ 2 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (5 * (3 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 5 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

private lemma integral_sq_le_of_exp_sqrt_linear_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P) (hX_nn : ∀ ω, 0 ≤ X ω)
    {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htail : ∀ k : ℕ, P.real {ω | u + a * Real.sqrt k + b * k < X ω} ≤ 2 * exp (-(k : ℝ))) :
    Integrable (fun ω ↦ X ω ^ 2) P ∧
      ∫ ω, X ω ^ 2 ∂P ≤ 19 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2 := by
  have hBnn : 0 ≤ 19 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2 := by positivity
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    have hnull : P {ω | u < X ω} = 0 := by
      refine le_antisymm ?_ bot_le
      have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * exp (-(k : ℝ)))) atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have hlim : Tendsto (fun k : ℕ ↦ exp (-(k : ℝ))) atTop (nhds 0) :=
          (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr
            fun k ↦ (exp_neg _).symm
        simpa using hlim.const_mul 2
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_
      have hk := htail k
      simp only [zero_mul, add_zero] at hk
      rw [Measure.real] at hk
      calc P {ω | u < X ω} = ENNReal.ofReal (P {ω | u < X ω}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (2 * exp (-(k : ℝ))) := ENNReal.ofReal_le_ofReal hk
    have hae : ∀ᵐ ω ∂P, X ω ≤ u := by
      rw [ae_iff]
      convert hnull using 2
      ext ω; simp
    have hint : Integrable (fun ω ↦ X ω ^ 2) P :=
      Integrable.of_bound (hX_meas.pow 2) (u ^ 2) (hae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hX_nn ω) hω 2)
    refine ⟨hint, (integral_mono_ae hint (integrable_const (u ^ 2))
      (hae.mono fun ω hω ↦ pow_le_pow_left₀ (hX_nn ω) hω 2)).trans ?_⟩
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    nlinarith [sq_nonneg u]
  let X₁ : Ω → ℝ := fun ω ↦ max 0 (hX_meas.mk X ω)
  have hX₁_ae : X =ᵐ[P] X₁ :=
    hX_meas.ae_eq_mk.mono fun ω hω ↦ by simp [X₁, ← hω, max_eq_right (hX_nn ω)]
  have hX₁_meas : Measurable X₁ := measurable_const.max hX_meas.stronglyMeasurable_mk.measurable
  have hX₁_nn : ∀ ω, 0 ≤ X₁ ω := fun ω ↦ le_max_left _ _
  let f : ℕ → ℝ := fun k ↦ u + a * Real.sqrt k + b * k
  have hf_tend : Tendsto f atTop atTop := by
    rcases not_and_or.mp hab with ha0 | hb0
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have ht1 : Tendsto (fun k : ℕ ↦ a * Real.sqrt k) atTop atTop :=
        Tendsto.const_mul_atTop ha_pos (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_atTop_mono (fun k ↦ by
        dsimp [f]; linarith [hu, mul_nonneg hb (Nat.cast_nonneg k)]) ht1
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have ht2 : Tendsto (fun k : ℕ ↦ b * (k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hb_pos tendsto_natCast_atTop_atTop
      exact tendsto_atTop_mono (fun k ↦ by
        dsimp [f]; linarith [hu, mul_nonneg ha (Real.sqrt_nonneg k)]) ht2
  let Sbase : Set Ω := {ω | X₁ ω ≤ u}
  let S : ℕ → Set Ω := fun k ↦ {ω | f k < X₁ ω ∧ X₁ ω ≤ f (k + 1)}
  have hSbase_meas : MeasurableSet Sbase := hX₁_meas measurableSet_Iic
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (hX₁_meas measurableSet_Ioi).inter (hX₁_meas measurableSet_Iic)
  let c : ℕ → ℝ := fun k ↦ 3 * u ^ 2 + 15 * (a ^ 2 + b ^ 2) * (3 / 2 : ℝ) ^ k
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  have hf_sq_le : ∀ k : ℕ, f (k + 1) ^ 2 ≤ c k := fun k ↦ by
    have h3 : (u + a * Real.sqrt (k + 1 : ℕ) + b * (k + 1 : ℕ)) ^ 2 ≤
        3 * u ^ 2 + 3 * (a * Real.sqrt (k + 1 : ℕ)) ^ 2 + 3 * (b * (k + 1 : ℕ)) ^ 2 := by
      nlinarith [sq_nonneg (u - a * Real.sqrt (k + 1 : ℕ)),
        sq_nonneg (u - b * (k + 1 : ℕ)),
        sq_nonneg (a * Real.sqrt (k + 1 : ℕ) - b * (k + 1 : ℕ))]
    have hsqrt : Real.sqrt (k + 1 : ℕ) ^ 2 = (k : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hk1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hk2 : ((k : ℝ) + 1) ^ 2 ≤ 5 * (3 / 2 : ℝ) ^ k :=
      succ_sq_le_five_mul_three_halves_pow k
    have hbn : (b * ((k + 1 : ℕ) : ℝ)) ^ 2 = b ^ 2 * ((k : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have han : (a * Real.sqrt (k + 1 : ℕ)) ^ 2 = a ^ 2 * ((k : ℝ) + 1) := by
      rw [mul_pow, hsqrt]
    dsimp only [f, c]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hcover : ∀ ω, ENNReal.ofReal (X₁ ω ^ 2) ≤
      Sbase.indicator (fun _ ↦ ENNReal.ofReal (u ^ 2)) ω +
        ∑' k : ℕ, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω := by
    intro ω
    by_cases hbase : X₁ ω ≤ u
    · refine le_trans ?_ le_self_add
      rw [Set.indicator_of_mem hbase]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hX₁_nn ω) hbase 2)
    · have hgt : u < X₁ ω := lt_of_not_ge hbase
      have hex : ∃ n : ℕ, X₁ ω ≤ f n := (hf_tend.eventually (eventually_ge_atTop (X₁ ω))).exists
      let k₀ := Nat.find hex
      have hk₀_le : X₁ ω ≤ f k₀ := Nat.find_spec hex
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        rw [hk0] at hk₀_le
        simp only [f, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero] at hk₀_le
        linarith
      let k := k₀ - 1
      have hk_succ : k + 1 = k₀ := by omega
      have hk_gt : f k < X₁ ω := lt_of_not_ge (Nat.find_min hex (by omega))
      have hmem : ω ∈ S k := ⟨hk_gt, hk_succ ▸ hk₀_le⟩
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (le_tsum (fun j ↦ (S j).indicator (fun _ ↦ ENNReal.ofReal (c j)) ω) k)
      rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal
        ((pow_le_pow_left₀ (hX₁_nn ω) (hk_succ ▸ hk₀_le) 2).trans (hf_sq_le k))
  have hSk_meas : ∀ k : ℕ, P (S k) ≤ ENNReal.ofReal (2 * exp (-(k : ℝ))) := fun k ↦ by
    have hsub : S k ⊆ {ω | f k < X₁ ω} := fun ω h ↦ h.1
    have hcongr : P {ω | f k < X₁ ω} = P {ω | f k < X ω} := by
      refine measure_congr ?_
      filter_upwards [hX₁_ae] with ω hω
      simp [hω]
    refine (measure_mono hsub).trans (hcongr.le.trans ?_)
    have hk := htail k
    rw [Measure.real] at hk
    calc P {ω | f k < X ω} = ENNReal.ofReal (P {ω | f k < X ω}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * exp (-(k : ℝ))) := ENNReal.ofReal_le_ofReal hk
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (X₁ ω ^ 2) ∂P ≤
      ENNReal.ofReal (19 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2) := by
    have h1 := lintegral_mono (μ := P) hcover
    rw [lintegral_add_left (Measurable.indicator measurable_const hSbase_meas),
      lintegral_indicator hSbase_meas, lintegral_const, Measure.restrict_apply_univ,
      lintegral_tsum
        (fun k ↦ (Measurable.indicator measurable_const (hS_meas k)).aemeasurable)] at h1
    have htsum_term : ∀ k : ℕ,
        ∫⁻ ω, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω ∂P ≤
          ENNReal.ofReal (c k * (2 * exp (-(k : ℝ)))) := fun k ↦ by
      rw [lintegral_indicator (hS_meas k), lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_mul (hc_nn k)]
      exact mul_le_mul_of_nonneg_left (hSk_meas k) zero_le
    have hbase_le : ENNReal.ofReal (u ^ 2) * P Sbase ≤ ENNReal.ofReal (u ^ 2) := by
      calc ENNReal.ofReal (u ^ 2) * P Sbase ≤ ENNReal.ofReal (u ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left prob_le_one zero_le
        _ = ENNReal.ofReal (u ^ 2) := mul_one _
    have hratio : (3 / 2 : ℝ) * exp (-1) ≤ 2 / 3 := by
      have he : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [exp_neg]
      nlinarith [inv_mul_cancel₀ (by positivity : (0 : ℝ) < exp 1).ne',
        mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (exp_pos 1).le)]
    have hexp_le : exp (-1) ≤ (2 / 3 : ℝ) := by linarith
    have hgeom_sum : ∑' k : ℕ, (2 / 3 : ℝ) ^ k = 3 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hterm_le : ∀ k : ℕ,
        c k * (2 * exp (-(k : ℝ))) ≤
          (6 * u ^ 2 + 30 * (a ^ 2 + b ^ 2)) * (2 / 3 : ℝ) ^ k := fun k ↦ by
      have h1' : exp (-(k : ℝ)) = exp (-1) ^ k := by
        rw [← Real.exp_nat_mul]; simp
      have h2' : exp (-1) ^ k ≤ (2 / 3 : ℝ) ^ k :=
        pow_le_pow_left₀ (exp_pos _).le hexp_le k
      have h3' : ((3 / 2 : ℝ) * exp (-1)) ^ k ≤ (2 / 3 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) hratio k
      dsimp only [c]
      calc (3 * u ^ 2 + 15 * (a ^ 2 + b ^ 2) * (3 / 2 : ℝ) ^ k) * (2 * exp (-(k : ℝ)))
          = 6 * u ^ 2 * exp (-1) ^ k +
              30 * (a ^ 2 + b ^ 2) * ((3 / 2 : ℝ) * exp (-1)) ^ k := by
            rw [h1', mul_pow]; ring
        _ ≤ 6 * u ^ 2 * (2 / 3 : ℝ) ^ k + 30 * (a ^ 2 + b ^ 2) * (2 / 3 : ℝ) ^ k := by gcongr
        _ = (6 * u ^ 2 + 30 * (a ^ 2 + b ^ 2)) * (2 / 3 : ℝ) ^ k := by ring
    have hsumm : Summable fun k : ℕ ↦ c k * (2 * exp (-(k : ℝ))) :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity) hterm_le
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have htsum_real : ∑' k : ℕ, c k * (2 * exp (-(k : ℝ))) ≤
        18 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2 := by
      calc ∑' k : ℕ, c k * (2 * exp (-(k : ℝ)))
          ≤ ∑' k : ℕ, (6 * u ^ 2 + 30 * (a ^ 2 + b ^ 2)) * (2 / 3 : ℝ) ^ k :=
            hsumm.tsum_le_tsum hterm_le
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        _ = (6 * u ^ 2 + 30 * (a ^ 2 + b ^ 2)) * ∑' k : ℕ, (2 / 3 : ℝ) ^ k := tsum_mul_left
        _ = 18 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2 := by rw [hgeom_sum]; ring
    have htsum_enn : ∑' k : ℕ, ∫⁻ ω, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω ∂P ≤
        ENNReal.ofReal (18 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2) := by
      calc ∑' k : ℕ, ∫⁻ ω, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω ∂P
          ≤ ∑' k : ℕ, ENNReal.ofReal (c k * (2 * exp (-(k : ℝ)))) :=
            tsum_le_tsum htsum_term
        _ = ENNReal.ofReal (∑' k : ℕ, c k * (2 * exp (-(k : ℝ)))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm).symm
        _ ≤ ENNReal.ofReal (18 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2) :=
            ENNReal.ofReal_le_ofReal htsum_real
    refine h1.trans ((add_le_add hbase_le htsum_enn).trans_eq ?_)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    congr 1; ring
  have hint₁ : Integrable (fun ω ↦ X₁ ω ^ 2) P :=
    ⟨(hX₁_meas.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr <| by
      have heq : (fun a ↦ ENNReal.ofReal ‖X₁ a ^ 2‖) =
          (fun a ↦ ENNReal.ofReal (X₁ a ^ 2)) :=
        funext fun a ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [heq]
      exact hlin_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hsq_ae : (fun ω ↦ X ω ^ 2) =ᵐ[P] (fun ω ↦ X₁ ω ^ 2) :=
    hX₁_ae.mono fun _ hω ↦ congrArg (· ^ 2) hω
  have hint : Integrable (fun ω ↦ X ω ^ 2) P := hint₁.congr hsq_ae.symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hsq_ae]
  have hofReal : ENNReal.ofReal (∫ ω, X₁ ω ^ 2 ∂P) ≤
      ENNReal.ofReal (19 * u ^ 2 + 90 * a ^ 2 + 90 * b ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint₁ (ae_of_all _ fun ω ↦ sq_nonneg _)]
    exact hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff hBnn).mp hofReal

private lemma exp_neg_le_inv_of_pos {x : ℝ} (hx : 0 < x) : exp (-x) ≤ x⁻¹ := by
  have h : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  rw [exp_neg]
  exact inv_anti₀ hx (by linarith)

private lemma continuous_spectralNorm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] :
    Continuous (fun M : Matrix a b ℝ ↦ spectralNorm M) := by
  have hcont := (LinearMap.continuous_of_finiteDimensional
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := a) (n := b)).trans
      LinearMap.toContinuousLinearMap).toLinearMap).norm
  exact hcont.congr fun M ↦ by simp [spectralNorm_def]

end PrivateHelpers

/-! ### 1. Cai–Zhang Expectation Singular Subspace Bounds -/

section Expectation

/-- **Cai–Zhang (2018) expectation left singular subspace perturbation bound**: for `A` of rank
`r ≥ 1` with orthonormal singular bases `U, V`, perturbed by independent `τ^2`-sub-Gaussian noise
`E` (`τ > 0`) with column-wise variances `v j`, every top-`r` left singular basis `Uhat ω` of
`A + E ω` with measurable orthogonal projector satisfies
`𝔼[sinThetaSpectralNorm U (Uhat ω) ^ 2] ≤ min (2^32 * (τ^2 * |m| * σ_r(A)^2 + τ^4 * |m| * |n|) /`
`σ_r(A)^4) 1`. -/
theorem caiZhang_expectation_leftSingularSubspace_bound {Ω m n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {r : ℕ} (hr : 1 ≤ r) {A : Matrix m n ℝ} (hArank : A.rank = r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUA : U * Uᵀ * A = A)
    (hV : V.IsOrthonormalCols) (hAV : A * V * Vᵀ = A)
    {E : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    {τ : ℝ≥0} (hτ : 0 < (τ : ℝ))
    (hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (τ ^ 2) P)
    {v : n → ℝ} (hvar : ∀ i j, ∫ ω, E ω i j ^ 2 ∂P = v j)
    {Uhat : Ω → Matrix m (Fin r) ℝ}
    (hUhat : ∀ ω, IsTopLeftSingularBasis (A + E ω) r (Uhat ω))
    (hUhat_meas : AEStronglyMeasurable (fun ω ↦ Uhat ω * (Uhat ω)ᵀ) P) :
    Integrable (fun ω ↦ sinThetaSpectralNorm U (Uhat ω) ^ 2) P ∧
      ∫ ω, sinThetaSpectralNorm U (Uhat ω) ^ 2 ∂P ≤
        min ((2 ^ 32 : ℝ) * ((τ : ℝ) ^ 2 * Fintype.card m * A.singularValue (r - 1) ^ 2 +
            (τ : ℝ) ^ 4 * Fintype.card m * Fintype.card n) /
          A.singularValue (r - 1) ^ 4) 1 := by
  set N := (Fintype.card m : ℝ)
  set p := (Fintype.card n : ℝ)
  set σ := A.singularValue (r - 1)
  have hσ_pos : 0 < σ := singularValue_pos_of_lt_rank (by omega)
  have hrN : r ≤ Fintype.card m := by simpa using hU.card_le
  have hrp : r ≤ Fintype.card n := by simpa using hV.card_le
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (hr.trans hrN)
  have hp_ge : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (hr.trans hrp)
  have : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let Z : Ω → ℝ := fun ω ↦ sinThetaSpectralNorm U (Uhat ω) ^ 2
  have hZ_meas : AEStronglyMeasurable Z P := by
    have hc : Continuous (fun M : Matrix m m ℝ ↦ spectralNorm (U * Uᵀ - M) ^ 2) :=
      (continuous_spectralNorm.comp (continuous_const.sub continuous_id)).pow 2
    exact (hc.comp_aestronglyMeasurable hUhat_meas).congr
      (ae_of_all _ fun ω ↦ by simp [Z, sinThetaSpectralNorm_def])
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ sq_nonneg _
  have hZ_le_one : ∀ ω, Z ω ≤ 1 := fun ω ↦ by
    have h := sinThetaSpectralNorm_le_one hU (hUhat ω).1
    exact (pow_le_pow_left₀ (sinThetaSpectralNorm_nonneg _ _) h 2).trans_eq (one_pow 2)
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hZ_meas 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hZ_nn ω)]; exact hZ_le_one ω)
  have hZ_exp_le_one : ∫ ω, Z ω ∂P ≤ 1 := by
    refine (integral_mono hZ_int (integrable_const 1) hZ_le_one).trans_eq ?_
    rw [integral_const, smul_eq_mul, probReal_univ, mul_one]
  refine ⟨hZ_int, ?_⟩
  by_cases hlow : σ ^ 2 < 2 ^ 15 * (τ : ℝ) ^ 2 * (√(N * p) + N)
  · suffices hmin : 1 ≤ (2 ^ 32 : ℝ) * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) /
        σ ^ 4 by
      rw [min_eq_right hmin]; exact hZ_exp_le_one
    rw [le_div_iff₀ (pow_pos hσ_pos 4)]
    have hcase : σ ^ 2 ≤ 2 ^ 16 * (τ : ℝ) ^ 2 * √(N * p) ∨
        σ ^ 2 ≤ 2 ^ 16 * (τ : ℝ) ^ 2 * N := by
      rcases le_total N √(N * p) with hle | hle
      · left; nlinarith only [hlow, hle, sq_nonneg (τ : ℝ)]
      · right; nlinarith only [hlow, hle, sq_nonneg (τ : ℝ)]
    rcases hcase with h1 | h2
    · have h1sq : σ ^ 4 ≤ 2 ^ 32 * (τ : ℝ) ^ 4 * N * p := by
        have h := pow_le_pow_left₀ (sq_nonneg σ) h1 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h
        nlinarith only [h, sq_nonneg ((τ : ℝ) ^ 2)]
      linarith only [h1sq, (by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2)]
    · have h2mul : σ ^ 4 ≤ 2 ^ 16 * (τ : ℝ) ^ 2 * N * σ ^ 2 := by
        nlinarith only [h2, sq_nonneg σ]
      linarith only [h2mul, (by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2),
        (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p)]
  push Not at hlow
  have hσ_high : 2 ^ 15 * (τ : ℝ) ^ 2 * (√(N * p) + N) ≤ σ ^ 2 := hlow
  have hc_nn : 0 ≤ ∑ j : n, v j := Finset.sum_nonneg fun j _ ↦ by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty m)
    rw [← hvar i₀ j]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hc_le : ∑ j : n, v j ≤ 2 * p * (τ : ℝ) ^ 2 := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty m)
    calc ∑ j : n, v j = ∑ j : n, ∫ ω, E ω i₀ j ^ 2 ∂P :=
          Finset.sum_congr rfl fun j _ ↦ (hvar i₀ j).symm
      _ ≤ ∑ _ : n, (2 * (τ : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ integral_sq_le_two_mul_sq_of_hasSubgaussianMGF (hE i₀ j)
      _ = 2 * p * (τ : ℝ) ^ 2 := by simp [p]; ring
  let c : ℝ := ∑ j : n, v j
  let X₁ : Ω → ℝ := fun ω ↦ spectralNorm (E ω * V)
  let X₂ : Ω → ℝ := fun ω ↦ spectralNorm (E ω * (E ω)ᵀ - c • (1 : Matrix m m ℝ))
  have hE_aem : AEMeasurable E P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      (hE i j).integrable.aemeasurable
  have hX₁_aem : AEStronglyMeasurable X₁ P :=
    (continuous_spectralNorm.comp (continuous_id.matrix_mul
      continuous_const)).measurable.comp_aemeasurable hE_aem |>.aestronglyMeasurable
  have hX₂_aem : AEStronglyMeasurable X₂ P :=
    (continuous_spectralNorm.comp ((continuous_id.matrix_mul
      continuous_id.matrix_transpose).sub continuous_const)).measurable.comp_aemeasurable
      hE_aem |>.aestronglyMeasurable
  let X₁' := hX₁_aem.mk X₁
  let X₂' := hX₂_aem.mk X₂
  have hX₁_eq : X₁ =ᵐ[P] X₁' := hX₁_aem.ae_eq_mk
  have hX₂_eq : X₂ =ᵐ[P] X₂' := hX₂_aem.ae_eq_mk
  have hX₁_meas' : Measurable X₁' := hX₁_aem.stronglyMeasurable_mk.measurable
  have hX₂_meas' : Measurable X₂' := hX₂_aem.stronglyMeasurable_mk.measurable
  have hX₁_sq : Integrable (fun ω ↦ X₁ ω ^ 2) P ∧
      ∫ ω, X₁ ω ^ 2 ∂P ≤ 23296 * (τ : ℝ) ^ 2 * N := by
    have htail := integral_sq_le_of_exp_sqrt_linear_tail hX₁_aem
      (fun _ ↦ spectralNorm_nonneg _) (u := 16 * (τ : ℝ) * √N) (a := 0) (b := 8 * τ)
      (by positivity) le_rfl (by positivity) fun k ↦ by
        have hsqrt_le : √(Fintype.card m) + √(Fintype.card (Fin r)) ≤ 2 * √N := by
          have hr_le : √(Fintype.card (Fin r)) ≤ √N :=
            Real.sqrt_le_sqrt (by simp [N, hrN])
          dsimp [N]; linarith only [hr_le]
        have hsub : {ω | 16 * (τ : ℝ) * √N + 0 * √k + 8 * τ * k < X₁ ω} ⊆
            {ω | 8 * τ * (√(Fintype.card m) + √(Fintype.card (Fin r)) + k) < X₁ ω} := by
          intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
          have hmul : 8 * (τ : ℝ) * (√(Fintype.card m) + √(Fintype.card (Fin r)) + k) ≤
              16 * τ * √N + 0 * √k + 8 * τ * k := by nlinarith only [hsqrt_le, hτ.le]
          linarith only [hω, hmul]
        refine (measureReal_mono hsub).trans
          ((Matrix.iIndepFun.measureReal_spectralNorm_mul_isOrthonormalCols_gt_le hindep
            hE hV (Nat.cast_nonneg k)).trans ?_)
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
        linarith only [hk2]
    refine ⟨htail.1, htail.2.trans ?_⟩
    rw [zero_pow two_ne_zero, mul_zero, add_zero, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      mul_pow]
    nlinarith only [sq_nonneg (τ : ℝ), hN_ge]
  have hX₂_sq : Integrable (fun ω ↦ X₂ ω ^ 2) P ∧
      ∫ ω, X₂ ω ^ 2 ∂P ≤ 3 * 10 ^ 7 * ((τ : ℝ) ^ 4 * N * p + (τ : ℝ) ^ 2 * N * σ ^ 2) := by
    have htail := integral_sq_le_of_exp_sqrt_linear_tail hX₂_aem
      (fun _ ↦ spectralNorm_nonneg _)
      (u := 256 * (τ : ℝ) ^ 2 * (√(N * p) + N))
      (a := 256 * (τ : ℝ) ^ 2 * √p) (b := 256 * (τ : ℝ) ^ 2)
      (by positivity) (by positivity) (by positivity) fun k ↦ by
        have hpk : √((Fintype.card n : ℝ) * k) = √p * √k :=
          Real.sqrt_mul (Nat.cast_nonneg _) (k : ℝ)
        have hthr : 256 * (τ : ℝ) ^ 2 * (√(N * p) + N) + 256 * (τ : ℝ) ^ 2 * √p * √k +
            256 * (τ : ℝ) ^ 2 * k =
            256 * (τ : ℝ) ^ 2 * (√(Fintype.card m * Fintype.card n) + Fintype.card m +
              √(Fintype.card n * k) + k) := by
          rw [hpk]; dsimp only [N, p]; ring
        have heq : {ω | 256 * (τ : ℝ) ^ 2 * (√(N * p) + N) + 256 * (τ : ℝ) ^ 2 * √p * √k +
            256 * (τ : ℝ) ^ 2 * k < X₂ ω} =
            {ω | 256 * (τ : ℝ) ^ 2 * (√(Fintype.card m * Fintype.card n) + Fintype.card m +
              √(Fintype.card n * k) + k) < X₂ ω} := by
          simp only [hthr]
        rw [heq]
        exact Matrix.iIndepFun.measureReal_spectralNorm_mul_transpose_sub_diag_gt_le hindep hE hvar
          (Nat.cast_nonneg k)
    refine ⟨htail.1, htail.2.trans ?_⟩
    have hsqrt_np : √(N * p) ^ 2 = N * p := Real.sq_sqrt (by positivity)
    have hsqrt_p : √p ^ 2 = p := Real.sq_sqrt (by positivity)
    have husq : (256 * (τ : ℝ) ^ 2 * (√(N * p) + N)) ^ 2 ≤
        131072 * ((τ : ℝ) ^ 4 * N * p) + 131072 * ((τ : ℝ) ^ 4 * N ^ 2) := by
      have h2 : (√(N * p) + N) ^ 2 ≤ 2 * (N * p + N ^ 2) := by
        nlinarith only [sq_nonneg (√(N * p) - N), hsqrt_np]
      calc (256 * (τ : ℝ) ^ 2 * (√(N * p) + N)) ^ 2
          = 65536 * (τ : ℝ) ^ 4 * (√(N * p) + N) ^ 2 := by ring
        _ ≤ 65536 * (τ : ℝ) ^ 4 * (2 * (N * p + N ^ 2)) := by gcongr
        _ = 131072 * ((τ : ℝ) ^ 4 * N * p) + 131072 * ((τ : ℝ) ^ 4 * N ^ 2) := by ring
    have hN2 : (τ : ℝ) ^ 4 * N ^ 2 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2 := by
      have h1 : (τ : ℝ) ^ 2 * N ≤ σ ^ 2 := by
        have : 0 ≤ √(N * p) := Real.sqrt_nonneg _
        nlinarith only [hσ_high, this, hτ.le]
      have hprod : ((τ : ℝ) ^ 2 * N) * ((τ : ℝ) ^ 2 * N) ≤ ((τ : ℝ) ^ 2 * N) * σ ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [hprod]
    have hasq : (256 * (τ : ℝ) ^ 2 * √p) ^ 2 ≤ 65536 * ((τ : ℝ) ^ 4 * N * p) := by
      rw [mul_pow, mul_pow, hsqrt_p]
      have hmul : 65536 * (τ : ℝ) ^ 4 * p ≤ 65536 * (τ : ℝ) ^ 4 * N * p := by
        calc 65536 * (τ : ℝ) ^ 4 * p = (65536 * (τ : ℝ) ^ 4 * p) * 1 := by ring
          _ ≤ (65536 * (τ : ℝ) ^ 4 * p) * N := mul_le_mul_of_nonneg_left hN_ge (by positivity)
          _ = 65536 * (τ : ℝ) ^ 4 * N * p := by ring
      linarith only [hmul]
    have hbsq : (256 * (τ : ℝ) ^ 2) ^ 2 ≤ 65536 * ((τ : ℝ) ^ 4 * N * p) := by
      rw [mul_pow]
      have hnp : (1 : ℝ) ≤ N * p := one_le_mul_of_one_le_of_one_le hN_ge hp_ge
      have hmul : 65536 * (τ : ℝ) ^ 4 * 1 ≤ 65536 * (τ : ℝ) ^ 4 * (N * p) :=
        mul_le_mul_of_nonneg_left hnp (by positivity)
      linarith only [hmul]
    linarith only [husq, hN2, hasq, hbsq,
      (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p),
      (by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2)]
  let G : Set Ω := {ω | X₁' ω ≤ σ / 8 ∧ X₂' ω ≤ σ ^ 2 / 8}
  have hG_meas : MeasurableSet G :=
    (hX₁_meas' measurableSet_Iic).inter (hX₂_meas' measurableSet_Iic)
  have hbad_1 : P.real {ω | σ / 8 < X₁' ω} ≤ 2 ^ 17 * (τ : ℝ) ^ 2 / σ ^ 2 := by
    have hcongr : P.real {ω | σ / 8 < X₁' ω} = P.real {ω | σ / 8 < X₁ ω} := by
      refine measureReal_congr ?_
      filter_upwards [hX₁_eq] with ω hω; simp [hω]
    rw [hcongr]
    have ht1_nn : 0 ≤ (σ / (256 * (τ : ℝ))) := by positivity
    have hsqrt_le : √(Fintype.card m) + √(Fintype.card (Fin r)) ≤ 2 * √N := by
      have hr_le : √(Fintype.card (Fin r)) ≤ √N := Real.sqrt_le_sqrt (by simp [N, hrN])
      dsimp [N]; linarith only [hr_le]
    have h16 : 16 * (τ : ℝ) * √N ≤ 3 * σ / 32 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]
      have hnp : 0 ≤ √(N * p) := Real.sqrt_nonneg _
      have h215 : 2 ^ 15 * (τ : ℝ) ^ 2 * N ≤ σ ^ 2 := by nlinarith only [hσ_high, hnp, hτ.le]
      nlinarith only [h215]
    have hsub : {ω | σ / 8 < X₁ ω} ⊆
        {ω | 8 * τ * (√(Fintype.card m) + √(Fintype.card (Fin r)) + σ / (256 * τ)) < X₁ ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h256 : 8 * (τ : ℝ) * (σ / (256 * τ)) = σ / 32 := by field_simp [hτ.ne']; ring
      have hm := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 8 * (τ : ℝ))
      linarith only [hω, hm, h16, h256]
    refine (measureReal_mono hsub).trans
      ((Matrix.iIndepFun.measureReal_spectralNorm_mul_isOrthonormalCols_gt_le hindep
        hE hV ht1_nn).trans ?_)
    have hpos : 0 < (σ / (256 * (τ : ℝ))) ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left (exp_neg_le_inv_of_pos hpos) zero_le_two).trans ?_
    rw [div_pow, inv_div]
    have h1 : 2 * ((256 * (τ : ℝ)) ^ 2 / σ ^ 2) = 2 ^ 17 * (τ : ℝ) ^ 2 / σ ^ 2 := by ring
    exact h1.le
  have hbad_2 : P.real {ω | σ ^ 2 / 8 < X₂' ω} ≤
      2 ^ 28 * ((τ : ℝ) ^ 4 * N * p + (τ : ℝ) ^ 2 * N * σ ^ 2) / σ ^ 4 := by
    have hcongr : P.real {ω | σ ^ 2 / 8 < X₂' ω} = P.real {ω | σ ^ 2 / 8 < X₂ ω} := by
      refine measureReal_congr ?_
      filter_upwards [hX₂_eq] with ω hω; simp [hω]
    rw [hcongr]
    let t₀ := min (σ ^ 4 / (67108864 * (τ : ℝ) ^ 4 * p)) (σ ^ 2 / (8192 * (τ : ℝ) ^ 2))
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
    have h1 : 256 * (τ : ℝ) ^ 2 * (√(N * p) + N) ≤ σ ^ 2 / 16 := by nlinarith only [hσ_high]
    have hpt : √(p * t₀) ≤ σ ^ 2 / (8192 * (τ : ℝ) ^ 2) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), div_pow]
      have hm1 : t₀ ≤ σ ^ 4 / (67108864 * (τ : ℝ) ^ 4 * p) := min_le_left _ _
      calc p * t₀ ≤ p * (σ ^ 4 / (67108864 * (τ : ℝ) ^ 4 * p)) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = (σ ^ 2) ^ 2 / (8192 * (τ : ℝ) ^ 2) ^ 2 := by
            field_simp [(by positivity : p ≠ 0)]; ring
    have ht₀_le : t₀ ≤ σ ^ 2 / (8192 * (τ : ℝ) ^ 2) := min_le_right _ _
    have h2 : 256 * (τ : ℝ) ^ 2 * (√(p * t₀) + t₀) ≤ σ ^ 2 / 16 := by
      calc 256 * (τ : ℝ) ^ 2 * (√(p * t₀) + t₀)
          ≤ 256 * (τ : ℝ) ^ 2 * (σ ^ 2 / (8192 * (τ : ℝ) ^ 2) +
              σ ^ 2 / (8192 * (τ : ℝ) ^ 2)) := by gcongr
        _ = σ ^ 2 / 16 := by field_simp [hτ.ne']; ring
    have hsub : {ω | σ ^ 2 / 8 < X₂ ω} ⊆
        {ω | 256 * (τ : ℝ) ^ 2 * (√(Fintype.card m * Fintype.card n) + Fintype.card m +
          √(Fintype.card n * t₀) + t₀) < X₂ ω} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      have hN' : (Fintype.card m : ℝ) = N := rfl
      have hp' : (Fintype.card n : ℝ) = p := rfl
      rw [hN', hp']
      linarith only [hω, h1, h2]
    refine (measureReal_mono hsub).trans
      ((Matrix.iIndepFun.measureReal_spectralNorm_mul_transpose_sub_diag_gt_le hindep hE hvar
        ht₀_pos.le).trans ?_)
    refine (mul_le_mul_of_nonneg_left (exp_neg_le_inv_of_pos ht₀_pos) zero_le_two).trans ?_
    have hinv_le : t₀⁻¹ ≤
        67108864 * (τ : ℝ) ^ 4 * p / σ ^ 4 + 8192 * (τ : ℝ) ^ 2 / σ ^ 2 := by
      dsimp only [t₀]
      rcases le_total (σ ^ 4 / (67108864 * (τ : ℝ) ^ 4 * p))
          (σ ^ 2 / (8192 * (τ : ℝ) ^ 2)) with h | h
      · rw [min_eq_left h, inv_div]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h, inv_div]
        exact le_add_of_nonneg_left (by positivity)
    calc 2 * t₀⁻¹
        ≤ 2 * (67108864 * (τ : ℝ) ^ 4 * p / σ ^ 4 + 8192 * (τ : ℝ) ^ 2 / σ ^ 2) := by
          gcongr
      _ ≤ 2 ^ 28 * ((τ : ℝ) ^ 4 * N * p + (τ : ℝ) ^ 2 * N * σ ^ 2) / σ ^ 4 := by
          rw [show 8192 * (τ : ℝ) ^ 2 / σ ^ 2 = 8192 * (τ : ℝ) ^ 2 * σ ^ 2 / σ ^ 4 by
            field_simp [hσ_pos.ne']]
          rw [← add_div, ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hp_tau : 67108864 * (τ : ℝ) ^ 4 * p ≤ 67108864 * (τ : ℝ) ^ 4 * N * p := by
            calc 67108864 * (τ : ℝ) ^ 4 * p = (67108864 * (τ : ℝ) ^ 4 * p) * 1 := by ring
              _ ≤ (67108864 * (τ : ℝ) ^ 4 * p) * N :=
                  mul_le_mul_of_nonneg_left hN_ge (by positivity)
              _ = 67108864 * (τ : ℝ) ^ 4 * N * p := by ring
          have hs_tau : 8192 * (τ : ℝ) ^ 2 * σ ^ 2 ≤ 8192 * (τ : ℝ) ^ 2 * N * σ ^ 2 := by
            calc 8192 * (τ : ℝ) ^ 2 * σ ^ 2 = (8192 * (τ : ℝ) ^ 2 * σ ^ 2) * 1 := by ring
              _ ≤ (8192 * (τ : ℝ) ^ 2 * σ ^ 2) * N :=
                  mul_le_mul_of_nonneg_left hN_ge (by positivity)
              _ = 8192 * (τ : ℝ) ^ 2 * N * σ ^ 2 := by ring
          linarith only [hp_tau, hs_tau,
            (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p),
            (by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2)]
  have hGc : P.real Gᶜ ≤ P.real {ω | σ / 8 < X₁' ω} + P.real {ω | σ ^ 2 / 8 < X₂' ω} := by
    have hsub : Gᶜ ⊆ {ω | σ / 8 < X₁' ω} ∪ {ω | σ ^ 2 / 8 < X₂' ω} := by
      intro ω hω; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
      simpa only [Set.mem_union, Set.mem_ofPred_eq] using hω
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  let Y : Ω → ℝ := fun ω ↦
    64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * X₁ ω ^ 2 / σ ^ 4 + 32 * X₂ ω ^ 2 / σ ^ 4
  have hY_int : Integrable Y P :=
    ((hX₁_sq.1.const_mul _).div_const _).add ((hX₂_sq.1.const_mul _).div_const _)
  have hZ_split : ∀ᵐ ω ∂P, Z ω ≤ Y ω + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hX₁_eq, hX₂_eq] with ω h1 h2
    by_cases hG : ω ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hG), add_zero]
      have hG1 : X₁ ω ≤ σ / 8 := by rw [h1]; exact hG.1
      have hG2 : X₂ ω ≤ σ ^ 2 / 8 := by rw [h2]; exact hG.2
      have hcz := caiZhang_leftSingularSubspace_gram_bound hr hArank hU hUA hV hAV (hUhat ω)
        hc_nn hG1 hG2
      have hsq1 := pow_le_pow_left₀ (sinThetaSpectralNorm_nonneg _ _) hcz 2
      have hsq_c : (σ + Real.sqrt c) ^ 2 ≤ 2 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) := by
        have h1' : (σ + Real.sqrt c) ^ 2 ≤ 2 * (σ ^ 2 + Real.sqrt c ^ 2) := by
          nlinarith only [sq_nonneg (σ - Real.sqrt c)]
        rw [Real.sq_sqrt hc_nn] at h1'
        linarith only [h1', hc_le]
      have h2sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith only [sq_nonneg (a - b)]
      have hsq1' : Z ω ≤ 16 * ((σ + Real.sqrt c) * X₁ ω / σ ^ 2 + X₂ ω / σ ^ 2) ^ 2 := by
        calc Z ω ≤ (4 * ((σ + Real.sqrt c) * X₁ ω / σ ^ 2 + X₂ ω / σ ^ 2)) ^ 2 := hsq1
          _ = 16 * ((σ + Real.sqrt c) * X₁ ω / σ ^ 2 + X₂ ω / σ ^ 2) ^ 2 := by ring
      have h16 := h2sq ((σ + Real.sqrt c) * X₁ ω / σ ^ 2) (X₂ ω / σ ^ 2)
      have h1' : ((σ + Real.sqrt c) * X₁ ω / σ ^ 2) ^ 2 =
          (σ + Real.sqrt c) ^ 2 * X₁ ω ^ 2 / σ ^ 4 := by ring
      have h2' : (X₂ ω / σ ^ 2) ^ 2 = X₂ ω ^ 2 / σ ^ 4 := by ring
      rw [h1', h2'] at h16
      have hmul : 32 * ((σ + Real.sqrt c) ^ 2 * X₁ ω ^ 2 / σ ^ 4) ≤
          64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * X₁ ω ^ 2 / σ ^ 4 := by
        rw [← mul_div_assoc, show 64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * X₁ ω ^ 2 =
            32 * (2 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2)) * X₁ ω ^ 2 by ring, mul_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)) (by norm_num)
      have h32b : 32 * (X₂ ω ^ 2 / σ ^ 4) = 32 * X₂ ω ^ 2 / σ ^ 4 := by ring
      dsimp only [Y]
      linarith only [hsq1', h16, hmul, h32b]
    · rw [Set.indicator_of_mem hG]
      have hY_nn : 0 ≤ Y ω := by positivity
      linarith only [hY_nn, hZ_le_one ω]
  have hind_int : Integrable (Gᶜ.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const 1).indicator hG_meas.compl
  have hint_tot := integral_mono_ae hZ_int (hY_int.add hind_int) hZ_split
  simp only [Pi.add_apply] at hint_tot
  rw [integral_add hY_int hind_int, integral_indicator hG_meas.compl, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real.eq_def] at hint_tot
  have hY_int_val : ∫ ω, Y ω ∂P ≤
      (2 ^ 25 + 2 ^ 30 : ℝ) * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
    rw [integral_add ((hX₁_sq.1.const_mul _).div_const _) ((hX₂_sq.1.const_mul _).div_const _),
      integral_div, integral_const_mul, integral_div, integral_const_mul]
    have h1 : 64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * (∫ ω, X₁ ω ^ 2 ∂P) / σ ^ 4 ≤
        2 ^ 25 * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
      have hm1 : 64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * (∫ ω, X₁ ω ^ 2 ∂P) ≤
          64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * (23296 * (τ : ℝ) ^ 2 * N) :=
        mul_le_mul_of_nonneg_left hX₁_sq.2 (by positivity)
      refine div_le_div_of_nonneg_right (hm1.trans ?_) (by positivity)
      have hexp1 : 64 * (σ ^ 2 + 2 * p * (τ : ℝ) ^ 2) * (23296 * (τ : ℝ) ^ 2 * N) =
          1490944 * ((τ : ℝ) ^ 2 * N * σ ^ 2) + 2981888 * ((τ : ℝ) ^ 4 * N * p) := by ring
      linarith only [hexp1, (by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2),
        (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p)]
    have h2 : 32 * (∫ ω, X₂ ω ^ 2 ∂P) / σ ^ 4 ≤
        2 ^ 30 * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith only [hX₂_sq.2, (by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2),
        (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p)]
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hbad_tot : (P Gᶜ).toReal ≤
      (2 ^ 17 + 2 ^ 28 : ℝ) * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
    have hbad_1' : 2 ^ 17 * (τ : ℝ) ^ 2 / σ ^ 2 ≤
        2 ^ 17 * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
      rw [show 2 ^ 17 * (τ : ℝ) ^ 2 / σ ^ 2 = 2 ^ 17 * (τ : ℝ) ^ 2 * σ ^ 2 / σ ^ 4 by
        field_simp [hσ_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hmul : 2 ^ 17 * (τ : ℝ) ^ 2 * σ ^ 2 ≤ 2 ^ 17 * (τ : ℝ) ^ 2 * N * σ ^ 2 := by
        calc 2 ^ 17 * (τ : ℝ) ^ 2 * σ ^ 2 = (2 ^ 17 * (τ : ℝ) ^ 2 * σ ^ 2) * 1 := by ring
          _ ≤ (2 ^ 17 * (τ : ℝ) ^ 2 * σ ^ 2) * N :=
              mul_le_mul_of_nonneg_left hN_ge (by positivity)
          _ = 2 ^ 17 * (τ : ℝ) ^ 2 * N * σ ^ 2 := by ring
      linarith only [hmul, (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p)]
    calc (P Gᶜ).toReal = P.real Gᶜ := rfl
      _ ≤ P.real {ω | σ / 8 < X₁' ω} + P.real {ω | σ ^ 2 / 8 < X₂' ω} := hGc
      _ ≤ 2 ^ 17 * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 +
            2 ^ 28 * ((τ : ℝ) ^ 4 * N * p + (τ : ℝ) ^ 2 * N * σ ^ 2) / σ ^ 4 :=
          add_le_add (hbad_1.trans hbad_1') hbad_2
      _ = (2 ^ 17 + 2 ^ 28 : ℝ) * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
          ring
  have hcomb : ∫ ω, Z ω ∂P ≤
      (2 ^ 32 : ℝ) * ((τ : ℝ) ^ 2 * N * σ ^ 2 + (τ : ℝ) ^ 4 * N * p) / σ ^ 4 := by
    have hsum := add_le_add hY_int_val hbad_tot
    refine hint_tot.trans (hsum.trans ?_)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [(by positivity : 0 ≤ (τ : ℝ) ^ 2 * N * σ ^ 2),
      (by positivity : 0 ≤ (τ : ℝ) ^ 4 * N * p)]
  exact le_min hcomb hZ_exp_le_one

/-- **Cai–Zhang (2018) expectation right singular subspace perturbation bound**: obtained by
transposing `Matrix.caiZhang_expectation_leftSingularSubspace_bound`, exchanging `|m| ↔ |n|`. -/
theorem caiZhang_expectation_rightSingularSubspace_bound {Ω m n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {r : ℕ} (hr : 1 ≤ r) {A : Matrix m n ℝ} (hArank : A.rank = r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUA : U * Uᵀ * A = A)
    (hV : V.IsOrthonormalCols) (hAV : A * V * Vᵀ = A)
    {E : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    {τ : ℝ≥0} (hτ : 0 < (τ : ℝ))
    (hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (τ ^ 2) P)
    {v : m → ℝ} (hvar : ∀ i j, ∫ ω, E ω i j ^ 2 ∂P = v i)
    {Vhat : Ω → Matrix n (Fin r) ℝ}
    (hVhat : ∀ ω, IsTopLeftSingularBasis (A + E ω)ᵀ r (Vhat ω))
    (hVhat_meas : AEStronglyMeasurable (fun ω ↦ Vhat ω * (Vhat ω)ᵀ) P) :
    Integrable (fun ω ↦ sinThetaSpectralNorm V (Vhat ω) ^ 2) P ∧
      ∫ ω, sinThetaSpectralNorm V (Vhat ω) ^ 2 ∂P ≤
        min ((2 ^ 32 : ℝ) * ((τ : ℝ) ^ 2 * Fintype.card n * A.singularValue (r - 1) ^ 2 +
            (τ : ℝ) ^ 4 * Fintype.card n * Fintype.card m) /
          A.singularValue (r - 1) ^ 4) 1 := by
  have hArankT : Aᵀ.rank = r := by simpa using hArank
  have hVAT : V * Vᵀ * Aᵀ = Aᵀ := by
    simpa [transpose_mul, transpose_transpose, Matrix.mul_assoc] using congrArg transpose hAV
  have hAUT : Aᵀ * U * Uᵀ = Aᵀ := by
    simpa [transpose_mul, transpose_transpose, Matrix.mul_assoc] using congrArg transpose hUA
  let e : (n × m) ≃ (m × n) := Equiv.prodComm n m
  have hindepT : iIndepFun (fun p : n × m ↦ fun ω ↦ (E ω)ᵀ p.1 p.2) P :=
    hindep.precomp e.injective
  have hres := caiZhang_expectation_leftSingularSubspace_bound hr hArankT hV hVAT hU hAUT
    hindepT hτ (fun i j ↦ hE j i) (v := v) (fun i j ↦ hvar j i)
    (fun ω ↦ by simpa [transpose_add] using hVhat ω) hVhat_meas
  simpa only [singularValue_transpose] using hres

private lemma hasSubgaussianMGF_and_secondMoment_one_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) :
    HasSubgaussianMGF X (1 ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hsub : HasSubgaussianMGF X (1 ^ 2) P :=
    { integrable_exp_mul := fun t ↦ by
        change Integrable ((fun x ↦ exp (t * x)) ∘ X) P
        rw [← integrable_map_measure (by fun_prop) hX.aemeasurable, hX.map_eq]
        exact integrable_exp_mul_gaussianReal t
      mgf_le := fun t ↦ by rw [mgf_gaussianReal hX t]; simp }
  have hsq : ∫ ω, X ω ^ 2 ∂P = 1 := by
    have hmap : ∫ ω, X ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
      rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa [hmap] using hv
  exact ⟨hsub, hsq⟩

/-- **Unit-variance Gaussian Cai–Zhang bound (left singular subspace)**: specialization of
`Matrix.caiZhang_expectation_leftSingularSubspace_bound` to independent `gaussianReal 0 1`
entries (`τ = 1, v = 1`). -/
theorem caiZhang_expectation_leftSingularSubspace_gaussian {Ω m n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {r : ℕ} (hr : 1 ≤ r) {A : Matrix m n ℝ} (hArank : A.rank = r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUA : U * Uᵀ * A = A)
    (hV : V.IsOrthonormalCols) (hAV : A * V * Vᵀ = A)
    {E : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    (hgauss : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 1) P)
    {Uhat : Ω → Matrix m (Fin r) ℝ}
    (hUhat : ∀ ω, IsTopLeftSingularBasis (A + E ω) r (Uhat ω))
    (hUhat_meas : AEStronglyMeasurable (fun ω ↦ Uhat ω * (Uhat ω)ᵀ) P) :
    Integrable (fun ω ↦ sinThetaSpectralNorm U (Uhat ω) ^ 2) P ∧
      ∫ ω, sinThetaSpectralNorm U (Uhat ω) ^ 2 ∂P ≤
        min ((2 ^ 32 : ℝ) * Fintype.card m *
            (A.singularValue (r - 1) ^ 2 + Fintype.card n) /
          A.singularValue (r - 1) ^ 4) 1 := by
  have hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (1 ^ 2) P := fun i j ↦
    (hasSubgaussianMGF_and_secondMoment_one_of_gaussian (hgauss i j)).1
  have hvar : ∀ i j, ∫ ω, E ω i j ^ 2 ∂P = (1 : ℝ) := fun i j ↦
    (hasSubgaussianMGF_and_secondMoment_one_of_gaussian (hgauss i j)).2
  have hres := caiZhang_expectation_leftSingularSubspace_bound hr hArank hU hUA hV hAV
    hindep (τ := 1) zero_lt_one hE (v := fun _ ↦ 1) hvar hUhat hUhat_meas
  simpa only [NNReal.coe_one, one_pow, one_mul, mul_add, mul_assoc] using
    (by simpa [mul_add, mul_assoc] using hres :
      Integrable (fun ω ↦ sinThetaSpectralNorm U (Uhat ω) ^ 2) P ∧
        ∫ ω, sinThetaSpectralNorm U (Uhat ω) ^ 2 ∂P ≤
          min ((2 ^ 32 : ℝ) * Fintype.card m *
              (A.singularValue (r - 1) ^ 2 + Fintype.card n) /
            A.singularValue (r - 1) ^ 4) 1)

/-- **Unit-variance Gaussian Cai–Zhang bound (right singular subspace)**: specialization of
`Matrix.caiZhang_expectation_rightSingularSubspace_bound` to independent `gaussianReal 0 1`
entries (`τ = 1, v = 1`). -/
theorem caiZhang_expectation_rightSingularSubspace_gaussian {Ω m n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {r : ℕ} (hr : 1 ≤ r) {A : Matrix m n ℝ} (hArank : A.rank = r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUA : U * Uᵀ * A = A)
    (hV : V.IsOrthonormalCols) (hAV : A * V * Vᵀ = A)
    {E : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    (hgauss : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 1) P)
    {Vhat : Ω → Matrix n (Fin r) ℝ}
    (hVhat : ∀ ω, IsTopLeftSingularBasis (A + E ω)ᵀ r (Vhat ω))
    (hVhat_meas : AEStronglyMeasurable (fun ω ↦ Vhat ω * (Vhat ω)ᵀ) P) :
    Integrable (fun ω ↦ sinThetaSpectralNorm V (Vhat ω) ^ 2) P ∧
      ∫ ω, sinThetaSpectralNorm V (Vhat ω) ^ 2 ∂P ≤
        min ((2 ^ 32 : ℝ) * Fintype.card n *
            (A.singularValue (r - 1) ^ 2 + Fintype.card m) /
          A.singularValue (r - 1) ^ 4) 1 := by
  have hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (1 ^ 2) P := fun i j ↦
    (hasSubgaussianMGF_and_secondMoment_one_of_gaussian (hgauss i j)).1
  have hvar : ∀ i j, ∫ ω, E ω i j ^ 2 ∂P = (1 : ℝ) := fun i j ↦
    (hasSubgaussianMGF_and_secondMoment_one_of_gaussian (hgauss i j)).2
  have hres := caiZhang_expectation_rightSingularSubspace_bound hr hArank hU hUA hV hAV
    hindep (τ := 1) zero_lt_one hE (v := fun _ ↦ 1) hvar hVhat hVhat_meas
  simpa only [NNReal.coe_one, one_pow, one_mul, mul_add, mul_assoc] using
    (by simpa [mul_add, mul_assoc] using hres :
      Integrable (fun ω ↦ sinThetaSpectralNorm V (Vhat ω) ^ 2) P ∧
        ∫ ω, sinThetaSpectralNorm V (Vhat ω) ^ 2 ∂P ≤
          min ((2 ^ 32 : ℝ) * Fintype.card n *
              (A.singularValue (r - 1) ^ 2 + Fintype.card m) /
            A.singularValue (r - 1) ^ 4) 1)

end Expectation

/-! ### 2. Concrete `Fin 2` Witnesses and Gaussian Inhabitation -/

section Witnesses

/-- Aligned rank-`1` witness in `ℝ²`: identical subspaces have `sinThetaSpectralNorm = 0` and
cross-overlap singular value `1`. -/
theorem sinThetaSpectralNorm_diag_fin_two_witness :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    U.IsOrthonormalCols ∧ sinThetaSpectralNorm U U = 0 ∧
      (Uᵀ * U).singularValue 0 = 1 := by
  intro U
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hpyth := sinThetaSpectralNorm_sq_add_singularValue_sq_eq_one (r := 1) le_rfl hU hU
  rw [sinThetaSpectralNorm_self, zero_pow two_ne_zero, zero_add] at hpyth
  have h1 : (Uᵀ * U).singularValue 0 = 1 :=
    (sq_eq_one_iff.mp hpyth).resolve_right (by linarith [singularValue_nonneg (Uᵀ * U) 0])
  exact ⟨hU, sinThetaSpectralNorm_self U, h1⟩

/-- Orthogonal rank-`1` witness in `ℝ²`: `e₀` and `e₁` achieve `sinThetaSpectralNorm = 1` and
cross-overlap singular value `0`. -/
theorem sinThetaSpectralNorm_orth_fin_two_witness :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Uhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    U.IsOrthonormalCols ∧ Uhat.IsOrthonormalCols ∧
      sinThetaSpectralNorm U Uhat = 1 ∧ (Uᵀ * Uhat).singularValue 0 = 0 := by
  intro U Uhat
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hUhat : Uhat.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Uhat, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : Uᵀ * Uhat = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [U, Uhat, Matrix.mul_apply, Fin.sum_univ_two]
  have hsv : (Uᵀ * Uhat).singularValue 0 = 0 := by rw [h0, singularValue_zero]
  have hpyth := sinThetaSpectralNorm_sq_add_singularValue_sq_eq_one (r := 1) le_rfl hU hUhat
  rw [hsv, zero_pow two_ne_zero, add_zero] at hpyth
  have h1 : sinThetaSpectralNorm U Uhat = 1 :=
    (sq_eq_one_iff.mp hpyth).resolve_right (by linarith [sinThetaSpectralNorm_nonneg U Uhat])
  exact ⟨hU, hUhat, h1, hsv⟩

private noncomputable def topUnitVec2 (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  let a := G 0 0
  let b := G 0 1
  let d := G 1 1
  let lam := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
  let w₀ : ℝ := if a = d ∧ b = 0 then 1 else if d ≤ a then lam - d else b
  let w₁ : ℝ := if a = d ∧ b = 0 then 0 else if d ≤ a then b else lam - a
  let r := Real.sqrt (w₀ ^ 2 + w₁ ^ 2)
  Matrix.of ![![w₀ / r], ![w₁ / r]]

private lemma measurable_topUnitVec2 :
    Measurable (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ topUnitVec2 G) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have ma : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ G 0 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have mb : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ G 0 1 :=
    (measurable_pi_apply 1).comp (measurable_pi_apply 0)
  have md : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ G 1 1 :=
    (measurable_pi_apply 1).comp (measurable_pi_apply 1)
  have mlam : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦
      (G 0 0 + G 1 1 + Real.sqrt ((G 0 0 - G 1 1) ^ 2 + 4 * G 0 1 ^ 2)) / 2 := by
    fun_prop
  have mcond1 : MeasurableSet {G : Matrix (Fin 2) (Fin 2) ℝ | G 0 0 = G 1 1 ∧ G 0 1 = 0} :=
    (measurableSet_eq_fun ma md).inter (measurableSet_eq_fun mb measurable_const)
  have mcond2 : MeasurableSet {G : Matrix (Fin 2) (Fin 2) ℝ | G 1 1 ≤ G 0 0} :=
    measurableSet_le md ma
  have mw₀ : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦
      if G 0 0 = G 1 1 ∧ G 0 1 = 0 then (1 : ℝ)
      else if G 1 1 ≤ G 0 0 then
        ((G 0 0 + G 1 1 + Real.sqrt ((G 0 0 - G 1 1) ^ 2 + 4 * G 0 1 ^ 2)) / 2) - G 1 1
      else G 0 1 :=
    Measurable.ite mcond1 measurable_const (Measurable.ite mcond2 (mlam.sub md) mb)
  have mw₁ : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦
      if G 0 0 = G 1 1 ∧ G 0 1 = 0 then (0 : ℝ)
      else if G 1 1 ≤ G 0 0 then G 0 1
      else ((G 0 0 + G 1 1 + Real.sqrt ((G 0 0 - G 1 1) ^ 2 + 4 * G 0 1 ^ 2)) / 2) - G 0 0 :=
    Measurable.ite mcond1 measurable_const (Measurable.ite mcond2 mb (mlam.sub ma))
  have mr : Measurable fun G : Matrix (Fin 2) (Fin 2) ℝ ↦
      Real.sqrt ((if G 0 0 = G 1 1 ∧ G 0 1 = 0 then (1 : ℝ)
        else if G 1 1 ≤ G 0 0 then
          ((G 0 0 + G 1 1 + Real.sqrt ((G 0 0 - G 1 1) ^ 2 + 4 * G 0 1 ^ 2)) / 2) - G 1 1
        else G 0 1) ^ 2 +
        (if G 0 0 = G 1 1 ∧ G 0 1 = 0 then (0 : ℝ)
        else if G 1 1 ≤ G 0 0 then G 0 1
        else ((G 0 0 + G 1 1 + Real.sqrt ((G 0 0 - G 1 1) ^ 2 + 4 * G 0 1 ^ 2)) / 2) -
          G 0 0) ^ 2) := ((mw₀.pow_const 2).add (mw₁.pow_const 2)).sqrt
  fin_cases i <;> fin_cases j
  · exact mw₀.div mr
  · exact mw₁.div mr

private lemma isTopLeftSingularBasis_topUnitVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTopLeftSingularBasis M 1 (topUnitVec2 (M * Mᵀ)) := by
  let G := M * Mᵀ
  have hG_symm : G 1 0 = G 0 1 := by
    have h : Gᵀ = G := by simp [G, transpose_mul]
    exact congr_fun (congr_fun h 0) 1
  let a := G 0 0
  let b := G 0 1
  let d := G 1 1
  let disc := (a - d) ^ 2 + 4 * b ^ 2
  let s := Real.sqrt disc
  let lam := (a + d + s) / 2
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt (by dsimp [disc]; positivity)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  let w₀ : ℝ := if a = d ∧ b = 0 then 1 else if d ≤ a then lam - d else b
  let w₁ : ℝ := if a = d ∧ b = 0 then 0 else if d ≤ a then b else lam - a
  have hw_pos : 0 < w₀ ^ 2 + w₁ ^ 2 := by
    by_cases h1 : a = d ∧ b = 0
    · simp [w₀, w₁, h1]
    · by_cases h2 : d ≤ a
      · simp only [w₀, w₁, h1, ↓reduceIte, h2]
        rcases eq_or_ne b 0 with hb | hb
        · have had : d < a := lt_of_le_of_ne h2 (fun he ↦ h1 ⟨he.symm, hb⟩)
          have hpos : 0 < lam - d := by dsimp [lam]; linarith
          positivity
        · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
          linarith [sq_nonneg (lam - d)]
      · push Not at h2
        simp only [w₀, w₁, h1, ↓reduceIte, not_le.mpr h2]
        have hpos : 0 < lam - a := by dsimp [lam]; linarith
        positivity
  let r := Real.sqrt (w₀ ^ 2 + w₁ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hr_sq : r ^ 2 = w₀ ^ 2 + w₁ ^ 2 := Real.sq_sqrt hw_pos.le
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![w₀ / r], ![w₁ / r]]
  have hU_eq : topUnitVec2 G = U := rfl
  rw [hU_eq]
  have hU_orth : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hr_pos.ne']; linarith only [hr_sq]
  have hGw : a * w₀ + b * w₁ = lam * w₀ ∧ b * w₀ + d * w₁ = lam * w₁ := by
    by_cases h1 : a = d ∧ b = 0
    · rcases h1 with ⟨had, hb⟩
      have hs0 : s = 0 := by simp [s, disc, had, hb]
      simp [w₀, w₁, had, hb, lam, hs0]
    · have hchar : (lam - a) * (lam - d) = b ^ 2 := by
        dsimp [lam]; linear_combination (1 / 4 : ℝ) * hs_sq
      by_cases h2 : d ≤ a
      · simp only [w₀, w₁, h1, ↓reduceIte, h2]
        constructor <;> linarith [hchar]
      · simp only [w₀, w₁, h1, ↓reduceIte, h2]
        constructor <;> linarith [hchar]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w₀ / r, w₁ / r]
  let vperp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-w₁ / r, w₀ / r]
  have hU_lin : ∀ y : EuclideanSpace ℝ (Fin 1), U.toEuclideanLin y = y.ofLp 0 • u₀ := fun y ↦ by
    ext i; fin_cases i <;>
      simp [u₀, U, toEuclideanLin_coord', Matrix.mulVec, dotProduct, mul_comm]
  have hu₀_mem : u₀ ∈ LinearMap.range U.toEuclideanLin :=
    ⟨WithLp.toLp 2 ![1], by simp [hU_lin]⟩
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [u₀, Fin.sum_univ_two]
    field_simp [hr_pos.ne']; linarith only [hr_sq]
  have hvperp_norm : ‖vperp‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [vperp, Fin.sum_univ_two]
    field_simp [hr_pos.ne']; linarith only [hr_sq]
  have huv_orth : ⟪u₀, vperp⟫_ℝ = 0 := by
    simp [u₀, vperp, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hGu₀ : G.toEuclideanLin u₀ = lam • u₀ := by
    ext i
    have h01 : G 0 0 * w₀ + G 0 1 * w₁ = lam * w₀ := hGw.1
    have h02 : G 0 1 * w₀ + G 1 1 * w₁ = lam * w₁ := hGw.2
    fin_cases i
    · simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hr_pos.ne']; linarith
    · simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hG_symm]
      field_simp [hr_pos.ne']; linarith
  have hinv : ∀ x ∈ LinearMap.range U.toEuclideanLin,
      G.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
    rintro _ ⟨y, rfl⟩
    refine ⟨lam • y, ?_⟩
    rw [hU_lin, hU_lin, map_smul, hGu₀, PiLp.smul_apply, smul_eq_mul, smul_smul, mul_comm]
  have hGvperp : G.toEuclideanLin vperp = ((a + d - s) / 2) • vperp := by
    ext i
    have htr_id : a + d = lam + (a + d - s) / 2 := by dsimp [lam]; ring
    have h1' : G 0 0 * (-w₁) + G 0 1 * w₀ = ((a + d - s) / 2) * (-w₁) := by
      have h02 : b * w₀ + d * w₁ = lam * w₁ := hGw.2
      change a * (-w₁) + b * w₀ = ((a + d - s) / 2) * (-w₁)
      linear_combination h02 - w₁ * htr_id
    have h2' : G 0 1 * (-w₁) + G 1 1 * w₀ = ((a + d - s) / 2) * w₀ := by
      have h01 : a * w₀ + b * w₁ = lam * w₀ := hGw.1
      change b * (-w₁) + d * w₀ = ((a + d - s) / 2) * w₀
      linear_combination -h01 + w₀ * htr_id
    fin_cases i
    · simp [vperp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hr_pos.ne']; linarith
    · simp [vperp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hG_symm]
      field_simp [hr_pos.ne']; linarith
  have hexpand : ∀ x : EuclideanSpace ℝ (Fin 2),
      x = ⟪u₀, x⟫_ℝ • u₀ + ⟪vperp, x⟫_ℝ • vperp := fun x ↦ by
    ext i
    fin_cases i
    · simp [u₀, vperp, PiLp.inner_apply, Fin.sum_univ_two]
      field_simp [hr_pos.ne']
      linear_combination (norm := ring) x.ofLp 0 * hr_sq
    · simp [u₀, vperp, PiLp.inner_apply, Fin.sum_univ_two]
      field_simp [hr_pos.ne']
      linear_combination (norm := ring) x.ofLp 1 * hr_sq
  let eG : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk (v := ![u₀, vperp]) (by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hu₀_norm, hvperp_norm, huv_orth, real_inner_comm u₀ vperp])
      (by
        intro x _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![⟪u₀, x⟫_ℝ, ⟪vperp, x⟫_ℝ], ?_⟩
        rw [Fin.sum_univ_two]
        exact (hexpand x).symm)
  let μ : Fin 2 → ℝ := ![lam, (a + d - s) / 2]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp [μ, lam]; linarith
    · cases hij
    · rfl
  have hG_adj : LinearMap.adjoint Mᵀ.toEuclideanLin ∘ₗ Mᵀ.toEuclideanLin = G.toEuclideanLin := by
    have hconj : (Mᵀ)ᴴ = M := by ext i j; simp [Matrix.conjTranspose_apply]
    ext x i
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
    simp [G, toEuclideanLin_coord', Matrix.mulVec_mulVec]
  have hEig : ∀ i : Fin 2,
      (LinearMap.adjoint Mᵀ.toEuclideanLin ∘ₗ Mᵀ.toEuclideanLin) (eG i) =
        (μ i) • eG i := fun i ↦ by
    rw [hG_adj]
    fin_cases i
    · simpa [eG, μ] using hGu₀
    · simpa [eG, μ] using hGvperp
  have hsv0 : M.singularValue 0 ^ 2 = lam := by
    rw [← singularValue_transpose M 0]
    exact Mᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eG hμ_anti hEig 0
  have hsv1 : M.singularValue 1 ^ 2 = (a + d - s) / 2 := by
    rw [← singularValue_transpose M 1]
    exact Mᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eG hμ_anti hEig 1
  refine ⟨hU_orth, hinv, ?_, ?_⟩
  · rintro x ⟨y, rfl⟩
    rw [hU_lin]
    have hnorm : ‖Mᵀ.toEuclideanLin (y.ofLp 0 • u₀)‖ ^ 2 =
        (M.singularValue 0 * ‖y.ofLp 0 • u₀‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        hG_adj, map_smul, hGu₀, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, mul_pow, hsv0, norm_smul,
        hu₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_le_sq₀ (mul_nonneg (singularValue_nonneg _ _) (norm_nonneg _)) (norm_nonneg _)).mp
      hnorm.symm.le
  · intro y hy
    have h0 : ⟪u₀, y⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hu₀_mem hy
    have hy_eq : y = ⟪vperp, y⟫_ℝ • vperp := by
      have h := hexpand y
      rwa [h0, zero_smul, zero_add] at h
    rw [hy_eq]
    have hnorm : ‖Mᵀ.toEuclideanLin (⟪vperp, y⟫_ℝ • vperp)‖ ^ 2 =
        (M.singularValue 1 * ‖⟪vperp, y⟫_ℝ • vperp‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        hG_adj, map_smul, hGvperp, inner_smul_left, inner_smul_right, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, hvperp_norm, one_pow, mul_one, mul_pow, hsv1,
        norm_smul, hvperp_norm, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (singularValue_nonneg _ _) (norm_nonneg _))).mp
      hnorm.le

/-- **Joint Gaussian non-vacuity witness**: a `2 × 2` rank-`1` signal matrix `A = diag(1, 0)`
perturbed by i.i.d. `gaussianReal 0 1` entries admits an explicit Borel-measurable top-`1` left
singular basis `Uhat` jointly satisfying every hypothesis and conclusion of
`Matrix.caiZhang_expectation_leftSingularSubspace_gaussian`. -/
theorem caiZhang_expectation_gaussian_witness :
    let P : Measure ((Fin 2 × Fin 2) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let E : ((Fin 2 × Fin 2) → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ω i j ↦ ω (i, j)
    A.rank = 1 ∧ U * Uᵀ * A = A ∧ A * V * Vᵀ = A ∧
      ∃ Uhat : ((Fin 2 × Fin 2) → ℝ) → Matrix (Fin 2) (Fin 1) ℝ,
        Measurable Uhat ∧
        (∀ ω, IsTopLeftSingularBasis (A + E ω) 1 (Uhat ω)) ∧
        AEStronglyMeasurable (fun ω ↦ Uhat ω * (Uhat ω)ᵀ) P ∧
        Integrable (fun ω ↦ sinThetaSpectralNorm U (Uhat ω) ^ 2) P ∧
        ∫ ω, sinThetaSpectralNorm U (Uhat ω) ^ 2 ∂P ≤
          min ((2 ^ 32 : ℝ) * 2 * (A.singularValue 0 ^ 2 + 2) / A.singularValue 0 ^ 4) 1 := by
  intro P A U V E
  have : IsProbabilityMeasure P := by infer_instance
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : V.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hUA : U * Uᵀ * A = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, A, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one] <;> norm_num
  have hAV : A * V * Vᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [V, A, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_one,
        Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one] <;> norm_num
  have hArank : A.rank = 1 := by
    have hpos : 0 < A.rank := by
      refine (singularValue_pos_iff A 0).mp ?_
      rw [singularValue_zero_eq_spectralNorm]
      let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₂_norm : ‖e₂‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp [e₂, Fin.sum_univ_two]
      have he₀ := norm_toEuclideanLin_le_spectralNorm A e₂
      have hAe₂ : ‖A.toEuclideanLin e₂‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp [e₂, A, Fin.sum_univ_two]
      rw [he₂_norm, mul_one, hAe₂] at he₀
      linarith
    have hle : A.rank ≤ 1 := by
      have hA_eq : A = U * (Uᵀ * A) := by rw [← Matrix.mul_assoc, hUA]
      rw [hA_eq, hU.rank_mul_left, Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  have hindep : iIndepFun (fun p : Fin 2 × Fin 2 ↦ fun ω : (Fin 2 × Fin 2) → ℝ ↦ ω p) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hgauss : ∀ i j, HasLaw (fun ω : (Fin 2 × Fin 2) → ℝ ↦ E ω i j) (gaussianReal 0 1) P :=
    fun i j ↦
      { aemeasurable := (measurable_pi_apply (i, j)).aemeasurable
        map_eq :=
          (measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ gaussianReal 0 1) (i, j)).map_eq }
  let Uhat : ((Fin 2 × Fin 2) → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun ω ↦ topUnitVec2 ((A + E ω) * (A + E ω)ᵀ)
  have hUhat : ∀ ω, IsTopLeftSingularBasis (A + E ω) 1 (Uhat ω) := fun ω ↦
    isTopLeftSingularBasis_topUnitVec2 (A + E ω)
  have hE_meas : Measurable E := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (i, j)
  have hG_meas : Measurable (fun ω ↦ (A + E ω) * (A + E ω)ᵀ) :=
    (((continuous_const.add continuous_id).matrix_mul
      (continuous_const.add continuous_id).matrix_transpose).measurable).comp hE_meas
  have hUhat_m : Measurable Uhat := measurable_topUnitVec2.comp hG_meas
  have hproj_m : Measurable (fun ω (i j : Fin 2) ↦ (Uhat ω * (Uhat ω)ᵀ) i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one]
      exact ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp hUhat_m)).mul
        ((measurable_pi_apply 0).comp ((measurable_pi_apply j).comp hUhat_m))
  have hof_cont : Continuous (Matrix.of : (Fin 2 → Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hUhat_meas : AEStronglyMeasurable (fun ω ↦ Uhat ω * (Uhat ω)ᵀ) P :=
    hof_cont.comp_aestronglyMeasurable hproj_m.aestronglyMeasurable
  have hres := caiZhang_expectation_leftSingularSubspace_gaussian (r := 1) le_rfl hArank
    hU hUA hV hAV hindep hgauss hUhat hUhat_meas
  have hres' : Integrable (fun ω ↦ sinThetaSpectralNorm U (Uhat ω) ^ 2) P ∧
      ∫ ω, sinThetaSpectralNorm U (Uhat ω) ^ 2 ∂P ≤
        min ((2 ^ 32 : ℝ) * 2 * (A.singularValue 0 ^ 2 + 2) / A.singularValue 0 ^ 4) 1 := by
    simpa using hres
  exact ⟨hArank, hUA, hAV, Uhat, hUhat_m, hUhat, hUhat_meas, hres'.1, hres'.2⟩

end Witnesses

end Matrix
