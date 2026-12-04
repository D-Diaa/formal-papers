module

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.Moments.OrliczCondExp
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Products of Sub-Gaussian Variables, Inhomogeneous $\psi_1$ Bernstein, and Orlicz Bridges

Reusable exponential Orlicz product bounds, inhomogeneous sub-exponential Bernstein tail
inequalities, and sub-Gaussian vector $\psi_2$ norm bridges extending
`PaperLib.Probability.Moments.OrliczPsiNorm`, `OrliczCondExp`, and
`PaperLib.Probability.Concentration.SubWeibullBernstein`:

1. **Product inequality ($\psi_2 \times \psi_2 \le \psi_1$)**:
   `ProbabilityTheory.eOrliczPsiNorm_one_mul_le`, `ProbabilityTheory.MemOrliczPsi.mul`,
   `ProbabilityTheory.psiOrliczNorm_one_mul_le`, and `ProbabilityTheory.psiOrliczNorm_one_sq_le`
   establishing $\|X Y\|_{\psi_1} \le \|X\|_{\psi_2} \|Y\|_{\psi_2}$ via Young's inequality and
   AM-GM for exponentials.
2. **Sub-Weibull tail conversion and inhomogeneous $\psi_1$ Bernstein**:
   `ProbabilityTheory.hasSubWeibullTail_of_memOrliczPsi`,
   `ProbabilityTheory.exists_bernstein_tail_of_memOrliczPsi_one_inhomogeneous`, and
   `ProbabilityTheory.exists_bernstein_tail_of_psiOrliczNorm_one` giving the full Vershynin
   inhomogeneous bound $\mathbb{P}(|\sum X_i| \ge t) \le 2\exp(-c \min(t^2/\sum \|X_i\|_{\psi_1}^2,
   t/\max_i \|X_i\|_{\psi_1}))$.
3. **Sub-Gaussian vector and $L^2$ moment bridges**:
   `ProbabilityTheory.integral_abs_mul_le_psiOrliczNorm_two`,
   `ProbabilityTheory.integral_sq_le_psiOrliczNorm_two_sq`, and
   `ProbabilityTheory.IsSubgaussianVec.exists_psiOrliczNorm_two_inner_le`.
4. **Non-vacuity and sharpness witnesses**:
   `ProbabilityTheory.rademacherPair_psiOrliczNorm_one_mul_eq`,
   `ProbabilityTheory.exists_inhomogeneous_bernstein_rademacher_witness`, and
   `ProbabilityTheory.not_memOrliczPsi_one_sq_weibullMeasure_one`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Product inequality $\psi_2 \times \psi_2 \le \psi_1$ -/

section OrliczProductSubgaussian

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma psiOrlicz_one_mul_le_mean_psiOrlicz_two (a b : ℝ) :
    psiOrlicz 1 (a * b) ≤ (psiOrlicz 2 a + psiOrlicz 2 b) / 2 := by
  have h1 : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have hexp_amgm :
      Real.exp ((a ^ 2 + b ^ 2) / 2) ≤ (Real.exp (a ^ 2) + Real.exp (b ^ 2)) / 2 := by
    have hsqrt : Real.exp ((a ^ 2 + b ^ 2) / 2) =
        Real.sqrt (Real.exp (a ^ 2)) * Real.sqrt (Real.exp (b ^ 2)) := by
      rw [← Real.sqrt_mul (Real.exp_nonneg _), ← Real.exp_add, Real.sqrt_eq_rpow,
        ← Real.exp_mul]
      congr 1; ring
    nlinarith [sq_nonneg (Real.sqrt (Real.exp (a ^ 2)) - Real.sqrt (Real.exp (b ^ 2))),
      Real.sq_sqrt (Real.exp_nonneg (a ^ 2)), Real.sq_sqrt (Real.exp_nonneg (b ^ 2))]
  have hexp_le : Real.exp (a * b) ≤ (Real.exp (a ^ 2) + Real.exp (b ^ 2)) / 2 :=
    (Real.exp_le_exp.mpr h1).trans hexp_amgm
  simp only [psiOrlicz_def, Real.rpow_one, Real.rpow_two]
  linarith

private lemma lintegral_psiOrlicz_one_mul_le_one {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hIntX : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / c₁)) ∂μ ≤ 1)
    (hIntY : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c₂)) ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω * Y ω| / ((c₁ * c₂ : ℝ≥0) : ℝ))) ∂μ ≤ 1 := by
  have hpt : ∀ ω,
      ENNReal.ofReal (psiOrlicz 1 (|X ω * Y ω| / ((c₁ * c₂ : ℝ≥0) : ℝ))) ≤
        ENNReal.ofReal (1 / 2 : ℝ) *
          (ENNReal.ofReal (psiOrlicz 2 (|X ω| / c₁)) +
            ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c₂))) := fun ω ↦ by
    have hdiv : |X ω * Y ω| / ((c₁ * c₂ : ℝ≥0) : ℝ) = (|X ω| / c₁) * (|Y ω| / c₂) := by
      rw [abs_mul, NNReal.coe_mul]; ring
    have hle := psiOrlicz_one_mul_le_mean_psiOrlicz_two (|X ω| / c₁) (|Y ω| / c₂)
    rw [hdiv]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← one_div,
      ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (psiOrlicz_nonneg 2 (by positivity)) (psiOrlicz_nonneg 2 (by positivity))]
  have hmX : AEMeasurable (fun ω ↦ ENNReal.ofReal (psiOrlicz 2 (|X ω| / c₁))) μ := by
    simp_rw [psiOrlicz_def]
    exact (((hX.norm.aemeasurable.div_const (c₁ : ℝ)).pow_const 2).exp.sub
      aemeasurable_const).ennreal_ofReal
  have hmY : AEMeasurable (fun ω ↦ ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c₂))) μ := by
    simp_rw [psiOrlicz_def]
    exact (((hY.norm.aemeasurable.div_const (c₂ : ℝ)).pow_const 2).exp.sub
      aemeasurable_const).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω * Y ω| / ((c₁ * c₂ : ℝ≥0) : ℝ))) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / 2 : ℝ) *
          (ENNReal.ofReal (psiOrlicz 2 (|X ω| / c₁)) +
            ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c₂))) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
          ((∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / c₁)) ∂μ) +
            ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c₂)) ∂μ) :=
        (lintegral_const_mul'' (ENNReal.ofReal (1 / 2 : ℝ)) (hmX.add hmY)).trans
          (congrArg (ENNReal.ofReal (1 / 2 : ℝ) * ·) (lintegral_add_left' hmX _))
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add hIntX hIntY) zero_le
    _ = 1 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- **Extended Orlicz product inequality ($\psi_2 \times \psi_2 \le \psi_1$)**: for any two
a.e.-strongly-measurable real random variables `X` and `Y` on an arbitrary measure space,
`eOrliczPsiNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ eOrliczPsiNorm 2 X μ * eOrliczPsiNorm 2 Y μ`. -/
theorem eOrliczPsiNorm_one_mul_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    eOrliczPsiNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ eOrliczPsiNorm 2 X μ * eOrliczPsiNorm 2 Y μ := by
  by_cases hX0 : eOrliczPsiNorm 2 X μ = 0
  · have hae : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp hX0
    have hprod : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 := hae.mono fun ω hω ↦ by simp [hω]
    rw [eOrliczPsiNorm_congr_ae hprod, eOrliczPsiNorm_zero zero_lt_one]
    exact zero_le
  by_cases hY0 : eOrliczPsiNorm 2 Y μ = 0
  · have hae : Y =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hY).mp hY0
    have hprod : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 := hae.mono fun ω hω ↦ by simp [hω]
    rw [eOrliczPsiNorm_congr_ae hprod, eOrliczPsiNorm_zero zero_lt_one]
    exact zero_le
  by_cases hXtop : eOrliczPsiNorm 2 X μ = ⊤
  · rw [hXtop, ENNReal.top_mul hY0]
    exact le_top
  by_cases hYtop : eOrliczPsiNorm 2 Y μ = ⊤
  · rw [hYtop, ENNReal.mul_top hX0]
    exact le_top
  set c₁ : ℝ≥0 := (eOrliczPsiNorm 2 X μ).toNNReal
  set c₂ : ℝ≥0 := (eOrliczPsiNorm 2 Y μ).toNNReal
  have hc₁_pos : 0 < c₁ := ENNReal.toNNReal_pos hX0 hXtop
  have hc₂_pos : 0 < c₂ := ENNReal.toNNReal_pos hY0 hYtop
  have hIntX : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / c₁)) ∂μ ≤ 1 :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_two hX hc₁_pos).mp (ENNReal.coe_toNNReal hXtop).symm.le
  have hIntY : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c₂)) ∂μ ≤ 1 :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_two hY hc₂_pos).mp (ENNReal.coe_toNNReal hYtop).symm.le
  have hprod_le : eOrliczPsiNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_one (hX.mul hY) (mul_pos hc₁_pos hc₂_pos)).mpr
      (lintegral_psiOrlicz_one_mul_le_one hX hY hc₁_pos hc₂_pos hIntX hIntY)
  refine hprod_le.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hXtop, ENNReal.coe_toNNReal hYtop]

/-- The pointwise product of two a.e.-strongly-measurable sub-Gaussian ($\psi_2$) variables is
sub-exponential ($\psi_1$). -/
theorem MemOrliczPsi.mul {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ)
    (hX : MemOrliczPsi 2 X μ) (hY : MemOrliczPsi 2 Y μ) :
    MemOrliczPsi 1 (fun ω ↦ X ω * Y ω) μ := by
  rw [memOrliczPsi_iff] at hX hY ⊢
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hX hY) (eOrliczPsiNorm_one_mul_le hXm hYm)

/-- **Vershynin Lemma 2.8.6 ($\|X Y\|_{\psi_1} \le \|X\|_{\psi_2} \|Y\|_{\psi_2}$)**: for any
a.e.-strongly-measurable `X, Y ∈ L^{ψ_2}(μ)`,
`psiOrliczNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ`. -/
theorem psiOrliczNorm_one_mul_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ)
    (hX : MemOrliczPsi 2 X μ) (hY : MemOrliczPsi 2 Y μ) :
    psiOrliczNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ := by
  rw [psiOrliczNorm_def, psiOrliczNorm_def, psiOrliczNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hX hY) (eOrliczPsiNorm_one_mul_le hXm hYm)

/-- Square specialization of `psiOrliczNorm_one_mul_le`:
`psiOrliczNorm 1 (fun ω ↦ X ω ^ 2) μ ≤ psiOrliczNorm 2 X μ ^ 2`. -/
theorem psiOrliczNorm_one_sq_le {X : Ω → ℝ} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hX : MemOrliczPsi 2 X μ) :
    psiOrliczNorm 1 (fun ω ↦ X ω ^ 2) μ ≤ psiOrliczNorm 2 X μ ^ 2 := by
  simpa only [sq] using psiOrliczNorm_one_mul_le hXm hXm hX hX

/-- Product expectation bound for two sub-Gaussian variables:
`∫ ω, |X ω * Y ω| ∂μ ≤ psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ`. -/
theorem integral_abs_mul_le_psiOrliczNorm_two {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ)
    (hX : MemOrliczPsi 2 X μ) (hY : MemOrliczPsi 2 Y μ) :
    ∫ ω, |X ω * Y ω| ∂μ ≤ psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ :=
  (integral_abs_le_psiOrliczNorm_one (hXm.mul hYm) (hX.mul hXm hYm hY)).trans
    (psiOrliczNorm_one_mul_le hXm hYm hX hY)

/-- Second-moment bound by the squared $\psi_2$ norm:
`∫ ω, X ω ^ 2 ∂μ ≤ psiOrliczNorm 2 X μ ^ 2`. -/
theorem integral_sq_le_psiOrliczNorm_two_sq {X : Ω → ℝ} {μ : Measure Ω}
    (hXm : AEStronglyMeasurable X μ) (hX : MemOrliczPsi 2 X μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ psiOrliczNorm 2 X μ ^ 2 := by
  have hsq : (fun ω ↦ X ω ^ 2) = fun ω ↦ |X ω * X ω| := by
    ext ω; rw [← sq, abs_sq]
  rw [hsq]
  simpa only [sq] using integral_abs_mul_le_psiOrliczNorm_two hXm hXm hX hX

end OrliczProductSubgaussian

/-! ### Sub-Weibull conversion and inhomogeneous $\psi_1$ Bernstein -/

section InhomogeneousBernsteinPsiOne

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Orlicz-to-sub-Weibull tail bridge**: on a probability space, if `MemOrliczPsi α X μ`
(`α > 0`) and `psiOrliczNorm α X μ ≤ τ` with `0 < τ`, then `HasSubWeibullTail X μ 2 τ α`. -/
theorem hasSubWeibullTail_of_memOrliczPsi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi α X μ) {τ : ℝ} (hτ : 0 < τ) (hle : psiOrliczNorm α X μ ≤ τ) :
    HasSubWeibullTail X μ 2 τ α := by
  rw [hasSubWeibullTail_iff_measureReal]
  refine ⟨two_pos, hτ, hα, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α X μ) with hzero | hpos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [zero_div, Real.zero_rpow hα.ne', neg_zero, Real.exp_zero, mul_one]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top μ _) |>.trans_eq
        probReal_univ |>.trans one_le_two
    · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero hα hX hmem hzero.symm ht_pos]
      positivity
  · refine (measureReal_abs_ge_le_of_memOrliczPsi hα hX hmem hpos ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
    exact Real.rpow_le_rpow (div_nonneg ht hτ.le)
      (div_le_div_of_nonneg_left ht hpos hle) hα.le

/-- **Inhomogeneous sub-exponential Bernstein inequality for $\psi_1$ sums** (parametrized by
positive norm upper bounds `τ : ι → ℝ`): there exists an absolute constant `c > 0` such that
for any nonempty finite family `s : Finset ι` of independent centered sub-exponential variables
`X i` with `‖X i‖_{ψ_1} ≤ τ i` (`0 < τ i`),
`μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-c * min (t^2 / ∑ i ∈ s, τ i ^ 2) (t / sup' τ))`. -/
theorem exists_bernstein_tail_of_memOrliczPsi_one_inhomogeneous :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty)
      {X : ι → Ω → ℝ} {τ : ι → ℝ},
      (∀ i ∈ s, 0 < τ i) → iIndepFun X μ →
      (∀ i ∈ s, AEStronglyMeasurable (X i) μ) →
      (∀ i ∈ s, MemOrliczPsi 1 (X i) μ) →
      (∀ i ∈ s, μ[X i] = 0) →
      (∀ i ∈ s, psiOrliczNorm 1 (X i) μ ≤ τ i) →
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
          2 * Real.exp (-c * min (t ^ 2 / ∑ i ∈ s, τ i ^ 2) (t / s.sup' hs τ)) := by
  refine ⟨1 / 16, by norm_num, fun {Ω ι} _ {μ} _ {s} hs {X} {τ} hτ hindep hXm hmem hmean hle
      t ht ↦ ?_⟩
  let M_real : ℝ := s.sup' hs τ
  have hM_pos : 0 < M_real := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (hτ i₀ hi₀).trans_le (Finset.le_sup' τ hi₀)
  let M : ℝ≥0 := Real.toNNReal M_real
  let v : ι → ℝ≥0 := fun i ↦ Real.toNNReal (4 * τ i ^ 2)
  let V : ℝ≥0 := ∑ i ∈ s, v i
  have hmom : ∀ i ∈ s, HasBernsteinMomentBound (X i) (v i) M μ := fun i hi ↦ by
    have hsw : HasSubWeibullTail (X i) μ 2 (τ i) 1 :=
      hasSubWeibullTail_of_memOrliczPsi zero_lt_one (hXm i hi) (hmem i hi) (hτ i hi) (hle i hi)
    have hbm := hsw.hasBernsteinMomentBound (hXm i hi).aemeasurable le_rfl
    have hM_le : Real.toNNReal (τ i) ≤ M := Real.toNNReal_le_toNNReal (Finset.le_sup' τ hi)
    simpa only [v, show (2 : ℝ) * 2 * τ i ^ 2 = 4 * τ i ^ 2 by ring] using hbm.mono le_rfl hM_le
  have hbern := hindep.measureReal_abs_sum_ge_le_of_hasBernsteinMomentBound (s := s) (v := v)
    (V := V) (M := M) (fun i hi ↦ (hXm i hi).aemeasurable) hmean hmom le_rfl ht
  refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  set S : ℝ := ∑ i ∈ s, τ i ^ 2
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi ↦ sq_pos_of_pos (hτ i hi)) hs
  have hV_eq : (V : ℝ) = 4 * S := by
    simp only [V, NNReal.coe_sum, v, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.coe_toNNReal _ (by positivity)
  have hM_eq : (M : ℝ) = M_real := Real.coe_toNNReal _ hM_pos.le
  rw [hV_eq, hM_eq,
    show -t ^ 2 / (2 * (4 * S + M_real * t)) = -(t ^ 2 / (2 * (4 * S + M_real * t))) by ring]
  have hden_pos : 0 < 2 * (4 * S + M_real * t) := by positivity
  rcases le_total S (M_real * t) with hcmp | hcmp
  · have hstep : (1 / 16 : ℝ) * (t / M_real) ≤ t ^ 2 / (2 * (4 * S + M_real * t)) := by
      rw [show (1 / 16 : ℝ) * (t / M_real) = t / (16 * M_real) by ring,
        div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [mul_nonneg hM_pos.le ht]
    nlinarith [min_le_right (t ^ 2 / S) (t / M_real)]
  · have hstep : (1 / 16 : ℝ) * (t ^ 2 / S) ≤ t ^ 2 / (2 * (4 * S + M_real * t)) := by
      rw [show (1 / 16 : ℝ) * (t ^ 2 / S) = t ^ 2 / (16 * S) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
    nlinarith [min_le_left (t ^ 2 / S) (t / M_real)]

/-- **Exact-norm inhomogeneous sub-exponential Bernstein inequality** (Theorem 2.9.1 of
Vershynin): for any nonempty finite family `s : Finset ι` of independent centered variables in
`L^{ψ_1}(μ)`, `μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
2 * exp (-c * min (t^2 / ∑ ‖X_i‖_{ψ_1}^2) (t / max ‖X_i‖_{ψ_1}))`. -/
theorem exists_bernstein_tail_of_psiOrliczNorm_one :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty)
      {X : ι → Ω → ℝ}, iIndepFun X μ →
      (∀ i ∈ s, AEStronglyMeasurable (X i) μ) →
      (∀ i ∈ s, MemOrliczPsi 1 (X i) μ) →
      (∀ i ∈ s, μ[X i] = 0) →
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
          2 * Real.exp (-c * min (t ^ 2 / ∑ i ∈ s, psiOrliczNorm 1 (X i) μ ^ 2)
            (t / s.sup' hs (fun i ↦ psiOrliczNorm 1 (X i) μ))) := by
  obtain ⟨c, hc, hbern⟩ := exists_bernstein_tail_of_memOrliczPsi_one_inhomogeneous
  refine ⟨c, hc, fun {Ω ι} _ {μ} _ {s} hs {X} hindep hXm hmem hmean t ht ↦ ?_⟩
  by_cases hpos : ∃ i ∈ s, 0 < psiOrliczNorm 1 (X i) μ
  · set S0 : ℝ := ∑ i ∈ s, psiOrliczNorm 1 (X i) μ ^ 2
    set M0 : ℝ := s.sup' hs (fun i ↦ psiOrliczNorm 1 (X i) μ)
    have hS0_pos : 0 < S0 := by
      obtain ⟨i₀, hi₀, hi₀_pos⟩ := hpos
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, hi₀, sq_pos_of_pos hi₀_pos⟩
    have hM0_pos : 0 < M0 := by
      obtain ⟨i₀, hi₀, hi₀_pos⟩ := hpos
      exact hi₀_pos.trans_le (Finset.le_sup' (fun i ↦ psiOrliczNorm 1 (X i) μ) hi₀)
    let τ : ℝ → ι → ℝ := fun ε i ↦ psiOrliczNorm 1 (X i) μ + ε
    have hle : ∀ ε : ℝ, 0 < ε → μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
        2 * Real.exp (-c * min (t ^ 2 / ∑ i ∈ s, τ ε i ^ 2) (t / s.sup' hs (τ ε))) :=
      fun ε hε ↦ hbern hs (fun i _ ↦ add_pos_of_nonneg_of_pos (psiOrliczNorm_nonneg _ _ _) hε)
        hindep hXm hmem hmean (fun i _ ↦ le_add_of_nonneg_right hε.le) t ht
    have hS_cont : ContinuousAt (fun ε : ℝ ↦ ∑ i ∈ s, τ ε i ^ 2) 0 :=
      (continuous_finsetSum s fun i _ ↦
        ((continuous_const.add continuous_id :
          Continuous (fun ε : ℝ ↦ psiOrliczNorm 1 (X i) μ + ε)).pow 2)).continuousAt
    have hM_eq : ∀ ε : ℝ, s.sup' hs (τ ε) = M0 + ε := fun ε ↦ by
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ add_le_add
        (Finset.le_sup' (fun j ↦ psiOrliczNorm 1 (X j) μ) hi) le_rfl) ?_
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ psiOrliczNorm 1 (X j) μ)
      dsimp only [M0]; rw [hi₀_eq]
      exact Finset.le_sup' (τ ε) hi₀
    have hM_cont : ContinuousAt (fun ε : ℝ ↦ M0 + ε) 0 :=
      (continuous_const.add continuous_id : Continuous (fun ε : ℝ ↦ M0 + ε)).continuousAt
    have hrhs_tend : Tendsto (fun ε : ℝ ↦ 2 * Real.exp (-c * min (t ^ 2 / ∑ i ∈ s, τ ε i ^ 2)
        (t / (M0 + ε)))) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * Real.exp (-c * min (t ^ 2 / S0) (t / M0)))) := by
      have hS0_eq : (∑ i ∈ s, τ 0 i ^ 2) = S0 := by simp [S0, τ]
      have hM0_eq : M0 + (0 : ℝ) = M0 := add_zero M0
      have hcont : ContinuousAt (fun ε : ℝ ↦
          2 * Real.exp (-c * min (t ^ 2 / ∑ i ∈ s, τ ε i ^ 2) (t / (M0 + ε)))) 0 := by
        refine continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul ((continuousAt_const.div hS_cont ?_).min
            (continuousAt_const.div hM_cont ?_))))
        · rw [hS0_eq]; exact hS0_pos.ne'
        · rw [hM0_eq]; exact hM0_pos.ne'
      simpa only [hS0_eq, hM0_eq] using hcont.continuousWithinAt.tendsto
    have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
        2 * Real.exp (-c * min (t ^ 2 / ∑ i ∈ s, τ ε i ^ 2) (t / (M0 + ε))) :=
      eventually_nhdsWithin_of_forall fun ε hε ↦ by simpa only [hM_eq ε] using hle ε hε
    exact ge_of_tendsto hrhs_tend h_ev
  · push Not at hpos
    have hzero : ∀ i ∈ s, psiOrliczNorm 1 (X i) μ = 0 := fun i hi ↦
      le_antisymm (hpos i hi) (psiOrliczNorm_nonneg _ _ _)
    have hsum_ae : (fun ω ↦ ∑ i ∈ s, X i ω) =ᵐ[μ] 0 := by
      have hae : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦
        (eOrliczPsiNorm_eq_zero_iff zero_lt_one (hXm i hi)).mp
          ((ENNReal.toReal_eq_zero_iff _).mp (hzero i hi) |>.resolve_right (hmem i hi))
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hae] with ω hω
      simp [Finset.sum_eq_zero fun i hi ↦ hω i hi]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hS0 : ∑ i ∈ s, psiOrliczNorm 1 (X i) μ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
      have hM0 : s.sup' hs (fun i ↦ psiOrliczNorm 1 (X i) μ) = 0 :=
        le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by simp [hzero i hi])
          (by obtain ⟨i₀, hi₀⟩ := hs; rw [← hzero i₀ hi₀]
              exact Finset.le_sup' (fun i ↦ psiOrliczNorm 1 (X i) μ) hi₀)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
        mul_zero, Real.exp_zero, mul_one]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq
        probReal_univ |>.trans one_le_two
    · have hsub : {ω | t ≤ |∑ i ∈ s, X i ω|} ⊆ {ω | (fun ω ↦ ∑ i ∈ s, X i ω) ω ≠ 0} := by
        intro ω hω h0
        change t ≤ |∑ i ∈ s, X i ω| at hω
        change ∑ i ∈ s, X i ω = 0 at h0
        rw [h0, abs_zero] at hω
        linarith
      have hnull : μ {ω | t ≤ |∑ i ∈ s, X i ω|} = 0 :=
        measure_mono_null hsub (ae_iff.mp hsum_ae)
      simp only [Measure.real, hnull, ENNReal.toReal_zero]
      positivity

end InhomogeneousBernsteinPsiOne

/-! ### Sub-Gaussian random vector $\psi_2$ bridge -/

section SubgaussianVectorBridge

/-- **Sub-Gaussian vector $\psi_2$ coordinate/projection bridge**: there exists an absolute
constant `K > 0` such that if `IsSubgaussianVec Z c μ` on a probability space (`E` a real
inner product space), then for every `u : E`, `inner ℝ u (Z ·)` belongs to `L^{ψ_2}(μ)` with
`psiOrliczNorm 2 (fun ω ↦ inner ℝ u (Z ω)) μ ≤ K * ‖u‖ * Real.sqrt (c : ℝ)`. -/
theorem IsSubgaussianVec.exists_psiOrliczNorm_two_inner_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → E} {c : ℝ≥0},
      IsSubgaussianVec Z c μ → ∀ u : E,
        MemOrliczPsi 2 (fun ω ↦ inner ℝ u (Z ω)) μ ∧
          psiOrliczNorm 2 (fun ω ↦ inner ℝ u (Z ω)) μ ≤ K * ‖u‖ * Real.sqrt (c : ℝ) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_psiOrliczNorm_two_le_of_hasSubgaussianMGF
  refine ⟨K, hK_pos, fun hZ u ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hK (hZ.hasSubgaussianMGF_inner u)
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg u)]
  ring

end SubgaussianVectorBridge

/-! ### Non-vacuity and sharpness witnesses -/

section OrliczProductWitnesses

/-- **Non-vacuity equality witness for `psiOrliczNorm_one_mul_le`**: for independent coin-pair
signs on `Bool × Bool`, `X(b₁, b₂) = ±1` and `Y(b₁, b₂) = ±1` achieve equality
`‖X * Y‖_{ψ_1} = (log 2)⁻¹ = ‖X‖_{ψ_2} * ‖Y‖_{ψ_2}`. -/
theorem rademacherPair_psiOrliczNorm_one_mul_eq :
    let μ : Measure (Bool × Bool) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
        Measure.dirac (false, true) + Measure.dirac (false, false))
    let X : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else -1
    let Y : Bool × Bool → ℝ := fun p ↦ if p.2 then 1 else -1
    psiOrliczNorm 1 (fun p ↦ X p * Y p) μ = (Real.log 2)⁻¹ ∧
      psiOrliczNorm 1 (fun p ↦ X p * Y p) μ =
        psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ := by
  intro μ X Y
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]
  have habs_X : (fun p : Bool × Bool ↦ |X p|) = fun _ ↦ (1 : ℝ) := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> simp [X]
  have habs_Y : (fun p : Bool × Bool ↦ |Y p|) = fun _ ↦ (1 : ℝ) := by
    ext ⟨b₁, b₂⟩; cases b₂ <;> simp [Y]
  have habs_XY : (fun p : Bool × Bool ↦ |X p * Y p|) = fun _ ↦ (1 : ℝ) := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X, Y]
  have h1 : psiOrliczNorm 1 (fun p ↦ X p * Y p) μ = (Real.log 2)⁻¹ := by
    rw [← psiOrliczNorm_abs, habs_XY, psiOrliczNorm_const zero_lt_one, abs_one, div_one,
      Real.rpow_one, one_div]
  have h2X : psiOrliczNorm 2 X μ = 1 / Real.sqrt (Real.log 2) := by
    rw [← psiOrliczNorm_abs, habs_X, psiOrliczNorm_const zero_lt_two, abs_one,
      ← Real.sqrt_eq_rpow]
  have h2Y : psiOrliczNorm 2 Y μ = 1 / Real.sqrt (Real.log 2) := by
    rw [← psiOrliczNorm_abs, habs_Y, psiOrliczNorm_const zero_lt_two, abs_one,
      ← Real.sqrt_eq_rpow]
  refine ⟨h1, ?_⟩
  rw [h1, h2X, h2Y, one_div_mul_one_div, Real.mul_self_sqrt (Real.log_pos one_lt_two).le, one_div]

/-- **Non-vacuity witness for inhomogeneous Bernstein**: for scaled coin-pair Rademacher signs
`X₀(b₁, b₂) = ±1`, `X₁(b₁, b₂) = ±2` under uniform `Bool × Bool`, all hypotheses of
`exists_bernstein_tail_of_psiOrliczNorm_one` are jointly satisfied. -/
theorem exists_inhomogeneous_bernstein_rademacher_witness :
    let μ : Measure (Bool × Bool) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
        Measure.dirac (false, true) + Measure.dirac (false, false))
    let X : Fin 2 → Bool × Bool → ℝ := fun i p ↦
      if i = 0 then (if p.1 then 1 else -1) else (if p.2 then 2 else -2)
    iIndepFun X μ ∧ (∀ i : Fin 2, AEStronglyMeasurable (X i) μ) ∧
      (∀ i : Fin 2, MemOrliczPsi 1 (X i) μ) ∧ (∀ i : Fin 2, μ[X i] = 0) := by
  intro μ X
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    norm_num [ENNReal.inv_mul_cancel]
  have heval (A : Set (Bool × Bool)) : μ A =
      (1 / 4 : ℝ≥0∞) * ∑ p : Bool × Bool, A.indicator 1 p := by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool, add_assoc]
  have hindep : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s S _
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs_eq : s = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq]
      simp only [Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      have hset : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' S i) =
          X 0 ⁻¹' S 0 ∩ X 1 ⁻¹' S 1 := by
        ext p
        simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
          forall_eq, Set.mem_inter_iff]
      classical
      rw [hset, heval, heval, heval]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply,
        Set.mem_inter_iff, Set.mem_preimage, Pi.one_apply, X]
      simp only [Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, one_div]
      have hfactor : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s]
          [Decidable (p ∧ r)] [Decidable (p ∧ s)] [Decidable (q ∧ r)] [Decidable (q ∧ s)],
          ((if p ∧ r then (1 : ℝ≥0∞) else 0) + (if p ∧ s then 1 else 0)) +
              ((if q ∧ r then 1 else 0) + (if q ∧ s then 1 else 0)) =
            ((if p then 1 else 0) + (if q then 1 else 0)) *
              ((if r then 1 else 0) + (if s then 1 else 0)) := by
        intro p q r s _ _ _ _ _ _ _ _
        by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
          simp [hp, hq, hr, hs]
        ring
      have h_four : (4 : ℝ≥0∞)⁻¹ * 2 * ((4 : ℝ≥0∞)⁻¹ * 2) = 4⁻¹ := by
        calc (4 : ℝ≥0∞)⁻¹ * 2 * ((4 : ℝ≥0∞)⁻¹ * 2)
            = 4⁻¹ * ((4⁻¹ * (2 * 2))) := by ring
          _ = 4⁻¹ * 1 := by
              congr 1
              rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
                ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          _ = 4⁻¹ := mul_one _
      rw [hfactor ((1 : ℝ) ∈ S 0) ((-1 : ℝ) ∈ S 0) ((2 : ℝ) ∈ S 1) ((-2 : ℝ) ∈ S 1)]
      set a := if (1 : ℝ) ∈ S 0 then (1 : ℝ≥0∞) else 0
      set b := if (-1 : ℝ) ∈ S 0 then (1 : ℝ≥0∞) else 0
      set c := if (2 : ℝ) ∈ S 1 then (1 : ℝ≥0∞) else 0
      set d := if (-2 : ℝ) ∈ S 1 then (1 : ℝ≥0∞) else 0
      calc (4 : ℝ≥0∞)⁻¹ * ((a + b) * (c + d))
          = (4⁻¹ * 2 * (4⁻¹ * 2)) * ((a + b) * (c + d)) := by rw [h_four]
        _ = (4⁻¹ * ((a + a) + (b + b))) * (4⁻¹ * ((c + d) + (c + d))) := by ring
    · have hs_eq : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs_eq]
    · have hs_eq : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs_eq]
    · have hs_eq : s = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs_eq]
  have hXm : ∀ i : Fin 2, AEStronglyMeasurable (X i) μ :=
    fun i ↦ Measurable.of_discrete.aestronglyMeasurable
  have hmem : ∀ i : Fin 2, MemOrliczPsi 1 (X i) μ := fun i ↦ by
    rw [memOrliczPsi_iff]
    have hle : ∀ p : Bool × Bool, |X i p| ≤ |(2 : ℝ)| := fun ⟨b₁, b₂⟩ ↦ by
      fin_cases i <;> cases b₁ <;> cases b₂ <;> simp [X]
    have he_le : eOrliczPsiNorm 1 (X i) μ ≤ eOrliczPsiNorm 1 (fun _ : Bool × Bool ↦ (2 : ℝ)) μ :=
      eOrliczPsiNorm_mono_ae zero_lt_one (ae_of_all _ hle)
    rw [eOrliczPsiNorm_const zero_lt_one] at he_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top he_le
  have hmean : ∀ i : Fin 2, μ[X i] = 0 := fun i ↦ by
    rw [integral_fintype (.of_finite)]
    have hsm (p : Bool × Bool) : μ.real {p} = 1 / 4 := by
      rw [Measure.real, heval, ENNReal.toReal_mul]
      simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Set.indicator_apply]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, hsm]
    fin_cases i <;> norm_num [X]
  exact ⟨hindep, hXm, hmem, hmean⟩

/-- **Sharpness witness for `MemOrliczPsi.mul`**: `MemOrliczPsi 2` cannot be weakened to
`MemOrliczPsi 1`. Under the exponential law `weibullMeasure 1 1`, `id ∈ L^{ψ_1}` whereas
`fun x ↦ x ^ 2 ∉ L^{ψ_1}`. -/
theorem not_memOrliczPsi_one_sq_weibullMeasure_one :
    let μ : Measure ℝ := TauCeti.Probability.weibullMeasure 1 1
    MemOrliczPsi 1 (id : ℝ → ℝ) μ ∧ ¬ MemOrliczPsi 1 (fun x : ℝ ↦ x ^ 2) μ := by
  intro μ
  have htail := (hasSubWeibullTail_id_weibullMeasure zero_lt_one zero_lt_one).1
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_one zero_lt_one
  have hid : MemOrliczPsi 1 (id : ℝ → ℝ) μ :=
    memOrliczPsi_of_subWeibull_tail zero_lt_one zero_le_one le_rfl zero_lt_one
      measurable_id.aestronglyMeasurable fun t ht ↦ by
        simpa only [zero_add, div_one, Real.rpow_one, one_mul] using htail.measureReal_ge_le ht
  refine ⟨hid, fun hsq ↦ ?_⟩
  have hpos : 0 < psiOrliczNorm 1 (fun x : ℝ ↦ x ^ 2) μ := by
    by_contra! hle
    have hzero : psiOrliczNorm 1 (fun x : ℝ ↦ x ^ 2) μ = 0 :=
      le_antisymm hle (psiOrliczNorm_nonneg _ _ _)
    have hm_zero := measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_one
      (measurable_id.pow_const 2).aestronglyMeasurable hsq hzero (t := 1) zero_lt_one
    change μ.real {x : ℝ | (1 : ℝ) ≤ |x ^ 2|} = 0 at hm_zero
    have hgt := (hasSubWeibullTail_id_weibullMeasure zero_lt_one zero_lt_one).2.1 1 zero_lt_one
    have hsub : {y : ℝ | (1 : ℝ) < |y|} ⊆ {x : ℝ | (1 : ℝ) ≤ |x ^ 2|} := fun x (hx : 1 < |x|) ↦ by
      rw [Set.mem_ofPred_eq, abs_pow]
      nlinarith
    have hm1 : μ.real {y : ℝ | (1 : ℝ) < |y|} ≤ μ.real {x : ℝ | (1 : ℝ) ≤ |x ^ 2|} :=
      measureReal_mono hsub (measure_ne_top μ _)
    rw [hm_zero, hgt] at hm1
    linarith [Real.exp_pos (-(1 / (1 : ℝ)) ^ (1 : ℝ))]
  set τ : ℝ := psiOrliczNorm 1 (fun x : ℝ ↦ x ^ 2) μ
  have h_le : ∀ s : ℝ, 0 < s → Real.exp (-s) ≤ 2 * Real.exp (-(s ^ 2 / τ)) := fun s hs ↦ by
    have hgt := (hasSubWeibullTail_id_weibullMeasure zero_lt_one zero_lt_one).2.1 s hs
    have hsub : {y : ℝ | s < |y|} ⊆ {x : ℝ | s ^ 2 ≤ |x ^ 2|} := fun x (hx : s < |x|) ↦ by
      rw [Set.mem_ofPred_eq, abs_pow]
      exact pow_le_pow_left₀ hs.le hx.le 2
    have hm := (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_abs_ge_le_of_memOrliczPsi zero_lt_one
        (measurable_id.pow_const 2).aestronglyMeasurable hsq hpos (t := s ^ 2) (sq_nonneg s))
    rw [hgt, div_one, Real.rpow_one, Real.rpow_one] at hm
    exact hm
  set s : ℝ := max 1 (τ * (1 + Real.log 4))
  have hs_ge1 : 1 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs_ge2 : τ * (1 + Real.log 4) ≤ s := le_max_right _ _
  have h_div : 1 + Real.log 4 ≤ s / τ := (le_div_iff₀ hpos).mpr (by linarith)
  have h_mul : s * (1 + Real.log 4) ≤ s ^ 2 / τ := by
    calc s * (1 + Real.log 4) ≤ s * (s / τ) := mul_le_mul_of_nonneg_left h_div hs_pos.le
      _ = s ^ 2 / τ := by ring
  have h_exp : s + Real.log 4 ≤ s ^ 2 / τ := by nlinarith
  have h_contra := h_le s hs_pos
  have h_rhs : 2 * Real.exp (-(s ^ 2 / τ)) ≤ 2 * Real.exp (-(s + Real.log 4)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h_exp)) zero_le_two
  have h_eval : 2 * Real.exp (-(s + Real.log 4)) = (1 / 2 : ℝ) * Real.exp (-s) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    ring
  linarith [Real.exp_pos (-s)]

end OrliczProductWitnesses

end ProbabilityTheory
end
