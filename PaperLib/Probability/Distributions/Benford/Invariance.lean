module

public import PaperLib.Probability.Distributions.Benford.Basic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Integration

/-!
# Invariance and Closure Properties of Benford's Law

Fourier-analytic invariance, high-dispersion, product, and mixture theory for Benford random
variables and measures in base $b > 1$, building directly on
`PaperLib.Probability.Distributions.Benford.Basic`.

## Main definitions

* `PaperLib.ProbabilityTheory.IsScaleInvariantInBase`: invariance of the base-$b$ mantissa law
  under positive rescaling $X \mapsto c X$ ($c > 0$).
* `PaperLib.ProbabilityTheory.IsLogBaseInvariant`: universal base-invariance on the normalized
  fractional logarithm `Int.fract (Real.logb b (X ω))` across all bases $b > 1$.
* `PaperLib.ProbabilityTheory.IsBaseInvariant`: literal raw-mantissa universal base-invariance
  across all bases $b > 1$.
* `PaperLib.ProbabilityTheory.IsHillBaseInvariant`: repaired Hill $b$-base-invariance on
  normalized fractional logarithms across roots $b^{1/n}$ ($n \ge 1$).
* `PaperLib.ProbabilityTheory.IsPowerInvariantInBase`: invariance of the base-$b$ mantissa law
  under positive integer powers $X \mapsto X^n$ ($n \ge 1$).

## Main results

* **Lattice / unit-modulus Fourier criteria**:
  `PaperLib.ProbabilityTheory.integral_stdExp_logb_eq_one_iff_ae_rpow_zdiv`,
  `PaperLib.ProbabilityTheory.norm_integral_stdExp_logb_eq_one_iff_ae_rpow_add_zdiv` (and
  nonzero-integer variants).
* **High-dispersion asymptotics**:
  `PaperLib.ProbabilityTheory.tendsToBenford_rpow_add_mul_of_tendsto_stdExp_atTop`,
  `PaperLib.ProbabilityTheory.tendsToBenford_rpow_mul_of_tendsto_stdExp_atTop`,
  `PaperLib.ProbabilityTheory.tendsToBenford_exp_add_mul_of_tendsto_stdExp_atTop`,
  `PaperLib.ProbabilityTheory.tendsToBenford_rpow_add_mul_of_ac`,
  `PaperLib.ProbabilityTheory.tendsToBenford_rpow_mul_of_ac`,
  `PaperLib.ProbabilityTheory.tendsToBenford_exp_mul_of_ac`.
* **Scale-invariance**: `PaperLib.ProbabilityTheory.tfae_isBenfordRV_scaleInvariantInBase`.
* **Universal base-invariance**:
  `PaperLib.ProbabilityTheory.IsLogBaseInvariant.map_eq_dirac_one`,
  `PaperLib.ProbabilityTheory.IsBaseInvariant.map_eq_dirac_one`, and non-Benfordness in every
  base $b > 1$.
* **Hill $b$-base-invariance and power-invariance**:
  `PaperLib.ProbabilityTheory.isHillBaseInvariant_iff_isPowerInvariantInBase`, closure of
  `PaperLib.ProbabilityTheory.IsBenfordRV` under inversion, powers, and root bases, equivalences
  under `P.map X ≪ volume`, and counterexamples showing that equating raw mantissae
  $\mathcal{M}_{b^{1/n}}(X)$ across root bases forces collapse to $\delta_1$.
* **Product-invariance**: `PaperLib.ProbabilityTheory.IsBenfordRV.mul_left_of_indepFun`,
  `PaperLib.ProbabilityTheory.IsBenfordRV.mul_right_of_indepFun`,
  `PaperLib.ProbabilityTheory.IsBenfordRV.finsetProd_of_iIndepFun`, and
  `PaperLib.ProbabilityTheory.map_mantissa_mul_eq_iff_isBenfordRV_of_indepFun`.
* **Mixture closure**: `PaperLib.ProbabilityTheory.IsBenfordMeasure.smul_add_smul`,
  `PaperLib.ProbabilityTheory.IsBenfordMeasure.finsetSum_smul`,
  `PaperLib.ProbabilityTheory.IsBenfordMeasure.sum_smul`,
  `PaperLib.ProbabilityTheory.IsBenfordMeasure.bind`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_stdExp_logb (b h : ℝ) :
    Measurable (fun x : ℝ ↦ CircleMethod.stdExp (h * Real.logb b x)) :=
  CircleMethod.continuous_stdExp.measurable.comp
    (measurable_const.mul (Real.measurable_log.div_const _))

private lemma measurable_fract_logb (b : ℝ) :
    Measurable (fun x : ℝ ↦ Int.fract (Real.logb b x)) :=
  measurable_fract.comp (Real.measurable_log.div_const _)

private lemma stdExp_eq_one_iff_int {θ : ℝ} :
    CircleMethod.stdExp θ = 1 ↔ ∃ k : ℤ, θ = k := by
  rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (2 * Real.pi * Complex.I : ℂ) * (θ : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      simpa only [mul_comm, mul_assoc] using hk
    exact ⟨k, by exact_mod_cast mul_left_cancel₀ hpi h1⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

private lemma integral_stdExp_logb_map_mantissa {b : ℝ} (hb : 1 < b) (h : ℤ)
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    ∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x)
        ∂(P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))) =
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P := by
  have hM : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X ω)) P :=
    (PaperLib.Real.measurable_mantissa b).comp_aemeasurable hX
  rw [integral_map hM (measurable_stdExp_logb b (h : ℝ)).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ Real.stdExp_logb_mantissa hb h (X ω))

private lemma integral_stdExp_logb_map_mantissa_nat {b : ℝ} (hb : 1 < b) (h : ℕ)
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    ∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x)
        ∂(P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))) =
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P := by
  simpa only [Int.cast_natCast] using integral_stdExp_logb_map_mantissa hb (h : ℤ) hX

private lemma integral_stdExp_eq_integral_map_fract_logb {b : ℝ} (h : ℤ)
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    ∫ t, CircleMethod.stdExp ((h : ℝ) * t)
        ∂(P.map (fun ω ↦ Int.fract (Real.logb b (X ω)))) =
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P := by
  have hF : AEMeasurable (fun ω ↦ Int.fract (Real.logb b (X ω))) P :=
    (measurable_fract_logb b).comp_aemeasurable hX
  have hm : Measurable (fun t : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * t)) :=
    CircleMethod.continuous_stdExp.measurable.comp (measurable_const.mul measurable_id)
  rw [integral_map hF hm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [CircleMethod.stdExp_int_mul, CircleMethod.stdExp_fract, ← CircleMethod.stdExp_int_mul]

private lemma ae_eq_one_of_integral_eq_one_of_norm_eq_one {u : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hu_m : AEStronglyMeasurable u P) (hu_n : ∀ ω, ‖u ω‖ = 1) :
    ∫ ω, u ω ∂P = 1 ↔ u =ᵐ[P] fun _ ↦ (1 : ℂ) := by
  constructor
  · intro hint
    have hu_int : Integrable u P :=
      Integrable.of_bound hu_m 1 (Eventually.of_forall fun ω ↦ by rw [hu_n ω])
    have hre_int : Integrable (fun ω ↦ (u ω).re) P := hu_int.re
    have hre_eq : ∫ ω, (u ω).re ∂P = 1 := by
      have hre := Complex.reCLM.integral_comp_comm hu_int
      simpa only [Complex.reCLM_apply, hint, Complex.one_re] using hre
    have hsub_int : Integrable (fun ω ↦ 1 - (u ω).re) P := (integrable_const (1 : ℝ)).sub hre_int
    have hsub_zero : ∫ ω, (1 - (u ω).re) ∂P = 0 := by
      rw [integral_sub (integrable_const _) hre_int, integral_const, smul_eq_mul, probReal_univ,
        one_mul, hre_eq, sub_self]
    have hnn : 0 ≤ᵐ[P] fun ω ↦ 1 - (u ω).re := Eventually.of_forall fun ω ↦
      sub_nonneg.mpr ((Complex.re_le_norm (u ω)).trans_eq (hu_n ω))
    have hre_ae : (fun ω ↦ 1 - (u ω).re) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hsub_int).mp hsub_zero
    filter_upwards [hre_ae] with ω hω
    have hre1 : (u ω).re = 1 := by linarith [show 1 - (u ω).re = 0 from hω]
    have hnsq : Complex.normSq (u ω) = ‖u ω‖ ^ 2 := (Complex.sq_norm (u ω)).symm
    rw [Complex.normSq_apply, hu_n ω] at hnsq
    have him : (u ω).im = 0 := by nlinarith
    exact Complex.ext (by simpa only [Complex.one_re] using hre1)
      (by simpa only [Complex.one_im] using him)
  · intro hae
    rw [integral_congr_ae hae, integral_const, probReal_univ, Complex.real_smul,
      Complex.ofReal_one, one_mul]

private lemma ae_eq_const_of_norm_integral_eq_one {u : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hu_m : AEStronglyMeasurable u P) (hu_n : ∀ ω, ‖u ω‖ = 1) :
    ‖∫ ω, u ω ∂P‖ = 1 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ u =ᵐ[P] fun _ ↦ c := by
  constructor
  · intro hnorm
    set c : ℂ := ∫ ω, u ω ∂P
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hnorm
    have hrot_n : ∀ ω, ‖c⁻¹ * u ω‖ = 1 := fun ω ↦ by
      rw [norm_mul, norm_inv, hnorm, inv_one, hu_n ω, one_mul]
    have hrot_int : ∫ ω, c⁻¹ * u ω ∂P = 1 := by rw [integral_const_mul, inv_mul_cancel₀ hc0]
    have hae := (ae_eq_one_of_integral_eq_one_of_norm_eq_one (hu_m.const_mul c⁻¹) hrot_n).mp
      hrot_int
    refine ⟨c, hnorm, ?_⟩
    filter_upwards [hae] with ω hω
    have hmul : c * (c⁻¹ * u ω) = c * 1 := congrArg (c * ·) hω
    rwa [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, mul_one] at hmul
  · rintro ⟨c, hc, hae⟩
    rw [integral_congr_ae hae, integral_const, probReal_univ, Complex.real_smul,
      Complex.ofReal_one, one_mul, hc]

private lemma eq_one_of_eq_two_zpow_of_eq_three_zpow {x : ℝ} {z₁ z₂ : ℤ}
    (h₂ : x = (2 : ℝ) ^ z₁) (h₃ : x = (3 : ℝ) ^ z₂) : x = 1 := by
  have hpow_ne (a b : ℕ) (ha : 0 < a) : (2 : ℝ) ^ a ≠ (3 : ℝ) ^ b := fun heq ↦ by
    have hnat : (2 : ℕ) ^ a = 3 ^ b := by exact_mod_cast heq
    have hdvd : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      (hnat ▸ dvd_pow_self 2 ha.ne')
    omega
  have hEq : (2 : ℝ) ^ z₁ = (3 : ℝ) ^ z₂ := h₂.symm.trans h₃
  have hz₁ : z₁ = 0 := by
    rcases lt_trichotomy z₁ 0 with hlt | rfl | hgt
    · have h3lt1 : (3 : ℝ) ^ z₂ < 1 := hEq ▸ zpow_lt_one_of_neg₀ (by norm_num) hlt
      have hz₂ : z₂ < 0 := by
        by_contra h; push Not at h
        exact absurd h3lt1 (not_lt.mpr (one_le_zpow₀ (by norm_num) h))
      have hinv : (2 : ℝ) ^ (-z₁) = (3 : ℝ) ^ (-z₂) := by rw [zpow_neg, zpow_neg, hEq]
      lift -z₁ to ℕ using (by omega) with a ha
      lift -z₂ to ℕ using (by omega) with b hb
      rw [zpow_natCast, zpow_natCast] at hinv
      exact absurd hinv (hpow_ne a b (by omega))
    · rfl
    · have h3gt1 : 1 < (3 : ℝ) ^ z₂ := hEq ▸ one_lt_zpow₀ (by norm_num) hgt
      have hz₂ : 0 ≤ z₂ := by
        by_contra h; push Not at h
        exact absurd h3gt1 (not_lt.mpr (zpow_lt_one_of_neg₀ (by norm_num) h).le)
      lift z₁ to ℕ using hgt.le with a ha
      lift z₂ to ℕ using hz₂ with b hb
      rw [zpow_natCast, zpow_natCast] at hEq
      exact absurd hEq (hpow_ne a b (by omega))
  simp [h₂, hz₁]

private lemma eq_dirac_one_of_forall_mem_Ico {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℕ → ℝ} (hr1 : ∀ n, 1 < r n) (hr_lim : Tendsto r atTop (nhds 1))
    (hsupp : ∀ n, μ (Set.Ico 1 (r n))ᶜ = 0) :
    μ = Measure.dirac 1 := by
  have hunion : ({(1 : ℝ)} : Set ℝ)ᶜ = ⋃ n : ℕ, (Set.Ico 1 (r n))ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ico, not_and_or,
      not_le, not_lt]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact ⟨0, Or.inl hlt⟩
      · obtain ⟨n, hn⟩ := (hr_lim.eventually (Iio_mem_nhds hgt)).exists
        exact ⟨n, Or.inr hn.le⟩
    · rintro ⟨n, hlt | hge⟩ rfl
      · exact lt_irrefl _ hlt
      · exact (hr1 n).not_ge hge
  have hcompl : μ ({(1 : ℝ)} : Set ℝ)ᶜ = 0 := hunion ▸ measure_iUnion_null hsupp
  ext s hs
  by_cases h1 : (1 : ℝ) ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h1, Pi.one_apply]
    have hsc : μ sᶜ = 0 := measure_mono_null (by rintro x hx h1x; exact hx (h1x ▸ h1)) hcompl
    have hadd := measure_add_measure_compl (μ := μ) hs
    rwa [hsc, add_zero, measure_univ] at hadd
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1]
    exact measure_mono_null (by rintro x hx h1x; exact h1 (h1x ▸ hx)) hcompl

private lemma map_mantissa_compl_Ico_eq_zero {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    (P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))) (Set.Ico 1 b)ᶜ = 0 := by
  have hM : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X ω)) P :=
    (PaperLib.Real.measurable_mantissa b).comp_aemeasurable hX
  rw [Measure.map_apply_of_aemeasurable hM measurableSet_Ico.compl]
  have hempty : (fun ω ↦ PaperLib.Real.mantissa b (X ω)) ⁻¹' (Set.Ico 1 b)ᶜ = ∅ := by
    ext ω; simp [PaperLib.Real.mantissa_mem_Ico hb (X ω)]
  rw [hempty, measure_empty]

private lemma ae_eq_one_of_forall_map_mantissa_eq_dirac_one {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    (hdir : ∀ {b : ℝ}, 1 < b → P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) = Measure.dirac 1) :
    ∀ᵐ ω ∂P, X ω = 1 := by
  have hae_base (b : ℝ) (hb : 1 < b) : ∀ᵐ ω ∂P, PaperLib.Real.mantissa b (X ω) = 1 := by
    have hM : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X ω)) P :=
      (PaperLib.Real.measurable_mantissa b).comp_aemeasurable hX
    have hnull : P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) ({(1 : ℝ)} : Set ℝ)ᶜ = 0 := by
      rw [hdir hb, Measure.dirac_apply' _ (measurableSet_singleton _).compl,
        Set.indicator_of_notMem (by simp)]
    rw [Measure.map_apply_of_aemeasurable hM (measurableSet_singleton _).compl] at hnull
    exact ae_iff.mpr hnull
  filter_upwards [hX_pos, hae_base 2 (by norm_num), hae_base 3 (by norm_num)] with ω hpos h2 h3
  obtain ⟨z₁, hz₁⟩ := (PaperLib.Real.mantissa_eq_one_iff (by norm_num) hpos).mp h2
  obtain ⟨z₂, hz₂⟩ := (PaperLib.Real.mantissa_eq_one_iff (by norm_num) hpos).mp h3
  exact eq_one_of_eq_two_zpow_of_eq_three_zpow hz₁ hz₂

private lemma not_isBenfordRV_of_map_mantissa_eq_dirac_one {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω}
    (hdir : P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) = Measure.dirac 1) :
    ¬ IsBenfordRV b X P := fun hB ↦ by
  have hpt := congrArg (fun μ : Measure ℝ ↦ μ {1}) (hdir.symm.trans ((isBenfordRV_iff b X P).mp hB))
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
    benfordMeasure_singleton hb] at hpt
  exact one_ne_zero hpt

private lemma logb_rpow_inv_natCast {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.logb (b ^ ((n : ℝ)⁻¹)) x = (n : ℝ) * Real.logb b x := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Real.logb, Real.log_rpow hb0]
  field_simp [hn0]

private lemma logb_zpow (b x : ℝ) (m : ℤ) :
    Real.logb b (x ^ m) = (m : ℝ) * Real.logb b x := by
  simp only [Real.logb, Real.log_zpow, mul_div_assoc]

private lemma tendsto_integral_stdExp_mul_atTop_of_ac {Z : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hac : P.map Z ≪ volume) :
    Tendsto (fun t : ℝ ↦ ∫ ω, CircleMethod.stdExp (t * Z ω) ∂P) atTop (nhds 0) := by
  let μZ : Measure ℝ := P.map Z
  have hdens : volume.withDensity (μZ.rnDeriv volume) = μZ :=
    Measure.withDensity_rnDeriv_eq μZ volume hac
  have hRL := Real.tendsto_integral_exp_smul_cocompact
    (fun u : ℝ ↦ ((μZ.rnDeriv volume u).toReal : ℂ))
  have hneg : Tendsto (fun t : ℝ ↦ -t) atTop (cocompact ℝ) :=
    tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
  refine (hRL.comp hneg).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  have hmap : ∫ ω, CircleMethod.stdExp (t * Z ω) ∂P =
      ∫ u, CircleMethod.stdExp (t * u) ∂μZ :=
    (integral_map hZ (CircleMethod.continuous_stdExp.measurable.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable).symm
  rw [hmap]
  conv_rhs => rw [← hdens]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top μZ volume)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, CircleMethod.stdExp_def,
    Complex.real_smul, mul_neg, neg_neg]
  push_cast; ring_nf

end Helpers

section FourierLattice

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nonzero-integer Fourier characterization of lattice concentration: for $b > 1$,
$h \in \mathbb{Z} \setminus \{0\}$, and a.s. positive $X$, $\mathbb{E}[e(h \log_b X)] = 1$ iff
$X \in \{b^{z/h} : z \in \mathbb{Z}\}$ almost surely. -/
theorem integral_stdExp_logb_eq_one_iff_ae_rpow_zdiv_int {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) {h : ℤ} (hh : h ≠ 0) :
    ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P = 1 ↔
      ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = b ^ ((z : ℝ) / (h : ℝ)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
  have hm : AEStronglyMeasurable (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω))) P :=
    ((measurable_stdExp_logb b (h : ℝ)).comp_aemeasurable hX).aestronglyMeasurable
  rw [ae_eq_one_of_integral_eq_one_of_norm_eq_one hm (fun _ ↦ CircleMethod.norm_stdExp _)]
  constructor
  · intro hae
    filter_upwards [hae, hX_pos] with ω hω hpos
    obtain ⟨z, hz⟩ := stdExp_eq_one_iff_int.mp hω
    have hlog : Real.logb b (X ω) = (z : ℝ) / (h : ℝ) :=
      eq_div_of_mul_eq hhR (by linarith)
    exact ⟨z, by rw [← hlog, Real.rpow_logb hb0 hb.ne' hpos]⟩
  · intro hae
    filter_upwards [hae] with ω ⟨z, hz⟩
    rw [hz, Real.logb_rpow hb0 hb.ne', mul_div_cancel₀ _ hhR, CircleMethod.stdExp_intCast]

/-- Natural-number Fourier characterization of lattice concentration: for $b > 1$, $h \ge 1$, and
a.s. positive $X$, $\mathbb{E}[e(h \log_b X)] = 1$ iff $X \in \{b^{z/h} : z \in \mathbb{Z}\}$ a.s.
-/
theorem integral_stdExp_logb_eq_one_iff_ae_rpow_zdiv {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) {h : ℕ} (hh : 1 ≤ h) :
    ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P = 1 ↔
      ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = b ^ ((z : ℝ) / (h : ℝ)) := by
  simpa only [Int.cast_natCast] using
    integral_stdExp_logb_eq_one_iff_ae_rpow_zdiv_int hb hX hX_pos (h := (h : ℤ)) (by omega)

/-- Nonzero-integer unit-modulus Fourier characterization: for $b > 1$,
$h \in \mathbb{Z} \setminus \{0\}$, and a.s. positive $X$, $|\mathbb{E}[e(h \log_b X)]| = 1$ iff
there exists $a \in [0, 1)$ such that $X \in \{b^{a + z/h} : z \in \mathbb{Z}\}$ a.s. -/
theorem norm_integral_stdExp_logb_eq_one_iff_ae_rpow_add_zdiv_int {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P‖ = 1 ↔
      ∃ a ∈ Set.Ico (0 : ℝ) 1, ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = b ^ (a + (z : ℝ) / (h : ℝ)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
  have hm : AEStronglyMeasurable (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω))) P :=
    ((measurable_stdExp_logb b (h : ℝ)).comp_aemeasurable hX).aestronglyMeasurable
  rw [ae_eq_const_of_norm_integral_eq_one hm (fun _ ↦ CircleMethod.norm_stdExp _)]
  constructor
  · rintro ⟨c, hc, hae⟩
    set θ : ℝ := Complex.arg c / (2 * Real.pi)
    have hθ : CircleMethod.stdExp θ = c := by
      have harg := Complex.norm_mul_exp_arg_mul_I c
      rw [hc, Complex.ofReal_one, one_mul] at harg
      rw [CircleMethod.stdExp_def]
      convert harg using 2
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      push_cast [θ]; field_simp [hpi]
    set a : ℝ := Int.fract (θ / (h : ℝ))
    refine ⟨a, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    filter_upwards [hae, hX_pos] with ω hω hpos
    have hsub : CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω) - θ) = 1 := by
      rw [CircleMethod.stdExp_sub, hω, hθ, div_self (fun h0 ↦ by simp [h0] at hc)]
    obtain ⟨k, hk⟩ := stdExp_eq_one_iff_int.mp hsub
    set q : ℤ := ⌊θ / (h : ℝ)⌋
    refine ⟨k + h * q, ?_⟩
    have hdiv : Real.logb b (X ω) = a + ((k + h * q : ℤ) : ℝ) / (h : ℝ) := by
      have h1 : Real.logb b (X ω) = θ / (h : ℝ) + (k : ℝ) / (h : ℝ) := by
        field_simp [hhR]; linarith
      have h2 : a + (q : ℝ) = θ / (h : ℝ) := Int.fract_add_floor (θ / (h : ℝ))
      rw [h1, ← h2]
      push_cast
      field_simp [hhR]
      ring
    rw [← hdiv, Real.rpow_logb hb0 hb.ne' hpos]
  · rintro ⟨a, -, hae⟩
    refine ⟨CircleMethod.stdExp ((h : ℝ) * a), CircleMethod.norm_stdExp _, ?_⟩
    filter_upwards [hae] with ω ⟨z, hz⟩
    rw [hz, Real.logb_rpow hb0 hb.ne', mul_add, mul_div_cancel₀ _ hhR,
      CircleMethod.stdExp_add_intCast]

/-- Natural-number unit-modulus Fourier characterization: for $b > 1$, $h \ge 1$, and a.s. positive
$X$, $|\mathbb{E}[e(h \log_b X)]| = 1$ iff there exists $a \in [0, 1)$ such that
$X \in \{b^{a + z/h} : z \in \mathbb{Z}\}$ almost surely. -/
theorem norm_integral_stdExp_logb_eq_one_iff_ae_rpow_add_zdiv {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) {h : ℕ} (hh : 1 ≤ h) :
    ‖∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P‖ = 1 ↔
      ∃ a ∈ Set.Ico (0 : ℝ) 1, ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = b ^ (a + (z : ℝ) / (h : ℝ)) := by
  simpa only [Int.cast_natCast] using
    norm_integral_stdExp_logb_eq_one_iff_ae_rpow_add_zdiv_int hb hX hX_pos (h := (h : ℤ))
      (by omega)

end FourierLattice

section HighDispersion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- High-dispersion Benford limit (`b ^ (μ₀ + σ n * Z)`): if $\mathbb{E}[e(t Z)] \to 0$ as
$t \to \infty$ and $\sigma_n \to \infty$, then $b^{\mu_0 + \sigma_n Z}$ converges in distribution
to Benford's law in base $b > 1$. -/
theorem tendsToBenford_rpow_add_mul_of_tendsto_stdExp_atTop {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hlim : Tendsto (fun t : ℝ ↦ ∫ ω, CircleMethod.stdExp (t * Z ω) ∂P) atTop (nhds 0))
    (μ₀ : ℝ) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    TendsToBenford b (fun n ω ↦ b ^ (μ₀ + σ n * Z ω)) P := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ b ^ (μ₀ + σ n * Z ω)) P :=
    (Real.continuous_const_rpow hb0.ne').measurable.comp_aemeasurable
      (aemeasurable_const.add (aemeasurable_const.mul hZ))
  rw [tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hmeas]
  intro h hh
  have hfreq : Tendsto (fun n : ℕ ↦ (h : ℝ) * σ n) atTop atTop :=
    hσ.const_mul_atTop (Nat.cast_pos.mpr hh)
  have h0 : Tendsto (fun n : ℕ ↦
      CircleMethod.stdExp ((h : ℝ) * μ₀) *
        ∫ ω, CircleMethod.stdExp (((h : ℝ) * σ n) * Z ω) ∂P) atTop (nhds 0) := by
    have hmul := (hlim.comp hfreq).const_mul (CircleMethod.stdExp ((h : ℝ) * μ₀))
    rw [mul_zero] at hmul
    exact hmul.congr fun _ ↦ rfl
  refine h0.congr fun n ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.logb_rpow hb0 hb.ne', mul_add, CircleMethod.stdExp_add, mul_assoc]

/-- High-dispersion Benford limit (`b ^ (σ n * Z)`): special case $\mu_0 = 0$. -/
theorem tendsToBenford_rpow_mul_of_tendsto_stdExp_atTop {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hlim : Tendsto (fun t : ℝ ↦ ∫ ω, CircleMethod.stdExp (t * Z ω) ∂P) atTop (nhds 0))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    TendsToBenford b (fun n ω ↦ b ^ (σ n * Z ω)) P := by
  simpa only [zero_add] using
    tendsToBenford_rpow_add_mul_of_tendsto_stdExp_atTop hb hZ hlim 0 hσ

/-- High-dispersion Benford limit for exponentials (`exp (μ₀ + σ n * Z)`): valid in any base
$b > 1$ when $\mathbb{E}[e(t Z)] \to 0$ as $t \to \infty$ and $\sigma_n \to \infty$. -/
theorem tendsToBenford_exp_add_mul_of_tendsto_stdExp_atTop {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (hlim : Tendsto (fun t : ℝ ↦ ∫ ω, CircleMethod.stdExp (t * Z ω) ∂P) atTop (nhds 0))
    (μ₀ : ℝ) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    TendsToBenford b (fun n ω ↦ Real.exp (μ₀ + σ n * Z ω)) P := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hres := tendsToBenford_rpow_add_mul_of_tendsto_stdExp_atTop hb hZ hlim
    (μ₀ / Real.log b) (hσ.atTop_div_const hlogb_pos)
  have heq : (fun n ω ↦ b ^ (μ₀ / Real.log b + σ n / Real.log b * Z ω)) =
      fun n ω ↦ Real.exp (μ₀ + σ n * Z ω) := by
    ext n ω
    rw [Real.rpow_def_of_pos hb0]; congr 1; field_simp [hlogb_pos.ne']
  rwa [heq] at hres

/-- High-dispersion Benford limit for `b ^ (μ₀ + σ n * Z)` when `P.map Z ≪ volume`. -/
theorem tendsToBenford_rpow_add_mul_of_ac {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hac : P.map Z ≪ volume)
    (μ₀ : ℝ) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    TendsToBenford b (fun n ω ↦ b ^ (μ₀ + σ n * Z ω)) P :=
  tendsToBenford_rpow_add_mul_of_tendsto_stdExp_atTop hb hZ
    (tendsto_integral_stdExp_mul_atTop_of_ac hZ hac) μ₀ hσ

/-- High-dispersion Benford limit for `b ^ (σ n * Z)` when `P.map Z ≪ volume`. -/
theorem tendsToBenford_rpow_mul_of_ac {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hac : P.map Z ≪ volume)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    TendsToBenford b (fun n ω ↦ b ^ (σ n * Z ω)) P :=
  tendsToBenford_rpow_mul_of_tendsto_stdExp_atTop hb hZ
    (tendsto_integral_stdExp_mul_atTop_of_ac hZ hac) hσ

/-- High-dispersion Benford limit for `Real.exp (σ n * Z)` in any base $b > 1$ when
`P.map Z ≪ volume`. -/
theorem tendsToBenford_exp_mul_of_ac {b : ℝ} (hb : 1 < b)
    {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hac : P.map Z ≪ volume)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) :
    TendsToBenford b (fun n ω ↦ Real.exp (σ n * Z ω)) P := by
  simpa only [zero_add] using
    tendsToBenford_exp_add_mul_of_tendsto_stdExp_atTop hb hZ
      (tendsto_integral_stdExp_mul_atTop_of_ac hZ hac) 0 hσ

end HighDispersion

section ScaleInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random variable $X$ is scale-invariant in base $b$ under $P$ if every positive rescaling
$c X$ ($c > 0$) has the same base-$b$ mantissa distribution as $X$. -/
def IsScaleInvariantInBase (b : ℝ) (X : Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ c : ℝ, 0 < c →
    P.map (fun ω ↦ PaperLib.Real.mantissa b (c * X ω)) =
      P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))

theorem isScaleInvariantInBase_def (b : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsScaleInvariantInBase b X P =
      (∀ c : ℝ, 0 < c →
        P.map (fun ω ↦ PaperLib.Real.mantissa b (c * X ω)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))) := by rfl

@[grind =]
theorem isScaleInvariantInBase_iff (b : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsScaleInvariantInBase b X P ↔
      ∀ c : ℝ, 0 < c →
        P.map (fun ω ↦ PaperLib.Real.mantissa b (c * X ω)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) :=
  Iff.rfl

/-- For $b > 1$ and $c > 0$, $\log_b c$ is irrational iff $c$ is not a rational power of $b$. -/
theorem irrational_logb_iff_forall_rat_ne_rpow {b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    Irrational (Real.logb b c) ↔ ∀ q : ℚ, c ≠ b ^ (q : ℝ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [Irrational, Set.mem_range]; push Not
  refine forall_congr' fun q ↦ ⟨fun h hEq ↦ h ?_, fun h hEq ↦ h ?_⟩
  · rw [hEq, Real.logb_rpow hb0 hb.ne']
  · rw [hEq, Real.rpow_logb hb0 hb.ne' hc]

/-- Scaling identity for Fourier coefficients of $\log_b X$: for $c > 0$ and a.s. positive $X$,
$\mathbb{E}[e(h \log_b (c X))] = e(h \log_b c)\, \mathbb{E}[e(h \log_b X)]$. -/
theorem integral_stdExp_logb_const_mul {b c : ℝ} (hc : 0 < c) {X : Ω → ℝ} {P : Measure Ω}
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (h : ℝ) :
    ∫ ω, CircleMethod.stdExp (h * Real.logb b (c * X ω)) ∂P =
      CircleMethod.stdExp (h * Real.logb b c) *
        ∫ ω, CircleMethod.stdExp (h * Real.logb b (X ω)) ∂P := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hX_pos] with ω hpos
  rw [Real.logb_mul hc.ne' hpos.ne', mul_add, CircleMethod.stdExp_add]

/-- A positive rescaling of a positive Benford random variable in base $b > 1$ remains Benford. -/
theorem IsBenfordRV.const_mul {b c : ℝ} (hb : 1 < b) (hc : 0 < c)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hB : IsBenfordRV b X P) :
    IsBenfordRV b (fun ω ↦ c * X ω) P := by
  have hcm : AEMeasurable (fun ω ↦ c * X ω) P := hX.const_mul c
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hcm]
  have hB' := (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hX).mp hB
  intro h hh
  rw [integral_stdExp_logb_const_mul hc hX_pos, hB' h hh, mul_zero]

/-- Characterization of Benford random variables by invariance under a single positive multiplier
whose base-$b$ logarithm is irrational. -/
theorem isBenfordRV_iff_exists_irrational_logb_map_mantissa_mul_eq {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    IsBenfordRV b X P ↔ ∃ c : ℝ, 0 < c ∧ (∀ q : ℚ, c ≠ b ^ (q : ℝ)) ∧
      P.map (fun ω ↦ PaperLib.Real.mantissa b (c * X ω)) =
        P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  constructor
  · intro hB
    refine ⟨b ^ Real.sqrt 2, Real.rpow_pos_of_pos hb0 _, ?_, ?_⟩
    · rw [← irrational_logb_iff_forall_rat_ne_rpow hb (Real.rpow_pos_of_pos hb0 _),
        Real.logb_rpow hb0 hb.ne']
      exact irrational_sqrt_two
    · rw [(isBenfordRV_iff b _ P).mp (hB.const_mul hb (Real.rpow_pos_of_pos hb0 _) hX hX_pos),
        (isBenfordRV_iff b _ P).mp hB]
  · rintro ⟨c, hc, hrat, hmap⟩
    have hirr : Irrational (Real.logb b c) :=
      (irrational_logb_iff_forall_rat_ne_rpow hb hc).mpr hrat
    have hcm : AEMeasurable (fun ω ↦ c * X ω) P := hX.const_mul c
    rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hX]
    intro h hh
    have hmul_eq :
        ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (c * X ω)) ∂P =
          ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P := by
      rw [← integral_stdExp_logb_map_mantissa_nat hb h hcm,
        ← integral_stdExp_logb_map_mantissa_nat hb h hX, hmap]
    rw [integral_stdExp_logb_const_mul hc hX_pos] at hmul_eq
    have hne : CircleMethod.stdExp ((h : ℝ) * Real.logb b c) ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := stdExp_eq_one_iff_int.mp h1
      have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact hirr ⟨(k : ℚ) / (h : ℚ), by push_cast; exact (eq_div_of_mul_eq hh0 (by linarith)).symm⟩
    have hprod : (CircleMethod.stdExp ((h : ℝ) * Real.logb b c) - 1) *
        ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P = 0 := by
      linear_combination hmul_eq
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)

/-- Characterization of Benford random variables by scale-invariance in base $b > 1$. -/
theorem isBenfordRV_iff_isScaleInvariantInBase {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    IsBenfordRV b X P ↔ IsScaleInvariantInBase b X P := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  constructor
  · intro hB c hc
    rw [(isBenfordRV_iff b _ P).mp (hB.const_mul hb hc hX hX_pos), (isBenfordRV_iff b _ P).mp hB]
  · intro hsc
    refine (isBenfordRV_iff_exists_irrational_logb_map_mantissa_mul_eq hb hX hX_pos).mpr ?_
    refine ⟨b ^ Real.sqrt 2, Real.rpow_pos_of_pos hb0 _, ?_, hsc _ (Real.rpow_pos_of_pos hb0 _)⟩
    rw [← irrational_logb_iff_forall_rat_ne_rpow hb (Real.rpow_pos_of_pos hb0 _),
      Real.logb_rpow hb0 hb.ne']
    exact irrational_sqrt_two

/-- Three-way equivalence (`List.TFAE`) for scale-invariance of an a.s. positive random variable in
base $b > 1$: Benfordness in base $b$, full scale-invariance in base $b$, and scale-invariance
under a single positive multiplier $c$ that is not a rational power of $b$. -/
theorem tfae_isBenfordRV_scaleInvariantInBase {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    List.TFAE
      [ IsBenfordRV b X P
      , IsScaleInvariantInBase b X P
      , ∃ c : ℝ, 0 < c ∧ (∀ q : ℚ, c ≠ b ^ (q : ℝ)) ∧
          P.map (fun ω ↦ PaperLib.Real.mantissa b (c * X ω)) =
            P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) ] := by
  tfae_have 1 ↔ 2 := isBenfordRV_iff_isScaleInvariantInBase hb hX hX_pos
  tfae_have 1 ↔ 3 := isBenfordRV_iff_exists_irrational_logb_map_mantissa_mul_eq hb hX hX_pos
  tfae_finish

/-- Positive witness: `id` on `benfordMeasure b` ($b > 1$) is scale-invariant in base $b$. -/
theorem isScaleInvariantInBase_id_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsScaleInvariantInBase b id (benfordMeasure b) :=
  (isBenfordRV_iff_isScaleInvariantInBase hb aemeasurable_id
    ((ae_mem_Ico_benfordMeasure hb).mono fun _ hx ↦ zero_lt_one.trans_le hx.1)).mp
    (isBenfordRV_id_benfordMeasure hb)

/-- Negative witness: no positive constant random variable is scale-invariant in base $b > 1$. -/
theorem not_isScaleInvariantInBase_const {b c : ℝ} (hb : 1 < b) (hc : 0 < c)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsScaleInvariantInBase b (fun _ ↦ c) P := fun h ↦
  not_isBenfordRV_const hb P c
    ((isBenfordRV_iff_isScaleInvariantInBase hb aemeasurable_const
      (Eventually.of_forall fun _ ↦ hc)).mpr h)

/-- Existence witness for `IsScaleInvariantInBase`. -/
theorem exists_isScaleInvariantInBase {b : ℝ} (hb : 1 < b) :
    ∃ X : ℝ → ℝ, IsScaleInvariantInBase b X (benfordMeasure b) :=
  ⟨id, isScaleInvariantInBase_id_benfordMeasure hb⟩

/-- Negative existence witness for `IsScaleInvariantInBase`. -/
theorem exists_not_isScaleInvariantInBase {b : ℝ} (hb : 1 < b) :
    ∃ X : ℝ → ℝ, ¬ IsScaleInvariantInBase b X (benfordMeasure b) :=
  ⟨fun _ ↦ 1, not_isScaleInvariantInBase_const hb zero_lt_one (benfordMeasure b)⟩

end ScaleInvariance

section BaseInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Universal base-invariance on normalized fractional logarithms: the law of
`Int.fract (Real.logb b (X ω))` is the same across all bases $b > 1$. -/
def IsLogBaseInvariant (X : Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ b₁ b₂ : ℝ, 1 < b₁ → 1 < b₂ →
    P.map (fun ω ↦ Int.fract (Real.logb b₁ (X ω))) =
      P.map (fun ω ↦ Int.fract (Real.logb b₂ (X ω)))

theorem isLogBaseInvariant_def (X : Ω → ℝ) (P : Measure Ω) :
    IsLogBaseInvariant X P =
      (∀ b₁ b₂ : ℝ, 1 < b₁ → 1 < b₂ →
        P.map (fun ω ↦ Int.fract (Real.logb b₁ (X ω))) =
          P.map (fun ω ↦ Int.fract (Real.logb b₂ (X ω)))) := by rfl

@[grind =]
theorem isLogBaseInvariant_iff (X : Ω → ℝ) (P : Measure Ω) :
    IsLogBaseInvariant X P ↔
      ∀ b₁ b₂ : ℝ, 1 < b₁ → 1 < b₂ →
        P.map (fun ω ↦ Int.fract (Real.logb b₁ (X ω))) =
          P.map (fun ω ↦ Int.fract (Real.logb b₂ (X ω))) := Iff.rfl

/-- Literal universal base-invariance on raw mantissae: the law of
`PaperLib.Real.mantissa b (X ω)` is independent of the base $b > 1$. -/
def IsBaseInvariant (X : Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ b₁ b₂ : ℝ, 1 < b₁ → 1 < b₂ →
    P.map (fun ω ↦ PaperLib.Real.mantissa b₁ (X ω)) =
      P.map (fun ω ↦ PaperLib.Real.mantissa b₂ (X ω))

theorem isBaseInvariant_def (X : Ω → ℝ) (P : Measure Ω) :
    IsBaseInvariant X P =
      (∀ b₁ b₂ : ℝ, 1 < b₁ → 1 < b₂ →
        P.map (fun ω ↦ PaperLib.Real.mantissa b₁ (X ω)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b₂ (X ω))) := by rfl

@[grind =]
theorem isBaseInvariant_iff (X : Ω → ℝ) (P : Measure Ω) :
    IsBaseInvariant X P ↔
      ∀ b₁ b₂ : ℝ, 1 < b₁ → 1 < b₂ →
        P.map (fun ω ↦ PaperLib.Real.mantissa b₁ (X ω)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b₂ (X ω)) := Iff.rfl

/-- Under `IsLogBaseInvariant`, for every base $b > 1$ the base-$b$ mantissa law is `dirac 1`. -/
theorem IsLogBaseInvariant.map_mantissa_eq_dirac_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hinv : IsLogBaseInvariant X P)
    {b : ℝ} (hb : 1 < b) :
    P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) = Measure.dirac 1 := by
  have hb_int (n : ℕ) :
      ∫ ω, CircleMethod.stdExp (Real.logb b (X ω)) ∂P =
        ∫ ω, CircleMethod.stdExp (Real.logb ((n : ℝ) + 2) (X ω)) ∂P := by
    have h1 := integral_stdExp_eq_integral_map_fract_logb (b := b) (h := 1) hX
    have h2 := integral_stdExp_eq_integral_map_fract_logb (b := (n : ℝ) + 2) (h := 1) hX
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hinv b ((n : ℝ) + 2) hb hn1] at h1
    simpa only [Int.cast_one, one_mul] using h1.symm.trans h2
  have hmeas_b (c : ℝ) : AEStronglyMeasurable (fun ω ↦ CircleMethod.stdExp (Real.logb c (X ω))) P :=
    (CircleMethod.continuous_stdExp.measurable.comp
      (Real.measurable_log.div_const _)).comp_aemeasurable hX |>.aestronglyMeasurable
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ ω, CircleMethod.stdExp (Real.logb ((n : ℝ) + 2) (X ω)) ∂P)
      atTop (nhds (∫ _ : Ω, (1 : ℂ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ hmeas_b ((n : ℝ) + 2)) (integrable_const (1 : ℝ))
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [CircleMethod.norm_stdExp])
      (Eventually.of_forall fun ω ↦ ?_)
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzero : Tendsto (fun n : ℕ ↦ Real.logb ((n : ℝ) + 2) (X ω)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hstd0 : CircleMethod.stdExp 0 = 1 := by
      simp only [CircleMethod.stdExp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact hstd0 ▸ ((CircleMethod.continuous_stdExp.tendsto 0).comp hzero).congr fun _ ↦ rfl
  have hconst_lim : Tendsto (fun _ : ℕ ↦ ∫ ω, CircleMethod.stdExp (Real.logb b (X ω)) ∂P)
      atTop (nhds 1) := by
    rw [integral_const, probReal_univ, Complex.real_smul, Complex.ofReal_one, one_mul] at hlim
    exact hlim.congr fun n ↦ (hb_int n).symm
  have hae := (ae_eq_one_of_integral_eq_one_of_norm_eq_one (hmeas_b b)
    (fun _ ↦ CircleMethod.norm_stdExp _)).mp (tendsto_nhds_unique tendsto_const_nhds hconst_lim)
  have hmant : (fun ω ↦ PaperLib.Real.mantissa b (X ω)) =ᵐ[P] fun _ ↦ 1 := by
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := stdExp_eq_one_iff_int.mp hω
    rw [PaperLib.Real.mantissa_eq_one_iff_fract hb, hk, Int.fract_intCast]
  rw [Measure.map_congr hmant, Measure.map_const, measure_univ, one_smul]

/-- Every positive `IsLogBaseInvariant` random variable equals $1$ almost surely. -/
theorem IsLogBaseInvariant.ae_eq_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hinv : IsLogBaseInvariant X P) :
    ∀ᵐ ω ∂P, X ω = 1 :=
  ae_eq_one_of_forall_map_mantissa_eq_dirac_one hX hX_pos (hinv.map_mantissa_eq_dirac_one hX)

/-- Every a.s. positive `IsLogBaseInvariant` random variable has law `Measure.dirac 1`. -/
theorem IsLogBaseInvariant.map_eq_dirac_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hinv : IsLogBaseInvariant X P) :
    P.map X = Measure.dirac 1 := by
  rw [Measure.map_congr (hinv.ae_eq_one hX hX_pos), Measure.map_const, measure_univ, one_smul]

/-- An `IsLogBaseInvariant` random variable cannot be Benford in any base $b > 1$. -/
theorem IsLogBaseInvariant.not_isBenfordRV {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hinv : IsLogBaseInvariant X P) {b : ℝ} (hb : 1 < b) :
    ¬ IsBenfordRV b X P :=
  not_isBenfordRV_of_map_mantissa_eq_dirac_one hb (hinv.map_mantissa_eq_dirac_one hX hb)

/-- Under literal raw-mantissa `IsBaseInvariant`, for every base $b > 1$ the base-$b$ mantissa law
is `dirac 1`. -/
theorem IsBaseInvariant.map_mantissa_eq_dirac_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hinv : IsBaseInvariant X P)
    {b : ℝ} (hb : 1 < b) :
    P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) = Measure.dirac 1 := by
  let r : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  have hr1 : ∀ n, 1 < r n := fun n ↦ lt_add_of_pos_right 1 (by positivity)
  have hr_lim : Tendsto r atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine eq_dirac_one_of_forall_mem_Ico hr1 hr_lim fun n ↦ ?_
  rw [hinv b (r n) hb (hr1 n)]
  exact map_mantissa_compl_Ico_eq_zero (hr1 n) hX

/-- Every positive `IsBaseInvariant` random variable equals $1$ almost surely. -/
theorem IsBaseInvariant.ae_eq_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hinv : IsBaseInvariant X P) :
    ∀ᵐ ω ∂P, X ω = 1 :=
  ae_eq_one_of_forall_map_mantissa_eq_dirac_one hX hX_pos (hinv.map_mantissa_eq_dirac_one hX)

/-- Every a.s. positive `IsBaseInvariant` random variable has law `Measure.dirac 1`. -/
theorem IsBaseInvariant.map_eq_dirac_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hinv : IsBaseInvariant X P) :
    P.map X = Measure.dirac 1 := by
  rw [Measure.map_congr (hinv.ae_eq_one hX hX_pos), Measure.map_const, measure_univ, one_smul]

/-- An `IsBaseInvariant` random variable cannot be Benford in any base $b > 1$. -/
theorem IsBaseInvariant.not_isBenfordRV {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hinv : IsBaseInvariant X P) {b : ℝ} (hb : 1 < b) :
    ¬ IsBenfordRV b X P :=
  not_isBenfordRV_of_map_mantissa_eq_dirac_one hb (hinv.map_mantissa_eq_dirac_one hX hb)

/-- Positive witness: the constant random variable $1$ is `IsLogBaseInvariant`. -/
theorem isLogBaseInvariant_const_one (P : Measure Ω) :
    IsLogBaseInvariant (fun _ : Ω ↦ (1 : ℝ)) P := fun _ _ _ _ ↦ by
  simp only [Real.logb_one, Int.fract_zero]

/-- Positive witness: the constant random variable $1$ is `IsBaseInvariant`. -/
theorem isBaseInvariant_const_one (P : Measure Ω) :
    IsBaseInvariant (fun _ : Ω ↦ (1 : ℝ)) P := fun _ _ _ _ ↦ by
  simp only [PaperLib.Real.mantissa_one]

/-- Negative witness: `id` on `benfordMeasure b` ($b > 1$) is not `IsLogBaseInvariant`. -/
theorem not_isLogBaseInvariant_id_benfordMeasure {b : ℝ} (hb : 1 < b) :
    ¬ IsLogBaseInvariant id (benfordMeasure b) := fun h ↦
  h.not_isBenfordRV aemeasurable_id hb (isBenfordRV_id_benfordMeasure hb)

/-- Negative witness: `id` on `benfordMeasure b` ($b > 1$) is not `IsBaseInvariant`. -/
theorem not_isBaseInvariant_id_benfordMeasure {b : ℝ} (hb : 1 < b) :
    ¬ IsBaseInvariant id (benfordMeasure b) := fun h ↦
  h.not_isBenfordRV aemeasurable_id hb (isBenfordRV_id_benfordMeasure hb)

/-- Non-vacuity witness for `IsLogBaseInvariant`. -/
theorem exists_isLogBaseInvariant :
    ∃ X : ℝ → ℝ, IsLogBaseInvariant X (benfordMeasure 10) :=
  ⟨fun _ ↦ 1, isLogBaseInvariant_const_one _⟩

/-- Negative witness for `IsLogBaseInvariant`. -/
theorem exists_not_isLogBaseInvariant :
    ∃ X : ℝ → ℝ, ¬ IsLogBaseInvariant X (benfordMeasure 10) :=
  ⟨id, not_isLogBaseInvariant_id_benfordMeasure (by norm_num)⟩

/-- Non-vacuity witness for `IsBaseInvariant`. -/
theorem exists_isBaseInvariant :
    ∃ X : ℝ → ℝ, IsBaseInvariant X (benfordMeasure 10) :=
  ⟨fun _ ↦ 1, isBaseInvariant_const_one _⟩

/-- Negative witness for `IsBaseInvariant`. -/
theorem exists_not_isBaseInvariant :
    ∃ X : ℝ → ℝ, ¬ IsBaseInvariant X (benfordMeasure 10) :=
  ⟨id, not_isBaseInvariant_id_benfordMeasure (by norm_num)⟩

end BaseInvariance

section HillAndPowerInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Requiring the raw mantissae $\mathcal{M}_{b^{1/n}}(X)$ across all root bases $b^{1/n}$
($n \ge 1$) to share the base-$b$ mantissa law $P_{\mathcal{M}_b(X)}$ forces the base-$b$ mantissa
law to collapse to `Measure.dirac 1`. -/
theorem map_mantissa_eq_dirac_one_of_forall_map_mantissa_rpow_inv_eq {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hraw : ∀ n : ℕ, 1 ≤ n →
      P.map (fun ω ↦ PaperLib.Real.mantissa (b ^ ((n : ℝ)⁻¹)) (X ω)) =
        P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))) :
    P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) = Measure.dirac 1 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  let r : ℕ → ℝ := fun n ↦ b ^ (((n + 1 : ℕ) : ℝ)⁻¹)
  have hr1 : ∀ n, 1 < r n := fun n ↦ Real.one_lt_rpow hb (by positivity)
  have hr_lim : Tendsto r atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have hcont : Continuous (fun t : ℝ ↦ b ^ t) := Real.continuous_const_rpow hb0.ne'
    have hlim := (hcont.tendsto 0).comp h0
    rw [Real.rpow_zero] at hlim
    exact hlim.congr fun _ ↦ rfl
  refine eq_dirac_one_of_forall_mem_Ico hr1 hr_lim fun n ↦ ?_
  rw [← hraw (n + 1) (Nat.succ_pos n)]
  exact map_mantissa_compl_Ico_eq_zero (hr1 n) hX

/-- No Benford random variable in base $b > 1$ has identical raw-mantissa pushforward laws
$P_{\mathcal{M}_{b^{1/n}}(X)} = P_{\mathcal{M}_b(X)}$ across all root bases $b^{1/n}$
($n \ge 1$). -/
theorem not_forall_map_mantissa_rpow_inv_eq_of_isBenfordRV {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hB : IsBenfordRV b X P) :
    ¬ ∀ n : ℕ, 1 ≤ n →
        P.map (fun ω ↦ PaperLib.Real.mantissa (b ^ ((n : ℝ)⁻¹)) (X ω)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) := fun hraw ↦
  not_isBenfordRV_of_map_mantissa_eq_dirac_one hb
    (map_mantissa_eq_dirac_one_of_forall_map_mantissa_rpow_inv_eq hb hX hraw) hB

/-- Concrete counterexample to raw-mantissa root-base invariance: `id` on `benfordMeasure b` is
Benford in base $b > 1$, yet its raw mantissae in bases $b^{1/n}$ ($n \ge 1$) do not all share the
base-$b$ mantissa law. -/
theorem counterexample_raw_hillBaseInvariant_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsBenfordRV b id (benfordMeasure b) ∧
      ¬ ∀ n : ℕ, 1 ≤ n →
        (benfordMeasure b).map (fun x ↦ PaperLib.Real.mantissa (b ^ ((n : ℝ)⁻¹)) x) =
          (benfordMeasure b).map (fun x ↦ PaperLib.Real.mantissa b x) :=
  ⟨isBenfordRV_id_benfordMeasure hb,
    not_forall_map_mantissa_rpow_inv_eq_of_isBenfordRV hb aemeasurable_id
      (isBenfordRV_id_benfordMeasure hb)⟩

/-- Repaired Hill $b$-base-invariance: for every integer $n \ge 1$, the normalized fractional
logarithm `Int.fract (Real.logb (b ^ (n : ℝ)⁻¹) (X ω))` has the same law as
`Int.fract (Real.logb b (X ω))`. -/
def IsHillBaseInvariant (b : ℝ) (X : Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    P.map (fun ω ↦ Int.fract (Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω))) =
      P.map (fun ω ↦ Int.fract (Real.logb b (X ω)))

theorem isHillBaseInvariant_def (b : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsHillBaseInvariant b X P =
      (∀ n : ℕ, 1 ≤ n →
        P.map (fun ω ↦ Int.fract (Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω))) =
          P.map (fun ω ↦ Int.fract (Real.logb b (X ω)))) := by rfl

@[grind =]
theorem isHillBaseInvariant_iff (b : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsHillBaseInvariant b X P ↔
      ∀ n : ℕ, 1 ≤ n →
        P.map (fun ω ↦ Int.fract (Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω))) =
          P.map (fun ω ↦ Int.fract (Real.logb b (X ω))) := Iff.rfl

/-- Power-invariance in base $b$: for every integer $n \ge 1$, the base-$b$ mantissa law of
$X^n$ equals the base-$b$ mantissa law of $X$. -/
def IsPowerInvariantInBase (b : ℝ) (X : Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω ^ n)) =
      P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))

theorem isPowerInvariantInBase_def (b : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsPowerInvariantInBase b X P =
      (∀ n : ℕ, 1 ≤ n →
        P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω ^ n)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω))) := by rfl

@[grind =]
theorem isPowerInvariantInBase_iff (b : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsPowerInvariantInBase b X P ↔
      ∀ n : ℕ, 1 ≤ n →
        P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω ^ n)) =
          P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω)) :=
  Iff.rfl

/-- Equivalence between Hill $b$-base-invariance and power-invariance in base $b > 1$. -/
theorem isHillBaseInvariant_iff_isPowerInvariantInBase {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    IsHillBaseInvariant b X P ↔ IsPowerInvariantInBase b X P := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hpow_m : Measurable (fun t : ℝ ↦ b ^ t) :=
    (Real.continuous_const_rpow hb0.ne').measurable
  have hlog_m : Measurable (Real.logb b) := Real.measurable_log.div_const _
  constructor
  · intro hH n hn
    have hF1 : AEMeasurable (fun ω ↦ Int.fract (Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω))) P :=
      (measurable_fract_logb _).comp_aemeasurable hX
    have hF2 : AEMeasurable (fun ω ↦ Int.fract (Real.logb b (X ω))) P :=
      (measurable_fract_logb b).comp_aemeasurable hX
    have hEq := congrArg (Measure.map (fun t : ℝ ↦ b ^ t)) (hH n hn)
    rw [AEMeasurable.map_map_of_aemeasurable hpow_m.aemeasurable hF1,
      AEMeasurable.map_map_of_aemeasurable hpow_m.aemeasurable hF2] at hEq
    have hL : ((fun t : ℝ ↦ b ^ t) ∘ fun ω ↦ Int.fract (Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω))) =
        fun ω ↦ PaperLib.Real.mantissa b (X ω ^ n) := by
      ext ω; simp only [Function.comp_apply]
      rw [PaperLib.Real.mantissa_def, logb_rpow_inv_natCast hb hn, Real.logb_pow]
    have hR : ((fun t : ℝ ↦ b ^ t) ∘ fun ω ↦ Int.fract (Real.logb b (X ω))) =
        fun ω ↦ PaperLib.Real.mantissa b (X ω) := by
      ext ω; simp only [Function.comp_apply]; rw [PaperLib.Real.mantissa_def]
    rwa [hL, hR] at hEq
  · intro hP n hn
    have hM1 : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X ω ^ n)) P :=
      (PaperLib.Real.measurable_mantissa b).comp_aemeasurable (hX.pow_const n)
    have hM2 : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X ω)) P :=
      (PaperLib.Real.measurable_mantissa b).comp_aemeasurable hX
    have hEq := congrArg (Measure.map (Real.logb b)) (hP n hn)
    rw [AEMeasurable.map_map_of_aemeasurable hlog_m.aemeasurable hM1,
      AEMeasurable.map_map_of_aemeasurable hlog_m.aemeasurable hM2] at hEq
    have hL : (Real.logb b ∘ fun ω ↦ PaperLib.Real.mantissa b (X ω ^ n)) =
        fun ω ↦ Int.fract (Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω)) := by
      ext ω; simp only [Function.comp_apply]
      rw [PaperLib.Real.logb_mantissa hb, Real.logb_pow, logb_rpow_inv_natCast hb hn]
    have hR : (Real.logb b ∘ fun ω ↦ PaperLib.Real.mantissa b (X ω)) =
        fun ω ↦ Int.fract (Real.logb b (X ω)) := by
      ext ω; simp only [Function.comp_apply]; rw [PaperLib.Real.logb_mantissa hb]
    rwa [hL, hR] at hEq

/-- Reciprocal invariance of Benford's law: $X^{-1}$ is Benford in base $b > 1$ iff $X$ is. -/
theorem isBenfordRV_inv_iff {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    IsBenfordRV b (fun ω ↦ (X ω)⁻¹) P ↔ IsBenfordRV b X P := by
  have hXinv : AEMeasurable (fun ω ↦ (X ω)⁻¹) P := hX.inv
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero_int hb hXinv,
    isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero_int hb hX]
  constructor
  · intro hinv h hh
    simpa only [Real.logb_inv, Int.cast_neg, neg_mul, mul_neg, neg_neg] using
      hinv (-h) (neg_ne_zero.mpr hh)
  · intro hB h hh
    simpa only [Real.logb_inv, Int.cast_neg, neg_mul, mul_neg] using hB (-h) (neg_ne_zero.mpr hh)

/-- If $X$ is Benford in base $b > 1$, then $X$ is also Benford in base $b^{1/n}$ for every
integer $n \ge 1$. -/
theorem IsBenfordRV.rpow_inv_natCast {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hB : IsBenfordRV b X P)
    {n : ℕ} (hn : 1 ≤ n) :
    IsBenfordRV (b ^ ((n : ℝ)⁻¹)) X P := by
  have hb' : 1 < b ^ ((n : ℝ)⁻¹) := Real.one_lt_rpow hb (by positivity)
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb' hX]
  have hB' := (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hX).mp hB
  intro h hh
  have heq : (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb (b ^ ((n : ℝ)⁻¹)) (X ω))) =
      fun ω ↦ CircleMethod.stdExp (((h * n : ℕ) : ℝ) * Real.logb b (X ω)) := by
    ext ω; rw [logb_rpow_inv_natCast hb hn, Nat.cast_mul, mul_assoc]
  rw [heq]
  exact hB' (h * n) (Nat.mul_pos hh hn)

/-- If $X$ is Benford in base $b > 1$, then $X^m$ is Benford in base $b$ for every $m \ge 1$. -/
theorem IsBenfordRV.pow {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hB : IsBenfordRV b X P)
    {m : ℕ} (hm : 1 ≤ m) :
    IsBenfordRV b (fun ω ↦ X ω ^ m) P := by
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb (hX.pow_const m)]
  have hB' := (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hX).mp hB
  intro h hh
  have heq : (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω ^ m))) =
      fun ω ↦ CircleMethod.stdExp (((h * m : ℕ) : ℝ) * Real.logb b (X ω)) := by
    ext ω; rw [Real.logb_pow, Nat.cast_mul, mul_assoc]
  rw [heq]
  exact hB' (h * m) (Nat.mul_pos hh hm)

/-- If $X$ is Benford in base $b > 1$, then $X^m$ is Benford in base $b$ for every nonzero
integer $m \in \mathbb{Z} \setminus \{0\}$. -/
theorem IsBenfordRV.zpow {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hB : IsBenfordRV b X P)
    {m : ℤ} (hm : m ≠ 0) :
    IsBenfordRV b (fun ω ↦ X ω ^ m) P := by
  have hz_m : AEMeasurable (fun ω ↦ X ω ^ m) P := by
    cases m with
    | ofNat k => exact hX.pow_const k
    | negSucc k => exact (hX.pow_const (k + 1)).inv
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero_int hb hz_m]
  have hB' := (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero_int hb hX).mp hB
  intro h hh
  have heq : (fun ω ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω ^ m))) =
      fun ω ↦ CircleMethod.stdExp (((h * m : ℤ) : ℝ) * Real.logb b (X ω)) := by
    ext ω; rw [logb_zpow, Int.cast_mul, mul_assoc]
  rw [heq]
  exact hB' (h * m) (mul_ne_zero hh hm)

/-- Every Benford random variable in base $b > 1$ is power-invariant in base $b$. -/
theorem IsBenfordRV.isPowerInvariantInBase {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hB : IsBenfordRV b X P) :
    IsPowerInvariantInBase b X P := fun n hn ↦ by
  rw [(isBenfordRV_iff b _ P).mp (hB.pow hb hX hn), (isBenfordRV_iff b _ P).mp hB]

/-- Every Benford random variable in base $b > 1$ is Hill $b$-base-invariant. -/
theorem IsBenfordRV.isHillBaseInvariant {b : ℝ} (hb : 1 < b) {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hB : IsBenfordRV b X P) :
    IsHillBaseInvariant b X P :=
  (isHillBaseInvariant_iff_isPowerInvariantInBase hb hX).mpr (hB.isPowerInvariantInBase hb hX)

/-- An a.s. positive absolutely continuous random variable is power-invariant in base $b > 1$ iff
it is Benford in base $b$. -/
theorem isPowerInvariantInBase_iff_isBenfordRV_of_ac {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hac : P.map X ≪ volume) :
    IsPowerInvariantInBase b X P ↔ IsBenfordRV b X P := by
  refine ⟨fun hpow ↦ ?_, fun hB ↦ hB.isPowerInvariantInBase hb hX⟩
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hX]
  have hRL := (tendsToBenford_pow_iff_forall_tendsto_integral_stdExp_mul_logb_zero hb hX).mp
    (tendsToBenford_pow_of_ac hb hX hX_pos hac)
  intro h hh
  have hev : (fun n : ℕ ↦
      ∫ ω, CircleMethod.stdExp ((n : ℝ) * (h : ℝ) * Real.logb b (X ω)) ∂P) =ᶠ[atTop]
      fun _ ↦ ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 := integral_stdExp_logb_map_mantissa_nat hb h (hX.pow_const n)
    have h2 := integral_stdExp_logb_map_mantissa_nat hb h hX
    rw [hpow n hn] at h1
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).symm.trans (h1.symm.trans h2)
    rw [Real.logb_pow]; ring_nf
  exact tendsto_nhds_unique tendsto_const_nhds ((hRL h hh).congr' hev)

/-- An a.s. positive absolutely continuous random variable is Hill $b$-base-invariant ($b > 1$)
iff it is Benford in base $b$. -/
theorem isHillBaseInvariant_iff_isBenfordRV_of_ac {b : ℝ} (hb : 1 < b)
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hac : P.map X ≪ volume) :
    IsHillBaseInvariant b X P ↔ IsBenfordRV b X P :=
  (isHillBaseInvariant_iff_isPowerInvariantInBase hb hX).trans
    (isPowerInvariantInBase_iff_isBenfordRV_of_ac hb hX hX_pos hac)

/-- Sharpness witness: the constant random variable $1$ is power-invariant in base $b$, yet not
Benford (showing absolute continuity `P.map X ≪ volume` cannot be omitted). -/
theorem isPowerInvariantInBase_const_one {b : ℝ} (P : Measure Ω) :
    IsPowerInvariantInBase b (fun _ : Ω ↦ (1 : ℝ)) P := fun _ _ ↦ by simp only [one_pow]

/-- Sharpness witness: the constant random variable $1$ is Hill $b$-base-invariant. -/
theorem isHillBaseInvariant_const_one {b : ℝ} (P : Measure Ω) :
    IsHillBaseInvariant b (fun _ : Ω ↦ (1 : ℝ)) P := fun _ _ ↦ by
  simp only [Real.logb_one, Int.fract_zero]

/-- Positive Benford witness for `IsPowerInvariantInBase`: `id` on `benfordMeasure b`. -/
theorem isPowerInvariantInBase_id_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsPowerInvariantInBase b id (benfordMeasure b) :=
  (isBenfordRV_id_benfordMeasure hb).isPowerInvariantInBase hb aemeasurable_id

/-- Positive Benford witness for `IsHillBaseInvariant`: `id` on `benfordMeasure b`. -/
theorem isHillBaseInvariant_id_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsHillBaseInvariant b id (benfordMeasure b) :=
  (isBenfordRV_id_benfordMeasure hb).isHillBaseInvariant hb aemeasurable_id

/-- Negative witness: the constant $b^{1/2}$ fails power-invariance in base $b > 1$ because
$(b^{1/2})^2 = b$ has mantissa $1 \neq b^{1/2}$. -/
theorem not_isPowerInvariantInBase_const_rpow_half {b : ℝ} (hb : 1 < b)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsPowerInvariantInBase b (fun _ ↦ b ^ (1 / 2 : ℝ)) P := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  intro hpow
  have h2 := hpow 2 (by norm_num)
  have hsq : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; norm_num
  have hsq_m : PaperLib.Real.mantissa b ((b ^ (1 / 2 : ℝ)) ^ 2) = 1 := by
    rw [hsq]; simpa only [zpow_one] using PaperLib.Real.mantissa_zpow hb 1
  have hhalf_m : PaperLib.Real.mantissa b (b ^ (1 / 2 : ℝ)) = b ^ (1 / 2 : ℝ) :=
    PaperLib.Real.mantissa_of_mem_Ico hb ⟨Real.one_le_rpow hb.le (by norm_num), by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num : (1 / 2 : ℝ) < 1)⟩
  simp only [hsq_m, hhalf_m, Measure.map_const, measure_univ, one_smul] at h2
  have hpt := congrArg (fun μ : Measure ℝ ↦ μ {1}) h2
  have hne : b ^ (1 / 2 : ℝ) ≠ 1 := (Real.one_lt_rpow hb (by norm_num)).ne'
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), Pi.one_apply] at hpt
  exact one_ne_zero hpt

/-- Negative witness for `IsHillBaseInvariant`: the constant $b^{1/2}$ is not Hill
$b$-base-invariant. -/
theorem not_isHillBaseInvariant_const_rpow_half {b : ℝ} (hb : 1 < b)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsHillBaseInvariant b (fun _ ↦ b ^ (1 / 2 : ℝ)) P := fun h ↦
  not_isPowerInvariantInBase_const_rpow_half hb P
    ((isHillBaseInvariant_iff_isPowerInvariantInBase hb aemeasurable_const).mp h)

/-- Existence witness for `IsPowerInvariantInBase`. -/
theorem exists_isPowerInvariantInBase {b : ℝ} (hb : 1 < b) :
    ∃ X : ℝ → ℝ, IsPowerInvariantInBase b X (benfordMeasure b) :=
  ⟨id, isPowerInvariantInBase_id_benfordMeasure hb⟩

/-- Negative existence witness for `IsPowerInvariantInBase`. -/
theorem exists_not_isPowerInvariantInBase {b : ℝ} (hb : 1 < b) :
    ∃ X : ℝ → ℝ, ¬ IsPowerInvariantInBase b X (benfordMeasure b) :=
  ⟨fun _ ↦ b ^ (1 / 2 : ℝ), not_isPowerInvariantInBase_const_rpow_half hb (benfordMeasure b)⟩

/-- Existence witness for `IsHillBaseInvariant`. -/
theorem exists_isHillBaseInvariant {b : ℝ} (hb : 1 < b) :
    ∃ X : ℝ → ℝ, IsHillBaseInvariant b X (benfordMeasure b) :=
  ⟨id, isHillBaseInvariant_id_benfordMeasure hb⟩

/-- Negative existence witness for `IsHillBaseInvariant`. -/
theorem exists_not_isHillBaseInvariant {b : ℝ} (hb : 1 < b) :
    ∃ X : ℝ → ℝ, ¬ IsHillBaseInvariant b X (benfordMeasure b) :=
  ⟨fun _ ↦ b ^ (1 / 2 : ℝ), not_isHillBaseInvariant_const_rpow_half hb (benfordMeasure b)⟩

end HillAndPowerInvariance

section ProductInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Multiplicativity of logarithmic Fourier coefficients under independence: for independent a.s.
positive random variables $X, Y$, $\mathbb{E}[e(h \log_b (XY))] =
\mathbb{E}[e(h \log_b X)]\,\mathbb{E}[e(h \log_b Y)]$. -/
theorem integral_stdExp_logb_mul_of_indepFun {b : ℝ} {X Y : Ω → ℝ} {P : Measure Ω}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) (h : ℝ) :
    ∫ ω, CircleMethod.stdExp (h * Real.logb b (X ω * Y ω)) ∂P =
      (∫ ω, CircleMethod.stdExp (h * Real.logb b (X ω)) ∂P) *
        ∫ ω, CircleMethod.stdExp (h * Real.logb b (Y ω)) ∂P := by
  have heq : (fun ω ↦ CircleMethod.stdExp (h * Real.logb b (X ω * Y ω))) =ᵐ[P]
      fun ω ↦ CircleMethod.stdExp (h * Real.logb b (X ω)) *
        CircleMethod.stdExp (h * Real.logb b (Y ω)) := by
    filter_upwards [hX_pos, hY_pos] with ω hpx hpy
    rw [Real.logb_mul hpx.ne' hpy.ne', mul_add, CircleMethod.stdExp_add]
  rw [integral_congr_ae heq]
  exact hXY.integral_fun_comp_mul_comp hX hY
    (measurable_stdExp_logb b h).aestronglyMeasurable
    (measurable_stdExp_logb b h).aestronglyMeasurable

/-- Product-invariance (left factor): if $X$ and $Y$ are independent a.s. positive random
variables and $X$ is Benford in base $b > 1$, then $X Y$ is Benford in base $b$. -/
theorem IsBenfordRV.mul_left_of_indepFun {b : ℝ} (hb : 1 < b) {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hBX : IsBenfordRV b X P) :
    IsBenfordRV b (fun ω ↦ X ω * Y ω) P := by
  have hXY_m : AEMeasurable (fun ω ↦ X ω * Y ω) P := hX.mul hY
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hXY_m]
  have hBX' := (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hX).mp hBX
  intro h hh
  rw [integral_stdExp_logb_mul_of_indepFun hXY hX hY hX_pos hY_pos, hBX' h hh, zero_mul]

/-- Product-invariance (right factor): if $X$ and $Y$ are independent a.s. positive random
variables and $Y$ is Benford in base $b > 1$, then $X Y$ is Benford in base $b$. -/
theorem IsBenfordRV.mul_right_of_indepFun {b : ℝ} (hb : 1 < b) {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hBY : IsBenfordRV b Y P) :
    IsBenfordRV b (fun ω ↦ X ω * Y ω) P := by
  have hcomm : (fun ω ↦ X ω * Y ω) = fun ω ↦ Y ω * X ω := funext fun ω ↦ mul_comm _ _
  rw [hcomm]
  exact hBY.mul_left_of_indepFun hb hXY.symm hY hX hY_pos hX_pos

/-- Finite-product invariance: a product of mutually independent a.s. positive random variables is
Benford in base $b > 1$ as soon as at least one factor in the product is Benford. -/
theorem IsBenfordRV.finsetProd_of_iIndepFun {ι : Type*} {b : ℝ} (hb : 1 < b)
    {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hIndep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω) {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hB : IsBenfordRV b (X i₀) P) :
    IsBenfordRV b (fun ω ↦ ∏ j ∈ s, X j ω) P := by
  classical
  have hprod_eq : (fun ω ↦ ∏ j ∈ s, X j ω) =
      fun ω ↦ X i₀ ω * (∏ j ∈ s.erase i₀, X j) ω := by
    ext ω; rw [Finset.prod_apply, Finset.mul_prod_erase s (fun j ↦ X j ω) hi₀]
  rw [hprod_eq]
  have hind : IndepFun (X i₀) (∏ j ∈ s.erase i₀, X j) P :=
    (hIndep.indepFun_finsetProd_of_notMem₀ hX (Finset.notMem_erase i₀ s)).symm
  have hrest_meas : AEMeasurable (∏ j ∈ s.erase i₀, X j) P := by
    have hfun : (∏ j ∈ s.erase i₀, X j) = fun ω ↦ ∏ j ∈ s.erase i₀, X j ω :=
      funext fun ω ↦ Finset.prod_apply ω _ _
    rw [hfun]
    exact Finset.aemeasurable_fun_prod (s.erase i₀) fun j _ ↦ hX j
  have hrest_pos : ∀ᵐ ω ∂P, 0 < (∏ j ∈ s.erase i₀, X j) ω := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ s.erase i₀, 0 < X j ω :=
      (ae_ball_iff (s.erase i₀).countable_toSet).mpr fun j _ ↦ hX_pos j
    filter_upwards [hall] with ω hω
    rw [Finset.prod_apply]
    exact Finset.prod_pos hω
  exact hB.mul_left_of_indepFun hb hind (hX i₀) hrest_meas (hX_pos i₀) hrest_pos

/-- Converse of product-invariance: if $X, Y$ are independent a.s. positive random variables, $X$
is not a.s. supported on any lattice $\{b^{z/h} : z \in \mathbb{Z}\}$ ($h \ge 1$), and
$\mathcal{M}_b(X Y) \stackrel{d}{=} \mathcal{M}_b(Y)$, then $Y$ is Benford in base $b > 1$. -/
theorem isBenfordRV_of_indepFun_of_map_mantissa_mul_eq {b : ℝ} (hb : 1 < b)
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hlat : ∀ h : ℕ, 1 ≤ h → ¬ ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = b ^ ((z : ℝ) / (h : ℝ)))
    (heq : P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω * Y ω)) =
      P.map (fun ω ↦ PaperLib.Real.mantissa b (Y ω))) :
    IsBenfordRV b Y P := by
  have hXY_m : AEMeasurable (fun ω ↦ X ω * Y ω) P := hX.mul hY
  rw [isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero hb hY]
  intro h hh
  have hne1 : ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P ≠ 1 := fun h1 ↦
    hlat h hh ((integral_stdExp_logb_eq_one_iff_ae_rpow_zdiv hb hX hX_pos hh).mp h1)
  have hmul_eq :
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω * Y ω)) ∂P =
        ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Y ω)) ∂P := by
    rw [← integral_stdExp_logb_map_mantissa_nat hb h hXY_m,
      ← integral_stdExp_logb_map_mantissa_nat hb h hY, heq]
  rw [integral_stdExp_logb_mul_of_indepFun hXY hX hY hX_pos hY_pos] at hmul_eq
  have hprod : ((∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X ω)) ∂P) - 1) *
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (Y ω)) ∂P = 0 := by
    linear_combination hmul_eq
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne1)

/-- Full equivalence for product-invariance under the non-lattice condition on $X$:
$\mathcal{M}_b(XY) \stackrel{d}{=} \mathcal{M}_b(Y)$ iff $Y$ is Benford in base $b > 1$. -/
theorem map_mantissa_mul_eq_iff_isBenfordRV_of_indepFun {b : ℝ} (hb : 1 < b)
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hlat : ∀ h : ℕ, 1 ≤ h → ¬ ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = b ^ ((z : ℝ) / (h : ℝ))) :
    P.map (fun ω ↦ PaperLib.Real.mantissa b (X ω * Y ω)) =
      P.map (fun ω ↦ PaperLib.Real.mantissa b (Y ω)) ↔
      IsBenfordRV b Y P :=
  ⟨isBenfordRV_of_indepFun_of_map_mantissa_mul_eq hb hXY hX hY hX_pos hY_pos hlat, fun hBY ↦ by
    rw [(isBenfordRV_iff b _ P).mp (hBY.mul_right_of_indepFun hb hXY hX hY hX_pos hY_pos),
      (isBenfordRV_iff b _ P).mp hBY]⟩

end ProductInvariance

section Mixtures

/-- Binary convex mixture closure: if $\mu, \nu$ are Benford measures in base $b$ and $p + q = 1$,
then $p \cdot \mu + q \cdot \nu$ is a Benford measure in base $b$. -/
theorem IsBenfordMeasure.smul_add_smul {b : ℝ} {μ ν : Measure ℝ} {p q : ℝ≥0∞}
    (hpq : p + q = 1) (hμ : IsBenfordMeasure b μ) (hν : IsBenfordMeasure b ν) :
    IsBenfordMeasure b (p • μ + q • ν) := by
  have hm := PaperLib.Real.measurable_mantissa b
  rw [isBenfordMeasure_iff, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, (isBenfordMeasure_iff b μ).mp hμ,
    (isBenfordMeasure_iff b ν).mp hν, ← add_smul, hpq, one_smul]

/-- Finite convex mixture closure: a finite convex combination of Benford measures in base $b$ is
a Benford measure in base $b$. -/
theorem IsBenfordMeasure.finsetSum_smul {ι : Type*} {b : ℝ} {s : Finset ι}
    {p : ι → ℝ≥0∞} {μ : ι → Measure ℝ} (hp : ∑ i ∈ s, p i = 1)
    (hμ : ∀ i ∈ s, IsBenfordMeasure b (μ i)) :
    IsBenfordMeasure b (∑ i ∈ s, p i • μ i) := by
  have hm := PaperLib.Real.measurable_mantissa b
  rw [isBenfordMeasure_iff, Measure.map_finset_sum hm.aemeasurable]
  calc
    ∑ i ∈ s, (p i • μ i).map (PaperLib.Real.mantissa b)
        = ∑ i ∈ s, p i • benfordMeasure b :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Measure.map_smul _ hm.aemeasurable, (isBenfordMeasure_iff b (μ i)).mp (hμ i hi)]
    _ = (∑ i ∈ s, p i) • benfordMeasure b := (Finset.sum_smul ..).symm
    _ = benfordMeasure b := by rw [hp, one_smul]

/-- Infinite mixture closure (`Measure.sum`): if $\sum_i p_i = 1$ and each $\mu_i$ is Benford in
base $b$, then $\sum_i p_i \cdot \mu_i$ is Benford in base $b$. -/
theorem IsBenfordMeasure.sum_smul {ι : Type*} {b : ℝ} {p : ι → ℝ≥0∞} {μ : ι → Measure ℝ}
    (hp : ∑' i, p i = 1) (hμ : ∀ i, IsBenfordMeasure b (μ i)) :
    IsBenfordMeasure b (Measure.sum fun i ↦ p i • μ i) := by
  have hm := PaperLib.Real.measurable_mantissa b
  rw [isBenfordMeasure_iff, Measure.map_sum hm.aemeasurable]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hterm (i : ι) : (p i • μ i).map (PaperLib.Real.mantissa b) s = p i * benfordMeasure b s := by
    rw [Measure.map_smul _ hm.aemeasurable, (isBenfordMeasure_iff b (μ i)).mp (hμ i),
      smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, hp, one_mul]

/-- General kernel mixture closure (`Measure.bind`): if $\mu$ is a probability measure and
$\kappa(t)$ is Benford in base $b$ for $\mu$-a.e. $t$, then $\mu.\mathrm{bind}\,\kappa$ is
Benford in base $b$. -/
theorem IsBenfordMeasure.bind {α : Type*} [MeasurableSpace α] {b : ℝ}
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : α → Measure ℝ}
    (hκ : AEMeasurable κ μ) (hB : ∀ᵐ t ∂μ, IsBenfordMeasure b (κ t)) :
    IsBenfordMeasure b (μ.bind κ) := by
  rw [isBenfordMeasure_iff, Measure.map_bind hκ (PaperLib.Real.measurable_mantissa b).aemeasurable]
  have hae : (fun t ↦ (κ t).map (PaperLib.Real.mantissa b)) =ᵐ[μ] fun _ ↦ benfordMeasure b :=
    hB.mono fun t ht ↦ (isBenfordMeasure_iff b (κ t)).mp ht
  rw [Measure.bind_congr_right hae, Measure.bind_const, measure_univ, one_smul]

end Mixtures

end PaperLib.ProbabilityTheory
