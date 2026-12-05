module

public import PaperLib.Probability.LevyProcess.ParametricStable
public import PaperLib.Probability.LevyProcess.ParametricSubordinator

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Pure-Jump Finite-Variation Lévy Exponents, Tail Moments, and Tempered Stable Families

Pure-jump finite-variation Lévy–Khintchine exponents (`pureJumpCharExp`, `pureJumpCharFun`),
polynomial tail-moment criteria (`HasLevyTailMoment`, `integrable_id_iff_hasLevyTailMoment_one`),
the compound Poisson bridge (`pureJumpCharFun_eq_charFun_compoundPoissonMeasure`), two-sided
`α`-stable (`twoSidedStableLevyMeasure`), CGMY tempered stable (`cgmyLevyMeasure`, `cgmyCharExp`),
Variance Gamma (`vgLevyMeasure`), and concrete witnesses.

## Main declarations

- `ProbabilityTheory.pureJumpCharExp`, `ProbabilityTheory.pureJumpCharFun`,
  `ProbabilityTheory.pureJumpCharFun_eq_charFun_compoundPoissonMeasure`:
  pure-jump finite-variation Lévy–Khintchine characteristic exponent and compound Poisson bridge.
- `ProbabilityTheory.HasLevyTailMoment`,
  `ProbabilityTheory.integrable_id_iff_hasLevyTailMoment_one`,
  `ProbabilityTheory.hasLevyTailMoment_smul_iff_integrable_abs_rpow`:
  polynomial tail-moment criteria for Lévy measures.
- `ProbabilityTheory.twoSidedStableLevyMeasure`, `ProbabilityTheory.cgmyLevyMeasure`,
  `ProbabilityTheory.cgmyCharExp`, `ProbabilityTheory.pureJumpCharExp_cgmyLevyMeasure`:
  two-sided $\alpha$-stable and CGMY tempered stable Lévy measures and characteristic exponents.
- `ProbabilityTheory.vgLevyMeasure`, `ProbabilityTheory.vgLevyMeasure_eq_gamma_add_neg`,
  `ProbabilityTheory.pureJumpCharFun_vgLevyMeasure`,
  `ProbabilityTheory.pureJumpCharFun_vgLevyMeasure_eq_charFun_gamma_conv`,
  `ProbabilityTheory.pureJumpCharFun_vgLevyMeasure_mcc`:
  Variance Gamma Lévy measure, difference-of-Gammas decomposition, and $(C,G,M)$ /
  $(\sigma,\nu,\theta)$ characteristic functions.
- `ProbabilityTheory.witness_alphaStable_half`,
  `ProbabilityTheory.witness_twoSidedStable_infiniteVariation`,
  `ProbabilityTheory.witness_cgmy_half`, `ProbabilityTheory.witness_vg_unit`:
  concrete positive and negative boundary witnesses.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (gammaLevyDensity_of_nonpos gammaLevyDensity_of_pos gammaLevyMeasure gammaLevyMeasure_def
    isSpectrallyPositiveLevyMeasure_withDensity isSubordinatorLevyMeasure_gammaLevyMeasure
    isSubordinatorLevyMeasure_withDensity)

/-! ### Reflection, superposition, and pure-jump characteristic exponent -/

section PureJumpCharExp

private lemma withDensity_map_neg {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity fun x ↦ f (-x) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  nth_rw 1 [← Measure.map_neg_eq_self (μ := volume)]
  rw [lintegral_map (hf.indicator (measurable_neg hs)) measurable_neg]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma intervalIntegral_cexp_mul (u x : ℝ) :
    ∫ v in (0 : ℝ)..u, Complex.I * (x : ℂ) * Complex.exp (Complex.I * v * x) =
      Complex.exp (Complex.I * u * x) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ ↦ Complex.exp (Complex.I * w * x))
    (fun v _ ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).mul_const (x : ℂ)).cexp)
    ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _)]; simp

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - 1‖ ≤ min |θ| 2 := by
  refine le_min ?_ ((norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp]; simp; norm_num))
  rw [← show ∫ v in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * v) =
    Complex.exp (Complex.I * θ) - 1 by simpa using intervalIntegral_cexp_mul θ 1]
  simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun v : ℝ ↦ Complex.I * Complex.exp (Complex.I * v)) (a := 0) (b := θ) fun v _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp

private lemma isLevyMeasure_map_neg {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyMeasure (ν.map Neg.neg) :=
  ⟨by rw [Measure.map_apply measurable_neg (measurableSet_singleton 0)]; simpa using hν.1,
    by rw [lintegral_map (by fun_prop) measurable_neg]; simpa using hν.2⟩

private lemma isLevyMeasure_add {ν₁ ν₂ : Measure ℝ} (h₁ : IsLevyMeasure ν₁)
    (h₂ : IsLevyMeasure ν₂) : IsLevyMeasure (ν₁ + ν₂) :=
  ⟨by simp [h₁.1, h₂.1], by rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩⟩

/-- The zero measure is a finite-variation Lévy measure. -/
theorem isFiniteVariationLevyMeasure_zero : IsFiniteVariationLevyMeasure (0 : Measure ℝ) :=
  ⟨⟨by simp, by simp⟩, by simp⟩

/-- Every finite measure on `ℝ` with no atom at zero is a finite-variation Lévy measure. -/
theorem isFiniteVariationLevyMeasure_of_isFiniteMeasure {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h0 : ν {0} = 0) : IsFiniteVariationLevyMeasure ν :=
  have hb : ∀ f : ℝ → ℝ, ∫⁻ x, ENNReal.ofReal (min (f x) 1) ∂ν < ⊤ := fun _ ↦
    (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt
      (by simp [measure_lt_top])
  ⟨⟨h0, hb _⟩, hb _⟩

/-- Reflection `x ↦ -x` preserves finite-variation Lévy measures on `ℝ`. -/
theorem isFiniteVariationLevyMeasure_map_neg {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) : IsFiniteVariationLevyMeasure (ν.map Neg.neg) :=
  ⟨isLevyMeasure_map_neg hν.1,
    by rw [lintegral_map (by fun_prop) measurable_neg]; simpa using hν.2⟩

/-- The sum of two finite-variation Lévy measures on `ℝ` has finite variation. -/
theorem isFiniteVariationLevyMeasure_add {ν₁ ν₂ : Measure ℝ}
    (h₁ : IsFiniteVariationLevyMeasure ν₁) (h₂ : IsFiniteVariationLevyMeasure ν₂) :
    IsFiniteVariationLevyMeasure (ν₁ + ν₂) :=
  ⟨isLevyMeasure_add h₁.1 h₂.1,
    by rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩⟩

private lemma isFiniteVariationLevyMeasure_left_of_add {ν₁ ν₂ : Measure ℝ}
    (h : IsFiniteVariationLevyMeasure (ν₁ + ν₂)) : IsFiniteVariationLevyMeasure ν₁ :=
  ⟨⟨(add_eq_zero.mp (by simpa [FunLike.coe_add] using h.1.1)).1,
    (ENNReal.add_lt_top.mp (by simpa [lintegral_add_measure] using h.1.2)).1⟩,
    (ENNReal.add_lt_top.mp (by simpa [lintegral_add_measure] using h.2)).1⟩

/-- Under any finite-variation Lévy measure `ν` on `ℝ`, `x ↦ exp (i u x) - 1` is `ν`-integrable. -/
theorem integrable_cexp_sub_one_of_isFiniteVariation {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) (u : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * u * x) - 1) ν := by
  have hmin : Integrable (fun x : ℝ ↦ min |x| 1) ν :=
    ⟨by fun_prop, (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal (le_min (abs_nonneg x) zero_le_one),
        Real.norm_eq_abs]).trans_lt hν.2⟩
  refine (hmin.const_mul (max |u| 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [show Complex.I * (u : ℂ) * (x : ℂ) = Complex.I * ((u * x : ℝ) : ℂ) by push_cast; ring]
  refine (norm_cexp_I_mul_sub_one_le (u * x)).trans ?_; rw [abs_mul]
  rcases le_total |x| 1 with hx | hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))
  · rw [min_eq_right hx, mul_one]; exact (min_le_right _ _).trans (le_max_right _ _)

/-- Pure-jump finite-variation Lévy–Khintchine exponent `i γ u + ∫ (exp (i u x) - 1) dν(x)`. -/
def pureJumpCharExp (ν : Measure ℝ) (γ u : ℝ) : ℂ :=
  Complex.I * γ * u + ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂ν

theorem pureJumpCharExp_def (ν : Measure ℝ) (γ u : ℝ) :
    pureJumpCharExp ν γ u = Complex.I * γ * u + ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂ν := rfl

@[simp, grind =] theorem pureJumpCharExp_zero (ν : Measure ℝ) (γ : ℝ) :
    pureJumpCharExp ν γ 0 = 0 := by simp [pureJumpCharExp_def]

@[simp, grind =] theorem pureJumpCharExp_zero_measure (γ u : ℝ) :
    pureJumpCharExp 0 γ u = Complex.I * γ * u := by simp [pureJumpCharExp_def]

/-- Superposition of finite-variation Lévy measures adds their pure-jump exponents. -/
theorem pureJumpCharExp_add {ν₁ ν₂ : Measure ℝ} (h₁ : IsFiniteVariationLevyMeasure ν₁)
    (h₂ : IsFiniteVariationLevyMeasure ν₂) (γ₁ γ₂ u : ℝ) :
    pureJumpCharExp (ν₁ + ν₂) (γ₁ + γ₂) u = pureJumpCharExp ν₁ γ₁ u + pureJumpCharExp ν₂ γ₂ u := by
  rw [pureJumpCharExp_def, pureJumpCharExp_def, pureJumpCharExp_def,
    integral_add_measure (integrable_cexp_sub_one_of_isFiniteVariation h₁ u)
      (integrable_cexp_sub_one_of_isFiniteVariation h₂ u)]; push_cast; ring

/-- Reflecting the Lévy measure and negating the drift negates the frequency. -/
theorem pureJumpCharExp_map_neg (ν : Measure ℝ) (γ u : ℝ) :
    pureJumpCharExp (ν.map Neg.neg) (-γ) u = pureJumpCharExp ν γ (-u) := by
  rw [pureJumpCharExp_def, pureJumpCharExp_def,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  exact congrArg₂ (· + ·) (by push_cast; ring)
    (integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring_nf))

/-- Pure-jump finite-variation characteristic function `exp (t * pureJumpCharExp ν γ u)`. -/
def pureJumpCharFun (ν : Measure ℝ) (γ t u : ℝ) : ℂ := Complex.exp (t * pureJumpCharExp ν γ u)

theorem pureJumpCharFun_def (ν : Measure ℝ) (γ t u : ℝ) :
    pureJumpCharFun ν γ t u = Complex.exp (t * pureJumpCharExp ν γ u) := rfl

@[simp, grind =] theorem pureJumpCharFun_zero (ν : Measure ℝ) (γ t : ℝ) :
    pureJumpCharFun ν γ t 0 = 1 := by simp [pureJumpCharFun_def]

@[simp, grind =] theorem pureJumpCharFun_zero_time (ν : Measure ℝ) (γ u : ℝ) :
    pureJumpCharFun ν γ 0 u = 1 := by simp [pureJumpCharFun_def]

/-- Multiplicative semigroup property of `pureJumpCharFun` in the time parameter `t`. -/
theorem pureJumpCharFun_add (ν : Measure ℝ) (γ s t u : ℝ) :
    pureJumpCharFun ν γ (s + t) u = pureJumpCharFun ν γ s u * pureJumpCharFun ν γ t u := by
  rw [pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def, ← Complex.exp_add]
  congr 1; push_cast; ring

end PureJumpCharExp

/-! ### Polynomial tail moments, integrability, and compound Poisson bridge -/

section TailMomentsAndCompoundPoisson

private lemma measurableSet_one_le_abs : MeasurableSet {x : ℝ | 1 ≤ |x|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma integrable_iff_tail_lt_top {ν : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f ν)
    (hsmall : ∫⁻ x in {x : ℝ | 1 ≤ |x|}ᶜ, ‖f x‖ₑ ∂ν < ⊤) :
    Integrable f ν ↔ ∫⁻ x in {x : ℝ | 1 ≤ |x|}, ‖f x‖ₑ ∂ν < ⊤ := by
  have h := (lintegral_add_compl (μ := ν) (fun x ↦ ‖f x‖ₑ) measurableSet_one_le_abs).symm
  simp only [Integrable, HasFiniteIntegral, hf, true_and, h, ENNReal.add_lt_top, hsmall, and_true]

/-- A measure `ν` on `ℝ` has finite **Lévy tail moment** of order `q` if
`∫_{|x| ≥ 1} |x|^q dν(x) < ∞`. -/
def HasLevyTailMoment (ν : Measure ℝ) (q : ℝ) : Prop :=
  ∫⁻ x in {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal (|x| ^ q) ∂ν < ⊤

@[simp, grind =] theorem hasLevyTailMoment_iff {ν : Measure ℝ} {q : ℝ} :
    HasLevyTailMoment ν q ↔ ∫⁻ x in {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal (|x| ^ q) ∂ν < ⊤ := Iff.rfl

/-- Tail moments are monotone downward in `q`. -/
theorem hasLevyTailMoment_of_le {ν : Measure ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hq : HasLevyTailMoment ν q) : HasLevyTailMoment ν p :=
  (lintegral_mono_ae (by
    filter_upwards [ae_restrict_mem measurableSet_one_le_abs] with x (hx : 1 ≤ |x|)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hx hpq))).trans_lt hq

theorem hasLevyTailMoment_zero (q : ℝ) : HasLevyTailMoment 0 q := by simp [hasLevyTailMoment_iff]

theorem hasLevyTailMoment_add_iff {ν₁ ν₂ : Measure ℝ} {q : ℝ} :
    HasLevyTailMoment (ν₁ + ν₂) q ↔ HasLevyTailMoment ν₁ q ∧ HasLevyTailMoment ν₂ q := by
  simp [hasLevyTailMoment_iff, Measure.restrict_add, lintegral_add_measure, ENNReal.add_lt_top]

theorem hasLevyTailMoment_map_neg_iff {ν : Measure ℝ} {q : ℝ} :
    HasLevyTailMoment (ν.map Neg.neg) q ↔ HasLevyTailMoment ν q := by
  simp only [hasLevyTailMoment_iff]
  rw [setLIntegral_map measurableSet_one_le_abs (by fun_prop) measurable_neg,
    show Neg.neg ⁻¹' {x : ℝ | 1 ≤ |x|} = {x : ℝ | 1 ≤ |x|} by ext x; simp]; simp only [abs_neg]

/-- Under a finite-variation Lévy measure `ν`, `id` is `ν`-integrable iff
`HasLevyTailMoment ν 1`. -/
theorem integrable_id_iff_hasLevyTailMoment_one {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) : Integrable id ν ↔ HasLevyTailMoment ν 1 := by
  rw [integrable_iff_tail_lt_top measurable_id.aestronglyMeasurable
    ((lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem measurableSet_one_le_abs.compl] with x hx
      rw [id_eq, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
        min_eq_left (not_le.mp hx).le])).trans_lt ((setLIntegral_le_lintegral _ _).trans_lt hν.2)),
    hasLevyTailMoment_iff,
    setLIntegral_congr_fun measurableSet_one_le_abs
      (g := fun x ↦ ENNReal.ofReal (|x| ^ (1 : ℝ))) fun _ _ ↦ by
        dsimp only; rw [id_eq, Real.eNorm_eq_ofReal_abs, Real.rpow_one]]

private lemma hasLevyTailMoment_withDensity_of_nonpos_zero {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_zero : ∀ x ≤ 0, g x = 0) {q : ℝ}
    (hint : IntegrableOn (fun x : ℝ ↦ g x * x ^ q) (Ici 1)) :
    HasLevyTailMoment (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) q := by
  rw [hasLevyTailMoment_iff, setLIntegral_withDensity_eq_setLIntegral_mul _
    hg_meas.ennreal_ofReal (by fun_prop) measurableSet_one_le_abs,
    ← lintegral_indicator measurableSet_one_le_abs]
  have heq : ∫⁻ x, {x : ℝ | 1 ≤ |x|}.indicator
      ((fun x ↦ ENNReal.ofReal (g x)) * fun x ↦ ENNReal.ofReal (|x| ^ q)) x =
      ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (g x * x ^ q) := by
    rw [← lintegral_indicator measurableSet_Ici]; refine lintegral_congr fun x ↦ ?_
    by_cases hx1 : x ∈ Ici (1 : ℝ)
    · have hp : 0 < x := zero_lt_one.trans_le hx1
      simp only [indicator_of_mem (show x ∈ {x : ℝ | 1 ≤ |x|} by simpa [abs_of_pos hp] using hx1),
        indicator_of_mem hx1, Pi.mul_apply, abs_of_pos hp, ← ENNReal.ofReal_mul (hg_nn x)]
    · rw [indicator_of_notMem hx1]; by_cases hm : x ∈ {x : ℝ | 1 ≤ |x|}
      · simp [indicator_of_mem hm,
          hg_zero x (le_of_not_gt fun h ↦ hx1 (by simpa [abs_of_pos h] using hm))]
      · rw [indicator_of_notMem hm]
  exact (heq.trans (setLIntegral_congr_fun measurableSet_Ici fun x hx ↦
    (Real.eNorm_eq_ofReal (mul_nonneg (hg_nn x)
      (Real.rpow_nonneg (zero_le_one.trans hx) q))).symm)).trans_lt hint.2

private lemma alphaStableLevyMeasure_zero_right (α : ℝ) : alphaStableLevyMeasure α 0 = 0 :=
  (withDensity_congr_ae (ae_of_all _ fun _ ↦ by simp [alphaStableLevyDensity_def])).trans
    withDensity_zero

/-- For `0 < α < 2`, `σ ≥ 0`, and `q < α`, `alphaStableLevyMeasure α σ` has `q`-th tail moment. -/
theorem hasLevyTailMoment_alphaStableLevyMeasure {α σ q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hσ : 0 ≤ σ) (hq : q < α) : HasLevyTailMoment (alphaStableLevyMeasure α σ) q := by
  rcases hσ.eq_or_lt with rfl | hσp
  · rw [alphaStableLevyMeasure_zero_right]; exact hasLevyTailMoment_zero q
  · refine hasLevyTailMoment_withDensity_of_nonpos_zero (measurable_alphaStableLevyDensity α σ)
      (alphaStableLevyDensity_nonneg α σ) (fun _ hx ↦ alphaStableLevyDensity_of_nonpos hx) ?_
    have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (q - (α + 1))) (Ici 1) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul σ
    refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    have hp : 0 < x := zero_lt_one.trans_le hx
    dsimp only; rw [alphaStableLevyDensity_of_pos hα0 hα2 hσp hp, div_mul_eq_mul_div,
      mul_div_assoc, Real.rpow_sub hp]

/-- For `0 < α < 2`, `σ > 0`, and `q ≥ α`, `alphaStableLevyMeasure α σ` lacks `q`-th tail moment. -/
theorem not_hasLevyTailMoment_alphaStableLevyMeasure {α σ q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hσ : 0 < σ) (hq : α ≤ q) : ¬ HasLevyTailMoment (alphaStableLevyMeasure α σ) q := by
  intro hfin
  have hioi := (lintegral_mono_set (show Ioi (1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} from fun x hx ↦ by
    simpa [abs_of_pos (zero_lt_one.trans hx)] using hx.le)).trans_lt hfin
  rw [alphaStableLevyMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_alphaStableLevyDensity α σ).ennreal_ofReal (by fun_prop) measurableSet_Ioi,
    show ∫⁻ x in Ioi (1 : ℝ), ((fun x ↦ ENNReal.ofReal (alphaStableLevyDensity α σ x)) *
        fun x ↦ ENNReal.ofReal (|x| ^ q)) x =
      ENNReal.ofReal σ * ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (q - (α + 1))) by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hp : 0 < x := zero_lt_one.trans hx
      simp only [Pi.mul_apply, alphaStableLevyDensity_of_pos hα0 hα2 hσ hp, abs_of_pos hp,
        ← ENNReal.ofReal_mul (div_nonneg hσ.le (Real.rpow_nonneg hp.le _)),
        ← ENNReal.ofReal_mul hσ.le]
      congr 1; rw [div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hp],
    ENNReal.mul_lt_top_iff] at hioi
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (q - (α + 1))) (Ioi 1) :=
    ⟨by fun_prop, (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (zero_le_one.trans hx.le) _)).trans_lt
      (hioi.elim (·.2) (·.elim (fun h ↦ absurd h (ENNReal.ofReal_pos.mpr hσ).ne')
        (fun h ↦ h ▸ ENNReal.zero_lt_top)))⟩
  rw [integrableOn_Ioi_rpow_iff one_pos] at hint; linarith

/-- Sharpness counterexample: `0 < α < 1`, `σ > 0` has finite variation yet no first tail moment. -/
theorem not_hasLevyTailMoment_one_alphaStableLevyMeasure {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : 0 < σ) : ¬ HasLevyTailMoment (alphaStableLevyMeasure α σ) 1 :=
  not_hasLevyTailMoment_alphaStableLevyMeasure hα0 (by linarith) hσ hα1.le

/-- Scaling a finite measure with no atom at zero yields a finite-variation Lévy measure. -/
theorem isFiniteVariationLevyMeasure_smul {lam : ℝ} {μJ : Measure ℝ} [IsFiniteMeasure μJ]
    (h0 : μJ {0} = 0) : IsFiniteVariationLevyMeasure (ENNReal.ofReal lam • μJ) :=
  have : IsFiniteMeasure (ENNReal.ofReal lam • μJ) :=
    ⟨by simp [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top, measure_lt_top]⟩
  isFiniteVariationLevyMeasure_of_isFiniteMeasure (by simp [h0])

/-- For `lam ≥ 0` and probability jump law `μJ`, `pureJumpCharExp (lam • μJ) 0 u` equals
`lam * (charFun μJ u - 1)`. -/
theorem pureJumpCharExp_smul_eq_mul_charFun_sub_one {lam : ℝ} (hlam : 0 ≤ lam) (μJ : Measure ℝ)
    [IsProbabilityMeasure μJ] (u : ℝ) :
    pureJumpCharExp (ENNReal.ofReal lam • μJ) 0 u = (lam : ℂ) * (charFun μJ u - 1) := by
  rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
    integral_smul_measure, ENNReal.toReal_ofReal hlam, Complex.real_smul]; congr 1
  rw [integral_sub (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])) (integrable_const _),
    integral_const, probReal_univ, one_smul, charFun_apply_real]
  exact congrArg (· - 1) (integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by ring)))

/-- Exact compound Poisson bridge relating `pureJumpCharFun` to
`TauCeti.Probability.compoundPoissonMeasure`. -/
theorem pureJumpCharFun_eq_charFun_compoundPoissonMeasure {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (μJ : Measure ℝ) [IsProbabilityMeasure μJ] (u : ℝ) :
    pureJumpCharFun (ENNReal.ofReal lam • μJ) 0 t u =
      charFun (TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal (t * lam)) μJ) u := by
  rw [pureJumpCharFun_def, pureJumpCharExp_smul_eq_mul_charFun_sub_one hlam,
    TauCeti.Probability.charFun_compoundPoissonMeasure]
  congr 1; rw [Real.coe_toNNReal _ (mul_nonneg ht hlam)]; push_cast; ring

/-- For `lam > 0`, `q ≥ 0`, and finite `μJ`, `lam • μJ` has `q`-th tail moment iff `|x|^q` is
`μJ`-integrable. -/
theorem hasLevyTailMoment_smul_iff_integrable_abs_rpow {lam q : ℝ} (hlam : 0 < lam) (hq : 0 ≤ q)
    (μJ : Measure ℝ) [IsFiniteMeasure μJ] :
    HasLevyTailMoment (ENNReal.ofReal lam • μJ) q ↔ Integrable (fun x : ℝ ↦ |x| ^ q) μJ := by
  rw [integrable_iff_tail_lt_top (by fun_prop)
    ((lintegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) (by
      filter_upwards [ae_restrict_mem measurableSet_one_le_abs.compl] with x hx
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) q)]
      exact ENNReal.ofReal_le_one.mpr
        (Real.rpow_le_one (abs_nonneg x) (not_le.mp hx).le hq))).trans_lt
      (by simp [measure_lt_top])),
    setLIntegral_congr_fun measurableSet_one_le_abs fun x _ ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) q),
    hasLevyTailMoment_iff, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ENNReal.mul_lt_top_iff]
  exact ⟨fun h ↦ h.elim (·.2) (·.elim (fun h ↦ absurd h (ENNReal.ofReal_pos.mpr hlam).ne')
    (fun h ↦ h ▸ ENNReal.zero_lt_top)), fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩⟩

end TailMomentsAndCompoundPoisson

/-! ### Two-sided `α`-stable Lévy measures -/

section TwoSidedStable

/-- Two-sided `α`-stable Lévy density (`cPos / x^(α+1)` on `x > 0`, `cNeg / |x|^(α+1)` on
`x < 0`). -/
def twoSidedStableLevyDensity (α cPos cNeg x : ℝ) : ℝ :=
  alphaStableLevyDensity α cPos x + alphaStableLevyDensity α cNeg (-x)

theorem twoSidedStableLevyDensity_def (α cPos cNeg x : ℝ) :
    twoSidedStableLevyDensity α cPos cNeg x =
      alphaStableLevyDensity α cPos x + alphaStableLevyDensity α cNeg (-x) := rfl

@[simp, grind =] theorem twoSidedStableLevyDensity_of_pos {α cPos cNeg x : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hcPos : 0 ≤ cPos) (hx : 0 < x) :
    twoSidedStableLevyDensity α cPos cNeg x = cPos / x ^ (α + 1) := by
  rw [twoSidedStableLevyDensity_def, alphaStableLevyDensity_of_nonpos (by linarith : -x ≤ 0),
    add_zero]
  exact hcPos.eq_or_lt.elim (fun h ↦ by subst h; simp [alphaStableLevyDensity_def])
    (alphaStableLevyDensity_of_pos hα0 hα2 · hx)

@[simp, grind =] theorem twoSidedStableLevyDensity_of_neg {α cPos cNeg x : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hcNeg : 0 ≤ cNeg) (hx : x < 0) :
    twoSidedStableLevyDensity α cPos cNeg x = cNeg / |x| ^ (α + 1) := by
  rw [twoSidedStableLevyDensity_def, alphaStableLevyDensity_of_nonpos hx.le, zero_add,
    abs_of_neg hx]
  exact hcNeg.eq_or_lt.elim (fun h ↦ by subst h; simp [alphaStableLevyDensity_def])
    (alphaStableLevyDensity_of_pos hα0 hα2 · (neg_pos.mpr hx))

@[simp, grind =] theorem twoSidedStableLevyDensity_zero (α cPos cNeg : ℝ) :
    twoSidedStableLevyDensity α cPos cNeg 0 = 0 := by simp [twoSidedStableLevyDensity_def]

theorem twoSidedStableLevyDensity_nonneg (α cPos cNeg x : ℝ) :
    0 ≤ twoSidedStableLevyDensity α cPos cNeg x :=
  add_nonneg (alphaStableLevyDensity_nonneg α cPos x) (alphaStableLevyDensity_nonneg α cNeg (-x))

@[fun_prop] theorem measurable_twoSidedStableLevyDensity (α cPos cNeg : ℝ) :
    Measurable (twoSidedStableLevyDensity α cPos cNeg) :=
  (measurable_alphaStableLevyDensity α cPos).add
    ((measurable_alphaStableLevyDensity α cNeg).comp measurable_neg)

/-- Two-sided `α`-stable Lévy measure on `ℝ`. -/
def twoSidedStableLevyMeasure (α cPos cNeg : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (twoSidedStableLevyDensity α cPos cNeg x)

theorem twoSidedStableLevyMeasure_def (α cPos cNeg : ℝ) :
    twoSidedStableLevyMeasure α cPos cNeg =
      volume.withDensity fun x ↦ ENNReal.ofReal (twoSidedStableLevyDensity α cPos cNeg x) := rfl

instance instSigmaFiniteTwoSidedStableLevyMeasure (α cPos cNeg : ℝ) :
    SigmaFinite (twoSidedStableLevyMeasure α cPos cNeg) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Decomposition of `twoSidedStableLevyMeasure` into positive and reflected one-sided parts. -/
theorem twoSidedStableLevyMeasure_eq_add (α cPos cNeg : ℝ) :
    twoSidedStableLevyMeasure α cPos cNeg =
      alphaStableLevyMeasure α cPos + (alphaStableLevyMeasure α cNeg).map Neg.neg := by
  rw [twoSidedStableLevyMeasure_def, alphaStableLevyMeasure_def, alphaStableLevyMeasure_def,
    withDensity_map_neg (measurable_alphaStableLevyDensity α cNeg).ennreal_ofReal,
    ← withDensity_add_left (measurable_alphaStableLevyDensity α cPos).ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
    simp only [twoSidedStableLevyDensity_def, Pi.add_apply,
      ENNReal.ofReal_add (alphaStableLevyDensity_nonneg α cPos x)
        (alphaStableLevyDensity_nonneg α cNeg (-x))])

/-- For `0 < α < 2` and `cPos, cNeg ≥ 0`, `twoSidedStableLevyMeasure` is a Lévy measure. -/
theorem isLevyMeasure_twoSidedStableLevyMeasure {α cPos cNeg : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hcPos : 0 ≤ cPos) (hcNeg : 0 ≤ cNeg) : IsLevyMeasure (twoSidedStableLevyMeasure α cPos cNeg) :=
  have h1 : ∀ {σ : ℝ}, 0 ≤ σ → IsLevyMeasure (alphaStableLevyMeasure α σ) := fun hσ ↦
    hσ.eq_or_lt.elim (fun h ↦ h ▸ alphaStableLevyMeasure_zero_right α ▸
      isFiniteVariationLevyMeasure_zero.1)
      fun hp ↦ (isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure hα0 hα2 hp).1
  twoSidedStableLevyMeasure_eq_add α cPos cNeg ▸
    isLevyMeasure_add (h1 hcPos) (isLevyMeasure_map_neg (h1 hcNeg))

/-- For `0 < α < 1` and `cPos, cNeg ≥ 0`, `twoSidedStableLevyMeasure` has finite variation. -/
theorem isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure {α cPos cNeg : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hcPos : 0 ≤ cPos) (hcNeg : 0 ≤ cNeg) :
    IsFiniteVariationLevyMeasure (twoSidedStableLevyMeasure α cPos cNeg) :=
  have h1 : ∀ {σ : ℝ}, 0 ≤ σ → IsFiniteVariationLevyMeasure (alphaStableLevyMeasure α σ) :=
    fun hσ ↦ hσ.eq_or_lt.elim
      (fun h ↦ h ▸ alphaStableLevyMeasure_zero_right α ▸ isFiniteVariationLevyMeasure_zero)
      (isFiniteVariationLevyMeasure_alphaStableLevyMeasure_of_lt_one hα0 hα1)
  twoSidedStableLevyMeasure_eq_add α cPos cNeg ▸
    isFiniteVariationLevyMeasure_add (h1 hcPos) (isFiniteVariationLevyMeasure_map_neg (h1 hcNeg))

/-- For `1 ≤ α < 2` with `cPos + cNeg > 0`, `twoSidedStableLevyMeasure` has infinite variation. -/
theorem not_isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure {α cPos cNeg : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α < 2) (hsum : 0 < cPos + cNeg) :
    ¬ IsFiniteVariationLevyMeasure (twoSidedStableLevyMeasure α cPos cNeg) := by
  rw [twoSidedStableLevyMeasure_eq_add]; intro hfv; by_cases hpos : 0 < cPos
  · exact not_isFiniteVariationLevyMeasure_alphaStableLevyMeasure hα1 hα2 hpos
      (isFiniteVariationLevyMeasure_left_of_add hfv)
  · rw [add_comm] at hfv
    have h2 := isFiniteVariationLevyMeasure_map_neg (isFiniteVariationLevyMeasure_left_of_add hfv)
    rw [Measure.map_map measurable_neg measurable_neg, Function.comp_def,
      show (fun x : ℝ ↦ - -x) = id from funext neg_neg, Measure.map_id] at h2
    exact not_isFiniteVariationLevyMeasure_alphaStableLevyMeasure hα1 hα2 (by linarith) h2

/-- Sharp tail-moment threshold (positive side): `q < α` implies `HasLevyTailMoment`. -/
theorem hasLevyTailMoment_twoSidedStableLevyMeasure {α cPos cNeg q : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hcPos : 0 ≤ cPos) (hcNeg : 0 ≤ cNeg) (hq : q < α) :
    HasLevyTailMoment (twoSidedStableLevyMeasure α cPos cNeg) q := by
  rw [twoSidedStableLevyMeasure_eq_add, hasLevyTailMoment_add_iff, hasLevyTailMoment_map_neg_iff]
  exact ⟨hasLevyTailMoment_alphaStableLevyMeasure hα0 hα2 hcPos hq,
    hasLevyTailMoment_alphaStableLevyMeasure hα0 hα2 hcNeg hq⟩

/-- Sharp tail-moment threshold (negative side): `α ≤ q` with `cPos + cNeg > 0` fails
`HasLevyTailMoment`. -/
theorem not_hasLevyTailMoment_twoSidedStableLevyMeasure {α cPos cNeg q : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hsum : 0 < cPos + cNeg) (hq : α ≤ q) :
    ¬ HasLevyTailMoment (twoSidedStableLevyMeasure α cPos cNeg) q := by
  rw [twoSidedStableLevyMeasure_eq_add, hasLevyTailMoment_add_iff, hasLevyTailMoment_map_neg_iff]
  rintro ⟨h1, h2⟩; by_cases hpos : 0 < cPos
  · exact not_hasLevyTailMoment_alphaStableLevyMeasure hα0 hα2 hpos hq h1
  · exact not_hasLevyTailMoment_alphaStableLevyMeasure hα0 hα2 (by linarith) hq h2

end TwoSidedStable

/-! ### CGMY tempered stable Lévy measures and closed-form characteristic exponent -/

section CGMY

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma integrableOn_rpow_mul_exp_neg_Ici {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-(r * x))) (Ici 1) := by
  have hmax : IntegrableOn (fun x : ℝ ↦ x ^ (max s 0) * Real.exp (-(r * x))) (Ici 1) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := max s 0) (b := r)
        (by linarith [le_max_right s 0]) one_pos hr).congr_fun
        (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).mono_set
        (Ioi_subset_Ioi zero_le_one))
  refine hmax.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (le_max_left s 0))
    (Real.exp_nonneg _)

private def posTemperedPowerDensity (C r Y x : ℝ) : ℝ :=
  if 0 < x then C * Real.exp (-(r * x)) / x ^ (1 + Y) else 0

private lemma posTemperedPowerDensity_nonneg {C : ℝ} (hC : 0 ≤ C) (r Y x : ℝ) :
    0 ≤ posTemperedPowerDensity C r Y x := by
  unfold posTemperedPowerDensity; split_ifs with h <;> positivity

private lemma measurable_posTemperedPowerDensity (C r Y : ℝ) :
    Measurable (posTemperedPowerDensity C r Y) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private def posTemperedPowerMeasure (C r Y : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (posTemperedPowerDensity C r Y x)

private lemma integrableOn_posTempered_Ici {C r Y : ℝ} (hr : 0 < r) :
    IntegrableOn (posTemperedPowerDensity C r Y) (Ici 1) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ C * (x ^ (-(1 + Y)) * Real.exp (-(r * x)))) (Ici 1) :=
    (integrableOn_rpow_mul_exp_neg_Ici hr (-(1 + Y))).const_mul C
  refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
  have hp : 0 < x := zero_lt_one.trans_le hx
  dsimp only; rw [posTemperedPowerDensity, ite_eq_left hp, div_eq_mul_inv, ← Real.rpow_neg hp.le]
  ring

private lemma integrableOn_pow_mul_posTempered_Ioo {C r Y : ℝ} (hC : 0 < C) (hr : 0 < r)
    {k : ℕ} (hYk : Y < k) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * posTemperedPowerDensity C r Y x) (Ioo 0 1) := by
  have hpow : IntegrableOn (fun x : ℝ ↦ C * x ^ ((k : ℝ) - 1 - Y)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul C
  refine hpow.mono' (((by fun_prop : Measurable fun x : ℝ ↦ x ^ k).mul
    (measurable_posTemperedPowerDensity C r Y)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  rw [posTemperedPowerDensity, ite_eq_left hx0, Real.norm_of_nonneg (by positivity),
    show x ^ k * (C * Real.exp (-(r * x)) / x ^ (1 + Y)) =
        (C * x ^ ((k : ℝ) - 1 - Y)) * Real.exp (-(r * x)) by
      have hxk : x ^ k * x ^ (-(1 + Y)) = x ^ ((k : ℝ) - 1 - Y) := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_add hx0]; congr 1; ring
      rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, ← hxk]; ring]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [hx0.le]))

private lemma isSpectrallyPositiveLevyMeasure_posTemperedPowerMeasure {C r Y : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hY2 : Y < 2) :
    IsSpectrallyPositiveLevyMeasure (posTemperedPowerMeasure C r Y) :=
  isSpectrallyPositiveLevyMeasure_withDensity (measurable_posTemperedPowerDensity C r Y)
    (fun _ hx ↦ ite_eq_right (not_lt.mpr hx))
    (integrableOn_pow_mul_posTempered_Ioo hC hr (k := 2) (by exact_mod_cast hY2))
    (integrableOn_posTempered_Ici hr)

private lemma isFiniteVariationLevyMeasure_posTemperedPowerMeasure {C r Y : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hY1 : Y < 1) :
    IsFiniteVariationLevyMeasure (posTemperedPowerMeasure C r Y) :=
  (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_withDensity (measurable_posTemperedPowerDensity C r Y)
      (posTemperedPowerDensity_nonneg hC.le r Y) (fun _ hx ↦ ite_eq_right (not_lt.mpr hx))
      (by simpa only [pow_one] using
        integrableOn_pow_mul_posTempered_Ioo hC hr (k := 1) (by simpa using hY1))
      (integrableOn_posTempered_Ici hr))).2

private lemma hasLevyTailMoment_posTemperedPowerMeasure {C r Y : ℝ} (hC : 0 < C) (hr : 0 < r)
    (q : ℝ) : HasLevyTailMoment (posTemperedPowerMeasure C r Y) q := by
  refine hasLevyTailMoment_withDensity_of_nonpos_zero (measurable_posTemperedPowerDensity C r Y)
    (posTemperedPowerDensity_nonneg hC.le r Y) (fun _ hx ↦ ite_eq_right (not_lt.mpr hx)) ?_
  have hint : IntegrableOn (fun x : ℝ ↦ C * (x ^ (q - (1 + Y)) * Real.exp (-(r * x)))) (Ici 1) :=
    (integrableOn_rpow_mul_exp_neg_Ici hr (q - (1 + Y))).const_mul C
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
  have hp : 0 < x := zero_lt_one.trans_le hx
  dsimp only; rw [posTemperedPowerDensity, ite_eq_left hp, Real.rpow_sub hp]; ring

private lemma integral_Ioi_rpow_mul_exp_neg_mul_cexp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (v : ℝ) :
    ∫ x in Ioi (0 : ℝ),
      ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) =
      (Real.Gamma a : ℂ) * ((r : ℂ) - Complex.I * v) ^ (-(a : ℂ)) := by
  have hcf := TauCeti.Probability.charFun_gammaMeasure ha hr v
  rw [charFun_apply_real, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr,
    show ∫ x in Ioi (0 : ℝ), (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) •
        Complex.exp ((v : ℂ) * x * Complex.I) = ((r ^ a / Real.Gamma a : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * v * x) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.real_smul, show (v : ℂ) * x * Complex.I = Complex.I * v * x by ring]
      push_cast; ring] at hcf
  have hΓ : (Real.Gamma a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  have hra : ((r ^ a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr a).ne'
  have h1 := congrArg (((Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹) * ·) hcf
  rw [← mul_assoc, show (Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹ *
      ((r ^ a / Real.Gamma a : ℝ) : ℂ) = 1 by push_cast; field_simp [hΓ, hra], one_mul] at h1
  rw [h1, mul_assoc]; congr 1
  have hz_ne : (1 - Complex.I * (v : ℂ) / r) ≠ 0 :=
    ne_zero_of_re_pos (by simp [Complex.div_ofReal_re])
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hprod : (r : ℂ) * (1 - Complex.I * v / r) = (r : ℂ) - Complex.I * v := by field_simp [hr_ne]
  rw [show ((r ^ a : ℝ) : ℂ)⁻¹ = Complex.exp (Complex.log (r : ℂ) * (-(a : ℂ))) by
        rw [← Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_neg, Complex.ofReal_cpow hr.le],
    Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (hprod ▸ mul_ne_zero hr_ne hz_ne), ← hprod,
    Complex.log_ofReal_mul hr hz_ne, Complex.ofReal_log hr.le]; congr 1; ring

private lemma integrable_posTempered_prod {C r Y : ℝ} (hC : 0 < C) (hr : 0 < r) (hY1 : Y < 1)
    (a b : ℝ) :
    Integrable (uncurry fun x v : ℝ ↦ (Complex.I * (C : ℂ)) *
        (((x ^ (-Y) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc a b))) := by
  have hx_int : IntegrableOn (fun x : ℝ ↦ C * (x ^ (-Y) * Real.exp (-(r * x)))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -Y) (b := r)
      (by linarith) one_pos hr).congr_fun
      (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul C
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (Complex.I * (C : ℂ)) *
      (((p.1 ^ (-Y) * Real.exp (-(r * p.1)) : ℝ) : ℂ) * Complex.exp (Complex.I * p.2 * p.1))) := by
    fun_prop
  refine (hx_int.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b))).mono' hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ ⟨hx, _⟩
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hC, abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_pos (Real.exp_pos _)]
  rw [show Complex.I * (v : ℂ) * (x : ℂ) = ((v * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]

private lemma integral_cexp_sub_one_posTempered_eq_intervalIntegral {C r Y : ℝ} (hC : 0 < C)
    (hr : 0 < r) (hY1 : Y < 1) (u : ℝ) :
    ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(posTemperedPowerMeasure C r Y) =
      ∫ v in (0 : ℝ)..u, (Complex.I * (C : ℂ) * (Real.Gamma (1 - Y) : ℂ)) *
        ((r : ℂ) - Complex.I * v) ^ (((Y - 1 : ℝ) : ℂ)) := by
  have hiter : ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(posTemperedPowerMeasure C r Y) =
      ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (C : ℂ)) *
        (((x ^ (-Y) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    rw [posTemperedPowerMeasure, integral_withDensity_eq_integral_toReal_smul
        (measurable_posTemperedPowerDensity C r Y).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        rw [posTemperedPowerDensity, ite_eq_right (show ¬ 0 < x from hx),
          ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (posTemperedPowerDensity_nonneg hC.le r Y x),
      posTemperedPowerDensity, ite_eq_left (show 0 < x from hx), Complex.real_smul,
      ← intervalIntegral_cexp_mul u x, ← intervalIntegral.integral_const_mul]
    have hpowC : (x : ℂ) / ((x ^ (1 + Y) : ℝ) : ℂ) = ((x ^ (-Y) : ℝ) : ℂ) := by
      exact_mod_cast (show x / x ^ (1 + Y) = x ^ (-Y) by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm, ← Real.rpow_add_one hx.ne']; congr 1
        ring)
    refine intervalIntegral.integral_congr fun v _ ↦ ?_; push_cast; rw [← hpowC]; ring
  rw [hiter, show ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (C : ℂ)) *
        (((x ^ (-Y) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) =
      ∫ v in (0 : ℝ)..u, ∫ x in Ioi (0 : ℝ), (Complex.I * (C : ℂ)) *
        (((x ^ (-Y) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) by
      rcases le_total 0 u with hu | hu
      · rw [intervalIntegral.integral_of_le hu,
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_le hu]
        exact integral_integral_swap (integrable_posTempered_prod hC hr hY1 0 u)
      · rw [intervalIntegral.integral_of_ge hu,
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_ge hu,
          integral_neg]
        exact congrArg Neg.neg (integral_integral_swap (integrable_posTempered_prod hC hr hY1 u 0))]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hinner := integral_Ioi_rpow_mul_exp_neg_mul_cexp (a := 1 - Y) (r := r) (by linarith) hr v
  rw [show (1 - Y : ℝ) - 1 = -Y by ring] at hinner
  rw [integral_const_mul, hinner,
    show -((1 - Y : ℝ) : ℂ) = ((Y - 1 : ℝ) : ℂ) by push_cast; ring]; ring

private lemma integral_Ioi_cexp_sub_one_posTempered {C r Y : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hY0 : 0 < Y) (hY1 : Y < 1) (u : ℝ) :
    ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(posTemperedPowerMeasure C r Y) =
      (C : ℂ) * Complex.Gamma (-Y) *
        (((r : ℂ) - Complex.I * u) ^ (Y : ℂ) - (r : ℂ) ^ (Y : ℂ)) := by
  rw [integral_cexp_sub_one_posTempered_eq_intervalIntegral hC hr hY1 u]
  have hΓ_rel : Complex.Gamma (-(Y : ℂ)) * (Y : ℂ) = -(Real.Gamma (1 - Y) : ℂ) := by
    have h1 := Complex.Gamma_add_one (-(Y : ℂ)) (by exact_mod_cast (neg_ne_zero.mpr hY0.ne'))
    rw [show -(Y : ℂ) + 1 = ((1 - Y : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at h1
    linear_combination h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ ↦ (C : ℂ) * Complex.Gamma (-Y) * ((r : ℂ) - Complex.I * w) ^ (Y : ℂ))
    (f' := fun v : ℝ ↦
      (Complex.I * (C : ℂ) * (Real.Gamma (1 - Y) : ℂ)) *
        ((r : ℂ) - Complex.I * v) ^ ((Y - 1 : ℝ) : ℂ))
    (a := (0 : ℝ)) (b := u)
    (fun v _ ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ (r : ℂ) - Complex.I * (w : ℂ)) (-Complex.I) v := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).const_sub (r : ℂ)
      have hcomp := (((hasDerivAt_id ((r : ℂ) - Complex.I * v)).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hr]))) (c := (Y : ℂ))).scomp v
          hlin).const_mul ((C : ℂ) * Complex.Gamma (-Y))
      simp only [Function.comp_def, smul_eq_mul, id_eq, mul_one] at hcomp; convert hcomp using 1
      rw [show ((Y - 1 : ℝ) : ℂ) = (Y : ℂ) - 1 by push_cast; ring]
      linear_combination Complex.I * (C : ℂ) * ((r : ℂ) - Complex.I * v) ^ ((Y : ℂ) - 1) * hΓ_rel)
    ((continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const fun _ ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hr])))).intervalIntegrable _ _)
  rw [hftc]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, mul_sub]

/-- CGMY tempered stable Lévy density (`C exp(-M x) / x^(1+Y)` on `x > 0`,
`C exp(-G |x|) / |x|^(1+Y)` on `x < 0` when `C, G, M > 0`, `Y < 2`). -/
def cgmyLevyDensity (C G M Y x : ℝ) : ℝ :=
  if 0 < C ∧ 0 < G ∧ 0 < M ∧ Y < 2 then
    if 0 < x then C * Real.exp (-(M * x)) / x ^ (1 + Y)
    else if x < 0 then C * Real.exp (-(G * |x|)) / |x| ^ (1 + Y) else 0
  else 0

theorem cgmyLevyDensity_def (C G M Y x : ℝ) :
    cgmyLevyDensity C G M Y x =
      if 0 < C ∧ 0 < G ∧ 0 < M ∧ Y < 2 then
        if 0 < x then C * Real.exp (-(M * x)) / x ^ (1 + Y)
        else if x < 0 then C * Real.exp (-(G * |x|)) / |x| ^ (1 + Y) else 0
      else 0 := rfl

@[simp, grind =] theorem cgmyLevyDensity_of_pos {C G M Y x : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hM : 0 < M) (hY2 : Y < 2) (hx : 0 < x) :
    cgmyLevyDensity C G M Y x = C * Real.exp (-(M * x)) / x ^ (1 + Y) := by
  rw [cgmyLevyDensity_def, ite_eq_left ⟨hC, hG, hM, hY2⟩, ite_eq_left hx]

@[simp, grind =] theorem cgmyLevyDensity_of_neg {C G M Y x : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hM : 0 < M) (hY2 : Y < 2) (hx : x < 0) :
    cgmyLevyDensity C G M Y x = C * Real.exp (-(G * |x|)) / |x| ^ (1 + Y) := by
  rw [cgmyLevyDensity_def, ite_eq_left ⟨hC, hG, hM, hY2⟩, ite_eq_right (not_lt.mpr hx.le),
    ite_eq_left hx]

@[simp, grind =] theorem cgmyLevyDensity_zero (C G M Y : ℝ) : cgmyLevyDensity C G M Y 0 = 0 := by
  simp [cgmyLevyDensity_def]

theorem cgmyLevyDensity_nonneg (C G M Y x : ℝ) : 0 ≤ cgmyLevyDensity C G M Y x := by
  rw [cgmyLevyDensity_def]; split_ifs with h1 h2 h3
  · have := h1.1; positivity
  · have := h1.1; positivity
  · exact le_rfl
  · exact le_rfl

@[fun_prop] theorem measurable_cgmyLevyDensity (C G M Y : ℝ) :
    Measurable (cgmyLevyDensity C G M Y) := by
  by_cases hp : 0 < C ∧ 0 < G ∧ 0 < M ∧ Y < 2
  · rw [show cgmyLevyDensity C G M Y = fun x ↦
      if 0 < x then C * Real.exp (-(M * x)) / x ^ (1 + Y)
      else if x < 0 then C * Real.exp (-(G * |x|)) / |x| ^ (1 + Y) else 0 by
      ext x; simp [cgmyLevyDensity_def, hp]]
    exact Measurable.ite measurableSet_Ioi (by fun_prop)
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
  · convert measurable_const (a := (0 : ℝ)) using 1; ext x; exact ite_eq_right fun h ↦ hp h

/-- CGMY tempered stable Lévy measure on `ℝ`. -/
def cgmyLevyMeasure (C G M Y : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cgmyLevyDensity C G M Y x)

theorem cgmyLevyMeasure_def (C G M Y : ℝ) :
    cgmyLevyMeasure C G M Y =
      volume.withDensity fun x ↦ ENNReal.ofReal (cgmyLevyDensity C G M Y x) := rfl

instance instSigmaFiniteCgmyLevyMeasure (C G M Y : ℝ) : SigmaFinite (cgmyLevyMeasure C G M Y) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

private lemma cgmyLevyMeasure_eq_add {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hY2 : Y < 2) :
    cgmyLevyMeasure C G M Y =
      posTemperedPowerMeasure C M Y + (posTemperedPowerMeasure C G Y).map Neg.neg := by
  rw [cgmyLevyMeasure_def, posTemperedPowerMeasure, posTemperedPowerMeasure,
    withDensity_map_neg (measurable_posTemperedPowerDensity C G Y).ennreal_ofReal,
    ← withDensity_add_left (measurable_posTemperedPowerDensity C M Y).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, ← ENNReal.ofReal_add (posTemperedPowerDensity_nonneg hC.le M Y x)
    (posTemperedPowerDensity_nonneg hC.le G Y (-x))]
  congr 1; rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [cgmyLevyDensity_of_neg hC hG hM hY2 hx, posTemperedPowerDensity, posTemperedPowerDensity,
      ite_eq_right (not_lt.mpr hx.le), ite_eq_left (neg_pos.mpr hx), zero_add, abs_of_neg hx]
  · simp [posTemperedPowerDensity]
  · rw [cgmyLevyDensity_of_pos hC hG hM hY2 hx, posTemperedPowerDensity, posTemperedPowerDensity,
      ite_eq_left hx, ite_eq_right (by linarith), add_zero]

/-- For `C, G, M > 0` and `Y < 2`, `cgmyLevyMeasure C G M Y` is a Lévy measure. -/
theorem isLevyMeasure_cgmyLevyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hY2 : Y < 2) : IsLevyMeasure (cgmyLevyMeasure C G M Y) :=
  cgmyLevyMeasure_eq_add hC hG hM hY2 ▸ isLevyMeasure_add
    (isSpectrallyPositiveLevyMeasure_posTemperedPowerMeasure hC hM hY2).1
    (isLevyMeasure_map_neg (isSpectrallyPositiveLevyMeasure_posTemperedPowerMeasure hC hG hY2).1)

/-- For `C, G, M > 0` and `Y < 1`, `cgmyLevyMeasure C G M Y` has finite variation. -/
theorem isFiniteVariationLevyMeasure_cgmyLevyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hM : 0 < M) (hY1 : Y < 1) : IsFiniteVariationLevyMeasure (cgmyLevyMeasure C G M Y) :=
  cgmyLevyMeasure_eq_add hC hG hM (by linarith) ▸ isFiniteVariationLevyMeasure_add
    (isFiniteVariationLevyMeasure_posTemperedPowerMeasure hC hM hY1)
    (isFiniteVariationLevyMeasure_map_neg
      (isFiniteVariationLevyMeasure_posTemperedPowerMeasure hC hG hY1))

/-- For `C, G, M > 0` and `1 ≤ Y < 2`, `cgmyLevyMeasure C G M Y` has infinite variation. -/
theorem not_isFiniteVariationLevyMeasure_cgmyLevyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hM : 0 < M) (hY1 : 1 ≤ Y) (hY2 : Y < 2) :
    ¬ IsFiniteVariationLevyMeasure (cgmyLevyMeasure C G M Y) := by
  rw [cgmyLevyMeasure_eq_add hC hG hM hY2]; intro hfv
  have heq : posTemperedPowerMeasure C M Y = temperedStableLevyMeasure Y C M :=
    withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal (by
      by_cases hx : 0 < x
      · rw [posTemperedPowerDensity, ite_eq_left hx,
          temperedStableLevyDensity_of_pos (zero_lt_one.trans_le hY1) hY2 hC hM hx, add_comm]
      · rw [posTemperedPowerDensity, ite_eq_right hx,
          temperedStableLevyDensity_of_nonpos (not_lt.mp hx)]))
  exact not_isFiniteVariationLevyMeasure_temperedStableLevyMeasure hY1 hY2 hC hM
    (heq ▸ isFiniteVariationLevyMeasure_left_of_add hfv)

/-- For `C, G, M > 0`, `Y < 2`, `cgmyLevyMeasure` has finite polynomial tail moments of all
orders `q : ℝ`. -/
theorem hasLevyTailMoment_cgmyLevyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hY2 : Y < 2) (q : ℝ) : HasLevyTailMoment (cgmyLevyMeasure C G M Y) q := by
  rw [cgmyLevyMeasure_eq_add hC hG hM hY2, hasLevyTailMoment_add_iff, hasLevyTailMoment_map_neg_iff]
  exact ⟨hasLevyTailMoment_posTemperedPowerMeasure hC hM q,
    hasLevyTailMoment_posTemperedPowerMeasure hC hG q⟩

/-- Closed-form CGMY exponent `C Γ(-Y) ((M - i u)^Y - M^Y + (G + i u)^Y - G^Y)`. -/
def cgmyCharExp (C G M Y u : ℝ) : ℂ :=
  (C : ℂ) * Complex.Gamma (-Y) *
    (((M : ℂ) - Complex.I * u) ^ (Y : ℂ) - (M : ℂ) ^ (Y : ℂ) +
      ((G : ℂ) + Complex.I * u) ^ (Y : ℂ) - (G : ℂ) ^ (Y : ℂ))

theorem cgmyCharExp_def (C G M Y u : ℝ) :
    cgmyCharExp C G M Y u =
      (C : ℂ) * Complex.Gamma (-Y) *
        (((M : ℂ) - Complex.I * u) ^ (Y : ℂ) - (M : ℂ) ^ (Y : ℂ) +
          ((G : ℂ) + Complex.I * u) ^ (Y : ℂ) - (G : ℂ) ^ (Y : ℂ)) := rfl

@[simp, grind =] theorem cgmyCharExp_zero (C G M Y : ℝ) : cgmyCharExp C G M Y 0 = 0 := by
  simp [cgmyCharExp_def]

/-- **CGMY characteristic exponent identity**: for `C, G, M > 0` and `0 < Y < 1`,
`pureJumpCharExp (cgmyLevyMeasure C G M Y) 0 u = cgmyCharExp C G M Y u`. -/
theorem pureJumpCharExp_cgmyLevyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hY0 : 0 < Y) (hY1 : Y < 1) (u : ℝ) :
    pureJumpCharExp (cgmyLevyMeasure C G M Y) 0 u = cgmyCharExp C G M Y u := by
  rw [cgmyLevyMeasure_eq_add hC hG hM (by linarith), show (0 : ℝ) = 0 + 0 by ring,
    pureJumpCharExp_add (isFiniteVariationLevyMeasure_posTemperedPowerMeasure hC hM hY1)
      (isFiniteVariationLevyMeasure_map_neg
        (isFiniteVariationLevyMeasure_posTemperedPowerMeasure hC hG hY1)),
    show (0 : ℝ) = -0 by ring, pureJumpCharExp_map_neg, pureJumpCharExp_def, pureJumpCharExp_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, neg_zero]
  rw [integral_Ioi_cexp_sub_one_posTempered hC hM hY0 hY1 u,
    integral_Ioi_cexp_sub_one_posTempered hC hG hY0 hY1 (-u), cgmyCharExp_def,
    show (G : ℂ) - Complex.I * ((-u : ℝ) : ℂ) = (G : ℂ) + Complex.I * u by push_cast; ring]; ring

end CGMY

/-! ### Variance Gamma (VG) Lévy measures and characteristic functions -/

section VarianceGamma

/-- Variance Gamma (VG) Lévy density (`Y = 0` specialization of `cgmyLevyDensity`). -/
def vgLevyDensity (C G M x : ℝ) : ℝ := cgmyLevyDensity C G M 0 x

theorem vgLevyDensity_def (C G M x : ℝ) : vgLevyDensity C G M x = cgmyLevyDensity C G M 0 x := rfl

@[simp, grind =] theorem vgLevyDensity_of_pos {C G M x : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hx : 0 < x) : vgLevyDensity C G M x = C * Real.exp (-(M * x)) / x := by
  rw [vgLevyDensity_def, cgmyLevyDensity_of_pos hC hG hM (by norm_num) hx, add_zero, Real.rpow_one]

@[simp, grind =] theorem vgLevyDensity_of_neg {C G M x : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hx : x < 0) : vgLevyDensity C G M x = C * Real.exp (-(G * |x|)) / |x| := by
  rw [vgLevyDensity_def, cgmyLevyDensity_of_neg hC hG hM (by norm_num) hx, add_zero, Real.rpow_one]

@[simp, grind =] theorem vgLevyDensity_zero (C G M : ℝ) : vgLevyDensity C G M 0 = 0 :=
  cgmyLevyDensity_zero C G M 0

theorem vgLevyDensity_nonneg (C G M x : ℝ) : 0 ≤ vgLevyDensity C G M x :=
  cgmyLevyDensity_nonneg C G M 0 x

@[fun_prop] theorem measurable_vgLevyDensity (C G M : ℝ) : Measurable (vgLevyDensity C G M) :=
  measurable_cgmyLevyDensity C G M 0

/-- Variance Gamma (VG) Lévy measure (`Y = 0` specialization of `cgmyLevyMeasure`). -/
def vgLevyMeasure (C G M : ℝ) : Measure ℝ := cgmyLevyMeasure C G M 0

theorem vgLevyMeasure_def (C G M : ℝ) : vgLevyMeasure C G M = cgmyLevyMeasure C G M 0 := rfl

/-- For `C, G, M > 0`, `vgLevyMeasure C G M` is a finite-variation Lévy measure. -/
theorem isFiniteVariationLevyMeasure_vgLevyMeasure {C G M : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hM : 0 < M) : IsFiniteVariationLevyMeasure (vgLevyMeasure C G M) :=
  isFiniteVariationLevyMeasure_cgmyLevyMeasure hC hG hM zero_lt_one

/-- For `C, G, M > 0`, `vgLevyMeasure C G M` has finite polynomial tail moments of all orders. -/
theorem hasLevyTailMoment_vgLevyMeasure {C G M : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (q : ℝ) : HasLevyTailMoment (vgLevyMeasure C G M) q :=
  hasLevyTailMoment_cgmyLevyMeasure hC hG hM (by norm_num) q

private lemma posTemperedPowerMeasure_zero_eq_gamma {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    posTemperedPowerMeasure C r 0 = gammaLevyMeasure C r⁻¹ := by
  rw [gammaLevyMeasure_def]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal (by
    by_cases hx : 0 < x
    · rw [posTemperedPowerDensity, ite_eq_left hx, gammaLevyDensity_of_pos hC (inv_pos.mpr hr) hx,
        add_zero, Real.rpow_one, div_inv_eq_mul, mul_comm x r]; ring
    · rw [posTemperedPowerDensity, ite_eq_right hx, gammaLevyDensity_of_nonpos (not_lt.mp hx)]))

/-- **Difference-of-Gammas decomposition of the Variance Gamma Lévy measure**. -/
theorem vgLevyMeasure_eq_gamma_add_neg {C G M : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M) :
    vgLevyMeasure C G M = gammaLevyMeasure C M⁻¹ + (gammaLevyMeasure C G⁻¹).map Neg.neg := by
  rw [vgLevyMeasure_def, cgmyLevyMeasure_eq_add hC hG hM (by norm_num),
    posTemperedPowerMeasure_zero_eq_gamma hC hM, posTemperedPowerMeasure_zero_eq_gamma hC hG]

private lemma integral_cexp_sub_one_gammaLevyMeasure {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (u : ℝ) :
    ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(gammaLevyMeasure C r⁻¹) =
      -(C : ℂ) * Complex.log (1 - Complex.I * u / r) := by
  rw [← posTemperedPowerMeasure_zero_eq_gamma hC hr,
    integral_cexp_sub_one_posTempered_eq_intervalIntegral hC hr zero_lt_one u]
  simp only [sub_zero, Real.Gamma_one, Complex.ofReal_one, mul_one, zero_sub, Complex.ofReal_neg,
    Complex.cpow_neg_one]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hne : ∀ v : ℝ, (r : ℂ) - Complex.I * v ≠ 0 := fun v ↦ ne_zero_of_re_pos (by simp [hr])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ ↦ -(C : ℂ) * Complex.log (1 - Complex.I * w / r))
    (f' := fun v : ℝ ↦ Complex.I * (C : ℂ) * ((r : ℂ) - Complex.I * v)⁻¹)
    (a := (0 : ℝ)) (b := u)
    (fun v _ ↦ by
      have hlin :
          HasDerivAt (fun w : ℝ ↦ (1 : ℂ) - Complex.I * (w : ℂ) / r) (-Complex.I / r) v := by
        simpa [neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
          Complex.I).div_const (r : ℂ)).const_sub (1 : ℂ)
      have hcomp := ((Complex.hasDerivAt_log
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [Complex.div_ofReal_re])))).scomp v
          hlin).const_mul (-(C : ℂ))
      simp only [Function.comp_def, smul_eq_mul] at hcomp; convert hcomp using 1
      rw [show (1 : ℂ) - Complex.I * v / r = ((r : ℂ) - Complex.I * v) / r by field_simp [hr_ne]]
      field_simp [hr_ne, hne v])
    ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)).intervalIntegrable _ _)
  rw [hftc]; simp

private lemma re_pos_log_add_log {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    Complex.log z₁ + Complex.log z₂ = Complex.log (z₁ * z₂) := by
  have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1))
  have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2))
  exact (Complex.log_mul (ne_zero_of_re_pos h1) (ne_zero_of_re_pos h2)
    (by constructor <;> linarith)).symm

private lemma pureJumpCharExp_vgLevyMeasure {C G M : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (u : ℝ) :
    pureJumpCharExp (vgLevyMeasure C G M) 0 u =
      -(C : ℂ) * Complex.log ((1 - Complex.I * u / M) * (1 + Complex.I * u / G)) := by
  rw [vgLevyMeasure_eq_gamma_add_neg hC hG hM, show (0 : ℝ) = 0 + 0 by ring,
    pureJumpCharExp_add (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_gammaLevyMeasure hC (inv_pos.mpr hM))).2
      (isFiniteVariationLevyMeasure_map_neg (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_gammaLevyMeasure hC (inv_pos.mpr hG))).2),
    show (0 : ℝ) = -0 by ring, pureJumpCharExp_map_neg, pureJumpCharExp_def, pureJumpCharExp_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, neg_zero]
  rw [integral_cexp_sub_one_gammaLevyMeasure hC hM u,
    integral_cexp_sub_one_gammaLevyMeasure hC hG (-u),
    show 1 - Complex.I * ((-u : ℝ) : ℂ) / G = 1 + Complex.I * (u : ℂ) / G by push_cast; ring,
    ← mul_add, re_pos_log_add_log (by simp [Complex.div_ofReal_re])
      (by simp [Complex.div_ofReal_re])]

/-- **Variance Gamma characteristic function in `(C, G, M)` parameterization**:
`pureJumpCharFun (vgLevyMeasure C G M) 0 t u = (G M / (G M + (M - G) i u + u²))^(C t)`. -/
theorem pureJumpCharFun_vgLevyMeasure {C G M : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (t u : ℝ) :
    pureJumpCharFun (vgLevyMeasure C G M) 0 t u =
      ((G : ℂ) * M / ((G : ℂ) * M + ((M : ℂ) - G) * Complex.I * u + (u : ℂ) ^ 2)) ^
        ((C * t : ℝ) : ℂ) := by
  rw [pureJumpCharFun_def, pureJumpCharExp_vgLevyMeasure hC hG hM u]
  set z : ℂ := (1 - Complex.I * u / M) * (1 + Complex.I * u / G)
  have hz_eq : z = ((G : ℂ) * M + ((M : ℂ) - G) * Complex.I * u + (u : ℂ) ^ 2) / ((G : ℂ) * M) := by
    have hG_ne : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
    have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    dsimp [z]; field_simp [hG_ne, hM_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hz_re : 0 < z.re := by
    rw [show z = ((G : ℂ) * M + ((M : ℂ) - G) * Complex.I * u + (u : ℂ) ^ 2) /
        ((G * M : ℝ) : ℂ) by push_cast; exact hz_eq, Complex.div_ofReal_re,
      show (((G : ℂ) * M + ((M : ℂ) - G) * Complex.I * u + (u : ℂ) ^ 2)).re = G * M + u ^ 2 by
        simp [sq]]
    exact div_pos (by positivity) (mul_pos hG hM)
  have harg : z.arg ≠ Real.pi := by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))).2, Real.pi_pos]
  rw [← show z⁻¹ = (G : ℂ) * M / ((G : ℂ) * M + ((M : ℂ) - G) * Complex.I * u + (u : ℂ) ^ 2) by
        rw [hz_eq, inv_div],
    Complex.cpow_def_of_ne_zero (inv_ne_zero (ne_zero_of_re_pos hz_re)), Complex.log_inv z harg]
  congr 1; push_cast; ring

/-- **Gamma-difference law identification for Variance Gamma**:
`pureJumpCharFun (vgLevyMeasure C G M) 0 t u` equals the characteristic function of
`gammaMeasure (C * t) M ∗ (gammaMeasure (C * t) G).map Neg.neg`. -/
theorem pureJumpCharFun_vgLevyMeasure_eq_charFun_gamma_conv {C G M t : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hM : 0 < M) (ht : 0 < t) (u : ℝ) :
    pureJumpCharFun (vgLevyMeasure C G M) 0 t u =
      charFun (gammaMeasure (C * t) M ∗ (gammaMeasure (C * t) G).map Neg.neg) u := by
  have hCt : 0 < C * t := mul_pos hC ht
  have : IsProbabilityMeasure (gammaMeasure (C * t) M) := isProbabilityMeasure_gammaMeasure hCt hM
  have : IsProbabilityMeasure (gammaMeasure (C * t) G) := isProbabilityMeasure_gammaMeasure hCt hG
  have : IsProbabilityMeasure ((gammaMeasure (C * t) G).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg_cf : charFun ((gammaMeasure (C * t) G).map Neg.neg) u =
      charFun (gammaMeasure (C * t) G) (-u) := by
    rw [charFun_apply_real, charFun_apply_real,
      integral_map measurable_neg.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))
  rw [charFun_conv, hneg_cf, TauCeti.Probability.charFun_gammaMeasure hCt hM u,
    TauCeti.Probability.charFun_gammaMeasure hCt hG (-u),
    pureJumpCharFun_def, pureJumpCharExp_vgLevyMeasure hC hG hM u]
  have hre1 : 0 < (1 - Complex.I * (u : ℂ) / M).re := by simp [Complex.div_ofReal_re]
  have hre2 : 0 < (1 + Complex.I * (u : ℂ) / G).re := by simp [Complex.div_ofReal_re]
  rw [show 1 - Complex.I * ((-u : ℝ) : ℂ) / G = 1 + Complex.I * (u : ℂ) / G by push_cast; ring,
    Complex.cpow_def_of_ne_zero (ne_zero_of_re_pos hre1),
    Complex.cpow_def_of_ne_zero (ne_zero_of_re_pos hre2),
    ← Complex.exp_add, ← re_pos_log_add_log hre1 hre2]; congr 1; push_cast; ring

/-- **Variance Gamma characteristic function in Madan–Carr–Chang `(σ, ν, θ)` parameterization**:
`pureJumpCharFun (vgLevyMeasure ν⁻¹ G M) 0 t u = (1 - i u θ ν + σ² ν u² / 2) ^ (-(t / ν))`. -/
theorem pureJumpCharFun_vgLevyMeasure_mcc {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ t u : ℝ) :
    pureJumpCharFun
        (vgLevyMeasure ν⁻¹
          (Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2) - θ * ν / 2)⁻¹
          (Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2) + θ * ν / 2)⁻¹)
        0 t u =
      (1 - Complex.I * u * θ * ν + (σ : ℂ) ^ 2 * ν * (u : ℂ) ^ 2 / 2) ^
        (-((t / ν : ℝ) : ℂ)) := by
  set s : ℝ := Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2)
  have hs_sq : s ^ 2 = θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2 := Real.sq_sqrt (by positivity)
  have hs_gt : |θ * ν / 2| < s := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hs_sq]
    linarith [show 0 < σ ^ 2 * ν / 2 by positivity,
      show (θ * ν / 2) ^ 2 = θ ^ 2 * ν ^ 2 / 4 by ring]
  rw [pureJumpCharFun_def, pureJumpCharExp_vgLevyMeasure (inv_pos.mpr hν)
    (inv_pos.mpr (by linarith [(abs_lt.mp hs_gt).2]))
    (inv_pos.mpr (by linarith [(abs_lt.mp hs_gt).1])) u]
  have hprod : (1 - Complex.I * (u : ℂ) / ((s + θ * ν / 2)⁻¹ : ℝ)) *
      (1 + Complex.I * (u : ℂ) / ((s - θ * ν / 2)⁻¹ : ℝ)) =
      1 - Complex.I * u * θ * ν + (σ : ℂ) ^ 2 * ν * (u : ℂ) ^ 2 / 2 := by
    have hsC : (s : ℂ) ^ 2 = (θ : ℂ) ^ 2 * ν ^ 2 / 4 + (σ : ℂ) ^ 2 * ν / 2 := by
      exact_mod_cast hs_sq
    push_cast; simp only [div_inv_eq_mul]
    linear_combination -Complex.I ^ 2 * (u : ℂ) ^ 2 * hsC -
      ((σ : ℂ) ^ 2 * ν * (u : ℂ) ^ 2 / 2) * Complex.I_sq
  have hne :
      (1 - Complex.I * (u : ℂ) * θ * ν + (σ : ℂ) ^ 2 * ν * (u : ℂ) ^ 2 / 2) ≠ 0 :=
    hprod ▸ mul_ne_zero (ne_zero_of_re_pos (by simp)) (ne_zero_of_re_pos (by simp))
  rw [hprod, Complex.cpow_def_of_ne_zero hne]; congr 1; push_cast; ring

end VarianceGamma

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Concrete witness separating finite variation from first-moment integrability (`α = 1 / 2`). -/
theorem witness_alphaStable_half :
    IsFiniteVariationLevyMeasure (alphaStableLevyMeasure (1 / 2) 1) ∧
      ¬ HasLevyTailMoment (alphaStableLevyMeasure (1 / 2) 1) 1 ∧
      ¬ Integrable id (alphaStableLevyMeasure (1 / 2) 1) :=
  let hfv := isFiniteVariationLevyMeasure_alphaStableLevyMeasure_of_lt_one (by norm_num)
    (by norm_num) one_pos
  let hnot := not_hasLevyTailMoment_one_alphaStableLevyMeasure (by norm_num) (by norm_num) one_pos
  ⟨hfv, hnot, fun hint ↦ hnot ((integrable_id_iff_hasLevyTailMoment_one hfv).mp hint)⟩

/-- Concrete witness of an infinite-variation two-sided stable Lévy measure (`α = 3 / 2`). -/
theorem witness_twoSidedStable_infiniteVariation :
    IsLevyMeasure (twoSidedStableLevyMeasure (3 / 2) 1 1) ∧
      ¬ IsFiniteVariationLevyMeasure (twoSidedStableLevyMeasure (3 / 2) 1 1) :=
  ⟨isLevyMeasure_twoSidedStableLevyMeasure (by norm_num) (by norm_num) zero_le_one zero_le_one,
    not_isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- Concrete witness for CGMY (`C = G = M = 1`, `Y = 1 / 2`). -/
theorem witness_cgmy_half :
    IsFiniteVariationLevyMeasure (cgmyLevyMeasure 1 1 1 (1 / 2)) ∧
      (∀ q : ℝ, 0 ≤ q → HasLevyTailMoment (cgmyLevyMeasure 1 1 1 (1 / 2)) q) ∧
      ∀ u : ℝ, pureJumpCharExp (cgmyLevyMeasure 1 1 1 (1 / 2)) 0 u =
        cgmyCharExp 1 1 1 (1 / 2) u :=
  ⟨isFiniteVariationLevyMeasure_cgmyLevyMeasure one_pos one_pos one_pos (by norm_num),
    fun q _ ↦ hasLevyTailMoment_cgmyLevyMeasure one_pos one_pos one_pos (by norm_num) q,
    fun u ↦ pureJumpCharExp_cgmyLevyMeasure one_pos one_pos one_pos (by norm_num) (by norm_num) u⟩

/-- Concrete witness for unit symmetric VG (`C = G = M = 1`, Laplace charFun `(1 + u²)⁻¹`). -/
theorem witness_vg_unit :
    IsFiniteVariationLevyMeasure (vgLevyMeasure 1 1 1) ∧
      (∀ q : ℝ, 0 ≤ q → HasLevyTailMoment (vgLevyMeasure 1 1 1) q) ∧
      ∀ u : ℝ, pureJumpCharFun (vgLevyMeasure 1 1 1) 0 1 u = (1 : ℂ) / (1 + (u : ℂ) ^ 2) :=
  ⟨isFiniteVariationLevyMeasure_vgLevyMeasure one_pos one_pos one_pos,
    fun q _ ↦ hasLevyTailMoment_vgLevyMeasure one_pos one_pos one_pos q,
    fun u ↦ by simpa using pureJumpCharFun_vgLevyMeasure one_pos one_pos one_pos 1 u⟩

end Witnesses

end ProbabilityTheory
