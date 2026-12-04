module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Complex Characteristic Functional and Exponential Moments of Poisson Random Measures

This module establishes the complex characteristic functional and positive-exponent exponential
moment identities for a `TauCeti.Probability.IsPoissonRandomMeasure` over a sigma-finite intensity
measure `Λ`.

## Main results

- `TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_lt_top`: almost-sure finiteness of the
  random-measure integral `∫⁻ x, f x ∂M ω'` whenever `∫⁻ x, f x ∂Λ < ∞`.
- `TauCeti.Probability.IsPoissonRandomMeasure.integral_cexp_neg_I_mul_lintegral`: complex
  characteristic functional
  `∫ ω', exp (-I * ω * (∫⁻ x, f x ∂M ω').toReal) ∂P =`
  `exp (-∫ x, (1 - exp (-I * ω * (f x).toReal)) ∂Λ)`.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_erealExp_lintegral`: unconditional
  extended-real exponential moment identity
  `∫⁻ ω', EReal.exp (∫⁻ x, f x ∂M ω').toEReal ∂P =`
  `EReal.exp (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Λ).toEReal`.
- `TauCeti.Probability.IsPoissonRandomMeasure.integrable_exp_lintegral` and
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_exp_lintegral`: integrability and real-valued
  positive-exponent exponential moment identity when `f < ∞` almost everywhere and
  `x ↦ exp (f x).toReal - 1` is `Λ`-integrable.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsPoissonRandomMeasure

private theorem bind_eq_intensity
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X}
    (hM : IsPoissonRandomMeasure P M Λ) :
    P.bind M = Λ := by
  let := hM.isProbabilityMeasure
  ext A hA
  rw [Measure.bind_apply hA hM.measurable.aemeasurable]
  by_cases hfin : Λ A < ∞
  · have hcomp := (hM.hasLaw hA hfin).lintegral_comp (f := fun y : ℝ≥0∞ ↦ y)
      measurable_id.aemeasurable
    have hmap : ∫⁻ y, y ∂((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) =
        ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (Λ A).toNNReal :=
      lintegral_map measurable_id Measurable.of_discrete
    rw [hcomp, hmap, lintegral_natCast_poissonMeasure, ENNReal.coe_toNNReal hfin.ne]
  · have hΛ : Λ A = ∞ := top_unique (not_lt.mp hfin)
    rw [hΛ, lintegral_congr_ae (hM.ae_eq_top hA hΛ)]
    simp

/-- If `∫⁻ x, f x ∂Λ < ∞` for a Poisson random measure `M` with intensity `Λ`, then
`∫⁻ x, f x ∂M ω' < ∞` almost surely. -/
theorem ae_lintegral_lt_top
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X}
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂Λ < ∞) :
    ∀ᵐ ω' ∂P, ∫⁻ x, f x ∂M ω' < ∞ := by
  have hmeas : Measurable (fun ω' ↦ ∫⁻ x, f x ∂M ω') :=
    (by fun_prop : Measurable fun ξ : Measure X ↦ ∫⁻ x, f x ∂ξ).comp hM.measurable
  have hbind := bind_eq_intensity hM
  have hlint : ∫⁻ ω', ∫⁻ x, f x ∂M ω' ∂P = ∫⁻ x, f x ∂Λ := by
    rw [← Measure.lintegral_bind hM.measurable.aemeasurable (hbind ▸ hf.aemeasurable), hbind]
  exact MeasureTheory.ae_lt_top hmeas (by rw [hlint]; exact hfin.ne)

private theorem norm_one_sub_cexp_neg_I_mul_le (ω t : ℝ) (ht : 0 ≤ t) :
    ‖1 - Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤ |ω| * t := by
  have hEq : -Complex.I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hEq]
  have hsq : ‖1 - Complex.exp ((-(ω * t) : ℝ) * Complex.I)‖ ^ 2 ≤ (|ω| * t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, sub_neg_eq_add,
      zero_add]
    have htrig :
        (1 - Real.cos (ω * t)) * (1 - Real.cos (ω * t)) + Real.sin (ω * t) * Real.sin (ω * t) =
          4 * (Real.sin (ω * t / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul (ω * t / 2)
      have hsc1 := Real.sin_sq_add_cos_sq (ω * t / 2)
      have hsc2 := Real.sin_sq_add_cos_sq (ω * t)
      have h2 : 2 * (ω * t / 2) = ω * t := by ring
      rw [h2] at h1
      nlinarith
    rw [htrig]
    have hsin2 : Real.sin (ω * t / 2) ^ 2 ≤ (ω * t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (ω * t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hrhs : (|ω| * t) ^ 2 = 4 * (ω * t / 2) ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  have hnn : 0 ≤ |ω| * t := mul_nonneg (abs_nonneg _) ht
  nlinarith [norm_nonneg (1 - Complex.exp ((-(ω * t) : ℝ) * Complex.I))]

private theorem integral_pow_poissonMeasure_complex (r : ℝ≥0) (z : ℂ) :
    ∫ n : ℕ, z ^ n ∂poissonMeasure r = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  have hseries :
      HasSum (fun n : ℕ ↦ ((r : ℂ) * z) ^ n / (n.factorial : ℂ))
        (Complex.exp ((r : ℂ) * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)
  have hmul := hseries.mul_left (Complex.exp (-(r : ℂ)))
  have hEq : Complex.exp (-(r : ℂ)) * Complex.exp ((r : ℂ) * z) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hEq] at hmul
  refine (hmul.congr_fun fun n ↦ ?_).tsum_eq
  rw [Complex.real_smul]
  push_cast
  rw [mul_pow]
  ring

private theorem integral_cexp_finitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q]
    {f : X → ℝ≥0∞} (hf : Measurable f) (hf_lt : ∀ᵐ x ∂Q, f x < ∞) (ω : ℝ) :
    ∫ ξ, Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂ξ).toReal : ℂ))
        ∂finitePoissonLaw r Q =
      Complex.exp
        (-∫ x, (1 - Complex.exp (-Complex.I * (ω : ℂ) * ((f x).toReal : ℂ)))
          ∂((r : ℝ≥0∞) • Q)) := by
  let g : Measure X → ℂ :=
    fun ξ ↦ Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂ξ).toReal : ℂ))
  have hg_meas : Measurable g :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (by fun_prop : Measurable fun ξ : Measure X ↦ ∫⁻ x, f x ∂ξ).ennreal_toReal))
  have hsum_meas :
      Measurable (fun p : ℕ × (ℕ → X) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hnorm_g (ξ : Measure X) : ‖g ξ‖ = 1 := by
    have hEq : -Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂ξ).toReal : ℂ) =
        ((-(ω * (∫⁻ x, f x ∂ξ).toReal) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    change ‖Complex.exp _‖ = 1; rw [hEq, Complex.norm_exp_ofReal_mul_I]
  change ∫ ξ, g ξ ∂finitePoissonLaw r Q = _
  rw [finitePoissonLaw_eq_map_prod_infinitePi,
    integral_map hsum_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hint_prod :
      Integrable (fun p : ℕ × (ℕ → X) ↦ g (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)))
        ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) :=
    Integrable.of_bound (hg_meas.comp hsum_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ (hnorm_g _).le)
  rw [integral_prod (fun p : ℕ × (ℕ → X) ↦ g (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)))
    hint_prod]
  let h : X → ℂ := fun y ↦ Complex.exp (-Complex.I * (ω : ℂ) * ((f y).toReal : ℂ))
  have hh_meas : Measurable h :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf.ennreal_toReal))
  have hinner (n : ℕ) :
      ∫ x, g (∑ i ∈ Finset.range n, Measure.dirac (x i))
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
        (∫ y, h y ∂Q) ^ n := by
    have hae : ∀ᵐ x : ℕ → X ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
        ∀ i ∈ Finset.range n, f (x i) < ∞ := by
      have hall : ∀ᵐ x : ℕ → X ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ i : ℕ, f (x i) < ∞ :=
        ae_all_iff.mpr fun i ↦
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).quasiMeasurePreserving.ae hf_lt
      exact hall.mono fun x hx i _ ↦ hx i
    have hcongr :
        ∫ x, g (∑ i ∈ Finset.range n, Measure.dirac (x i))
            ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
          ∫ x, ∏ i : Fin n, h (x i.1) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have hlint : ∫⁻ y, f y ∂(∑ i ∈ Finset.range n, Measure.dirac (x i)) =
          ∑ i ∈ Finset.range n, f (x i) := by
        clear hae hx
        induction n with
        | zero => simp
        | succ m ihm =>
          simp only [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
            lintegral_add_measure, lintegral_dirac' _ hf, ihm]
      change Complex.exp (-Complex.I * (ω : ℂ) *
        ((∫⁻ y, f y ∂(∑ i ∈ Finset.range n, Measure.dirac (x i))).toReal : ℂ)) = _
      rw [hlint, ENNReal.toReal_sum (fun i hi ↦ (hx i hi).ne)]
      push_cast
      rw [Finset.mul_sum, Complex.exp_sum, ← Fin.prod_univ_eq_prod_range (fun i ↦ h (x i))]
    rw [hcongr]
    have hind : ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : ℕ → X) ↦ h (x i.1))
        (Measure.infinitePi fun _ : ℕ ↦ Q) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (fun _ ↦ hh_meas)).precomp Fin.val_injective
    rw [hind.integral_fun_prod_eq_prod_integral
      (fun i ↦ (hh_meas.comp (measurable_pi_apply i.1)).aemeasurable.aestronglyMeasurable)]
    have hterm (i : Fin n) :
        ∫ x, h (x i.1) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = ∫ y, h y ∂Q := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i.1
      have hmap := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ Q)
        (measurable_pi_apply i.1).aemeasurable hh_meas.aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  rw [integral_pow_poissonMeasure_complex]
  congr 1
  have hh_int : Integrable h Q :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
      have hEq : -Complex.I * (ω : ℂ) * ((f y).toReal : ℂ) =
          ((-(ω * (f y).toReal) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      change ‖Complex.exp _‖ ≤ 1; rw [hEq, Complex.norm_exp_ofReal_mul_I])
  rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
    integral_sub (integrable_const (1 : ℂ)) hh_int, integral_const, probReal_univ, one_smul]
  ring

private theorem integral_cexp_of_isFiniteMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂Λ < ∞) (ω : ℝ) :
    ∫ ω', Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂M ω').toReal : ℂ)) ∂P =
      Complex.exp (-∫ x, (1 - Complex.exp (-Complex.I * (ω : ℂ) * ((f x).toReal : ℂ))) ∂Λ) := by
  have hfinP : IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      (fun _ hg ↦ Measure.laplaceFunctional_finitePoissonLawOf Λ hg)
  have hmap : P.map M = Λ.finitePoissonLawOf := by simpa using (hM.identDistrib hfinP).map_eq
  have hg_meas : Measurable (fun ξ : Measure X ↦
      Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂ξ).toReal : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (by fun_prop : Measurable fun ξ : Measure X ↦ ∫⁻ x, f x ∂ξ).ennreal_toReal))
  rw [← integral_map hM.measurable.aemeasurable hg_meas.aestronglyMeasurable, hmap]
  by_cases hΛ : Λ = 0
  · subst hΛ
    rw [Measure.finitePoissonLawOf_zero, integral_dirac' _ _ hg_meas.stronglyMeasurable]
    simp
  · have hpos : Λ univ ≠ 0 := fun h0 ↦ hΛ (Measure.measure_univ_eq_zero.mp h0)
    have hlt : Λ univ < ∞ := measure_lt_top Λ univ
    let r : ℝ≥0 := (Λ univ).toNNReal
    let Q : Measure X := (Λ univ)⁻¹ • Λ
    have : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hpos hlt.ne]⟩
    have hsmul : (r : ℝ≥0∞) • Q = Λ := by
      simp [r, Q, smul_smul, ENNReal.coe_toNNReal hlt.ne, ENNReal.mul_inv_cancel hpos hlt.ne]
    rw [Measure.finitePoissonLawOf_def]
    have hres := integral_cexp_finitePoissonLaw r Q hf
      (Measure.ae_smul_measure (MeasureTheory.ae_lt_top hf hfin.ne) _) ω
    rwa [hsmul] at hres

private theorem iSup_setLIntegral_spanningSets {X : Type*} [MeasurableSpace X]
    (Λ μ : Measure X) [SigmaFinite Λ] {g : X → ℝ≥0∞} (hg : Measurable g) :
    ⨆ n, ∫⁻ x in spanningSets Λ n, g x ∂μ = ∫⁻ x, g x ∂μ := by
  simp_rw [← lintegral_indicator (measurableSet_spanningSets Λ _)]
  rw [← lintegral_iSup (fun n ↦ hg.indicator (measurableSet_spanningSets Λ n))
    (fun _ _ hmn x ↦ indicator_le_indicator_of_subset (monotone_spanningSets Λ hmn)
      (fun _ ↦ zero_le) x)]
  congr 1; ext x
  obtain ⟨N, hN⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets Λ]; exact mem_univ x)
  exact le_antisymm (iSup_le fun n ↦ indicator_le_self (spanningSets Λ n) g x)
    (le_iSup_of_le N (by rw [indicator_of_mem hN]))

/-- Complex characteristic functional of a Poisson random measure for any sigma-finite intensity
`Λ` and measurable `f : X → ℝ≥0∞` with `∫⁻ x, f x ∂Λ < ∞`. -/
theorem integral_cexp_neg_I_mul_lintegral
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂Λ < ∞) (ω : ℝ) :
    ∫ ω', Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂M ω').toReal : ℂ)) ∂P =
      Complex.exp (-∫ x, (1 - Complex.exp (-Complex.I * (ω : ℂ) * ((f x).toReal : ℂ))) ∂Λ) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let B : ℕ → Set X := spanningSets Λ
  let φ : X → ℂ := fun x ↦ 1 - Complex.exp (-Complex.I * (ω : ℂ) * ((f x).toReal : ℂ))
  have hstep (n : ℕ) :
      ∫ ω', Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x in B n, f x ∂M ω').toReal : ℂ)) ∂P =
        Complex.exp (-∫ x in B n, φ x ∂Λ) := by
    have : IsFiniteMeasure (Λ.restrict (B n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top Λ n).ne
    exact integral_cexp_of_isFiniteMeasure (hM.restrict (measurableSet_spanningSets Λ n)) hf
      (lt_of_le_of_lt (setLIntegral_le_lintegral (B n) f) hfin) ω
  have hLHS :
      Tendsto
        (fun n : ℕ ↦
          ∫ ω', Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x in B n, f x ∂M ω').toReal : ℂ)) ∂P)
        atTop
        (𝓝 (∫ ω', Complex.exp (-Complex.I * (ω : ℂ) * ((∫⁻ x, f x ∂M ω').toReal : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) ?_
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      have h1 : Measurable (fun ξ : Measure X ↦ ∫⁻ x in B n, f x ∂ξ) := by
        have hind : Measurable ((B n).indicator f) := hf.indicator (measurableSet_spanningSets Λ n)
        have h2 : Measurable (fun ξ : Measure X ↦ ∫⁻ x, (B n).indicator f x ∂ξ) := by fun_prop
        convert h2 using 1
        ext ξ
        exact (lintegral_indicator (measurableSet_spanningSets Λ n) f).symm
      exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (h1.comp hM.measurable).ennreal_toReal))).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ω' ↦ ?_
      have hEq : -Complex.I * (ω : ℂ) * ((∫⁻ x in B n, f x ∂M ω').toReal : ℂ) =
          ((-(ω * (∫⁻ x in B n, f x ∂M ω').toReal) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hM.ae_lintegral_lt_top hf hfin] with ω' hlt
      have htend : Tendsto (fun n ↦ ∫⁻ x in B n, f x ∂M ω') atTop (𝓝 (∫⁻ x, f x ∂M ω')) := by
        rw [← iSup_setLIntegral_spanningSets Λ (M ω') hf]
        exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono_set (monotone_spanningSets Λ hmn)
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto.comp
        ((ENNReal.tendsto_toReal hlt.ne).comp htend)
  have hφ_int : Integrable φ Λ := by
    have hφ_meas : Measurable φ :=
      measurable_const.sub (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf.ennreal_toReal)))
    exact ((integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin.ne).const_mul |ω|).mono'
      hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦
        norm_one_sub_cexp_neg_I_mul_le ω (f x).toReal ENNReal.toReal_nonneg)
  have hRHS :
      Tendsto (fun n : ℕ ↦ Complex.exp (-∫ x in B n, φ x ∂Λ)) atTop
        (𝓝 (Complex.exp (-∫ x, φ x ∂Λ))) := by
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x in B n, φ x ∂Λ) atTop (𝓝 (∫ x, φ x ∂Λ)) := by
      have hind_eq (n : ℕ) : ∫ x in B n, φ x ∂Λ = ∫ x, (B n).indicator φ x ∂Λ :=
        (integral_indicator (measurableSet_spanningSets Λ n)).symm
      simp_rw [hind_eq]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖)
        (fun n ↦ hφ_int.aestronglyMeasurable.indicator (measurableSet_spanningSets Λ n))
        hφ_int.norm (fun _ ↦ Filter.Eventually.of_forall fun x ↦ norm_indicator_le_norm_self φ x) ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets Λ]; exact mem_univ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop N] with n hn
      exact (indicator_of_mem (monotone_spanningSets Λ hn hN) φ).symm
    exact (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hint_lim
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hstep n).symm)

private theorem erealExp_lintegral_sum_dirac {X : Type*} [MeasurableSpace X]
    {f : X → ℝ≥0∞} (hf : Measurable f) (n : ℕ) (x : ℕ → X) :
    EReal.exp (∫⁻ y, f y ∂(∑ i ∈ Finset.range n, Measure.dirac (x i))).toEReal =
      ∏ i ∈ Finset.range n, EReal.exp (f (x i)).toEReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
      lintegral_add_measure, lintegral_dirac' _ hf, EReal.coe_ennreal_add, EReal.exp_add,
      Finset.prod_insert Finset.notMem_range_self]
    exact congrArg (EReal.exp (f (x n)).toEReal * ·) ih

private theorem lintegral_erealExp_finitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, EReal.exp (∫⁻ x, f x ∂ξ).toEReal ∂finitePoissonLaw r Q =
      EReal.exp (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂((r : ℝ≥0∞) • Q)).toEReal := by
  have hm : Measurable (fun x : X ↦ EReal.exp (f x).toEReal) := by fun_prop
  have hM : Measurable (fun ξ : Measure X ↦ EReal.exp (∫⁻ x, f x ∂ξ).toEReal) := by fun_prop
  rw [lintegral_finitePoissonLaw r Q hM]
  simp_rw [erealExp_lintegral_sum_dirac hf]
  have hprod (n : ℕ) :
      ∫⁻ x, ∏ i ∈ Finset.range n, EReal.exp (f (x i)).toEReal
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
        (∫⁻ x, EReal.exp (f x).toEReal ∂Q) ^ n := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _
      (iIndepFun_infinitePi fun _ ↦ hm) (fun i ↦ hm.comp (measurable_pi_apply i))]
    simp only [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) _).lintegral_comp hm,
      Finset.prod_const, Finset.card_range]
  simp_rw [hprod]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [poissonMeasure_zero]
  · generalize haeq : (∫⁻ x, EReal.exp (f x).toEReal ∂Q) = a
    have hge1 : ∀ x : X, (1 : ℝ≥0∞) ≤ EReal.exp (f x).toEReal := fun x ↦ by
      simpa using EReal.exp_monotone (EReal.coe_ennreal_nonneg (f x))
    have ha1 : 1 ≤ a := by
      rw [← haeq]
      calc (1 : ℝ≥0∞) = ∫⁻ _ : X, (1 : ℝ≥0∞) ∂Q := by simp
        _ ≤ ∫⁻ x, EReal.exp (f x).toEReal ∂Q := lintegral_mono hge1
    have hsub_add : (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Q) + 1 = a := by
      calc (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Q) + 1
          = (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Q) + ∫⁻ _ : X, (1 : ℝ≥0∞) ∂Q := by simp
        _ = ∫⁻ x, ((EReal.exp (f x).toEReal - 1) + 1) ∂Q :=
            (lintegral_add_left (hm.sub measurable_const) _).symm
        _ = a := by
            rw [← haeq]; congr 1; ext x; exact tsub_add_cancel_of_le (hge1 x)
    by_cases hatop : a = ∞
    · have hsub_top : ∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Q = ∞ := by
        by_contra hne
        have hlt := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.one_lt_top⟩
        rw [hsub_add, hatop] at hlt
        exact lt_irrefl ∞ hlt
      have hRHS :
          EReal.exp (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂((r : ℝ≥0∞) • Q)).toEReal = ∞ := by
        rw [lintegral_smul_measure, smul_eq_mul, hsub_top,
          ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hr)]
        simp
      rw [hRHS]
      refine top_unique ?_
      have hpos1 : poissonMeasure r {1} ≠ 0 :=
        (poissonMeasure_singleton_ne_zero_iff r 1).mpr (Or.inl hr)
      calc
        ∞ = a ^ 1 * poissonMeasure r {1} := by rw [pow_one, hatop, ENNReal.top_mul hpos1]
        _ = ∫⁻ n in ({1} : Set ℕ), a ^ n ∂poissonMeasure r := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
              smul_eq_mul, mul_comm]
        _ ≤ ∫⁻ n, a ^ n ∂poissonMeasure r := setLIntegral_le_lintegral _ _
    · have hpow (n : ℕ) : a ^ n = ENNReal.ofReal (a.toReal ^ n) := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hatop]
      simp_rw [hpow]
      rw [lintegral_ofReal_poissonMeasure
        (fun n ↦ by positivity) r (hasSum_pow_poissonMeasure r a.toReal)]
      have hsub_eq : ∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Q = a - 1 := by
        rw [← hsub_add, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
      rw [lintegral_smul_measure, smul_eq_mul, hsub_eq]
      have hfin_sub : (r : ℝ≥0∞) * (a - 1) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sub_ne_top hatop)
      rw [← ENNReal.ofReal_toReal hfin_sub, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_sub_of_le ha1 hatop, ENNReal.toReal_one]
      congr 2; ring

private theorem lintegral_erealExp_of_isFiniteMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω', EReal.exp (∫⁻ x, f x ∂M ω').toEReal ∂P =
      EReal.exp (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Λ).toEReal := by
  have hfinP : IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      (fun _ hg ↦ Measure.laplaceFunctional_finitePoissonLawOf Λ hg)
  have hmap : P.map M = Λ.finitePoissonLawOf := by simpa using (hM.identDistrib hfinP).map_eq
  have hmeas : Measurable (fun ξ : Measure X ↦ EReal.exp (∫⁻ x, f x ∂ξ).toEReal) := by fun_prop
  rw [← lintegral_map hmeas hM.measurable, hmap]
  by_cases hΛ : Λ = 0
  · subst hΛ
    rw [Measure.finitePoissonLawOf_zero, lintegral_dirac' _ hmeas]
    simp
  · have hpos : Λ univ ≠ 0 := fun h0 ↦ hΛ (Measure.measure_univ_eq_zero.mp h0)
    have hlt : Λ univ < ∞ := measure_lt_top Λ univ
    let r : ℝ≥0 := (Λ univ).toNNReal
    let Q : Measure X := (Λ univ)⁻¹ • Λ
    have : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hpos hlt.ne]⟩
    have hsmul : (r : ℝ≥0∞) • Q = Λ := by
      simp [r, Q, smul_smul, ENNReal.coe_toNNReal hlt.ne, ENNReal.mul_inv_cancel hpos hlt.ne]
    rw [Measure.finitePoissonLawOf_def]
    have hres := lintegral_erealExp_finitePoissonLaw r Q hf
    rwa [hsmul] at hres

private theorem erealExp_toEReal_iSup {u : ℕ → ℝ≥0∞} (hu : Monotone u) :
    EReal.exp (⨆ n, u n).toEReal = ⨆ n, EReal.exp (u n).toEReal := by
  have hcont : Continuous (fun x : ℝ≥0∞ ↦ EReal.exp x.toEReal) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal
  have h1 : Tendsto (fun n ↦ EReal.exp (u n).toEReal) atTop (𝓝 (EReal.exp (⨆ n, u n).toEReal)) :=
    hcont.continuousAt.tendsto.comp (tendsto_atTop_iSup hu)
  have h2 : Tendsto (fun n ↦ EReal.exp (u n).toEReal) atTop (𝓝 (⨆ n, EReal.exp (u n).toEReal)) :=
    tendsto_atTop_iSup fun _ _ hmn ↦
      EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hu hmn))
  exact tendsto_nhds_unique h1 h2

/-- Unconditional extended-real positive-exponent exponential moment identity for any sigma-finite
Poisson random measure and measurable `f : X → ℝ≥0∞`. -/
theorem lintegral_erealExp_lintegral
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω', EReal.exp (∫⁻ x, f x ∂M ω').toEReal ∂P =
      EReal.exp (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Λ).toEReal := by
  let B : ℕ → Set X := spanningSets Λ
  have hstep (n : ℕ) :
      ∫⁻ ω', EReal.exp (∫⁻ x in B n, f x ∂M ω').toEReal ∂P =
        EReal.exp (∫⁻ x in B n, (EReal.exp (f x).toEReal - 1) ∂Λ).toEReal := by
    have : IsFiniteMeasure (Λ.restrict (B n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top Λ n).ne
    exact lintegral_erealExp_of_isFiniteMeasure (hM.restrict (measurableSet_spanningSets Λ n)) hf
  have hLHS :
      ⨆ n, ∫⁻ ω', EReal.exp (∫⁻ x in B n, f x ∂M ω').toEReal ∂P =
        ∫⁻ ω', EReal.exp (∫⁻ x, f x ∂M ω').toEReal ∂P := by
    rw [← lintegral_iSup]
    · congr 1; ext ω'
      rw [← iSup_setLIntegral_spanningSets Λ (M ω') hf]
      exact (erealExp_toEReal_iSup fun _ _ hmn ↦
        lintegral_mono_set (monotone_spanningSets Λ hmn)).symm
    · intro n
      have h1 : Measurable (fun ξ : Measure X ↦ ∫⁻ x in B n, f x ∂ξ) := by
        have hind : Measurable ((B n).indicator f) := hf.indicator (measurableSet_spanningSets Λ n)
        have h2 : Measurable (fun ξ : Measure X ↦ ∫⁻ x, (B n).indicator f x ∂ξ) := by fun_prop
        convert h2 using 1
        ext ξ
        exact (lintegral_indicator (measurableSet_spanningSets Λ n) f).symm
      exact EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp (h1.comp hM.measurable))
    · exact fun _ _ hmn ω' ↦ EReal.exp_monotone
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (lintegral_mono_set (monotone_spanningSets Λ hmn)))
  have hRHS :
      ⨆ n, EReal.exp (∫⁻ x in B n, (EReal.exp (f x).toEReal - 1) ∂Λ).toEReal =
        EReal.exp (∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Λ).toEReal := by
    have hg : Measurable (fun x : X ↦ EReal.exp (f x).toEReal - 1) := by fun_prop
    rw [← iSup_setLIntegral_spanningSets Λ Λ hg]
    exact (erealExp_toEReal_iSup fun _ _ hmn ↦
      lintegral_mono_set (monotone_spanningSets Λ hmn)).symm
  rw [← hLHS, ← hRHS]
  simp_rw [hstep]

private theorem erealExp_toEReal_eq_ofReal {y : ℝ≥0∞} (hy : y < ∞) :
    EReal.exp y.toEReal = ENNReal.ofReal (Real.exp y.toReal) := by
  have hy' : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy.ne).symm
  conv_lhs => rw [hy']
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe]

private theorem lintegral_erealExp_sub_one_eq_ofReal
    {X : Type*} [MeasurableSpace X] {Λ : Measure X} {f : X → ℝ≥0∞}
    (hf_lt : ∀ᵐ x ∂Λ, f x < ∞)
    (hint : Integrable (fun x ↦ Real.exp (f x).toReal - 1) Λ) :
    ∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Λ =
      ENNReal.ofReal (∫ x, (Real.exp (f x).toReal - 1) ∂Λ) := by
  have hnonneg : ∀ x : X, 0 ≤ Real.exp (f x).toReal - 1 := fun x ↦
    sub_nonneg.mpr (Real.one_le_exp ENNReal.toReal_nonneg)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf_lt] with x hx
  rw [erealExp_toEReal_eq_ofReal hx, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

private theorem lintegral_ofReal_exp_eq
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hf_lt : ∀ᵐ x ∂Λ, f x < ∞)
    (hint : Integrable (fun x ↦ Real.exp (f x).toReal - 1) Λ) :
    ∫⁻ ω', ENNReal.ofReal (Real.exp (∫⁻ x, f x ∂M ω').toReal) ∂P =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (f x).toReal - 1) ∂Λ)) := by
  have hfin_exp : ∫⁻ x, (EReal.exp (f x).toEReal - 1) ∂Λ < ∞ := by
    rw [lintegral_erealExp_sub_one_eq_ofReal hf_lt hint]; exact ENNReal.ofReal_lt_top
  have hf_fin : ∫⁻ x, f x ∂Λ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin_exp
    filter_upwards [hf_lt] with x hx
    rw [erealExp_toEReal_eq_ofReal hx, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one]
    calc
      f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal hx.ne).symm
      _ ≤ ENNReal.ofReal (Real.exp (f x).toReal - 1) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (f x).toReal])
  have hcongr :
      ∫⁻ ω', ENNReal.ofReal (Real.exp (∫⁻ x, f x ∂M ω').toReal) ∂P =
        ∫⁻ ω', EReal.exp (∫⁻ x, f x ∂M ω').toEReal ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hM.ae_lintegral_lt_top hf hf_fin] with ω' hlt
    exact (erealExp_toEReal_eq_ofReal hlt).symm
  have hint_nn : 0 ≤ ∫ x, (Real.exp (f x).toReal - 1) ∂Λ :=
    integral_nonneg fun x ↦ sub_nonneg.mpr (Real.one_le_exp ENNReal.toReal_nonneg)
  rw [hcongr, hM.lintegral_erealExp_lintegral hf,
    lintegral_erealExp_sub_one_eq_ofReal hf_lt hint, EReal.coe_ennreal_ofReal,
    max_eq_left hint_nn, EReal.exp_coe]

/-- Integrability of `ω' ↦ exp (∫⁻ x, f x ∂M ω').toReal` for a Poisson random measure when
`f < ∞` almost everywhere and `x ↦ exp (f x).toReal - 1` is `Λ`-integrable. -/
theorem integrable_exp_lintegral
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hf_lt : ∀ᵐ x ∂Λ, f x < ∞)
    (hint : Integrable (fun x ↦ Real.exp (f x).toReal - 1) Λ) :
    Integrable (fun ω' ↦ Real.exp (∫⁻ x, f x ∂M ω').toReal) P := by
  have hmeas : Measurable (fun ω' ↦ Real.exp (∫⁻ x, f x ∂M ω').toReal) := by
    have h1 : Measurable (fun ξ : Measure X ↦ ∫⁻ x, f x ∂ξ) := by fun_prop
    exact Real.continuous_exp.measurable.comp (h1.comp hM.measurable).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    lintegral_ofReal_exp_eq hM hf hf_lt hint]
  exact ENNReal.ofReal_lt_top

/-- Real-valued positive-exponent exponential moment identity for a sigma-finite Poisson random
measure. -/
theorem integral_exp_lintegral
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hM : IsPoissonRandomMeasure P M Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hf_lt : ∀ᵐ x ∂Λ, f x < ∞)
    (hint : Integrable (fun x ↦ Real.exp (f x).toReal - 1) Λ) :
    ∫ ω', Real.exp (∫⁻ x, f x ∂M ω').toReal ∂P =
      Real.exp (∫ x, (Real.exp (f x).toReal - 1) ∂Λ) := by
  have hmeas : Measurable (fun ω' ↦ Real.exp (∫⁻ x, f x ∂M ω').toReal) := by
    have h1 : Measurable (fun ξ : Measure X ↦ ∫⁻ x, f x ∂ξ) := by fun_prop
    exact Real.continuous_exp.measurable.comp (h1.comp hM.measurable).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hmeas.aestronglyMeasurable,
    lintegral_ofReal_exp_eq hM hf hf_lt hint,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

end TauCeti.Probability.IsPoissonRandomMeasure
