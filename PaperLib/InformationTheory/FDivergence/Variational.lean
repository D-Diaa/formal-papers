module

public import PaperLib.InformationTheory.Divergence.FenchelWeakDuality
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import PaperLib.InformationTheory.Renyi.Divergence
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Variational Duality, Event Bounds, and Nested Hölder Inequalities for $f$-Divergences

Auxiliary properties of `InformationTheory.fDivScalarConj` (from
`PaperLib.InformationTheory.Divergence.FenchelWeakDuality`), weak variational duality,
generalized inverses with variational formulas, event-probability bounds, and nested-norm Hölder /
Rényi inequalities.

## Main declarations

* `InformationTheory.monotone_fDivScalarConj`,
  `InformationTheory.fDivScalarConj_zero_of_monotoneOn`,
  `InformationTheory.fDivScalarConj_indicator_eq`,
  `InformationTheory.integral_toReal_fDivScalarConj_indicator`: monotonicity, zero evaluation, and
  indicator-integration lemmas for `InformationTheory.fDivScalarConj`.
* `InformationTheory.integral_sub_fenchel_le_fDiv`,
  `InformationTheory.integral_le_fDiv_add_integral_fDivScalarConj`,
  `InformationTheory.integral_sub_fenchel_le_fDiv_of_bdd`,
  `InformationTheory.fMutualInfo_variational_ge`.
* `InformationTheory.genLeftInv`, `InformationTheory.genDecrInv`, `InformationTheory.le_of_phi_le`,
  `InformationTheory.iInf_add_fDivScalarConj_div_eq`,
  `InformationTheory.iSup_add_fDivScalarConj_div_neg_eq`,
  `InformationTheory.measure_le_of_fDiv_incr`,
  `InformationTheory.measure_le_of_fDiv_incr_strictMono`,
  `InformationTheory.measure_le_genLeftInv_of_fDiv_incr`,
  `InformationTheory.measure_compl_ge_of_fDiv_decr`,
  `InformationTheory.measure_compl_ge_of_fDiv_decr_strictAnti`,
  `InformationTheory.measure_compl_ge_genDecrInv_of_fDiv_decr`.
* `InformationTheory.compProd_lintegral_le_nested_norm`,
  `InformationTheory.measure_le_prod_rpow_mul_ereal_exp_renyiDiv`,
  `InformationTheory.measure_le_prod_rpow_mul_exp_renyiDiv`.
* `InformationTheory.exists_bool_variational_duality_witness`,
  `InformationTheory.exists_bool_event_bound_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Auxiliary lemmas for `fDivScalarConj` -/

section FDivScalarConjAux

/-- For every `φ : ℝ → ℝ`, `fDivScalarConj φ` is monotone non-decreasing on `ℝ`. -/
@[simp, gcongr]
theorem monotone_fDivScalarConj (φ : ℝ → ℝ) : Monotone (fDivScalarConj φ) :=
  fun _ _ hs ↦ fDivScalarConj_le_iff.mpr fun t ht ↦
    (EReal.coe_le_coe_iff.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hs ht) (φ t))).trans
      (sub_le_fDivScalarConj_of_nonneg φ _ ht)

/-- When `φ` is non-decreasing on `[0, ∞)`, `fDivScalarConj φ 0` equals `-φ 0`. -/
theorem fDivScalarConj_zero_of_monotoneOn {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ici 0)) :
    fDivScalarConj φ 0 = ((-φ 0 : ℝ) : EReal) :=
  le_antisymm (fDivScalarConj_le_iff.mpr fun t ht ↦ by
    rw [mul_zero, zero_sub, EReal.coe_le_coe_iff, neg_le_neg_iff]; exact hmono le_rfl ht ht)
    (by simpa using sub_le_fDivScalarConj_of_nonneg φ 0 le_rfl)

/-- Evaluation of `fDivScalarConj φ` along an indicator function `E.indicator (fun _ ↦ l)`. -/
@[simp]
theorem fDivScalarConj_indicator_eq {α : Type*} (φ : ℝ → ℝ) (E : Set α) (l : ℝ) (x : α) :
    fDivScalarConj φ (E.indicator (fun _ ↦ l) x) = @ite EReal (x ∈ E)
      (Classical.propDecidable _) (fDivScalarConj φ l) (fDivScalarConj φ 0) := by
  by_cases hx : x ∈ E <;> simp [hx]

/-- Integral of `(fDivScalarConj φ (E.indicator (fun _ ↦ l) x)).toReal` under `μ`. -/
theorem integral_toReal_fDivScalarConj_indicator {α : Type*} [MeasurableSpace α]
    (φ : ℝ → ℝ) (μ : Measure α) [IsProbabilityMeasure μ] {E : Set α}
    (hE : MeasurableSet E) (l : ℝ) :
    ∫ x, (fDivScalarConj φ (E.indicator (fun _ ↦ l) x)).toReal ∂μ =
      μ.real E * (fDivScalarConj φ l).toReal +
        (1 - μ.real E) * (fDivScalarConj φ 0).toReal := by
  have hpt : (fun x ↦ (fDivScalarConj φ (E.indicator (fun _ ↦ l) x)).toReal) = fun x ↦
      E.indicator (fun _ ↦ (fDivScalarConj φ l).toReal) x +
        Eᶜ.indicator (fun _ ↦ (fDivScalarConj φ 0).toReal) x := by
    ext x; by_cases hx : x ∈ E <;> simp [hx]
  rw [hpt, integral_add ((integrable_const _).indicator hE)
      ((integrable_const _).indicator hE.compl), integral_indicator_const _ hE,
    integral_indicator_const _ hE.compl, smul_eq_mul, smul_eq_mul,
    measureReal_compl hE, probReal_univ]

end FDivScalarConjAux

/-! ### Weak variational duality for `fDiv` -/

section VariationalDuality

private lemma ac_of_fDiv_ne_top {α : Type*} [MeasurableSpace α] {φ : ℝ → ℝ}
    {ν μ : Measure α} (hfin : fDiv φ ν μ ≠ ⊤) : ν ≪ μ := by_contra fun h ↦ hfin (fDiv_of_not_ac φ h)

private lemma subgrad_sub_fDivShifted_zero_le_fDivScalarConj {φ : ℝ → ℝ}
    {a : ℝ} (h0 : fDivShifted φ a 0 ≠ ⊤) {s : ℝ} (hs : fDivScalarConj φ s ≠ ⊤) :
    a - (fDivShifted φ a 0).toReal ≤ (fDivScalarConj φ s).toReal := by
  have hlim : Tendsto (fun u : ℝ ↦ u * s - a * (u - 1)) (𝓝[>] 0) (𝓝 a) := by
    simpa using ((by fun_prop : Continuous fun u : ℝ ↦ u * s - a * (u - 1)).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine sub_le_iff_le_add.mpr (le_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
  have h1 : φ u - a * (u - 1) ≤ (fDivShifted φ a 0).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h0).mp (fDivShifted_of_nonpos φ a le_rfl ▸
      le_iSup (fun v : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (φ v.1 - a * (v.1 - 1))) ⟨u, hu⟩)
  linarith [mul_sub_le_toReal_fDivScalarConj hu.1.le hs]

private lemma pointwise_variational_bound {φ : ℝ → ℝ}
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ φ t) {s r : ℝ} (hr : 0 ≤ r)
    (hs : fDivScalarConj φ s ≠ ⊤) (hsh : fDivShifted φ a r ≠ ⊤) :
    r * s - (fDivScalarConj φ s).toReal ≤ (fDivShifted φ a r).toReal + a * (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · linarith [subgrad_sub_fDivShifted_zero_le_fDivScalarConj hsh hs]
  · rw [fDivShifted_of_pos φ a hr_pos, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha r hr_pos))]
    linarith [mul_sub_le_toReal_fDivScalarConj hr hs]

/-- **Weak variational duality for $f$-divergences**: for convex `φ` on `(0, ∞)` with `φ 1 = 0`,
`fDiv φ ν μ ≠ ⊤`, `ν`-integrable `f`, and `μ`-a.e. finite `μ`-integrable `φ₊*(f)`,
`∫ x, f x ∂ν - ∫ x, (fDivScalarConj φ (f x)).toReal ∂μ ≤ (fDiv φ ν μ).toReal`. -/
theorem integral_sub_fenchel_le_fDiv {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : fDiv φ ν μ ≠ ⊤) {f : α → ℝ} (hf_int : Integrable f ν)
    (hconj_top : ∀ᵐ x ∂μ, fDivScalarConj φ (f x) ≠ ⊤)
    (hconj_int : Integrable (fun x ↦ (fDivScalarConj φ (f x)).toReal) μ) :
    ∫ x, f x ∂ν - ∫ x, (fDivScalarConj φ (f x)).toReal ∂μ ≤ (fDiv φ ν μ).toReal := by
  have hνμ : ν ≪ μ := ac_of_fDiv_ne_top hfin
  set a := fDivSubgrad φ; have hfDiv_eq := fDiv_of_ac φ hνμ
  have hmeas_int : Measurable (fun x ↦ fDivIntegrand φ (ν.rnDeriv μ x).toReal) :=
    (measurable_fDivIntegrand hcvx).comp (ν.measurable_rnDeriv μ).ennreal_toReal
  have hae_lt_top := ae_lt_top hmeas_int (hfDiv_eq ▸ hfin)
  have hdiv_int := integrable_toReal_of_lintegral_ne_top hmeas_int.aemeasurable (hfDiv_eq ▸ hfin)
  have hrn_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hmul_int := (integrable_toReal_rnDeriv_mul_iff hνμ).mpr hf_int
  have hlin_int : Integrable (fun x ↦ a * ((ν.rnDeriv μ x).toReal - 1)) μ :=
    (hrn_int.sub (integrable_const 1)).const_mul a
  have hint_mono :
      ∫ x, (ν.rnDeriv μ x).toReal * f x - (fDivScalarConj φ (f x)).toReal ∂μ ≤
        ∫ x, (fDivIntegrand φ (ν.rnDeriv μ x).toReal).toReal +
          a * ((ν.rnDeriv μ x).toReal - 1) ∂μ :=
    integral_mono_ae (hmul_int.sub hconj_int) (hdiv_int.add hlin_int) (by
      filter_upwards [hconj_top, hae_lt_top] with x hx_top hx_lt
      simpa [fDivIntegrand_def, a] using pointwise_variational_bound
        (fun t ht ↦ fDivSubgrad_spec hcvx hφ1 ht) ENNReal.toReal_nonneg hx_top
        (by simpa [fDivIntegrand_def, a] using hx_lt.ne))
  rw [integral_sub hmul_int hconj_int, integral_toReal_rnDeriv_mul hνμ,
    integral_add hdiv_int hlin_int, integral_toReal hmeas_int.aemeasurable hae_lt_top, ← hfDiv_eq,
    integral_const_mul, integral_sub hrn_int (integrable_const 1),
    Measure.integral_toReal_rnDeriv hνμ] at hint_mono
  simpa using hint_mono

/-- Additive form of weak variational duality for `fDiv`. -/
theorem integral_le_fDiv_add_integral_fDivScalarConj {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : fDiv φ ν μ ≠ ⊤) {f : α → ℝ} (hf_int : Integrable f ν)
    (hconj_top : ∀ᵐ x ∂μ, fDivScalarConj φ (f x) ≠ ⊤)
    (hconj_int : Integrable (fun x ↦ (fDivScalarConj φ (f x)).toReal) μ) :
    ∫ x, f x ∂ν ≤ (fDiv φ ν μ).toReal + ∫ x, (fDivScalarConj φ (f x)).toReal ∂μ := by
  linarith [integral_sub_fenchel_le_fDiv hcvx hφ1 hfin hf_int hconj_top hconj_int]

/-- Weak variational duality for bounded measurable `f` with `|f| ≤ C` and
`fDivScalarConj φ C ≠ ⊤`. -/
theorem integral_sub_fenchel_le_fDiv_of_bdd {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : fDiv φ ν μ ≠ ⊤) {f : α → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) (hC : fDivScalarConj φ C ≠ ⊤) :
    ∫ x, f x ∂ν - ∫ x, (fDivScalarConj φ (f x)).toReal ∂μ ≤ (fDiv φ ν μ).toReal := by
  have htop : ∀ x, fDivScalarConj φ (f x) ≠ ⊤ := fun x hxt ↦
    hC (top_unique (hxt ▸ monotone_fDivScalarConj φ (abs_le.mp (hbdd x)).2))
  set M : ℝ := max |(fDivScalarConj φ (-C)).toReal| |(fDivScalarConj φ C).toReal|
  refine integral_sub_fenchel_le_fDiv hcvx hφ1 hfin
    (Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all ν fun x ↦ by simpa using hbdd x))
    (ae_of_all μ htop) (Integrable.of_bound
      ((monotone_fDivScalarConj φ).measurable.comp hf_meas).ereal_toReal.aestronglyMeasurable
      M (ae_of_all μ fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))).trans (EReal.toReal_le_toReal
      (monotone_fDivScalarConj φ (abs_le.mp (hbdd x)).1) (fDivScalarConj_ne_bot φ _)
      (htop x)),
    (EReal.toReal_le_toReal (monotone_fDivScalarConj φ (abs_le.mp (hbdd x)).2)
      (fDivScalarConj_ne_bot φ _) hC).trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Specialization of weak variational duality to Csiszár $f$-mutual information `fMutualInfo`. -/
theorem fMutualInfo_variational_ge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hfin : fMutualInfo φ ρ ≠ ⊤) {f : α × β → ℝ} (hf_int : Integrable f ρ)
    (hconj_top : ∀ᵐ p ∂(ρ.fst.prod ρ.snd), fDivScalarConj φ (f p) ≠ ⊤)
    (hconj_int : Integrable (fun p ↦ (fDivScalarConj φ (f p)).toReal) (ρ.fst.prod ρ.snd)) :
    ∫ p, f p ∂ρ - ∫ p, (fDivScalarConj φ (f p)).toReal ∂(ρ.fst.prod ρ.snd) ≤
      (fMutualInfo φ ρ).toReal := by
  rw [fMutualInfo_def] at hfin ⊢
  exact integral_sub_fenchel_le_fDiv hcvx hφ1 hfin hf_int hconj_top hconj_int

end VariationalDuality

/-! ### Generalized inverses, variational minimization, and event-probability bounds -/

section GeneralizedInverseAndEventBounds

/-- Generalized left inverse `inf {t ≥ 0 | φ t > y}` in `ℝ≥0∞`. -/
noncomputable def genLeftInv (φ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  sInf ((ENNReal.ofReal ·) '' {t : ℝ | 0 ≤ t ∧ y < φ t})

/-- Definitional unfolding of `genLeftInv`. -/
theorem genLeftInv_def (φ : ℝ → ℝ) (y : ℝ) :
    genLeftInv φ y = sInf ((ENNReal.ofReal ·) '' {t : ℝ | 0 ≤ t ∧ y < φ t}) := by rfl

/-- Generalized inverse `inf {t ≥ 0 | φ t ≤ y}` in `ℝ≥0∞` for non-increasing `φ`. -/
noncomputable def genDecrInv (φ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  sInf ((ENNReal.ofReal ·) '' {t : ℝ | 0 ≤ t ∧ φ t ≤ y})

/-- Definitional unfolding of `genDecrInv`. -/
theorem genDecrInv_def (φ : ℝ → ℝ) (y : ℝ) :
    genDecrInv φ y = sInf ((ENNReal.ofReal ·) '' {t : ℝ | 0 ≤ t ∧ φ t ≤ y}) := by rfl

/-- `genLeftInv φ y` is finite iff `{t ≥ 0 | y < φ t}` is nonempty. -/
theorem genLeftInv_ne_top_iff {φ : ℝ → ℝ} {y : ℝ} :
    genLeftInv φ y ≠ ⊤ ↔ ∃ t : ℝ, 0 ≤ t ∧ y < φ t := by
  rw [genLeftInv_def, ne_eq, sInf_eq_top]; push Not
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, _⟩ ↦ ⟨t, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨ENNReal.ofReal t, ⟨t, ht, rfl⟩, ENNReal.ofReal_ne_top⟩⟩

/-- For non-decreasing `φ` on `[0, ∞)`, `0 ≤ s` and `φ s ≤ y` imply
`ENNReal.ofReal s ≤ genLeftInv φ y`. -/
theorem ofReal_le_genLeftInv_of_le {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ici 0))
    {s y : ℝ} (hs : 0 ≤ s) (hφ : φ s ≤ y) : ENNReal.ofReal s ≤ genLeftInv φ y := by
  rw [genLeftInv_def]; refine le_sInf ?_; rintro _ ⟨t, ⟨ht0, hty⟩, rfl⟩
  exact ENNReal.ofReal_le_ofReal (by_contra fun hlt ↦
    (not_lt.mpr ((hmono ht0 hs (le_of_not_ge hlt)).trans hφ)) hty)

/-- Real-valued bound for `genLeftInv`: for non-decreasing `φ` on `[0, ∞)`, `0 ≤ s`,
`φ s ≤ y`, and `genLeftInv φ y ≠ ⊤`, we have `s ≤ (genLeftInv φ y).toReal`. -/
theorem le_of_phi_le {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ici 0))
    {s y : ℝ} (hs : 0 ≤ s) (hφ : φ s ≤ y) (hne : genLeftInv φ y ≠ ⊤) :
    s ≤ (genLeftInv φ y).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hne).mp (ofReal_le_genLeftInv_of_le hmono hs hφ)

/-- For any `φ : ℝ → ℝ`, `0 ≤ s` and `φ s ≤ y` imply `genDecrInv φ y ≤ ENNReal.ofReal s`. -/
theorem genDecrInv_le_ofReal_of_le {φ : ℝ → ℝ} {s y : ℝ} (hs : 0 ≤ s) (hφ : φ s ≤ y) :
    genDecrInv φ y ≤ ENNReal.ofReal s := by
  rw [genDecrInv_def]; exact sInf_le ⟨s, ⟨hs, hφ⟩, rfl⟩

/-- When `0 ≤ s` and `φ s ≤ y`, `genDecrInv φ y` is finite and `(genDecrInv φ y).toReal ≤ s`. -/
theorem toReal_genDecrInv_le_of_phi_le {φ : ℝ → ℝ} {s y : ℝ} (hs : 0 ≤ s) (hφ : φ s ≤ y) :
    (genDecrInv φ y).toReal ≤ s :=
  ENNReal.toReal_le_of_le_ofReal hs (genDecrInv_le_ofReal_of_le hs hφ)

private lemma convexOn_Ici_subgrad_at_pos {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∀ t ≥ 0, φ t₁ + derivWithin φ (Set.Ioi t₁) t₁ * (t - t₁) ≤ φ t := by
  have ht₁_int : t₁ ∈ interior (Set.Ici (0 : ℝ)) := by simpa [interior_Ici] using ht₁
  intro t ht0; rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · have hle := (hcvx.slope_le_leftDeriv_of_mem_interior ht0 ht₁_int hlt).trans
      (hcvx.leftDeriv_le_rightDeriv_of_mem_interior ht₁_int)
    rw [slope_def_field] at hle; linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hle]
  · simp
  · have hsl := hcvx.rightDeriv_le_slope_of_mem_interior ht₁_int ht0 hgt
    rw [slope_def_field] at hsl; linarith [(le_div_iff₀ (sub_pos.mpr hgt)).mp hsl]

private lemma fDivScalarConj_le_at_subgrad {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    {t : ℝ} (ht : 0 < t) :
    fDivScalarConj φ (derivWithin φ (Set.Ioi t) t) ≤
      ((t * derivWithin φ (Set.Ioi t) t - φ t : ℝ) : EReal) :=
  fDivScalarConj_le_iff.mpr fun u hu0 ↦
    EReal.coe_le_coe_iff.mpr (by linarith [convexOn_Ici_subgrad_at_pos hcvx ht u hu0])

private lemma add_conj_mul_inv_le_coe {φ : ℝ → ℝ} {c l a t : ℝ} (hl : 0 < l)
    (hconj : fDivScalarConj φ l ≤ (a : EReal)) (hle : (c + a) * l⁻¹ ≤ t) :
    ((c : EReal) + fDivScalarConj φ l) * ((l⁻¹ : ℝ) : EReal) ≤ (t : EReal) :=
  (mul_le_mul_of_nonneg_right (EReal.coe_add c a ▸ add_le_add le_rfl hconj)
    (EReal.coe_nonneg.mpr (inv_pos.mpr hl).le)).trans
    (EReal.coe_mul _ _ ▸ EReal.coe_le_coe_iff.mpr hle)

private lemma coe_le_add_conj_mul_inv {φ : ℝ → ℝ} {b c l a : ℝ} (hl : l < 0)
    (hconj : fDivScalarConj φ l ≤ (a : EReal)) (hle : b ≤ (c + a) * l⁻¹) :
    (b : EReal) ≤ ((c : EReal) + fDivScalarConj φ l) * ((l⁻¹ : ℝ) : EReal) :=
  (EReal.coe_le_coe_iff.mpr hle).trans (EReal.coe_mul _ _ ▸ EReal.mul_le_mul_of_nonpos_right
    (EReal.coe_add c a ▸ add_le_add le_rfl hconj) (EReal.coe_nonpos.mpr (inv_lt_zero.mpr hl).le))

private lemma ereal_le_coe_of_forall_pos_add {X : EReal} {t : ℝ}
    (h : ∀ ε > 0, X ≤ ((t + ε : ℝ) : EReal)) : X ≤ (t : EReal) := by
  cases X using EReal.rec with
  | bot => exact bot_le
  | top => exact False.elim ((EReal.coe_lt_top (t + 1)).not_ge (h 1 one_pos))
  | coe _ =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))

/-- **Variational minimization** for convex monotone `φ` on `[0, ∞)` and `φ 0 ≤ c`:
`genLeftInv φ c = inf_{λ > 0} (c + fDivScalarConj φ λ) / λ` in `EReal`. -/
theorem iInf_add_fDivScalarConj_div_eq {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hmono : MonotoneOn φ (Set.Ici 0))
    {c : ℝ} (hc : φ 0 ≤ c) :
    ((genLeftInv φ c : ℝ≥0∞) : EReal) =
      ⨅ l : Set.Ioi (0 : ℝ), ((c : EReal) + fDivScalarConj φ l.1) * ((l.1⁻¹ : ℝ) : EReal) := by
  let G (l : Set.Ioi (0 : ℝ)) : EReal :=
    ((c : EReal) + fDivScalarConj φ l.1) * ((l.1⁻¹ : ℝ) : EReal)
  change _ = ⨅ l, G l
  by_cases hne : genLeftInv φ c = ⊤
  · rw [hne, EReal.coe_ennreal_top]
    have hforall : ∀ t ≥ 0, φ t ≤ c := fun t ht ↦
      by_contra fun hgt ↦ (genLeftInv_ne_top_iff.mpr ⟨t, ht, not_le.mp hgt⟩) hne
    refine (iInf_eq_top.mpr fun l ↦ ?_).symm
    have hconj_top : fDivScalarConj φ l.1 = ⊤ :=
      (EReal.eq_top_iff_forall_lt _).mpr fun b ↦ by
        set t : ℝ := max 0 ((b + c + 1) / l.1)
        have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 ((b + c + 1) / l.1)) l.2.le
        rw [mul_div_cancel₀ _ l.2.ne', mul_comm] at h2
        exact (EReal.coe_lt_coe_iff.mpr (by linarith [hforall t (le_max_left _ _)])).trans_le
          (sub_le_fDivScalarConj_of_nonneg φ l.1 (le_max_left _ _))
    dsimp only [G]; rw [hconj_top, EReal.coe_add_top,
      EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr l.2))]
  · set t₀ : ℝ := (genLeftInv φ c).toReal; have ht₀_nn : 0 ≤ t₀ := ENNReal.toReal_nonneg
    rw [← EReal.coe_ennreal_toReal hne]
    have hphi_t₀ : φ t₀ ≤ c := by
      rcases eq_or_lt_of_le ht₀_nn with h0 | hpos
      · simpa [← h0] using hc
      · have hcont : ContinuousAt φ t₀ := (interior_Ici (a := (0 : ℝ)) ▸
          hcvx.continuousOn_interior).continuousAt (Ioi_mem_nhds hpos)
        let u : ℕ → ℝ := fun n ↦ t₀ - t₀ / ((n : ℝ) + 2)
        have hu : Tendsto u atTop (𝓝 t₀) := by
          simpa [u] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
        refine le_of_tendsto (hcont.tendsto.comp hu) (Eventually.of_forall fun n ↦
          by_contra fun hgt ↦ ?_)
        have hlt_t : 0 ≤ u n := sub_nonneg.mpr
          (div_le_self hpos.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 2))
        have hle_t : genLeftInv φ c ≤ ENNReal.ofReal (u n) :=
          genLeftInv_def φ c ▸ sInf_le ⟨u n, ⟨hlt_t, not_le.mp hgt⟩, rfl⟩
        linarith [ENNReal.toReal_le_of_le_ofReal hlt_t hle_t,
          div_pos hpos (by positivity : (0 : ℝ) < n + 2)]
    refine le_antisymm (le_iInf fun l ↦ ?_) (ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_)
    · by_cases hltop : fDivScalarConj φ l.1 = ⊤
      · dsimp only [G]; rw [hltop, EReal.coe_add_top,
          EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr l.2))]; exact le_top
      · have hmul := mul_le_mul_of_nonneg_right
          (show t₀ * l.1 ≤ c + (fDivScalarConj φ l.1).toReal by
            linarith [mul_sub_le_toReal_fDivScalarConj ht₀_nn hltop]) (inv_pos.mpr l.2).le
        rw [mul_assoc, mul_inv_cancel₀ l.2.ne', mul_one] at hmul
        dsimp only [G]; rwa [← EReal.coe_toReal hltop (fDivScalarConj_ne_bot φ l.1),
          ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    · set t₂ : ℝ := t₀ + ε; have ht₂_pos : 0 < t₂ := by positivity
      have hlt_inv : genLeftInv φ c < ENNReal.ofReal t₂ := by
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff ht₂_pos).mpr (by linarith)
      rw [genLeftInv_def, sInf_lt_iff] at hlt_inv
      obtain ⟨_, ⟨s, ⟨hs0, hsc⟩, rfl⟩, hs_lt⟩ := hlt_inv
      have ht₂_gt : c < φ t₂ :=
        hsc.trans_le (hmono hs0 ht₂_pos.le ((ENNReal.ofReal_lt_ofReal_iff ht₂_pos).mp hs_lt).le)
      set lam : ℝ := derivWithin φ (Set.Ioi t₂) t₂
      have hlam_ge : (φ t₂ - φ t₀) / (t₂ - t₀) ≤ lam := by
        rw [div_le_iff₀ (by dsimp [t₂]; linarith)]
        linarith [convexOn_Ici_subgrad_at_pos hcvx ht₂_pos t₀ ht₀_nn]
      have hlam_pos : 0 < lam := (div_pos (sub_pos.mpr (hphi_t₀.trans_lt ht₂_gt))
        (by dsimp [t₂]; linarith)).trans_le hlam_ge
      have hle_t₂ : (c + (t₂ * lam - φ t₂)) * lam⁻¹ ≤ t₂ :=
        (mul_le_mul_of_nonneg_right (show c + (t₂ * lam - φ t₂) ≤ t₂ * lam by linarith)
          (inv_pos.mpr hlam_pos).le).trans_eq (by field_simp [hlam_pos.ne'])
      exact (iInf_le G ⟨lam, hlam_pos⟩).trans
        (add_conj_mul_inv_le_coe hlam_pos (fDivScalarConj_le_at_subgrad hcvx ht₂_pos) hle_t₂)

/-- **Variational maximization** for convex antitone `φ` on `[0, ∞)`:
`genDecrInv φ c = sup_{λ < 0} (c + fDivScalarConj φ λ) / λ` in `EReal`. -/
theorem iSup_add_fDivScalarConj_div_neg_eq {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hanti : AntitoneOn φ (Set.Ici 0)) (c : ℝ) :
    ((genDecrInv φ c : ℝ≥0∞) : EReal) =
      ⨆ l : Set.Iio (0 : ℝ), ((c : EReal) + fDivScalarConj φ l.1) * ((l.1⁻¹ : ℝ) : EReal) := by
  let F (l : Set.Iio (0 : ℝ)) : EReal :=
    ((c : EReal) + fDivScalarConj φ l.1) * ((l.1⁻¹ : ℝ) : EReal)
  change _ = ⨆ l, F l
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_) (iSup_le fun l ↦ ?_)
  · cases b using EReal.rec with
    | bot => exact bot_le
    | top => exact False.elim (hb.not_ge le_top)
    | coe b =>
      by_cases hb0 : b < 0
      · set a : ℝ := derivWithin φ (Set.Ioi 1) 1
        set eta : ℝ := max (max 1 (-a + 1)) ((c - φ 1 + 1) / (-b))
        have heta_pos : 0 < eta :=
          (zero_lt_one.trans_le (le_max_left _ _)).trans_le (le_max_left _ _)
        have hconj_le : fDivScalarConj φ (-eta) ≤ ((-φ 1 : ℝ) : EReal) :=
          fDivScalarConj_le_iff.mpr fun t ht0 ↦ EReal.coe_le_coe_iff.mpr (by
            rcases le_or_gt t 1 with ht1 | ht1
            · linarith [hanti ht0 zero_le_one ht1,
                mul_nonpos_of_nonneg_of_nonpos ht0 (neg_nonpos.mpr heta_pos.le)]
            · have hsub := convexOn_Ici_subgrad_at_pos hcvx zero_lt_one t ht0
              have ha_eta : -a + 1 ≤ eta := (le_max_right 1 (-a + 1)).trans (le_max_left _ _)
              nlinarith [mul_nonneg (by linarith : 0 ≤ eta + a) (sub_pos.mpr ht1).le])
        have hdiv : b ≤ (c + (-φ 1)) * (-eta)⁻¹ := by
          have hmul : c - φ 1 + 1 ≤ eta * (-b) :=
            (div_le_iff₀ (neg_pos.mpr hb0)).mp (le_max_right _ _)
          rw [← sub_eq_add_neg, inv_neg, mul_neg, le_neg, ← div_eq_mul_inv, div_le_iff₀ heta_pos]
          linarith
        exact (coe_le_add_conj_mul_inv (neg_lt_zero.mpr heta_pos) hconj_le hdiv).trans
          (le_iSup F ⟨-eta, neg_lt_zero.mpr heta_pos⟩)
      · obtain ⟨t₂, hbt₂, ht₂_lt⟩ : ∃ t₂ : ℝ, b < t₂ ∧ (t₂ : EReal) < genDecrInv φ c := by
          by_cases htop : genDecrInv φ c = ⊤
          · exact ⟨b + 1, lt_add_one b, htop ▸ EReal.coe_ennreal_top ▸ EReal.coe_lt_top _⟩
          · rw [← EReal.coe_ennreal_toReal htop, EReal.coe_lt_coe_iff] at hb
            exact ⟨(b + (genDecrInv φ c).toReal) / 2, by linarith,
              by rw [← EReal.coe_ennreal_toReal htop, EReal.coe_lt_coe_iff]; linarith⟩
        have ht₂_pos : 0 < t₂ := (not_lt.mp hb0).trans_lt hbt₂
        have hc_lt : c < φ t₂ := by_contra fun hle ↦ by
          have hmem := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
            (genDecrInv_le_ofReal_of_le ht₂_pos.le (not_lt.mp hle))
          rw [EReal.coe_ennreal_ofReal, max_eq_left ht₂_pos.le] at hmem
          exact not_le.mpr ht₂_lt hmem
        set lam : ℝ := derivWithin φ (Set.Ioi t₂) t₂
        have hlam_np : lam ≤ 0 := by
          have hsl := hcvx.rightDeriv_le_slope_of_mem_interior
            (by simpa [interior_Ici] using ht₂_pos) (by linarith : (0 : ℝ) ≤ t₂ + 1)
            (lt_add_one t₂)
          rw [slope_def_field] at hsl
          exact hsl.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (hanti ht₂_pos.le (by linarith : (0 : ℝ) ≤ t₂ + 1) (lt_add_one t₂).le)) (by linarith))
        rcases eq_or_lt_of_le hlam_np with hlam0 | hlam_neg
        · set eta : ℝ := (φ t₂ - c) / (b + 1)
          have heta_pos : 0 < eta := div_pos (sub_pos.mpr hc_lt) (by linarith [not_lt.mp hb0])
          have hconj_le : fDivScalarConj φ (-eta) ≤ ((-φ t₂ : ℝ) : EReal) :=
            fDivScalarConj_le_iff.mpr fun t ht0 ↦ EReal.coe_le_coe_iff.mpr (by
              have hsub := convexOn_Ici_subgrad_at_pos hcvx ht₂_pos t ht0
              rw [show derivWithin φ (Set.Ioi t₂) t₂ = 0 from hlam0, zero_mul, add_zero] at hsub
              linarith [mul_nonpos_of_nonneg_of_nonpos ht0 (neg_nonpos.mpr heta_pos.le)])
          have hdiv : b ≤ (c + (-φ t₂)) * (-eta)⁻¹ := by
            dsimp [eta]; rw [← sub_eq_add_neg]; field_simp [(sub_pos.mpr hc_lt).ne']; linarith
          exact (coe_le_add_conj_mul_inv (neg_lt_zero.mpr heta_pos) hconj_le hdiv).trans
            (le_iSup F ⟨-eta, neg_lt_zero.mpr heta_pos⟩)
        · have hmul := mul_lt_mul_of_neg_right (show c + (t₂ * lam - φ t₂) < t₂ * lam by linarith)
            (inv_lt_zero.mpr hlam_neg)
          rw [mul_assoc, mul_inv_cancel₀ hlam_neg.ne, mul_one] at hmul
          exact (coe_le_add_conj_mul_inv hlam_neg (fDivScalarConj_le_at_subgrad hcvx ht₂_pos)
            (hbt₂.le.trans hmul.le)).trans (le_iSup F ⟨lam, hlam_neg⟩)
  · dsimp only [F]
    by_cases hltop : fDivScalarConj φ l.1 = ⊤
    · rw [hltop, EReal.coe_add_top, EReal.top_mul_of_neg (EReal.coe_neg'.mpr (inv_lt_zero.mpr l.2))]
      exact bot_le
    · rw [← EReal.coe_toReal hltop (fDivScalarConj_ne_bot φ l.1), ← EReal.coe_add,
        ← EReal.coe_mul]
      by_cases hne : genDecrInv φ c = ⊤
      · simp [hne]
      · rw [← EReal.coe_ennreal_toReal hne, EReal.coe_le_coe_iff,
          ← ENNReal.ofReal_le_iff_le_toReal hne, genDecrInv_def]
        refine le_sInf fun _ ⟨t, ⟨ht0, _⟩, ht_eq⟩ ↦ ht_eq ▸ ENNReal.ofReal_le_ofReal ?_
        have h2 := mul_le_mul_of_nonpos_right (show t * l.1 ≤
            c + (fDivScalarConj φ l.1).toReal by
          linarith [mul_sub_le_toReal_fDivScalarConj ht0 hltop]) (inv_lt_zero.mpr l.2).le
        rwa [mul_assoc, mul_inv_cancel₀ l.2.ne, mul_one] at h2

/-- **Generalized-inverse event bound for non-decreasing convex generators**: for `φ` convex,
monotone on `[0, ∞)`, `φ 1 = 0`, `fDiv φ ν μ ≠ ⊤`, and `0 < μ.real E`,
`ENNReal.ofReal (ν.real E) ≤ ENNReal.ofReal (μ.real E) * genLeftInv φ c`. -/
theorem measure_le_genLeftInv_of_fDiv_incr {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hmono : MonotoneOn φ (Set.Ici 0)) {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin : fDiv φ ν μ ≠ ⊤)
    {E : Set α} (hE : MeasurableSet E) (hμE : 0 < μ.real E) :
    ENNReal.ofReal (ν.real E) ≤ ENNReal.ofReal (μ.real E) * genLeftInv φ
      (((fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal) / μ.real E) := by
  set c := ((fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal) / μ.real E
  have hφ0 : φ 0 ≤ 0 := hφ1 ▸ hmono le_rfl zero_le_one zero_le_one
  have h1 : 0 ≤ (1 - μ.real E) * (fDivScalarConj φ 0).toReal := by
    rw [fDivScalarConj_zero_of_monotoneOn hmono, EReal.toReal_coe]
    exact mul_nonneg (sub_nonneg.mpr measureReal_le_one) (neg_nonneg.mpr hφ0)
  have hc : φ 0 ≤ c := (le_div_iff₀ hμE).mpr (by
    linarith [ENNReal.toReal_nonneg (a := fDiv φ ν μ), mul_nonpos_of_nonpos_of_nonneg hφ0 hμE.le])
  have hereal : ((ν.real E / μ.real E : ℝ) : EReal) ≤ ((genLeftInv φ c : ℝ≥0∞) : EReal) := by
    rw [iInf_add_fDivScalarConj_div_eq hcvx hmono hc]; refine le_iInf fun l ↦ ?_
    by_cases hltop : fDivScalarConj φ l.1 = ⊤
    · rw [hltop, EReal.coe_add_top, EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr l.2))]
      exact le_top
    · have hbdd : ∀ x, |E.indicator (fun _ ↦ l.1) x| ≤ l.1 := fun x ↦ by
        by_cases hx : x ∈ E <;> simp [hx, abs_of_pos l.2, l.2.le]
      have hdual := integral_sub_fenchel_le_fDiv_of_bdd
        (hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hφ1 hfin
        (measurable_const.indicator hE) hbdd hltop
      rw [integral_indicator_const _ hE, smul_eq_mul,
        integral_toReal_fDivScalarConj_indicator φ μ hE l.1] at hdual
      have hmc := mul_div_cancel₀
        ((fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal) hμE.ne'
      have hdiv2 : ν.real E / μ.real E ≤ (c + (fDivScalarConj φ l.1).toReal) * l.1⁻¹ :=
        (by rw [mul_assoc, mul_inv_cancel₀ l.2.ne', mul_one] :
          ν.real E / μ.real E = ν.real E / μ.real E * l.1 * l.1⁻¹).trans_le
          (mul_le_mul_of_nonneg_right (by rw [div_mul_eq_mul_div, div_le_iff₀ hμE]; linarith)
            (inv_pos.mpr l.2).le)
      rwa [← EReal.coe_toReal hltop (fDivScalarConj_ne_bot φ l.1), ← EReal.coe_add,
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hoff : ENNReal.ofReal (ν.real E / μ.real E) ≤ genLeftInv φ c :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mp
      (by rwa [EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg measureReal_nonneg hμE.le)])
  rw [← mul_div_cancel₀ (ν.real E) hμE.ne', ENNReal.ofReal_mul hμE.le]
  exact mul_le_mul_right hoff _

/-- **Event-probability upper bound** for convex monotone `φ` on `[0, ∞)` under
`(fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal < μ.real E * φ t`. -/
theorem measure_le_of_fDiv_incr {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hmono : MonotoneOn φ (Set.Ici 0)) {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin : fDiv φ ν μ ≠ ⊤)
    {E : Set α} (hE : MeasurableSet E) (hμE : 0 < μ.real E) {t : ℝ} (ht : 0 ≤ t)
    (hlt : (fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal <
      μ.real E * φ t) :
    ν.real E ≤ μ.real E * t := by
  set c := ((fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal) / μ.real E
  have hinv : genLeftInv φ c ≤ ENNReal.ofReal t :=
    genLeftInv_def φ c ▸ sInf_le ⟨t, ⟨ht, (div_lt_iff₀ hμE).mpr (by linarith)⟩, rfl⟩
  have hbd := (measure_le_genLeftInv_of_fDiv_incr hcvx hφ1 hmono hfin hE hμE).trans
    (mul_le_mul_right hinv _)
  rw [← ENNReal.ofReal_mul hμE.le] at hbd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hμE.le ht)).mp hbd

/-- **Non-strict event-probability upper bound under strict monotonicity**. -/
theorem measure_le_of_fDiv_incr_strictMono {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hstrict : StrictMonoOn φ (Set.Ici 0)) {ν μ : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin : fDiv φ ν μ ≠ ⊤)
    {E : Set α} (hE : MeasurableSet E) (hμE : 0 < μ.real E) {t : ℝ} (ht : 0 ≤ t)
    (hle : (fDiv φ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ 0).toReal ≤
      μ.real E * φ t) :
    ν.real E ≤ μ.real E * t := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (2 * μ.real E); have hε : 0 < ε := div_pos hδ (by positivity)
  have hstep := measure_le_of_fDiv_incr hcvx hφ1 hstrict.monotoneOn hfin hE hμE
    (add_nonneg ht hε.le) (hle.trans_lt (mul_lt_mul_of_pos_left
      (hstrict ht (add_nonneg ht hε.le) (lt_add_of_pos_right t hε)) hμE))
  linarith [show μ.real E * (t + ε) = μ.real E * t + δ / 2 by dsimp [ε]; field_simp [hμE.ne']]

private lemma one_sub_measureReal_mul_phi_le_fDiv {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hanti : AntitoneOn φ (Set.Ici 0)) (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin : fDiv φ ν μ ≠ ⊤)
    {E : Set α} (hE : MeasurableSet E) (hμE : μ.real E < 1) :
    (1 - μ.real E) * φ (ν.real Eᶜ / (1 - μ.real E)) ≤
      (fDiv φ ν μ).toReal - μ.real E * φ (1 / μ.real E) := by
  classical
  have hνμ : ν ≪ μ := ac_of_fDiv_ne_top hfin
  have hcvx_ioi := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  let g : α → Bool := E.piecewise (fun _ ↦ true) (fun _ ↦ false)
  have hg : Measurable g := measurable_const.piecewise hE measurable_const
  let ν' := ν.map g; let μ' := μ.map g
  set a : ℝ := fDivSubgrad φ
  have ha_pos : ∀ t > 0, a * (t - 1) ≤ φ t := fun t ht ↦ fDivSubgrad_spec hcvx_ioi hφ1 ht
  have ha_zero : a * (0 - 1) ≤ φ 0 := le_of_tendsto_of_tendsto
    (((by fun_prop : Continuous fun t : ℝ ↦ a * (t - 1)).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds) hcont0 (eventually_nhdsWithin_of_forall ha_pos)
  have ha_nn : ∀ t ≥ 0, 0 ≤ φ t - a * (t - 1) := fun t ht ↦
    sub_nonneg.mpr (ht.eq_or_lt.elim (fun h ↦ h ▸ ha_zero) (ha_pos t))
  have hsh_eq : ∀ t ≥ 0, fDivShifted φ a t = ENNReal.ofReal (φ t - a * (t - 1)) := fun t ht ↦
    ht.eq_or_lt.elim (fun h0 ↦ h0 ▸ tendsto_nhds_unique
      (((continuousOn_fDivShifted hcvx_ioi hφ1 ha_pos 0 le_rfl).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr' (eventually_nhdsWithin_of_forall fun s hs ↦
          fDivShifted_of_pos φ a hs)) (ENNReal.continuous_ofReal.tendsto _ |>.comp
        (hcont0.sub (((by fun_prop : Continuous fun s : ℝ ↦ a * (s - 1)).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)))) (fDivShifted_of_pos φ a)
  have hmap (m : Measure α) (b : Bool) : m.map g {b} = m (g ⁻¹' {b}) :=
    Measure.map_apply hg (measurableSet_singleton _)
  have hg_t : g ⁻¹' {true} = E := by ext x; by_cases hx : x ∈ E <;> simp [g, hx]
  have hg_f : g ⁻¹' {false} = Eᶜ := by ext x; by_cases hx : x ∈ E <;> simp [g, hx]
  have h1μ : 0 < 1 - μ.real E := sub_pos.mpr hμE
  have hcompl (m : Measure α) [IsProbabilityMeasure m] : m.real Eᶜ = 1 - m.real E := by
    rw [measureReal_compl hE, probReal_univ]
  have hfDiv'_toReal : (fDiv φ ν' μ').toReal =
      (φ (ν'.rnDeriv μ' false).toReal - a * ((ν'.rnDeriv μ' false).toReal - 1)) * (1 - μ.real E) +
      (φ (ν'.rnDeriv μ' true).toReal - a * ((ν'.rnDeriv μ' true).toReal - 1)) * μ.real E := by
    rw [fDiv_eq_lintegral_of_subgrad hcvx_ioi hφ1 ha_pos (hνμ.map hg), lintegral_fintype,
      Fintype.sum_bool, hsh_eq _ ENNReal.toReal_nonneg, hsh_eq _ ENNReal.toReal_nonneg,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha_nn _ ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (ha_nn _ ENNReal.toReal_nonneg), hmap, hmap, hg_f, hg_t, add_comm]
    rw [show (μ Eᶜ).toReal = 1 - μ.real E from hcompl μ]; rfl
  have hr₀ : (ν'.rnDeriv μ' false).toReal = ν.real Eᶜ / (1 - μ.real E) := by
    have hpos : 0 < μ' {false} := by
      rw [hmap, hg_f, ← ofReal_measureReal, ENNReal.ofReal_pos, hcompl μ]; exact h1μ
    rw [Measure.rnDeriv_eq_measure_singleton_div hpos.ne' (measure_ne_top _ _),
      ENNReal.toReal_div, hmap, hmap, hg_f]; exact congrArg (_ / ·) (hcompl μ)
  have hmain : (1 - μ.real E) * φ (ν.real Eᶜ / (1 - μ.real E)) + μ.real E * φ (1 / μ.real E) ≤
      (fDiv φ ν' μ').toReal := by
    rw [hfDiv'_toReal, hr₀]
    by_cases hμ0 : μ.real E = 0
    · have hμE0 : μ E = 0 := by rw [← ofReal_measureReal, hμ0, ENNReal.ofReal_zero]
      rw [hμ0]; simp [hcompl ν, show ν.real E = 0 by simp [Measure.real, hνμ hμE0], hφ1]
    · have hμ_pos : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0)
      have hr₁ : (ν'.rnDeriv μ' true).toReal = ν.real E / μ.real E := by
        have hpos : 0 < μ' {true} := by
          rw [hmap, hg_t, ← ofReal_measureReal, ENNReal.ofReal_pos]; exact hμ_pos
        rw [Measure.rnDeriv_eq_measure_singleton_div hpos.ne' (measure_ne_top _ _),
          ENNReal.toReal_div, hmap, hmap, hg_t]; rfl
      rw [hr₁]
      have hanti_step := hanti (div_nonneg measureReal_nonneg hμ_pos.le)
        (div_nonneg zero_le_one hμ_pos.le)
        (div_le_div_of_nonneg_right (measureReal_le_one : ν.real E ≤ 1) hμ_pos.le)
      have hlin_cancel : -a * ((ν.real Eᶜ / (1 - μ.real E) - 1) * (1 - μ.real E)) +
          -a * ((ν.real E / μ.real E - 1) * μ.real E) = 0 := by
        rw [sub_mul, div_mul_cancel₀ _ h1μ.ne', sub_mul, div_mul_cancel₀ _ hμ_pos.ne', hcompl ν]
        ring
      linarith [mul_le_mul_of_nonneg_left hanti_step hμ_pos.le]
  linarith [ENNReal.toReal_mono hfin (fDiv_map_le hcvx_ioi hφ1 ν μ hg)]

/-- **Generalized-inverse complement lower bound** for convex antitone `φ` with `φ 1 = 0`. -/
theorem measure_compl_ge_genDecrInv_of_fDiv_decr {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hanti : AntitoneOn φ (Set.Ici 0)) (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : fDiv φ ν μ ≠ ⊤) {E : Set α} (hE : MeasurableSet E) (hμE : μ.real E < 1) :
    ENNReal.ofReal (1 - μ.real E) * genDecrInv φ
        (((fDiv φ ν μ).toReal - μ.real E * φ (1 / μ.real E)) / (1 - μ.real E)) ≤
      ENNReal.ofReal (ν.real Eᶜ) := by
  have h1μ : 0 < 1 - μ.real E := sub_pos.mpr hμE
  have hbd := one_sub_measureReal_mul_phi_le_fDiv hcvx hφ1 hanti hcont0 hfin hE hμE
  set c := ((fDiv φ ν μ).toReal - μ.real E * φ (1 / μ.real E)) / (1 - μ.real E)
  have hgen := genDecrInv_le_ofReal_of_le (div_nonneg measureReal_nonneg h1μ.le)
    ((le_div_iff₀ h1μ).mpr (by linarith) : φ (ν.real Eᶜ / (1 - μ.real E)) ≤ c)
  rw [← mul_div_cancel₀ (ν.real Eᶜ) h1μ.ne', ENNReal.ofReal_mul h1μ.le]
  exact mul_le_mul_right hgen _

/-- **Event-complement lower bound for non-increasing convex generators** under
`(fDiv φ ν μ).toReal - μ.real E * φ (1 / μ.real E) < (1 - μ.real E) * φ t`. -/
theorem measure_compl_ge_of_fDiv_decr {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hanti : AntitoneOn φ (Set.Ici 0)) (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : fDiv φ ν μ ≠ ⊤) {E : Set α} (hE : MeasurableSet E) (hμE : μ.real E < 1)
    {t : ℝ} (ht : 0 ≤ t)
    (hlt : (fDiv φ ν μ).toReal - μ.real E * φ (1 / μ.real E) < (1 - μ.real E) * φ t) :
    (1 - μ.real E) * t ≤ ν.real Eᶜ := by
  have h1μ : 0 < 1 - μ.real E := sub_pos.mpr hμE
  have hbd := one_sub_measureReal_mul_phi_le_fDiv hcvx hφ1 hanti hcont0 hfin hE hμE
  by_contra hlt_ν
  linarith [mul_le_mul_of_nonneg_left (hanti (div_nonneg measureReal_nonneg h1μ.le) ht
    ((div_lt_iff₀ h1μ).mpr (by linarith)).le) h1μ.le]

/-- **Non-strict event-complement lower bound under strict antitoneity**. -/
theorem measure_compl_ge_of_fDiv_decr_strictAnti {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hφ1 : φ 1 = 0)
    (hstrict : StrictAntiOn φ (Set.Ici 0)) (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : fDiv φ ν μ ≠ ⊤) {E : Set α} (hE : MeasurableSet E) (hμE : μ.real E < 1)
    {t : ℝ} (ht : 0 ≤ t)
    (hle : (fDiv φ ν μ).toReal - μ.real E * φ (1 / μ.real E) ≤ (1 - μ.real E) * φ t) :
    (1 - μ.real E) * t ≤ ν.real Eᶜ := by
  have h1μ : 0 < 1 - μ.real E := sub_pos.mpr hμE
  have hbd := one_sub_measureReal_mul_phi_le_fDiv hcvx hφ1 hstrict.antitoneOn hcont0 hfin hE hμE
  have hφ_le : φ (ν.real Eᶜ / (1 - μ.real E)) ≤ φ t := (mul_le_mul_iff_right₀ h1μ).mp (by linarith)
  exact mul_comm (1 - μ.real E) t ▸ (le_div_iff₀ h1μ).mp (by_contra fun hlt ↦
    not_le.mpr (hstrict (div_nonneg measureReal_nonneg h1μ.le) ht (lt_of_not_ge hlt)) hφ_le)

end GeneralizedInverseAndEventBounds

/-! ### Nested-norm Hölder and Rényi product bounds -/

section NestedHolderAndRenyi

/-- **Nested-norm Hölder inequality for product reference measures**: for `1 < α, α'`,
`ρ ≪ μ.prod ν`, and measurable `f : X × Y → ℝ≥0∞`, `∫⁻ f ∂ρ` is bounded by the product
of the `L^{β'}(ν)(L^β(μ))` norm of `f` and the `L^{α'}(ν)(L^α(μ))` norm of `dρ/d(μ ⊗ ν)`. -/
theorem compProd_lintegral_le_nested_norm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {α α' : ℝ} (hα : 1 < α) (hα' : 1 < α')
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : Measure (X × Y)} [SigmaFinite ρ] (hρ : ρ ≪ μ.prod ν)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂ρ ≤
      (∫⁻ y, ((∫⁻ x, f (x, y) ^ (α / (α - 1)) ∂μ) ^ ((α - 1) / α)) ^ (α' / (α' - 1)) ∂ν) ^
          ((α' - 1) / α') *
        (∫⁻ y, ((∫⁻ x, ρ.rnDeriv (μ.prod ν) (x, y) ^ α ∂μ) ^ (1 / α)) ^ α' ∂ν) ^ (1 / α') := by
  let β := α / (α - 1); let β' := α' / (α' - 1); let r := ρ.rnDeriv (μ.prod ν)
  have hr : Measurable r := ρ.measurable_rnDeriv (μ.prod ν)
  calc ∫⁻ p, f p ∂ρ
      = ∫⁻ p, r p * f p ∂(μ.prod ν) := (lintegral_rnDeriv_mul hρ hf.aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, f (x, y) * r (x, y) ∂μ ∂ν := by
        rw [lintegral_prod_symm (fun p ↦ r p * f p) (hr.mul hf).aemeasurable]
        exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ mul_comm _ _
    _ ≤ ∫⁻ y, (∫⁻ x, f (x, y) ^ β ∂μ) ^ (1 / β) * (∫⁻ x, r (x, y) ^ α ∂μ) ^ (1 / α) ∂ν :=
        lintegral_mono fun y ↦ ENNReal.lintegral_mul_le_Lp_mul_Lq μ
          ((Real.holderConjugate_iff_eq_conjExponent hα).mpr rfl).symm
          (hf.comp measurable_prodMk_right).aemeasurable
          (hr.comp measurable_prodMk_right).aemeasurable
    _ ≤ (∫⁻ y, ((∫⁻ x, f (x, y) ^ β ∂μ) ^ (1 / β)) ^ β' ∂ν) ^ (1 / β') *
          (∫⁻ y, ((∫⁻ x, r (x, y) ^ α ∂μ) ^ (1 / α)) ^ α' ∂ν) ^ (1 / α') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq ν
          ((Real.holderConjugate_iff_eq_conjExponent hα').mpr rfl).symm
          (((hf.pow_const β).lintegral_prod_left').pow_const (1 / β)).aemeasurable
          (((hr.pow_const α).lintegral_prod_left').pow_const (1 / α)).aemeasurable
    _ = _ := by simp only [β, β', one_div_div, r]

private lemma ofReal_ne_zero_and_ne_one {α : ℝ} (hα : 1 < α) :
    ENNReal.ofReal α ≠ 0 ∧ ENNReal.ofReal α ≠ 1 :=
  ⟨(ENNReal.ofReal_pos.mpr (by linarith)).ne', fun h ↦ by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one] at this; linarith⟩

/-- **Product-event Rényi divergence bound (extended-real exponential)** for `1 < α` and
`ρ ≪ μ.prod ν`. -/
theorem measure_le_prod_rpow_mul_ereal_exp_renyiDiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {α : ℝ} (hα : 1 < α)
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] (hρ : ρ ≪ μ.prod ν)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    ρ E ≤ (μ.prod ν E) ^ ((α - 1) / α) *
      EReal.exp ((((α - 1) / α : ℝ) : EReal) *
        (renyiDiv (ENNReal.ofReal α) ρ (μ.prod ν) : EReal)) := by
  let f : X × Y → ℝ≥0∞ := E.indicator 1; have hf : Measurable f := measurable_const.indicator hE
  have hbd := compProd_lintegral_le_nested_norm hα hα hρ hf
  have hβ_pos : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
  have hf_rpow : ∀ p, f p ^ (α / (α - 1)) = f p := fun p ↦ by
    by_cases hp : p ∈ E <;> simp [f, hp, ENNReal.zero_rpow_of_pos hβ_pos]
  have hexp : ((α - 1) / α) * (α / (α - 1)) = 1 := by
    field_simp [show α ≠ 0 by linarith, show α - 1 ≠ 0 by linarith]
  have hfirst : (∫⁻ y, ((∫⁻ x, f (x, y) ^ (α / (α - 1)) ∂μ) ^ ((α - 1) / α)) ^
      (α / (α - 1)) ∂ν) ^ ((α - 1) / α) = (μ.prod ν E) ^ ((α - 1) / α) := by
    simp_rw [hf_rpow, ← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]
    rw [← lintegral_prod_symm _ hf.aemeasurable, lintegral_indicator_one hE]
  obtain ⟨hα0, hα1⟩ := ofReal_ne_zero_and_ne_one hα
  have hsecond : (∫⁻ y, ((∫⁻ x, ρ.rnDeriv (μ.prod ν) (x, y) ^ α ∂μ) ^ (1 / α)) ^ α ∂ν) ^
      (1 / α) = EReal.exp ((((α - 1) / α : ℝ) : EReal) *
        (renyiDiv (ENNReal.ofReal α) ρ (μ.prod ν) : EReal)) := by
    simp_rw [one_div, ENNReal.rpow_inv_rpow (by linarith : α ≠ 0), ← one_div]
    rw [← lintegral_prod_symm _ ((ρ.measurable_rnDeriv (μ.prod ν)).pow_const α).aemeasurable,
      ← hellingerIntegral_of_one_lt_of_ac hα hρ]
    have hre := exp_mul_renyiDiv (μ := ρ) (ν := μ.prod ν) hα0 hα1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at hre
    rw [← hre, ← EReal.exp_mul, mul_assoc, mul_comm (renyiDiv _ _ _ : EReal), ← mul_assoc,
      ← EReal.coe_mul, mul_one_div]
  rwa [lintegral_indicator_one hE, hfirst, hsecond] at hbd

/-- **Product-event Rényi divergence bound (real exponential)** for `1 < α` and
`renyiDiv (ENNReal.ofReal α) ρ (μ.prod ν) ≠ ⊤`. -/
theorem measure_le_prod_rpow_mul_exp_renyiDiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {α : ℝ} (hα : 1 < α)
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (hfin : renyiDiv (ENNReal.ofReal α) ρ (μ.prod ν) ≠ ⊤)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    ρ E ≤ (μ.prod ν E) ^ ((α - 1) / α) *
      ENNReal.ofReal (Real.exp (((α - 1) / α) *
        (renyiDiv (ENNReal.ofReal α) ρ (μ.prod ν)).toReal)) := by
  have hρ : ρ ≪ μ.prod ν := by_contra fun hnot ↦ by
    obtain ⟨hα0, hα1⟩ := ofReal_ne_zero_and_ne_one hα
    have hre := exp_mul_renyiDiv (μ := ρ) (ν := μ.prod ν) hα0 hα1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith), hellingerIntegral_of_one_lt_of_not_ac hα hnot,
      ← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, EReal.exp_coe] at hre
    exact ENNReal.ofReal_ne_top hre
  have hbd := measure_le_prod_rpow_mul_ereal_exp_renyiDiv hα hρ hE
  rwa [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, EReal.exp_coe] at hbd

end NestedHolderAndRenyi

/-! ### Non-trivial concrete `Bool` witnesses -/

section Witnesses

private lemma bernoulli_real_true (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = p :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_real_false (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - p :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulli_half_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} = 1 / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hr : (bernoulliMeasure true false q).real {b} = 1 / 2 := by
    cases b; { rw [bernoulli_real_false]; norm_num [q] }; rw [bernoulli_real_true]
  rw [← ofReal_measureReal (μ := bernoulliMeasure true false q) (s := {b}), hr]
  norm_num [ENNReal.ofReal_div_of_pos]

private lemma bernoulli_half_rnDeriv (p : unitInterval) (b : Bool) :
    ((bernoulliMeasure true false p).rnDeriv
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) b).toReal =
      (bernoulliMeasure true false p).real {b} /
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).real {b} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div
    (bernoulli_half_singleton b ▸ (ENNReal.div_pos one_ne_zero (by norm_num)).ne')
    (measure_ne_top _ {b}), ENNReal.toReal_div]; rfl

private lemma fDiv_bernoulli_half_nonneg {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ1 : φ 1 = 0) (hnn : ∀ t ≥ 0, 0 ≤ φ t) (hc : Continuous φ) (p : unitInterval) :
    fDiv φ (bernoulliMeasure true false p)
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) =
      ENNReal.ofReal (φ (2 * p)) * (1 / 2) + ENNReal.ofReal (φ (2 * (1 - p))) * (1 / 2) := by
  rw [fDiv_eq_lintegral_of_nonneg (hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hφ1
    (fun t ht ↦ hnn t ht.le) ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
      bernoulli_half_singleton b ▸ (ENNReal.div_pos one_ne_zero (by norm_num)).ne'),
    lintegral_fintype, Fintype.sum_bool, bernoulli_half_rnDeriv, bernoulli_half_rnDeriv,
    bernoulli_real_true, bernoulli_real_false, bernoulli_real_true, bernoulli_real_false,
    bernoulli_half_singleton, bernoulli_half_singleton]
  norm_num; ring_nf

/-- **Non-trivial `Bool` witness for weak variational duality**: `φ(t) = (t - 1)^2`,
`ν = Ber(1/4)`, `μ = Ber(1/2)`, and `f b = if b then -1 else 1` achieve exact equality `1 / 4`. -/
theorem exists_bool_variational_duality_witness :
    ∃ (φ : ℝ → ℝ) (ν μ : Measure Bool) (f : Bool → ℝ),
      ConvexOn ℝ (Set.Ioi 0) φ ∧ φ 1 = 0 ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧
      fDiv φ ν μ = 1 / 4 ∧ Integrable f ν ∧ (∀ x, fDivScalarConj φ (f x) ≠ ⊤) ∧
      Integrable (fun x ↦ (fDivScalarConj φ (f x)).toReal) μ ∧
      ∫ x, f x ∂ν - ∫ x, (fDivScalarConj φ (f x)).toReal ∂μ = (fDiv φ ν μ).toReal ∧
      0 < (fDiv φ ν μ).toReal := by
  let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2; let f : Bool → ℝ := fun b ↦ if b then -1 else 1
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ν := bernoulliMeasure true false p; let μ := bernoulliMeasure true false q
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ := ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ by
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h⟩
  have hνμ : ν ≪ μ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    bernoulli_half_singleton b ▸ (ENNReal.div_pos one_ne_zero (by norm_num)).ne'
  have hνf : ν.real {false} = 3 / 4 := by rw [bernoulli_real_false]; norm_num [p]
  have hνt : ν.real {true} = 1 / 4 := bernoulli_real_true p
  have hμf : μ.real {false} = 1 / 2 := by rw [bernoulli_real_false]; norm_num [q]
  have hμt : μ.real {true} = 1 / 2 := bernoulli_real_true q
  have hfDiv : fDiv φ ν μ = 1 / 4 := by
    rw [fDiv_sub_one_sq ν μ, chiSqDiv_of_ac hνμ, lintegral_fintype, Fintype.sum_bool,
      bernoulli_half_rnDeriv p false, bernoulli_half_rnDeriv p true, hνf, hμf, hνt, hμt,
      bernoulli_half_singleton, bernoulli_half_singleton]
    norm_num [ENNReal.ofReal_div_of_pos]; rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hconj1 : fDivScalarConj φ 1 = ((5 / 4 : ℝ) : EReal) := le_antisymm
    (fDivScalarConj_le_iff.mpr fun t _ ↦ EReal.coe_le_coe_iff.mpr
      (by dsimp [φ]; nlinarith [sq_nonneg (t - 3 / 2)]))
    (by simpa [φ, show (5 : ℝ) / 4 = (3 / 2) * 1 - (3 / 2 - 1) ^ 2 by norm_num] using
      sub_le_fDivScalarConj_of_nonneg φ 1 (t := 3 / 2) (by norm_num))
  have hconjm1 : fDivScalarConj φ (-1) = ((-3 / 4 : ℝ) : EReal) := le_antisymm
    (fDivScalarConj_le_iff.mpr fun t _ ↦ EReal.coe_le_coe_iff.mpr
      (by dsimp [φ]; nlinarith [sq_nonneg (t - 1 / 2)]))
    (by simpa [φ, show (-3 : ℝ) / 4 = (1 / 2) * (-1) - (1 / 2 - 1) ^ 2 by norm_num] using
      sub_le_fDivScalarConj_of_nonneg φ (-1) (t := 1 / 2) (by norm_num))
  have hint_f : ∫ x, f x ∂ν = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [f, hνt, hνf]; norm_num
  have hint_c : ∫ x, (fDivScalarConj φ (f x)).toReal ∂μ = 1 / 4 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [f, hconj1, hconjm1, hμt, hμf]; norm_num
  refine ⟨φ, ν, μ, f, hcvx, by simp [φ], inferInstance, inferInstance, hfDiv, .of_finite,
    fun x ↦ by cases x <;> simp [f, hconj1, hconjm1], .of_finite,
    by rw [hint_f, hint_c, hfDiv]; norm_num, by rw [hfDiv]; norm_num⟩

/-- **Non-trivial `Bool` witness for monotone/antitone event bounds**: `ν = Ber(3/4)`,
`μ = Ber(1/2)`, and `E = {true}` with `φ₁(t) = max 0 (t - 1)` and `φ₂(t) = max 0 (1 - t)`. -/
theorem exists_bool_event_bound_witness :
    ∃ (ν μ : Measure Bool) (E : Set Bool),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧ MeasurableSet E ∧
      0 < μ.real E ∧ μ.real E < 1 ∧
      let φ₁ : ℝ → ℝ := fun t ↦ max 0 (t - 1); let φ₂ : ℝ → ℝ := fun t ↦ max 0 (1 - t)
      let c₁ : ℝ :=
        ((fDiv φ₁ ν μ).toReal + (1 - μ.real E) * (fDivScalarConj φ₁ 0).toReal) / μ.real E
      let c₂ : ℝ := ((fDiv φ₂ ν μ).toReal - μ.real E * φ₂ (1 / μ.real E)) / (1 - μ.real E)
      ConvexOn ℝ (Set.Ici 0) φ₁ ∧ φ₁ 1 = 0 ∧ MonotoneOn φ₁ (Set.Ici 0) ∧
      fDiv φ₁ ν μ = 1 / 4 ∧ genLeftInv φ₁ c₁ = ENNReal.ofReal (3 / 2) ∧
      ENNReal.ofReal (ν.real E) = ENNReal.ofReal (μ.real E) * genLeftInv φ₁ c₁ ∧
      ConvexOn ℝ (Set.Ici 0) φ₂ ∧ φ₂ 1 = 0 ∧ AntitoneOn φ₂ (Set.Ici 0) ∧
      fDiv φ₂ ν μ = 1 / 4 ∧ genDecrInv φ₂ c₂ = ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal (1 - μ.real E) * genDecrInv φ₂ c₂ = ENNReal.ofReal (ν.real Eᶜ) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ν := bernoulliMeasure true false p; let μ := bernoulliMeasure true false q
  let E : Set Bool := {true}
  let φ₁ : ℝ → ℝ := fun t ↦ max 0 (t - 1); let φ₂ : ℝ → ℝ := fun t ↦ max 0 (1 - t)
  have hνt : ν.real E = 3 / 4 := bernoulli_real_true p
  have hμt : μ.real E = 1 / 2 := bernoulli_real_true q
  have hcvx1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁ := (convexOn_const 0 (convex_Ici 0)).sup
    ((convexOn_id (convex_Ici (0 : ℝ))).sub (concaveOn_const 1 (convex_Ici 0)))
  have hcvx2 : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂ := (convexOn_const 0 (convex_Ici 0)).sup
    ((convexOn_const 1 (convex_Ici (0 : ℝ))).sub (concaveOn_id (convex_Ici 0)))
  have hmono1 : MonotoneOn φ₁ (Set.Ici 0) := fun _ _ _ _ hxy ↦ max_le_max_left 0 (by linarith)
  have hanti2 : AntitoneOn φ₂ (Set.Ici 0) := fun _ _ _ _ hxy ↦ max_le_max_left 0 (by linarith)
  have hinv_sq : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have hfDiv1 : fDiv φ₁ ν μ = 1 / 4 := by
    rw [fDiv_bernoulli_half_nonneg hcvx1 (by simp [φ₁]) (fun _ _ ↦ le_max_left 0 _) (by fun_prop) p]
    norm_num [φ₁, p, ENNReal.ofReal_div_of_pos, hinv_sq]
  have hfDiv2 : fDiv φ₂ ν μ = 1 / 4 := by
    rw [fDiv_bernoulli_half_nonneg hcvx2 (by simp [φ₂]) (fun _ _ ↦ le_max_left 0 _) (by fun_prop) p]
    norm_num [φ₂, p, ENNReal.ofReal_div_of_pos, hinv_sq]
  have hc1_eq : ((fDiv φ₁ ν μ).toReal + (1 - μ.real E) *
      (fDivScalarConj φ₁ 0).toReal) / μ.real E = 1 / 2 := by
    rw [hfDiv1, fDivScalarConj_zero_of_monotoneOn hmono1, EReal.toReal_coe, hμt]; norm_num [φ₁]
  have hc2_eq : ((fDiv φ₂ ν μ).toReal - μ.real E * φ₂ (1 / μ.real E)) / (1 - μ.real E) = 1 / 2 := by
    rw [hfDiv2, hμt]; norm_num [φ₂]
  have hgen1 : genLeftInv φ₁ (1 / 2) = ENNReal.ofReal (3 / 2) := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      (ofReal_le_genLeftInv_of_le hmono1 (by norm_num) (by norm_num [φ₁]))
    have hmem : genLeftInv φ₁ (1 / 2) ≤ ENNReal.ofReal (3 / 2 + (ε : ℝ)) :=
      genLeftInv_def φ₁ (1 / 2) ▸ sInf_le ⟨3 / 2 + ε, ⟨by positivity, lt_max_iff.mpr
        (Or.inr (by linarith [NNReal.coe_pos.mpr hε]))⟩, rfl⟩
    exact hmem.trans (by
      rw [ENNReal.ofReal_add (by norm_num) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])
  have hgen2 : genDecrInv φ₂ (1 / 2) = ENNReal.ofReal (1 / 2) := by
    refine le_antisymm (genDecrInv_le_ofReal_of_le (by norm_num) (by norm_num [φ₂])) ?_
    rw [genDecrInv_def]; refine le_sInf ?_; rintro _ ⟨t, ⟨_, ht2⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (by dsimp [φ₂] at ht2; linarith [le_max_right (0 : ℝ) (1 - t)])
  have hEc : ν.real Eᶜ = 1 / 4 := by
    rw [measureReal_compl (measurableSet_singleton true), probReal_univ, hνt]; norm_num
  refine ⟨ν, μ, E, inferInstance, inferInstance, measurableSet_singleton true, by linarith,
    by linarith, hcvx1, by norm_num, hmono1, hfDiv1, by rw [hc1_eq, hgen1],
    by rw [hc1_eq, hgen1, ← ENNReal.ofReal_mul (by linarith), hνt, hμt]; norm_num,
    hcvx2, by norm_num, hanti2, hfDiv2, by rw [hc2_eq, hgen2],
    by rw [hc2_eq, hgen2, ← ENNReal.ofReal_mul (by linarith), hEc, hμt]; norm_num⟩

end Witnesses

end InformationTheory
