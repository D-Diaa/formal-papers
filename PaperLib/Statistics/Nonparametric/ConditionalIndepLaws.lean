module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditionally Independent and Lebesgue-Continuous Probability Laws

Canonical predicates for conditionally independent probability laws on standard Borel product
spaces `𝒳 × 𝒴 × 𝒵` and reference-absolutely-continuous probability laws, together with a
factorized-density construction theorem and non-vacuity / unconditional-independence
separation witnesses on Euclidean spaces.

## Main declarations

* `IsCondIndepLaw`, `isCondIndepLaw_def`, `isCondIndepLaw_iff`,
  `IsCondIndepLaw.isProbabilityMeasure`, `IsCondIndepLaw.condIndepFun`,
  `isCondIndepLaw_iff_condIndepFun`: conditionally independent probability laws on `𝒳 × 𝒴 × 𝒵`.
* `IsLebesgueContLaw`, `isLebesgueContLaw_def`, `isLebesgueContLaw_iff`,
  `IsLebesgueContLaw.isProbabilityMeasure`, `IsLebesgueContLaw.absolutelyContinuous`:
  reference-absolutely-continuous probability laws.
* `isLebesgueContLaw_and_isCondIndepLaw_withDensity_factorized`: factorized measurable
  densities yield `IsLebesgueContLaw` and `IsCondIndepLaw`.
* `exists_isLebesgueContLaw_and_isCondIndepLaw`,
  `exists_isLebesgueContLaw_and_not_isCondIndepLaw`, `exists_test_power_gt_level_dim_zero`:
  non-vacuity of null and alternative models and a `d_Z = 0` finite-sample separation witness.

## Source correspondence

* `\label{sec:ci_laws_overview}`: Overview.
* `\label{def:ci_laws_classes}`: `IsCondIndepLaw`, `IsLebesgueContLaw`, and projection API.
* `\label{thm:ci_laws_factorized}`: `isLebesgueContLaw_and_isCondIndepLaw_withDensity_factorized`.
* `\label{prop:ci_laws_witnesses}`: `exists_isLebesgueContLaw_and_isCondIndepLaw`,
  `exists_isLebesgueContLaw_and_not_isCondIndepLaw`, `exists_test_power_gt_level_dim_zero`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

noncomputable section

section Definitions

section CondIndep
variable {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
  [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒵]

/-- Probability law `P` on `𝒳 × 𝒴 × 𝒵` under which `w.1` and `w.2.1` are conditionally independent
given `w.2.2`. -/
@[expose] def IsCondIndepLaw (P : Measure (𝒳 × 𝒴 × 𝒵)) : Prop :=
  ∃ _ : IsProbabilityMeasure P, ProbabilityTheory.CondIndepFun
    (MeasurableSpace.comap (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) inferInstance)
    (Measurable.comap_le measurable_snd.snd) (fun w ↦ w.1) (fun w ↦ w.2.1) P

/-- Definitional unfolding of `IsCondIndepLaw`. -/
theorem isCondIndepLaw_def :
    IsCondIndepLaw (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵) = fun P ↦ ∃ _ : IsProbabilityMeasure P,
      ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) inferInstance)
        (Measurable.comap_le measurable_snd.snd) (fun w ↦ w.1) (fun w ↦ w.2.1) P := rfl

/-- Characterization of `IsCondIndepLaw` on `𝒳 × 𝒴 × 𝒵`. -/
theorem isCondIndepLaw_iff (P : Measure (𝒳 × 𝒴 × 𝒵)) :
    IsCondIndepLaw P ↔ ∃ _ : IsProbabilityMeasure P, ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) inferInstance)
      (Measurable.comap_le measurable_snd.snd) (fun w ↦ w.1) (fun w ↦ w.2.1) P := Iff.rfl

/-- Extract the `IsProbabilityMeasure` witness from `IsCondIndepLaw`. -/
theorem IsCondIndepLaw.isProbabilityMeasure {P : Measure (𝒳 × 𝒴 × 𝒵)}
    (h : IsCondIndepLaw P) : IsProbabilityMeasure P := h.1

/-- Extract the `CondIndepFun` property from `IsCondIndepLaw` on a probability measure. -/
theorem IsCondIndepLaw.condIndepFun {P : Measure (𝒳 × 𝒴 × 𝒵)} [IsProbabilityMeasure P]
    (h : IsCondIndepLaw P) : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) inferInstance)
      (Measurable.comap_le measurable_snd.snd) (fun w ↦ w.1) (fun w ↦ w.2.1) P := h.2

/-- On a probability measure `P`, `IsCondIndepLaw P` reduces directly to `CondIndepFun`. -/
theorem isCondIndepLaw_iff_condIndepFun (P : Measure (𝒳 × 𝒴 × 𝒵)) [hP : IsProbabilityMeasure P] :
    IsCondIndepLaw P ↔ ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) inferInstance)
      (Measurable.comap_le measurable_snd.snd) (fun w ↦ w.1) (fun w ↦ w.2.1) P :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hP, h⟩⟩

end CondIndep

/-- Reference-absolutely-continuous probability law (`IsProbabilityMeasure P ∧ P ≪ volume`). -/
@[expose] def IsLebesgueContLaw {E : Type*} [MeasureSpace E] (P : Measure E) : Prop :=
  IsProbabilityMeasure P ∧ P ≪ volume

/-- Definitional unfolding of `IsLebesgueContLaw`. -/
theorem isLebesgueContLaw_def {E : Type*} [MeasureSpace E] :
    IsLebesgueContLaw (E := E) = fun P ↦ IsProbabilityMeasure P ∧ P ≪ volume := rfl

/-- Characterization of `IsLebesgueContLaw`. -/
@[grind =]
theorem isLebesgueContLaw_iff {E : Type*} [MeasureSpace E] (P : Measure E) :
    IsLebesgueContLaw P ↔ IsProbabilityMeasure P ∧ P ≪ volume := Iff.rfl

/-- Extract `IsProbabilityMeasure` from `IsLebesgueContLaw`. -/
theorem IsLebesgueContLaw.isProbabilityMeasure {E : Type*} [MeasureSpace E]
    {P : Measure E} (h : IsLebesgueContLaw P) : IsProbabilityMeasure P := h.1

/-- Extract `P ≪ volume` from `IsLebesgueContLaw`. -/
theorem IsLebesgueContLaw.absolutelyContinuous {E : Type*} [MeasureSpace E]
    {P : Measure E} (h : IsLebesgueContLaw P) : P ≪ volume := h.2

end Definitions

section FactorizedDensity

private def unitBox (a b : ℝ) (d : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ ↦ Ico a b

private lemma measurableSet_unitBox (a b : ℝ) (d : ℕ) : MeasurableSet (unitBox a b d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_unitBox {a b : ℝ} (hab : a ≤ b) (d : ℕ) :
    volume (unitBox a b d) = ENNReal.ofReal ((b - a) ^ d) := by
  rw [unitBox, Real.volume_pi_Ico]; simp [ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

private lemma volume_prod₃ {𝒳 𝒴 𝒵 : Type*} [MeasureSpace 𝒳] [MeasureSpace 𝒴] [MeasureSpace 𝒵]
    [SigmaFinite (volume : Measure 𝒴)] [SigmaFinite (volume : Measure 𝒵)]
    (S : Set 𝒳) (T : Set 𝒴) (U : Set 𝒵) :
    volume (S ×ˢ T ×ˢ U) = volume S * (volume T * volume U) := by
  change ((volume : Measure 𝒳).prod ((volume : Measure 𝒴).prod (volume : Measure 𝒵)))
    (S ×ˢ T ×ˢ U) = _; rw [Measure.prod_prod, Measure.prod_prod]

private lemma measurable_setLIntegral_uncurry {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] {f : 𝒵 → α → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    {S : Set α} (hS : MeasurableSet S) : Measurable fun z : 𝒵 ↦ ∫⁻ x in S, f z x ∂volume := by
  have h : (fun z ↦ ∫⁻ x in S, f z x ∂volume) =
      fun z ↦ ∫⁻ x, (univ ×ˢ S).indicator (Function.uncurry f) (z, x) ∂volume := by
    ext z; rw [← lintegral_indicator hS]; congr 1 with x; by_cases hx : x ∈ S <;> simp [hx]
  exact h ▸ (hf.indicator (MeasurableSet.univ.prod hS)).lintegral_prod_right'

private lemma measure_withDensity_factorized_prod₃ {𝒳 𝒴 𝒵 : Type*} [MeasureSpace 𝒳]
    [MeasureSpace 𝒴] [MeasureSpace 𝒵] [SigmaFinite (volume : Measure 𝒳)]
    [SigmaFinite (volume : Measure 𝒴)] [SigmaFinite (volume : Measure 𝒵)] {rn : 𝒵 → ℝ≥0∞}
    {un : 𝒵 → 𝒳 → ℝ≥0∞} {vn : 𝒵 → 𝒴 → ℝ≥0∞} (hrn : Measurable rn)
    (hun : Measurable (Function.uncurry un)) (hvn : Measurable (Function.uncurry vn))
    {S : Set 𝒳} {T : Set 𝒴} {U : Set 𝒵} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hU : MeasurableSet U) :
    (volume.withDensity fun w : 𝒳 × 𝒴 × 𝒵 ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1)
      (S ×ˢ T ×ˢ U) = ∫⁻ z in U, rn z * (∫⁻ x in S, un z x) * (∫⁻ y in T, vn z y) := by
  have hm : Measurable fun w : 𝒳 × 𝒴 × 𝒵 ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1 :=
    ((hrn.comp measurable_snd.snd).mul (hun.comp (measurable_snd.snd.prodMk measurable_fst))).mul
      (hvn.comp (measurable_snd.snd.prodMk measurable_snd.fst))
  rw [withDensity_apply _ (hS.prod (hT.prod hU)), show (volume : Measure (𝒳 × 𝒴 × 𝒵)) =
    (volume : Measure 𝒳).prod ((volume : Measure 𝒴).prod (volume : Measure 𝒵)) from rfl,
    setLIntegral_prod_symm _ hm.aemeasurable]
  have hX : ∀ p : 𝒴 × 𝒵, (∫⁻ x in S, rn p.2 * un p.2 x * vn p.2 p.1) =
      rn p.2 * (∫⁻ x in S, un p.2 x) * vn p.2 p.1 := fun ⟨y, z⟩ ↦ by
    change (∫⁻ x in S, (fun x ↦ rn z * un z x * vn z y) x) = _
    rw [show (fun x ↦ rn z * un z x * vn z y) = fun x ↦ (rn z * vn z y) * un z x from
      funext fun _ ↦ by ring, lintegral_const_mul _ hun.of_uncurry_left]; ring
  simp_rw [hX]
  have hmY : Measurable fun p : 𝒴 × 𝒵 ↦ rn p.2 * (∫⁻ x in S, un p.2 x) * vn p.2 p.1 :=
    ((hrn.mul (measurable_setLIntegral_uncurry hun hS)).comp measurable_snd).mul
      (hvn.comp measurable_swap)
  rw [setLIntegral_prod_symm _ hmY.aemeasurable]
  refine setLIntegral_congr_fun hU fun z _ ↦ ?_
  change (∫⁻ y in T, (rn z * ∫⁻ x in S, un z x) * vn z y) = _
  exact lintegral_const_mul _ hvn.of_uncurry_left

/-- A factorized measurable density `rn z * un z x * vn z y` with normalized marginals defines a
reference-absolutely-continuous, conditionally independent probability law on `𝒳 × 𝒴 × 𝒵`. -/
theorem isLebesgueContLaw_and_isCondIndepLaw_withDensity_factorized {𝒳 𝒴 𝒵 : Type*}
    [MeasureSpace 𝒳] [MeasureSpace 𝒴] [MeasureSpace 𝒵] [SigmaFinite (volume : Measure 𝒳)]
    [SigmaFinite (volume : Measure 𝒴)] [SigmaFinite (volume : Measure 𝒵)] [StandardBorelSpace 𝒳]
    [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒵] {rn : 𝒵 → ℝ≥0∞} {un : 𝒵 → 𝒳 → ℝ≥0∞}
    {vn : 𝒵 → 𝒴 → ℝ≥0∞} (hrn : Measurable rn) (hun : Measurable (Function.uncurry un))
    (hvn : Measurable (Function.uncurry vn)) (hrn_int : ∫⁻ z, rn z ∂volume = 1)
    (hun_int : ∀ z, ∫⁻ x, un z x ∂volume = 1) (hvn_int : ∀ z, ∫⁻ y, vn z y ∂volume = 1) :
    IsLebesgueContLaw
        (volume.withDensity fun w : 𝒳 × 𝒴 × 𝒵 ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1) ∧
      IsCondIndepLaw
        (volume.withDensity fun w : 𝒳 × 𝒴 × 𝒵 ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1) := by
  let Q : Measure (𝒳 × 𝒴 × 𝒵) :=
    volume.withDensity fun w ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1
  have hm' := Measurable.comap_le (measurable_snd.snd : Measurable fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2)
  have hqn_m : Measurable fun w : 𝒳 × 𝒴 × 𝒵 ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1 :=
    ((hrn.comp measurable_snd.snd).mul (hun.comp (measurable_snd.snd.prodMk measurable_fst))).mul
      (hvn.comp (measurable_snd.snd.prodMk measurable_snd.fst))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [show (univ : Set (𝒳 × 𝒴 × 𝒵)) = univ ×ˢ univ ×ˢ univ by ext ⟨x, y, z⟩; simp,
      measure_withDensity_factorized_prod₃ hrn hun hvn .univ .univ .univ]
    simp [hun_int, hvn_int, hrn_int]⟩
  have : IsFiniteMeasure (Q.trim hm') := isFiniteMeasure_trim hm'
  refine ⟨⟨hQ_prob, withDensity_absolutelyContinuous _ _⟩, ⟨hQ_prob, ?_⟩⟩
  have ce_rect : ∀ {S : Set 𝒳} {T : Set 𝒴}, MeasurableSet S → MeasurableSet T →
      (fun w : 𝒳 × 𝒴 × 𝒵 ↦ (∫⁻ x in S, un w.2.2 x).toReal * (∫⁻ y in T, vn w.2.2 y).toReal) =ᵐ[Q]
      Q[((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.1) ⁻¹' S ∩ (fun w ↦ w.2.1) ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun w ↦ w.2.2) inferInstance] := fun {S T} hS hT ↦ by
    have hα : ∀ z, ∫⁻ x in S, un z x ≤ 1 := fun z ↦
      (lintegral_mono_set (subset_univ S)).trans_eq (by rw [Measure.restrict_univ, hun_int])
    have hβ : ∀ z, ∫⁻ y in T, vn z y ≤ 1 := fun z ↦
      (lintegral_mono_set (subset_univ T)).trans_eq (by rw [Measure.restrict_univ, hvn_int])
    let g : 𝒳 × 𝒴 × 𝒵 → ℝ := fun w ↦
      (∫⁻ x in S, un w.2.2 x).toReal * (∫⁻ y in T, vn w.2.2 y).toReal
    have hg_m' : Measurable[MeasurableSpace.comap (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) inferInstance] g :=
      ((measurable_setLIntegral_uncurry hun hS).ennreal_toReal.comp (comap_measurable _)).mul
        ((measurable_setLIntegral_uncurry hvn hT).ennreal_toReal.comp (comap_measurable _))
    have hg_int : Integrable g Q := Integrable.of_bound (hg_m'.mono hm' le_rfl).aestronglyMeasurable
      1 (ae_of_all Q fun w ↦ by
        have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (hα w.2.2)
        have h2 := ENNReal.toReal_mono ENNReal.one_ne_top (hβ w.2.2)
        simp only [ENNReal.toReal_one] at h1 h2
        rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ x in S, un w.2.2 x),
          ENNReal.toReal_nonneg (a := ∫⁻ y in T, vn w.2.2 y)])
    have hA : MeasurableSet ((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.1) ⁻¹' S ∩ (fun w ↦ w.2.1) ⁻¹' T) :=
      (hS.preimage measurable_fst).inter (hT.preimage measurable_snd.fst)
    refine ae_eq_condExp_of_forall_setIntegral_eq hm'
      ((integrable_indicator_iff hA).mpr integrableOn_const) (fun _ _ _ ↦ hg_int.integrableOn)
      (fun E ⟨U, hU, hEU⟩ _ ↦ ?_) hg_m'.stronglyMeasurable.aestronglyMeasurable
    subst hEU
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      show ((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) ⁻¹' U) ∩
        ((fun w ↦ w.1) ⁻¹' S ∩ (fun w ↦ w.2.1) ⁻¹' T) = S ×ˢ T ×ˢ U by ext ⟨x, y, z⟩; simp; tauto,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (hg_m'.mono hm' le_rfl).aestronglyMeasurable.restrict]
    congr 1
    rw [show ((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) ⁻¹' U) = univ ×ˢ univ ×ˢ U by ext ⟨x, y, z⟩; simp,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hqn_m (hg_m'.mono hm' le_rfl).ennreal_ofReal
        (MeasurableSet.univ.prod (MeasurableSet.univ.prod hU))]
    let rn' : 𝒵 → ℝ≥0∞ := fun z ↦ rn z * (∫⁻ x in S, un z x) * (∫⁻ y in T, vn z y)
    have hrn' : Measurable rn' := (hrn.mul (measurable_setLIntegral_uncurry hun hS)).mul
      (measurable_setLIntegral_uncurry hvn hT)
    have h_prod : ∀ w : 𝒳 × 𝒴 × 𝒵,
        ((fun w : 𝒳 × 𝒴 × 𝒵 ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1) *
          fun w ↦ ENNReal.ofReal (g w)) w = rn' w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1 := fun w ↦ by
      simp only [Pi.mul_apply, g, rn']; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((hα w.2.2).trans_lt ENNReal.one_lt_top).ne,
        ENNReal.ofReal_toReal ((hβ w.2.2).trans_lt ENNReal.one_lt_top).ne]; ring
    simp_rw [h_prod]
    rw [← withDensity_apply _ (MeasurableSet.univ.prod (MeasurableSet.univ.prod hU)),
      measure_withDensity_factorized_prod₃ hrn' hun hvn .univ .univ hU,
      measure_withDensity_factorized_prod₃ hrn hun hvn hS hT hU]
    simp [rn', hun_int, hvn_int]
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst]
  intro S T hS hT
  have hS1 := (ce_rect hS .univ).symm; have h1T := (ce_rect .univ hT).symm
  simp only [preimage_univ, inter_univ, univ_inter, Measure.restrict_univ, hun_int, hvn_int,
    ENNReal.toReal_one, mul_one, one_mul] at hS1 h1T
  filter_upwards [(ce_rect hS hT).symm, hS1, h1T] with w hwST hwS hwT
  change _ = Q[((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun w ↦ w.2.2) inferInstance] w *
    Q[((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.1) ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun w ↦ w.2.2) inferInstance] w
  rw [hwST, hwS, hwT]

/-- Non-vacuity of the null model on `(Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)`. -/
theorem exists_isLebesgueContLaw_and_isCondIndepLaw (dX dY dZ : ℕ) :
    ∃ Q : Measure ((Fin dX → ℝ) × (Fin dY → ℝ) × (Fin dZ → ℝ)),
      IsLebesgueContLaw Q ∧ IsCondIndepLaw Q := by
  let rn : (Fin dZ → ℝ) → ℝ≥0∞ := (unitBox 0 1 dZ).indicator 1
  let un : (Fin dZ → ℝ) → (Fin dX → ℝ) → ℝ≥0∞ := fun _ x ↦ (unitBox 0 1 dX).indicator 1 x
  let vn : (Fin dZ → ℝ) → (Fin dY → ℝ) → ℝ≥0∞ := fun _ y ↦ (unitBox 0 1 dY).indicator 1 y
  have h1 : ∀ d, ∫⁻ x : Fin d → ℝ, (unitBox 0 1 d).indicator 1 x ∂volume = 1 := fun d ↦ by
    rw [lintegral_indicator_one (measurableSet_unitBox 0 1 d), volume_unitBox zero_le_one]; simp
  refine ⟨volume.withDensity fun w ↦ rn w.2.2 * un w.2.2 w.1 * vn w.2.2 w.2.1, ?_⟩
  exact isLebesgueContLaw_and_isCondIndepLaw_withDensity_factorized
    (measurable_const.indicator (measurableSet_unitBox 0 1 dZ))
    ((measurable_const.indicator (measurableSet_unitBox 0 1 dX)).comp measurable_snd)
    ((measurable_const.indicator (measurableSet_unitBox 0 1 dY)).comp measurable_snd)
    (h1 dZ) (fun _ ↦ h1 dX) (fun _ ↦ h1 dY)

end FactorizedDensity

section CheckerboardWitnesses

private abbrev CheckerSpace (dZ : ℕ) := (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin dZ → ℝ)

private lemma disjoint_halfBoxes : Disjoint (unitBox 0 (1 / 2) 1) (unitBox (1 / 2) 1 1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [(h1 0 (mem_univ _)).2, (h2 0 (mem_univ _)).1]

private def checkerLaw (dZ : ℕ) : Measure (CheckerSpace dZ) :=
  volume.withDensity (((unitBox 0 (1 / 2) 1 ×ˢ unitBox 0 (1 / 2) 1 ×ˢ unitBox 0 1 dZ) ∪
    (unitBox (1 / 2) 1 1 ×ˢ unitBox (1 / 2) 1 1 ×ˢ unitBox 0 1 dZ)).indicator fun _ ↦ (2 : ℝ≥0∞))

private lemma checkerLaw_rect (dZ : ℕ) {S T : Set (Fin 1 → ℝ)} {U : Set (Fin dZ → ℝ)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hU : MeasurableSet U) :
    checkerLaw dZ (S ×ˢ T ×ˢ U) =
      2 * (volume (S ∩ unitBox 0 (1 / 2) 1) *
          (volume (T ∩ unitBox 0 (1 / 2) 1) * volume (U ∩ unitBox 0 1 dZ)) +
        volume (S ∩ unitBox (1 / 2) 1 1) *
          (volume (T ∩ unitBox (1 / 2) 1 1) * volume (U ∩ unitBox 0 1 dZ))) := by
  have hmL := measurableSet_unitBox 0 (1 / 2) 1
  have hmH := measurableSet_unitBox (1 / 2) 1 1; have hmU := measurableSet_unitBox 0 1 dZ
  have hmC := (hmL.prod (hmL.prod hmU)).union (hmH.prod (hmH.prod hmU))
  rw [checkerLaw, withDensity_apply _ (hS.prod (hT.prod hU)), lintegral_indicator hmC,
    lintegral_const, Measure.restrict_apply .univ, univ_inter, Measure.restrict_apply hmC]
  have hinter : ((unitBox 0 (1 / 2) 1 ×ˢ unitBox 0 (1 / 2) 1 ×ˢ unitBox 0 1 dZ) ∪
      (unitBox (1 / 2) 1 1 ×ˢ unitBox (1 / 2) 1 1 ×ˢ unitBox 0 1 dZ)) ∩ (S ×ˢ T ×ˢ U) =
      ((S ∩ unitBox 0 (1 / 2) 1) ×ˢ (T ∩ unitBox 0 (1 / 2) 1) ×ˢ (U ∩ unitBox 0 1 dZ)) ∪
        ((S ∩ unitBox (1 / 2) 1 1) ×ˢ (T ∩ unitBox (1 / 2) 1 1) ×ˢ (U ∩ unitBox 0 1 dZ)) := by
    ext ⟨x, y, z⟩; simp only [mem_inter_iff, mem_union, mem_prod]; tauto
  have hdisj : Disjoint
      ((S ∩ unitBox 0 (1 / 2) 1) ×ˢ (T ∩ unitBox 0 (1 / 2) 1) ×ˢ (U ∩ unitBox 0 1 dZ))
      ((S ∩ unitBox (1 / 2) 1 1) ×ˢ (T ∩ unitBox (1 / 2) 1 1) ×ˢ (U ∩ unitBox 0 1 dZ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp disjoint_halfBoxes h1.1.2 h2.1.2
  rw [hinter, measure_union hdisj ((hS.inter hmH).prod ((hT.inter hmH).prod (hU.inter hmU))),
    volume_prod₃, volume_prod₃]

private lemma two_mul_ofReal_half_sq :
    (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; norm_num

private lemma isLebesgueContLaw_checkerLaw (dZ : ℕ) : IsLebesgueContLaw (checkerLaw dZ) ∧
    ∀ {U : Set (Fin dZ → ℝ)}, MeasurableSet U →
      checkerLaw dZ (univ ×ˢ univ ×ˢ U) = volume (U ∩ unitBox 0 1 dZ) := by
  have hZ : ∀ {U : Set (Fin dZ → ℝ)}, MeasurableSet U →
      checkerLaw dZ (univ ×ˢ univ ×ˢ U) = volume (U ∩ unitBox 0 1 dZ) := fun {U} hU ↦ by
    rw [checkerLaw_rect dZ .univ .univ hU]
    simp only [univ_inter, volume_unitBox (by norm_num : (0 : ℝ) ≤ 1 / 2),
      volume_unitBox (by norm_num : (1 / 2 : ℝ) ≤ 1), pow_one, sub_zero,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    rw [show ∀ a b : ℝ≥0∞, 2 * (a * (a * b) + a * (a * b)) =
        (2 * a * a + 2 * a * a) * b from fun _ _ ↦ by ring,
      two_mul_ofReal_half_sq, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  refine ⟨⟨⟨?_⟩, withDensity_absolutelyContinuous _ _⟩, hZ⟩
  rw [show (univ : Set (CheckerSpace dZ)) = univ ×ˢ univ ×ˢ univ by ext ⟨x, y, z⟩; simp,
    hZ .univ, univ_inter, volume_unitBox zero_le_one]; simp

/-- Non-vacuity of the alternative model on `(Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)`. -/
theorem exists_isLebesgueContLaw_and_not_isCondIndepLaw :
    ∃ P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      IsLebesgueContLaw P ∧ ¬ IsCondIndepLaw P := by
  let P := checkerLaw 1; obtain ⟨hP_ac, hP_Z⟩ := isLebesgueContLaw_checkerLaw 1
  have : IsProbabilityMeasure P := hP_ac.1
  refine ⟨P, hP_ac, fun hCI ↦ ?_⟩
  have hm' := Measurable.comap_le (measurable_snd.snd : Measurable fun w : CheckerSpace 1 ↦ w.2.2)
  have : IsFiniteMeasure (P.trim hm') := isFiniteMeasure_trim hm'
  have ce_half : ∀ {A : Set (CheckerSpace 1)}, MeasurableSet A →
      (∀ {U : Set (Fin 1 → ℝ)}, MeasurableSet U →
        P (((fun w ↦ w.2.2) ⁻¹' U) ∩ A) = ENNReal.ofReal (1 / 2) * volume (U ∩ unitBox 0 1 1)) →
      (fun _ ↦ (1 / 2 : ℝ)) =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun w ↦ w.2.2) inferInstance] := fun {A} hA hPA ↦ by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm'
      ((integrable_indicator_iff hA).mpr integrableOn_const) (fun _ _ _ ↦ integrableOn_const)
      (fun E ⟨U, hU, hEU⟩ _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable
    subst hEU
    rw [setIntegral_const, smul_eq_mul, setIntegral_indicator hA, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Measure.real, hPA hU,
      show ((fun w : CheckerSpace 1 ↦ w.2.2) ⁻¹' U) = univ ×ˢ univ ×ˢ U by ext ⟨x, y, z⟩; simp,
      hP_Z hU, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hLH := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst).mp
    hCI.condIndepFun (unitBox 0 (1 / 2) 1) (unitBox (1 / 2) 1 1)
    (measurableSet_unitBox _ _ _) (measurableSet_unitBox _ _ _)
  have hL := ce_half ((measurableSet_unitBox _ _ _).preimage measurable_fst) fun {U} hU ↦ by
    rw [show ((fun w : CheckerSpace 1 ↦ w.2.2) ⁻¹' U) ∩ ((fun w ↦ w.1) ⁻¹' unitBox 0 (1 / 2) 1) =
        unitBox 0 (1 / 2) 1 ×ˢ univ ×ˢ U by ext ⟨x, y, z⟩; simp [and_comm],
      checkerLaw_rect 1 (measurableSet_unitBox _ _ _) .univ hU, inter_self, univ_inter,
      disjoint_halfBoxes.inter_eq, measure_empty, zero_mul, add_zero,
      volume_unitBox (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_one, sub_zero, ← mul_assoc, ← mul_assoc,
      two_mul_ofReal_half_sq]
  have hH := ce_half ((measurableSet_unitBox _ _ _).preimage measurable_snd.fst) fun {U} hU ↦ by
    rw [show ((fun w : CheckerSpace 1 ↦ w.2.2) ⁻¹' U) ∩ ((fun w ↦ w.2.1) ⁻¹' unitBox (1 / 2) 1 1) =
        univ ×ˢ unitBox (1 / 2) 1 1 ×ˢ U by ext ⟨x, y, z⟩; simp [and_comm],
      checkerLaw_rect 1 .univ (measurableSet_unitBox _ _ _) hU,
      inter_comm (unitBox (1 / 2) 1 1) (unitBox 0 (1 / 2) 1), disjoint_halfBoxes.inter_eq]
    simp only [univ_inter, inter_self, measure_empty, zero_mul, mul_zero, zero_add]
    rw [volume_unitBox (by norm_num : (1 / 2 : ℝ) ≤ 1), pow_one,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_assoc, ← mul_assoc, two_mul_ofReal_half_sq]
  have h0 : P.real (((fun w : CheckerSpace 1 ↦ w.1) ⁻¹' unitBox 0 (1 / 2) 1) ∩
      ((fun w ↦ w.2.1) ⁻¹' unitBox (1 / 2) 1 1)) = 0 := by
    rw [measureReal_def, show ((fun w : CheckerSpace 1 ↦ w.1) ⁻¹' unitBox 0 (1 / 2) 1) ∩
        ((fun w ↦ w.2.1) ⁻¹' unitBox (1 / 2) 1 1) =
        unitBox 0 (1 / 2) 1 ×ˢ unitBox (1 / 2) 1 1 ×ˢ univ by ext ⟨x, y, z⟩; simp,
      checkerLaw_rect 1 (measurableSet_unitBox _ _ _) (measurableSet_unitBox _ _ _) .univ,
      inter_comm (unitBox (1 / 2) 1 1) (unitBox 0 (1 / 2) 1), disjoint_halfBoxes.inter_eq]; simp
  have hint := integral_congr_ae (hLH.trans (by
    filter_upwards [hL, hH] with w hwL hwH; rw [← hwL, ← hwH]))
  rw [integral_condExp hm', integral_indicator (((measurableSet_unitBox _ _ _).preimage
    measurable_fst).inter ((measurableSet_unitBox _ _ _).preimage measurable_snd.fst)),
    setIntegral_const, smul_eq_mul, mul_one, h0, integral_const, probReal_univ, one_smul] at hint
  norm_num at hint

private lemma measureReal_rect_dim_zero {Q : Measure (CheckerSpace 0)} (hQ : IsCondIndepLaw Q)
    {S T : Set (Fin 1 → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Q.real (S ×ˢ T ×ˢ univ) = Q.real (S ×ˢ univ ×ˢ univ) * Q.real (univ ×ˢ T ×ˢ univ) := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hm'_bot : MeasurableSpace.comap (fun w : CheckerSpace 0 ↦ w.2.2) inferInstance = ⊥ :=
    eq_bot_iff.mpr fun s ⟨U, _, hs⟩ ↦ hs ▸ by
      by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ U
      · have huniv : (fun w : CheckerSpace 0 ↦ w.2.2) ⁻¹' U = univ :=
          eq_univ_of_forall fun w ↦ by simpa [Subsingleton.elim w.2.2 Fin.elim0] using h0
        rw [huniv]; exact @MeasurableSet.univ _ ⊥
      · have hempty : (fun w : CheckerSpace 0 ↦ w.2.2) ⁻¹' U = ∅ :=
          eq_empty_of_forall_notMem fun w hw ↦ h0 (by
            simpa [Subsingleton.elim w.2.2 Fin.elim0] using hw)
        rw [hempty]; exact @MeasurableSet.empty _ ⊥
  have ce_const : ∀ {A : Set (CheckerSpace 0)}, MeasurableSet A →
      Q[A.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun w ↦ w.2.2) inferInstance] = fun _ ↦ Q.real A := fun {A} hA ↦ by
    rw [hm'_bot, condExp_bot, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hae := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst).mp
    hQ.condIndepFun S T hS hT
  rw [ce_const ((hS.preimage measurable_fst).inter (hT.preimage measurable_snd.fst)),
    ce_const (hS.preimage measurable_fst), ce_const (hT.preimage measurable_snd.fst)] at hae
  have hint := integral_congr_ae hae
  rw [show ((fun w : CheckerSpace 0 ↦ w.1) ⁻¹' S ∩ (fun w ↦ w.2.1) ⁻¹' T) = S ×ˢ T ×ˢ univ by
      ext ⟨x, y, z⟩; simp,
    show ((fun w : CheckerSpace 0 ↦ w.1) ⁻¹' S) = S ×ˢ univ ×ˢ univ by ext ⟨x, y, z⟩; simp,
    show ((fun w : CheckerSpace 0 ↦ w.2.1) ⁻¹' T) = univ ×ˢ T ×ˢ univ by ext ⟨x, y, z⟩; simp]
    at hint
  simpa [probReal_univ] using hint

/-- Unconditional-independence separation at `dZ = 0` and sample size `n = 2`: there exist a
level `α ∈ (0, 1)` (witnessed by `α = 1 / 8`), a measurable `[0, 1]`-valued test, and a
Lebesgue-continuous dependent law whose power strictly exceeds the test's size over all
Lebesgue-continuous conditionally independent laws. -/
theorem exists_test_power_gt_level_dim_zero :
    ∃ (α : ℝ) (φ : (Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ)) → ℝ)
      (P : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ))),
      α ∈ Ioo (0 : ℝ) 1 ∧ Measurable φ ∧ (∀ ω, φ ω ∈ Icc (0 : ℝ) 1) ∧
      (∀ Q : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ)),
        IsLebesgueContLaw Q ∧ IsCondIndepLaw Q →
          ∫ ω, φ ω ∂(Measure.pi fun _ : Fin 2 ↦ Q) ≤ α) ∧
      IsLebesgueContLaw P ∧ ¬ IsCondIndepLaw P ∧
      α < ∫ ω, φ ω ∂(Measure.pi fun _ : Fin 2 ↦ P) := by
  let L := unitBox 0 (1 / 2) 1; have hL : MeasurableSet L := measurableSet_unitBox _ _ _
  let R₀ : Set (CheckerSpace 0) := L ×ˢ L ×ˢ univ; let R₁ : Set (CheckerSpace 0) := Lᶜ ×ˢ Lᶜ ×ˢ univ
  let E : Set (Fin 2 → CheckerSpace 0) := univ.pi ![R₀, R₁]
  have hE : MeasurableSet E := MeasurableSet.univ_pi (Fin.forall_fin_two.mpr
    ⟨hL.prod (hL.prod .univ), hL.compl.prod (hL.compl.prod .univ)⟩)
  let φ : (Fin 2 → CheckerSpace 0) → ℝ := E.indicator fun _ ↦ 1
  let P := checkerLaw 0; have hP_ac := (isLebesgueContLaw_checkerLaw 0).1
  have : IsProbabilityMeasure P := hP_ac.1
  have hnull : ∀ Q : Measure (CheckerSpace 0), IsLebesgueContLaw Q ∧ IsCondIndepLaw Q →
      ∫ ω, φ ω ∂(Measure.pi fun _ : Fin 2 ↦ Q) ≤ 1 / 8 := fun Q ⟨_, hQ_ci⟩ ↦ by
    have : IsProbabilityMeasure Q := hQ_ci.isProbabilityMeasure
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_mul, ← measureReal_def,
      R₀, R₁, measureReal_rect_dim_zero hQ_ci hL hL,
      measureReal_rect_dim_zero hQ_ci hL.compl hL.compl]
    have hp : Q.real (Lᶜ ×ˢ univ ×ˢ univ) = 1 - Q.real (L ×ˢ univ ×ˢ univ) := by
      rw [show (Lᶜ ×ˢ (univ : Set (Fin 1 → ℝ)) ×ˢ (univ : Set (Fin 0 → ℝ))) =
        (L ×ˢ univ ×ˢ univ)ᶜ by ext ⟨x, y, z⟩; simp,
        measureReal_compl (hL.prod (MeasurableSet.univ.prod .univ)), probReal_univ]
    have hq : Q.real (univ ×ˢ Lᶜ ×ˢ univ) = 1 - Q.real (univ ×ˢ L ×ˢ univ) := by
      rw [show ((univ : Set (Fin 1 → ℝ)) ×ˢ Lᶜ ×ˢ (univ : Set (Fin 0 → ℝ))) =
        (univ ×ˢ L ×ˢ univ)ᶜ by ext ⟨x, y, z⟩; simp,
        measureReal_compl (MeasurableSet.univ.prod (hL.prod .univ)), probReal_univ]
    rw [hp, hq]
    nlinarith [sq_nonneg (Q.real (L ×ˢ univ ×ˢ univ) - 1 / 2),
      sq_nonneg (Q.real (univ ×ˢ L ×ˢ univ) - 1 / 2),
      mul_nonneg (measureReal_nonneg (μ := Q) (s := L ×ˢ univ ×ˢ univ))
        (hp ▸ measureReal_nonneg (μ := Q) (s := Lᶜ ×ˢ univ ×ˢ univ)),
      mul_nonneg (measureReal_nonneg (μ := Q) (s := univ ×ˢ L ×ˢ univ))
        (hq ▸ measureReal_nonneg (μ := Q) (s := univ ×ˢ Lᶜ ×ˢ univ))]
  have halt : (1 / 8 : ℝ) < ∫ ω, φ ω ∂(Measure.pi fun _ : Fin 2 ↦ P) := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_mul, ← measureReal_def]
    have hPR₀ : P.real R₀ = 1 / 2 := by
      rw [measureReal_def, checkerLaw_rect 0 hL hL .univ]
      dsimp only [L]; rw [inter_self, univ_inter, disjoint_halfBoxes.inter_eq, measure_empty,
        zero_mul, add_zero, volume_unitBox (by norm_num : (0 : ℝ) ≤ 1 / 2),
        volume_unitBox zero_le_one, pow_one, sub_zero, pow_zero, ENNReal.ofReal_one, mul_one,
        ← mul_assoc, two_mul_ofReal_half_sq, ENNReal.toReal_ofReal (by positivity)]
    have hPR₁ : (1 / 2 : ℝ) ≤ P.real R₁ := by
      have hsub : unitBox (1 / 2) 1 1 ×ˢ unitBox (1 / 2) 1 1 ×ˢ (univ : Set (Fin 0 → ℝ)) ⊆ R₁ :=
        fun ⟨_, _, _⟩ h ↦ ⟨Set.disjoint_right.mp disjoint_halfBoxes h.1,
          Set.disjoint_right.mp disjoint_halfBoxes h.2.1, trivial⟩
      have hm : P (unitBox (1 / 2) 1 1 ×ˢ unitBox (1 / 2) 1 1 ×ˢ univ) =
          ENNReal.ofReal (1 / 2) := by
        rw [checkerLaw_rect 0 (measurableSet_unitBox _ _ _) (measurableSet_unitBox _ _ _) .univ,
          inter_comm (unitBox (1 / 2) 1 1) (unitBox 0 (1 / 2) 1), disjoint_halfBoxes.inter_eq,
          inter_self, univ_inter, measure_empty, zero_mul, zero_add,
          volume_unitBox (by norm_num : (1 / 2 : ℝ) ≤ 1), volume_unitBox zero_le_one, pow_one,
          pow_zero, ENNReal.ofReal_one, mul_one,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_assoc, two_mul_ofReal_half_sq]
      have hle := ENNReal.toReal_mono (measure_ne_top _ _) (hm ▸ measure_mono hsub)
      rwa [ENNReal.toReal_ofReal (by positivity)] at hle
    nlinarith
  exact ⟨1 / 8, φ, P, by norm_num, measurable_const.indicator hE,
    fun ω ↦ by by_cases hω : ω ∈ E <;> simp [φ, hω], hnull, hP_ac,
    fun hCI ↦ halt.not_ge (hnull P ⟨hP_ac, hCI⟩), halt⟩

end CheckerboardWitnesses

end

end ProbabilityTheory
