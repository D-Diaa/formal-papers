module

public import PaperLib.Probability.PointProcess.MehlerCommutation
public import PaperLib.Probability.PointProcess.PoissonSobolevDensity

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Mehler Representation and $L^p$ Difference Bounds for the Poisson Pseudo-Inverse OU Operator

Establishes the Mehler semigroup integral representation of `-poissonPseudoInvOU Λ F`, its first-
and second-order add-one difference commutations (`addOneDiff`, `addTwoDiff`), and `L^p`
contraction bounds for `1 ≤ p < ∞` under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.neg_poissonPseudoInvOU_ae_eq_integral`
* `PaperLib.ProbabilityTheory.addOneDiff_poissonPseudoInvOU_ae_eq_integral`
* `PaperLib.ProbabilityTheory.addTwoDiff_poissonPseudoInvOU_ae_eq_integral`
* `PaperLib.ProbabilityTheory.eLpNorm_addOneDiff_poissonPseudoInvOU_le`
* `PaperLib.ProbabilityTheory.eLpNorm_addTwoDiff_poissonPseudoInvOU_le`
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace _root_.ProbabilityTheory RealInnerProductSpace
  Topology

namespace PaperLib.ProbabilityTheory

section MehlerInverse

variable {X : Type*} [MeasurableSpace X]

private lemma isProbabilityMeasure_unitIoc :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

private lemma measurable_integral_Ioc {α : Type*} [MeasurableSpace α] {f : ℝ → α → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ ∫ u in Ioc (0 : ℝ) 1, f u a := by
  let _ := isProbabilityMeasure_unitIoc
  exact (hf.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

private lemma l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {F G : Lp ℝ 2 ν} (hF : (F : α → ℝ) =ᵐ[ν] f) (hG : (G : α → ℝ) =ᵐ[ν] g) :
    inner ℝ F G = ∫ a, g a * f a ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with a ha hb
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ha, hb]

private lemma minkowski_Ioc_eLpNorm_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] {g : ℝ → α → ℝ} (hg : Measurable (Function.uncurry g))
    {b : ℝ → ℝ≥0∞} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hbd : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), eLpNorm (g u) p ν ≤ b u) :
    eLpNorm (fun a ↦ ∫ u in Ioc (0 : ℝ) 1, g u a) p ν ≤ ∫⁻ u in Ioc (0 : ℝ) 1, b u := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr_ge : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  have hGm : Measurable fun a ↦ ∫ u, g u a ∂νI := measurable_integral_Ioc hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hGm.aestronglyMeasurable]
  have h1 : (∫⁻ a, ‖∫ u, g u a ∂νI‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤
      (∫⁻ a, (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
    ENNReal.rpow_le_rpow
      (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _)
        hpr_pos.le)
      (one_div_pos.mpr hpr_pos).le
  have hmink : (∫⁻ a, (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤
      ∫⁻ u, (∫⁻ a, ‖g u a‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ∂νI :=
    TauCeti.lintegral_Lp_lintegral_le (μ := ν) (ν := νI) (f := fun a u ↦ ‖g u a‖ₑ)
      (hg.comp measurable_swap).eNorm.aemeasurable hpr_ge
  have h_eq : ∀ u : ℝ, (∫⁻ a, ‖g u a‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) = eLpNorm (g u) p ν :=
    fun u ↦ (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  refine h1.trans (hmink.trans ?_)
  simp_rw [h_eq]
  exact lintegral_mono_ae hbd

private lemma ae_integrable_Ioc_of_eLpNorm_two_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] {g : ℝ → α → ℝ} (hg : Measurable (Function.uncurry g))
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hbd : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), eLpNorm (g u) 2 ν ≤ C) :
    ∀ᵐ a ∂ν, Integrable (fun u ↦ g u a) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hmink : (∫⁻ a, (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ≤
      ∫⁻ u, (∫⁻ a, ‖g u a‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ∂νI :=
    TauCeti.lintegral_Lp_lintegral_le (μ := ν) (ν := νI) (f := fun a u ↦ ‖g u a‖ₑ)
      (hg.comp measurable_swap).eNorm.aemeasurable (by norm_num)
  have h_eq : ∀ u : ℝ, (∫⁻ a, ‖g u a‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = eLpNorm (g u) 2 ν :=
    fun u ↦ (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  have hrhs_le : ∫⁻ u, (∫⁻ a, ‖g u a‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ∂νI ≤ C := by
    simp_rw [h_eq]
    calc ∫⁻ u, eLpNorm (g u) 2 ν ∂νI ≤ ∫⁻ _u, C ∂νI := lintegral_mono_ae hbd
      _ = C := by simp
  have hlt_top : ∫⁻ a, (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ (2 : ℝ) ∂ν < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp (hmink.trans_lt (hrhs_le.trans_lt hC))
  have hae_m : Measurable fun a ↦ (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ (2 : ℝ) :=
    ((hg.comp measurable_swap).eNorm.lintegral_prod_right').pow_const _
  filter_upwards [ae_lt_top' hae_m.aemeasurable hlt_top.ne] with a ha
  have ha1 : ∫⁻ u, ‖g u a‖ₑ ∂νI < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp ha
  exact ⟨(hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ha1⟩

private lemma ae_swap_of_ae_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {A B : α → β → ℝ} (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, A a b = B a b) :
    ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, A a b = B a b := by
  have hS : MeasurableSet {q : α × β | A q.1 q.2 = B q.1 q.2} := measurableSet_eq_fun hA hB
  have hprod : ∀ᵐ q ∂(μ.prod ν), A q.1 q.2 = B q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae hS).mpr h
  have hswap : ∀ᵐ q ∂(ν.prod μ), A q.2 q.1 = B q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hprod
  exact Measure.ae_ae_of_ae_prod hswap

private lemma ae_prod_prod_iff_ae_prod_ae {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [SFinite ν] [SFinite ρ] {p : α × β × γ → Prop} (hp : MeasurableSet {q | p q}) :
    (∀ᵐ q ∂(μ.prod (ν.prod ρ)), p q) ↔
      ∀ᵐ r : α × β ∂(μ.prod ν), ∀ᵐ c ∂ρ, p (r.1, r.2, c) := by
  have hp1 : ∀ b : α, MeasurableSet {q : β × γ | p (b, q)} :=
    fun b ↦ measurable_prodMk_left hp
  have hlhs : (∀ᵐ q ∂(μ.prod (ν.prod ρ)), p q) ↔
      ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ρ, p (a, b, c) := by
    rw [Measure.ae_prod_iff_ae_ae hp]
    refine eventually_congr (Eventually.of_forall fun a ↦ ?_)
    exact Measure.ae_prod_iff_ae_ae (hp1 a)
  let ind : (α × β) × γ → ℝ≥0∞ :=
    fun q ↦ ({z : α × β × γ | p z}ᶜ).indicator 1 (q.1.1, q.1.2, q.2)
  have hind_m : Measurable ind :=
    (measurable_one.indicator hp.compl).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hP_eq : {r : α × β | ∀ᵐ c ∂ρ, p (r.1, r.2, c)} =
      {r : α × β | ∫⁻ c, ind (r, c) ∂ρ = 0} := by
    ext r
    simp only [mem_ofPred_eq, ind]
    have hm_c : Measurable fun c ↦ ({z : α × β × γ | p z}ᶜ).indicator
        (1 : α × β × γ → ℝ≥0∞) (r.1, r.2, c) :=
      hind_m.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_eq_zero_iff hm_c]
    refine eventually_congr (Eventually.of_forall fun c ↦ ?_)
    by_cases hpc : p (r.1, r.2, c) <;> simp [hpc]
  have hP_meas : MeasurableSet {r : α × β | ∀ᵐ c ∂ρ, p (r.1, r.2, c)} := by
    rw [hP_eq]
    exact measurableSet_eq_fun hind_m.lintegral_prod_right' measurable_const
  have hrhs : (∀ᵐ r : α × β ∂(μ.prod ν), ∀ᵐ c ∂ρ, p (r.1, r.2, c)) ↔
      ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ρ, p (a, b, c) :=
    Measure.ae_prod_iff_ae_ae hP_meas
  exact hlhs.trans hrhs.symm

private lemma ae_add_dirac_integrable_Ioc {Λ : Measure X} [SigmaFinite Λ] {g : ℝ → Measure X → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hae : ∀ᵐ μ ∂Λ.poissonLaw, Integrable (fun u ↦ g u μ) (volume.restrict (Ioc (0 : ℝ) 1))) :
    ∀ᵐ p : X × Measure X ∂(Λ.prod Λ.poissonLaw),
      Integrable (fun u ↦ g u (p.2 + Measure.dirac p.1)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ok : Measure X → ℝ := fun μ ↦
    if ∫⁻ u, ‖g u μ‖ₑ ∂νI < ⊤ then 1 else 0
  have hL_m : Measurable fun μ : Measure X ↦ ∫⁻ u, ‖g u μ‖ₑ ∂νI :=
    (hg.comp measurable_swap).eNorm.lintegral_prod_right'
  have hok_m : Measurable ok :=
    Measurable.ite (measurableSet_lt hL_m measurable_const) measurable_const measurable_const
  have hok_ae : ok =ᵐ[Λ.poissonLaw] fun _ ↦ 1 := by
    filter_upwards [hae] with μ hμ
    dsimp only [ok]
    split_ifs with hlt
    · rfl
    · exact absurd hμ.2 hlt
  filter_upwards [ae_add_dirac_of_ae_eq hok_m measurable_const hok_ae] with p hp
  have hlt : ∫⁻ u, ‖g u (p.2 + Measure.dirac p.1)‖ₑ ∂νI < ⊤ := by
    dsimp only [ok] at hp
    split_ifs at hp with hlt
    · exact hlt
    · exact absurd hp zero_ne_one
  exact ⟨(hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, hlt⟩

private def mehlInt (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) (μ : Measure X) : ℝ :=
  ∫ u in Ioc (0 : ℝ) 1, poissonMehler Λ u F μ / u

private lemma measurable_mehlInt {Λ : Measure X} [SigmaFinite Λ] (F : Measure X → ℝ) :
    Measurable (mehlInt Λ F) :=
  measurable_integral_Ioc ((measurable_poissonMehler_uncurry Λ F).div measurable_fst)

private lemma eLpNorm_poissonMehler_div_le {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      eLpNorm (fun μ ↦ poissonMehler Λ u F μ / u) 2 Λ.poissonLaw ≤ eLpNorm F 2 Λ.poissonLaw := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_pos : 0 < u := hu.1
  have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
  have heq : (fun μ ↦ poissonMehler Λ u F μ / u) = u⁻¹ • poissonMehler Λ u F := by
    ext μ; simp [div_eq_mul_inv, mul_comm]
  rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hu_pos)]
  calc ENNReal.ofReal u⁻¹ * eLpNorm (poissonMehler Λ u F) 2 Λ.poissonLaw
      ≤ ENNReal.ofReal u⁻¹ * (ENNReal.ofReal u * eLpNorm F 2 Λ.poissonLaw) :=
        mul_le_mul_of_nonneg_left
          (eLpNorm_poissonMehler_le_mul_of_integral_eq_zero hF.measurable hF.memLp hmean hu_cc)
          bot_le
    _ = (ENNReal.ofReal u⁻¹ * ENNReal.ofReal u) * eLpNorm F 2 Λ.poissonLaw := by ring
    _ = eLpNorm F 2 Λ.poissonLaw := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hu_pos).le, inv_mul_cancel₀ hu_pos.ne',
          ENNReal.ofReal_one, one_mul]

private lemma memLp_and_ae_int_mehlInt {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    MemLp (mehlInt Λ F) 2 Λ.poissonLaw ∧
      ∀ᵐ μ ∂Λ.poissonLaw,
        Integrable (fun u ↦ poissonMehler Λ u F μ / u) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hf_m : Measurable (Function.uncurry fun u μ ↦ poissonMehler Λ u F μ / u) :=
    (measurable_poissonMehler_uncurry Λ F).div measurable_fst
  have hbd := eLpNorm_poissonMehler_div_le hF hmean
  have hmink := minkowski_Ioc_eLpNorm_le hf_m one_le_two ENNReal.ofNat_ne_top hbd
  have hconst : ∫⁻ _u in Ioc (0 : ℝ) 1, eLpNorm F 2 Λ.poissonLaw = eLpNorm F 2 Λ.poissonLaw := by
    simp
  exact ⟨(hmink.trans_eq hconst).trans_lt hF.memLp.eLpNorm_lt_top,
    ae_integrable_Ioc_of_eLpNorm_two_le hf_m hF.memLp.eLpNorm_lt_top hbd⟩

private lemma integral_mehlInt_eq_zero {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    ∫ μ, mehlInt Λ F μ ∂Λ.poissonLaw = 0 := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  let f : ℝ × Measure X → ℝ := fun q ↦ poissonMehler Λ q.1 F q.2 / q.1
  have hf_m : Measurable f := (measurable_poissonMehler_uncurry Λ F).div measurable_fst
  have hbd := eLpNorm_poissonMehler_div_le hF hmean
  have hL2 : MemLp f 2 (νI.prod Λ.poissonLaw) := by
    rw [memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable]
    refine ⟨(hf_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ ((hf_m.pow_const 2).eNorm).aemeasurable]
    have hle_u : ∀ᵐ u ∂νI, ∫⁻ μ, ‖f (u, μ) ^ 2‖ₑ ∂Λ.poissonLaw ≤
        eLpNorm F 2 Λ.poissonLaw ^ (2 : ℝ) := by
      filter_upwards [hbd] with u hu
      have heq : ∫⁻ μ, ‖f (u, μ) ^ 2‖ₑ ∂Λ.poissonLaw =
          eLpNorm (fun μ ↦ poissonMehler Λ u F μ / u) 2 Λ.poissonLaw ^ (2 : ℝ) := by
        have hfu_m : Measurable fun μ ↦ poissonMehler Λ u F μ / u :=
          (measurable_poissonMehler Λ u F).div measurable_const
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hfu_m.aestronglyMeasurable,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.rpow_one]
        exact lintegral_congr fun μ ↦ by dsimp only [f]; rw [eNorm_pow, ENNReal.rpow_two]
      rw [heq]
      exact ENNReal.rpow_le_rpow hu (by norm_num)
    calc ∫⁻ u, ∫⁻ μ, ‖f (u, μ) ^ 2‖ₑ ∂Λ.poissonLaw ∂νI
        ≤ ∫⁻ _u, eLpNorm F 2 Λ.poissonLaw ^ (2 : ℝ) ∂νI := lintegral_mono_ae hle_u
      _ = eLpNorm F 2 Λ.poissonLaw ^ (2 : ℝ) := by simp
      _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF.memLp.eLpNorm_lt_top.ne
  have hf_int : Integrable f (νI.prod Λ.poissonLaw) := hL2.integrable one_le_two
  change ∫ μ, (∫ u, f (u, μ) ∂νI) ∂Λ.poissonLaw = 0
  rw [← integral_prod_symm _ hf_int, integral_prod _ hf_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  dsimp only [f]
  rw [integral_div,
    integral_poissonMehler_eq hF.measurable hF.integrable (Ioc_subset_Icc_self hu),
    hmean, zero_div, Pi.zero_apply]

private lemma addOneDiff_mehlInt_ae_eq {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    (fun p : X × Measure X ↦ addOneDiff (mehlInt Λ F) p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2 := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hf_m : Measurable (Function.uncurry fun u μ ↦ poissonMehler Λ u F μ / u) :=
    (measurable_poissonMehler_uncurry Λ F).div measurable_fst
  have hae_int : ∀ᵐ μ ∂Λ.poissonLaw, Integrable (fun u ↦ poissonMehler Λ u F μ / u) νI :=
    (memLp_and_ae_int_mehlInt hF hmean).2
  have hae_add := ae_add_dirac_integrable_Ioc hf_m hae_int
  have hae_snd : ∀ᵐ p : X × Measure X ∂(Λ.prod Λ.poissonLaw),
      Integrable (fun u ↦ poissonMehler Λ u F p.2 / u) νI := by
    let ok : Measure X → Prop := fun μ ↦ Integrable (fun u ↦ poissonMehler Λ u F μ / u) νI
    have hok_m : MeasurableSet {μ : Measure X | ok μ} := by
      rw [show {μ : Measure X | ok μ} =
          {μ : Measure X | ∫⁻ u, ‖poissonMehler Λ u F μ / u‖ₑ ∂νI < ⊤} by
        ext μ; exact ⟨fun h ↦ h.2, fun h ↦
          ⟨(hf_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, h⟩⟩]
      exact measurableSet_lt
        (hf_m.comp measurable_swap).eNorm.lintegral_prod_right' measurable_const
    exact (Measure.ae_prod_iff_ae_ae (hok_m.preimage measurable_snd)).mpr
      (Eventually.of_forall fun _ ↦ hae_int)
  have hA_m : Measurable (Function.uncurry fun u (p : X × Measure X) ↦
      addOneDiff (poissonMehler Λ u F) p.1 p.2 / u) := by
    have hm_pm := measurable_poissonMehler_uncurry Λ F
    have hshift : Measurable fun q : ℝ × X × Measure X ↦
        poissonMehler Λ q.1 F (q.2.2 + Measure.dirac q.2.1) :=
      hm_pm.comp (measurable_fst.prodMk
        ((measurable_snd.comp measurable_snd).add
          (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd))))
    have hbase : Measurable fun q : ℝ × X × Measure X ↦ poissonMehler Λ q.1 F q.2.2 :=
      hm_pm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    simp only [Function.uncurry_def, addOneDiff_apply]
    exact (hshift.sub hbase).div measurable_fst
  have hB_m : Measurable (Function.uncurry fun u (p : X × Measure X) ↦
      poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) :=
    measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff F)
  have h_comm : ∀ᵐ u ∂νI, ∀ᵐ p : X × Measure X ∂(Λ.prod Λ.poissonLaw),
      addOneDiff (poissonMehler Λ u F) p.1 p.2 / u =
        poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    filter_upwards [addOneDiff_poissonMehler_ae_eq hF.measurable hF.memLp
      (Ioc_subset_Icc_self hu)] with p hp
    rw [hp, mul_div_cancel_left₀ _ hu.1.ne']
  have h_swap := ae_swap_of_ae_ae hA_m hB_m h_comm
  filter_upwards [hae_add, hae_snd, h_swap] with p hp_add hp_base hp_eq
  rw [addOneDiff_apply, mehlInt, mehlInt, ← integral_sub hp_add hp_base]
  have hsub : (fun u ↦ poissonMehler Λ u F (p.2 + Measure.dirac p.1) / u -
      poissonMehler Λ u F p.2 / u) =
      fun u ↦ addOneDiff (poissonMehler Λ u F) p.1 p.2 / u := by
    ext u; simp only [addOneDiff_apply, sub_div]
  rw [hsub]
  exact integral_congr_ae hp_eq

private lemma inPoissonSobolev_mehlInt {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    InPoissonSobolev Λ (mehlInt Λ F) := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hDF_int := ae_integrable_addOneDiff_of_memLp_two hF.measurable hF.memLp
  have hB_m : Measurable (Function.uncurry fun u (p : X × Measure X) ↦
      poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) :=
    measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff F)
  have hbd : ∀ᵐ u ∂νI, eLpNorm (fun p : X × Measure X ↦
        poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) 2 (Λ.prod Λ.poissonLaw) ≤
      eLpNorm (Function.uncurry (addOneDiff F)) 2 (Λ.prod Λ.poissonLaw) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact eLpNorm_poissonMehlerParam_le hDF_m hDF_int one_le_two (Ioc_subset_Icc_self hu)
  have hmink := minkowski_Ioc_eLpNorm_le hB_m one_le_two ENNReal.ofNat_ne_top hbd
  have hconst : ∫⁻ _u in Ioc (0 : ℝ) 1,
      eLpNorm (Function.uncurry (addOneDiff F)) 2 (Λ.prod Λ.poissonLaw) =
      eLpNorm (Function.uncurry (addOneDiff F)) 2 (Λ.prod Λ.poissonLaw) := by
    simp
  have hmem_int : MemLp (fun p : X × Measure X ↦
      ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) 2
      (Λ.prod Λ.poissonLaw) :=
    (hmink.trans_eq hconst).trans_lt hF.memLp_addOneDiff.eLpNorm_lt_top
  exact inPoissonSobolev_iff.mpr ⟨measurable_mehlInt F, (memLp_and_ae_int_mehlInt hF hmean).1,
    hmem_int.ae_eq (addOneDiff_mehlInt_ae_eq hF hmean).symm⟩

private lemma integral_addOneDiff_realWickFun_mul_mehlInt {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (Q : RealPoissonPart X Λ) :
    ∫ p : X × Measure X,
        addOneDiff (realWickFun Λ Q.sets Q.coeff) p.1 p.2 * addOneDiff (mehlInt Λ F) p.1 p.2
          ∂(Λ.prod Λ.poissonLaw) =
      ∫ μ, realWickFun Λ Q.sets Q.coeff μ * F μ ∂Λ.poissonLaw := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  let G : Measure X → ℝ := realWickFun Λ Q.sets Q.coeff
  have hG : InPoissonSobolev Λ G := inPoissonSobolev_realWickFun Q
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hDG_m : Measurable (Function.uncurry (addOneDiff G)) := Measurable.addOneDiff hG.measurable
  have hDF_int := ae_integrable_addOneDiff_of_memLp_two hF.measurable hF.memLp
  have hDG_int := ae_integrable_addOneDiff_of_memLp_two hG.measurable hG.memLp
  let B : ℝ → X × Measure X → ℝ := fun u p ↦ poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2
  let Φ : ℝ × (X × Measure X) → ℝ := fun q ↦ addOneDiff G q.2.1 q.2.2 * B q.1 q.2
  have hB_m : Measurable (Function.uncurry B) :=
    measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff F)
  have hΦ_m : Measurable Φ :=
    ((hDG_m.comp measurable_snd).mul hB_m : Measurable Φ)
  have hΦ_int : Integrable Φ (νI.prod (Λ.prod Λ.poissonLaw)) := by
    refine ⟨hΦ_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hΦ_m.eNorm.aemeasurable]
    let M₀ : ℝ≥0∞ := eLpNorm (Function.uncurry (addOneDiff G)) 2 (Λ.prod Λ.poissonLaw) *
      eLpNorm (Function.uncurry (addOneDiff F)) 2 (Λ.prod Λ.poissonLaw)
    have hM₀_lt : M₀ < ⊤ :=
      ENNReal.mul_lt_top hG.memLp_addOneDiff.eLpNorm_lt_top hF.memLp_addOneDiff.eLpNorm_lt_top
    have hle_u : ∀ᵐ u ∂νI, ∫⁻ p : X × Measure X, ‖Φ (u, p)‖ₑ ∂(Λ.prod Λ.poissonLaw) ≤ M₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (Λ.prod Λ.poissonLaw)
        Real.HolderConjugate.two_two hDG_m.eNorm.aemeasurable
        (hB_m.comp ((measurable_const (a := u)).prodMk measurable_id)).eNorm.aemeasurable
      have heq_G : (∫⁻ p : X × Measure X, ‖addOneDiff G p.1 p.2‖ₑ ^ (2 : ℝ)
          ∂(Λ.prod Λ.poissonLaw)) ^ (1 / (2 : ℝ)) =
          eLpNorm (Function.uncurry (addOneDiff G)) 2 (Λ.prod Λ.poissonLaw) :=
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hDG_m.aestronglyMeasurable).symm
      have heq_B : (∫⁻ p : X × Measure X, ‖B u p‖ₑ ^ (2 : ℝ)
          ∂(Λ.prod Λ.poissonLaw)) ^ (1 / (2 : ℝ)) =
          eLpNorm (B u) 2 (Λ.prod Λ.poissonLaw) :=
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (hB_m.comp ((measurable_const (a := u)).prodMk
            measurable_id)).aestronglyMeasurable).symm
      have hB_le := eLpNorm_poissonMehlerParam_le hDF_m hDF_int one_le_two (Ioc_subset_Icc_self hu)
      calc ∫⁻ p : X × Measure X, ‖Φ (u, p)‖ₑ ∂(Λ.prod Λ.poissonLaw)
          = ∫⁻ p : X × Measure X, ‖addOneDiff G p.1 p.2‖ₑ * ‖B u p‖ₑ
              ∂(Λ.prod Λ.poissonLaw) :=
            lintegral_congr fun p ↦ eNorm_mul _ _
        _ ≤ eLpNorm (Function.uncurry (addOneDiff G)) 2 (Λ.prod Λ.poissonLaw) *
              eLpNorm (B u) 2 (Λ.prod Λ.poissonLaw) := by
            rw [← heq_G, ← heq_B]; exact hcs
        _ ≤ M₀ := mul_le_mul_of_nonneg_left hB_le bot_le
    calc ∫⁻ u, ∫⁻ p : X × Measure X, ‖Φ (u, p)‖ₑ ∂(Λ.prod Λ.poissonLaw) ∂νI
        ≤ ∫⁻ _u, M₀ ∂νI := lintegral_mono_ae hle_u
      _ = M₀ := by simp
      _ < ⊤ := hM₀_lt
  have hprod_eq : ∫ p : X × Measure X,
        addOneDiff G p.1 p.2 * addOneDiff (mehlInt Λ F) p.1 p.2 ∂(Λ.prod Λ.poissonLaw) =
      ∫ u, (∫ p : X × Measure X, Φ (u, p) ∂(Λ.prod Λ.poissonLaw)) ∂νI := by
    have hae_mul : (fun p : X × Measure X ↦
          addOneDiff G p.1 p.2 * addOneDiff (mehlInt Λ F) p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
        fun p ↦ ∫ u, Φ (u, p) ∂νI := by
      filter_upwards [addOneDiff_mehlInt_ae_eq hF hmean] with p hp
      dsimp only [Φ, B]
      rw [hp, integral_const_mul]
    rw [integral_congr_ae hae_mul, ← integral_prod_symm _ hΦ_int, integral_prod _ hΦ_int]
  obtain ⟨f', hf'_deriv, hf'_mul⟩ := exists_hasDerivAt_integral_mul_realWickFun_scale hF Q
  have h_eval : ∀ u ∈ Ioc (0 : ℝ) 1,
      ∫ p : X × Measure X, Φ (u, p) ∂(Λ.prod Λ.poissonLaw) = f' u := by
    intro u hu
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hBF_L2 : MemLp (B u) 2 (Λ.prod Λ.poissonLaw) :=
      (eLpNorm_poissonMehlerParam_le hDF_m hDF_int one_le_two hu_cc).trans_lt
        hF.memLp_addOneDiff.eLpNorm_lt_top
    have hBG_L2 : MemLp (fun p : X × Measure X ↦ poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2)
        2 (Λ.prod Λ.poissonLaw) :=
      (eLpNorm_poissonMehlerParam_le hDG_m hDG_int one_le_two hu_cc).trans_lt
        hG.memLp_addOneDiff.eLpNorm_lt_top
    have hΦ_u_int : Integrable (fun p : X × Measure X ↦ Φ (u, p)) (Λ.prod Λ.poissonLaw) :=
      hG.memLp_addOneDiff.integrable_mul hBF_L2
    have hBG_F_int : Integrable (fun p : X × Measure X ↦
        poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2 * addOneDiff F p.1 p.2)
        (Λ.prod Λ.poissonLaw) :=
      hBG_L2.integrable_mul hF.memLp_addOneDiff
    have hswap_u : ∫ p : X × Measure X, Φ (u, p) ∂(Λ.prod Λ.poissonLaw) =
        ∫ p : X × Measure X,
          poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2 * addOneDiff F p.1 p.2
            ∂(Λ.prod Λ.poissonLaw) := by
      rw [integral_prod _ hΦ_u_int, integral_prod _ hBG_F_int]
      refine integral_congr_ae ?_
      filter_upwards [memLp_two_prod_ae_memLp_slice hG.memLp_addOneDiff,
        memLp_two_prod_ae_memLp_slice hF.memLp_addOneDiff,
        poissonMehlerParam_ae_eq_poissonMehler hDF_m hDF_int,
        poissonMehlerParam_ae_eq_poissonMehler hDG_m hDG_int] with x hxG hxF hpmF hpmG
      have hxG_m : Measurable (addOneDiff G x) := hDG_m.comp (measurable_const.prodMk measurable_id)
      have hxF_m : Measurable (addOneDiff F x) := hDF_m.comp (measurable_const.prodMk measurable_id)
      have hl1 : ∫ μ, addOneDiff G x μ * B u (x, μ) ∂Λ.poissonLaw =
          ∫ μ, addOneDiff G x μ * poissonMehler Λ u (addOneDiff F x) μ ∂Λ.poissonLaw :=
        integral_congr_ae ((hpmF u hu_cc).mono fun μ hμ ↦ by dsimp only [B]; rw [hμ])
      have hr1 : ∫ μ, poissonMehlerParam Λ Λ (addOneDiff G) u x μ * addOneDiff F x μ
            ∂Λ.poissonLaw =
          ∫ μ, poissonMehler Λ u (addOneDiff G x) μ * addOneDiff F x μ ∂Λ.poissonLaw :=
        integral_congr_ae ((hpmG u hu_cc).mono fun μ hμ ↦ by dsimp only; rw [hμ])
      rw [hl1, hr1]
      exact integral_mul_poissonMehler_comm hxG_m hxF_m hxG hxF hu_cc
    have h_wick_scale : poissonMehler Λ u G =ᵐ[Λ.poissonLaw]
        realWickFun Λ Q.sets (fun i ↦ u * Q.coeff i) := by
      have hw := poissonMehler_finsetSum_ae_eq (n := 1) (c := fun _ ↦ 1) (P := fun _ ↦ Q) hu_cc
      simpa only [Fin.sum_univ_one, one_mul, G] using hw
    have hD_wick : (fun p : X × Measure X ↦ addOneDiff (poissonMehler Λ u G) p.1 p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦
          addOneDiff (realWickFun Λ Q.sets (fun i ↦ u * Q.coeff i)) p.1 p.2 :=
      addOneDiff_ae_eq_of_ae_eq (measurable_poissonMehler Λ u G)
        (measurable_realWickFun Λ Q.measurable _) h_wick_scale
    have hmul_eq : u * ∫ p : X × Measure X, Φ (u, p) ∂(Λ.prod Λ.poissonLaw) = u * f' u := by
      rw [hswap_u, ← integral_const_mul]
      have hae_step : (fun p : X × Measure X ↦
            u * (poissonMehlerParam Λ Λ (addOneDiff G) u p.1 p.2 * addOneDiff F p.1 p.2))
          =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦
            addOneDiff F p.1 p.2 *
              addOneDiff (realWickFun Λ Q.sets (fun i ↦ u * Q.coeff i)) p.1 p.2 := by
        filter_upwards [addOneDiff_poissonMehler_ae_eq hG.measurable hG.memLp hu_cc,
          hD_wick] with p hp1 hp2
        rw [← mul_assoc, ← hp1, hp2, mul_comm]
      rw [integral_congr_ae hae_step, hf'_mul u]
    exact mul_left_cancel₀ hu_ne hmul_eq
  have h_ae_f' : (fun u ↦ ∫ p : X × Measure X, Φ (u, p) ∂(Λ.prod Λ.poissonLaw)) =ᵐ[νI] f' :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ h_eval u hu
  have hf'_int : IntervalIntegrable f' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hΦ_int.integral_prod_left.congr h_ae_f')
  let f : ℝ → ℝ := fun t ↦ ∫ μ, F μ * realWickFun Λ Q.sets (fun i ↦ t * Q.coeff i) μ ∂Λ.poissonLaw
  have hf_sub : ∫ u in (0 : ℝ)..1, f' u = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf'_deriv u) hf'_int
  have hf1 : f 1 = ∫ μ, realWickFun Λ Q.sets Q.coeff μ * F μ ∂Λ.poissonLaw := by
    dsimp only [f]
    simp_rw [one_mul, mul_comm (F _)]
  have hf0 : f 0 = 0 := by
    have hw0 : ∀ μ : Measure X, realWickFun Λ Q.sets (fun i ↦ 0 * Q.coeff i) μ = 1 := fun μ ↦ by
      simp [realWickFun_apply]
    simp only [f, hw0, mul_one, hmean]
  rw [hprod_eq, integral_congr_ae h_ae_f', ← intervalIntegral.integral_of_le zero_le_one, hf_sub,
    hf1, hf0, sub_zero]

private lemma integral_addOneDiff_mul_mehlInt {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
      ∫ p : X × Measure X, addOneDiff G p.1 p.2 * addOneDiff (mehlInt Λ F) p.1 p.2
          ∂(Λ.prod Λ.poissonLaw) =
        ∫ μ, G μ * F μ ∂Λ.poissonLaw := by
  have hM := inPoissonSobolev_mehlInt hF hmean
  let ℓ : WithLp 2 (Lp ℝ 2 Λ.poissonLaw × Lp ℝ 2 (Λ.prod Λ.poissonLaw)) →L[ℝ] ℝ :=
    innerSL ℝ (WithLp.toLp 2 (-hF.memLp.toLp F,
      hM.memLp_addOneDiff.toLp (fun p ↦ addOneDiff (mehlInt Λ F) p.1 p.2)))
  have hℓ_eval : ∀ {G : Measure X → ℝ} (hG : InPoissonSobolev Λ G),
      ℓ (poissonSobolevLp Λ hG) =
        (∫ p : X × Measure X,
            addOneDiff G p.1 p.2 * addOneDiff (mehlInt Λ F) p.1 p.2 ∂(Λ.prod Λ.poissonLaw)) -
          ∫ μ, G μ * F μ ∂Λ.poissonLaw := fun {G} hG ↦ by
    dsimp only [ℓ]
    rw [innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_neg_left]
    simp_rw [WithLp.ofLp_fst, WithLp.ofLp_snd, poissonSobolevLp_fst, poissonSobolevLp_snd]
    rw [l2_inner_eq_integral_mul hF.memLp.coeFn_toLp hG.memLp.coeFn_toLp,
      l2_inner_eq_integral_mul hM.memLp_addOneDiff.coeFn_toLp hG.memLp_addOneDiff.coeFn_toLp]
    ring
  intro G hG
  have hzero := forall_inPoissonSobolev_eq_zero_of_realWickFun_pos ℓ (fun Q _ ↦ by
    rw [hℓ_eval (inPoissonSobolev_realWickFun Q),
      integral_addOneDiff_realWickFun_mul_mehlInt hF hmean Q, sub_self]) hG
  rw [hℓ_eval hG, sub_eq_zero] at hzero
  exact hzero

private lemma neg_mehlInt_ae_eq_poissonPseudoInvOU {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    (fun μ ↦ -mehlInt Λ F μ) =ᵐ[Λ.poissonLaw] poissonPseudoInvOU Λ F ∧
      (fun p : X × Measure X ↦ addOneDiff (fun μ ↦ -mehlInt Λ F μ) p.1 p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2 := by
  have hH : InPoissonSobolev Λ (fun μ ↦ -mehlInt Λ F μ) := (inPoissonSobolev_mehlInt hF hmean).neg
  have hH0 : ∫ μ, -mehlInt Λ F μ ∂Λ.poissonLaw = 0 := by
    rw [integral_neg, integral_mehlInt_eq_zero hF hmean, neg_zero]
  refine poissonPseudoInvOU_ae_eq_of_duality hF.memLp hmean hH hH0 fun G hG ↦ ?_
  have heq : (fun p : X × Measure X ↦
        addOneDiff G p.1 p.2 * (-addOneDiff (fun μ ↦ -mehlInt Λ F μ) p.1 p.2)) =
      fun p ↦ addOneDiff G p.1 p.2 * addOneDiff (mehlInt Λ F) p.1 p.2 := by
    ext p; simp only [addOneDiff_neg, neg_neg]
  rw [heq]
  exact integral_addOneDiff_mul_mehlInt hF hmean G hG

/-- **Mehler semigroup integral representation** of the centered pseudo-inverse Ornstein–Uhlenbeck
operator: `-L⁻¹ F(μ) = ∫_{0}^{1} (P_u F(μ) / u) du` `Λ.poissonLaw`-almost everywhere for every
`F ∈ InPoissonSobolev Λ` with `∫ F dP_Λ = 0`. -/
theorem neg_poissonPseudoInvOU_ae_eq_integral {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    (fun μ ↦ -poissonPseudoInvOU Λ F μ) =ᵐ[Λ.poissonLaw]
      fun μ ↦ ∫ u in Ioc (0 : ℝ) 1, poissonMehler Λ u F μ / u := by
  filter_upwards [(neg_mehlInt_ae_eq_poissonPseudoInvOU hF hmean).1] with μ hμ
  rw [← hμ, neg_neg]; rfl

/-- **First-order Mehler commutation for `poissonPseudoInvOU`**:
`-D_x (L⁻¹ F)(μ) = ∫_{0}^{1} P_u^param(D F)(x, μ) du` `(Λ.prod Λ.poissonLaw)`-almost
everywhere for every `F ∈ InPoissonSobolev Λ` with `∫ F dP_Λ = 0`. -/
theorem addOneDiff_poissonPseudoInvOU_ae_eq_integral {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    (fun p : X × Measure X ↦ -addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2 := by
  filter_upwards [(neg_mehlInt_ae_eq_poissonPseudoInvOU hF hmean).2,
    addOneDiff_mehlInt_ae_eq hF hmean] with p hp1 hp2
  rw [← hp1, addOneDiff_neg, neg_neg, hp2]

/-- **Second-order Mehler commutation for `poissonPseudoInvOU`**:
`-D²_{x, y} (L⁻¹ F)(μ) = ∫_{0}^{1} u · P_u^param(D² F)((x, y), μ) du`
`(Λ.prod (Λ.prod Λ.poissonLaw))`-almost everywhere for every `F ∈ InPoissonSobolev Λ` with
`∫ F dP_Λ = 0`. -/
theorem addTwoDiff_poissonPseudoInvOU_ae_eq_integral {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    (fun q : X × X × Measure X ↦ -addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2.1 q.2.2)
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
      fun q ↦ ∫ u in Ioc (0 : ℝ) 1,
        u * poissonMehlerParam Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν) u (q.1, q.2.1) q.2.2
      := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  let J₁ : X → Measure X → ℝ := fun x μ ↦
    ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u x μ
  have hPM1_m : Measurable (Function.uncurry fun u (p : X × Measure X) ↦
      poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) :=
    measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff F)
  have hJ₁_m : Measurable (Function.uncurry J₁) := measurable_integral_Ioc hPM1_m
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hDF_int := ae_integrable_addOneDiff_of_memLp_two hF.measurable hF.memLp
  have hB1_bd : ∀ᵐ u ∂νI, eLpNorm (fun p : X × Measure X ↦
        poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) 2 (Λ.prod Λ.poissonLaw) ≤
      eLpNorm (Function.uncurry (addOneDiff F)) 2 (Λ.prod Λ.poissonLaw) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact eLpNorm_poissonMehlerParam_le hDF_m hDF_int one_le_two (Ioc_subset_Icc_self hu)
  have hB1_int_prod : ∀ᵐ p : X × Measure X ∂(Λ.prod Λ.poissonLaw),
      Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) νI :=
    ae_integrable_Ioc_of_eLpNorm_two_le hPM1_m hF.memLp_addOneDiff.eLpNorm_lt_top hB1_bd
  have hB1_int_x : ∀ᵐ x ∂Λ, ∀ᵐ μ ∂Λ.poissonLaw,
      Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u x μ) νI :=
    Measure.ae_ae_of_ae_prod hB1_int_prod
  have hS_add_int : MeasurableSet {q : X × X × Measure X |
      Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u q.1 (q.2.2 + Measure.dirac q.2.1))
        νI} := by
    have hm : Measurable fun q : X × X × Measure X ↦ ∫⁻ u,
        ‖poissonMehlerParam Λ Λ (addOneDiff F) u q.1 (q.2.2 + Measure.dirac q.2.1)‖ₑ ∂νI := by
      have hm_u : Measurable fun q : (X × X × Measure X) × ℝ ↦
          poissonMehlerParam Λ Λ (addOneDiff F) q.2 q.1.1
            (q.1.2.2 + Measure.dirac q.1.2.1) :=
        hPM1_m.comp (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (((measurable_snd.comp (measurable_snd.comp measurable_fst)).add
            (Measure.measurable_dirac.comp
              (measurable_fst.comp (measurable_snd.comp measurable_fst)))))))
      exact hm_u.eNorm.lintegral_prod_right'
    rw [show {q : X × X × Measure X |
          Integrable (fun u ↦
            poissonMehlerParam Λ Λ (addOneDiff F) u q.1 (q.2.2 + Measure.dirac q.2.1)) νI} =
        {q : X × X × Measure X |
          ∫⁻ u, ‖poissonMehlerParam Λ Λ (addOneDiff F) u q.1 (q.2.2 + Measure.dirac q.2.1)‖ₑ
            ∂νI < ⊤} by
      ext q
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨((hPM1_m.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
            ).aestronglyMeasurable, h⟩⟩]
    exact measurableSet_lt hm measurable_const
  have hS_base_int : MeasurableSet {q : X × X × Measure X |
      Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u q.1 q.2.2) νI} := by
    have hm : Measurable fun q : X × X × Measure X ↦
        ∫⁻ u, ‖poissonMehlerParam Λ Λ (addOneDiff F) u q.1 q.2.2‖ₑ ∂νI :=
      (hPM1_m.comp (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))).eNorm.lintegral_prod_right'
    rw [show {q : X × X × Measure X |
          Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u q.1 q.2.2) νI} =
        {q : X × X × Measure X |
          ∫⁻ u, ‖poissonMehlerParam Λ Λ (addOneDiff F) u q.1 q.2.2‖ₑ ∂νI < ⊤} by
      ext q
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨((hPM1_m.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
            ).aestronglyMeasurable, h⟩⟩]
    exact measurableSet_lt hm measurable_const
  have hq_add_int : ∀ᵐ q : X × X × Measure X ∂(Λ.prod (Λ.prod Λ.poissonLaw)),
      Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u q.1 (q.2.2 + Measure.dirac q.2.1))
        νI := by
    rw [Measure.ae_prod_iff_ae_ae hS_add_int]
    filter_upwards [hB1_int_x] with x hx
    exact ae_add_dirac_integrable_Ioc
      (hPM1_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) hx
  have hq_base_int : ∀ᵐ q : X × X × Measure X ∂(Λ.prod (Λ.prod Λ.poissonLaw)),
      Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u q.1 q.2.2) νI := by
    rw [Measure.ae_prod_iff_ae_ae hS_base_int]
    filter_upwards [hB1_int_x] with x hx
    have hok : MeasurableSet {μ : Measure X |
        Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u x μ) νI} := by
      rw [show {μ : Measure X |
            Integrable (fun u ↦ poissonMehlerParam Λ Λ (addOneDiff F) u x μ) νI} =
          {μ : Measure X | ∫⁻ u, ‖poissonMehlerParam Λ Λ (addOneDiff F) u x μ‖ₑ ∂νI < ⊤} by
        ext μ
        exact ⟨fun h ↦ h.2, fun h ↦
          ⟨((hPM1_m.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
              ).aestronglyMeasurable, h⟩⟩]
      exact measurableSet_lt
        ((hPM1_m.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).eNorm
          |>.lintegral_prod_right')
        measurable_const
    exact (Measure.ae_prod_iff_ae_ae (hok.preimage measurable_snd)).mpr
      (Eventually.of_forall fun _ ↦ hx)
  have hL_neg := addOneDiff_poissonPseudoInvOU_ae_eq_integral hF hmean
  have hL_neg_x : ∀ᵐ x ∂Λ, (fun μ ↦ -addOneDiff (poissonPseudoInvOU Λ F) x μ) =ᵐ[Λ.poissonLaw]
      J₁ x :=
    Measure.ae_ae_of_ae_prod hL_neg
  have hS_eq : MeasurableSet {q : X × X × Measure X |
      -addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2.1 q.2.2 = addOneDiff (J₁ q.1) q.2.1 q.2.2} := by
    have hm1 : Measurable fun q : X × X × Measure X ↦
        -addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2.1 q.2.2 :=
      (Measurable.addTwoDiff (measurable_poissonPseudoInvOU Λ F)).neg
    have hm2 : Measurable fun q : X × X × Measure X ↦ addOneDiff (J₁ q.1) q.2.1 q.2.2 := by
      simp_rw [addOneDiff_apply]
      exact (hJ₁_m.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).add
        (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd))))).sub
        (hJ₁_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact measurableSet_eq_fun hm1 hm2
  have hD_transfer : ∀ᵐ q : X × X × Measure X ∂(Λ.prod (Λ.prod Λ.poissonLaw)),
      -addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2.1 q.2.2 = addOneDiff (J₁ q.1) q.2.1 q.2.2 := by
    rw [Measure.ae_prod_iff_ae_ae hS_eq]
    filter_upwards [hL_neg_x] with x hx
    have hx_m : Measurable fun μ ↦ -addOneDiff (poissonPseudoInvOU Λ F) x μ :=
      ((Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)).comp
        (measurable_const.prodMk measurable_id)).neg
    have hJx_m : Measurable (J₁ x) := hJ₁_m.comp (measurable_const.prodMk measurable_id)
    have hadd := ae_add_dirac_of_ae_eq hx_m hJx_m hx
    have hbase : (fun p : X × Measure X ↦ -addOneDiff (poissonPseudoInvOU Λ F) x p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ J₁ x p.2 :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun hx_m hJx_m).preimage measurable_snd)).mpr
        (Eventually.of_forall fun _ ↦ hx)
    filter_upwards [hadd, hbase] with p hp1 hp2
    rw [addTwoDiff_apply]
    simp only [addOneDiff_apply] at hp1 hp2 ⊢
    rw [neg_sub, ← hp1, ← hp2]
    ring
  let A : ℝ → X × X × Measure X → ℝ := fun u q ↦
    addOneDiff (fun ν ↦ poissonMehlerParam Λ Λ (addOneDiff F) u q.1 ν) q.2.1 q.2.2
  let B : ℝ → X × X × Measure X → ℝ := fun u q ↦
    u * poissonMehlerParam Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν) u (q.1, q.2.1) q.2.2
  have hA_m : Measurable (Function.uncurry A) := by
    have hsh : Measurable fun p : ℝ × X × X × Measure X ↦
        poissonMehlerParam Λ Λ (addOneDiff F) p.1 p.2.1
          (p.2.2.2 + Measure.dirac p.2.2.1) :=
      hPM1_m.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).add
          (Measure.measurable_dirac.comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))))
    have hb : Measurable fun p : ℝ × X × X × Measure X ↦
        poissonMehlerParam Λ Λ (addOneDiff F) p.1 p.2.1 p.2.2.2 :=
      hPM1_m.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    simp only [Function.uncurry_def, A, addOneDiff_apply]
    exact hsh.sub hb
  have hB_m : Measurable (Function.uncurry B) :=
    measurable_fst.mul
      ((measurable_poissonMehlerParam_uncurry Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν)).comp
        (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have h_comm : ∀ᵐ u ∂νI, ∀ᵐ q : X × X × Measure X ∂(Λ.prod (Λ.prod Λ.poissonLaw)),
      A u q = B u q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (addOneDiff_poissonMehlerParam_ae_eq hDF_m
      (memLp_two_prod_ae_memLp_slice hF.memLp_addOneDiff) (Ioc_subset_Icc_self hu)).mono
      fun q hq ↦ by simpa only [A, B, addTwoDiff_apply] using hq
  have h_swap := ae_swap_of_ae_ae hA_m hB_m h_comm
  filter_upwards [hD_transfer, hq_add_int, hq_base_int, h_swap] with q hq1 hq_add hq_base hq_eq
  rw [hq1, addOneDiff_apply]
  dsimp only [J₁]
  rw [← integral_sub hq_add hq_base]
  exact integral_congr_ae (hq_eq.mono fun u hu ↦ by simpa only [A, B, addOneDiff_apply] using hu)

/-- **First-order `L^p` contraction for `poissonPseudoInvOU`**: for `1 ≤ p < ∞` and centered
`F ∈ InPoissonSobolev Λ`, `‖D_x (L⁻¹ F)‖_{L^p(P_Λ)} ≤ ‖D_x F‖_{L^p(P_Λ)}` for `Λ`-a.e. `x`. -/
theorem eLpNorm_addOneDiff_poissonPseudoInvOU_le {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∀ᵐ x ∂Λ,
      eLpNorm (fun μ ↦ addOneDiff (poissonPseudoInvOU Λ F) x μ) p Λ.poissonLaw ≤
        eLpNorm (addOneDiff F x) p Λ.poissonLaw := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hDF_int := ae_integrable_addOneDiff_of_memLp_two hF.measurable hF.memLp
  have hPM1_m : Measurable (Function.uncurry fun u (p : X × Measure X) ↦
      poissonMehlerParam Λ Λ (addOneDiff F) u p.1 p.2) :=
    measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff F)
  have h_ae_x := Measure.ae_ae_of_ae_prod (addOneDiff_poissonPseudoInvOU_ae_eq_integral hF hmean)
  filter_upwards [h_ae_x, hDF_int, poissonMehlerParam_ae_eq_poissonMehler hDF_m hDF_int] with
    x hx_eq hx_int hx_pm
  have h_neg : eLpNorm (fun μ ↦ addOneDiff (poissonPseudoInvOU Λ F) x μ) p Λ.poissonLaw =
      eLpNorm (fun μ ↦ ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u x μ) p
        Λ.poissonLaw := by
    rw [← eLpNorm_neg]
    exact eLpNorm_congr_ae hx_eq
  rw [h_neg]
  have hgx_m : Measurable (Function.uncurry fun u μ ↦ poissonMehlerParam Λ Λ (addOneDiff F) u x μ)
    :=
    hPM1_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hxF_m : Measurable (addOneDiff F x) := hDF_m.comp (measurable_const.prodMk measurable_id)
  have hbd : ∀ᵐ u ∂νI,
      eLpNorm (fun μ ↦ poissonMehlerParam Λ Λ (addOneDiff F) u x μ) p Λ.poissonLaw ≤
        eLpNorm (addOneDiff F x) p Λ.poissonLaw := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
    rw [eLpNorm_congr_ae (hx_pm u hu_cc)]
    exact eLpNorm_poissonMehler_le hxF_m hx_int hp1 hu_cc
  exact (minkowski_Ioc_eLpNorm_le hgx_m hp1 hp_top hbd).trans_eq (by simp)

/-- **Second-order `L^p` contraction with factor `1 / 2` for `poissonPseudoInvOU`**: for
`1 ≤ p < ∞` and centered `F ∈ InPoissonSobolev Λ` with integrable `addTwoDiff F q.1 q.2`,
`‖D²_{x, y} (L⁻¹ F)‖_{L^p(P_Λ)} ≤ (1 / 2) ‖D²_{x, y} F‖_{L^p(P_Λ)}` `(Λ × Λ)`-a.e. -/
theorem eLpNorm_addTwoDiff_poissonPseudoInvOU_le {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hD2_int : ∀ᵐ q ∂(Λ.prod Λ), Integrable (addTwoDiff F q.1 q.2) Λ.poissonLaw)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∀ᵐ q ∂(Λ.prod Λ),
      eLpNorm (fun μ ↦ addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2 μ) p Λ.poissonLaw ≤
        ENNReal.ofReal (1 / 2) * eLpNorm (addTwoDiff F q.1 q.2) p Λ.poissonLaw := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  let D2 : (X × X) → Measure X → ℝ := fun r ν ↦ addTwoDiff F r.1 r.2 ν
  have hD2_m : Measurable (Function.uncurry D2) :=
    (Measurable.addTwoDiff hF.measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hPM2_m : Measurable (Function.uncurry fun u (q : (X × X) × Measure X) ↦
      u * poissonMehlerParam Λ (Λ.prod Λ) D2 u q.1 q.2) :=
    measurable_fst.mul (measurable_poissonMehlerParam_uncurry Λ (Λ.prod Λ) D2)
  have hS_rep : MeasurableSet {q : X × X × Measure X |
      -addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2.1 q.2.2 =
        ∫ u in Ioc (0 : ℝ) 1,
          u * poissonMehlerParam Λ (Λ.prod Λ) D2 u (q.1, q.2.1) q.2.2} := by
    have hm1 : Measurable fun q : X × X × Measure X ↦
        -addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2.1 q.2.2 :=
      (Measurable.addTwoDiff (measurable_poissonPseudoInvOU Λ F)).neg
    have hm2 : Measurable fun q : X × X × Measure X ↦
        ∫ u in Ioc (0 : ℝ) 1,
          u * poissonMehlerParam Λ (Λ.prod Λ) D2 u (q.1, q.2.1) q.2.2 :=
      (measurable_integral_Ioc hPM2_m).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    exact measurableSet_eq_fun hm1 hm2
  have hae_q := (ae_prod_prod_iff_ae_prod_ae hS_rep).mp
    (addTwoDiff_poissonPseudoInvOU_ae_eq_integral hF hmean)
  have h_int_u : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal u = ENNReal.ofReal (1 / 2) := by
    have hi : Integrable (fun u : ℝ ↦ u) νI :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (continuous_id.intervalIntegrable 0 1)
    change ∫⁻ u, ENNReal.ofReal u ∂νI = ENNReal.ofReal (1 / 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hu.1.le)]
    change ENNReal.ofReal (∫ u in Ioc (0 : ℝ) 1, u) = ENNReal.ofReal (1 / 2)
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  filter_upwards [hae_q, hD2_int, poissonMehlerParam_ae_eq_poissonMehler hD2_m hD2_int] with
    q hq_eq hq_int hq_pm
  have h_neg : eLpNorm (fun μ ↦ addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2 μ) p Λ.poissonLaw =
      eLpNorm (fun μ ↦ ∫ u in Ioc (0 : ℝ) 1,
        u * poissonMehlerParam Λ (Λ.prod Λ) D2 u q μ) p Λ.poissonLaw := by
    rw [← eLpNorm_neg]
    exact eLpNorm_congr_ae hq_eq
  rw [h_neg]
  have hgq_m : Measurable (Function.uncurry fun u μ ↦
      u * poissonMehlerParam Λ (Λ.prod Λ) D2 u q μ) :=
    hPM2_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hqF_m : Measurable (D2 q) := hD2_m.comp (measurable_const.prodMk measurable_id)
  have hbd : ∀ᵐ u ∂νI,
      eLpNorm (fun μ ↦ u * poissonMehlerParam Λ (Λ.prod Λ) D2 u q μ) p Λ.poissonLaw ≤
        ENNReal.ofReal u * eLpNorm (D2 q) p Λ.poissonLaw := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
    have heq_sm : (fun μ ↦ u * poissonMehlerParam Λ (Λ.prod Λ) D2 u q μ) =
        u • poissonMehlerParam Λ (Λ.prod Λ) D2 u q := by
      ext μ; simp [smul_eq_mul]
    rw [heq_sm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hu.1,
      eLpNorm_congr_ae (hq_pm u hu_cc)]
    exact mul_le_mul_of_nonneg_left (eLpNorm_poissonMehler_le hqF_m hq_int hp1 hu_cc) bot_le
  refine (minkowski_Ioc_eLpNorm_le hgq_m hp1 hp_top hbd).trans_eq ?_
  have hm_u : Measurable fun u : ℝ ↦ ENNReal.ofReal u := measurable_id.ennreal_ofReal
  change ∫⁻ u, ENNReal.ofReal u * eLpNorm (D2 q) p Λ.poissonLaw ∂νI = _
  rw [lintegral_mul_const _ hm_u, h_int_u]

end MehlerInverse

end PaperLib.ProbabilityTheory
