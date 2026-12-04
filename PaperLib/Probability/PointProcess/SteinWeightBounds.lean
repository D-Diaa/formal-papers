module

public import PaperLib.Probability.PointProcess.MehlerInverse

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Second-Order Poincaré Stein Weight Bounds on Poisson Space

Proves the raw second-order Poincaré `L²` bound on `1 - poissonSteinWeight Λ F` for centered
unit-variance functionals `F ∈ InPoissonSobolev Λ` via truncated Poincaré, conditional expectation
positivity, Tonelli–Cauchy–Schwarz integrability, and Minkowski Fubini bounds under standard Lean
axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.eLpNorm_one_sub_steinWeight_le_raw`
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

section SteinWeightBounds

/-! ### 1. Measure-Theoretic and Truncation Helpers -/

private lemma isProbabilityMeasure_unitIoc :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

private lemma measurable_integral_Ioc {α : Type*} [MeasurableSpace α] {f : ℝ → α → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ ∫ u in Ioc (0 : ℝ) 1, f u a := by
  let _ := isProbabilityMeasure_unitIoc
  exact (hf.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

private lemma minkowski_Ioc_eLpNorm_two_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] {g : ℝ → α → ℝ} (hg : Measurable (Function.uncurry g))
    {b : ℝ → ℝ≥0∞}
    (hbd : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), eLpNorm (g u) 2 ν ≤ b u) :
    eLpNorm (fun a ↦ ∫ u in Ioc (0 : ℝ) 1, g u a) 2 ν ≤ ∫⁻ u in Ioc (0 : ℝ) 1, b u := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hGm : Measurable fun a ↦ ∫ u, g u a ∂νI := measurable_integral_Ioc hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hGm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have h1 : (∫⁻ a, ‖∫ u, g u a ∂νI‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ≤
      (∫⁻ a, (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) :=
    ENNReal.rpow_le_rpow
      (lintegral_mono fun a ↦ ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _)
        (by norm_num))
      (by norm_num)
  have hmink : (∫⁻ a, (∫⁻ u, ‖g u a‖ₑ ∂νI) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ≤
      ∫⁻ u, (∫⁻ a, ‖g u a‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ∂νI :=
    TauCeti.lintegral_Lp_lintegral_le (μ := ν) (ν := νI) (f := fun a u ↦ ‖g u a‖ₑ)
      (hg.comp measurable_swap).eNorm.aemeasurable (by norm_num)
  have h_eq (u : ℝ) : (∫⁻ a, ‖g u a‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = eLpNorm (g u) 2 ν := by
    have hgu_m : Measurable (g u) := hg.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hgu_m.aestronglyMeasurable, ENNReal.toReal_ofNat]
  refine h1.trans (hmink.trans ?_)
  simp_rw [h_eq]
  exact lintegral_mono_ae hbd

private lemma ae_swap_of_ae_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α → β → Prop} (hS : MeasurableSet {q : α × β | P q.1 q.2})
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, P a b) :
    ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, P a b := by
  have hprod : ∀ᵐ q ∂(μ.prod ν), P q.1 q.2 := (Measure.ae_prod_iff_ae_ae hS).mpr h
  have hswap : ∀ᵐ q ∂(ν.prod μ), P q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hprod
  exact Measure.ae_ae_of_ae_prod hswap

private lemma ae_ae_snd_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (h : ∀ᵐ q ∂(μ.prod ν), P q) :
    ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, P (a, b) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma abs_clamp_le_abs {C : ℝ} (hC : 0 ≤ C) (u : ℝ) :
    |max (-C) (min C u)| ≤ |u| := by
  rw [abs_le]
  constructor
  · exact le_max_iff.mpr (Or.inr (le_min (by linarith [abs_nonneg u]) (neg_abs_le u)))
  · exact max_le (by linarith [abs_nonneg u]) ((min_le_right _ _).trans (le_abs_self u))

private lemma abs_clamp_le {C : ℝ} (hC : 0 ≤ C) (u : ℝ) :
    |max (-C) (min C u)| ≤ C := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clamp_sub_le (C u v : ℝ) :
    |max (-C) (min C u) - max (-C) (min C v)| ≤ |u - v| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

private lemma measurable_abs_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun a ↦ |f a| :=
  continuous_abs.measurable.comp hf

/-! ### 2. Truncated Poincaré and Fatou for `poissonSteinWeight` -/

private lemma eLpNorm_one_sub_steinWeight_le_addOneDiff {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) (hvar : Var[F; Λ.poissonLaw] = 1) :
    eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ≤
      eLpNorm (fun p : X × Measure X ↦ addOneDiff (poissonSteinWeight Λ F) p.1 p.2) 2
        (Λ.prod Λ.poissonLaw) := by
  let P := Λ.poissonLaw
  let W : Measure X → ℝ := poissonSteinWeight Λ F
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  have hW_m : Measurable W := measurable_poissonSteinWeight hF.measurable
  have hW_int : Integrable W P := integrable_poissonSteinWeight hF
  have hW_mean : ∫ μ, W μ ∂P = 1 := (integral_poissonSteinWeight_eq_variance hF).trans hvar
  let W_K : ℕ → Measure X → ℝ := fun K μ ↦ max (-(K : ℝ)) (min (K : ℝ) (W μ))
  have hWK_m (K : ℕ) : Measurable (W_K K) := measurable_const.max (measurable_const.min hW_m)
  have hWK_mem (K : ℕ) : MemLp (W_K K) 2 P :=
    MemLp.of_bound (hWK_m K).aestronglyMeasurable K
      (Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs]; exact abs_clamp_le (Nat.cast_nonneg K) (W μ))
  have hWK_tend (μ : Measure X) : Tendsto (fun K : ℕ ↦ W_K K μ) atTop (𝓝 (W μ)) := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |W μ|
    refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
    have hle : |W μ| ≤ K := hK₀.le.trans (Nat.cast_le.mpr hK)
    dsimp only [W_K]
    rw [min_eq_right ((le_abs_self _).trans hle), max_eq_right (by linarith [neg_abs_le (W μ)])]
  have hWK_int_tend : Tendsto (fun K : ℕ ↦ ∫ μ, W_K K μ ∂P) atTop (𝓝 1) := by
    rw [← hW_mean]
    exact tendsto_integral_of_dominated_convergence (fun μ ↦ |W μ|)
      (fun K ↦ (hWK_m K).aestronglyMeasurable) hW_int.abs
      (fun K ↦ Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs]; exact abs_clamp_le_abs (Nat.cast_nonneg K) (W μ))
      (Eventually.of_forall hWK_tend)
  have hK_bd (K : ℕ) :
      evariance (W_K K) P ≤ ∫⁻ p : X × Measure X, ‖addOneDiff W p.1 p.2‖ₑ ^ 2 ∂(Λ.prod P) := by
    refine (hp.evariance_le_lintegral_addOneDiff_sq (hWK_m K) (hWK_mem K)).trans ?_
    have hm_sq : Measurable fun p : X × Measure X ↦ ‖addOneDiff W p.1 p.2‖ₑ ^ 2 :=
      ((Measurable.addOneDiff hW_m).eNorm).pow_const 2
    calc ∫⁻ x, ∫⁻ ω, ‖addOneDiff (W_K K) x (id ω)‖ₑ ^ 2 ∂P ∂Λ
        ≤ ∫⁻ x, ∫⁻ μ, ‖addOneDiff W x μ‖ₑ ^ 2 ∂P ∂Λ := by
          refine lintegral_mono fun x ↦ lintegral_mono fun μ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
            addOneDiff_apply, addOneDiff_apply]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le K _ _) 2)
      _ = ∫⁻ p : X × Measure X, ‖addOneDiff W p.1 p.2‖ₑ ^ 2 ∂(Λ.prod P) :=
          (lintegral_prod _ hm_sq.aemeasurable).symm
  have hlim_pt (μ : Measure X) :
      ‖1 - W μ‖ₑ ^ 2 = liminf (fun K : ℕ ↦ ‖W_K K μ - ∫ ν, W_K K ν ∂P‖ₑ ^ 2) atTop := by
    rw [eNorm_sub_rev]
    have hcont : Continuous fun x : ℝ ↦ ‖x‖ₑ ^ 2 := by
      have heq : (fun x : ℝ ↦ ‖x‖ₑ ^ 2) = fun x ↦ ENNReal.ofReal (x ^ 2) := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [heq]
      exact ENNReal.continuous_ofReal.comp (continuous_pow 2)
    exact (hcont.tendsto (W μ - 1) |>.comp ((hWK_tend μ).sub hWK_int_tend)).liminf_eq.symm
  have hfatou :
      ∫⁻ μ, ‖1 - W μ‖ₑ ^ 2 ∂P ≤
        ∫⁻ p : X × Measure X, ‖addOneDiff W p.1 p.2‖ₑ ^ 2 ∂(Λ.prod P) := by
    simp_rw [hlim_pt]
    have hm_n (K : ℕ) : Measurable fun μ ↦ ‖W_K K μ - ∫ ν, W_K K ν ∂P‖ₑ ^ 2 :=
      (((hWK_m K).sub measurable_const).eNorm).pow_const 2
    exact (lintegral_liminf_le hm_n).trans
      (Filter.liminf_le_of_frequently_le (Eventually.of_forall hK_bd).frequently)
  have hm1 : Measurable fun μ ↦ 1 - W μ := measurable_const.sub hW_m
  have hm2 : Measurable fun p : X × Measure X ↦ addOneDiff W p.1 p.2 := Measurable.addOneDiff hW_m
  change eLpNorm (fun μ ↦ 1 - W μ) 2 P ≤ eLpNorm (fun p : X × Measure X ↦ addOneDiff W p.1 p.2) 2
    (Λ.prod P)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top hm1.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top hm2.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  simpa only [ENNReal.rpow_two] using hfatou

/-! ### 3. Positivity and Pointwise Absolute Value Bounds for `poissonMehler` -/

private lemma poissonMehler_nonneg_ae {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {g : Measure X → ℝ}
    (hg : Measurable g) (hgi : Integrable g Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hnn : ∀ μ, 0 ≤ g μ) :
    ∀ᵐ μ ∂Λ.poissonLaw, 0 ≤ poissonMehler Λ u g μ := by
  have hce : ∀ᵐ ω ∂(mehlerCouplingLaw Λ), 0 ≤ poissonMehler Λ u g (mehlerBase ω) := by
    have h1 := condExp_nonneg (μ := mehlerCouplingLaw Λ)
      (m := MeasurableSpace.comap mehlerBase inferInstance)
      (Eventually.of_forall fun ω ↦ hnn (mehlerShift Λ u ω))
    filter_upwards [h1, poissonMehler_ae_eq_condExp hg hgi hu] with ω hω1 hω2
    dsimp only [Pi.zero_apply] at hω1
    rwa [hω2]
  have hS : MeasurableSet {μ : Measure X | ¬ (0 ≤ poissonMehler Λ u g μ)} :=
    (measurableSet_le measurable_const (measurable_poissonMehler Λ u g)).compl
  rw [ae_iff]
  change Λ.poissonLaw {μ : Measure X | ¬ (0 ≤ poissonMehler Λ u g μ)} = 0
  rw [← (measurePreserving_mehlerBase Λ).measure_preimage hS.nullMeasurableSet]
  exact ae_iff.mp hce

private lemma poissonMehler_mono_ae {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {g₁ g₂ : Measure X → ℝ}
    (h₁ : Measurable g₁) (h₂ : Measurable g₂)
    (hi₁ : Integrable g₁ Λ.poissonLaw) (hi₂ : Integrable g₂ Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hle : ∀ μ, g₁ μ ≤ g₂ μ) :
    poissonMehler Λ u g₁ ≤ᵐ[Λ.poissonLaw] poissonMehler Λ u g₂ := by
  have hmp_s := measurePreserving_mehlerShift Λ hu
  have hi₁_s : Integrable (fun ω ↦ g₁ (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
    (hmp_s.integrable_comp h₁.aestronglyMeasurable).mpr hi₁
  have hi₂_s : Integrable (fun ω ↦ g₂ (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
    (hmp_s.integrable_comp h₂.aestronglyMeasurable).mpr hi₂
  have hce : (fun ω ↦ poissonMehler Λ u g₁ (mehlerBase ω)) ≤ᵐ[mehlerCouplingLaw Λ]
      fun ω ↦ poissonMehler Λ u g₂ (mehlerBase ω) := by
    have hm := condExp_mono hi₁_s hi₂_s (Eventually.of_forall fun ω ↦ hle (mehlerShift Λ u ω))
      (m := MeasurableSpace.comap mehlerBase inferInstance)
    filter_upwards [hm, poissonMehler_ae_eq_condExp h₁ hi₁ hu,
      poissonMehler_ae_eq_condExp h₂ hi₂ hu] with ω hω1 hω2 hω3
    rwa [hω2, hω3]
  have hS : MeasurableSet {μ : Measure X | ¬ (poissonMehler Λ u g₁ μ ≤ poissonMehler Λ u g₂ μ)} :=
    (measurableSet_le (measurable_poissonMehler Λ u g₁) (measurable_poissonMehler Λ u g₂)).compl
  change ∀ᵐ μ ∂Λ.poissonLaw, poissonMehler Λ u g₁ μ ≤ poissonMehler Λ u g₂ μ
  rw [ae_iff]
  change Λ.poissonLaw {μ : Measure X | ¬ (poissonMehler Λ u g₁ μ ≤ poissonMehler Λ u g₂ μ)} = 0
  rw [← (measurePreserving_mehlerBase Λ).measure_preimage hS.nullMeasurableSet]
  exact ae_iff.mp hce

private lemma poissonMehler_neg_ae_eq {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {g : Measure X → ℝ}
    (hg : Measurable g) (hgi : Integrable g Λ.poissonLaw) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    poissonMehler Λ u (fun μ ↦ -g μ) =ᵐ[Λ.poissonLaw] fun μ ↦ -poissonMehler Λ u g μ := by
  have hg_neg : Measurable fun μ ↦ -g μ := hg.neg
  have hce : (fun ω ↦ poissonMehler Λ u (fun μ ↦ -g μ) (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
      fun ω ↦ -poissonMehler Λ u g (mehlerBase ω) := by
    have hn := condExp_neg (fun ω ↦ g (mehlerShift Λ u ω))
      (MeasurableSpace.comap mehlerBase inferInstance) (μ := mehlerCouplingLaw Λ)
    filter_upwards [hn, poissonMehler_ae_eq_condExp hg_neg hgi.neg hu,
      poissonMehler_ae_eq_condExp hg hgi hu] with ω h1 h2 h3
    rw [h2, h3]
    exact h1
  exact ae_eq_of_ae_eq_comp_mehlerBase (measurable_poissonMehler Λ u _)
    (measurable_poissonMehler Λ u g).neg hce

private lemma abs_poissonMehler_le_ae {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {g : Measure X → ℝ}
    (hg : Measurable g) (hgi : Integrable g Λ.poissonLaw) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ μ ∂Λ.poissonLaw,
      |poissonMehler Λ u g μ| ≤ poissonMehler Λ u (fun ν ↦ |g ν|) μ := by
  have hg_abs : Measurable fun ν ↦ |g ν| := measurable_abs_comp hg
  have hgi_abs : Integrable (fun ν ↦ |g ν|) Λ.poissonLaw := hgi.abs
  have hg_neg : Measurable fun ν ↦ -g ν := hg.neg
  have hpos := poissonMehler_mono_ae hg hg_abs hgi hgi_abs hu (fun ν ↦ le_abs_self (g ν))
  have hneg := poissonMehler_mono_ae hg_neg hg_abs hgi.neg hgi_abs hu (fun ν ↦ neg_le_abs (g ν))
  have hneq := poissonMehler_neg_ae_eq hg hgi hu
  filter_upwards [hpos, hneg, hneq] with μ hp hn hne
  rw [hne] at hn
  exact abs_le.mpr ⟨by linarith, hp⟩

/-! ### 4. Tonelli Swap and `addTwoDiff` Integrability from Finite `A2` -/

private lemma lintegral_prod_prod_swap_snd {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {f : X → X → X → ℝ≥0∞}
    (hf : Measurable fun q : X × X × X ↦ f q.1 q.2.1 q.2.2) :
    ∫⁻ q : X × X × X, f q.1 q.2.1 q.2.2 ∂(Λ.prod (Λ.prod Λ)) =
      ∫⁻ z : X, ∫⁻ p : X × X, f p.1 p.2 z ∂(Λ.prod Λ) ∂Λ := by
  rw [lintegral_prod _ hf.aemeasurable]
  have hf1 : ∀ x₁ : X, Measurable fun p : X × X ↦ f x₁ p.1 p.2 :=
    fun x₁ ↦ hf.comp (measurable_const.prodMk measurable_id)
  have hinner1 (x₁ : X) :
      ∫⁻ p : X × X, f x₁ p.1 p.2 ∂(Λ.prod Λ) = ∫⁻ z, ∫⁻ x₂, f x₁ x₂ z ∂Λ ∂Λ := by
    rw [lintegral_prod _ (hf1 x₁).aemeasurable, lintegral_lintegral_swap (hf1 x₁).aemeasurable]
  simp_rw [hinner1]
  have hm_swap : Measurable fun q : (X × X) × X ↦ f q.1.1 q.2 q.1.2 :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hm_x1z : Measurable fun p : X × X ↦ ∫⁻ x₂, f p.1 x₂ p.2 ∂Λ :=
    hm_swap.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_x1z.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  have hfz : Measurable fun p : X × X ↦ f p.1 p.2 z :=
    hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (lintegral_prod _ hfz.aemeasurable).symm

private lemma measurable_addTwoDiff_sq_mul {X : Type*} [MeasurableSpace X]
    {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable fun q : (X × X × X) × Measure X ↦
      ENNReal.ofReal (addTwoDiff F q.1.1 q.1.2.2 q.2 ^ 2 *
        addTwoDiff F q.1.2.1 q.1.2.2 q.2 ^ 2) :=
  let hD2_m : Measurable fun q : X × X × Measure X ↦ addTwoDiff F q.1 q.2.1 q.2.2 :=
    Measurable.addTwoDiff hF
  (((hD2_m.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      measurable_snd))).pow_const 2).mul
    ((hD2_m.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))).pow_const 2)).ennreal_ofReal

private lemma ae_integrable_addTwoDiff_of_ne_top {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (hA2 : ∫⁻ q : X × X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw ∂(Λ.prod (Λ.prod Λ)) ≠ ⊤) :
    (∀ᵐ z ∂Λ, ∫⁻ p : X × X, ∫⁻ μ,
        ENNReal.ofReal (addTwoDiff F p.1 z μ ^ 2 * addTwoDiff F p.2 z μ ^ 2)
          ∂Λ.poissonLaw ∂(Λ.prod Λ) < ⊤) ∧
      (∀ᵐ z ∂Λ, ∀ᵐ x ∂Λ, Integrable (addTwoDiff F x z) Λ.poissonLaw) ∧
      (∀ᵐ q : X × X ∂(Λ.prod Λ), Integrable (addTwoDiff F q.1 q.2) Λ.poissonLaw) := by
  let P := Λ.poissonLaw
  let D2 := addTwoDiff F
  have hD2_m : Measurable fun q : X × X × Measure X ↦ D2 q.1 q.2.1 q.2.2 :=
    Measurable.addTwoDiff hF.measurable
  have hD2_pair : Measurable fun q : (X × X) × Measure X ↦ D2 q.1.1 q.1.2 q.2 :=
    hD2_m.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let f : X → X → X → ℝ≥0∞ := fun x₁ x₂ z ↦
    ∫⁻ μ, ENNReal.ofReal (D2 x₁ z μ ^ 2 * D2 x₂ z μ ^ 2) ∂P
  have hf_m : Measurable fun q : X × X × X ↦ f q.1 q.2.1 q.2.2 :=
    (measurable_addTwoDiff_sq_mul hF.measurable).lintegral_prod_right'
  let I2 : X → ℝ≥0∞ := fun z ↦ ∫⁻ p : X × X, f p.1 p.2 z ∂(Λ.prod Λ)
  have hI2_m : Measurable I2 := by
    have hm_z : Measurable fun q : X × (X × X) ↦ f q.2.1 q.2.2 q.1 :=
      hf_m.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
    exact hm_z.lintegral_prod_right'
  have hI2_int : ∫⁻ z, I2 z ∂Λ ≠ ⊤ := by
    rwa [← lintegral_prod_prod_swap_snd Λ hf_m]
  have hI2_lt : ∀ᵐ z ∂Λ, I2 z < ⊤ := ae_lt_top' hI2_m.aemeasurable hI2_int
  have hzx_memLp : ∀ᵐ z ∂Λ, ∀ᵐ x ∂Λ, MemLp (fun μ ↦ D2 x z μ) 2 P := by
    filter_upwards [hI2_lt] with z hz
    let g : X → Measure X → ℝ≥0∞ := fun x μ ↦ ENNReal.ofReal (D2 x z μ ^ 2)
    have hg_m : Measurable (Function.uncurry g) :=
      ((hD2_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).pow_const
        2).ennreal_ofReal
    have hI2_eq : I2 z = ∫⁻ μ, (∫⁻ x, g x μ ∂Λ) ^ (2 : ℝ) ∂P := by
      have hm_pair : Measurable fun q : (X × X) × Measure X ↦ g q.1.1 q.2 * g q.1.2 q.2 :=
        (hg_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hg_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have heq_f (x₁ x₂ : X) : f x₁ x₂ z = ∫⁻ μ, g x₁ μ * g x₂ μ ∂P :=
        lintegral_congr fun μ ↦ ENNReal.ofReal_mul (sq_nonneg _)
      dsimp only [I2]
      simp_rw [heq_f]
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      refine lintegral_congr fun μ ↦ ?_
      have hgμ_m : AEMeasurable (fun x ↦ g x μ) Λ :=
        (hg_m.comp (measurable_id.prodMk measurable_const)).aemeasurable
      rw [lintegral_prod_mul hgμ_m hgμ_m, ENNReal.rpow_two, sq]
    let S : Measure X → ℝ≥0∞ := fun μ ↦ ∫⁻ x, g x μ ∂Λ
    have hS_m : Measurable S := hg_m.lintegral_prod_left'
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hS_m.aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) P)
    have hS_le : ∫⁻ μ, S μ ∂P ≤ I2 z ^ (1 / 2 : ℝ) := by
      refine (lintegral_congr fun μ ↦ (mul_one (S μ)).symm).trans_le (hcs.trans ?_)
      simp only [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, hI2_eq]
      exact le_rfl
    have hx_lt : ∫⁻ x, ∫⁻ μ, g x μ ∂P ∂Λ < ⊤ := by
      rw [lintegral_lintegral_swap hg_m.aemeasurable]
      exact hS_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hz.ne)
    have hgm_x : Measurable fun x ↦ ∫⁻ μ, g x μ ∂P := hg_m.lintegral_prod_right'
    filter_upwards [ae_lt_top' hgm_x.aemeasurable hx_lt.ne] with x hx
    have hxm : Measurable fun μ ↦ D2 x z μ :=
      hD2_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [memLp_two_iff_integrable_sq hxm.aestronglyMeasurable]
    refine ⟨(hxm.pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, g, Real.eNorm_eq_ofReal_abs, abs_pow, sq_abs] using hx
  have hzx_int : ∀ᵐ z ∂Λ, ∀ᵐ x ∂Λ, Integrable (D2 x z) P :=
    hzx_memLp.mono fun _ h ↦ h.mono fun _ hx ↦ hx.integrable one_le_two
  have hS_int : MeasurableSet {q : X × X | Integrable (D2 q.1 q.2) P} := by
    rw [show {q : X × X | Integrable (D2 q.1 q.2) P} =
        {q : X × X | ∫⁻ μ, ‖D2 q.1 q.2 μ‖ₑ ∂P < ⊤} by
      ext q
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨(hD2_pair.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, h⟩⟩]
    exact measurableSet_lt hD2_pair.eNorm.lintegral_prod_right' measurable_const
  have hswap : ∀ᵐ q : X × X ∂(Λ.prod Λ), Integrable (D2 q.2 q.1) P :=
    (Measure.ae_prod_iff_ae_ae (hS_int.preimage measurable_swap)).mpr hzx_int
  have hprod : ∀ᵐ q : X × X ∂(Λ.prod Λ), Integrable (D2 q.1 q.2) P :=
    (Measure.measurePreserving_swap (μ := Λ) (ν := Λ)).quasiMeasurePreserving.ae hswap
  exact ⟨hI2_lt, hzx_int, hprod⟩

/-! ### 5. Unified Minkowski-Fubini Pairing for `poissonMehlerParam` -/

private lemma fubini_Ioc_integral_mul_le {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    {Λ : Measure X} [SigmaFinite Λ] {να : Measure α} [SigmaFinite να]
    {M : X → Measure X → ℝ} {B₀ : α → Measure X → ℝ} {φ : X → α} {c : ℝ → ℝ}
    (hMm : Measurable (Function.uncurry M)) (hB₀m : Measurable (Function.uncurry B₀))
    (hφ : Measurable φ) (hc_m : Measurable c) (hc_bd : ∀ u ∈ Ioc (0 : ℝ) 1, |c u| ≤ 1)
    (hB_int : ∀ᵐ x ∂Λ, Integrable (B₀ (φ x)) Λ.poissonLaw)
    (hPM : ∀ᵐ x ∂Λ, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ να B₀ u (φ x) =ᵐ[Λ.poissonLaw] poissonMehler Λ u (B₀ (φ x)))
    (hPM_abs : ∀ᵐ x ∂Λ, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ να (fun a ν ↦ |B₀ a ν|) u (φ x) =ᵐ[Λ.poissonLaw]
        poissonMehler Λ u (fun ν ↦ |B₀ (φ x) ν|))
    (hR : ∫⁻ p : X × X,
      (∫⁻ μ, ENNReal.ofReal (M p.1 μ ^ 2 * M p.2 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (B₀ (φ p.1) μ ^ 2 * B₀ (φ p.2) μ ^ 2) ∂Λ.poissonLaw) ^
        (1 / 2 : ℝ) ∂(Λ.prod Λ) < ⊤) :
    let P := Λ.poissonLaw
    let PM := poissonMehlerParam Λ να B₀
    let R := ∫⁻ p : X × X,
      (∫⁻ μ, ENNReal.ofReal (M p.1 μ ^ 2 * M p.2 μ ^ 2) ∂P) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (B₀ (φ p.1) μ ^ 2 * B₀ (φ p.2) μ ^ 2) ∂P) ^ (1 / 2 : ℝ)
      ∂(Λ.prod Λ)
    (∀ᵐ μ ∂P, Integrable (fun x ↦ M x μ * ∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) Λ) ∧
      (∀ᵐ μ ∂P,
        (∫ x, M x μ * (∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) ∂Λ) =
          ∫ u in Ioc (0 : ℝ) 1, c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1,
        ∫⁻ μ, ENNReal.ofReal ((c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ) ^ 2) ∂P ≤
          ENNReal.ofReal (c u ^ 2) * R) := by
  intro P PM R
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hPM_m : Measurable fun p : ℝ × α × Measure X ↦ PM p.1 p.2.1 p.2.2 :=
    measurable_poissonMehlerParam_uncurry Λ να B₀
  have hPM_φ_m (u : ℝ) : Measurable fun q : X × Measure X ↦ PM u (φ q.1) q.2 :=
    hPM_m.comp (measurable_const.prodMk ((hφ.comp measurable_fst).prodMk measurable_snd))
  have h_c : ∀ u ∈ Ioc (0 : ℝ) 1,
      ∫⁻ μ, ENNReal.ofReal ((c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ) ^ 2) ∂P ≤
        ENNReal.ofReal (c u ^ 2) * R := by
    intro u hu
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
    have h_le := (lintegral_sq_integral_mul_poissonMehlerParam_le hMm hB₀m hφ hu_cc hB_int
      (hPM.mono fun x hx ↦ hx u hu_cc)).2
    have hm_int : Measurable fun μ ↦ ENNReal.ofReal ((∫ x, M x μ * PM u (φ x) μ ∂Λ) ^ 2) :=
      (((hMm.mul (hPM_φ_m u)).stronglyMeasurable.integral_prod_left'.measurable).pow_const
        2).ennreal_ofReal
    have heq (μ : Measure X) :
        ENNReal.ofReal ((c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ) ^ 2) =
          ENNReal.ofReal (c u ^ 2) * ENNReal.ofReal ((∫ x, M x μ * PM u (φ x) μ ∂Λ) ^ 2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [heq]
    rw [lintegral_const_mul _ hm_int]
    exact mul_le_mul_of_nonneg_left h_le bot_le
  let absB₀ : α → Measure X → ℝ := fun a ν ↦ |B₀ a ν|
  let absPM := poissonMehlerParam Λ να absB₀
  have habsB₀_m : Measurable (Function.uncurry absB₀) := measurable_abs_comp hB₀m
  have habsPM_m : Measurable fun p : ℝ × α × Measure X ↦ absPM p.1 p.2.1 p.2.2 :=
    measurable_poissonMehlerParam_uncurry Λ να absB₀
  let H : Measure X → ℝ → ℝ≥0∞ := fun μ u ↦
    ∫⁻ x, ‖M x μ * (c u * PM u (φ x) μ)‖ₑ ∂Λ
  have hH_m : Measurable (Function.uncurry H) := by
    have hm_integrand : Measurable fun q : (Measure X × ℝ) × X ↦
        ‖M q.2 q.1.1 * (c q.1.2 * PM q.1.2 (φ q.2) q.1.1)‖ₑ :=
      ((hMm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        ((hc_m.comp (measurable_snd.comp measurable_fst)).mul
          (hPM_m.comp ((measurable_snd.comp measurable_fst).prodMk
            ((hφ.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)))))).eNorm
    exact hm_integrand.lintegral_prod_right'
  have hH_sq_le : ∀ᵐ u ∂νI, ∫⁻ μ, H μ u ^ (2 : ℝ) ∂P ≤ R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
    have h_abs := lintegral_sq_integral_mul_poissonMehlerParam_le (A := fun x μ ↦ |M x μ|)
      (B₀ := absB₀) (measurable_abs_comp hMm) habsB₀_m hφ hu_cc (hB_int.mono fun _ hx ↦ hx.abs)
      (hPM_abs.mono fun x hx ↦ hx u hu_cc)
    have hR_eq : (∫⁻ p : X × X,
        (∫⁻ μ, ENNReal.ofReal (|M p.1 μ| ^ 2 * |M p.2 μ| ^ 2) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (absB₀ (φ p.1) μ ^ 2 * absB₀ (φ p.2) μ ^ 2) ∂P) ^
          (1 / 2 : ℝ) ∂(Λ.prod Λ)) = R := by
      dsimp only [R, P, absB₀]
      simp only [sq_abs]
    rw [hR_eq] at h_abs
    have h_abs_int : ∀ᵐ μ ∂P, Integrable (fun x ↦ |M x μ| * absPM u (φ x) μ) Λ := h_abs.1 hR
    have h_pt_x : ∀ᵐ x ∂Λ, ∀ᵐ μ ∂P,
        |PM u (φ x) μ| ≤ absPM u (φ x) μ ∧ 0 ≤ absPM u (φ x) μ := by
      filter_upwards [hB_int, hPM, hPM_abs] with x hx_int hx_pm hx_apm
      have hx_m : Measurable (B₀ (φ x)) :=
        hB₀m.comp ((hφ.comp measurable_const).prodMk measurable_id)
      have hx_abs_m : Measurable fun ν ↦ |B₀ (φ x) ν| := measurable_abs_comp hx_m
      have h1 := abs_poissonMehler_le_ae hx_m hx_int hu_cc
      have h2 := poissonMehler_nonneg_ae hx_abs_m hx_int.abs hu_cc (fun ν ↦ abs_nonneg _)
      filter_upwards [hx_pm u hu_cc, hx_apm u hu_cc, h1, h2] with μ hμ1 hμ2 hμ3 hμ4
      dsimp only [PM, absPM]
      rw [hμ1, hμ2]
      exact ⟨hμ3, hμ4⟩
    have hS_pt : MeasurableSet {q : X × Measure X |
        |PM u (φ q.1) q.2| ≤ absPM u (φ q.1) q.2 ∧ 0 ≤ absPM u (φ q.1) q.2} := by
      have hm1 : Measurable fun q : X × Measure X ↦ PM u (φ q.1) q.2 := hPM_φ_m u
      have hm2 : Measurable fun q : X × Measure X ↦ absPM u (φ q.1) q.2 :=
        habsPM_m.comp (measurable_const.prodMk ((hφ.comp measurable_fst).prodMk measurable_snd))
      exact (measurableSet_le (measurable_abs_comp hm1) hm2).inter
        (measurableSet_le measurable_const hm2)
    have h_pt_μ := ae_swap_of_ae_ae hS_pt h_pt_x
    have hH_le_μ : ∀ᵐ μ ∂P,
        H μ u ^ (2 : ℝ) ≤ ENNReal.ofReal ((∫ x, |M x μ| * absPM u (φ x) μ ∂Λ) ^ 2) := by
      filter_upwards [h_abs_int, h_pt_μ] with μ hμ_int hμ_pt
      have h_int_nn : 0 ≤ ∫ x, |M x μ| * absPM u (φ x) μ ∂Λ :=
        integral_nonneg_of_ae (hμ_pt.mono fun x hx ↦ mul_nonneg (abs_nonneg _) hx.2)
      have hH_le : H μ u ≤ ENNReal.ofReal (∫ x, |M x μ| * absPM u (φ x) μ ∂Λ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hμ_int
          (hμ_pt.mono fun x hx ↦ mul_nonneg (abs_nonneg _) hx.2)]
        refine lintegral_mono_ae (hμ_pt.mono fun x hx ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_mul]
        have hcu : |c u| * |PM u (φ x) μ| ≤ 1 * absPM u (φ x) μ :=
          mul_le_mul (hc_bd u hu) hx.1 (abs_nonneg _) zero_le_one
        nlinarith [abs_nonneg (M x μ)]
      calc H μ u ^ (2 : ℝ)
          ≤ (ENNReal.ofReal (∫ x, |M x μ| * absPM u (φ x) μ ∂Λ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hH_le (by norm_num)
        _ = ENNReal.ofReal ((∫ x, |M x μ| * absPM u (φ x) μ ∂Λ) ^ 2) := by
            rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow h_int_nn]
    exact (lintegral_mono_ae hH_le_μ).trans h_abs.2
  have hmink : (∫⁻ μ, (∫⁻ u, H μ u ∂νI) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
      ∫⁻ u, (∫⁻ μ, H μ u ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ∂νI :=
    TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := νI) (f := H) hH_m.aemeasurable (by norm_num)
  have hrhs_le : ∫⁻ u, (∫⁻ μ, H μ u ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ∂νI ≤ R ^ (1 / 2 : ℝ) := by
    calc ∫⁻ u, (∫⁻ μ, H μ u ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ∂νI
        ≤ ∫⁻ _u, R ^ (1 / 2 : ℝ) ∂νI :=
          lintegral_mono_ae (hH_sq_le.mono fun _ hu ↦ ENNReal.rpow_le_rpow hu (by norm_num))
      _ = R ^ (1 / 2 : ℝ) := by simp
  have hlhs_lt : ∫⁻ μ, (∫⁻ u, H μ u ∂νI) ^ (2 : ℝ) ∂P < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp
      ((hmink.trans hrhs_le).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hR.ne))
  have hae_fin : ∀ᵐ μ ∂P, ∫⁻ u, H μ u ∂νI < ⊤ := by
    have hm_S : Measurable fun μ ↦ (∫⁻ u, H μ u ∂νI) ^ (2 : ℝ) :=
      (hH_m.lintegral_prod_right').pow_const 2
    filter_upwards [ae_lt_top' hm_S.aemeasurable hlhs_lt.ne] with μ hμ
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hμ
  have hae_ab : ∀ᵐ μ ∂P,
      Integrable (fun x ↦ M x μ * ∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) Λ ∧
      (∫ x, M x μ * (∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) ∂Λ) =
        ∫ u in Ioc (0 : ℝ) 1, c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ := by
    filter_upwards [hae_fin] with μ hμ
    let fμ : ℝ × X → ℝ := fun q ↦ M q.2 μ * (c q.1 * PM q.1 (φ q.2) μ)
    have hfμ_m : Measurable fμ :=
      (hMm.comp (measurable_snd.prodMk measurable_const)).mul
        ((hc_m.comp measurable_fst).mul
          (hPM_m.comp (measurable_fst.prodMk
            ((hφ.comp measurable_snd).prodMk measurable_const))))
    have hfμ_int : Integrable fμ (νI.prod Λ) := by
      refine ⟨hfμ_m.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hfμ_m.eNorm.aemeasurable]
      exact hμ
    have h_int_x : Integrable (fun x ↦ M x μ * ∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) Λ := by
      simpa only [fμ, integral_const_mul] using hfμ_int.integral_prod_right
    have h_fubini :
        (∫ x, M x μ * (∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) ∂Λ) =
          ∫ u in Ioc (0 : ℝ) 1, c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ := by
      have h1 := (integral_prod_symm _ hfμ_int).symm.trans (integral_prod _ hfμ_int)
      have hlhs : (∫ x, M x μ * (∫ u in Ioc (0 : ℝ) 1, c u * PM u (φ x) μ) ∂Λ) =
          ∫ x, ∫ u, fμ (u, x) ∂νI ∂Λ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ (integral_const_mul _ _).symm)
      have hrhs : (∫ u in Ioc (0 : ℝ) 1, c u * ∫ x, M x μ * PM u (φ x) μ ∂Λ) =
          ∫ u, ∫ x, fμ (u, x) ∂Λ ∂νI := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only [fμ]
        simp_rw [← mul_assoc, mul_comm (M _ μ) (c u), mul_assoc]
        exact (integral_const_mul _ _).symm
      rw [hlhs, hrhs]
      exact h1
    exact ⟨h_int_x, h_fubini⟩
  exact ⟨hae_ab.mono fun _ h ↦ h.1, hae_ab.mono fun _ h ↦ h.2, h_c⟩

/-! ### 6. Decomposition of `addOneDiff (poissonSteinWeight Λ F)` and Minkowski Bounds -/

private lemma eLpNorm_Ioc_integral_mul_le {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {g : ℝ → X × Measure X → ℝ}
    (hg : Measurable (Function.uncurry g)) {c : ℝ → ℝ} (hc : Measurable c)
    {K : X → ℝ≥0∞} (hK_m : Measurable K) {A : ℝ≥0∞} (hKA : ∫⁻ z, K z ∂Λ = A)
    (hbd : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂Λ,
      ∫⁻ μ, ENNReal.ofReal (g u (z, μ) ^ 2) ∂Λ.poissonLaw ≤ ENNReal.ofReal (c u ^ 2) * K z) :
    eLpNorm (fun q : X × Measure X ↦ ∫ u in Ioc (0 : ℝ) 1, g u q) 2 (Λ.prod Λ.poissonLaw) ≤
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal |c u|) * A ^ (1 / 2 : ℝ) := by
  let P := Λ.poissonLaw
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hbd_u : ∀ᵐ u ∂νI, eLpNorm (g u) 2 (Λ.prod P) ≤ ENNReal.ofReal |c u| * A ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hm_u : Measurable (g u) := hg.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm_u.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hlint_eq : (∫⁻ q : X × Measure X, ‖g u q‖ₑ ^ (2 : ℝ) ∂(Λ.prod P)) =
        ∫⁻ z, ∫⁻ μ, ENNReal.ofReal (g u (z, μ) ^ 2) ∂P ∂Λ := by
      rw [lintegral_prod _ (hm_u.eNorm.pow_const 2).aemeasurable]
      refine lintegral_congr fun z ↦ lintegral_congr fun μ ↦ ?_
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hlint_le : ∫⁻ z, ∫⁻ μ, ENNReal.ofReal (g u (z, μ) ^ 2) ∂P ∂Λ ≤
        ENNReal.ofReal (c u ^ 2) * A := by
      calc ∫⁻ z, ∫⁻ μ, ENNReal.ofReal (g u (z, μ) ^ 2) ∂P ∂Λ
          ≤ ∫⁻ z, ENNReal.ofReal (c u ^ 2) * K z ∂Λ := lintegral_mono_ae (hbd u hu)
        _ = ENNReal.ofReal (c u ^ 2) * ∫⁻ z, K z ∂Λ := lintegral_const_mul _ hK_m
        _ = ENNReal.ofReal (c u ^ 2) * A := by rw [hKA]
    rw [hlint_eq]
    calc (∫⁻ z, ∫⁻ μ, ENNReal.ofReal (g u (z, μ) ^ 2) ∂P ∂Λ) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (c u ^ 2) * A) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ = ENNReal.ofReal (c u ^ 2) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal |c u| * A ^ (1 / 2 : ℝ) := by
          rw [← sq_abs (c u), ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
            ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
  refine (minkowski_Ioc_eLpNorm_two_le hg hbd_u).trans_eq ?_
  exact lintegral_mul_const _ (measurable_abs_comp hc).ennreal_ofReal

private lemma integral_Ioc_abs_id_eq_half :
    ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal |u| = ENNReal.ofReal (1 / 2) := by
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  have hi : Integrable (fun u : ℝ ↦ u) νI :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (continuous_id.intervalIntegrable 0 1)
  have hae : (fun u : ℝ ↦ ENNReal.ofReal |u|) =ᵐ[νI] fun u ↦ ENNReal.ofReal u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by dsimp only; rw [abs_of_pos hu.1]
  rw [lintegral_congr_ae hae]
  change ∫⁻ u, ENNReal.ofReal u ∂νI = ENNReal.ofReal (1 / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hu.1.le)]
  change ENNReal.ofReal (∫ u in Ioc (0 : ℝ) 1, u) = ENNReal.ofReal (1 / 2)
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private def steinI1 {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (z : X) : ℝ≥0∞ :=
  ∫⁻ p : X × X,
    (∫⁻ μ, ENNReal.ofReal (addOneDiff F p.1 μ ^ 2 * addOneDiff F p.2 μ ^ 2)
      ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
    (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 z μ ^ 2 * addTwoDiff F p.2 z μ ^ 2)
      ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod Λ)

private def steinI2 {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (z : X) : ℝ≥0∞ :=
  ∫⁻ p : X × X,
    ∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 z μ ^ 2 * addTwoDiff F p.2 z μ ^ 2)
      ∂Λ.poissonLaw ∂(Λ.prod Λ)

private def steinG1 {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (u : ℝ) (q : X × Measure X) : ℝ :=
  ∫ x, addTwoDiff F x q.1 q.2 * poissonMehlerParam Λ Λ (addOneDiff F) u x q.2 ∂Λ

private def steinG2 {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (u : ℝ) (q : X × Measure X) : ℝ :=
  u * ∫ x, addOneDiff F x q.2 *
    poissonMehlerParam Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν) u (x, q.1) q.2 ∂Λ

private def steinG3 {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (u : ℝ) (q : X × Measure X) : ℝ :=
  u * ∫ x, addTwoDiff F x q.1 q.2 *
    poissonMehlerParam Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν) u (x, q.1) q.2 ∂Λ

private lemma measurable_steinI1_and_lintegral {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable (steinI1 Λ F) ∧
      ∫⁻ z, steinI1 Λ F z ∂Λ = ∫⁻ q : X × X × X,
        (∫⁻ μ, ENNReal.ofReal (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2)
          ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod (Λ.prod Λ)) := by
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF
  let f : X → X → X → ℝ≥0∞ := fun x₁ x₂ z ↦
    (∫⁻ μ, ENNReal.ofReal (addOneDiff F x₁ μ ^ 2 * addOneDiff F x₂ μ ^ 2)
      ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
    (∫⁻ μ, ENNReal.ofReal (addTwoDiff F x₁ z μ ^ 2 * addTwoDiff F x₂ z μ ^ 2)
      ∂Λ.poissonLaw) ^ (1 / 2 : ℝ)
  have hf_m : Measurable fun q : X × X × X ↦ f q.1 q.2.1 q.2.2 := by
    have hm1 : Measurable fun q : (X × X × X) × Measure X ↦
        ENNReal.ofReal (addOneDiff F q.1.1 q.2 ^ 2 * addOneDiff F q.1.2.1 q.2 ^ 2) :=
      (((hDF_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).pow_const 2).mul
        ((hDF_m.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd)).pow_const 2)).ennreal_ofReal
    exact ((hm1.lintegral_prod_right').pow_const _).mul
      (((measurable_addTwoDiff_sq_mul hF).lintegral_prod_right').pow_const _)
  have hI_m : Measurable (steinI1 Λ F) :=
    (hf_m.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))).lintegral_prod_right'
  exact ⟨hI_m, (lintegral_prod_prod_swap_snd Λ hf_m).symm⟩

private lemma measurable_steinI2_and_lintegral {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable (steinI2 Λ F) ∧
      ∫⁻ z, steinI2 Λ F z ∂Λ = ∫⁻ q : X × X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw ∂(Λ.prod (Λ.prod Λ)) := by
  let f : X → X → X → ℝ≥0∞ := fun x₁ x₂ z ↦
    ∫⁻ μ, ENNReal.ofReal (addTwoDiff F x₁ z μ ^ 2 * addTwoDiff F x₂ z μ ^ 2) ∂Λ.poissonLaw
  have hf_m : Measurable fun q : X × X × X ↦ f q.1 q.2.1 q.2.2 :=
    (measurable_addTwoDiff_sq_mul hF).lintegral_prod_right'
  have hI_m : Measurable (steinI2 Λ F) :=
    (hf_m.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))).lintegral_prod_right'
  exact ⟨hI_m, (lintegral_prod_prod_swap_snd Λ hf_m).symm⟩

private lemma measurable_steinG1 {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (steinG1 Λ F)) := by
  have hD2_m : Measurable fun q : X × X × Measure X ↦ addTwoDiff F q.1 q.2.1 q.2.2 :=
    Measurable.addTwoDiff hF
  have hPM1_m := measurable_poissonMehlerParam_uncurry Λ Λ (addOneDiff F)
  have hm_int : Measurable fun r : (ℝ × X × Measure X) × X ↦
      addTwoDiff F r.2 r.1.2.1 r.1.2.2 *
        poissonMehlerParam Λ Λ (addOneDiff F) r.1.1 r.2 r.1.2.2 :=
    (hD2_m.comp (measurable_snd.prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))).mul
      (hPM1_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  exact hm_int.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_steinG2 {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (steinG2 Λ F)) := by
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF
  have hPM2_m := measurable_poissonMehlerParam_uncurry Λ (Λ.prod Λ)
    (fun (r : X × X) ν ↦ addTwoDiff F r.1 r.2 ν)
  have hm_int : Measurable fun r : (ℝ × X × Measure X) × X ↦
      addOneDiff F r.2 r.1.2.2 *
        poissonMehlerParam Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν)
          r.1.1 (r.2, r.1.2.1) r.1.2.2 :=
    (hDF_m.comp (measurable_snd.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul
      (hPM2_m.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  exact measurable_fst.mul hm_int.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_steinG3 {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (steinG3 Λ F)) := by
  have hD2_m : Measurable fun q : X × X × Measure X ↦ addTwoDiff F q.1 q.2.1 q.2.2 :=
    Measurable.addTwoDiff hF
  have hPM2_m := measurable_poissonMehlerParam_uncurry Λ (Λ.prod Λ)
    (fun (r : X × X) ν ↦ addTwoDiff F r.1 r.2 ν)
  have hm_int : Measurable fun r : (ℝ × X × Measure X) × X ↦
      addTwoDiff F r.2 r.1.2.1 r.1.2.2 *
        poissonMehlerParam Λ (Λ.prod Λ) (fun r ν ↦ addTwoDiff F r.1 r.2 ν)
          r.1.1 (r.2, r.1.2.1) r.1.2.2 :=
    (hD2_m.comp (measurable_snd.prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))).mul
      (hPM2_m.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  exact measurable_fst.mul hm_int.stronglyMeasurable.integral_prod_right'.measurable

private lemma ae_integrable_steinWeight_integrand {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) :
    (∀ᵐ q : X × Measure X ∂(Λ.prod Λ.poissonLaw),
        Integrable (fun x ↦ addOneDiff F x q.2 *
          (-addOneDiff (poissonPseudoInvOU Λ F) x q.2)) Λ) ∧
      (∀ᵐ q : X × Measure X ∂(Λ.prod Λ.poissonLaw),
        Integrable (fun x ↦ addOneDiff F x (q.2 + Measure.dirac q.1) *
          (-addOneDiff (poissonPseudoInvOU Λ F) x (q.2 + Measure.dirac q.1))) Λ) := by
  let P := Λ.poissonLaw
  let H := poissonPseudoInvOU Λ F
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hDH_m : Measurable (Function.uncurry (addOneDiff H)) :=
    Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)
  have h_prod_int : Integrable (fun p : X × Measure X ↦
      addOneDiff F p.1 p.2 * (-addOneDiff H p.1 p.2)) (Λ.prod P) :=
    hF.memLp_addOneDiff.integrable_mul
      (inPoissonSobolev_poissonPseudoInvOU Λ F).memLp_addOneDiff.neg
  have h_base_int_μ : ∀ᵐ μ ∂P, Integrable (fun x ↦ addOneDiff F x μ * (-addOneDiff H x μ)) Λ :=
    h_prod_int.prod_left_ae
  have hS_Wint : MeasurableSet {μ : Measure X |
      Integrable (fun x ↦ addOneDiff F x μ * (-addOneDiff H x μ)) Λ} := by
    rw [show {μ : Measure X | Integrable (fun x ↦ addOneDiff F x μ * (-addOneDiff H x μ)) Λ} =
        {μ : Measure X | ∫⁻ x, ‖addOneDiff F x μ * (-addOneDiff H x μ)‖ₑ ∂Λ < ⊤} by
      ext μ
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨((hDF_m.mul hDH_m.neg).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
          h⟩⟩]
    exact measurableSet_lt (hDF_m.mul hDH_m.neg).eNorm.lintegral_prod_left' measurable_const
  have h_base_int_prod : ∀ᵐ q : X × Measure X ∂(Λ.prod P),
      Integrable (fun x ↦ addOneDiff F x q.2 * (-addOneDiff H x q.2)) Λ :=
    (Measure.ae_prod_iff_ae_ae (hS_Wint.preimage measurable_snd)).mpr
      (Eventually.of_forall fun _ ↦ h_base_int_μ)
  have h_add_int_prod : ∀ᵐ q : X × Measure X ∂(Λ.prod P),
      Integrable (fun x ↦ addOneDiff F x (q.2 + Measure.dirac q.1) *
        (-addOneDiff H x (q.2 + Measure.dirac q.1))) Λ := by
    let S : Set (Measure X) := {μ : Measure X |
      Integrable (fun x ↦ addOneDiff F x μ * (-addOneDiff H x μ)) Λ}
    let ok : Measure X → ℝ := S.indicator fun _ ↦ 1
    have hok_m : Measurable ok := measurable_const.indicator hS_Wint
    have hok_ae : ok =ᵐ[P] fun _ ↦ 1 :=
      h_base_int_μ.mono fun μ hμ ↦ indicator_of_mem hμ _
    filter_upwards [ae_add_dirac_of_ae_eq hok_m measurable_const hok_ae] with q hq
    by_contra hnot
    have hnot' : q.2 + Measure.dirac q.1 ∉ S := hnot
    simp only [ok, indicator_of_notMem hnot'] at hq
    exact zero_ne_one hq
  exact ⟨h_base_int_prod, h_add_int_prod⟩

private lemma steinWeight_slice_bounds {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (hD1_int : ∀ᵐ x ∂Λ, Integrable (addOneDiff F x) Λ.poissonLaw)
    (hPM1 : ∀ᵐ x ∂Λ, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ Λ (addOneDiff F) u x =ᵐ[Λ.poissonLaw]
        poissonMehler Λ u (addOneDiff F x))
    (hPM1_abs : ∀ᵐ x ∂Λ, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ Λ (fun x ν ↦ |addOneDiff F x ν|) u x =ᵐ[Λ.poissonLaw]
        poissonMehler Λ u (fun ν ↦ |addOneDiff F x ν|))
    (hOU1 : ∀ᵐ μ ∂Λ.poissonLaw, ∀ᵐ x ∂Λ,
      -addOneDiff (poissonPseudoInvOU Λ F) x μ =
        ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u x μ)
    {z : X} (hz1 : steinI1 Λ F z < ⊤) (hz2 : steinI2 Λ F z < ⊤)
    (hzx_i : ∀ᵐ x ∂Λ, Integrable (addTwoDiff F x z) Λ.poissonLaw)
    (hz_pm2 : ∀ᵐ x ∂Λ, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ (Λ.prod Λ) (fun (r : X × X) ν ↦ addTwoDiff F r.1 r.2 ν) u (x, z)
        =ᵐ[Λ.poissonLaw] poissonMehler Λ u (addTwoDiff F x z))
    (hz_apm2 : ∀ᵐ x ∂Λ, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ (Λ.prod Λ) (fun (r : X × X) ν ↦ |addTwoDiff F r.1 r.2 ν|) u (x, z)
        =ᵐ[Λ.poissonLaw] poissonMehler Λ u (fun ν ↦ |addTwoDiff F x z ν|))
    (hz_ou2 : ∀ᵐ μ ∂Λ.poissonLaw, ∀ᵐ x ∂Λ,
      -addTwoDiff (poissonPseudoInvOU Λ F) x z μ =
        ∫ u in Ioc (0 : ℝ) 1, u * poissonMehlerParam Λ (Λ.prod Λ)
          (fun (r : X × X) ν ↦ addTwoDiff F r.1 r.2 ν) u (x, z) μ)
    (hz_bi : ∀ᵐ μ ∂Λ.poissonLaw, Integrable (fun x ↦
      addOneDiff F x μ * (-addOneDiff (poissonPseudoInvOU Λ F) x μ)) Λ)
    (hz_ai : ∀ᵐ μ ∂Λ.poissonLaw, Integrable (fun x ↦
      addOneDiff F x (μ + Measure.dirac z) *
        (-addOneDiff (poissonPseudoInvOU Λ F) x (μ + Measure.dirac z))) Λ) :
    (∀ u ∈ Ioc (0 : ℝ) 1,
      ∫⁻ μ, ENNReal.ofReal (steinG1 Λ F u (z, μ) ^ 2) ∂Λ.poissonLaw ≤
        ENNReal.ofReal ((1 : ℝ) ^ 2) * steinI1 Λ F z) ∧
    (∀ u ∈ Ioc (0 : ℝ) 1,
      ∫⁻ μ, ENNReal.ofReal (steinG2 Λ F u (z, μ) ^ 2) ∂Λ.poissonLaw ≤
        ENNReal.ofReal (u ^ 2) * steinI1 Λ F z) ∧
    (∀ u ∈ Ioc (0 : ℝ) 1,
      ∫⁻ μ, ENNReal.ofReal (steinG3 Λ F u (z, μ) ^ 2) ∂Λ.poissonLaw ≤
        ENNReal.ofReal (u ^ 2) * steinI2 Λ F z) ∧
    (∀ᵐ μ ∂Λ.poissonLaw, addOneDiff (poissonSteinWeight Λ F) z μ =
      (∫ u in Ioc (0 : ℝ) 1, steinG1 Λ F u (z, μ)) +
      (∫ u in Ioc (0 : ℝ) 1, steinG2 Λ F u (z, μ)) +
      (∫ u in Ioc (0 : ℝ) 1, steinG3 Λ F u (z, μ))) := by
  let P := Λ.poissonLaw
  let H := poissonPseudoInvOU Λ F
  let D2_pair : (X × X) → Measure X → ℝ := fun r ν ↦ addTwoDiff F r.1 r.2 ν
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hD2_m : Measurable fun q : X × X × Measure X ↦ addTwoDiff F q.1 q.2.1 q.2.2 :=
    Measurable.addTwoDiff hF.measurable
  have hD2z_m : Measurable (Function.uncurry fun x μ ↦ addTwoDiff F x z μ) :=
    hD2_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hD2_pair_m : Measurable (Function.uncurry D2_pair) :=
    hD2_m.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hφ_z : Measurable fun x : X ↦ (x, z) := measurable_id.prodMk measurable_const
  have hz1_swap : (∫⁻ p : X × X,
      (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 z μ ^ 2 * addTwoDiff F p.2 z μ ^ 2)
        ∂P) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (addOneDiff F p.1 μ ^ 2 * addOneDiff F p.2 μ ^ 2)
        ∂P) ^ (1 / 2 : ℝ) ∂(Λ.prod Λ)) < ⊤ :=
    (lintegral_congr fun p ↦ mul_comm _ _).trans_lt hz1
  have hfub1 := fubini_Ioc_integral_mul_le
    (M := fun x μ ↦ addTwoDiff F x z μ) (B₀ := addOneDiff F) (φ := fun x ↦ x)
    (c := fun _ ↦ 1) hD2z_m hDF_m measurable_id measurable_const (fun _ _ ↦ by norm_num)
    hD1_int hPM1 hPM1_abs hz1_swap
  have hfub2 := fubini_Ioc_integral_mul_le
    (M := addOneDiff F) (B₀ := D2_pair) (φ := fun x ↦ (x, z)) (c := fun u ↦ u)
    hDF_m hD2_pair_m hφ_z measurable_id (fun u hu ↦ by rw [abs_of_pos hu.1]; exact hu.2)
    hzx_i hz_pm2 hz_apm2 hz1
  have hR3_eq : (∫⁻ p : X × X,
      (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 z μ ^ 2 * addTwoDiff F p.2 z μ ^ 2)
        ∂P) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (D2_pair (p.1, z) μ ^ 2 * D2_pair (p.2, z) μ ^ 2)
        ∂P) ^ (1 / 2 : ℝ) ∂(Λ.prod Λ)) = steinI2 Λ F z := by
    refine lintegral_congr fun p ↦ ?_
    dsimp only [D2_pair]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hfub3 := fubini_Ioc_integral_mul_le
    (M := fun x μ ↦ addTwoDiff F x z μ) (B₀ := D2_pair) (φ := fun x ↦ (x, z)) (c := fun u ↦ u)
    hD2z_m hD2_pair_m hφ_z measurable_id (fun u hu ↦ by rw [abs_of_pos hu.1]; exact hu.2)
    hzx_i hz_pm2 hz_apm2 (hR3_eq.symm ▸ hz2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    calc ∫⁻ μ, ENNReal.ofReal (steinG1 Λ F u (z, μ) ^ 2) ∂P
        = ∫⁻ μ, ENNReal.ofReal ((1 * ∫ x, addTwoDiff F x z μ *
            poissonMehlerParam Λ Λ (addOneDiff F) u x μ ∂Λ) ^ 2) ∂P := by
          simp only [steinG1, one_mul]
      _ ≤ ENNReal.ofReal ((1 : ℝ) ^ 2) * _ := hfub1.2.2 u hu
      _ = ENNReal.ofReal ((1 : ℝ) ^ 2) * steinI1 Λ F z := by
          congr 1; exact lintegral_congr fun p ↦ mul_comm _ _
  · intro u hu
    exact hfub2.2.2 u hu
  · intro u hu
    exact (hfub3.2.2 u hu).trans_eq (by rw [hR3_eq])
  · let J1 : X → Measure X → ℝ := fun x μ ↦
      ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u x μ
    let J2 : X → Measure X → ℝ := fun x μ ↦
      ∫ u in Ioc (0 : ℝ) 1, u * poissonMehlerParam Λ (Λ.prod Λ) D2_pair u (x, z) μ
    filter_upwards [hfub1.1, hfub1.2.1, hfub2.1, hfub2.2.1, hfub3.1, hfub3.2.1,
      hOU1, hz_ou2, hz_bi, hz_ai] with μ hi1 hf1 hi2 hf2 hi3 hf3 hμ_ou1 hμ_ou2 hμ_bi hμ_ai
    have hi1' : Integrable (fun x ↦ addTwoDiff F x z μ * J1 x μ) Λ := by
      simpa only [J1, one_mul] using hi1
    have hi2' : Integrable (fun x ↦ addOneDiff F x μ * J2 x μ) Λ := by
      simpa only [J2, D2_pair] using hi2
    have hi3' : Integrable (fun x ↦ addTwoDiff F x z μ * J2 x μ) Λ := by
      simpa only [J2, D2_pair] using hi3
    have h_eq1 : (∫ x, addTwoDiff F x z μ * (-addOneDiff H x μ) ∂Λ) =
        ∫ u in Ioc (0 : ℝ) 1, steinG1 Λ F u (z, μ) := by
      have hcongr : (fun x ↦ addTwoDiff F x z μ * (-addOneDiff H x μ)) =ᵐ[Λ]
          fun x ↦ addTwoDiff F x z μ * J1 x μ :=
        hμ_ou1.mono fun x hx ↦ by dsimp only [H]; rw [hx]
      rw [integral_congr_ae hcongr]
      simpa only [steinG1, J1, one_mul] using hf1
    have h_eq2 : (∫ x, addOneDiff F x μ * (-addTwoDiff H x z μ) ∂Λ) =
        ∫ u in Ioc (0 : ℝ) 1, steinG2 Λ F u (z, μ) := by
      have hcongr : (fun x ↦ addOneDiff F x μ * (-addTwoDiff H x z μ)) =ᵐ[Λ]
          fun x ↦ addOneDiff F x μ * J2 x μ :=
        hμ_ou2.mono fun x hx ↦ by dsimp only [H]; rw [hx]
      rw [integral_congr_ae hcongr]
      simpa only [steinG2, J2, D2_pair] using hf2
    have h_eq3 : (∫ x, addTwoDiff F x z μ * (-addTwoDiff H x z μ) ∂Λ) =
        ∫ u in Ioc (0 : ℝ) 1, steinG3 Λ F u (z, μ) := by
      have hcongr : (fun x ↦ addTwoDiff F x z μ * (-addTwoDiff H x z μ)) =ᵐ[Λ]
          fun x ↦ addTwoDiff F x z μ * J2 x μ :=
        hμ_ou2.mono fun x hx ↦ by dsimp only [H]; rw [hx]
      rw [integral_congr_ae hcongr]
      simpa only [steinG3, J2, D2_pair] using hf3
    have hi1_h : Integrable (fun x ↦ addTwoDiff F x z μ * (-addOneDiff H x μ)) Λ :=
      hi1'.congr (hμ_ou1.mono fun x hx ↦ by dsimp only [H, J1]; rw [hx.symm])
    have hi2_h : Integrable (fun x ↦ addOneDiff F x μ * (-addTwoDiff H x z μ)) Λ :=
      hi2'.congr (hμ_ou2.mono fun x hx ↦ by dsimp only [H, J2, D2_pair]; rw [hx.symm])
    have hi3_h : Integrable (fun x ↦ addTwoDiff F x z μ * (-addTwoDiff H x z μ)) Λ :=
      hi3'.congr (hμ_ou2.mono fun x hx ↦ by dsimp only [H, J2, D2_pair]; rw [hx.symm])
    have hpt (x : X) :
        addOneDiff F x (μ + Measure.dirac z) * (-addOneDiff H x (μ + Measure.dirac z)) -
            addOneDiff F x μ * (-addOneDiff H x μ) =
          (addTwoDiff F x z μ * (-addOneDiff H x μ) +
            addOneDiff F x μ * (-addTwoDiff H x z μ)) +
            addTwoDiff F x z μ * (-addTwoDiff H x z μ) := by
      have h1 : addOneDiff F x (μ + Measure.dirac z) =
          addOneDiff F x μ + addTwoDiff F x z μ := by
        simp only [addTwoDiff_apply, addOneDiff_apply]; ring
      have h2 : -addOneDiff H x (μ + Measure.dirac z) =
          -addOneDiff H x μ + (-addTwoDiff H x z μ) := by
        simp only [addTwoDiff_apply, addOneDiff_apply]; ring
      rw [h1, h2]; ring
    rw [addOneDiff_apply, poissonSteinWeight_apply, poissonSteinWeight_apply,
      ← integral_sub hμ_ai hμ_bi, integral_congr_ae (Eventually.of_forall hpt),
      ← h_eq1, ← h_eq2, ← h_eq3]
    exact (integral_add (hi1_h.add hi2_h) hi3_h).trans (congrArg (· + _) (integral_add hi1_h hi2_h))

private lemma eLpNorm_addOneDiff_steinWeight_le_raw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hA1 : ∫⁻ z, steinI1 Λ F z ∂Λ ≠ ⊤) (hA2 : ∫⁻ z, steinI2 Λ F z ∂Λ ≠ ⊤) :
    eLpNorm (fun q : X × Measure X ↦ addOneDiff (poissonSteinWeight Λ F) q.1 q.2) 2
        (Λ.prod Λ.poissonLaw) ≤
      2 * (∫⁻ z, steinI1 Λ F z ∂Λ) ^ (1 / 2 : ℝ) + (∫⁻ z, steinI2 Λ F z ∂Λ) ^ (1 / 2 : ℝ) := by
  let P := Λ.poissonLaw
  let A1 := ∫⁻ z, steinI1 Λ F z ∂Λ
  let A2 := ∫⁻ z, steinI2 Λ F z ∂Λ
  obtain ⟨hI1_m, _⟩ := measurable_steinI1_and_lintegral Λ hF.measurable
  obtain ⟨hI2_m, hI2_eq⟩ := measurable_steinI2_and_lintegral Λ hF.measurable
  have hI1_lt : ∀ᵐ z ∂Λ, steinI1 Λ F z < ⊤ := ae_lt_top' hI1_m.aemeasurable hA1
  obtain ⟨hI2_lt, hzx_int, hD2_int⟩ :=
    ae_integrable_addTwoDiff_of_ne_top hF (hI2_eq ▸ hA2)
  have hDF_m : Measurable (Function.uncurry (addOneDiff F)) := Measurable.addOneDiff hF.measurable
  have hD2_pair : Measurable (Function.uncurry fun (r : X × X) ν ↦ addTwoDiff F r.1 r.2 ν) :=
    (Measurable.addTwoDiff hF.measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hD1_int : ∀ᵐ x ∂Λ, Integrable (addOneDiff F x) P :=
    ae_integrable_addOneDiff_of_memLp_two hF.measurable hF.memLp
  have hPM1 := poissonMehlerParam_ae_eq_poissonMehler hDF_m hD1_int
  have hPM1_abs := poissonMehlerParam_ae_eq_poissonMehler (measurable_abs_comp hDF_m)
    (hD1_int.mono fun _ hx ↦ hx.abs)
  have hPM2 := poissonMehlerParam_ae_eq_poissonMehler hD2_pair hD2_int
  have hPM2_abs := poissonMehlerParam_ae_eq_poissonMehler (measurable_abs_comp hD2_pair)
    (hD2_int.mono fun _ hx ↦ hx.abs)
  have hOU1 : ∀ᵐ μ ∂P, ∀ᵐ x ∂Λ,
      -addOneDiff (poissonPseudoInvOU Λ F) x μ =
        ∫ u in Ioc (0 : ℝ) 1, poissonMehlerParam Λ Λ (addOneDiff F) u x μ :=
    ae_ae_snd_of_ae_prod (addOneDiff_poissonPseudoInvOU_ae_eq_integral hF hmean)
  have hOU2 : ∀ᵐ z ∂Λ, ∀ᵐ μ ∂P, ∀ᵐ x ∂Λ,
      -addTwoDiff (poissonPseudoInvOU Λ F) x z μ =
        ∫ u in Ioc (0 : ℝ) 1, u * poissonMehlerParam Λ (Λ.prod Λ)
          (fun (r : X × X) ν ↦ addTwoDiff F r.1 r.2 ν) u (x, z) μ :=
    Measure.ae_ae_of_ae_prod
      (ae_ae_snd_of_ae_prod (addTwoDiff_poissonPseudoInvOU_ae_eq_integral hF hmean))
  obtain ⟨h_bi, h_ai⟩ := ae_integrable_steinWeight_integrand Λ hF
  have hz_all : ∀ᵐ z ∂Λ,
      (∀ u ∈ Ioc (0 : ℝ) 1,
        ∫⁻ μ, ENNReal.ofReal (steinG1 Λ F u (z, μ) ^ 2) ∂P ≤
          ENNReal.ofReal ((1 : ℝ) ^ 2) * steinI1 Λ F z) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1,
        ∫⁻ μ, ENNReal.ofReal (steinG2 Λ F u (z, μ) ^ 2) ∂P ≤
          ENNReal.ofReal (u ^ 2) * steinI1 Λ F z) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1,
        ∫⁻ μ, ENNReal.ofReal (steinG3 Λ F u (z, μ) ^ 2) ∂P ≤
          ENNReal.ofReal (u ^ 2) * steinI2 Λ F z) ∧
      (∀ᵐ μ ∂P, addOneDiff (poissonSteinWeight Λ F) z μ =
        (∫ u in Ioc (0 : ℝ) 1, steinG1 Λ F u (z, μ)) +
        (∫ u in Ioc (0 : ℝ) 1, steinG2 Λ F u (z, μ)) +
        (∫ u in Ioc (0 : ℝ) 1, steinG3 Λ F u (z, μ))) := by
    filter_upwards [hI1_lt, hI2_lt, hzx_int, ae_ae_snd_of_ae_prod hPM2,
      ae_ae_snd_of_ae_prod hPM2_abs, hOU2, Measure.ae_ae_of_ae_prod h_bi,
      Measure.ae_ae_of_ae_prod h_ai] with
      z hz1 hz2 hzx_i hz_pm2 hz_apm2 hz_ou2 hz_bi hz_ai
    exact steinWeight_slice_bounds Λ hF hD1_int hPM1 hPM1_abs hOU1 hz1 hz2 hzx_i hz_pm2 hz_apm2
      hz_ou2 hz_bi hz_ai
  have hg1_m := measurable_steinG1 Λ hF.measurable
  have hg2_m := measurable_steinG2 Λ hF.measurable
  have hg3_m := measurable_steinG3 Λ hF.measurable
  let T1 : X × Measure X → ℝ := fun q ↦ ∫ u in Ioc (0 : ℝ) 1, steinG1 Λ F u q
  let T2 : X × Measure X → ℝ := fun q ↦ ∫ u in Ioc (0 : ℝ) 1, steinG2 Λ F u q
  let T3 : X × Measure X → ℝ := fun q ↦ ∫ u in Ioc (0 : ℝ) 1, steinG3 Λ F u q
  have hS_eq : MeasurableSet {q : X × Measure X |
      addOneDiff (poissonSteinWeight Λ F) q.1 q.2 = T1 q + T2 q + T3 q} :=
    measurableSet_eq_fun (Measurable.addOneDiff (measurable_poissonSteinWeight hF.measurable))
      (((measurable_integral_Ioc hg1_m).add (measurable_integral_Ioc hg2_m)).add
        (measurable_integral_Ioc hg3_m))
  have hW_ae_sum : (fun q : X × Measure X ↦ addOneDiff (poissonSteinWeight Λ F) q.1 q.2)
      =ᵐ[Λ.prod P] fun q ↦ T1 q + T2 q + T3 q :=
    (Measure.ae_prod_iff_ae_ae hS_eq).mpr (hz_all.mono fun _ h ↦ h.2.2.2)
  have hT1_le : eLpNorm T1 2 (Λ.prod P) ≤ A1 ^ (1 / 2 : ℝ) := by
    have hbd := eLpNorm_Ioc_integral_mul_le hg1_m measurable_const hI1_m rfl
      (fun u hu ↦ hz_all.mono fun z hz ↦ hz.1 u hu)
    simpa only [abs_one, ENNReal.ofReal_one, setLIntegral_one, Real.volume_Ioc, sub_zero, one_mul]
      using hbd
  have hT2_le : eLpNorm T2 2 (Λ.prod P) ≤ ENNReal.ofReal (1 / 2) * A1 ^ (1 / 2 : ℝ) := by
    have hbd := eLpNorm_Ioc_integral_mul_le hg2_m (c := fun u ↦ u) measurable_id hI1_m rfl
      (fun u hu ↦ hz_all.mono fun z hz ↦ hz.2.1 u hu)
    rwa [integral_Ioc_abs_id_eq_half] at hbd
  have hT3_le : eLpNorm T3 2 (Λ.prod P) ≤ ENNReal.ofReal (1 / 2) * A2 ^ (1 / 2 : ℝ) := by
    have hbd := eLpNorm_Ioc_integral_mul_le hg3_m (c := fun u ↦ u) measurable_id hI2_m rfl
      (fun u hu ↦ hz_all.mono fun z hz ↦ hz.2.2.1 u hu)
    rwa [integral_Ioc_abs_id_eq_half] at hbd
  have h_tri : eLpNorm (fun q : X × Measure X ↦ addOneDiff (poissonSteinWeight Λ F) q.1 q.2) 2
      (Λ.prod P) ≤ eLpNorm T1 2 (Λ.prod P) + eLpNorm T2 2 (Λ.prod P) + eLpNorm T3 2 (Λ.prod P) :=
    by
    rw [eLpNorm_congr_ae hW_ae_sum]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
  have hc1 : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) ≤ 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num),
      ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hc2 : ENNReal.ofReal (1 / 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc eLpNorm (fun q : X × Measure X ↦ addOneDiff (poissonSteinWeight Λ F) q.1 q.2) 2 (Λ.prod P)
      ≤ eLpNorm T1 2 (Λ.prod P) + eLpNorm T2 2 (Λ.prod P) + eLpNorm T3 2 (Λ.prod P) := h_tri
    _ ≤ A1 ^ (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2) * A1 ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (1 / 2) * A2 ^ (1 / 2 : ℝ) :=
        add_le_add (add_le_add hT1_le hT2_le) hT3_le
    _ = (1 + ENNReal.ofReal (1 / 2)) * A1 ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (1 / 2) * A2 ^ (1 / 2 : ℝ) := by rw [add_mul, one_mul]
    _ ≤ 2 * A1 ^ (1 / 2 : ℝ) + 1 * A2 ^ (1 / 2 : ℝ) := by gcongr
    _ = 2 * A1 ^ (1 / 2 : ℝ) + A2 ^ (1 / 2 : ℝ) := by rw [one_mul]

/-! ### 7. Main Theorem: Raw Second-Order Poincaré Stein Weight Bound -/

/-- **Raw second-order Poincaré `L²` bound** on `1 - poissonSteinWeight Λ F` for centered,
unit-variance Poisson functionals `F ∈ InPoissonSobolev Λ`. -/
theorem eLpNorm_one_sub_steinWeight_le_raw
    {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) :
    eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ≤
      2 * (∫⁻ q : X × X × X,
          (∫⁻ μ, ENNReal.ofReal (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2)
            ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
          (∫⁻ μ, ENNReal.ofReal
            (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
            ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod (Λ.prod Λ))) ^ (1 / 2 : ℝ) +
        (∫⁻ q : X × X × X,
          ∫⁻ μ, ENNReal.ofReal
            (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
            ∂Λ.poissonLaw ∂(Λ.prod (Λ.prod Λ))) ^ (1 / 2 : ℝ) := by
  have hI1_eq := (measurable_steinI1_and_lintegral Λ hF.measurable).2
  have hI2_eq := (measurable_steinI2_and_lintegral Λ hF.measurable).2
  rw [← hI1_eq, ← hI2_eq]
  by_cases hA1 : ∫⁻ z, steinI1 Λ F z ∂Λ = ⊤
  · rw [hA1, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by norm_num), top_add]
    exact le_top
  by_cases hA2 : ∫⁻ z, steinI2 Λ F z ∂Λ = ⊤
  · rw [hA2, ENNReal.top_rpow_of_pos (by norm_num), add_top]
    exact le_top
  exact (eLpNorm_one_sub_steinWeight_le_addOneDiff hF hvar).trans
    (eLpNorm_addOneDiff_steinWeight_le_raw Λ F hF hmean hA1 hA2)

end SteinWeightBounds

end PaperLib.ProbabilityTheory
