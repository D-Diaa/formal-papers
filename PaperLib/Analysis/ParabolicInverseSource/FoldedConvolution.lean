module

public import PaperLib.Analysis.ParabolicInverseSource.StrongH21
public import PaperLib.Analysis.ParabolicInverseSource.TimeMollification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Folded Temporal Kernel Convolutions and Strong $H^{2,1}$ Mollified Identities

This module develops temporal mollification with even endpoint reflection (`foldTime`) for
square-integrable product fields and strong parabolic Sobolev functions
`TauCeti.PDE.IsParabolicStrongH21Dirichlet` on finite time intervals $[a, b]$ ($a < b$):

1. **Folded temporal convolutions (`timeFoldConv`, `timeFoldDerivConv`)**: defines
   $(K_\varepsilon *_t^{\mathrm{fold}} F)(x, t) = \int_{a'}^{b'} K_\varepsilon(t - \tau)\,
   F(x, \theta_{a,b}(\tau))\,d\tau$ and its time-derivative kernel convolution using
   `deriv (scaledMollifier K ε)`, establishing joint measurability, slice $L^2(\mu)$ regularity,
   joint $L^2(\mu \otimes \mathrm{Leb}|_{[a,b]})$ integrability, everywhere temporal
   differentiability, and $L^2$ convergence (including $\partial_t z_\varepsilon \to \partial_t z$
   via integration by parts in time).
2. **Strong $H^{2,1}$ mollified weak identities**: establishes pointwise-in-$t$ weak divergence
   integration by parts ($H^1_0(\Omega)$) and Green's first identity for both
   $(z_\varepsilon, g_\varepsilon, L_\varepsilon, h_\varepsilon)$ and
   $(\partial_t z_\varepsilon, \partial_t g_\varepsilon, \partial_t L_\varepsilon,
   \partial_t h_\varepsilon)$.

## Main declarations

* `ParabolicInverseSource.timeFoldConv`, `ParabolicInverseSource.timeFoldConv_def`,
  `ParabolicInverseSource.timeFoldConv_apply`
* `ParabolicInverseSource.timeFoldDerivConv`, `ParabolicInverseSource.timeFoldDerivConv_def`,
  `ParabolicInverseSource.timeFoldDerivConv_apply`
* `ParabolicInverseSource.sq_intervalIntegral_le_mul_integral_sq`,
  `ParabolicInverseSource.integrableOn_sq_foldTime`
* `ParabolicInverseSource.measurable_timeFoldConv`,
  `ParabolicInverseSource.measurable_timeFoldDerivConv`
* `ParabolicInverseSource.memLp_timeFoldConv_slice`,
  `ParabolicInverseSource.memLp_timeFoldDerivConv_slice`
* `ParabolicInverseSource.integrableOn_sq_timeFoldConv`,
  `ParabolicInverseSource.integrableOn_sq_timeFoldDerivConv`
* `ParabolicInverseSource.hasDerivAt_timeFoldConv`,
  `ParabolicInverseSource.continuous_timeFoldDerivConv_slice`
* `ParabolicInverseSource.tendsto_timeFoldConv_L2`,
  `ParabolicInverseSource.tendsto_timeFoldConv_euclidean_L2`,
  `ParabolicInverseSource.tendsto_timeFoldDerivConv_L2_of_ftc`
* `ParabolicInverseSource.strongH21_bulk_sq_integrableOn`,
  `ParabolicInverseSource.strongH21_bdry_sq_integrableOn`
* `ParabolicInverseSource.timeFoldConv_strongH21_div_ibp`,
  `ParabolicInverseSource.timeFoldDerivConv_strongH21_div_ibp`,
  `ParabolicInverseSource.timeFoldConv_strongH21_green`,
  `ParabolicInverseSource.timeFoldDerivConv_strongH21_green`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace ParabolicInverseSource

/-! ### Folded Temporal Kernel Convolutions -/

section FoldedConvolution

/-- Folded temporal mollification of a field `F : X × ℝ → V` over $[a, b]$ with kernel `K` at
scale `ε`. -/
@[expose]
def timeFoldConv {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → ℝ) (a b ε : ℝ) (F : X × ℝ → V) (p : X × ℝ) : V :=
  ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
    scaledMollifier K ε (p.2 - τ) • F (p.1, foldTime a b τ)

theorem timeFoldConv_def {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → ℝ) (a b ε : ℝ) (F : X × ℝ → V) :
    timeFoldConv K a b ε F = fun p ↦
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        scaledMollifier K ε (p.2 - τ) • F (p.1, foldTime a b τ) := rfl

@[simp]
theorem timeFoldConv_apply {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → ℝ) (a b ε : ℝ) (F : X × ℝ → V) (p : X × ℝ) :
    timeFoldConv K a b ε F p =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        scaledMollifier K ε (p.2 - τ) • F (p.1, foldTime a b τ) := rfl

/-- Temporal derivative kernel convolution of `F : X × ℝ → V` using `deriv (scaledMollifier K ε)`
on folded time $[a', b']$. -/
@[expose]
def timeFoldDerivConv {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → ℝ) (a b ε : ℝ) (F : X × ℝ → V) (p : X × ℝ) : V :=
  ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
    deriv (scaledMollifier K ε) (p.2 - τ) • F (p.1, foldTime a b τ)

theorem timeFoldDerivConv_def {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → ℝ) (a b ε : ℝ) (F : X × ℝ → V) :
    timeFoldDerivConv K a b ε F = fun p ↦
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        deriv (scaledMollifier K ε) (p.2 - τ) • F (p.1, foldTime a b τ) := rfl

@[simp]
theorem timeFoldDerivConv_apply {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → ℝ) (a b ε : ℝ) (F : X × ℝ → V) (p : X × ℝ) :
    timeFoldDerivConv K a b ε F p =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        deriv (scaledMollifier K ε) (p.2 - τ) • F (p.1, foldTime a b τ) := rfl

private def foldKerConv {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ker : ℝ → ℝ) (a b : ℝ) (F : X × ℝ → V) (p : X × ℝ) : V :=
  ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
    ker (p.2 - τ) • F (p.1, foldTime a b τ)

private lemma contDiff_scaledMollifier_le {m : ℕ∞ω} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ m ρ) (ε : ℝ) : ContDiff ℝ m (scaledMollifier ρ ε) := by
  simpa only [scaledMollifier_def, Function.comp_def, id_eq] using
    contDiff_const.mul (hρ.comp ((contDiff_id : ContDiff ℝ m fun t : ℝ ↦ t).div_const ε))

private lemma integrable_prod_Ioc_of_integrableOn_Icc {X W : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {a b : ℝ} {f : X × ℝ → W} [NormedAddCommGroup W]
    (hf : IntegrableOn f (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    Integrable f (μ.prod (volume.restrict (Set.Ioc a b))) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  exact hf.mono_set (Set.prod_mono_right Set.Ioc_subset_Icc_self)

private lemma integrableOn_Icc_iff_integrable_prod_Ioc {X W : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {a b : ℝ} {f : X × ℝ → W} [NormedAddCommGroup W] :
    IntegrableOn f (Set.univ ×ˢ Set.Icc a b) (μ.prod volume) ↔
      Integrable f (μ.prod (volume.restrict (Set.Ioc a b))) := by
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm]

private lemma exists_nonneg_bound_on_compact_fc {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ p ∈ K, |f p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | h_ne
  · exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn h_ne hf.abs.continuousOn
    exact ⟨|f p₀|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩

theorem sq_intervalIntegral_le_mul_integral_sq {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume u v)
    (hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume u v) :
    (∫ s in u..v, f s) ^ 2 ≤ (v - u) * ∫ s in u..v, f s ^ 2 := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < v - u := sub_pos.mpr hlt
    let I1 : ℝ := ∫ s in u..v, f s
    let I2 : ℝ := ∫ s in u..v, f s ^ 2
    let m : ℝ := I1 / (v - u)
    have hint : 0 ≤ ∫ s in u..v, (f s - m) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (f s - m) ^ 2) = fun s ↦ f s ^ 2 - 2 * m * f s + m ^ 2 :=
      funext fun _ ↦ by ring
    have hii12 : IntervalIntegrable (fun s ↦ f s ^ 2 - 2 * m * f s) volume u v :=
      hf2.sub (hf.const_mul (2 * m))
    rw [hexp, intervalIntegral.integral_add hii12 intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint hpos.le
    rw [mul_zero] at hmul
    have hrew : (v - u) * (I2 - 2 * m * I1 + (v - u) * m ^ 2) = (v - u) * I2 - I1 ^ 2 := by
      dsimp only [m]; field_simp [hpos.ne']; ring
    change 0 ≤ (v - u) * (I2 - 2 * m * I1 + (v - u) * m ^ 2) at hmul
    rw [hrew] at hmul
    linarith

theorem integrableOn_sq_foldTime {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {a b : ℝ} (hab : a < b) {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    IntegrableOn (fun p : X × ℝ ↦ ‖F (p.1, foldTime a b p.2)‖ ^ 2)
        (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume) ∧
      ∀ᵐ x ∂μ,
        IntervalIntegrable (fun τ ↦ ‖F (x, foldTime a b τ)‖ ^ 2) volume
          (a - (b - a) / 2) (b + (b - a) / 2) ∧
        IntervalIntegrable (fun τ ↦ F (x, foldTime a b τ)) volume
          (a - (b - a) / 2) (b + (b - a) / 2) := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have hfold_meas : Measurable (fun p : X × ℝ ↦ F (p.1, foldTime a b p.2)) :=
    hF_meas.comp (measurable_fst.prodMk ((continuous_foldTime hab).measurable.comp measurable_snd))
  have hfold_sq_meas : Measurable (fun p : X × ℝ ↦ ‖F (p.1, foldTime a b p.2)‖ ^ 2) :=
    (hfold_meas.norm).pow_const 2
  have hF_ind : Integrable (fun p : X × ℝ ↦
      (Set.univ ×ˢ Set.Icc a b).indicator (fun q ↦ ‖F q‖ ^ 2) p) (μ.prod volume) :=
    (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).mpr hF_sq
  have hF_prod : Integrable (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (μ.prod (volume.restrict (Set.Ioc a b))) :=
    integrable_prod_Ioc_of_integrableOn_Icc hF_sq
  have hx_sq_ae : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ ‖F (x, τ)‖ ^ 2) volume a b := by
    filter_upwards [hF_ind.prod_right_ae] with x hx
    have heq : (Set.Icc a b).indicator (fun τ ↦ ‖F (x, τ)‖ ^ 2) =
        fun τ ↦ (Set.univ ×ˢ Set.Icc a b).indicator (fun q ↦ ‖F q‖ ^ 2) (x, τ) := by
      ext τ; by_cases h : τ ∈ Set.Icc a b <;>
        simp only [Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and, h, ↓reduceIte]
    have hx_icc : IntegrableOn (fun τ ↦ ‖F (x, τ)‖ ^ 2) (Set.Icc a b) volume :=
      (integrable_indicator_iff measurableSet_Icc).mp (heq ▸ hx)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hx_icc.mono_set Set.Ioc_subset_Icc_self)
  have hx_fold : ∀ᵐ x ∂μ,
      (IntervalIntegrable (fun τ ↦ ‖F (x, foldTime a b τ)‖ ^ 2) volume a' b' ∧
        (∫ τ in a'..b', ‖F (x, foldTime a b τ)‖ ^ 2) ≤ 2 * (∫ τ in a..b, ‖F (x, τ)‖ ^ 2)) ∧
      IntervalIntegrable (fun τ ↦ F (x, foldTime a b τ)) volume a' b' := by
    filter_upwards [hx_sq_ae] with x hx_ii
    have hcomp := intervalIntegral_foldTime_comp_le hab (fun _ ↦ sq_nonneg _) hx_ii
    refine ⟨hcomp, ?_⟩
    have hfx_meas : AEStronglyMeasurable (fun τ ↦ F (x, foldTime a b τ))
        (volume.restrict (Set.Ioc a' b')) :=
      (hfold_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a' b')) := ⟨by simp⟩
    have hi_sq : Integrable (fun τ ↦ ‖F (x, foldTime a b τ)‖ ^ 2)
        (volume.restrict (Set.Ioc a' b')) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mp hcomp.1
    have hi_F : Integrable (fun τ ↦ F (x, foldTime a b τ)) (volume.restrict (Set.Ioc a' b')) :=
      (integrable_norm_iff hfx_meas).mp
        (((memLp_two_iff_integrable_sq hfx_meas.norm).mpr hi_sq).integrable one_le_two)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr hi_F
  refine ⟨?_, hx_fold.mono fun _ h ↦ ⟨h.1.1, h.2⟩⟩
  rw [integrableOn_Icc_iff_integrable_prod_Ioc]
  rw [integrable_prod_iff hfold_sq_meas.aestronglyMeasurable]
  refine ⟨hx_fold.mono fun x h ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mp h.1.1, ?_⟩
  have hx_F_left : Integrable (fun x ↦ 2 * ∫ τ in Set.Ioc a b, ‖F (x, τ)‖ ^ 2) μ :=
    hF_prod.integral_prod_left.const_mul 2
  have hmeas_norm_int : Measurable (fun x ↦
      ∫ τ in Set.Ioc a' b', ‖‖F (x, foldTime a b τ)‖ ^ 2‖) :=
    hfold_sq_meas.norm.stronglyMeasurable.integral_prod_right'.measurable
  refine hx_F_left.mono' hmeas_norm_int.aestronglyMeasurable ?_
  filter_upwards [hx_fold] with x hx
  have hnn : 0 ≤ ∫ τ in Set.Ioc a' b', ‖‖F (x, foldTime a b τ)‖ ^ 2‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have heq1 : (∫ τ in Set.Ioc a' b', ‖‖F (x, foldTime a b τ)‖ ^ 2‖) =
      ∫ τ in a'..b', ‖F (x, foldTime a b τ)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ha'b']
    exact integral_congr_ae (Eventually.of_forall fun τ ↦
      Real.norm_of_nonneg (sq_nonneg _))
  have heq2 : (∫ τ in Set.Ioc a b, ‖F (x, τ)‖ ^ 2) = ∫ τ in a..b, ‖F (x, τ)‖ ^ 2 :=
    (intervalIntegral.integral_of_le hab.le).symm
  rw [Real.norm_of_nonneg hnn, heq1, heq2]
  exact hx.1.2

private lemma measurable_foldKerConv {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {ker : ℝ → ℝ} (hker : Continuous ker) {a b : ℝ} (hab : a < b)
    {F : X × ℝ → V} (hF_meas : Measurable F) :
    Measurable (foldKerConv ker a b F) := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have heq : foldKerConv ker a b F = fun p : X × ℝ ↦
      ∫ τ in Set.Ioc a' b', ker (p.2 - τ) • F (p.1, foldTime a b τ) :=
    funext fun _ ↦ intervalIntegral.integral_of_le ha'b'
  rw [heq]
  have hmeas_arg : Measurable (fun q : (X × ℝ) × ℝ ↦
      ker (q.1.2 - q.2) • F (q.1.1, foldTime a b q.2)) :=
    (hker.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).smul
      (hF_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((continuous_foldTime hab).measurable.comp measurable_snd)))
  exact hmeas_arg.stronglyMeasurable.integral_prod_right'.measurable

private lemma foldKerConv_norm_sq_bound_of_compact {X V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ker : ℝ → ℝ} (hker : Continuous ker) {a b c d : ℝ} (hab : a < b) :
    ∃ C ≥ 0, ∀ {F : X × ℝ → V} {x : X} {t : ℝ}, t ∈ Set.Icc c d →
      IntervalIntegrable (fun τ ↦ F (x, foldTime a b τ)) volume
        (a - (b - a) / 2) (b + (b - a) / 2) →
      IntervalIntegrable (fun τ ↦ ‖F (x, foldTime a b τ)‖ ^ 2) volume
        (a - (b - a) / 2) (b + (b - a) / 2) →
      ‖foldKerConv ker a b F (x, t)‖ ^ 2 ≤
        C * ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ‖F (x, foldTime a b τ)‖ ^ 2 := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  obtain ⟨M_k, _, hMk_bd⟩ := exists_nonneg_bound_on_compact_fc
    (isCompact_Icc (a := c - b') (b := d - a')) hker
  refine ⟨M_k ^ 2 * (b' - a'), by positivity, fun {F x t} ht hF_ii hF2_ii ↦ ?_⟩
  have hk_bd : ∀ τ ∈ Set.Icc a' b', |ker (t - τ)| ≤ M_k := fun τ hτ ↦
    hMk_bd (t - τ) ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩
  have hker_F_ii : IntervalIntegrable (fun τ ↦ ‖ker (t - τ) • F (x, foldTime a b τ)‖)
      volume a' b' := by
    have hcont : Continuous (fun τ ↦ ker (t - τ)) :=
      hker.comp (continuous_const.sub continuous_id)
    exact (hF_ii.continuousOn_smul hcont.continuousOn).norm
  have hnorm_le : ‖foldKerConv ker a b F (x, t)‖ ≤
      ∫ τ in a'..b', M_k * ‖F (x, foldTime a b τ)‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm ha'b').trans ?_
    refine intervalIntegral.integral_mono_on ha'b' hker_F_ii
      (hF_ii.norm.const_mul M_k) fun τ hτ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hk_bd τ hτ) (norm_nonneg _)
  have hcs := sq_intervalIntegral_le_mul_integral_sq ha'b' hF_ii.norm hF2_ii
  have hsq_le : ‖foldKerConv ker a b F (x, t)‖ ^ 2 ≤
      (∫ τ in a'..b', M_k * ‖F (x, foldTime a b τ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [intervalIntegral.integral_const_mul, mul_pow] at hsq_le
  exact hsq_le.trans (by
    calc M_k ^ 2 * (∫ τ in a'..b', ‖F (x, foldTime a b τ)‖) ^ 2
        ≤ M_k ^ 2 * ((b' - a') * ∫ τ in a'..b', ‖F (x, foldTime a b τ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = M_k ^ 2 * (b' - a') * ∫ τ in a'..b', ‖F (x, foldTime a b τ)‖ ^ 2 := by ring)

private lemma foldKerConv_slice_memLp_and_box {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {ker : ℝ → ℝ} (hker : Continuous ker) {a b : ℝ} (hab : a < b)
    {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    (∀ t : ℝ, MemLp (fun x ↦ foldKerConv ker a b F (x, t)) 2 μ) ∧
      IntegrableOn (fun p : X × ℝ ↦ ‖foldKerConv ker a b F p‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) (μ.prod volume) := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  obtain ⟨hfold_sq_int, hx_fold_ii⟩ := integrableOn_sq_foldTime hab hF_meas hF_sq
  have hconv_meas : Measurable (foldKerConv ker a b F) := measurable_foldKerConv hker hab hF_meas
  have hfold_prod : Integrable (fun p : X × ℝ ↦ ‖F (p.1, foldTime a b p.2)‖ ^ 2)
      (μ.prod (volume.restrict (Set.Ioc a' b'))) :=
    integrable_prod_Ioc_of_integrableOn_Icc hfold_sq_int
  have hx_int_sq : Integrable (fun x ↦ ∫ τ in a'..b', ‖F (x, foldTime a b τ)‖ ^ 2) μ := by
    simpa only [intervalIntegral.integral_of_le ha'b'] using hfold_prod.integral_prod_left
  refine ⟨fun t ↦ ?_, ?_⟩
  · obtain ⟨C_t, _, hCt_bd⟩ := foldKerConv_norm_sq_bound_of_compact (X := X) (V := V) (c := t)
      (d := t) hker hab
    have hslice_meas : Measurable (fun x ↦ foldKerConv ker a b F (x, t)) :=
      hconv_meas.comp (measurable_id.prodMk measurable_const)
    rw [memLp_two_iff_integrable_sq_norm hslice_meas.aestronglyMeasurable]
    refine (hx_int_sq.const_mul C_t).mono' (hslice_meas.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hx_fold_ii] with x ⟨hx2, hx1⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hCt_bd ⟨le_rfl, le_rfl⟩ hx1 hx2
  · obtain ⟨C_ab, _, hCab_bd⟩ := foldKerConv_norm_sq_bound_of_compact (X := X) (V := V) (c := a)
      (d := b) hker hab
    rw [integrableOn_Icc_iff_integrable_prod_Ioc]
    have hbox_meas : Measurable (fun p : X × ℝ ↦ ‖foldKerConv ker a b F p‖ ^ 2) :=
      (hconv_meas.norm).pow_const 2
    have hdom : Integrable (fun p : X × ℝ ↦
        C_ab * ∫ τ in a'..b', ‖F (p.1, foldTime a b τ)‖ ^ 2)
        (μ.prod (volume.restrict (Set.Ioc a b))) := by
      have hid : (fun p : X × ℝ ↦ C_ab * ∫ τ in a'..b', ‖F (p.1, foldTime a b τ)‖ ^ 2) =
          fun p ↦ (C_ab * ∫ τ in a'..b', ‖F (p.1, foldTime a b τ)‖ ^ 2) * (1 : ℝ) :=
        funext fun _ ↦ (mul_one _).symm
      rw [hid]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
      exact (hx_int_sq.const_mul C_ab).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hbox_meas.aestronglyMeasurable ?_
    have hae_x : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc a b))),
        IntervalIntegrable (fun τ ↦ ‖F (p.1, foldTime a b τ)‖ ^ 2) volume a' b' ∧
          IntervalIntegrable (fun τ ↦ F (p.1, foldTime a b τ)) volume a' b' :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hx_fold_ii
    have hae_t : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc a b))), p.2 ∈ Set.Ioc a b :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_x, hae_t] with ⟨x, t⟩ ⟨hx2, hx1⟩ ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hCab_bd (Set.Ioc_subset_Icc_self ht) hx1 hx2

private lemma integral_foldKerConv_inner_eq {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {ker : ℝ → ℝ} (hker : Continuous ker) {a b : ℝ} (hab : a < b)
    {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    {W : X → V} (hW : MemLp W 2 μ) (t : ℝ) :
    IntervalIntegrable (fun τ ↦ ker (t - τ) * ∫ x, ⟪F (x, foldTime a b τ), W x⟫_ℝ ∂μ)
        volume (a - (b - a) / 2) (b + (b - a) / 2) ∧
      ∫ x, ⟪foldKerConv ker a b F (x, t), W x⟫_ℝ ∂μ =
        ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
          ker (t - τ) * ∫ x, ⟪F (x, foldTime a b τ), W x⟫_ℝ ∂μ := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  let μ_I : Measure ℝ := volume.restrict (Set.Ioc a' b')
  have hfin_I : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  obtain ⟨hfold_sq_int, hx_fold_ii⟩ := integrableOn_sq_foldTime hab hF_meas hF_sq
  obtain ⟨M_k, hMk_nn, hMk_bd⟩ := exists_nonneg_bound_on_compact_fc
    (isCompact_Icc (a := t - b') (b := t - a')) hker
  let H : X × ℝ → ℝ := fun q ↦ ker (t - q.2) * ⟪F (q.1, foldTime a b q.2), W q.1⟫_ℝ
  have hH_meas : AEStronglyMeasurable H (μ.prod μ_I) := by
    have h1 : AEStronglyMeasurable (fun q : X × ℝ ↦ ker (t - q.2)) (μ.prod μ_I) :=
      (hker.measurable.comp (measurable_const.sub measurable_snd)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : X × ℝ ↦ F (q.1, foldTime a b q.2)) (μ.prod μ_I) :=
      (hF_meas.comp (measurable_fst.prodMk
        ((continuous_foldTime hab).measurable.comp measurable_snd))).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun q : X × ℝ ↦ W q.1) (μ.prod μ_I) :=
      hW.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.mul (continuous_inner.comp_aestronglyMeasurable₂ h2 h3)
  have hfold_prod : Integrable (fun q : X × ℝ ↦ ‖F (q.1, foldTime a b q.2)‖ ^ 2)
      (μ.prod μ_I) :=
    integrable_prod_Ioc_of_integrableOn_Icc hfold_sq_int
  have hW_prod : Integrable (fun q : X × ℝ ↦ ‖W q.1‖ ^ 2) (μ.prod μ_I) := by
    have heq : (fun q : X × ℝ ↦ ‖W q.1‖ ^ 2) = fun q ↦ ‖W q.1‖ ^ 2 * (1 : ℝ) :=
      funext fun _ ↦ (mul_one _).symm
    rw [heq]
    exact hW.norm.integrable_sq.mul_prod (integrable_const (1 : ℝ))
  have hH_int : Integrable H (μ.prod μ_I) := by
    refine ((hfold_prod.add hW_prod).const_mul M_k).mono' hH_meas ?_
    have hq_mem : ∀ᵐ q ∂(μ.prod μ_I), q.2 ∈ Set.Ioc a' b' :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hq_mem] with ⟨x, τ⟩ hτ
    have hτ_bd : |ker (t - τ)| ≤ M_k :=
      hMk_bd (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hcs : |⟪F (x, foldTime a b τ), W x⟫_ℝ| ≤
        ‖F (x, foldTime a b τ)‖ ^ 2 + ‖W x‖ ^ 2 := by
      have h1 : |⟪F (x, foldTime a b τ), W x⟫_ℝ| ≤ ‖F (x, foldTime a b τ)‖ * ‖W x‖ :=
        abs_real_inner_le_norm _ _
      nlinarith [sq_nonneg (‖F (x, foldTime a b τ)‖ - ‖W x‖)]
    dsimp only [H, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hτ_bd hcs (abs_nonneg _) hMk_nn
  have hL : ∫ q, H q ∂(μ.prod μ_I) = ∫ x, ⟪foldKerConv ker a b F (x, t), W x⟫_ℝ ∂μ := by
    rw [MeasureTheory.integral_prod H hH_int]
    refine integral_congr_ae ?_
    filter_upwards [hx_fold_ii] with x ⟨_, hx_ii⟩
    have hcont : Continuous (fun τ ↦ ker (t - τ)) := hker.comp (continuous_const.sub continuous_id)
    have hsm_ii : IntervalIntegrable (fun τ ↦ ker (t - τ) • F (x, foldTime a b τ))
        volume a' b' :=
      hx_ii.continuousOn_smul hcont.continuousOn
    have hcomm := (innerSL ℝ (W x)).intervalIntegral_comp_comm hsm_ii
    dsimp only [foldKerConv]
    rw [← intervalIntegral.integral_of_le ha'b']
    calc ∫ τ in a'..b', H (x, τ)
        = ∫ τ in a'..b', (innerSL ℝ (W x)) (ker (t - τ) • F (x, foldTime a b τ)) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            dsimp only [H]
            change ker (t - τ) * ⟪F (x, foldTime a b τ), W x⟫_ℝ =
              ⟪W x, ker (t - τ) • F (x, foldTime a b τ)⟫_ℝ
            rw [inner_smul_right, real_inner_comm]
      _ = (innerSL ℝ (W x)) (∫ τ in a'..b', ker (t - τ) • F (x, foldTime a b τ)) := hcomm
      _ = ⟪∫ τ in a'..b', ker (t - τ) • F (x, foldTime a b τ), W x⟫_ℝ := by
          exact real_inner_comm _ _
  have hR_ii : IntervalIntegrable
      (fun τ ↦ ker (t - τ) * ∫ x, ⟪F (x, foldTime a b τ), W x⟫_ℝ ∂μ) volume a' b' := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr ?_
    refine hH_int.integral_prod_right.congr (Eventually.of_forall fun τ ↦ ?_)
    dsimp only [H]
    exact integral_const_mul (ker (t - τ)) (fun x ↦ ⟪F (x, foldTime a b τ), W x⟫_ℝ)
  have hR : ∫ q, H q ∂(μ.prod μ_I) =
      ∫ τ in a'..b', ker (t - τ) * ∫ x, ⟪F (x, foldTime a b τ), W x⟫_ℝ ∂μ := by
    rw [MeasureTheory.integral_prod_symm H hH_int, ← intervalIntegral.integral_of_le ha'b']
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [H]
    exact integral_const_mul (ker (t - τ)) (fun x ↦ ⟪F (x, foldTime a b τ), W x⟫_ℝ)
  exact ⟨hR_ii, hL.symm.trans hR⟩

private lemma hasDerivAt_foldKerConv {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ker : ℝ → ℝ} (hker : ContDiff ℝ 1 ker)
    {a b : ℝ} (hab : a < b) {F : X × ℝ → V} {x : X}
    (hF_ii : IntervalIntegrable (fun τ ↦ F (x, foldTime a b τ)) volume
      (a - (b - a) / 2) (b + (b - a) / 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ foldKerConv ker a b F (x, s))
      (foldKerConv (deriv ker) a b F (x, t)) t := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  let μ_I : Measure ℝ := volume.restrict (Set.Ioc a' b')
  have hfin_I : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  have hderiv_cont : Continuous (deriv ker) := hker.continuous_deriv le_rfl
  obtain ⟨M_d, _, hMd_bd⟩ := exists_nonneg_bound_on_compact_fc
    (isCompact_Icc (a := (t - 1) - b') (b := (t + 1) - a')) hderiv_cont
  have hF_I : Integrable (fun τ ↦ F (x, foldTime a b τ)) μ_I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mp hF_ii
  have hF_meas : AEStronglyMeasurable (fun τ ↦ F (x, foldTime a b τ)) μ_I :=
    hF_I.aestronglyMeasurable
  have hker_sub : Continuous (fun τ ↦ ker (t - τ)) :=
    hker.continuous.comp (continuous_const.sub continuous_id)
  have hker_meas : ∀ s : ℝ, AEStronglyMeasurable
      (fun τ ↦ ker (s - τ) • F (x, foldTime a b τ)) μ_I := fun s ↦
    ((hker.continuous.comp
      (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).smul hF_meas
  have hker_int : Integrable (fun τ ↦ ker (t - τ) • F (x, foldTime a b τ)) μ_I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mp
      (hF_ii.continuousOn_smul hker_sub.continuousOn)
  have hdk_meas : AEStronglyMeasurable
      (fun τ ↦ deriv ker (t - τ) • F (x, foldTime a b τ)) μ_I :=
    ((hderiv_cont.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable).smul
      hF_meas
  have h_bound : ∀ᵐ τ ∂μ_I, ∀ s ∈ Metric.ball t 1,
      ‖deriv ker (s - τ) • F (x, foldTime a b τ)‖ ≤ M_d * ‖F (x, foldTime a b τ)‖ := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ s hs ↦ ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hbd : |deriv ker (s - τ)| ≤ M_d :=
      hMd_bd (s - τ) ⟨by linarith [hs.1, hτ.2], by linarith [hs.2, hτ.1]⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have h_diff : ∀ᵐ τ ∂μ_I, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun r ↦ ker (r - τ) • F (x, foldTime a b τ))
        (deriv ker (s - τ) • F (x, foldTime a b τ)) s := by
    refine Eventually.of_forall fun τ s _ ↦ ?_
    have h1 : HasDerivAt (fun r ↦ ker (r - τ)) (deriv ker (s - τ)) s := by
      have hd_ker : HasDerivAt ker (deriv ker (s - τ)) (s - τ) :=
        ((hker.differentiable one_ne_zero).differentiableAt).hasDerivAt
      simpa only [Function.comp_def, mul_one] using
        hd_ker.comp s ((hasDerivAt_id' s).sub_const τ)
    exact h1.smul_const (F (x, foldTime a b τ))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall hker_meas) hker_int hdk_meas h_bound
    (hF_I.norm.const_mul M_d) h_diff).2
  simpa only [foldKerConv, a', b', μ_I, intervalIntegral.integral_of_le ha'b'] using hres

end FoldedConvolution

/-! ### Public Slice, Box, Differentiability, and $L^2$ Convergence API -/

section PublicFoldConvAPI

theorem measurable_timeFoldConv {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {K : ℝ → ℝ} (hK : Continuous K) {a b : ℝ} (hab : a < b) (ε : ℝ)
    {F : X × ℝ → V} (hF_meas : Measurable F) :
    Measurable (timeFoldConv K a b ε F) :=
  measurable_foldKerConv (continuous_scaledMollifier hK ε) hab hF_meas

theorem measurable_timeFoldDerivConv {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) {a b : ℝ} (hab : a < b) (ε : ℝ)
    {F : X × ℝ → V} (hF_meas : Measurable F) :
    Measurable (timeFoldDerivConv K a b ε F) :=
  measurable_foldKerConv ((contDiff_scaledMollifier_le hK ε).continuous_deriv le_rfl) hab hF_meas

theorem memLp_timeFoldConv_slice {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {K : ℝ → ℝ} (hK : Continuous K) {a b : ℝ} (hab : a < b) (ε : ℝ)
    {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) (t : ℝ) :
    MemLp (fun x ↦ timeFoldConv K a b ε F (x, t)) 2 μ :=
  (foldKerConv_slice_memLp_and_box (continuous_scaledMollifier hK ε) hab hF_meas hF_sq).1 t

theorem memLp_timeFoldDerivConv_slice {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) {a b : ℝ} (hab : a < b) (ε : ℝ)
    {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) (t : ℝ) :
    MemLp (fun x ↦ timeFoldDerivConv K a b ε F (x, t)) 2 μ :=
  (foldKerConv_slice_memLp_and_box
    ((contDiff_scaledMollifier_le hK ε).continuous_deriv le_rfl) hab hF_meas hF_sq).1 t

theorem integrableOn_sq_timeFoldConv {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {K : ℝ → ℝ} (hK : Continuous K) {a b : ℝ} (hab : a < b) (ε : ℝ)
    {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    IntegrableOn (fun p : X × ℝ ↦ ‖timeFoldConv K a b ε F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume) :=
  (foldKerConv_slice_memLp_and_box (continuous_scaledMollifier hK ε) hab hF_meas hF_sq).2

theorem integrableOn_sq_timeFoldDerivConv {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) {a b : ℝ} (hab : a < b) (ε : ℝ)
    {F : X × ℝ → V} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    IntegrableOn (fun p : X × ℝ ↦ ‖timeFoldDerivConv K a b ε F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume) :=
  (foldKerConv_slice_memLp_and_box
    ((contDiff_scaledMollifier_le hK ε).continuous_deriv le_rfl) hab hF_meas hF_sq).2

theorem hasDerivAt_timeFoldConv {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K)
    {a b : ℝ} (hab : a < b) (ε : ℝ) {F : X × ℝ → V} {x : X}
    (hF_ii : IntervalIntegrable (fun τ ↦ F (x, foldTime a b τ)) volume
      (a - (b - a) / 2) (b + (b - a) / 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ timeFoldConv K a b ε F (x, s))
      (timeFoldDerivConv K a b ε F (x, t)) t :=
  hasDerivAt_foldKerConv (contDiff_scaledMollifier_le hK ε) hab hF_ii t

theorem continuous_timeFoldDerivConv_slice {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℝ → ℝ} (hK : ContDiff ℝ 2 K)
    {a b : ℝ} (hab : a < b) (ε : ℝ) {F : X × ℝ → V} {x : X}
    (hF_ii : IntervalIntegrable (fun τ ↦ F (x, foldTime a b τ)) volume
      (a - (b - a) / 2) (b + (b - a) / 2)) :
    Continuous (fun t ↦ timeFoldDerivConv K a b ε F (x, t)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hker : ContDiff ℝ 1 (deriv (scaledMollifier K ε)) :=
    (contDiff_scaledMollifier_le hK ε).deriv'
  exact (hasDerivAt_foldKerConv hker hab hF_ii t).continuousAt

theorem tendsto_timeFoldConv_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {F : X × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ F p ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in a..b, ∫ x, (timeFoldConv K a b (ε k) F (x, t) - F (x, t)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let F_fold : X × ℝ → ℝ := fun p ↦ F (p.1, foldTime a b p.2)
  have hF_norm_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hF_sq
  have hfold_meas : Measurable F_fold :=
    hF_meas.comp (measurable_fst.prodMk ((continuous_foldTime hab).measurable.comp measurable_snd))
  have hfold_sq : IntegrableOn (fun p : X × ℝ ↦ F_fold p ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrableOn_sq_foldTime hab hF_meas hF_norm_sq).1
  have hlim := tendsto_timeConv_L2 hab hK_cont hK_nn hK_supp hK_int hfold_meas hfold_sq
    hε_pos hε_lt hε_lim
  refine hlim.congr fun k ↦ ?_
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [timeFoldConv_apply, smul_eq_mul, F_fold]
  rw [foldTime_eq_self (Set.Ioc_subset_Icc_self ht)]

theorem tendsto_timeFoldConv_euclidean_L2 {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {F : X × ℝ → EuclideanSpace ℝ (Fin n)} (hF_meas : Measurable F)
    (hF_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in a..b, ∫ x, ‖timeFoldConv K a b (ε k) F (x, t) - F (x, t)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let F_fold : X × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ F (p.1, foldTime a b p.2)
  have hfold_meas : Measurable F_fold :=
    hF_meas.comp (measurable_fst.prodMk ((continuous_foldTime hab).measurable.comp measurable_snd))
  have hfold_sq : IntegrableOn (fun p : X × ℝ ↦ ‖F_fold p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume) :=
    (integrableOn_sq_foldTime hab hF_meas hF_sq).1
  have hlim := tendsto_timeConv_euclidean_L2 hab hK_cont hK_nn hK_supp hK_int hfold_meas hfold_sq
    hε_pos hε_lt hε_lim
  refine hlim.congr fun k ↦ ?_
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [timeFoldConv_apply, F_fold]
  rw [foldTime_eq_self (Set.Ioc_subset_Icc_self ht)]

private lemma timeFoldDerivConv_eq_timeConv_deriv_pointwise {K : ℝ → ℝ}
    (hK_cd : ContDiff ℝ 1 K) (hK_supp : ∀ t, 1 ≤ |t| → K t = 0)
    {a b ε : ℝ} (hab : a < b) (hε_pos : 0 < ε) (hε_lt : ε < (b - a) / 2)
    {f df : ℝ → ℝ} (hdf : IntervalIntegrable df volume a b)
    (hftc : ∀ τ ∈ Set.Icc a b, f τ - f a = ∫ s in a..τ, df s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        deriv (scaledMollifier K ε) (t - τ) * f (foldTime a b τ)) =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        scaledMollifier K ε (t - τ) * (foldTimeDeriv a b τ * df (foldTime a b τ)) := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  obtain ⟨hfold_ii, hfold_ftc⟩ := intervalIntegral_foldTime_ftc hab hdf hftc
  let U : ℝ → ℝ := fun τ ↦ -scaledMollifier K ε (t - τ)
  let V : ℝ → ℝ := fun τ ↦ f (foldTime a b τ)
  let β : ℝ → ℝ := fun τ ↦ deriv (scaledMollifier K ε) (t - τ)
  let α : ℝ → ℝ := fun τ ↦ foldTimeDeriv a b τ * df (foldTime a b τ)
  have hsc_cd : ContDiff ℝ 1 (scaledMollifier K ε) := contDiff_scaledMollifier_le hK_cd ε
  have hU_cont : Continuous U :=
    (hsc_cd.continuous.comp (continuous_const.sub continuous_id)).neg
  have hU_eq : U = -(fun r ↦ scaledMollifier K ε (t - r)) := rfl
  have hU_deriv : ∀ τ : ℝ, HasDerivAt U (β τ) τ := fun τ ↦ by
    have h1 : HasDerivAt (scaledMollifier K ε) (deriv (scaledMollifier K ε) (t - τ)) (t - τ) :=
      ((hsc_cd.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have h2 : HasDerivAt (fun r ↦ t - r) (-1) τ := (hasDerivAt_id' τ).const_sub t
    rw [hU_eq]
    exact ((h1.comp τ h2).neg).congr_deriv (by dsimp only [β]; ring)
  have hβ_cont : Continuous β :=
    (hsc_cd.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)
  have hU_ftc : ∀ τ ∈ Set.Icc a' b', U τ - U a' = ∫ s in a'..τ, β s := fun τ _ ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hU_deriv s)
      (hβ_cont.intervalIntegrable a' τ)).symm
  have hV_ftc : ∀ τ ∈ Set.Icc a' b', V τ - V a' = ∫ s in a'..τ, α s := fun τ hτ ↦
    hfold_ftc a' ⟨le_rfl, ha'b'⟩ τ hτ
  have hV_cont : ContinuousOn V (Set.Icc a' b') := by
    have hprim_int : ContinuousOn (fun τ ↦ ∫ s in a'..τ, α s) (Set.Icc a' b') :=
      Set.uIcc_of_le ha'b' ▸
        intervalIntegral.continuousOn_primitive_interval' hfold_ii Set.left_mem_uIcc
    have hprim : ContinuousOn (fun τ ↦ V a' + ∫ s in a'..τ, α s) (Set.Icc a' b') :=
      continuousOn_const.add hprim_int
    refine hprim.congr fun τ hτ ↦ ?_
    linarith [hV_ftc τ hτ]
  have hUα_ii : IntervalIntegrable (fun τ ↦ U τ * α τ) volume a' b' :=
    hfold_ii.continuousOn_mul hU_cont.continuousOn
  have hβV_ii : IntervalIntegrable (fun τ ↦ β τ * V τ) volume a' b' := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha'b']
    exact hβ_cont.continuousOn.mul hV_cont
  have hibp := (TauCeti.PDE.intervalIntegral_primitive_ibp ha'b' hfold_ii
    (hβ_cont.intervalIntegrable a' b') hV_ftc hU_ftc).2
  have hUa' : U a' = 0 := by
    dsimp only [U]
    rw [scaledMollifier_eq_zero_of_le_abs hK_supp hε_pos (by
      rw [abs_of_nonneg (by dsimp only [a']; linarith [ht.1, hε_lt])]
      dsimp only [a']; linarith [ht.1, hε_lt]), neg_zero]
  have hUb' : U b' = 0 := by
    dsimp only [U]
    rw [scaledMollifier_eq_zero_of_le_abs hK_supp hε_pos (by
      rw [abs_of_nonpos (by dsimp only [b']; linarith [ht.2, hε_lt])]
      dsimp only [b']; linarith [ht.2, hε_lt]), neg_zero]
  rw [hUa', hUb', mul_zero, mul_zero, sub_zero] at hibp
  have hcongr1 : (∫ τ in a'..b', V τ * β τ + α τ * U τ) =
      (∫ τ in a'..b', β τ * V τ) + ∫ τ in a'..b', U τ * α τ := by
    rw [← intervalIntegral.integral_add hβV_ii hUα_ii]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hcongr2 : (∫ τ in a'..b', scaledMollifier K ε (t - τ) * α τ) =
      -∫ τ in a'..b', U τ * α τ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [U]; ring
  rw [hcongr1] at hibp
  rw [hcongr2]
  linarith

theorem tendsto_timeFoldDerivConv_L2_of_ftc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {K : ℝ → ℝ}
    (hK_cd : ContDiff ℝ 1 K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {f df : X × ℝ → ℝ} (hdf_meas : Measurable df)
    (hdf_sq : IntegrableOn (fun p : X × ℝ ↦ df p ^ 2)
      (Set.univ ×ˢ Set.Icc a b) (μ.prod volume))
    (hftc_ae : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ df (x, τ)) volume a b ∧
      ∀ τ ∈ Set.Icc a b, f (x, τ) - f (x, a) = ∫ s in a..τ, df (x, s))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in a..b,
        ∫ x, (timeFoldDerivConv K a b (ε k) f (x, t) - df (x, t)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let F_dt : X × ℝ → ℝ := fun p ↦ foldTimeDeriv a b p.2 * df (p.1, foldTime a b p.2)
  have hFdt_meas : Measurable F_dt :=
    ((measurable_foldTimeDeriv a b).comp measurable_snd).mul
      (hdf_meas.comp
        (measurable_fst.prodMk ((continuous_foldTime hab).measurable.comp measurable_snd)))
  have hFdt_sq : IntegrableOn (fun p : X × ℝ ↦ F_dt p ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume) := by
    have hdf_norm_sq : IntegrableOn (fun p : X × ℝ ↦ ‖df p‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) (μ.prod volume) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hdf_sq
    have hfold_sq := (integrableOn_sq_foldTime hab hdf_meas hdf_norm_sq).1
    refine hfold_sq.congr_fun (fun p _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Icc)
    dsimp only [F_dt]
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : foldTimeDeriv a b p.2 ^ 2 = 1 := by
      rw [foldTimeDeriv_apply]; split_ifs <;> norm_num
    rw [h1, one_mul]
  have hlim := tendsto_timeConv_L2 hab hK_cd.continuous hK_nn hK_supp hK_int hFdt_meas hFdt_sq
    hε_pos hε_lt hε_lim
  refine hlim.congr fun k ↦ ?_
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [hftc_ae] with x ⟨hx_ii, hx_ftc⟩
  have hdt_val : F_dt (x, t) = df (x, t) := by
    dsimp only [F_dt]
    have hnot : ¬ t < a := not_lt.mpr ht.1.le
    simp [foldTimeDeriv_apply, hnot, ht.2]
  have hconv_eq : timeFoldDerivConv K a b (ε k) f (x, t) =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        scaledMollifier K (ε k) (t - τ) * F_dt (x, τ) := by
    simpa only [timeFoldDerivConv_apply, smul_eq_mul, F_dt] using
      timeFoldDerivConv_eq_timeConv_deriv_pointwise hK_cd hK_supp hab (hε_pos k) (hε_lt k)
        hx_ii hx_ftc (Set.Ioc_subset_Icc_self ht)
  rw [hconv_eq, hdt_val]

end PublicFoldConvAPI

/-! ### Strong $H^{2,1}$ Weak Divergence IBP and Green's First Identity -/

section StrongH21Identities

variable {n : ℕ}

private lemma contDiff_memLp_bulk_fc {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_compact_fc hΩ_bdd.isCompact_closure hf.continuous
  refine MemLp.of_bound hf.continuous.measurable.aestronglyMeasurable M ?_
  exact ae_restrict_of_ae_restrict_of_subset subset_closure
    ((ae_restrict_iff' measurableSet_closure).mpr (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hM x hx))

private lemma contDiff_vector_memLp_bulk_fc {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : Continuous W) :
    MemLp W 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure h_emp
    exact MemLp.of_bound hW.measurable.aestronglyMeasurable 0 (by simp [hΩe])
  · obtain ⟨x₀, _, hx₀⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn h_ne hW.norm.continuousOn
    refine MemLp.of_bound hW.measurable.aestronglyMeasurable (max 0 ‖W x₀‖) ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr
        (Eventually.of_forall fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)))

private lemma continuous_fderivDivergence_fc
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiff ℝ 1 W) :
    Continuous (fderivDivergence W) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hW).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_memLp_bdry_fc {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {D : GaussGreenBundle n}
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    MemLp ψ 2 D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, _, _, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin_bd
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_compact_fc hΩ_bdd.isCompact_closure hψ.continuous
  refine MemLp.of_bound hψ.continuous.measurable.aestronglyMeasurable M ?_
  filter_upwards [ae_iff.mpr hcompl_zero] with x hx_fr
  rw [Real.norm_eq_abs]
  exact hM x (frontier_subset_closure hx_fr)

theorem strongH21_bulk_sq_integrableOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖z p‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ‖deriv (fun τ ↦ z (p.1, τ)) p.2‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ‖Δ (fun y ↦ z (y, p.2)) p.1‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
  rcases TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz with
    ⟨hz_m, hdt_m, hg_m, hΔ_m, _, hbulk, _, _, _, _⟩
  have hbulk_univ : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
        deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2)
      (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
    have hmu_eq : ((volume.restrict Ω).prod volume).restrict (Set.univ ×ˢ Set.Icc a b) =
        volume.restrict (Ω ×ˢ Set.Icc a b) := by
      calc ((volume.restrict Ω).prod volume).restrict (Set.univ ×ˢ Set.Icc a b)
          = (volume.restrict Ω).prod (volume.restrict (Set.Icc a b)) := by
            rw [← Measure.restrict_univ (μ := volume.restrict Ω), ← Measure.prod_restrict,
              Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter]
        _ = volume.restrict (Ω ×ˢ Set.Icc a b) := by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [IntegrableOn, hmu_eq]
    exact hbulk
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hbulk_univ.mono' (hz_m.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have : 0 ≤ ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
        deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2 := by positivity
    linarith
  · refine hbulk_univ.mono' (hg_m.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : 0 ≤ z p ^ 2 + deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 +
        Δ (fun y ↦ z (y, p.2)) p.1 ^ 2 := by positivity
    linarith
  · refine hbulk_univ.mono' (hdt_m.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have : 0 ≤ z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
        Δ (fun y ↦ z (y, p.2)) p.1 ^ 2 := by positivity
    linarith
  · refine hbulk_univ.mono' (hΔ_m.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have : 0 ≤ z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
        deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 := by positivity
    linarith

theorem strongH21_bdry_sq_integrableOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ‖⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ‖ ^ 2)
        (Set.univ ×ˢ Set.Icc a b) (D.boundaryMeasure.prod volume) := by
  have : IsFiniteMeasure D.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  have hmeas_ν : Measurable D.outwardNormal :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.1
  have hcompl_zero : D.boundaryMeasure (frontier Ω)ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.1
  rcases TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz with
    ⟨_, _, hg_m, _, _, _, hbdry, _, _, _⟩
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) :=
    continuous_inner.measurable.comp (hg_m.prodMk (hmeas_ν.comp measurable_fst))
  refine ⟨hmeas, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero), Measure.prod_restrict]
  simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hbdry

private lemma foldKerConv_strongH21_div_ibp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hab : a < b)
    {ker : ℝ → ℝ} (hker : Continuous ker)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) (t : ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hW : ContDiff ℝ 1 W) :
    ∫ x in Ω, foldKerConv ker a b z (x, t) * fderivDivergence W x =
      -∫ x in Ω, ⟪foldKerConv ker a b
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t), W x⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  obtain ⟨hz_sq, hg_sq, _, _⟩ := strongH21_bulk_sq_integrableOn hz
  have hdivW_mem : MemLp (fderivDivergence W) 2 (volume.restrict Ω) := by
    have hcont := continuous_fderivDivergence_fc hW
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_compact_fc hΩ_bdd.isCompact_closure hcont
    refine MemLp.of_bound hcont.measurable.aestronglyMeasurable M ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hM x hx))
  have hW_mem : MemLp W 2 (volume.restrict Ω) := contDiff_vector_memLp_bulk_fc hΩ_bdd hW.continuous
  have hL := (integral_foldKerConv_inner_eq (μ := volume.restrict Ω) hker hab hz.measurable
    hz_sq hdivW_mem t).2
  have hR := (integral_foldKerConv_inner_eq (μ := volume.restrict Ω) hker hab
    hz.measurable_gradient hg_sq hW_mem t).2
  have hL' : (∫ x in Ω, foldKerConv ker a b z (x, t) * fderivDivergence W x) =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        ker (t - τ) * ∫ x in Ω, z (x, foldTime a b τ) * fderivDivergence W x := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hL
  rw [hL', hR, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hτ
  have hfold_ibp :=
    (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.2.2.2.2.1
      (foldTime a b τ) (foldTime_mem_Icc hab hτ) W hW
  rw [hfold_ibp]
  ring

private lemma foldKerConv_strongH21_green {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {ker : ℝ → ℝ} (hker : Continuous ker)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) (t : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Ω, (foldKerConv ker a b (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1) (x, t) * ψ x +
        ⟪foldKerConv ker a b (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t),
          gradient ψ x⟫_ℝ) =
      ∫ x, ψ x * foldKerConv ker a b
          (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, t)
        ∂D.boundaryMeasure := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  obtain ⟨_, hg_sq, _, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  obtain ⟨hh_meas, hh_sq⟩ := strongH21_bdry_sq_integrableOn hGG hz
  have hψ_bulk := contDiff_memLp_bulk_fc hΩ_bdd hψ
  have hgψ_cont : Continuous (gradient ψ) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hψ.continuous_fderiv one_ne_zero))
  have hgψ_bulk := contDiff_vector_memLp_bulk_fc hΩ_bdd hgψ_cont
  have hψ_bdry := contDiff_memLp_bdry_fc hΩ_bdd hGG hψ
  let L_ker : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ foldKerConv ker a b (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1) (x, t)
  let g_ker : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ foldKerConv ker a b (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t)
  have hL_mem : MemLp L_ker 2 (volume.restrict Ω) :=
    (foldKerConv_slice_memLp_and_box hker hab hz.measurable_laplacian hΔ_sq).1 t
  have hg_mem : MemLp g_ker 2 (volume.restrict Ω) :=
    (foldKerConv_slice_memLp_and_box hker hab hz.measurable_gradient hg_sq).1 t
  have hi1 : IntegrableOn (fun x ↦ L_ker x * ψ x) Ω volume := hL_mem.integrable_mul hψ_bulk
  have hi2 : IntegrableOn (fun x ↦ ⟪g_ker x, gradient ψ x⟫_ℝ) Ω volume :=
    hg_mem.integrable_inner hgψ_bulk
  obtain ⟨hL_ii, hL_eq⟩ := integral_foldKerConv_inner_eq (μ := volume.restrict Ω) hker hab
    hz.measurable_laplacian hΔ_sq hψ_bulk t
  obtain ⟨hg_ii, hg_eq⟩ := integral_foldKerConv_inner_eq (μ := volume.restrict Ω) hker hab
    hz.measurable_gradient hg_sq hgψ_bulk t
  obtain ⟨hh_ii, hh_eq⟩ := integral_foldKerConv_inner_eq (μ := D.boundaryMeasure) hker hab
    hh_meas hh_sq hψ_bdry t
  have hL_eq' : ∫ x in Ω, L_ker x * ψ x = ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
      ker (t - τ) * ∫ x in Ω, Δ (fun y ↦ z (y, foldTime a b τ)) x * ψ x := by
    simpa only [L_ker, RCLike.inner_apply, conj_trivial, mul_comm] using hL_eq
  have hL_ii' : IntervalIntegrable (fun τ ↦
      ker (t - τ) * ∫ x in Ω, Δ (fun y ↦ z (y, foldTime a b τ)) x * ψ x) volume
      (a - (b - a) / 2) (b + (b - a) / 2) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hL_ii
  have hh_eq' : ∫ x, ψ x * foldKerConv ker a b
        (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, t)
        ∂D.boundaryMeasure =
      ∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), ker (t - τ) *
        ∫ x, ψ x * ⟪gradient (fun y ↦ z (y, foldTime a b τ)) x, D.outwardNormal x⟫_ℝ
          ∂D.boundaryMeasure := by
    simpa only [RCLike.inner_apply, conj_trivial] using hh_eq
  have hh_ii' : IntervalIntegrable (fun τ ↦ ker (t - τ) *
      ∫ x, ψ x * ⟪gradient (fun y ↦ z (y, foldTime a b τ)) x, D.outwardNormal x⟫_ℝ
        ∂D.boundaryMeasure) volume (a - (b - a) / 2) (b + (b - a) / 2) := by
    simpa only [RCLike.inner_apply, conj_trivial] using hh_ii
  rw [integral_add hi1 hi2, hL_eq', hg_eq, hh_eq', ← intervalIntegral.integral_add hL_ii' hg_ii]
  have ha'b' : a - (b - a) / 2 ≤ b + (b - a) / 2 := by linarith
  rw [intervalIntegral.integral_of_le ha'b', intervalIntegral.integral_of_le ha'b']
  have hΔ_fold := (integrableOn_sq_foldTime hab hz.measurable_laplacian hΔ_sq).1
  have hg_fold := (integrableOn_sq_foldTime hab hz.measurable_gradient hg_sq).1
  have hΔ_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ‖Δ (fun y ↦ z (y, foldTime a b p.2)) p.1‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc (a - (b - a) / 2) (b + (b - a) / 2)))) :=
    integrable_prod_Ioc_of_integrableOn_Icc hΔ_fold
  have hg_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ‖gradient (fun y ↦ z (y, foldTime a b p.2)) p.1‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc (a - (b - a) / 2) (b + (b - a) / 2)))) :=
    integrable_prod_Ioc_of_integrableOn_Icc hg_fold
  have hae_green := ae_foldTime_mem_of_ae hab
    (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.2.2.2.2.2
  have hae_ioc := ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_green
  refine integral_congr_ae ?_
  filter_upwards [hae_ioc, hΔ_prod.prod_left_ae, hg_prod.prod_left_ae] with τ hτ hΔ_τ hg_τ
  have hΔ_meas_τ : AEStronglyMeasurable
      (fun x ↦ Δ (fun y ↦ z (y, foldTime a b τ)) x) (volume.restrict Ω) :=
    (hz.measurable_laplacian.comp
      (measurable_id.prodMk (measurable_const (a := foldTime a b τ)))).aestronglyMeasurable
  have hg_meas_τ : AEStronglyMeasurable
      (fun x ↦ gradient (fun y ↦ z (y, foldTime a b τ)) x) (volume.restrict Ω) :=
    (hz.measurable_gradient.comp
      (measurable_id.prodMk (measurable_const (a := foldTime a b τ)))).aestronglyMeasurable
  have hΔ_mem : MemLp (fun x ↦ Δ (fun y ↦ z (y, foldTime a b τ)) x) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hΔ_meas_τ).mpr hΔ_τ
  have hg_mem' : MemLp (fun x ↦ gradient (fun y ↦ z (y, foldTime a b τ)) x) 2
      (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hg_meas_τ).mpr hg_τ
  have hgr := hτ ψ hψ
  have hsum : (∫ x in Ω, Δ (fun y ↦ z (y, foldTime a b τ)) x * ψ x) +
      ∫ x in Ω, ⟪gradient (fun y ↦ z (y, foldTime a b τ)) x, gradient ψ x⟫_ℝ =
      ∫ x in Ω, (Δ (fun y ↦ z (y, foldTime a b τ)) x * ψ x +
        ⟪gradient (fun y ↦ z (y, foldTime a b τ)) x, gradient ψ x⟫_ℝ) :=
    (integral_add (hΔ_mem.integrable_mul hψ_bulk) (hg_mem'.integrable_inner hgψ_bulk)).symm
  rw [← mul_add, hsum, hgr]

theorem timeFoldConv_strongH21_div_ibp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hab : a < b)
    {K : ℝ → ℝ} (hK : Continuous K) (ε : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) (t : ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hW : ContDiff ℝ 1 W) :
    ∫ x in Ω, timeFoldConv K a b ε z (x, t) * fderivDivergence W x =
      -∫ x in Ω, ⟪timeFoldConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t), W x⟫_ℝ :=
  foldKerConv_strongH21_div_ibp hΩ_bdd hab (continuous_scaledMollifier hK ε) hz t W hW

theorem timeFoldDerivConv_strongH21_div_ibp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hab : a < b)
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) (ε : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) (t : ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hW : ContDiff ℝ 1 W) :
    ∫ x in Ω, timeFoldDerivConv K a b ε z (x, t) * fderivDivergence W x =
      -∫ x in Ω, ⟪timeFoldDerivConv K a b ε
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t), W x⟫_ℝ :=
  foldKerConv_strongH21_div_ibp hΩ_bdd hab
    ((contDiff_scaledMollifier_le hK ε).continuous_deriv le_rfl) hz t W hW

theorem timeFoldConv_strongH21_green {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {K : ℝ → ℝ} (hK : Continuous K) (ε : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) (t : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Ω, (timeFoldConv K a b ε (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1) (x, t) * ψ x +
        ⟪timeFoldConv K a b ε (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t),
          gradient ψ x⟫_ℝ) =
      ∫ x, ψ x * timeFoldConv K a b ε
          (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, t)
        ∂D.boundaryMeasure :=
  foldKerConv_strongH21_green hΩ_bdd hGG hab (continuous_scaledMollifier hK ε) hz t ψ hψ

theorem timeFoldDerivConv_strongH21_green {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) (ε : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z) (t : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Ω, (timeFoldDerivConv K a b ε (fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1) (x, t) * ψ x +
        ⟪timeFoldDerivConv K a b ε (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t),
          gradient ψ x⟫_ℝ) =
      ∫ x, ψ x * timeFoldDerivConv K a b ε
          (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, t)
        ∂D.boundaryMeasure :=
  foldKerConv_strongH21_green hΩ_bdd hGG hab
    ((contDiff_scaledMollifier_le hK ε).continuous_deriv le_rfl) hz t ψ hψ

end StrongH21Identities

end ParabolicInverseSource

end
