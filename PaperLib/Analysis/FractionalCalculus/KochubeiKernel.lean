module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import PaperLib.Analysis.CompletelyMonotone.PostWidder
import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal

/-!
# Kochubei Memory Kernels, Sonine Conjugates, and Power-Law Caputo Specialization

Analytical theory of singular memory kernels $k : \mathbb{R} \to \mathbb{R}$ governing Kochubei's
general Caputo-type fractional differential operators: half-line Laplace transforms
$\hat{k}(s) = \int_0^\infty \mathrm{e}^{-s t} k(t)\,\mathrm{d}t$, complete monotonicity, strict
positivity, long-time Cesàro decay, complete-Bernstein symbols $\Phi(s) = s \hat{k}(s)$,
almost-everywhere regularization, Banach-space midpoint-splitting convolution continuity, the
Sonine conjugate kernel $\kappa$ satisfying
$\int_0^t k(t - \tau)\,\kappa(\tau)\,\mathrm{d}\tau = 1$, and the classical Caputo kernel
$k_\alpha(t) = t^{-\alpha} / \Gamma(1 - \alpha)$ ($0 < \alpha < 1$).

## Main declarations

* `PaperLib.KochubeiFractional.kochubeiLaplace`,
  `PaperLib.KochubeiFractional.IsKochubeiKernel`,
  `PaperLib.KochubeiFractional.kochubeiBernstein`: half-line Laplace transform, Kochubei
  admissibility `(K1)–(K5)`, and Bernstein symbol $\Phi$.
* `PaperLib.KochubeiFractional.IsKochubeiKernel.isCompletelyMonotoneOnIoi`, `pos`, `antitoneOn`,
  `tendsto_nhdsGT_zero_atTop`, `tendsto_atTop_integral_Ioo_div`,
  `isCompleteBernsteinFunction_kochubeiBernstein`,
  `PaperLib.KochubeiFractional.existsUnique_isKochubeiKernel_ae_eq`.
* `PaperLib.KochubeiFractional.integrableOn_openConv_smul`,
  `PaperLib.KochubeiFractional.continuousOn_openConv_smul`,
  `PaperLib.KochubeiFractional.integrableOn_openConv_mul`,
  `PaperLib.KochubeiFractional.continuousOn_openConv_mul`,
  `PaperLib.KochubeiFractional.integral_Ioo_sub_mul_comm`,
  `PaperLib.KochubeiFractional.integrableOn_exp_neg_mul_openConv_mul`,
  `PaperLib.KochubeiFractional.kochubeiLaplace_openConv_mul`.
* `PaperLib.KochubeiFractional.sonineConjugate`,
  `PaperLib.KochubeiFractional.IsKochubeiKernel.kochubeiLaplace_sonineConjugate`,
  `conv_sonineConjugate_eq_one`, `sonineConjugate_conv_eq_one`, `sonineConjugate_const_mul`.
* `PaperLib.KochubeiFractional.caputoKernel`,
  `PaperLib.KochubeiFractional.isKochubeiKernel_caputoKernel`,
  `PaperLib.KochubeiFractional.kochubeiLaplace_caputoKernel`,
  `PaperLib.KochubeiFractional.sonineConjugate_caputoKernel`,
  `PaperLib.KochubeiFractional.integral_Ioo_caputoKernel`,
  `PaperLib.KochubeiFractional.gamma_two_sub_pos`,
  `PaperLib.KochubeiFractional.gamma_two_sub_le_one`,
  `PaperLib.KochubeiFractional.integrableOn_inv_mul_caputoKernel`,
  `PaperLib.KochubeiFractional.not_isKochubeiKernel_const_one`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace PaperLib.KochubeiFractional

open TauCeti

/-! ### Section 1: Half-line Laplace transform and Kochubei memory kernels -/

/-- Half-line Laplace integral $\hat{k}(s) = \int_0^\infty \mathrm{e}^{-s t} k(t)\,\mathrm{d}t$. -/
@[expose] def kochubeiLaplace (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, Real.exp (-(s * t)) * k t

/-- Function-level definitional unfolding of `PaperLib.KochubeiFractional.kochubeiLaplace`. -/
theorem kochubeiLaplace_def (k : ℝ → ℝ) :
    kochubeiLaplace k = fun s ↦ ∫ t in Set.Ioi 0, Real.exp (-(s * t)) * k t := rfl

@[simp, grind =] theorem kochubeiLaplace_apply (k : ℝ → ℝ) (s : ℝ) :
    kochubeiLaplace k s = ∫ t in Set.Ioi 0, Real.exp (-(s * t)) * k t := rfl

/-- Scalar homogeneity of `PaperLib.KochubeiFractional.kochubeiLaplace`. -/
theorem kochubeiLaplace_const_mul (c : ℝ) (k : ℝ → ℝ) (s : ℝ) :
    kochubeiLaplace (fun t ↦ c * k t) s = c * kochubeiLaplace k s := by
  rw [kochubeiLaplace_apply, kochubeiLaplace_apply, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- `PaperLib.KochubeiFractional.kochubeiLaplace` depends only on the almost-everywhere class on
$(0, \infty)$. -/
theorem kochubeiLaplace_congr_ae {k₁ k₂ : ℝ → ℝ}
    (h : k₁ =ᵐ[volume.restrict (Set.Ioi 0)] k₂) (s : ℝ) :
    kochubeiLaplace k₁ s = kochubeiLaplace k₂ s :=
  integral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Admissibility predicate for a Kochubei memory kernel $k : \mathbb{R} \to \mathbb{R}$. -/
structure IsKochubeiKernel (k : ℝ → ℝ) : Prop where
  /-- $k$ is locally integrable on $[0, \infty)$. -/
  locallyIntegrableOn : LocallyIntegrableOn k (Set.Ici 0) volume
  /-- $k$ is continuous on $(0, \infty)$. -/
  continuousOn : ContinuousOn k (Set.Ioi 0)
  /-- For every $s > 0$, $t \mapsto \mathrm{e}^{-s t} k(t)$ is integrable on $(0, \infty)$. -/
  integrableOn_exp_neg_mul :
    ∀ {s : ℝ}, 0 < s → IntegrableOn (fun t ↦ Real.exp (-(s * t)) * k t) (Set.Ioi 0) volume
  /-- The Laplace transform $\hat{k}$ is a Stieltjes function on $(0, \infty)$. -/
  isStieltjesFunction_laplace : IsStieltjesFunction (kochubeiLaplace k)
  /-- Large-parameter vanishing $\lim_{s \to \infty} \hat{k}(s) = 0$. -/
  tendsto_laplace_atTop : Tendsto (kochubeiLaplace k) Filter.atTop (𝓝 0)
  /-- Large-parameter divergence $\lim_{s \to \infty} s \hat{k}(s) = +\infty$. -/
  tendsto_mul_laplace_atTop : Tendsto (fun s ↦ s * kochubeiLaplace k s) Filter.atTop Filter.atTop
  /-- Small-parameter divergence $\lim_{s \to 0^+} \hat{k}(s) = +\infty$. -/
  tendsto_laplace_nhdsGT_zero : Tendsto (kochubeiLaplace k) (𝓝[>] 0) Filter.atTop
  /-- Small-parameter vanishing $\lim_{s \to 0^+} s \hat{k}(s) = 0$. -/
  tendsto_mul_laplace_nhdsGT_zero : Tendsto (fun s ↦ s * kochubeiLaplace k s) (𝓝[>] 0) (𝓝 0)

/-- Characterization of `PaperLib.KochubeiFractional.IsKochubeiKernel` as the conjunction of its
eight clauses. -/
theorem isKochubeiKernel_iff {k : ℝ → ℝ} :
    IsKochubeiKernel k ↔
      LocallyIntegrableOn k (Set.Ici 0) volume ∧ ContinuousOn k (Set.Ioi 0) ∧
      (∀ {s : ℝ}, 0 < s → IntegrableOn (fun t ↦ Real.exp (-(s * t)) * k t) (Set.Ioi 0) volume) ∧
      IsStieltjesFunction (kochubeiLaplace k) ∧ Tendsto (kochubeiLaplace k) Filter.atTop (𝓝 0) ∧
      Tendsto (fun s ↦ s * kochubeiLaplace k s) Filter.atTop Filter.atTop ∧
      Tendsto (kochubeiLaplace k) (𝓝[>] 0) Filter.atTop ∧
      Tendsto (fun s ↦ s * kochubeiLaplace k s) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-! ### Section 2: Private analytical helpers -/

private lemma integral_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∫ t : ℝ in Set.Ioi c, Real.exp (-(s * t)) = s⁻¹ * Real.exp (-(s * c)) := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hs) c
  simp only [neg_mul] at h; rw [h]; field_simp [hs.ne']

private lemma integrableOn_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t))) (Set.Ioi c) volume := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) c

private lemma antitoneOn_of_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsCompletelyMonotoneOnIoi f) : AntitoneOn f (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hf.contDiffOn.continuousOn ?_ ?_
  · rw [interior_Ioi]; exact hf.contDiffOn.differentiableOn (by simp)
  · rw [interior_Ioi]; exact fun _ hx ↦ hf.deriv_nonpos hx

private lemma eq_zero_of_isCompletelyMonotoneOnIoi_of_apply_eq_zero {f : ℝ → ℝ}
    (hf : IsCompletelyMonotoneOnIoi f) {t₀ : ℝ} (ht₀ : 0 < t₀) (hz : f t₀ = 0) :
    ∀ ⦃t : ℝ⦄, 0 < t → f t = 0 := by
  obtain ⟨μ, hμ⟩ := (hausdorff_bernstein_widder_onIoi f).mp hf
  have h0 : ∫ p : ℝ≥0, Real.exp (-(t₀ * (p : ℝ))) ∂μ = 0 := by
    rw [← laplaceTransform_apply, ← hμ.eq_laplaceTransform ht₀, hz]
  have hae : (fun p : ℝ≥0 ↦ Real.exp (-(t₀ * (p : ℝ)))) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) (hμ.integrable ht₀)).mp h0
  have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp <|
    measure_mono_null (fun _ _ ↦ (Real.exp_pos _).ne') (ae_iff.mp hae)
  intro t ht; rw [hμ.eq_laplaceTransform ht, hμ_zero, laplaceTransform_zero_measure]

private lemma exists_cm_laplace_of_isStieltjesFunction_of_tendsto_zero {F : ℝ → ℝ}
    (hst : IsStieltjesFunction F) (hlim : Tendsto F Filter.atTop (𝓝 0)) :
    ∃ g : ℝ → ℝ, IsCompletelyMonotoneOnIoi g ∧
      (∀ {s : ℝ}, 0 < s → IntegrableOn (fun t ↦ Real.exp (-(s * t)) * g t) (Set.Ioi 0) volume) ∧
      ∀ {s : ℝ}, 0 < s → F s = kochubeiLaplace g s := by
  obtain ⟨b, g, hg, hg_int, hFg⟩ := isStieltjesFunction_iff_exists_isCompletelyMonotoneOnIoi.mp hst
  have hb_le : ∀ᶠ s : ℝ in Filter.atTop, (b : ℝ) ≤ F s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) * g u :=
      setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ mul_nonneg (Real.exp_pos _).le (hg.nonneg hu)
    linarith [hFg s hs]
  have hb0 : (b : ℝ) = 0 := le_antisymm (ge_of_tendsto hlim hb_le) b.coe_nonneg
  refine ⟨g, hg, fun hs ↦ hg_int _ hs, fun hs ↦ ?_⟩
  rw [hFg _ hs, hb0, zero_add, kochubeiLaplace_apply]

private lemma locallyIntegrableOn_Ici_of_continuousOn_of_integrableOn_exp_neg_one {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hnn : ∀ {t : ℝ}, 0 < t → 0 ≤ f t)
    (hint1 : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * f t) (Set.Ioi 0) volume) :
    LocallyIntegrableOn f (Set.Ici 0) volume := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]; intro K hK_sub hK_comp
  obtain ⟨B, hB⟩ := hK_comp.bddAbove
  let T : ℝ := max 1 B
  suffices hIcc : IntegrableOn f (Set.Icc 0 T) volume from
    hIcc.mono_set fun x hx ↦ ⟨hK_sub hx, (hB hx).trans (le_max_right 1 B)⟩
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine ((hint1.mono_set Ioo_subset_Ioi_self).const_mul (Real.exp T)).mono'
    ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (hnn ht.1)]
  calc f t = Real.exp t * (Real.exp (-(1 * t)) * f t) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
    _ ≤ Real.exp T * (Real.exp (-(1 * t)) * f t) := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ht.2.le) (mul_nonneg (Real.exp_pos _).le (hnn ht.1))

private lemma integrableOn_Ioo_of_locallyIntegrableOn_Ici {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (t : ℝ) :
    IntegrableOn f (Set.Ioo 0 t) volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioo_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
  · exact (hf.integrableOn_compact_subset (t := Set.Icc 0 t)
      (fun _ hx ↦ hx.1) isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma measurable_dite_Ioi_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) :
    Measurable (fun t : ℝ ↦ if 0 < t then ENNReal.ofReal (f t) else 0) := by
  classical
  let g : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x.1)
  have hg : Measurable g := ENNReal.continuous_ofReal.measurable.comp
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  intro S hS
  have heq : (fun t : ℝ ↦ if 0 < t then ENNReal.ofReal (f t) else 0) ⁻¹' S =
      Subtype.val '' (g ⁻¹' S) ∪ if (0 : ℝ≥0∞) ∈ S then Set.Iic 0 else ∅ := by
    ext t; by_cases ht : 0 < t <;> by_cases h0 : (0 : ℝ≥0∞) ∈ S <;> simp [g, ht, not_lt.mp, h0]
  rw [heq]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr (hg hS)).union
    (by split_ifs <;> simp [measurableSet_Iic])

private lemma ae_eq_Ioi_of_forall_integral_Ioo_eq {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (hg : LocallyIntegrableOn g (Set.Ici 0) volume)
    (heq : ∀ {t : ℝ}, 0 < t → ∫ τ in Set.Ioo 0 t, f τ = ∫ τ in Set.Ioo 0 t, g τ) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] g := by
  have hUnion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo 0 ((n : ℝ) + 1) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ ⟨⌊x⌋₊, hx, by exact_mod_cast Nat.lt_floor_add_one x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hUnion, ae_eq_restrict_iUnion_iff]; intro n
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  let d : ℝ → ℝ := (Set.Ioo 0 N).indicator fun x ↦ f x - g x
  have hd_int : Integrable d volume := (integrable_indicator_iff measurableSet_Ioo).mpr <|
    (integrableOn_Ioo_of_locallyIntegrableOn_Ici hf N).sub
      (integrableOn_Ioo_of_locallyIntegrableOn_Ici hg N)
  have hd_Ioo : ∀ {t : ℝ}, 0 < t → ∫ τ in Set.Ioo 0 t, (f τ - g τ) = 0 := fun ht ↦ by
    rw [integral_sub (integrableOn_Ioo_of_locallyIntegrableOn_Ici hf _)
      (integrableOn_Ioo_of_locallyIntegrableOn_Ici hg _), heq ht, sub_self]
  have hd_univ : ∫ x, d x = 0 := by rw [integral_indicator measurableSet_Ioo]; exact hd_Ioo hN
  have hd_Iic : ∀ t : ℝ, ∫ x in Set.Iic t, d x = 0 := fun t ↦ by
    rw [setIntegral_indicator measurableSet_Ioo]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [show Set.Iic t ∩ Set.Ioo 0 N = ∅ by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩; linarith, setIntegral_empty]
    · rcases lt_or_ge t N with htN | htN
      · rw [show Set.Iic t ∩ Set.Ioo 0 N = Set.Ioc 0 t by
          ext x; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, h1.trans_lt htN⟩⟩,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hd_Ioo ht0
      · rw [Set.inter_eq_right.mpr fun _ (hx : _ ∈ Set.Ioo 0 N) ↦ hx.2.le.trans htN]
        exact hd_Ioo hN
  have hd_ae : d =ᵐ[volume] 0 := hd_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦
    MeasurableSpace.induction_on_inter (C := fun u _ ↦ ∫ x in u, d x = 0)
      ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ))
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨min a b, Set.Iic_inter_Iic.symm⟩)
      setIntegral_empty (by rintro _ ⟨t, rfl⟩; exact hd_Iic t)
      (fun u hu ihu ↦ by
        have hsum := integral_add_compl hu hd_int; rw [ihu, zero_add, hd_univ] at hsum; exact hsum)
      (fun w hw_disj hw_meas ihw ↦ by
        rw [integral_iUnion hw_meas hw_disj hd_int.integrableOn]; simp [ihw]) s hs
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hd_ae] with x hx hx_mem
  dsimp only [d, N, Pi.zero_apply] at hx; rw [Set.indicator_of_mem hx_mem] at hx
  exact sub_eq_zero.mp hx

private lemma continuousOn_integral_Ioo_of_locallyIntegrableOn {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ContinuousOn (fun t ↦ ∫ τ in Set.Ioo 0 t, f τ) (Set.Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]; intro t₀ ht₀
  have hIcc : IntegrableOn f (Set.Icc 0 (t₀ + 1)) volume :=
    hf.integrableOn_compact_subset (t := Set.Icc 0 (t₀ + 1)) (fun _ hx ↦ hx.1) isCompact_Icc
  refine ((intervalIntegral.continuousOn_primitive hIcc).continuousAt
    (Icc_mem_nhds ht₀ (lt_add_one t₀))).congr ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t _; rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma integrableOn_and_laplace_integral_Ioo {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hf_exp : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * f t) (Set.Ioi 0) volume)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, f τ) (Set.Ioi 0) volume ∧
      kochubeiLaplace (fun t ↦ ∫ τ in Set.Ioo 0 t, f τ) s = s⁻¹ * kochubeiLaplace f s := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let G : ℝ → ℝ → ℝ := fun t τ ↦ if τ < t then Real.exp (-(s * t)) * f τ else 0
  have hG_eq : Function.uncurry G =
      {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ Real.exp (-(s * p.1)) * f p.2 := by
    ext ⟨t, τ⟩; by_cases h : τ < t <;> simp [G, h]
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    rw [hG_eq, aestronglyMeasurable_indicator_iff (measurableSet_lt measurable_snd measurable_fst)]
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((hf_loc.mono_set Ioi_subset_Ici_self).aestronglyMeasurable.comp_snd)).mono_measure
      Measure.restrict_le_self
  have hIoi_inter : ∀ {τ : ℝ}, 0 < τ → Set.Ioi τ ∩ Set.Ioi 0 = Set.Ioi τ := fun hτ ↦
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hτ.le)
  have hnorm : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * ‖f τ‖) (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun (hf_exp hs).norm
      (fun _ _ ↦ by simp [abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun τ hτ ↦ ?_,
      IntegrableOn.congr_fun (hnorm.const_mul s⁻¹) (fun τ hτ ↦ ?_) measurableSet_Ioi⟩
    · have heq : (fun t ↦ Function.uncurry G (t, τ)) =
          (Set.Ioi τ).indicator fun t ↦ Real.exp (-(s * t)) * f τ := by
        ext t; by_cases ht : τ < t <;> simp [G, ht]
      rw [heq, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, hIoi_inter hτ]
      exact (integrableOn_exp_neg_mul_Ioi hs τ).mul_const (f τ)
    · have heq : (fun t ↦ ‖Function.uncurry G (t, τ)‖) =
          (Set.Ioi τ).indicator fun t ↦ Real.exp (-(s * t)) * ‖f τ‖ := by
        ext t; by_cases ht : τ < t <;> simp [G, ht, abs_of_pos (Real.exp_pos _)]
      rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hIoi_inter hτ, integral_mul_const, integral_exp_neg_mul_Ioi hs τ, mul_assoc]
  have hslice_L : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ τ, G t τ ∂μ) = Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, f τ := fun t _ ↦ by
    have heq : G t = (Set.Iio t).indicator fun τ ↦ Real.exp (-(s * t)) * f τ := by
      ext τ; by_cases hτ : τ < t <;> simp [G, hτ]
    rw [heq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio t ∩ Set.Ioi 0 = Set.Ioo 0 t from Set.Ioo_def 0 t ▸ Set.inter_comm _ _,
      integral_const_mul]
  have hslice_R : ∀ τ ∈ Set.Ioi (0 : ℝ),
      (∫ t, G t τ ∂μ) = s⁻¹ * (Real.exp (-(s * τ)) * f τ) := fun τ hτ ↦ by
    have heq : (fun t ↦ G t τ) = (Set.Ioi τ).indicator fun t ↦ Real.exp (-(s * t)) * f τ := by
      ext t; by_cases ht : τ < t <;> simp [G, ht]
    rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hIoi_inter hτ, integral_mul_const, integral_exp_neg_mul_Ioi hs τ, mul_assoc]
  refine ⟨IntegrableOn.congr_fun hG_int.integral_prod_left hslice_L measurableSet_Ioi, ?_⟩
  have hfub := integral_integral_swap hG_int
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_L,
    setIntegral_congr_fun measurableSet_Ioi hslice_R, integral_const_mul] at hfub
  exact hfub

/-! ### Section 3: Complete monotonicity, positivity, Cesàro decay, and Bernstein symbol -/

namespace IsKochubeiKernel

variable {k : ℝ → ℝ}

/-- Every Kochubei kernel is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi (hk : IsKochubeiKernel k) : IsCompletelyMonotoneOnIoi k := by
  obtain ⟨g, hg, hg_int, hlap⟩ := exists_cm_laplace_of_isStieltjesFunction_of_tendsto_zero
    hk.isStieltjesFunction_laplace hk.tendsto_laplace_atTop
  exact hg.congr <| eq_of_laplace_eq_of_continuousOn hk.continuousOn hg.contDiffOn.continuousOn
    (hk.integrableOn_exp_neg_mul one_pos) (hg_int one_pos) fun s hs ↦ by
      simpa only [kochubeiLaplace_apply] using hlap (lt_of_lt_of_le one_pos hs)

/-- Every Kochubei kernel is strictly positive at every $t > 0$. -/
theorem pos (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) : 0 < k t := by
  refine lt_of_le_of_ne (hk.isCompletelyMonotoneOnIoi.nonneg ht) fun hzero ↦ ?_
  have hall := eq_zero_of_isCompletelyMonotoneOnIoi_of_apply_eq_zero
    hk.isCompletelyMonotoneOnIoi ht hzero.symm
  have hlap0 : ∀ s : ℝ, kochubeiLaplace k s = 0 := fun s ↦
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by rw [hall hu, mul_zero]
  have hlim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) Filter.atTop Filter.atTop :=
    hk.tendsto_mul_laplace_atTop.congr fun s ↦ by rw [hlap0 s, mul_zero]
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_atTop (1 : ℝ)))
  linarith [hS S le_rfl]

/-- A Kochubei kernel is nonnegative on $(0, \infty)$. -/
theorem nonneg_of_pos (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) : 0 ≤ k t := (hk.pos ht).le

/-- For every $s > 0$, the Laplace transform $\hat{k}(s)$ is strictly positive. -/
theorem kochubeiLaplace_pos (hk : IsKochubeiKernel k) {s : ℝ} (hs : 0 < s) :
    0 < kochubeiLaplace k s := by
  rw [kochubeiLaplace_apply, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [Set.inter_eq_right.mpr fun _ ht ↦ mul_ne_zero (Real.exp_pos _).ne' (hk.pos ht).ne',
      Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ ht
    exact mul_nonneg (Real.exp_pos _).le (hk.nonneg_of_pos ht)
  · exact hk.integrableOn_exp_neg_mul hs

/-- Every Kochubei kernel is antitone on $(0, \infty)$. -/
theorem antitoneOn (hk : IsKochubeiKernel k) : AntitoneOn k (Set.Ioi 0) :=
  antitoneOn_of_isCompletelyMonotoneOnIoi hk.isCompletelyMonotoneOnIoi

/-- Every Kochubei kernel diverges to $+\infty$ at $0^+$: $\lim_{t \to 0^+} k(t) = +\infty$. -/
theorem tendsto_nhdsGT_zero_atTop (hk : IsKochubeiKernel k) :
    Tendsto k (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let C : ℝ := max M 0 + 1
  obtain ⟨s, hs_pos, hs_gt⟩ : ∃ s : ℝ, 0 < s ∧ C < s * kochubeiLaplace k s :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (hk.tendsto_mul_laplace_atTop.eventually (eventually_gt_atTop C))).exists
  have hex_t : ∃ t₀ : ℝ, 0 < t₀ ∧ C < k t₀ := by
    by_contra! hle
    have hlap_le : kochubeiLaplace k s ≤ C * s⁻¹ := by
      have hconst := integral_exp_neg_mul_Ioi hs_pos 0
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
      rw [kochubeiLaplace_apply, ← hconst, ← integral_const_mul]
      refine setIntegral_mono_on (hk.integrableOn_exp_neg_mul hs_pos)
        ((integrableOn_exp_neg_mul_Ioi hs_pos 0).const_mul C) measurableSet_Ioi fun t ht ↦ ?_
      rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hle t ht) (Real.exp_pos _).le
    have hmul_le : s * kochubeiLaplace k s ≤ C :=
      (mul_le_mul_of_nonneg_left hlap_le hs_pos.le).trans_eq (by field_simp [hs_pos.ne'])
    linarith
  obtain ⟨t₀, ht₀_pos, ht₀_gt⟩ := hex_t
  filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
  exact (show M ≤ C by linarith [le_max_left M 0]).trans
    (ht₀_gt.le.trans (hk.antitoneOn ht.1 ht₀_pos ht.2.le))

/-- Every Kochubei kernel is integrable on $(0, t)$ for every $t \in \mathbb{R}$. -/
theorem integrableOn_Ioo (hk : IsKochubeiKernel k) (t : ℝ) :
    IntegrableOn k (Set.Ioo 0 t) volume :=
  integrableOn_Ioo_of_locallyIntegrableOn_Ici hk.locallyIntegrableOn t

/-- For every $t > 0$, $\int_0^t k(\tau)\,\mathrm{d}\tau > 0$. -/
theorem integral_Ioo_pos (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) :
    0 < ∫ τ in Set.Ioo 0 t, k τ := by
  have hle : ∫ _ in Set.Ioo 0 t, k t ≤ ∫ τ in Set.Ioo 0 t, k τ :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (hk.integrableOn_Ioo t) measurableSet_Ioo fun τ hτ ↦ hk.antitoneOn hτ.1 ht hτ.2.le
  rw [setIntegral_const, Real.volume_real_Ioo_of_le ht.le, sub_zero, smul_eq_mul] at hle
  exact (mul_pos ht (hk.pos ht)).trans_le hle

/-- Long-time Cesàro decay $\lim_{t \to \infty} t^{-1} \int_0^t k(\tau)\,\mathrm{d}\tau = 0$. -/
theorem tendsto_atTop_integral_Ioo_div (hk : IsKochubeiKernel k) :
    Tendsto (fun t ↦ (∫ τ in Set.Ioo 0 t, k τ) / t) Filter.atTop (𝓝 0) := by
  have hinv_nhds : Tendsto (fun t : ℝ ↦ t⁻¹) Filter.atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ inv_pos.mpr ht⟩
  have hupper_lim :
      Tendsto (fun t : ℝ ↦ Real.exp 1 * (t⁻¹ * kochubeiLaplace k t⁻¹)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hk.tendsto_mul_laplace_nhdsGT_zero.comp hinv_nhds).const_mul (Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ div_nonneg (hk.integral_Ioo_pos ht).le ht.le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
  have h1 : Real.exp (-1) * ∫ τ in Set.Ioo 0 t, k τ ≤
      ∫ τ in Set.Ioo 0 t, Real.exp (-(t⁻¹ * τ)) * k τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hk.integrableOn_Ioo t).const_mul _)
      ((hk.integrableOn_exp_neg_mul ht_inv).mono_set Ioo_subset_Ioi_self)
      measurableSet_Ioo fun τ hτ ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (hk.nonneg_of_pos hτ.1)
    have hmul : t⁻¹ * τ ≤ 1 := by rw [inv_mul_le_iff₀ ht, mul_one]; exact hτ.2.le
    linarith
  have h2 : ∫ τ in Set.Ioo 0 t, Real.exp (-(t⁻¹ * τ)) * k τ ≤ kochubeiLaplace k t⁻¹ :=
    setIntegral_mono_set (hk.integrableOn_exp_neg_mul ht_inv)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hτ ↦
        mul_nonneg (Real.exp_pos _).le (hk.nonneg_of_pos hτ)) Ioo_subset_Ioi_self.eventuallySubset
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrew : (∫ τ in Set.Ioo 0 t, k τ) / t =
      Real.exp 1 * t⁻¹ * (Real.exp (-1) * ∫ τ in Set.Ioo 0 t, k τ) := by
    calc (∫ τ in Set.Ioo 0 t, k τ) / t
          = (Real.exp 1 * Real.exp (-1)) * ((∫ τ in Set.Ioo 0 t, k τ) * t⁻¹) := by
            rw [hexp1, one_mul, div_eq_mul_inv]
      _ = Real.exp 1 * t⁻¹ * (Real.exp (-1) * ∫ τ in Set.Ioo 0 t, k τ) := by ring
  rw [hrew, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h1.trans h2) ht_inv.le) (Real.exp_pos 1).le

/-- Positive scalar multiples $c k$ ($c > 0$) of a Kochubei kernel are Kochubei kernels. -/
theorem const_mul (hk : IsKochubeiKernel k) {c : ℝ} (hc : 0 < c) :
    IsKochubeiKernel (fun t ↦ c * k t) where
  locallyIntegrableOn := hk.locallyIntegrableOn.smul c
  continuousOn := continuousOn_const.mul hk.continuousOn
  integrableOn_exp_neg_mul hs := IntegrableOn.congr_fun
    ((hk.integrableOn_exp_neg_mul hs).const_mul c) (fun _ _ ↦ by ring) measurableSet_Ioi
  isStieltjesFunction_laplace := (hk.isStieltjesFunction_laplace.smul hc.le).congr fun _ _ ↦ by
    rw [kochubeiLaplace_const_mul]; rfl
  tendsto_laplace_atTop := by
    rw [funext (kochubeiLaplace_const_mul c k)]
    simpa only [mul_zero] using hk.tendsto_laplace_atTop.const_mul c
  tendsto_mul_laplace_atTop := by
    rw [show (fun s ↦ s * kochubeiLaplace (fun t ↦ c * k t) s) =
      fun s ↦ c * (s * kochubeiLaplace k s) by ext s; rw [kochubeiLaplace_const_mul]; ring]
    exact hk.tendsto_mul_laplace_atTop.const_mul_atTop hc
  tendsto_laplace_nhdsGT_zero := by
    rw [funext (kochubeiLaplace_const_mul c k)]
    exact hk.tendsto_laplace_nhdsGT_zero.const_mul_atTop hc
  tendsto_mul_laplace_nhdsGT_zero := by
    rw [show (fun s ↦ s * kochubeiLaplace (fun t ↦ c * k t) s) =
      fun s ↦ c * (s * kochubeiLaplace k s) by ext s; rw [kochubeiLaplace_const_mul]; ring]
    simpa only [mul_zero] using hk.tendsto_mul_laplace_nhdsGT_zero.const_mul c

end IsKochubeiKernel

/-- Complete Bernstein symbol $\Phi(s) = s \hat{k}(s)$ for $s > 0$ and $0$ for $s \le 0$. -/
@[expose] def kochubeiBernstein (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then s * kochubeiLaplace k s else 0

/-- Function-level definitional unfolding of `PaperLib.KochubeiFractional.kochubeiBernstein`. -/
theorem kochubeiBernstein_def (k : ℝ → ℝ) :
    kochubeiBernstein k = fun s ↦ if 0 < s then s * kochubeiLaplace k s else 0 := rfl

@[simp, grind =] theorem kochubeiBernstein_zero (k : ℝ → ℝ) : kochubeiBernstein k 0 = 0 := by
  simp [kochubeiBernstein]

/-- Evaluation of `PaperLib.KochubeiFractional.kochubeiBernstein` at $s > 0$. -/
theorem kochubeiBernstein_of_pos (k : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    kochubeiBernstein k s = s * kochubeiLaplace k s := by simp [kochubeiBernstein, hs]

/-- Evaluation of `PaperLib.KochubeiFractional.kochubeiBernstein` at $s \le 0$. -/
theorem kochubeiBernstein_of_nonpos (k : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    kochubeiBernstein k s = 0 := by simp [kochubeiBernstein, not_lt.mpr hs]

namespace IsKochubeiKernel

variable {k : ℝ → ℝ}

/-- For a Kochubei kernel $k$, `kochubeiBernstein k` is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_kochubeiBernstein (hk : IsKochubeiKernel k) :
    IsCompleteBernsteinFunction (kochubeiBernstein k) := by
  obtain ⟨Ψ, hΨ, heq⟩ := isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp
    hk.isStieltjesFunction_laplace
  have hΨ0 : Ψ 0 = 0 := tendsto_nhds_unique
    ((hΨ.isBernsteinFunction.continuousOn.continuousWithinAt self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (hk.tendsto_mul_laplace_nhdsGT_zero.congr'
      (eventually_mem_nhdsWithin.mono fun _ hs ↦ (heq hs).symm))
  refine hΨ.congr fun s hs ↦ ?_
  rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
  · rw [kochubeiBernstein_zero, hΨ0]
  · rw [kochubeiBernstein_of_pos k hs_pos, heq hs_pos]

/-- For a Kochubei kernel $k$, `kochubeiBernstein k` is a Bernstein function. -/
theorem isBernsteinFunction_kochubeiBernstein (hk : IsKochubeiKernel k) :
    IsBernsteinFunction (kochubeiBernstein k) :=
  hk.isCompleteBernsteinFunction_kochubeiBernstein.isBernsteinFunction

/-- For a Kochubei kernel $k$ and $s > 0$, `0 < kochubeiBernstein k s`. -/
theorem kochubeiBernstein_pos (hk : IsKochubeiKernel k) {s : ℝ} (hs : 0 < s) :
    0 < kochubeiBernstein k s := by
  rw [kochubeiBernstein_of_pos k hs]; exact mul_pos hs (hk.kochubeiLaplace_pos hs)

/-- For a Kochubei kernel $k$, $\lim_{s \to \infty} \Phi(s) = +\infty$. -/
theorem tendsto_kochubeiBernstein_atTop (hk : IsKochubeiKernel k) :
    Tendsto (kochubeiBernstein k) Filter.atTop Filter.atTop :=
  hk.tendsto_mul_laplace_atTop.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hs ↦ (kochubeiBernstein_of_pos k hs).symm)

end IsKochubeiKernel

/-- **Almost-everywhere regularization of Kochubei kernels.** -/
theorem existsUnique_isKochubeiKernel_ae_eq {k₀ : ℝ → ℝ}
    (hloc : LocallyIntegrableOn k₀ (Set.Ici 0) volume)
    (hint : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * k₀ t) (Set.Ioi 0) volume)
    (hst : IsStieltjesFunction (kochubeiLaplace k₀))
    (hatTop : Tendsto (kochubeiLaplace k₀) Filter.atTop (𝓝 0))
    (hmul_atTop : Tendsto (fun s ↦ s * kochubeiLaplace k₀ s) Filter.atTop Filter.atTop)
    (hzero : Tendsto (kochubeiLaplace k₀) (𝓝[>] 0) Filter.atTop)
    (hmul_zero : Tendsto (fun s ↦ s * kochubeiLaplace k₀ s) (𝓝[>] 0) (𝓝 0)) :
    ∃! k : ℝ → ℝ,
      (∀ t ≤ 0, k t = 0) ∧ IsKochubeiKernel k ∧ k =ᵐ[volume.restrict (Set.Ioi 0)] k₀ := by
  obtain ⟨g, hg, hg_int, hlap_g⟩ :=
    exists_cm_laplace_of_isStieltjesFunction_of_tendsto_zero hst hatTop
  let k : ℝ → ℝ := fun t ↦ if 0 < t then g t else 0
  have hk_nonpos : ∀ t ≤ 0, k t = 0 := fun t ht ↦ by simp [k, not_lt.mpr ht]
  have hk_eqOn : Set.EqOn k g (Set.Ioi 0) := fun t ht ↦ by simp [k, mem_Ioi.mp ht]
  have hk_cm : IsCompletelyMonotoneOnIoi k := hg.congr hk_eqOn
  have hk_cont : ContinuousOn k (Set.Ioi 0) := hk_cm.contDiffOn.continuousOn
  have hk_exp : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * k t) (Set.Ioi 0) volume := fun hs ↦
    IntegrableOn.congr_fun (hg_int hs) (fun t ht ↦ by rw [hk_eqOn ht]) measurableSet_Ioi
  have hk_loc : LocallyIntegrableOn k (Set.Ici 0) volume :=
    locallyIntegrableOn_Ici_of_continuousOn_of_integrableOn_exp_neg_one hk_cont
      (fun ht ↦ hk_cm.nonneg ht) (hk_exp one_pos)
  have hk_lap_g : ∀ {s : ℝ}, 0 < s → kochubeiLaplace k s = kochubeiLaplace k₀ s := fun hs ↦ by
    rw [hlap_g hs, kochubeiLaplace_apply, kochubeiLaplace_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hk_eqOn ht]
  have hprim_eq : ∀ {t : ℝ}, 0 < t → ∫ τ in Set.Ioo 0 t, k τ = ∫ τ in Set.Ioo 0 t, k₀ τ := by
    intro t ht
    have hFk := integrableOn_and_laplace_integral_Ioo hk_loc hk_exp one_pos
    have hFk₀ := integrableOn_and_laplace_integral_Ioo hloc hint one_pos
    exact eq_of_laplace_eq_of_continuousOn
      (continuousOn_integral_Ioo_of_locallyIntegrableOn hk_loc)
      (continuousOn_integral_Ioo_of_locallyIntegrableOn hloc) hFk.1 hFk₀.1
      (fun s hs ↦ by
        have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
        have hLs := (integrableOn_and_laplace_integral_Ioo hk_loc hk_exp hs0).2
        have hRs := (integrableOn_and_laplace_integral_Ioo hloc hint hs0).2
        simp only [kochubeiLaplace_apply] at hLs hRs
        rw [hLs, hRs, ← kochubeiLaplace_apply, ← kochubeiLaplace_apply, hk_lap_g hs0]) ht
  have hae : k =ᵐ[volume.restrict (Set.Ioi 0)] k₀ :=
    ae_eq_Ioi_of_forall_integral_Ioo_eq hk_loc hloc hprim_eq
  have hlap_eq : kochubeiLaplace k = kochubeiLaplace k₀ := funext (kochubeiLaplace_congr_ae hae)
  refine ⟨k, ⟨hk_nonpos, ⟨hk_loc, hk_cont, hk_exp, hlap_eq ▸ hst, hlap_eq ▸ hatTop,
    by simpa only [hlap_eq] using hmul_atTop, hlap_eq ▸ hzero,
    by simpa only [hlap_eq] using hmul_zero⟩, hae⟩, fun k₁ ⟨hk₁_np, hk₁_ker, hk₁_ae⟩ ↦ ?_⟩
  have h_eqOn := Measure.eqOn_open_of_ae_eq (hk₁_ae.trans hae.symm) isOpen_Ioi
    hk₁_ker.continuousOn hk_cont
  ext t; rcases le_or_gt t 0 with ht | ht
  · rw [hk₁_np t ht, hk_nonpos t ht]
  · exact h_eqOn ht

/-! ### Section 4: Midpoint-splitting convolution continuity and Sonine conjugate kernel -/

section MidpointConvolution

private lemma Ioo_split_half {t : ℝ} (ht : 0 < t) :
    Set.Ioo 0 t = Set.Ioo 0 (t / 2) ∪ Set.Ico (t / 2) t := by
  have ht2_pos : 0 < t / 2 := half_pos ht
  have ht2_lt : t / 2 < t := half_lt_self ht
  ext x; simp only [mem_Ioo, mem_union, mem_Ico]
  exact ⟨fun ⟨hx0, hxt⟩ ↦ (lt_or_ge x (t / 2)).imp (fun h ↦ ⟨hx0, h⟩) (fun h ↦ ⟨h, hxt⟩),
    fun h ↦ h.elim (fun ⟨hx0, h2⟩ ↦ ⟨hx0, h2.trans ht2_lt⟩)
      fun ⟨h2, hxt⟩ ↦ ⟨ht2_pos.trans_le h2, hxt⟩⟩

private lemma continuousAt_indicator_Ioo_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ha0 : 0 < a) (hat₀ : a < t₀) (ht₀b : t₀ < b) {G : ℝ → ℝ → E} {bound : ℝ → ℝ}
    (hG_cont : ∀ t ∈ Set.Ioo a b, ContinuousOn (G t) (Set.Ioo 0 (t / 2)))
    (hG_bound : ∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Ioo 0 (t / 2), ‖G t x‖ ≤ bound x)
    (hbound_nn : ∀ x ∈ Set.Ioo 0 b, 0 ≤ bound x) (hbound_int : IntegrableOn bound (Set.Ioo 0 b))
    (hG_pt : ∀ x ∈ Set.Ioo 0 (t₀ / 2), ContinuousAt (fun t ↦ G t x) t₀) :
    ContinuousAt (fun t ↦ ∫ x in Set.Ioo 0 b, (Set.Ioo 0 (t / 2)).indicator (G t) x) t₀ := by
  have hae_ne : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 b)), x ≠ t₀ / 2 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
    have hsub : Set.Ioo 0 (t / 2) ⊆ Set.Ioo 0 b :=
      fun _ hx ↦ ⟨hx.1, hx.2.trans ((half_lt_self (ha0.trans ht.1)).trans ht.2)⟩
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
    exact (hG_cont t ht).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    by_cases hx2 : x ∈ Set.Ioo 0 (t / 2)
    · rw [Set.indicator_of_mem hx2]; exact hG_bound t ht x hx2
    · rw [Set.indicator_of_notMem hx2, norm_zero]; exact hbound_nn x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine (hG_pt x ⟨hx.1, hlt⟩).congr ?_
      filter_upwards [Ioi_mem_nhds (show 2 * x < t₀ by linarith)] with t ht
      exact (Set.indicator_of_mem (s := Set.Ioo 0 (t / 2))
        ⟨hx.1, by linarith [mem_Ioi.mp ht]⟩ (G t)).symm
    · refine ContinuousAt.congr (f := fun _ : ℝ ↦ (0 : E)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show t₀ < 2 * x by linarith)] with t ht
      exact (Set.indicator_of_notMem (fun h ↦ by linarith [h.2, mem_Iio.mp ht]) (G t)).symm

/-- Midpoint-splitting Bochner integrability of $\tau \mapsto p(t - \tau) \cdot q(\tau)$. -/
theorem integrableOn_openConv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → ℝ} {q : ℝ → E} {T t : ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hq_int : IntegrableOn q (Set.Ioo 0 T) volume) (hq_cont : ContinuousOn q (Set.Ioo 0 T))
    (ht : t ∈ Set.Ioo 0 T) : IntegrableOn (fun τ ↦ p (t - τ) • q τ) (Set.Ioo 0 t) volume := by
  have ht2_pos : 0 < t / 2 := half_pos ht.1
  have ht2_lt : t / 2 < t := half_lt_self ht.1
  rw [Ioo_split_half ht.1, integrableOn_union]
  refine ⟨?_, ?_⟩
  · obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (t / 2) t)
      (hp_cont.mono fun _ hu ↦ ht2_pos.trans_le hu.1)
    have hdom := (hq_int.mono_set fun _ (hτ : _ ∈ Set.Ioo 0 (t / 2)) ↦
      ⟨hτ.1, hτ.2.trans (ht2_lt.trans ht.2)⟩).norm.const_mul (max M₁ 0)
    have hcont_sub : ContinuousOn (fun τ ↦ p (t - τ) • q τ) (Set.Ioo 0 (t / 2)) :=
      (hp_cont.comp (by fun_prop) fun _ hτ ↦ mem_Ioi.mpr (by linarith [hτ.2])).smul
        (hq_cont.mono fun _ hτ ↦ ⟨hτ.1, hτ.2.trans (ht2_lt.trans ht.2)⟩)
    refine hdom.mono' (hcont_sub.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hM₁ (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).trans (le_max_left M₁ 0))
      (norm_nonneg _)
  · rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (t / 2) t)
      (hq_cont.mono fun _ hu ↦ ⟨ht2_pos.trans_le hu.1, hu.2.trans_lt ht.2⟩)
    have hp_sub : IntegrableOn (fun τ ↦ p (t - τ)) (Set.Ioo (t / 2) t) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      have htr :
          Integrable (fun σ ↦ (Set.Ioo (t / 2) t).indicator (fun τ ↦ p (t - τ)) (t - σ)) := by
        rw [show (fun σ ↦ (Set.Ioo (t / 2) t).indicator (fun τ ↦ p (t - τ)) (t - σ)) =
            (Set.Ioo 0 (t / 2)).indicator p by
          ext σ; by_cases hσ : σ ∈ Set.Ioo 0 (t / 2)
          · simp [Set.indicator_of_mem (show t - σ ∈ Set.Ioo (t / 2) t from
              ⟨by linarith [hσ.2], by linarith [hσ.1]⟩), Set.indicator_of_mem hσ]
          · simp [Set.indicator_of_notMem (fun h : t - σ ∈ Set.Ioo (t / 2) t ↦
              hσ ⟨by linarith [h.2], by linarith [h.1]⟩), Set.indicator_of_notMem hσ],
          integrable_indicator_iff measurableSet_Ioo]
        exact integrableOn_Ioo_of_locallyIntegrableOn_Ici hp_loc (t / 2)
      simpa only [sub_sub_cancel] using htr.comp_sub_left t
    have hcont_sub : ContinuousOn (fun τ ↦ p (t - τ) • q τ) (Set.Ioo (t / 2) t) :=
      (hp_cont.comp (by fun_prop) fun _ hτ ↦ mem_Ioi.mpr (by linarith [hτ.2])).smul
        (hq_cont.mono fun _ hτ ↦ ⟨ht2_pos.trans hτ.1, hτ.2.trans ht.2⟩)
    refine (hp_sub.norm.mul_const (max M₂ 0)).mono'
      (hcont_sub.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hM₂ τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left M₂ 0)) (norm_nonneg _)

/-- **Midpoint-splitting Banach-space convolution continuity** on $(0, T)$. -/
theorem continuousOn_openConv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → ℝ} {q : ℝ → E} {T : ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hq_int : IntegrableOn q (Set.Ioo 0 T) volume) (hq_cont : ContinuousOn q (Set.Ioo 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in Set.Ioo 0 t, p (t - τ) • q τ) (Set.Ioo 0 T) := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE]; exact continuousOn_const
  rw [isOpen_Ioo.continuousOn_iff]; intro t₀ ht₀
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + T) / 2
  have ha0 : 0 < a := half_pos ht₀.1
  have hat₀ : a < t₀ := half_lt_self ht₀.1
  have ht₀b : t₀ < b := by dsimp [b]; linarith [ht₀.2]
  have hbT : b < T := by dsimp [b]; linarith [ht₀.2]
  have hsplit : ∀ t ∈ Set.Ioo a b, ∫ τ in Set.Ioo 0 t, p (t - τ) • q τ =
      (∫ τ in Set.Ioo 0 b, (Set.Ioo 0 (t / 2)).indicator (fun τ ↦ p (t - τ) • q τ) τ) +
      (∫ σ in Set.Ioo 0 b, (Set.Ioo 0 (t / 2)).indicator (fun σ ↦ p σ • q (t - σ)) σ) := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
    have ht_int := integrableOn_openConv_smul hp_loc hp_cont hq_int hq_cont ht_Ioo
    have ht2_pos : 0 < t / 2 := half_pos ht_Ioo.1
    have ht2_lt : t / 2 < t := half_lt_self ht_Ioo.1
    have hsub_b : Set.Ioo 0 (t / 2) ⊆ Set.Ioo 0 b :=
      fun _ hx ↦ ⟨hx.1, hx.2.trans (ht2_lt.trans ht.2)⟩
    have hdisj : Disjoint (Set.Ioo 0 (t / 2)) (Set.Ico (t / 2) t) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo 0 (t / 2)) (h2 : _ ∈ Set.Ico (t / 2) t) ↦
        not_lt_of_ge h2.1 h1.2
    rw [Ioo_split_half ht_Ioo.1, setIntegral_union hdisj measurableSet_Ico
      (ht_int.mono_set fun _ (hx : _ ∈ Set.Ioo 0 (t / 2)) ↦ ⟨hx.1, hx.2.trans ht2_lt⟩)
      (ht_int.mono_set fun _ (hx : _ ∈ Set.Ico (t / 2) t) ↦ ⟨ht2_pos.trans_le hx.1, hx.2⟩),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    congr 1
    · rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_b]
    · rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_b,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_sub_left_eq_self _ volume t]
      refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
      by_cases hσ : σ ∈ Set.Ioo 0 (t / 2)
      · simp [Set.indicator_of_mem (show t - σ ∈ Set.Ioo (t / 2) t from
          ⟨by linarith [hσ.2], by linarith [hσ.1]⟩), Set.indicator_of_mem hσ]
      · simp [Set.indicator_of_notMem (fun h : t - σ ∈ Set.Ioo (t / 2) t ↦
          hσ ⟨by linarith [h.2], by linarith [h.1]⟩), Set.indicator_of_notMem hσ]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (a / 2) b)
    (hp_cont.mono fun _ hu ↦ (half_pos ha0).trans_le hu.1)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (a / 2) b)
    (hq_cont.mono fun _ hu ↦ ⟨(half_pos ha0).trans_le hu.1, hu.2.trans_lt hbT⟩)
  have hcont₁ := continuousAt_indicator_Ioo_half ha0 hat₀ ht₀b
    (G := fun t τ ↦ p (t - τ) • q τ) (bound := fun τ ↦ max M₁ 0 * ‖q τ‖)
    (fun t ht ↦ (hp_cont.comp (by fun_prop) fun _ (hτ : _ ∈ Set.Ioo 0 (t / 2)) ↦
        mem_Ioi.mpr (by linarith [ha0, ht.1, hτ.2])).smul
      (hq_cont.mono fun _ (hτ : _ ∈ Set.Ioo 0 (t / 2)) ↦
        ⟨hτ.1, hτ.2.trans ((half_lt_self (ha0.trans ht.1)).trans (ht.2.trans hbT))⟩))
    (fun t ht τ hτ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right
        ((hM₁ (t - τ) ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩).trans
          (le_max_left M₁ 0)) (norm_nonneg _))
    (fun _ _ ↦ by positivity)
    ((hq_int.mono_set fun _ (hx : _ ∈ Set.Ioo 0 b) ↦ ⟨hx.1, hx.2.trans hbT⟩).norm.const_mul
      (max M₁ 0))
    (fun τ hτ ↦ ((hp_cont.continuousAt (Ioi_mem_nhds (by linarith [hτ.2]))).comp
      (by fun_prop : ContinuousAt (fun t ↦ t - τ) t₀)).smul continuousAt_const)
  have hcont₂ := continuousAt_indicator_Ioo_half ha0 hat₀ ht₀b
    (G := fun t σ ↦ p σ • q (t - σ)) (bound := fun σ ↦ ‖p σ‖ * max M₂ 0)
    (fun t ht ↦ (hp_cont.mono fun _ (hx : _ ∈ Set.Ioo 0 (t / 2)) ↦ hx.1).smul
      (hq_cont.comp (by fun_prop) fun _ (hσ : _ ∈ Set.Ioo 0 (t / 2)) ↦
        ⟨by linarith [hσ.2, ha0, ht.1], by linarith [hσ.1, ht.2, hbT]⟩))
    (fun t ht σ hσ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left
        ((hM₂ (t - σ) ⟨by linarith [ht.1, hσ.2], by linarith [ht.2, hσ.1]⟩).trans
          (le_max_left M₂ 0)) (norm_nonneg _))
    (fun _ _ ↦ by positivity)
    ((integrableOn_Ioo_of_locallyIntegrableOn_Ici hp_loc b).norm.mul_const (max M₂ 0))
    (fun σ hσ ↦ continuousAt_const.smul <| (hq_cont.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hσ.2], by linarith [ht₀.2, hσ.1]⟩)).comp
      (by fun_prop : ContinuousAt (fun t ↦ t - σ) t₀))
  exact (hcont₁.add hcont₂).congr
    (Filter.Eventually.mono (Ioo_mem_nhds hat₀ ht₀b) fun t ht ↦ (hsplit t ht).symm)

/-- Scalar open-interval causal convolution integrability on $(0, t)$. -/
theorem integrableOn_openConv_mul {p q : ℝ → ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hq_loc : LocallyIntegrableOn q (Set.Ici 0) volume) (hq_cont : ContinuousOn q (Set.Ioi 0))
    (t : ℝ) : IntegrableOn (fun τ ↦ p (t - τ) * q τ) (Set.Ioo 0 t) volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioo_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
  · exact integrableOn_openConv_smul hp_loc hp_cont
      (integrableOn_Ioo_of_locallyIntegrableOn_Ici hq_loc (t + 1))
      (hq_cont.mono Ioo_subset_Ioi_self) ⟨ht, lt_add_one t⟩

/-- **Scalar midpoint-splitting causal convolution continuity on $(0, \infty)$.** -/
theorem continuousOn_openConv_mul {p q : ℝ → ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hq_loc : LocallyIntegrableOn q (Set.Ici 0) volume) (hq_cont : ContinuousOn q (Set.Ioi 0)) :
    ContinuousOn (fun t ↦ ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ) (Set.Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]; intro t₀ ht₀
  exact (continuousOn_openConv_smul hp_loc hp_cont
    (integrableOn_Ioo_of_locallyIntegrableOn_Ici hq_loc (t₀ + 1))
    (hq_cont.mono Ioo_subset_Ioi_self)).continuousAt (isOpen_Ioo.mem_nhds ⟨ht₀, lt_add_one t₀⟩)

/-- Commutativity of scalar open-interval causal convolution at every $t \in \mathbb{R}$. -/
theorem integral_Ioo_sub_mul_comm (p q : ℝ → ℝ) (t : ℝ) :
    ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ = ∫ τ in Set.Ioo 0 t, q (t - τ) * p τ := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Set.Ioo 0 t
  · have hsub : t - τ ∈ Set.Ioo 0 t := ⟨sub_pos.mpr hτ.2, sub_lt_self t hτ.1⟩
    simp [Set.indicator_of_mem hsub, Set.indicator_of_mem hτ, mul_comm]
  · simp [Set.indicator_of_notMem (fun h : t - τ ∈ Set.Ioo 0 t ↦
      hτ ⟨by linarith [h.2], by linarith [h.1]⟩), Set.indicator_of_notMem hτ]

private lemma integrableOn_and_laplace_openConv_mul {p q : ℝ → ℝ} {s : ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ p t)
    (hq_loc : LocallyIntegrableOn q (Set.Ici 0) volume) (hq_cont : ContinuousOn q (Set.Ioi 0))
    (hq_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ q t)
    (hp_exp : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * p t) (Set.Ioi 0) volume)
    (hq_exp : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * q t) (Set.Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ)
        (Set.Ioi 0) volume ∧
      kochubeiLaplace (fun t ↦ ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ) s =
        kochubeiLaplace p s * kochubeiLaplace q s := by
  let P : ℝ → ℝ≥0∞ := fun t ↦ if 0 < t then ENNReal.ofReal (Real.exp (-(s * t)) * p t) else 0
  let Q : ℝ → ℝ≥0∞ := fun t ↦ if 0 < t then ENNReal.ofReal (Real.exp (-(s * t)) * q t) else 0
  have hP_meas : Measurable P := measurable_dite_Ioi_of_continuousOn
    ((Continuous.continuousOn (by fun_prop)).mul hp_cont)
  have hQ_meas : Measurable Q := measurable_dite_Ioi_of_continuousOn
    ((Continuous.continuousOn (by fun_prop)).mul hq_cont)
  have hconv : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ) =
        MeasureTheory.halfLineConvENN Q P t := fun t _ ↦ by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_openConv_mul hp_loc hp_cont hq_loc hq_cont t).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp_nn (sub_pos.mpr hτ.2)) (hq_nn hτ.1))),
      MeasureTheory.halfLineConvENN_apply, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    simp only [P, Q, hτ.1, sub_pos.mpr hτ.2, ↓reduceIte,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hq_nn hτ.1))]
    congr 1
    calc Real.exp (-(s * t)) * (p (t - τ) * q τ)
          = (Real.exp (-(s * τ)) * Real.exp (-(s * (t - τ)))) * (p (t - τ) * q τ) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-(s * τ)) * q τ * (Real.exp (-(s * (t - τ))) * p (t - τ)) := by ring
  have hP_eq : ∫⁻ t in Set.Ioi 0, P t =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(s * t)) * p t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [P, mem_Ioi.mp ht]
  have hQ_eq : ∫⁻ t in Set.Ioi 0, Q t =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(s * t)) * q t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [Q, mem_Ioi.mp ht]
  have hlint : ∫⁻ t in Set.Ioi 0,
      ENNReal.ofReal (Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ) =
      (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(s * t)) * p t)) *
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(s * t)) * q t) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hconv, Measure.restrict_congr_set Ioi_ae_eq_Ici,
      MeasureTheory.lintegral_Ici_halfLineConvENN hQ_meas hP_meas,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici, mul_comm, hP_eq, hQ_eq]
  have hc_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Ioo fun _ hτ ↦
        mul_nonneg (hp_nn (sub_pos.mpr hτ.2)) (hq_nn hτ.1))
  have hp_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t ↦ Real.exp (-(s * t)) * p t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ mul_nonneg (Real.exp_pos _).le (hp_nn ht)
  have hq_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t ↦ Real.exp (-(s * t)) * q t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ mul_nonneg (Real.exp_pos _).le (hq_nn ht)
  have hc_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ)
      (Set.Ioi 0) volume := ⟨((Continuous.continuousOn (by fun_prop)).mul
    (continuousOn_openConv_mul hp_loc hp_cont hq_loc hq_cont)).aestronglyMeasurable
      measurableSet_Ioi, (hasFiniteIntegral_iff_ofReal hc_nn).mpr <| hlint.trans_lt <|
        ENNReal.mul_lt_top ((hasFiniteIntegral_iff_ofReal hp_ae).mp hp_exp.2)
          ((hasFiniteIntegral_iff_ofReal hq_ae).mp hq_exp.2)⟩
  refine ⟨hc_int, ?_⟩
  simp only [kochubeiLaplace_apply]
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hc_nn)
    (mul_nonneg (integral_nonneg_of_ae hp_ae) (integral_nonneg_of_ae hq_ae))).mp ?_
  rw [ENNReal.ofReal_mul (integral_nonneg_of_ae hp_ae), ofReal_integral_eq_lintegral_ofReal hc_int
    hc_nn, ofReal_integral_eq_lintegral_ofReal hp_exp hp_ae,
    ofReal_integral_eq_lintegral_ofReal hq_exp hq_ae, hlint]

/-- Laplace integrability of scalar open-interval causal convolution for nonnegative functions. -/
theorem integrableOn_exp_neg_mul_openConv_mul {p q : ℝ → ℝ} {s : ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ p t)
    (hq_loc : LocallyIntegrableOn q (Set.Ici 0) volume) (hq_cont : ContinuousOn q (Set.Ioi 0))
    (hq_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ q t)
    (hp_exp : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * p t) (Set.Ioi 0) volume)
    (hq_exp : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * q t) (Set.Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ)
      (Set.Ioi 0) volume :=
  (integrableOn_and_laplace_openConv_mul hp_loc hp_cont hp_nn hq_loc hq_cont hq_nn hp_exp hq_exp).1

/-- Laplace multiplicativity of scalar open-interval causal convolution for nonnegative
functions. -/
theorem kochubeiLaplace_openConv_mul {p q : ℝ → ℝ} {s : ℝ}
    (hp_loc : LocallyIntegrableOn p (Set.Ici 0) volume) (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ p t)
    (hq_loc : LocallyIntegrableOn q (Set.Ici 0) volume) (hq_cont : ContinuousOn q (Set.Ioi 0))
    (hq_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ q t)
    (hp_exp : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * p t) (Set.Ioi 0) volume)
    (hq_exp : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * q t) (Set.Ioi 0) volume) :
    kochubeiLaplace (fun t ↦ ∫ τ in Set.Ioo 0 t, p (t - τ) * q τ) s =
      kochubeiLaplace p s * kochubeiLaplace q s :=
  (integrableOn_and_laplace_openConv_mul hp_loc hp_cont hp_nn hq_loc hq_cont hq_nn hp_exp hq_exp).2

end MidpointConvolution

section SonineConjugate

private lemma exists_sonineConjugate_onIoi {k : ℝ → ℝ} (hk : IsKochubeiKernel k) :
    ∃ g : ℝ → ℝ, IsCompletelyMonotoneOnIoi g ∧
      (∀ {s : ℝ}, 0 < s → IntegrableOn (fun t ↦ Real.exp (-(s * t)) * g t) (Set.Ioi 0) volume) ∧
      ∀ {s : ℝ}, 0 < s → kochubeiLaplace g s = (s * kochubeiLaplace k s)⁻¹ := by
  obtain ⟨g, hg, hg_int, hlap⟩ := exists_cm_laplace_of_isStieltjesFunction_of_tendsto_zero
    hk.isCompleteBernsteinFunction_kochubeiBernstein.isStieltjesFunction_inv
    (tendsto_inv_atTop_zero.comp hk.tendsto_kochubeiBernstein_atTop)
  exact ⟨g, hg, hg_int, fun hs ↦ by rw [← hlap hs, kochubeiBernstein_of_pos k hs]⟩

/-- The Sonine conjugate kernel $\kappa : \mathbb{R} \to \mathbb{R}$ of a Kochubei kernel $k$. -/
def sonineConjugate (k : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if 0 < t then
    if hk : IsKochubeiKernel k then (exists_sonineConjugate_onIoi hk).choose t else 0
  else 0

/-- `TauCeti.sonineConjugate` vanishes on $(-\infty, 0]$. -/
theorem sonineConjugate_of_nonpos {k : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    sonineConjugate k t = 0 := by classical simp [sonineConjugate, not_lt.mpr ht]

@[simp, grind =] theorem sonineConjugate_zero (k : ℝ → ℝ) : sonineConjugate k 0 = 0 :=
  sonineConjugate_of_nonpos le_rfl

namespace IsKochubeiKernel

variable {k : ℝ → ℝ}

private lemma eqOn_sonineConjugate_choose (hk : IsKochubeiKernel k) :
    Set.EqOn (sonineConjugate k) (exists_sonineConjugate_onIoi hk).choose (Set.Ioi 0) := by
  intro t ht; classical simp [sonineConjugate, mem_Ioi.mp ht, hk]

/-- The Sonine conjugate $\kappa$ of a Kochubei kernel is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_sonineConjugate (hk : IsKochubeiKernel k) :
    IsCompletelyMonotoneOnIoi (sonineConjugate k) :=
  (exists_sonineConjugate_onIoi hk).choose_spec.1.congr hk.eqOn_sonineConjugate_choose

/-- The Sonine conjugate $\kappa$ of a Kochubei kernel is continuous on $(0, \infty)$. -/
theorem continuousOn_sonineConjugate (hk : IsKochubeiKernel k) :
    ContinuousOn (sonineConjugate k) (Set.Ioi 0) :=
  hk.isCompletelyMonotoneOnIoi_sonineConjugate.contDiffOn.continuousOn

/-- For every $s > 0$, $t \mapsto \mathrm{e}^{-s t} \kappa(t)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_sonineConjugate (hk : IsKochubeiKernel k) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * sonineConjugate k t) (Set.Ioi 0) volume :=
  IntegrableOn.congr_fun ((exists_sonineConjugate_onIoi hk).choose_spec.2.1 hs)
    (fun t ht ↦ by rw [hk.eqOn_sonineConjugate_choose ht]) measurableSet_Ioi

/-- Laplace transform identity $\hat{\kappa}(s) = (s \hat{k}(s))^{-1}$ for every $s > 0$. -/
theorem kochubeiLaplace_sonineConjugate (hk : IsKochubeiKernel k) {s : ℝ} (hs : 0 < s) :
    kochubeiLaplace (sonineConjugate k) s = (s * kochubeiLaplace k s)⁻¹ := by
  rw [← (exists_sonineConjugate_onIoi hk).choose_spec.2.2 hs, kochubeiLaplace_apply,
    kochubeiLaplace_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hk.eqOn_sonineConjugate_choose ht]

/-- The Sonine conjugate $\kappa$ is strictly positive at every $t > 0$. -/
theorem sonineConjugate_pos (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) :
    0 < sonineConjugate k t := by
  refine lt_of_le_of_ne (hk.isCompletelyMonotoneOnIoi_sonineConjugate.nonneg ht) fun hzero ↦ ?_
  have hall := eq_zero_of_isCompletelyMonotoneOnIoi_of_apply_eq_zero
    hk.isCompletelyMonotoneOnIoi_sonineConjugate ht hzero.symm
  have hlap1 : kochubeiLaplace (sonineConjugate k) 1 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by rw [hall hu, mul_zero]
  have hpos1 : 0 < kochubeiLaplace (sonineConjugate k) 1 := by
    rw [hk.kochubeiLaplace_sonineConjugate one_pos]
    exact inv_pos.mpr (mul_pos one_pos (hk.kochubeiLaplace_pos one_pos))
  linarith

/-- The Sonine conjugate $\kappa$ is nonnegative on $(0, \infty)$. -/
theorem sonineConjugate_nonneg_of_pos (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) :
    0 ≤ sonineConjugate k t := (hk.sonineConjugate_pos ht).le

/-- The Sonine conjugate $\kappa$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_sonineConjugate (hk : IsKochubeiKernel k) :
    AntitoneOn (sonineConjugate k) (Set.Ioi 0) :=
  antitoneOn_of_isCompletelyMonotoneOnIoi hk.isCompletelyMonotoneOnIoi_sonineConjugate

/-- The Sonine conjugate $\kappa$ is locally integrable on $[0, \infty)$. -/
theorem locallyIntegrableOn_sonineConjugate (hk : IsKochubeiKernel k) :
    LocallyIntegrableOn (sonineConjugate k) (Set.Ici 0) volume :=
  locallyIntegrableOn_Ici_of_continuousOn_of_integrableOn_exp_neg_one
    hk.continuousOn_sonineConjugate (fun ht ↦ hk.sonineConjugate_nonneg_of_pos ht)
    (hk.integrableOn_exp_neg_mul_sonineConjugate one_pos)

/-- The Sonine conjugate $\kappa$ is integrable on $(0, t)$ for every $t \in \mathbb{R}$. -/
theorem integrableOn_Ioo_sonineConjugate (hk : IsKochubeiKernel k) (t : ℝ) :
    IntegrableOn (sonineConjugate k) (Set.Ioo 0 t) volume :=
  integrableOn_Ioo_of_locallyIntegrableOn_Ici hk.locallyIntegrableOn_sonineConjugate t

/-- Lerch uniqueness identification of `sonineConjugate k` on $(0, \infty)$. -/
theorem eqOn_sonineConjugate_of_kochubeiLaplace (hk : IsKochubeiKernel k) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * g t) (Set.Ioi 0) volume)
    (hlap : ∀ {s : ℝ}, 0 < s → kochubeiLaplace g s = (s * kochubeiLaplace k s)⁻¹) :
    Set.EqOn g (sonineConjugate k) (Set.Ioi 0) :=
  eq_of_laplace_eq_of_continuousOn hg_cont hk.continuousOn_sonineConjugate
    (hg_int one_pos) (hk.integrableOn_exp_neg_mul_sonineConjugate one_pos) fun s hs ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
      simpa only [kochubeiLaplace_apply] using
        (hlap hs0).trans (hk.kochubeiLaplace_sonineConjugate hs0).symm

/-- Unique existence of the Sonine conjugate kernel vanishing on $(-\infty, 0]$. -/
theorem existsUnique_sonineConjugate (hk : IsKochubeiKernel k) :
    ∃! κ : ℝ → ℝ, (∀ t ≤ 0, κ t = 0) ∧ IsCompletelyMonotoneOnIoi κ ∧
      (∀ {s : ℝ}, 0 < s →
        IntegrableOn (fun t ↦ Real.exp (-(s * t)) * κ t) (Set.Ioi 0) volume) ∧
      ∀ {s : ℝ}, 0 < s → kochubeiLaplace κ s = (s * kochubeiLaplace k s)⁻¹ := by
  refine ⟨sonineConjugate k, ⟨fun _ ht ↦ sonineConjugate_of_nonpos ht,
    hk.isCompletelyMonotoneOnIoi_sonineConjugate,
    fun hs ↦ hk.integrableOn_exp_neg_mul_sonineConjugate hs,
    fun hs ↦ hk.kochubeiLaplace_sonineConjugate hs⟩, fun κ ⟨hκ_np, hκ_cm, hκ_int, hκ_lap⟩ ↦ ?_⟩
  have heq := hk.eqOn_sonineConjugate_of_kochubeiLaplace hκ_cm.contDiffOn.continuousOn hκ_int hκ_lap
  ext t; rcases le_or_gt t 0 with ht | ht
  · rw [hκ_np t ht, sonineConjugate_of_nonpos ht]
  · exact heq ht

/-- **Exact pointwise Sonine identity** $\int_0^t k(t - \tau)\,\kappa(\tau)\,\mathrm{d}\tau = 1$. -/
theorem conv_sonineConjugate_eq_one (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) :
    ∫ τ in Set.Ioo 0 t, k (t - τ) * sonineConjugate k τ = 1 := by
  have hc1 := integrableOn_and_laplace_openConv_mul hk.locallyIntegrableOn hk.continuousOn
    (fun hu ↦ hk.nonneg_of_pos hu) hk.locallyIntegrableOn_sonineConjugate
    hk.continuousOn_sonineConjugate (fun hu ↦ hk.sonineConjugate_nonneg_of_pos hu)
    (hk.integrableOn_exp_neg_mul one_pos) (hk.integrableOn_exp_neg_mul_sonineConjugate one_pos)
  have h1_exp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 * u)) * 1) (Set.Ioi 0) volume := by
    simpa only [mul_one] using integrableOn_exp_neg_mul_Ioi one_pos 0
  refine eq_of_laplace_eq_of_continuousOn
    (continuousOn_openConv_mul hk.locallyIntegrableOn hk.continuousOn
      hk.locallyIntegrableOn_sonineConjugate hk.continuousOn_sonineConjugate)
    continuousOn_const hc1.1 h1_exp1 (fun s hs ↦ ?_) ht
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hlap_c := (integrableOn_and_laplace_openConv_mul hk.locallyIntegrableOn hk.continuousOn
    (fun hu ↦ hk.nonneg_of_pos hu) hk.locallyIntegrableOn_sonineConjugate
    hk.continuousOn_sonineConjugate (fun hu ↦ hk.sonineConjugate_nonneg_of_pos hu)
    (hk.integrableOn_exp_neg_mul hs0) (hk.integrableOn_exp_neg_mul_sonineConjugate hs0)).2
  rw [kochubeiLaplace_apply] at hlap_c
  rw [hlap_c, hk.kochubeiLaplace_sonineConjugate hs0]
  have hk_ne : kochubeiLaplace k s ≠ 0 := (hk.kochubeiLaplace_pos hs0).ne'
  simp only [mul_one, integral_exp_neg_mul_Ioi hs0 0, mul_zero, neg_zero, Real.exp_zero]
  field_simp [hs0.ne', hk_ne]

/-- Symmetric pointwise Sonine identity $\int_0^t \kappa(t - \tau)\,k(\tau)\,\mathrm{d}\tau = 1$. -/
theorem sonineConjugate_conv_eq_one (hk : IsKochubeiKernel k) {t : ℝ} (ht : 0 < t) :
    ∫ τ in Set.Ioo 0 t, sonineConjugate k (t - τ) * k τ = 1 := by
  rw [integral_Ioo_sub_mul_comm]; exact hk.conv_sonineConjugate_eq_one ht

/-- Scaling law `sonineConjugate (c * k ·) t = c⁻¹ * sonineConjugate k t` for $c > 0$, $t > 0$. -/
theorem sonineConjugate_const_mul (hk : IsKochubeiKernel k) {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : 0 < t) :
    sonineConjugate (fun s ↦ c * k s) t = c⁻¹ * sonineConjugate k t := by
  refine ((hk.const_mul hc).eqOn_sonineConjugate_of_kochubeiLaplace
    (g := fun u ↦ c⁻¹ * sonineConjugate k u)
    (continuousOn_const.mul hk.continuousOn_sonineConjugate)
    (fun hs ↦ IntegrableOn.congr_fun
      ((hk.integrableOn_exp_neg_mul_sonineConjugate hs).const_mul c⁻¹)
      (fun _ _ ↦ by ring) measurableSet_Ioi)
    (fun {s} hs ↦ ?_) ht).symm
  rw [kochubeiLaplace_const_mul, hk.kochubeiLaplace_sonineConjugate hs, kochubeiLaplace_const_mul]
  have hk_ne : kochubeiLaplace k s ≠ 0 := (hk.kochubeiLaplace_pos hs).ne'
  field_simp [hc.ne', hs.ne', hk_ne]

end IsKochubeiKernel

end SonineConjugate

/-! ### Section 5: Classical power-law Caputo kernel and constant non-example -/

/-- Classical Caputo kernel $k_\alpha(t) = t^{-\alpha} / \Gamma(1 - \alpha)$ ($t > 0$). -/
@[expose] def caputoKernel (α t : ℝ) : ℝ :=
  if 0 < t then t ^ (-α) / Real.Gamma (1 - α) else 0

/-- Function-level definitional unfolding of `PaperLib.KochubeiFractional.caputoKernel`. -/
theorem caputoKernel_def (α : ℝ) :
    caputoKernel α = fun t ↦ if 0 < t then t ^ (-α) / Real.Gamma (1 - α) else 0 := rfl

/-- Evaluation of `PaperLib.KochubeiFractional.caputoKernel` at $t > 0$. -/
theorem caputoKernel_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoKernel α t = t ^ (-α) / Real.Gamma (1 - α) := by simp [caputoKernel, ht]

/-- Evaluation of `PaperLib.KochubeiFractional.caputoKernel` at $t \le 0$. -/
theorem caputoKernel_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    caputoKernel α t = 0 := by simp [caputoKernel, not_lt.mpr ht]

@[simp, grind =] theorem caputoKernel_zero (α : ℝ) : caputoKernel α 0 = 0 :=
  caputoKernel_of_nonpos α le_rfl

private lemma integrableOn_exp_neg_mul_rpow_neg {α s : ℝ} (hα1 : α < 1) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * t ^ (-α)) (Set.Ioi 0) volume := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((1 - α) - 1) * Real.exp (-(s * t))) (Set.Ioi 0) := by
    by_contra h
    have h0 : ∫ t : ℝ in Set.Ioi 0, t ^ ((1 - α) - 1) * Real.exp (-(s * t)) = 0 := integral_undef h
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hs] at h0
    exact (by positivity : (0 : ℝ) < (1 / s) ^ (1 - α) * Real.Gamma (1 - α)).ne' h0
  refine IntegrableOn.congr_fun hint (fun _ _ ↦ ?_) measurableSet_Ioi
  rw [show 1 - α - 1 = -α by ring, mul_comm]

/-- For $\alpha < 1$ and $s > 0$, `kochubeiLaplace (caputoKernel α) s = s ^ (α - 1)`. -/
theorem kochubeiLaplace_caputoKernel {α s : ℝ} (hα1 : α < 1) (hs : 0 < s) :
    kochubeiLaplace (caputoKernel α) s = s ^ (α - 1) := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos ha
  have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (-(s * t)) * caputoKernel α t)
      (fun t : ℝ ↦ (t ^ ((1 - α) - 1) * Real.exp (-(s * t))) / Real.Gamma (1 - α)) (Set.Ioi 0) :=
    fun t ht ↦ by dsimp only; rw [caputoKernel_of_pos α ht, show 1 - α - 1 = -α by ring]; ring
  rw [kochubeiLaplace_apply, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hs, mul_div_cancel_right₀ _ hG_pos.ne',
    one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_sub]

/-- For $0 < \alpha < 1$, the classical power-law kernel `caputoKernel α` is a Kochubei kernel. -/
theorem isKochubeiKernel_caputoKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsKochubeiKernel (caputoKernel α) := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos ha
  have hcont : ContinuousOn (caputoKernel α) (Set.Ioi 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').div_const
      _).congr fun _ ht ↦ caputoKernel_of_pos α ht
  have hexp : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * caputoKernel α t) (Set.Ioi 0) volume :=
    fun hs ↦ IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_neg hα1 hs).div_const (Real.Gamma (1 - α)))
      (fun _ ht ↦ by rw [caputoKernel_of_pos α ht, mul_div_assoc]) measurableSet_Ioi
  have hloc : LocallyIntegrableOn (caputoKernel α) (Set.Ici 0) volume :=
    locallyIntegrableOn_Ici_of_continuousOn_of_integrableOn_exp_neg_one hcont
      (fun ht ↦ by rw [caputoKernel_of_pos α ht]; positivity) (hexp one_pos)
  have hst : IsStieltjesFunction (kochubeiLaplace (caputoKernel α)) := by
    have hcm := (isCompletelyMonotoneOnIoi_rpow_neg hα0.le).smul (inv_nonneg.mpr hG_pos.le)
    refine (isStieltjesFunction_const_add_integral_exp_neg_mul 0 hcm fun s hs ↦
      IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_neg hα1 hs).const_mul
        (Real.Gamma (1 - α))⁻¹)
        (fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring) measurableSet_Ioi).congr fun _ _ ↦ ?_
    dsimp only; rw [NNReal.coe_zero, zero_add, kochubeiLaplace_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by
      simp [caputoKernel_of_pos α ht, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  have hmul_eq : ∀ {s : ℝ}, 0 < s → s * kochubeiLaplace (caputoKernel α) s = s ^ α := fun hs ↦ by
    rw [kochubeiLaplace_caputoKernel hα1 hs, mul_comm, ← Real.rpow_add_one hs.ne', sub_add_cancel]
  have h0 : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα0.ne'] using
      ((Real.continuous_rpow_const hα0.le).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ⟨hloc, hcont, hexp, hst,
    (tendsto_rpow_neg_atTop ha).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hs ↦ by
        rw [kochubeiLaplace_caputoKernel hα1 hs, neg_sub],
    (tendsto_rpow_atTop hα0).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hs ↦ (hmul_eq hs).symm,
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα1)).congr' <|
      eventually_mem_nhdsWithin.mono fun _ hs ↦ (kochubeiLaplace_caputoKernel hα1 hs).symm,
    h0.congr' (eventually_mem_nhdsWithin.mono fun _ hs ↦ (hmul_eq hs).symm)⟩

/-- For $0 < \alpha < 1$ and $t > 0$, `sonineConjugate (caputoKernel α) t = t ^ (α - 1) / Γ(α)`. -/
theorem sonineConjugate_caputoKernel {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    sonineConjugate (caputoKernel α) t = t ^ (α - 1) / Real.Gamma α := by
  have hkα := isKochubeiKernel_caputoKernel hα0 hα1
  have hk1α := isKochubeiKernel_caputoKernel (sub_pos.mpr hα1) (by linarith : 1 - α < 1)
  have heq := hkα.eqOn_sonineConjugate_of_kochubeiLaplace hk1α.continuousOn
    hk1α.integrableOn_exp_neg_mul fun {s} hs ↦ by
      rw [kochubeiLaplace_caputoKernel (by linarith : 1 - α < 1) hs,
        kochubeiLaplace_caputoKernel hα1 hs, mul_comm s, ← Real.rpow_add_one hs.ne',
        sub_add_cancel, ← Real.rpow_neg hs.le]
      congr 1; ring
  rw [← heq ht, caputoKernel_of_pos (1 - α) ht, show -(1 - α) = α - 1 by ring,
    show 1 - (1 - α) = α by ring]

/-- Exact finite-interval integral $\int_0^t k_\alpha(\tau)\,\mathrm{d}\tau =
t^{1 - \alpha} / \Gamma(2 - \alpha)$ for $\alpha < 1$ and $t \ge 0$. -/
theorem integral_Ioo_caputoKernel {α t : ℝ} (hα1 : α < 1) (ht : 0 ≤ t) :
    ∫ τ in Set.Ioo 0 t, caputoKernel α τ = t ^ (1 - α) / Real.Gamma (2 - α) := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hτ ↦ caputoKernel_of_pos α hτ.1), integral_div,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring, Real.zero_rpow ha.ne',
    sub_zero, show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one ha.ne', div_div]

/-- Positivity $\Gamma(2 - \alpha) > 0$ for $\alpha < 1$. -/
theorem gamma_two_sub_pos {α : ℝ} (hα1 : α < 1) : 0 < Real.Gamma (2 - α) :=
  Real.Gamma_pos_of_pos (by linarith)

/-- Convexity upper bound $\Gamma(2 - \alpha) \le 1$ for $0 < \alpha < 1$. -/
theorem gamma_two_sub_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (2 - α) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr one_pos) (mem_Ioi.mpr two_pos)
    hα0.le (sub_pos.mpr hα1).le (add_sub_cancel α 1)
  rw [show α • (1 : ℝ) + (1 - α) • (2 : ℝ) = 2 - α by simp [smul_eq_mul]; ring,
    Real.Gamma_one, Real.Gamma_two] at hconv
  simpa [smul_eq_mul] using hconv

/-- For $0 < \alpha < 1$ and $t \in \mathbb{R}$, $s \mapsto (s\,k_\alpha(s))^{-1}$ is integrable on
$(0, t)$. -/
theorem integrableOn_inv_mul_caputoKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    IntegrableOn (fun s ↦ (s * caputoKernel α s)⁻¹) (Set.Ioo 0 t) volume := by
  have hk1α := isKochubeiKernel_caputoKernel (sub_pos.mpr hα1) (by linarith : 1 - α < 1)
  refine IntegrableOn.congr_fun ((hk1α.integrableOn_Ioo t).const_mul
    (Real.Gamma (1 - α) * Real.Gamma α)) (fun s hs ↦ ?_) measurableSet_Ioo
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  rw [caputoKernel_of_pos (1 - α) hs.1, caputoKernel_of_pos α hs.1,
    show -(1 - α) = α - 1 by ring, show 1 - (1 - α) = α by ring]
  have hmul : s * (s ^ (-α) / Real.Gamma (1 - α)) = s ^ (1 - α) / Real.Gamma (1 - α) := by
    rw [← mul_div_assoc, mul_comm s, ← Real.rpow_add_one hs.1.ne']; congr 2; ring
  rw [hmul, inv_div, show α - 1 = -(1 - α) by ring, Real.rpow_neg hs.1.le]
  have hs_ne : s ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hs.1 _).ne'
  field_simp [hGα, hs_ne]

/-- The constant kernel $k \equiv 1$ is not a Kochubei kernel. -/
theorem not_isKochubeiKernel_const_one : ¬ IsKochubeiKernel (fun _ ↦ (1 : ℝ)) := by
  intro hk
  have h1 : ∀ {s : ℝ}, 0 < s → s * kochubeiLaplace (fun _ ↦ (1 : ℝ)) s = 1 := fun {s} hs ↦ by
    simp only [kochubeiLaplace_apply, mul_one, integral_exp_neg_mul_Ioi hs 0, mul_zero, neg_zero,
      Real.exp_zero]
    exact mul_inv_cancel₀ hs.ne'
  have hlim1 : Tendsto (fun s ↦ s * kochubeiLaplace (fun _ ↦ (1 : ℝ)) s) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hs ↦ (h1 hs).symm)
  exact one_ne_zero (tendsto_nhds_unique hlim1 hk.tendsto_mul_laplace_nhdsGT_zero)

end PaperLib.KochubeiFractional

end
end
