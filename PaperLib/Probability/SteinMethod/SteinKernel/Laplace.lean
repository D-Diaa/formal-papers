module

public import PaperLib.Probability.SteinMethod.SteinKernel.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Saumard–Wellner Representation and Stein Kernel Laplace Transform Bounds

Saumard–Wellner covariance-tail representation and polynomial Laplace transform upper bounds for
univariate Stein kernels on open connected support intervals:

1. **Saumard–Wellner representation & comparison**: exact representation of
   `steinTailIntegral p g x` against `min (F_p x) (F_p y) - F_p x * F_p y` on any open
   order-connected support interval `I` (with global `I = univ` specialization), together with
   pointwise comparison bounds against `steinTailIntegral p id` and `steinKernel p`.
2. **Stein kernel Laplace transform bound**: polynomial Laplace transform upper bound
   `∫ x, exp (-s * τ x) * p x ≤ (1 + s * c ^ 2) ^ (-(σ² / c ^ 2))` for connected-support
   densities whose Stein kernel is `C¹` on `interior {y | 0 < p y}` with `|deriv τ x| ≤ c`.

## Main declarations

* `ProbabilityTheory.steinTailIntegral_eq_integral_min_cdf_mul_deriv_on`,
  `ProbabilityTheory.steinTailIntegral_eq_integral_min_cdf_mul_deriv`,
  `ProbabilityTheory.abs_steinTailIntegral_le_mul_steinTailIntegral_id_on`,
  `ProbabilityTheory.abs_steinTailIntegral_le_mul_steinTailIntegral_id`,
  `ProbabilityTheory.abs_steinTailIntegral_div_le_mul_steinKernel_on`,
  `ProbabilityTheory.abs_steinTailIntegral_div_le_mul_steinKernel`
* `ProbabilityTheory.integral_exp_neg_mul_steinKernel_le`
-/

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace ProbabilityTheory

/-! ### Saumard–Wellner Representation and Stein Kernel Laplace Transform Bound -/

section SaumardWellnerAndLaplace

private lemma integrable_abs_mul_of_integrable_sq_mul {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume) :
    Integrable (fun y ↦ |y| * p y) volume := by
  refine (hp.add h_sq).mono' (continuous_abs.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp_nn y)), Pi.add_apply]
  have h1 : |y| ≤ 1 + y ^ 2 := by
    rcases le_or_gt |y| 1 with hy | hy <;> nlinarith [sq_abs y, abs_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_right h1 (hp_nn y)]

private lemma ordConnected_interior_pos {p : ℝ → ℝ} (hp_conn : Set.OrdConnected {y : ℝ | 0 < p y}) :
    Set.OrdConnected (interior {y : ℝ | 0 < p y}) := by
  rw [Set.ordConnected_iff]; intro a ha b hb _ x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact ha
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact hb
  exact mem_interior.mpr ⟨Ioo a b,
    Ioo_subset_Icc_self.trans (hp_conn.out (interior_subset ha) (interior_subset hb)),
    isOpen_Ioo, ⟨hax, hxb⟩⟩

private lemma ae_eq_zero_outside_interior_pos {p : ℝ → ℝ} (hp_nn : ∀ y, 0 ≤ p y)
    (hp_conn : Set.OrdConnected {y : ℝ | 0 < p y}) :
    ∀ᵐ y, y ∉ interior {y : ℝ | 0 < p y} → p y = 0 := by
  set S : Set ℝ := {y | 0 < p y}
  have hsub : S \ interior S ⊆ {x ∈ S | ∀ y ∈ S, x ≤ y} ∪ {x ∈ S | ∀ y ∈ S, y ≤ x} := by
    intro x hx; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, hx.1, true_and, not_or, not_forall, not_le] at hnot
    obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩ := hnot
    exact hx.2 (mem_interior.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans (hp_conn.out ha hb),
      isOpen_Ioo, ⟨hax, hxb⟩⟩)
  have h1 : Set.Subsingleton {x ∈ S | ∀ y ∈ S, x ≤ y} :=
    fun _ hx _ hy ↦ le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)
  have h2 : Set.Subsingleton {x ∈ S | ∀ y ∈ S, y ≤ x} :=
    fun _ hx _ hy ↦ le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  have hnull : volume (S \ interior S) = 0 :=
    measure_mono_null hsub ((h1.countable.union h2.countable).measure_zero volume)
  have hmem : ∀ᵐ y, y ∉ S \ interior S := compl_mem_ae_iff.mpr hnull
  exact hmem.mono fun y hy hy_not ↦
    le_antisymm (not_lt.mp fun hpos ↦ hy ⟨hpos, hy_not⟩) (hp_nn y)

private lemma aestronglyMeasurable_mul_of_continuousOn {p f : ℝ → ℝ} {I : Set ℝ}
    (hp : AEStronglyMeasurable p volume) (hI_open : IsOpen I)
    (hp_supp : ∀ᵐ y, y ∉ I → p y = 0) (hf : ContinuousOn f I) :
    AEStronglyMeasurable (fun y ↦ f y * p y) volume := by
  have hind : AEStronglyMeasurable (I.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hI_open.measurableSet).mpr
      (hf.aestronglyMeasurable hI_open.measurableSet)
  refine (hind.mul hp).congr (hp_supp.mono fun y hy ↦ ?_)
  by_cases hyI : y ∈ I <;> simp [hyI, hy]

private lemma nonempty_of_integral_one_of_ae_zero_outside {p : ℝ → ℝ} {I : Set ℝ}
    (hp1 : ∫ u, p u = 1) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0) : I.Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hae0 : p =ᵐ[volume] fun _ ↦ (0 : ℝ) := hp_supp.mono fun y hy ↦ hy (by simp [hempty])
  have h0 : ∫ u, p u = 0 := by rw [integral_congr_ae hae0, integral_zero]
  linarith

private lemma abs_sub_le_mul_abs_of_deriv_le_on {g : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : Set.OrdConnected I) (hg : ContDiffOn ℝ 1 g I) {c : ℝ}
    (hc : ∀ y ∈ I, |deriv g y| ≤ c) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |g y - g x| ≤ c * |y - x| := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := I)
      (fun t ht ↦ (hg.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds ht))
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hc t ht) hI_conn.convex hx hy

private lemma integrable_mul_of_deriv_le_on {p g : ℝ → ℝ} {I : Set ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume) (hI_open : IsOpen I)
    (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) :
    Integrable (fun y ↦ g y * p y) volume := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_integral_one_of_ae_zero_outside hp1 hp_supp
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x₀ hx₀)
  refine ((hp.const_mul (|g x₀| + c * |x₀|)).add (h_yp.const_mul c)).mono'
    (aestronglyMeasurable_mul_of_continuousOn hp.aestronglyMeasurable hI_open hp_supp
      hg.continuousOn) (hp_supp.mono fun y hy0 ↦ ?_)
  by_cases hy : y ∈ I
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn y), Pi.add_apply]
    have hb := abs_sub_le_mul_abs_of_deriv_le_on hI_open hI_conn hg hc hx₀ hy
    have h1 : |g y| ≤ |g x₀| + c * |x₀| + c * |y| := by
      have : |y - x₀| ≤ |y| + |x₀| := abs_sub y x₀
      nlinarith [abs_sub_abs_le_abs_sub (g y) (g x₀), hc0]
    exact (mul_le_mul_of_nonneg_right h1 (hp_nn y)).trans_eq (by ring)
  · simp [hy0 hy]

private lemma saumardWellner_upper_fubini_on {p g : ℝ → ℝ} {I : Set ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (hI_open : IsOpen I) (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) {x : ℝ} (hx : x ∈ I) :
    (∫ y in Ioi x, (g y - g x) * p y = ∫ t in I ∩ Ioi x, deriv g t * (∫ y in Ioi t, p y)) ∧
      IntegrableOn (fun t ↦ deriv g t * (∫ y in Ioi t, p y)) (I ∩ Ioi x) volume := by
  classical
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x hx)
  have hg'_cont : ContinuousOn (deriv g) I :=
    ((contDiffOn_one_iff_derivWithin hI_open.uniqueDiffOn).mp hg).2.congr
      fun t ht ↦ (derivWithin_of_isOpen hI_open ht).symm
  have hg'_ind : AEStronglyMeasurable (I.indicator (deriv g)) volume :=
    (aestronglyMeasurable_indicator_iff hI_open.measurableSet).mpr
      (hg'_cont.aestronglyMeasurable hI_open.measurableSet)
  let F : ℝ × ℝ → ℝ := fun q ↦ if q.2 ∈ I ∧ x < q.2 ∧ q.2 ≤ q.1 then p q.1 * deriv g q.2 else 0
  have hF_aem : AEStronglyMeasurable F ((volume.restrict (I ∩ Ioi x)).prod volume) :=
    ((hp.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hg'_ind.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).indicator
      ((measurableSet_lt (measurable_const (a := x)) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)) |>.congr (ae_of_all _ fun q ↦ by
      by_cases h2 : q.2 ∈ I <;> simp [F, Set.indicator_apply, h2])
  have hF_int : Integrable F ((volume.restrict (I ∩ Ioi x)).prod volume) := by
    refine (integrable_prod_iff hF_aem).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (hI_open.measurableSet.inter measurableSet_Ioi)] with y hy
      have hsub : Icc x y ⊆ I := hI_conn.out hx hy.1
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        ((((hg'_cont.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul
          (p y))).congr (ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Ioc x y
        · simp [F, ht, hsub (Ioc_subset_Icc_self ht), ht.1, ht.2]
        · simp only [F, Set.indicator_of_notMem ht]
          split_ifs with hcond
          · exact False.elim (ht ⟨hcond.2.1, hcond.2.2⟩)
          · rfl)
    · refine (((h_yp.add (hp.const_mul |x|)).const_mul c).integrableOn).mono'
        hF_aem.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem (hI_open.measurableSet.inter measurableSet_Ioi)] with y hy
      have h_le : ∫ t, ‖F (y, t)‖ ≤ ∫ _ in Ioc x y, c * p y := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp)))
          (ae_of_all _ fun t ↦ ?_)
        simp only [F, Set.indicator_apply, mem_Ioc]; split_ifs with h1 h2 h2
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn y), mul_comm]
          exact mul_le_mul_of_nonneg_right (hc t h1.1) (hp_nn y)
        · exact False.elim (h2 h1.2)
        · rw [norm_zero]; exact mul_nonneg hc0 (hp_nn y)
        · simp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine h_le.trans ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hy.2).le)]
      calc (y - x) * (c * p y) ≤ (|y| + |x|) * (c * p y) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self y, neg_le_abs x])
              (mul_nonneg hc0 (hp_nn y))
        _ = c * (|y| * p y + |x| * p y) := by ring
  have hlhs : ∫ y in Ioi x, (g y - g x) * p y = ∫ y in I ∩ Ioi x, ∫ t, F (y, t) := by
    have hrest : ∫ y in Ioi x, (g y - g x) * p y = ∫ y in I ∩ Ioi x, (g y - g x) * p y := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_indicator (hI_open.measurableSet.inter measurableSet_Ioi)]
      refine integral_congr_ae (hp_supp.mono fun y hy0 ↦ ?_)
      by_cases hyI : y ∈ I <;> by_cases hyx : x < y <;> simp [hyI, hyx, hy0]
    rw [hrest]
    refine setIntegral_congr_fun (hI_open.measurableSet.inter measurableSet_Ioi) fun y hy ↦ ?_
    have hsub : Icc x y ⊆ I := hI_conn.out hx hy.1
    rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ ((hg.differentiableOn one_ne_zero).differentiableAt
            (hI_open.mem_nhds (hsub (by rwa [uIcc_of_le (mem_Ioi.mp hy.2).le] at ht)))).hasDerivAt)
          ((hg'_cont.mono hsub).intervalIntegrable_of_Icc (mem_Ioi.mp hy.2).le)).symm,
      intervalIntegral.integral_of_le (mem_Ioi.mp hy.2).le, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t; by_cases ht : t ∈ Ioc x y
    · simp [F, ht, hsub (Ioc_subset_Icc_self ht), ht.1, ht.2, mul_comm]
    · simp only [F, Set.indicator_of_notMem ht]
      split_ifs with hcond
      · exact False.elim (ht ⟨hcond.2.1, hcond.2.2⟩)
      · rfl
  have hslice_eq : (fun t ↦ ∫ y in I ∩ Ioi x, F (y, t)) =
      (I ∩ Ioi x).indicator (fun t ↦ deriv g t * (∫ y in Ioi t, p y)) := by
    ext t; by_cases ht : t ∈ I ∩ Ioi x
    · rw [Set.indicator_of_mem ht]
      have h1 : ∫ y in I ∩ Ioi x, F (y, t) = ∫ y in Ici t, p y * deriv g t := by
        rw [← integral_indicator (hI_open.measurableSet.inter measurableSet_Ioi),
          ← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (hp_supp.mono fun y hy0 ↦ ?_)
        by_cases hyI : y ∈ I <;> by_cases hyt : t ≤ y
        · have hyx : x < y := (mem_Ioi.mp ht.2).trans_le hyt
          simp [F, ht.1, mem_Ioi.mp ht.2, hyI, hyx, hyt]
        · simp [F, hyt]
        · simp [F, hyI, hyt, hy0 hyI]
        · simp [F, hyI, hyt]
      rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_mul_const, mul_comm]
    · rw [Set.indicator_of_notMem ht]
      have h0 : (fun y ↦ F (y, t)) = 0 := by
        ext y; simp only [F, Pi.zero_apply]; split_ifs with hcond
        · exact False.elim (ht ⟨hcond.1, hcond.2.1⟩)
        · rfl
      simp [h0]
  refine ⟨?_, by rw [← integrable_indicator_iff (hI_open.measurableSet.inter measurableSet_Ioi),
                   ← hslice_eq]; exact hF_int.integral_prod_right⟩
  rw [hlhs, (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int), hslice_eq,
    integral_indicator (hI_open.measurableSet.inter measurableSet_Ioi)]

private lemma saumardWellner_lower_fubini_on {p g : ℝ → ℝ} {I : Set ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (hI_open : IsOpen I) (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) {x : ℝ} (hx : x ∈ I) :
    (∫ u in Iic x, (g x - g u) * p u = ∫ t in I ∩ Iic x, deriv g t * (∫ u in Iic t, p u)) ∧
      IntegrableOn (fun t ↦ deriv g t * (∫ u in Iic t, p u)) (I ∩ Iic x) volume := by
  let I' : Set ℝ := Neg.neg ⁻¹' I
  let p' : ℝ → ℝ := fun y ↦ p (-y)
  let g' : ℝ → ℝ := fun y ↦ -g (-y)
  have hI'_open : IsOpen I' := hI_open.preimage continuous_neg
  have hI'_conn : Set.OrdConnected I' := ⟨fun _ hu _ hv _ hz ↦
    hI_conn.out hv hu ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  have hp'_supp : ∀ᵐ y, y ∉ I' → p' y = 0 :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hp_supp
  have hg' : ContDiffOn ℝ 1 g' I' := (hg.comp contDiff_neg.contDiffOn fun _ hy ↦ hy).neg
  have hg'_deriv : ∀ t ∈ I', deriv g' t = deriv g (-t) := fun t ht ↦
    ((((hg.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds ht)).hasDerivAt.comp
      t (hasDerivAt_neg t)).neg.congr_deriv (by ring)).deriv
  obtain ⟨heq, hint⟩ := saumardWellner_upper_fubini_on (fun y ↦ hp_nn (-y)) hp.comp_neg
    (h_yp.comp_neg.congr (ae_of_all _ fun y ↦ by simp)) hI'_open hI'_conn hp'_supp hg'
    (fun y hy ↦ by rw [hg'_deriv y hy]; exact hc (-y) hy) (show -x ∈ I' by simpa [I'] using hx)
  have hneg_Ioi (a : ℝ) (f : ℝ → ℝ) : ∫ y in Ioi (-a), f (-y) = ∫ u in Iic a, f u := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self,
      ← setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iio]
    congr 1; ext u; by_cases hu : u < a <;> simp [hu]
  have htail (t : ℝ) : ∫ y in Ioi t, p' y = ∫ u in Iic (-t), p u := by
    simpa only [p', neg_neg] using hneg_Ioi (-t) p
  have hlhs : ∫ y in Ioi (-x), (g' y - g' (-x)) * p' y = ∫ u in Iic x, (g x - g u) * p u := by
    simpa [g', p', sub_eq_add_neg, add_comm] using hneg_Ioi x (fun u ↦ (g x - g u) * p u)
  have hrhs_ind : (I' ∩ Ioi (-x)).indicator (fun t ↦ deriv g' t * (∫ y in Ioi t, p' y)) =
      fun t ↦ (I ∩ Iio x).indicator (fun s ↦ deriv g s * (∫ u in Iic s, p u)) (-t) := by
    ext t; by_cases ht : t ∈ I' ∩ Ioi (-x)
    · have hnt : -t ∈ I ∩ Iio x := ⟨ht.1, neg_lt.mp ht.2⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hnt, hg'_deriv t ht.1, htail t]
    · have hnt : -t ∉ I ∩ Iio x := fun h ↦ ht ⟨h.1, neg_lt.mp h.2⟩
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnt]
  have hae_set : (I ∩ Iio x : Set ℝ) =ᵐ[volume] I ∩ Iic x :=
    Filter.EventuallyEqSet.rfl.inter (Iio_ae_eq_Iic (a := x))
  have hint' : IntegrableOn (fun s ↦ deriv g s * (∫ u in Iic s, p u)) (I ∩ Iic x) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set hae_set]
    change IntegrableOn (fun s ↦ deriv g s * (∫ u in Iic s, p u)) (I ∩ Iio x) volume
    rw [← integrable_indicator_iff (hI_open.measurableSet.inter measurableSet_Iio)]
    have h1 := ((integrable_indicator_iff (hI'_open.measurableSet.inter measurableSet_Ioi)).mpr
      hint).comp_neg
    exact h1.congr (ae_of_all _ fun s ↦ by simpa only [neg_neg] using congrFun hrhs_ind (-s))
  refine ⟨?_, hint'⟩
  rw [← hlhs, heq, ← integral_indicator (hI'_open.measurableSet.inter measurableSet_Ioi),
    hrhs_ind, integral_neg_eq_self,
    integral_indicator (hI_open.measurableSet.inter measurableSet_Iio),
    setIntegral_congr_set hae_set]

private lemma saumardWellner_repr_and_int_on {p g : ℝ → ℝ} {I : Set ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume) (hI_open : IsOpen I)
    (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) (x : ℝ) :
    (steinTailIntegral p g x = ∫ y in I, (min (∫ u in Iic x, p u) (∫ u in Iic y, p u) -
        (∫ u in Iic x, p u) * (∫ u in Iic y, p u)) * deriv g y) ∧
      IntegrableOn (fun y ↦ (min (∫ u in Iic x, p u) (∫ u in Iic y, p u) -
        (∫ u in Iic x, p u) * (∫ u in Iic y, p u)) * deriv g y) I volume := by
  let F : ℝ → ℝ := fun z ↦ ∫ u in Iic z, p u
  have hgp := integrable_mul_of_deriv_le_on hp_nn hp hp1 h_yp hI_open hI_conn hp_supp hg hc
  have hF_top (z : ℝ) : ∫ y in Ioi z, p y = 1 - F z := by
    have hsum := integral_add_compl (s := Iic z) measurableSet_Iic hp
    rw [compl_Iic, hp1] at hsum; linarith [show F z = ∫ u in Iic z, p u from rfl]
  have hF_nn (z : ℝ) : 0 ≤ F z := setIntegral_nonneg measurableSet_Iic fun u _ ↦ hp_nn u
  have hF_le1 (z : ℝ) : F z ≤ 1 := by
    have : 0 ≤ 1 - F z := hF_top z ▸ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hp_nn _
    linarith
  by_cases hx : x ∈ I
  · have hF_mono : Monotone F := fun _ _ hab ↦
      setIntegral_mono_set hp.integrableOn (ae_of_all _ hp_nn)
        (Eventually.of_forall (Iic_subset_Iic.mpr hab))
    have hsplit_T : steinTailIntegral p g x = F x * (∫ y in Ioi x, (g y - g x) * p y) +
        (1 - F x) * (∫ u in Iic x, (g x - g u) * p u) := by
      have hμ : ∫ u, g u * p u = (∫ u in Iic x, g u * p u) + ∫ y in Ioi x, g y * p y := by
        have hs := integral_add_compl (s := Iic x) measurableSet_Iic hgp
        rw [compl_Iic] at hs; exact hs.symm
      have h1 : ∫ y in Ioi x, (g y - ∫ u, g u * p u) * p y =
          (∫ y in Ioi x, g y * p y) - (∫ u, g u * p u) * (1 - F x) := by
        rw [show (fun y ↦ (g y - ∫ u, g u * p u) * p y) =
            fun y ↦ g y * p y - (∫ u, g u * p u) * p y by ext y; ring,
          integral_sub hgp.integrableOn (hp.const_mul _).integrableOn, integral_const_mul, hF_top x]
      have h2 : ∫ y in Ioi x, (g y - g x) * p y = (∫ y in Ioi x, g y * p y) - g x * (1 - F x) := by
        rw [show (fun y ↦ (g y - g x) * p y) = fun y ↦ g y * p y - g x * p y by ext y; ring,
          integral_sub hgp.integrableOn (hp.const_mul _).integrableOn, integral_const_mul, hF_top x]
      have h3 : ∫ u in Iic x, (g x - g u) * p u = g x * F x - ∫ u in Iic x, g u * p u := by
        rw [show (fun u ↦ (g x - g u) * p u) = fun u ↦ g x * p u - g u * p u by ext u; ring,
          integral_sub (hp.const_mul _).integrableOn hgp.integrableOn, integral_const_mul]
      rw [steinTailIntegral_def, h1, h2, h3, hμ]; ring
    obtain ⟨hup_eq, hup_int⟩ := saumardWellner_upper_fubini_on hp_nn hp h_yp hI_open hI_conn
      hp_supp hg hc hx
    obtain ⟨hlo_eq, hlo_int⟩ := saumardWellner_lower_fubini_on hp_nn hp h_yp hI_open hI_conn
      hp_supp hg hc hx
    let ker : ℝ → ℝ := fun y ↦ (min (F x) (F y) - F x * F y) * deriv g y
    have hint_top : IntegrableOn ker (I ∩ Ioi x) volume :=
      ((hup_int.congr_fun (fun t _ ↦ by rw [hF_top t])
        (hI_open.measurableSet.inter measurableSet_Ioi)).const_mul (F x)).congr
        ((ae_restrict_mem (hI_open.measurableSet.inter measurableSet_Ioi)).mono
          fun y hy ↦ by simp only [ker, min_eq_left (hF_mono (mem_Ioi.mp hy.2).le)]; ring)
    have hint_bot : IntegrableOn ker (I ∩ Iic x) volume :=
      (hlo_int.const_mul (1 - F x)).congr
        ((ae_restrict_mem (hI_open.measurableSet.inter measurableSet_Iic)).mono
          fun y hy ↦ by simp only [ker, min_eq_right (hF_mono (mem_Iic.mp hy.2))]; ring)
    have hunion : I = (I ∩ Iic x) ∪ (I ∩ Ioi x) := by
      rw [← Set.inter_union_distrib_left, Iic_union_Ioi, Set.inter_univ]
    have hdisj : Disjoint (I ∩ Iic x) (I ∩ Ioi x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_Ioi.mp h2.2).not_ge (mem_Iic.mp h1.2)
    have heq_top : F x * (∫ y in Ioi x, (g y - g x) * p y) = ∫ y in I ∩ Ioi x, ker y := by
      rw [hup_eq, ← integral_const_mul]
      exact setIntegral_congr_fun (hI_open.measurableSet.inter measurableSet_Ioi) fun y hy ↦ by
        dsimp only [ker]; rw [min_eq_left (hF_mono (mem_Ioi.mp hy.2).le), hF_top y]; ring
    have heq_bot : (1 - F x) * (∫ u in Iic x, (g x - g u) * p u) = ∫ y in I ∩ Iic x, ker y := by
      rw [hlo_eq, ← integral_const_mul]
      exact setIntegral_congr_fun (hI_open.measurableSet.inter measurableSet_Iic) fun y hy ↦ by
        dsimp only [ker]; rw [min_eq_right (hF_mono (mem_Iic.mp hy.2))]; ring
    refine ⟨?_, by rw [hunion]; exact hint_bot.union hint_top⟩
    rw [hsplit_T, heq_top, heq_bot, add_comm, ← setIntegral_union hdisj
      (hI_open.measurableSet.inter measurableSet_Ioi) hint_bot hint_top, ← hunion]
  · have hside : (∀ y ∈ I, y < x) ∨ (∀ y ∈ I, x < y) := by
      by_contra hnot; push Not at hnot
      obtain ⟨⟨b, hb, hxb⟩, ⟨a, ha, hax⟩⟩ := hnot
      exact hx (hI_conn.out ha hb ⟨hax, hxb⟩)
    rcases hside with hlt | hgt
    · have hp_top : ∀ᵐ y ∂volume.restrict (Ioi x), p y = 0 := by
        filter_upwards [ae_restrict_of_ae hp_supp, ae_restrict_mem measurableSet_Ioi] with y hy hyx
        exact hy fun hyI ↦ (hlt y hyI).not_gt (mem_Ioi.mp hyx)
      have hFx : F x = 1 := by
        have h0 : ∫ y in Ioi x, p y = 0 := by
          rw [integral_congr_ae hp_top, integral_zero]
        linarith [hF_top x]
      have hT : steinTailIntegral p g x = 0 := by
        rw [steinTailIntegral_def]
        exact integral_eq_zero_of_ae (hp_top.mono fun y hy ↦ by simp [hy])
      have hker0 : (fun y ↦ (min (∫ u in Iic x, p u) (∫ u in Iic y, p u) -
          (∫ u in Iic x, p u) * (∫ u in Iic y, p u)) * deriv g y) = 0 := funext fun y ↦ by
        change (min (F x) (F y) - F x * F y) * deriv g y = 0
        rw [hFx, min_eq_right (hF_le1 y), one_mul, sub_self, zero_mul]
      rw [hT, hker0]; exact ⟨by simp, integrableOn_zero⟩
    · have hp_bot : ∀ᵐ y ∂volume.restrict (Iic x), p y = 0 := by
        filter_upwards [ae_restrict_of_ae hp_supp, ae_restrict_mem measurableSet_Iic] with y hy hyx
        exact hy fun hyI ↦ (hgt y hyI).not_ge (mem_Iic.mp hyx)
      have hFx : F x = 0 := by
        change ∫ u in Iic x, p u = 0; rw [integral_congr_ae hp_bot, integral_zero]
      have hT : steinTailIntegral p g x = 0 := by
        rw [steinTailIntegral_eq_neg_Iic hp hp1 hgp,
          integral_eq_zero_of_ae (hp_bot.mono fun y hy ↦ by simp [hy]), neg_zero]
      have hker0 : (fun y ↦ (min (∫ u in Iic x, p u) (∫ u in Iic y, p u) -
          (∫ u in Iic x, p u) * (∫ u in Iic y, p u)) * deriv g y) = 0 := funext fun y ↦ by
        change (min (F x) (F y) - F x * F y) * deriv g y = 0
        rw [hFx, min_eq_left (hF_nn y), zero_mul, sub_self, zero_mul]
      rw [hT, hker0]; exact ⟨by simp, integrableOn_zero⟩

/-- **Saumard–Wellner covariance-tail representation on an open support interval**: for an open
order-connected set `I` with `p = 0` a.e. outside `I` and `g` `C¹` on `I` with `|deriv g y| ≤ c`
on `I`, `steinTailIntegral p g x = ∫ y in I, (min (F_p x) (F_p y) - F_p x * F_p y) * deriv g y`. -/
public theorem steinTailIntegral_eq_integral_min_cdf_mul_deriv_on {p g : ℝ → ℝ} {I : Set ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume) (hI_open : IsOpen I)
    (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) (x : ℝ) :
    steinTailIntegral p g x =
      ∫ y in I, (min (∫ u in Iic x, p u) (∫ u in Iic y, p u) -
        (∫ u in Iic x, p u) * (∫ u in Iic y, p u)) * deriv g y :=
  (saumardWellner_repr_and_int_on hp_nn hp hp1 h_yp hI_open hI_conn hp_supp hg hc x).1

/-- **Saumard–Wellner covariance-tail representation**: for `g` `C¹` with bounded derivative
`|deriv g y| ≤ c` and `p ≥ 0` with `∫ p = 1` and finite first moment,
`steinTailIntegral p g x = ∫ y, (min (F_p x) (F_p y) - F_p x * F_p y) * deriv g y`
where `F_p z = ∫ u in Iic z, p u`. -/
public theorem steinTailIntegral_eq_integral_min_cdf_mul_deriv {p g : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (hg : ContDiff ℝ 1 g) {c : ℝ} (hc : ∀ y, |deriv g y| ≤ c) (x : ℝ) :
    steinTailIntegral p g x =
      ∫ y, (min (∫ u in Iic x, p u) (∫ u in Iic y, p u) -
        (∫ u in Iic x, p u) * (∫ u in Iic y, p u)) * deriv g y := by
  simpa using steinTailIntegral_eq_integral_min_cdf_mul_deriv_on hp_nn hp hp1 h_yp isOpen_univ
    ordConnected_univ (ae_of_all _ fun _ h ↦ (h (mem_univ _)).elim) hg.contDiffOn
    (fun y _ ↦ hc y) x

/-- **Saumard–Wellner comparison on an open support interval**: for an open order-connected set `I`
with `p = 0` a.e. outside `I` and `g` `C¹` on `I` with `|deriv g y| ≤ c` on `I`,
`|steinTailIntegral p g x| ≤ c * steinTailIntegral p id x` for every `x : ℝ`. -/
public theorem abs_steinTailIntegral_le_mul_steinTailIntegral_id_on {p g : ℝ → ℝ} {I : Set ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume) (hI_open : IsOpen I)
    (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) (x : ℝ) :
    |steinTailIntegral p g x| ≤ c * steinTailIntegral p id x := by
  let F : ℝ → ℝ := fun z ↦ ∫ u in Iic z, p u
  have hF_nn (z : ℝ) : 0 ≤ F z := setIntegral_nonneg measurableSet_Iic fun u _ ↦ hp_nn u
  have hF_le1 (z : ℝ) : F z ≤ 1 := by
    have hsum := integral_add_compl (s := Iic z) measurableSet_Iic hp
    have htop : 0 ≤ ∫ y in (Iic z)ᶜ, p y :=
      setIntegral_nonneg measurableSet_Iic.compl fun _ _ ↦ hp_nn _
    linarith [hp1]
  have hker_nn (y : ℝ) : 0 ≤ min (F x) (F y) - F x * F y :=
    sub_nonneg.mpr (le_min (mul_le_of_le_one_right (hF_nn x) (hF_le1 y))
      (mul_le_of_le_one_left (hF_nn y) (hF_le1 x)))
  obtain ⟨hid_eq, hint_id⟩ := saumardWellner_repr_and_int_on hp_nn hp hp1 h_yp hI_open hI_conn
    hp_supp (contDiffOn_id (n := 1)) (c := 1) (fun y _ ↦ by simp) x
  simp only [deriv_id', mul_one] at hid_eq hint_id
  rw [steinTailIntegral_eq_integral_min_cdf_mul_deriv_on hp_nn hp hp1 h_yp hI_open hI_conn hp_supp
      hg hc x, hid_eq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <|
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_id.const_mul c) ?_
  filter_upwards [ae_restrict_mem hI_open.measurableSet] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker_nn y), mul_comm]
  exact mul_le_mul_of_nonneg_right (hc y hy) (hker_nn y)

/-- **Saumard–Wellner comparison**: for `g` `C¹` with `|deriv g y| ≤ c` and `p ≥ 0` with
`∫ p = 1` and finite first moment, `|steinTailIntegral p g x| ≤ c * steinTailIntegral p id x`. -/
public theorem abs_steinTailIntegral_le_mul_steinTailIntegral_id {p g : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (hg : ContDiff ℝ 1 g) {c : ℝ} (hc : ∀ y, |deriv g y| ≤ c) (x : ℝ) :
    |steinTailIntegral p g x| ≤ c * steinTailIntegral p id x :=
  abs_steinTailIntegral_le_mul_steinTailIntegral_id_on hp_nn hp hp1 h_yp isOpen_univ
    ordConnected_univ (ae_of_all _ fun _ h ↦ (h (mem_univ _)).elim) hg.contDiffOn
    (fun y _ ↦ hc y) x

/-- Pointwise Stein-kernel form of the Saumard–Wellner comparison bound on an open support
interval `I`: when `0 < p x`, `|steinTailIntegral p g x / p x| ≤ c * steinKernel p x`. -/
public theorem abs_steinTailIntegral_div_le_mul_steinKernel_on {p g : ℝ → ℝ} {I : Set ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume) (hI_open : IsOpen I)
    (hI_conn : Set.OrdConnected I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hg : ContDiffOn ℝ 1 g I) {c : ℝ} (hc : ∀ y ∈ I, |deriv g y| ≤ c) {x : ℝ} (hpx : 0 < p x) :
    |steinTailIntegral p g x / p x| ≤ c * steinKernel p x := by
  rw [abs_div, abs_of_pos hpx, div_le_iff₀ hpx, steinKernel_def, mul_div_assoc',
    div_mul_cancel₀ _ hpx.ne']
  exact abs_steinTailIntegral_le_mul_steinTailIntegral_id_on hp_nn hp hp1 h_yp hI_open hI_conn
    hp_supp hg hc x

/-- Pointwise Stein-kernel form of the Saumard–Wellner comparison bound: when `0 < p x`,
`|steinTailIntegral p g x / p x| ≤ c * steinKernel p x`. -/
public theorem abs_steinTailIntegral_div_le_mul_steinKernel {p g : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (hg : ContDiff ℝ 1 g) {c : ℝ} (hc : ∀ y, |deriv g y| ≤ c) {x : ℝ} (hpx : 0 < p x) :
    |steinTailIntegral p g x / p x| ≤ c * steinKernel p x :=
  abs_steinTailIntegral_div_le_mul_steinKernel_on hp_nn hp hp1 h_yp isOpen_univ ordConnected_univ
    (ae_of_all _ fun _ h ↦ (h (mem_univ _)).elim) hg.contDiffOn (fun y _ ↦ hc y) hpx

private lemma integrable_exp_neg_mul_density_on {p τ : ℝ → ℝ} {I : Set ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hI_open : IsOpen I) (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hτ_nn : ∀ x, 0 ≤ τ x) (hτ_cont : ContinuousOn τ I) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ Real.exp (-t * τ x) * p x) volume :=
  hp.mono' (aestronglyMeasurable_mul_of_continuousOn hp.aestronglyMeasurable hI_open hp_supp
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hτ_cont)))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (hp_nn x)]
      exact mul_le_of_le_one_left (hp_nn x) (Real.exp_le_one_iff.mpr (by nlinarith [hτ_nn x])))

private lemma integrable_tau_exp_neg_mul_density_on {p τ : ℝ → ℝ} {I : Set ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hI_open : IsOpen I)
    (hp_supp : ∀ᵐ y, y ∉ I → p y = 0) (hτ_nn : ∀ x, 0 ≤ τ x) (hτ_cont : ContinuousOn τ I)
    (hτ_int : Integrable (fun x ↦ τ x * p x) volume) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ τ x * Real.exp (-t * τ x) * p x) volume :=
  hτ_int.mono' (aestronglyMeasurable_mul_of_continuousOn hp.aestronglyMeasurable hI_open hp_supp
    (hτ_cont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hτ_cont))))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hτ_nn x),
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (hp_nn x)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hτ_nn x)
        (Real.exp_le_one_iff.mpr (by nlinarith [hτ_nn x]))) (hp_nn x))

private lemma laplace_steinKernel_diff_ineq {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (hp_conn : Set.OrdConnected {y : ℝ | 0 < p y})
    (hτ_cd : ContDiffOn ℝ 1 (steinKernel p) (interior {y : ℝ | 0 < p y}))
    (hτ_nn : ∀ x, 0 ≤ steinKernel p x) (hτ_int : Integrable (fun y ↦ steinKernel p y * p y) volume)
    (h_yτp : Integrable (fun y ↦ |y| * |steinKernel p y| * p y) volume)
    {c : ℝ} (hc : 0 < c)
    (hτ_deriv : ∀ x ∈ interior {y : ℝ | 0 < p y}, |deriv (steinKernel p) x| ≤ c)
    {t : ℝ} (ht0 : 0 < t) :
    (1 + t * c ^ 2) * (∫ x, (-steinKernel p x * Real.exp (-t * steinKernel p x)) * p x) +
      (∫ u, steinKernel p u * p u) * (∫ x, Real.exp (-t * steinKernel p x) * p x) ≤ 0 := by
  let I : Set ℝ := interior {y : ℝ | 0 < p y}
  have hI_open : IsOpen I := isOpen_interior
  have hI_conn : Set.OrdConnected I := ordConnected_interior_pos hp_conn
  have hp_supp : ∀ᵐ y, y ∉ I → p y = 0 := ae_eq_zero_outside_interior_pos hp_nn hp_conn
  let τ : ℝ → ℝ := steinKernel p
  let sigma2 : ℝ := ∫ u, τ u * p u
  let α : ℝ → ℝ := fun x ↦ Real.exp (-t * τ x)
  have hα_cd : ContDiffOn ℝ 1 α I := contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hτ_cd)
  have hα_bnd : ∀ x ∈ I, |α x| ≤ 1 := fun x _ ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith [hτ_nn x])
  have hα_deriv : ∀ x ∈ I, deriv α x = -t * deriv τ x * α x := fun x hx ↦
    (((((hτ_cd.differentiableOn one_ne_zero).differentiableAt
      (hI_open.mem_nhds hx)).hasDerivAt.const_mul (-t)).exp).congr_deriv (by ring)).deriv
  have hα'_cont : ContinuousOn (deriv α) I :=
    ((contDiffOn_one_iff_derivWithin hI_open.uniqueDiffOn).mp hα_cd).2.congr
      fun x hx ↦ (derivWithin_of_isOpen hI_open hx).symm
  have h_ibp_int : IntegrableOn (fun x ↦ deriv α x * steinTailIntegral p τ x) I volume := by
    have hbdd : ∀ᵐ x ∂volume.restrict I, ‖deriv α x‖ ≤ t * c := by
      filter_upwards [ae_restrict_mem hI_open.measurableSet] with x hx
      rw [Real.norm_eq_abs, hα_deriv x hx, abs_mul, abs_mul, abs_neg, abs_of_pos ht0]
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul (hτ_deriv x hx) (hα_bnd x hx) (abs_nonneg _) hc.le) ht0.le]
    exact (integrable_steinTailIntegral hp_nn hp hp1 hτ_int h_yp h_yτp).integrableOn.bdd_mul
      (hα'_cont.aestronglyMeasurable hI_open.measurableSet) hbdd
  have h_ibp := integral_deriv_mul_steinTailIntegral_eq_on hp hp1 hI_open hI_conn hp_supp
    hτ_int hα_cd hα_bnd h_ibp_int
  have hτe_int := integrable_tau_exp_neg_mul_density_on hp_nn hp hI_open hp_supp hτ_nn
    hτ_cd.continuousOn hτ_int ht0.le
  have hφ_int := integrable_exp_neg_mul_density_on hp_nn hp hI_open hp_supp hτ_nn
    hτ_cd.continuousOn ht0.le
  have hneg_eq : ∫ x, τ x * Real.exp (-t * τ x) * p x =
      -∫ x, (-τ x * Real.exp (-t * τ x)) * p x := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have h_lhs : ∫ x in I, deriv α x * steinTailIntegral p τ x =
      -(∫ x, (-τ x * Real.exp (-t * τ x)) * p x) -
        sigma2 * (∫ x, Real.exp (-t * τ x) * p x) := by
    rw [h_ibp, show (fun x ↦ α x * (τ x - sigma2) * p x) =
        fun x ↦ τ x * Real.exp (-t * τ x) * p x - sigma2 * (Real.exp (-t * τ x) * p x) by
      ext x; simp only [α]; ring, integral_sub hτe_int (hφ_int.const_mul sigma2),
      integral_const_mul, hneg_eq]
  have h_sw : -(∫ x in I, deriv α x * steinTailIntegral p τ x) ≤
      t * c ^ 2 * (-(∫ x, (-τ x * Real.exp (-t * τ x)) * p x)) := by
    have hae_le : (fun x ↦ -(deriv α x * steinTailIntegral p τ x)) ≤ᵐ[volume.restrict I]
        fun x ↦ t * c ^ 2 * (τ x * Real.exp (-t * τ x) * p x) := by
      filter_upwards [ae_restrict_mem hI_open.measurableSet] with x hx
      have hpx : 0 < p x := interior_subset hx
      have h2 : |deriv α x| ≤ t * c * α x := by
        rw [hα_deriv x hx, abs_mul, abs_mul, abs_neg, abs_of_pos ht0,
          abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ_deriv x hx) ht0.le)
          (Real.exp_pos _).le
      have h3 : |steinTailIntegral p τ x| ≤ c * (τ x * p x) := by
        have hτp : τ x * p x = steinTailIntegral p id x := div_mul_cancel₀ _ hpx.ne'
        simpa [← hτp] using abs_steinTailIntegral_le_mul_steinTailIntegral_id_on hp_nn hp hp1 h_yp
          hI_open hI_conn hp_supp hτ_cd hτ_deriv x
      calc -(deriv α x * steinTailIntegral p τ x)
        _ ≤ |deriv α x| * |steinTailIntegral p τ x| := (neg_le_abs _).trans_eq (abs_mul _ _)
        _ ≤ (t * c * α x) * (c * (τ x * p x)) := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
        _ = t * c ^ 2 * (τ x * Real.exp (-t * τ x) * p x) := by simp only [α]; ring
    have hrest : ∫ x in I, τ x * Real.exp (-t * τ x) * p x =
        ∫ x, τ x * Real.exp (-t * τ x) * p x := by
      rw [← integral_indicator hI_open.measurableSet]
      refine integral_congr_ae (hp_supp.mono fun x hx0 ↦ ?_)
      by_cases hxI : x ∈ I <;> simp [hxI, hx0]
    have h_le := integral_mono_ae h_ibp_int.neg (hτe_int.integrableOn.const_mul (t * c ^ 2)) hae_le
    change (∫ x in I, -(deriv α x * steinTailIntegral p τ x)) ≤ _ at h_le
    rwa [integral_neg, integral_const_mul, hrest, hneg_eq] at h_le
  dsimp only [τ, sigma2] at h_lhs h_sw; linarith

/-- **Stein kernel Laplace transform bound**: for a connected-support density `p ≥ 0` with
`∫ p = 1`, finite second moment, `Set.OrdConnected {y | 0 < p y}`, and Stein kernel
`τ = steinKernel p` which is `C¹` on the open support interval `I = interior {y | 0 < p y}` with
`|deriv τ x| ≤ c` on `I` (`c > 0`), for every `s ≥ 0`:
`∫ x, exp (-s * τ x) * p x ≤ (1 + s * c ^ 2) ^ (-(σ² / c ^ 2))` where
`σ² = ∫ x, (x - ∫ u, u * p u) ^ 2 * p x`. -/
public theorem integral_exp_neg_mul_steinKernel_le {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hp_conn : Set.OrdConnected {y : ℝ | 0 < p y})
    (hτ_cd : ContDiffOn ℝ 1 (steinKernel p) (interior {y : ℝ | 0 < p y}))
    {c : ℝ} (hc : 0 < c)
    (hτ_deriv : ∀ x ∈ interior {y : ℝ | 0 < p y}, |deriv (steinKernel p) x| ≤ c)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * steinKernel p x) * p x ≤
      (1 + s * c ^ 2) ^ (-((∫ x, (x - ∫ u, u * p u) ^ 2 * p x) / c ^ 2)) := by
  let I : Set ℝ := interior {y : ℝ | 0 < p y}
  have hI_open : IsOpen I := isOpen_interior
  have hI_conn : Set.OrdConnected I := ordConnected_interior_pos hp_conn
  have hp_supp : ∀ᵐ y, y ∉ I → p y = 0 := ae_eq_zero_outside_interior_pos hp_nn hp_conn
  obtain ⟨x₀, hx₀⟩ := nonempty_of_integral_one_of_ae_zero_outside hp1 hp_supp
  let τ : ℝ → ℝ := steinKernel p
  let sigma2 : ℝ := ∫ x, (x - ∫ u, u * p u) ^ 2 * p x
  have h_yp := integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have hxp : Integrable (fun y ↦ y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  have hp_ae : ∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0 := ae_of_all _ fun x hx ↦ by
    have hside : (∀ y ∈ Ioi x, p y = 0) ∨ (∀ y ∈ Iic x, p y = 0) := by
      by_contra hnot; push Not at hnot; obtain ⟨⟨b, hxb, hpb⟩, ⟨a, hax, hpa⟩⟩ := hnot
      exact (by simp [hx] : x ∉ {y : ℝ | 0 < p y})
        (hp_conn.out (lt_of_le_of_ne (hp_nn a) (Ne.symm hpa))
          (lt_of_le_of_ne (hp_nn b) (Ne.symm hpb)) ⟨hax, (mem_Ioi.mp hxb).le⟩)
    rcases hside with htop | hbot
    · rw [steinTailIntegral_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [htop y hy]
    · rw [steinTailIntegral_eq_neg_Iic (β := id) hp hp1 hxp,
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hbot y hy], neg_zero]
  have hτ_nn : ∀ x, 0 ≤ τ x := steinKernel_nonneg hp_nn hp hp1 hxp
  have hτ_int : Integrable (fun y ↦ τ y * p y) volume := by
    have h_yyp : Integrable (fun y ↦ |y| * |id y| * p y) volume :=
      h_sq.congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [id_eq, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg y)])
    exact (integrable_steinTailIntegral hp_nn hp hp1 hxp h_yp h_yyp).congr
      ((ae_steinKernel_mul_eq_steinTailIntegral hp_ae).mono fun _ h ↦ h.symm)
  have hτ_mean : ∫ u, τ u * p u = sigma2 :=
    integral_steinKernel_mul_eq_variance hp_nn hp hp1 h_sq hp_ae
  have h_yτp : Integrable (fun y ↦ |y| * |τ y| * p y) volume := by
    refine ((h_yp.const_mul (|τ x₀| + c * |x₀|)).add (h_sq.const_mul c)).mono'
      (aestronglyMeasurable_mul_of_continuousOn hp.aestronglyMeasurable hI_open hp_supp
        (continuous_abs.continuousOn.mul hτ_cd.continuousOn.abs))
      (hp_supp.mono fun y hy0 ↦ ?_)
    by_cases hy : y ∈ I
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hp_nn y)), Pi.add_apply]
      have hb := abs_sub_le_mul_abs_of_deriv_le_on hI_open hI_conn hτ_cd hτ_deriv hx₀ hy
      have hτ_bnd : |τ y| ≤ |τ x₀| + c * |x₀| + c * |y| := by
        have := abs_sub y x₀; nlinarith [abs_sub_abs_le_abs_sub (τ y) (τ x₀)]
      calc |y| * |τ y| * p y ≤ |y| * (|τ x₀| + c * |x₀| + c * |y|) * p y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_bnd (abs_nonneg y)) (hp_nn y)
        _ = (|τ x₀| + c * |x₀|) * (|y| * p y) + c * (y ^ 2 * p y) := by rw [← sq_abs]; ring
    · simp [hy0 hy]
  let φ : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (-t * τ x) * p x
  have hφ_int (t : ℝ) (ht : 0 ≤ t) :=
    integrable_exp_neg_mul_density_on hp_nn hp hI_open hp_supp hτ_nn hτ_cd.continuousOn ht
  have hφ0 : φ 0 = 1 := by simp [φ, hp1]
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro t₀
    refine tendsto_integral_filter_of_dominated_convergence p
      (.of_forall fun t ↦ (hφ_int t.1 t.2).aestronglyMeasurable)
      (.of_forall fun t ↦ ae_of_all _ fun x ↦ ?_) hp (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (hp_nn x)]
      exact mul_le_of_le_one_left (hp_nn x)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp t.2, hτ_nn x]))
    · exact ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul
        continuous_const).continuousAt.comp continuous_subtype_val.continuousAt
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt φ (∫ x, (-τ x * Real.exp (-t * τ x)) * p x) t := fun t ht ↦ by
    have hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun x ↦ Real.exp (-u * τ x) * p x) volume :=
      eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ (hφ_int u hu.le).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (fun x ↦ (-τ x * Real.exp (-t * τ x)) * p x) volume :=
      aestronglyMeasurable_mul_of_continuousOn hp.aestronglyMeasurable hI_open hp_supp
        (hτ_cd.continuousOn.neg.mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hτ_cd.continuousOn)))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun u x ↦ (-τ x * Real.exp (-u * τ x)) * p x) (Ioi_mem_nhds ht) hF_meas
      (hφ_int t ht.le) hF'_meas (ae_of_all _ fun x u hu ↦ ?_) hτ_int
      (ae_of_all _ fun x u _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (hτ_nn x),
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (hp_nn x)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hτ_nn x)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hu, hτ_nn x]))) (hp_nn x)
    · have hlin : HasDerivAt (fun v ↦ -v * τ x) (-τ x) u := by
        simpa using ((hasDerivAt_id u).neg.mul_const (τ x))
      exact (hlin.exp.mul_const (p x)).congr_deriv (by ring)
  let ψ : ℝ → ℝ := fun t ↦ (1 + t * c ^ 2) ^ (sigma2 / c ^ 2) * φ t
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (ContinuousOn.rpow_const (by fun_prop)
      fun t ht ↦ Or.inl (by nlinarith [mem_Ici.mp ht, sq_nonneg c])).mul hφ_cont
  have hψ_anti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hψ_cont
      (f' := fun t ↦ (1 + t * c ^ 2) ^ (sigma2 / c ^ 2 - 1) *
        ((1 + t * c ^ 2) * (∫ x, (-τ x * Real.exp (-t * τ x)) * p x) + sigma2 * φ t)) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      have hpos : 0 < 1 + t * c ^ 2 := by nlinarith [mem_Ioi.mp ht]
      have hlin : HasDerivAt (fun u ↦ 1 + u * c ^ 2) (c ^ 2) t := by
        simpa using ((hasDerivAt_id t).mul_const (c ^ 2)).const_add 1
      have hpow : HasDerivAt (fun u ↦ (1 + u * c ^ 2) ^ (sigma2 / c ^ 2))
          (sigma2 * (1 + t * c ^ 2) ^ (sigma2 / c ^ 2 - 1)) t :=
        (hlin.rpow_const (Or.inl hpos.ne')).congr_deriv (by field_simp [hc.ne'])
      have hprod : HasDerivAt ψ ((1 + t * c ^ 2) ^ (sigma2 / c ^ 2 - 1) *
          ((1 + t * c ^ 2) * (∫ x, (-τ x * Real.exp (-t * τ x)) * p x) + sigma2 * φ t)) t := by
        refine (hpow.mul (hφ_deriv t ht)).congr_deriv ?_
        have h1 : (1 + t * c ^ 2) ^ (sigma2 / c ^ 2) =
            (1 + t * c ^ 2) ^ (sigma2 / c ^ 2 - 1) * (1 + t * c ^ 2) := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [h1]; ring
      exact hprod.hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have hineq := laplace_steinKernel_diff_ineq hp_nn hp hp1 h_yp hp_conn hτ_cd hτ_nn hτ_int
        h_yτp hc hτ_deriv (mem_Ioi.mp ht)
      rw [hτ_mean] at hineq
      exact mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (by nlinarith [mem_Ioi.mp ht, sq_nonneg c]) _) hineq
  have hψ_le : ψ s ≤ ψ 0 := hψ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hψ0 : ψ 0 = 1 := by simp [ψ, hφ0]
  rw [hψ0] at hψ_le
  have hpos_s : 0 < 1 + s * c ^ 2 := by nlinarith [sq_nonneg c]
  have hpow_pos : 0 < (1 + s * c ^ 2) ^ (sigma2 / c ^ 2) := Real.rpow_pos_of_pos hpos_s _
  calc φ s = ((1 + s * c ^ 2) ^ (sigma2 / c ^ 2))⁻¹ * ψ s := by
        simp only [ψ]; rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
    _ ≤ ((1 + s * c ^ 2) ^ (sigma2 / c ^ 2))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hψ_le (inv_nonneg.mpr hpow_pos.le)
    _ = (1 + s * c ^ 2) ^ (-(sigma2 / c ^ 2)) := by rw [mul_one, Real.rpow_neg hpos_s.le]

end SaumardWellnerAndLaplace


/-! ### 2. Half-Line Exponential Non-Vacuity Witness -/

section Witnesses

/-- Standard exponential half-line witness `p(x) = exp (-x) 1_{x > 0}`: verifies that
`steinKernel p x = x` on `Ioi 0`, `¬ DifferentiableAt ℝ (steinKernel p) 0`, and
`integral_exp_neg_mul_steinKernel_le` applies directly on `interior {y | 0 < p y} = Ioi 0`. -/
theorem steinKernel_exponential_laplace_witness {s : ℝ} (hs : 0 ≤ s) :
    let p : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    (∀ x ∈ Ioi (0 : ℝ), steinKernel p x = x) ∧ ¬ DifferentiableAt ℝ (steinKernel p) 0 ∧
      ∫ x, Real.exp (-s * steinKernel p x) * p x ≤
        (1 + s) ^ (-((∫ x, (x - ∫ u, u * p u) ^ 2 * p x))) := by
  intro p
  have hS : {y : ℝ | 0 < p y} = Ioi 0 := by
    ext y; simp only [mem_ofPred_eq, mem_Ioi, p]; split_ifs with hy
    · exact iff_of_true (Real.exp_pos _) hy
    · exact iff_of_false (lt_irrefl 0) hy
  have hI : interior {y : ℝ | 0 < p y} = Ioi 0 := by rw [hS, isOpen_Ioi.interior_eq]
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ by simp only [p]; split_ifs <;> positivity
  have hp_eq : p = (Ioi 0).indicator (fun x ↦ Real.exp (-x)) := by
    ext x; simp [p, Set.indicator_apply]
  have hp_int : Integrable p volume := by
    rw [hp_eq]; exact (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  have hp1 : ∫ u, p u = 1 := by
    rw [hp_eq, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]
  have h_sq_on : IntegrableOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-y)) (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul 8).mono'
      (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
    have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : y ^ 2 / 8 ≤ Real.exp (y / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ y / 2 by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; nlinarith
    have hmul : y ^ 2 * Real.exp (-y) ≤ 8 * Real.exp (y / 2) * Real.exp (-y) := by
      have := mul_le_mul_of_nonneg_right (show y ^ 2 ≤ 8 * Real.exp (y / 2) by linarith)
        (Real.exp_pos (-y)).le; linarith
    refine hmul.trans_eq ?_; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume := by
    have : (fun y ↦ y ^ 2 * p y) = (Ioi 0).indicator (fun y ↦ y ^ 2 * Real.exp (-y)) := by
      ext y; simp [p, Set.indicator_apply]
    rw [this]; exact (integrable_indicator_iff measurableSet_Ioi).mpr h_sq_on
  have h_yp := integrable_abs_mul_of_integrable_sq_mul hp_nn hp_int h_sq
  have hxp_int : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y)) (Ioi 0) volume := by
    have : (fun y ↦ |y| * p y) = (Ioi 0).indicator (fun y ↦ y * Real.exp (-y)) := by
      ext y; by_cases hy : 0 < y <;> simp [p, hy, abs_of_pos]
    rw [this] at h_yp; exact (integrable_indicator_iff measurableSet_Ioi).mp h_yp
  have htend0 : Tendsto (fun y : ℝ ↦ -(y + 1) * Real.exp (-y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ 1 * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [pow_one, add_mul, neg_mul] using (h1.add h2).neg
  have hmean : ∫ u, u * p u = 1 := by
    have heq : (fun u ↦ u * p u) = (Ioi 0).indicator (fun u ↦ u * Real.exp (-u)) := by
      ext u; simp [p, Set.indicator_apply]
    rw [heq, integral_indicator measurableSet_Ioi]
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ -(t + 1) * Real.exp (-t))
        (y * Real.exp (-y)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) y :=
        (((hasDerivAt_id y).add_const (1 : ℝ)).const_mul (-1)).congr_of_eventuallyEq
          (.of_forall fun t ↦ by simp) |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_neg y).exp
      exact (h1.mul h2).congr_deriv (by ring)
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hd hxp_int htend0
    simpa using h0
  have hτ_eq : ∀ x ∈ Ioi (0 : ℝ), steinKernel p x = x := fun x hx ↦ by
    have htail : steinTailIntegral p id x = x * Real.exp (-x) := by
      rw [steinTailIntegral_def]; simp only [id_eq, hmean]
      have hcongr : ∫ y in Ioi x, (y - 1) * p y = ∫ y in Ioi x, (y - 1) * Real.exp (-y) :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
          simp [p, (mem_Ioi.mp hx).trans (mem_Ioi.mp hy)]
      rw [hcongr]
      have hd : ∀ y ∈ Ioi x, HasDerivAt (fun t ↦ -t * Real.exp (-t)) ((y - 1) * Real.exp (-y)) y :=
        fun y _ ↦ ((hasDerivAt_neg y).mul
          (by simpa using (hasDerivAt_neg y).exp)).congr_deriv (by ring)
      have hint : IntegrableOn (fun y : ℝ ↦ (y - 1) * Real.exp (-y)) (Ioi x) volume :=
        ((hxp_int.sub (integrableOn_exp_neg_Ioi 0)).mono_set (Ioi_subset_Ioi (mem_Ioi.mp hx).le))
          |>.congr_fun (fun y _ ↦ by simp [Pi.sub_apply]; ring) measurableSet_Ioi
      have ht : Tendsto (fun y : ℝ ↦ -y * Real.exp (-y)) atTop (𝓝 0) := by
        simpa [pow_one, neg_mul] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hd hint ht
    rw [steinKernel_def, htail]; simp [p, mem_Ioi.mp hx]
  have hτ_cd : ContDiffOn ℝ 1 (steinKernel p) (interior {y : ℝ | 0 < p y}) := by
    rw [hI]; exact contDiffOn_id.congr hτ_eq
  have hτ_deriv : ∀ x ∈ interior {y : ℝ | 0 < p y}, |deriv (steinKernel p) x| ≤ 1 := by
    intro x hx; rw [hI] at hx
    have heq : steinKernel p =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hτ_eq
    rw [heq.deriv_eq, deriv_id']; norm_num
  have hnot_diff : ¬ DifferentiableAt ℝ (steinKernel p) 0 := fun hd ↦ by
    have hR : HasDerivWithinAt (steinKernel p) 1 (Ioi 0) 0 :=
      (hasDerivAt_id 0).hasDerivWithinAt.congr hτ_eq (by simp [steinKernel_def, p])
    have hL : HasDerivWithinAt (steinKernel p) 0 (Iio 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
        (fun x hx ↦ by simp [steinKernel_def, p, (mem_Iio.mp hx).not_gt])
        (by simp [steinKernel_def, p])
    have h1 := UniqueDiffWithinAt.eq_deriv (Ioi (0 : ℝ)) (uniqueDiffWithinAt_Ioi 0) hR
      hd.hasDerivAt.hasDerivWithinAt
    have h0 := UniqueDiffWithinAt.eq_deriv (Iio (0 : ℝ)) (uniqueDiffWithinAt_Iio 0) hL
      hd.hasDerivAt.hasDerivWithinAt
    linarith
  refine ⟨hτ_eq, hnot_diff, ?_⟩
  simpa using integral_exp_neg_mul_steinKernel_le hp_nn hp_int hp1 h_sq
    (by rw [hS]; exact ordConnected_Ioi) hτ_cd one_pos hτ_deriv hs

end Witnesses

end ProbabilityTheory
