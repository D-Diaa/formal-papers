module

public import PaperLib.Analysis.IntegralEquation.VolterraDeconv
public import PaperLib.Probability.SPDE.StochasticWave.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# $L^2$ Convolution Volterra Integral Equations on Compact Time Horizons

Unconditional $L^2([0, T])$ theory for scalar causal convolution Volterra integral equations of the
second kind
$$X(t) + \beta \int_0^t K(t - s)\,X(s)\,ds = f(t) \qquad (t \in [0, T])$$
with $K, f \in L^2((0, T])$ and arbitrary coupling $\beta \in \mathbb{R}$, reusing
`MeasureTheory.halfLineConv`, `MeasureTheory.halfLineConvIter`, `MeasureTheory.halfLineDeconv`, and
`PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall` /
`PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall`:

1. **Cauchy–Schwarz and $L^2$ bounds for `halfLineConv` on $[0, T]$**: pointwise slice
   integrability, Cauchy–Schwarz bound, $L^2((0, T])$ closure, interval-integral and `eLpNorm`
   bounds, and pointwise-everywhere associativity on $[0, T]$.
2. **Iterated convolution factorial bounds and $L^2$ resolvent**: exact inductive $L^2$ and
   pointwise factorial bounds for `halfLineConvIter ((Set.Ioc 0 T).indicator K)`, the
   coupling-singularity-free resolvent tail `convVolterraTail` and resolvent
   `convVolterraResolvent` valid for all $\beta \in \mathbb{R}$ (including $\beta = 0$), uniform
   boundedness of the tail on $[0, T]$, $L^2((0, T])$ membership, and the a.e. resolvent equation
   bridged to `VolterraDeconv` on a measurable representative.
3. **Everywhere solvability, uniqueness, regularity, and stability**: explicit resolvent solution
   `convVolterraSolution`, $L^2$ regularity, pointwise-everywhere satisfaction of the Volterra
   equation on $[0, T]$, pointwise-everywhere and a.e. uniqueness via Cauchy–Schwarz and Grönwall,
   continuity preservation for continuous forcing, $L^2$ stability, and joint $(K, f)$ perturbation
   estimates.
4. **Concrete nontrivial witness**: exact exponential solution $X(t) = e^{-\beta t}$ for constant
   kernel $K \equiv 1$ and constant forcing $f \equiv 1$ across all $\beta \in \mathbb{R}$.

## Main declarations

* `MeasureTheory.integrableOn_mul_sub_Icc_of_memLp`, `MeasureTheory.abs_halfLineConv_le_of_memLp`,
  `MeasureTheory.sq_halfLineConv_le_of_memLp`, `MeasureTheory.memLp_halfLineConv`,
  `MeasureTheory.intervalIntegral_sq_halfLineConv_le`, `MeasureTheory.eLpNorm_halfLineConv_le`,
  `MeasureTheory.halfLineConv_assoc_of_memLp`.
* `MeasureTheory.memLp_halfLineConvIter_indicator`,
  `MeasureTheory.intervalIntegral_sq_halfLineConvIter_indicator_le`,
  `MeasureTheory.abs_halfLineConvIter_indicator_le`, `MeasureTheory.convVolterraTail`,
  `MeasureTheory.convVolterraResolvent`, `MeasureTheory.summable_convVolterraTail`,
  `MeasureTheory.abs_convVolterraTail_le`, `MeasureTheory.exists_abs_convVolterraTail_le`,
  `MeasureTheory.memLp_convVolterraTail`, `MeasureTheory.memLp_convVolterraResolvent`,
  `MeasureTheory.ae_convVolterraResolvent_add_conv_eq`.
* `MeasureTheory.convVolterraSolution`, `MeasureTheory.memLp_convVolterraSolution`,
  `MeasureTheory.eq_convVolterraSolution`, `MeasureTheory.eqOn_convVolterraSolution`,
  `MeasureTheory.ae_eq_convVolterraSolution`, `MeasureTheory.continuousOn_convVolterraSolution`,
  `MeasureTheory.intervalIntegral_sq_convVolterraSolution_le`,
  `MeasureTheory.eLpNorm_convVolterraSolution_le`,
  `MeasureTheory.sq_convVolterraSolution_le`,
  `MeasureTheory.intervalIntegral_sq_convVolterraSolution_sub_le`,
  `MeasureTheory.eLpNorm_convVolterraSolution_sub_le`.
* `MeasureTheory.convVolterraSolution_const_one`,
  `MeasureTheory.exists_nonconstant_convVolterraSolution_const_one`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Cauchy–Schwarz and $L^2$ Bounds for `halfLineConv` on $[0, T]$ -/

section HalfLineConvL2

private lemma restrict_Icc_eq_Ioc (t : ℝ) :
    (volume.restrict (Set.Icc 0 t) : Measure ℝ) = volume.restrict (Set.Ioc 0 t) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma memLp_Icc_of_Ioc {f : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp f 2 (volume.restrict (Set.Icc 0 t)) := by
  rw [restrict_Icc_eq_Ioc]
  exact hf.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)

private lemma measurePreserving_sub_left_Icc (t : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ t - y) (volume.restrict (Set.Icc 0 t))
      (volume.restrict (Set.Icc 0 t)) := by
  have he : MeasurableEmbedding (fun y : ℝ ↦ t - y) :=
    (Homeomorph.subLeft t).measurableEmbedding
  have hpre : (fun y : ℝ ↦ t - y) ⁻¹' Set.Icc 0 t = Set.Icc 0 t := by
    ext y; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  simpa only [hpre] using
    (volume.measurePreserving_sub_left t).restrict_preimage_emb he (Set.Icc 0 t)

private lemma memLp_sub_Icc {g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (fun y ↦ g (t - y)) 2 (volume.restrict (Set.Icc 0 t)) :=
  (memLp_Icc_of_Ioc ht hg).comp_measurePreserving (measurePreserving_sub_left_Icc t)

private lemma integrable_sq_of_memLp {f : ℝ → ℝ} {T : ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    IntegrableOn (fun s ↦ f s ^ 2) (Set.Ioc 0 T) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

private lemma intervalIntegrable_sq_of_memLp {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (integrable_sq_of_memLp hf)

private lemma integrableOn_of_memLp {f : ℝ → ℝ} {T : ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    IntegrableOn f (Set.Ioc 0 T) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))

private lemma memLp_of_abs_le_Ioc {f : ℝ → ℝ} {T : ℝ} (C : ℝ)
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T)))
    (hb : ∀ t ∈ Set.Ioc 0 T, |f t| ≤ C) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 T)) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact (memLp_const C).mono' hm (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hb t ht)

private lemma memLp_of_continuousOn_Icc {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact memLp_of_abs_le_Ioc C
    ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x (Set.Ioc_subset_Icc_self hx)

private lemma eLpNorm_two_restrict_Ioc_eq {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    eLpNorm f 2 (volume.restrict (Set.Ioc 0 T)) =
      ENNReal.ofReal (Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  simp_rw [show ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 from fun x ↦ by rw [Real.rpow_two, sq_abs],
    ← intervalIntegral.integral_of_le hT, ← one_div, ← Real.sqrt_eq_rpow]

private lemma halfLineConv_congr_ae_Ioc {f₁ f₂ g₁ g₂ : ℝ → ℝ} {T : ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Set.Ioc 0 T)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Set.Ioc 0 T)] g₂) :
    ∀ t ∈ Set.Icc 0 T, halfLineConv f₁ g₁ t = halfLineConv f₂ g₂ t := by
  intro t ht
  rw [halfLineConv_apply, halfLineConv_apply]
  have hf_t : f₁ =ᵐ[volume.restrict (Set.Icc 0 t)] f₂ := by
    rw [restrict_Icc_eq_Ioc]
    exact ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) hf
  have hg_t : g₁ =ᵐ[volume.restrict (Set.Icc 0 t)] g₂ := by
    rw [restrict_Icc_eq_Ioc]
    exact ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) hg
  have hg_sub : (fun y ↦ g₁ (t - y)) =ᵐ[volume.restrict (Set.Icc 0 t)] (fun y ↦ g₂ (t - y)) :=
    (measurePreserving_sub_left_Icc t).quasiMeasurePreserving.ae hg_t
  refine integral_congr_ae ?_
  filter_upwards [hf_t, hg_sub] with y hy1 hy2
  rw [hy1, hy2]

private lemma halfLineConv_eq_intervalIntegral_sub (f g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv f g t = ∫ s in (0 : ℝ)..t, f (t - s) * g s := by
  rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral g f ht]
  exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _

private lemma intervalIntegral_sq_mono {f : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    ∫ s in (0 : ℝ)..t, f s ^ 2 ≤ ∫ s in (0 : ℝ)..T, f s ^ 2 := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le (ht.1.trans ht.2)]
  exact setIntegral_mono_set (integrable_sq_of_memLp hf)
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))

/-- For `f, g ∈ L²((0, T])` and every `t ∈ [0, T]`, the slice `y ↦ f y * g (t - y)` is
integrable on `[0, t]`. -/
theorem integrableOn_mul_sub_Icc_of_memLp {f g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    IntegrableOn (fun y ↦ f y * g (t - y)) (Set.Icc 0 t) :=
  memLp_one_iff_integrable.mp ((memLp_Icc_of_Ioc ht hf).mul (memLp_sub_Icc ht hg))

/-- Pointwise-everywhere Cauchy–Schwarz inequality for `halfLineConv`: for `f, g ∈ L²((0, T])`
and every `t ∈ [0, T]`,
`|halfLineConv f g t| ≤ (∫ s in 0..t, f s ^ 2) ^ (1 / 2) * (∫ s in 0..t, g s ^ 2) ^ (1 / 2)`. -/
theorem abs_halfLineConv_le_of_memLp {f g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    |halfLineConv f g t| ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) ^ (1 / 2 : ℝ) *
        (∫ s in (0 : ℝ)..t, g s ^ 2) ^ (1 / 2 : ℝ) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_Icc_of_Ioc ht hf) (memLp_sub_Icc ht hg)
  have h1 : ∫ y in Set.Icc 0 t, f y ^ 2 = ∫ s in (0 : ℝ)..t, f s ^ 2 := by
    rw [restrict_Icc_eq_Ioc, intervalIntegral.integral_of_le ht.1]
  have h2 : ∫ y in Set.Icc 0 t, g (t - y) ^ 2 = ∫ s in (0 : ℝ)..t, g s ^ 2 := by
    rw [restrict_Icc_eq_Ioc, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_comp_sub_left (f := fun s ↦ g s ^ 2) t, sub_self, sub_zero]
  rw [← halfLineConv_apply, h1, h2] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (intervalIntegral.integral_nonneg ht.1
    fun _ _ ↦ sq_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at hsqrt
  exact hsqrt

/-- Squared pointwise Cauchy–Schwarz bound for `halfLineConv` at every `t ∈ [0, T]`. -/
theorem sq_halfLineConv_le_of_memLp {f g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    halfLineConv f g t ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) * (∫ s in (0 : ℝ)..t, g s ^ 2) := by
  have hf_nn : 0 ≤ ∫ s in (0 : ℝ)..t, f s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  calc halfLineConv f g t ^ 2 = |halfLineConv f g t| ^ 2 := (sq_abs _).symm
    _ ≤ ((∫ s in (0 : ℝ)..t, f s ^ 2) ^ (1 / 2 : ℝ) *
          (∫ s in (0 : ℝ)..t, g s ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_halfLineConv_le_of_memLp ht hf hg) 2
    _ = (∫ s in (0 : ℝ)..t, f s ^ 2) * (∫ s in (0 : ℝ)..t, g s ^ 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_pow,
          Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]

private lemma sq_halfLineConv_le_Ioc {f g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    halfLineConv f g t ^ 2 ≤ (∫ s in (0 : ℝ)..T, f s ^ 2) * (∫ s in (0 : ℝ)..T, g s ^ 2) :=
  (sq_halfLineConv_le_of_memLp ht hf hg).trans
    (mul_le_mul (intervalIntegral_sq_mono ht hf) (intervalIntegral_sq_mono ht hg)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (ht.1.trans ht.2) fun _ _ ↦ sq_nonneg _))

/-- If `f, g ∈ L²((0, T])`, then `halfLineConv f g ∈ L²((0, T])`. -/
theorem memLp_halfLineConv {f g : ℝ → ℝ} {T : ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (halfLineConv f g) 2 (volume.restrict (Set.Ioc 0 T)) := by
  rcases le_or_gt 0 T with hT | hT
  · have hmeas : AEStronglyMeasurable (halfLineConv f g) (volume.restrict (Set.Ioc 0 T)) := by
      refine (measurable_halfLineConv hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        (halfLineConv_congr_ae_Ioc hf.aestronglyMeasurable.ae_eq_mk
          hg.aestronglyMeasurable.ae_eq_mk t (Set.Ioc_subset_Icc_self ht)).symm
    refine memLp_of_abs_le_Ioc
      (Real.sqrt ((∫ s in (0 : ℝ)..T, f s ^ 2) * (∫ s in (0 : ℝ)..T, g s ^ 2))) hmeas fun t ht ↦ ?_
    simpa only [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (sq_halfLineConv_le_Ioc (Set.Ioc_subset_Icc_self ht) hf hg)
  · rw [Set.Ioc_eq_empty_of_le hT.le, Measure.restrict_empty]
    exact memLp_measure_zero

/-- $L^2((0, T])$ integral bound for `halfLineConv`: for `0 ≤ T` and `f, g ∈ L²((0, T])`,
`∫ t in 0..T, halfLineConv f g t ^ 2 ≤ T * (∫ s in 0..T, f s ^ 2) * (∫ s in 0..T, g s ^ 2)`. -/
theorem intervalIntegral_sq_halfLineConv_le {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    ∫ t in (0 : ℝ)..T, halfLineConv f g t ^ 2 ≤
      T * (∫ s in (0 : ℝ)..T, f s ^ 2) * (∫ s in (0 : ℝ)..T, g s ^ 2) := by
  have hconv_i := intervalIntegrable_sq_of_memLp hT (memLp_halfLineConv hf hg)
  calc ∫ t in (0 : ℝ)..T, halfLineConv f g t ^ 2
      ≤ ∫ _ in (0 : ℝ)..T, (∫ s in (0 : ℝ)..T, f s ^ 2) * (∫ s in (0 : ℝ)..T, g s ^ 2) := by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hconv_i)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun _ ht ↦ sq_halfLineConv_le_Ioc (Set.Ioc_subset_Icc_self ht) hf hg
    _ = T * (∫ s in (0 : ℝ)..T, f s ^ 2) * (∫ s in (0 : ℝ)..T, g s ^ 2) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

/-- $L^2((0, T])$ `eLpNorm` bound for `halfLineConv`. -/
theorem eLpNorm_halfLineConv_le {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    eLpNorm (halfLineConv f g) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (Real.sqrt T) *
        eLpNorm f 2 (volume.restrict (Set.Ioc 0 T)) *
        eLpNorm g 2 (volume.restrict (Set.Ioc 0 T)) := by
  rw [eLpNorm_two_restrict_Ioc_eq hT (memLp_halfLineConv hf hg),
    eLpNorm_two_restrict_Ioc_eq hT hf, eLpNorm_two_restrict_Ioc_eq hT hg]
  have hf_nn : 0 ≤ ∫ s in (0 : ℝ)..T, f s ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (∫ t in (0 : ℝ)..T, halfLineConv f g t ^ 2)
      ≤ Real.sqrt (T * (∫ s in (0 : ℝ)..T, f s ^ 2) * (∫ s in (0 : ℝ)..T, g s ^ 2)) :=
        Real.sqrt_le_sqrt (intervalIntegral_sq_halfLineConv_le hT hf hg)
    _ = Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) *
          Real.sqrt (∫ s in (0 : ℝ)..T, g s ^ 2) := by
        rw [Real.sqrt_mul (mul_nonneg hT hf_nn), Real.sqrt_mul hT]

/-- Pointwise-everywhere associativity of `halfLineConv` on `[0, T]` for functions in
`L²((0, T])`. -/
theorem halfLineConv_assoc_of_memLp {f g h : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T)))
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    halfLineConv (halfLineConv f g) h t = halfLineConv f (halfLineConv g h) t := by
  let f₀ := hf.aestronglyMeasurable.mk f
  let g₀ := hg.aestronglyMeasurable.mk g
  let h₀ := hh.aestronglyMeasurable.mk h
  have hh₀_m : Measurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg_eq : halfLineConv f g =ᵐ[volume.restrict (Set.Ioc 0 T)] halfLineConv f₀ g₀ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      halfLineConv_congr_ae_Ioc hf.aestronglyMeasurable.ae_eq_mk
        hg.aestronglyMeasurable.ae_eq_mk s (Set.Ioc_subset_Icc_self hs)
  have hgh_eq : halfLineConv g h =ᵐ[volume.restrict (Set.Ioc 0 T)] halfLineConv g₀ h₀ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      halfLineConv_congr_ae_Ioc hg.aestronglyMeasurable.ae_eq_mk
        hh.aestronglyMeasurable.ae_eq_mk s (Set.Ioc_subset_Icc_self hs)
  rw [halfLineConv_congr_ae_Ioc hfg_eq hh.aestronglyMeasurable.ae_eq_mk t ht,
    halfLineConv_congr_ae_Ioc hf.aestronglyMeasurable.ae_eq_mk hgh_eq t ht]
  let Sx : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t}
  have hSx_m : MeasurableSet Sx := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  let Kx : ℝ → ℝ → ℝ := fun y z ↦
    Sx.indicator (fun q ↦ f₀ q.2 * g₀ (q.1 - q.2) * h₀ (t - q.1)) (y, z)
  have hKx_m : Measurable (Function.uncurry Kx) :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦ f₀ q.2 * g₀ (q.1 - q.2) * h₀ (t - q.1)).indicator
      hSx_m
  have hf₀_mem : MemLp f₀ 2 (volume.restrict (Set.Ioc 0 T)) :=
    hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hg₀_mem : MemLp g₀ 2 (volume.restrict (Set.Ioc 0 T)) :=
    hg.ae_eq hg.aestronglyMeasurable.ae_eq_mk
  have hh₀_mem : MemLp h₀ 2 (volume.restrict (Set.Ioc 0 T)) :=
    hh.ae_eq hh.aestronglyMeasurable.ae_eq_mk
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Cfg : ℝ := (∫ s in (0 : ℝ)..T, |f₀ s| ^ 2) ^ (1 / 2 : ℝ) *
    (∫ s in (0 : ℝ)..T, |g₀ s| ^ 2) ^ (1 / 2 : ℝ)
  have hKx_int : Integrable (Function.uncurry Kx) (volume.prod volume) := by
    refine ⟨hKx_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hKx_m.eNorm.aemeasurable]
    have hinner : ∀ y : ℝ, ∫⁻ z, ‖Kx y z‖ₑ ≤
        (Set.Icc 0 t).indicator (fun y ↦ ENNReal.ofReal Cfg * ‖h₀ (t - y)‖ₑ) y := fun y ↦ by
      by_cases hy : y ∈ Set.Icc (0 : ℝ) t
      · rw [Set.indicator_of_mem hy]
        have hyT : y ∈ Set.Icc 0 T := ⟨hy.1, hy.2.trans ht.2⟩
        have hslice_int := integrableOn_mul_sub_Icc_of_memLp hyT hf₀_mem hg₀_mem
        have hslice_le : ∫ z in Set.Icc 0 y, |f₀ z * g₀ (y - z)| ≤ Cfg := by
          have hcs := abs_halfLineConv_le_of_memLp hyT hf₀_mem.abs hg₀_mem.abs
          have hconv_nn : halfLineConv |f₀| |g₀| y = ∫ z in Set.Icc 0 y, |f₀ z * g₀ (y - z)| := by
            rw [halfLineConv_apply]
            exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ (abs_mul _ _).symm
          rw [hconv_nn, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc
            fun _ _ ↦ abs_nonneg _)] at hcs
          exact hcs.trans (mul_le_mul
            (Real.rpow_le_rpow (intervalIntegral.integral_nonneg hyT.1 fun _ _ ↦ sq_nonneg _)
              (intervalIntegral_sq_mono hyT hf₀_mem.abs) (by norm_num))
            (Real.rpow_le_rpow (intervalIntegral.integral_nonneg hyT.1 fun _ _ ↦ sq_nonneg _)
              (intervalIntegral_sq_mono hyT hg₀_mem.abs) (by norm_num))
            (Real.rpow_nonneg (intervalIntegral.integral_nonneg hyT.1 fun _ _ ↦ sq_nonneg _) _)
            (Real.rpow_nonneg (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _) _))
        have heq_l : (∫⁻ z, ‖Kx y z‖ₑ) =
            (∫⁻ z in Set.Icc 0 y, ‖f₀ z * g₀ (y - z)‖ₑ) * ‖h₀ (t - y)‖ₑ := by
          rw [← lintegral_indicator measurableSet_Icc, ← lintegral_mul_const _
            ((by fun_prop : Measurable fun z ↦ ‖f₀ z * g₀ (y - z)‖ₑ).indicator measurableSet_Icc)]
          exact lintegral_congr fun z ↦ by
            by_cases hz : 0 ≤ z ∧ z ≤ y <;> simp [Kx, Sx, hy.2, hz, Set.indicator, eNorm_mul]
        rw [heq_l]; gcongr
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hslice_int]
        exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hslice_le)
      · rw [Set.indicator_of_notMem hy]
        exact le_of_eq ((lintegral_eq_zero_iff (hKx_m.eNorm.comp
          (measurable_const.prodMk measurable_id))).mpr (ae_of_all _ fun z ↦ by
            simp [Kx, Set.indicator_of_notMem (show (y, z) ∉ Sx from
              fun h ↦ hy ⟨h.1.trans h.2.1, h.2.2⟩)]))
    have hh_sub_int : IntegrableOn (fun y ↦ h₀ (t - y)) (Set.Icc 0 t) := by
      let _ : IsFiniteMeasure (volume.restrict (Set.Icc 0 t)) :=
        isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      exact memLp_one_iff_integrable.mp ((memLp_sub_Icc ht hh₀_mem).mono_exponent (by norm_num))
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ by
      simp only [Function.uncurry_apply_pair]; exact hinner y) ?_
    rw [lintegral_indicator measurableSet_Icc,
      lintegral_const_mul _ (by fun_prop : Measurable fun a : ℝ ↦ ‖h₀ (t - a)‖ₑ)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_sub_int.2
  have hLHS : halfLineConv (halfLineConv f₀ g₀) h₀ t = ∫ y, ∫ z, Kx y z := by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem hy, halfLineConv_apply, ← integral_mul_const,
        ← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        by_cases hz : 0 ≤ z ∧ z ≤ y <;> simp [Kx, Sx, hy.2, hz, Set.indicator])
    · rw [Set.indicator_of_notMem hy]; symm
      exact integral_eq_zero_of_ae (ae_of_all _ fun z ↦ by
        simp [Kx, Set.indicator_of_notMem
          (show (y, z) ∉ Sx from fun h ↦ hy ⟨h.1.trans h.2.1, h.2.2⟩)])
  have hRHS : ∫ z, ∫ y, Kx y z = halfLineConv f₀ (halfLineConv g₀ h₀) t := by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem hz, halfLineConv_apply, ← integral_const_mul,
        ← integral_indicator measurableSet_Icc]
      dsimp only; rw [← integral_add_left_eq_self (fun y ↦ Kx y z) z]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Set.Icc (0 : ℝ) (t - z)
      · have hm : (z + u, z) ∈ Sx := ⟨hz.1, le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩
        simp [Kx, Set.indicator_of_mem hu, Set.indicator_of_mem hm, mul_assoc, sub_add_eq_sub_sub]
      · have hnot : (z + u, z) ∉ Sx := fun h ↦ hu ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
        simp [Kx, Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
    · rw [Set.indicator_of_notMem hz]
      exact integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by
        simp [Kx, Set.indicator_of_notMem
          (show (y, z) ∉ Sx from fun h ↦ hz ⟨h.1, h.2.1.trans h.2.2⟩)])
  rw [hLHS, integral_integral_swap hKx_int, hRHS]

end HalfLineConvL2

/-! ### 2. Iterated Convolution Factorial Bounds and $L^2$ Resolvent -/

section IteratedConvResolvent

private lemma memLp_indicator_Ioc_self {K : ℝ → ℝ} {T : ℝ}
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp ((Set.Ioc 0 T).indicator K) 2 (volume.restrict (Set.Ioc 0 T)) :=
  hK.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦
    (Set.indicator_of_mem hx K).symm)

private lemma intervalIntegral_sq_indicator_Ioc_le {K : ℝ → ℝ} {T s : ℝ}
    (hs : s ∈ Set.Icc 0 T) (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    ∫ u in (0 : ℝ)..s, (Set.Ioc 0 T).indicator K u ^ 2 ≤ ∫ u in (0 : ℝ)..T, K u ^ 2 := by
  have heq : ∫ u in (0 : ℝ)..s, (Set.Ioc 0 T).indicator K u ^ 2 = ∫ u in (0 : ℝ)..s, K u ^ 2 := by
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [Set.indicator_of_mem (Set.Ioc_subset_Ioc_right hs.2 hu)]
  rw [heq]
  exact intervalIntegral_sq_mono hs hK

/-- Every iterated convolution power `halfLineConvIter ((Set.Ioc 0 T).indicator K) n` belongs to
`L²((0, T])` whenever `K ∈ L²((0, T])`. -/
theorem memLp_halfLineConvIter_indicator {K : ℝ → ℝ} {T : ℝ}
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    ∀ n : ℕ, MemLp (halfLineConvIter ((Set.Ioc 0 T).indicator K) n) 2
      (volume.restrict (Set.Ioc 0 T))
  | 0 => by
      have h0 : halfLineConvIter ((Set.Ioc 0 T).indicator K) 0 =ᵐ[volume.restrict (Set.Ioc 0 T)]
          (Set.Ioc 0 T).indicator K :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          rw [halfLineConvIter_zero, Set.indicator_of_mem (ht.1.le : t ∈ Set.Ici 0)]
      exact (memLp_indicator_Ioc_self hK).ae_eq h0.symm
  | n + 1 => by
      have hsucc : halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) =
          halfLineConv (halfLineConvIter ((Set.Ioc 0 T).indicator K) n)
            ((Set.Ioc 0 T).indicator K) := funext fun x ↦ halfLineConvIter_succ _ n x
      rw [hsucc]
      exact memLp_halfLineConv (memLp_halfLineConvIter_indicator hK n)
        (memLp_indicator_Ioc_self hK)

/-- Exact inductive $L^2$ integral bound for iterated causal convolution powers of
`(Set.Ioc 0 T).indicator K`: for all `n : ℕ` and `t ∈ [0, T]`,
`∫ s in 0..t, halfLineConvIter ((Set.Ioc 0 T).indicator K) n s ^ 2 ≤`
`(∫ s in 0..T, K s ^ 2) ^ (n + 1) * t ^ n / n!`. -/
theorem intervalIntegral_sq_halfLineConvIter_indicator_le {K : ℝ → ℝ} {T : ℝ}
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    ∀ n : ℕ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      ∫ s in (0 : ℝ)..t, halfLineConvIter ((Set.Ioc 0 T).indicator K) n s ^ 2 ≤
        (∫ s in (0 : ℝ)..T, K s ^ 2) ^ (n + 1) * t ^ n / (n.factorial : ℝ)
  | 0, t, ht => by
      simp only [zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      have heq : ∫ s in (0 : ℝ)..t, halfLineConvIter ((Set.Ioc 0 T).indicator K) 0 s ^ 2 =
          ∫ s in (0 : ℝ)..t, K s ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hsT : s ∈ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2 hs
        rw [halfLineConvIter_zero, Set.indicator_of_mem (hs.1.le : s ∈ Set.Ici 0),
          Set.indicator_of_mem hsT]
      rw [heq]
      exact intervalIntegral_sq_mono ht hK
  | n + 1, t, ht => by
      have hT : 0 ≤ T := ht.1.trans ht.2
      let Kind := (Set.Ioc 0 T).indicator K
      let M2 := ∫ s in (0 : ℝ)..T, K s ^ 2
      have hM2_nn : 0 ≤ M2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
      have hKind_mem := memLp_indicator_Ioc_self hK
      have hpt : ∀ s ∈ Set.Icc 0 t,
          halfLineConvIter Kind (n + 1) s ^ 2 ≤
            (M2 ^ (n + 2) / (n.factorial : ℝ)) * s ^ n := by
        intro s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [halfLineConvIter_succ]
        have hcs := sq_halfLineConv_le_of_memLp hsT
          (memLp_halfLineConvIter_indicator hK n) hKind_mem
        have hih := intervalIntegral_sq_halfLineConvIter_indicator_le hK n hsT
        have hK_s := intervalIntegral_sq_indicator_Ioc_le hsT hK
        have hih_nn : 0 ≤ M2 ^ (n + 1) * s ^ n / (n.factorial : ℝ) :=
          div_nonneg (mul_nonneg (pow_nonneg hM2_nn _) (pow_nonneg hs.1 _)) (Nat.cast_nonneg _)
        calc halfLineConv (halfLineConvIter Kind n) Kind s ^ 2
            ≤ (∫ u in (0 : ℝ)..s, halfLineConvIter Kind n u ^ 2) *
                (∫ u in (0 : ℝ)..s, Kind u ^ 2) := hcs
          _ ≤ (M2 ^ (n + 1) * s ^ n / (n.factorial : ℝ)) * M2 :=
              mul_le_mul hih hK_s
                (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _) hih_nn
          _ = (M2 ^ (n + 2) / (n.factorial : ℝ)) * s ^ n := by rw [pow_succ]; ring
      have hiter_i : IntervalIntegrable (fun s ↦ halfLineConvIter Kind (n + 1) s ^ 2)
          volume 0 t :=
        (intervalIntegrable_sq_of_memLp hT (memLp_halfLineConvIter_indicator hK (n + 1))).mono_set
          (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2)
      have hrhs_i : IntervalIntegrable (fun s ↦ (M2 ^ (n + 2) / (n.factorial : ℝ)) * s ^ n)
          volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ ↦
          (M2 ^ (n + 2) / (n.factorial : ℝ)) * s ^ n).intervalIntegrable 0 t
      refine (intervalIntegral.integral_mono_on ht.1 hiter_i hrhs_i hpt).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ]
      dsimp only [M2]
      push_cast
      field_simp

/-- Pointwise factorial bound on iterated causal convolution powers for `K ∈ L²((0, T])`:
for all `n : ℕ` and every `t ∈ [0, T]`,
`|halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t| ≤`
`(∫ s in 0..T, K s ^ 2) ^ ((n + 2) / 2) * t ^ (n / 2) / √(n!)`. -/
theorem abs_halfLineConvIter_indicator_le {K : ℝ → ℝ} {T : ℝ}
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t| ≤
      (∫ s in (0 : ℝ)..T, K s ^ 2) ^ (((n : ℝ) + 2) / 2) *
        t ^ ((n : ℝ) / 2) / Real.sqrt (n.factorial : ℝ) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Kind := (Set.Ioc 0 T).indicator K
  let M2 := ∫ s in (0 : ℝ)..T, K s ^ 2
  have hM2_nn : 0 ≤ M2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hih_nn : 0 ≤ M2 ^ (n + 1) * t ^ n / (n.factorial : ℝ) :=
    div_nonneg (mul_nonneg (pow_nonneg hM2_nn _) (pow_nonneg ht.1 _)) (Nat.cast_nonneg _)
  have hsq : halfLineConvIter Kind (n + 1) t ^ 2 ≤ M2 ^ (n + 2) * t ^ n / (n.factorial : ℝ) := by
    rw [halfLineConvIter_succ]
    calc halfLineConv (halfLineConvIter Kind n) Kind t ^ 2
        ≤ (∫ u in (0 : ℝ)..t, halfLineConvIter Kind n u ^ 2) *
            (∫ u in (0 : ℝ)..t, Kind u ^ 2) :=
          sq_halfLineConv_le_of_memLp ht (memLp_halfLineConvIter_indicator hK n)
            (memLp_indicator_Ioc_self hK)
      _ ≤ (M2 ^ (n + 1) * t ^ n / (n.factorial : ℝ)) * M2 :=
          mul_le_mul (intervalIntegral_sq_halfLineConvIter_indicator_le hK n ht)
            (intervalIntegral_sq_indicator_Ioc_le ht hK)
            (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _) hih_nn
      _ = M2 ^ (n + 2) * t ^ n / (n.factorial : ℝ) := by rw [pow_succ]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_div (mul_nonneg (pow_nonneg hM2_nn _) (pow_nonneg ht.1 _)),
    Real.sqrt_mul (pow_nonneg hM2_nn _)] at hsqrt
  refine hsqrt.trans_eq ?_
  have h1 : Real.sqrt (M2 ^ (n + 2)) = M2 ^ (((n : ℝ) + 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast M2 (n + 2), ← Real.rpow_mul hM2_nn]
    congr 1; push_cast; ring
  have h2 : Real.sqrt (t ^ n) = t ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t n, ← Real.rpow_mul ht.1]
    congr 1; ring
  rw [h1, h2]

/-- Resolvent tail series for the convolution Volterra equation on `[0, T]` with coupling `β`:
`∑' n, (-1) ^ (n + 1) * β ^ (n + 1) * halfLineConvIter ((Ioc 0 T).indicator K) (n + 1) t`. -/
def convVolterraTail (K : ℝ → ℝ) (β T t : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * β ^ (n + 1) *
    halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t

/-- Definitional unfolding of `MeasureTheory.convVolterraTail`. -/
theorem convVolterraTail_def (K : ℝ → ℝ) (β T : ℝ) :
    convVolterraTail K β T = fun t ↦ ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * β ^ (n + 1) *
      halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t := rfl

@[grind =]
theorem convVolterraTail_apply (K : ℝ → ℝ) (β T t : ℝ) :
    convVolterraTail K β T t = ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * β ^ (n + 1) *
      halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t := rfl

@[simp]
theorem convVolterraTail_zero_rate (K : ℝ → ℝ) (T t : ℝ) :
    convVolterraTail K 0 T t = 0 := by
  simp [convVolterraTail_apply]

/-- `convVolterraTail` vanishes identically on `(-∞, 0]`. -/
theorem convVolterraTail_eq_zero_of_nonpos (K : ℝ → ℝ) (β T : ℝ) {t : ℝ} (ht : t ≤ 0) :
    convVolterraTail K β T t = 0 := by
  rw [convVolterraTail_apply]
  simp_rw [halfLineConvIter_succ, halfLineConv_eq_zero_of_nonpos ht]
  simp

/-- Convolution Volterra resolvent kernel on `[0, T]` with coupling `β ∈ ℝ`:
`convVolterraResolvent K β T t = K t + convVolterraTail K β T t`. -/
def convVolterraResolvent (K : ℝ → ℝ) (β T t : ℝ) : ℝ :=
  K t + convVolterraTail K β T t

/-- Definitional unfolding of `MeasureTheory.convVolterraResolvent`. -/
theorem convVolterraResolvent_def (K : ℝ → ℝ) (β T : ℝ) :
    convVolterraResolvent K β T = fun t ↦ K t + convVolterraTail K β T t := rfl

@[grind =]
theorem convVolterraResolvent_apply (K : ℝ → ℝ) (β T t : ℝ) :
    convVolterraResolvent K β T t = K t + convVolterraTail K β T t := rfl

@[simp]
theorem convVolterraResolvent_zero_rate (K : ℝ → ℝ) (T t : ℝ) :
    convVolterraResolvent K 0 T t = K t := by
  simp [convVolterraResolvent_apply]

private lemma pow_div_sqrt_factorial_le_exp_mul (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    a ^ n / Real.sqrt (n.factorial : ℝ) ≤ Real.exp (2 * a ^ 2) * (1 / 2 : ℝ) ^ n := by
  have hpow := Real.pow_div_factorial_le_exp (4 * a ^ 2) (by positivity) n
  have heq : (4 * a ^ 2) ^ n / (n.factorial : ℝ) = ((2 * a) ^ n) ^ 2 / (n.factorial : ℝ) := by
    congr 1; rw [← pow_mul, mul_comm n 2, pow_mul]; congr 1; ring
  have hsqrt := Real.sqrt_le_sqrt (heq ▸ hpow)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
    show Real.sqrt (Real.exp (4 * a ^ 2)) = Real.exp (2 * a ^ 2) by
      rw [show 4 * a ^ 2 = (2 * a ^ 2) + (2 * a ^ 2) by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]] at hsqrt
  calc a ^ n / Real.sqrt (n.factorial : ℝ)
      = ((2 * a) ^ n / Real.sqrt (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by
        rw [mul_pow, div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]
    _ ≤ Real.exp (2 * a ^ 2) * (1 / 2 : ℝ) ^ n := by gcongr

private lemma summable_pow_div_sqrt_factorial (a : ℝ) (ha : 0 ≤ a) :
    Summable fun n : ℕ ↦ a ^ n / Real.sqrt (n.factorial : ℝ) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (pow_div_sqrt_factorial_le_exp_mul a ha)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

private lemma convVolterraTail_term_norm_le {K : ℝ → ℝ} {T β t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) (n : ℕ) :
    ‖(-1 : ℝ) ^ (n + 1) * β ^ (n + 1) *
        halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t‖ ≤
      |β| * (∫ s in (0 : ℝ)..T, K s ^ 2) *
        ((|β| * Real.sqrt ((∫ s in (0 : ℝ)..T, K s ^ 2) * T)) ^ n /
          Real.sqrt (n.factorial : ℝ)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let M2 := ∫ s in (0 : ℝ)..T, K s ^ 2
  have hM2_nn : 0 ≤ M2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have ht_le : t ^ ((n : ℝ) / 2) ≤ T ^ ((n : ℝ) / 2) := by
    rcases eq_or_ne n 0 with rfl | hn <;> [simp; exact Real.rpow_le_rpow ht.1 ht.2 (by positivity)]
  have hprod : M2 ^ (((n : ℝ) + 2) / 2) * T ^ ((n : ℝ) / 2) = M2 * (Real.sqrt (M2 * T)) ^ n := by
    have hsplit : M2 ^ (((n : ℝ) + 2) / 2) = M2 * M2 ^ ((n : ℝ) / 2) := by
      rcases eq_or_lt_of_le hM2_nn with h0 | hpos
      · rw [← h0]; rcases eq_or_ne n 0 with rfl | hn <;>
          [simp; simp [Real.zero_rpow (by positivity : ((n : ℝ) + 2) / 2 ≠ 0)]]
      · rw [show ((n : ℝ) + 2) / 2 = 1 + (n : ℝ) / 2 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hsplit, mul_assoc, ← Real.mul_rpow hM2_nn hT, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_nonneg hM2_nn hT), mul_comm (1 / 2 : ℝ) (n : ℝ), div_eq_mul_one_div]
  calc |β| ^ (n + 1) * |halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t|
      ≤ |β| ^ (n + 1) * (M2 ^ (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) /
          Real.sqrt (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_halfLineConvIter_indicator_le hK n ht) (by positivity)
    _ ≤ |β| ^ (n + 1) * (M2 ^ (((n : ℝ) + 2) / 2) * T ^ ((n : ℝ) / 2) /
          Real.sqrt (n.factorial : ℝ)) := by gcongr
    _ = |β| * M2 * ((|β| * Real.sqrt (M2 * T)) ^ n / Real.sqrt (n.factorial : ℝ)) := by
        rw [hprod, pow_succ', mul_pow]; ring

/-- Summability of the resolvent tail series `convVolterraTail K β T t` for every `t ∈ [0, T]`
when `K ∈ L²((0, T])`. -/
theorem summable_convVolterraTail {K : ℝ → ℝ} {T : ℝ} (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * β ^ (n + 1) *
      halfLineConvIter ((Set.Ioc 0 T).indicator K) (n + 1) t :=
  Summable.of_norm_bounded ((summable_pow_div_sqrt_factorial _ (by positivity)).mul_left _)
    (convVolterraTail_term_norm_le ht hK)

/-- Uniform pointwise bound on `convVolterraTail K β T` over `[0, T]`. -/
theorem abs_convVolterraTail_le {K : ℝ → ℝ} {T : ℝ} (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    |convVolterraTail K β T t| ≤
      |β| * (∫ s in (0 : ℝ)..T, K s ^ 2) *
        (2 * Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * T)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let M2 := ∫ s in (0 : ℝ)..T, K s ^ 2
  have hM2_nn : 0 ≤ M2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  let a := |β| * Real.sqrt (M2 * T)
  have hmaj : Summable fun n : ℕ ↦ |β| * M2 * (a ^ n / Real.sqrt (n.factorial : ℝ)) :=
    (summable_pow_div_sqrt_factorial a (by positivity)).mul_left _
  have hnorm_sum := Summable.of_norm_bounded hmaj (convVolterraTail_term_norm_le ht hK)
  have hsum_exp : ∑' n : ℕ, Real.exp (2 * a ^ 2) * (1 / 2 : ℝ) ^ n = 2 * Real.exp (2 * a ^ 2) := by
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have ha_nonneg : 0 ≤ a := by positivity
  calc |convVolterraTail K β T t|
      ≤ ∑' n : ℕ, |β| * M2 * (a ^ n / Real.sqrt (n.factorial : ℝ)) := by
        rw [convVolterraTail_apply, ← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hnorm_sum.norm).trans
          (Summable.tsum_le_tsum (convVolterraTail_term_norm_le ht hK) hnorm_sum.norm hmaj)
    _ = |β| * M2 * ∑' n : ℕ, a ^ n / Real.sqrt (n.factorial : ℝ) := tsum_mul_left
    _ ≤ |β| * M2 * (2 * Real.exp (2 * a ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hsum_exp ▸ Summable.tsum_le_tsum
          (pow_div_sqrt_factorial_le_exp_mul a ha_nonneg)
          (summable_pow_div_sqrt_factorial a ha_nonneg)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _))
          (mul_nonneg (abs_nonneg _) hM2_nn)
    _ = _ := by
        congr 3; dsimp only [M2, a]; rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hM2_nn hT)]; ring

/-- Uniform boundedness of `convVolterraTail K β T` on `[0, T]`. -/
theorem exists_abs_convVolterraTail_le {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, |convVolterraTail K β T t| ≤ C :=
  ⟨|β| * (∫ s in (0 : ℝ)..T, K s ^ 2) *
      (2 * Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * T)),
    mul_nonneg (mul_nonneg (abs_nonneg _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (Real.exp_pos _).le),
    fun _ ht ↦ abs_convVolterraTail_le β ht hK⟩

private lemma indicator_Ioc_ae_eq {K₁ K₂ : ℝ → ℝ} {T : ℝ}
    (hK : K₁ =ᵐ[volume.restrict (Set.Ioc 0 T)] K₂) :
    (Set.Ioc 0 T).indicator K₁ =ᵐ[volume] (Set.Ioc 0 T).indicator K₂ := by
  rw [Filter.EventuallyEq, ae_iff]
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hK
  refine measure_mono_null (fun x hx ↦ ?_) hK
  change (Set.Ioc 0 T).indicator K₁ x ≠ (Set.Ioc 0 T).indicator K₂ x at hx
  by_cases hxI : x ∈ Set.Ioc 0 T
  · rw [Set.indicator_of_mem hxI, Set.indicator_of_mem hxI] at hx
    exact ⟨hx, hxI⟩
  · exact False.elim (hx (by simp only [Set.indicator_of_notMem hxI]))

private lemma halfLineConvIter_indicator_ae_eq {K₁ K₂ : ℝ → ℝ} {T : ℝ}
    (hK : K₁ =ᵐ[volume.restrict (Set.Ioc 0 T)] K₂) :
    ∀ n : ℕ,
      (n = 0 → halfLineConvIter ((Set.Ioc 0 T).indicator K₁) 0 =ᵐ[volume]
        halfLineConvIter ((Set.Ioc 0 T).indicator K₂) 0) ∧
      (0 < n → ∀ t : ℝ, halfLineConvIter ((Set.Ioc 0 T).indicator K₁) n t =
        halfLineConvIter ((Set.Ioc 0 T).indicator K₂) n t)
  | 0 => ⟨fun _ ↦ (indicator_Ioc_ae_eq hK).mono fun x hx ↦ by
      by_cases hx0 : 0 ≤ x
      · rw [halfLineConvIter_zero, halfLineConvIter_zero,
          Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx0),
          Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx0), hx]
      · rw [halfLineConvIter_zero, halfLineConvIter_zero,
          Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx0),
          Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx0)],
      fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  | n + 1 => ⟨fun h ↦ absurd h (Nat.succ_ne_zero n), fun _ t ↦ by
      rw [halfLineConvIter_succ, halfLineConvIter_succ, halfLineConv_apply, halfLineConv_apply]
      have hleft : halfLineConvIter ((Set.Ioc 0 T).indicator K₁) n =ᵐ[volume.restrict (Set.Icc 0 t)]
          halfLineConvIter ((Set.Ioc 0 T).indicator K₂) n := by
        rcases eq_or_ne n 0 with rfl | hn
        · exact ae_restrict_of_ae ((halfLineConvIter_indicator_ae_eq hK 0).1 rfl)
        · exact ae_of_all _ fun y ↦
            (halfLineConvIter_indicator_ae_eq hK n).2 (Nat.pos_of_ne_zero hn) y
      have hright : (fun y ↦ (Set.Ioc 0 T).indicator K₁ (t - y)) =ᵐ[volume.restrict (Set.Icc 0 t)]
          (fun y ↦ (Set.Ioc 0 T).indicator K₂ (t - y)) :=
        ae_restrict_of_ae
          ((volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae (indicator_Ioc_ae_eq hK))
      refine integral_congr_ae ?_
      filter_upwards [hleft, hright] with y hy1 hy2
      exact congr (congrArg HMul.hMul hy1) hy2⟩

/-- `convVolterraTail K β T` agrees everywhere with the tail for a measurable representative of
`K`, hence is measurable on `ℝ` and in `L²((0, T])`. -/
theorem memLp_convVolterraTail {K : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (convVolterraTail K β T) 2 (volume.restrict (Set.Ioc 0 T)) := by
  rcases le_or_gt 0 T with hT | hT
  · let K₀ := hK.aestronglyMeasurable.mk K
    have hK₀_m : Measurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have heq : convVolterraTail K β T = convVolterraTail K₀ β T := by
      ext t; rw [convVolterraTail_apply, convVolterraTail_apply]
      exact tsum_congr fun n ↦ by
        rw [(halfLineConvIter_indicator_ae_eq hK.aestronglyMeasurable.ae_eq_mk (n + 1)).2
          (Nat.succ_pos n)]
    have hmeas : Measurable (convVolterraTail K β T) := by
      rw [heq]
      exact Measurable.tsum fun n ↦ measurable_const.mul
        (measurable_halfLineConvIter (hK₀_m.indicator measurableSet_Ioc) (n + 1))
    obtain ⟨C, _, hC⟩ := exists_abs_convVolterraTail_le hT β hK
    exact memLp_of_abs_le_Ioc C hmeas.aestronglyMeasurable
      fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)
  · rw [Set.Ioc_eq_empty_of_le hT.le, Measure.restrict_empty]
    exact memLp_measure_zero

/-- `convVolterraResolvent K β T` belongs to `L²((0, T])` whenever `K ∈ L²((0, T])`. -/
theorem memLp_convVolterraResolvent {K : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (convVolterraResolvent K β T) 2 (volume.restrict (Set.Ioc 0 T)) :=
  hK.add (memLp_convVolterraTail β hK)

/-- Almost-everywhere resolvent equation on `(0, T]`: for all `K ∈ L²((0, T])` and all
`β : ℝ` (including `β = 0`),
`convVolterraResolvent K β T t + β * halfLineConv K (convVolterraResolvent K β T) t = K t`
for almost every `t ∈ Set.Ioc 0 T`. -/
theorem ae_convVolterraResolvent_add_conv_eq {K : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      convVolterraResolvent K β T t + β * halfLineConv K (convVolterraResolvent K β T) t = K t := by
  by_cases hβ : β = 0
  · subst hβ; exact ae_of_all _ fun t ↦ by simp
  · let K₀ := hK.aestronglyMeasurable.mk K
    have hK₀_m : Measurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hK_ae : K =ᵐ[volume.restrict (Set.Ioc 0 T)] K₀ := hK.aestronglyMeasurable.ae_eq_mk
    have hK₀_mem : MemLp K₀ 2 (volume.restrict (Set.Ioc 0 T)) := hK.ae_eq hK_ae
    let K₀_ind := (Set.Ioc 0 T).indicator K₀
    let g := fun y ↦ β * K₀_ind y
    have hg_m : Measurable g := measurable_const.mul (hK₀_m.indicator measurableSet_Ioc)
    have hgi : ∀ S ≥ 0, IntegrableOn g (Set.Icc 0 S) := fun S _ ↦
      (((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_of_memLp hK₀_mem)).const_mul β).integrableOn
    have hdeconv := ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioc 0 T ⊆ Set.Ici 0 from fun _ h ↦ h.1.le)
      (ae_halfLineDeconv_add_conv_eq hg_m hgi)
    have hIter_scale : ∀ (m : ℕ) (x : ℝ),
        halfLineConvIter g m x = β ^ (m + 1) * halfLineConvIter K₀_ind m x := by
      intro m
      induction m with
      | zero => intro x; by_cases hx : 0 ≤ x <;> simp [g, halfLineConvIter_zero, Set.indicator, hx]
      | succ m ih =>
        intro x
        rw [halfLineConvIter_succ, halfLineConvIter_succ,
          halfLineConv_congr (fun y _ ↦ ih y) (fun _ _ ↦ rfl) x]
        change halfLineConv (fun y ↦ β ^ (m + 1) * halfLineConvIter K₀_ind m y)
          (fun y ↦ β * K₀_ind y) x = _
        rw [halfLineConv_const_mul, halfLineConv_mul_const, pow_succ]; ring
    have hdeconv_eq : ∀ t ∈ Set.Ioc 0 T,
        halfLineDeconv g t = β * convVolterraResolvent K₀ β T t := by
      intro t ht
      have hsum := summable_convVolterraTail β (Set.Ioc_subset_Icc_self ht) hK₀_mem
      have hsum_deconv : Summable fun m : ℕ ↦ (-1 : ℝ) ^ m * halfLineConvIter g m t := by
        rw [← summable_nat_add_iff 1]
        exact (hsum.mul_left β).congr fun n ↦ by rw [hIter_scale (n + 1) t]; ring
      rw [halfLineDeconv_apply, hsum_deconv.tsum_eq_zero_add, convVolterraResolvent_apply,
        convVolterraTail_apply, mul_add, ← tsum_mul_left]
      have hzero : (-1 : ℝ) ^ 0 * halfLineConvIter g 0 t = β * K₀ t := by
        rw [pow_zero, one_mul, hIter_scale 0 t, pow_one, halfLineConvIter_zero,
          Set.indicator_of_mem (ht.1.le : t ∈ Set.Ici 0)]
        simp [K₀_ind, Set.indicator_of_mem ht]
      rw [hzero]
      exact congrArg (β * K₀ t + ·) (tsum_congr fun n ↦ by rw [hIter_scale (n + 1) t]; ring)
    have hconv_eq : ∀ t ∈ Set.Ioc 0 T,
        halfLineConv (halfLineDeconv g) g t =
          β ^ 2 * halfLineConv K₀ (convVolterraResolvent K₀ β T) t := by
      intro t ht
      rw [halfLineConv_comm K₀ (convVolterraResolvent K₀ β T) t,
        halfLineConv_eq_setIntegral_Ioc, halfLineConv_eq_setIntegral_Ioc, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hnot_eq : ({t} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
      filter_upwards [hnot_eq] with y hne hy
      have hty : t - y ∈ Set.Ioc 0 T :=
        ⟨sub_pos.mpr (lt_of_le_of_ne hy.2 hne), (sub_le_self t hy.1.le).trans ht.2⟩
      rw [hdeconv_eq y (Set.Ioc_subset_Ioc_right ht.2 hy)]
      simp only [g, K₀_ind, Set.indicator_of_mem hty]; ring
    have htail_bridge : ∀ t : ℝ, convVolterraTail K₀ β T t = convVolterraTail K β T t := fun t ↦ by
      rw [convVolterraTail_apply, convVolterraTail_apply]
      exact tsum_congr fun n ↦ by
        rw [(halfLineConvIter_indicator_ae_eq hK_ae (n + 1)).2 (Nat.succ_pos n)]
    have hR₀_eq : convVolterraResolvent K₀ β T =ᵐ[volume.restrict (Set.Ioc 0 T)]
        convVolterraResolvent K β T := by
      filter_upwards [hK_ae] with t ht
      simp only [convVolterraResolvent_apply, ht, htail_bridge t]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hdeconv, hK_ae] with t ht heq hKt
    rw [hdeconv_eq t ht, hconv_eq t ht, show g t = β * K₀ t by
        simp [g, K₀_ind, Set.indicator_of_mem ht],
      halfLineConv_congr_ae_Ioc hK_ae.symm hR₀_eq t (Set.Ioc_subset_Icc_self ht),
      show convVolterraResolvent K₀ β T t = convVolterraResolvent K β T t by
        simp only [convVolterraResolvent_apply, hKt, htail_bridge t],
      ← hKt] at heq
    apply mul_left_cancel₀ hβ
    linear_combination heq

end IteratedConvResolvent

/-! ### 3. Everywhere Solvability, Uniqueness, Continuity, Stability, and Perturbation -/

section VolterraSolution

/-- Explicit resolvent solution of the $L^2$ convolution Volterra equation
$X(t) + \beta \int_0^t K(t - s)\,X(s)\,ds = f(t)$ on $[0, T]$. -/
def convVolterraSolution (K : ℝ → ℝ) (β T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - β * ∫ s in (0 : ℝ)..t, convVolterraResolvent K β T (t - s) * f s

/-- Definitional unfolding of `MeasureTheory.convVolterraSolution`. -/
theorem convVolterraSolution_def (K : ℝ → ℝ) (β T : ℝ) (f : ℝ → ℝ) :
    convVolterraSolution K β T f =
      fun t ↦ f t - β * ∫ s in (0 : ℝ)..t, convVolterraResolvent K β T (t - s) * f s := rfl

@[grind =]
theorem convVolterraSolution_apply (K : ℝ → ℝ) (β T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    convVolterraSolution K β T f t =
      f t - β * ∫ s in (0 : ℝ)..t, convVolterraResolvent K β T (t - s) * f s := rfl

@[simp]
theorem convVolterraSolution_zero (K : ℝ → ℝ) (β T : ℝ) (f : ℝ → ℝ) :
    convVolterraSolution K β T f 0 = f 0 := by
  simp [convVolterraSolution_apply]

@[simp]
theorem convVolterraSolution_zero_rate (K : ℝ → ℝ) (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    convVolterraSolution K 0 T f t = f t := by
  simp [convVolterraSolution_apply]

/-- Expression of `convVolterraSolution` in terms of `halfLineConv` for `t ≥ 0`. -/
theorem convVolterraSolution_eq_sub_halfLineConv (K : ℝ → ℝ) (β T : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    convVolterraSolution K β T f t = f t - β * halfLineConv (convVolterraResolvent K β T) f t := by
  rw [convVolterraSolution_apply, halfLineConv_eq_intervalIntegral_sub _ _ ht]

private lemma intervalIntegrable_kernel_mul {K X : ℝ → ℝ} {T u : ℝ} (hu : u ∈ Set.Icc 0 T)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hX : MemLp X 2 (volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable (fun s ↦ K (u - s) * X s) volume 0 u :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr
    ((integrableOn_mul_sub_Icc_of_memLp hu hX hK).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self)

private lemma diff_sq_le_of_eq {K f X Y : ℝ → ℝ} {T β u : ℝ} (hu : u ∈ Set.Icc 0 T)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hX : MemLp X 2 (volume.restrict (Set.Ioc 0 T)))
    (hY : MemLp Y 2 (volume.restrict (Set.Ioc 0 T)))
    (hXu : X u + β * ∫ s in (0 : ℝ)..u, K (u - s) * X s = f u)
    (hYu : Y u + β * ∫ s in (0 : ℝ)..u, K (u - s) * Y s = f u) :
    (X u - Y u) ^ 2 ≤
      (β ^ 2 * ∫ s in (0 : ℝ)..T, K s ^ 2) * ∫ s in (0 : ℝ)..u, (X s - Y s) ^ 2 := by
  have hint_sub : ∫ s in (0 : ℝ)..u, K (u - s) * (X s - Y s) =
      (∫ s in (0 : ℝ)..u, K (u - s) * X s) - ∫ s in (0 : ℝ)..u, K (u - s) * Y s := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_kernel_mul hu hK hX)
      (intervalIntegrable_kernel_mul hu hK hY)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hDu : X u - Y u = -β * halfLineConv K (X - Y) u := by
    rw [halfLineConv_eq_intervalIntegral_sub K (X - Y) hu.1]
    change X u - Y u = -β * ∫ s in (0 : ℝ)..u, K (u - s) * (X s - Y s)
    rw [hint_sub]; linarith
  calc (X u - Y u) ^ 2 = β ^ 2 * halfLineConv K (X - Y) u ^ 2 := by rw [hDu]; ring
    _ ≤ β ^ 2 * ((∫ s in (0 : ℝ)..u, K s ^ 2) * (∫ s in (0 : ℝ)..u, (X s - Y s) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sq_halfLineConv_le_of_memLp hu hK (hX.sub hY)) (sq_nonneg β)
    _ ≤ β ^ 2 * ((∫ s in (0 : ℝ)..T, K s ^ 2) * (∫ s in (0 : ℝ)..u, (X s - Y s) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (intervalIntegral_sq_mono hu hK)
          (intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ sq_nonneg _)) (sq_nonneg β)
    _ = (β ^ 2 * ∫ s in (0 : ℝ)..T, K s ^ 2) * ∫ s in (0 : ℝ)..u, (X s - Y s) ^ 2 := by ring

/-- `convVolterraSolution K β T f` belongs to `L²((0, T])` whenever `K, f ∈ L²((0, T])`. -/
theorem memLp_convVolterraSolution {K f : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (convVolterraSolution K β T f) 2 (volume.restrict (Set.Ioc 0 T)) := by
  have hconv : MemLp (fun t ↦ f t - β * halfLineConv (convVolterraResolvent K β T) f t) 2
      (volume.restrict (Set.Ioc 0 T)) :=
    hf.sub ((memLp_halfLineConv (memLp_convVolterraResolvent β hK) hf).const_mul β)
  exact hconv.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
    (convVolterraSolution_eq_sub_halfLineConv K β T f ht.1.le).symm)

/-- **Pointwise everywhere solvability**: whenever `K, f ∈ L²((0, T])`, `convVolterraSolution`
satisfies the Volterra equation at **every** point `t ∈ [0, T]`. -/
theorem eq_convVolterraSolution {K f : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    ∀ t ∈ Set.Icc 0 T,
      convVolterraSolution K β T f t +
        β * ∫ s in (0 : ℝ)..t, K (t - s) * convVolterraSolution K β T f s = f t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let R := convVolterraResolvent K β T
  let X := convVolterraSolution K β T f
  have hR_mem := memLp_convVolterraResolvent (K := K) (T := T) β hK
  have hX_eq : X =ᵐ[volume.restrict (Set.Ioc 0 T)] fun s ↦ f s - β * halfLineConv R f s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      convVolterraSolution_eq_sub_halfLineConv K β T f hs.1.le
  have hconv_XK : ∫ s in (0 : ℝ)..t, K (t - s) * X s =
      halfLineConv K f t - β * halfLineConv (halfLineConv K R) f t := by
    rw [← halfLineConv_eq_intervalIntegral_sub K X ht.1,
      halfLineConv_congr_ae_Ioc EventuallyEq.rfl hX_eq t ht,
      halfLineConv_comm K (fun s ↦ f s - β * halfLineConv R f s) t]
    have hi1 := integrableOn_mul_sub_Icc_of_memLp ht hf hK
    have hi2 := integrableOn_mul_sub_Icc_of_memLp ht
      ((memLp_halfLineConv hR_mem hf).const_mul β) hK
    change halfLineConv (f - (fun s ↦ β * halfLineConv R f s)) K t = _
    rw [halfLineConv_sub_left hi1 hi2, halfLineConv_comm f K t, halfLineConv_const_mul,
      halfLineConv_congr (fun s _ ↦ halfLineConv_comm R f s) (fun _ _ ↦ rfl) t,
      halfLineConv_assoc_of_memLp ht hf hR_mem hK,
      halfLineConv_comm f (halfLineConv R K) t,
      halfLineConv_congr (fun s _ ↦ halfLineConv_comm R K s) (fun _ _ ↦ rfl) t]
  have hres_sum : halfLineConv R f t + β * halfLineConv (halfLineConv K R) f t =
      halfLineConv K f t := by
    have hiR := integrableOn_mul_sub_Icc_of_memLp ht hR_mem hf
    have hiKR := integrableOn_mul_sub_Icc_of_memLp ht
      ((memLp_halfLineConv hK hR_mem).const_mul β) hf
    rw [← halfLineConv_const_mul, ← halfLineConv_add_left hiR hiKR]
    exact halfLineConv_congr_ae_Ioc (ae_convVolterraResolvent_add_conv_eq β hK)
      EventuallyEq.rfl t ht
  change X t + β * ∫ s in (0 : ℝ)..t, K (t - s) * X s = f t
  rw [show X t = f t - β * halfLineConv R f t from
      convVolterraSolution_eq_sub_halfLineConv K β T f ht.1, hconv_XK]
  linear_combination -β * hres_sum

/-- **Pointwise everywhere uniqueness**: any `X ∈ L²((0, T])` satisfying the convolution Volterra
equation at **every** `t ∈ [0, T]` agrees with `convVolterraSolution K β T f` at **every**
`t ∈ [0, T]`. -/
theorem eqOn_convVolterraSolution {K f X : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hX : MemLp X 2 (volume.restrict (Set.Ioc 0 T)))
    (heq : ∀ t ∈ Set.Icc 0 T, X t + β * ∫ s in (0 : ℝ)..t, K (t - s) * X s = f t) :
    Set.EqOn X (convVolterraSolution K β T f) (Set.Icc 0 T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Y := convVolterraSolution K β T f
  have hY : MemLp Y 2 (volume.restrict (Set.Ioc 0 T)) := memLp_convVolterraSolution β hK hf
  have hM2_nn : 0 ≤ ∫ s in (0 : ℝ)..T, K s ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hgron : ∀ u ∈ Set.Icc 0 T,
      (X u - Y u) ^ 2 ≤ 0 + (β ^ 2 * ∫ s in (0 : ℝ)..T, K s ^ 2) *
        ∫ s in (0 : ℝ)..u, (X s - Y s) ^ 2 := fun u hu ↦ by
    rw [zero_add]
    exact diff_sq_le_of_eq hu hK hX hY (heq u hu) (eq_convVolterraSolution β hK hf u hu)
  have hle := PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
    (intervalIntegrable_sq_of_memLp hT (hX.sub hY)) (mul_nonneg (sq_nonneg β) hM2_nn) hgron t ht
  simp only [zero_mul] at hle
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- **Almost-everywhere uniqueness**: any `X ∈ L²((0, T])` satisfying the convolution Volterra
equation almost everywhere on `[0, T]` agrees almost everywhere on `[0, T]` with
`convVolterraSolution K β T f`. -/
theorem ae_eq_convVolterraSolution {K f X : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    (hX : MemLp X 2 (volume.restrict (Set.Ioc 0 T)))
    (heq : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      X t + β * ∫ s in (0 : ℝ)..t, K (t - s) * X s = f t) :
    X =ᵐ[volume.restrict (Set.Icc 0 T)] convVolterraSolution K β T f := by
  rcases le_or_gt 0 T with hT | hT
  · let Y := convVolterraSolution K β T f
    have hY : MemLp Y 2 (volume.restrict (Set.Ioc 0 T)) := memLp_convVolterraSolution β hK hf
    have hD2_i : IntervalIntegrable (fun s ↦ (X s - Y s) ^ 2) volume 0 T :=
      intervalIntegrable_sq_of_memLp hT (hX.sub hY)
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (X s - Y s) ^ 2
    let M2 := ∫ s in (0 : ℝ)..T, K s ^ 2
    have hM2_nn : 0 ≤ M2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    have hG_cont : ContinuousOn G (Set.Icc 0 T) := by
      rw [← uIcc_of_le hT]
      exact intervalIntegral.continuousOn_primitive_interval' hD2_i left_mem_uIcc
    have hD2_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 T)), (X u - Y u) ^ 2 ≤ (β ^ 2 * M2) * G u := by
      rw [restrict_Icc_eq_Ioc] at heq
      filter_upwards [ae_restrict_mem measurableSet_Ioc, heq] with u hu hXu
      exact diff_sq_le_of_eq (Set.Ioc_subset_Icc_self hu) hK hX hY hXu
        (eq_convVolterraSolution β hK hf u (Set.Ioc_subset_Icc_self hu))
    have hG_gron : ∀ t ∈ Set.Icc 0 T, G t ≤ 0 + (β ^ 2 * M2) * ∫ s in (0 : ℝ)..t, G s := by
      intro t ht
      have hD2_t : IntervalIntegrable (fun s ↦ (X s - Y s) ^ 2) volume 0 t :=
        hD2_i.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2)
      have hBG_t : IntervalIntegrable (fun s ↦ (β ^ 2 * M2) * G s) volume 0 t :=
        ((hG_cont.mono (Set.Icc_subset_Icc_right ht.2)).const_mul _).intervalIntegrable_of_Icc ht.1
      rw [zero_add, ← intervalIntegral.integral_const_mul]
      dsimp only [G]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_ae_restrict
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hD2_t)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hBG_t)
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) hD2_ae)
    have hGT := PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall hG_cont
      (mul_nonneg (sq_nonneg β) hM2_nn) hG_gron T ⟨hT, le_rfl⟩
    simp only [zero_mul] at hGT
    have hGT_zero : ∫ s in Set.Ioc 0 T, (X s - Y s) ^ 2 = 0 := by
      rw [← intervalIntegral.integral_of_le hT]
      exact le_antisymm hGT (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    have hD2_zero := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_sq_of_memLp (hX.sub hY))).mp hGT_zero
    rw [restrict_Icc_eq_Ioc]
    filter_upwards [hD2_zero] with t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · exact (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun _ hx ↦ absurd (hx.1.trans hx.2) hT.not_ge)

/-- Additivity of `convVolterraSolution` in the forcing `f` on `[0, T]`. -/
theorem convVolterraSolution_add {K f₁ f₂ : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Set.Ioc 0 T))) :
    Set.EqOn (convVolterraSolution K β T (f₁ + f₂))
      (convVolterraSolution K β T f₁ + convVolterraSolution K β T f₂) (Set.Icc 0 T) := by
  have hX₁ := memLp_convVolterraSolution β hK hf₁
  have hX₂ := memLp_convVolterraSolution β hK hf₂
  refine (eqOn_convVolterraSolution β hK (hf₁.add hf₂) (hX₁.add hX₂) fun t ht ↦ ?_).symm
  simp only [Pi.add_apply, mul_add,
    intervalIntegral.integral_add (intervalIntegrable_kernel_mul ht hK hX₁)
      (intervalIntegrable_kernel_mul ht hK hX₂)]
  linarith [eq_convVolterraSolution β hK hf₁ t ht, eq_convVolterraSolution β hK hf₂ t ht]

/-- Continuity preservation: if `0 ≤ T`, `K ∈ L²((0, T])`, and `f` is continuous on `[0, T]`, then
`convVolterraSolution K β T f` is continuous on `[0, T]`. -/
theorem continuousOn_convVolterraSolution {K f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn (convVolterraSolution K β T f) (Set.Icc 0 T) := by
  let R := convVolterraResolvent K β T
  have hR_mem : MemLp R 2 (volume.restrict (Set.Ioc 0 T)) := memLp_convVolterraResolvent β hK
  have hR_int : Integrable R (volume.restrict (Set.Ioc 0 T)) := integrableOn_of_memLp hR_mem
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hCf_nn : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0 ⟨le_rfl, hT⟩)
  let F : ℝ → ℝ → ℝ := fun t u ↦ if u ≤ t then R u * f (t - u) else 0
  have heq : Set.EqOn (convVolterraSolution K β T f)
      (fun t ↦ f t - β * ∫ u in Set.Ioc 0 T, F t u) (Set.Icc 0 T) := by
    intro t ht
    rw [convVolterraSolution_eq_sub_halfLineConv K β T f ht.1, halfLineConv_eq_setIntegral_Ioc]
    refine congrArg (f t - β * ·) ?_
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem hu]
      by_cases hut : u ≤ t
      · rw [Set.indicator_of_mem (⟨hu.1, hut⟩ : u ∈ Set.Ioc 0 t)]
        change R u * f (t - u) = F t u
        simp only [F, hut, ↓reduceIte]
      · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 t ↦ hut h.2)]
        simp only [F, hut, ↓reduceIte]
    · have hnot : u ∉ Set.Ioc 0 t := fun h ↦ hu ⟨h.1, h.2.trans ht.2⟩
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hu]
  refine ContinuousOn.congr (hf.sub (continuousOn_const.mul fun t₀ ht₀ ↦ ?_)) heq
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ Cf * ‖R u‖) ?_ ?_
    (hR_int.norm.const_mul Cf) ?_
  · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have hmeas_sub : ContinuousOn (fun u ↦ f (t - u)) (Set.Ioc 0 t) :=
      hf.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦
        ⟨sub_nonneg.mpr hu.2, (sub_le_self t hu.1.le).trans ht.2⟩
    have hprod_meas : AEStronglyMeasurable (fun u ↦ R u * f (t - u))
        (volume.restrict (Set.Ioc 0 t)) :=
      (hR_mem.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)).mul
        (hmeas_sub.aestronglyMeasurable measurableSet_Ioc)
    have hInd_meas : AEStronglyMeasurable ((Set.Ioc 0 t).indicator (fun u ↦ R u * f (t - u)))
        (volume.restrict (Set.Ioc 0 T)) := by
      rw [← aestronglyMeasurable_indicator_iff measurableSet_Ioc] at hprod_meas ⊢
      refine hprod_meas.congr (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioc 0 T
      · by_cases hut : u ≤ t <;> simp [hu, hut, Set.indicator]
      · have hnot : u ∉ Set.Ioc 0 t := fun h ↦ hu ⟨h.1, h.2.trans ht.2⟩
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
    exact hInd_meas.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
      by_cases hut : u ≤ t <;> simp [F, hut, Set.indicator, hu.1])
  · refine eventually_nhdsWithin_of_forall fun t ht ↦ ae_restrict_of_forall_mem measurableSet_Ioc
      fun u hu ↦ ?_
    by_cases hut : u ≤ t
    · simp only [F, hut, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have htu : t - u ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hut, (sub_le_self t hu.1.le).trans ht.2⟩
      exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hCf (t - u) htu)
        (abs_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [F, hut, ↓reduceIte, norm_zero]
      exact mul_nonneg hCf_nn (norm_nonneg _)
  · have hnot_eq : ({t₀} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc 0 T)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton t₀)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot_eq] with u hu hne
    rcases lt_or_gt_of_ne hne with hut₀ | ht₀u
    · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, u ≤ t := nhdsWithin_le_nhds (Ici_mem_nhds hut₀)
      have hcont_sub : Tendsto (fun t ↦ f (t - u)) (𝓝[Set.Icc 0 T] t₀) (𝓝 (f (t₀ - u))) := by
        refine (hf (t₀ - u) ⟨sub_nonneg.mpr hut₀.le,
          (sub_le_self t₀ hu.1.le).trans ht₀.2⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).tendsto' _ _ rfl
            |>.mono_left nhdsWithin_le_nhds, ?_⟩)
        filter_upwards [hev, self_mem_nhdsWithin] with t hut ht
        exact ⟨sub_nonneg.mpr hut, (sub_le_self t hu.1.le).trans ht.2⟩
      have hF₀ : F t₀ u = R u * f (t₀ - u) := by simp only [F, hut₀.le, ↓reduceIte]
      rw [hF₀]
      exact (hcont_sub.const_mul (R u)).congr'
        (hev.mono fun t hut ↦ by simp only [F, hut, ↓reduceIte])
    · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, t < u := nhdsWithin_le_nhds (Iio_mem_nhds ht₀u)
      have hF₀ : F t₀ u = 0 := by simp only [F, not_le.mpr ht₀u, ↓reduceIte]
      rw [hF₀]
      exact tendsto_const_nhds.congr'
        (hev.mono fun t hut ↦ by simp only [F, not_le.mpr hut, ↓reduceIte])

/-- $L^2$ stability bound for `convVolterraSolution` on every `[0, t] ⊆ [0, T]`. -/
theorem intervalIntegral_sq_convVolterraSolution_le {K f : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, convVolterraSolution K β T f s ^ 2 ≤
      2 * (∫ s in (0 : ℝ)..t, f s ^ 2) *
        Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let X := convVolterraSolution K β T f
  have hX : MemLp X 2 (volume.restrict (Set.Ioc 0 T)) := memLp_convVolterraSolution β hK hf
  let M2 := ∫ s in (0 : ℝ)..T, K s ^ 2
  have hM2_nn : 0 ≤ M2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  let E : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, X s ^ 2
  have hX_sq_i := intervalIntegrable_sq_of_memLp hT hX
  have hf_sq_i := intervalIntegrable_sq_of_memLp hT hf
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hX_sq_i left_mem_uIcc
    rw [uIcc_of_le hT] at hc
    exact hc.mono (Set.Icc_subset_Icc_right ht.2)
  have hgron : ∀ u ∈ Set.Icc 0 t,
      E u ≤ 2 * (∫ s in (0 : ℝ)..t, f s ^ 2) + (2 * β ^ 2 * M2) * ∫ r in (0 : ℝ)..u, E r := by
    intro u hu
    have huT : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have hpt : ∀ r ∈ Set.Icc 0 u, X r ^ 2 ≤ 2 * f r ^ 2 + (2 * β ^ 2 * M2) * E r := fun r hr ↦ by
      have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans huT.2⟩
      have hXr : X r = f r - β * halfLineConv K X r := by
        rw [halfLineConv_eq_intervalIntegral_sub K X hr.1]
        exact eq_sub_of_add_eq (eq_convVolterraSolution β hK hf r hrT)
      have hsq2 : X r ^ 2 ≤ 2 * f r ^ 2 + 2 * β ^ 2 * halfLineConv K X r ^ 2 := by
        rw [hXr]; nlinarith [sq_nonneg (f r + β * halfLineConv K X r)]
      have hconv_le : halfLineConv K X r ^ 2 ≤ M2 * E r :=
        (sq_halfLineConv_le_of_memLp hrT hK hX).trans (mul_le_mul_of_nonneg_right
          (intervalIntegral_sq_mono hrT hK)
          (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _))
      calc X r ^ 2 ≤ 2 * f r ^ 2 + 2 * β ^ 2 * halfLineConv K X r ^ 2 := hsq2
        _ ≤ 2 * f r ^ 2 + 2 * β ^ 2 * (M2 * E r) := by gcongr
        _ = 2 * f r ^ 2 + (2 * β ^ 2 * M2) * E r := by ring
    have hsub : uIcc 0 u ⊆ uIcc 0 T := by
      rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right huT.2
    have hEi : IntervalIntegrable (fun r ↦ (2 * β ^ 2 * M2) * E r) volume 0 u :=
      ((hE_cont.mono (Set.Icc_subset_Icc_right hu.2)).const_mul _).intervalIntegrable_of_Icc hu.1
    have hint := intervalIntegral.integral_mono_on hu.1 (hX_sq_i.mono_set hsub)
      (((hf_sq_i.mono_set hsub).const_mul 2).add hEi) hpt
    rw [intervalIntegral.integral_add ((hf_sq_i.mono_set hsub).const_mul 2) hEi,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hFu : ∫ r in (0 : ℝ)..u, f r ^ 2 ≤ ∫ s in (0 : ℝ)..t, f s ^ 2 := by
      rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_set
        ((integrable_sq_of_memLp hf).mono_set (Set.Ioc_subset_Ioc_right ht.2))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hu.2))
    linarith
  exact PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall hE_cont
    (by positivity) hgron t ⟨ht.1, le_rfl⟩

/-- `eLpNorm` stability bound for `convVolterraSolution` on `(0, T]`. -/
theorem eLpNorm_convVolterraSolution_le {K f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) :
    eLpNorm (convVolterraSolution K β T f) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * T)) *
        eLpNorm f 2 (volume.restrict (Set.Ioc 0 T)) := by
  rw [eLpNorm_two_restrict_Ioc_eq hT (memLp_convVolterraSolution β hK hf),
    eLpNorm_two_restrict_Ioc_eq hT hf, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf_nn : 0 ≤ ∫ s in (0 : ℝ)..T, f s ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hsq := intervalIntegral_sq_convVolterraSolution_le β hK hf ⟨hT, le_rfl⟩
  rw [show Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * T) =
      (Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * T)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring] at hsq
  calc Real.sqrt (∫ s in (0 : ℝ)..T, convVolterraSolution K β T f s ^ 2)
      ≤ Real.sqrt (2 * (∫ s in (0 : ℝ)..T, f s ^ 2) *
          (Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * T)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg zero_le_two hf_nn), Real.sqrt_mul zero_le_two,
          Real.sqrt_sq (Real.exp_pos _).le]; ring

/-- Pointwise squared stability bound for `convVolterraSolution` at every `t ∈ [0, T]`. -/
theorem sq_convVolterraSolution_le {K f : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK : MemLp K 2 (volume.restrict (Set.Ioc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    convVolterraSolution K β T f t ^ 2 ≤
      2 * f t ^ 2 + 4 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) *
        Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * t) *
        (∫ s in (0 : ℝ)..t, f s ^ 2) := by
  let X := convVolterraSolution K β T f
  have hX := memLp_convVolterraSolution β hK hf
  have hXt : X t = f t - β * halfLineConv K X t := by
    rw [halfLineConv_eq_intervalIntegral_sub K X ht.1]
    exact eq_sub_of_add_eq (eq_convVolterraSolution β hK hf t ht)
  have hM2_nn : 0 ≤ ∫ s in (0 : ℝ)..T, K s ^ 2 :=
    intervalIntegral.integral_nonneg (ht.1.trans ht.2) fun _ _ ↦ sq_nonneg _
  have hXt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, X s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hconv_le : halfLineConv K X t ^ 2 ≤ (∫ s in (0 : ℝ)..T, K s ^ 2) *
      (2 * (∫ s in (0 : ℝ)..t, f s ^ 2) *
        Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * t)) :=
    (sq_halfLineConv_le_of_memLp ht hK hX).trans
      ((mul_le_mul_of_nonneg_right (intervalIntegral_sq_mono ht hK) hXt_nn).trans
        (mul_le_mul_of_nonneg_left (intervalIntegral_sq_convVolterraSolution_le β hK hf ht) hM2_nn))
  calc X t ^ 2 ≤ 2 * f t ^ 2 + 2 * β ^ 2 * halfLineConv K X t ^ 2 := by
        rw [hXt]; nlinarith [sq_nonneg (f t + β * halfLineConv K X t)]
    _ ≤ 2 * f t ^ 2 + 2 * β ^ 2 * ((∫ s in (0 : ℝ)..T, K s ^ 2) *
          (2 * (∫ s in (0 : ℝ)..t, f s ^ 2) *
            Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K s ^ 2) * t))) := by gcongr
    _ = _ := by ring

private lemma diff_eqOn_convVolterraSolution {K₁ K₂ f₁ f₂ : ℝ → ℝ} {T : ℝ} (β : ℝ)
    (hK₁ : MemLp K₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hK₂ : MemLp K₂ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Set.Ioc 0 T))) :
    let g := fun t ↦ (f₁ t - f₂ t) -
      β * halfLineConv (K₁ - K₂) (convVolterraSolution K₂ β T f₂) t
    MemLp g 2 (volume.restrict (Set.Ioc 0 T)) ∧
      Set.EqOn (convVolterraSolution K₁ β T f₁ - convVolterraSolution K₂ β T f₂)
        (convVolterraSolution K₁ β T g) (Set.Icc 0 T) := by
  let X₁ := convVolterraSolution K₁ β T f₁
  let X₂ := convVolterraSolution K₂ β T f₂
  let g := fun t ↦ (f₁ t - f₂ t) - β * halfLineConv (K₁ - K₂) X₂ t
  have hX₁ := memLp_convVolterraSolution β hK₁ hf₁
  have hX₂ := memLp_convVolterraSolution β hK₂ hf₂
  have hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T)) :=
    (hf₁.sub hf₂).sub ((memLp_halfLineConv (hK₁.sub hK₂) hX₂).const_mul β)
  refine ⟨hg, eqOn_convVolterraSolution β hK₁ hg (hX₁.sub hX₂) fun t ht ↦ ?_⟩
  have h1 := eq_convVolterraSolution β hK₁ hf₁ t ht
  have h2 := eq_convVolterraSolution β hK₂ hf₂ t ht
  have hi1 := intervalIntegrable_kernel_mul ht hK₁ hX₁
  have hi2 := intervalIntegrable_kernel_mul ht hK₂ hX₂
  have hi12 := intervalIntegrable_kernel_mul ht hK₁ hX₂
  have hsub1 : ∫ s in (0 : ℝ)..t, K₁ (t - s) * (X₁ s - X₂ s) =
      (∫ s in (0 : ℝ)..t, K₁ (t - s) * X₁ s) - ∫ s in (0 : ℝ)..t, K₁ (t - s) * X₂ s := by
    rw [← intervalIntegral.integral_sub hi1 hi12]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hsub2 : halfLineConv (K₁ - K₂) X₂ t =
      (∫ s in (0 : ℝ)..t, K₁ (t - s) * X₂ s) - ∫ s in (0 : ℝ)..t, K₂ (t - s) * X₂ s := by
    rw [halfLineConv_eq_intervalIntegral_sub (K₁ - K₂) X₂ ht.1,
      ← intervalIntegral.integral_sub hi12 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.sub_apply]; ring
  dsimp only [Pi.sub_apply, g]
  rw [hsub1, hsub2]
  linarith

/-- Joint `eLpNorm` kernel-and-forcing perturbation bound for `convVolterraSolution` on
`(0, T]`. -/
theorem eLpNorm_convVolterraSolution_sub_le {K₁ K₂ f₁ f₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (β : ℝ)
    (hK₁ : MemLp K₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hK₂ : MemLp K₂ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Set.Ioc 0 T))) :
    eLpNorm (convVolterraSolution K₁ β T f₁ - convVolterraSolution K₂ β T f₂) 2
        (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₁ s ^ 2) * T)) *
        (eLpNorm (f₁ - f₂) 2 (volume.restrict (Set.Ioc 0 T)) +
          ENNReal.ofReal (|β| * Real.sqrt (2 * T) *
            Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T)) *
            eLpNorm (K₁ - K₂) 2 (volume.restrict (Set.Ioc 0 T)) *
            eLpNorm f₂ 2 (volume.restrict (Set.Ioc 0 T))) := by
  let X₂ := convVolterraSolution K₂ β T f₂
  let g := fun t ↦ (f₁ t - f₂ t) - β * halfLineConv (K₁ - K₂) X₂ t
  obtain ⟨hg, hdiff⟩ := diff_eqOn_convVolterraSolution β hK₁ hK₂ hf₁ hf₂
  have hcongr : eLpNorm (convVolterraSolution K₁ β T f₁ - convVolterraSolution K₂ β T f₂) 2
      (volume.restrict (Set.Ioc 0 T)) =
      eLpNorm (convVolterraSolution K₁ β T g) 2 (volume.restrict (Set.Ioc 0 T)) :=
    eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      hdiff (Set.Ioc_subset_Icc_self ht))
  rw [hcongr]
  refine (eLpNorm_convVolterraSolution_le hT β hK₁ hg).trans ?_
  gcongr
  have hsub : eLpNorm g 2 (volume.restrict (Set.Ioc 0 T)) ≤
      eLpNorm (f₁ - f₂) 2 (volume.restrict (Set.Ioc 0 T)) +
        eLpNorm (fun t ↦ β * halfLineConv (K₁ - K₂) X₂ t) 2 (volume.restrict (Set.Ioc 0 T)) :=
    eLpNorm_sub_le (by norm_num)
  refine hsub.trans ?_
  gcongr
  have hsmul : eLpNorm (fun t ↦ β * halfLineConv (K₁ - K₂) X₂ t) 2
      (volume.restrict (Set.Ioc 0 T)) =
      ENNReal.ofReal |β| * eLpNorm (halfLineConv (K₁ - K₂) X₂) 2
        (volume.restrict (Set.Ioc 0 T)) := by
    rw [show (fun t ↦ β * halfLineConv (K₁ - K₂) X₂ t) =
        β • halfLineConv (K₁ - K₂) X₂ from rfl, eLpNorm_const_smul]
    simp [Real.eNorm_eq_ofReal_abs]
  rw [hsmul]
  have h1 := eLpNorm_halfLineConv_le hT (hK₁.sub hK₂) (memLp_convVolterraSolution β hK₂ hf₂)
  have h2 := eLpNorm_convVolterraSolution_le hT β hK₂ hf₂
  have h12 : eLpNorm (halfLineConv (K₁ - K₂) X₂) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (Real.sqrt T) * eLpNorm (K₁ - K₂) 2 (volume.restrict (Set.Ioc 0 T)) *
        (ENNReal.ofReal (Real.sqrt 2 *
          Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T)) *
          eLpNorm f₂ 2 (volume.restrict (Set.Ioc 0 T))) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc ENNReal.ofReal |β| * eLpNorm (halfLineConv (K₁ - K₂) X₂) 2 (volume.restrict (Set.Ioc 0 T))
      ≤ ENNReal.ofReal |β| * (ENNReal.ofReal (Real.sqrt T) *
          eLpNorm (K₁ - K₂) 2 (volume.restrict (Set.Ioc 0 T)) *
          (ENNReal.ofReal (Real.sqrt 2 *
            Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T)) *
            eLpNorm f₂ 2 (volume.restrict (Set.Ioc 0 T)))) := by gcongr
    _ = ENNReal.ofReal (|β| * Real.sqrt (2 * T) *
          Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T)) *
          eLpNorm (K₁ - K₂) 2 (volume.restrict (Set.Ioc 0 T)) *
          eLpNorm f₂ 2 (volume.restrict (Set.Ioc 0 T)) := by
        have hsqrt_eq : |β| * Real.sqrt T *
            (Real.sqrt 2 * Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T)) =
            |β| * Real.sqrt (2 * T) * Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T) := by
          rw [Real.sqrt_mul zero_le_two]; ring
        rw [← hsqrt_eq, ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
          ENNReal.ofReal_mul (abs_nonneg _)]
        ring

/-- Joint $L^2$ kernel-and-forcing perturbation estimate for `convVolterraSolution` on `[0, T]`. -/
theorem intervalIntegral_sq_convVolterraSolution_sub_le {K₁ K₂ f₁ f₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (β : ℝ)
    (hK₁ : MemLp K₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hK₂ : MemLp K₂ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ioc 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Set.Ioc 0 T))) :
    ∫ t in (0 : ℝ)..T, (convVolterraSolution K₁ β T f₁ t - convVolterraSolution K₂ β T f₂ t) ^ 2 ≤
      4 * Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K₁ s ^ 2) * T) *
        ((∫ t in (0 : ℝ)..T, (f₁ t - f₂ t) ^ 2) +
          2 * β ^ 2 * T * Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T) *
            (∫ s in (0 : ℝ)..T, (K₁ s - K₂ s) ^ 2) * (∫ s in (0 : ℝ)..T, f₂ s ^ 2)) := by
  have he := eLpNorm_convVolterraSolution_sub_le hT β hK₁ hK₂ hf₁ hf₂
  rw [eLpNorm_two_restrict_Ioc_eq hT
      ((memLp_convVolterraSolution β hK₁ hf₁).sub (memLp_convVolterraSolution β hK₂ hf₂)),
    eLpNorm_two_restrict_Ioc_eq hT (hf₁.sub hf₂), eLpNorm_two_restrict_Ioc_eq hT (hK₁.sub hK₂),
    eLpNorm_two_restrict_Ioc_eq hT hf₂] at he
  simp only [Pi.sub_apply] at he
  set C₁ := Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₁ s ^ 2) * T)
  set C₂ := Real.exp (β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T)
  set A := Real.sqrt (∫ s in (0 : ℝ)..T, (f₁ s - f₂ s) ^ 2)
  set B₁ := |β| * Real.sqrt (2 * T) * C₂
  set B₂ := Real.sqrt (∫ s in (0 : ℝ)..T, (K₁ s - K₂ s) ^ 2)
  set B₃ := Real.sqrt (∫ s in (0 : ℝ)..T, f₂ s ^ 2)
  have hAB : Real.sqrt (∫ s in (0 : ℝ)..T,
      (convVolterraSolution K₁ β T f₁ s - convVolterraSolution K₂ β T f₂ s) ^ 2) ≤
      Real.sqrt 2 * C₁ * (A + B₁ * B₂ * B₃) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at he
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAB 2
  rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)] at hsq
  have hAB_sq : (A + B₁ * B₂ * B₃) ^ 2 ≤ 2 * A ^ 2 + 2 * (B₁ * B₂ * B₃) ^ 2 := by
    nlinarith [sq_nonneg (A - B₁ * B₂ * B₃)]
  have hB_sq : (B₁ * B₂ * B₃) ^ 2 = 2 * β ^ 2 * T * C₂ ^ 2 *
      (∫ s in (0 : ℝ)..T, (K₁ s - K₂ s) ^ 2) * (∫ s in (0 : ℝ)..T, f₂ s ^ 2) := by
    dsimp only [B₁, B₂, B₃]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)]; ring
  calc ∫ t in (0 : ℝ)..T,
        (convVolterraSolution K₁ β T f₁ t - convVolterraSolution K₂ β T f₂ t) ^ 2
      ≤ 2 * C₁ ^ 2 * (A + B₁ * B₂ * B₃) ^ 2 :=
        hsq.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two])
    _ ≤ 2 * C₁ ^ 2 * (2 * A ^ 2 + 2 * (B₁ * B₂ * B₃) ^ 2) := by gcongr
    _ = _ := by
        rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _), hB_sq,
          show C₁ ^ 2 = Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K₁ s ^ 2) * T) by
            dsimp only [C₁]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
          show C₂ ^ 2 = Real.exp (2 * β ^ 2 * (∫ s in (0 : ℝ)..T, K₂ s ^ 2) * T) by
            dsimp only [C₂]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
        ring

end VolterraSolution

/-! ### 4. Concrete Nontrivial Witness -/

section Witness

/-- Concrete nontrivial witness: for the constant kernel `K ≡ 1` and constant forcing `f ≡ 1`
on `[0, T]`, the unique solution for arbitrary `β : ℝ` is `t ↦ Real.exp (-β * t)`. -/
theorem convVolterraSolution_const_one {T : ℝ} (β : ℝ) :
    ∀ t ∈ Set.Icc 0 T,
      convVolterraSolution (fun _ ↦ 1) β T (fun _ ↦ 1) t = Real.exp (-β * t) := by
  have hK : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Ioc 0 T)) :=
    memLp_of_continuousOn_Icc continuousOn_const
  have hX : MemLp (fun t : ℝ ↦ Real.exp (-β * t)) 2 (volume.restrict (Set.Ioc 0 T)) :=
    memLp_of_continuousOn_Icc (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-β * t)).continuousOn
  have heq : ∀ t ∈ Set.Icc 0 T,
      Real.exp (-β * t) + β * ∫ s in (0 : ℝ)..t, 1 * Real.exp (-β * s) = 1 := by
    intro t _
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ -Real.exp (-β * r)) (β * Real.exp (-β * s)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -β * r) (-β) s := by
        simpa using (hasDerivAt_id s).const_mul (-β)
      convert hlin.exp.neg using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ β * Real.exp (-β * s)).intervalIntegrable 0 t)
    simp_rw [one_mul]
    rw [← intervalIntegral.integral_const_mul, hftc]
    simp only [mul_zero, Real.exp_zero]; ring
  intro t ht
  exact (eqOn_convVolterraSolution β hK hK hX heq ht).symm

/-- Non-constancy and non-vanishing witness: for `0 < T` and `β ≠ 0`,
`convVolterraSolution (fun _ ↦ 1) β T (fun _ ↦ 1)` takes distinct values at `0` and `T`, while `0`
fails to solve the constant-forcing Volterra equation. -/
theorem exists_nonconstant_convVolterraSolution_const_one {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) :
    convVolterraSolution (fun _ ↦ 1) β T (fun _ ↦ 1) 0 ≠
      convVolterraSolution (fun _ ↦ 1) β T (fun _ ↦ 1) T ∧
      ¬ (∀ t ∈ Set.Icc 0 T, (0 : ℝ) + β * ∫ _ in (0 : ℝ)..t, 1 * (0 : ℝ) = 1) := by
  refine ⟨?_, fun h ↦ by simpa using h 0 ⟨le_rfl, hT.le⟩⟩
  rw [convVolterraSolution_const_one β 0 ⟨le_rfl, hT.le⟩,
    convVolterraSolution_const_one β T ⟨hT.le, le_rfl⟩, mul_zero, Real.exp_zero]
  intro heq
  rw [eq_comm, Real.exp_eq_one_iff] at heq
  rcases mul_eq_zero.mp heq with h | h
  · exact hβ (neg_eq_zero.mp h)
  · exact hT.ne' h

end Witness

end MeasureTheory
