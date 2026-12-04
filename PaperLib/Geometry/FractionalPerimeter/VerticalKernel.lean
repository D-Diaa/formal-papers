module

public import PaperLib.Geometry.FractionalPerimeter.GraphMeanCurvature
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Vertical-Slice Fractional Kernel Primitives and Bump Functions

This module establishes exact vertical-slice integrals of the two-dimensional Riesz interaction
kernel `(r ^ 2 + (y - y') ^ 2) ^ (-(2 + s) / 2)` over half-lines `[z, ∞)` and `(-∞, z)` in
terms of `MeasureTheory.fractionalGraphSlope`, radial folding over `ℝ`, compactly supported `C^1`
quadratic bump functions `MeasureTheory.smoothBumpFn` with Lipschitz derivative bounds, and the
bump-weighted four-term slope cancellation bound `MeasureTheory.slope_bump_fold_bound`.

## Main declarations

* `MeasureTheory.improperSlopeConst`: improper normalization constant
  `∫ t in Ioi 0, (1 + t ^ 2) ^ (-(2 + s) / 2)`.
* `MeasureTheory.lintegral_Ici_rpow_sq` and `MeasureTheory.lintegral_Iio_rpow_sq`: vertical-slice
  `lintegral` evaluations over `[z, ∞)` and `(-∞, z)`.
* `MeasureTheory.lintegral_real_fold`: folding `∫⁻ x', g x'` into
  `∫⁻ h in Ioi 0, (g (x + h) + g (x - h))`.
* `MeasureTheory.smoothBumpFn` and `MeasureTheory.lipschitzWith_smoothBumpFn`: compactly supported
  quadratic bump function `(1 - ((x - x₀) / δ₀) ^ 2) ^ 2` on `(x₀ - δ₀, x₀ + δ₀)` and its
  Lipschitz bound `4 / δ₀`.
* `MeasureTheory.slope_bump_fold_bound`: bump-weighted four-term fractional slope folding estimate.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Vertical-slice kernel primitives -/

section VerticalKernelPrimitives

/-- Improper normalization constant `∫ t in Ioi 0, (1 + t ^ 2) ^ (-(2 + s) / 2)` for the
two-dimensional fractional slope primitive (`s > 0`). -/
def improperSlopeConst (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 + t ^ 2) ^ (-(2 + s) / 2)

theorem improperSlopeConst_def (s : ℝ) :
    improperSlopeConst s = ∫ t in Ioi (0 : ℝ), (1 + t ^ 2) ^ (-(2 + s) / 2) := by
  rfl

private lemma continuous_slopeKernel (s : ℝ) :
    Continuous fun t : ℝ ↦ (1 + t ^ 2) ^ (-(2 + s) / 2) :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

private lemma slopeKernel_pos (s t : ℝ) : 0 < (1 + t ^ 2) ^ (-(2 + s) / 2) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma integrableOn_slopeKernel_Ioi {s : ℝ} (hs0 : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(2 + s) / 2)) (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ((continuous_slopeKernel s).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) ?_
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 + s) < -1) zero_lt_one).mono'
    (continuous_slopeKernel s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs, abs_of_pos (slopeKernel_pos s t)]
  calc
    (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ (t ^ 2) ^ (-(2 + s) / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by linarith)
    _ = t ^ (-(2 + s)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring

/-- Tail integral `∫ t in Ioi p, (1 + t ^ 2) ^ (-(2 + s) / 2)` expressed as
`improperSlopeConst s - fractionalGraphSlope s p`. -/
theorem integral_Ioi_slopeKernel_from {s : ℝ} (hs0 : 0 < s) (p : ℝ) :
    (∫ t in Ioi p, (1 + t ^ 2) ^ (-(2 + s) / 2)) =
      improperSlopeConst s - fractionalGraphSlope s p := by
  let f : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(2 + s) / 2)
  rcases le_or_gt 0 p with hp | hp
  · have hsplit : Ioi (0 : ℝ) = Ioc 0 p ∪ Ioi p := (Ioc_union_Ioi_eq_Ioi hp).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) p) (Ioi p) := Ioc_disjoint_Ioi_same
    have h1 : improperSlopeConst s =
        (∫ t in Ioc 0 p, f t) + (∫ t in Ioi p, f t) := by
      unfold improperSlopeConst
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        ((integrableOn_slopeKernel_Ioi hs0).mono_set Ioc_subset_Ioi_self)
        ((integrableOn_slopeKernel_Ioi hs0).mono_set (Ioi_subset_Ioi hp))]
    have h2 : fractionalGraphSlope s p = ∫ t in Ioc 0 p, f t := by
      rw [fractionalGraphSlope_def]
      exact intervalIntegral.integral_of_le hp
    linarith
  · have hsplit : Ioi p = Ioc p 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hp.le).symm
    have hdisj : Disjoint (Ioc p (0 : ℝ)) (Ioi 0) := Ioc_disjoint_Ioi_same
    have hint_p : IntegrableOn f (Ioi p) := by
      rw [hsplit]
      exact IntegrableOn.union
        ((continuous_slopeKernel s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_slopeKernel_Ioi hs0)
    have h1 : (∫ t in Ioi p, f t) = (∫ t in Ioc p 0, f t) + improperSlopeConst s := by
      unfold improperSlopeConst
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint_p.mono_set Ioc_subset_Ioi_self) (integrableOn_slopeKernel_Ioi hs0)]
    have h2 : fractionalGraphSlope s p = -(∫ t in Ioc p 0, f t) := by
      rw [fractionalGraphSlope_def, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hp.le]
    linarith

private lemma ici_ae_eq_ioi (z : ℝ) : Ici z =ᵐ[volume] Ioi z := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun a ha ↦ ?_) (measure_singleton z), by simp⟩
  simp only [Set.mem_sdiff, mem_Ici, mem_Ioi, not_lt] at ha
  exact mem_singleton_iff.2 (le_antisymm ha.2 ha.1)

private lemma volume_map_affine {y r : ℝ} (hr : 0 < r) :
    (volume : Measure ℝ).map (fun t : ℝ ↦ y + r * t) = ENNReal.ofReal r⁻¹ • volume := by
  have hm : Measurable (fun t : ℝ ↦ y + r * t) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hIoc : ∀ a b : ℝ,
      ((volume : Measure ℝ).map (fun t : ℝ ↦ y + r * t)) (Ioc a b) =
        (ENNReal.ofReal r⁻¹ • volume) (Ioc a b) := by
    intro a b
    rw [Measure.map_apply hm measurableSet_Ioc, smul_apply, smul_eq_mul, Real.volume_Ioc]
    have hpre : (fun t : ℝ ↦ y + r * t) ⁻¹' Ioc a b = Ioc ((a - y) / r) ((b - y) / r) := by
      ext t
      simp only [mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ hr).2 (by linarith [mul_comm r t]),
          (le_div_iff₀ hr).2 (by linarith [mul_comm r t])⟩
      · rintro ⟨h1, h2⟩
        have h1' := (div_lt_iff₀ hr).1 h1
        have h2' := (le_div_iff₀ hr).1 h2
        exact ⟨by linarith [mul_comm r t], by linarith [mul_comm r t]⟩
    rw [hpre, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le)]
    congr 1; field_simp; ring
  have : IsLocallyFiniteMeasure ((volume : Measure ℝ).map (fun t : ℝ ↦ y + r * t)) := by
    refine ⟨fun x ↦ ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [hIoc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
  exact Measure.ext_of_Ioc _ _ fun a b _ ↦ hIoc a b

/-- Upper half-line vertical slice `∫⁻ y' in Ici z, (√(r ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)`. -/
theorem lintegral_Ici_rpow_sq {s r y z : ℝ} (hs0 : 0 < s) (hr : 0 < r) :
    (∫⁻ y' in Ici z, (ENNReal.ofReal √(r ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) =
      ENNReal.ofReal (r ^ (-(1 + s)) *
        (improperSlopeConst s + fractionalGraphSlope s ((y - z) / r))) := by
  let p : ℝ := (z - y) / r
  let g : ℝ → ℝ := fun y' ↦ (r ^ 2 + (y - y') ^ 2) ^ (-(2 + s) / 2)
  have hg_meas : Measurable g :=
    ((measurable_const.add ((measurable_const.sub measurable_id).pow_const 2)).pow_const _)
  have hofReal : ∀ y' : ℝ,
      (ENNReal.ofReal √(r ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s) = ENNReal.ofReal (g y') := by
    intro y'
    have hpos : 0 < r ^ 2 + (y - y') ^ 2 := by positivity
    rw [← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hpos),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (Real.sqrt_pos.2 hpos)),
      Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    dsimp only [g]; congr 2; exact (by ring : -((1 / 2 : ℝ) * (2 + s)) = -(2 + s) / 2)
  simp_rw [hofReal]
  rw [Measure.restrict_congr_set (ici_ae_eq_ioi z)]
  have hpre : (fun t : ℝ ↦ y + r * t) ⁻¹' Ioi z = Ioi p := by
    ext t
    simp only [mem_preimage, mem_Ioi, p]
    constructor
    · intro h; exact (div_lt_iff₀ hr).2 (by linarith [mul_comm r t])
    · intro h; have := (div_lt_iff₀ hr).1 h; linarith [mul_comm r t]
  have hm_aff : Measurable (fun t : ℝ ↦ y + r * t) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hvol_eq : (volume : Measure ℝ) =
      ENNReal.ofReal r • ((volume : Measure ℝ).map (fun t : ℝ ↦ y + r * t)) := by
    rw [volume_map_affine hr, smul_smul, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
      ENNReal.ofReal_one, one_smul]
  have hlint_sub : (∫⁻ y' in Ioi z, ENNReal.ofReal (g y')) =
      ENNReal.ofReal r * ∫⁻ t in Ioi p, ENNReal.ofReal (g (y + r * t)) := by
    have hcomp_eq : (fun y' : ℝ ↦ ENNReal.ofReal (g y')) = ENNReal.ofReal ∘ g := rfl
    rw [← lintegral_indicator measurableSet_Ioi, hcomp_eq]
    conv_lhs => rw [hvol_eq]
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_map ((ENNReal.measurable_ofReal.comp hg_meas).indicator measurableSet_Ioi) hm_aff,
      ← lintegral_indicator measurableSet_Ioi]
    congr 1; refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioi p
    · have ht' : y + r * t ∈ Ioi z := by
        change t ∈ (fun t' : ℝ ↦ y + r * t') ⁻¹' Ioi z; rwa [hpre]
      rw [indicator_of_mem ht', indicator_of_mem ht]; rfl
    · have ht' : y + r * t ∉ Ioi z := by
        change t ∉ (fun t' : ℝ ↦ y + r * t') ⁻¹' Ioi z; rwa [hpre]
      rw [indicator_of_notMem ht', indicator_of_notMem ht]
  have hg_scale (t : ℝ) : g (y + r * t) = r ^ (-(2 + s)) * (1 + t ^ 2) ^ (-(2 + s) / 2) := by
    dsimp only [g]
    have hsq : r ^ 2 + (y - (y + r * t)) ^ 2 = r ^ 2 * (1 + t ^ 2) := by ring
    rw [hsq, Real.mul_rpow (sq_nonneg r) (by positivity), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]
    congr 2; push_cast; ring
  have hint_p : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(2 + s) / 2)) (Ioi p) := by
    rcases le_or_gt 0 p with hp | hp
    · exact (integrableOn_slopeKernel_Ioi hs0).mono_set (Ioi_subset_Ioi hp)
    · rw [← Ioc_union_Ioi_eq_Ioi hp.le]
      exact IntegrableOn.union
        ((continuous_slopeKernel s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_slopeKernel_Ioi hs0)
  rw [hlint_sub]
  simp_rw [hg_scale, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  have hcomp_k : (fun t : ℝ ↦ ENNReal.ofReal (r ^ (-(2 + s))) *
      ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 + s) / 2))) =
      fun t : ℝ ↦ ENNReal.ofReal (r ^ (-(2 + s))) *
        (ENNReal.ofReal ∘ fun t' : ℝ ↦ (1 + t' ^ 2) ^ (-(2 + s) / 2)) t := rfl
  rw [hcomp_k,
    lintegral_const_mul (ENNReal.ofReal (r ^ (-(2 + s))))
      (ENNReal.measurable_ofReal.comp (continuous_slopeKernel s).measurable)]
  simp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_p
      (ae_of_all _ fun t ↦ (slopeKernel_pos s t).le),
    ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.rpow_nonneg hr.le _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    integral_Ioi_slopeKernel_from hs0 p]
  congr 1
  have hr_pow : r * r ^ (-(2 + s)) = r ^ (-(1 + s)) := by
    conv_lhs => lhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1; ring
  have hneg_p : fractionalGraphSlope s p = -fractionalGraphSlope s ((y - z) / r) := by
    have hp_eq : p = -((y - z) / r) := by dsimp only [p]; ring
    rw [hp_eq, fractionalGraphSlope_neg]
  rw [hr_pow, hneg_p, sub_neg_eq_add]

/-- Lower half-line vertical slice `∫⁻ y' in Iio z, (√(r ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)`. -/
theorem lintegral_Iio_rpow_sq {s r y z : ℝ} (hs0 : 0 < s) (hr : 0 < r) :
    (∫⁻ y' in Iio z, (ENNReal.ofReal √(r ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) =
      ENNReal.ofReal (r ^ (-(1 + s)) *
        (improperSlopeConst s - fractionalGraphSlope s ((y - z) / r))) := by
  have hpres := measurePreserving_neg (volume : Measure ℝ)
  have hemb := (Homeomorph.neg ℝ).measurableEmbedding
  have hpre : Neg.neg ⁻¹' Iio z = Ioi (-z) := by
    ext t; simp only [mem_preimage, mem_Iio, mem_Ioi]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [← hpres.setLIntegral_comp_preimage_emb hemb
      (fun y' : ℝ ↦ (ENNReal.ofReal √(r ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) (Iio z), hpre]
  have hsq (t : ℝ) : r ^ 2 + (y - -t) ^ 2 = r ^ 2 + (-y - t) ^ 2 := by ring
  simp_rw [hsq]
  rw [← Measure.restrict_congr_set (ici_ae_eq_ioi (-z)), lintegral_Ici_rpow_sq hs0 hr]
  have hdiv : (-y - -z) / r = -((y - z) / r) := by ring
  rw [hdiv, fractionalGraphSlope_neg, ← sub_eq_add_neg]

/-- Fold a Lebesgue `lintegral` over `ℝ` around `x` into a one-sided integral over `(0, ∞)`. -/
theorem lintegral_real_fold {g : ℝ → ℝ≥0∞} (hg : Measurable g) (x : ℝ) :
    (∫⁻ x' : ℝ, g x') = ∫⁻ h in Ioi (0 : ℝ), (g (x + h) + g (x - h)) := by
  have hsplit : (univ : Set ℝ) =ᵐ[volume] Ioi x ∪ Iio x := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun a ha ↦ ?_) (measure_singleton x), by simp⟩
    simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Ioi, mem_Iio, not_or, not_lt, true_and] at ha
    exact mem_singleton_iff.2 (le_antisymm ha.1 ha.2)
  have hdisj : Disjoint (Ioi x) (Iio x) := Set.disjoint_left.2 fun _ h1 h2 ↦
    not_lt.2 h2.le h1
  rw [← setLIntegral_univ, setLIntegral_congr hsplit,
    lintegral_union measurableSet_Iio hdisj]
  have hp1 : (∫⁻ x' in Ioi x, g x') = ∫⁻ h in Ioi (0 : ℝ), g (x + h) := by
    have hpres := measurePreserving_add_left (volume : Measure ℝ) x
    have hemb := (Homeomorph.addLeft x).measurableEmbedding
    have hpre : (x + ·) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext h; simp
    rw [← hpres.setLIntegral_comp_preimage_emb hemb g (Ioi x), hpre]
  have hp2 : (∫⁻ x' in Iio x, g x') = ∫⁻ h in Ioi (0 : ℝ), g (x - h) := by
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv.trans
      (Homeomorph.addLeft x).toMeasurableEquiv
    have hpres : MeasurePreserving e volume volume :=
      (measurePreserving_neg (volume : Measure ℝ)).trans
        (measurePreserving_add_left (volume : Measure ℝ) x)
    have hemb : MeasurableEmbedding e :=
      (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg ℝ).measurableEmbedding
    have he_apply (h : ℝ) : e h = x - h := sub_eq_add_neg x h
    have hpre : e ⁻¹' Iio x = Ioi (0 : ℝ) := by
      ext h; simp only [mem_preimage, he_apply, mem_Iio, mem_Ioi]
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    rw [← hpres.setLIntegral_comp_preimage_emb hemb g (Iio x), hpre]
    simp only [he_apply]
  rw [hp1, hp2]
  exact (lintegral_add_left (hg.comp (measurable_const.add measurable_id)) _).symm

end VerticalKernelPrimitives

/-! ### Compactly supported quadratic bump function -/

section SmoothBump

/-- Compactly supported quadratic bump `(1 - ((x - x₀) / δ₀) ^ 2) ^ 2` on `(x₀ - δ₀, x₀ + δ₀)`. -/
def smoothBumpFn (x₀ δ₀ x : ℝ) : ℝ :=
  if |x - x₀| < δ₀ then (1 - ((x - x₀) / δ₀) ^ 2) ^ 2 else 0

private def smoothBumpDeriv (x₀ δ₀ x : ℝ) : ℝ :=
  if |x - x₀| < δ₀ then (-4 * (x - x₀) / δ₀ ^ 2) * (1 - ((x - x₀) / δ₀) ^ 2) else 0

/-- `smoothBumpFn x₀ δ₀` is everywhere nonnegative. -/
theorem smoothBumpFn_nonneg (x₀ δ₀ x : ℝ) : 0 ≤ smoothBumpFn x₀ δ₀ x := by
  unfold smoothBumpFn; split_ifs <;> positivity

/-- `smoothBumpFn x₀ δ₀` is strictly positive on `(x₀ - δ₀, x₀ + δ₀)`. -/
theorem smoothBumpFn_pos_of_mem_Ioo {x₀ δ₀ x : ℝ} (hx : x ∈ Ioo (x₀ - δ₀) (x₀ + δ₀)) :
    0 < smoothBumpFn x₀ δ₀ x := by
  have hδ₀ : 0 < δ₀ := by linarith [hx.1, hx.2]
  have habs : |x - x₀| < δ₀ := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [smoothBumpFn, habs, ↓reduceIte]
  have h1 : |x - x₀| / δ₀ < 1 := (div_lt_one hδ₀).2 habs
  have h0 : 0 ≤ |x - x₀| / δ₀ := div_nonneg (abs_nonneg _) hδ₀.le
  have hbase : 0 < 1 - ((x - x₀) / δ₀) ^ 2 := by
    rw [← sq_abs ((x - x₀) / δ₀), abs_div, abs_of_pos hδ₀]; nlinarith
  exact sq_pos_of_pos hbase

/-- `smoothBumpFn x₀ δ₀` is bounded above by `1`. -/
theorem smoothBumpFn_le_one (x₀ δ₀ x : ℝ) : smoothBumpFn x₀ δ₀ x ≤ 1 := by
  unfold smoothBumpFn
  split_ifs with hlt
  · have hδ : 0 < δ₀ := lt_of_le_of_lt (abs_nonneg _) hlt
    have h0 : 0 ≤ |x - x₀| / δ₀ := div_nonneg (abs_nonneg _) hδ.le
    have h1 : |x - x₀| / δ₀ < 1 := (div_lt_one hδ).2 hlt
    have hbase : 0 ≤ 1 - ((x - x₀) / δ₀) ^ 2 := by
      rw [← sq_abs ((x - x₀) / δ₀), abs_div, abs_of_pos hδ]; nlinarith
    rw [← sq_abs ((x - x₀) / δ₀), abs_div, abs_of_pos hδ] at hbase ⊢
    nlinarith
  · exact zero_le_one

/-- `smoothBumpFn x₀ δ₀ x₀ = 1` for `δ₀ > 0`. -/
theorem smoothBumpFn_self (x₀ : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : smoothBumpFn x₀ δ₀ x₀ = 1 := by
  simp [smoothBumpFn, hδ₀]

/-- `smoothBumpFn x₀ δ₀` vanishes outside `(x₀ - δ₀, x₀ + δ₀)`. -/
theorem smoothBumpFn_eq_zero_of_notMem_Ioo {x₀ δ₀ x : ℝ} (hx : x ∉ Ioo (x₀ - δ₀) (x₀ + δ₀)) :
    smoothBumpFn x₀ δ₀ x = 0 := by
  unfold smoothBumpFn
  refine ite_eq_right fun hlt ↦ False.elim (hx ?_)
  have := abs_lt.mp hlt
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_smoothBumpFn (x₀ : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (x : ℝ) :
    HasDerivAt (smoothBumpFn x₀ δ₀) (smoothBumpDeriv x₀ δ₀ x) x := by
  rcases lt_trichotomy |x - x₀| δ₀ with hlt | heq | hgt
  · have hmem : Ioo (x₀ - δ₀) (x₀ + δ₀) ∈ 𝓝 x := by
      have := abs_lt.mp hlt
      exact Ioo_mem_nhds (by linarith) (by linarith)
    have hcongr : smoothBumpFn x₀ δ₀ =ᶠ[𝓝 x] fun t ↦ (1 - ((t - x₀) / δ₀) ^ 2) ^ 2 := by
      filter_upwards [hmem] with t ht
      have habs : |t - x₀| < δ₀ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [smoothBumpFn, habs]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - x₀) / δ₀) (1 / δ₀) x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).div_const δ₀
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - ((t - x₀) / δ₀) ^ 2)
        (-(2 * ((x - x₀) / δ₀) * (1 / δ₀))) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hd1.pow 2) using 1; ring
    have hd3 : HasDerivAt (fun t : ℝ ↦ (1 - ((t - x₀) / δ₀) ^ 2) ^ 2)
        (2 * (1 - ((x - x₀) / δ₀) ^ 2) * (-(2 * ((x - x₀) / δ₀) * (1 / δ₀)))) x := by
      convert hd2.pow 2 using 1; ring
    have hval : 2 * (1 - ((x - x₀) / δ₀) ^ 2) * (-(2 * ((x - x₀) / δ₀) * (1 / δ₀))) =
        smoothBumpDeriv x₀ δ₀ x := by
      simp only [smoothBumpDeriv, hlt, ↓reduceIte]; ring
    rw [hval] at hd3
    exact hd3.congr_of_eventuallyEq hcongr
  · have hval0 : smoothBumpDeriv x₀ δ₀ x = 0 := by simp [smoothBumpDeriv, heq]
    have hfn0 : smoothBumpFn x₀ δ₀ x = 0 := by simp [smoothBumpFn, heq]
    rw [hval0, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hbound : ∀ t : ℝ, ‖slope (smoothBumpFn x₀ δ₀) x t‖ ≤ (4 / δ₀ ^ 2) * |t - x| := by
      intro t
      rw [slope_def_field, hfn0, sub_zero, Real.norm_eq_abs, abs_div]
      unfold smoothBumpFn
      split_ifs with hlt
      · have hdiff_le : δ₀ - |t - x₀| ≤ |t - x| := by
          rw [← heq, abs_sub_comm t x]
          exact abs_sub_abs_le_abs_sub (x - x₀) (t - x₀) |>.trans_eq (by ring_nf)
        have hnonneg : 0 ≤ |t - x₀| / δ₀ := div_nonneg (abs_nonneg _) hδ₀.le
        have hlt1 : |t - x₀| / δ₀ < 1 := (div_lt_one hδ₀).2 hlt
        have hfac : 1 - ((t - x₀) / δ₀) ^ 2 =
            (1 - |t - x₀| / δ₀) * (1 + |t - x₀| / δ₀) := by
          rw [← sq_abs ((t - x₀) / δ₀), abs_div, abs_of_pos hδ₀]; ring
        have hle1 : 1 - |t - x₀| / δ₀ ≤ |t - x| / δ₀ := by
          rw [sub_le_iff_le_add, ← add_div, one_le_div hδ₀]
          linarith [hdiff_le]
        have h1_sub : 1 - ((t - x₀) / δ₀) ^ 2 ≤ 2 * |t - x| / δ₀ := by
          rw [hfac]
          have h2 : 1 + |t - x₀| / δ₀ ≤ 2 := by linarith
          have h3 : 0 ≤ 1 - |t - x₀| / δ₀ := by linarith
          calc
            (1 - |t - x₀| / δ₀) * (1 + |t - x₀| / δ₀)
                ≤ (|t - x| / δ₀) * 2 := mul_le_mul hle1 h2 (by linarith) (by positivity)
            _ = 2 * |t - x| / δ₀ := by ring
        have hbase_nn : 0 ≤ 1 - ((t - x₀) / δ₀) ^ 2 := by
          rw [← sq_abs ((t - x₀) / δ₀), abs_div, abs_of_pos hδ₀]; nlinarith
        rw [abs_of_nonneg (sq_nonneg _)]
        by_cases htx : t = x
        · subst htx; simp
        · have htx_pos : 0 < |t - x| := abs_pos.2 (sub_ne_zero.2 htx)
          rw [div_le_iff₀ htx_pos]
          calc
            (1 - ((t - x₀) / δ₀) ^ 2) ^ 2 ≤ (2 * |t - x| / δ₀) ^ 2 :=
              pow_le_pow_left₀ hbase_nn h1_sub 2
            _ = (4 / δ₀ ^ 2) * |t - x| * |t - x| := by ring
      · simp only [abs_zero, zero_div]; positivity
    have htend : Tendsto (fun t : ℝ ↦ (4 / δ₀ ^ 2) * |t - x|) (𝓝 x) (𝓝 0) := by
      simpa using (((continuous_id.sub (continuous_const (y := x))).abs.const_mul
        (4 / δ₀ ^ 2)).tendsto x)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (htend.mono_left nhdsWithin_le_nhds)
  · have hmem : {t : ℝ | δ₀ < |t - x₀|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).mem_nhds hgt
    have hcongr : smoothBumpFn x₀ δ₀ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hmem] with t ht
      simp [smoothBumpFn, not_lt.2 ht.le]
    have hval0 : smoothBumpDeriv x₀ δ₀ x = 0 := by simp [smoothBumpDeriv, not_lt.2 hgt.le]
    rw [hval0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hcongr

private lemma abs_smoothBumpDeriv_le (x₀ : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (x : ℝ) :
    |smoothBumpDeriv x₀ δ₀ x| ≤ 4 / δ₀ := by
  unfold smoothBumpDeriv
  split_ifs with hlt
  · have hx1 : |x - x₀| ≤ δ₀ := hlt.le
    have hbase : |1 - ((x - x₀) / δ₀) ^ 2| ≤ 1 := by
      rw [← sq_abs ((x - x₀) / δ₀), abs_div, abs_of_pos hδ₀]
      have h0 : 0 ≤ |x - x₀| / δ₀ := div_nonneg (abs_nonneg _) hδ₀.le
      have h1 : |x - x₀| / δ₀ ≤ 1 := (div_le_one hδ₀).2 hx1
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (sq_pos_of_pos hδ₀)]
    calc
      4 * |x - x₀| / δ₀ ^ 2 * |1 - ((x - x₀) / δ₀) ^ 2|
          ≤ 4 * δ₀ / δ₀ ^ 2 * 1 := by gcongr
      _ = 4 / δ₀ := by field_simp
  · simp only [abs_zero]; positivity

/-- `smoothBumpFn x₀ δ₀` is globally Lipschitz with constant `4 / δ₀`. -/
theorem lipschitzWith_smoothBumpFn (x₀ : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    LipschitzWith ⟨4 / δ₀, by positivity⟩ (smoothBumpFn x₀ δ₀) := by
  let L : ℝ≥0 := ⟨4 / δ₀, by positivity⟩
  change LipschitzWith L (smoothBumpFn x₀ δ₀)
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_smoothBumpFn x₀ hδ₀ x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_smoothBumpFn x₀ hδ₀ x).deriv]
  exact abs_smoothBumpDeriv_le x₀ hδ₀ x

end SmoothBump

/-! ### Slope antiderivative and bump-weighted four-term folding bound -/

section SlopeBumpFold

private def fractionalGraphEnergyKernel (s p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..p, fractionalGraphSlope s t

private lemma hasDerivAt_fractionalGraphEnergyKernel (s p : ℝ) :
    HasDerivAt (fractionalGraphEnergyKernel s) (fractionalGraphSlope s p) p :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_fractionalGraphSlope s).intervalIntegrable 0 p)
    ((continuous_fractionalGraphSlope s).stronglyMeasurableAtFilter _ _)
    (continuous_fractionalGraphSlope s).continuousAt

private lemma abs_fractionalGraphEnergyKernel_sub_le {s : ℝ} (hs0 : 0 < s) (p q : ℝ) :
    |fractionalGraphEnergyKernel s p - fractionalGraphEnergyKernel s q| ≤
      (1 + 1 / (1 + s)) * |p - q| := by
  wlog hpq : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p q]
    exact this q p (le_of_not_ge hpq)
  have hdiff : fractionalGraphEnergyKernel s p - fractionalGraphEnergyKernel s q =
      ∫ t in q..p, fractionalGraphSlope s t := by
    unfold fractionalGraphEnergyKernel
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_fractionalGraphSlope s).intervalIntegrable 0 q)
      ((continuous_fractionalGraphSlope s).intervalIntegrable q p), add_sub_cancel_left]
  rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hpq)]
  refine (intervalIntegral.abs_integral_le_integral_abs hpq).trans ?_
  calc
    ∫ t in q..p, |fractionalGraphSlope s t| ≤ ∫ _ in q..p, (1 + 1 / (1 + s)) :=
      intervalIntegral.integral_mono_on hpq
        ((continuous_fractionalGraphSlope s).abs.intervalIntegrable q p)
        intervalIntegrable_const fun t _ ↦ abs_fractionalGraphSlope_le hs0 t
    _ = (1 + 1 / (1 + s)) * (p - q) := by simp; ring

private lemma mul_integral_fractionalGraphSlope_linear (s d q : ℝ) :
    d * (∫ τ in (0 : ℝ)..1, fractionalGraphSlope s (τ * d + q)) =
      fractionalGraphEnergyKernel s (d + q) - fractionalGraphEnergyKernel s q := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ fractionalGraphEnergyKernel s (t * d + q))
        (d * fractionalGraphSlope s (τ * d + q)) τ := by
    intro τ _
    have hlin : HasDerivAt (fun t : ℝ ↦ t * d + q) (1 * d) τ :=
      ((hasDerivAt_id' τ).mul_const d).add_const q
    have hcomp := ((hasDerivAt_fractionalGraphEnergyKernel s (τ * d + q)).comp τ
      hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rwa [one_mul, mul_comm] at hcomp
  have hint : IntervalIntegrable (fun τ ↦ d * fractionalGraphSlope s (τ * d + q)) volume 0 1 := by
    have hc : Continuous fun τ : ℝ ↦ d * fractionalGraphSlope s (τ * d + q) :=
      continuous_const.mul ((continuous_fractionalGraphSlope s).comp
        ((continuous_id.mul continuous_const).add continuous_const))
    exact hc.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa using hftc

private lemma abs_mul_integral_slope_shift_le {s : ℝ} (hs0 : 0 < s) (d a δ : ℝ) :
    |d| * |∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (τ * d - a) - fractionalGraphSlope s (τ * d - a - δ))| ≤
      2 * (1 + 1 / (1 + s)) * |δ| := by
  have hc1 : IntervalIntegrable (fun τ : ℝ ↦ fractionalGraphSlope s (τ * d - a)) volume 0 1 :=
    ((continuous_fractionalGraphSlope s).comp
      ((continuous_id.mul continuous_const).sub continuous_const)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun τ : ℝ ↦ fractionalGraphSlope s (τ * d - a - δ)) volume 0 1 :=
    ((continuous_fractionalGraphSlope s).comp
      (((continuous_id.mul continuous_const).sub continuous_const).sub
        continuous_const)).intervalIntegrable 0 1
  rw [← abs_mul, intervalIntegral.integral_sub hc1 hc2, mul_sub]
  have heq1 : (∫ τ in (0 : ℝ)..1, fractionalGraphSlope s (τ * d - a)) =
      ∫ τ in (0 : ℝ)..1, fractionalGraphSlope s (τ * d + (-a)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring_nf
  have heq2 : (∫ τ in (0 : ℝ)..1, fractionalGraphSlope s (τ * d - a - δ)) =
      ∫ τ in (0 : ℝ)..1, fractionalGraphSlope s (τ * d + (-a - δ)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring_nf
  rw [heq1, heq2, mul_integral_fractionalGraphSlope_linear,
    mul_integral_fractionalGraphSlope_linear]
  have hrearr :
      (fractionalGraphEnergyKernel s (d + -a) - fractionalGraphEnergyKernel s (-a)) -
        (fractionalGraphEnergyKernel s (d + (-a - δ)) -
          fractionalGraphEnergyKernel s (-a - δ)) =
      (fractionalGraphEnergyKernel s (d + -a) -
          fractionalGraphEnergyKernel s (d + (-a - δ))) -
        (fractionalGraphEnergyKernel s (-a) -
          fractionalGraphEnergyKernel s (-a - δ)) := by
    ring
  rw [hrearr]
  have hb1 := abs_fractionalGraphEnergyKernel_sub_le hs0 (d + -a) (d + (-a - δ))
  have hb2 := abs_fractionalGraphEnergyKernel_sub_le hs0 (-a) (-a - δ)
  rw [show (d + -a) - (d + (-a - δ)) = δ by ring] at hb1
  rw [show (-a) - (-a - δ) = δ by ring] at hb2
  exact (abs_sub _ _).trans (by linarith)

private lemma bump_mul_slope_bracket_le {s ψx ε h C_u L_ψ A₁ A₂ δ : ℝ}
    (hs0 : 0 < s) (hψ0 : 0 ≤ ψx) (hψ1 : ψx ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    (hCu : 0 ≤ C_u) (hA : |A₁ + A₂| ≤ C_u) (hδ : |δ| ≤ ε * L_ψ) :
    let d : ℝ := ε * ψx / h
    ψx * |∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ))| ≤
      C_u + 2 * (1 + 1 / (1 + s)) * L_ψ * h := by
  intro d
  rcases eq_or_lt_of_le hψ0 with rfl | hψ_pos
  · simp only [zero_mul]
    have hLψ : 0 ≤ L_ψ := nonneg_of_mul_nonneg_right ((abs_nonneg δ).trans hδ) hε
    positivity
  have hc_orig : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hc_zero : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hc_diff : Continuous fun τ : ℝ ↦
      (fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
        (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)) :=
    hc_orig.sub hc_zero
  have hsplit : (∫ τ in (0 : ℝ)..1,
      (fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ))) =
      (∫ τ in (0 : ℝ)..1,
        ((fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
         (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)))) +
      (∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))) := by
    rw [← intervalIntegral.integral_add (hc_diff.intervalIntegrable 0 1)
      (hc_zero.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  have hdiff_bound : |∫ τ in (0 : ℝ)..1,
      ((fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
       (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)))| ≤ C_u := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    calc
      ∫ τ in (0 : ℝ)..1,
          |(fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
           (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))|
          ≤ ∫ _ in (0 : ℝ)..1, C_u := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hc_diff.abs.intervalIntegrable 0 1) intervalIntegrable_const fun τ _ ↦ ?_
        have hodd : fractionalGraphSlope s (A₂ - τ * d + δ) =
            -fractionalGraphSlope s (τ * d - A₂ - δ) := by
          have heq : A₂ - τ * d + δ = -(τ * d - A₂ - δ) := by ring
          rw [heq, fractionalGraphSlope_neg]
        have hsub_eq :
            (fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
              (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)) =
              fractionalGraphSlope s (A₁ + τ * d) - fractionalGraphSlope s (τ * d - A₂) := by
          rw [hodd]; ring
        rw [hsub_eq]
        refine (abs_fractionalGraphSlope_sub_le (by linarith) _ _).trans ?_
        rw [show (A₁ + τ * d) - (τ * d - A₂) = A₁ + A₂ by ring]
        exact hA
      _ = C_u := by simp
  have hd_pos : 0 < d := div_pos (mul_pos hε hψ_pos) hh
  have hshift := abs_mul_integral_slope_shift_le hs0 d A₂ δ
  rw [abs_of_pos hd_pos] at hshift
  have hzero_bound : ψx * |∫ τ in (0 : ℝ)..1,
      (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))| ≤
      2 * (1 + 1 / (1 + s)) * L_ψ * h := by
    have hmul : ε * (ψx * |∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))|) ≤
        ε * (2 * (1 + 1 / (1 + s)) * L_ψ * h) := by
      have h1 : ε * (ψx * |∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))|) =
          h * (d * |∫ τ in (0 : ℝ)..1,
            (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))|) := by
        dsimp only [d]; field_simp
      rw [h1]
      calc
        h * (d * |∫ τ in (0 : ℝ)..1,
            (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))|)
            ≤ h * (2 * (1 + 1 / (1 + s)) * |δ|) :=
              mul_le_mul_of_nonneg_left hshift hh.le
        _ ≤ h * (2 * (1 + 1 / (1 + s)) * (ε * L_ψ)) := by
              gcongr
        _ = ε * (2 * (1 + 1 / (1 + s)) * L_ψ * h) := by ring
    exact le_of_mul_le_mul_left hmul hε
  rw [hsplit]
  calc
    ψx * |(∫ τ in (0 : ℝ)..1,
          ((fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
           (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)))) +
        (∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)))|
        ≤ ψx * |∫ τ in (0 : ℝ)..1,
            ((fractionalGraphSlope s (A₁ + τ * d) + fractionalGraphSlope s (A₂ - τ * d + δ)) -
             (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ)))| +
          ψx * |∫ τ in (0 : ℝ)..1,
            (fractionalGraphSlope s (τ * d - A₂) - fractionalGraphSlope s (τ * d - A₂ - δ))| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hψ_pos.le
    _ ≤ 1 * C_u + 2 * (1 + 1 / (1 + s)) * L_ψ * h :=
          add_le_add (mul_le_mul hψ1 hdiff_bound (abs_nonneg _) zero_le_one) hzero_bound
    _ = C_u + 2 * (1 + 1 / (1 + s)) * L_ψ * h := by ring

/-- Bump-weighted cancellation estimate for the four-term averaged fractional slope integrand
arising in the first variation of nonlocal graph perimeter. -/
theorem slope_bump_fold_bound {s ψx ε h C_u L_ψ A_p A_m d_p d_m : ℝ}
    (hs0 : 0 < s) (hψ0 : 0 ≤ ψx) (hψ1 : ψx ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    (hCu : 0 ≤ C_u) (hA_fold : |A_p + A_m| ≤ C_u)
    (hdp : |(ε * ψx / h) - d_p| ≤ ε * L_ψ)
    (hdm : |(ε * ψx / h) - d_m| ≤ ε * L_ψ) :
    let d : ℝ := ε * ψx / h
    ψx * |∫ τ in (0 : ℝ)..1,
      (fractionalGraphSlope s (A_p + τ * d) +
       fractionalGraphSlope s (A_p - (1 - τ) * d + (d - d_p)) +
       fractionalGraphSlope s (A_m + τ * d) +
       fractionalGraphSlope s (A_m - (1 - τ) * d + (d - d_m)))| ≤
      2 * C_u + 4 * (1 + 1 / (1 + s)) * L_ψ * h := by
  intro d
  have hsym : (∫ τ in (0 : ℝ)..1,
      (fractionalGraphSlope s (A_p - (1 - τ) * d + (d - d_p)) +
       fractionalGraphSlope s (A_m - (1 - τ) * d + (d - d_m)))) =
      ∫ τ in (0 : ℝ)..1,
      (fractionalGraphSlope s (A_p - τ * d + (d - d_p)) +
       fractionalGraphSlope s (A_m - τ * d + (d - d_m))) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ fractionalGraphSlope s (A_p - τ * d + (d - d_p)) +
        fractionalGraphSlope s (A_m - τ * d + (d - d_m))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa using hcomp
  have hc1 : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (A_p + τ * d) + fractionalGraphSlope s (A_m + τ * d) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hc2 : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (A_p - (1 - τ) * d + (d - d_p)) +
      fractionalGraphSlope s (A_m - (1 - τ) * d + (d - d_m)) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hc3 : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (A_p - τ * d + (d - d_p)) +
      fractionalGraphSlope s (A_m - τ * d + (d - d_m)) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hc_b1 : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (A_p + τ * d) + fractionalGraphSlope s (A_m - τ * d + (d - d_m)) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hc_b2 : Continuous fun τ : ℝ ↦
      fractionalGraphSlope s (A_m + τ * d) + fractionalGraphSlope s (A_p - τ * d + (d - d_p)) := by
    have hs := continuous_fractionalGraphSlope s; fun_prop
  have hsplit_int : (∫ τ in (0 : ℝ)..1,
      (fractionalGraphSlope s (A_p + τ * d) +
       fractionalGraphSlope s (A_p - (1 - τ) * d + (d - d_p)) +
       fractionalGraphSlope s (A_m + τ * d) +
       fractionalGraphSlope s (A_m - (1 - τ) * d + (d - d_m)))) =
      (∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (A_p + τ * d) +
         fractionalGraphSlope s (A_m - τ * d + (d - d_m)))) +
      (∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (A_m + τ * d) +
         fractionalGraphSlope s (A_p - τ * d + (d - d_p)))) := by
    have hrearr : (∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s (A_p + τ * d) +
         fractionalGraphSlope s (A_p - (1 - τ) * d + (d - d_p)) +
         fractionalGraphSlope s (A_m + τ * d) +
         fractionalGraphSlope s (A_m - (1 - τ) * d + (d - d_m)))) =
        (∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s (A_p + τ * d) + fractionalGraphSlope s (A_m + τ * d))) +
        (∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s (A_p - (1 - τ) * d + (d - d_p)) +
           fractionalGraphSlope s (A_m - (1 - τ) * d + (d - d_m)))) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1)]
      congr 1; ext τ; ring
    rw [hrearr, hsym,
      ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1),
      ← intervalIntegral.integral_add (hc_b1.intervalIntegrable 0 1) (hc_b2.intervalIntegrable 0 1)]
    congr 1; ext τ; ring
  rw [hsplit_int]
  have hb1 := bump_mul_slope_bracket_le hs0 hψ0 hψ1 hε hh hCu hA_fold hdm
  have hb2 := bump_mul_slope_bracket_le hs0 hψ0 hψ1 hε hh hCu
    (by rwa [add_comm] : |A_m + A_p| ≤ C_u) hdp
  dsimp only at hb1 hb2
  calc
    ψx * |(∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s (A_p + τ * d) +
           fractionalGraphSlope s (A_m - τ * d + (d - d_m)))) +
        (∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s (A_m + τ * d) +
           fractionalGraphSlope s (A_p - τ * d + (d - d_p))))|
        ≤ ψx * |∫ τ in (0 : ℝ)..1,
            (fractionalGraphSlope s (A_p + τ * d) +
             fractionalGraphSlope s (A_m - τ * d + (d - d_m)))| +
          ψx * |∫ τ in (0 : ℝ)..1,
            (fractionalGraphSlope s (A_m + τ * d) +
             fractionalGraphSlope s (A_p - τ * d + (d - d_p)))| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hψ0
    _ ≤ (C_u + 2 * (1 + 1 / (1 + s)) * L_ψ * h) +
          (C_u + 2 * (1 + 1 / (1 + s)) * L_ψ * h) := add_le_add hb1 hb2
    _ = 2 * C_u + 4 * (1 + 1 / (1 + s)) * L_ψ * h := by ring

end SlopeBumpFold

end MeasureTheory

end
