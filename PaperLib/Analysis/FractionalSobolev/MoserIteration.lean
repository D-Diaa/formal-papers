module

public import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
public import PaperLib.Analysis.FractionalSobolev.Embedding

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Fractional Moser `L^∞` Iteration for Nonnegative Weak Subsolutions

This module establishes the uniform fractional Moser `L^∞` bootstrap for nonnegative weak
subsolutions `w : PaperLib.RealFracSobolev E s` of `(-Δ)^s w ≤ c * w` on a finite-dimensional real
inner product space `E` of dimension `N = Module.finrank ℝ E`:

For `0 < s < 1`, `2 * s < N`, `p > N / (2 * s)`, and `C₀ ≥ 0`, there exists a uniform constant
`M > 0` (depending only on `E, s, p, C₀`) such that every nonnegative `w : RealFracSobolev E s`
satisfying `w.fracDirichletForm φ ≤ ∫ x, c x * w x * φ x` against nonnegative test functions
`φ : RealFracSobolev E s` (with `0 ≤ c` a.e., `c ∈ L^p(E)`, and `‖c‖_{L^p} ≤ C₀`) belongs to
`L^∞(E)` with `(eLpNorm w.toLp ⊤ volume).toReal ≤ M * ‖w.toLp‖`.

The proof combines the truncated Stroock--Varopoulos test functions `γ_{L,α}` and `Γ_{L,α}`
composed via `RealFracSobolev.compLipschitz`, the polarized Bochner Gagliardo representation from
`PaperLib.Analysis.FractionalSobolev.CosineGagliardo`, the homogeneous critical fractional
Sobolev inequality and `L^q` interpolation from `PaperLib.Analysis.FractionalSobolev.Embedding`,
Fatou passage `L → ∞`, geometric exponent iteration along `q_n = 2 (2^*_s / 2)^n`, and a Markov
tail passage `n → ∞`.

## Main declarations

* `TauCeti.RealFracSobolev.exists_eLpNorm_top_le_of_subsolution`:
  uniform fractional Moser `L^∞` iteration bound for nonnegative weak subsolutions.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section MoserIteration

private def moserGammaSmall (L α t : ℝ) : ℝ :=
  max t 0 * min (max t 0) L ^ (2 * α)

private def moserGammaBig (L α t : ℝ) : ℝ :=
  Real.sqrt (2 * α + 1) / (α + 1) * min (max t 0) L ^ (α + 1) +
    L ^ α * (max t L - L)

private def moserDerivSqrt (L α t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < L then Real.sqrt (2 * α + 1) * t ^ α else L ^ α

private theorem moserGammaSmall_zero {L : ℝ} (hL : 0 < L) (α : ℝ) :
    moserGammaSmall L α 0 = 0 := by
  simp [moserGammaSmall, min_eq_left hL.le]

private theorem moserGammaBig_zero {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) :
    moserGammaBig L α 0 = 0 := by
  simp [moserGammaBig, min_eq_left hL.le, max_eq_right hL.le,
    Real.zero_rpow (by positivity : α + 1 ≠ 0)]

private theorem moserGammaSmall_nonneg {L α : ℝ} (hL : 0 < L) (t : ℝ) :
    0 ≤ moserGammaSmall L α t :=
  mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _)

private theorem moserGammaBig_ge {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    t * min t L ^ α / (α + 1) ≤ moserGammaBig L α t := by
  have h1 : 1 ≤ Real.sqrt (2 * α + 1) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  have hα1 : 0 < α + 1 := by linarith
  have h1α : 1 + α ≠ 0 := by linarith
  dsimp only [moserGammaBig]
  rw [max_eq_left ht]
  rcases le_or_gt t L with htL | htL
  · rw [min_eq_left htL, max_eq_right htL, sub_self, mul_zero, add_zero]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow hα1.ne']
    · rw [← Real.rpow_one_add' ht_pos.le h1α, add_comm 1 α, div_eq_inv_mul,
        show Real.sqrt (2 * α + 1) / (α + 1) * t ^ (α + 1) =
          Real.sqrt (2 * α + 1) * ((α + 1)⁻¹ * t ^ (α + 1)) by ring]
      exact le_mul_of_one_le_left (by positivity) h1
  · rw [min_eq_right htL.le, max_eq_left htL.le]
    have hL_pow : L ^ (α + 1) = L * L ^ α := by
      rw [add_comm α 1, Real.rpow_one_add' hL.le h1α]
    have hbase : L * L ^ α / (α + 1) ≤ Real.sqrt (2 * α + 1) / (α + 1) * L ^ (α + 1) := by
      rw [hL_pow, div_eq_inv_mul,
        show Real.sqrt (2 * α + 1) / (α + 1) * (L * L ^ α) =
          Real.sqrt (2 * α + 1) * ((α + 1)⁻¹ * (L * L ^ α)) by ring]
      exact le_mul_of_one_le_left (by positivity) h1
    have hextra : (t - L) * L ^ α / (α + 1) ≤ L ^ α * (t - L) := by
      rw [div_le_iff₀ hα1, mul_comm (t - L)]
      exact le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hL.le α) (by linarith))
        (by linarith)
    linarith [show t * L ^ α / (α + 1) = L * L ^ α / (α + 1) + (t - L) * L ^ α / (α + 1) by ring]

private theorem continuous_moserGammaSmall {α : ℝ} (hα : 0 ≤ α) (L : ℝ) :
    Continuous (moserGammaSmall L α) :=
  (continuous_id.max continuous_const).mul
    (((continuous_id.max continuous_const).min continuous_const).rpow_const
      (fun _ ↦ Or.inr (by positivity)))

private theorem continuous_moserGammaBig {α : ℝ} (hα : 0 ≤ α) (L : ℝ) :
    Continuous (moserGammaBig L α) :=
  (continuous_const.mul
      (((continuous_id.max continuous_const).min continuous_const).rpow_const
        (fun _ ↦ Or.inr (by positivity)))).add
    (continuous_const.mul ((continuous_id.max continuous_const).sub continuous_const))

private theorem hasDerivWithinAt_moserGammaSmall {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (t : ℝ) :
    HasDerivWithinAt (moserGammaSmall L α) ((moserDerivSqrt L α t) ^ 2) (Ioi t) t := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hev : moserGammaSmall L α =ᶠ[𝓝[>] t] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds ht0)] with y hy
      simp [moserGammaSmall, max_eq_right hy.le]
    rw [show moserDerivSqrt L α t ^ 2 = 0 by simp [moserDerivSqrt, ht0]]
    exact (hasDerivWithinAt_const t (Ioi t) 0).congr_of_eventuallyEq hev
      (by simp [moserGammaSmall, max_eq_right ht0.le])
  rcases lt_or_ge t L with htL | htL
  · have hev : moserGammaSmall L α =ᶠ[𝓝[>] t] fun y ↦ y ^ (2 * α + 1) := by
      filter_upwards [Ioo_mem_nhdsGT htL] with y hy
      have hy0 : 0 < y := ht0.trans_lt hy.1
      simp only [moserGammaSmall, max_eq_left hy0.le, min_eq_left hy.2.le]
      rw [← Real.rpow_one_add' hy0.le (by positivity), add_comm]
    have h0_eq : moserGammaSmall L α t = t ^ (2 * α + 1) := by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · simp [moserGammaSmall, min_eq_left hL.le, Real.zero_rpow (by positivity : 2 * α + 1 ≠ 0)]
      · simp only [moserGammaSmall, max_eq_left hpos.le, min_eq_left htL.le]
        rw [← Real.rpow_one_add' hpos.le (by positivity), add_comm]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ (2 * α + 1)) ((2 * α + 1) * t ^ (2 * α)) t := by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (x := t) (p := 2 * α + 1) (Or.inr (by linarith))
    have hsq : (moserDerivSqrt L α t) ^ 2 = (2 * α + 1) * t ^ (2 * α) := by
      simp only [moserDerivSqrt, not_lt.mpr ht0, ↓reduceIte, htL, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * α + 1), ← Real.rpow_natCast,
        ← Real.rpow_mul ht0, Nat.cast_ofNat, mul_comm α 2]
    rw [hsq]
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev h0_eq
  · have hev : moserGammaSmall L α =ᶠ[𝓝[>] t] fun y ↦ L ^ (2 * α) * y := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
      simp only [moserGammaSmall, max_eq_left (ht0.trans hy.le), min_eq_right (htL.trans hy.le),
        mul_comm]
    have h0_eq : moserGammaSmall L α t = L ^ (2 * α) * t := by
      simp only [moserGammaSmall, max_eq_left ht0, min_eq_right htL, mul_comm]
    have hsq : (moserDerivSqrt L α t) ^ 2 = L ^ (2 * α) := by
      simp only [moserDerivSqrt, not_lt.mpr ht0, not_lt.mpr htL, ↓reduceIte,
        ← Real.rpow_natCast, ← Real.rpow_mul hL.le, Nat.cast_ofNat, mul_comm α 2]
    rw [hsq]
    exact (((hasDerivAt_id t).const_mul (L ^ (2 * α))).hasDerivWithinAt.congr_of_eventuallyEq
      hev h0_eq).congr_deriv (mul_one _)

private theorem hasDerivWithinAt_moserGammaBig {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (t : ℝ) :
    HasDerivWithinAt (moserGammaBig L α) (moserDerivSqrt L α t) (Ioi t) t := by
  have hα1 : 0 < α + 1 := by linarith
  set c₀ : ℝ := Real.sqrt (2 * α + 1) / (α + 1)
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hev : moserGammaBig L α =ᶠ[𝓝[>] t] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds ht0)] with y hy
      simp [moserGammaBig, max_eq_right hy.le, min_eq_left hL.le, max_eq_right (hy.le.trans hL.le),
        Real.zero_rpow hα1.ne']
    rw [show moserDerivSqrt L α t = 0 by simp [moserDerivSqrt, ht0]]
    exact (hasDerivWithinAt_const t (Ioi t) 0).congr_of_eventuallyEq hev
      (by simp [moserGammaBig, max_eq_right ht0.le, min_eq_left hL.le,
        max_eq_right (ht0.le.trans hL.le), Real.zero_rpow hα1.ne'])
  rcases lt_or_ge t L with htL | htL
  · have hev : moserGammaBig L α =ᶠ[𝓝[>] t] fun y ↦ c₀ * y ^ (α + 1) := by
      filter_upwards [Ioo_mem_nhdsGT htL] with y hy
      have hy0 : 0 < y := ht0.trans_lt hy.1
      simp [moserGammaBig, c₀, max_eq_left hy0.le, min_eq_left hy.2.le, max_eq_right hy.2.le]
    have h0_eq : moserGammaBig L α t = c₀ * t ^ (α + 1) := by
      simp [moserGammaBig, c₀, max_eq_left ht0, min_eq_left htL.le, max_eq_right htL.le]
    have hd : HasDerivAt (fun y : ℝ ↦ c₀ * y ^ (α + 1)) (Real.sqrt (2 * α + 1) * t ^ α) t := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (α + 1)) ((α + 1) * t ^ α) t := by
        simpa [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (x := t) (p := α + 1) (Or.inr (by linarith))
      exact (h1.const_mul c₀).congr_deriv
        (by dsimp only [c₀]; field_simp [hα1.ne'])
    simp only [moserDerivSqrt, not_lt.mpr ht0, ↓reduceIte, htL]
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev h0_eq
  · have hev : moserGammaBig L α =ᶠ[𝓝[>] t]
        fun y ↦ (c₀ * L ^ (α + 1) - L ^ α * L) + L ^ α * y := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
      simp only [moserGammaBig, c₀, max_eq_left (ht0.trans hy.le),
        min_eq_right (htL.trans hy.le), max_eq_left (htL.trans hy.le)]
      ring
    have h0_eq : moserGammaBig L α t = (c₀ * L ^ (α + 1) - L ^ α * L) + L ^ α * t := by
      simp only [moserGammaBig, c₀, max_eq_left ht0, min_eq_right htL, max_eq_left htL]
      ring
    simp only [moserDerivSqrt, not_lt.mpr ht0, not_lt.mpr htL, ↓reduceIte]
    have hd : HasDerivAt (fun y : ℝ ↦ (c₀ * L ^ (α + 1) - L ^ α * L) + L ^ α * y) (L ^ α) t := by
      simpa using ((hasDerivAt_id t).const_mul (L ^ α)).const_add (c₀ * L ^ (α + 1) - L ^ α * L)
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev h0_eq

private theorem moserDerivSqrt_nonneg {L α : ℝ} (hL : 0 < L) (t : ℝ) :
    0 ≤ moserDerivSqrt L α t := by
  dsimp only [moserDerivSqrt]
  split_ifs with h1
  · exact le_rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (not_lt.mp h1) _)
  · exact Real.rpow_nonneg hL.le _

private theorem moserDerivSqrt_le {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (t : ℝ) :
    moserDerivSqrt L α t ≤ Real.sqrt (2 * α + 1) * L ^ α := by
  have h1 : 1 ≤ Real.sqrt (2 * α + 1) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  dsimp only [moserDerivSqrt]
  split_ifs with ht0 htL
  · positivity
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (not_lt.mp ht0) htL.le hα) (Real.sqrt_nonneg _)
  · exact le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) h1

private theorem integrableOn_moserDerivSqrt {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {a b : ℝ} :
    IntegrableOn (moserDerivSqrt L α) (Icc a b) volume ∧
      IntegrableOn (fun t ↦ (moserDerivSqrt L α t) ^ 2) (Icc a b) volume := by
  have hm : Measurable (moserDerivSqrt L α) :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_const.mul (measurable_id.pow_const _)) measurable_const)
  set M : ℝ := Real.sqrt (2 * α + 1) * L ^ α
  refine ⟨(integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
      hm.aestronglyMeasurable.restrict (.of_forall fun t ↦ ?_),
    (integrableOn_const (C := M ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (hm.pow_const 2).aestronglyMeasurable.restrict (.of_forall fun t ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (moserDerivSqrt_nonneg hL t)]
    exact moserDerivSqrt_le hL hα t
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (moserDerivSqrt_nonneg hL t) (moserDerivSqrt_le hL hα t) 2

private theorem lipschitz_moserGammaSmall {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (a b : ℝ) :
    |moserGammaSmall L α a - moserGammaSmall L α b| ≤ (2 * α + 1) * L ^ (2 * α) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  have hiv : IntervalIntegrable (fun t ↦ (moserDerivSqrt L α t) ^ 2) volume b a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_moserDerivSqrt hL hα).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (continuous_moserGammaSmall hα L).continuousOn
    (fun t _ ↦ hasDerivWithinAt_moserGammaSmall hL hα t) hiv
  rw [← hftc, abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have hbd : ∀ t ∈ Icc b a, (moserDerivSqrt L α t) ^ 2 ≤ (2 * α + 1) * L ^ (2 * α) := fun t _ ↦ by
    calc (moserDerivSqrt L α t) ^ 2
        ≤ (Real.sqrt (2 * α + 1) * L ^ α) ^ 2 :=
          pow_le_pow_left₀ (moserDerivSqrt_nonneg hL t) (moserDerivSqrt_le hL hα t) 2
      _ = (2 * α + 1) * L ^ (2 * α) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (L ^ α) 2,
            ← Real.rpow_mul hL.le, Nat.cast_ofNat, mul_comm α 2]
  exact (intervalIntegral.integral_mono_on hab hiv intervalIntegrable_const hbd).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])

private theorem lipschitz_moserGammaBig {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (a b : ℝ) :
    |moserGammaBig L α a - moserGammaBig L α b| ≤ Real.sqrt (2 * α + 1) * L ^ α * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  have hiv : IntervalIntegrable (moserDerivSqrt L α) volume b a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_moserDerivSqrt hL hα).1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (continuous_moserGammaBig hα L).continuousOn
    (fun t _ ↦ hasDerivWithinAt_moserGammaBig hL hα t) hiv
  rw [← hftc, abs_of_nonneg (intervalIntegral.integral_nonneg hab fun t _ ↦
      moserDerivSqrt_nonneg hL t), abs_of_nonneg (sub_nonneg.mpr hab)]
  exact (intervalIntegral.integral_mono_on hab hiv intervalIntegrable_const
    fun t _ ↦ moserDerivSqrt_le hL hα t).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])

/-- Pointwise Stroock--Varopoulos inequality `(Γ b - Γ a)² ≤ (b - a) (γ b - γ a)`. -/
private theorem moser_stroock_varopoulos {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (a b : ℝ) :
    (moserGammaBig L α b - moserGammaBig L α a) ^ 2 ≤
      (b - a) * (moserGammaSmall L α b - moserGammaSmall L α a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a (le_of_not_ge hab),
      show (moserGammaBig L α b - moserGammaBig L α a) ^ 2 =
        (moserGammaBig L α a - moserGammaBig L α b) ^ 2 by ring,
      show (b - a) * (moserGammaSmall L α b - moserGammaSmall L α a) =
        (a - b) * (moserGammaSmall L α a - moserGammaSmall L α b) by ring]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨hi1, hi2⟩ := integrableOn_moserDerivSqrt (a := a) (b := b) hL hα
  have hiv1 : IntervalIntegrable (moserDerivSqrt L α) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi1
  have hiv2 : IntervalIntegrable (fun t ↦ (moserDerivSqrt L α t) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi2
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (continuous_moserGammaBig hα L).continuousOn
      (fun t _ ↦ hasDerivWithinAt_moserGammaBig hL hα t) hiv1,
    ← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (continuous_moserGammaSmall hα L).continuousOn
      (fun t _ ↦ hasDerivWithinAt_moserGammaSmall hL hα t) hiv2]
  set I₁ : ℝ := ∫ t in a..b, moserDerivSqrt L α t
  set I₂ : ℝ := ∫ t in a..b, (moserDerivSqrt L α t) ^ 2
  set c : ℝ := I₁ / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hquad_nn : 0 ≤ ∫ t in a..b, (moserDerivSqrt L α t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ ↦ sq_nonneg _)
  have hexp : (fun t : ℝ ↦ (moserDerivSqrt L α t - c) ^ 2) =
      fun t : ℝ ↦ ((moserDerivSqrt L α t) ^ 2 - 2 * c * moserDerivSqrt L α t) + c ^ 2 := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_add (hiv2.sub (hiv1.const_mul (2 * c)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hiv2 (hiv1.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hquad_nn
  change 0 ≤ I₂ - 2 * c * I₁ + (b - a) * c ^ 2 at hquad_nn
  have hid : (b - a) * (I₂ - 2 * c * I₁ + (b - a) * c ^ 2) = (b - a) * I₂ - I₁ ^ 2 := by
    dsimp only [c]; field_simp [hba.ne']; ring
  linarith [mul_nonneg hba.le hquad_nn]

/-- Convergent infinite-product bound for the Moser iteration factors. -/
private theorem moser_product_le {A χ κ : ℝ} (hA : 1 ≤ A) (hχ : 1 < χ) (hκ : 0 ≤ κ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) ≤
      Real.exp (Real.log A * (χ / (χ - 1)) + κ * Real.log χ * (χ / (χ - 1) ^ 2)) := by
  set r : ℝ := χ⁻¹
  have hχ_pos : 0 < χ := zero_lt_one.trans hχ
  have hr_pos : 0 < r := inv_pos.mpr hχ_pos
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hχ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hpos_term : ∀ k : ℕ, 0 < (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ))) := fun k ↦
    Real.rpow_pos_of_pos (mul_pos hA_pos (Real.rpow_pos_of_pos hχ_pos _)) _
  rw [← Real.exp_log (Finset.prod_pos fun k _ ↦ hpos_term k)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_prod (fun k _ ↦ (hpos_term k).ne')]
  have hterm_eq : ∀ k : ℕ,
      Real.log ((A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) =
        Real.log A * r ^ k + (κ * Real.log χ) * ((k : ℝ) * r ^ k) := fun k ↦ by
    have hrk : χ ^ (-(k : ℝ)) = r ^ k := by
      rw [Real.rpow_neg hχ_pos.le, Real.rpow_natCast, ← inv_pow]
    rw [Real.log_rpow (mul_pos hA_pos (Real.rpow_pos_of_pos hχ_pos _)),
      Real.log_mul hA_pos.ne' (Real.rpow_pos_of_pos hχ_pos _).ne',
      Real.log_rpow hχ_pos, hrk]
    ring
  simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hid1 : ∀ j : ℕ, (1 - r) * (∑ k ∈ Finset.range j, r ^ k) = 1 - r ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum1 : (∑ k ∈ Finset.range n, r ^ k) ≤ χ / (χ - 1) := by
    have hle : (∑ k ∈ Finset.range n, r ^ k) ≤ 1 / (1 - r) :=
      (le_div_iff₀ h1mr).mpr (by linarith [hid1 n, pow_nonneg hr_pos.le n])
    exact hle.trans_eq (by dsimp only [r]; field_simp [hχ_pos.ne', (sub_pos.mpr hχ).ne'])
  have hid2 : ∀ j : ℕ, (1 - r) ^ 2 * (∑ k ∈ Finset.range j, (k : ℝ) * r ^ k) =
      r - ((j : ℝ) * (1 - r) + r) * r ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]; ring
  have hsum2 : (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤ χ / (χ - 1) ^ 2 := by
    have hnn : 0 ≤ ((n : ℝ) * (1 - r) + r) * r ^ n := by positivity
    have hle : (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤ r / (1 - r) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos h1mr)).mpr (by linarith [hid2 n])
    exact hle.trans_eq (by dsimp only [r]; field_simp [hχ_pos.ne', (sub_pos.mpr hχ).ne'])
  exact add_le_add
    (mul_le_mul_of_nonneg_left hsum1 (Real.log_nonneg hA))
    (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hκ (Real.log_nonneg hχ.le)))

/-- **Fractional Moser `L^∞` iteration**: for `0 < s < 1`, `2 * s < dim E`, `p > dim E / (2 * s)`,
and `C₀ ≥ 0`, there exists a uniform constant `M > 0` (depending only on `E, s, p, C₀`) such that
every nonnegative `w : RealFracSobolev E s` satisfying the weak fractional subsolution inequality
`w.fracDirichletForm φ ≤ ∫ x, c x * w x * φ x` against nonnegative `φ : RealFracSobolev E s`
(for a nonnegative potential `c ∈ L^p(E)` with `‖c‖_{L^p} ≤ C₀`) belongs to `L^∞(E)` with
`(eLpNorm w.toLp ⊤ volume).toReal ≤ M * ‖w.toLp‖`. -/
theorem exists_eLpNorm_top_le_of_subsolution {s p C₀ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) / (2 * s) < p)
    (hC₀ : 0 ≤ C₀) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (w : RealFracSobolev E s) (c : E → ℝ),
        (0 ≤ᵐ[volume] (w : E → ℝ)) →
        (0 ≤ᵐ[volume] c) →
        MemLp c (ENNReal.ofReal p) volume →
        (eLpNorm c (ENNReal.ofReal p) volume).toReal ≤ C₀ →
        (∀ φ : RealFracSobolev E s,
          (0 ≤ᵐ[volume] (φ : E → ℝ)) →
          Integrable (fun x : E ↦ c x * w x * φ x) volume →
          w.fracDirichletForm φ ≤ ∫ x : E, c x * w x * φ x) →
        MemLp w.toLp ⊤ volume ∧
          (eLpNorm w.toLp ⊤ volume).toReal ≤ M * ‖w.toLp‖ := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hfin_pos : 0 < Module.finrank ℝ E := Nat.cast_pos.mp hN_pos
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  have hp1 : 1 < p := by
    have h1 : 1 < N / (2 * s) := (one_lt_div (by positivity)).mpr hN
    linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  obtain ⟨CS, hCS_pos, hCS⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs₀ hN
  set qstar : ℝ := critExp E s
  have hqstar_gt2 : 2 < qstar := two_lt_critExp hs₀ hN
  have hqstar_pos : 0 < qstar := zero_lt_two.trans hqstar_gt2
  -- Conjugate exponent `p' = p / (p - 1)` and subcritical exponent `q = 2 * p' ∈ (2, 2^*_s)`.
  set p' : ℝ := p / (p - 1)
  have hp'_gt1 : 1 < p' := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  have hp_conj : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [p']
    field_simp [(sub_pos.mpr hp1).ne', hp_pos.ne']
    ring
  set q : ℝ := 2 * p'
  have hq_gt2 : 2 < q := by dsimp only [q]; linarith
  have hq_lt_qstar : q < qstar := by
    dsimp only [q, p']
    rw [show qstar = 2 * N / (N - 2 * s) from critExp_def E s]
    have hsubN : 0 < N - 2 * s := sub_pos.mpr hN
    have hsubp : 0 < p - 1 := sub_pos.mpr hp1
    have hpN : N < 2 * s * p := ((div_lt_iff₀ (by positivity)).mp hp).trans_eq (mul_comm _ _)
    rw [show 2 * (p / (p - 1)) = 2 * p / (p - 1) by ring, div_lt_div_iff₀ hsubp hsubN]
    nlinarith
  -- Interpolation parameter `θ ∈ (0, 1)` for `q` between `2` and `qstar`:
  -- `‖f‖_q ≤ ‖f‖_2 ^ θ * ‖f‖_{qstar} ^ (1 - θ)`.
  set θ : ℝ := (q⁻¹ - qstar⁻¹) / ((2 : ℝ)⁻¹ - qstar⁻¹)
  have hinterp_θ : 0 < θ ∧ θ < 1 := by
    have hden : 0 < (2 : ℝ)⁻¹ - qstar⁻¹ := sub_pos.mpr (inv_strictAnti₀ zero_lt_two hqstar_gt2)
    have hnum : 0 < q⁻¹ - qstar⁻¹ := sub_pos.mpr (inv_strictAnti₀ (by linarith) hq_lt_qstar)
    have hlt : q⁻¹ - qstar⁻¹ < (2 : ℝ)⁻¹ - qstar⁻¹ :=
      sub_lt_sub_right (inv_strictAnti₀ zero_lt_two hq_gt2) _
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
  have hθ_pos : 0 < θ := hinterp_θ.1
  have hθ_lt1 : θ < 1 := hinterp_θ.2
  -- Explicit step constants `A ≥ 1`, `κ > 0`, `χ = qstar / 2 > 1`.
  set C₁ : ℝ := CS * (C₀ + 1)
  have hC₁_pos : 0 < C₁ := mul_pos hCS_pos (by linarith)
  set A : ℝ := max 1 (C₁ ^ (1 / (2 * θ)))
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_ge_C₁ : C₁ ^ (1 / (2 * θ)) ≤ A := le_max_right _ _
  set κ : ℝ := θ⁻¹
  have hκ_nn : 0 ≤ κ := inv_nonneg.mpr hθ_pos.le
  set χ : ℝ := qstar / 2
  have hχ_gt1 : 1 < χ := by dsimp only [χ]; linarith
  have hχ_pos : 0 < χ := zero_lt_one.trans hχ_gt1
  set M : ℝ := Real.exp (Real.log A * (χ / (χ - 1)) + κ * Real.log χ * (χ / (χ - 1) ^ 2))
  refine ⟨M, Real.exp_pos _, fun w c hw_nn hc_nn hc_lp hc_norm hsub ↦ ?_⟩
  -- Step 1: Single-step truncated inequality for arbitrary `α ≥ 0` and `L > 0`.
  have hstep_trunc : ∀ (α L : ℝ), 0 ≤ α → 0 < L →
      (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ qstar) ^ (1 / qstar) ≤
        ENNReal.ofReal (A * (α + 1) ^ κ) *
          (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro α L hα hL
    have hα1_pos : 0 < α + 1 := by linarith
    set Kγ : ℝ := (2 * α + 1) * L ^ (2 * α)
    have hKγ_nn : 0 ≤ Kγ := by positivity
    set φ : RealFracSobolev E s :=
      compLipschitz hs₀ hs₁ hKγ_nn (moserGammaSmall_zero hL α) (lipschitz_moserGammaSmall hL hα) w
    set KΓ : ℝ := Real.sqrt (2 * α + 1) * L ^ α
    have hKΓ_nn : 0 ≤ KΓ := by positivity
    set ψ : RealFracSobolev E s :=
      compLipschitz hs₀ hs₁ hKΓ_nn (moserGammaBig_zero hL hα) (lipschitz_moserGammaBig hL hα) w
    have hφ_ae : (φ : E → ℝ) =ᵐ[volume] fun x ↦ moserGammaSmall L α (w x) :=
      compLipschitz_toLp_ae hs₀ hs₁ hKγ_nn (moserGammaSmall_zero hL α)
        (lipschitz_moserGammaSmall hL hα) w
    have hψ_ae : (ψ : E → ℝ) =ᵐ[volume] fun x ↦ moserGammaBig L α (w x) :=
      compLipschitz_toLp_ae hs₀ hs₁ hKΓ_nn (moserGammaBig_zero hL hα)
        (lipschitz_moserGammaBig hL hα) w
    have hφ_nn : 0 ≤ᵐ[volume] (φ : E → ℝ) :=
      hφ_ae.mono fun x hx ↦ hx ▸ moserGammaSmall_nonneg hL (w x)
    let g : E → ℝ := fun x ↦ max (w x) 0 * min (max (w x) 0) L ^ α
    have hg_nn : ∀ x : E, 0 ≤ g x := fun x ↦
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _)
    have hg_ae_eq : ∀ᵐ x : E ∂volume, g x = w x * min (w x) L ^ α := by
      filter_upwards [hw_nn] with x (hx : 0 ≤ w x)
      simp [g, max_eq_left hx]
    have hg_le_ψ : ∀ᵐ x : E ∂volume, g x ≤ (α + 1) * ψ x := by
      filter_upwards [hw_nn, hψ_ae] with x (hx : 0 ≤ w x) hxψ
      have hge := moserGammaBig_ge hL hα hx
      rw [hxψ, show g x = w x * min (w x) L ^ α by simp [g, max_eq_left hx]]
      exact ((div_le_iff₀ hα1_pos).mp hge).trans_eq (mul_comm _ _)
    have hg_meas : AEStronglyMeasurable g volume := by
      have hw_meas : AEStronglyMeasurable (w : E → ℝ) volume := Lp.aestronglyMeasurable w.toLp
      have hmax : AEStronglyMeasurable (fun x : E ↦ max (w x) 0) volume :=
        (continuous_id.max continuous_const).comp_aestronglyMeasurable hw_meas
      have hmin : AEStronglyMeasurable (fun x : E ↦ min (max (w x) 0) L) volume :=
        (continuous_id.min continuous_const).comp_aestronglyMeasurable hmax
      exact hmax.mul (hmin.aemeasurable.pow_const α).aestronglyMeasurable
    have hg_memLp2 : MemLp g 2 volume := by
      refine ((Lp.memLp ψ.toLp).const_mul (α + 1)).mono hg_meas ?_
      filter_upwards [hg_le_ψ] with x hx
      rw [Real.norm_of_nonneg (hg_nn x)]
      exact hx.trans (le_abs_self _)
    have hg_memLp_qstar : MemLp g (critExpENN E s) volume := by
      refine ((memLp_critExp hs₀ hN ψ).const_mul (α + 1)).mono hg_meas ?_
      filter_upwards [hg_le_ψ] with x hx
      rw [Real.norm_of_nonneg (hg_nn x)]
      exact hx.trans (le_abs_self _)
    have hg_memLp_q : MemLp g (ENNReal.ofReal q) volume := by
      obtain ⟨hθ0, hθ1, _, hle_enn⟩ :=
        eLpNorm_interp_le (f := g) (μ := (volume : Measure E)) hq_gt2.le hq_lt_qstar.le hqstar_gt2
      rw [memLp_iff]
      refine hle_enn.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hθ0 hg_memLp2.eLpNorm_lt_top.ne)
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ1) ?_))
      rw [← critExpENN_def]
      exact hg_memLp_qstar.eLpNorm_lt_top.ne
    have hcwφ_ae : (fun x : E ↦ c x * w x * φ x) =ᵐ[volume] fun x : E ↦ c x * (g x) ^ 2 := by
      filter_upwards [hw_nn, hφ_ae] with x (hx : 0 ≤ w x) hxφ
      rw [hxφ]
      dsimp only [moserGammaSmall, g]
      rw [max_eq_left hx, mul_pow, ← Real.rpow_natCast (min (w x) L ^ α) 2,
        ← Real.rpow_mul (le_min hx hL.le), Nat.cast_ofNat, mul_comm α 2]
      ring
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hp_conj
      hc_lp.aestronglyMeasurable.eNorm (hg_meas.eNorm.pow_const (2 : ℝ))
    have heq1 : (∫⁻ x : E, ‖c x‖ₑ ^ p) ^ (1 / p) = eLpNorm c (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top hc_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
    have heq2 : (∫⁻ x : E, (‖g x‖ₑ ^ (2 : ℝ)) ^ p') ^ (1 / p') =
        eLpNorm g (ENNReal.ofReal q) volume ^ (2 : ℝ) := by
      have hq_pos : 0 < q := zero_lt_two.trans hq_gt2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul]
      have h1 : ∀ x : E, (‖g x‖ₑ ^ (2 : ℝ)) ^ p' = ‖g x‖ₑ ^ q := fun x ↦ by
        rw [← ENNReal.rpow_mul, mul_comm (2 : ℝ) p', show p' * 2 = q by dsimp only [q]; ring]
      simp_rw [h1]
      congr 1; dsimp only [q]; field_simp [hp'_pos.ne']
    have hpt_enn : ∀ᵐ x : E ∂volume,
        ENNReal.ofReal (c x * (g x) ^ 2) = ‖c x‖ₑ * (‖g x‖ₑ ^ (2 : ℝ)) := by
      filter_upwards [hc_nn] with x (hcx : 0 ≤ c x)
      rw [ENNReal.ofReal_mul hcx, ← Real.eNorm_eq_ofReal hcx,
        Real.eNorm_eq_ofReal (hg_nn x), ENNReal.ofReal_pow (hg_nn x), ENNReal.rpow_two]
    have hcg2_int : Integrable (fun x : E ↦ c x * (g x) ^ 2) volume := by
      have hnn : 0 ≤ᵐ[volume] fun x : E ↦ c x * (g x) ^ 2 :=
        hc_nn.mono fun x (hcx : 0 ≤ c x) ↦ mul_nonneg hcx (sq_nonneg _)
      refine ⟨hc_lp.aestronglyMeasurable.mul (hg_meas.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_congr_ae hpt_enn]
      refine hhold.trans_lt ?_
      rw [heq1, heq2]
      exact ENNReal.mul_lt_top hc_lp.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg zero_le_two hg_memLp_q.eLpNorm_lt_top.ne)
    have hcwφ_int : Integrable (fun x : E ↦ c x * w x * φ x) volume :=
      hcg2_int.congr hcwφ_ae.symm
    have hsemi_le_dir : ψ.fracSeminormSq ≤ w.fracDirichletForm φ := by
      rw [fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ ψ,
        fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ w φ]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [cosineGagliardoConst_pos (E := E) hs₀ hs₁])
      refine integral_mono_ae (integrable_gagliardo_sq hs₀ hs₁ ψ)
        (integrable_gagliardo_mul hs₀ hs₁ w φ) ?_
      have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E)
          ((volume : Measure E).prod volume) volume := Measure.quasiMeasurePreserving_fst
      have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E)
          ((volume : Measure E).prod volume) volume := Measure.quasiMeasurePreserving_snd
      filter_upwards [hfst.ae hψ_ae, hsnd.ae hψ_ae, hfst.ae hφ_ae, hsnd.ae hφ_ae]
        with z hz1 hz2 hz3 hz4
      simp only [coe_apply] at hz1 hz2 hz3 hz4 ⊢
      rw [hz1, hz2, hz3, hz4]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      linarith [moser_stroock_varopoulos hL hα (w z.2) (w z.1)]
    have hint_cg2_le : (∫ x : E, c x * (g x) ^ 2) ≤
        (C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume).toReal ^ 2 := by
      have hnn_cg2 : 0 ≤ᵐ[volume] fun x : E ↦ c x * (g x) ^ 2 :=
        hc_nn.mono fun x (hcx : 0 ≤ c x) ↦ mul_nonneg hcx (sq_nonneg _)
      have hlint_eq : ENNReal.ofReal (∫ x : E, c x * (g x) ^ 2) =
          ∫⁻ x : E, ENNReal.ofReal (c x * (g x) ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal hcg2_int hnn_cg2
      have hbound_enn : ENNReal.ofReal (∫ x : E, c x * (g x) ^ 2) ≤
          ENNReal.ofReal (C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume ^ (2 : ℝ)) := by
        rw [hlint_eq, lintegral_congr_ae hpt_enn]
        refine hhold.trans ?_
        rw [heq1, heq2]
        gcongr
        rw [← ENNReal.ofReal_toReal hc_lp.eLpNorm_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hfin_rhs :
          ENNReal.ofReal (C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume ^ (2 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg zero_le_two hg_memLp_q.eLpNorm_lt_top.ne).ne
      have hto := ENNReal.toReal_mono hfin_rhs hbound_enn
      rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_cg2), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ← ENNReal.toReal_rpow, Real.rpow_two] at hto
    have hg_qstar_le_ψ : (eLpNorm g (critExpENN E s) volume).toReal ^ 2 ≤
        (α + 1) ^ 2 * (eLpNorm ψ.toLp (critExpENN E s) volume).toReal ^ 2 := by
      have hmono : eLpNorm g (critExpENN E s) volume ≤
          ENNReal.ofReal (α + 1) * eLpNorm ψ.toLp (critExpENN E s) volume := by
        rw [← Real.eNorm_eq_ofReal hα1_pos.le,
          ← eLpNorm_const_smul (f := (ψ.toLp : E → ℝ)) (α + 1)]
        refine eLpNorm_mono_ae hg_meas ?_
        filter_upwards [hg_le_ψ] with x hx
        rw [Real.norm_of_nonneg (hg_nn x), Pi.smul_apply, smul_eq_mul]
        exact hx.trans (le_abs_self _)
      have hfin : ENNReal.ofReal (α + 1) * eLpNorm ψ.toLp (critExpENN E s) volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_critExp hs₀ hN ψ).eLpNorm_lt_top.ne
      have hto := ENNReal.toReal_mono hfin hmono
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα1_pos.le] at hto
      calc (eLpNorm g (critExpENN E s) volume).toReal ^ 2
          ≤ ((α + 1) * (eLpNorm ψ.toLp (critExpENN E s) volume).toReal) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hto 2
        _ = (α + 1) ^ 2 * (eLpNorm ψ.toLp (critExpENN E s) volume).toReal ^ 2 := mul_pow _ _ 2
    have hmain_sq : (eLpNorm g (critExpENN E s) volume).toReal ^ 2 ≤
        (α + 1) ^ 2 * C₁ * (eLpNorm g (ENNReal.ofReal q) volume).toReal ^ 2 := by
      have hsub_val := hsub φ hφ_nn hcwφ_int
      rw [integral_congr_ae hcwφ_ae] at hsub_val
      have h1 : ψ.fracSeminormSq ≤ (C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume).toReal ^ 2 :=
        hsemi_le_dir.trans (hsub_val.trans hint_cg2_le)
      calc (eLpNorm g (critExpENN E s) volume).toReal ^ 2
          ≤ (α + 1) ^ 2 * (CS * ψ.fracSeminormSq) :=
            hg_qstar_le_ψ.trans (mul_le_mul_of_nonneg_left (hCS ψ) (sq_nonneg _))
        _ ≤ (α + 1) ^ 2 * (CS * ((C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume).toReal ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCS_pos.le) (sq_nonneg _)
        _ = (α + 1) ^ 2 * C₁ * (eLpNorm g (ENNReal.ofReal q) volume).toReal ^ 2 := by
            dsimp only [C₁]; ring
    set X : ℝ := (eLpNorm g (critExpENN E s) volume).toReal
    set Y : ℝ := (eLpNorm g 2 volume).toReal
    have hX_nn : 0 ≤ X := ENNReal.toReal_nonneg
    have hY_nn : 0 ≤ Y := ENNReal.toReal_nonneg
    have hinterp_real : (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤
        Y ^ θ * X ^ (1 - θ) := by
      obtain ⟨hθ0, hθ1, _, hle_enn⟩ :=
        eLpNorm_interp_le (f := g) (μ := (volume : Measure E)) hq_gt2.le hq_lt_qstar.le hqstar_gt2
      have hfin_rhs :
          eLpNorm g 2 volume ^ θ * eLpNorm g (ENNReal.ofReal qstar) volume ^ (1 - θ) ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_lt_top_of_nonneg hθ0 hg_memLp2.eLpNorm_lt_top.ne).ne
          (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ1)
            (by rw [← critExpENN_def]; exact hg_memLp_qstar.eLpNorm_lt_top.ne)).ne
      have hto := ENNReal.toReal_mono hfin_rhs hle_enn
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        show ENNReal.ofReal qstar = critExpENN E s from (critExpENN_def E s).symm] at hto
    have hX_le : X ≤ A * (α + 1) ^ κ * Y := by
      rcases eq_or_lt_of_le hX_nn with hX0 | hX_pos
      · rw [← hX0]; positivity
      · have hsq : X ^ 2 ≤ ((α + 1) ^ 2 * C₁ * Y ^ (2 * θ)) * X ^ (2 - 2 * θ) := by
          calc X ^ 2 ≤ (α + 1) ^ 2 * C₁ * (Y ^ θ * X ^ (1 - θ)) ^ 2 :=
                hmain_sq.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ ENNReal.toReal_nonneg hinterp_real 2) (by positivity))
            _ = ((α + 1) ^ 2 * C₁ * Y ^ (2 * θ)) * X ^ (2 - 2 * θ) := by
                rw [mul_pow, ← Real.rpow_natCast (Y ^ θ) 2, ← Real.rpow_natCast (X ^ (1 - θ)) 2,
                  ← Real.rpow_mul hY_nn, ← Real.rpow_mul hX_nn]
                push_cast
                rw [show θ * 2 = 2 * θ by ring, show (1 - θ) * 2 = 2 - 2 * θ by ring]
                ring
        have hX_2θ : X ^ (2 * θ) ≤ (α + 1) ^ 2 * C₁ * Y ^ (2 * θ) := by
          have hpos_div : 0 < X ^ (2 - 2 * θ) := Real.rpow_pos_of_pos hX_pos _
          have hdiv := (div_le_iff₀ hpos_div).mpr hsq
          rwa [← Real.rpow_natCast X 2, ← Real.rpow_sub hX_pos, Nat.cast_ofNat,
            show 2 - (2 - 2 * θ) = 2 * θ by ring] at hdiv
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hX_nn _) hX_2θ
          (by positivity : 0 ≤ 1 / (2 * θ))
        rw [← Real.rpow_mul hX_nn, mul_one_div_cancel (by positivity), Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (sq_nonneg _) hC₁_pos.le,
          ← Real.rpow_natCast (α + 1) 2, ← Real.rpow_mul hα1_pos.le,
          ← Real.rpow_mul hY_nn, mul_one_div_cancel (by positivity), Real.rpow_one,
          show (2 : ℕ) * (1 / (2 * θ)) = κ by dsimp only [κ]; push_cast; field_simp [hθ_pos.ne'],
          mul_comm ((α + 1) ^ κ)] at hrpow
        exact hrpow.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA_ge_C₁ (by positivity)) hY_nn)
    have hlhs_lint : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ qstar) ^ (1 / qstar) =
        ENNReal.ofReal X := by
      have hcongr : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ qstar) =
          ∫⁻ x : E, ‖g x‖ₑ ^ qstar :=
        lintegral_congr_ae (hg_ae_eq.mono fun x hx ↦ by
          dsimp only; rw [← hx, Real.eNorm_eq_ofReal (hg_nn x)])
      have hqstar_ne0 : critExpENN E s ≠ 0 := by
        rw [critExpENN_def]; exact (ENNReal.ofReal_pos.mpr hqstar_pos).ne'
      rw [hcongr, ← show (critExpENN E s).toReal = qstar by
          rw [critExpENN_def, ENNReal.toReal_ofReal hqstar_pos.le],
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hqstar_ne0 (critExpENN_ne_top s) hg_meas,
        ENNReal.ofReal_toReal hg_memLp_qstar.eLpNorm_lt_top.ne]
    have hrhs_lint : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal Y := by
      have hcongr : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ (2 : ℝ)) =
          ∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hg_ae_eq.mono fun x hx ↦ by
          dsimp only; rw [← hx, Real.eNorm_eq_ofReal (hg_nn x)])
      rw [hcongr, ← show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas,
        ENNReal.ofReal_toReal hg_memLp2.eLpNorm_lt_top.ne]
    rw [hlhs_lint, hrhs_lint, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hX_le
  -- Step 2: Pass `L = (m + 1 : ℝ) → ∞` via Fatou (`lintegral_liminf_le'`) to remove `L`.
  have hw_meas_ae : AEMeasurable (fun x : E ↦ ENNReal.ofReal (w x)) volume :=
    (Lp.aestronglyMeasurable w.toLp).aemeasurable.ennreal_ofReal
  have hstep_untrunc : ∀ α : ℝ, 0 ≤ α →
      (∫⁻ x : E, ENNReal.ofReal (w x) ^ (qstar * (α + 1))) ^ (1 / (qstar * (α + 1))) ≤
        ENNReal.ofReal ((A * (α + 1) ^ κ) ^ ((α + 1)⁻¹)) *
          (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1))) ^ (1 / (2 * (α + 1))) := by
    intro α hα
    have hα1_pos : 0 < α + 1 := by linarith
    let F : ℕ → E → ℝ≥0∞ := fun m x ↦
      ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ qstar
    have hF_meas : ∀ m : ℕ, AEMeasurable (F m) volume := fun m ↦ by
      have hw_m : AEMeasurable (w : E → ℝ) volume := (Lp.aestronglyMeasurable w.toLp).aemeasurable
      exact ((hw_m.mul ((hw_m.min aemeasurable_const).pow_const α)).ennreal_ofReal).pow_const qstar
    have hF_mono : ∀ᵐ x : E ∂volume, Monotone (fun m : ℕ ↦ F m x) := by
      filter_upwards [hw_nn] with x (hx : 0 ≤ w x) i j hij
      dsimp only [F]
      refine ENNReal.rpow_le_rpow ?_ hqstar_pos.le
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hx)
      exact Real.rpow_le_rpow (le_min hx (by positivity))
        (min_le_min_left (w x) (by exact_mod_cast Nat.add_le_add_right hij 1)) hα
    have hF_sup : ∀ᵐ x : E ∂volume,
        (⨆ m : ℕ, F m x) = ENNReal.ofReal (w x) ^ (qstar * (α + 1)) := by
      filter_upwards [hw_nn] with x (hx : 0 ≤ w x)
      apply le_antisymm
      · refine iSup_le fun m ↦ ?_
        dsimp only [F]
        rcases eq_or_lt_of_le hx with hw0 | hw_pos
        · simp [← hw0, ENNReal.zero_rpow_of_pos (mul_pos hqstar_pos hα1_pos),
            ENNReal.zero_rpow_of_pos hqstar_pos]
        · have hle : w x * min (w x) ((m : ℝ) + 1) ^ α ≤ w x ^ (α + 1) := by
            calc w x * min (w x) ((m : ℝ) + 1) ^ α
                ≤ w x * w x ^ α := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_min hx (by positivity)) (min_le_left _ _) hα) hx
              _ = w x ^ (α + 1) := by rw [← Real.rpow_one_add' hx (by positivity), add_comm]
          calc ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ qstar
              ≤ ENNReal.ofReal (w x ^ (α + 1)) ^ qstar :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hqstar_pos.le
            _ = ENNReal.ofReal (w x) ^ (qstar * (α + 1)) := by
                rw [← ENNReal.ofReal_rpow_of_nonneg hx hα1_pos.le, ← ENNReal.rpow_mul,
                  mul_comm (α + 1)]
      · obtain ⟨m₀, hm₀⟩ := exists_nat_ge (w x)
        refine le_trans ?_ (le_iSup (fun m : ℕ ↦ F m x) m₀)
        dsimp only [F]
        rw [min_eq_left (by linarith : w x ≤ (m₀ : ℝ) + 1)]
        rcases eq_or_lt_of_le hx with hw0 | hw_pos
        · simp [← hw0, ENNReal.zero_rpow_of_pos (mul_pos hqstar_pos hα1_pos),
            ENNReal.zero_rpow_of_pos hqstar_pos]
        · rw [← Real.rpow_one_add' hx (by positivity), add_comm 1 α,
            ← ENNReal.ofReal_rpow_of_nonneg hx hα1_pos.le, ← ENNReal.rpow_mul, mul_comm (α + 1)]
    have hliminf : (∫⁻ x : E, ENNReal.ofReal (w x) ^ (qstar * (α + 1))) ≤
        liminf (fun m : ℕ ↦ ∫⁻ x : E, F m x) atTop := by
      have heq : (∫⁻ x : E, ENNReal.ofReal (w x) ^ (qstar * (α + 1))) =
          ∫⁻ x : E, liminf (fun m : ℕ ↦ F m x) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF_mono, hF_sup] with x hmx hsx
        rw [← hsx, (tendsto_atTop_iSup hmx).liminf_eq]
      rw [heq]
      exact lintegral_liminf_le' hF_meas
    set RHS : ℝ≥0∞ :=
      ENNReal.ofReal ((A * (α + 1) ^ κ) ^ ((α + 1)⁻¹)) *
        (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1))) ^ (1 / (2 * (α + 1)))
    have hFm_le : ∀ m : ℕ, (∫⁻ x : E, F m x) ≤ RHS ^ (qstar * (α + 1)) := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have htrunc := hstep_trunc α ((m : ℝ) + 1) hα hm_pos
      have hrhs_dom :
          (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ (2 : ℝ)) ≤
            ∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1)) := by
        refine lintegral_mono_ae (hw_nn.mono fun x (hx : 0 ≤ w x) ↦ ?_)
        rcases eq_or_lt_of_le hx with hw0 | hw_pos
        · simp [← hw0, ENNReal.zero_rpow_of_pos (mul_pos zero_lt_two hα1_pos)]
        · have hle : w x * min (w x) ((m : ℝ) + 1) ^ α ≤ w x ^ (α + 1) := by
            calc w x * min (w x) ((m : ℝ) + 1) ^ α
                ≤ w x * w x ^ α := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_min hx hm_pos.le) (min_le_left _ _) hα) hx
              _ = w x ^ (α + 1) := by rw [← Real.rpow_one_add' hx (by positivity), add_comm]
          calc ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ (2 : ℝ)
              ≤ ENNReal.ofReal (w x ^ (α + 1)) ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) zero_le_two
            _ = ENNReal.ofReal (w x) ^ (2 * (α + 1)) := by
                rw [← ENNReal.ofReal_rpow_of_nonneg hx hα1_pos.le, ← ENNReal.rpow_mul,
                  mul_comm (α + 1)]
      have h1 : (∫⁻ x : E, F m x) ^ (1 / qstar) ≤
          ENNReal.ofReal (A * (α + 1) ^ κ) *
            (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1))) ^ (1 / (2 : ℝ)) :=
        htrunc.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hrhs_dom (by positivity)) _)
      have hpow := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ qstar)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hqstar_pos.ne', ENNReal.rpow_one] at hpow
      refine hpow.trans (le_of_eq ?_)
      dsimp only [RHS]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqstar_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hqstar_pos.le hα1_pos.le),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _),
        ← Real.rpow_mul (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2
      · congr 1; field_simp [hα1_pos.ne']
      · field_simp [hα1_pos.ne']
    have hlim_le : liminf (fun m : ℕ ↦ ∫⁻ x : E, F m x) atTop ≤ RHS ^ (qstar * (α + 1)) :=
      liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ zero_le⟩
        fun b hb ↦ by obtain ⟨m, hm⟩ := hb.exists; exact hm.trans (hFm_le m)
    have htot := ENNReal.rpow_le_rpow (hliminf.trans hlim_le)
      (by positivity : 0 ≤ 1 / (qstar * (α + 1)))
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one] at htot
  -- Step 3: Iterate along `q_n = 2 * χ ^ n` (`α_n = χ ^ n - 1 ≥ 0`) and bound the product by `M`.
  have hiter : ∀ n : ℕ,
      (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * χ ^ n)) ^ (1 / (2 * χ ^ n)) ≤
        ENNReal.ofReal (∏ k ∈ Finset.range n, (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) *
          ENNReal.ofReal ‖w.toLp‖ := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.prod_empty, ENNReal.ofReal_one,
        one_mul]
      have hcongr : (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 : ℝ)) = ∫⁻ x : E, ‖w.toLp x‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hw_nn.mono fun x (hx : 0 ≤ w x) ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal hx])
      rw [hcongr, ← show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable w.toLp),
        Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w.toLp)]
    | succ n ihn =>
      set αn : ℝ := χ ^ n - 1
      have hαn_nn : 0 ≤ αn := sub_nonneg.mpr (one_le_pow₀ hχ_gt1.le)
      have hαn1 : αn + 1 = χ ^ n := sub_add_cancel _ _
      have hqn_next : qstar * (αn + 1) = 2 * χ ^ (n + 1) := by
        rw [hαn1, pow_succ]; dsimp only [χ]; ring
      have hqn_curr : 2 * (αn + 1) = 2 * χ ^ n := by rw [hαn1]
      have hstep := hstep_untrunc αn hαn_nn
      rw [hqn_next, hqn_curr, hαn1] at hstep
      have hfac_eq : (A * (χ ^ n) ^ κ) ^ ((χ ^ n)⁻¹) =
          (A * χ ^ (κ * (n : ℝ))) ^ (χ ^ (-(n : ℝ))) := by
        rw [← Real.rpow_natCast χ n, ← Real.rpow_mul hχ_pos.le, mul_comm (n : ℝ) κ,
          ← Real.rpow_neg_one (χ ^ (n : ℝ)), ← Real.rpow_mul hχ_pos.le, mul_neg_one]
      rw [hfac_eq] at hstep
      calc (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * χ ^ (n + 1))) ^ (1 / (2 * χ ^ (n + 1)))
          ≤ ENNReal.ofReal ((A * χ ^ (κ * (n : ℝ))) ^ (χ ^ (-(n : ℝ)))) *
              (ENNReal.ofReal (∏ k ∈ Finset.range n, (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) *
                ENNReal.ofReal ‖w.toLp‖) :=
            hstep.trans (mul_le_mul_right ihn _)
        _ = ENNReal.ofReal
              (∏ k ∈ Finset.range (n + 1), (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) *
              ENNReal.ofReal ‖w.toLp‖ := by
            rw [Finset.prod_range_succ, mul_comm _ ((A * _) ^ _),
              ENNReal.ofReal_mul (by positivity), mul_assoc]
  set B : ℝ := M * ‖w.toLp‖
  have hB_nn : 0 ≤ B := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hLp_unif : ∀ n : ℕ,
      (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * χ ^ n)) ^ (1 / (2 * χ ^ n)) ≤ ENNReal.ofReal B :=
    fun n ↦ (hiter n).trans <| by
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (moser_product_le hA_ge1 hχ_gt1 hκ_nn n) (norm_nonneg _))
  -- Step 4: Chebyshev/Markov tail estimate as `n → ∞` implies `w x ≤ B` a.e.
  have hae_le_B : ∀ᵐ x : E ∂volume, ‖w.toLp x‖ ≤ B := by
    have hgt_null : ∀ m : ℕ, volume {x : E | B + ((m : ℝ) + 1)⁻¹ ≤ w x} = 0 := fun m ↦ by
      set Bm : ℝ := B + ((m : ℝ) + 1)⁻¹
      have hBm_pos : 0 < Bm := by positivity
      have hratio_lt1 : B / Bm < 1 := (div_lt_one hBm_pos).mpr
        (by dsimp only [Bm]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)])
      have hratio_nn : 0 ≤ B / Bm := div_nonneg hB_nn hBm_pos.le
      have hmeas_le : ∀ n : ℕ,
          volume {x : E | Bm ≤ w x} ≤ ENNReal.ofReal ((B / Bm) ^ (2 * χ ^ n)) := fun n ↦ by
        set qn : ℝ := 2 * χ ^ n
        have hqn_pos : 0 < qn := by dsimp only [qn]; positivity
        have hsub_set : {x : E | Bm ≤ w x} ⊆
            {x : E | ENNReal.ofReal Bm ^ qn ≤ ENNReal.ofReal (w x) ^ qn} := fun x hx ↦
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hqn_pos.le
        have hmarkov := mul_meas_ge_le_lintegral₀ (hw_meas_ae.pow_const qn)
          (ENNReal.ofReal Bm ^ qn)
        have hlint_le : (∫⁻ x : E, ENNReal.ofReal (w x) ^ qn) ≤ ENNReal.ofReal B ^ qn := by
          have h := ENNReal.rpow_le_rpow (hLp_unif n) hqn_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hqn_pos.ne', ENNReal.rpow_one] at h
        have hmul_le : ENNReal.ofReal Bm ^ qn * volume {x : E | Bm ≤ w x} ≤
            ENNReal.ofReal B ^ qn :=
          (mul_le_mul_right (measure_mono hsub_set) _).trans (hmarkov.trans hlint_le)
        have hBm_ne0 : ENNReal.ofReal Bm ^ qn ≠ 0 :=
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hBm_pos) ENNReal.ofReal_ne_top).ne'
        have hBm_netop : ENNReal.ofReal Bm ^ qn ≠ ⊤ :=
          (ENNReal.rpow_lt_top_of_nonneg hqn_pos.le ENNReal.ofReal_ne_top).ne
        have hdiv : volume {x : E | Bm ≤ w x} ≤
            (ENNReal.ofReal Bm ^ qn)⁻¹ * ENNReal.ofReal B ^ qn := by
          have h1 : (ENNReal.ofReal Bm ^ qn)⁻¹ *
              (ENNReal.ofReal Bm ^ qn * volume {x : E | Bm ≤ w x}) ≤
              (ENNReal.ofReal Bm ^ qn)⁻¹ * ENNReal.ofReal B ^ qn := by gcongr
          rwa [← mul_assoc, ENNReal.inv_mul_cancel hBm_ne0 hBm_netop, one_mul] at h1
        refine hdiv.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_pos hBm_pos, ENNReal.ofReal_rpow_of_nonneg hB_nn hqn_pos.le,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hBm_pos qn),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hBm_pos.le qn)),
          Real.div_rpow hB_nn hBm_pos.le, div_eq_inv_mul]
      have htend_exp : Tendsto (fun n : ℕ ↦ 2 * χ ^ n) atTop atTop :=
        Filter.Tendsto.const_mul_atTop zero_lt_two (tendsto_pow_atTop_atTop_of_one_lt hχ_gt1)
      have htend_real : Tendsto (fun n : ℕ ↦ (B / Bm) ^ (2 * χ ^ n)) atTop (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one (B / Bm) (by linarith) hratio_lt1).comp htend_exp
      have htend_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((B / Bm) ^ (2 * χ ^ n)))
          atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal htend_real
      exact nonpos_iff_eq_zero.mp
        (ge_of_tendsto htend_enn (Filter.Eventually.of_forall hmeas_le))
    have hunion_null : volume {x : E | B < w x} = 0 := by
      have hsub_union : {x : E | B < w x} ⊆ ⋃ m : ℕ, {x : E | B + ((m : ℝ) + 1)⁻¹ ≤ w x} := by
        intro x (hx : B < w x)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact mem_iUnion.mpr ⟨m, by
          change B + ((m : ℝ) + 1)⁻¹ ≤ w x
          rw [one_div] at hm; linarith⟩
      exact measure_mono_null hsub_union (measure_iUnion_null hgt_null)
    have hle_ae : ∀ᵐ x : E ∂volume, w x ≤ B := by
      rw [ae_iff]
      simpa only [not_le] using hunion_null
    filter_upwards [hw_nn, hle_ae] with x (hx0 : 0 ≤ w x) hxB
    rw [Real.norm_of_nonneg hx0]
    exact hxB
  have hmem_top : MemLp w.toLp ⊤ volume :=
    memLp_top_of_bound (Lp.aestronglyMeasurable w.toLp) B hae_le_B
  refine ⟨hmem_top, ?_⟩
  have hle_ess : eLpNorm w.toLp ⊤ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w.toLp)]
    exact eLpNormEssSup_le_of_ae_bound hae_le_B
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ess
  rwa [ENNReal.toReal_ofReal hB_nn] at hto

end MoserIteration

end TauCeti.RealFracSobolev
