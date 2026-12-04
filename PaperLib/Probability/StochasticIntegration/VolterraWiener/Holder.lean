module

public import PaperLib.Probability.StochasticIntegration.VolterraWiener.Process
public import PaperLib.Probability.StochasticIntegration.VolterraWiener.Supremum
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import PaperLib.Probability.StochasticProcess.Modification

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import TauCeti.Topology.MetricSpace.Holder

/-!
# Kolmogorov Regularity and Hölder Modifications of Volterra Wiener Processes

This module establishes:

1. Explicit all-order Kolmogorov moment bounds (`isKolmogorovProcess_volterraWienerL2`,
   `isAEKolmogorovProcess_volterraWienerL2`) for `volterraWienerL2` on `Set.Icc 0 (T : ℝ)` when `K`
   is `(H, h)`-Hölder and bounded by `M_K` on `[0, T]`.
2. The canonical everywhere-continuous modification `IsPreBrownianReal.volterraWienerHolder` built
   from `IsAEKolmogorovProcess.holderModificationIcc`, which is globally `γ`-Hölder on `[0, T]` for
   every `0 < γ < min h (1 / 2)`, agrees in modification with both `volterraWienerL2` and
   `volterraWienerProcess`, and satisfies an explicit uniform $L^1(P)$ supremum bound depending only
   on `(H, h, M_K, T)`.
3. A `[Nontrivial]` canonical witness on `stdWienerInfinitePi` with `gluedWienerProcess` exercising
   both a `C¹` kernel via `volterraWienerIBP` and a non-`C¹` `(1, 1 / 2)`-Hölder kernel via
   `volterraWienerProcess` and `volterraWienerHolder`.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.volterraVarianceFactor`,
  `ProbabilityTheory.IsPreBrownianReal.volterraKolmogorovConst`,
  `ProbabilityTheory.IsPreBrownianReal.volterraSupBoundConst`: explicit variance, Kolmogorov, and
  supremum constants depending only on `(H, h, M_K, T, p)`.
* `ProbabilityTheory.IsPreBrownianReal.isKolmogorovProcess_volterraWienerL2`,
  `ProbabilityTheory.IsPreBrownianReal.isAEKolmogorovProcess_volterraWienerL2`: explicit
  Kolmogorov regularity parameters `(p, p * min h (1 / 2))` for `volterraWienerL2`.
* `ProbabilityTheory.IsPreBrownianReal.volterraWienerHolder`,
  `ProbabilityTheory.IsPreBrownianReal.continuous_volterraWienerHolder`,
  `ProbabilityTheory.IsPreBrownianReal.memHolder_volterraWienerHolder`,
  `ProbabilityTheory.IsPreBrownianReal.isModification_volterraWienerHolder_volterraWienerL2`,
  `ProbabilityTheory.IsPreBrownianReal.isModification_volterraWienerHolder_volterraWienerProcess`,
  `ProbabilityTheory.IsPreBrownianReal.integrable_sSup_abs_volterraWienerHolder`,
  `ProbabilityTheory.IsPreBrownianReal.integral_sSup_abs_volterraWienerHolder_le`: canonical
  Hölder modification of Volterra Wiener processes and its uniform $L^1(P)$ supremum bound.
* `ProbabilityTheory.exists_volterraWiener_witness`: domain-authentic `[Nontrivial]` witness on
  `stdWienerInfinitePi` with `gluedWienerProcess`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Kolmogorov condition and canonical Hölder modification for Volterra Wiener processes -/

namespace IsPreBrownianReal

section VolterraHolder

/-- Variance factor `T * H² * T^(2h - 2*min(h, 1/2)) + M_K² * T^(1 - 2*min(h, 1/2))` governing the
increment variance of a Volterra Wiener integral with `(H, h)`-Hölder kernel bounded by `M_K` on
`[0, T]`. -/
@[expose] def volterraVarianceFactor (H h M_K : ℝ) (T : ℝ≥0) : ℝ :=
  (T : ℝ) * H ^ 2 * (T : ℝ) ^ (2 * h - 2 * min h (1 / 2)) +
    M_K ^ 2 * (T : ℝ) ^ (1 - 2 * min h (1 / 2))

/-- Definitional expansion of `volterraVarianceFactor`. -/
theorem volterraVarianceFactor_def (H h M_K : ℝ) (T : ℝ≥0) :
    volterraVarianceFactor H h M_K T =
      (T : ℝ) * H ^ 2 * (T : ℝ) ^ (2 * h - 2 * min h (1 / 2)) +
        M_K ^ 2 * (T : ℝ) ^ (1 - 2 * min h (1 / 2)) := rfl

/-- `volterraVarianceFactor H h M_K T` is nonnegative. -/
theorem volterraVarianceFactor_nonneg (H h M_K : ℝ) (T : ℝ≥0) :
    0 ≤ volterraVarianceFactor H h M_K T := by
  rw [volterraVarianceFactor_def]; positivity

/-- When `h < 1 / 2` and `T = 0`, `volterraVarianceFactor` vanishes. -/
theorem volterraVarianceFactor_zero_of_lt (H : ℝ) {h : ℝ} (hh : h < 1 / 2) (M_K : ℝ) :
    volterraVarianceFactor H h M_K 0 = 0 := by
  rw [volterraVarianceFactor_def, NNReal.coe_zero, zero_mul, zero_mul, zero_add,
    min_eq_left hh.le, Real.zero_rpow (by linarith), mul_zero]

/-- Explicit `p`-th moment Kolmogorov constant
`(stdGaussianAbsMoment p * (volterraVarianceFactor H h M_K T) ^ (p / 2)).toNNReal` depending only
on `(H, h, M_K, T, p)`. -/
@[expose] def volterraKolmogorovConst (H h M_K : ℝ) (T : ℝ≥0) (p : ℝ) : ℝ≥0 :=
  (stdGaussianAbsMoment p * (volterraVarianceFactor H h M_K T) ^ (p / 2)).toNNReal

/-- Definitional expansion of `volterraKolmogorovConst`. -/
theorem volterraKolmogorovConst_def (H h M_K : ℝ) (T : ℝ≥0) (p : ℝ) :
    volterraKolmogorovConst H h M_K T p =
      (stdGaussianAbsMoment p * (volterraVarianceFactor H h M_K T) ^ (p / 2)).toNNReal := rfl

/-- Explicit uniform `L¹(P)` supremum bound constant for `volterraWienerHolder`. -/
@[expose] def volterraSupBoundConst (H h M_K : ℝ) (T : ℝ≥0) : ℝ :=
  let p : ℝ := 2 / min h (1 / 2)
  (volterraKolmogorovConst H h M_K T p : ℝ) ^ (1 / p) * (T : ℝ) ^ (2 / p) /
    (1 - (2 : ℝ) ^ (-(1 / p)))

/-- Definitional expansion of `volterraSupBoundConst`. -/
theorem volterraSupBoundConst_def (H h M_K : ℝ) (T : ℝ≥0) :
    volterraSupBoundConst H h M_K T =
      (volterraKolmogorovConst H h M_K T (2 / min h (1 / 2)) : ℝ) ^ (min h (1 / 2) / 2) *
        (T : ℝ) ^ (min h (1 / 2)) / (1 - (2 : ℝ) ^ (-(min h (1 / 2) / 2))) := by
  dsimp only [volterraSupBoundConst]
  have h1 : 1 / (2 / min h (1 / 2)) = min h (1 / 2) / 2 := by rw [one_div_div]
  have h2 : 2 / (2 / min h (1 / 2)) = min h (1 / 2) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self two_ne_zero, mul_one]
  rw [h1, h2]

/-- At horizon `T = 0`, `volterraSupBoundConst H h M_K 0 = 0` for any `h > 0`. -/
@[simp]
theorem volterraSupBoundConst_zero (H : ℝ) {h : ℝ} (hh₀ : 0 < h) (M_K : ℝ) :
    volterraSupBoundConst H h M_K 0 = 0 := by
  have hmin : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  rw [volterraSupBoundConst_def, NNReal.coe_zero, Real.zero_rpow hmin.ne', mul_zero, zero_div]

private lemma norm_volterraWienerL2_sub_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) {x y : ℝ≥0} (hx : x ≤ T) (hy : y ≤ T) :
    ‖hW.volterraWienerL2 K hK x hx - hW.volterraWienerL2 K hK y hy‖ ^ 2 ≤
      volterraVarianceFactor H h M_K T * |(x : ℝ) - y| ^ (2 * min h (1 / 2)) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hy hx (le_of_not_ge hxy)
  rw [hW.norm_volterraWienerL2_sub_sq K hK hx hy, min_eq_left hxy, max_eq_right hxy]
  have hxy_real : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hT_real : (y : ℝ) ≤ T := by exact_mod_cast hy
  have hd_nn : 0 ≤ (y : ℝ) - x := sub_nonneg.mpr hxy_real
  have hd_le_T : (y : ℝ) - x ≤ T := by linarith [x.coe_nonneg]
  have h_abs : |(x : ℝ) - y| = (y : ℝ) - x := by rw [abs_sub_comm, abs_of_nonneg hd_nn]
  rw [h_abs]
  have hK_cont : ContinuousOn K (Icc 0 (T : ℝ)) := fun z hz ↦ by
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    by_cases hH0 : H = 0
    · refine ⟨1, zero_lt_one, fun w hw _ ↦ ?_⟩
      have h0 := hK_hold w hw z hz
      rw [hH0, zero_mul] at h0
      rw [Real.dist_eq, abs_nonpos_iff.mp h0, abs_zero]
      exact hε
    · have hH_pos : 0 < H := lt_of_le_of_ne hH (Ne.symm hH0)
      refine ⟨(ε / H) ^ (1 / h), Real.rpow_pos_of_pos (div_pos hε hH_pos) _, fun w hw hwd ↦ ?_⟩
      rw [Real.dist_eq] at hwd ⊢
      have h0 := hK_hold w hw z hz
      have hpow : |w - z| ^ h < (ε / H) := by
        have h1 := Real.rpow_lt_rpow (abs_nonneg _) hwd hh₀
        rwa [← Real.rpow_mul (div_pos hε hH_pos).le, one_div_mul_cancel hh₀.ne',
          Real.rpow_one] at h1
      calc |K w - K z| ≤ H * |w - z| ^ h := h0
        _ < H * (ε / H) := mul_lt_mul_of_pos_left hpow hH_pos
        _ = ε := mul_div_cancel₀ ε hH_pos.ne'
  have hpiece1 : ∫ s in (0 : ℝ)..x, (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2 ≤
      (x : ℝ) * H ^ 2 * ((y : ℝ) - x) ^ (2 * h) := by
    have hbd : ∀ s ∈ Icc (0 : ℝ) x,
        (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2 ≤ H ^ 2 * ((y : ℝ) - x) ^ (2 * h) := by
      intro s hs
      have hxs : (x : ℝ) - s ∈ Icc 0 (T : ℝ) :=
        ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, (by exact_mod_cast hx : (x : ℝ) ≤ T)]⟩
      have hys : (y : ℝ) - s ∈ Icc 0 (T : ℝ) :=
        ⟨by linarith [hs.2, hxy_real], by linarith [hs.1, hT_real]⟩
      have hdiff_s : |((x : ℝ) - s) - ((y : ℝ) - s)| = (y : ℝ) - x := by
        rw [show ((x : ℝ) - s) - ((y : ℝ) - s) = (x : ℝ) - y by ring]; exact h_abs
      have hK_le := hK_hold _ hxs _ hys
      rw [hdiff_s] at hK_le
      calc (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2
        _ = |K ((x : ℝ) - s) - K ((y : ℝ) - s)| ^ 2 := (sq_abs _).symm
        _ ≤ (H * ((y : ℝ) - x) ^ h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hK_le 2
        _ = H ^ 2 * ((y : ℝ) - x) ^ (2 * h) := by
          rw [mul_pow, ← Real.rpow_natCast (((y : ℝ) - x) ^ h) 2, ← Real.rpow_mul hd_nn,
            Nat.cast_ofNat, mul_comm h 2]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2)
        volume 0 x := by
      have hm1 : MapsTo (fun s : ℝ ↦ (x : ℝ) - s) (Icc 0 (x : ℝ)) (Icc 0 (T : ℝ)) :=
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, (by exact_mod_cast hx : (x : ℝ) ≤ T)]⟩
      have hm2 : MapsTo (fun s : ℝ ↦ (y : ℝ) - s) (Icc 0 (x : ℝ)) (Icc 0 (T : ℝ)) :=
        fun s hs ↦ ⟨by linarith [hs.2, hxy_real], by linarith [hs.1, hT_real]⟩
      exact (((hK_cont.comp (continuous_const.sub continuous_id).continuousOn hm1).sub
        (hK_cont.comp (continuous_const.sub continuous_id).continuousOn hm2)).pow
        2).intervalIntegrable_of_Icc x.coe_nonneg
    calc ∫ s in (0 : ℝ)..x, (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2
      _ ≤ ∫ _ in (0 : ℝ)..x, H ^ 2 * ((y : ℝ) - x) ^ (2 * h) :=
        intervalIntegral.integral_mono_on x.coe_nonneg hint1 intervalIntegrable_const hbd
      _ = (x : ℝ) * H ^ 2 * ((y : ℝ) - x) ^ (2 * h) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hpiece2 : ∫ s in (x : ℝ)..y, K ((y : ℝ) - s) ^ 2 ≤ M_K ^ 2 * ((y : ℝ) - x) := by
    have hbd : ∀ s ∈ Icc (x : ℝ) y, K ((y : ℝ) - s) ^ 2 ≤ M_K ^ 2 := by
      intro s hs
      have hys : (y : ℝ) - s ∈ Icc 0 (T : ℝ) :=
        ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, x.coe_nonneg, hT_real]⟩
      calc K ((y : ℝ) - s) ^ 2 = |K ((y : ℝ) - s)| ^ 2 := (sq_abs _).symm
        _ ≤ M_K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hK_bdd _ hys) 2
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ K ((y : ℝ) - s) ^ 2) volume x y := by
      have hm : MapsTo (fun s : ℝ ↦ (y : ℝ) - s) (Icc (x : ℝ) y) (Icc 0 (T : ℝ)) :=
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, x.coe_nonneg, hT_real]⟩
      exact ((hK_cont.comp (continuous_const.sub continuous_id).continuousOn hm).pow
        2).intervalIntegrable_of_Icc hxy_real
    calc ∫ s in (x : ℝ)..y, K ((y : ℝ) - s) ^ 2
      _ ≤ ∫ _ in (x : ℝ)..y, M_K ^ 2 :=
        intervalIntegral.integral_mono_on hxy_real hint2 intervalIntegrable_const hbd
      _ = M_K ^ 2 * ((y : ℝ) - x) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  let β : ℝ := min h (1 / 2)
  have hβ_pos : 0 < β := lt_min hh₀ (by norm_num)
  have hβ_le_h : 2 * β ≤ 2 * h := by linarith [min_le_left h (1 / 2)]
  have hβ_le_one : 2 * β ≤ 1 := by linarith [min_le_right h (1 / 2)]
  have hx_le_T : (x : ℝ) ≤ T := by exact_mod_cast hx
  have hpow1 : ((y : ℝ) - x) ^ (2 * h) ≤ ((y : ℝ) - x) ^ (2 * β) * (T : ℝ) ^ (2 * h - 2 * β) := by
    rcases hd_nn.eq_or_lt with h0 | hd_pos
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
    · calc ((y : ℝ) - x) ^ (2 * h)
        _ = ((y : ℝ) - x) ^ (2 * β + (2 * h - 2 * β)) := by ring_nf
        _ = ((y : ℝ) - x) ^ (2 * β) * ((y : ℝ) - x) ^ (2 * h - 2 * β) := Real.rpow_add hd_pos _ _
        _ ≤ ((y : ℝ) - x) ^ (2 * β) * (T : ℝ) ^ (2 * h - 2 * β) := by
          gcongr
  have hpow2 : (y : ℝ) - x ≤ ((y : ℝ) - x) ^ (2 * β) * (T : ℝ) ^ (1 - 2 * β) := by
    rcases hd_nn.eq_or_lt with h0 | hd_pos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
    · calc (y : ℝ) - x = ((y : ℝ) - x) ^ (2 * β + (1 - 2 * β)) := by ring_nf; rw [Real.rpow_one]
        _ = ((y : ℝ) - x) ^ (2 * β) * ((y : ℝ) - x) ^ (1 - 2 * β) := Real.rpow_add hd_pos _ _
        _ ≤ ((y : ℝ) - x) ^ (2 * β) * (T : ℝ) ^ (1 - 2 * β) := by
          gcongr
  calc (∫ s in (0 : ℝ)..x, (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2) +
        ∫ s in (x : ℝ)..y, K ((y : ℝ) - s) ^ 2
    _ ≤ (x : ℝ) * H ^ 2 * ((y : ℝ) - x) ^ (2 * h) + M_K ^ 2 * ((y : ℝ) - x) :=
      add_le_add hpiece1 hpiece2
    _ ≤ (T : ℝ) * H ^ 2 * (((y : ℝ) - x) ^ (2 * β) * (T : ℝ) ^ (2 * h - 2 * β)) +
        M_K ^ 2 * (((y : ℝ) - x) ^ (2 * β) * (T : ℝ) ^ (1 - 2 * β)) := by
      gcongr
    _ = volterraVarianceFactor H h M_K T * ((y : ℝ) - x) ^ (2 * β) := by
      rw [volterraVarianceFactor_def]; ring

/-- **All-order Kolmogorov regularity for `volterraWienerL2`**: when `K` is `(H, h)`-Hölder and
bounded by `M_K` on `Icc 0 (T : ℝ)` (`0 ≤ H`, `0 < h`, in particular for `0 < h ≤ 1`), the `L²(P)`
Volterra process `t ↦ ⇑(hW.volterraWienerL2 K hK t.1.toNNReal ...)` on `Icc 0 (T : ℝ)` satisfies
`IsKolmogorovProcess` with parameters `(p, p * min h (1 / 2), volterraKolmogorovConst H h M_K T p)`
for every `p > 0`. -/
theorem isKolmogorovProcess_volterraWienerL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) {p : ℝ} (hp : 0 < p) :
    IsKolmogorovProcess
      (fun t : Icc (0 : ℝ) (T : ℝ) ↦
        ⇑(hW.volterraWienerL2 K hK t.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.2.2)))
      P p (p * min h (1 / 2)) (volterraKolmogorovConst H h M_K T p) := by
  have hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun _ ↦ (Lp.stronglyMeasurable _).measurable) (fun s t ↦ ?_) hp (mul_pos hp hβ_pos)
  let sx : ℝ≥0 := s.1.toNNReal
  let ty : ℝ≥0 := t.1.toNNReal
  have hsx : sx ≤ T := Real.toNNReal_le_iff_le_coe.mpr s.2.2
  have hty : ty ≤ T := Real.toNNReal_le_iff_le_coe.mpr t.2.2
  have hsx_coe : (sx : ℝ) = s.1 := Real.coe_toNNReal s.1 s.2.1
  have hty_coe : (ty : ℝ) = t.1 := Real.coe_toNNReal t.1 t.2.1
  let v : ℝ≥0 :=
    ((∫ u in (0 : ℝ)..(min sx ty : ℝ≥0), (K ((sx : ℝ) - u) - K ((ty : ℝ) - u)) ^ 2) +
      ∫ u in ((min sx ty : ℝ≥0) : ℝ)..(max sx ty : ℝ≥0),
        K (((max sx ty : ℝ≥0) : ℝ) - u) ^ 2).toNNReal
  have hlaw := hW.hasLaw_volterraWienerL2_sub K hK hsx hty
  have hv_eq :
      (v : ℝ) = ‖hW.volterraWienerL2 K hK sx hsx - hW.volterraWienerL2 K hK ty hty‖ ^ 2 := by
    rw [hW.norm_volterraWienerL2_sub_sq K hK hsx hty]
    exact Real.coe_toNNReal _ (add_nonneg
      (intervalIntegral.integral_nonneg (min sx ty).coe_nonneg fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (by exact_mod_cast min_le_max) fun _ _ ↦ sq_nonneg _))
  have hg := hlaw.map_eq ▸ integrable_abs_rpow_gaussianReal v hp.le
  have hint_diff : Integrable (fun ω ↦ |hW.volterraWienerL2 K hK sx hsx ω -
      hW.volterraWienerL2 K hK ty hty ω| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  have hcomp : ∫ ω, |hW.volterraWienerL2 K hK sx hsx ω -
      hW.volterraWienerL2 K hK ty hty ω| ^ p ∂P = ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
  have hmoment :
      ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 v = stdGaussianAbsMoment p * (v : ℝ) ^ (p / 2) := by
    by_cases hv : v = 0
    · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
        NNReal.coe_zero, Real.zero_rpow (by positivity), mul_zero]
    · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
        rw [gaussianReal_map_const_mul]; congr 1
        · ring
        · ext; simp [Real.sq_sqrt v.coe_nonneg]
      rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
          fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p :=
        funext fun x ↦ by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
            (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul v.coe_nonneg,
            show 1 / 2 * p = p / 2 by ring]
      rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]
  have hv_le : (v : ℝ) ≤ volterraVarianceFactor H h M_K T * |s.1 - t.1| ^ (2 * min h (1 / 2)) := by
    rw [hv_eq, ← hsx_coe, ← hty_coe]
    exact hW.norm_volterraWienerL2_sub_sq_le K hK hH hh₀ hK_hold hK_bdd hsx hty
  have hreal_le : ∫ ω, |hW.volterraWienerL2 K hK sx hsx ω -
      hW.volterraWienerL2 K hK ty hty ω| ^ p ∂P ≤
      stdGaussianAbsMoment p * (volterraVarianceFactor H h M_K T) ^ (p / 2) *
        |s.1 - t.1| ^ (p * min h (1 / 2)) := by
    rw [hcomp, hmoment]
    calc stdGaussianAbsMoment p * (v : ℝ) ^ (p / 2)
      _ ≤ stdGaussianAbsMoment p *
            (volterraVarianceFactor H h M_K T * |s.1 - t.1| ^ (2 * min h (1 / 2))) ^ (p / 2) := by
        gcongr
        exact stdGaussianAbsMoment_nonneg p
      _ = stdGaussianAbsMoment p * (volterraVarianceFactor H h M_K T) ^ (p / 2) *
            |s.1 - t.1| ^ (p * min h (1 / 2)) := by
        rw [Real.mul_rpow (volterraVarianceFactor_nonneg H h M_K T) (by positivity),
          ← Real.rpow_mul (abs_nonneg _),
          show 2 * min h (1 / 2) * (p / 2) = p * min h (1 / 2) by ring, mul_assoc]
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_diff
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  calc ∫⁻ ω, edist (hW.volterraWienerL2 K hK sx hsx ω) (hW.volterraWienerL2 K hK ty hty ω) ^ p ∂P
    _ = ∫⁻ ω, ENNReal.ofReal (|hW.volterraWienerL2 K hK sx hsx ω -
          hW.volterraWienerL2 K hK ty hty ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ ω, |hW.volterraWienerL2 K hK sx hsx ω -
          hW.volterraWienerL2 K hK ty hty ω| ^ p ∂P) := hlint.symm
    _ ≤ ENNReal.ofReal (stdGaussianAbsMoment p * (volterraVarianceFactor H h M_K T) ^ (p / 2) *
          |s.1 - t.1| ^ (p * min h (1 / 2))) := ENNReal.ofReal_le_ofReal hreal_le
    _ = (volterraKolmogorovConst H h M_K T p : ℝ≥0∞) * edist s t ^ (p * min h (1 / 2)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (stdGaussianAbsMoment_nonneg p)
          (Real.rpow_nonneg (volterraVarianceFactor_nonneg H h M_K T) _)),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        ← Real.dist_eq, ← Subtype.dist_eq, ← edist_dist]
      simp [volterraKolmogorovConst_def, ENNReal.ofReal]

/-- Almost-everywhere Kolmogorov property for `volterraWienerL2` on `Icc 0 (T : ℝ)` with explicit
constant `volterraKolmogorovConst H h M_K T p`. -/
theorem isAEKolmogorovProcess_volterraWienerL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess
      (fun t : Icc (0 : ℝ) (T : ℝ) ↦
        ⇑(hW.volterraWienerL2 K hK t.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.2.2)))
      P p (p * min h (1 / 2)) (volterraKolmogorovConst H h M_K T p) :=
  (hW.isKolmogorovProcess_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd hp).IsAEKolmogorovProcess

private lemma volterraHolderStage_q_gt_one {h : ℝ} (hh₀ : 0 < h) (m : ℕ) :
    1 < (m + 2 : ℝ) / min h (1 / 2) * min h (1 / 2) := by
  have hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  rw [div_mul_cancel₀ _ hβ_pos.ne']
  exact_mod_cast (by omega : 1 < m + 2)

private noncomputable def volterraHolderStage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (m : ℕ) : Icc (0 : ℝ) (T : ℝ) → Ω → ℝ :=
  let hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  let hX := hW.isAEKolmogorovProcess_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd
    (div_pos (by positivity : (0 : ℝ) < (m + 2 : ℝ)) hβ_pos)
  hX.holderModificationIcc T.coe_nonneg (volterraHolderStage_q_gt_one hh₀ m)

private lemma volterraHolderStage_isModification {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (m : ℕ) :
    IsModification P
      (fun t : Icc (0 : ℝ) (T : ℝ) ↦
        ⇑(hW.volterraWienerL2 K hK t.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.2.2)))
      (hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m) :=
  let hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  let hX := hW.isAEKolmogorovProcess_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd
    (div_pos (by positivity : (0 : ℝ) < (m + 2 : ℝ)) hβ_pos)
  IsAEKolmogorovProcess.isModification_holderModificationIcc T.coe_nonneg hX
    (volterraHolderStage_q_gt_one hh₀ m)

private lemma volterraHolderStage_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (m : ℕ) (ω : Ω) :
    Continuous (hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m · ω) :=
  let hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  let hX := hW.isAEKolmogorovProcess_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd
    (div_pos (by positivity : (0 : ℝ) < (m + 2 : ℝ)) hβ_pos)
  IsAEKolmogorovProcess.continuous_holderModificationIcc T.coe_nonneg hX
    (volterraHolderStage_q_gt_one hh₀ m) ω

private lemma volterraHolderStage_memHolder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (m : ℕ) (ω : Ω) {γ : ℝ≥0}
    (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (m + 1 : ℝ) / (m + 2 : ℝ) * min h (1 / 2)) :
    MemHolder γ (hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m · ω) := by
  have hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  let hX := hW.isAEKolmogorovProcess_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd
    (div_pos (by positivity : (0 : ℝ) < (m + 2 : ℝ)) hβ_pos)
  have hq : ((m + 2 : ℝ) / min h (1 / 2) * min h (1 / 2) - 1) /
      ((m + 2 : ℝ) / min h (1 / 2)) = (m + 1 : ℝ) / (m + 2 : ℝ) * min h (1 / 2) := by
    field_simp [hβ_pos.ne']
    ring
  exact IsAEKolmogorovProcess.memHolder_holderModificationIcc T.coe_nonneg hX
    (volterraHolderStage_q_gt_one hh₀ m) ω hγ₀ (hq ▸ hγ)

/-- Canonical everywhere-continuous modification of `volterraWienerL2` (and `volterraWienerProcess`)
on `Set.Icc 0 (T : ℝ)` for an `(H, h)`-Hölder kernel `K` bounded by `M_K`, spliced across the
Kolmogorov–Chentsov interval modifications `holderModificationIcc` so that every sample path is
`γ`-Hölder for all `0 < γ < min h (1 / 2)`. -/
def volterraWienerHolder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (t : Icc (0 : ℝ) (T : ℝ)) (ω : Ω) : ℝ := by
  classical
  exact if ∀ m : ℕ, ∀ s : Icc (0 : ℝ) (T : ℝ),
      hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd 0 s ω =
        hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m s ω then
    hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd 0 t ω
  else 0

private lemma ae_good_volterraWienerHolder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s : Icc (0 : ℝ) (T : ℝ),
      hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd 0 s ω =
        hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m s ω :=
  ae_all_iff.mpr fun m ↦
    ((hW.volterraHolderStage_isModification K hK hH hh₀ hK_hold hK_bdd 0).symm.trans
      (hW.volterraHolderStage_isModification K hK hH hh₀ hK_hold
        hK_bdd m)).indistinguishable_of_continuous
      (.of_forall (hW.volterraHolderStage_continuous K hK hH hh₀ hK_hold hK_bdd 0))
      (.of_forall (hW.volterraHolderStage_continuous K hK hH hh₀ hK_hold hK_bdd m))

/-- Every sample path of `volterraWienerHolder` is continuous on `Set.Icc 0 (T : ℝ)`. -/
theorem continuous_volterraWienerHolder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (ω : Ω) :
    Continuous (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd · ω) := by
  classical
  by_cases hgood : ∀ m : ℕ, ∀ s : Icc (0 : ℝ) (T : ℝ),
      hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd 0 s ω =
        hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m s ω
  · have heq : (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd · ω) =
        (hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd 0 · ω) := by
      ext t; dsimp only [volterraWienerHolder]; simp only [eq_true hgood, ↓reduceIte]
    rw [heq]
    exact hW.volterraHolderStage_continuous K hK hH hh₀ hK_hold hK_bdd 0 ω
  · have heq : (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd · ω) = fun _ ↦ 0 := by
      ext t; dsimp only [volterraWienerHolder]; simp only [eq_false hgood, ↓reduceIte]
    rw [heq]
    exact continuous_const

/-- Every sample path of `volterraWienerHolder` is globally `γ`-Hölder on `Set.Icc 0 (T : ℝ)` for
every `0 < (γ : ℝ) < min h (1 / 2)`. -/
theorem memHolder_volterraWienerHolder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) (ω : Ω) {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ))
    (hγ : (γ : ℝ) < min h (1 / 2)) :
    MemHolder γ (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd · ω) := by
  classical
  by_cases hgood : ∀ m : ℕ, ∀ s : Icc (0 : ℝ) (T : ℝ),
      hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd 0 s ω =
        hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m s ω
  · have hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
    have hgap : 0 < min h (1 / 2) - (γ : ℝ) := sub_pos.mpr hγ
    obtain ⟨m, hm⟩ := exists_nat_gt (min h (1 / 2) / (min h (1 / 2) - (γ : ℝ)))
    have hm_pos : 0 < (m : ℝ) + 2 := by positivity
    have hm1 : min h (1 / 2) < (m : ℝ) * (min h (1 / 2) - (γ : ℝ)) := (div_lt_iff₀ hgap).mp hm
    have hγm : (γ : ℝ) < (m + 1 : ℝ) / (m + 2 : ℝ) * min h (1 / 2) := by
      have h1 : (γ : ℝ) * ((m : ℝ) + 2) < ((m : ℝ) + 1) * min h (1 / 2) := by nlinarith
      rw [div_mul_eq_mul_div, lt_div_iff₀ hm_pos]
      exact h1
    have heq : (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd · ω) =
        (hW.volterraHolderStage K hK hH hh₀ hK_hold hK_bdd m · ω) := by
      ext t
      dsimp only [volterraWienerHolder]
      simp only [eq_true hgood, ↓reduceIte]
      exact hgood m t
    rw [heq]
    exact hW.volterraHolderStage_memHolder K hK hH hh₀ hK_hold hK_bdd m ω hγ₀ hγm
  · have heq : (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd · ω) = fun _ ↦ 0 := by
      ext t; dsimp only [volterraWienerHolder]; simp only [eq_false hgood, ↓reduceIte]
    rw [heq]
    exact memHolder_const'

/-- `volterraWienerHolder` is a `P`-modification of `volterraWienerL2` on `Set.Icc 0 (T : ℝ)`. -/
theorem isModification_volterraWienerHolder_volterraWienerL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) :
    IsModification P
      (fun t : Icc (0 : ℝ) (T : ℝ) ↦
        ⇑(hW.volterraWienerL2 K hK t.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.2.2)))
      (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd) := by
  classical
  intro t
  filter_upwards [hW.volterraHolderStage_isModification K hK hH hh₀ hK_hold hK_bdd 0 t,
    hW.ae_good_volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd] with ω hω0 hgood
  dsimp only [volterraWienerHolder]
  simpa only [eq_true hgood, ↓reduceIte] using hω0

/-- `volterraWienerHolder` is a `P`-modification of `volterraWienerProcess` restricted to
`Set.Icc 0 (T : ℝ)` whenever `W` has everywhere continuous sample paths. -/
theorem isModification_volterraWienerHolder_volterraWienerProcess {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) :
    IsModification P
      (fun t : Icc (0 : ℝ) (T : ℝ) ↦ volterraWienerProcess K hK W t.1.toNNReal)
      (hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd) := by
  intro t
  exact (volterraWienerProcess_ae_eq_volterraWienerL2 hW hW_cont K hK
    (Real.toNNReal_le_iff_le_coe.mpr t.2.2)).trans
    (hW.isModification_volterraWienerHolder_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd t)

private lemma integrable_and_integral_sSup_abs_volterraWienerHolder {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {T : ℝ≥0} (K : ℝ → ℝ) (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ))))
    {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) :
    Integrable (fun ω ↦ sSup ((fun t ↦
        |hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd t ω|) '' Set.univ)) P ∧
      ∫ ω, sSup ((fun t ↦
          |hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd t ω|) '' Set.univ) ∂P ≤
        volterraSupBoundConst H h M_K T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y := hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd
  let p₀ : ℝ := 2 / min h (1 / 2)
  have hβ_pos : 0 < min h (1 / 2) := lt_min hh₀ (by norm_num)
  have hβ_le : min h (1 / 2) ≤ 1 / 2 := min_le_right h (1 / 2)
  have hp₀_ge : 1 ≤ p₀ := by
    dsimp only [p₀]
    rw [le_div_iff₀ hβ_pos]
    linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hq₀_eq : p₀ * min h (1 / 2) = 2 := div_mul_cancel₀ 2 hβ_pos.ne'
  have hY_kol : IsAEKolmogorovProcess Y P p₀ 2 (volterraKolmogorovConst H h M_K T p₀) := by
    have hL2 := hW.isAEKolmogorovProcess_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd hp₀_pos
    rw [hq₀_eq] at hL2
    exact hL2.congr
      (hW.isModification_volterraWienerHolder_volterraWienerL2 K hK hH hh₀ hK_hold hK_bdd)
  have h0_norm : hW.volterraWienerL2 K hK (0 : ℝ).toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr T.coe_nonneg) = 0 := by
    apply norm_eq_zero.mp
    have hsq : ‖hW.volterraWienerL2 K hK (0 : ℝ).toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr T.coe_nonneg)‖ ^ 2 = 0 := by
      rw [hW.norm_volterraWienerL2_sq, Real.coe_toNNReal 0 le_rfl, intervalIntegral.integral_same]
    exact sq_eq_zero_iff.mp hsq
  have hY0_ae : Y ⟨0, le_rfl, T.coe_nonneg⟩ =ᵐ[P] 0 := by
    have hmod := (hW.isModification_volterraWienerHolder_volterraWienerL2
      K hK hH hh₀ hK_hold hK_bdd ⟨0, le_rfl, T.coe_nonneg⟩).symm
    filter_upwards [hmod, Lp.coeFn_zero ℝ 2 P] with ω hω hz
    dsimp only [Y]
    rw [hω, h0_norm, hz, Pi.zero_apply]
  have hY0_int : Integrable (Y ⟨0, le_rfl, T.coe_nonneg⟩) P :=
    (integrable_zero _ _ _).congr hY0_ae.symm
  have hY0_abs_int : ∫ ω, |Y ⟨0, le_rfl, T.coe_nonneg⟩ ω| ∂P = 0 := by
    rw [integral_congr_ae (hY0_ae.mono fun ω hω ↦ by
      dsimp only [Pi.zero_apply] at hω; rw [hω, abs_zero]), integral_zero]
  have hint := integrable_sSup_abs_of_isAEKolmogorovProcess T.coe_nonneg hY_kol hp₀_ge one_lt_two
    (hW.continuous_volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd) hY0_int
  have hbd := integral_sSup_abs_le_of_isAEKolmogorovProcess T.coe_nonneg hY_kol hp₀_ge one_lt_two
    (hW.continuous_volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd) hY0_int
  rw [hY0_abs_int, zero_add, sub_zero, show ((2 : ℝ) - 1) / p₀ = 1 / p₀ by ring] at hbd
  exact ⟨hint, hbd⟩

/-- The pathwise supremum `ω ↦ sSup ((fun t ↦ |volterraWienerHolder ... t ω|) '' Set.univ)` is
`P`-integrable. -/
theorem integrable_sSup_abs_volterraWienerHolder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) :
    Integrable (fun ω ↦ sSup ((fun t ↦
        |hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd t ω|) '' Set.univ)) P :=
  (hW.integrable_and_integral_sSup_abs_volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd).1

/-- **Uniform $L^1(P)$ supremum bound** for `volterraWienerHolder`:
`∫ ω, sSup ((fun t ↦ |volterraWienerHolder ... t ω|) '' Set.univ) ∂P ≤`
`volterraSupBoundConst H h M_K T`. -/
theorem integral_sSup_abs_volterraWienerHolder_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {H h M_K : ℝ} (hH : 0 ≤ H) (hh₀ : 0 < h)
    (hK_hold : ∀ s ∈ Icc 0 (T : ℝ), ∀ u ∈ Icc 0 (T : ℝ), |K s - K u| ≤ H * |s - u| ^ h)
    (hK_bdd : ∀ s ∈ Icc 0 (T : ℝ), |K s| ≤ M_K) :
    ∫ ω, sSup ((fun t ↦
        |hW.volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd t ω|) '' Set.univ) ∂P ≤
      volterraSupBoundConst H h M_K T :=
  (hW.integrable_and_integral_sSup_abs_volterraWienerHolder K hK hH hh₀ hK_hold hK_bdd).2

end VolterraHolder

end IsPreBrownianReal

/-! ### Domain-authentic `[Nontrivial]` witness on `stdWienerInfinitePi` -/

section Witness

/-- **Active `[Nontrivial]` witness on `stdWienerInfinitePi` with `gluedWienerProcess`**:
1. Over `[0, 1]`, the non-`C¹`, `(1, 1 / 2)`-Hölder kernel `K₀(s) = √(max s 0)` yields a
   progressively measurable Volterra process `volterraWienerProcess K₀ hK₀ gluedWienerProcess` with
   nondegenerate variance `1 / 2 > 0` at `t = 1`, together with an everywhere continuous
   `(1 / 3)`-Hölder modification `Y₀` obeying the uniform `L¹` supremum bound
   `≤ volterraSupBoundConst 1 (1 / 2) 1 1`.
2. The `C¹` non-constant kernel `K₁(s) = 1 + s` yields a progressively measurable pathwise IBP
   process `volterraWienerIBP K₁ gluedWienerProcess` matching `gaussianReal 0 (7 / 3)` at
   `t = 1`. -/
theorem exists_volterraWiener_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (ℱ : Filtration ℝ≥0 inferInstance)
        (K₀ : ℝ → ℝ) (hK₀ : MemLp K₀ 2 (volume.restrict (Ioc 0 ((1 : ℝ≥0) : ℝ))))
        (Y₀ : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) → (ℕ → C(unitInterval, ℝ)) → ℝ)
        (K₁ : ℝ → ℝ) (hK₁ : MemLp K₁ 2 (volume.restrict (Ioc 0 ((1 : ℝ≥0) : ℝ)))),
        IsProgressive ℱ (volterraWienerProcess K₀ (T := 1) hK₀ gluedWienerProcess) ∧
        ‖isPreBrownianReal_gluedWienerProcess.volterraWienerL2 K₀ hK₀ 1 le_rfl‖ ^ 2 = 1 / 2 ∧
        HasLaw (isPreBrownianReal_gluedWienerProcess.volterraWienerL2 K₀ hK₀ 1 le_rfl)
          (gaussianReal 0 (1 / 2)) stdWienerInfinitePi ∧
        (∀ ω, Continuous (Y₀ · ω)) ∧
        (∀ ω, MemHolder (1 / 3 : ℝ≥0) (Y₀ · ω)) ∧
        IsModification stdWienerInfinitePi
          (fun t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) ↦
            volterraWienerProcess K₀ (T := 1) hK₀ gluedWienerProcess t.1.toNNReal)
          Y₀ ∧
        Integrable (fun ω ↦ sSup ((fun t ↦ |Y₀ t ω|) '' Set.univ)) stdWienerInfinitePi ∧
        ∫ ω, sSup ((fun t ↦ |Y₀ t ω|) '' Set.univ) ∂stdWienerInfinitePi ≤
          IsPreBrownianReal.volterraSupBoundConst 1 (1 / 2) 1 1 ∧
        IsProgressive ℱ (volterraWienerIBP K₁ gluedWienerProcess) ∧
        volterraWienerIBP K₁ gluedWienerProcess 1 =ᵐ[stdWienerInfinitePi]
          isPreBrownianReal_gluedWienerProcess.volterraWienerL2 K₁ hK₁ 1 le_rfl ∧
        ‖isPreBrownianReal_gluedWienerProcess.volterraWienerL2 K₁ hK₁ 1 le_rfl‖ ^ 2 = 7 / 3 ∧
        HasLaw (volterraWienerIBP K₁ gluedWienerProcess 1)
          (gaussianReal 0 (7 / 3)) stdWienerInfinitePi := by
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) := by
    refine ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1, fun heq ↦ ?_⟩
    exact zero_ne_one (DFunLike.congr_fun (congrFun heq 0) 0)
  refine ⟨hnt, ?_⟩
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas
  have hW_filt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hW := isPreBrownianReal_gluedWienerProcess
  let K₀ : ℝ → ℝ := fun s ↦ Real.sqrt (max s 0)
  have hK₀_cont : Continuous K₀ := Continuous.sqrt (continuous_id.max continuous_const)
  have hK₀_mem : MemLp K₀ 2 (volume.restrict (Ioc 0 ((1 : ℝ≥0) : ℝ))) :=
    memLp_restrict_Ioc_of_continuousOn 1 hK₀_cont.continuousOn
  have hK₀_hold : ∀ s ∈ Icc 0 ((1 : ℝ≥0) : ℝ), ∀ u ∈ Icc 0 ((1 : ℝ≥0) : ℝ),
      |K₀ s - K₀ u| ≤ 1 * |s - u| ^ (1 / 2 : ℝ) := by
    intro s hs u hu
    have hhw := TauCeti.holderWith_norm_rpow (E := ℝ) (α := 1 / 2) (by norm_num)
    have hdist := hhw.dist_le s u
    have hs_eq : K₀ s = ‖s‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      dsimp only [K₀]
      rw [max_eq_left hs.1, Real.sqrt_eq_rpow, Real.norm_of_nonneg hs.1]
      norm_num
    have hu_eq : K₀ u = ‖u‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      dsimp only [K₀]
      rw [max_eq_left hu.1, Real.sqrt_eq_rpow, Real.norm_of_nonneg hu.1]
      norm_num
    simpa [hs_eq, hu_eq, Real.dist_eq] using hdist
  have hK₀_bdd : ∀ s ∈ Icc 0 ((1 : ℝ≥0) : ℝ), |K₀ s| ≤ 1 := fun s hs ↦ by
    dsimp only [K₀]
    rw [max_eq_left hs.1, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hs.2
  let Y₀ := hW.volterraWienerHolder K₀ (T := 1) hK₀_mem (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num)
    hK₀_hold hK₀_bdd
  let K₁ : ℝ → ℝ := fun s ↦ 1 + s
  have hK₁_diff : ContDiff ℝ 1 K₁ := contDiff_const.add contDiff_id
  have hK₁_mem : MemLp K₁ 2 (volume.restrict (Ioc 0 ((1 : ℝ≥0) : ℝ))) :=
    memLp_restrict_Ioc_of_continuousOn 1 hK₁_diff.continuous.continuousOn
  have hvar₀ : ‖hW.volterraWienerL2 K₀ (T := 1) hK₀_mem 1 le_rfl‖ ^ 2 = 1 / 2 := by
    rw [hW.norm_volterraWienerL2_sq]
    have heq : ∫ s in (0 : ℝ)..1, K₀ s ^ 2 = ∫ s in (0 : ℝ)..1, s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      dsimp only [K₀]
      rw [max_eq_left hs.1, Real.sq_sqrt hs.1]
    rw [NNReal.coe_one, heq, integral_id]
    norm_num
  have hvar₁ : ‖hW.volterraWienerL2 K₁ (T := 1) hK₁_mem 1 le_rfl‖ ^ 2 = 7 / 3 := by
    rw [hW.norm_volterraWienerL2_sq]
    have heq : ∫ s in (0 : ℝ)..(1 : ℝ), K₁ s ^ 2 =
        ∫ s in (0 : ℝ)..1, (1 + 2 * s + s ^ 2) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [K₁]; ring
    rw [NNReal.coe_one, heq,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  have hlaw₀ : HasLaw (hW.volterraWienerL2 K₀ (T := 1) hK₀_mem 1 le_rfl)
      (gaussianReal 0 (1 / 2)) stdWienerInfinitePi := by
    have hl := hW.hasLaw_volterraWienerL2 K₀ (T := 1) hK₀_mem 1 le_rfl
    have hnn : (∫ s in (0 : ℝ)..(1 : ℝ≥0), K₀ s ^ 2).toNNReal = (1 / 2 : ℝ≥0) := by
      ext
      rw [← hW.norm_volterraWienerL2_sq K₀ hK₀_mem 1 le_rfl, hvar₀,
        Real.coe_toNNReal _ (by norm_num)]
      norm_num
    rwa [hnn] at hl
  have hibp_ae : volterraWienerIBP K₁ gluedWienerProcess 1 =ᵐ[stdWienerInfinitePi]
      hW.volterraWienerL2 K₁ (T := 1) hK₁_mem 1 le_rfl :=
    volterraWienerIBP_ae_eq_volterraWienerL2 hW continuous_gluedWienerProcess hK₁_diff hK₁_mem
      le_rfl
  have hlaw₁ : HasLaw (volterraWienerIBP K₁ gluedWienerProcess 1)
      (gaussianReal 0 (7 / 3)) stdWienerInfinitePi := by
    have hl := hW.hasLaw_volterraWienerL2 K₁ (T := 1) hK₁_mem 1 le_rfl
    have hnn : (∫ s in (0 : ℝ)..(1 : ℝ≥0), K₁ s ^ 2).toNNReal = (7 / 3 : ℝ≥0) := by
      ext
      rw [← hW.norm_volterraWienerL2_sq K₁ hK₁_mem 1 le_rfl, hvar₁,
        Real.coe_toNNReal _ (by norm_num)]
      norm_num
    rw [hnn] at hl
    exact hl.congr hibp_ae
  refine ⟨ℱ, K₀, hK₀_mem, Y₀, K₁, hK₁_mem,
    isProgressive_volterraWienerProcess K₀ (T := 1) hK₀_mem hW_filt.adapted
      continuous_gluedWienerProcess,
    hvar₀, hlaw₀,
    hW.continuous_volterraWienerHolder K₀ (T := 1) hK₀_mem (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num)
      hK₀_hold hK₀_bdd,
    fun ω ↦ hW.memHolder_volterraWienerHolder K₀ (T := 1) hK₀_mem (zero_le_one : (0 : ℝ) ≤ 1)
      (by norm_num) hK₀_hold hK₀_bdd ω (by norm_num) (by norm_num),
    hW.isModification_volterraWienerHolder_volterraWienerProcess continuous_gluedWienerProcess
      K₀ (T := 1) hK₀_mem (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num) hK₀_hold hK₀_bdd,
    hW.integrable_sSup_abs_volterraWienerHolder K₀ (T := 1) hK₀_mem (zero_le_one : (0 : ℝ) ≤ 1)
      (by norm_num) hK₀_hold hK₀_bdd,
    hW.integral_sSup_abs_volterraWienerHolder_le K₀ (T := 1) hK₀_mem (zero_le_one : (0 : ℝ) ≤ 1)
      (by norm_num) hK₀_hold hK₀_bdd,
    isProgressive_volterraWienerIBP hK₁_diff hW_filt.adapted continuous_gluedWienerProcess,
    hibp_ae, hvar₁, hlaw₁⟩

end Witness

end ProbabilityTheory
