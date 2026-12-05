/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.OrliczCalderon
public import PaperLib.Analysis.Interpolation.SteinInterpolation

import PaperLib.Analysis.Interpolation.OrliczStein
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Witnesses for Voigt's Orlicz–Stein Complex Interpolation Theorem

Nontrivial positive diagonal-multiplier witness on `(ℕ, Measure.count)` for
`orliczStein_clm_rpow_eLuxemburgNorm_le`, and two-atom sharpness counterexamples showing that
neither Calderón–Lozanovskii product domination (`SatisfiesOrliczYoungDomination`) nor
constant-`1` Orlicz–Stein interpolation holds in general with factor `1`. All results are proved
under standard Lean axioms.

## Main declarations

* `Interpolation.steinCountMultiplierCLM_orlicz_eLpNorm_le`
* `MeasureTheory.exists_twoAtom_luxemburgNorm_interpNFunction_gt_one`
* `MeasureTheory.not_satisfiesOrliczYoungDomination_sq_add_pow_ten`
* `MeasureTheory.exists_not_satisfiesOrliczYoungDomination`
* `Interpolation.exists_twoAtom_orliczStein_const_one_fails`
-/

public noncomputable section

open MeasureTheory Filter Set Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Interpolation

open TauCeti (steinCountMultiplierCLM steinCountMultiplierCLM_apply_of_nonneg
  steinCountMultiplier_def orliczStein_clm_rpow_eLuxemburgNorm_le)

private lemma tendstoUniformlyOn_count_inner (u v : Lp ℂ 2 (Measure.count : Measure ℕ))
    {S : Set ℂ} (hS : ∀ z ∈ S, 0 ≤ z.re) :
    TendstoUniformlyOn (fun (s : Finset ℕ) (z : ℂ) ↦
        ∑ n ∈ s, starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n))
      (fun z ↦ ⟪v, steinCountMultiplierCLM z u⟫_ℂ) atTop S := by
  have hsum : Summable (fun n : ℕ ↦ ‖v n‖ * ‖u n‖) :=
    (integrable_count_iff (f := fun n ↦ ⟪v n, u n⟫_ℂ).1 (L2.integrable_inner v u)).congr
      fun n ↦ by simp [mul_comm]
  refine (tendstoUniformlyOn_tsum hsum fun n z hz ↦ ?_).congr_right fun z hz ↦ ?_
  · rw [norm_mul, Complex.norm_conj, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.2 (Nat.succ_pos n)) (neg_nonpos.2 (hS z hz))
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_eq
      (one_mul _)) (norm_nonneg _)
  · rw [L2.inner_def, MeasureTheory.integral_countable (L2.integrable_inner _ _)]
    refine (tsum_congr fun n ↦ ?_).symm
    rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      steinCountMultiplierCLM_apply_of_nonneg (hS z hz), steinCountMultiplier_def,
      RCLike.inner_apply, mul_comm]

/-- Positive witness on `(ℕ, Measure.count)`: `orliczStein_clm_rpow_eLuxemburgNorm_le` yields the
sharp factor-`1` Orlicz bound at `interpNFunction (|·|^2) (|·|^4) (1 / 2)` for
`steinCountMultiplierCLM`. -/
theorem steinCountMultiplierCLM_orlicz_eLpNorm_le (f : Lp ℂ 2 (Measure.count : Measure ℕ)) :
    eLuxemburgNorm (toYoungFunction (interpNFunction (fun s : ℝ ↦ |s| ^ (2 : ℝ))
        (fun s : ℝ ↦ |s| ^ (4 : ℝ)) (1 / 2))) (steinCountMultiplierCLM (1 / 2 : ℝ) f)
        Measure.count ≤
      eLuxemburgNorm (toYoungFunction (interpNFunction (fun s : ℝ ↦ |s| ^ (2 : ℝ))
        (fun s : ℝ ↦ |s| ^ (4 : ℝ)) (1 / 2))) f Measure.count := by
  have hterm : ∀ (u v : Lp ℂ 2 (Measure.count : Measure ℕ)) (n : ℕ), Differentiable ℂ fun z : ℂ ↦
      starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n) := fun u v n ↦
    ((differentiable_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)))).mul_const (u n)).const_mul _
  have hbd : ∀ {z : ℂ}, 0 ≤ z.re → ∀ (u : Lp ℂ 2 (Measure.count : Measure ℕ)) (n : ℕ),
      ‖steinCountMultiplierCLM z u n‖ ≤ ‖u n‖ := fun hz u n ↦ by
    rw [steinCountMultiplierCLM_apply_of_nonneg hz, steinCountMultiplier_def, norm_mul,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.2 (Nat.succ_pos n)) (neg_nonpos.2 hz))
  simpa using orliczStein_clm_rpow_eLuxemburgNorm_le (μ := Measure.count) (ν := Measure.count)
    (p₀ := 2) (p₁ := 4) (q₀ := 2) (q₁ := 4) (θ := 1 / 2)
    one_lt_two (by norm_num) one_lt_two (by norm_num) ⟨by norm_num, by norm_num⟩
    steinCountMultiplierCLM zero_le_one le_rfl zero_le_one zero_le_one
    (fun u v ↦ (tendstoUniformlyOn_count_inner u v (S := verticalClosedStrip 0 1)
      fun _ hz ↦ hz.1).continuousOn (Eventually.of_forall fun _ ↦ (Differentiable.fun_sum
        fun n _ ↦ hterm u v n).continuous.continuousOn).frequently)
    (fun u v ↦ (tendstoUniformlyOn_count_inner u v (S := verticalStrip 0 1)
      fun _ hz ↦ hz.1.le).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_sum fun n _ ↦
          (hterm u v n).differentiableOn) (isOpen_Ioo.preimage Complex.continuous_re))
    (fun z hz ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable (hbd hz.1 u)))
    (fun t u ↦ by
      rw [eLuxemburgNorm_rpow_eq_eLpNorm one_le_two (Lp.aestronglyMeasurable _),
        eLuxemburgNorm_rpow_eq_eLpNorm one_le_two (Lp.aestronglyMeasurable _), ENNReal.ofReal_one,
        one_mul]
      exact eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable (hbd (by simp) u))
    (fun t u ↦ by
      rw [eLuxemburgNorm_rpow_eq_eLpNorm (by norm_num) (Lp.aestronglyMeasurable _),
        eLuxemburgNorm_rpow_eq_eLpNorm (by norm_num) (Lp.aestronglyMeasurable _),
        ENNReal.ofReal_one, one_mul]
      exact eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable (hbd (by simp) u)) f

end Interpolation

namespace MeasureTheory

private def sharpPhi0 (t : ℝ) : ℝ := |t| ^ (2 : ℝ) + 100 * |t| ^ (10 : ℝ)

private def sharpPhi1 (t : ℝ) : ℝ := |t| ^ (4 : ℝ)

private lemma isNFunction_sharpPhi0 : IsNFunction sharpPhi0 :=
  (isNFunction_rpow one_lt_two).add ((isNFunction_rpow (by norm_num)).const_mul (by norm_num))

private lemma isNFunction_sharpPhi1 : IsNFunction sharpPhi1 := isNFunction_rpow (by norm_num)

private lemma sharpPhi0_eval {t : ℝ} (ht : 0 ≤ t) : sharpPhi0 t = t ^ 2 + 100 * t ^ 10 := by
  simp only [sharpPhi0, abs_of_nonneg ht, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma sharpPhi1_eval {t : ℝ} (ht : 0 ≤ t) : sharpPhi1 t = t ^ 4 := by
  simp only [sharpPhi1, abs_of_nonneg ht, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma twoAtom_sharp_witness_data :
    let g0 : Bool → ℂ := fun b ↦ if b = true then ((29 / 50 : ℝ) : ℂ) else ((11 / 25 : ℝ) : ℂ)
    let g1 : Bool → ℂ := fun b ↦ if b = true then ((49 / 50 : ℝ) : ℂ) else ((13 / 25 : ℝ) : ℂ)
    let f : Bool → ℂ := fun b ↦ (((Real.sqrt (‖g0 b‖ * ‖g1 b‖)) : ℝ) : ℂ)
    eLuxemburgNorm (toYoungFunction sharpPhi0) g0 Measure.count ≤ 1 ∧
      eLuxemburgNorm (toYoungFunction sharpPhi1) g1 Measure.count ≤ 1 ∧
      1 < eLuxemburgNorm (toYoungFunction (interpNFunction sharpPhi0 sharpPhi1 (1 / 2)))
        f Measure.count := by
  intro g0 g1 f
  have hθ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hΦθ := isNFunction_sharpPhi0.isNFunction_interpNFunction isNFunction_sharpPhi1 hθ
  refine ⟨?_, ?_, ?_⟩
  · rw [eLuxemburgNorm_le_one_iff isNFunction_sharpPhi0.isYoungFunction
      Measurable.of_discrete.aestronglyMeasurable, orliczModular_def, lintegral_count, tsum_bool]
    have h0 : ‖g0 false‖ = 11 / 25 := by norm_num [g0]
    have h1 : ‖g0 true‖ = 29 / 50 := by norm_num [g0]
    simp only [toYoungFunction_apply, coe_nnNorm, h0, h1,
      sharpPhi0_eval (by norm_num : (0 : ℝ) ≤ 11 / 25),
      sharpPhi0_eval (by norm_num : (0 : ℝ) ≤ 29 / 50)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · rw [eLuxemburgNorm_le_one_iff isNFunction_sharpPhi1.isYoungFunction
      Measurable.of_discrete.aestronglyMeasurable, orliczModular_def, lintegral_count, tsum_bool]
    have h0 : ‖g1 false‖ = 13 / 25 := by norm_num [g1]
    have h1 : ‖g1 true‖ = 49 / 50 := by norm_num [g1]
    simp only [toYoungFunction_apply, coe_nnNorm, h0, h1,
      sharpPhi1_eval (by norm_num : (0 : ℝ) ≤ 13 / 25),
      sharpPhi1_eval (by norm_num : (0 : ℝ) ≤ 49 / 50)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · by_contra hle; push Not at hle
    rw [eLuxemburgNorm_le_one_iff hΦθ.isYoungFunction Measurable.of_discrete.aestronglyMeasurable,
      orliczModular_def, lintegral_count, tsum_bool] at hle
    have hstep : ∀ (u x y p : ℝ), 0 ≤ u → 0 ≤ x → 0 ≤ y →
        u ≤ sharpPhi0 x → u ≤ sharpPhi1 y → x * y < p →
        u < interpNFunction sharpPhi0 sharpPhi1 (1 / 2) (Real.sqrt p) :=
      fun u x y p hu hx hy hux huy hxy ↦ by
        have hi0 := isNFunction_sharpPhi0.strictMonoOn_nFunctionInv.monotoneOn
          hu (isNFunction_sharpPhi0.nonneg x) hux
        rw [isNFunction_sharpPhi0.nFunctionInv_apply, abs_of_nonneg hx] at hi0
        have hi1 := isNFunction_sharpPhi1.strictMonoOn_nFunctionInv.monotoneOn
          hu (isNFunction_sharpPhi1.nonneg y) huy
        rw [isNFunction_sharpPhi1.nFunctionInv_apply, abs_of_nonneg hy] at hi1
        have hinv : interpNFunctionInv sharpPhi0 sharpPhi1 (1 / 2) u < Real.sqrt p := by
          rcases eq_or_lt_of_le hu with rfl | hu_pos
          · rw [interpNFunctionInv_zero]
            exact Real.sqrt_pos.2 (lt_of_le_of_lt (mul_nonneg hx hy) hxy)
          · rw [interpNFunctionInv_of_pos _ _ _ hu_pos,
              show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
              ← Real.sqrt_eq_rpow,
              ← Real.sqrt_mul (isNFunction_sharpPhi0.nFunctionInv_nonneg u)]
            exact Real.sqrt_lt_sqrt (mul_nonneg (isNFunction_sharpPhi0.nFunctionInv_nonneg u)
              (isNFunction_sharpPhi1.nFunctionInv_nonneg u))
              ((mul_le_mul hi0 hi1 (isNFunction_sharpPhi1.nFunctionInv_nonneg u) hx).trans_lt hxy)
        have hmono := hΦθ.strictMonoOn_Ici (isNFunction_sharpPhi0.interpNFunctionInv_nonneg
          isNFunction_sharpPhi1 (1 / 2) u) (Real.sqrt_nonneg p) hinv
        rwa [isNFunction_sharpPhi0.interpNFunction_interpNFunctionInv isNFunction_sharpPhi1 hθ hu]
          at hmono
    have hf0 : ‖f false‖ = Real.sqrt ((11 / 25 : ℝ) * (13 / 25)) := by
      have h0 : ‖g0 false‖ = 11 / 25 := by norm_num [g0]
      have h1 : ‖g1 false‖ = 13 / 25 := by norm_num [g1]
      dsimp only [f]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h0, h1]
    have hf1 : ‖f true‖ = Real.sqrt ((29 / 50 : ℝ) * (49 / 50)) := by
      have h0 : ‖g0 true‖ = 29 / 50 := by norm_num [g0]
      have h1 : ‖g1 true‖ = 49 / 50 := by norm_num [g1]
      dsimp only [f]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h0, h1]
    have hu0 : (1425 / 10000 : ℝ) < interpNFunction sharpPhi0 sharpPhi1 (1 / 2) ‖f false‖ := by
      rw [hf0]; exact hstep (1425 / 10000) (371 / 1000) (615 / 1000) ((11 / 25) * (13 / 25))
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [sharpPhi0_eval (by norm_num)]; norm_num)
        (by rw [sharpPhi1_eval (by norm_num)]; norm_num) (by norm_num)
    have hu1 : (859 / 1000 : ℝ) < interpNFunction sharpPhi0 sharpPhi1 (1 / 2) ‖f true‖ := by
      rw [hf1]; exact hstep (859 / 1000) (59 / 100) (963 / 1000) ((29 / 50) * (49 / 50))
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [sharpPhi0_eval (by norm_num)]; norm_num)
        (by rw [sharpPhi1_eval (by norm_num)]; norm_num) (by norm_num)
    simp only [toYoungFunction_apply, coe_nnNorm] at hle
    rw [← ENNReal.ofReal_add (interpNFunction_nonneg _ _ _ _) (interpNFunction_nonneg _ _ _ _),
      ENNReal.ofReal_le_one] at hle
    linarith

/-- **Negative two-atom Calderón–Lozanovskii sharpness witness**: on `(Bool, Measure.count)`,
constant-`1` Luxemburg product domination fails for `Φ₀(t) = t² + 100 t¹⁰` and `Φ₁(t) = t⁴` at
`θ = 1 / 2`. -/
theorem exists_twoAtom_luxemburgNorm_interpNFunction_gt_one :
    ∃ (Φ₀ Φ₁ : ℝ → ℝ) (g₀ g₁ : Bool → ℂ),
      IsNFunction Φ₀ ∧ IsNFunction Φ₁ ∧
      eLuxemburgNorm (toYoungFunction Φ₀) g₀ Measure.count ≤ 1 ∧
      eLuxemburgNorm (toYoungFunction Φ₁) g₁ Measure.count ≤ 1 ∧
      1 < eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ (1 / 2)))
        (fun b ↦ (((Real.sqrt (‖g₀ b‖ * ‖g₁ b‖)) : ℝ) : ℂ)) Measure.count :=
  ⟨sharpPhi0, sharpPhi1, _, _, isNFunction_sharpPhi0, isNFunction_sharpPhi1,
    twoAtom_sharp_witness_data⟩

/-- **Negative domination witness**: `SatisfiesOrliczYoungDomination` fails for
`(t ↦ |t|^2 + 100 |t|^10, t ↦ |t|^4, 1 / 2)`. -/
theorem not_satisfiesOrliczYoungDomination_sq_add_pow_ten :
    ¬ SatisfiesOrliczYoungDomination (fun t : ℝ ↦ |t| ^ (2 : ℝ) + 100 * |t| ^ (10 : ℝ))
      (fun t : ℝ ↦ |t| ^ (4 : ℝ)) (1 / 2) := by
  intro hdom
  change SatisfiesOrliczYoungDomination sharpPhi0 sharpPhi1 (1 / 2) at hdom
  let g0 : Bool → ℂ := fun b ↦ if b = true then ((29 / 50 : ℝ) : ℂ) else ((11 / 25 : ℝ) : ℂ)
  let g1 : Bool → ℂ := fun b ↦ if b = true then ((49 / 50 : ℝ) : ℂ) else ((13 / 25 : ℝ) : ℂ)
  obtain ⟨hg₀, hg₁, hgt⟩ := twoAtom_sharp_witness_data
  have hpt : ∀ b, ‖(((Real.sqrt (‖g0 b‖ * ‖g1 b‖)) : ℝ) : ℂ)‖ ≤
      ‖g0 b‖ ^ (1 - (1 / 2 : ℝ)) * ‖g1 b‖ ^ (1 / 2 : ℝ) := fun b ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      Real.mul_rpow (norm_nonneg (g0 b)) (norm_nonneg (g1 b)),
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  have hle := eLuxemburgNorm_interpNFunction_le_of_domination (μ := Measure.count)
    isNFunction_sharpPhi0 isNFunction_sharpPhi1 ⟨by norm_num, by norm_num⟩ hdom
    (f := fun b ↦ (((Real.sqrt (‖g0 b‖ * ‖g1 b‖)) : ℝ) : ℂ)) (g₀ := g0) (g₁ := g1)
    Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall hpt)
  exact hgt.not_ge (hle.trans <| (mul_le_mul (ENNReal.rpow_le_rpow hg₀ (by norm_num))
    (ENNReal.rpow_le_rpow hg₁ (by norm_num)) zero_le zero_le).trans_eq (by simp))

/-- **Non-tautology of `SatisfiesOrliczYoungDomination`**. -/
theorem exists_not_satisfiesOrliczYoungDomination :
    ∃ (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ), IsNFunction Φ₀ ∧ IsNFunction Φ₁ ∧ θ ∈ Icc (0 : ℝ) 1 ∧
      ¬ SatisfiesOrliczYoungDomination Φ₀ Φ₁ θ :=
  ⟨sharpPhi0, sharpPhi1, 1 / 2, isNFunction_sharpPhi0, isNFunction_sharpPhi1,
    ⟨by norm_num, by norm_num⟩, not_satisfiesOrliczYoungDomination_sq_add_pow_ten⟩

end MeasureTheory

namespace Interpolation

/-- **Negative two-atom sharpness witness for Orlicz–Stein**: on `(Unit, Measure.count) →
(Bool, Measure.count)`, there exists an entire bounded (`a = 0`) rank-1 analytic operator family `T`
satisfying both boundary Orlicz bounds with `M₀ = M₁ = 1`, yet the constant-`1` interpolated
Orlicz–Stein inequality fails strictly at `θ = 1 / 2`. -/
theorem exists_twoAtom_orliczStein_const_one_fails :
    ∃ (Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ) (T : ℂ → SimpleFunc Unit ℂ →ₗ[ℂ] (Bool → ℂ))
      (f : SimpleFunc Unit ℂ),
      IsNFunction Φ₀ ∧ IsNFunction Φ₁ ∧ IsNFunction Ψ₀ ∧ IsNFunction Ψ₁ ∧
      (∀ (u : SimpleFunc Unit ℂ) (v : Bool → ℂ),
        ContinuousOn (fun z ↦ ∫ y, T z u y * v y ∂Measure.count) (verticalClosedStrip 0 1)) ∧
      (∀ (u : SimpleFunc Unit ℂ) (v : Bool → ℂ),
        DifferentiableOn ℂ (fun z ↦ ∫ y, T z u y * v y ∂Measure.count) (verticalStrip 0 1)) ∧
      (∀ (u : SimpleFunc Unit ℂ) (v : Bool → ℂ), ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ verticalClosedStrip 0 1, ‖∫ y, T z u y * v y ∂Measure.count‖ ≤ C) ∧
      (∀ (t : ℝ) (u : SimpleFunc Unit ℂ),
        eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) u) Measure.count ≤
          eLuxemburgNorm (toYoungFunction Φ₀) u Measure.count) ∧
      (∀ (t : ℝ) (u : SimpleFunc Unit ℂ),
        eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) u) Measure.count ≤
          eLuxemburgNorm (toYoungFunction Φ₁) u Measure.count) ∧
      eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ (1 / 2))) f Measure.count <
        eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ (1 / 2)))
          (T (1 / 2 : ℝ) f) Measure.count := by
  let g0r : Bool → ℝ := fun b ↦ if b = true then 29 / 50 else 11 / 25
  let g1r : Bool → ℝ := fun b ↦ if b = true then 49 / 50 else 13 / 25
  have hg0r_pos : ∀ b, 0 < g0r b := fun b ↦ by cases b <;> norm_num [g0r]
  have hg1r_pos : ∀ b, 0 < g1r b := fun b ↦ by cases b <;> norm_num [g1r]
  let T : ℂ → SimpleFunc Unit ℂ →ₗ[ℂ] (Bool → ℂ) := fun z ↦
    { toFun := fun u b ↦ ((g0r b : ℂ) ^ (1 - z) * (g1r b : ℂ) ^ z) * u ()
      map_add' := fun u v ↦ by ext b; simp [mul_add]
      map_smul' := fun c u ↦ by ext b; simp; ring }
  let f : SimpleFunc Unit ℂ := SimpleFunc.const Unit 1
  have hdiff_fn : ∀ (u : SimpleFunc Unit ℂ) (v : Bool → ℂ), Differentiable ℂ fun z : ℂ ↦
      ∑ b : Bool, ((g0r b : ℂ) ^ (1 - z) * (g1r b : ℂ) ^ z) * u () * v b := fun u v ↦
    Differentiable.fun_sum fun b _ ↦ ((((differentiable_const _ |>.sub differentiable_id).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 (hg0r_pos b).ne'))).mul
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2
        (hg1r_pos b).ne')))).mul_const _).mul_const _
  have hint_eq : ∀ (u : SimpleFunc Unit ℂ) (v : Bool → ℂ) (z : ℂ),
      ∫ y, T z u y * v y ∂Measure.count =
        ∑ b : Bool, ((g0r b : ℂ) ^ (1 - z) * (g1r b : ℂ) ^ z) * u () * v b := fun u v z ↦ by
    rw [integral_count]; simp only [T, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  have hunit_norm : ∀ (p : ℝ), 1 ≤ p → ∀ u : Unit → ℂ,
      eLuxemburgNorm (toYoungFunction fun t : ℝ ↦ |t| ^ p) u Measure.count = ‖u ()‖ₑ :=
    fun p hp u ↦ by
      rw [eLuxemburgNorm_rpow_eq_eLpNorm hp Measurable.of_discrete.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hp)).ne'
          ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
        lintegral_count, ENNReal.toReal_ofReal (zero_lt_one.trans_le hp).le,
        show ∑' x : Unit, ‖u x‖ₑ ^ p = ‖u ()‖ₑ ^ p by simp,
        ← ENNReal.rpow_mul, mul_one_div_cancel (zero_lt_one.trans_le hp).ne', ENNReal.rpow_one]
  refine ⟨fun t ↦ |t| ^ (2 : ℝ), fun t ↦ |t| ^ (4 : ℝ), MeasureTheory.sharpPhi0,
    MeasureTheory.sharpPhi1, T, f, isNFunction_rpow one_lt_two, isNFunction_rpow (by norm_num),
    MeasureTheory.isNFunction_sharpPhi0, MeasureTheory.isNFunction_sharpPhi1,
    (fun u v ↦ (hdiff_fn u v).continuous.continuousOn.congr fun z _ ↦ hint_eq u v z),
    (fun u v ↦ (hdiff_fn u v).differentiableOn.congr fun z _ ↦ hint_eq u v z),
    (fun u v ↦ ⟨∑ b : Bool, max (g0r b) (g1r b) * ‖u ()‖ * ‖v b‖, by positivity, fun z hz ↦ by
      rw [hint_eq u v z]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hg0r_pos b),
        Complex.norm_cpow_eq_rpow_re_of_pos (hg1r_pos b), Complex.sub_re, Complex.one_re]
      set m := max (g0r b) (g1r b)
      have hm_pos : 0 < m := lt_of_lt_of_le (hg0r_pos b) (le_max_left _ _)
      have hpow : g0r b ^ (1 - z.re) * g1r b ^ z.re ≤ m :=
        (mul_le_mul (Real.rpow_le_rpow (hg0r_pos b).le (le_max_left _ _) (sub_nonneg.2 hz.2))
          (Real.rpow_le_rpow (hg1r_pos b).le (le_max_right _ _) hz.1)
          (Real.rpow_nonneg (hg1r_pos b).le _) (Real.rpow_nonneg hm_pos.le _)).trans_eq
          (by rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one])
      gcongr⟩), ?_, ?_, ?_⟩
  · intro t u; rw [hunit_norm 2 one_le_two u]
    have hpt : ∀ b, ‖T (Complex.I * t) u b‖₊ = ‖(u () •
        fun b ↦ if b = true then ((29 / 50 : ℝ) : ℂ) else ((11 / 25 : ℝ) : ℂ)) b‖₊ := fun b ↦ by
      rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (hg0r_pos b),
        Complex.norm_cpow_eq_rpow_re_of_pos (hg1r_pos b), Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm]
      cases b <;> simp [g0r]
    rw [eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall hpt)]
    change eLuxemburgNorm (toYoungFunction MeasureTheory.sharpPhi0) (u () • fun b ↦
      if b = true then ((29 / 50 : ℝ) : ℂ) else ((11 / 25 : ℝ) : ℂ)) Measure.count ≤ ‖u ()‖ₑ
    rw [eLuxemburgNorm_const_smul MeasureTheory.isNFunction_sharpPhi0.isYoungFunction]
    exact (mul_le_mul_right MeasureTheory.twoAtom_sharp_witness_data.1 _).trans_eq (mul_one _)
  · intro t u; rw [hunit_norm 4 (by norm_num) u]
    have hpt : ∀ b, ‖T (1 + Complex.I * t) u b‖₊ = ‖(u () •
        fun b ↦ if b = true then ((49 / 50 : ℝ) : ℂ) else ((13 / 25 : ℝ) : ℂ)) b‖₊ := fun b ↦ by
      rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (hg0r_pos b),
        Complex.norm_cpow_eq_rpow_re_of_pos (hg1r_pos b), Complex.sub_re, Complex.one_re,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_comm]
      cases b <;> simp [g1r]
    rw [eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall hpt)]
    change eLuxemburgNorm (toYoungFunction MeasureTheory.sharpPhi1) (u () • fun b ↦
      if b = true then ((49 / 50 : ℝ) : ℂ) else ((13 / 25 : ℝ) : ℂ)) Measure.count ≤ ‖u ()‖ₑ
    rw [eLuxemburgNorm_const_smul MeasureTheory.isNFunction_sharpPhi1.isYoungFunction]
    exact (mul_le_mul_right MeasureTheory.twoAtom_sharp_witness_data.2.1 _).trans_eq (mul_one _)
  · have hp_eq : interpNFunction (fun t : ℝ ↦ |t| ^ (2 : ℝ)) (fun t : ℝ ↦ |t| ^ (4 : ℝ))
        (1 / 2) = fun t : ℝ ↦ |t| ^ (8 / 3 : ℝ) := by
      ext t; rw [interpNFunction_rpow one_lt_two (by norm_num) ⟨by norm_num, by norm_num⟩]
      congr 1; norm_num
    rw [hp_eq, hunit_norm (8 / 3) (by norm_num) f, show ‖f ()‖ₑ = 1 by simp [f]]
    have hpt : ∀ b, ‖T (1 / 2 : ℝ) f b‖₊ =
        ‖(((Real.sqrt (‖if b = true then ((29 / 50 : ℝ) : ℂ) else ((11 / 25 : ℝ) : ℂ)‖ *
          ‖if b = true then ((49 / 50 : ℝ) : ℂ) else ((13 / 25 : ℝ) : ℂ)‖)) : ℝ) : ℂ)‖₊ :=
      fun b ↦ by
        rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, f, SimpleFunc.coe_const,
          Function.const_apply, mul_one, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (hg0r_pos b),
          Complex.norm_cpow_eq_rpow_re_of_pos (hg1r_pos b), Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_mul (hg0r_pos b).le, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        cases b <;> simp [g0r, g1r]
    rw [eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall hpt)]
    exact MeasureTheory.twoAtom_sharp_witness_data.2.2

end Interpolation
