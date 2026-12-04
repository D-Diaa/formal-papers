module

public import PaperLib.Analysis.Fourier.ValleePoussin
public import PaperLib.Analysis.UnboundedOperator.Complexification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import TauCeti.Topology.MetricSpace.Holder

/-!
# Periodic Hölder Fourier Multipliers and the Arendt–Batty–Bu Theorem

Discrete Mikhlin operator-valued Fourier multiplier theorem on the `2π`-periodic Banach-valued
Hölder spaces `TauCeti.PeriodicHolderSpace (2 * Real.pi) β E` (`0 < β < 1`) and the unconditional
Arendt–Batty–Bu maximal-regularity theorem (2004, Theorem 4.2) for `u'(t) = A u(t) + f(t)`.

## Main declarations

* `TauCeti.mikhlinHolderConstant`, `TauCeti.periodicHolderMultiplierCLM`,
  `TauCeti.periodicHolderMultiplierForwardCLM`, `TauCeti.fourierCoeffL_periodicHolderMultiplierCLM`,
  `TauCeti.periodicHolderMultiplierCLM_unique`, `TauCeti.norm_periodicHolderMultiplierCLM_le`.
* `LinearPMap.HasBoundedImaginaryResolvent`, `LinearPMap.hasBoundedImaginaryResolvent_def`,
  `LinearPMap.hasBoundedImaginaryResolvent_iff`,
  `LinearPMap.HasBoundedImaginaryResolvent.mikhlin_bounds`.
* `TauCeti.abbSolutionC1CLM`, `TauCeti.abbOperatorNormDomCLM`, `TauCeti.arendtBattyBu_existsUnique`,
  `TauCeti.arendtBattyBu_Icc_unique`, `TauCeti.arendtBattyBu_Icc_exists`.
* `TauCeti.abb_witness_neg_id`, `TauCeti.abb_witness_zero_no_solution`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Finset

/-! ### 1. Discrete Mikhlin Operator-Valued Fourier Multipliers on `PeriodicHolderSpace` -/

namespace TauCeti

section PeriodicHolderMultiplier

local instance factTwoPiMul' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem normedSpace_real_eq_complexToReal'' {E : Type*} [NormedAddCommGroup E]
    [instR : NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    instR = NormedSpace.complexToReal := by
  ext r x; change r • x = (r : ℂ) • x
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

section BlockBasic
variable {β : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private def dyadicBlockFun (M : ℤ → (E →L[ℂ] F)) (j : ℕ)
    (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) : F :=
  ∑ k ∈ Finset.Ioo (-(2 * (2 ^ j : ℕ) : ℤ)) (2 * (2 ^ j : ℕ)),
    (AddCircle.dyadicWeight j k : ℂ) •
      (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) • M k (PeriodicHolderSpace.fourierCoeffL k f))

private theorem periodic_dyadicBlockFun (M : ℤ → (E →L[ℂ] F)) (j : ℕ)
    (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    Function.Periodic (dyadicBlockFun M j f) (2 * Real.pi) := fun t ↦
  Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (t : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem hasDerivAt_dyadicBlockFun [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (M : ℤ → (E →L[ℂ] F)) (j : ℕ) (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    HasDerivAt (dyadicBlockFun M j f)
      (∑ k ∈ Finset.Ioo (-(2 * (2 ^ j : ℕ) : ℤ)) (2 * (2 ^ j : ℕ)),
        (((k : ℂ) * Complex.I * (AddCircle.dyadicWeight j k : ℂ)) •
          (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) •
            M k (PeriodicHolderSpace.fourierCoeffL k f)))) t := by
  have hterm (k : ℤ) : HasDerivAt
      (fun s : ℝ ↦ (AddCircle.dyadicWeight j k : ℂ) •
        (Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I) • M k (PeriodicHolderSpace.fourierCoeffL k f)))
      (((k : ℂ) * Complex.I * (AddCircle.dyadicWeight j k : ℂ)) •
        (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) •
          M k (PeriodicHolderSpace.fourierCoeffL k f))) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I))
        ((k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) t := by
      simpa [mul_comm] using (show HasDerivAt (fun s : ℝ ↦ (k : ℂ) * (s : ℂ) * Complex.I)
        ((k : ℂ) * Complex.I) t by simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (k : ℂ)).mul_const Complex.I).cexp
    let L : F →L[ℝ] F :=
      (ContinuousLinearMap.lsmul ℂ ℂ (AddCircle.dyadicWeight j k : ℂ)).restrictScalars ℝ
    convert L.hasFDerivAt.comp_hasDerivAt t
      (hexp.smul_const (M k (PeriodicHolderSpace.fourierCoeffL k f))) using 1
    · funext s; rfl
    · change _ = (AddCircle.dyadicWeight j k : ℂ) •
        (((k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) •
          M k (PeriodicHolderSpace.fourierCoeffL k f))
      rw [smul_smul, smul_smul]; congr 1; ring
  have hsum := HasDerivAt.sum (u := Finset.Ioo (-(2 * (2 ^ j : ℕ) : ℤ)) (2 * (2 ^ j : ℕ)))
    fun k _ ↦ hterm k
  rwa [show (∑ k ∈ Finset.Ioo (-(2 * (2 ^ j : ℕ) : ℤ)) (2 * (2 ^ j : ℕ)),
      fun s : ℝ ↦ (AddCircle.dyadicWeight j k : ℂ) • (Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I) •
        M k (PeriodicHolderSpace.fourierCoeffL k f))) = dyadicBlockFun M j f from
    funext fun s ↦ by simp [dyadicBlockFun]] at hsum

end BlockBasic

private theorem dyadicBlock_conv_repr_aux {β : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (instRE : NormedSpace ℝ E) (htE : @IsScalarTower ℝ ℂ E _ _ instRE.toModule.toSMul)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (instRF : NormedSpace ℝ F) (htF : @IsScalarTower ℝ ℂ F _ _ instRF.toModule.toSMul)
    (M : ℤ → (E →L[ℂ] F)) (r : ℕ) (c : ℤ → ℂ)
    (hc_zero : ∀ k : ℤ, |(k : ℝ)| ≤ (2 ^ r : ℕ) → c k = 0)
    (f : @PeriodicHolderSpace (2 * Real.pi) β E _ instRE) (t : ℝ) :
    ∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
        c k • (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) •
          M k (@PeriodicHolderSpace.fourierCoeffL β E _ instRE _ htE k f)) =
      ∫ y : AddCircle (2 * Real.pi),
        (∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
          fourier (T := 2 * Real.pi) k y • (c k • M k))
          (f.toAddCircleContinuousMap ((t : AddCircle (2 * Real.pi)) - y) -
            AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r)
              (f.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E)
              ((t : AddCircle (2 * Real.pi)) - y)) ∂AddCircle.haarAddCircle := by
  have heqE := @normedSpace_real_eq_complexToReal'' E _ instRE _ htE
  have heqF := @normedSpace_real_eq_complexToReal'' F _ instRF _ htF
  subst heqE; subst heqF
  let fC : AddCircle (2 * Real.pi) → E := f.toAddCircleContinuousMap
  let g : AddCircle (2 * Real.pi) → E := fun x ↦
    fC x - AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r) fC x
  have hg_cont : Continuous g :=
    f.toAddCircleContinuousMap.continuous.sub (AddCircle.continuous_circleCesaroMean (2 ^ r) _)
  have hf_int : Integrable fC AddCircle.haarAddCircle :=
    f.toAddCircleContinuousMap.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_fc (k : ℤ) (hk : (2 ^ r : ℝ) < |(k : ℝ)|) :
      fourierCoeff g k = PeriodicHolderSpace.fourierCoeffL k f := by
    have hsub : fourierCoeff g k = fourierCoeff fC k -
        fourierCoeff (AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r) fC) k := by
      simp only [fourierCoeff, g, smul_sub]
      exact integral_sub
        (((fourier (-k)).continuous.smul f.toAddCircleContinuousMap.continuous
          ).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((fourier (-k)).continuous.smul (AddCircle.continuous_circleCesaroMean (2 ^ r) _)
          ).integrable_of_hasCompactSupport (.of_compactSpace _))
    have hces : fourierCoeff (AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r) fC) k = 0 := by
      rw [show AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r) fC =
          AddCircle.circleConv (AddCircle.circleFejerKernel (2 ^ r)) fC from
          funext fun x ↦ AddCircle.circleCesaroMean_eq_circleConv (2 ^ r) hf_int x,
        AddCircle.fourierCoeff_circleConv ((AddCircle.continuous_circleFejerKernel _
          ).integrable_of_hasCompactSupport (.of_compactSpace _)) hf_int,
        AddCircle.fourierCoeff_circleFejerKernel (by positivity : 0 < 2 ^ r),
        max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr (by push_cast; linarith))),
        Complex.ofReal_zero, zero_smul]
    rw [hsub, hces, sub_zero, PeriodicHolderSpace.fourierCoeff_toAddCircleContinuousMap]
  have hint_e (k : ℤ) : Integrable (fun y : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) k y • g ((t : AddCircle (2 * Real.pi)) - y))
      AddCircle.haarAddCircle :=
    ((fourier k).continuous.smul (hg_cont.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_eval (y : AddCircle (2 * Real.pi)) :
      (∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
        fourier (T := 2 * Real.pi) k y • (c k • M k)) (g ((t : AddCircle (2 * Real.pi)) - y)) =
      ∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
        (c k • M k) (fourier (T := 2 * Real.pi) k y • g ((t : AddCircle (2 * Real.pi)) - y)) := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, map_smul]
  change _ = ∫ y : AddCircle (2 * Real.pi),
      (∑ k ∈ Finset.Ioo (-(4 * (2 ^ r : ℕ) : ℤ)) (4 * (2 ^ r : ℕ)),
        fourier (T := 2 * Real.pi) k y • (c k • M k))
        (g ((t : AddCircle (2 * Real.pi)) - y)) ∂AddCircle.haarAddCircle
  rw [integral_congr_ae (Eventually.of_forall hsum_eval),
    integral_finsetSum (f := fun k y ↦ (c k • M k)
      (fourier (T := 2 * Real.pi) k y • g ((t : AddCircle (2 * Real.pi)) - y))) _ fun k _ ↦
        (c k • M k).integrable_comp (hint_e k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.integral_comp_comm (c k • M k) (hint_e k)]
  have hconv : ∫ y : AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) k y • g ((t : AddCircle (2 * Real.pi)) - y)
      ∂AddCircle.haarAddCircle =
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) • fourierCoeff g k := by
    rw [← AddCircle.circleConv_apply, AddCircle.circleConv_fourier_left, fourier_coe_apply]
    congr 2; have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]
  rw [hconv, smul_apply, map_smul]
  by_cases hk : |(k : ℝ)| ≤ (2 ^ r : ℕ)
  · simp [hc_zero k hk]
  · rw [hg_fc k (by push_cast at hk; linarith)]

private theorem dyadicBlockFun_sup_and_deriv_bounds_aux {β : ℝ≥0} (hβ1 : β < 1) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (instRE : NormedSpace ℝ E) (htE : @IsScalarTower ℝ ℂ E _ _ instRE.toModule.toSMul)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (instRF : NormedSpace ℝ F) (htF : @IsScalarTower ℝ ℂ F _ _ instRF.toModule.toSMul)
    (M : ℤ → (E →L[ℂ] F)) {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀) (h1 : ∀ k : ℤ, |(k : ℝ)| * ‖M (k + 1) - M k‖ ≤ C₁)
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ C₂)
    (r : ℕ) (f : @PeriodicHolderSpace (2 * Real.pi) β E _ instRE) :
    (∀ t : ℝ, ‖@dyadicBlockFun β E F _ instRE _ htE _ _ M (r + 1) f t‖ ≤
        (6 * (6 * C₀ + 9 * C₁ + 3 * C₂)) * (1 + Real.pi / (1 - (β : ℝ))) *
          ‖f‖ * ((2 : ℝ) ^ (-(β : ℝ))) ^ r) ∧
      (∀ t : ℝ, ‖deriv (@dyadicBlockFun β E F _ instRE _ htE _ _ M (r + 1) f) t‖ ≤
        (6 * (84 * C₀ + 72 * C₁ + 12 * C₂)) * (1 + Real.pi / (1 - (β : ℝ))) *
          ‖f‖ * ((2 : ℝ) ^ (1 - (β : ℝ))) ^ r) := by
  have heqE := @normedSpace_real_eq_complexToReal'' E _ instRE _ htE
  have heqF := @normedSpace_real_eq_complexToReal'' F _ instRF _ htF
  subst heqE; subst heqF
  set Jβ : ℝ := 1 + Real.pi / (1 - (β : ℝ))
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  set R : ℝ := Jβ * ‖f‖ * ((2 : ℝ) ^ r) ^ (-(β : ℝ))
  have hR : 0 ≤ R := by positivity
  have hrpow_neg : ((2 : ℝ) ^ r) ^ (-(β : ℝ)) = ((2 : ℝ) ^ (-(β : ℝ))) ^ r := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(β : ℝ))) r, ← Real.rpow_mul (by norm_num), mul_comm]
  have hrpow_pos : (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ (-(β : ℝ)) = ((2 : ℝ) ^ (1 - (β : ℝ))) ^ r := by
    rw [hrpow_neg, ← mul_pow]; congr 1
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-(β : ℝ)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(β : ℝ)) by
        rw [Real.rpow_one], ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  have hg_bd (x : AddCircle (2 * Real.pi)) :
      ‖f.toAddCircleContinuousMap x - AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r)
          (f.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E) x‖ ≤ R := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change ‖f.toAddCircleContinuousMap (s : AddCircle (2 * Real.pi)) - _‖ ≤ R
    rw [PeriodicHolderSpace.toAddCircleContinuousMap_coe]
    refine (norm_sub_circleCesaroMean_le hβ1 (by positivity : 0 < 2 ^ r) f s).trans ?_
    dsimp only [R, Jβ]; push_cast; gcongr; exact f.nnHolderNorm_le
  have hpow_eq : (2 * (2 ^ (r + 1) : ℕ) : ℤ) = (4 * (2 ^ r : ℕ) : ℤ) := by push_cast; ring
  have hdw_zero (k : ℤ) (hk : |(k : ℝ)| ≤ (2 ^ r : ℕ)) : AddCircle.dyadicWeight (r + 1) k = 0 :=
    AddCircle.dyadicWeight_eq_zero_of_abs_le (j := r + 1) (by omega) (by simpa using hk)
  have hconv_bd (K : AddCircle (2 * Real.pi) → (E →L[ℂ] F)) (hKc : Continuous K) (t : ℝ) :
      ‖∫ y : AddCircle (2 * Real.pi), K y (f.toAddCircleContinuousMap ((t : AddCircle _) - y) -
          AddCircle.circleCesaroMean (T := 2 * Real.pi) (2 ^ r)
            (f.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E)
            ((t : AddCircle (2 * Real.pi)) - y)) ∂AddCircle.haarAddCircle‖ ≤
        (∫ y : AddCircle (2 * Real.pi), ‖K y‖ ∂AddCircle.haarAddCircle) * R :=
    (norm_integral_le_of_norm_le
      ((hKc.norm.mul_const R).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Eventually.of_forall fun y ↦
        ((K y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)))).trans_eq
      (integral_mul_const R _)
  constructor <;> intro t
  · rw [dyadicBlockFun, hpow_eq,
      dyadicBlock_conv_repr_aux inferInstance inferInstance inferInstance inferInstance M r
        (fun k ↦ (AddCircle.dyadicWeight (r + 1) k : ℂ)) (fun k hk ↦ by simp [hdw_zero k hk]) f t]
    exact (hconv_bd _ (continuous_finsetSum _ fun _ _ ↦
      (fourier _).continuous.smul continuous_const) t).trans ((mul_le_mul_of_nonneg_right
        (AddCircle.integral_norm_dyadicKernel_le r hC₂ h0 h1 h2) hR).trans_eq
          (by dsimp only [R]; rw [hrpow_neg]; ring))
  · rw [(hasDerivAt_dyadicBlockFun M (r + 1) f t).deriv, hpow_eq,
      dyadicBlock_conv_repr_aux inferInstance inferInstance inferInstance inferInstance M r
        (fun k ↦ (k : ℂ) * Complex.I * (AddCircle.dyadicWeight (r + 1) k : ℂ))
        (fun k hk ↦ by simp [hdw_zero k hk]) f t]
    exact (hconv_bd _ (continuous_finsetSum _ fun _ _ ↦
      (fourier _).continuous.smul continuous_const) t).trans ((mul_le_mul_of_nonneg_right
        (AddCircle.integral_norm_dyadicDerivKernel_le r hC₀ hC₁ hC₂ h0 h1 h2) hR).trans_eq
          (by dsimp only [R]; rw [← hrpow_pos]; ring))

/-- Explicit operator-norm constant in the discrete Mikhlin periodic Hölder multiplier theorem. -/
def mikhlinHolderConstant (β : ℝ≥0) (C₀ C₁ C₂ : ℝ) : ℝ :=
  let A := 6 * (6 * C₀ + 9 * C₁ + 3 * C₂); let D := 6 * (84 * C₀ + 72 * C₁ + 12 * C₂)
  let Jβ := 1 + Real.pi / (1 - (β : ℝ))
  let S₀ := 3 * C₀ + A * Jβ / (1 - (2 : ℝ) ^ (-(β : ℝ)))
  S₀ + (6 * C₀ + 2 * S₀) +
    (2 * A / (1 - (2 : ℝ) ^ (-(β : ℝ))) + 2 * D / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) * Jβ

theorem mikhlinHolderConstant_nonneg {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 ≤ mikhlinHolderConstant β C₀ C₁ C₂ := by
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  have hd1 : 0 < 1 - (2 : ℝ) ^ (-(β : ℝ)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by exact_mod_cast hβ0)))
  have hd2 : 0 < (2 : ℝ) ^ (1 - (β : ℝ)) - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) h1β)
  dsimp only [mikhlinHolderConstant]; positivity

private theorem dyadic_holder_sum_bound {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : ℕ → ℝ → F} {A_s D_s : ℝ} (hA : 0 ≤ A_s) (hD : 0 ≤ D_s)
    (hdiff : ∀ r : ℕ, Differentiable ℝ (u r))
    (hsup : ∀ r t, ‖u r t‖ ≤ A_s * ((2 : ℝ) ^ (-(β : ℝ))) ^ r)
    (hder : ∀ r t, ‖deriv (u r) t‖ ≤ D_s * ((2 : ℝ) ^ (1 - (β : ℝ))) ^ r)
    {x y : ℝ} (hxy0 : 0 < |x - y|) (hxy1 : |x - y| ≤ 1) :
    ‖(∑' r : ℕ, u r x) - (∑' r : ℕ, u r y)‖ ≤
      (2 * A_s / (1 - (2 : ℝ) ^ (-(β : ℝ))) +
        2 * D_s / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) * |x - y| ^ (β : ℝ) := by
  have hβ0' : (0 : ℝ) < β := by exact_mod_cast hβ0
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  have hq : (2 : ℝ) ^ (-(β : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ0')
  have hp : 1 < (2 : ℝ) ^ (1 - (β : ℝ)) := Real.one_lt_rpow (by norm_num) h1β
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(β : ℝ)) := by positivity
  have hsum (z : ℝ) : Summable fun r : ℕ ↦ u r z :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left A_s) (hsup · z)
  rw [← (hsum x).tsum_sub (hsum y)]
  have hex : ∃ m : ℕ, |x - y|⁻¹ < (2 : ℝ) ^ m := by
    obtain ⟨N, hN⟩ := exists_nat_gt |x - y|⁻¹
    exact ⟨N, hN.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N))⟩
  classical
  let N₀ : ℕ := Nat.find hex
  have h2N₀_gt : |x - y|⁻¹ < (2 : ℝ) ^ N₀ := Nat.find_spec hex
  have h2N₀_le : (2 : ℝ) ^ N₀ ≤ 2 * |x - y|⁻¹ := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
    · rw [h0, pow_zero]; linarith [(one_le_inv₀ hxy0).mpr hxy1]
    · have hprev : (2 : ℝ) ^ (N₀ - 1) ≤ |x - y|⁻¹ :=
        not_lt.mp (Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos))
      rw [show (2 : ℝ) ^ N₀ = 2 * (2 : ℝ) ^ (N₀ - 1) by rw [← pow_succ', Nat.sub_add_cancel hpos]]
      gcongr
  have htail_bd (r : ℕ) : ‖u r x - u r y‖ ≤ 2 * A_s * ((2 : ℝ) ^ (-(β : ℝ))) ^ r :=
    (norm_sub_le _ _).trans (by linarith [hsup r x, hsup r y])
  have hsum_norm : Summable fun r : ℕ ↦ ‖u r x - u r y‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bd
      ((summable_geometric_of_lt_one hq0 hq).mul_left (2 * A_s))
  have hhead : ∑ r ∈ Finset.range N₀, ‖u r x - u r y‖ ≤
      (2 * D_s / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) * |x - y| ^ (β : ℝ) := by
    have hpow_bd : ((2 : ℝ) ^ (1 - (β : ℝ))) ^ N₀ * |x - y| ≤ 2 * |x - y| ^ (β : ℝ) := by
      rw [show ((2 : ℝ) ^ (1 - (β : ℝ))) ^ N₀ = ((2 : ℝ) ^ N₀) ^ (1 - (β : ℝ)) by
        rw [← Real.rpow_natCast _ N₀, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]]
      calc ((2 : ℝ) ^ N₀) ^ (1 - (β : ℝ)) * |x - y|
          ≤ (2 * |x - y|⁻¹) ^ (1 - (β : ℝ)) * |x - y| := by gcongr
        _ = (2 : ℝ) ^ (1 - (β : ℝ)) * |x - y| ^ (β : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc, Real.inv_rpow hxy0.le,
              ← Real.rpow_neg hxy0.le, show |x - y| ^ (-(1 - (β : ℝ))) * |x - y| =
                |x - y| ^ (-(1 - (β : ℝ))) * |x - y| ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hxy0]; congr 2; ring
        _ ≤ 2 * |x - y| ^ (β : ℝ) := by
            gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
              (Real.rpow_one 2)
    have hd : 0 < (2 : ℝ) ^ (1 - (β : ℝ)) - 1 := sub_pos.mpr hp
    calc ∑ r ∈ Finset.range N₀, ‖u r x - u r y‖
        ≤ D_s * (∑ r ∈ Finset.range N₀, ((2 : ℝ) ^ (1 - (β : ℝ))) ^ r) * |x - y| := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun r _ ↦ by
            simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
              (fun t _ ↦ hdiff r t) (fun t _ ↦ hder r t) convex_univ (mem_univ y) (mem_univ x)
      _ ≤ (D_s / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) * (((2 : ℝ) ^ (1 - (β : ℝ))) ^ N₀ * |x - y|) := by
          rw [geom_sum_eq hp.ne' N₀]
          have : (((2 : ℝ) ^ (1 - (β : ℝ))) ^ N₀ - 1) / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1) ≤
              ((2 : ℝ) ^ (1 - (β : ℝ))) ^ N₀ / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1) := by gcongr; linarith
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hD)
            (abs_nonneg _)).trans_eq (by ring)
      _ ≤ (2 * D_s / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) * |x - y| ^ (β : ℝ) :=
          (mul_le_mul_of_nonneg_left hpow_bd (by positivity)).trans_eq (by ring)
  have htail : ∑' k : ℕ, ‖u (k + N₀) x - u (k + N₀) y‖ ≤
      (2 * A_s / (1 - (2 : ℝ) ^ (-(β : ℝ)))) * |x - y| ^ (β : ℝ) := by
    have hpow_le : ((2 : ℝ) ^ (-(β : ℝ))) ^ N₀ ≤ |x - y| ^ (β : ℝ) := by
      rw [← Real.rpow_natCast _ N₀, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        ((inv_lt_comm₀ (by positivity) hxy0).mpr h2N₀_gt).le β.coe_nonneg
    have hd : 0 < 1 - (2 : ℝ) ^ (-(β : ℝ)) := sub_pos.mpr hq
    exact (Summable.tsum_le_tsum (fun k ↦ (htail_bd (k + N₀)).trans_eq (by rw [pow_add]; ring))
      (hsum_norm.comp_injective (add_left_injective N₀))
      ((summable_geometric_of_lt_one hq0 hq).mul_left (2 * A_s * ((2 : ℝ) ^ (-(β : ℝ))) ^ N₀))
        ).trans (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]
                    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le
                      (by positivity)) (by positivity)).trans_eq (by ring))
  exact (norm_tsum_le_tsum_norm hsum_norm).trans <|
    (hsum_norm.sum_add_tsum_nat_add N₀).symm.trans_le ((add_le_add hhead htail).trans_eq (by ring))

section SeriesHelpers
variable {β : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private theorem fourierCoeffL_dyadicBlockFun_aux [CompleteSpace F] (hβ1 : β < 1)
    (M : ℤ → (E →L[ℂ] F)) (j : ℕ) (n : ℤ) (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) • dyadicBlockFun M j f t =
      (AddCircle.dyadicWeight j n : ℂ) • M n (PeriodicHolderSpace.fourierCoeffL n f) := by
  let u_j : PeriodicHolderSpace (2 * Real.pi) β F :=
    ∑ k ∈ Finset.Ioo (-(2 * (2 ^ j : ℕ) : ℤ)) (2 * (2 ^ j : ℕ)), (AddCircle.dyadicWeight j k : ℂ) •
      PeriodicHolderSpace.expModeL hβ1.le k (M k (PeriodicHolderSpace.fourierCoeffL k f))
  have huj_apply (t : ℝ) : u_j t = dyadicBlockFun M j f t := by
    have hsum_eval : ∀ (s : Finset ℤ) (h : ℤ → PeriodicHolderSpace (2 * Real.pi) β F),
        (∑ k ∈ s, h k) t = ∑ k ∈ s, h k t := fun s h ↦ by
      classical induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_eval]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PeriodicHolderSpace.smul_complex_apply, PeriodicHolderSpace.expModeL_apply]
  have hfc_uj : PeriodicHolderSpace.fourierCoeffL n u_j =
      (AddCircle.dyadicWeight j n : ℂ) • M n (PeriodicHolderSpace.fourierCoeffL n f) := by
    simp only [u_j, map_sum, map_smul, PeriodicHolderSpace.fourierCoeffL_expModeL]
    by_cases hn : n ∈ Finset.Ioo (-(2 * (2 ^ j : ℕ) : ℤ)) (2 * (2 ^ j : ℕ))
    · rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Ne.symm hkn]) (fun h ↦ absurd hn h)]; simp
    · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show n ≠ k from fun h ↦ hn (h ▸ hk)]]
      have hzero : AddCircle.dyadicWeight j n = 0 := by
        rw [Finset.mem_Ioo] at hn
        rcases j with _ | r
        · rw [AddCircle.dyadicWeight_zero]
          have : ¬ |n| ≤ 1 := by
            rcases le_or_gt 0 n with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
          simp [this]
        · refine AddCircle.dyadicWeight_eq_zero_of_abs_ge (by omega) ?_
          have hge : 2 * ((2 ^ (r + 1) : ℕ) : ℤ) ≤ |n| := by
            rcases le_or_gt 0 n with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
          exact_mod_cast hge
      simp [hzero]
  rw [← hfc_uj, PeriodicHolderSpace.fourierCoeffL_def]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [huj_apply t]

private theorem dyadicBlockFun_zero_bounds (M : ℤ → (E →L[ℂ] F)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀) (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    ‖dyadicBlockFun M 0 f t‖ ≤ 3 * C₀ * ‖f‖ ∧ ‖deriv (dyadicBlockFun M 0 f) t‖ ≤ 3 * C₀ * ‖f‖ := by
  have hcard : (Finset.Ioo (-(2 * (2 ^ 0 : ℕ) : ℤ)) (2 * (2 ^ 0 : ℕ))).card = 3 := by decide
  have hMk (k : ℤ) : ‖M k (PeriodicHolderSpace.fourierCoeffL k f)‖ ≤ C₀ * ‖f‖ :=
    ((M k).le_opNorm _).trans (mul_le_mul (h0 k) (((PeriodicHolderSpace.fourierCoeffL k).le_opNorm f
      ).trans (mul_le_of_le_one_left (norm_nonneg f) (PeriodicHolderSpace.norm_fourierCoeffL_le_one
        k))) (norm_nonneg _) hC₀)
  have hexp (k : ℤ) : ‖Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
    rw [show (k : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  constructor
  · rw [dyadicBlockFun]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ C₀ * ‖f‖) fun k _ ↦ ?_)
      ).trans_eq (by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring)
    have hφ := AddCircle.dyadicWeight_mem_Icc 0 k
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ.1,
      hexp k, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hφ.2).trans (hMk k)
  · rw [(hasDerivAt_dyadicBlockFun M 0 f t).deriv]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ C₀ * ‖f‖) fun k hk ↦ ?_)
      ).trans_eq (by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring)
    have hφ := AddCircle.dyadicWeight_mem_Icc 0 k
    have hk_le : |(k : ℝ)| ≤ 1 := by
      rw [Finset.mem_Ioo] at hk
      exact_mod_cast (by rcases le_or_gt 0 k with h | h <;>
        [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega : |k| ≤ 1)
    rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ.1, hexp k, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) hφ.2).trans hk_le)).trans (hMk k)

private theorem dyadic_series_fourierCoeffL_aux [CompleteSpace F] (hβ0 : 0 < β) (hβ1 : β < 1)
    (M : ℤ → (E →L[ℂ] F)) {K_tail : ℝ}
    (f : PeriodicHolderSpace (2 * Real.pi) β E) (g : PeriodicHolderSpace (2 * Real.pi) β F)
    (hbd : ∀ (r : ℕ) (t : ℝ), ‖dyadicBlockFun M (r + 1) f t‖ ≤
      K_tail * ((2 : ℝ) ^ (-(β : ℝ))) ^ r)
    (hg : ∀ t : ℝ, g t = ∑' j : ℕ, dyadicBlockFun M j f t) (n : ℤ) :
    PeriodicHolderSpace.fourierCoeffL n g = M n (PeriodicHolderSpace.fourierCoeffL n f) := by
  have hq : (2 : ℝ) ^ (-(β : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by exact_mod_cast hβ0))
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(β : ℝ)) := by positivity
  have hsum_all (t : ℝ) : Summable fun j : ℕ ↦ dyadicBlockFun M j f t :=
    (summable_nat_add_iff 1).mp (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0 hq).mul_left K_tail) fun r ↦ hbd r t)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, |(n : ℝ)| ≤ (2 ^ J : ℕ) := ⟨n.natAbs, by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n.natAbs)).le⟩
  have hrem_norm (N : ℕ) (t : ℝ) :
      ‖g t - ∑ j ∈ Finset.range (N + 1), dyadicBlockFun M j f t‖ ≤
        (K_tail / (1 - (2 : ℝ) ^ (-(β : ℝ)))) * ((2 : ℝ) ^ (-(β : ℝ))) ^ N := by
    rw [hg t, sub_eq_of_eq_add' ((hsum_all t).sum_add_tsum_nat_add (N + 1)).symm]
    have hbd_k (k : ℕ) : ‖dyadicBlockFun M (k + (N + 1)) f t‖ ≤
        (K_tail * ((2 : ℝ) ^ (-(β : ℝ))) ^ N) * ((2 : ℝ) ^ (-(β : ℝ))) ^ k := by
      rw [show k + (N + 1) = (k + N) + 1 by omega]
      exact (hbd (k + N) t).trans_eq (by rw [pow_add]; ring)
    have hsum_k : Summable fun k : ℕ ↦ ‖dyadicBlockFun M (k + (N + 1)) f t‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_k
        ((summable_geometric_of_lt_one hq0 hq).mul_left _)
    exact (norm_tsum_le_tsum_norm hsum_k).trans ((Summable.tsum_le_tsum hbd_k hsum_k
      ((summable_geometric_of_lt_one hq0 hq).mul_left _)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]; ring))
  have hcont_e : Continuous fun t : ℝ ↦ Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) := by
    fun_prop
  have hcont_blk (j : ℕ) : Continuous (dyadicBlockFun M j f) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.smul ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)).smul continuous_const)
  have hfc_partial (N : ℕ) (hNJ : J ≤ N) :
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) •
          (∑ j ∈ Finset.range (N + 1), dyadicBlockFun M j f t) =
      M n (PeriodicHolderSpace.fourierCoeffL n f) := by
    simp_rw [Finset.smul_sum]
    rw [intervalIntegral.integral_finsetSum (f := fun j t ↦
      Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) • dyadicBlockFun M j f t) fun j _ ↦
        (hcont_e.smul (hcont_blk j)).intervalIntegrable _ _, Finset.smul_sum]
    simp_rw [fourierCoeffL_dyadicBlockFun_aux hβ1 M _ n f]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, AddCircle.sum_dyadicWeight_eq_one
      (hJ.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hNJ)),
      Complex.ofReal_one, one_smul]
  have hdiff_le (N : ℕ) (hNJ : J ≤ N) :
      ‖PeriodicHolderSpace.fourierCoeffL n g - M n (PeriodicHolderSpace.fourierCoeffL n f)‖ ≤
        (K_tail / (1 - (2 : ℝ) ^ (-(β : ℝ)))) * ((2 : ℝ) ^ (-(β : ℝ))) ^ N := by
    have hg_int : IntervalIntegrable (fun t : ℝ ↦
        Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) • g t) volume 0 (2 * Real.pi) :=
      (hcont_e.smul g.continuous).intervalIntegrable _ _
    have hs_int : IntervalIntegrable (fun t : ℝ ↦
        Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) •
          ∑ j ∈ Finset.range (N + 1), dyadicBlockFun M j f t) volume 0 (2 * Real.pi) :=
      (hcont_e.smul (continuous_finsetSum _ fun j _ ↦ hcont_blk j)).intervalIntegrable _ _
    rw [PeriodicHolderSpace.fourierCoeffL_def, ← hfc_partial N hNJ, ← smul_sub,
      ← intervalIntegral.integral_sub hg_int hs_int]
    simp_rw [← smul_sub]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (f := fun t : ℝ ↦ Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) •
        (g t - ∑ j ∈ Finset.range (N + 1), dyadicBlockFun M j f t))
      (C := (K_tail / (1 - (2 : ℝ) ^ (-(β : ℝ)))) * ((2 : ℝ) ^ (-(β : ℝ))) ^ N) fun t _ ↦ by
        rw [norm_smul, show -((n : ℂ) * (t : ℂ) * Complex.I) =
            (((-(n : ℝ) * t : ℝ)) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]; exact hrem_norm N t
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hbd_int
    exact (mul_le_mul_of_nonneg_left hbd_int (by positivity)).trans_eq (by
      field_simp [Real.two_pi_pos.ne'])
  have hlim : Tendsto (fun N : ℕ ↦ (K_tail / (1 - (2 : ℝ) ^ (-(β : ℝ)))) *
      ((2 : ℝ) ^ (-(β : ℝ))) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul _
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hlim
    (eventually_atTop.mpr ⟨J, hdiff_le⟩)))

private theorem dyadic_series_periodicHolder_aux [CompleteSpace E] [CompleteSpace F]
    (hβ0 : 0 < β) (hβ1 : β < 1) (M : ℤ → (E →L[ℂ] F)) {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀) (h1 : ∀ k : ℤ, |(k : ℝ)| * ‖M (k + 1) - M k‖ ≤ C₁)
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ C₂)
    (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    ∃ g : PeriodicHolderSpace (2 * Real.pi) β F,
      (∀ t : ℝ, g t = ∑' j : ℕ, dyadicBlockFun M j f t) ∧
      ‖g‖ ≤ mikhlinHolderConstant β C₀ C₁ C₂ * ‖f‖ ∧
      (∀ n : ℤ,
        PeriodicHolderSpace.fourierCoeffL n g = M n (PeriodicHolderSpace.fourierCoeffL n f)) := by
  have hβ0' : (0 : ℝ) < β := by exact_mod_cast hβ0
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  have hq : (2 : ℝ) ^ (-(β : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ0')
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(β : ℝ)) := by positivity
  have hp : 1 < (2 : ℝ) ^ (1 - (β : ℝ)) := Real.one_lt_rpow (by norm_num) h1β
  set A : ℝ := 6 * (6 * C₀ + 9 * C₁ + 3 * C₂); set D : ℝ := 6 * (84 * C₀ + 72 * C₁ + 12 * C₂)
  set Jβ : ℝ := 1 + Real.pi / (1 - (β : ℝ))
  have hA : 0 ≤ A := by positivity
  have hD : 0 ≤ D := by positivity
  have hJβ : 0 ≤ Jβ := by positivity
  have hbd_r (r : ℕ) := dyadicBlockFun_sup_and_deriv_bounds_aux hβ1 inferInstance inferInstance
    inferInstance inferInstance M hC₀ hC₁ hC₂ h0 h1 h2 r f
  have h0_bd (t : ℝ) := dyadicBlockFun_zero_bounds M hC₀ h0 f t
  have hsum_tail_norm (t : ℝ) : Summable fun r : ℕ ↦ ‖dyadicBlockFun M (r + 1) f t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ (hbd_r r).1 t)
      ((summable_geometric_of_lt_one hq0 hq).mul_left (A * Jβ * ‖f‖))
  have hsum_all (t : ℝ) : Summable fun j : ℕ ↦ dyadicBlockFun M j f t :=
    (summable_nat_add_iff 1).mp (hsum_tail_norm t).of_norm
  set S₀ : ℝ := 3 * C₀ + A * Jβ / (1 - (2 : ℝ) ^ (-(β : ℝ))); set H₀ : ℝ := 6 * C₀ + 2 * S₀
  set H₁ : ℝ := (2 * A / (1 - (2 : ℝ) ^ (-(β : ℝ))) +
    2 * D / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) * Jβ
  have hS₀ : 0 ≤ S₀ := by have := sub_pos.mpr hq; positivity
  have hH₀ : 0 ≤ H₀ := by positivity
  have hH₁ : 0 ≤ H₁ := by have := sub_pos.mpr hq; have := sub_pos.mpr hp; positivity
  let gFun : ℝ → F := fun t ↦ ∑' j : ℕ, dyadicBlockFun M j f t
  have hgFun_split (t : ℝ) : gFun t = dyadicBlockFun M 0 f t +
      ∑' r : ℕ, dyadicBlockFun M (r + 1) f t := (hsum_all t).tsum_eq_zero_add
  have hgFun_sup (t : ℝ) : ‖gFun t‖ ≤ S₀ * ‖f‖ := by
    rw [hgFun_split t]
    have htail_s : ‖∑' r : ℕ, dyadicBlockFun M (r + 1) f t‖ ≤
        (A * Jβ / (1 - (2 : ℝ) ^ (-(β : ℝ)))) * ‖f‖ :=
      (norm_tsum_le_tsum_norm (hsum_tail_norm t)).trans ((Summable.tsum_le_tsum
        (fun r ↦ (hbd_r r).1 t) (hsum_tail_norm t)
        ((summable_geometric_of_lt_one hq0 hq).mul_left _)).trans_eq
          (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq, div_eq_mul_inv]; ring))
    exact (norm_add_le _ _).trans ((add_le_add (h0_bd t).1 htail_s).trans_eq (by
      dsimp only [S₀]; ring))
  have hgFun_holder : HolderWith ⟨(H₀ + H₁) * ‖f‖, by positivity⟩ β gFun := by
    refine (holderOnWith_univ (C := _) (r := β) (f := gFun)).mp
      (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    simp only [dist_eq_norm, Real.norm_eq_abs]
    change ‖gFun x - gFun y‖ ≤ (H₀ + H₁) * ‖f‖ * |x - y| ^ (β : ℝ)
    by_cases hxy0 : x = y
    · subst hxy0; rw [sub_self, norm_zero, sub_self, abs_zero, Real.zero_rpow hβ0'.ne', mul_zero]
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy0)
    by_cases hle1 : |x - y| ≤ 1
    · rw [hgFun_split x, hgFun_split y, add_sub_add_comm]
      have h0_diff : ‖dyadicBlockFun M 0 f x - dyadicBlockFun M 0 f y‖ ≤
          3 * C₀ * ‖f‖ * |x - y| ^ (β : ℝ) := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ (hasDerivAt_dyadicBlockFun M 0 f t).differentiableAt)
          (fun t _ ↦ (h0_bd t).2) convex_univ (mem_univ y) (mem_univ x)
        rw [Real.norm_eq_abs] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left (by
          conv_lhs => rw [← Real.rpow_one |x - y|]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hβ1.le) (by positivity))
      have htail_diff := dyadic_holder_sum_bound hβ0 hβ1 (u := fun r ↦ dyadicBlockFun M (r + 1) f)
        (A_s := A * Jβ * ‖f‖) (D_s := D * Jβ * ‖f‖) (by positivity) (by positivity)
        (fun r t ↦ (hasDerivAt_dyadicBlockFun M (r + 1) f t).differentiableAt)
        (fun r t ↦ (hbd_r r).1 t) (fun r t ↦ (hbd_r r).2 t) hpos hle1
      rw [show (2 * (A * Jβ * ‖f‖) / (1 - (2 : ℝ) ^ (-(β : ℝ))) +
          2 * (D * Jβ * ‖f‖) / ((2 : ℝ) ^ (1 - (β : ℝ)) - 1)) = H₁ * ‖f‖ by
        dsimp only [H₁]; ring] at htail_diff
      refine (norm_add_le _ _).trans ((add_le_add h0_diff htail_diff).trans ?_)
      have : 3 * C₀ ≤ H₀ := by dsimp only [H₀]; linarith
      calc 3 * C₀ * ‖f‖ * |x - y| ^ (β : ℝ) + H₁ * ‖f‖ * |x - y| ^ (β : ℝ)
          = (3 * C₀ + H₁) * (‖f‖ * |x - y| ^ (β : ℝ)) := by ring
        _ ≤ (H₀ + H₁) * (‖f‖ * |x - y| ^ (β : ℝ)) := by gcongr
        _ = (H₀ + H₁) * ‖f‖ * |x - y| ^ (β : ℝ) := by ring
    · rw [not_le] at hle1
      have : 2 * S₀ ≤ H₀ + H₁ := by dsimp only [H₀]; linarith
      calc ‖gFun x - gFun y‖ ≤ ‖gFun x‖ + ‖gFun y‖ := norm_sub_le _ _
        _ ≤ 2 * S₀ * ‖f‖ := (add_le_add (hgFun_sup x) (hgFun_sup y)).trans_eq (by ring)
        _ ≤ 2 * S₀ * ‖f‖ * |x - y| ^ (β : ℝ) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hle1.le β.coe_nonneg)
        _ ≤ (H₀ + H₁) * ‖f‖ * |x - y| ^ (β : ℝ) := by gcongr
  let bcf := BoundedContinuousFunction.ofNormedAddCommGroup gFun (hgFun_holder.continuous hβ0)
    (S₀ * ‖f‖) hgFun_sup
  let g : PeriodicHolderSpace (2 * Real.pi) β F := PeriodicHolderSpace.ofBoundedContinuousFunction
    bcf hgFun_holder.memHolder fun t ↦ tsum_congr fun j ↦ periodic_dyadicBlockFun M j f t
  have hg_apply (t : ℝ) : g t = gFun t := PeriodicHolderSpace.ofBoundedContinuousFunction_apply ..
  refine ⟨g, hg_apply, ?_,
    dyadic_series_fourierCoeffL_aux hβ0 hβ1 M f g (fun r t ↦ (hbd_r r).1 t) hg_apply⟩
  have hnorm := PeriodicHolderSpace.norm_le_of_norm_le_of_holderWith (u := g) (M := S₀ * ‖f‖)
    (K := ⟨(H₀ + H₁) * ‖f‖, by positivity⟩) (by positivity)
    (fun t ↦ by rw [hg_apply]; exact hgFun_sup t)
    (by convert hgFun_holder using 1; exact funext hg_apply)
  change ‖g‖ ≤ S₀ * ‖f‖ + (H₀ + H₁) * ‖f‖ at hnorm
  exact hnorm.trans_eq (by simp only [mikhlinHolderConstant, S₀, H₀, H₁, A, D, Jβ]; ring)

end SeriesHelpers

section PublicMultiplier
variable {β : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  (hβ0 : 0 < β) (hβ1 : β < 1) (M : ℤ → (E →L[ℂ] F))
  {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
  (h0 : ∀ k : ℤ, ‖M k‖ ≤ C₀) (h1 : ∀ k : ℤ, |(k : ℝ)| * ‖M (k + 1) - M k‖ ≤ C₁)

/-- **Discrete Mikhlin operator-valued Fourier multiplier theorem** on
`PeriodicHolderSpace (2 * Real.pi) β E` (`0 < β < 1`). Given `M : ℤ → (E →L[ℂ] F)` with uniform
bounds `‖M k‖ ≤ C₀`, `|k| ‖M (k + 1) - M k‖ ≤ C₁`, and `k² ‖Δ² M(k)‖ ≤ C₂`, constructs the unique
bounded `ℂ`-linear multiplier operator `T : C_{2π}^{0,β}(ℝ, E) →L[ℂ] C_{2π}^{0,β}(ℝ, F)`
satisfying `fourierCoeffL n (T f) = M n (fourierCoeffL n f)` for all `n : ℤ`. -/
def periodicHolderMultiplierCLM (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ C₂) :
    PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ] PeriodicHolderSpace (2 * Real.pi) β F :=
  have hspec (f) := (dyadic_series_periodicHolder_aux hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2 f).choose_spec
  LinearMap.mkContinuous
    { toFun := fun f ↦ (dyadic_series_periodicHolder_aux hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2 f).choose
      map_add' := fun f₁ f₂ ↦ PeriodicHolderSpace.ext_fourierCoeffL fun n ↦ by
        rw [(hspec (f₁ + f₂)).2.2 n, map_add, map_add, map_add, (hspec f₁).2.2 n, (hspec f₂).2.2 n]
      map_smul' := fun c f ↦ PeriodicHolderSpace.ext_fourierCoeffL fun n ↦ by
        rw [(hspec (c • f)).2.2 n, RingHom.id_apply, map_smul, map_smul, map_smul,
          (hspec f).2.2 n] }
    (mikhlinHolderConstant β C₀ C₁ C₂) (fun f ↦ (hspec f).2.1)

/-- Exact Fourier-coefficient action of `periodicHolderMultiplierCLM`. -/
@[simp]
theorem fourierCoeffL_periodicHolderMultiplierCLM
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ C₂)
    (n : ℤ) (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    PeriodicHolderSpace.fourierCoeffL n
        (periodicHolderMultiplierCLM hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2 f) =
      M n (PeriodicHolderSpace.fourierCoeffL n f) :=
  (dyadic_series_periodicHolder_aux hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2 f).choose_spec.2.2 n

/-- Explicit operator-norm bound for `periodicHolderMultiplierCLM`. -/
theorem norm_periodicHolderMultiplierCLM_le
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ C₂) :
    ‖periodicHolderMultiplierCLM (β := β) hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2‖ ≤
      mikhlinHolderConstant β C₀ C₁ C₂ :=
  LinearMap.mkContinuous_norm_le _ (mikhlinHolderConstant_nonneg hβ0 hβ1 hC₀ hC₁ hC₂)
    fun f ↦ (dyadic_series_periodicHolder_aux hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2 f).choose_spec.2.1

/-- Uniqueness of any periodic Hölder multiplier with Fourier symbol `M`. -/
theorem periodicHolderMultiplierCLM_unique
    (h2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖AddCircle.centeredDiff2 M k‖ ≤ C₂)
    {T : PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ] PeriodicHolderSpace (2 * Real.pi) β F}
    (hT : ∀ (n : ℤ) (f : PeriodicHolderSpace (2 * Real.pi) β E),
      PeriodicHolderSpace.fourierCoeffL n (T f) = M n (PeriodicHolderSpace.fourierCoeffL n f)) :
    T = periodicHolderMultiplierCLM hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2 :=
  ContinuousLinearMap.ext fun f ↦ PeriodicHolderSpace.ext_fourierCoeffL (E := F) fun n ↦ by
    rw [hT n f, fourierCoeffL_periodicHolderMultiplierCLM]

/-- Discrete Mikhlin multiplier theorem stated with forward second differences
`Δ²_+ M(k) = M(k + 2) - 2 M(k + 1) + M(k)`. -/
def periodicHolderMultiplierForwardCLM
    (h2f : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖M (k + 2) - (2 : ℤ) • M (k + 1) + M k‖ ≤ C₂) :
    PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ] PeriodicHolderSpace (2 * Real.pi) β F :=
  periodicHolderMultiplierCLM hβ0 hβ1 M hC₀ hC₁ (by positivity) h0 h1
    (centeredDiff2_bound_of_forwardDiff2 hC₀ hC₂ h0 h2f)

@[simp]
theorem fourierCoeffL_periodicHolderMultiplierForwardCLM
    (h2f : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖M (k + 2) - (2 : ℤ) • M (k + 1) + M k‖ ≤ C₂)
    (n : ℤ) (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    PeriodicHolderSpace.fourierCoeffL n
        (periodicHolderMultiplierForwardCLM hβ0 hβ1 M hC₀ hC₁ hC₂ h0 h1 h2f f) =
      M n (PeriodicHolderSpace.fourierCoeffL n f) :=
  fourierCoeffL_periodicHolderMultiplierCLM hβ0 hβ1 M hC₀ hC₁ _ h0 h1 _ n f

end PublicMultiplier
end PeriodicHolderMultiplier
end TauCeti

/-! ### 2. Imaginary-Axis Resolvent Condition and Automatic Mikhlin Bounds -/

namespace LinearPMap

section ImaginaryResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Arendt–Batty–Bu imaginary-axis resolvent condition**: `iℤ ⊆ ρ(A)` and the weighted resolvent
norms `‖k R(ik, A)‖` (`k : ℤ`) are uniformly bounded. -/
def HasBoundedImaginaryResolvent (A : E →ₗ.[ℂ] E) : Prop :=
  (∀ k : ℤ, (k : ℂ) * Complex.I ∈ A.resolventSet) ∧
    BddAbove (Set.range fun k : ℤ ↦ ‖(k : ℂ) • A.resolvent ((k : ℂ) * Complex.I)‖)

theorem hasBoundedImaginaryResolvent_def (A : E →ₗ.[ℂ] E) :
    A.HasBoundedImaginaryResolvent ↔
      (∀ k : ℤ, (k : ℂ) * Complex.I ∈ A.resolventSet) ∧
        BddAbove (Set.range fun k : ℤ ↦ ‖(k : ℂ) • A.resolvent ((k : ℂ) * Complex.I)‖) := Iff.rfl

/-- Explicit constant characterization of `HasBoundedImaginaryResolvent A`. -/
theorem hasBoundedImaginaryResolvent_iff (A : E →ₗ.[ℂ] E) :
    A.HasBoundedImaginaryResolvent ↔
      (∀ k : ℤ, (k : ℂ) * Complex.I ∈ A.resolventSet) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℤ, |(k : ℝ)| * ‖A.resolvent ((k : ℂ) * Complex.I)‖ ≤ K := by
  rw [hasBoundedImaginaryResolvent_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨K, hK⟩ ↦ ⟨max K 0, le_max_right _ _, fun k ↦ ?_⟩,
    fun ⟨K, _, hK⟩ ↦ ⟨K, ?_⟩⟩
  · have hk : ‖(k : ℂ) • A.resolvent ((k : ℂ) * Complex.I)‖ ≤ K := hK ⟨k, rfl⟩
    rw [norm_smul, Complex.norm_intCast] at hk; exact hk.trans (le_max_left _ _)
  · rintro _ ⟨k, rfl⟩; dsimp only; rw [norm_smul, Complex.norm_intCast]; exact hK k

/-- `HasBoundedImaginaryResolvent A` implies `0 ∈ A.resolventSet`. -/
theorem HasBoundedImaginaryResolvent.zero_mem_resolventSet {A : E →ₗ.[ℂ] E}
    (hA : A.HasBoundedImaginaryResolvent) : (0 : ℂ) ∈ A.resolventSet := by
  simpa using hA.1 0

/-- `HasBoundedImaginaryResolvent A` implies `A` is closed. -/
theorem HasBoundedImaginaryResolvent.isClosed {A : E →ₗ.[ℂ] E}
    (hA : A.HasBoundedImaginaryResolvent) : A.IsClosed :=
  isClosed_of_mem_resolventSet hA.zero_mem_resolventSet

/-- Existence of a uniform constant `K ≥ 0` bounding both `‖R(ik, A)‖` and `|k| ‖R(ik, A)‖`. -/
theorem HasBoundedImaginaryResolvent.exists_resolvent_bound {A : E →ₗ.[ℂ] E}
    (hA : A.HasBoundedImaginaryResolvent) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ k : ℤ, ‖A.resolvent ((k : ℂ) * Complex.I)‖ ≤ K) ∧
      (∀ k : ℤ, |(k : ℝ)| * ‖A.resolvent ((k : ℂ) * Complex.I)‖ ≤ K) := by
  obtain ⟨_, K₀, hK₀, hbd⟩ := (hasBoundedImaginaryResolvent_iff A).mp hA
  refine ⟨max K₀ ‖A.resolvent 0‖, hK₀.trans (le_max_left _ _), fun k ↦ ?_,
    fun k ↦ (hbd k).trans (le_max_left _ _)⟩
  by_cases hk : k = 0
  · subst hk; simp
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    exact (le_mul_of_one_le_left (norm_nonneg _) hk1).trans ((hbd k).trans (le_max_left _ _))

/-- Discrete resolvent difference identity along the imaginary integers:
`R(i(k+1), A) - R(ik, A) = -i R(i(k+1), A) R(ik, A)`. -/
private theorem resolvent_int_succ_sub {A : E →ₗ.[ℂ] E}
    (hres : ∀ k : ℤ, (k : ℂ) * Complex.I ∈ A.resolventSet) (k : ℤ) :
    A.resolvent (((k + 1 : ℤ) : ℂ) * Complex.I) - A.resolvent ((k : ℂ) * Complex.I) =
      (-Complex.I) • (A.resolvent (((k + 1 : ℤ) : ℂ) * Complex.I) ∘L
        A.resolvent ((k : ℂ) * Complex.I)) := by
  rw [resolvent_sub_resolvent (hres (k + 1)) (hres k)]; congr 1; push_cast; ring

/-- Centered second difference identity for `k ↦ R(ik, A)` along `iℤ`:
`Δ² R(ik) = -2 R(i(k+1)) R(ik) R(i(k-1))`. -/
theorem centeredDiff2_resolvent_int {A : E →ₗ.[ℂ] E}
    (hres : ∀ k : ℤ, (k : ℂ) * Complex.I ∈ A.resolventSet) (k : ℤ) :
    AddCircle.centeredDiff2 (fun j : ℤ ↦ A.resolvent ((j : ℂ) * Complex.I)) k =
      (-2 : ℂ) • (A.resolvent (((k + 1 : ℤ) : ℂ) * Complex.I) ∘L
        (A.resolvent ((k : ℂ) * Complex.I) ∘L A.resolvent (((k - 1 : ℤ) : ℂ) * Complex.I))) := by
  let R : ℤ → (E →L[ℂ] E) := fun j ↦ A.resolvent ((j : ℂ) * Complex.I)
  have h1 := resolvent_int_succ_sub hres k
  have h2 := resolvent_int_succ_sub hres (k - 1); rw [sub_add_cancel] at h2
  have h3 : R (k + 1) - R (k - 1) = (-2 * Complex.I) • (R (k + 1) ∘L R (k - 1)) := by
    rw [resolvent_sub_resolvent (hres (k + 1)) (hres (k - 1))]; congr 1; push_cast; ring
  change AddCircle.centeredDiff2 R k = (-2 : ℂ) • (R (k + 1) ∘L (R k ∘L R (k - 1)))
  rw [show AddCircle.centeredDiff2 R k = (R (k + 1) - R k) - (R k - R (k - 1)) by
      rw [AddCircle.centeredDiff2_def, two_zsmul]; abel,
    h1, h2, resolvent_comm (hres k) (hres (k - 1)), ← smul_sub, ← ContinuousLinearMap.sub_comp,
    h3, ContinuousLinearMap.smul_comp, smul_smul, ContinuousLinearMap.comp_assoc,
    resolvent_comm (hres (k - 1)) (hres k)]
  congr 1; calc (-Complex.I) * (-2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
    _ = -2 := by rw [Complex.I_mul_I]; ring

/-- Automatic discrete Mikhlin bounds for both `M(k) = R(ik, A)` and `M'(k) = (ik) R(ik, A)`
under `A.HasBoundedImaginaryResolvent`. -/
theorem HasBoundedImaginaryResolvent.mikhlin_bounds {A : E →ₗ.[ℂ] E}
    (hA : A.HasBoundedImaginaryResolvent) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ k : ℤ, ‖A.resolvent ((k : ℂ) * Complex.I)‖ ≤ K) ∧
      (∀ k : ℤ, |(k : ℝ)| *
        ‖A.resolvent (((k + 1 : ℤ) : ℂ) * Complex.I) - A.resolvent ((k : ℂ) * Complex.I)‖ ≤
          K ^ 2) ∧
      (∀ k : ℤ, (k : ℝ) ^ 2 *
        ‖AddCircle.centeredDiff2 (fun j : ℤ ↦ A.resolvent ((j : ℂ) * Complex.I)) k‖ ≤
          4 * K ^ 3) ∧
      (∀ k : ℤ, ‖((k : ℂ) * Complex.I) • A.resolvent ((k : ℂ) * Complex.I)‖ ≤ K) ∧
      (∀ k : ℤ, |(k : ℝ)| *
        ‖(((k + 1 : ℤ) : ℂ) * Complex.I) • A.resolvent (((k + 1 : ℤ) : ℂ) * Complex.I) -
          ((k : ℂ) * Complex.I) • A.resolvent ((k : ℂ) * Complex.I)‖ ≤ 2 * K + 2 * K ^ 2) ∧
      (∀ k : ℤ, (k : ℝ) ^ 2 *
        ‖AddCircle.centeredDiff2 (fun j : ℤ ↦
          ((j : ℂ) * Complex.I) • A.resolvent ((j : ℂ) * Complex.I)) k‖ ≤
          8 * K ^ 2 + 8 * K ^ 3) := by
  obtain ⟨K, hK0, hR0, hkR⟩ := hA.exists_resolvent_bound
  have hres := hA.1
  let R : ℤ → (E →L[ℂ] E) := fun j ↦ A.resolvent ((j : ℂ) * Complex.I)
  have hstep (k d : ℤ) (hd : |d| ≤ 1) : |(k : ℝ)| * ‖R (k + d)‖ ≤ 2 * K := by
    by_cases h0 : k + d = 0
    · have hk1 : |(k : ℝ)| ≤ 1 := by
        exact_mod_cast (by rw [show k = -d by omega, abs_neg]; exact hd : |k| ≤ 1)
      rw [h0]
      exact (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)).trans
        ((one_mul _).le.trans ((hR0 0).trans (by linarith)))
    · have hle : |(k : ℝ)| ≤ 2 * |((k + d : ℤ) : ℝ)| := by
        have h1 : 1 ≤ |k + d| := Int.one_le_abs h0
        have h2 : |k| ≤ |k + d| + |d| := by simpa [add_sub_cancel_right] using abs_sub (k + d) d
        exact_mod_cast (by linarith : |k| ≤ 2 * |k + d|)
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans <|
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hkR (k + d)) (by norm_num))
  have hstep_succ (k : ℤ) : |(k : ℝ)| * ‖R (k + 1)‖ ≤ 2 * K := hstep k 1 (by norm_num)
  have hstep_pred (k : ℤ) : |(k : ℝ)| * ‖R (k - 1)‖ ≤ 2 * K := by
    simpa [sub_eq_add_neg] using hstep k (-1) (by norm_num)
  have hcomp3 (k : ℤ) : ‖R (k + 1) ∘L (R k ∘L R (k - 1))‖ ≤ ‖R (k + 1)‖ * ‖R k‖ * ‖R (k - 1)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [mul_assoc]; gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
  refine ⟨K, hK0, hR0, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [resolvent_int_succ_sub hres k, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (R (k + 1)) (R k))
      (abs_nonneg (k : ℝ))
    have := mul_le_mul (hR0 (k + 1)) (hkR k) (by positivity) hK0
    nlinarith
  · rw [centeredDiff2_resolvent_int hres k, norm_smul, norm_neg, Complex.norm_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (hcomp3 k) (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2)
    have h2 := mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (hR0 (k + 1)) (by norm_num : (0 : ℝ) ≤ 2))
      (hkR k) (by positivity) (by positivity)) (hstep_pred k) (by positivity) (by positivity)
    rw [← sq_abs (k : ℝ)] at h1 ⊢; linarith
  · rw [norm_smul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one]; exact hkR k
  · have hrew : (((k + 1 : ℤ) : ℂ) * Complex.I) • R (k + 1) - ((k : ℂ) * Complex.I) • R k =
        Complex.I • R (k + 1) + (k : ℂ) • (R (k + 1) ∘L R k) := by
      have h1 : (((k + 1 : ℤ) : ℂ) * Complex.I) • R (k + 1) - ((k : ℂ) * Complex.I) • R k =
          Complex.I • R (k + 1) + ((k : ℂ) * Complex.I) • (R (k + 1) - R k) := by
        push_cast; rw [add_mul, one_mul, add_smul, smul_sub]; abel
      rw [h1, resolvent_int_succ_sub hres k, smul_smul]; congr 2
      linear_combination -(k : ℂ) * Complex.I_mul_I
    rw [hrew]
    have htri : ‖Complex.I • R (k + 1) + (k : ℂ) • (R (k + 1) ∘L R k)‖ ≤
        ‖R (k + 1)‖ + |(k : ℝ)| * (‖R (k + 1)‖ * ‖R k‖) :=
      (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Complex.norm_I, one_mul]) (by
        rw [norm_smul, Complex.norm_intCast]; gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _))
    have hprod := mul_le_mul (hstep_succ k) (hkR k) (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg (k : ℝ))
    linarith [hstep_succ k]
  · have hL := AddCircle.centeredDiff2_smul (fun j : ℤ ↦ (j : ℂ) * Complex.I) R k
    simp only [show (((k + 1 : ℤ) : ℂ) * Complex.I) - ((k : ℂ) * Complex.I) = Complex.I by
        push_cast; ring,
      show ((k : ℂ) * Complex.I) - (((k - 1 : ℤ) : ℂ) * Complex.I) = Complex.I by push_cast; ring,
      show (((k + 1 : ℤ) : ℂ) * Complex.I) - 2 * ((k : ℂ) * Complex.I) +
        (((k - 1 : ℤ) : ℂ) * Complex.I) = 0 by push_cast; ring, zero_smul, add_zero] at hL
    have h2 := resolvent_int_succ_sub hres (k - 1); rw [sub_add_cancel] at h2
    rw [hL, centeredDiff2_resolvent_int hres k, resolvent_int_succ_sub hres k, h2]
    let t₁ := ((k : ℂ) * Complex.I) • ((-2 : ℂ) • (R (k + 1) ∘L (R k ∘L R (k - 1))))
    let t₂ := Complex.I • ((-Complex.I) • (R (k + 1) ∘L R k))
    let t₃ := Complex.I • ((-Complex.I) • (R k ∘L R (k - 1)))
    have ha : ‖t₁‖ ≤ 2 * |(k : ℝ)| * (‖R (k + 1)‖ * ‖R k‖ * ‖R (k - 1)‖) := by
      dsimp only [t₁]
      rw [norm_smul, norm_smul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
        norm_neg, Complex.norm_ofNat, ← mul_assoc, mul_comm |(k : ℝ)| 2]
      gcongr; exact hcomp3 k
    have hb : ‖t₂‖ ≤ ‖R (k + 1)‖ * ‖R k‖ := by
      simp only [t₂, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hc : ‖t₃‖ ≤ ‖R k‖ * ‖R (k - 1)‖ := by
      simp only [t₃, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hP1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hstep_succ k)
      (by norm_num : (0 : ℝ) ≤ 2)) (hkR k) (by positivity) (by positivity))
      (hstep_pred k) (by positivity) (by positivity)
    have hP2 := mul_le_mul (hstep_succ k) (hkR k) (by positivity) (by positivity)
    have hP3 := mul_le_mul (hkR k) (hstep_pred k) (by positivity) hK0
    have hmul : (k : ℝ) ^ 2 * ‖t₁ + t₂ + t₃‖ ≤ (k : ℝ) ^ 2 *
        (2 * |(k : ℝ)| * (‖R (k + 1)‖ * ‖R k‖ * ‖R (k - 1)‖) +
          ‖R (k + 1)‖ * ‖R k‖ + ‖R k‖ * ‖R (k - 1)‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_add_le (t₁ + t₂) t₃, norm_add_le t₁ t₂])
        (sq_nonneg _)
    change (k : ℝ) ^ 2 * ‖t₁ + t₂ + t₃‖ ≤ 8 * K ^ 2 + 8 * K ^ 3
    rw [← sq_abs (k : ℝ)] at hmul ⊢; linarith [sq_nonneg K]

end ImaginaryResolvent
end LinearPMap

/-! ### 3. The Arendt–Batty–Bu Maximal-Regularity Theorem on `ℝ` and `[0, 2π]` -/

namespace TauCeti

section ArendtBattyBu

local instance factTwoPiABB : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Periodic extension of a `β`-Hölder function on `[0, 2π]` with matching endpoints
`f 0 = f (2 * π)` to `PeriodicHolderSpace (2 * Real.pi) β E`. -/
private def periodicExtensionOfIccFun {E : Type*} (f : ℝ → E) (t : ℝ) : E :=
  f (t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))

private theorem periodicExtensionOfIcc_exists {β C : ℝ≥0} (hβ0 : 0 < β) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf0 : f 0 = f (2 * Real.pi)) (hfH : HolderOnWith C β f (Icc 0 (2 * Real.pi))) :
    ∃ g : PeriodicHolderSpace (2 * Real.pi) β E,
      ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), g t = f t := by
  let T : ℝ := 2 * Real.pi; have hT : 0 < T := Real.two_pi_pos
  let rem : ℝ → ℝ := fun t ↦ t - (⌊t / T⌋ : ℝ) * T
  let g : ℝ → E := periodicExtensionOfIccFun f
  have hrem_mem (t : ℝ) : rem t ∈ Icc 0 T :=
    ⟨by have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); dsimp only [rem]; linarith,
     by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); dsimp only [rem]; linarith⟩
  have hg_per : Function.Periodic g T := fun t ↦ by
    dsimp only [g, periodicExtensionOfIccFun, T]; congr 1
    rw [add_div, div_self hT.ne', Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  have hfg (t : ℝ) (ht : t ∈ Icc 0 T) : g t = f t := by
    dsimp only [g, periodicExtensionOfIccFun, T]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [div_self hT.ne', show ⌊(1 : ℝ)⌋ = 1 by norm_num, Int.cast_one, one_mul, sub_self, hf0]
    · rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr hlt⟩,
        Int.cast_zero, zero_mul, sub_zero]
  have hdist {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      ‖f a - f b‖ ≤ (C : ℝ) * (b - a) ^ (β : ℝ) := by
    have h1 := hfH.dist_le ha hb
    rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  have hsup (t : ℝ) : ‖g t‖ ≤ ‖f 0‖ + (C : ℝ) * T ^ (β : ℝ) := by
    have h1 := hdist ⟨le_rfl, hT.le⟩ (hrem_mem t) (hrem_mem t).1
    rw [sub_zero, norm_sub_rev] at h1
    have h2 : ‖g t - f 0‖ ≤ (C : ℝ) * T ^ (β : ℝ) := h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hrem_mem t).1 (hrem_mem t).2 β.coe_nonneg) C.2)
    linarith [show ‖g t‖ ≤ ‖g t - f 0‖ + ‖f 0‖ by simpa using norm_add_le (g t - f 0) (f 0)]
  have hHolder : HolderWith (2 * C) β g := by
    refine (holderOnWith_univ (C := 2 * C) (r := β) (f := g)).mp
      (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    have hsym (u v : ℝ) (huv : u ≤ v) : ‖g u - g v‖ ≤ (2 * (C : ℝ)) * |u - v| ^ (β : ℝ) := by
      let m : ℤ := ⌊u / T⌋; let u' : ℝ := u - (m : ℝ) * T; let v' : ℝ := v - (m : ℝ) * T
      have hu' : u' ∈ Icc 0 T := hrem_mem u
      have huv' : u' ≤ v' := by dsimp only [u', v']; linarith
      have hgv : g v = g v' := by
        dsimp only [g, periodicExtensionOfIccFun, v', T]
        rw [sub_div, mul_div_cancel_right₀ _ hT.ne', Int.floor_sub_intCast, Int.cast_sub]; ring_nf
      have habs : |u - v| = v' - u' := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; dsimp only [u', v']; ring
      change ‖f u' - g v‖ ≤ _; rw [hgv, habs]
      by_cases hv1 : v' ≤ T
      · rw [hfg v' ⟨hu'.1.trans huv', hv1⟩]
        exact (hdist hu' ⟨hu'.1.trans huv', hv1⟩ huv').trans
          (mul_le_mul_of_nonneg_right (by linarith [C.coe_nonneg]) (by positivity))
      · by_cases hv2 : v' ≤ 2 * T
        · have hvT : v' - T ∈ Icc 0 T := ⟨by linarith, by linarith⟩
          rw [show g v' = f (v' - T) by
            have h1 := hg_per (v' - T); rwa [sub_add_cancel, hfg _ hvT] at h1]
          have h1 : ‖f u' - f T‖ ≤ (C : ℝ) * (v' - u') ^ (β : ℝ) :=
            (hdist hu' ⟨hT.le, le_rfl⟩ hu'.2).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [hu'.2]) (by linarith) β.coe_nonneg) C.2)
          have h2 : ‖f 0 - f (v' - T)‖ ≤ (C : ℝ) * (v' - u') ^ (β : ℝ) :=
            (hdist ⟨le_rfl, hT.le⟩ hvT hvT.1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [hvT.1]) (by linarith [hu'.2]) β.coe_nonneg) C.2)
          linarith [show ‖f u' - f (v' - T)‖ ≤ ‖f u' - f T‖ + ‖f 0 - f (v' - T)‖ by
            rw [hf0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _]
        · have h1 : ‖f 0 - f u'‖ ≤ (C : ℝ) * (v' - u') ^ (β : ℝ) :=
            (hdist ⟨le_rfl, hT.le⟩ hu' hu'.1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [hu'.1]) (by linarith [hu'.2]) β.coe_nonneg) C.2)
          have h2 : ‖f 0 - f (rem v')‖ ≤ (C : ℝ) * (v' - u') ^ (β : ℝ) :=
            (hdist ⟨le_rfl, hT.le⟩ (hrem_mem v') (hrem_mem v').1).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [(hrem_mem v').1])
                (by linarith [(hrem_mem v').2, hu'.2]) β.coe_nonneg) C.2)
          linarith [show ‖f u' - g v'‖ ≤ ‖f 0 - f u'‖ + ‖f 0 - f (rem v')‖ by
            dsimp only [g, periodicExtensionOfIccFun, rem]; rw [norm_sub_rev (f 0) (f u')]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _]
    simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_ofNat]
    rcases le_total x y with hxy | hyx
    · exact hsym x y hxy
    · rw [norm_sub_rev, abs_sub_comm]; exact hsym y x hyx
  let bcf := BoundedContinuousFunction.ofNormedAddCommGroup g (hHolder.continuous hβ0)
    (‖f 0‖ + (C : ℝ) * T ^ (β : ℝ)) hsup
  exact ⟨PeriodicHolderSpace.ofBoundedContinuousFunction bcf hHolder.memHolder hg_per,
    fun t ht ↦ (PeriodicHolderSpace.ofBoundedContinuousFunction_apply bcf hHolder.memHolder
      hg_per t).trans (hfg t ht)⟩

section MainABB

variable {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Internal helper: if `u, v ∈ PeriodicHolderSpace (2π) β E` (`β < 1`) satisfy
`fourierCoeffL k v = (k * I) • fourierCoeffL k u` for all `k : ℤ`, then `HasDerivAt u (v t) t`. -/
private theorem hasDerivAt_of_fourierCoeffL_eq_smul [CompleteSpace E] (hβ1 : β < 1)
    {u v : PeriodicHolderSpace (2 * Real.pi) β E}
    (hfc : ∀ k : ℤ, PeriodicHolderSpace.fourierCoeffL k v =
      ((k : ℂ) * Complex.I) • PeriodicHolderSpace.fourierCoeffL k u) :
    ∀ t : ℝ, HasDerivAt (u : ℝ → E) (v t) t := by
  let wFun : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  have hw_deriv (t : ℝ) : HasDerivAt wFun (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (v.continuous.intervalIntegrable 0 t)
      (v.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) v.continuous.continuousAt
  have hv_int0 : ∫ s in (0 : ℝ)..(2 * Real.pi), v s = 0 := by
    have h0 := hfc 0
    simp only [Int.cast_zero, zero_mul, zero_smul, PeriodicHolderSpace.fourierCoeffL_def, neg_zero,
      Complex.exp_zero, one_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hw_per : Function.Periodic wFun (2 * Real.pi) := fun t ↦ by
    dsimp only [wFun]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (v.continuous.intervalIntegrable 0 (2 * Real.pi))
      (v.continuous.intervalIntegrable (2 * Real.pi) (t + 2 * Real.pi)), hv_int0, zero_add]
    simpa only [zero_add, v.apply_add_period] using
      (intervalIntegral.integral_comp_add_right (v : ℝ → E) (2 * Real.pi) (a := 0) (b := t)).symm
  have hw_lip : LipschitzWith ‖v‖₊ wFun :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hw_deriv t).differentiableAt) fun t ↦ by
      rw [(hw_deriv t).deriv]; exact_mod_cast v.norm_apply_le t
  have hw_bd (t : ℝ) : ‖wFun t‖ ≤ 2 * Real.pi * ‖v‖ := by
    let m : ℤ := ⌊t / (2 * Real.pi)⌋; let r : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have hr0 : 0 ≤ r := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
      dsimp only [r]; linarith
    have hr1 : r ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
      dsimp only [r]; linarith
    rw [show wFun t = wFun r by
      have h := hw_per.int_mul m r
      rwa [show r + (m : ℝ) * (2 * Real.pi) = t by dsimp [r]; ring] at h]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
      (C := ‖v‖) fun s _ ↦ v.norm_apply_le s
    rw [sub_zero, abs_of_nonneg hr0] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hr1 (norm_nonneg v)).trans_eq (mul_comm _ _))
  let wH : PeriodicHolderSpace (2 * Real.pi) β E :=
    PeriodicHolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup wFun hw_lip.continuous (2 * Real.pi * ‖v‖)
        hw_bd) (holderWith_of_lipschitzWith hβ1.le (by positivity) hw_bd hw_lip).memHolder hw_per
  have hwH_apply (t : ℝ) : wH t = wFun t := PeriodicHolderSpace.ofBoundedContinuousFunction_apply ..
  let wC1 : PeriodicC1HolderSpace (2 * Real.pi) β E :=
    ⟨wH, v, fun t ↦ by convert hw_deriv t using 1; exact funext hwH_apply⟩
  let c₀ : E := PeriodicHolderSpace.fourierCoeffL 0 (u - wH)
  have hdiff_const : u = wH + PeriodicHolderSpace.const (T := 2 * Real.pi) (β := β) c₀ := by
    refine PeriodicHolderSpace.ext_fourierCoeffL fun k ↦ ?_
    rw [map_add, show PeriodicHolderSpace.const (T := 2 * Real.pi) (β := β) c₀ =
      PeriodicHolderSpace.expModeL hβ1.le 0 c₀ from PeriodicHolderSpace.ext fun _ ↦ by simp,
      PeriodicHolderSpace.fourierCoeffL_expModeL]
    by_cases hk : k = 0
    · subst hk; simp [c₀]
    · simp only [hk, ↓reduceIte, add_zero]
      exact smul_right_injective E (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)
        (show ((k : ℂ) * Complex.I) • PeriodicHolderSpace.fourierCoeffL k u =
            ((k : ℂ) * Complex.I) • PeriodicHolderSpace.fourierCoeffL k wH by
          rw [← hfc k, PeriodicC1HolderSpace.fourierCoeffL_derivHolder k wC1])
  intro t
  have h1 := (hw_deriv t).add (hasDerivAt_const t c₀); rw [add_zero] at h1
  convert h1 using 1; funext s
  rw [hdiff_const, PeriodicHolderSpace.add_apply, hwH_apply, PeriodicHolderSpace.const_apply]; rfl

section SolutionOperators
variable [CompleteSpace E] (hβ0 : 0 < β) (hβ1 : β < 1) {A : E →ₗ.[ℂ] E}
  (hA : A.HasBoundedImaginaryResolvent)

private def abbDerivMultiplierCLM :
    PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ] PeriodicHolderSpace (2 * Real.pi) β E :=
  let hK := hA.mikhlin_bounds.choose_spec; have hK0 : 0 ≤ hA.mikhlin_bounds.choose := hK.1
  periodicHolderMultiplierCLM (β := β) (E := E) (F := E) hβ0 hβ1
    (fun k : ℤ ↦ ((k : ℂ) * Complex.I) • A.resolvent ((k : ℂ) * Complex.I))
    hK0 (by positivity) (by positivity) hK.2.2.2.2.1 hK.2.2.2.2.2.1 hK.2.2.2.2.2.2

/-- Bundled `ℂ`-linear Arendt–Batty–Bu solution operator
`C_{2π}^{0,β}(ℝ, E) →L[ℂ] C_{2π}^{1,β}(ℝ, E)` mapping `f` to the unique `2π`-periodic `C^{1,β}`
solution `u` of `u'(t) = A u(t) + f(t)`. -/
def abbSolutionC1CLM :
    PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ] PeriodicC1HolderSpace (2 * Real.pi) β E :=
  let hK := hA.mikhlin_bounds.choose_spec; have hK0 : 0 ≤ hA.mikhlin_bounds.choose := hK.1
  let T₀ := periodicHolderMultiplierCLM (β := β) (E := E) (F := E) hβ0 hβ1
    (fun k : ℤ ↦ A.resolvent ((k : ℂ) * Complex.I)) hK0 (by positivity) (by positivity)
    hK.2.1 hK.2.2.1 hK.2.2.2.1
  let T₁ := abbDerivMultiplierCLM hβ0 hβ1 hA
  have hderiv (f : PeriodicHolderSpace (2 * Real.pi) β E) :
      ∀ t : ℝ, HasDerivAt (T₀ f : ℝ → E) (T₁ f t) t :=
    hasDerivAt_of_fourierCoeffL_eq_smul hβ1 fun k ↦ by
      dsimp only [T₀, T₁, abbDerivMultiplierCLM]
      rw [fourierCoeffL_periodicHolderMultiplierCLM, fourierCoeffL_periodicHolderMultiplierCLM]; rfl
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨T₀ f, T₁ f, hderiv f⟩
      map_add' := fun f₁ f₂ ↦ PeriodicC1HolderSpace.toHolder_injective (map_add T₀ f₁ f₂)
      map_smul' := fun c f ↦ PeriodicC1HolderSpace.toHolder_injective (map_smul T₀ c f) }
    (‖T₀‖ + ‖T₁‖) fun f ↦ by
      change ‖T₀ f‖ + ‖T₁ f‖ ≤ (‖T₀‖ + ‖T₁‖) * ‖f‖
      rw [add_mul]; exact add_le_add (T₀.le_opNorm f) (T₁.le_opNorm f)

/-- Exact Fourier coefficients of `(abbSolutionC1CLM hβ0 hβ1 hA f).toHolder`. -/
@[simp]
theorem fourierCoeffL_abbSolutionC1CLM_toHolder (k : ℤ)
    (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    PeriodicHolderSpace.fourierCoeffL k (abbSolutionC1CLM hβ0 hβ1 hA f).toHolder =
      A.resolvent ((k : ℂ) * Complex.I) (PeriodicHolderSpace.fourierCoeffL k f) :=
  fourierCoeffL_periodicHolderMultiplierCLM hβ0 hβ1 _ _ _ _ _ _ _ k f

/-- Exact Fourier coefficients of `(abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder`. -/
@[simp]
theorem fourierCoeffL_abbSolutionC1CLM_derivHolder (k : ℤ)
    (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    PeriodicHolderSpace.fourierCoeffL k (abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder =
      ((k : ℂ) * Complex.I) •
        A.resolvent ((k : ℂ) * Complex.I) (PeriodicHolderSpace.fourierCoeffL k f) := by
  dsimp only [abbSolutionC1CLM, abbDerivMultiplierCLM]
  exact fourierCoeffL_periodicHolderMultiplierCLM hβ0 hβ1 _ _ _ _ _ _ _ k f

/-- Representation `u = -R(0, A) ∘ (u' - f)` in `PeriodicHolderSpace`, which immediately yields
pointwise domain membership `u(t) ∈ D(A)` and `A u(t) = u'(t) - f(t)`. -/
theorem abbSolutionC1CLM_toHolder_eq_compLeftCLM (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    (abbSolutionC1CLM hβ0 hβ1 hA f).toHolder =
      PeriodicHolderSpace.compLeftCLM (-A.resolvent 0)
        ((abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder - f) := by
  refine PeriodicHolderSpace.ext_fourierCoeffL fun k ↦ ?_
  rw [PeriodicHolderSpace.fourierCoeffL_compLeftCLM, map_sub,
    fourierCoeffL_abbSolutionC1CLM_toHolder, fourierCoeffL_abbSolutionC1CLM_derivHolder]
  have hmem := A.resolvent_mem_domain (hA.1 k) (PeriodicHolderSpace.fourierCoeffL k f)
  rw [(A.apply_resolvent (hA.1 k) (PeriodicHolderSpace.fourierCoeffL k f)).symm, neg_apply]
  have h0 := A.resolvent_smul_sub_apply hA.zero_mem_resolventSet
    ⟨A.resolvent ((k : ℂ) * Complex.I) (PeriodicHolderSpace.fourierCoeffL k f), hmem⟩
  simpa only [zero_smul, zero_sub, map_neg] using h0.symm

/-- Every value `abbSolutionC1CLM hβ0 hβ1 hA f t` belongs to `A.domain`. -/
theorem abbSolutionC1CLM_mem_domain (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    abbSolutionC1CLM hβ0 hβ1 hA f t ∈ A.domain := by
  have h := DFunLike.congr_fun (abbSolutionC1CLM_toHolder_eq_compLeftCLM hβ0 hβ1 hA f) t
  rw [PeriodicC1HolderSpace.toHolder_apply, PeriodicHolderSpace.compLeftCLM_apply, neg_apply] at h
  rw [h]; exact A.domain.neg_mem (A.resolvent_mem_domain hA.zero_mem_resolventSet _)

/-- The Arendt–Batty–Bu solution satisfies `A u(t) = u'(t) - f(t)` pointwise on `ℝ`. -/
theorem abbSolutionC1CLM_apply_op (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    A ⟨abbSolutionC1CLM hβ0 hβ1 hA f t, abbSolutionC1CLM_mem_domain hβ0 hβ1 hA f t⟩ =
      (abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder t - f t := by
  set y : E := (abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder t - f t
  have heq : (⟨abbSolutionC1CLM hβ0 hβ1 hA f t, abbSolutionC1CLM_mem_domain hβ0 hβ1 hA f t⟩ :
      A.domain) = -⟨A.resolvent 0 y, A.resolvent_mem_domain hA.zero_mem_resolventSet y⟩ := by
    apply Subtype.ext
    have h := DFunLike.congr_fun (abbSolutionC1CLM_toHolder_eq_compLeftCLM hβ0 hβ1 hA f) t
    rwa [PeriodicC1HolderSpace.toHolder_apply, PeriodicHolderSpace.compLeftCLM_apply,
      neg_apply, PeriodicHolderSpace.sub_apply] at h
  rw [heq, A.map_neg, A.apply_resolvent hA.zero_mem_resolventSet y]
  simp only [zero_smul, zero_sub, neg_neg]

/-- The Arendt–Batty–Bu solution solves `deriv u t = A ⟨u t, _⟩ + f t` for all `t : ℝ`. -/
theorem abbSolutionC1CLM_deriv_eq (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    deriv (abbSolutionC1CLM hβ0 hβ1 hA f : ℝ → E) t =
      A ⟨abbSolutionC1CLM hβ0 hβ1 hA f t, abbSolutionC1CLM_mem_domain hβ0 hβ1 hA f t⟩ + f t := by
  rw [PeriodicC1HolderSpace.deriv_eq, abbSolutionC1CLM_apply_op, sub_add_cancel]

/-- Bundled domain-valued Arendt–Batty–Bu solution operator
`PeriodicHolderSpace (2π) β E →L[ℂ] PeriodicHolderSpace (2π) β (OperatorNormDom A)`. -/
def abbOperatorNormDomCLM [Fact ((0 : ℂ) ∈ A.resolventSet)] :
    PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ]
      PeriodicHolderSpace (2 * Real.pi) β (LinearPMap.OperatorNormDom A) :=
  (PeriodicHolderSpace.compLeftCLM
    (LinearPMap.OperatorNormDom.applyCLE A).symm.toContinuousLinearMap).comp
    (abbDerivMultiplierCLM hβ0 hβ1 hA - ContinuousLinearMap.id ℂ _)

/-- Coercing `abbOperatorNormDomCLM hβ0 hβ1 hA f t` to `E` agrees with `abbSolutionC1CLM`. -/
@[simp]
theorem abbOperatorNormDomCLM_val_coe [Fact ((0 : ℂ) ∈ A.resolventSet)]
    (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    ((abbOperatorNormDomCLM hβ0 hβ1 hA f t).val : E) = abbSolutionC1CLM hβ0 hβ1 hA f t := by
  have h := DFunLike.congr_fun (abbSolutionC1CLM_toHolder_eq_compLeftCLM hβ0 hβ1 hA f) t
  rw [PeriodicC1HolderSpace.toHolder_apply, PeriodicHolderSpace.compLeftCLM_apply, neg_apply,
    PeriodicHolderSpace.sub_apply] at h
  rw [h]; dsimp only [abbOperatorNormDomCLM, abbSolutionC1CLM]
  rw [ContinuousLinearMap.comp_apply, PeriodicHolderSpace.compLeftCLM_apply,
    ContinuousLinearEquiv.coe_coe, LinearPMap.OperatorNormDom.applyCLE_symm_val_coe]; rfl

/-- Applying `A` to `abbOperatorNormDomCLM hβ0 hβ1 hA f t` recovers `u'(t) - f(t)`. -/
@[simp]
theorem apply_abbOperatorNormDomCLM [Fact ((0 : ℂ) ∈ A.resolventSet)]
    (f : PeriodicHolderSpace (2 * Real.pi) β E) (t : ℝ) :
    A (abbOperatorNormDomCLM hβ0 hβ1 hA f t).val =
      (abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder t - f t := by
  rw [show (abbOperatorNormDomCLM hβ0 hβ1 hA f t).val =
      ⟨abbSolutionC1CLM hβ0 hβ1 hA f t, abbSolutionC1CLM_mem_domain hβ0 hβ1 hA f t⟩ from
      Subtype.ext (abbOperatorNormDomCLM_val_coe hβ0 hβ1 hA f t),
    abbSolutionC1CLM_apply_op]

include hβ0 hβ1 hA in
/-- **Arendt–Batty–Bu periodic maximal Hölder regularity on `ℝ`**: under
`A.HasBoundedImaginaryResolvent` and `0 < β < 1`, for every `f : PeriodicHolderSpace (2 * π) β E`
there exists a unique `u : PeriodicC1HolderSpace (2 * π) β E` such that `u t ∈ A.domain` and
`deriv u t = A ⟨u t, _⟩ + f t` for all `t : ℝ`. Moreover `t ↦ A ⟨u t, _⟩` lies in
`PeriodicHolderSpace (2 * π) β E` and
`fourierCoeffL k u.toHolder = R(ik, A) (fourierCoeffL k f)`. -/
theorem arendtBattyBu_existsUnique (f : PeriodicHolderSpace (2 * Real.pi) β E) :
    ∃! u : PeriodicC1HolderSpace (2 * Real.pi) β E,
      ∃ hdom : ∀ t : ℝ, u t ∈ A.domain,
        (∃ g : PeriodicHolderSpace (2 * Real.pi) β E, ∀ t : ℝ, g t = A ⟨u t, hdom t⟩) ∧
        (∀ t : ℝ, deriv (u : ℝ → E) t = A ⟨u t, hdom t⟩ + f t) := by
  refine ⟨abbSolutionC1CLM hβ0 hβ1 hA f,
    ⟨abbSolutionC1CLM_mem_domain hβ0 hβ1 hA f,
      ⟨(abbSolutionC1CLM hβ0 hβ1 hA f).derivHolder - f,
        fun t ↦ (abbSolutionC1CLM_apply_op hβ0 hβ1 hA f t).symm⟩,
      abbSolutionC1CLM_deriv_eq hβ0 hβ1 hA f⟩, ?_⟩
  rintro u ⟨hdom, _, hode⟩
  refine PeriodicC1HolderSpace.toHolder_injective (PeriodicHolderSpace.ext_fourierCoeffL fun k ↦ ?_)
  rw [fourierCoeffL_abbSolutionC1CLM_toHolder]
  have hpt : u.toHolder = PeriodicHolderSpace.compLeftCLM (A.resolvent ((k : ℂ) * Complex.I))
      (((k : ℂ) * Complex.I) • u.toHolder - u.derivHolder + f) := by
    refine PeriodicHolderSpace.ext fun t ↦ ?_
    rw [PeriodicHolderSpace.compLeftCLM_apply, PeriodicHolderSpace.add_apply,
      PeriodicHolderSpace.sub_apply, PeriodicHolderSpace.smul_complex_apply,
      PeriodicC1HolderSpace.toHolder_apply, ← PeriodicC1HolderSpace.deriv_eq, hode t,
      show ((k : ℂ) * Complex.I) • u t - (A ⟨u t, hdom t⟩ + f t) + f t =
        ((k : ℂ) * Complex.I) • u t - A ⟨u t, hdom t⟩ by abel]
    exact (A.resolvent_smul_sub_apply (hA.1 k) ⟨u t, hdom t⟩).symm
  conv_lhs => rw [hpt]
  rw [PeriodicHolderSpace.fourierCoeffL_compLeftCLM, map_add, map_sub, map_smul,
    PeriodicC1HolderSpace.fourierCoeffL_derivHolder k u, sub_self, zero_add]

include hβ0 hβ1 hA in
/-- **Arendt–Batty–Bu interval `[0, 2π]` periodic BVP existence**: for `f : ℝ → E` with
`f 0 = f (2 * π)` and `HolderOnWith C β f (Icc 0 (2 * π))` (`0 < β < 1`), there exists `u` on
`[0, 2π]` with `u 0 = u (2 * π)`, `u'`, `t ↦ A u(t)` all `β`-Hölder on `[0, 2π]`, and
`derivWithin u (Icc 0 (2 * π)) t = A ⟨u t, _⟩ + f t` for all `t ∈ Icc 0 (2 * π)`. -/
theorem arendtBattyBu_Icc_exists {C : ℝ≥0} {f : ℝ → E}
    (hf0 : f 0 = f (2 * Real.pi)) (hfH : HolderOnWith C β f (Icc 0 (2 * Real.pi))) :
    ∃ (u : ℝ → E) (hdom : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), u t ∈ A.domain),
      u 0 = u (2 * Real.pi) ∧
      DifferentiableOn ℝ u (Icc 0 (2 * Real.pi)) ∧
      (∃ C_u : ℝ≥0, HolderOnWith C_u β u (Icc 0 (2 * Real.pi))) ∧
      (∃ C_d : ℝ≥0, HolderOnWith C_d β (derivWithin u (Icc 0 (2 * Real.pi)))
        (Icc 0 (2 * Real.pi))) ∧
      (∃ (C_A : ℝ≥0) (g : ℝ → E), (∀ t (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)),
          g t = A ⟨u t, hdom t ht⟩) ∧ HolderOnWith C_A β g (Icc 0 (2 * Real.pi))) ∧
      ∀ t (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)),
        derivWithin u (Icc 0 (2 * Real.pi)) t = A ⟨u t, hdom t ht⟩ + f t := by
  obtain ⟨f_per, hf_per⟩ := periodicExtensionOfIcc_exists hβ0 f hf0 hfH
  let u := abbSolutionC1CLM hβ0 hβ1 hA f_per
  have hderW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
      derivWithin (u : ℝ → E) (Icc 0 (2 * Real.pi)) t = u.derivHolder t :=
    (u.hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.two_pi_pos t ht)
  refine ⟨u, fun t _ ↦ abbSolutionC1CLM_mem_domain hβ0 hβ1 hA f_per t,
    (by simpa using u.periodic 0 : u (2 * Real.pi) = u 0).symm,
    fun t _ ↦ (u.hasDerivAt t).differentiableAt.differentiableWithinAt,
    ⟨_, u.toHolder.holderWith.holderOnWith _⟩,
    ⟨_, fun x hx y hy ↦ by
      rw [hderW x hx, hderW y hy]; exact u.derivHolder.holderWith.edist_le x y⟩,
    ⟨_, u.derivHolder - f_per, fun t _ ↦ (abbSolutionC1CLM_apply_op hβ0 hβ1 hA f_per t).symm,
      (u.derivHolder - f_per).holderWith.holderOnWith _⟩,
    fun t ht ↦ by
      rw [hderW t ht, ← PeriodicC1HolderSpace.deriv_eq, abbSolutionC1CLM_deriv_eq, hf_per t ht]⟩

end SolutionOperators

variable [CompleteSpace E]

/-- **Arendt–Batty–Bu interval `[0, 2π]` periodic BVP uniqueness**: any two `C¹([0, 2π], E)`
solutions of `derivWithin u (Icc 0 (2 * π)) t = A ⟨u t, _⟩ + f t` with periodic boundary values
`u 0 = u (2 * π)` agree identically on `[0, 2π]`. -/
theorem arendtBattyBu_Icc_unique {A : E →ₗ.[ℂ] E} (hA : A.HasBoundedImaginaryResolvent)
    {f u₁ u₂ : ℝ → E}
    (hu₁_per : u₁ 0 = u₁ (2 * Real.pi)) (hu₂_per : u₂ 0 = u₂ (2 * Real.pi))
    (hu₁_diff : DifferentiableOn ℝ u₁ (Icc 0 (2 * Real.pi)))
    (hu₂_diff : DifferentiableOn ℝ u₂ (Icc 0 (2 * Real.pi)))
    (hu₁_dcont : ContinuousOn (derivWithin u₁ (Icc 0 (2 * Real.pi))) (Icc 0 (2 * Real.pi)))
    (hu₂_dcont : ContinuousOn (derivWithin u₂ (Icc 0 (2 * Real.pi))) (Icc 0 (2 * Real.pi)))
    (hdom₁ : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), u₁ t ∈ A.domain)
    (hdom₂ : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), u₂ t ∈ A.domain)
    (hode₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)),
      derivWithin u₁ (Icc 0 (2 * Real.pi)) t = A ⟨u₁ t, hdom₁ t ht⟩ + f t)
    (hode₂ : ∀ t (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)),
      derivWithin u₂ (Icc 0 (2 * Real.pi)) t = A ⟨u₂ t, hdom₂ t ht⟩ + f t) :
    ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), u₁ t = u₂ t := by
  let w : ℝ → E := fun t ↦ u₁ t - u₂ t
  let w' : ℝ → E := fun t ↦
    derivWithin u₁ (Icc 0 (2 * Real.pi)) t - derivWithin u₂ (Icc 0 (2 * Real.pi)) t
  have hw_cont : ContinuousOn w (Icc 0 (2 * Real.pi)) :=
    hu₁_diff.continuousOn.sub hu₂_diff.continuousOn
  have hw_deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi)) : HasDerivAt w (w' t) t :=
    ((hu₁_diff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).sub
      ((hu₂_diff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hw_per0 : w 0 = w (2 * Real.pi) := by dsimp only [w]; rw [hu₁_per, hu₂_per]
  have hw_fc_zero (k : ℤ) : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • w t = 0 := by
    let e : ℝ → ℂ := fun t ↦ Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))
    let e' : ℝ → ℂ := fun t ↦ (-((k : ℂ) * Complex.I)) * e t
    have he (t : ℝ) : HasDerivAt e (e' t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -((k : ℂ) * (s : ℂ) * Complex.I))
          (-((k : ℂ) * Complex.I)) t := by
        convert (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-((k : ℂ) * Complex.I)) using 1
        · funext s; change _ = -((k : ℂ) * Complex.I) * (s : ℂ); ring
        · change _ = -((k : ℂ) * Complex.I) * (1 : ℂ); ring
      simpa [e, e', mul_comm] using hlin.cexp
    have hce : Continuous e := by fun_prop
    have hint1 : IntervalIntegrable (fun t ↦ e t • w' t) volume 0 (2 * Real.pi) :=
      (hce.continuousOn.smul (hu₁_dcont.sub hu₂_dcont)).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hint2 : IntervalIntegrable (fun t ↦ e' t • w t) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul hce).continuousOn.smul hw_cont).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.two_pi_pos.le
      (hce.continuousOn.smul hw_cont) (fun t ht ↦ (he t).smul (hw_deriv t ht)) (hint1.add hint2)
    have he2pi : e (2 * Real.pi) = 1 := by
      dsimp only [e]
      rw [show -((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hbdry : (e • w) (2 * Real.pi) - (e • w) 0 = 0 := by
      change e (2 * Real.pi) • w (2 * Real.pi) - e 0 • w 0 = 0
      rw [he2pi, show e 0 = 1 by simp [e], hw_per0, sub_self]
    rw [hbdry, intervalIntegral.integral_add hint1 hint2] at hftc
    have hIBP : ∫ t in (0 : ℝ)..(2 * Real.pi), e t • w' t =
        ((k : ℂ) * Complex.I) • ∫ t in (0 : ℝ)..(2 * Real.pi), e t • w t := by
      rw [eq_neg_of_add_eq_zero_left hftc,
        show (∫ t in (0 : ℝ)..(2 * Real.pi), e' t • w t) =
          (-((k : ℂ) * Complex.I)) • ∫ t in (0 : ℝ)..(2 * Real.pi), e t • w t by
          simp_rw [e', mul_smul]; exact intervalIntegral.integral_smul _ _, neg_smul, neg_neg]
    let Rk := A.resolvent ((k : ℂ) * Complex.I)
    have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) :
        e t • w t = Rk (((k : ℂ) * Complex.I) • (e t • w t) - e t • w' t) := by
      have hw_dom : w t ∈ A.domain := A.domain.sub_mem (hdom₁ t ht) (hdom₂ t ht)
      have hAw : A ⟨w t, hw_dom⟩ = w' t := by
        rw [show (⟨w t, hw_dom⟩ : A.domain) = ⟨u₁ t, hdom₁ t ht⟩ - ⟨u₂ t, hdom₂ t ht⟩ from
          Subtype.ext rfl, A.map_sub]
        dsimp only [w']; rw [hode₁ t ht, hode₂ t ht]; abel
      rw [← hAw, smul_comm, ← smul_sub, map_smul, A.resolvent_smul_sub_apply (hA.1 k) ⟨w t, hw_dom⟩]
    have hint_smul : IntervalIntegrable (fun t ↦ ((k : ℂ) * Complex.I) • (e t • w t))
        volume 0 (2 * Real.pi) :=
      ((hce.continuousOn.smul hw_cont).intervalIntegrable_of_Icc Real.two_pi_pos.le).smul _
    rw [intervalIntegral.integral_congr fun t ht ↦ hpt t (uIcc_of_le Real.two_pi_pos.le ▸ ht),
      Rk.intervalIntegral_comp_comm (hint_smul.sub hint1),
      intervalIntegral.integral_sub hint_smul hint1, intervalIntegral.integral_smul, hIBP, sub_self,
      map_zero]
  have hw_lip : ∃ C : ℝ≥0, HolderOnWith C (1 / 2 : ℝ≥0) w (Icc 0 (2 * Real.pi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu₁_dcont.sub hu₂_dcont)
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hlip : LipschitzOnWith ⟨max M 0, hM0⟩ w (Icc 0 (2 * Real.pi)) :=
      (convex_Icc (0 : ℝ) (2 * Real.pi)).lipschitzOnWith_of_nnNorm_derivWithin_le
        (hu₁_diff.sub hu₂_diff) fun t ht ↦ by
          change ‖derivWithin (u₁ - u₂) (Icc 0 (2 * Real.pi)) t‖₊ ≤ ⟨max M 0, hM0⟩
          rw [derivWithin_sub (hu₁_diff t ht) (hu₂_diff t ht)]
          exact_mod_cast (hM t ht).trans (le_max_left _ _)
    refine ⟨⟨max M 0 * (2 * Real.pi) ^ (1 / 2 : ℝ), by positivity⟩,
      HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hxy_le : dist x y ≤ 2 * Real.pi := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hsplit : dist x y ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
      calc dist x y = dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add' dist_nonneg (by norm_num)]; norm_num
        _ ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by gcongr
    have h1 := hlip.dist_le_mul x hx y hy
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1 ⊢
    exact (h1.trans (mul_le_mul_of_nonneg_left hsplit hM0)).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨Cw, hCw⟩ := hw_lip
  obtain ⟨w_per, hw_per⟩ := periodicExtensionOfIcc_exists (by norm_num : (0 : ℝ≥0) < 1 / 2)
    w hw_per0 hCw
  have hw_per_zero : w_per = 0 := PeriodicHolderSpace.eq_zero_of_forall_fourierCoeffL_eq_zero
    fun k ↦ by
      rw [PeriodicHolderSpace.fourierCoeffL_def, intervalIntegral.integral_congr fun t ht ↦ by
        rw [hw_per t (uIcc_of_le Real.two_pi_pos.le ▸ ht)], hw_fc_zero k, smul_zero]
  intro t ht
  exact sub_eq_zero.mp (show w t = 0 by
    rw [← hw_per t ht, hw_per_zero, PeriodicHolderSpace.zero_apply])

end MainABB

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Sharpness Witnesses -/

section Witnesses

variable {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- **Positive `[Nontrivial]` witness**: `A = -I` on any nontrivial complex Banach space `E`
satisfies `A.HasBoundedImaginaryResolvent`, and for any nonzero `a : E` the Arendt–Batty–Bu
solution for constant forcing `f = const a` is the constant trajectory `u = const a`
(solving `0 = -a + a`). -/
theorem abb_witness_neg_id [IsScalarTower ℝ ℂ E] [CompleteSpace E] [Nontrivial E]
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let A : E →ₗ.[ℂ] E := (-(ContinuousLinearMap.id ℂ E)).toLinearMap.toPMap ⊤
    ∃ hA : A.HasBoundedImaginaryResolvent,
      ∃ a : E, a ≠ 0 ∧
        abbSolutionC1CLM hβ0 hβ1 hA (PeriodicHolderSpace.const a) =
          PeriodicC1HolderSpace.const a := by
  let T : E →L[ℂ] E := -(ContinuousLinearMap.id ℂ E)
  let A : E →ₗ.[ℂ] E := T.toLinearMap.toPMap ⊤
  have hinv (k : ℤ) : ((k : ℂ) * Complex.I + 1) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have hisRes (k : ℤ) : A.IsResolventAt ((k : ℂ) * Complex.I)
      (((k : ℂ) * Complex.I + 1)⁻¹ • ContinuousLinearMap.id ℂ E) :=
    { mem_domain := fun _ ↦ Submodule.mem_top
      smul_sub_apply := fun y ↦ by
        change ((k : ℂ) * Complex.I) • (((k : ℂ) * Complex.I + 1)⁻¹ • y) -
            (-(((k : ℂ) * Complex.I + 1)⁻¹ • y)) = y
        rw [sub_neg_eq_add, smul_smul, ← add_smul, show (k : ℂ) * Complex.I *
          ((k : ℂ) * Complex.I + 1)⁻¹ + ((k : ℂ) * Complex.I + 1)⁻¹ = 1 by
            field_simp [hinv k], one_smul]
      apply_smul_sub := fun x ↦ by
        change ((k : ℂ) * Complex.I + 1)⁻¹ • (((k : ℂ) * Complex.I) • (x : E) - (-(x : E))) = x
        rw [sub_neg_eq_add, show ((k : ℂ) * Complex.I) • (x : E) + (x : E) =
            ((k : ℂ) * Complex.I + 1) • (x : E) by rw [add_smul, one_smul],
          smul_smul, inv_mul_cancel₀ (hinv k), one_smul] }
  have hA : A.HasBoundedImaginaryResolvent := (LinearPMap.hasBoundedImaginaryResolvent_iff A).mpr
    ⟨fun k ↦ LinearPMap.mem_resolventSet_iff.mpr ⟨_, hisRes k⟩, ⟨1, zero_le_one, fun k ↦ by
      rw [LinearPMap.resolvent_eq_of_isResolventAt (hisRes k), norm_smul, norm_inv]
      have h1 : |(k : ℝ)| * ‖(k : ℂ) * Complex.I + 1‖⁻¹ ≤ 1 :=
        (mul_inv_le_iff₀ (norm_pos_iff.mpr (hinv k))).mpr (by
          rw [one_mul, show |(k : ℝ)| = |((k : ℂ) * Complex.I + 1).im| by simp]
          exact Complex.abs_im_le_norm _)
      rw [← mul_assoc]
      exact (mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)⟩⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  refine ⟨hA, a, ha, (arendtBattyBu_existsUnique hβ0 hβ1 hA (PeriodicHolderSpace.const a)).unique
    ⟨abbSolutionC1CLM_mem_domain hβ0 hβ1 hA _,
      ⟨(abbSolutionC1CLM hβ0 hβ1 hA _).derivHolder - PeriodicHolderSpace.const a,
        fun t ↦ (abbSolutionC1CLM_apply_op hβ0 hβ1 hA _ t).symm⟩,
      abbSolutionC1CLM_deriv_eq hβ0 hβ1 hA _⟩
    ⟨fun _ ↦ Submodule.mem_top, ⟨PeriodicHolderSpace.const (-a), fun _ ↦ by simp [A, T]⟩,
      fun t ↦ by
        rw [PeriodicC1HolderSpace.deriv_eq, PeriodicC1HolderSpace.derivHolder_const,
          PeriodicHolderSpace.zero_apply, PeriodicHolderSpace.const_apply]; simp [A, T]⟩⟩

/-- **Negative sharpness witness**: `A = 0` on any nontrivial complex Banach space `E` violates
`HasBoundedImaginaryResolvent` (`0 ∉ A.resolventSet`), and for any nonzero `a : E` there is NO
`2π`-periodic `C^{1,β}` solution `u` of `u'(t) = 0 · u(t) + a`. -/
theorem abb_witness_zero_no_solution [CompleteSpace E] [Nontrivial E] :
    let A : E →ₗ.[ℂ] E := (0 : E →L[ℂ] E).toLinearMap.toPMap ⊤
    ¬ A.HasBoundedImaginaryResolvent ∧
      ∃ a : E, a ≠ 0 ∧ ∀ u : PeriodicC1HolderSpace (2 * Real.pi) β E,
        ¬ ∀ t : ℝ, deriv (u : ℝ → E) t =
          A ⟨u t, Submodule.mem_top⟩ +
            PeriodicHolderSpace.const (T := 2 * Real.pi) (β := β) a t := by
  let A : E →ₗ.[ℂ] E := (0 : E →L[ℂ] E).toLinearMap.toPMap ⊤
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  refine ⟨fun hA ↦ ?_, a, ha, fun u hu ↦ ?_⟩
  · have := A.resolvent_smul_sub_apply hA.zero_mem_resolventSet ⟨a, Submodule.mem_top⟩
    change A.resolvent 0 ((0 : ℂ) • a - (0 : E)) = a at this
    rw [zero_smul, sub_zero, map_zero] at this; exact ha this.symm
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun t _ ↦ u.hasDerivAt t) (u.derivHolder.continuous.intervalIntegrable _ _)
    rw [show u (2 * Real.pi) - u 0 = 0 by
        rw [show u (2 * Real.pi) = u 0 by simpa using u.periodic 0, sub_self],
      show ∫ t in (0 : ℝ)..(2 * Real.pi), u.derivHolder t = (2 * Real.pi) • a by
        have heq (t : ℝ) : u.derivHolder t = a := by
          have ht := hu t; rw [PeriodicC1HolderSpace.deriv_eq] at ht; simpa [A] using ht
        simp_rw [heq, intervalIntegral.integral_const, sub_zero]] at hftc
    exact ha ((smul_eq_zero.mp hftc).resolve_left Real.two_pi_pos.ne')

end Witnesses
end ArendtBattyBu
end TauCeti
