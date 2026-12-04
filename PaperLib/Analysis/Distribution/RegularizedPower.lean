module

public import PaperLib.Analysis.Distribution.HalflineReflection
public import TauCeti.Analysis.Distribution.Restriction

import PaperLib.Analysis.Distribution.Leibniz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# One-Dimensional Regularized Negative Homogeneous Powers

This module constructs and analyzes the one-dimensional regularized negative homogeneous power
distributions `t_+^{-1}`, `t_+^{-2}`, their signed negative-halfline counterparts, and the Cauchy
principal value distribution `vp(1/t)` on the real line `(⊤ : Opens ℝ)` with values in `ℂ`:

1. `Distribution.regPosInv` (`t_+^{-1}`) and `Distribution.regPosInvSq` (`t_+^{-2}`) defined via
   integration by parts against `log t`, together with `Distribution.regNegInv` (extending
   `t ↦ t⁻¹` on `(-∞, 0)`) and `Distribution.regNegInvSq` (extending `t ↦ t⁻²` on `(-∞, 0)`).
2. Distributional derivative jump laws `∂_1 regPosInv = -regPosInvSq - δ_0'` and
   `∂_1 regNegInv = -regNegInvSq + δ_0'`, and coordinate multiplication identities
   `t • regPosInv = heavisideDist`, `t • regPosInvSq = regPosInv`,
   `t • regNegInv = heavisideNeg`, and `t • regNegInvSq = regNegInv`.
3. Classical integral representations on `(0, ∞)` and `(-∞, 0)`, `Distribution.restrictCLM`
   identities on both halflines, and non-vacuity witnesses.
4. The Cauchy principal value distribution `Distribution.cauchyPVInv = regPosInv + regNegInv`,
   its symmetric-difference integral over `(0, ∞)`, truncated limit `lim_{δ → 0⁺} ∫_{|t| ≥ δ}`,
   `t • cauchyPVInv = 1`, `∂_1 cauchyPVInv = -(regPosInvSq + regNegInvSq)`, reflection oddness,
   halfline restrictions to `t ↦ t⁻¹`, and non-vacuity.

All results are proved under standard Lean axioms.

## Main declarations

* `Distribution.regPosInv`, `Distribution.regPosInv_apply`, `Distribution.regPosInvSq`,
  `Distribution.regPosInvSq_def`, `Distribution.regPosInvSq_apply`: positive-halfline regularized
  powers `t_+^{-1}` and `t_+^{-2}`.
* `Distribution.regNegInv`, `Distribution.regNegInv_def`, `Distribution.regNegInv_apply`,
  `Distribution.regNegInvSq`, `Distribution.regNegInvSq_def`, `Distribution.regNegInvSq_apply`:
  signed negative-halfline regularized powers.
* `Distribution.lineDerivOp_regPosInv`, `Distribution.lineDerivOp_regNegInv`: derivative jumps.
* `Distribution.smulLeftCLM_id_regPosInv`, `Distribution.smulLeftCLM_id_regPosInvSq`,
  `Distribution.smulLeftCLM_id_regNegInv`, `Distribution.smulLeftCLM_id_regNegInvSq`:
  coordinate multiplication identities.
* `Distribution.regPosInv_apply_of_tsupport_subset_Ioi`,
  `Distribution.regPosInv_apply_of_tsupport_subset_Iio`,
  `Distribution.regNegInv_apply_of_tsupport_subset_Iio`,
  `Distribution.regNegInv_apply_of_tsupport_subset_Ioi`,
  `Distribution.regPosInvSq_apply_of_tsupport_subset_Ioi`,
  `Distribution.regPosInvSq_apply_of_tsupport_subset_Iio`,
  `Distribution.regNegInvSq_apply_of_tsupport_subset_Iio`,
  `Distribution.regNegInvSq_apply_of_tsupport_subset_Ioi`,
  `Distribution.restrictCLM_regPosInv_Ioi`, `Distribution.restrictCLM_regPosInv_Iio`,
  `Distribution.restrictCLM_regNegInv_Iio`, `Distribution.restrictCLM_regNegInv_Ioi`,
  `Distribution.restrictCLM_regPosInvSq_Ioi`, `Distribution.restrictCLM_regPosInvSq_Iio`,
  `Distribution.restrictCLM_regNegInvSq_Iio`, `Distribution.restrictCLM_regNegInvSq_Ioi`:
  halfline integral agreements and restriction identities.
* `Distribution.cauchyPVInv`, `Distribution.cauchyPVInv_def`, `Distribution.cauchyPVInv_apply`,
  `Distribution.integrableOn_sub_div_Ioi`, `Distribution.cauchyPVInv_eq_integral_sub`,
  `Distribution.tendsto_integral_cauchyPVInv`, `Distribution.smulLeftCLM_id_cauchyPVInv`,
  `Distribution.lineDerivOp_cauchyPVInv`, `Distribution.reflectCLM_cauchyPVInv`,
  `Distribution.restrictCLM_cauchyPVInv_Ioi`, `Distribution.restrictCLM_cauchyPVInv_Iio`:
  Cauchy principal value distribution `vp(1/t)` and its analytic and distributional properties.
* `Distribution.regPosInv_ne_zero`, `Distribution.regPosInvSq_ne_zero`,
  `Distribution.regNegInv_ne_zero`, `Distribution.regNegInvSq_ne_zero`,
  `Distribution.cauchyPVInv_ne_zero`: non-vacuity witnesses.

## Source correspondence

* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer
  (1990), Section 3.2, Equations (3.2.2)'' and (3.2.5).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Interval Topology

namespace Distribution

/-! ### Logarithmic Pairing Continuity and Regularized Negative Powers -/

section RegularizedPowers

private lemma integrableOn_log_Ioc {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn Real.log (Set.Ioc 0 R) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp intervalIntegral.intervalIntegrable_log'

private lemma integrableOn_log_mul_of_hasCompactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) :
    IntegrableOn (fun t ↦ Real.log t * g t) (Set.Ioi 0) volume := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max 0 R
  obtain ⟨M, hM⟩ := hg.norm.bddAbove_range_of_hasCompactSupport (hsupp.comp_left norm_zero)
  let M' : ℝ := max 0 M
  have hlog : IntegrableOn Real.log (Set.Ioc 0 R') volume := integrableOn_log_Ioc (le_max_left _ _)
  refine Integrable.mono' (g := Set.indicator (Set.Ioc 0 R') (fun t ↦ M' * ‖Real.log t‖))
    (((integrable_indicator_iff measurableSet_Ioc).mpr (hlog.norm.const_mul M')).integrableOn)
    ((Real.measurable_log.aestronglyMeasurable).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases htR : t ≤ R'
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, htR⟩), norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM (mem_range_self t)).trans (le_max_right _ _))
      (norm_nonneg _)
  · have ht_not : t ∉ tsupport g := fun hmem ↦ htR <| (le_abs_self t).trans <|
      (by simpa [mem_closedBall, Real.dist_eq] using hR hmem : |t| ≤ R).trans (le_max_right _ _)
    have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport ht_not
    have ht_nmem : t ∉ Set.Ioc 0 R' := fun h ↦ htR h.2
    simp [hgt, ht_nmem]

private lemma setIntegral_Ioi_eq_Ioc_of_gt {g : ℝ → ℝ} {R : ℝ} (hsupp : ∀ t > R, g t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t in Set.Ioc 0 R, g t := by
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun t ht ↦ ?_)
  exact hsupp t (not_le.mp fun hle ↦ ht.2 ⟨Set.mem_Ioi.mp ht.1, hle⟩)

private lemma neg_setIntegral_Ioi_log_mul_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hs₁ : HasCompactSupport g₁)
    (hg₂ : Continuous g₂) (hs₂ : HasCompactSupport g₂) :
    -(∫ t in Set.Ioi (0 : ℝ), Real.log t * (g₁ t + g₂ t)) =
      -(∫ t in Set.Ioi (0 : ℝ), Real.log t * g₁ t) +
        -(∫ t in Set.Ioi (0 : ℝ), Real.log t * g₂ t) := by
  have h1 := integrableOn_log_mul_of_hasCompactSupport hg₁ hs₁
  have h2 := integrableOn_log_mul_of_hasCompactSupport hg₂ hs₂
  have hadd : (fun t : ℝ ↦ Real.log t * (g₁ t + g₂ t)) =
      fun t ↦ Real.log t * g₁ t + Real.log t * g₂ t := by ext t; ring
  rw [hadd, integral_add h1 h2, neg_add]

private lemma neg_setIntegral_Ioi_log_mul_smul (c : ℝ) (g : ℝ → ℝ) :
    -(∫ t in Set.Ioi (0 : ℝ), Real.log t * (c * g t)) =
      c • -(∫ t in Set.Ioi (0 : ℝ), Real.log t * g t) := by
  have hsmul : (fun t : ℝ ↦ Real.log t * (c * g t)) = fun t ↦ c * (Real.log t * g t) := by
    ext t; ring
  rw [hsmul, integral_const_mul, smul_eq_mul]
  ring

private def negLogIntegralRealCLM : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] ℝ :=
  TestFunction.mkCLM ℝ
    (fun φ ↦ -(∫ t in Set.Ioi (0 : ℝ), Real.log t * φ t))
    (fun φ ψ ↦ neg_setIntegral_Ioi_log_mul_add φ.continuous φ.hasCompactSupport
      ψ.continuous ψ.hasCompactSupport)
    (fun c φ ↦ neg_setIntegral_Ioi_log_mul_smul c φ)
    (fun K _ ↦ by
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
      let R' : ℝ := max 0 R
      have hlog : IntegrableOn Real.log (Set.Ioc 0 R') volume :=
        integrableOn_log_Ioc (le_max_left _ _)
      let C : ℝ := ∫ t in Set.Ioc 0 R', ‖Real.log t‖
      let L : 𝓓_{K}(ℝ, ℝ) →L[ℝ] ℝ :=
        ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
          (fun f ↦ -(∫ t in Set.Ioi (0 : ℝ), Real.log t * f t))
          (fun f g ↦ neg_setIntegral_Ioi_log_mul_add f.continuous f.hasCompactSupport
            g.continuous g.hasCompactSupport)
          (fun c f ↦ neg_setIntegral_Ioi_log_mul_smul c f)
          ⟨{0}, C, integral_nonneg fun _ ↦ norm_nonneg _, fun f ↦ by
            rw [Finset.sup_singleton, norm_neg]
            have hsupp_f : ∀ t > R', Real.log t * f t = 0 := fun t ht ↦ by
              have hf0 : f t = 0 := f.zero_on_compl fun hmem ↦ ht.not_ge <|
                (le_abs_self t).trans <|
                  (by simpa [mem_closedBall, Real.dist_eq] using hR hmem : |t| ≤ R).trans
                    (le_max_right _ _)
              simp [hf0]
            rw [setIntegral_Ioi_eq_Ioc_of_gt hsupp_f]
            calc ‖∫ t in Set.Ioc 0 R', Real.log t * f t‖
                ≤ ∫ t in Set.Ioc 0 R', ‖Real.log t * f t‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ t in Set.Ioc 0 R', ‖Real.log t‖ * N[ℝ]_{K, 0} f := by
                  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                    (hlog.norm.mul_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
                  dsimp only
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left
                    (ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ) (norm_nonneg _)
              _ = C * N[ℝ]_{K, 0} f := integral_mul_const _ _⟩
      exact L.continuous)

private lemma negLogIntegralRealCLM_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    negLogIntegralRealCLM φ = -(∫ t in Set.Ioi (0 : ℝ), Real.log t * φ t) := rfl

private def negLogDist : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  mapCLM Complex.ofRealCLM
    (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ _ negLogIntegralRealCLM)

private lemma negLogDist_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    negLogDist φ = -(∫ t in Set.Ioi (0 : ℝ), ((Real.log t * φ t : ℝ) : ℂ)) := by
  rw [negLogDist, mapCLM_apply, ContinuousLinearMap.toUniformConvergenceCLM_apply,
    Complex.ofRealCLM_apply, negLogIntegralRealCLM_apply, Complex.ofReal_neg]
  congr 1
  exact integral_ofReal.symm

/-- **Positive-halfline regularized inverse distribution** `t_+^{-1} ∈ 𝓓'((⊤ : Opens ℝ), ℂ)`
(Hörmander Vol. I, Eq. (3.2.2)''), acting on `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` by
`regPosInv φ = -∫_{0}^∞ log t · φ'(t) dt`. -/
def regPosInv : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  -∂_{(1 : ℝ)} negLogDist

/-- Pairing of `Distribution.regPosInv` (`t_+^{-1}`) with a test function `φ`:
`regPosInv φ = -(∫ t in Set.Ioi 0, ((Real.log t * deriv φ t : ℝ) : ℂ))`. -/
@[simp, grind =]
theorem regPosInv_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    regPosInv φ = -(∫ t in Set.Ioi (0 : ℝ), ((Real.log t * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ)) := by
  change (-∂_{(1 : ℝ)} negLogDist) φ = _
  rw [neg_apply, lineDerivOp_apply_apply, map_neg, neg_neg, negLogDist_apply]
  simp_rw [TestFunction.lineDerivOp_one_apply_eq_deriv]

/-- **Positive-halfline regularized inverse-square distribution** `t_+^{-2} ∈ 𝓓'((⊤ : Opens ℝ), ℂ)`
(Hörmander Vol. I, Eq. (3.2.2)''), acting on `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` by
`regPosInvSq φ = -∫_{0}^∞ log t · φ''(t) dt + φ'(0)`. -/
def regPosInvSq : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  -∂_{(1 : ℝ)} regPosInv - deltaDerivSMul (0 : ℝ) 1 (1 : ℂ)

/-- Definitional unfolding of `Distribution.regPosInvSq` in terms of `regPosInv` and
`deltaDerivSMul`. -/
theorem regPosInvSq_def :
    regPosInvSq = -∂_{(1 : ℝ)} regPosInv - deltaDerivSMul (0 : ℝ) 1 (1 : ℂ) := by
  rfl

/-- Pairing of `Distribution.regPosInvSq` (`t_+^{-2}`) with a test function `φ`:
`regPosInvSq φ = -(∫ t in Set.Ioi 0, ((Real.log t * iteratedDeriv 2 φ t : ℝ) : ℂ)) + φ'(0)`. -/
@[simp, grind =]
theorem regPosInvSq_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    regPosInvSq φ =
      -(∫ t in Set.Ioi (0 : ℝ), ((Real.log t * iteratedDeriv 2 (φ : ℝ → ℝ) t : ℝ) : ℂ)) +
        ((deriv (φ : ℝ → ℝ) 0 : ℝ) : ℂ) := by
  rw [regPosInvSq_def, sub_apply, neg_apply, lineDerivOp_apply_apply, map_neg, neg_neg,
    regPosInv_apply, deltaDerivSMul_apply]
  have hd2 : ∀ t : ℝ,
      deriv ((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) t =
        iteratedDeriv 2 (φ : ℝ → ℝ) t := fun t ↦ by
    have h1 : ((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = deriv (φ : ℝ → ℝ) := by
      ext s
      exact TestFunction.lineDerivOp_one_apply_eq_deriv φ s
    rw [h1, iteratedDeriv_succ, iteratedDeriv_one]
  have hterm2 : -(((-1 : ℝ) ^ 1 * iteratedDeriv 1 (φ : ℝ → ℝ) 0) • (1 : ℂ)) =
      ((deriv (φ : ℝ → ℝ) 0 : ℝ) : ℂ) := by
    rw [iteratedDeriv_one, pow_one, neg_one_mul, neg_smul, neg_neg, Complex.real_smul, mul_one]
  rw [sub_eq_add_neg, hterm2]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hd2 t]

private lemma coe_reflectCLM_top (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (TestFunction.reflectCLM mapsTo_neg_top_real φ : ℝ → ℝ) = fun u ↦ φ (-u) := by
  ext u; simp

private lemma setIntegral_Ioi_comp_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) :
    ∫ s in Set.Ioi (0 : ℝ), g (-s) = ∫ t in Set.Iio (0 : ℝ), g t := by
  rw [← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self]
  have hind : (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun s ↦ g (-s)) (-t)) =
      (Set.Iio (0 : ℝ)).indicator g := by
    ext t
    by_cases ht : t < 0
    · simp [Set.indicator, ht, neg_pos.mpr ht]
    · have hnt : ¬ 0 < -t := fun h ↦ ht (neg_pos.mp h)
      simp [Set.indicator, ht, hnt]
  rw [hind, integral_indicator measurableSet_Iio]

/-- **Signed negative-halfline regularized inverse distribution**
`regNegInv ∈ 𝓓'((⊤ : Opens ℝ), ℂ)`, defined as `-reflectCLM regPosInv` so that it extends the
signed function `t ↦ t⁻¹` on `(-∞, 0)`. -/
def regNegInv : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  -reflectCLM mapsTo_neg_top_real regPosInv

/-- Definitional unfolding of `Distribution.regNegInv`. -/
theorem regNegInv_def :
    regNegInv = -reflectCLM mapsTo_neg_top_real regPosInv := by
  rfl

/-- Pairing of `Distribution.regNegInv` with a test function `φ`:
`regNegInv φ = -(∫ t in Set.Iio 0, ((Real.log (-t) * deriv φ t : ℝ) : ℂ))`. -/
@[simp, grind =]
theorem regNegInv_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    regNegInv φ =
      -(∫ t in Set.Iio (0 : ℝ), ((Real.log (-t) * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ)) := by
  rw [regNegInv_def, neg_apply, reflectCLM_apply, regPosInv_apply, neg_neg]
  have hfun : (fun s : ℝ ↦ ((Real.log s *
        deriv (TestFunction.reflectCLM mapsTo_neg_top_real φ : ℝ → ℝ) s : ℝ) : ℂ)) =
      fun s ↦ -((Real.log (-(-s)) * deriv (φ : ℝ → ℝ) (-s) : ℝ) : ℂ) := by
    ext s
    rw [coe_reflectCLM_top, deriv_comp_neg, neg_neg, mul_neg, Complex.ofReal_neg]
  rw [hfun, integral_neg,
    setIntegral_Ioi_comp_neg (fun t ↦ ((Real.log (-t) * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ))]

/-- **Signed negative-halfline regularized inverse-square distribution**
`regNegInvSq ∈ 𝓓'((⊤ : Opens ℝ), ℂ)`, defined as `reflectCLM regPosInvSq` so that it extends
`t ↦ t⁻²` on `(-∞, 0)`. -/
def regNegInvSq : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  reflectCLM mapsTo_neg_top_real regPosInvSq

/-- Definitional unfolding of `Distribution.regNegInvSq`. -/
theorem regNegInvSq_def :
    regNegInvSq = reflectCLM mapsTo_neg_top_real regPosInvSq := by
  rfl

/-- Pairing of `Distribution.regNegInvSq` with a test function `φ`:
`regNegInvSq φ = -(∫ t in Set.Iio 0, ((Real.log (-t) * iteratedDeriv 2 φ t : ℝ) : ℂ)) - φ'(0)`. -/
@[simp, grind =]
theorem regNegInvSq_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    regNegInvSq φ =
      -(∫ t in Set.Iio (0 : ℝ), ((Real.log (-t) * iteratedDeriv 2 (φ : ℝ → ℝ) t : ℝ) : ℂ)) -
        ((deriv (φ : ℝ → ℝ) 0 : ℝ) : ℂ) := by
  rw [regNegInvSq_def, reflectCLM_apply, regPosInvSq_apply]
  have hd0 : deriv (TestFunction.reflectCLM mapsTo_neg_top_real φ : ℝ → ℝ) 0 =
      -deriv (φ : ℝ → ℝ) 0 := by
    rw [coe_reflectCLM_top, deriv_comp_neg, neg_zero]
  have hfun : (fun s : ℝ ↦ ((Real.log s * iteratedDeriv 2
        (TestFunction.reflectCLM mapsTo_neg_top_real φ : ℝ → ℝ) s : ℝ) : ℂ)) =
      fun s ↦ ((Real.log (-(-s)) * iteratedDeriv 2 (φ : ℝ → ℝ) (-s) : ℝ) : ℂ) := by
    ext s
    rw [coe_reflectCLM_top, iteratedDeriv_comp_neg]
    norm_num
  rw [hd0, hfun,
    setIntegral_Ioi_comp_neg (fun t ↦ ((Real.log (-t) * iteratedDeriv 2 (φ : ℝ → ℝ) t : ℝ) : ℂ)),
    Complex.ofReal_neg, sub_eq_add_neg]

/-! ### Distributional Derivative Jump Identities -/

/-- **Distributional derivative of `regPosInv` (`t_+^{-1}`)** (Hörmander Vol. I, Eq. (3.2.5)):
`∂_1 (t_+^{-1}) = -t_+^{-2} - δ_0'`. -/
theorem lineDerivOp_regPosInv :
    ∂_{(1 : ℝ)} regPosInv = -regPosInvSq - deltaDerivSMul (0 : ℝ) 1 (1 : ℂ) := by
  rw [regPosInvSq_def]
  abel

/-- **Distributional derivative of `regNegInv`**:
`∂_1 regNegInv = -regNegInvSq + δ_0'`. -/
theorem lineDerivOp_regNegInv :
    ∂_{(1 : ℝ)} regNegInv = -regNegInvSq + deltaDerivSMul (0 : ℝ) 1 (1 : ℂ) := by
  rw [regNegInv_def, LineDeriv.lineDerivOp_neg, lineDerivOp_reflectCLM, neg_neg,
    lineDerivOp_regPosInv, map_sub, map_neg, ← regNegInvSq_def,
    reflectCLM_deltaDerivSMul_zero]
  ext φ
  simp

/-! ### Coordinate Multiplication Identities -/

private lemma tendsto_setIntegral_Ioc_Ioo {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (Set.Ioo 0 R) volume) :
    Tendsto (fun δ : ℝ ↦ ∫ t in Set.Ioc δ R, f t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo 0 R, f t)) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ t in Set.Ioc δ R, f t) = ∫ t in Set.Ioo 0 R, (Set.Ioo δ R).indicator f t := by
    filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Ioo_subset_Ioo_left hδ.1.le)]
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖) ?_ ?_ hf.norm ?_
  · exact Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo
  · exact Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun t ↦
      norm_indicator_le_norm_self f t
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
    exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hδ.2, ht.2⟩) f).symm

/-- **Coordinate multiplication of `regPosInv` (`t_+^{-1}`)** recovers the Heaviside distribution:
`t • regPosInv = heavisideDist`. -/
theorem smulLeftCLM_id_regPosInv :
    smulLeftCLM contDiff_id regPosInv = PaperLib.heavisideDist := by
  ext φ
  rw [smulLeftCLM_apply, regPosInv_apply, PaperLib.heavisideDist_apply,
    integral_Ici_eq_integral_Ioi]
  have hcast1 : -(∫ t in Set.Ioi (0 : ℝ),
      ((Real.log t * deriv (TestFunction.smulLeftCLM contDiff_id φ : ℝ → ℝ) t : ℝ) : ℂ)) =
      ((-(∫ t in Set.Ioi (0 : ℝ),
        Real.log t * deriv (fun s : ℝ ↦ s * φ s) t) : ℝ) : ℂ) := by
    have hcoe : (TestFunction.smulLeftCLM contDiff_id φ : ℝ → ℝ) = fun s ↦ s * φ s := by
      ext s; simp
    rw [hcoe, Complex.ofReal_neg]
    congr 2
    exact integral_ofReal
  have hcast2 : (∫ t in Set.Ioi (0 : ℝ), (φ t : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), φ t : ℝ) : ℂ) := integral_ofReal
  rw [hcast1, hcast2]
  congr 1
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 (R₀ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_out : ∀ t > R₀, φ t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ by
    have hmem' : |t| ≤ R₀ := by simpa [mem_closedBall, Real.dist_eq] using hR₀ hmem
    linarith [le_abs_self t]
  have hφ_zero : ∀ t ≥ R, φ t = 0 := fun t ht ↦ hφ_out t (by linarith [le_max_right 1 (R₀ + 1)])
  have hg_zero : ∀ t > R, deriv (fun s : ℝ ↦ s * φ s) t = 0 := fun t ht ↦ by
    have hev : (fun s : ℝ ↦ s * φ s) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith [le_max_right 1 (R₀ + 1)] : R₀ < t)] with s hs
      simp [hφ_out s (Set.mem_Ioi.mp hs)]
    simpa using hev.deriv_eq
  let g : ℝ → ℝ := fun s ↦ s * φ s
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_id.mul φ.contDiff
  have hint_lhs_Ioo : IntegrableOn (fun t ↦ Real.log t * deriv g t) (Set.Ioo 0 R) volume :=
    (integrableOn_log_mul_of_hasCompactSupport (hg_smooth.continuous_deriv (by simp))
      (φ.hasCompactSupport.mul_left).deriv).mono_set Ioo_subset_Ioi_self
  have hint_rhs_Ioo : IntegrableOn (φ : ℝ → ℝ) (Set.Ioo 0 R) volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  have hlhs_eq : ∫ t in Set.Ioi (0 : ℝ), Real.log t * deriv g t =
      ∫ t in Set.Ioo 0 R, Real.log t * deriv g t := by
    rw [setIntegral_Ioi_eq_Ioc_of_gt (R := R) (fun t ht ↦ by rw [hg_zero t ht, mul_zero]),
      integral_Ioc_eq_integral_Ioo]
  have hrhs_eq : ∫ t in Set.Ioi (0 : ℝ), φ t = ∫ t in Set.Ioo 0 R, φ t := by
    rw [setIntegral_Ioi_eq_Ioc_of_gt (R := R) (fun t ht ↦ hφ_zero t ht.le),
      integral_Ioc_eq_integral_Ioo]
  rw [hlhs_eq, hrhs_eq]
  have hibp : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      -(∫ t in Set.Ioc δ R, Real.log t * deriv g t) =
        δ * Real.log δ * φ δ + ∫ t in Set.Ioc δ R, φ t := by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with δ hδ
    have hle : δ ≤ R := hδ.2.le
    rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hu : ∀ x ∈ Set.uIcc δ R, HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
      rw [Set.uIcc_of_le hle] at hx
      exact Real.hasDerivAt_log (lt_of_lt_of_le hδ.1 hx.1).ne'
    have hv : ∀ x ∈ Set.uIcc δ R, HasDerivAt g (deriv g x) x := fun x _ ↦
      (hg_smooth.differentiable (by simp) x).hasDerivAt
    have hu' : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume δ R :=
      ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hle] at hx; exact (lt_of_lt_of_le hδ.1 hx.1).ne')
    have hv' : IntervalIntegrable (deriv g) volume δ R :=
      (hg_smooth.continuous_deriv (by simp)).intervalIntegrable δ R
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hint_cancel : ∫ x in δ..R, x⁻¹ * g x = ∫ x in δ..R, φ x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hle] at hx
        exact inv_mul_cancel_left₀ (lt_of_lt_of_le hδ.1 hx.1).ne' (φ x)
    rw [hparts, show g R = 0 by simp [g, hφ_zero R le_rfl], mul_zero, zero_sub, hint_cancel]
    dsimp only [g]
    ring
  have hlim1 : Tendsto (fun δ : ℝ ↦ -(∫ t in Set.Ioc δ R, Real.log t * deriv g t))
      (𝓝[>] 0) (𝓝 (-(∫ t in Set.Ioo 0 R, Real.log t * deriv g t))) :=
    (tendsto_setIntegral_Ioc_Ioo hR_pos hint_lhs_Ioo).neg
  have hlim_bdry : Tendsto (fun δ : ℝ ↦ δ * Real.log δ * φ δ) (𝓝[>] 0) (𝓝 0) := by
    have hlog0 : Tendsto (fun δ : ℝ ↦ δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hφ0 : Tendsto (φ : ℝ → ℝ) (𝓝[>] 0) (𝓝 (φ 0)) :=
      φ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlog0.mul hφ0
  have hlim2 : Tendsto (fun δ : ℝ ↦ δ * Real.log δ * φ δ + ∫ t in Set.Ioc δ R, φ t)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo 0 R, φ t)) := by
    simpa using hlim_bdry.add (tendsto_setIntegral_Ioc_Ioo hR_pos hint_rhs_Ioo)
  exact tendsto_nhds_unique (hlim1.congr' hibp) hlim2

/-- **Coordinate multiplication of `regPosInvSq` (`t_+^{-2}`)** lowers the singularity order to
`regPosInv` (`t_+^{-1}`): `t • regPosInvSq = regPosInv`. -/
theorem smulLeftCLM_id_regPosInvSq :
    smulLeftCLM contDiff_id regPosInvSq = regPosInv := by
  have hdiff := congrArg (LineDeriv.lineDerivOp (1 : ℝ)) smulLeftCLM_id_regPosInv
  have hleib := lineDerivOp_smulLeftCLM_clm (ContinuousLinearMap.id ℝ ℝ) regPosInv (1 : ℝ)
  change ∂_{(1 : ℝ)} (smulLeftCLM contDiff_id regPosInv) =
    (1 : ℝ) • regPosInv + smulLeftCLM contDiff_id (∂_{(1 : ℝ)} regPosInv) at hleib
  rw [hleib, one_smul, lineDerivOp_regPosInv, PaperLib.lineDerivOp_heavisideDist,
    map_sub, map_neg] at hdiff
  have hdelta : smulLeftCLM contDiff_id (deltaDerivSMul (0 : ℝ) 1 (1 : ℂ) :
      𝓓'((⊤ : Opens ℝ), ℂ)) = -(mapCLM Complex.ofRealCLM (delta (0 : ℝ))) := by
    rw [smulLeftCLM_id_deltaDerivSMul_zero_succ]
    norm_num
    rw [← deltaDeriv_zero (Ω := (⊤ : Opens ℝ)) 0, mapCLM_ofRealCLM_deltaDeriv]
  rw [hdelta, sub_neg_eq_add] at hdiff
  have hcancel : regPosInv - smulLeftCLM contDiff_id regPosInvSq = 0 := by
    have h1 : (regPosInv - smulLeftCLM contDiff_id regPosInvSq) +
        mapCLM Complex.ofRealCLM (delta (0 : ℝ)) =
        0 + mapCLM Complex.ofRealCLM (delta (0 : ℝ)) := by
      rw [zero_add]
      nth_rw 2 [← hdiff]
      abel
    exact add_right_cancel h1
  exact (sub_eq_zero.mp hcancel).symm

/-- **Coordinate multiplication of `regNegInv`** recovers `heavisideNeg`:
`t • regNegInv = heavisideNeg`. -/
theorem smulLeftCLM_id_regNegInv :
    smulLeftCLM contDiff_id regNegInv = heavisideNeg := by
  rw [regNegInv_def, map_neg, smulLeftCLM_id_reflectCLM, neg_neg, smulLeftCLM_id_regPosInv,
    heavisideNeg_def]

/-- **Coordinate multiplication of `regNegInvSq`** lowers the singularity order to `regNegInv`:
`t • regNegInvSq = regNegInv`. -/
theorem smulLeftCLM_id_regNegInvSq :
    smulLeftCLM contDiff_id regNegInvSq = regNegInv := by
  rw [regNegInvSq_def, smulLeftCLM_id_reflectCLM, smulLeftCLM_id_regPosInvSq, regNegInv_def]

/-! ### Classical Integral Agreements and Restriction Identities on `(0, ∞)` and `(-∞, 0)` -/

private lemma exists_Ioo_tsupport_subset_of_subset_Ioi {g : ℝ → ℝ} (hsupp : HasCompactSupport g)
    (hIoi : tsupport g ⊆ Set.Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport g ⊆ Set.Ioo a b := by
  by_cases hne : (tsupport g).Nonempty
  · obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hsupp.isCompact.exists_isMinOn hne continuousOn_id
    obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := hsupp.isCompact.exists_isMaxOn hne continuousOn_id
    have ht_pos : 0 < t_min := hIoi ht_min_mem
    have hmin_max : t_min ≤ t_max := ht_min_le ht_max_mem
    refine ⟨t_min / 2, t_max + 1, half_pos ht_pos, by linarith, fun t ht ↦ ?_⟩
    have h1 : t_min ≤ t := ht_min_le ht
    have h2 : t ≤ t_max := ht_max_ge ht
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 2, zero_lt_one, by norm_num, by simp [hne]⟩

private lemma setIntegral_Ioi_eq_intervalIntegral_of_vanish {F : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hvan : ∀ t, t ∉ Set.Ioo a b → F t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), F t = ∫ t in a..b, F t := by
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))
    (Filter.Eventually.of_forall fun t ht ↦ hvan t fun hIoo ↦ ht.2 ⟨hIoo.1, hIoo.2.le⟩)

private lemma intervalIntegral_ibp_vanish {u u' : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x) (hu' : IntervalIntegrable u' volume a b)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ha0 : φ a = 0) (hb0 : φ b = 0) :
    ∫ x in a..b, u x * deriv (φ : ℝ → ℝ) x = -∫ x in a..b, u' x * φ x := by
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x := fun x _ ↦
    (φ.contDiff.differentiable (by simp) x).hasDerivAt
  have hv' : IntervalIntegrable (deriv (φ : ℝ → ℝ)) volume a b :=
    (φ.contDiff.continuous_deriv (by simp)).intervalIntegrable a b
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv', ha0, hb0, mul_zero,
    mul_zero, sub_zero, zero_sub]

private lemma tsupport_reflect_subset_Ioi {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Iio (0 : ℝ)) :
    tsupport (TestFunction.reflectCLM mapsTo_neg_top_real φ : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) := by
  rw [TestFunction.tsupport_reflectCLM]
  intro s hs
  exact Set.mem_Ioi.mpr (neg_lt_zero.mp (Set.mem_Iio.mp (hφ hs)))

private lemma tsupport_reflect_subset_Iio {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ)) :
    tsupport (TestFunction.reflectCLM mapsTo_neg_top_real φ : ℝ → ℝ) ⊆ Set.Iio (0 : ℝ) := by
  rw [TestFunction.tsupport_reflectCLM]
  intro s hs
  exact Set.mem_Iio.mpr (neg_pos.mp (Set.mem_Ioi.mp (hφ hs)))

/-- On test functions supported in `(0, ∞)`, `regPosInv` (`t_+^{-1}`) agrees with the classical
Lebesgue integral `∫_{t > 0} φ(t) / t dt`. -/
theorem regPosInv_apply_of_tsupport_subset_Ioi {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ)) :
    regPosInv φ = ∫ t in Set.Ioi (0 : ℝ), ((φ t / t : ℝ) : ℂ) := by
  rw [regPosInv_apply]
  have hcast : -(∫ t in Set.Ioi (0 : ℝ), ((Real.log t * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ)) =
      ((-(∫ t in Set.Ioi (0 : ℝ), Real.log t * deriv (φ : ℝ → ℝ) t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]; congr 2; exact integral_ofReal
  have hcast_rhs : ∫ t in Set.Ioi (0 : ℝ), ((φ t / t : ℝ) : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), φ t / t : ℝ) : ℂ) := integral_ofReal
  rw [hcast, hcast_rhs]
  congr 1
  obtain ⟨a, b, ha, hab, hsub⟩ :=
    exists_Ioo_tsupport_subset_of_subset_Ioi φ.hasCompactSupport hφ
  have hφ_out : ∀ t, t ∉ Set.Ioo a b → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hsub hmem)
  have hd_out : ∀ t, t ∉ Set.Ioo a b → deriv (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hsub (tsupport_deriv_subset hmem))
  rw [setIntegral_Ioi_eq_intervalIntegral_of_vanish ha hab (fun t ht ↦ by simp [hd_out t ht]),
    setIntegral_Ioi_eq_intervalIntegral_of_vanish ha hab (fun t ht ↦ by simp [hφ_out t ht])]
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab] at hx
    exact Real.hasDerivAt_log (lt_of_lt_of_le ha hx.1).ne'
  have hu' : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha hx.1).ne')
  rw [intervalIntegral_ibp_vanish hu hu' φ (hφ_out a fun h ↦ lt_irrefl a h.1)
    (hφ_out b fun h ↦ lt_irrefl b h.2), neg_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- `regPosInv` (`t_+^{-1}`) vanishes on every test function supported in `(-∞, 0)`. -/
theorem regPosInv_apply_of_tsupport_subset_Iio {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Iio (0 : ℝ)) :
    regPosInv φ = 0 := by
  rw [regPosInv_apply, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hd0 : deriv (φ : ℝ → ℝ) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφ (tsupport_deriv_subset hmem)).not_ge ht.le
  simp [hd0]

/-- On test functions supported in `(-∞, 0)`, `regNegInv` agrees with the classical signed Lebesgue
integral `∫_{t < 0} φ(t) / t dt`. -/
theorem regNegInv_apply_of_tsupport_subset_Iio {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Iio (0 : ℝ)) :
    regNegInv φ = ∫ t in Set.Iio (0 : ℝ), ((φ t / t : ℝ) : ℂ) := by
  rw [regNegInv_def, neg_apply, reflectCLM_apply,
    regPosInv_apply_of_tsupport_subset_Ioi (tsupport_reflect_subset_Ioi hφ)]
  have hfun : (fun s : ℝ ↦ ((TestFunction.reflectCLM mapsTo_neg_top_real φ s / s : ℝ) : ℂ)) =
      fun s ↦ -((φ (-s) / (-s) : ℝ) : ℂ) := by
    ext s
    rw [TestFunction.reflectCLM_apply, div_neg, Complex.ofReal_neg, neg_neg]
  rw [hfun, integral_neg, neg_neg, setIntegral_Ioi_comp_neg (fun t ↦ ((φ t / t : ℝ) : ℂ))]

/-- `regNegInv` vanishes on every test function supported in `(0, ∞)`. -/
theorem regNegInv_apply_of_tsupport_subset_Ioi {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ)) :
    regNegInv φ = 0 := by
  rw [regNegInv_def, neg_apply, reflectCLM_apply, neg_eq_zero]
  exact regPosInv_apply_of_tsupport_subset_Iio (tsupport_reflect_subset_Iio hφ)

/-- On test functions supported in `(0, ∞)`, `regPosInvSq` (`t_+^{-2}`) agrees with the classical
Lebesgue integral `∫_{t > 0} φ(t) / t^2 dt`. -/
theorem regPosInvSq_apply_of_tsupport_subset_Ioi {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ)) :
    regPosInvSq φ = ∫ t in Set.Ioi (0 : ℝ), ((φ t / t ^ 2 : ℝ) : ℂ) := by
  have h0not : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ lt_irrefl (0 : ℝ) (hφ h)
  have hd0 : deriv (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ h0not (tsupport_deriv_subset hmem)
  have hstep : regPosInvSq φ = regPosInv (∂_{(1 : ℝ)} φ) := by
    rw [regPosInvSq_def, sub_apply, neg_apply, lineDerivOp_apply_apply, map_neg, neg_neg,
      deltaDerivSMul_apply, iteratedDeriv_one, hd0, mul_zero, zero_smul, sub_zero]
  have hd_supp : tsupport ((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) :=
    (TestFunction.tsupport_lineDerivOp_subset φ (1 : ℝ)).trans hφ
  rw [hstep, regPosInv_apply_of_tsupport_subset_Ioi hd_supp]
  have hcast : ∫ t in Set.Ioi (0 : ℝ),
      (((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) t / t : ℝ) : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), deriv (φ : ℝ → ℝ) t / t : ℝ) : ℂ) := by
    simp_rw [TestFunction.lineDerivOp_one_apply_eq_deriv]; exact integral_ofReal
  have hcast_rhs : ∫ t in Set.Ioi (0 : ℝ), ((φ t / t ^ 2 : ℝ) : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), φ t / t ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hcast, hcast_rhs]
  congr 1
  obtain ⟨a, b, ha, hab, hsub⟩ :=
    exists_Ioo_tsupport_subset_of_subset_Ioi φ.hasCompactSupport hφ
  have hφ_out : ∀ t, t ∉ Set.Ioo a b → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hsub hmem)
  have hd_out : ∀ t, t ∉ Set.Ioo a b → deriv (φ : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hsub (tsupport_deriv_subset hmem))
  rw [setIntegral_Ioi_eq_intervalIntegral_of_vanish ha hab (fun t ht ↦ by simp [hd_out t ht]),
    setIntegral_Ioi_eq_intervalIntegral_of_vanish ha hab (fun t ht ↦ by simp [hφ_out t ht])]
  have hlhs_rw : ∫ t in a..b, deriv (φ : ℝ → ℝ) t / t =
      ∫ t in a..b, t⁻¹ * deriv (φ : ℝ → ℝ) t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_inv (lt_of_lt_of_le ha hx.1).ne'
  have hu' : IntervalIntegrable (fun x : ℝ ↦ -(x ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_inv₀.comp (continuousOn_pow 2) ?_).neg)
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne'
  rw [hlhs_rw, intervalIntegral_ibp_vanish hu hu' φ (hφ_out a fun h ↦ lt_irrefl a h.1)
    (hφ_out b fun h ↦ lt_irrefl b h.2)]
  calc -∫ x in a..b, -(x ^ 2)⁻¹ * φ x
      = ∫ x in a..b, (x ^ 2)⁻¹ * φ x := by simp_rw [neg_mul, intervalIntegral.integral_neg, neg_neg]
    _ = ∫ x in a..b, φ x / x ^ 2 := intervalIntegral.integral_congr fun x _ ↦ by ring

/-- `regPosInvSq` (`t_+^{-2}`) vanishes on every test function supported in `(-∞, 0)`. -/
theorem regPosInvSq_apply_of_tsupport_subset_Iio {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Iio (0 : ℝ)) :
    regPosInvSq φ = 0 := by
  have h0not : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ lt_irrefl (0 : ℝ) (hφ h)
  have hd0 : deriv (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ h0not (tsupport_deriv_subset hmem)
  rw [regPosInvSq_def, sub_apply, neg_apply, lineDerivOp_apply_apply, map_neg, neg_neg,
    deltaDerivSMul_apply, iteratedDeriv_one, hd0, mul_zero, zero_smul, sub_zero]
  exact regPosInv_apply_of_tsupport_subset_Iio
    ((TestFunction.tsupport_lineDerivOp_subset φ (1 : ℝ)).trans hφ)

/-- On test functions supported in `(-∞, 0)`, `regNegInvSq` agrees with the classical Lebesgue
integral `∫_{t < 0} φ(t) / t^2 dt`. -/
theorem regNegInvSq_apply_of_tsupport_subset_Iio {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Iio (0 : ℝ)) :
    regNegInvSq φ = ∫ t in Set.Iio (0 : ℝ), ((φ t / t ^ 2 : ℝ) : ℂ) := by
  rw [regNegInvSq_def, reflectCLM_apply,
    regPosInvSq_apply_of_tsupport_subset_Ioi (tsupport_reflect_subset_Ioi hφ)]
  have hfun : (fun s : ℝ ↦
        ((TestFunction.reflectCLM mapsTo_neg_top_real φ s / s ^ 2 : ℝ) : ℂ)) =
      fun s ↦ ((φ (-s) / (-s) ^ 2 : ℝ) : ℂ) := by
    ext s
    rw [TestFunction.reflectCLM_apply, neg_sq]
  rw [hfun, setIntegral_Ioi_comp_neg (fun t ↦ ((φ t / t ^ 2 : ℝ) : ℂ))]

/-- `regNegInvSq` vanishes on every test function supported in `(0, ∞)`. -/
theorem regNegInvSq_apply_of_tsupport_subset_Ioi {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ)) :
    regNegInvSq φ = 0 := by
  rw [regNegInvSq_def, reflectCLM_apply]
  exact regPosInvSq_apply_of_tsupport_subset_Iio (tsupport_reflect_subset_Iio hφ)

private lemma locallyIntegrableOn_inv_of_ne_zero {S : Set ℝ} (hS : MeasurableSet S)
    (h0 : ∀ t ∈ S, t ≠ 0) :
    LocallyIntegrableOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) S volume :=
  (Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv₀.mono h0)).locallyIntegrableOn hS

private lemma locallyIntegrableOn_inv_sq_of_ne_zero {S : Set ℝ} (hS : MeasurableSet S)
    (h0 : ∀ t ∈ S, t ≠ 0) :
    LocallyIntegrableOn (fun t : ℝ ↦ (((t ^ 2)⁻¹ : ℝ) : ℂ)) S volume :=
  (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_inv₀.comp (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (h0 t ht))
    ).locallyIntegrableOn hS

private lemma coe_monoCLM_top {U : Opens ℝ} (φ : 𝓓(U, ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = φ := by
  ext t
  rw [TestFunction.monoCLM_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨le_rfl, le_top⟩ h

private lemma restrictCLM_eq_zero_of_forall {U : Opens ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (hT : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ U → T φ = 0) :
    (restrictCLM T : 𝓓'(U, ℂ)) = 0 := by
  ext φ
  rw [restrictCLM_apply, zero_apply]
  exact hT _ ((coe_monoCLM_top φ).symm ▸ φ.tsupport_subset)

private lemma restrictCLM_eq_ofFun_div {U : Opens ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {p : ℝ → ℝ}
    (hp : LocallyIntegrableOn (fun t : ℝ ↦ (((p t)⁻¹ : ℝ) : ℂ)) U volume)
    (hT : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      tsupport (φ : ℝ → ℝ) ⊆ U → T φ = ∫ t in (U : Set ℝ), ((φ t / p t : ℝ) : ℂ)) :
    (restrictCLM T : 𝓓'(U, ℂ)) =
      ofFun U (fun t : ℝ ↦ (((p t)⁻¹ : ℝ) : ℂ)) volume ⊤ := by
  ext φ
  have hmono := coe_monoCLM_top φ
  have hsupp : tsupport ((TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆ U :=
    hmono ▸ φ.tsupport_subset
  rw [restrictCLM_apply, hT _ hsupp, ofFun_apply hp]
  have h1 : ∀ t : ℝ, (TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens ℝ), ℝ)) t = φ t := congrFun hmono
  simp_rw [h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).trans ?_
  · have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (φ.tsupport_subset hm)
    simp [h0]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul]

/-- Restricting `regPosInv` to `(0, ∞)` via `Distribution.restrictCLM` yields the regular
distribution of `t ↦ t⁻¹`. -/
theorem restrictCLM_regPosInv_Ioi :
    (restrictCLM regPosInv : 𝓓'(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) =
      ofFun ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) volume ⊤ :=
  restrictCLM_eq_ofFun_div
    (locallyIntegrableOn_inv_of_ne_zero measurableSet_Ioi fun _ ht ↦ ne_of_gt ht)
    fun _ ↦ regPosInv_apply_of_tsupport_subset_Ioi

/-- Restricting `regPosInv` to `(-∞, 0)` yields `0`. -/
@[simp]
theorem restrictCLM_regPosInv_Iio :
    (restrictCLM regPosInv : 𝓓'(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℂ)) = 0 :=
  restrictCLM_eq_zero_of_forall fun _ ↦ regPosInv_apply_of_tsupport_subset_Iio

/-- Restricting `regNegInv` to `(-∞, 0)` yields the regular distribution of `t ↦ t⁻¹`. -/
theorem restrictCLM_regNegInv_Iio :
    (restrictCLM regNegInv : 𝓓'(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℂ)) =
      ofFun ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩ (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) volume ⊤ :=
  restrictCLM_eq_ofFun_div
    (locallyIntegrableOn_inv_of_ne_zero measurableSet_Iio fun _ ht ↦ ne_of_lt ht)
    fun _ ↦ regNegInv_apply_of_tsupport_subset_Iio

/-- Restricting `regNegInv` to `(0, ∞)` yields `0`. -/
@[simp]
theorem restrictCLM_regNegInv_Ioi :
    (restrictCLM regNegInv : 𝓓'(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) = 0 :=
  restrictCLM_eq_zero_of_forall fun _ ↦ regNegInv_apply_of_tsupport_subset_Ioi

/-- Restricting `regPosInvSq` to `(0, ∞)` yields the regular distribution of `t ↦ (t^2)⁻¹`. -/
theorem restrictCLM_regPosInvSq_Ioi :
    (restrictCLM regPosInvSq : 𝓓'(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) =
      ofFun ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ (fun t : ℝ ↦ (((t ^ 2)⁻¹ : ℝ) : ℂ)) volume ⊤ :=
  restrictCLM_eq_ofFun_div
    (locallyIntegrableOn_inv_sq_of_ne_zero measurableSet_Ioi fun _ ht ↦ ne_of_gt ht)
    fun _ ↦ regPosInvSq_apply_of_tsupport_subset_Ioi

/-- Restricting `regPosInvSq` to `(-∞, 0)` yields `0`. -/
@[simp]
theorem restrictCLM_regPosInvSq_Iio :
    (restrictCLM regPosInvSq : 𝓓'(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℂ)) = 0 :=
  restrictCLM_eq_zero_of_forall fun _ ↦ regPosInvSq_apply_of_tsupport_subset_Iio

/-- Restricting `regNegInvSq` to `(-∞, 0)` yields the regular distribution of `t ↦ (t^2)⁻¹`. -/
theorem restrictCLM_regNegInvSq_Iio :
    (restrictCLM regNegInvSq : 𝓓'(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℂ)) =
      ofFun ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩ (fun t : ℝ ↦ (((t ^ 2)⁻¹ : ℝ) : ℂ)) volume ⊤ :=
  restrictCLM_eq_ofFun_div
    (locallyIntegrableOn_inv_sq_of_ne_zero measurableSet_Iio fun _ ht ↦ ne_of_lt ht)
    fun _ ↦ regNegInvSq_apply_of_tsupport_subset_Iio

/-- Restricting `regNegInvSq` to `(0, ∞)` yields `0`. -/
@[simp]
theorem restrictCLM_regNegInvSq_Ioi :
    (restrictCLM regNegInvSq : 𝓓'(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) = 0 :=
  restrictCLM_eq_zero_of_forall fun _ ↦ regNegInvSq_apply_of_tsupport_subset_Ioi

end RegularizedPowers

/-! ### Cauchy Principal Value Distribution -/

section CauchyPrincipalValue

/-- **Cauchy principal value distribution** `vp(1/t) ∈ 𝓓'((⊤ : Opens ℝ), ℂ)`, defined as the
sum `regPosInv + regNegInv`, so that `cauchyPVInv φ = lim_{δ → 0⁺} ∫_{|t| ≥ δ} φ(t)/t dt`. -/
def cauchyPVInv : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  regPosInv + regNegInv

/-- Definitional unfolding of `Distribution.cauchyPVInv` as `regPosInv + regNegInv`. -/
theorem cauchyPVInv_def :
    cauchyPVInv = regPosInv + regNegInv := by
  rfl

/-- Pairing of `Distribution.cauchyPVInv` with a real test function `φ`:
`cauchyPVInv φ = -(∫ t in Set.Ioi 0, ((Real.log t * deriv φ t : ℝ) : ℂ)) -
  ∫ t in Set.Iio 0, ((Real.log (-t) * deriv φ t : ℝ) : ℂ)`. -/
@[simp, grind =]
theorem cauchyPVInv_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    cauchyPVInv φ =
      -(∫ t in Set.Ioi (0 : ℝ), ((Real.log t * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ)) -
        ∫ t in Set.Iio (0 : ℝ), ((Real.log (-t) * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) := by
  rw [cauchyPVInv_def, add_apply, regPosInv_apply, regNegInv_apply, sub_eq_add_neg]

/-- For every real test function `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)`, the symmetric difference quotient
`s ↦ (φ s - φ (-s)) / s` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_sub_div_Ioi (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    IntegrableOn (fun s : ℝ ↦ (φ s - φ (-s)) / s) (Set.Ioi 0) volume := by
  let g : 𝓓((⊤ : Opens ℝ), ℝ) := φ - TestFunction.reflectCLM mapsTo_neg_top_real φ
  have hg_val : ∀ s : ℝ, g s = φ s - φ (-s) := fun s ↦ by
    simp [g]
  have hg0 : g 0 = 0 := by simp [hg_val]
  obtain ⟨R₀, hR₀⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 (R₀ + 1)
  have hg_out : ∀ s ≥ R, g s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hmem' : |s| ≤ R₀ := by simpa [mem_closedBall, Real.dist_eq] using hR₀ hmem
      linarith [le_abs_self s, le_max_right 1 (R₀ + 1)]
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    ((g.contDiff.continuous_deriv (by simp)).norm.continuousOn (s := Set.Icc (0 : ℝ) R))
  let C' : ℝ := max 0 C
  have hbound_Icc : ∀ s ∈ Set.Icc (0 : ℝ) R, ‖g s‖ ≤ C' * s := fun s hs ↦ by
    have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) R, DifferentiableAt ℝ (g : ℝ → ℝ) x := fun x _ ↦
      g.contDiff.differentiable (by simp) x
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) R, ‖deriv (g : ℝ → ℝ) x‖ ≤ C' := fun x hx ↦
      (hC (mem_image_of_mem _ hx)).trans (le_max_right 0 C)
    have hmvt := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_deriv_le hdiff hbd
      ⟨le_rfl, le_trans zero_le_one (le_max_left 1 (R₀ + 1))⟩ hs
    rw [hg0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at hmvt
    exact hmvt
  have hcont : ContinuousOn (fun s : ℝ ↦ (φ s - φ (-s)) / s) (Set.Ioi 0) :=
    ((φ.continuous.sub (φ.continuous.comp continuous_neg)).continuousOn).div continuousOn_id
      fun _ hs ↦ ne_of_gt hs
  have hint_ind : IntegrableOn (Set.indicator (Set.Ioc 0 R) (fun _ : ℝ ↦ C')) (Set.Ioi 0)
      volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := C') (hs := measure_Ioc_lt_top.ne))).integrableOn
  refine Integrable.mono' hint_ind (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← hg_val s]
  by_cases hsR : s ≤ R
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs, hsR⟩), norm_div, Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).mpr (hbound_Icc s ⟨hs.le, hsR⟩)
  · have hs_gt : R < s := not_le.mp hsR
    have hs_nmem : s ∉ Set.Ioc 0 R := fun h ↦ hsR h.2
    simp [hg_out s hs_gt.le, hs_nmem]

/-- Representation of `Distribution.cauchyPVInv` as the symmetric-difference Lebesgue integral
over `(0, ∞)`: `cauchyPVInv φ = ∫ s in Set.Ioi 0, (((φ s - φ (-s)) / s : ℝ) : ℂ)`. -/
theorem cauchyPVInv_eq_integral_sub (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    cauchyPVInv φ = ∫ s in Set.Ioi (0 : ℝ), (((φ s - φ (-s)) / s : ℝ) : ℂ) := by
  let g : 𝓓((⊤ : Opens ℝ), ℝ) := φ - TestFunction.reflectCLM mapsTo_neg_top_real φ
  have hg_val : ∀ s : ℝ, g s = φ s - φ (-s) := fun s ↦ by simp [g]
  have hg0 : g 0 = 0 := by simp [hg_val]
  have h_eq : cauchyPVInv φ = regPosInv g := by
    rw [cauchyPVInv_def, add_apply, regNegInv_def, neg_apply, reflectCLM_apply,
      ← sub_eq_add_neg, ← map_sub]
  rw [h_eq, regPosInv_apply]
  have hcast1 : -(∫ t in Set.Ioi (0 : ℝ), ((Real.log t * deriv (g : ℝ → ℝ) t : ℝ) : ℂ)) =
      ((-(∫ t in Set.Ioi (0 : ℝ), Real.log t * deriv (g : ℝ → ℝ) t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]
    congr 2
    exact integral_ofReal
  have hcast2 : (∫ s in Set.Ioi (0 : ℝ), (((φ s - φ (-s)) / s : ℝ) : ℂ)) =
      ((∫ s in Set.Ioi (0 : ℝ), (φ s - φ (-s)) / s : ℝ) : ℂ) := integral_ofReal
  rw [hcast1, hcast2]
  congr 1
  obtain ⟨R₀, hR₀⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 (R₀ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_out : ∀ t > R₀, g t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ by
    have hmem' : |t| ≤ R₀ := by simpa [mem_closedBall, Real.dist_eq] using hR₀ hmem
    linarith [le_abs_self t]
  have hg_zero : ∀ t ≥ R, g t = 0 := fun t ht ↦ hg_out t (by linarith [le_max_right 1 (R₀ + 1)])
  have hdg_zero : ∀ t > R, deriv (g : ℝ → ℝ) t = 0 := fun t ht ↦ by
    have hev : (g : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith [le_max_right 1 (R₀ + 1)] : R₀ < t)] with s hs
      exact hg_out s (Set.mem_Ioi.mp hs)
    simpa using hev.deriv_eq
  have hdg_supp : HasCompactSupport (deriv (g : ℝ → ℝ)) := by
    have hcoe : deriv (g : ℝ → ℝ) = ((∂_{(1 : ℝ)} g : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) := by
      ext s
      exact (TestFunction.lineDerivOp_one_apply_eq_deriv g s).symm
    rw [hcoe]
    exact (∂_{(1 : ℝ)} g).hasCompactSupport
  have hint_lhs_Ioo : IntegrableOn (fun t ↦ Real.log t * deriv (g : ℝ → ℝ) t) (Set.Ioo 0 R)
      volume :=
    (integrableOn_log_mul_of_hasCompactSupport (g.contDiff.continuous_deriv (by simp))
      hdg_supp).mono_set Ioo_subset_Ioi_self
  have hint_rhs_Ioo : IntegrableOn (fun s : ℝ ↦ (φ s - φ (-s)) / s) (Set.Ioo 0 R) volume :=
    (integrableOn_sub_div_Ioi φ).mono_set Ioo_subset_Ioi_self
  have hlhs_eq : ∫ t in Set.Ioi (0 : ℝ), Real.log t * deriv (g : ℝ → ℝ) t =
      ∫ t in Set.Ioo 0 R, Real.log t * deriv (g : ℝ → ℝ) t := by
    rw [setIntegral_Ioi_eq_Ioc_of_gt (R := R) (fun t ht ↦ by rw [hdg_zero t ht, mul_zero]),
      integral_Ioc_eq_integral_Ioo]
  have hrhs_eq : ∫ s in Set.Ioi (0 : ℝ), (φ s - φ (-s)) / s =
      ∫ s in Set.Ioo 0 R, (φ s - φ (-s)) / s := by
    rw [setIntegral_Ioi_eq_Ioc_of_gt (R := R) (fun s hs ↦ by
      rw [← hg_val s, hg_zero s hs.le, zero_div]), integral_Ioc_eq_integral_Ioo]
  rw [hlhs_eq, hrhs_eq]
  have hibp : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      -(∫ t in Set.Ioc δ R, Real.log t * deriv (g : ℝ → ℝ) t) =
        Real.log δ * g δ + ∫ t in Set.Ioc δ R, (φ t - φ (-t)) / t := by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with δ hδ
    have hle : δ ≤ R := hδ.2.le
    rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hu : ∀ x ∈ Set.uIcc δ R, HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
      rw [Set.uIcc_of_le hle] at hx
      exact Real.hasDerivAt_log (lt_of_lt_of_le hδ.1 hx.1).ne'
    have hv : ∀ x ∈ Set.uIcc δ R, HasDerivAt (g : ℝ → ℝ) (deriv (g : ℝ → ℝ) x) x := fun x _ ↦
      (g.contDiff.differentiable (by simp) x).hasDerivAt
    have hu' : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume δ R :=
      ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hle] at hx; exact (lt_of_lt_of_le hδ.1 hx.1).ne')
    have hv' : IntervalIntegrable (deriv (g : ℝ → ℝ)) volume δ R :=
      (g.contDiff.continuous_deriv (by simp)).intervalIntegrable δ R
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hint_cancel : ∫ x in δ..R, x⁻¹ * g x = ∫ x in δ..R, (φ x - φ (-x)) / x :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hg_val x]; ring
    rw [hparts, hg_zero R le_rfl, mul_zero, zero_sub, hint_cancel]
    ring
  have hlim1 : Tendsto (fun δ : ℝ ↦ -(∫ t in Set.Ioc δ R, Real.log t * deriv (g : ℝ → ℝ) t))
      (𝓝[>] 0) (𝓝 (-(∫ t in Set.Ioo 0 R, Real.log t * deriv (g : ℝ → ℝ) t))) :=
    (tendsto_setIntegral_Ioc_Ioo hR_pos hint_lhs_Ioo).neg
  have hlim_bdry : Tendsto (fun δ : ℝ ↦ Real.log δ * g δ) (𝓝[>] 0) (𝓝 0) := by
    have hlog0 : Tendsto (fun δ : ℝ ↦ δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hslope : Tendsto (slope (g : ℝ → ℝ) 0) (𝓝[>] 0) (𝓝 (deriv (g : ℝ → ℝ) 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp
        (g.contDiff.differentiable (by simp) 0).hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    have hprod : Tendsto (fun δ : ℝ ↦ (δ * Real.log δ) * slope (g : ℝ → ℝ) 0 δ)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog0.mul hslope
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    field_simp [hδ0]
  have hlim2 : Tendsto (fun δ : ℝ ↦ Real.log δ * g δ + ∫ t in Set.Ioc δ R, (φ t - φ (-t)) / t)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo 0 R, (φ t - φ (-t)) / t)) := by
    simpa using hlim_bdry.add (tendsto_setIntegral_Ioc_Ioo hR_pos hint_rhs_Ioo)
  exact tendsto_nhds_unique (hlim1.congr' hibp) hlim2

private lemma integrableOn_div_Ici_of_hasCompactSupport {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ ↦ ψ s / s) (Set.Ici δ) volume := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max δ R₀
  have hcont_on : ContinuousOn (fun s : ℝ ↦ ψ s / s) (Set.Icc δ M) :=
    hcont.continuousOn.div continuousOn_id fun s hs ↦ (lt_of_lt_of_le hδ hs.1).ne'
  have hint_Icc : IntegrableOn (fun s : ℝ ↦ ψ s / s) (Set.Icc δ M) volume :=
    hcont_on.integrableOn_Icc
  have hind : (Set.Ici δ).indicator (fun s : ℝ ↦ ψ s / s) =
      (Set.Icc δ M).indicator (fun s : ℝ ↦ ψ s / s) := by
    ext s
    by_cases hs : δ ≤ s
    · by_cases hsM : s ≤ M
      · simp [Set.indicator, hs, hsM]
      · have hs_out : R₀ < s := lt_of_le_of_lt (le_max_right δ R₀) (not_le.mp hsM)
        have hψ0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have hm' : |s| ≤ R₀ := by simpa [mem_closedBall, Real.dist_eq] using hR₀ hm
          linarith [le_abs_self s]
        have hnmem : s ∉ Set.Icc δ M := fun h ↦ hsM h.2
        simp [Set.indicator, hs, hnmem, hψ0]
    · have hnmem : s ∉ Set.Icc δ M := fun h ↦ hs h.1
      simp [Set.indicator, hs, hnmem]
  rw [← integrable_indicator_iff measurableSet_Ici, hind,
    integrable_indicator_iff measurableSet_Icc]
  exact hint_Icc

/-- **Truncated principal value limit**: `Distribution.cauchyPVInv` equals the limit of truncated
integrals outside `(-δ, δ)` as `δ → 0⁺`:
`lim_{δ → 0⁺} ∫_{|t| ≥ δ} φ(t)/t dt = cauchyPVInv φ`. -/
theorem tendsto_integral_cauchyPVInv (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun δ : ℝ ↦ ∫ t in {t : ℝ | δ ≤ |t|}, ((φ t / t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (cauchyPVInv φ)) := by
  rw [cauchyPVInv_eq_integral_sub]
  have hcast : ∀ S : Set ℝ,
      (∫ t in S, ((φ t / t : ℝ) : ℂ)) = ((∫ t in S, φ t / t : ℝ) : ℂ) := fun _ ↦ integral_ofReal
  simp_rw [hcast]
  have hcast_lim : (∫ s in Set.Ioi (0 : ℝ), (((φ s - φ (-s)) / s : ℝ) : ℂ)) =
      ((∫ s in Set.Ioi (0 : ℝ), (φ s - φ (-s)) / s : ℝ) : ℂ) := integral_ofReal
  rw [hcast_lim]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
  have heq_Ici : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ t in {t : ℝ | δ ≤ |t|}, φ t / t) = ∫ s in Set.Ici δ, (φ s - φ (-s)) / s := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have hset : {t : ℝ | δ ≤ |t|} = Set.Iic (-δ) ∪ Set.Ici δ := by
      ext t
      simp [le_abs']
    have hdisj : Disjoint (Set.Iic (-δ)) (Set.Ici δ) := Iic_disjoint_Ici.mpr (by linarith)
    have hint_pos : IntegrableOn (fun s : ℝ ↦ φ s / s) (Set.Ici δ) volume :=
      integrableOn_div_Ici_of_hasCompactSupport φ.continuous φ.hasCompactSupport hδ_pos
    have hcomp_neg_supp : HasCompactSupport (fun s : ℝ ↦ φ (-s)) :=
      φ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding
    have hint_comp_neg : IntegrableOn (fun s : ℝ ↦ φ (-s) / s) (Set.Ici δ) volume :=
      integrableOn_div_Ici_of_hasCompactSupport (φ.continuous.comp continuous_neg)
        hcomp_neg_supp hδ_pos
    have hint_neg : IntegrableOn (fun t : ℝ ↦ φ t / t) (Set.Iic (-δ)) volume := by
      obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
      let m : ℝ := min (-δ) (-R₀)
      have hcont_on : ContinuousOn (fun t : ℝ ↦ φ t / t) (Set.Icc m (-δ)) :=
        φ.continuous.continuousOn.div continuousOn_id fun t ht ↦
          (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hδ_pos)).ne
      have hind : (Set.Iic (-δ)).indicator (fun t : ℝ ↦ φ t / t) =
          (Set.Icc m (-δ)).indicator (fun t : ℝ ↦ φ t / t) := by
        ext t
        by_cases ht : t ≤ -δ
        · by_cases htm : m ≤ t
          · simp [Set.indicator, ht, htm]
          · have ht_out : t < -R₀ :=
              lt_of_lt_of_le (not_le.mp htm) (min_le_right (-δ) (-R₀))
            have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
              have hm' : |t| ≤ R₀ := by simpa [mem_closedBall, Real.dist_eq] using hR₀ hm
              linarith [neg_le_abs t]
            have hnmem : t ∉ Set.Icc m (-δ) := fun h ↦ htm h.1
            simp [Set.indicator, ht, hnmem, hφ0]
        · have hnmem : t ∉ Set.Icc m (-δ) := fun h ↦ ht h.2
          simp [Set.indicator, ht, hnmem]
      rw [← integrable_indicator_iff measurableSet_Iic, hind,
        integrable_indicator_iff measurableSet_Icc]
      exact hcont_on.integrableOn_Icc
    have hsplit_neg : ∫ t in Set.Iic (-δ), φ t / t = -∫ s in Set.Ici δ, φ (-s) / s := by
      rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
      have hind_neg : (fun s : ℝ ↦ (Set.Iic (-δ)).indicator (fun t : ℝ ↦ φ t / t) (-s)) =
          -(Set.Ici δ).indicator (fun s : ℝ ↦ φ (-s) / s) := by
        ext s
        by_cases hs : δ ≤ s
        · have hns : -s ≤ -δ := neg_le_neg hs
          simp [Set.indicator, hs, hns, div_neg]
        · have hns : ¬ -s ≤ -δ := fun h ↦ hs (neg_le_neg_iff.mp h)
          simp [Set.indicator, hs, hns]
      rw [hind_neg, Pi.neg_def, integral_neg, integral_indicator measurableSet_Ici]
    rw [hset, setIntegral_union hdisj measurableSet_Ici hint_neg hint_pos, hsplit_neg,
      add_comm, ← sub_eq_add_neg, ← integral_sub hint_pos hint_comp_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    ring
  refine Tendsto.congr' (EventuallyEq.symm heq_Ici) ?_
  let f : ℝ → ℝ := fun s ↦ (φ s - φ (-s)) / s
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ s in Set.Ici δ, f s) = ∫ s in Set.Ioi 0, (Set.Ici δ).indicator f s := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ)]
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := integrableOn_sub_div_Ioi φ
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖) ?_ ?_ hf_int.norm ?_
  · exact Filter.Eventually.of_forall fun _ ↦
      hf_int.aestronglyMeasurable.indicator measurableSet_Ici
  · exact Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun s ↦
      norm_indicator_le_norm_self f s
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with δ hδ
    exact (Set.indicator_of_mem (Set.mem_Ici.mpr hδ.2.le) f).symm

/-- **Coordinate multiplication of `cauchyPVInv` (`vp(1/t)`)** recovers the constant distribution
`1`: `t • cauchyPVInv = 1`. -/
theorem smulLeftCLM_id_cauchyPVInv :
    smulLeftCLM contDiff_id cauchyPVInv =
      ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℂ)) volume ⊤ := by
  rw [cauchyPVInv_def, map_add, smulLeftCLM_id_regPosInv, smulLeftCLM_id_regNegInv,
    heavisideDist_add_heavisideNeg]

/-- **Distributional derivative of `cauchyPVInv` (`vp(1/t)`)**: the `δ_0'` jumps cancel, leaving
`∂_1 cauchyPVInv = -(regPosInvSq + regNegInvSq)`. -/
theorem lineDerivOp_cauchyPVInv :
    ∂_{(1 : ℝ)} cauchyPVInv = -(regPosInvSq + regNegInvSq) := by
  rw [cauchyPVInv_def, LineDeriv.lineDerivOp_add, lineDerivOp_regPosInv, lineDerivOp_regNegInv]
  abel

/-- **Reflection symmetry of `cauchyPVInv` (`vp(1/t)`)**: `vp(1/t)` is an odd distribution,
`reflectCLM mapsTo_neg_top_real cauchyPVInv = -cauchyPVInv`. -/
theorem reflectCLM_cauchyPVInv :
    reflectCLM mapsTo_neg_top_real cauchyPVInv = -cauchyPVInv := by
  rw [cauchyPVInv_def, map_add, regNegInv_def, map_neg,
    reflectCLM_reflectCLM mapsTo_neg_top_real regPosInv]
  abel

/-- Restricting `cauchyPVInv` (`vp(1/t)`) to `(0, ∞)` yields the regular distribution of
`t ↦ t⁻¹`. -/
theorem restrictCLM_cauchyPVInv_Ioi :
    (restrictCLM cauchyPVInv : 𝓓'(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) =
      ofFun ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) volume ⊤ := by
  rw [cauchyPVInv_def, map_add, restrictCLM_regPosInv_Ioi, restrictCLM_regNegInv_Ioi, add_zero]

/-- Restricting `cauchyPVInv` (`vp(1/t)`) to `(-∞, 0)` yields the regular distribution of
`t ↦ t⁻¹`. -/
theorem restrictCLM_cauchyPVInv_Iio :
    (restrictCLM cauchyPVInv : 𝓓'(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℂ)) =
      ofFun ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩ (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) volume ⊤ := by
  rw [cauchyPVInv_def, map_add, restrictCLM_regPosInv_Iio, restrictCLM_regNegInv_Iio, zero_add]

end CauchyPrincipalValue

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness: the positive-halfline regularized inverse distribution `regPosInv`
(`t_+^{-1}`) is nonzero. -/
theorem regPosInv_ne_zero : regPosInv ≠ 0 := by
  intro h0
  apply heavisideNeg_ne_zero
  rw [heavisideNeg_def, ← smulLeftCLM_id_regPosInv, h0, map_zero, map_zero]

/-- Non-vacuity witness: the positive-halfline regularized inverse-square distribution
`regPosInvSq` (`t_+^{-2}`) is nonzero. -/
theorem regPosInvSq_ne_zero : regPosInvSq ≠ 0 := by
  intro h0
  apply regPosInv_ne_zero
  rw [← smulLeftCLM_id_regPosInvSq, h0, map_zero]

/-- Non-vacuity witness: the signed negative-halfline regularized inverse distribution `regNegInv`
is nonzero. -/
theorem regNegInv_ne_zero : regNegInv ≠ 0 := by
  intro h0
  apply heavisideNeg_ne_zero
  rw [← smulLeftCLM_id_regNegInv, h0, map_zero]

/-- Non-vacuity witness: the signed negative-halfline regularized inverse-square distribution
`regNegInvSq` is nonzero. -/
theorem regNegInvSq_ne_zero : regNegInvSq ≠ 0 := by
  intro h0
  apply regNegInv_ne_zero
  rw [← smulLeftCLM_id_regNegInvSq, h0, map_zero]

/-- Non-vacuity witness: the Cauchy principal value distribution `cauchyPVInv` (`vp(1/t)`) is
nonzero. -/
theorem cauchyPVInv_ne_zero : cauchyPVInv ≠ 0 := by
  intro h0
  have h1 : smulLeftCLM contDiff_id cauchyPVInv = 0 := by
    rw [h0, map_zero]
  rw [smulLeftCLM_id_cauchyPVInv] at h1
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have heval := congr($h1 φ)
  rw [ofFun_apply ((locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn _), zero_apply] at heval
  have hfun : (fun x : ℝ ↦ φ x • (1 : ℂ)) = fun x : ℝ ↦ (φ x : ℂ) := by
    ext x
    simp [Complex.real_smul]
  have hcast : ∫ x : ℝ, (φ x : ℂ) = ((∫ x : ℝ, (φ x : ℝ) : ℝ) : ℂ) := integral_ofReal
  rw [hfun, hcast, Complex.ofReal_eq_zero] at heval
  have hpos : 0 < ∫ x : ℝ, (b x : ℝ) :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (0 : ℝ))
      b.hasCompactSupport (fun x ↦ b.nonneg)
      (by rw [b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]; exact one_ne_zero)
  exact hpos.ne' heval

end NonVacuity

end Distribution

end
