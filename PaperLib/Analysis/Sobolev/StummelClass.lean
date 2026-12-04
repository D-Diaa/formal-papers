/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.UniformLocalLp.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Stummel Potential Class and Low-Dimensional Uniformly Local $L^2$ Equivalence

Defines Stummel's local Riesz-weighted $L^2$ potential class `MeasureTheory.IsStummelClass` on
`EuclideanSpace ℝ (Fin n)` across all dimensions `n : ℕ` (with the logarithmic kernel in critical
dimension `n = 4` and the power kernel `t ^ (4 - n)` for `n ≠ 4`), establishes its vector-space
submodule structure, proves that every Stummel potential in every dimension belongs to Kato's
uniformly local space `PaperLib.MeasureTheory.MemUlocLp volume R 2` via a shifted-ball lower-kernel
estimate, proves the reverse inclusion and exact equivalence
`IsStummelClass n v ↔ MemUlocLp volume R 2 v` in dimensions `n ≤ 3`, deduces the embeddings
`L^2(ℝ^n) ⊆ S_n`, `L^∞(ℝ^n) ⊆ S_n`, and `L^2(ℝ^n) + L^∞(ℝ^n) ⊆ S_n` for `n ≤ 3`, and provides
concrete positive and negative benchmark witnesses.

## Main declarations

* `MeasureTheory.stummelKernel`, `MeasureTheory.stummelBallIntegral`,
  `MeasureTheory.stummelSup`, `MeasureTheory.IsStummelClass`,
  `MeasureTheory.stummelSubmodule`: Stummel kernel, ball integral, supremum functional, membership
  predicate, and `𝕜`-submodule.
* `MeasureTheory.isStummelClass_zero`, `MeasureTheory.IsStummelClass.neg`,
  `MeasureTheory.IsStummelClass.const_smul`, `MeasureTheory.IsStummelClass.add`,
  `MeasureTheory.IsStummelClass.sub`: algebraic closure of the Stummel class across all dimensions.
* `MeasureTheory.IsStummelClass.memUlocLp`: in every dimension `n : ℕ` and for every `R > 0`,
  `IsStummelClass n v → MemUlocLp volume R 2 v`.
* `MeasureTheory.stummelSup_le_of_le_three`,
  `MeasureTheory.MemUlocLp.isStummelClass_of_le_three`,
  `MeasureTheory.isStummelClass_iff_memUlocLp_of_le_three`: exact characterization
  `IsStummelClass n v ↔ MemUlocLp volume R 2 v` for `n ≤ 3` and `0 < R`.
* `MeasureTheory.MemLp.isStummelClass_of_le_three`,
  `MeasureTheory.MemLp.isStummelClass_top_of_le_three`,
  `MeasureTheory.IsStummelClass.of_memLp_two_add_top`: embeddings of `L^2`, `L^∞`, and
  `L^2 + L^∞` into `S_n` for `n ≤ 3`.
* `MeasureTheory.isStummelClass_const_of_le_three`,
  `MeasureTheory.not_isStummelClass_coord_one`: non-degenerate separation witnesses.

## References

* F. Stummel, *Singuläre elliptische Differentialoperatoren in Hilbertschen Räumen*,
  Math. Ann. **132** (1956), 150–176.
* H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators*,
  Springer (1987), Section 1.2.
* B. Simon, *Schrödinger semigroups*, Bull. Amer. Math. Soc. (N.S.) **7** (1982), 447–526,
  Section A2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open PaperLib.MeasureTheory (eUlocLpNorm MemUlocLp eUlocLpNorm_le_iff le_eUlocLpNorm
  memUlocLp_iff_of_pos_radius)
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial Stummel kernel on `ℝ^n`: `log(t⁻¹)` in critical dimension `n = 4`, and
`t ^ (4 - (n : ℝ))` for `n ≠ 4`. -/
def stummelKernel (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if n = 4 then ENNReal.ofReal (Real.log t⁻¹) else ENNReal.ofReal (t ^ (4 - (n : ℝ)))

theorem stummelKernel_def (n : ℕ) (t : ℝ) :
    stummelKernel n t =
      if n = 4 then ENNReal.ofReal (Real.log t⁻¹) else ENNReal.ofReal (t ^ (4 - (n : ℝ))) := (rfl)

@[simp]
theorem stummelKernel_four (t : ℝ) :
    stummelKernel 4 t = ENNReal.ofReal (Real.log t⁻¹) := (rfl)

theorem stummelKernel_of_ne_four {n : ℕ} (hn : n ≠ 4) (t : ℝ) :
    stummelKernel n t = ENNReal.ofReal (t ^ (4 - (n : ℝ))) := by
  simp [stummelKernel_def, hn]

/-- Localized Stummel integral of `v : EuclideanSpace ℝ (Fin n) → E` on the closed ball
`Metric.closedBall x r`. -/
def stummelBallIntegral (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in closedBall x r, stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2 ∂volume

theorem stummelBallIntegral_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    stummelBallIntegral n v x r =
      ∫⁻ y in closedBall x r, stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2 ∂volume := (rfl)

/-- Uniform spatial supremum of the Stummel ball integral at radius `r`. -/
def stummelSup (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : EuclideanSpace ℝ (Fin n), stummelBallIntegral n v x r

theorem stummelSup_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E) (r : ℝ) :
    stummelSup n v r = ⨆ x : EuclideanSpace ℝ (Fin n), stummelBallIntegral n v x r := (rfl)

theorem le_stummelSup (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    stummelBallIntegral n v x r ≤ stummelSup n v r :=
  le_iSup (fun z ↦ stummelBallIntegral n v z r) x

/-- A map `v : EuclideanSpace ℝ (Fin n) → E` belongs to the *Stummel potential class* `S_n` if it
is Lebesgue a.e. strongly measurable and `lim_{r → 0+} stummelSup n v r = 0`. -/
def IsStummelClass (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  AEStronglyMeasurable v volume ∧ Tendsto (stummelSup n v) (nhdsWithin 0 (Ioi 0)) (𝓝 0)

theorem isStummelClass_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → E) :
    IsStummelClass n v ↔
      AEStronglyMeasurable v volume ∧ Tendsto (stummelSup n v) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
  Iff.rfl

theorem IsStummelClass.aestronglyMeasurable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → E}
    (hv : IsStummelClass n v) : AEStronglyMeasurable v volume := hv.1

theorem IsStummelClass.tendsto_stummelSup {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → E}
    (hv : IsStummelClass n v) : Tendsto (stummelSup n v) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := hv.2

end Definitions

/-! ### Algebraic closure and submodule structure -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

@[simp]
theorem stummelBallIntegral_zero (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    stummelBallIntegral n (0 : EuclideanSpace ℝ (Fin n) → E) x r = 0 := by
  simp [stummelBallIntegral_def]

@[simp]
theorem stummelSup_zero (r : ℝ) :
    stummelSup n (0 : EuclideanSpace ℝ (Fin n) → E) r = 0 := by
  simp [stummelSup_def]

/-- The zero potential belongs to the Stummel class in every dimension. -/
@[simp]
theorem isStummelClass_zero : IsStummelClass n (0 : EuclideanSpace ℝ (Fin n) → E) :=
  ⟨aestronglyMeasurable_zero, by
    rw [funext (fun r ↦ stummelSup_zero (E := E) (n := n) r)]
    exact tendsto_const_nhds⟩

@[simp]
theorem stummelBallIntegral_neg (v : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    stummelBallIntegral n (-v) x r = stummelBallIntegral n v x r := by
  simp [stummelBallIntegral_def]

@[simp]
theorem stummelSup_neg (v : EuclideanSpace ℝ (Fin n) → E) (r : ℝ) :
    stummelSup n (-v) r = stummelSup n v r := by
  simp [stummelSup_def]

/-- Closure of `IsStummelClass` under negation. -/
theorem IsStummelClass.neg {v : EuclideanSpace ℝ (Fin n) → E} (hv : IsStummelClass n v) :
    IsStummelClass n (-v) :=
  ⟨hv.1.neg, by
    rw [funext (stummelSup_neg v)]
    exact hv.2⟩

theorem stummelSup_mono_ae {u v : EuclideanSpace ℝ (Fin n) → E}
    (h : ∀ᵐ y ∂volume, ‖u y‖ₑ ≤ ‖v y‖ₑ) (r : ℝ) :
    stummelSup n u r ≤ stummelSup n v r := by
  rw [stummelSup_def]
  refine iSup_le fun x ↦ ?_
  rw [stummelBallIntegral_def]
  refine (lintegral_mono_ae ?_).trans (le_stummelSup n v x r)
  filter_upwards [ae_restrict_of_ae h] with y hy
  gcongr

theorem IsStummelClass.mono_ae {u v : EuclideanSpace ℝ (Fin n) → E}
    (hv : IsStummelClass n v) (hu : AEStronglyMeasurable u volume)
    (h : ∀ᵐ y ∂volume, ‖u y‖ₑ ≤ ‖v y‖ₑ) : IsStummelClass n u :=
  ⟨hu, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv.2
    (fun _ ↦ zero_le) (fun r ↦ stummelSup_mono_ae h r)⟩

theorem stummelSup_const_smul_le {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (v : EuclideanSpace ℝ (Fin n) → E) (r : ℝ) :
    stummelSup n (c • v) r ≤ ‖c‖ₑ ^ 2 * stummelSup n v r := by
  rw [stummelSup_def]
  refine iSup_le fun x ↦ ?_
  calc
    stummelBallIntegral n (c • v) x r
        = ∫⁻ y in closedBall x r, stummelKernel n (dist x y) * ‖(c • v) y‖ₑ ^ 2 ∂volume :=
          stummelBallIntegral_def n (c • v) x r
    _ ≤ ∫⁻ y in closedBall x r,
            ‖c‖ₑ ^ 2 * (stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2) ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          have hsm : ‖(c • v) y‖ₑ ≤ ‖c‖ₑ * ‖v y‖ₑ := eNorm_smul_le
          calc
            stummelKernel n (dist x y) * ‖(c • v) y‖ₑ ^ 2
                ≤ stummelKernel n (dist x y) * (‖c‖ₑ * ‖v y‖ₑ) ^ 2 := by gcongr
            _ = ‖c‖ₑ ^ 2 * (stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2) := by ring
    _ = ‖c‖ₑ ^ 2 * stummelBallIntegral n v x r := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), stummelBallIntegral_def]
    _ ≤ ‖c‖ₑ ^ 2 * stummelSup n v r := by
          gcongr
          exact le_stummelSup n v x r

/-- Closure of `IsStummelClass` under bounded scalar multiplication. -/
theorem IsStummelClass.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E]
    [IsBoundedSMul 𝕜 E] {v : EuclideanSpace ℝ (Fin n) → E}
    (hv : IsStummelClass n v) (c : 𝕜) : IsStummelClass n (c • v) := by
  refine ⟨hv.1.const_smul c, ?_⟩
  have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top eNorm_ne_top
  have hlim : Tendsto (fun r ↦ ‖c‖ₑ ^ 2 * stummelSup n v r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hv.2 (.inr hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun r ↦ stummelSup_const_smul_le c v r)

private lemma enorm_add_sq_le_two_mul (a b : E) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have he : (‖a + b‖ₑ ^ 2 : ℝ≥0∞) = ENNReal.ofReal (‖a + b‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hr : (2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) : ℝ≥0∞) = ENNReal.ofReal (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ofReal_norm]
  rw [he, hr]
  exact ENNReal.ofReal_le_ofReal hsq

private lemma measurable_stummelKernel (n : ℕ) : Measurable (stummelKernel n) := by
  by_cases hn : n = 4
  · subst hn
    exact (Real.measurable_log.comp measurable_inv).ennreal_ofReal
  · rw [funext (stummelKernel_of_ne_four hn)]
    exact (measurable_id.pow_const (4 - (n : ℝ))).ennreal_ofReal

theorem stummelSup_add_le {u v : EuclideanSpace ℝ (Fin n) → E}
    (hu : AEStronglyMeasurable u volume) (r : ℝ) :
    stummelSup n (u + v) r ≤ 2 * (stummelSup n u r + stummelSup n v r) := by
  rw [stummelSup_def]
  refine iSup_le fun x ↦ ?_
  have hmk : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ stummelKernel n (dist x y)) :=
    (measurable_stummelKernel n).comp (continuous_const.dist continuous_id).measurable
  have hmu : AEMeasurable (fun y ↦ stummelKernel n (dist x y) * ‖u y‖ₑ ^ 2)
      (volume.restrict (closedBall x r)) :=
    hmk.aemeasurable.mul (hu.restrict.eNorm.pow_const 2)
  calc
    stummelBallIntegral n (u + v) x r
        = ∫⁻ y in closedBall x r, stummelKernel n (dist x y) * ‖(u + v) y‖ₑ ^ 2 ∂volume :=
          stummelBallIntegral_def n (u + v) x r
    _ ≤ ∫⁻ y in closedBall x r,
            2 * (stummelKernel n (dist x y) * ‖u y‖ₑ ^ 2 +
              stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2) ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          calc
            stummelKernel n (dist x y) * ‖(u + v) y‖ₑ ^ 2
                ≤ stummelKernel n (dist x y) * (2 * (‖u y‖ₑ ^ 2 + ‖v y‖ₑ ^ 2)) := by
                  gcongr
                  exact enorm_add_sq_le_two_mul (u y) (v y)
            _ = 2 * (stummelKernel n (dist x y) * ‖u y‖ₑ ^ 2 +
                  stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2) := by ring
    _ = 2 * (stummelBallIntegral n u x r + stummelBallIntegral n v x r) := by
          rw [lintegral_const_mul' 2 _ (by simp), lintegral_add_left' hmu,
            stummelBallIntegral_def, stummelBallIntegral_def]
    _ ≤ 2 * (stummelSup n u r + stummelSup n v r) := by
          gcongr
          · exact le_stummelSup n u x r
          · exact le_stummelSup n v x r

/-- Closure of `IsStummelClass` under addition. -/
theorem IsStummelClass.add {u v : EuclideanSpace ℝ (Fin n) → E}
    (hu : IsStummelClass n u) (hv : IsStummelClass n v) : IsStummelClass n (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  have hlim : Tendsto (fun r ↦ 2 * (stummelSup n u r + stummelSup n v r))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (hu.2.add hv.2) (.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun r ↦ stummelSup_add_le hu.1 r)

/-- Closure of `IsStummelClass` under subtraction. -/
theorem IsStummelClass.sub {u v : EuclideanSpace ℝ (Fin n) → E}
    (hu : IsStummelClass n u) (hv : IsStummelClass n v) : IsStummelClass n (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- The Stummel potential class `S_n(ℝ^n; E)` as a `𝕜`-submodule of
`EuclideanSpace ℝ (Fin n) → E`. -/
def stummelSubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (n : ℕ) : Submodule 𝕜 (EuclideanSpace ℝ (Fin n) → E) where
  carrier := {v | IsStummelClass n v}
  zero_mem' := isStummelClass_zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hv := hv.const_smul c

@[simp]
theorem mem_stummelSubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (n : ℕ) {v : EuclideanSpace ℝ (Fin n) → E} :
    v ∈ stummelSubmodule 𝕜 n ↔ IsStummelClass n v := Iff.rfl

end Algebra

/-! ### Equivalence with uniformly local $L^2$ (`n ≤ 3`) and general uniformly local embedding -/

section UniformLocalEquivalence

variable {E : Type*} [NormedAddCommGroup E]

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (μ := μ) (f := f) two_ne_zero ENNReal.ofNat_ne_top hf
  rw [h]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hpow : (((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 : ℝ≥0∞) =
      ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
    norm_cast
  rw [hpow, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  refine lintegral_congr fun y ↦ ?_
  norm_cast

/-- In dimensions `n ≤ 3`, for every `r : ℝ`, `stummelSup n v r` is bounded above by
`r ^ (4 - n) * (eUlocLpNorm volume r 2 v) ^ 2`. -/
theorem stummelSup_le_of_le_three {n : ℕ} (hn : n ≤ 3) {v : EuclideanSpace ℝ (Fin n) → E}
    (hv : AEStronglyMeasurable v volume) (r : ℝ) :
    stummelSup n v r ≤ ENNReal.ofReal (r ^ (4 - (n : ℝ))) * eUlocLpNorm volume r 2 v ^ 2 := by
  have hn4 : n ≠ 4 := by omega
  have hexp : 0 ≤ 4 - (n : ℝ) := by
    have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    linarith
  rw [stummelSup_def]
  refine iSup_le fun x ↦ ?_
  calc
    stummelBallIntegral n v x r
        = ∫⁻ y in closedBall x r, stummelKernel n (dist x y) * ‖v y‖ₑ ^ 2 ∂volume :=
          stummelBallIntegral_def n v x r
    _ ≤ ∫⁻ y in closedBall x r,
            ENNReal.ofReal (r ^ (4 - (n : ℝ))) * ‖v y‖ₑ ^ 2 ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
          rw [stummelKernel_of_ne_four hn4]
          gcongr
          rw [dist_comm]
          exact mem_closedBall.mp hy
    _ = ENNReal.ofReal (r ^ (4 - (n : ℝ))) * ∫⁻ y in closedBall x r, ‖v y‖ₑ ^ 2 ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (r ^ (4 - (n : ℝ))) * eUlocLpNorm volume r 2 v ^ 2 := by
          gcongr
          rw [lintegral_enorm_sq_eq_eLpNorm_sq _ hv.restrict]
          exact pow_le_pow_left₀ zero_le (le_eUlocLpNorm x) 2

/-- In dimensions `n ≤ 3`, every potential in `MemUlocLp volume R 2 v` (`0 < R`) belongs to the
Stummel class `IsStummelClass n v`. -/
theorem MemUlocLp.isStummelClass_of_le_three {n : ℕ} (hn : n ≤ 3) {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n) → E} (hv : MemUlocLp volume R 2 v) :
    IsStummelClass n v := by
  refine ⟨hv.aestronglyMeasurable, ?_⟩
  let m : ℕ := 4 - n
  have hm_ne : m ≠ 0 := by omega
  have hm_eq : 4 - (n : ℝ) = (m : ℝ) := by
    have hnle : n ≤ 4 := by omega
    exact (Nat.cast_sub hnle).symm
  have hpow_lim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ m))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (r ^ m)) :=
      ENNReal.continuous_ofReal.comp (continuous_pow m)
    simpa [zero_pow hm_ne] using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hC_ne : eUlocLpNorm volume R 2 v ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top hv.eUlocLpNorm_ne_top
  have hprod_lim : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (r ^ m) * eUlocLpNorm volume R 2 v ^ 2)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa only [ zero_mul ] using ENNReal.Tendsto.mul_const hpow_lim (.inr hC_ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrad_le : eUlocLpNorm volume r 2 v ≤ eUlocLpNorm volume R 2 v :=
    eUlocLpNorm_le_iff.mpr fun x ↦
      (eLpNorm_mono_measure v (Measure.restrict_mono
        (closedBall_subset_closedBall hr.2.le) le_rfl)).trans (le_eUlocLpNorm x)
  calc
    stummelSup n v r
        ≤ ENNReal.ofReal (r ^ (4 - (n : ℝ))) * eUlocLpNorm volume r 2 v ^ 2 :=
          stummelSup_le_of_le_three hn hv.aestronglyMeasurable r
    _ = ENNReal.ofReal (r ^ m) * eUlocLpNorm volume r 2 v ^ 2 := by
          rw [hm_eq, Real.rpow_natCast]
    _ ≤ ENNReal.ofReal (r ^ m) * eUlocLpNorm volume R 2 v ^ 2 := by
          gcongr

private lemma kernel_lower_bound_of_Icc {n : ℕ} {ρ r₀ t : ℝ}
    (hρ : 0 < ρ) (hr₀ : r₀ ≤ 1 / 3) (ht : t ∈ Icc ρ r₀) :
    ENNReal.ofReal (if n = 4 then Real.log 2
      else min (ρ ^ (4 - (n : ℝ))) (r₀ ^ (4 - (n : ℝ)))) ≤ stummelKernel n t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hρ ht.1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le ht_pos ht.2
  by_cases hn4 : n = 4
  · subst hn4
    simp only [ ↓reduceIte, stummelKernel_four ]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_inv : (2 : ℝ) ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) ht_pos]
      linarith [ht.2]
    exact Real.log_le_log (by norm_num) ht_inv
  · simp only [hn4, ↓reduceIte, stummelKernel_of_ne_four hn4]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt 0 (4 - (n : ℝ)) with hexp | hexp
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow hρ.le ht.1 hexp)
    · refine (min_le_right _ _).trans ?_
      have ha : 0 ≤ (n : ℝ) - 4 := by linarith
      rw [show (4 - (n : ℝ)) = -((n : ℝ) - 4) by ring,
        Real.rpow_neg hr₀_pos.le, Real.rpow_neg ht_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_le_rpow ht_pos.le ht.2 ha)

/-- **Uniformly Local $L^2$ Embedding across All Dimensions**: for every `n : ℕ` and `R > 0`, every
Stummel-class potential `v ∈ S_n` belongs to `MemUlocLp volume R 2 v`. -/
theorem IsStummelClass.memUlocLp {n : ℕ} {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n) → E} (hv : IsStummelClass n v) :
    MemUlocLp volume R 2 v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨hv.aestronglyMeasurable, ?_⟩
    have hconst : ∀ y : EuclideanSpace ℝ (Fin 0), v y = v 0 :=
      fun y ↦ congrArg v (Subsingleton.elim y 0)
    have heq : v = fun _ : EuclideanSpace ℝ (Fin 0) ↦ v 0 := funext hconst
    rw [heq]
    have hvol : ∀ x : EuclideanSpace ℝ (Fin 0),
        (volume : Measure (EuclideanSpace ℝ (Fin 0))) (closedBall x R) ≤ 1 := by
      intro x
      calc
        (volume : Measure (EuclideanSpace ℝ (Fin 0))) (closedBall x R)
            ≤ volume (univ : Set (EuclideanSpace ℝ (Fin 0))) := measure_mono (subset_univ _)
        _ = 1 := by simp [volume_euclideanSpace_eq_dirac]
    have hle : eUlocLpNorm volume R 2 (fun _ : EuclideanSpace ℝ (Fin 0) ↦ v 0) ≤ ‖v 0‖ₑ * 1 := by
      refine eUlocLpNorm_le_iff.mpr fun x ↦ ?_
      calc
        eLpNorm (fun _ : EuclideanSpace ℝ (Fin 0) ↦ v 0) 2 (volume.restrict (closedBall x R))
            = ‖v 0‖ₑ * (volume.restrict (closedBall x R) univ) ^ (1 / (2 : ℝ≥0∞).toReal) :=
              eLpNorm_const' (v 0) two_ne_zero ENNReal.ofNat_ne_top
        _ ≤ ‖v 0‖ₑ * 1 := by
              gcongr
              rw [Measure.restrict_apply_univ]
              exact ENNReal.rpow_le_one (hvol x) (by positivity)
    exact hle.trans_lt (ENNReal.mul_lt_top eNorm_lt_top ENNReal.one_lt_top)
  · have hev : ∀ᶠ r in nhdsWithin 0 (Ioi 0), stummelSup n v r < 1 :=
      hv.tendsto_stummelSup.eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let r₀ : ℝ := min (δ / 2) (1 / 3)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (by norm_num)
    have hr₀_le : r₀ ≤ 1 / 3 := min_le_right _ _
    have hr₀_lt_δ : r₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hsup_lt : stummelSup n v r₀ < 1 := by
      refine hδ ⟨?_, hr₀_pos⟩
      simpa [Real.dist_eq, abs_of_pos hr₀_pos] using hr₀_lt_δ
    let ρ : ℝ := r₀ / 3
    have hρ_def : ρ = r₀ / 3 := rfl
    have hρ_pos : 0 < ρ := by positivity
    let κ : ℝ := if n = 4 then Real.log 2 else min (ρ ^ (4 - (n : ℝ))) (r₀ ^ (4 - (n : ℝ)))
    have hκ_pos : 0 < κ := by
      by_cases hn4 : n = 4
      · simp [κ, hn4, Real.log_pos one_lt_two]
      · simp only [κ, hn4, ↓reduceIte]
        exact lt_min (Real.rpow_pos_of_pos hρ_pos _) (Real.rpow_pos_of_pos hr₀_pos _)
    have hκ_ne_zero : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.mpr hκ_pos).ne'
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have he_norm : ‖e‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn_pos⟩
    have hmem_ρ : MemUlocLp volume ρ 2 v := by
      refine ⟨hv.aestronglyMeasurable, ?_⟩
      have hle : eUlocLpNorm volume ρ 2 v ≤ ((ENNReal.ofReal κ)⁻¹) ^ (1 / 2 : ℝ) := by
        refine eUlocLpNorm_le_iff.mpr fun x₀ ↦ ?_
        let z : EuclideanSpace ℝ (Fin n) := x₀ + (2 * ρ) • e
        have hdist_zx : dist z x₀ = 2 * ρ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), he_norm, mul_one]
        have hsub_ball : closedBall x₀ ρ ⊆ closedBall z r₀ := by
          intro y hy
          rw [mem_closedBall] at hy ⊢
          have htri : dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
          rw [dist_comm x₀ z, hdist_zx] at htri
          linarith [hρ_def]
        have hbound_sq :
            ENNReal.ofReal κ * eLpNorm v 2 (volume.restrict (closedBall x₀ ρ)) ^ 2 ≤ 1 := by
          calc
            ENNReal.ofReal κ * eLpNorm v 2 (volume.restrict (closedBall x₀ ρ)) ^ 2
                = ∫⁻ y in closedBall x₀ ρ, ENNReal.ofReal κ * ‖v y‖ₑ ^ 2 ∂volume := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    lintegral_enorm_sq_eq_eLpNorm_sq _ hv.aestronglyMeasurable.restrict]
            _ ≤ ∫⁻ y in closedBall x₀ ρ, stummelKernel n (dist z y) * ‖v y‖ₑ ^ 2 ∂volume := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
                  have hyd1 : dist y x₀ ≤ ρ := mem_closedBall.mp hy
                  have hyd_up : dist z y ≤ r₀ := by
                    rw [dist_comm]
                    exact mem_closedBall.mp (hsub_ball hy)
                  have hyd_low : ρ ≤ dist z y := by
                    have htri : dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
                    linarith [hdist_zx]
                  gcongr
                  exact kernel_lower_bound_of_Icc hρ_pos hr₀_le ⟨hyd_low, hyd_up⟩
            _ ≤ stummelBallIntegral n v z r₀ := by
                  rw [stummelBallIntegral_def]
                  exact lintegral_mono' (Measure.restrict_mono hsub_ball le_rfl) le_rfl
            _ ≤ stummelSup n v r₀ := le_stummelSup n v z r₀
            _ ≤ 1 := hsup_lt.le
        have hsq_le : eLpNorm v 2 (volume.restrict (closedBall x₀ ρ)) ^ 2 ≤
            (ENNReal.ofReal κ)⁻¹ := by
          rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hκ_ne_zero) (.inl ENNReal.ofReal_ne_top)]
            at hbound_sq
          simpa [ENNReal.div_eq_inv_mul] using hbound_sq
        calc
          eLpNorm v 2 (volume.restrict (closedBall x₀ ρ))
              = (eLpNorm v 2 (volume.restrict (closedBall x₀ ρ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
                  ENNReal.rpow_one]
          _ ≤ ((ENNReal.ofReal κ)⁻¹) ^ (1 / 2 : ℝ) := by
                refine ENNReal.rpow_le_rpow ?_ (by positivity)
                simpa using hsq_le
      exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.mpr hκ_ne_zero))
    exact (memUlocLp_iff_of_pos_radius (by norm_num : (1 : ℝ≥0∞) ≤ 2) hρ_pos hR).mp hmem_ρ

/-- **Low-Dimensional Stummel Characterization (`n ≤ 3`)**: for `n ≤ 3` and any positive radius
`R > 0`, `v` belongs to the Stummel class `S_n` if and only if `v ∈ L^2_uloc(ℝ^n)` at radius `R`. -/
theorem isStummelClass_iff_memUlocLp_of_le_three {n : ℕ} (hn : n ≤ 3) {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n) → E} :
    IsStummelClass n v ↔ MemUlocLp volume R 2 v :=
  ⟨fun h ↦ h.memUlocLp hR,
    fun h ↦ _root_.MeasureTheory.MemUlocLp.isStummelClass_of_le_three hn hR h⟩

/-- Global `L^2(ℝ^n)` embeds into `S_n` for `n ≤ 3`. -/
theorem MemLp.isStummelClass_of_le_three {n : ℕ} (hn : n ≤ 3)
    {v : EuclideanSpace ℝ (Fin n) → E} (hv : MemLp v 2 volume) :
    IsStummelClass n v :=
  _root_.MeasureTheory.MemUlocLp.isStummelClass_of_le_three hn one_pos
    (MemUlocLp.of_memLp (R := 1) hv)

/-- Global `L^∞(ℝ^n)` embeds into `S_n` for `n ≤ 3`. -/
theorem MemLp.isStummelClass_top_of_le_three {n : ℕ} (hn : n ≤ 3)
    {v : EuclideanSpace ℝ (Fin n) → E} (hv : MemLp v ⊤ volume) :
    IsStummelClass n v := by
  have htop : MemUlocLp volume 1 ⊤ v := MemUlocLp.of_memLp hv
  have hvol_fin : (volume : Measure (EuclideanSpace ℝ (Fin n))) (closedBall 0 1) ≠ ⊤ :=
    (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne
  have hvol_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (closedBall x 1) ≤
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x
    rw [Measure.addHaar_closedBall_center]
  have h2 : MemUlocLp volume 1 2 v :=
    htop.mono_exponent le_top hvol_fin hvol_eq
  exact _root_.MeasureTheory.MemUlocLp.isStummelClass_of_le_three hn one_pos h2

/-- Kato perturbation sum embedding `L^2(ℝ^n) + L^∞(ℝ^n) ⊆ S_n` for `n ≤ 3`. -/
theorem IsStummelClass.of_memLp_two_add_top {n : ℕ} (hn : n ≤ 3)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → E}
    (hv₁ : MemLp v₁ 2 volume) (hv₂ : MemLp v₂ ⊤ volume) :
    IsStummelClass n (v₁ + v₂) :=
  (hv₁.isStummelClass_of_le_three hn).add (hv₂.isStummelClass_top_of_le_three hn)

end UniformLocalEquivalence

/-! ### Non-degenerate positive and negative benchmark witnesses -/

section Witnesses

/-- Every constant function on `ℝ^n` (`n ≤ 3`) belongs to the Stummel class `S_n`. -/
theorem isStummelClass_const_of_le_three {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : n ≤ 3) (c : E) :
    IsStummelClass n (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  MemLp.isStummelClass_top_of_le_three hn (memLp_top_const c)

/-- On `ℝ^1`, the unbounded coordinate potential `x ↦ x 0` is continuous (hence locally $L^2$),
yet does NOT belong to the Stummel class `S_1`. -/
theorem not_isStummelClass_coord_one :
    ¬ IsStummelClass 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  intro hS
  have huloc : MemUlocLp volume 1 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    hS.memUlocLp one_pos
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))) (closedBall 0 1) :=
    Metric.measure_closedBall_pos volume 0 one_pos
  have hbound : ∀ k : ℕ,
      ENNReal.ofReal (k : ℝ) *
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ^ (1 / 2 : ℝ) ≤
          eUlocLpNorm volume 1 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    intro k
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1)
    have hlow : ∀ y ∈ closedBall xk 1, ‖(k : ℝ)‖ ≤ ‖y 0‖ := by
      intro y hy
      have hdist : ‖y - xk‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hy
      have hcoord : |y 0 - ((k : ℝ) + 1)| ≤ 1 := by
        have hpi := PiLp.norm_apply_le (y - xk) 0
        simpa [xk] using hpi.trans hdist
      have hyk : (k : ℝ) ≤ y 0 := by linarith [(abs_le.mp hcoord).1]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk0, abs_of_nonneg (hk0.trans hyk)]
      exact hyk
    have hconst_le : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (k : ℝ)) 2
        (volume.restrict (closedBall xk 1)) ≤
        eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2
          (volume.restrict (closedBall xk 1)) := by
      refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      exact hlow y hy
    have hconst_eq : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (k : ℝ)) 2
        (volume.restrict (closedBall xk 1)) =
        ENNReal.ofReal (k : ℝ) *
          (volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ^ (1 / 2 : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [eLpNorm_const' (k : ℝ) two_ne_zero ENNReal.ofNat_ne_top,
        Measure.restrict_apply_univ, Measure.addHaar_closedBall_center,
        ENNReal.toReal_ofNat, ← ofReal_norm (x := (k : ℝ)), Real.norm_eq_abs, abs_of_nonneg hk0]
    exact (hconst_eq ▸ hconst_le).trans (le_eUlocLpNorm xk)
  let c : ℝ≥0∞ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ^ (1 / 2 : ℝ)
  have hball_ne_top : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (closedBall 0 1) ≠ ⊤ :=
    (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).ne
  have hc_pos : 0 < c := ENNReal.rpow_pos hvol_pos hball_ne_top
  have hc_ne_top : c ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hball_ne_top).ne
  let M : ℝ≥0∞ := eUlocLpNorm volume 1 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
  have hdiv_ne_top : M / c ≠ ⊤ := ENNReal.div_ne_top huloc.eUlocLpNorm_ne_top hc_pos.ne'
  obtain ⟨k, hk⟩ := exists_nat_gt (M / c).toReal
  have hk_div : M / c < ENNReal.ofReal (k : ℝ) := by
    rw [← ENNReal.ofReal_toReal hdiv_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk
  have hk_mul : M < ENNReal.ofReal (k : ℝ) * c :=
    (ENNReal.div_lt_iff (.inl hc_pos.ne') (.inl hc_ne_top)).mp hk_div
  exact (not_le_of_gt hk_mul) (hbound k)

end Witnesses

end MeasureTheory
