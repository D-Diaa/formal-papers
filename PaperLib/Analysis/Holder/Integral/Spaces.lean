/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.FunctionalLimit.Modulus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Integral-Type Hölder Spaces `J_{α, β}[0, 1]`

Constructs the integral-type Hölder spaces `J_{α, β}[0, 1]` (`IntegralHolder.IntegralHolderSpace`)
on `C(unitInterval, ℝ)` for `0 < α ≤ 1` and `α ≤ β`, proving weighted `Lp` Minkowski subadditivity,
half-scale equicontinuity, continuous embedding into `C(unitInterval, ℝ)`, Banach completeness, and
coordinate/higher-Hölder membership criteria.

## Main declarations

* `IntegralHolder.IsIntegralHolderExponent`, `IntegralHolder.integralHolderFunctionalOn`,
  `IntegralHolder.integralHolderFunctional`, `IntegralHolder.MemIntegralHolder`,
  `IntegralHolder.integralHolderSemiNorm`, `IntegralHolder.integralHolderNorm`,
  `IntegralHolder.embeddingConst`: exponent class, functional, seminorm, norm, embedding constant.
* `IntegralHolder.intervalIntegrable_of_integralHolderFunctional_ne_top`,
  `IntegralHolder.integralHolderFunctional_toReal_eq_intervalIntegral`,
  `IntegralHolder.integralHolderFunctional_rpow_add_le`,
  `IntegralHolder.integralHolderSemiNorm_add_le`, `IntegralHolder.integralHolderNorm_add_le`:
  interval-integral bridge and Minkowski subadditivity.
* `IntegralHolder.modulusOfContinuity_half_le_integralHolderFunctional`,
  `IntegralHolder.one_lt_embeddingConst`,
  `IntegralHolder.norm_le_embeddingConst_mul_integralHolderNorm`,
  `IntegralHolder.integralHolderNorm_eq_zero_iff`, `IntegralHolder.IntegralHolderSpace`,
  `IntegralHolder.integralHolderFunctional_id`,
  `IntegralHolder.memIntegralHolder_of_modulus_le_rpow`,
  `IntegralHolder.memIntegralHolder_id`: embedding, Banach space, and membership witnesses.
-/

@[expose] public section

namespace IntegralHolder

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section IntegralHolderDefs

/-- Exponent class for `J_{α, β}[0, 1]`: `0 < α ≤ 1` and `α ≤ β`. -/
class IsIntegralHolderExponent (α β : ℝ) : Prop where
  /-- Positivity of the Hölder exponent `α`. -/
  alpha_pos : 0 < α
  /-- Upper bound `α ≤ 1`. -/
  alpha_le_one : α ≤ 1
  /-- Lower bound `α ≤ β` ensuring `β / α ≥ 1`. -/
  alpha_le_beta : α ≤ β

@[grind =] theorem isIntegralHolderExponent_iff {α β : ℝ} :
    IsIntegralHolderExponent α β ↔ 0 < α ∧ α ≤ 1 ∧ α ≤ β :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Constructor for `IsIntegralHolderExponent α β` from `0 < α`, `α ≤ 1`, and `α ≤ β`. -/
theorem isIntegralHolderExponent_of_bounds {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    IsIntegralHolderExponent α β := ⟨hα0, hα1, hαβ⟩

/-- Canonical non-degenerate `J_{1/2, 1}[0, 1]` exponent instance (`0 < 1/2 < 1`). -/
instance (priority := low) instIsIntegralHolderExponentHalfOne :
    IsIntegralHolderExponent (1 / 2) 1 := ⟨by norm_num, by norm_num, by norm_num⟩

/-- Canonical diagonal `J_{1/2, 1/2}[0, 1]` exponent instance (`α = β = 1/2`). -/
instance (priority := low) instIsIntegralHolderExponentHalfSelf :
    IsIntegralHolderExponent (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, le_rfl⟩

namespace IsIntegralHolderExponent
/-- Positivity `0 < β` for `IsIntegralHolderExponent α β`. -/
theorem beta_pos {α β : ℝ} [IsIntegralHolderExponent α β] : 0 < β :=
  (alpha_pos (α := α) (β := β)).trans_le (alpha_le_beta (α := α) (β := β))

/-- Exponent bound `1 ≤ β / α` for Minkowski subadditivity. -/
theorem one_le_beta_div_alpha {α β : ℝ} [IsIntegralHolderExponent α β] : 1 ≤ β / α :=
  (one_le_div (alpha_pos (α := α) (β := β))).mpr (alpha_le_beta (α := α) (β := β))

/-- Positivity `0 < α / β` for `IsIntegralHolderExponent α β`. -/
theorem zero_lt_alpha_div_beta {α β : ℝ} [IsIntegralHolderExponent α β] : 0 < α / β :=
  div_pos (alpha_pos (α := α) (β := β)) (beta_pos (α := α) (β := β))

/-- Upper bound `α / β ≤ 1` for `IsIntegralHolderExponent α β`. -/
theorem alpha_div_beta_le_one {α β : ℝ} [IsIntegralHolderExponent α β] : α / β ≤ 1 :=
  (div_le_one (beta_pos (α := α) (β := β))).mpr (alpha_le_beta (α := α) (β := β))
end IsIntegralHolderExponent

/-- Integral-type Hölder functional `j_{α, β}(x, [0, s])` on `C(Set.Icc a b, ℝ)`. -/
noncomputable def integralHolderFunctionalOn {a b : ℝ} (α β : ℝ) (x : C(Set.Icc a b, ℝ))
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))

/-- Definitional expansion of `IntegralHolder.integralHolderFunctionalOn`. -/
theorem integralHolderFunctionalOn_def {a b : ℝ} (α β : ℝ) (x : C(Set.Icc a b, ℝ)) (s : ℝ) :
    integralHolderFunctionalOn α β x s = ∫⁻ σ in Set.Ioc (0 : ℝ) s,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) := rfl

/-- Integral-type Hölder functional `j_{α, β}(x, [0, s])` on `C(unitInterval, ℝ)`. -/
noncomputable def integralHolderFunctional (α β : ℝ) (x : C(unitInterval, ℝ)) (s : ℝ) : ℝ≥0∞ :=
  integralHolderFunctionalOn α β x s

/-- Definitional expansion of `IntegralHolder.integralHolderFunctional`. -/
theorem integralHolderFunctional_def (α β : ℝ) (x : C(unitInterval, ℝ)) (s : ℝ) :
    integralHolderFunctional α β x s = integralHolderFunctionalOn α β x s := rfl

/-- Membership predicate for the integral-type Hölder space `J_{α, β}[0, 1]`. -/
def MemIntegralHolder (α β : ℝ) (x : C(unitInterval, ℝ)) : Prop :=
  integralHolderFunctional α β x 1 ≠ ⊤

/-- Definitional expansion of `IntegralHolder.MemIntegralHolder`. -/
theorem memIntegralHolder_def (α β : ℝ) (x : C(unitInterval, ℝ)) :
    MemIntegralHolder α β x = (integralHolderFunctional α β x 1 ≠ ⊤) := rfl

@[simp, grind =] theorem memIntegralHolder_iff (α β : ℝ) (x : C(unitInterval, ℝ)) :
    MemIntegralHolder α β x ↔ integralHolderFunctional α β x 1 ≠ ⊤ := Iff.rfl

/-- Integral-type Hölder seminorm `((j_{α, β}(x, [0, 1])).toReal) ^ (α / β)`. -/
noncomputable def integralHolderSemiNorm (α β : ℝ) (x : C(unitInterval, ℝ)) : ℝ :=
  ((integralHolderFunctional α β x 1).toReal) ^ (α / β)

/-- Definitional expansion of `IntegralHolder.integralHolderSemiNorm`. -/
theorem integralHolderSemiNorm_def (α β : ℝ) (x : C(unitInterval, ℝ)) :
    integralHolderSemiNorm α β x = ((integralHolderFunctional α β x 1).toReal) ^ (α / β) := rfl

/-- The integral-type Hölder seminorm is always nonnegative. -/
theorem integralHolderSemiNorm_nonneg (α β : ℝ) (x : C(unitInterval, ℝ)) :
    0 ≤ integralHolderSemiNorm α β x := Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Integral-type Hölder norm `|x 0| + integralHolderSemiNorm α β x` on `J_{α, β}[0, 1]`. -/
noncomputable def integralHolderNorm (α β : ℝ) (x : C(unitInterval, ℝ)) : ℝ :=
  |x 0| + integralHolderSemiNorm α β x

/-- Definitional expansion of `IntegralHolder.integralHolderNorm`. -/
theorem integralHolderNorm_def (α β : ℝ) (x : C(unitInterval, ℝ)) :
    integralHolderNorm α β x = |x 0| + integralHolderSemiNorm α β x := rfl

/-- The integral-type Hölder norm is always nonnegative. -/
theorem integralHolderNorm_nonneg (α β : ℝ) (x : C(unitInterval, ℝ)) :
    0 ≤ integralHolderNorm α β x := add_nonneg (abs_nonneg _) (integralHolderSemiNorm_nonneg α β x)

/-- Continuous embedding constant `2 * (β / (2 ^ β - 1)) ^ (α / β)` for `J_{α, β}[0, 1]`. -/
noncomputable def embeddingConst (α β : ℝ) : ℝ := 2 * (β / (2 ^ β - 1)) ^ (α / β)

/-- Definitional expansion of `IntegralHolder.embeddingConst`. -/
theorem embeddingConst_def (α β : ℝ) :
    embeddingConst α β = 2 * (β / (2 ^ β - 1)) ^ (α / β) := rfl

end IntegralHolderDefs

section IntegralHolderProps

private lemma modulusOfContinuity_neg {T : Type*} [PseudoMetricSpace T] (x : C(T, ℝ)) (σ : ℝ) :
    (-x).modulusOfContinuity σ = x.modulusOfContinuity σ := by
  simp only [ContinuousMap.modulusOfContinuity_def]; congr 1; ext r
  simp only [Set.mem_image, Prod.exists, ContinuousMap.neg_apply]
  constructor <;> rintro ⟨s, t, hst, rfl⟩ <;> refine ⟨s, t, hst, ?_⟩ <;>
    simp only [Real.dist_eq, neg_sub_neg, abs_sub_comm]

private lemma modulusOfContinuity_smul {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    (c : ℝ) (x : C(T, ℝ)) (σ : ℝ) :
    (c • x).modulusOfContinuity σ = |c| * x.modulusOfContinuity σ := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [ContinuousMap.modulusOfContinuity_of_nonpos hσ]
  · refine le_antisymm (((c • x).modulusOfContinuity_le_iff hσ.le
        (mul_nonneg (abs_nonneg c) (x.modulusOfContinuity_nonneg σ))).mpr fun s t hst ↦ ?_) ?_
    · rw [show dist ((c • x) s) ((c • x) t) = |c| * dist (x s) (x t) by
        simp only [Real.dist_eq, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_le_modulusOfContinuity hσ.le hst)
        (abs_nonneg c)
    · by_cases hT : Nonempty T
      · obtain ⟨s, t, hst, hEq⟩ := x.exists_dist_eq_modulusOfContinuity hσ.le
        rw [show |c| * x.modulusOfContinuity σ = dist ((c • x) s) ((c • x) t) by
          rw [← hEq]; simp only [Real.dist_eq, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub,
            abs_mul]]
        exact ContinuousMap.dist_le_modulusOfContinuity hσ.le hst
      · have : IsEmpty T := not_nonempty_iff.mp hT; simp

private lemma modulusOfContinuity_add_fun_le {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    (x y : C(T, ℝ)) (σ : ℝ) :
    (x + y).modulusOfContinuity σ ≤ x.modulusOfContinuity σ + y.modulusOfContinuity σ := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [ContinuousMap.modulusOfContinuity_of_nonpos hσ]
  · refine ((x + y).modulusOfContinuity_le_iff hσ.le
      (add_nonneg (x.modulusOfContinuity_nonneg σ) (y.modulusOfContinuity_nonneg σ))).mpr
      fun s t hst ↦ ?_
    have htri : dist ((x + y) s) ((x + y) t) ≤ dist (x s) (x t) + dist (y s) (y t) := by
      simpa only [Real.dist_eq, ContinuousMap.add_apply, add_sub_add_comm] using
        abs_add_le (x s - x t) (y s - y t)
    exact htri.trans (add_le_add (ContinuousMap.dist_le_modulusOfContinuity hσ.le hst)
      (ContinuousMap.dist_le_modulusOfContinuity hσ.le hst))

private lemma integrand_nonneg_ae {α β s : ℝ} (x : C(unitInterval, ℝ)) :
    0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) s)]
      fun σ : ℝ ↦ σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
    mul_nonneg (Real.rpow_nonneg hσ.1.le _) (Real.rpow_nonneg (x.modulusOfContinuity_nonneg σ) _)

private lemma integrand_measurable {α β : ℝ} (x : C(unitInterval, ℝ)) :
    Measurable (fun σ : ℝ ↦ σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) :=
  (measurable_id.pow_const _).mul (x.modulusOfContinuity_mono.measurable.pow_const _)

/-- Monotonicity of `integralHolderFunctional` in the upper endpoint `s`. -/
theorem integralHolderFunctional_mono (α β : ℝ) (x : C(unitInterval, ℝ)) {s t : ℝ} (hst : s ≤ t) :
    integralHolderFunctional α β x s ≤ integralHolderFunctional α β x t :=
  lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)

@[simp, grind =] theorem integralHolderFunctional_zero_right (α β : ℝ) (x : C(unitInterval, ℝ))
    {s : ℝ} (hs : s ≤ 0) : integralHolderFunctional α β x s = 0 := by
  rw [integralHolderFunctional_def, integralHolderFunctionalOn_def,
    Set.Ioc_eq_empty (not_lt_of_ge hs), MeasureTheory.setLIntegral_empty]

@[simp, grind =] theorem integralHolderFunctional_const (α β : ℝ) [IsIntegralHolderExponent α β]
    (c s : ℝ) : integralHolderFunctional α β (ContinuousMap.const unitInterval c) s = 0 := by
  have hβα : β / α ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α))).ne'
  simp [integralHolderFunctional_def, integralHolderFunctionalOn_def, Real.zero_rpow hβα]

@[simp, grind =] theorem integralHolderFunctional_zero (α β : ℝ) [IsIntegralHolderExponent α β]
    (s : ℝ) : integralHolderFunctional α β 0 s = 0 := integralHolderFunctional_const α β 0 s

/-- Finiteness `integralHolderFunctional α β x s ≠ ⊤` (`0 ≤ s`) implies interval integrability on
`0..s`. -/
theorem intervalIntegrable_of_integralHolderFunctional_ne_top (α β : ℝ) {x : C(unitInterval, ℝ)}
    {s : ℝ} (hs : 0 ≤ s) (hfin : integralHolderFunctional α β x s ≠ ⊤) :
    IntervalIntegrable
      (fun σ : ℝ ↦ σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  refine ⟨(integrand_measurable x).aestronglyMeasurable, ?_⟩
  have hcongr : (fun σ ↦ ‖σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)‖ₑ)
      =ᵐ[volume.restrict (Set.Ioc 0 s)] fun σ ↦
        ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) :=
    (integrand_nonneg_ae x).mono fun σ hσ ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hσ]
  rw [hasFiniteIntegral_def, lintegral_congr_ae hcongr]; exact hfin.lt_top

/-- Bridge between `(integralHolderFunctional α β x s).toReal` and the `intervalIntegral` on `0..s`
whenever `0 ≤ s` and `integralHolderFunctional α β x s ≠ ⊤`. -/
theorem integralHolderFunctional_toReal_eq_intervalIntegral (α β : ℝ) {x : C(unitInterval, ℝ)}
    {s : ℝ} (hs : 0 ≤ s) (hfin : integralHolderFunctional α β x s ≠ ⊤) :
    (integralHolderFunctional α β x s).toReal =
      ∫ σ in (0 : ℝ)..s, σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
    (intervalIntegrable_of_integralHolderFunctional_ne_top α β hs hfin)
  have heq := ofReal_integral_eq_lintegral_ofReal hint (integrand_nonneg_ae x)
  have hint_nn : 0 ≤ ∫ σ in Set.Ioc 0 s,
      σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α) :=
    setIntegral_nonneg measurableSet_Ioc fun σ hσ ↦
      mul_nonneg (Real.rpow_nonneg hσ.1.le _) (Real.rpow_nonneg (x.modulusOfContinuity_nonneg σ) _)
  rw [← integralHolderFunctionalOn_def, ← integralHolderFunctional_def] at heq
  rw [← heq, ENNReal.toReal_ofReal hint_nn, intervalIntegral.integral_of_le hs]

@[simp, grind =] theorem integralHolderFunctional_neg (α β : ℝ) (x : C(unitInterval, ℝ)) (s : ℝ) :
    integralHolderFunctional α β (-x) s = integralHolderFunctional α β x s := by
  simp [integralHolderFunctional_def, integralHolderFunctionalOn_def, modulusOfContinuity_neg]

/-- Negation preserves membership in `J_{α, β}[0, 1]`. -/
theorem memIntegralHolder_neg {α β : ℝ} {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) :
    MemIntegralHolder α β (-x) := by simpa [MemIntegralHolder] using hx

@[simp, grind =] theorem integralHolderSemiNorm_neg (α β : ℝ) (x : C(unitInterval, ℝ)) :
    integralHolderSemiNorm α β (-x) = integralHolderSemiNorm α β x := by
  simp [integralHolderSemiNorm_def]

@[simp, grind =] theorem integralHolderNorm_neg (α β : ℝ) (x : C(unitInterval, ℝ)) :
    integralHolderNorm α β (-x) = integralHolderNorm α β x := by simp [integralHolderNorm_def]

/-- Scalar homogeneity of `integralHolderFunctional`. -/
theorem integralHolderFunctional_smul (α β : ℝ) (c : ℝ) (x : C(unitInterval, ℝ)) (s : ℝ) :
    integralHolderFunctional α β (c • x) s =
      ENNReal.ofReal (|c| ^ (β / α)) * integralHolderFunctional α β x s := by
  simp only [integralHolderFunctional_def, integralHolderFunctionalOn_def]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioc fun σ _ ↦ ?_
  rw [modulusOfContinuity_smul, Real.mul_rpow (abs_nonneg c) (x.modulusOfContinuity_nonneg σ),
    ← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) _)]

/-- Scalar multiplication preserves membership in `J_{α, β}[0, 1]`. -/
theorem memIntegralHolder_smul {α β : ℝ} (c : ℝ) {x : C(unitInterval, ℝ)}
    (hx : MemIntegralHolder α β x) : MemIntegralHolder α β (c • x) := by
  rw [memIntegralHolder_iff, integralHolderFunctional_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx

/-- Absolute homogeneity of `integralHolderSemiNorm`. -/
theorem integralHolderSemiNorm_smul (α β : ℝ) [IsIntegralHolderExponent α β] (c : ℝ)
    (x : C(unitInterval, ℝ)) :
    integralHolderSemiNorm α β (c • x) = |c| * integralHolderSemiNorm α β x := by
  have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
  have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
  rw [integralHolderSemiNorm_def, integralHolderSemiNorm_def, integralHolderFunctional_smul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg c) _),
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (abs_nonneg c), show (β / α) * (α / β) = 1 by field_simp [hα, hβ],
    Real.rpow_one]

/-- Absolute homogeneity of `integralHolderNorm`. -/
theorem integralHolderNorm_smul (α β : ℝ) [IsIntegralHolderExponent α β] (c : ℝ)
    (x : C(unitInterval, ℝ)) :
    integralHolderNorm α β (c • x) = |c| * integralHolderNorm α β x := by
  rw [integralHolderNorm_def, integralHolderNorm_def, ContinuousMap.smul_apply, smul_eq_mul,
    abs_mul, integralHolderSemiNorm_smul, mul_add]

/-- Minkowski subadditivity for `integralHolderFunctional` raised to `α / β`. -/
theorem integralHolderFunctional_rpow_add_le (α β : ℝ) [IsIntegralHolderExponent α β]
    (x y : C(unitInterval, ℝ)) (s : ℝ) :
    (integralHolderFunctional α β (x + y) s) ^ (α / β) ≤
      (integralHolderFunctional α β x s) ^ (α / β) +
        (integralHolderFunctional α β y s) ^ (α / β) := by
  let μ₀ := volume.restrict (Set.Ioc (0 : ℝ) s)
  let w : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (σ ^ (-(β + 1)))
  let μ := μ₀.withDensity w
  let f : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (x.modulusOfContinuity σ)
  let g : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (y.modulusOfContinuity σ)
  have hw_m : Measurable w := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hf_m : Measurable f := ENNReal.measurable_ofReal.comp x.modulusOfContinuity_mono.measurable
  have hg_m : Measurable g := ENNReal.measurable_ofReal.comp y.modulusOfContinuity_mono.measurable
  have hβα_nn : 0 ≤ β / α :=
    (lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α))).le
  have hrepr : ∀ z : C(unitInterval, ℝ), integralHolderFunctional α β z s =
      ∫⁻ σ, (ENNReal.ofReal (z.modulusOfContinuity σ)) ^ (β / α) ∂μ := fun z ↦ by
    have hz_m : Measurable (fun σ ↦ (ENNReal.ofReal (z.modulusOfContinuity σ)) ^ (β / α)) :=
      (ENNReal.measurable_ofReal.comp z.modulusOfContinuity_mono.measurable).pow_const _
    rw [lintegral_withDensity_eq_lintegral_mul μ₀ hw_m hz_m,
      integralHolderFunctional_def, integralHolderFunctionalOn_def]
    refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    dsimp only [Pi.mul_apply, w]
    rw [ENNReal.ofReal_rpow_of_nonneg (z.modulusOfContinuity_nonneg σ) hβα_nn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.1.le _)]
  have hxy_le : integralHolderFunctional α β (x + y) s ≤ ∫⁻ σ, (f + g) σ ^ (β / α) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul μ₀ hw_m ((hf_m.add hg_m).pow_const _),
      integralHolderFunctional_def, integralHolderFunctionalOn_def]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)
    have hmod_le : ENNReal.ofReal ((x + y).modulusOfContinuity σ) ≤ (f + g) σ := by
      rw [Pi.add_apply, ← ENNReal.ofReal_add (x.modulusOfContinuity_nonneg σ)
        (y.modulusOfContinuity_nonneg σ)]
      exact ENNReal.ofReal_le_ofReal (modulusOfContinuity_add_fun_le x y σ)
    have hpow := ENNReal.rpow_le_rpow hmod_le hβα_nn
    rw [ENNReal.ofReal_rpow_of_nonneg ((x + y).modulusOfContinuity_nonneg σ) hβα_nn] at hpow
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hσ.1.le _)]; dsimp only [Pi.mul_apply, w]; gcongr
  have hmink := ENNReal.lintegral_Lp_add_le (μ := μ) hf_m.aemeasurable hg_m.aemeasurable
    (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α) (β := β))
  rw [one_div_div,
    show ∫⁻ σ, f σ ^ (β / α) ∂μ = integralHolderFunctional α β x s from (hrepr x).symm,
    show ∫⁻ σ, g σ ^ (β / α) ∂μ = integralHolderFunctional α β y s from (hrepr y).symm] at hmink
  exact (ENNReal.rpow_le_rpow hxy_le
    (IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)).le).trans hmink

/-- The zero function belongs to `J_{α, β}[0, 1]`. -/
theorem memIntegralHolder_zero (α β : ℝ) [IsIntegralHolderExponent α β] :
    MemIntegralHolder α β 0 := by simp

/-- Addition preserves membership in `J_{α, β}[0, 1]`. -/
theorem memIntegralHolder_add {α β : ℝ} [IsIntegralHolderExponent α β]
    {x y : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) (hy : MemIntegralHolder α β y) :
    MemIntegralHolder α β (x + y) := by
  have hαβ := IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)
  have hlt := (integralHolderFunctional_rpow_add_le α β x y 1).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hαβ.le hx,
      ENNReal.rpow_lt_top_of_nonneg hαβ.le hy⟩)
  rw [memIntegralHolder_iff]; intro htop
  rw [htop, ENNReal.top_rpow_of_pos hαβ] at hlt; exact lt_irrefl ⊤ hlt

/-- Subtraction preserves membership in `J_{α, β}[0, 1]`. -/
theorem memIntegralHolder_sub {α β : ℝ} [IsIntegralHolderExponent α β]
    {x y : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) (hy : MemIntegralHolder α β y) :
    MemIntegralHolder α β (x - y) := by
  rw [sub_eq_add_neg]; exact memIntegralHolder_add hx (memIntegralHolder_neg hy)

/-- Triangle inequality for `integralHolderSemiNorm` on `J_{α, β}[0, 1]`. -/
theorem integralHolderSemiNorm_add_le {α β : ℝ} [IsIntegralHolderExponent α β]
    {x y : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) (hy : MemIntegralHolder α β y) :
    integralHolderSemiNorm α β (x + y) ≤
      integralHolderSemiNorm α β x + integralHolderSemiNorm α β y := by
  have hαβ := (IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)).le
  have hne_x := (ENNReal.rpow_lt_top_of_nonneg hαβ hx).ne
  have hne_y := (ENNReal.rpow_lt_top_of_nonneg hαβ hy).ne
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_x, hne_y⟩)
    (integralHolderFunctional_rpow_add_le α β x y 1)
  rw [integralHolderSemiNorm_def, integralHolderSemiNorm_def, integralHolderSemiNorm_def]
  rwa [ENNReal.toReal_add hne_x hne_y, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at htoReal

/-- Triangle inequality for `integralHolderNorm` on `J_{α, β}[0, 1]`. -/
theorem integralHolderNorm_add_le {α β : ℝ} [IsIntegralHolderExponent α β]
    {x y : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) (hy : MemIntegralHolder α β y) :
    integralHolderNorm α β (x + y) ≤ integralHolderNorm α β x + integralHolderNorm α β y := by
  calc integralHolderNorm α β (x + y)
      ≤ (|x 0| + |y 0|) + (integralHolderSemiNorm α β x + integralHolderSemiNorm α β y) :=
        add_le_add (abs_add_le (x 0) (y 0)) (integralHolderSemiNorm_add_le hx hy)
    _ = integralHolderNorm α β x + integralHolderNorm α β y := by
        simp only [integralHolderNorm_def]; ring
end IntegralHolderProps

section Embedding
/-- Equicontinuity modulus estimate for `0 < α ≤ β` and `0 < δ` when
`integralHolderFunctional α β x δ ≠ ⊤`. -/
theorem modulusOfContinuity_half_le_integralHolderFunctional {α β δ : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (hδ : 0 < δ) {x : C(unitInterval, ℝ)}
    (hfin : integralHolderFunctional α β x δ ≠ ⊤) :
    x.modulusOfContinuity (δ / 2) ≤ δ ^ α * (β / (2 ^ β - 1)) ^ (α / β) *
      ((integralHolderFunctional α β x δ).toReal) ^ (α / β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hsub_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr (by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ)
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hzero : (0 : ℝ) ∉ Set.uIcc (δ / 2) δ := by
    rw [Set.uIcc_of_le (half_le_self hδ.le)]; exact fun hmem ↦ not_le.mpr hhalf_pos hmem.1
  have hker_eval : ∫ σ in (δ / 2)..δ, σ ^ (-(β + 1)) = δ ^ (-β) * ((2 : ℝ) ^ β - 1) / β := by
    rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show -(β + 1) + 1 = -β by ring,
      show (δ / 2) ^ (-β) = δ ^ (-β) * (2 : ℝ) ^ β by
        rw [Real.rpow_neg hhalf_pos.le, Real.div_rpow hδ.le zero_le_two, inv_div,
          div_eq_mul_inv, ← Real.rpow_neg hδ.le, mul_comm]]
    field_simp [hβ.ne']; ring
  have hlint_ker : (∫⁻ σ in Set.Ioc (δ / 2) δ, ENNReal.ofReal (σ ^ (-(β + 1)))) =
      ENNReal.ofReal (δ ^ (-β) * ((2 : ℝ) ^ β - 1) / β) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_le_self hδ.le)).mp
        (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
        Real.rpow_nonneg (hhalf_pos.le.trans hσ.1.le) _),
      ← intervalIntegral.integral_of_le (half_le_self hδ.le), hker_eval]
  let c : ℝ := (x.modulusOfContinuity (δ / 2)) ^ (β / α)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (x.modulusOfContinuity_nonneg _) _
  have hle_lint : ENNReal.ofReal (c * (δ ^ (-β) * ((2 : ℝ) ^ β - 1) / β)) ≤
      integralHolderFunctional α β x δ := by
    rw [ENNReal.ofReal_mul hc_nn, ← hlint_ker, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)).trans
      (lintegral_mono_set (Set.Ioc_subset_Ioc_left hhalf_pos.le))
    rw [← ENNReal.ofReal_mul hc_nn]; exact ENNReal.ofReal_le_ofReal (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (x.modulusOfContinuity_nonneg _) (x.modulusOfContinuity_mono hσ.1.le)
        (div_pos hβ hα).le) (Real.rpow_nonneg (hhalf_pos.le.trans hσ.1.le) _))
  have hc_le : c ≤ δ ^ β * (β / ((2 : ℝ) ^ β - 1)) * (integralHolderFunctional α β x δ).toReal := by
    have hden_pos : 0 < δ ^ (-β) * ((2 : ℝ) ^ β - 1) / β :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hδ _) hsub_pos) hβ
    refine ((le_div_iff₀ hden_pos).mpr
      ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_lint)).trans_eq ?_
    rw [Real.rpow_neg hδ.le]; field_simp [hβ.ne', hsub_pos.ne', (Real.rpow_pos_of_pos hδ _).ne']
  have hrpow := Real.rpow_le_rpow hc_nn hc_le (div_pos hα hβ).le
  have hL : c ^ (α / β) = x.modulusOfContinuity (δ / 2) := by
    dsimp [c]; rw [← Real.rpow_mul (x.modulusOfContinuity_nonneg _),
      show (β / α) * (α / β) = 1 by field_simp [hα.ne', hβ.ne'], Real.rpow_one]
  rw [hL, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hδ.le _) (div_nonneg hβ.le hsub_pos.le))
      ENNReal.toReal_nonneg,
    Real.mul_rpow (Real.rpow_nonneg hδ.le _) (div_nonneg hβ.le hsub_pos.le),
    ← Real.rpow_mul hδ.le, mul_div_cancel₀ _ hβ.ne'] at hrpow
  exact hrpow

/-- The embedding constant satisfies `1 < embeddingConst α β` for `0 < α ≤ 1` and `0 < β`. -/
theorem one_lt_embeddingConst {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) :
    1 < embeddingConst α β := by
  rw [embeddingConst_def]
  have hsub_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr (by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ0)
  rcases le_or_gt β 1 with hβ1 | hβ1
  · have hbern : (2 : ℝ) ^ β ≤ 1 + β := by
      simpa only [one_add_one_eq_two, mul_one] using
        rpow_one_add_le_one_add_mul_self (s := (1 : ℝ)) (by norm_num) hβ0.le hβ1
    have hge1 : 1 ≤ β / ((2 : ℝ) ^ β - 1) := (one_le_div hsub_pos).mpr (by linarith)
    linarith [Real.one_le_rpow hge1 (div_pos hα0 hβ0).le]
  · have hlt_inv : (2 : ℝ) ^ (-β) < β / ((2 : ℝ) ^ β - 1) := by
      rw [Real.rpow_neg zero_le_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hsub_pos]
      linarith [le_mul_of_one_le_left (Real.rpow_nonneg zero_le_two β) hβ1.le]
    have hrpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg zero_le_two _) hlt_inv (div_pos hα0 hβ0)
    rw [← Real.rpow_mul zero_le_two, neg_mul, mul_div_cancel₀ _ hβ0.ne'] at hrpow_lt
    have hhalf_le : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-α) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hα1)
    linarith [hhalf_le.trans_lt hrpow_lt]

/-- Continuous embedding bound `‖x‖ ≤ embeddingConst α β * integralHolderNorm α β x`. -/
theorem norm_le_embeddingConst_mul_integralHolderNorm {α β : ℝ} [IsIntegralHolderExponent α β]
    {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) :
    ‖x‖ ≤ embeddingConst α β * integralHolderNorm α β x := by
  have hα := IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hβ := IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  have hC1 : 1 < embeddingConst α β :=
    one_lt_embeddingConst hα (IsIntegralHolderExponent.alpha_le_one (α := α) (β := β)) hβ
  have hmod_half : x.modulusOfContinuity (1 / 2) ≤
      (β / (2 ^ β - 1)) ^ (α / β) * integralHolderSemiNorm α β x := by
    simpa only [Real.one_rpow, one_mul, integralHolderSemiNorm_def] using
      modulusOfContinuity_half_le_integralHolderFunctional hα
        (IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)) zero_lt_one hx
  refine (x.norm_le (mul_nonneg (zero_le_one.trans hC1.le)
    (integralHolderNorm_nonneg α β x))).mpr fun t ↦ ?_
  have hdist : dist t 0 ≤ 1 := by
    simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.2.1] using t.2.2
  have hinc : |x t - x 0| ≤ 2 * x.modulusOfContinuity (1 / 2) := by
    calc |x t - x 0| = dist (x t) (x 0) := (Real.dist_eq _ _).symm
      _ ≤ x.modulusOfContinuity (1 / 2 + 1 / 2) := by
          rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
          exact ContinuousMap.dist_le_modulusOfContinuity zero_le_one hdist
      _ ≤ x.modulusOfContinuity (1 / 2) + x.modulusOfContinuity (1 / 2) :=
          ContinuousMap.modulusOfContinuity_add_le zero_le_one x (by norm_num) (by norm_num)
      _ = 2 * x.modulusOfContinuity (1 / 2) := by ring
  have htri : |x t| ≤ |x 0| + |x t - x 0| := by
    simpa only [add_sub_cancel] using abs_add_le (x 0) (x t - x 0)
  calc ‖x t‖ = |x t| := Real.norm_eq_abs _
    _ ≤ embeddingConst α β * |x 0| + 2 * ((β / (2 ^ β - 1)) ^ (α / β) *
        integralHolderSemiNorm α β x) := htri.trans (add_le_add
          (le_mul_of_one_le_left (abs_nonneg _) hC1.le)
          (hinc.trans (mul_le_mul_of_nonneg_left hmod_half zero_le_two)))
    _ = embeddingConst α β * integralHolderNorm α β x := by
        rw [integralHolderNorm_def, embeddingConst_def]; ring

/-- Definiteness of `integralHolderNorm` on `J_{α, β}[0, 1]`. -/
theorem integralHolderNorm_eq_zero_iff {α β : ℝ} [IsIntegralHolderExponent α β]
    {x : C(unitInterval, ℝ)} (hx : MemIntegralHolder α β x) :
    integralHolderNorm α β x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp (le_antisymm
    ((norm_le_embeddingConst_mul_integralHolderNorm hx).trans_eq (by rw [h, mul_zero]))
    (norm_nonneg x)), fun h ↦ ?_⟩
  subst h; have h0 : (0 : C(unitInterval, ℝ)) = ContinuousMap.const unitInterval 0 := rfl
  simp only [integralHolderNorm_def, integralHolderSemiNorm_def]
  rw [h0, integralHolderFunctional_const]
  simp [Real.zero_rpow (IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)).ne']

end Embedding

/-- The Banach space `J_{α, β}[0, 1]` of continuous functions on `unitInterval` with finite
integral-type Hölder functional `integralHolderFunctional α β x 1 ≠ ⊤`. -/
structure IntegralHolderSpace (α β : ℝ) where
  /-- The underlying continuous function on `unitInterval`. -/
  toContinuousMap : C(unitInterval, ℝ)
  /-- Finiteness of the integral-type Hölder functional on `[0, 1]`. -/
  mem : MemIntegralHolder α β toContinuousMap

private lemma abs_apply_zero_sub_le_of_tendsto {u : ℕ → C(unitInterval, ℝ)}
    {F : C(unitInterval, ℝ)} (hF : Tendsto u atTop (𝓝 F)) (N : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, |(u n - u N) 0| ≤ C) : |(F - u N) 0| ≤ C := by
  have hev : Tendsto (fun n ↦ u n 0) atTop (𝓝 (F 0)) :=
    ((continuous_eval_const (0 : unitInterval)).tendsto F).comp hF
  have hsub : Tendsto (fun n ↦ (u n - u N) 0) atTop (𝓝 ((F - u N) 0)) := by
    simpa only [ContinuousMap.sub_apply] using hev.sub tendsto_const_nhds
  exact le_of_tendsto hsub.abs ((eventually_ge_atTop N).mono hbound)

namespace IntegralHolderSpace

section Coercion
variable {α β : ℝ}
/-- Function coercion viewing `x : IntegralHolderSpace α β` as a function `unitInterval → ℝ`. -/
instance instFunLike : FunLike (IntegralHolderSpace α β) unitInterval ℝ where
  coe x := x.toContinuousMap
  coe_injective x y h := by cases x; cases y; congr; exact DFunLike.coe_injective h

@[simp] theorem toContinuousMap_apply (x : IntegralHolderSpace α β) (t : unitInterval) :
    x.toContinuousMap t = x t := rfl

@[simp] theorem coe_mk (f : C(unitInterval, ℝ)) (hf : MemIntegralHolder α β f) :
    ⇑(⟨f, hf⟩ : IntegralHolderSpace α β) = f := rfl

/-- Pointwise extensionality on `IntegralHolderSpace α β`. -/
@[ext] theorem ext {x y : IntegralHolderSpace α β} (h : ∀ t, x t = y t) : x = y :=
  DFunLike.ext x y h

/-- Injectivity of `IntegralHolderSpace.toContinuousMap`. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : IntegralHolderSpace α β → C(unitInterval, ℝ)) :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t

/-- Pointwise negation on `IntegralHolderSpace α β`. -/
instance instNeg : Neg (IntegralHolderSpace α β) :=
  ⟨fun x ↦ ⟨-x.toContinuousMap, memIntegralHolder_neg x.mem⟩⟩

/-- Real scalar multiplication on `IntegralHolderSpace α β`. -/
instance instSMul : SMul ℝ (IntegralHolderSpace α β) :=
  ⟨fun c x ↦ ⟨c • x.toContinuousMap, memIntegralHolder_smul c x.mem⟩⟩

/-- Natural-number scalar multiplication on `IntegralHolderSpace α β`. -/
instance instSMulNat : SMul ℕ (IntegralHolderSpace α β) := ⟨fun n x ↦ ⟨n • x.toContinuousMap, by
  rw [← Nat.cast_smul_eq_nsmul ℝ]; exact memIntegralHolder_smul (n : ℝ) x.mem⟩⟩

/-- Integer scalar multiplication on `IntegralHolderSpace α β`. -/
instance instSMulInt : SMul ℤ (IntegralHolderSpace α β) := ⟨fun n x ↦ ⟨n • x.toContinuousMap, by
  rw [← Int.cast_smul_eq_zsmul ℝ]; exact memIntegralHolder_smul (n : ℝ) x.mem⟩⟩

@[simp] theorem toContinuousMap_neg (x : IntegralHolderSpace α β) :
    (-x).toContinuousMap = -x.toContinuousMap := rfl

@[simp] theorem toContinuousMap_smul (c : ℝ) (x : IntegralHolderSpace α β) :
    (c • x).toContinuousMap = c • x.toContinuousMap := rfl

@[simp] theorem neg_apply (x : IntegralHolderSpace α β) (t : unitInterval) : (-x) t = -x t := rfl

@[simp] theorem smul_apply (c : ℝ) (x : IntegralHolderSpace α β) (t : unitInterval) :
    (c • x) t = c * x t := rfl

/-- The norm on `IntegralHolderSpace α β`, defined by `integralHolderNorm α β`. -/
noncomputable instance instNorm : Norm (IntegralHolderSpace α β) where
  norm x := integralHolderNorm α β x.toContinuousMap

/-- Expansion of the norm on `IntegralHolderSpace α β`. -/
theorem norm_def (x : IntegralHolderSpace α β) :
    ‖x‖ = |x 0| + integralHolderSemiNorm α β x.toContinuousMap := rfl
end Coercion

section Banach
variable {α β : ℝ} [IsIntegralHolderExponent α β]
/-- Zero element of `IntegralHolderSpace α β`. -/
instance instZero : Zero (IntegralHolderSpace α β) := ⟨⟨0, memIntegralHolder_zero α β⟩⟩

/-- Pointwise addition on `IntegralHolderSpace α β`. -/
instance instAdd : Add (IntegralHolderSpace α β) :=
  ⟨fun x y ↦ ⟨x.toContinuousMap + y.toContinuousMap, memIntegralHolder_add x.mem y.mem⟩⟩

/-- Pointwise subtraction on `IntegralHolderSpace α β`. -/
instance instSub : Sub (IntegralHolderSpace α β) :=
  ⟨fun x y ↦ ⟨x.toContinuousMap - y.toContinuousMap, memIntegralHolder_sub x.mem y.mem⟩⟩

@[simp] theorem toContinuousMap_zero : (0 : IntegralHolderSpace α β).toContinuousMap = 0 := rfl

@[simp] theorem toContinuousMap_add (x y : IntegralHolderSpace α β) :
    (x + y).toContinuousMap = x.toContinuousMap + y.toContinuousMap := rfl

@[simp] theorem toContinuousMap_sub (x y : IntegralHolderSpace α β) :
    (x - y).toContinuousMap = x.toContinuousMap - y.toContinuousMap := rfl

@[simp] theorem zero_apply (t : unitInterval) : (0 : IntegralHolderSpace α β) t = 0 := rfl

@[simp] theorem add_apply (x y : IntegralHolderSpace α β) (t : unitInterval) :
    (x + y) t = x t + y t := rfl

@[simp] theorem sub_apply (x y : IntegralHolderSpace α β) (t : unitInterval) :
    (x - y) t = x t - y t := rfl

/-- Additive commutative group structure on `IntegralHolderSpace α β`. -/
instance instAddCommGroup : AddCommGroup (IntegralHolderSpace α β) :=
  Function.Injective.addCommGroup toContinuousMap toContinuousMap_injective
    toContinuousMap_zero toContinuousMap_add toContinuousMap_neg toContinuousMap_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `IntegralHolderSpace α β`. -/
instance instModule : Module ℝ (IntegralHolderSpace α β) :=
  Function.Injective.module ℝ
    ({ toFun := toContinuousMap, map_zero' := toContinuousMap_zero,
       map_add' := toContinuousMap_add } : IntegralHolderSpace α β →+ C(unitInterval, ℝ))
    toContinuousMap_injective toContinuousMap_smul

/-- Normed additive commutative group structure on `IntegralHolderSpace α β`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (IntegralHolderSpace α β) :=
  let core : NormedSpace.Core ℝ (IntegralHolderSpace α β) :=
    { norm_nonneg := fun x ↦ integralHolderNorm_nonneg α β x.toContinuousMap
      norm_smul := fun c x ↦ integralHolderNorm_smul α β c x.toContinuousMap
      norm_triangle := fun x y ↦ integralHolderNorm_add_le x.mem y.mem
      norm_eq_zero_iff := fun x ↦ by
        change integralHolderNorm α β x.toContinuousMap = 0 ↔ x = 0
        rw [integralHolderNorm_eq_zero_iff x.mem]
        exact ⟨fun h ↦ toContinuousMap_injective h, fun h ↦ by rw [h, toContinuousMap_zero]⟩ }
  NormedAddCommGroup.ofCore core

/-- Real normed vector space structure on `IntegralHolderSpace α β`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (IntegralHolderSpace α β) where
  toModule := inferInstance
  norm_smul_le c x := (integralHolderNorm_smul α β c x.toContinuousMap).le

/-- The uniform norm on `C(unitInterval, ℝ)` is bounded by `embeddingConst α β * ‖x‖`. -/
theorem norm_toContinuousMap_le (x : IntegralHolderSpace α β) :
    ‖x.toContinuousMap‖ ≤ embeddingConst α β * ‖x‖ :=
  norm_le_embeddingConst_mul_integralHolderNorm x.mem

private noncomputable def toContinuousMapCLM :
    IntegralHolderSpace α β →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMap, map_add' := toContinuousMap_add, map_smul' := toContinuousMap_smul }
    (embeddingConst α β) norm_toContinuousMap_le

/-- Continuity of the canonical embedding `IntegralHolderSpace α β → C(unitInterval, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : IntegralHolderSpace α β → C(unitInterval, ℝ)) :=
  (toContinuousMapCLM (α := α) (β := β)).continuous

private lemma integralHolderFunctional_sub_limit_le {u : ℕ → IntegralHolderSpace α β}
    {F : C(unitInterval, ℝ)} (hF : Tendsto (fun n ↦ (u n).toContinuousMap) atTop (𝓝 F))
    (N : ℕ) {C : ℝ} (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    integralHolderFunctional α β (F - (u N).toContinuousMap) 1 ≤ ENNReal.ofReal (C ^ (β / α)) := by
  let v : ℕ → C(unitInterval, ℝ) := fun n ↦ (u n - u N).toContinuousMap
  let w : C(unitInterval, ℝ) := F - (u N).toContinuousMap
  have hv : Tendsto v atTop (𝓝 w) := by
    simpa only [v, w, toContinuousMap_sub] using hF.sub tendsto_const_nhds
  let g : ℕ → ℝ → ℝ≥0∞ := fun n σ ↦
    ENNReal.ofReal (σ ^ (-(β + 1)) * ((v n).modulusOfContinuity σ) ^ (β / α))
  have hβα_nn : 0 ≤ β / α :=
    (lt_of_lt_of_le zero_lt_one (IsIntegralHolderExponent.one_le_beta_div_alpha (α := α))).le
  have hlim_pt : ∀ σ : ℝ,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (w.modulusOfContinuity σ) ^ (β / α)) =
        Filter.liminf (fun n ↦ g n σ) atTop := fun σ ↦ by
    have hmod :=
      ((ContinuousMap.lipschitzWith_two_modulusOfContinuity σ).continuous.tendsto w).comp hv
    have hrpow := ((Real.continuousAt_rpow_const _ _ (Or.inr hβα_nn)).tendsto).comp hmod
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_const_nhds.mul hrpow)).liminf_eq.symm
  have hfatou : integralHolderFunctional α β w 1 ≤
      Filter.liminf (fun n ↦ integralHolderFunctional α β (v n) 1) atTop := by
    rw [integralHolderFunctional_def, integralHolderFunctionalOn_def]; simp_rw [hlim_pt]
    exact MeasureTheory.lintegral_liminf_le fun n ↦
      ENNReal.measurable_ofReal.comp (integrand_measurable (v n))
  have hbound_func : ∀ n ≥ N, integralHolderFunctional α β (v n) 1 ≤
      ENNReal.ofReal (C ^ (β / α)) := fun n hn ↦ by
    have hsemi : ((integralHolderFunctional α β (v n) 1).toReal) ^ (α / β) ≤ C :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound n hn)
    have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
    have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hsemi hβα_nn
    rw [← Real.rpow_mul ENNReal.toReal_nonneg,
      show (α / β) * (β / α) = 1 by field_simp [hα, hβ], Real.rpow_one] at hr
    rw [← ENNReal.ofReal_toReal (u n - u N).mem]; exact ENNReal.ofReal_le_ofReal hr
  exact hfatou.trans
    (Filter.liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono hbound_func).frequently)

/-- Completeness of `IntegralHolderSpace α β` for `IsIntegralHolderExponent α β`. -/
noncomputable instance instCompleteSpace : CompleteSpace (IntegralHolderSpace α β) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete
      ((toContinuousMapCLM (α := α) (β := β)).uniformContinuous.comp_cauchySeq hu)
    have hF' : Tendsto (fun n ↦ (u n).toContinuousMap) atTop (𝓝 F) := hF
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hsub₁ : MemIntegralHolder α β (F - (u N₁).toContinuousMap) := by
      rw [memIntegralHolder_iff, ← lt_top_iff_ne_top]
      exact (integralHolderFunctional_sub_limit_le hF' N₁ fun n hn ↦ by
        simpa only [dist_eq_norm] using (hN₁ n hn N₁ le_rfl).le).trans_lt ENNReal.ofReal_lt_top
    refine ⟨⟨F, by simpa only [sub_add_cancel] using memIntegralHolder_add hsub₁ (u N₁).mem⟩,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : ∀ m ≥ n, ‖u m - u n‖ ≤ ε / 3 := fun m hm ↦ by
      simpa only [dist_eq_norm] using (hN m (hn.trans hm) n hn).le
    have hsemi : integralHolderSemiNorm α β (F - (u n).toContinuousMap) ≤ ε / 3 := by
      have htoReal : (integralHolderFunctional α β (F - (u n).toContinuousMap) 1).toReal ≤
          (ε / 3) ^ (β / α) :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (integralHolderFunctional_sub_limit_le hF' n hbound)).trans_eq
          (ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _))
      have hα := (IsIntegralHolderExponent.alpha_pos (α := α) (β := β)).ne'
      have hβ := (IsIntegralHolderExponent.beta_pos (α := α) (β := β)).ne'
      have hr := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal
        (IsIntegralHolderExponent.zero_lt_alpha_div_beta (α := α) (β := β)).le
      rwa [← Real.rpow_mul (by positivity),
        show (β / α) * (α / β) = 1 by field_simp [hα, hβ], Real.rpow_one] at hr
    have hzero : |(F - (u n).toContinuousMap) 0| ≤ ε / 3 :=
      abs_apply_zero_sub_le_of_tendsto hF' n fun m hm ↦ by
        have h0 : |((u m).toContinuousMap - (u n).toContinuousMap) 0| ≤ ‖u m - u n‖ := by
          rw [← toContinuousMap_sub, norm_def, toContinuousMap_apply]
          exact le_add_of_nonneg_right (integralHolderSemiNorm_nonneg α β _)
        exact h0.trans (hbound m hm)
    rw [dist_comm, dist_eq_norm]
    change integralHolderNorm α β (F - (u n).toContinuousMap) < ε
    rw [integralHolderNorm_def]; linarith

end Banach
end IntegralHolderSpace

section Witnesses
/-- Exact evaluation of `integralHolderFunctional α β ⟨Subtype.val, continuous_subtype_val⟩ s`
on `unitInterval` for `0 < α < 1`, `α ≤ β`, and `0 ≤ s ≤ 1`. -/
theorem integralHolderFunctional_id {α β s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α ≤ β)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    integralHolderFunctional α β ⟨Subtype.val, continuous_subtype_val⟩ s =
      ENNReal.ofReal (s ^ (β * (1 / α - 1)) / (β * (1 / α - 1))) := by
  have hβ : 0 < β := hα0.trans_le hαβ
  have hexp_pos : 0 < β * (1 / α - 1) := mul_pos hβ (sub_pos.mpr ((one_lt_div hα0).mpr hα1))
  let r : ℝ := β * (1 / α - 1) - 1
  have hr_gt : -1 < r := by dsimp [r]; linarith
  have hcongr : ∫⁻ σ in Set.Ioc 0 s, ENNReal.ofReal (σ ^ (-(β + 1)) *
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(unitInterval, ℝ)).modulusOfContinuity σ) ^ (β / α)) =
      ∫⁻ σ in Set.Ioc 0 s, ENNReal.ofReal (σ ^ r) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    have hmod_id : (⟨Subtype.val, continuous_subtype_val⟩ :
        C(unitInterval, ℝ)).modulusOfContinuity σ =
        (ContinuousMap.id unitInterval).modulusOfContinuity σ := by
      simp only [ContinuousMap.modulusOfContinuity_def, ContinuousMap.coe_mk,
        ContinuousMap.id_apply, Subtype.dist_eq]
    rw [hmod_id, ContinuousMap.modulusOfContinuity_id_unitInterval hσ.1.le (hσ.2.trans hs1),
      ← Real.rpow_add hσ.1]
    congr 2; dsimp [r]; field_simp [hα0.ne']; ring
  rw [integralHolderFunctional_def, integralHolderFunctionalOn_def, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mp
      (intervalIntegral.intervalIntegrable_rpow' hr_gt))
      ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ Real.rpow_nonneg hσ.1.le _),
    ← intervalIntegral.integral_of_le hs0, integral_rpow (Or.inl hr_gt),
    show r + 1 = β * (1 / α - 1) by dsimp [r]; ring, Real.zero_rpow hexp_pos.ne', sub_zero]

/-- Hölder-modulus membership criterion: if `0 < α < γ`, `α ≤ β`, and
`∀ σ ∈ Set.Ioc 0 1, x.modulusOfContinuity σ ≤ L * σ ^ γ`, then `MemIntegralHolder α β x`. -/
theorem memIntegralHolder_of_modulus_le_rpow {α β γ L : ℝ} (hα0 : 0 < α) (hαγ : α < γ)
    (hαβ : α ≤ β) {x : C(unitInterval, ℝ)}
    (hx : ∀ σ ∈ Set.Ioc (0 : ℝ) 1, x.modulusOfContinuity σ ≤ L * σ ^ γ) :
    MemIntegralHolder α β x := by
  have hβ : 0 < β := hα0.trans_le hαβ
  have hβα : 0 < β / α := div_pos hβ hα0
  let L' : ℝ := max L 0
  have hL'_nn : 0 ≤ L' := le_max_right _ _
  let r : ℝ := β * (γ / α - 1) - 1
  have hr_gt : -1 < r := by
    dsimp [r]; linarith [mul_pos hβ (sub_pos.mpr ((one_lt_div hα0).mpr hαγ))]
  have hdom : integralHolderFunctional α β x 1 ≤
      ∫⁻ σ in Set.Ioc 0 1, ENNReal.ofReal (L' ^ (β / α) * σ ^ r) := by
    rw [integralHolderFunctional_def, integralHolderFunctionalOn_def]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
      ENNReal.ofReal_le_ofReal ?_)
    have hpow_le : (x.modulusOfContinuity σ) ^ (β / α) ≤ L' ^ (β / α) * σ ^ (γ * (β / α)) :=
      (Real.rpow_le_rpow (x.modulusOfContinuity_nonneg σ) ((hx σ hσ).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (Real.rpow_nonneg hσ.1.le _)))
        hβα.le).trans_eq (by rw [Real.mul_rpow hL'_nn (Real.rpow_nonneg hσ.1.le _),
          ← Real.rpow_mul hσ.1.le])
    refine (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hσ.1.le (-(β + 1)))).trans_eq ?_
    rw [← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc, ← Real.rpow_add hσ.1]
    congr 2; dsimp [r]; field_simp [hα0.ne']; ring
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mp ((intervalIntegral.intervalIntegrable_rpow' hr_gt).const_mul _))
    ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
      mul_nonneg (Real.rpow_nonneg hL'_nn _) (Real.rpow_nonneg hσ.1.le _))] at hdom
  exact (hdom.trans_lt ENNReal.ofReal_lt_top).ne

/-- For `0 < α < 1` and `α ≤ β`, the coordinate map `t ↦ (t : ℝ)` belongs to `J_{α, β}[0, 1]`. -/
theorem memIntegralHolder_id {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α ≤ β) :
    MemIntegralHolder α β ⟨Subtype.val, continuous_subtype_val⟩ := by
  rw [memIntegralHolder_iff, integralHolderFunctional_id hα0 hα1 hαβ zero_le_one le_rfl]
  exact ENNReal.ofReal_ne_top
end Witnesses
end IntegralHolder
