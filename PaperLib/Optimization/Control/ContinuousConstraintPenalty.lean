module

public import PaperLib.Geometry.Convex.RadialPerturbation
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.Minimax.EnvelopeSmoothness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Constraint Penalty Hinges and Quartic Accumulation Bounds

Foundational continuous-time constraint satisfaction (CTCS) exterior-penalty theory over real
intervals, replacing discrete nodal feasibility checks with accumulated violation bounds:

1. **Regularity separation of penalty hinges**: the quadratic hinge `Optimization.posPartSq`
   (`t ↦ max t 0 ^ 2`, imported from `PaperLib.Optimization.Minimax.EnvelopeSmoothness`) is
   continuously differentiable on `ℝ` with derivative `2 * max t 0`, yet fails to be twice
   differentiable at `0` (`¬ DifferentiableAt ℝ (deriv Optimization.posPartSq) 0`), whereas
   `Convex.posPartCube` (`t ↦ max t 0 ^ 3`, imported from
   `PaperLib.Geometry.Convex.RadialPerturbation`) belongs to `C²(ℝ)`.
2. **Violation aggregate and accumulation**: for finitely many scalar constraints `c : ℝ → ι → ℝ`,
   `Dynamics.cubicConstraintAggregate c t := ∑ m, Convex.posPartCube (c t m)` and
   `Dynamics.constraintAccumulation c a t := ∫ s in a..t, cubicConstraintAggregate c s`.
   We establish pointwise, almost-everywhere (`a.e.`), and continuous zero-integral
   characterizations together with monotonicity, interval additivity, and the piecewise-`C¹` ODE
   accumulation equivalence `y(t) = constraintAccumulation c a t`.
3. **Sharp quartic pointwise violation bounds**: integrating a cubic hinge over an `L`-Lipschitz
   tail on `[t₁, t₂]` (or `[t₁, t₂)`) yields quartic scaling `M ^ 4 / (4 * L)` for `M ≤ L * h`
   and `L ^ 3 * h ^ 4 / 4 + (M - L * h) ^ 3 * h` for `M > L * h`. Consequently, when
   `0 ≤ ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4`, an integral or state accumulation bound `≤ ε` implies
   `g t ≤ (4 * ε * L) ^ ((1 : ℝ) / 4)` everywhere on `[t₁, t₂]` (resp. `[t₁, t₂)`).
4. **Exact attainment and refutation of cubic-root scaling**: the affine `L`-Lipschitz witness
   `s ↦ (4 * ε * L) ^ ((1 : ℝ) / 4) - L * (s - t₁)` attains `∫ [g]+^3 = ε` and peak value
   `(4 * ε * L) ^ ((1 : ℝ) / 4)`, refuting `(4 * ε * ω) ^ ((1 : ℝ) / 3)` bounds for small `ε > 0`.

## Main declarations

- `Optimization.posPartSq_pos_iff`, `Optimization.posPartSq_eq_zero_iff`,
  `Optimization.deriv_posPartSq`, `Optimization.continuous_deriv_posPartSq`,
  `Optimization.contDiff_one_posPartSq`, `Optimization.not_differentiableAt_deriv_posPartSq_zero`,
  `Optimization.not_contDiff_two_posPartSq`.
- `Dynamics.cubicConstraintAggregate`, `Dynamics.cubicConstraintAggregate_def`,
  `Dynamics.cubicConstraintAggregate_apply`, `Dynamics.cubicConstraintAggregate_nonneg`,
  `Dynamics.cubicConstraintAggregate_eq_zero_iff`, `Dynamics.cubicConstraintAggregate_pos_iff`,
  `Dynamics.posPartCube_le_cubicConstraintAggregate`,
  `Dynamics.continuousOn_cubicConstraintAggregate`.
- `Dynamics.constraintAccumulation`, `Dynamics.constraintAccumulation_def`,
  `Dynamics.constraintAccumulation_apply`, `Dynamics.constraintAccumulation_self`,
  `Dynamics.constraintAccumulation_sub_constraintAccumulation`,
  `Dynamics.constraintAccumulation_mono_on`.
- `Dynamics.integral_cubicConstraintAggregate_eq_zero_iff_ae`,
  `Dynamics.integral_cubicConstraintAggregate_eq_zero_iff_of_continuousOn`,
  `Dynamics.constraintAccumulation_eq_of_hasDerivAt_off_finset`,
  `Dynamics.sub_constraintAccumulation_eq_integral_of_hasDerivAt_off_finset`,
  `Dynamics.eq_sub_zero_iff_ae_le_of_hasDerivAt_off_finset`,
  `Dynamics.eq_sub_zero_iff_forall_le_of_hasDerivAt_off_finset`.
- `Dynamics.integral_linear_tail_cube`,
  `Dynamics.quartic_integral_lower_bound_of_lipschitz_le_Icc`,
  `Dynamics.quartic_integral_lower_bound_of_lipschitz_le_Ico`,
  `Dynamics.quartic_integral_lower_bound_of_lipschitz_gt_Icc`,
  `Dynamics.quartic_integral_lower_bound_of_lipschitz_gt_Ico`,
  `Dynamics.le_quartic_root_of_integral_posPartCube_le_Icc`,
  `Dynamics.le_quartic_root_of_integral_posPartCube_le_Ico`,
  `Dynamics.component_le_quartic_root_of_integral_cubicConstraintAggregate_le_Icc`,
  `Dynamics.component_le_quartic_root_of_integral_cubicConstraintAggregate_le_Ico`,
  `Dynamics.component_le_quartic_root_of_accumulation_sub_le_Icc`,
  `Dynamics.component_le_quartic_root_of_accumulation_sub_le_Ico`.
- `Dynamics.witness_quartic_pointwise_tight`,
  `Dynamics.exists_integral_posPartCube_le_gt_cbrt`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Quadratic and cubic exterior penalty hinges -/

namespace Optimization

section Hinges

/-- Strict positivity characterization of `Optimization.posPartSq`: `0 < posPartSq t ↔ 0 < t`. -/
@[simp, grind =]
theorem posPartSq_pos_iff {t : ℝ} : 0 < posPartSq t ↔ 0 < t := by
  refine ⟨fun h ↦ by_contra fun hle ↦ ?_, fun ht ↦ ?_⟩
  · push Not at hle
    rw [posPartSq_of_nonpos hle] at h
    exact lt_irrefl 0 h
  · rw [posPartSq_of_nonneg ht.le]
    exact sq_pos_of_pos ht

/-- Zero characterization of `Optimization.posPartSq`: `posPartSq t = 0 ↔ t ≤ 0`. -/
@[simp, grind =]
theorem posPartSq_eq_zero_iff {t : ℝ} : posPartSq t = 0 ↔ t ≤ 0 := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, posPartSq_of_nonpos⟩
  push Not at hgt
  have hpos : 0 < posPartSq t := posPartSq_pos_iff.mpr hgt
  linarith

/-- Derivative formula `deriv Optimization.posPartSq t = 2 * max t 0`. -/
@[simp, grind =]
theorem deriv_posPartSq (t : ℝ) : deriv posPartSq t = 2 * max t 0 :=
  (hasDerivAt_posPartSq t).deriv

/-- `deriv Optimization.posPartSq` is continuous on `ℝ`. -/
theorem continuous_deriv_posPartSq : Continuous (deriv posPartSq) := by
  rw [show deriv posPartSq = fun s ↦ 2 * max s 0 from funext deriv_posPartSq]
  exact continuous_const.mul (continuous_id.max continuous_const)

/-- `Optimization.posPartSq` is `C¹` on `ℝ`. -/
theorem contDiff_one_posPartSq : ContDiff ℝ 1 posPartSq :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_posPartSq t).differentiableAt,
    continuous_deriv_posPartSq⟩

/-- `deriv Optimization.posPartSq` is not differentiable at `0` (left slope `0` vs right slope `2`).
-/
theorem not_differentiableAt_deriv_posPartSq_zero : ¬ DifferentiableAt ℝ (deriv posPartSq) 0 := by
  intro hdiff
  have hd : HasDerivAt (deriv posPartSq) (deriv (deriv posPartSq) 0) 0 := hdiff.hasDerivAt
  have hr : HasDerivWithinAt (deriv posPartSq) 2 (Ioi (0 : ℝ)) 0 := by
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ 2 * s) 2 (Ioi (0 : ℝ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt
    refine h2.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [deriv_posPartSq, max_eq_left hs.le]
    · simp [deriv_posPartSq]
  have hl : HasDerivWithinAt (deriv posPartSq) 0 (Iio (0 : ℝ)) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iio (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    refine h0.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      rw [deriv_posPartSq, max_eq_right hs.le, mul_zero]
    · simp [deriv_posPartSq]
  have hdr := hr.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
  have hdl := hl.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))
  have h2 : derivWithin (deriv posPartSq) (Ioi (0 : ℝ)) 0 = deriv (deriv posPartSq) 0 :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
  have h0 : derivWithin (deriv posPartSq) (Iio (0 : ℝ)) 0 = deriv (deriv posPartSq) 0 :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))
  linarith

/-- `Optimization.posPartSq` does not belong to `C²(ℝ)`. -/
theorem not_contDiff_two_posPartSq : ¬ ContDiff ℝ 2 posPartSq := by
  intro h2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2
  exact not_differentiableAt_deriv_posPartSq_zero (h2.2.2.differentiable (by decide) 0)

end Hinges

end Optimization

namespace Dynamics

/-! ### 2. Cubic constraint aggregate and integral accumulation -/

section AggregateAndAccumulation

private lemma continuousOn_finset_sum_real {κ : Type*} (S : Finset κ) {f : κ → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ k ∈ S, ContinuousOn (f k) s) :
    ContinuousOn (fun t ↦ ∑ k ∈ S, f k t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert k T hk ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert k T, f j t) = fun t ↦ f k t + ∑ j ∈ T, f j t := by
      ext t; rw [Finset.sum_insert hk]
    rw [hsum]
    exact (hf k (Finset.mem_insert_self k T)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable {ι : Type*} [Fintype ι]

/-- Instantaneous cubic constraint violation aggregate `∑ m, Convex.posPartCube (c t m)`. -/
noncomputable def cubicConstraintAggregate (c : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ m : ι, Convex.posPartCube (c t m)

/-- Definitional unfolding of `Dynamics.cubicConstraintAggregate`. -/
theorem cubicConstraintAggregate_def (c : ℝ → ι → ℝ) (t : ℝ) :
    cubicConstraintAggregate c t = ∑ m : ι, Convex.posPartCube (c t m) := by rfl

theorem cubicConstraintAggregate_apply (c : ℝ → ι → ℝ) (t : ℝ) :
    cubicConstraintAggregate c t = ∑ m : ι, Convex.posPartCube (c t m) := by rfl

/-- `Dynamics.cubicConstraintAggregate` is nonnegative everywhere. -/
theorem cubicConstraintAggregate_nonneg (c : ℝ → ι → ℝ) (t : ℝ) :
    0 ≤ cubicConstraintAggregate c t :=
  Finset.sum_nonneg fun m _ ↦ Convex.posPartCube_nonneg (c t m)

/-- Vanishing of `Dynamics.cubicConstraintAggregate` is equivalent to every component being `≤ 0`.
-/
@[simp, grind =]
theorem cubicConstraintAggregate_eq_zero_iff {c : ℝ → ι → ℝ} {t : ℝ} :
    cubicConstraintAggregate c t = 0 ↔ ∀ m : ι, c t m ≤ 0 := by
  rw [cubicConstraintAggregate_def,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ Convex.posPartCube_nonneg (c t m)]
  refine ⟨fun h m ↦ by_contra fun hgt ↦ ?_, fun h m _ ↦ Convex.posPartCube_of_nonpos (h m)⟩
  push Not at hgt
  have hpos : 0 < Convex.posPartCube (c t m) := Convex.posPartCube_pos_iff.mpr hgt
  have hzero : Convex.posPartCube (c t m) = 0 := h m (Finset.mem_univ m)
  linarith

/-- Strict positivity of `Dynamics.cubicConstraintAggregate` iff some component is strictly
positive. -/
@[simp, grind =]
theorem cubicConstraintAggregate_pos_iff {c : ℝ → ι → ℝ} {t : ℝ} :
    0 < cubicConstraintAggregate c t ↔ ∃ m : ι, 0 < c t m := by
  have hnonneg := cubicConstraintAggregate_nonneg c t
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : cubicConstraintAggregate c t = 0 :=
      cubicConstraintAggregate_eq_zero_iff.mpr hno
    linarith
  · rintro ⟨m, hm⟩
    exact lt_of_lt_of_le (Convex.posPartCube_pos_iff.mpr hm)
      (Finset.single_le_sum (fun j _ ↦ Convex.posPartCube_nonneg (c t j)) (Finset.mem_univ m))

/-- Each component penalty `[c t m]+ ^ 3` is bounded above by `cubicConstraintAggregate c t`. -/
theorem posPartCube_le_cubicConstraintAggregate (c : ℝ → ι → ℝ) (t : ℝ) (m : ι) :
    Convex.posPartCube (c t m) ≤ cubicConstraintAggregate c t :=
  Finset.single_le_sum (fun j _ ↦ Convex.posPartCube_nonneg (c t j)) (Finset.mem_univ m)

/-- Continuity of `Dynamics.cubicConstraintAggregate c` on `s` when each component is continuous on
`s`. -/
theorem continuousOn_cubicConstraintAggregate {c : ℝ → ι → ℝ} {s : Set ℝ}
    (hc : ∀ m : ι, ContinuousOn (fun t ↦ c t m) s) :
    ContinuousOn (cubicConstraintAggregate c) s := by
  rw [show cubicConstraintAggregate c = fun t ↦ ∑ m : ι, Convex.posPartCube (c t m) from
    funext fun t ↦ cubicConstraintAggregate_def c t]
  exact continuousOn_finset_sum_real Finset.univ fun m _ ↦
    Convex.contDiff_posPartCube.continuous.comp_continuousOn (hc m)

/-- Accumulated cubic constraint violation `∫ s in a..t, cubicConstraintAggregate c s`. -/
noncomputable def constraintAccumulation (c : ℝ → ι → ℝ) (a t : ℝ) : ℝ :=
  ∫ s in a..t, cubicConstraintAggregate c s

/-- Definitional unfolding of `Dynamics.constraintAccumulation`. -/
theorem constraintAccumulation_def (c : ℝ → ι → ℝ) (a t : ℝ) :
    constraintAccumulation c a t = ∫ s in a..t, cubicConstraintAggregate c s := by rfl

theorem constraintAccumulation_apply (c : ℝ → ι → ℝ) (a t : ℝ) :
    constraintAccumulation c a t = ∫ s in a..t, cubicConstraintAggregate c s := by rfl

@[simp, grind =]
theorem constraintAccumulation_self (c : ℝ → ι → ℝ) (a : ℝ) :
    constraintAccumulation c a a = 0 := by
  rw [constraintAccumulation_def, intervalIntegral.integral_same]

/-- Interval additivity of `Dynamics.constraintAccumulation` across `[t₁, t₂] ⊆ [a, b]`. -/
theorem constraintAccumulation_sub_constraintAccumulation {c : ℝ → ι → ℝ} {a b t₁ t₂ : ℝ}
    (hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    (ht₁ : t₁ ∈ uIcc a b) (ht₂ : t₂ ∈ uIcc a b) :
    constraintAccumulation c a t₂ - constraintAccumulation c a t₁ =
      ∫ s in t₁..t₂, cubicConstraintAggregate c s := by
  have h1 := hint.mono_set (uIcc_subset_uIcc_left ht₁)
  have h2 := hint.mono_set (uIcc_subset_uIcc ht₁ ht₂)
  rw [constraintAccumulation_apply, constraintAccumulation_apply,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

/-- Monotonicity of `Dynamics.constraintAccumulation c a` on `[a, b]` when `a ≤ b`. -/
theorem constraintAccumulation_mono_on {c : ℝ → ι → ℝ} {a b t₁ t₂ : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht : t₁ ≤ t₂) :
    constraintAccumulation c a t₁ ≤ constraintAccumulation c a t₂ := by
  have hsub := constraintAccumulation_sub_constraintAccumulation hint
    (uIcc_of_le hab ▸ ht₁) (uIcc_of_le hab ▸ ht₂)
  have hnonneg : 0 ≤ ∫ s in t₁..t₂, cubicConstraintAggregate c s :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ cubicConstraintAggregate_nonneg c s
  linarith

/-! ### 3. Zero-integral characterizations and piecewise-C¹ ODE bridge -/

/-- Almost-everywhere zero-integral characterization for `Dynamics.cubicConstraintAggregate` on
`[a, b]`. -/
theorem integral_cubicConstraintAggregate_eq_zero_iff_ae {c : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b) :
    ∫ s in a..b, cubicConstraintAggregate c s = 0 ↔
      ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ m : ι, c s m ≤ 0 := by
  rw [intervalIntegral.integral_of_le hab,
    integral_eq_zero_iff_of_nonneg_ae (.of_forall fun s ↦ cubicConstraintAggregate_nonneg c s)
      hint.1]
  refine ⟨fun h ↦ h.mono fun s hs ↦ cubicConstraintAggregate_eq_zero_iff.mp hs,
    fun h ↦ h.mono fun s hs ↦ cubicConstraintAggregate_eq_zero_iff.mpr hs⟩

/-- Continuous zero-integral characterization for `Dynamics.cubicConstraintAggregate` on `[a, b]`
with `a < b`. -/
theorem integral_cubicConstraintAggregate_eq_zero_iff_of_continuousOn {c : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ∀ m : ι, ContinuousOn (fun t ↦ c t m) (Icc a b)) :
    ∫ s in a..b, cubicConstraintAggregate c s = 0 ↔
      ∀ s ∈ Icc a b, ∀ m : ι, c s m ≤ 0 := by
  have hcont : ContinuousOn (cubicConstraintAggregate c) (Icc a b) :=
    continuousOn_cubicConstraintAggregate hc
  have hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b :=
    hcont.intervalIntegrable_of_Icc hab.le
  constructor
  · intro hzero s hs m
    by_contra hgt
    push Not at hgt
    have hpos : 0 < cubicConstraintAggregate c s :=
      cubicConstraintAggregate_pos_iff.mpr ⟨m, hgt⟩
    have hcont_at : ContinuousWithinAt (cubicConstraintAggregate c) (Icc a b) s :=
      hcont s hs
    obtain ⟨U, hU, hposU⟩ := (hcont_at.eventually (isOpen_Ioi.mem_nhds hpos)).exists_mem
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set u₁ := max a (s - r / 2)
    set u₂ := min b (s + r / 2)
    have hu₁_ge : a ≤ u₁ := le_max_left _ _
    have hu₂_le : u₂ ≤ b := min_le_left _ _
    have hu₁_lt_u₂ : u₁ < u₂ :=
      max_lt (lt_min hab (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))
    have hsub : Icc u₁ u₂ ⊆ Icc a b := fun t ht ↦ ⟨hu₁_ge.trans ht.1, ht.2.trans hu₂_le⟩
    have hsub_ball : Icc u₁ u₂ ⊆ Metric.ball s r := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : s - r / 2 ≤ t := (le_max_right a (s - r / 2)).trans ht.1
      have h2 : t ≤ s + r / 2 := ht.2.trans (min_le_right b (s + r / 2))
      constructor <;> linarith
    have hint_sub : IntervalIntegrable (cubicConstraintAggregate c) volume u₁ u₂ :=
      (hcont.mono hsub).intervalIntegrable_of_Icc hu₁_lt_u₂.le
    have hpos_int : 0 < ∫ t in u₁..u₂, cubicConstraintAggregate c t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint_sub
        (fun t ht ↦ hposU t
          (hball ⟨hsub_ball (Ioo_subset_Icc_self ht), hsub (Ioo_subset_Icc_self ht)⟩))
        hu₁_lt_u₂
    have hle_left : 0 ≤ ∫ t in a..u₁, cubicConstraintAggregate c t :=
      intervalIntegral.integral_nonneg hu₁_ge fun t _ ↦ cubicConstraintAggregate_nonneg c t
    have hle_right : 0 ≤ ∫ t in u₂..b, cubicConstraintAggregate c t :=
      intervalIntegral.integral_nonneg hu₂_le fun t _ ↦ cubicConstraintAggregate_nonneg c t
    have hsplit1 : (∫ t in a..u₁, cubicConstraintAggregate c t) +
        (∫ t in u₁..u₂, cubicConstraintAggregate c t) =
        ∫ t in a..u₂, cubicConstraintAggregate c t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab.le ▸
          ⟨hu₁_ge, hu₁_lt_u₂.le.trans hu₂_le⟩)))
        (hint.mono_set (uIcc_subset_uIcc
          (uIcc_of_le hab.le ▸ ⟨hu₁_ge, hu₁_lt_u₂.le.trans hu₂_le⟩)
          (uIcc_of_le hab.le ▸ ⟨hu₁_ge.trans hu₁_lt_u₂.le, hu₂_le⟩)))
    have hsplit2 : (∫ t in a..u₂, cubicConstraintAggregate c t) +
        (∫ t in u₂..b, cubicConstraintAggregate c t) =
        ∫ t in a..b, cubicConstraintAggregate c t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab.le ▸
          ⟨hu₁_ge.trans hu₁_lt_u₂.le, hu₂_le⟩)))
        (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hab.le ▸
          ⟨hu₁_ge.trans hu₁_lt_u₂.le, hu₂_le⟩)))
    linarith
  · intro hall
    rw [intervalIntegral.integral_of_le hab.le]
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun t ht ↦ cubicConstraintAggregate_eq_zero_iff.mpr
      (hall t (Ioc_subset_Icc_self ht))

/-- **Piecewise-`C¹` accumulation ODE bridge.** If `y : ℝ → ℝ` is continuous on `[a, b]` (`a ≤ b`),
satisfies `y a = 0`, and has derivative `cubicConstraintAggregate c t` off a finite breakpoint set
`F` on `(a, b)`, then `y t = constraintAccumulation c a t` for every `t ∈ [a, b]`. -/
theorem constraintAccumulation_eq_of_hasDerivAt_off_finset {c : ℝ → ι → ℝ} {y : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) {F : Finset ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (cubicConstraintAggregate c t) t)
    (hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t = constraintAccumulation c a t := by
  have ht_uIcc : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (a := a) (b := t) (γ := y) (g := cubicConstraintAggregate c) (F := F)
    (hy_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab) ht))
    (fun s hs ↦ hy_deriv s ⟨by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact ⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)
    (hint.mono_set (uIcc_subset_uIcc_left ht_uIcc))
  rw [constraintAccumulation_apply, hsub, hy0, sub_zero]

/-- On any subinterval `[t₁, t₂] ⊆ [a, b]` (`a ≤ b`), the accumulation increment `y t₂ - y t₁`
equals `∫ s in t₁..t₂, cubicConstraintAggregate c s`. -/
theorem sub_constraintAccumulation_eq_integral_of_hasDerivAt_off_finset {c : ℝ → ι → ℝ} {y : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) {F : Finset ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (cubicConstraintAggregate c t) t)
    (hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    y t₂ - y t₁ = ∫ s in t₁..t₂, cubicConstraintAggregate c s := by
  rw [constraintAccumulation_eq_of_hasDerivAt_off_finset hab hy_cont hy0 hy_deriv hint ht₂,
    constraintAccumulation_eq_of_hasDerivAt_off_finset hab hy_cont hy0 hy_deriv hint ht₁]
  exact constraintAccumulation_sub_constraintAccumulation hint
    (uIcc_of_le hab ▸ ht₁) (uIcc_of_le hab ▸ ht₂)

/-- Zero accumulation increment `y t₂ - y t₁ = 0` (`t₁ ≤ t₂`) on `[a, b]` is equivalent to
almost-everywhere constraint satisfaction on `(t₁, t₂]`. -/
theorem eq_sub_zero_iff_ae_le_of_hasDerivAt_off_finset {c : ℝ → ι → ℝ} {y : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) {F : Finset ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (cubicConstraintAggregate c t) t)
    (hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht : t₁ ≤ t₂) :
    y t₂ - y t₁ = 0 ↔ ∀ᵐ s ∂volume.restrict (Ioc t₁ t₂), ∀ m : ι, c s m ≤ 0 := by
  rw [sub_constraintAccumulation_eq_integral_of_hasDerivAt_off_finset hab hy_cont hy0 hy_deriv hint
    ht₁ ht₂]
  exact integral_cubicConstraintAggregate_eq_zero_iff_ae ht
    (hint.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₁) (uIcc_of_le hab ▸ ht₂)))

/-- For continuous component constraints `c` and `t₁ < t₂` inside `[a, b]`, zero accumulation
increment `y t₂ - y t₁ = 0` is equivalent to pointwise constraint satisfaction `∀ s ∈ [t₁, t₂]`. -/
theorem eq_sub_zero_iff_forall_le_of_hasDerivAt_off_finset {c : ℝ → ι → ℝ} {y : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) {F : Finset ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (cubicConstraintAggregate c t) t)
    (hc : ∀ m : ι, ContinuousOn (fun t ↦ c t m) (Icc a b))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht : t₁ < t₂) :
    y t₂ - y t₁ = 0 ↔ ∀ s ∈ Icc t₁ t₂, ∀ m : ι, c s m ≤ 0 := by
  have hint : IntervalIntegrable (cubicConstraintAggregate c) volume a b :=
    (continuousOn_cubicConstraintAggregate hc).intervalIntegrable_of_Icc hab
  rw [sub_constraintAccumulation_eq_integral_of_hasDerivAt_off_finset hab hy_cont hy0 hy_deriv hint
    ht₁ ht₂]
  exact integral_cubicConstraintAggregate_eq_zero_iff_of_continuousOn ht
    fun m ↦ (hc m).mono fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩

end AggregateAndAccumulation

/-! ### 4. Sharp quartic pointwise bounds under bounded accumulation -/

section QuarticBounds

/-- Exact integral of a descending cubic tail: for `K, L, d : ℝ` with `L > 0`, and
`r = min d (K / L)`,
`∫ u in 0..r, (K - L * u) ^ 3 = (K ^ 4 - (max (K - L * d) 0) ^ 4) / (4 * L)`. -/
theorem integral_linear_tail_cube {K L d : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..(min d (K / L)), (K - L * u) ^ 3 =
      (K ^ 4 - (max (K - L * d) 0) ^ 4) / (4 * L) := by
  set r := min d (K / L)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ -(K - L * x) ^ 4 / (4 * L)) ((K - L * u) ^ 3) u := by
    intro u _
    have hinner : HasDerivAt (fun x : ℝ ↦ K - L * x) (-L) u := by
      simpa using ((hasDerivAt_id u).const_mul L).const_sub K
    convert (((hinner.pow 4).neg).div_const (4 * L)) using 1
    field_simp [hL.ne']
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ (K - L * u) ^ 3) volume 0 r :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 3).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hzero : -(K - L * 0) ^ 4 / (4 * L) = -K ^ 4 / (4 * L) := by ring
  have hr_eq : K - L * r = max (K - L * d) 0 := by
    by_cases hcmp : d ≤ K / L
    · rw [show r = d from min_eq_left hcmp, max_eq_left]
      linarith [(le_div_iff₀ hL).mp hcmp]
    · push Not at hcmp
      rw [show r = K / L from min_eq_right hcmp.le, mul_div_cancel₀ K hL.ne', sub_self,
        max_eq_right]
      linarith [(div_lt_iff₀ hL).mp hcmp]
  rw [hzero, hr_eq]
  ring

private lemma intervalIntegrable_posPartCube_of_lipschitz_Ico {g : ℝ → ℝ} {t₁ t₂ L : ℝ}
    (ht : t₁ < t₂) (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |g s - g u| ≤ L * |s - u|) :
    IntervalIntegrable (fun s ↦ Convex.posPartCube (g s)) volume t₁ t₂ := by
  have hbnd : ∃ M : ℝ, ∀ s ∈ Ico t₁ t₂, Convex.posPartCube (g s) ≤ M := by
    refine ⟨Convex.posPartCube (g t₁ + L * (t₂ - t₁)), fun s hs ↦ ?_⟩
    have h1 := hlip s hs t₁ ⟨le_rfl, ht⟩
    have hdist : |s - t₁| ≤ t₂ - t₁ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hgs : g s ≤ g t₁ + L * (t₂ - t₁) := by
      linarith [(abs_le.mp h1).2, mul_le_mul_of_nonneg_left hdist hL]
    exact Convex.monotone_posPartCube hgs
  obtain ⟨M, hM⟩ := hbnd
  have hcont_Ioo : ContinuousOn (fun s ↦ Convex.posPartCube (g s)) (Ioo t₁ t₂) := by
    have hg_cont : ContinuousOn g (Ioo t₁ t₂) := by
      refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_
      refine ⟨ε / (L + 1), by positivity, fun y hy hxy ↦ ?_⟩
      have hlip_xy := hlip y (Ioo_subset_Ico_self hy) x (Ioo_subset_Ico_self hx)
      rw [Real.dist_eq] at hxy ⊢
      calc |g y - g x| ≤ L * |y - x| := hlip_xy
        _ ≤ (L + 1) * |y - x| := by gcongr; linarith
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact Convex.contDiff_posPartCube.continuous.comp_continuousOn hg_cont
  have hmeas_Ioo : AEStronglyMeasurable (fun s ↦ Convex.posPartCube (g s))
      (volume.restrict (Ioo t₁ t₂)) :=
    hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
  have hvol_lt : volume (Ioo t₁ t₂) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hint_Ioo : IntegrableOn (fun s ↦ Convex.posPartCube (g s)) (Ioo t₁ t₂) volume :=
    IntegrableOn.of_bound hvol_lt hmeas_Ioo M <| by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
      rw [Real.norm_of_nonneg (Convex.posPartCube_nonneg (g s))]
      exact hM s (Ioo_subset_Ico_self hs)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma quartic_integral_lower_bound_of_cone_le {g : ℝ → ℝ} {t₁ t₂ t L K : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (hK0 : 0 ≤ K) (hKh : K ≤ L * (t₂ - t₁)) (ht_mem : t ∈ Icc t₁ t₂)
    (hint : IntervalIntegrable (fun s ↦ Convex.posPartCube (g s)) volume t₁ t₂)
    (hcone : ∀ s ∈ Ioo t₁ t₂, K - L * |s - t| ≤ g s) :
    K ^ 4 / (4 * L) ≤ ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
  set a := t - t₁
  set b := t₂ - t
  have ha0 : 0 ≤ a := sub_nonneg.mpr ht_mem.1
  have hb0 : 0 ≤ b := sub_nonneg.mpr ht_mem.2
  have hab_sum : a + b = t₂ - t₁ := by ring
  set r₁ := min a (K / L)
  set r₂ := min b (K / L)
  have hr₁0 : 0 ≤ r₁ := le_min ha0 (div_nonneg hK0 hL.le)
  have hr₁a : r₁ ≤ a := min_le_left _ _
  have hr₁K : r₁ ≤ K / L := min_le_right _ _
  have hr₂0 : 0 ≤ r₂ := le_min hb0 (div_nonneg hK0 hL.le)
  have hr₂b : r₂ ≤ b := min_le_left _ _
  have hr₂K : r₂ ≤ K / L := min_le_right _ _
  have ht₁_le_tr₁ : t₁ ≤ t - r₁ := by linarith
  have htr₁_le_t : t - r₁ ≤ t := by linarith
  have ht_le_tr₂ : t ≤ t + r₂ := by linarith
  have htr₂_le_t₂ : t + r₂ ≤ t₂ := by linarith
  have hsplit_t : (∫ s in t₁..t, Convex.posPartCube (g s)) +
      (∫ s in t..t₂, Convex.posPartCube (g s)) =
      ∫ s in t₁..t₂, Convex.posPartCube (g s) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht.le ▸ ht_mem)))
      (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le ht.le ▸ ht_mem)))
  have hsplit_left : (∫ s in t₁..(t - r₁), Convex.posPartCube (g s)) +
      (∫ s in (t - r₁)..t, Convex.posPartCube (g s)) =
      ∫ s in t₁..t, Convex.posPartCube (g s) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht.le ▸
        ⟨ht₁_le_tr₁, htr₁_le_t.trans ht_mem.2⟩)))
      (hint.mono_set (uIcc_subset_uIcc
        (uIcc_of_le ht.le ▸ ⟨ht₁_le_tr₁, htr₁_le_t.trans ht_mem.2⟩)
        (uIcc_of_le ht.le ▸ ht_mem)))
  have hsplit_right : (∫ s in t..(t + r₂), Convex.posPartCube (g s)) +
      (∫ s in (t + r₂)..t₂, Convex.posPartCube (g s)) =
      ∫ s in t..t₂, Convex.posPartCube (g s) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc
        (uIcc_of_le ht.le ▸ ht_mem)
        (uIcc_of_le ht.le ▸ ⟨ht_mem.1.trans ht_le_tr₂, htr₂_le_t₂⟩)))
      (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le ht.le ▸
        ⟨ht_mem.1.trans ht_le_tr₂, htr₂_le_t₂⟩)))
  have hnonneg_tail_l : 0 ≤ ∫ s in t₁..(t - r₁), Convex.posPartCube (g s) :=
    intervalIntegral.integral_nonneg ht₁_le_tr₁ fun s _ ↦ Convex.posPartCube_nonneg (g s)
  have hnonneg_tail_r : 0 ≤ ∫ s in (t + r₂)..t₂, Convex.posPartCube (g s) :=
    intervalIntegral.integral_nonneg htr₂_le_t₂ fun s _ ↦ Convex.posPartCube_nonneg (g s)
  have hint_l_sub : IntervalIntegrable (fun s ↦ Convex.posPartCube (g s)) volume (t - r₁) t :=
    hint.mono_set (uIcc_subset_uIcc
      (uIcc_of_le ht.le ▸ ⟨ht₁_le_tr₁, htr₁_le_t.trans ht_mem.2⟩)
      (uIcc_of_le ht.le ▸ ht_mem))
  have hint_r_sub : IntervalIntegrable (fun s ↦ Convex.posPartCube (g s)) volume t (t + r₂) :=
    hint.mono_set (uIcc_subset_uIcc
      (uIcc_of_le ht.le ▸ ht_mem)
      (uIcc_of_le ht.le ▸ ⟨ht_mem.1.trans ht_le_tr₂, htr₂_le_t₂⟩))
  have hcont_l : IntervalIntegrable (fun s ↦ (K - L * (t - s)) ^ 3) volume (t - r₁) t :=
    ((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).pow 3
      ).intervalIntegrable (t - r₁) t
  have hcont_r : IntervalIntegrable (fun s ↦ (K - L * (s - t)) ^ 3) volume t (t + r₂) :=
    ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).pow 3
      ).intervalIntegrable t (t + r₂)
  have hmono_l : ∫ s in (t - r₁)..t, (K - L * (t - s)) ^ 3 ≤
      ∫ s in (t - r₁)..t, Convex.posPartCube (g s) := by
    rw [intervalIntegral.integral_of_le htr₁_le_t, intervalIntegral.integral_of_le htr₁_le_t]
    simp_rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (hcont_l.1.mono_set Ioo_subset_Ioc_self)
      (hint_l_sub.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo t₁ t₂ := ⟨ht₁_le_tr₁.trans_lt hs.1, hs.2.trans_le ht_mem.2⟩
    have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hts_le : t - s ≤ r₁ := by linarith [hs.1]
    have hK_nonneg : 0 ≤ K - L * (t - s) := by
      have h1 : L * (t - s) ≤ L * (K / L) := mul_le_mul_of_nonneg_left (hts_le.trans hr₁K) hL.le
      rw [mul_div_cancel₀ K hL.ne'] at h1
      linarith
    have hbound_s : K - L * (t - s) ≤ g s := by
      have habs : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg hts_nonneg]
      simpa [habs] using hcone s hs_Ioo
    calc (K - L * (t - s)) ^ 3 = Convex.posPartCube (K - L * (t - s)) :=
          (Convex.posPartCube_of_nonneg hK_nonneg).symm
      _ ≤ Convex.posPartCube (g s) := Convex.monotone_posPartCube hbound_s
  have hmono_r : ∫ s in t..(t + r₂), (K - L * (s - t)) ^ 3 ≤
      ∫ s in t..(t + r₂), Convex.posPartCube (g s) := by
    rw [intervalIntegral.integral_of_le ht_le_tr₂, intervalIntegral.integral_of_le ht_le_tr₂]
    simp_rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (hcont_r.1.mono_set Ioo_subset_Ioc_self)
      (hint_r_sub.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo t₁ t₂ := ⟨ht_mem.1.trans_lt hs.1, hs.2.trans_le htr₂_le_t₂⟩
    have hst_nonneg : 0 ≤ s - t := sub_nonneg.mpr hs.1.le
    have hst_le : s - t ≤ r₂ := by linarith [hs.2]
    have hK_nonneg : 0 ≤ K - L * (s - t) := by
      have h1 : L * (s - t) ≤ L * (K / L) := mul_le_mul_of_nonneg_left (hst_le.trans hr₂K) hL.le
      rw [mul_div_cancel₀ K hL.ne'] at h1
      linarith
    have hbound_s : K - L * (s - t) ≤ g s := by
      have habs : |s - t| = s - t := abs_of_nonneg hst_nonneg
      simpa [habs] using hcone s hs_Ioo
    calc (K - L * (s - t)) ^ 3 = Convex.posPartCube (K - L * (s - t)) :=
          (Convex.posPartCube_of_nonneg hK_nonneg).symm
      _ ≤ Convex.posPartCube (g s) := Convex.monotone_posPartCube hbound_s
  have heval_l : ∫ s in (t - r₁)..t, (K - L * (t - s)) ^ 3 =
      (K ^ 4 - (max (K - L * a) 0) ^ 4) / (4 * L) := by
    have hsub : ∫ s in (t - r₁)..t, (K - L * (t - s)) ^ 3 =
        ∫ u in (0 : ℝ)..r₁, (K - L * u) ^ 3 := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ (K - L * u) ^ 3) t]
      simp [sub_sub_cancel]
    rw [hsub, integral_linear_tail_cube (K := K) (d := a) hL]
  have heval_r : ∫ s in t..(t + r₂), (K - L * (s - t)) ^ 3 =
      (K ^ 4 - (max (K - L * b) 0) ^ 4) / (4 * L) := by
    have hadd : ∫ s in t..(t + r₂), (K - L * (s - t)) ^ 3 =
        ∫ u in (0 : ℝ)..r₂, (K - L * u) ^ 3 := by
      have hshift : ∀ s : ℝ, s - t = s + (-t) := fun s ↦ sub_eq_add_neg s t
      simp_rw [hshift]
      rw [intervalIntegral.integral_comp_add_right (fun u ↦ (K - L * u) ^ 3) (-t)]
      simp
    rw [hadd, integral_linear_tail_cube (K := K) (d := b) hL]
  set u₀ := max (K - L * a) 0
  set v₀ := max (K - L * b) 0
  have hu₀0 : 0 ≤ u₀ := le_max_right _ _
  have hv₀0 : 0 ≤ v₀ := le_max_right _ _
  have huv_le : u₀ + v₀ ≤ K := by
    by_cases ha_cmp : K - L * a ≤ 0 <;> by_cases hb_cmp : K - L * b ≤ 0
    · simp only [u₀, v₀, max_eq_right ha_cmp, max_eq_right hb_cmp, add_zero, hK0]
    · push Not at hb_cmp
      simp only [u₀, v₀, max_eq_right ha_cmp, max_eq_left hb_cmp.le, zero_add]
      linarith [mul_nonneg hL.le hb0]
    · push Not at ha_cmp
      simp only [u₀, v₀, max_eq_left ha_cmp.le, max_eq_right hb_cmp, add_zero]
      linarith [mul_nonneg hL.le ha0]
    · push Not at ha_cmp hb_cmp
      simp only [u₀, v₀, max_eq_left ha_cmp.le, max_eq_left hb_cmp.le]
      linarith
  have hp4_le : u₀ ^ 4 + v₀ ^ 4 ≤ K ^ 4 := by
    have hpow : (u₀ + v₀) ^ 4 ≤ K ^ 4 :=
      pow_le_pow_left₀ (add_nonneg hu₀0 hv₀0) huv_le 4
    have hcross : 0 ≤ 4 * u₀ ^ 3 * v₀ + 6 * u₀ ^ 2 * v₀ ^ 2 + 4 * u₀ * v₀ ^ 3 := by positivity
    linarith [show (u₀ + v₀) ^ 4 =
      u₀ ^ 4 + v₀ ^ 4 + (4 * u₀ ^ 3 * v₀ + 6 * u₀ ^ 2 * v₀ ^ 2 + 4 * u₀ * v₀ ^ 3) by ring]
  have hsum_tail : K ^ 4 / (4 * L) ≤
      (K ^ 4 - u₀ ^ 4) / (4 * L) + (K ^ 4 - v₀ ^ 4) / (4 * L) := by
    have hdiv : 0 < 4 * L := by positivity
    rw [← add_div, div_le_div_iff_of_pos_right hdiv]
    linarith
  linarith

private lemma quartic_integral_lower_bound_of_cone_gt {g : ℝ → ℝ} {t₁ t₂ t L : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (hgt : L * (t₂ - t₁) < g t) (ht_mem : t ∈ Icc t₁ t₂)
    (hint : IntervalIntegrable (fun s ↦ Convex.posPartCube (g s)) volume t₁ t₂)
    (hcone : ∀ s ∈ Ioo t₁ t₂, g t - L * |s - t| ≤ g s) :
    L ^ 3 * (t₂ - t₁) ^ 4 / 4 + (g t - L * (t₂ - t₁)) ^ 3 * (t₂ - t₁) ≤
      ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
  set h := t₂ - t₁
  have hh0 : 0 < h := sub_pos.mpr ht
  set Y := g t - L * h
  have hY0 : 0 < Y := sub_pos.mpr hgt
  set k : ℝ → ℝ := fun s ↦ L * h - L * |s - t|
  have hk_cont : Continuous k :=
    continuous_const.sub
      (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hint_k_cube : IntervalIntegrable (fun s ↦ Convex.posPartCube (k s)) volume t₁ t₂ :=
    (Convex.contDiff_posPartCube.continuous.comp hk_cont).intervalIntegrable t₁ t₂
  have hk_t : k t = L * h := by simp [k]
  have hk_cone : ∀ s ∈ Ioo t₁ t₂, L * h - L * |s - t| ≤ k s := fun s _ ↦ le_rfl
  have hk_low : (L * h) ^ 4 / (4 * L) ≤ ∫ s in t₁..t₂, Convex.posPartCube (k s) := by
    have h1 := quartic_integral_lower_bound_of_cone_le ht hL (mul_nonneg hL.le hh0.le)
      le_rfl ht_mem hint_k_cube hk_cone
    simpa [hk_t] using h1
  have hk_low' : L ^ 3 * h ^ 4 / 4 ≤ ∫ s in t₁..t₂, Convex.posPartCube (k s) := by
    refine le_of_eq_of_le ?_ hk_low
    field_simp [hL.ne']
  have hint_sum : IntervalIntegrable (fun s ↦ Convex.posPartCube (k s) + Y ^ 3) volume t₁ t₂ :=
    hint_k_cube.add intervalIntegrable_const
  have hmono_int : ∫ s in t₁..t₂, (Convex.posPartCube (k s) + Y ^ 3) ≤
      ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    simp_rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (hint_sum.1.mono_set Ioo_subset_Ioc_self)
      (hint.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun s hs ↦ ?_
    have hst_abs : |s - t| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht_mem.1, ht_mem.2]
    have hk_nonneg : 0 ≤ k s := by
      have h1 : L * |s - t| ≤ L * h := mul_le_mul_of_nonneg_left hst_abs hL.le
      dsimp only [k]; linarith
    have hg_ge : k s + Y ≤ g s := by
      have hcs := hcone s hs
      dsimp only [k, Y]
      linarith
    have hg_nonneg : 0 ≤ g s := by linarith [hk_nonneg, hY0]
    rw [Convex.posPartCube_of_nonneg hk_nonneg, Convex.posPartCube_of_nonneg hg_nonneg]
    have hcross : 0 ≤ 3 * k s ^ 2 * Y + 3 * k s * Y ^ 2 := by positivity
    have hbin : k s ^ 3 + Y ^ 3 ≤ (k s + Y) ^ 3 := by
      linarith [show (k s + Y) ^ 3 =
        k s ^ 3 + Y ^ 3 + (3 * k s ^ 2 * Y + 3 * k s * Y ^ 2) by ring]
    exact hbin.trans (pow_le_pow_left₀ (add_nonneg hk_nonneg hY0.le) hg_ge 3)
  have hsplit : ∫ s in t₁..t₂, (Convex.posPartCube (k s) + Y ^ 3) =
      (∫ s in t₁..t₂, Convex.posPartCube (k s)) + Y ^ 3 * (t₂ - t₁) := by
    rw [intervalIntegral.integral_add hint_k_cube intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  linarith

/-- **Quartic lower bound on `[t₁, t₂]` (interior regime `0 ≤ g t ≤ L * (t₂ - t₁)`).** -/
theorem quartic_integral_lower_bound_of_lipschitz_le_Icc {g : ℝ → ℝ} {t₁ t₂ t L : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (ht_mem : t ∈ Icc t₁ t₂)
    (hlip : ∀ s ∈ Icc t₁ t₂, ∀ u ∈ Icc t₁ t₂, |g s - g u| ≤ L * |s - u|)
    (hM0 : 0 ≤ g t) (hMh : g t ≤ L * (t₂ - t₁)) :
    (g t) ^ 4 / (4 * L) ≤ ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
  have hlip_Ico : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |g s - g u| ≤ L * |s - u| :=
    fun s hs u hu ↦ hlip s (Ico_subset_Icc_self hs) u (Ico_subset_Icc_self hu)
  have hint := intervalIntegrable_posPartCube_of_lipschitz_Ico ht hL.le hlip_Ico
  refine quartic_integral_lower_bound_of_cone_le ht hL hM0 hMh ht_mem hint fun s hs ↦ ?_
  have h1 := hlip t ht_mem s (Ioo_subset_Icc_self hs)
  rw [abs_sub_comm t s] at h1
  linarith [(abs_le.mp h1).2]

/-- **Quartic lower bound on `[t₁, t₂)` (interior regime `0 ≤ g t ≤ L * (t₂ - t₁)`).** -/
theorem quartic_integral_lower_bound_of_lipschitz_le_Ico {g : ℝ → ℝ} {t₁ t₂ t L : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (ht_mem : t ∈ Ico t₁ t₂)
    (hlip : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |g s - g u| ≤ L * |s - u|)
    (hM0 : 0 ≤ g t) (hMh : g t ≤ L * (t₂ - t₁)) :
    (g t) ^ 4 / (4 * L) ≤ ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
  have hint := intervalIntegrable_posPartCube_of_lipschitz_Ico ht hL.le hlip
  refine quartic_integral_lower_bound_of_cone_le ht hL hM0 hMh (Ico_subset_Icc_self ht_mem) hint
    fun s hs ↦ ?_
  have h1 := hlip t ht_mem s (Ioo_subset_Ico_self hs)
  rw [abs_sub_comm t s] at h1
  linarith [(abs_le.mp h1).2]

/-- **Quartic lower bound on `[t₁, t₂]` (saturated regime `g t > L * (t₂ - t₁)`).** -/
theorem quartic_integral_lower_bound_of_lipschitz_gt_Icc {g : ℝ → ℝ} {t₁ t₂ t L : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (ht_mem : t ∈ Icc t₁ t₂)
    (hlip : ∀ s ∈ Icc t₁ t₂, ∀ u ∈ Icc t₁ t₂, |g s - g u| ≤ L * |s - u|)
    (hgt : L * (t₂ - t₁) < g t) :
    L ^ 3 * (t₂ - t₁) ^ 4 / 4 + (g t - L * (t₂ - t₁)) ^ 3 * (t₂ - t₁) ≤
      ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
  have hlip_Ico : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |g s - g u| ≤ L * |s - u| :=
    fun s hs u hu ↦ hlip s (Ico_subset_Icc_self hs) u (Ico_subset_Icc_self hu)
  have hint := intervalIntegrable_posPartCube_of_lipschitz_Ico ht hL.le hlip_Ico
  refine quartic_integral_lower_bound_of_cone_gt ht hL hgt ht_mem hint fun s hs ↦ ?_
  have h1 := hlip t ht_mem s (Ioo_subset_Icc_self hs)
  rw [abs_sub_comm t s] at h1
  linarith [(abs_le.mp h1).2]

/-- **Quartic lower bound on `[t₁, t₂)` (saturated regime `g t > L * (t₂ - t₁)`).** -/
theorem quartic_integral_lower_bound_of_lipschitz_gt_Ico {g : ℝ → ℝ} {t₁ t₂ t L : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (ht_mem : t ∈ Ico t₁ t₂)
    (hlip : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |g s - g u| ≤ L * |s - u|)
    (hgt : L * (t₂ - t₁) < g t) :
    L ^ 3 * (t₂ - t₁) ^ 4 / 4 + (g t - L * (t₂ - t₁)) ^ 3 * (t₂ - t₁) ≤
      ∫ s in t₁..t₂, Convex.posPartCube (g s) := by
  have hint := intervalIntegrable_posPartCube_of_lipschitz_Ico ht hL.le hlip
  refine quartic_integral_lower_bound_of_cone_gt ht hL hgt (Ico_subset_Icc_self ht_mem) hint
    fun s hs ↦ ?_
  have h1 := hlip t ht_mem s (Ioo_subset_Ico_self hs)
  rw [abs_sub_comm t s] at h1
  linarith [(abs_le.mp h1).2]

private lemma le_quartic_root_of_lowers {M L ε h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * h ^ 4 / 4)
    (hle_branch : 0 ≤ M → M ≤ L * h → M ^ 4 / (4 * L) ≤ ε)
    (hgt_branch : L * h < M → L ^ 3 * h ^ 4 / 4 + (M - L * h) ^ 3 * h ≤ ε) :
    M ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) := by
  by_cases hM0 : M ≤ 0
  · exact hM0.trans (Real.rpow_nonneg (by positivity) _)
  · push Not at hM0
    by_cases hMh : M ≤ L * h
    · have hpow4 : M ^ 4 ≤ 4 * ε * L := by
        have hq := hle_branch hM0.le hMh
        have h4L : 0 < 4 * L := by positivity
        linarith [(div_le_iff₀ h4L).mp hq]
      have hr4 : ((4 * ε * L) ^ ((1 : ℝ) / 4)) ^ 4 = 4 * ε * L := by
        rw [← Real.rpow_natCast ((4 * ε * L) ^ ((1 : ℝ) / 4)) 4,
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← hr4] at hpow4
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by positivity) _) hpow4
    · push Not at hMh
      exfalso
      have hsat := hgt_branch hMh
      have hextra : 0 < (M - L * h) ^ 3 * h := mul_pos (pow_pos (sub_pos.mpr hMh) 3) hh
      linarith

/-- **Sharp quartic pointwise violation bound on `[t₁, t₂]`.** If `g` is `L`-Lipschitz on
`[t₁, t₂]`, `0 ≤ ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4`, and `∫ s in t₁..t₂, [g s]+ ^ 3 ≤ ε`, then
`g t ≤ (4 * ε * L) ^ (1 / 4)` for every `t ∈ [t₁, t₂]`. -/
theorem le_quartic_root_of_integral_posPartCube_le_Icc {g : ℝ → ℝ} {t₁ t₂ L ε : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4)
    (hlip : ∀ s ∈ Icc t₁ t₂, ∀ u ∈ Icc t₁ t₂, |g s - g u| ≤ L * |s - u|)
    (hint : ∫ s in t₁..t₂, Convex.posPartCube (g s) ≤ ε)
    {t : ℝ} (ht_mem : t ∈ Icc t₁ t₂) :
    g t ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) :=
  le_quartic_root_of_lowers hL (sub_pos.mpr ht) hε0 hε
    (fun h0 hh ↦ (quartic_integral_lower_bound_of_lipschitz_le_Icc ht hL ht_mem hlip h0 hh).trans
      hint)
    (fun hgt ↦ (quartic_integral_lower_bound_of_lipschitz_gt_Icc ht hL ht_mem hlip hgt).trans hint)

/-- **Sharp quartic pointwise violation bound on `[t₁, t₂)`.** Covers zero-order-hold controls whose
Lipschitz bound holds on the half-open subinterval `[t₁, t₂)`. -/
theorem le_quartic_root_of_integral_posPartCube_le_Ico {g : ℝ → ℝ} {t₁ t₂ L ε : ℝ}
    (ht : t₁ < t₂) (hL : 0 < L) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4)
    (hlip : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |g s - g u| ≤ L * |s - u|)
    (hint : ∫ s in t₁..t₂, Convex.posPartCube (g s) ≤ ε)
    {t : ℝ} (ht_mem : t ∈ Ico t₁ t₂) :
    g t ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) :=
  le_quartic_root_of_lowers hL (sub_pos.mpr ht) hε0 hε
    (fun h0 hh ↦ (quartic_integral_lower_bound_of_lipschitz_le_Ico ht hL ht_mem hlip h0 hh).trans
      hint)
    (fun hgt ↦ (quartic_integral_lower_bound_of_lipschitz_gt_Ico ht hL ht_mem hlip hgt).trans hint)

section VectorConstraints

variable {ι : Type*} [Fintype ι]

/-- Componentwise quartic pointwise bound on `[t₁, t₂]` from an integral bound on
`Dynamics.cubicConstraintAggregate c`. -/
theorem component_le_quartic_root_of_integral_cubicConstraintAggregate_le_Icc
    {c : ℝ → ι → ℝ} {t₁ t₂ L ε : ℝ} (m : ι)
    (ht : t₁ < t₂) (hL : 0 < L) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4)
    (hlip : ∀ s ∈ Icc t₁ t₂, ∀ u ∈ Icc t₁ t₂, |c s m - c u m| ≤ L * |s - u|)
    (hint_agg : IntervalIntegrable (cubicConstraintAggregate c) volume t₁ t₂)
    (hint : ∫ s in t₁..t₂, cubicConstraintAggregate c s ≤ ε)
    {t : ℝ} (ht_mem : t ∈ Icc t₁ t₂) :
    c t m ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) := by
  have hlip_Ico : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |c s m - c u m| ≤ L * |s - u| :=
    fun s hs u hu ↦ hlip s (Ico_subset_Icc_self hs) u (Ico_subset_Icc_self hu)
  have hint_m : IntervalIntegrable (fun s ↦ Convex.posPartCube (c s m)) volume t₁ t₂ :=
    intervalIntegrable_posPartCube_of_lipschitz_Ico ht hL.le hlip_Ico
  have hle_m : ∫ s in t₁..t₂, Convex.posPartCube (c s m) ≤ ε :=
    (intervalIntegral.integral_mono_on ht.le hint_m hint_agg
      fun s _ ↦ posPartCube_le_cubicConstraintAggregate c s m).trans hint
  exact le_quartic_root_of_integral_posPartCube_le_Icc ht hL hε0 hε hlip hle_m ht_mem

/-- Componentwise quartic pointwise bound on `[t₁, t₂)` from an integral bound on
`Dynamics.cubicConstraintAggregate c`. -/
theorem component_le_quartic_root_of_integral_cubicConstraintAggregate_le_Ico
    {c : ℝ → ι → ℝ} {t₁ t₂ L ε : ℝ} (m : ι)
    (ht : t₁ < t₂) (hL : 0 < L) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4)
    (hlip : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |c s m - c u m| ≤ L * |s - u|)
    (hint_agg : IntervalIntegrable (cubicConstraintAggregate c) volume t₁ t₂)
    (hint : ∫ s in t₁..t₂, cubicConstraintAggregate c s ≤ ε)
    {t : ℝ} (ht_mem : t ∈ Ico t₁ t₂) :
    c t m ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) := by
  have hint_m : IntervalIntegrable (fun s ↦ Convex.posPartCube (c s m)) volume t₁ t₂ :=
    intervalIntegrable_posPartCube_of_lipschitz_Ico ht hL.le hlip
  have hle_m : ∫ s in t₁..t₂, Convex.posPartCube (c s m) ≤ ε :=
    (intervalIntegral.integral_mono_on ht.le hint_m hint_agg
      fun s _ ↦ posPartCube_le_cubicConstraintAggregate c s m).trans hint
  exact le_quartic_root_of_integral_posPartCube_le_Ico ht hL hε0 hε hlip hle_m ht_mem

/-- Componentwise quartic pointwise bound on `[t₁, t₂] ⊆ [a, b]` from a piecewise-`C¹`
accumulation state bound `y t₂ - y t₁ ≤ ε`. -/
theorem component_le_quartic_root_of_accumulation_sub_le_Icc
    {c : ℝ → ι → ℝ} {y : ℝ → ℝ} {a b t₁ t₂ L ε : ℝ} (m : ι)
    (hab : a ≤ b) {F : Finset ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (cubicConstraintAggregate c t) t)
    (hint_agg : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht : t₁ < t₂)
    (hL : 0 < L) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4)
    (hlip : ∀ s ∈ Icc t₁ t₂, ∀ u ∈ Icc t₁ t₂, |c s m - c u m| ≤ L * |s - u|)
    (hy_le : y t₂ - y t₁ ≤ ε) {t : ℝ} (ht_mem : t ∈ Icc t₁ t₂) :
    c t m ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) := by
  have hsub := sub_constraintAccumulation_eq_integral_of_hasDerivAt_off_finset hab hy_cont hy0
    hy_deriv hint_agg ht₁ ht₂
  have hint_sub : IntervalIntegrable (cubicConstraintAggregate c) volume t₁ t₂ :=
    hint_agg.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₁) (uIcc_of_le hab ▸ ht₂))
  exact component_le_quartic_root_of_integral_cubicConstraintAggregate_le_Icc m ht hL hε0 hε hlip
    hint_sub (hsub ▸ hy_le) ht_mem

/-- Componentwise quartic pointwise bound on `[t₁, t₂) ⊆ [a, b]` from a piecewise-`C¹`
accumulation state bound `y t₂ - y t₁ ≤ ε`. -/
theorem component_le_quartic_root_of_accumulation_sub_le_Ico
    {c : ℝ → ι → ℝ} {y : ℝ → ℝ} {a b t₁ t₂ L ε : ℝ} (m : ι)
    (hab : a ≤ b) {F : Finset ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (cubicConstraintAggregate c t) t)
    (hint_agg : IntervalIntegrable (cubicConstraintAggregate c) volume a b)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht : t₁ < t₂)
    (hL : 0 < L) (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4)
    (hlip : ∀ s ∈ Ico t₁ t₂, ∀ u ∈ Ico t₁ t₂, |c s m - c u m| ≤ L * |s - u|)
    (hy_le : y t₂ - y t₁ ≤ ε) {t : ℝ} (ht_mem : t ∈ Ico t₁ t₂) :
    c t m ≤ (4 * ε * L) ^ ((1 : ℝ) / 4) := by
  have hsub := sub_constraintAccumulation_eq_integral_of_hasDerivAt_off_finset hab hy_cont hy0
    hy_deriv hint_agg ht₁ ht₂
  have hint_sub : IntervalIntegrable (cubicConstraintAggregate c) volume t₁ t₂ :=
    hint_agg.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₁) (uIcc_of_le hab ▸ ht₂))
  exact component_le_quartic_root_of_integral_cubicConstraintAggregate_le_Ico m ht hL hε0 hε hlip
    hint_sub (hsub ▸ hy_le) ht_mem

end VectorConstraints

end QuarticBounds

/-! ### 5. Exact attainment and refutation of cubic-root scaling -/

section Sharpness

/-- **Exact quartic attainment.** For `t₁ < t₂`, `L > 0`, and
`0 ≤ ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4`, the affine `L`-Lipschitz function
`g s = (4 * ε * L) ^ ((1 : ℝ) / 4) - L * (s - t₁)` attains `g t₁ = (4 * ε * L) ^ (1 / 4)` and
`∫ s in t₁..t₂, Convex.posPartCube (g s) = ε`. -/
theorem witness_quartic_pointwise_tight {t₁ t₂ L ε : ℝ} (ht : t₁ < t₂) (hL : 0 < L)
    (hε0 : 0 ≤ ε) (hε : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4) :
    let g : ℝ → ℝ := fun s ↦ (4 * ε * L) ^ ((1 : ℝ) / 4) - L * (s - t₁)
    (∀ s u : ℝ, |g s - g u| ≤ L * |s - u|) ∧ g t₁ = (4 * ε * L) ^ ((1 : ℝ) / 4) ∧
      ∫ s in t₁..t₂, Convex.posPartCube (g s) = ε := by
  intro g
  have hlip : ∀ s u : ℝ, |g s - g u| ≤ L * |s - u| := by
    intro s u
    have hdiff : g s - g u = -L * (s - u) := by dsimp only [g]; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos hL]
  have hgt₁ : g t₁ = (4 * ε * L) ^ ((1 : ℝ) / 4) := by dsimp only [g]; ring
  set M := (4 * ε * L) ^ ((1 : ℝ) / 4)
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hM4 : M ^ 4 = 4 * ε * L := by
    rw [← Real.rpow_natCast M 4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hML_le : M / L ≤ t₂ - t₁ := by
    have hpow4 : M ^ 4 ≤ (L * (t₂ - t₁)) ^ 4 := by
      rw [hM4]
      calc 4 * ε * L ≤ 4 * (L ^ 3 * (t₂ - t₁) ^ 4 / 4) * L := by gcongr
        _ = (L * (t₂ - t₁)) ^ 4 := by ring
    have hML : M ≤ L * (t₂ - t₁) :=
      le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hL.le (sub_nonneg.mpr ht.le)) hpow4
    exact (div_le_iff₀ hL).mpr (hML.trans_eq (mul_comm L (t₂ - t₁)))
  set c := t₁ + M / L
  have ht₁_le_c : t₁ ≤ c := by linarith [div_nonneg hM0 hL.le]
  have hc_le_t₂ : c ≤ t₂ := by linarith
  have hg_cont : Continuous (fun s ↦ Convex.posPartCube (g s)) :=
    Convex.contDiff_posPartCube.continuous.comp
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
  have hsplit : (∫ s in t₁..c, Convex.posPartCube (g s)) +
      (∫ s in c..t₂, Convex.posPartCube (g s)) = ∫ s in t₁..t₂, Convex.posPartCube (g s) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable t₁ c) (hg_cont.intervalIntegrable c t₂)
  have htail_zero : ∫ s in c..t₂, Convex.posPartCube (g s) = 0 := by
    rw [intervalIntegral.integral_of_le hc_le_t₂]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ Convex.posPartCube_of_nonpos ?_
    have hc_le_s : c ≤ s := hs.1.le
    have hML_le_s : M / L ≤ s - t₁ := by linarith
    have hM_le : M ≤ L * (s - t₁) := by
      have h1 := (div_le_iff₀ hL).mp hML_le_s
      linarith
    dsimp only [g]; linarith
  have hhead_eq : ∫ s in t₁..c, Convex.posPartCube (g s) = ε := by
    have hcongr : ∫ s in t₁..c, Convex.posPartCube (g s) =
        ∫ s in t₁..c, (M - L * (s - t₁)) ^ 3 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₁_le_c] at hs
      have hLs : L * (s - t₁) ≤ M := by
        have h1 : s - t₁ ≤ M / L := by linarith [hs.2]
        have h2 := mul_le_mul_of_nonneg_left h1 hL.le
        rw [mul_div_cancel₀ M hL.ne'] at h2
        exact h2
      exact Convex.posPartCube_of_nonneg (sub_nonneg.mpr hLs)
    have hshift : ∫ s in t₁..c, (M - L * (s - t₁)) ^ 3 =
        ∫ u in (0 : ℝ)..(M / L), (M - L * u) ^ 3 := by
      have hsub : ∀ s : ℝ, s - t₁ = s + (-t₁) := fun s ↦ sub_eq_add_neg s t₁
      simp_rw [hsub]
      rw [intervalIntegral.integral_comp_add_right (fun u ↦ (M - L * u) ^ 3) (-t₁)]
      simp [c]
    rw [hcongr, hshift]
    have htail := integral_linear_tail_cube (K := M) (d := M / L) hL
    rw [min_self, mul_div_cancel₀ M hL.ne', sub_self, max_self] at htail
    rw [htail, hM4]
    norm_num [zero_pow]
    field_simp [hL.ne']
  exact ⟨hlip, hgt₁, by linarith⟩

/-- **Refutation of `(4 * ε * ω) ^ (1 / 3)` pointwise bounds under cubic exterior penalties.**
For any `t₁ < t₂`, `L > 0`, and `ω > 0`, there exist `ε > 0` satisfying both
`ε ≤ (t₂ - t₁) ^ 3 / 4` and `ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4` and an `L`-Lipschitz function `g`
with `∫ s in t₁..t₂, [g s]+ ^ 3 = ε` yet `(4 * ε * ω) ^ ((1 : ℝ) / 3) < g t₁`. -/
theorem exists_integral_posPartCube_le_gt_cbrt {t₁ t₂ L ω : ℝ} (ht : t₁ < t₂)
    (hL : 0 < L) (hω : 0 < ω) :
    ∃ ε > 0, ε ≤ (t₂ - t₁) ^ 3 / 4 ∧ ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4 ∧
      ∃ g : ℝ → ℝ, (∀ s u : ℝ, |g s - g u| ≤ L * |s - u|) ∧
        ∫ s in t₁..t₂, Convex.posPartCube (g s) = ε ∧ (4 * ε * ω) ^ ((1 : ℝ) / 3) < g t₁ := by
  have hh0 : 0 < t₂ - t₁ := sub_pos.mpr ht
  set ε := min ((t₂ - t₁) ^ 3 / 4) (min (L ^ 3 * (t₂ - t₁) ^ 4 / 4) (L ^ 3 / (8 * ω ^ 4)))
  have hε_pos : 0 < ε := by positivity
  have hε_cub : ε ≤ (t₂ - t₁) ^ 3 / 4 := min_le_left _ _
  have hε_quar : ε ≤ L ^ 3 * (t₂ - t₁) ^ 4 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_cmp : ε ≤ L ^ 3 / (8 * ω ^ 4) := (min_le_right _ _).trans (min_le_right _ _)
  have hwitness := witness_quartic_pointwise_tight ht hL hε_pos.le hε_quar
  dsimp only at hwitness
  set g : ℝ → ℝ := fun s ↦ (4 * ε * L) ^ ((1 : ℝ) / 4) - L * (s - t₁)
  have h4ew_lt_L : 4 * ε * ω ^ 4 < L ^ 3 := by
    have h8 : 8 * ε * ω ^ 4 ≤ L ^ 3 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ω ^ 4)).mp hε_cmp
      linarith
    have h4pos : 0 < 4 * ε * ω ^ 4 := by positivity
    linarith
  have hpow12 : ((4 * ε * ω) ^ ((1 : ℝ) / 3)) ^ 12 < ((4 * ε * L) ^ ((1 : ℝ) / 4)) ^ 12 := by
    have h3 : ((4 * ε * ω) ^ ((1 : ℝ) / 3)) ^ 12 = (4 * ε * ω) ^ 4 := by
      rw [← Real.rpow_natCast ((4 * ε * ω) ^ ((1 : ℝ) / 3)) 12,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have h4 : ((4 * ε * L) ^ ((1 : ℝ) / 4)) ^ 12 = (4 * ε * L) ^ 3 := by
      rw [← Real.rpow_natCast ((4 * ε * L) ^ ((1 : ℝ) / 4)) 12,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h3, h4]
    calc (4 * ε * ω) ^ 4 = (4 * ε) ^ 3 * (4 * ε * ω ^ 4) := by ring
      _ < (4 * ε) ^ 3 * L ^ 3 := mul_lt_mul_of_pos_left h4ew_lt_L (by positivity)
      _ = (4 * ε * L) ^ 3 := by ring
  have hlt : (4 * ε * ω) ^ ((1 : ℝ) / 3) < (4 * ε * L) ^ ((1 : ℝ) / 4) :=
    lt_of_pow_lt_pow_left₀ 12 (Real.rpow_nonneg (by positivity) _) hpow12
  have hfinal : (4 * ε * ω) ^ ((1 : ℝ) / 3) < g t₁ :=
    lt_of_lt_of_eq hlt hwitness.2.1.symm
  exact ⟨ε, hε_pos, hε_cub, hε_quar, g, hwitness.1, hwitness.2.2, hfinal⟩

end Sharpness

end Dynamics
