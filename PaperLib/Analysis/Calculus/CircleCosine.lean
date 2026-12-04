/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Circle $C^2$ Cosine-Type Potentials and Quantitative Normalization

Intrinsic calculus on the unit circle `UnitAddCircle = ℝ / ℤ` (`liftPeriodic`, `circleDeriv`,
`circleDeriv2`, `c2Norm`), $C^2$ cosine-type potentials (`IsCosineTypeC2`), quantitative and
normalized cosine-type potentials (`IsQuantitativeCosineType`, `IsNormalizedCosineType`),
positive rescaling normalization, and concrete examples.

## Main declarations

* `Analysis.Morse.liftPeriodic`, `Analysis.Morse.circleDeriv`, `Analysis.Morse.circleDeriv2`,
  `Analysis.Morse.c2Norm`: periodic lifts, circle derivatives, and $C^2$ supremum norm on
  `UnitAddCircle`.
* `Analysis.Morse.IsCosineTypeC2`, `Analysis.Morse.IsQuantitativeCosineType`,
  `Analysis.Morse.IsNormalizedCosineType`,
  `Analysis.Morse.IsCosineTypeC2.exists_pos_scale_quantitative`,
  `Analysis.Morse.IsCosineTypeC2.exists_pos_scale_normalized`: cosine-type potentials on
  `UnitAddCircle` and positive rescaling to quantitative bounds.
* `Analysis.Morse.cosPotential`, `Analysis.Morse.isCosineTypeC2_cosPotential`,
  `Analysis.Morse.not_isCosineTypeC2_zero`: concrete examples.
-/

public section

noncomputable section

namespace Analysis.Morse

open Set

/-! ### 1. Circle Derivatives and $C^2$ Supremum Norm -/

/-- Periodic lift of a function `v : UnitAddCircle → ℝ` to `ℝ`. -/
@[expose]
def liftPeriodic (v : UnitAddCircle → ℝ) (θ : ℝ) : ℝ :=
  v (θ : UnitAddCircle)

@[simp]
theorem liftPeriodic_apply (v : UnitAddCircle → ℝ) (θ : ℝ) :
    liftPeriodic v θ = v (θ : UnitAddCircle) :=
  rfl

theorem liftPeriodic_periodic (v : UnitAddCircle → ℝ) :
    Function.Periodic (liftPeriodic v) 1 := fun θ ↦ by
  simp [liftPeriodic]

/-- Intrinsic first derivative of `v : UnitAddCircle → ℝ` at `θ : UnitAddCircle`. -/
def circleDeriv (v : UnitAddCircle → ℝ) (θ : UnitAddCircle) : ℝ :=
  Quotient.liftOn θ (fun t ↦ deriv (liftPeriodic v) t) (fun a b hab ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hper : Function.Periodic (deriv (liftPeriodic v)) (1 : ℝ) :=
      (liftPeriodic_periodic v).deriv
    have hshift : b = a + (k : ℤ) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one]
      have : (k : ℝ) = -a + b := by simpa using hk
      linarith
    rw [hshift]
    exact (hper.zsmul k a).symm)

theorem circleDeriv_def (v : UnitAddCircle → ℝ) (θ : UnitAddCircle) :
    circleDeriv v θ = Quotient.liftOn θ (fun t ↦ deriv (liftPeriodic v) t) (fun a b hab ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hper : Function.Periodic (deriv (liftPeriodic v)) (1 : ℝ) :=
        (liftPeriodic_periodic v).deriv
      have hshift : b = a + (k : ℤ) • (1 : ℝ) := by
        rw [zsmul_eq_mul, mul_one]
        have : (k : ℝ) = -a + b := by simpa using hk
        linarith
      rw [hshift]
      exact (hper.zsmul k a).symm) := by
  unfold circleDeriv
  rfl

@[simp]
theorem circleDeriv_coe (v : UnitAddCircle → ℝ) (t : ℝ) :
    circleDeriv v (t : UnitAddCircle) = deriv (liftPeriodic v) t := by
  unfold circleDeriv
  rfl

/-- Intrinsic second derivative of `v : UnitAddCircle → ℝ` at `θ : UnitAddCircle`. -/
def circleDeriv2 (v : UnitAddCircle → ℝ) (θ : UnitAddCircle) : ℝ :=
  Quotient.liftOn θ (fun t ↦ iteratedDeriv 2 (liftPeriodic v) t) (fun a b hab ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hper : Function.Periodic (iteratedDeriv 2 (liftPeriodic v)) (1 : ℝ) :=
      (liftPeriodic_periodic v).iteratedDeriv 2
    have hshift : b = a + (k : ℤ) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one]
      have : (k : ℝ) = -a + b := by simpa using hk
      linarith
    rw [hshift]
    exact (hper.zsmul k a).symm)

theorem circleDeriv2_def (v : UnitAddCircle → ℝ) (θ : UnitAddCircle) :
    circleDeriv2 v θ =
      Quotient.liftOn θ (fun t ↦ iteratedDeriv 2 (liftPeriodic v) t) (fun a b hab ↦ by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
        have hper : Function.Periodic (iteratedDeriv 2 (liftPeriodic v)) (1 : ℝ) :=
          (liftPeriodic_periodic v).iteratedDeriv 2
        have hshift : b = a + (k : ℤ) • (1 : ℝ) := by
          rw [zsmul_eq_mul, mul_one]
          have : (k : ℝ) = -a + b := by simpa using hk
          linarith
        rw [hshift]
        exact (hper.zsmul k a).symm) := by
  unfold circleDeriv2
  rfl

@[simp]
theorem circleDeriv2_coe (v : UnitAddCircle → ℝ) (t : ℝ) :
    circleDeriv2 v (t : UnitAddCircle) = iteratedDeriv 2 (liftPeriodic v) t := by
  unfold circleDeriv2
  rfl

/-- $C^2$ supremum norm on `UnitAddCircle`:
`sup_{θ ∈ ℝ/ℤ} max |v θ| (max |v' θ| |v'' θ|)`. -/
def c2Norm (v : UnitAddCircle → ℝ) : ℝ :=
  ⨆ θ : UnitAddCircle, max |v θ| (max |circleDeriv v θ| |circleDeriv2 v θ|)

theorem c2Norm_def (v : UnitAddCircle → ℝ) :
    c2Norm v = ⨆ θ : UnitAddCircle, max |v θ| (max |circleDeriv v θ| |circleDeriv2 v θ|) := by
  unfold c2Norm
  rfl

private lemma continuous_unitAddCircle {g : UnitAddCircle → ℝ}
    (hg : Continuous (fun t : ℝ ↦ g (t : UnitAddCircle))) : Continuous g :=
  continuous_coinduced_dom.mpr hg

theorem abs_le_c2Norm {v : UnitAddCircle → ℝ} (hv : ContDiff ℝ 2 (liftPeriodic v))
    (θ : UnitAddCircle) :
    |v θ| ≤ c2Norm v ∧ |circleDeriv v θ| ≤ c2Norm v ∧ |circleDeriv2 v θ| ≤ c2Norm v := by
  let g : UnitAddCircle → ℝ := fun x ↦ max |v x| (max |circleDeriv v x| |circleDeriv2 v x|)
  have hg_cont : Continuous g := by
    have hv0 : Continuous v := continuous_unitAddCircle hv.continuous
    have hv1 : Continuous (circleDeriv v) := continuous_unitAddCircle (by
      simpa only [circleDeriv_coe] using hv.continuous_deriv (by norm_num))
    have hv2 : Continuous (circleDeriv2 v) := continuous_unitAddCircle (by
      simpa only [circleDeriv2_coe] using hv.continuous_iteratedDeriv 2 le_rfl)
    exact hv0.abs.max (hv1.abs.max hv2.abs)
  have hbdd : BddAbove (range g) := (isCompact_range hg_cont).bddAbove
  have hle : g θ ≤ c2Norm v := by
    rw [c2Norm_def]
    exact le_ciSup hbdd θ
  refine ⟨(le_max_left _ _).trans hle,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hle,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hle⟩

/-! ### 2. $C^2$ Cosine-Type Potentials and Positive Rescaling Normalization -/

/-- Cosine-type $C^2$ circle potential (`v ∈ C^2(𝕋; ℝ)` with exactly two nondegenerate critical
points `θ_M` and `θ_m`, global maximum at `θ_M` and global minimum at `θ_m`). -/
@[expose]
def IsCosineTypeC2 (v : UnitAddCircle → ℝ) : Prop :=
  ContDiff ℝ 2 (liftPeriodic v) ∧
    ∃ θ_M θ_m : UnitAddCircle,
      θ_M ≠ θ_m ∧
      (∀ θ : UnitAddCircle, v θ ≤ v θ_M) ∧
      (∀ θ : UnitAddCircle, v θ_m ≤ v θ) ∧
      (∀ θ : UnitAddCircle, circleDeriv v θ = 0 ↔ θ = θ_M ∨ θ = θ_m) ∧
      circleDeriv2 v θ_M ≠ 0 ∧
      circleDeriv2 v θ_m ≠ 0

theorem isCosineTypeC2_def (v : UnitAddCircle → ℝ) :
    IsCosineTypeC2 v =
      (ContDiff ℝ 2 (liftPeriodic v) ∧
        ∃ θ_M θ_m : UnitAddCircle,
          θ_M ≠ θ_m ∧
          (∀ θ : UnitAddCircle, v θ ≤ v θ_M) ∧
          (∀ θ : UnitAddCircle, v θ_m ≤ v θ) ∧
          (∀ θ : UnitAddCircle, circleDeriv v θ = 0 ↔ θ = θ_M ∨ θ = θ_m) ∧
          circleDeriv2 v θ_M ≠ 0 ∧
          circleDeriv2 v θ_m ≠ 0) :=
  rfl

theorem isCosineTypeC2_iff (v : UnitAddCircle → ℝ) :
    IsCosineTypeC2 v ↔
      ContDiff ℝ 2 (liftPeriodic v) ∧
        ∃ θ_M θ_m : UnitAddCircle,
          θ_M ≠ θ_m ∧
          (∀ θ : UnitAddCircle, v θ ≤ v θ_M) ∧
          (∀ θ : UnitAddCircle, v θ_m ≤ v θ) ∧
          (∀ θ : UnitAddCircle, circleDeriv v θ = 0 ↔ θ = θ_M ∨ θ = θ_m) ∧
          circleDeriv2 v θ_M ≠ 0 ∧
          circleDeriv2 v θ_m ≠ 0 :=
  Iff.rfl

/-- Normalized cosine-type $C^2$ circle potential:
there exists `0 < a < dist θ_M θ_m / 10` such that `3 < |circleDeriv2 v θ|` within distance `a` of
`{θ_M, θ_m}`, and `3 < |circleDeriv v θ|` outside distance `a` of `{θ_M, θ_m}`. -/
@[expose]
def IsNormalizedCosineType (v : UnitAddCircle → ℝ) : Prop :=
  ContDiff ℝ 2 (liftPeriodic v) ∧
    ∃ θ_M θ_m : UnitAddCircle, ∃ a : ℝ,
      θ_M ≠ θ_m ∧
      0 < a ∧ a < dist θ_M θ_m / 10 ∧
      (∀ θ : UnitAddCircle, v θ ≤ v θ_M) ∧
      (∀ θ : UnitAddCircle, v θ_m ≤ v θ) ∧
      (∀ θ : UnitAddCircle, circleDeriv v θ = 0 ↔ θ = θ_M ∨ θ = θ_m) ∧
      (∀ θ : UnitAddCircle, dist θ θ_M < a ∨ dist θ θ_m < a → 3 < |circleDeriv2 v θ|) ∧
      (∀ θ : UnitAddCircle, a ≤ dist θ θ_M → a ≤ dist θ θ_m → 3 < |circleDeriv v θ|)

theorem isNormalizedCosineType_def (v : UnitAddCircle → ℝ) :
    IsNormalizedCosineType v =
      (ContDiff ℝ 2 (liftPeriodic v) ∧
        ∃ θ_M θ_m : UnitAddCircle, ∃ a : ℝ,
          θ_M ≠ θ_m ∧
          0 < a ∧ a < dist θ_M θ_m / 10 ∧
          (∀ θ : UnitAddCircle, v θ ≤ v θ_M) ∧
          (∀ θ : UnitAddCircle, v θ_m ≤ v θ) ∧
          (∀ θ : UnitAddCircle, circleDeriv v θ = 0 ↔ θ = θ_M ∨ θ = θ_m) ∧
          (∀ θ : UnitAddCircle, dist θ θ_M < a ∨ dist θ θ_m < a → 3 < |circleDeriv2 v θ|) ∧
          (∀ θ : UnitAddCircle, a ≤ dist θ θ_M → a ≤ dist θ θ_m → 3 < |circleDeriv v θ|)) :=
  rfl

@[simp]
theorem isNormalizedCosineType_iff (v : UnitAddCircle → ℝ) :
    IsNormalizedCosineType v ↔
      ContDiff ℝ 2 (liftPeriodic v) ∧
        ∃ θ_M θ_m : UnitAddCircle, ∃ a : ℝ,
          θ_M ≠ θ_m ∧
          0 < a ∧ a < dist θ_M θ_m / 10 ∧
          (∀ θ : UnitAddCircle, v θ ≤ v θ_M) ∧
          (∀ θ : UnitAddCircle, v θ_m ≤ v θ) ∧
          (∀ θ : UnitAddCircle, circleDeriv v θ = 0 ↔ θ = θ_M ∨ θ = θ_m) ∧
          (∀ θ : UnitAddCircle, dist θ θ_M < a ∨ dist θ θ_m < a → 3 < |circleDeriv2 v θ|) ∧
          (∀ θ : UnitAddCircle, a ≤ dist θ θ_M → a ≤ dist θ θ_m → 3 < |circleDeriv v θ|) :=
  Iff.rfl

/-- **Positive Rescaling Normalization**:
Every `IsCosineTypeC2` potential `v` admits a positive constant `κ > 0` such that `fun θ ↦ κ * v θ`
satisfies `IsNormalizedCosineType`. -/
theorem IsCosineTypeC2.exists_pos_scale_normalized {v : UnitAddCircle → ℝ}
    (hv : IsCosineTypeC2 v) :
    ∃ κ : ℝ, 0 < κ ∧ IsNormalizedCosineType (fun θ ↦ κ * v θ) := by
  rcases hv with ⟨hC2, θ_M, θ_m, hne, hmax, hmin, hcrit, h2M, h2m⟩
  have hcont2 : Continuous (circleDeriv2 v) := continuous_unitAddCircle (by
    simpa only [circleDeriv2_coe] using hC2.continuous_iteratedDeriv 2 le_rfl)
  have hcont1 : Continuous (circleDeriv v) := continuous_unitAddCircle (by
    simpa only [circleDeriv_coe] using hC2.continuous_deriv (by norm_num))
  have hcM : 0 < |circleDeriv2 v θ_M| := abs_pos.mpr h2M
  have hcm : 0 < |circleDeriv2 v θ_m| := abs_pos.mpr h2m
  obtain ⟨rM, hrM, hballM⟩ :=
    Metric.continuousAt_iff.mp (hcont2.abs.continuousAt (x := θ_M))
      (|circleDeriv2 v θ_M| / 2) (half_pos hcM)
  obtain ⟨rm, hrm, hballm⟩ :=
    Metric.continuousAt_iff.mp (hcont2.abs.continuousAt (x := θ_m))
      (|circleDeriv2 v θ_m| / 2) (half_pos hcm)
  have hdist_pos : 0 < dist θ_M θ_m := dist_pos.mpr hne
  set a := min (min rM rm) (dist θ_M θ_m / 20)
  have ha_pos : 0 < a := lt_min (lt_min hrM hrm) (by linarith)
  have ha_lt_dist : a < dist θ_M θ_m / 10 :=
    (min_le_right _ _).trans_lt (by linarith)
  let K : Set UnitAddCircle := {θ : UnitAddCircle | a ≤ dist θ θ_M ∧ a ≤ dist θ θ_m}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hc_low : ∃ c₁ > 0, ∀ θ ∈ K, c₁ ≤ |circleDeriv v θ| := by
    rcases K.eq_empty_or_nonempty with hEmp | hNe
    · refine ⟨1, zero_lt_one, fun θ hθ ↦ ?_⟩
      rw [hEmp] at hθ
      exact False.elim hθ
    · obtain ⟨θ₀, hθ₀K, hθ₀_min⟩ := hK_compact.exists_isMinOn hNe hcont1.abs.continuousOn
      have hne0 : circleDeriv v θ₀ ≠ 0 := by
        intro hz
        rcases (hcrit θ₀).mp hz with rfl | rfl
        · linarith [hθ₀K.1, dist_self θ₀]
        · linarith [hθ₀K.2, dist_self θ₀]
      exact ⟨|circleDeriv v θ₀|, abs_pos.mpr hne0, fun θ hθ ↦ hθ₀_min hθ⟩
  obtain ⟨c₁, hc₁, hc₁_le⟩ := hc_low
  set c₂ := min (|circleDeriv2 v θ_M| / 2) (|circleDeriv2 v θ_m| / 2)
  have hc₂ : 0 < c₂ := lt_min (half_pos hcM) (half_pos hcm)
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  set κ := 4 / c
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, ?_, θ_M, θ_m, a, hne, ha_pos, ha_lt_dist, ?_, ?_, ?_, ?_, ?_⟩
  · have hlift : liftPeriodic (fun θ ↦ κ * v θ) = fun t ↦ κ * liftPeriodic v t := rfl
    rw [hlift]
    exact hC2.const_smul κ
  · intro θ
    exact mul_le_mul_of_nonneg_left (hmax θ) hκ.le
  · intro θ
    exact mul_le_mul_of_nonneg_left (hmin θ) hκ.le
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hd : deriv (liftPeriodic (fun x ↦ κ * v x)) t = κ * deriv (liftPeriodic v) t := by
      change deriv (fun s ↦ κ * liftPeriodic v s) t = κ * deriv (liftPeriodic v) t
      exact deriv_const_mul κ (hC2.differentiable (by norm_num) t)
    simp only [circleDeriv_coe, hd, mul_eq_zero, hκ.ne', false_or]
    exact hcrit (t : UnitAddCircle)
  · intro θ hnear
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hd2 : iteratedDeriv 2 (liftPeriodic (fun x ↦ κ * v x)) t =
        κ * iteratedDeriv 2 (liftPeriodic v) t := by
      change iteratedDeriv 2 (fun s ↦ κ * liftPeriodic v s) t =
        κ * iteratedDeriv 2 (liftPeriodic v) t
      rw [iteratedDeriv_const_mul_field]
    simp only [circleDeriv2_coe, hd2, abs_mul, abs_of_pos hκ]
    have hlow2 : c₂ ≤ |circleDeriv2 v (t : UnitAddCircle)| := by
      rcases hnear with hM | hm
      · have hdist : dist (t : UnitAddCircle) θ_M < rM :=
          hM.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h1 := hballM hdist
        rw [Real.dist_eq] at h1
        have h2 : |circleDeriv2 v θ_M| / 2 ≤ |circleDeriv2 v (t : UnitAddCircle)| := by
          linarith [(abs_sub_lt_iff.mp h1).2]
        exact (min_le_left _ _).trans h2
      · have hdist : dist (t : UnitAddCircle) θ_m < rm :=
          hm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have h1 := hballm hdist
        rw [Real.dist_eq] at h1
        have h2 : |circleDeriv2 v θ_m| / 2 ≤ |circleDeriv2 v (t : UnitAddCircle)| := by
          linarith [(abs_sub_lt_iff.mp h1).2]
        exact (min_le_right _ _).trans h2
    rw [circleDeriv2_coe] at hlow2
    have hc_le : c ≤ |iteratedDeriv 2 (liftPeriodic v) t| := (min_le_right _ _).trans hlow2
    have hmul : κ * c ≤ κ * |iteratedDeriv 2 (liftPeriodic v) t| :=
      mul_le_mul_of_nonneg_left hc_le hκ.le
    have hκc : κ * c = 4 := by dsimp [κ]; field_simp [hc.ne']
    linarith
  · intro θ hM hm
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hd1 : deriv (liftPeriodic (fun x ↦ κ * v x)) t = κ * deriv (liftPeriodic v) t := by
      change deriv (fun s ↦ κ * liftPeriodic v s) t = κ * deriv (liftPeriodic v) t
      exact deriv_const_mul κ (hC2.differentiable (by norm_num) t)
    simp only [circleDeriv_coe, hd1, abs_mul, abs_of_pos hκ]
    have h_le : c₁ ≤ |circleDeriv v (t : UnitAddCircle)| := hc₁_le _ ⟨hM, hm⟩
    rw [circleDeriv_coe] at h_le
    have hc_le : c ≤ |deriv (liftPeriodic v) t| := (min_le_left _ _).trans h_le
    have hmul : κ * c ≤ κ * |deriv (liftPeriodic v) t| :=
      mul_le_mul_of_nonneg_left hc_le hκ.le
    have hκc : κ * c = 4 := by dsimp [κ]; field_simp [hc.ne']
    linarith

/-! ### 3. Concrete Positive and Negative Witnesses -/

/-- Standard $C^2$ cosine potential `cos(2π θ)` on `UnitAddCircle`. -/
def cosPotential (θ : UnitAddCircle) : ℝ :=
  Quotient.liftOn θ (fun t ↦ Real.cos (2 * Real.pi * t)) (fun a b hab ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hsub : b = a + k := by
      have : (k : ℝ) = -a + b := by simpa using hk
      linarith
    rw [hsub]
    have hper : Real.cos (2 * Real.pi * (a + k)) =
        Real.cos (2 * Real.pi * a + k * (2 * Real.pi)) := by
      ring_nf
    rw [hper, Real.cos_add_int_mul_two_pi])

@[simp]
theorem cosPotential_coe (t : ℝ) :
    cosPotential (t : UnitAddCircle) = Real.cos (2 * Real.pi * t) := by
  unfold cosPotential
  rfl

/-- Positive witness: `cosPotential` satisfies `IsCosineTypeC2` on `UnitAddCircle` with maximum
at `0` and minimum at `1/2` (proved under standard Lean axioms only). -/
theorem isCosineTypeC2_cosPotential : IsCosineTypeC2 cosPotential := by
  have hlift : liftPeriodic cosPotential = fun t ↦ Real.cos (2 * Real.pi * t) := by
    ext t
    simp [liftPeriodic]
  refine ⟨?_, ((0 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlift]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · intro heq
    have hmem := QuotientAddGroup.eq.mp heq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have h1 : (k : ℝ) = 1 / 2 := by
      have hk' : (k : ℝ) = -0 + 1 / 2 := by simpa [zsmul_eq_mul] using hk
      linarith
    have hlt : k < 1 := Int.cast_lt.mp (by rw [h1]; norm_num)
    have hgt : 0 < k := Int.cast_lt.mp (by rw [h1]; norm_num)
    omega
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [cosPotential_coe, cosPotential_coe]
    have h0 : Real.cos (2 * Real.pi * (0 : ℝ)) = 1 := by simp
    rw [h0]
    exact Real.cos_le_one _
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [cosPotential_coe, cosPotential_coe]
    have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    rw [hcos]
    exact Real.neg_one_le_cos _
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hd : deriv (liftPeriodic cosPotential) t = -2 * Real.pi * Real.sin (2 * Real.pi * t) := by
      rw [hlift]
      have h1 := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi))
      have hd1 : deriv (fun s ↦ Real.cos (2 * Real.pi * s)) t =
          -Real.sin (2 * Real.pi * t) * (2 * Real.pi * 1) := h1.deriv
      rw [hd1]
      ring
    rw [circleDeriv_coe, hd]
    have hmul : -2 * Real.pi * Real.sin (2 * Real.pi * t) = 0 ↔ Real.sin (2 * Real.pi * t) = 0 := by
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · norm_num at h3
          · exact absurd h4 Real.pi_ne_zero
        · exact h2
      · intro h
        rw [h, mul_zero]
    rw [hmul, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2t : 2 * t = k := by
        have hpi : Real.pi * (2 * t) = Real.pi * k := by linarith
        exact mul_left_cancel₀ Real.pi_ne_zero hpi
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have ht : t = m := by push_cast at h2t; linarith
        subst ht
        exact QuotientAddGroup.eq.mpr ⟨-m, by simp⟩
      · right
        have ht : t - 1 / 2 = m := by push_cast at h2t; linarith
        refine QuotientAddGroup.eq.mpr ⟨-m, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
        linarith
    · rintro (heq | heq)
      · obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
        refine ⟨-2 * k, ?_⟩
        have ht : t = -k := by
          have hk' : (k : ℝ) = -t := by simpa [zsmul_eq_mul] using hk
          linarith
        rw [ht]
        push_cast
        ring
      · obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
        refine ⟨1 - 2 * k, ?_⟩
        have ht : t = 1 / 2 - k := by
          have hk' : (k : ℝ) = -t + 1 / 2 := by simpa [zsmul_eq_mul] using hk
          linarith
        rw [ht]
        push_cast
        ring
  · have hd2 : circleDeriv2 cosPotential ((0 : ℝ) : UnitAddCircle) = -4 * Real.pi ^ 2 := by
      rw [circleDeriv2_coe, iteratedDeriv_succ, iteratedDeriv_one, hlift]
      have hd1 : deriv (fun s ↦ Real.cos (2 * Real.pi * s)) =
          fun s ↦ -2 * Real.pi * Real.sin (2 * Real.pi * s) := by
        ext s
        have h1 := (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
          ((hasDerivAt_id s).const_mul (2 * Real.pi))
        have h1' : deriv (fun x ↦ Real.cos (2 * Real.pi * x)) s =
            -Real.sin (2 * Real.pi * s) * (2 * Real.pi * 1) := h1.deriv
        rw [h1']
        ring
      rw [hd1]
      have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))).const_mul (-2 * Real.pi)
      have h2' : deriv (fun s ↦ -2 * Real.pi * Real.sin (2 * Real.pi * s)) 0 =
          -2 * Real.pi * (Real.cos (2 * Real.pi * 0) * (2 * Real.pi * 1)) := h2.deriv
      rw [h2']
      simp; ring
    rw [hd2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)
  · have hd2 : circleDeriv2 cosPotential (((1 / 2 : ℝ) : UnitAddCircle)) = 4 * Real.pi ^ 2 := by
      rw [circleDeriv2_coe, iteratedDeriv_succ, iteratedDeriv_one, hlift]
      have hd1 : deriv (fun s ↦ Real.cos (2 * Real.pi * s)) =
          fun s ↦ -2 * Real.pi * Real.sin (2 * Real.pi * s) := by
        ext s
        have h1 := (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
          ((hasDerivAt_id s).const_mul (2 * Real.pi))
        have h1' : deriv (fun x ↦ Real.cos (2 * Real.pi * x)) s =
            -Real.sin (2 * Real.pi * s) * (2 * Real.pi * 1) := h1.deriv
        rw [h1']
        ring
      rw [hd1]
      have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * (1 / 2 : ℝ))).comp (1 / 2 : ℝ)
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi))).const_mul (-2 * Real.pi)
      have h2' : deriv (fun s ↦ -2 * Real.pi * Real.sin (2 * Real.pi * s)) (1 / 2) =
          -2 * Real.pi * (Real.cos (2 * Real.pi * (1 / 2)) * (2 * Real.pi * 1)) := h2.deriv
      rw [h2', show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      ring
    rw [hd2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)

/-- Negative witness: the constant zero function on `UnitAddCircle` is not `IsCosineTypeC2`. -/
theorem not_isCosineTypeC2_zero : ¬ IsCosineTypeC2 (fun _ : UnitAddCircle ↦ 0) := by
  rintro ⟨_, θ_M, _, _, _, _, _, h2M, _⟩
  have hzero : circleDeriv2 (fun _ : UnitAddCircle ↦ 0) θ_M = 0 := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ_M
    rw [circleDeriv2_coe]
    have hlift : liftPeriodic (fun _ : UnitAddCircle ↦ (0 : ℝ)) = fun _ ↦ 0 := rfl
    rw [hlift]
    simp
  exact h2M hzero

end Analysis.Morse

end
end
