/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Minkowski Gauges, Continuous Seminorms, and Balanced Convex Neighborhoods

Minkowski functionals on linear spans of nonempty balanced convex sets over `[RCLike 𝕜]`,
sandwich and unit-ball identities for arbitrary `[RCLike 𝕜]` seminorms, continuity criteria for
seminorms over nontrivially normed fields, and canonical bijections between continuous seminorms
and open or closed balanced convex neighborhoods of `0`.

## Main declarations

- `Absorbent.of_rclike`, `Balanced.absorbent_rclike_iff_real`: restriction of absorption from
  `[RCLike 𝕜]` to `ℝ` and equivalence for `𝕜`-balanced sets.
- `Balanced.absorbent_preimage_span`, `gaugeSeminormOnSpan`, `gaugeSeminormOnSpan_def`,
  `gaugeSeminormOnSpan_apply`, `gaugeSeminormOnSpan_eq_sInf`,
  `gaugeSeminormOnSpan_eq_comp_of_absorbent`: Minkowski gauge seminorm on `Submodule.span 𝕜 A` for
  any nonempty `𝕜`-balanced `ℝ`-convex set `A`.
- `Seminorm.gauge_eq_self_of_ball_subset_of_subset_closedBall`, `Seminorm.gauge_ball_rclike`,
  `Seminorm.gauge_closedBall_rclike`, `gaugeSeminorm_ball_subset_and_subset_closedBall`,
  `continuous_gaugeSeminorm`, `gaugeSeminorm_ball_eq_interior`,
  `gaugeSeminorm_closedBall_eq_closure`, `gaugeSeminorm_closedBall_one`: gauge-ball sandwich
  identities, continuity, and interior/closure descriptions of unit balls.
- `Seminorm.continuous_tfae`, `Seminorm.continuous_iff_setOf_lt_one_mem_nhds`,
  `Seminorm.continuous_iff_setOf_le_one_mem_nhds`,
  `Seminorm.continuous_iff_isOpen_setOf_lt_one`: seven-way continuity characterization for
  seminorms over a nontrivially normed field.
- `continuousSeminormEquivOpenBalancedConvexNhds`,
  `continuousSeminormEquivOpenBalancedConvexNhds_def`,
  `continuousSeminormEquivOpenBalancedConvexNhds_apply_coe`,
  `continuousSeminormEquivOpenBalancedConvexNhds_symm_apply_apply`,
  `continuousSeminormEquivClosedBalancedConvexNhds`,
  `continuousSeminormEquivClosedBalancedConvexNhds_def`,
  `continuousSeminormEquivClosedBalancedConvexNhds_apply_coe`,
  `continuousSeminormEquivClosedBalancedConvexNhds_symm_apply_apply`: canonical bijections
  between continuous `𝕜`-seminorms and open or closed `𝕜`-balanced `ℝ`-convex neighborhoods of
  `0`.
- `axisDiskℂ`, `axisDiskℂ_def`, `mem_axisDiskℂ`, `balanced_axisDiskℂ`, `convex_axisDiskℂ`,
  `nonempty_axisDiskℂ`, `not_absorbent_axisDiskℂ`, `gaugeSeminormOnSpan_axisDiskℂ_apply`:
  non-absorbing complex disk witness in `EuclideanSpace ℂ (Fin 2)` and its Minkowski gauge on its
  1D complex span.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

section RCLikeAbsorbentAndSpan

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- A `𝕜`-absorbent subset of a vector space over `[RCLike 𝕜]` is `ℝ`-absorbent. -/
theorem Absorbent.of_rclike {A : Set E} (h : Absorbent 𝕜 A) : Absorbent ℝ A := by
  intro x
  rcases (h x).exists_pos with ⟨r, _, hr⟩
  refine Absorbs.of_norm ⟨r, fun a ha ↦ ?_⟩
  rw [← smul_one_smul 𝕜 a A]
  exact hr (a • (1 : 𝕜)) (by simpa [norm_smul] using ha)

/-- For a `𝕜`-balanced subset over `[RCLike 𝕜]`, `𝕜`-absorption is equivalent to `ℝ`-absorption. -/
theorem Balanced.absorbent_rclike_iff_real {A : Set E} (hbal : Balanced 𝕜 A) :
    Absorbent 𝕜 A ↔ Absorbent ℝ A := by
  refine ⟨Absorbent.of_rclike, fun h x ↦ ?_⟩
  rcases (h x).exists_pos with ⟨r, hr, hrx⟩
  refine Absorbs.of_norm ⟨r, fun c hc ↦ ?_⟩
  have hx : {x} ⊆ (r • (1 : 𝕜)) • A := by
    rw [smul_one_smul]
    exact hrx r (by rw [Real.norm_of_nonneg hr.le])
  exact hx.trans <| hbal.smul_mono (by simpa [norm_smul, Real.norm_of_nonneg hr.le] using hc)

private lemma exists_pos_mem_smul_of_mem_span_rclike {A : Set E} (hbal : Balanced 𝕜 A)
    (hconv : Convex ℝ A) (hne : A.Nonempty) {v : E} (hv : v ∈ Submodule.span 𝕜 A) :
    ∃ R : ℝ, 0 < R ∧ v ∈ R • A := by
  have h0 : (0 : E) ∈ A := hbal.zero_mem hne
  induction hv using Submodule.span_induction with
  | mem a ha => exact ⟨1, one_pos, ⟨a, ha, one_smul ℝ a⟩⟩
  | zero => exact ⟨1, one_pos, ⟨0, h0, smul_zero (1 : ℝ)⟩⟩
  | add _ _ _ _ ihu ihv =>
    rcases ihu with ⟨R₁, hR₁, hu⟩
    rcases ihv with ⟨R₂, hR₂, hv⟩
    exact ⟨R₁ + R₂, add_pos hR₁ hR₂, hconv.add_smul hR₁.le hR₂.le ▸ add_mem_add hu hv⟩
  | smul c _ _ ihu =>
    rcases ihu with ⟨R, hR, a, ha, rfl⟩
    refine ⟨(‖c‖ + 1) * R, mul_pos (by positivity) hR, ?_⟩
    rw [← smul_one_smul 𝕜 ((‖c‖ + 1) * R) A]
    have hnorm : ‖c * (R • (1 : 𝕜))‖ ≤ ‖((‖c‖ + 1) * R) • (1 : 𝕜)‖ := by
      rw [norm_mul, norm_smul, norm_smul, norm_one, mul_one, mul_one,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le
    refine hbal.smul_mono hnorm ⟨a, ha, ?_⟩
    dsimp only
    rw [mul_smul, smul_one_smul]

/-- The preimage of a nonempty `𝕜`-balanced `ℝ`-convex set `A` in its `𝕜`-linear span is
`ℝ`-absorbent. -/
theorem Balanced.absorbent_preimage_span {A : Set E} (hbal : Balanced 𝕜 A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) : Absorbent ℝ ((Submodule.span 𝕜 A).subtype ⁻¹' A) := by
  intro x
  rcases exists_pos_mem_smul_of_mem_span_rclike hbal hconv hne x.2 with ⟨R, hR, a, ha, hxa⟩
  have hbal_sub : Balanced 𝕜 ((Submodule.span 𝕜 A).subtype ⁻¹' A) :=
    hbal.mulActionHom_preimage (Submodule.span 𝕜 A).subtype.toMulActionHom
  refine Absorbs.of_norm ⟨R, fun t ht ↦ singleton_subset_iff.mpr ?_⟩
  rw [← smul_one_smul 𝕜 t]
  have hnorm : ‖R • (1 : 𝕜)‖ ≤ ‖t • (1 : 𝕜)‖ := by
    simpa [norm_smul, Real.norm_of_nonneg hR.le] using ht
  refine hbal_sub.smul_mono hnorm ⟨⟨a, Submodule.subset_span ha⟩, ha, ?_⟩
  apply Subtype.ext
  change (R • (1 : 𝕜)) • a = (x : E)
  rwa [smul_one_smul]

/-- The Minkowski gauge of a nonempty `𝕜`-balanced `ℝ`-convex set `A`, viewed as a `𝕜`-seminorm on
its `𝕜`-linear span `Submodule.span 𝕜 A`. -/
noncomputable def gaugeSeminormOnSpan {A : Set E} (hbal : Balanced 𝕜 A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) : Seminorm 𝕜 (Submodule.span 𝕜 A) :=
  gaugeSeminorm
    (hbal.mulActionHom_preimage (Submodule.span 𝕜 A).subtype.toMulActionHom)
    (hconv.linear_preimage ((Submodule.span 𝕜 A).subtype.restrictScalars ℝ))
    (hbal.absorbent_preimage_span hconv hne)

/-- Definitional unfolding of `gaugeSeminormOnSpan`. -/
theorem gaugeSeminormOnSpan_def {A : Set E} (hbal : Balanced 𝕜 A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) :
    gaugeSeminormOnSpan hbal hconv hne =
      gaugeSeminorm
        (hbal.mulActionHom_preimage (Submodule.span 𝕜 A).subtype.toMulActionHom)
        (hconv.linear_preimage ((Submodule.span 𝕜 A).subtype.restrictScalars ℝ))
        (hbal.absorbent_preimage_span hconv hne) := rfl

/-- Evaluating `gaugeSeminormOnSpan` at a vector in `Submodule.span 𝕜 A` agrees with `gauge A`. -/
@[simp, grind =]
theorem gaugeSeminormOnSpan_apply {A : Set E} (hbal : Balanced 𝕜 A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) (x : Submodule.span 𝕜 A) :
    gaugeSeminormOnSpan hbal hconv hne x = gauge A (x : E) := by
  change gauge (((Submodule.span 𝕜 A).subtype.restrictScalars ℝ) ⁻¹' A) x = gauge A (x : E)
  exact LinearMap.gauge_preimage ((Submodule.span 𝕜 A).subtype.restrictScalars ℝ) A x

/-- Explicit infimum formula for `gaugeSeminormOnSpan`. -/
theorem gaugeSeminormOnSpan_eq_sInf {A : Set E} (hbal : Balanced 𝕜 A) (hconv : Convex ℝ A)
    (hne : A.Nonempty) (x : Submodule.span 𝕜 A) :
    gaugeSeminormOnSpan hbal hconv hne x = sInf {r : ℝ | 0 < r ∧ (x : E) ∈ r • A} := by
  rw [gaugeSeminormOnSpan_apply, gauge]

/-- When `A` is already `ℝ`-absorbent, `gaugeSeminormOnSpan` is the restriction of
`gaugeSeminorm` to `Submodule.span 𝕜 A`. -/
theorem gaugeSeminormOnSpan_eq_comp_of_absorbent {A : Set E} (hbal : Balanced 𝕜 A)
    (hconv : Convex ℝ A) (habs : Absorbent ℝ A) :
    gaugeSeminormOnSpan hbal hconv ⟨0, habs.zero_mem⟩ =
      (gaugeSeminorm hbal hconv habs).comp (Submodule.span 𝕜 A).subtype := by
  ext x
  exact gaugeSeminormOnSpan_apply hbal hconv ⟨0, habs.zero_mem⟩ x

end RCLikeAbsorbentAndSpan

section GaugeUnitBalls

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

namespace Seminorm

/-- Any subset `A` sandwiched between the open and closed unit balls of a `𝕜`-seminorm `p` has
Minkowski gauge equal to `p`. -/
theorem gauge_eq_self_of_ball_subset_of_subset_closedBall (p : Seminorm 𝕜 E) {A : Set E}
    (hball : p.ball 0 1 ⊆ A) (hclosed : A ⊆ p.closedBall 0 1) : gauge A = p := by
  ext x
  have hball_abs : Absorbent ℝ (p.ball 0 1) :=
    (p.restrictScalars ℝ).absorbent_ball_zero zero_lt_one
  refine le_antisymm ?_ ?_
  · calc
      gauge A x ≤ gauge (p.ball 0 1) x := gauge_mono hball_abs hball x
      _ = p x := by
        simpa using congrFun (Seminorm.gauge_ball (p.restrictScalars ℝ)) x
  · refine le_csInf (hball_abs.mono hball).gauge_set_nonempty ?_
    rintro r ⟨hr, y, hyA, rfl⟩
    have hpy : p y ≤ 1 := (p.mem_closedBall_zero).mp (hclosed hyA)
    calc
      p (r • y) = (p.restrictScalars ℝ) (r • y) := rfl
      _ = ‖r‖ * p y := map_smul_eq_mul (p.restrictScalars ℝ) r y
      _ = r * p y := by rw [Real.norm_of_nonneg hr.le]
      _ ≤ r := mul_le_of_le_one_right hr.le hpy

/-- The Minkowski gauge of the open unit ball of a `𝕜`-seminorm `p` is `p`. -/
@[simp]
theorem gauge_ball_rclike (p : Seminorm 𝕜 E) : gauge (p.ball 0 1) = p :=
  p.gauge_eq_self_of_ball_subset_of_subset_closedBall Subset.rfl (p.ball_subset_closedBall 0 1)

/-- The Minkowski gauge of the closed unit ball of a `𝕜`-seminorm `p` is `p`. -/
@[simp]
theorem gauge_closedBall_rclike (p : Seminorm 𝕜 E) : gauge (p.closedBall 0 1) = p :=
  p.gauge_eq_self_of_ball_subset_of_subset_closedBall (p.ball_subset_closedBall 0 1) Subset.rfl

end Seminorm

/-- A `𝕜`-balanced, `ℝ`-convex, `ℝ`-absorbent set `A` lies between the open and closed unit balls
of its Minkowski gauge seminorm. -/
theorem gaugeSeminorm_ball_subset_and_subset_closedBall {A : Set E} (hbal : Balanced 𝕜 A)
    (hconv : Convex ℝ A) (habs : Absorbent ℝ A) :
    (gaugeSeminorm hbal hconv habs).ball 0 1 ⊆ A ∧
      A ⊆ (gaugeSeminorm hbal hconv habs).closedBall 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [Seminorm.ball_zero_eq]
    exact setOfPred_gauge_lt_one_subset_self hconv habs.zero_mem habs
  · rw [Seminorm.closedBall_zero_eq]
    exact self_subset_setOfPred_gauge_le_one

section ClosedBallOne

variable [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- If `A` is closed, `𝕜`-balanced, `ℝ`-convex, and `ℝ`-absorbent, then the closed unit ball of
`gaugeSeminorm` equals `A`. -/
theorem gaugeSeminorm_closedBall_one {A : Set E} {hbal : Balanced 𝕜 A} {hconv : Convex ℝ A}
    {habs : Absorbent ℝ A} (hA : IsClosed A) :
    (gaugeSeminorm hbal hconv habs).closedBall 0 1 = A := by
  ext x
  rw [Seminorm.mem_closedBall_zero, gaugeSeminorm_toFun]
  exact ⟨fun h ↦ hA.closure_eq ▸ mem_closure_of_gauge_le_one hconv habs.zero_mem habs h,
    gauge_le_one_of_mem⟩

end ClosedBallOne

section TopologicalGauge

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The Minkowski gauge seminorm of a `𝕜`-balanced `ℝ`-convex neighborhood of `0` is continuous. -/
theorem continuous_gaugeSeminorm {A : Set E} (hbal : Balanced 𝕜 A) (hconv : Convex ℝ A)
    (hA : A ∈ 𝓝 (0 : E)) :
    Continuous (gaugeSeminorm hbal hconv (absorbent_nhds_zero hA)) :=
  continuous_gauge hconv hA

/-- For a `𝕜`-balanced `ℝ`-convex neighborhood `A` of `0`, the open unit ball of `gaugeSeminorm`
is `interior A`. -/
theorem gaugeSeminorm_ball_eq_interior {A : Set E} {hbal : Balanced 𝕜 A} {hconv : Convex ℝ A}
    {habs : Absorbent ℝ A} (hA : A ∈ 𝓝 (0 : E)) :
    (gaugeSeminorm hbal hconv habs).ball 0 1 = interior A := by
  rw [Seminorm.ball_zero_eq]
  exact setOfPred_gauge_lt_one_eq_interior hconv hA

/-- For a `𝕜`-balanced `ℝ`-convex neighborhood `A` of `0`, the closed unit ball of `gaugeSeminorm`
is `closure A`. -/
theorem gaugeSeminorm_closedBall_eq_closure {A : Set E} {hbal : Balanced 𝕜 A}
    {hconv : Convex ℝ A} {habs : Absorbent ℝ A} (hA : A ∈ 𝓝 (0 : E)) :
    (gaugeSeminorm hbal hconv habs).closedBall 0 1 = closure A := by
  ext x
  rw [Seminorm.mem_closedBall_zero, gaugeSeminorm_toFun, gauge_le_one_iff_mem_closure hconv hA]

end TopologicalGauge

end GaugeUnitBalls

section ContinuityCriteria

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

namespace Seminorm

/-- Seven-way characterization of continuity for a seminorm over a nontrivially normed field. -/
theorem continuous_tfae (p : Seminorm 𝕜 E) :
    List.TFAE
      [Continuous p,
       ContinuousAt p 0,
       {x : E | p x < 1} ∈ 𝓝 (0 : E),
       {x : E | p x ≤ 1} ∈ 𝓝 (0 : E),
       IsOpen {x : E | p x < 1},
       ∃ r > 0, {x : E | p x < r} ∈ 𝓝 (0 : E),
       ∃ r > 0, {x : E | p x ≤ r} ∈ 𝓝 (0 : E)] := by
  tfae_have 1 → 5 := fun hp ↦ isOpen_lt hp continuous_const
  tfae_have 5 → 3 := fun h ↦ h.mem_nhds (by simp)
  tfae_have 3 → 4 := fun h ↦ Filter.mem_of_superset h fun _ (hx : p _ < 1) ↦ hx.le
  tfae_have 3 → 6 := fun h ↦ ⟨1, one_pos, h⟩
  tfae_have 6 → 7 := fun ⟨r, hr, h⟩ ↦
    ⟨r, hr, Filter.mem_of_superset h fun _ (hx : p _ < r) ↦ hx.le⟩
  tfae_have 4 → 7 := fun h ↦ ⟨1, one_pos, h⟩
  tfae_have 7 → 2 := fun ⟨r, _, h⟩ ↦ p.continuousAt_zero' (by rwa [Seminorm.closedBall_zero_eq])
  tfae_have 2 → 1 := Seminorm.continuous_of_continuousAt_zero
  tfae_finish

/-- A seminorm is continuous if and only if its open unit ball `{x | p x < 1}` is a neighborhood
of `0`. -/
theorem continuous_iff_setOf_lt_one_mem_nhds (p : Seminorm 𝕜 E) :
    Continuous p ↔ {x : E | p x < 1} ∈ 𝓝 (0 : E) :=
  p.continuous_tfae.out 1 3

/-- A seminorm is continuous if and only if its closed unit ball `{x | p x ≤ 1}` is a neighborhood
of `0`. -/
theorem continuous_iff_setOf_le_one_mem_nhds (p : Seminorm 𝕜 E) :
    Continuous p ↔ {x : E | p x ≤ 1} ∈ 𝓝 (0 : E) :=
  p.continuous_tfae.out 1 4

/-- A seminorm is continuous if and only if its open unit ball `{x | p x < 1}` is open. -/
theorem continuous_iff_isOpen_setOf_lt_one (p : Seminorm 𝕜 E) :
    Continuous p ↔ IsOpen {x : E | p x < 1} :=
  p.continuous_tfae.out 1 5

end Seminorm

end ContinuityCriteria

section ContinuousSeminormBijections

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

variable (𝕜 E) in
/-- Canonical bijection between continuous `𝕜`-seminorms and open `𝕜`-balanced `ℝ`-convex
neighborhoods of `0`, given by `p ↦ p.ball 0 1` and `U ↦ gauge U`. -/
noncomputable def continuousSeminormEquivOpenBalancedConvexNhds :
    {p : Seminorm 𝕜 E // Continuous p} ≃
      {U : Set E // (0 : E) ∈ U ∧ IsOpen U ∧ Balanced 𝕜 U ∧ Convex ℝ U} where
  toFun p :=
    ⟨p.1.ball 0 1, p.1.mem_ball_self zero_lt_one,
      p.1.ball_zero_eq ▸ p.1.continuous_iff_isOpen_setOf_lt_one.mp p.2,
      p.1.balanced_ball_zero 1, p.1.convex_ball 0 1⟩
  invFun U :=
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    ⟨gaugeSeminorm U.2.2.2.1 U.2.2.2.2 (absorbent_nhds_zero (U.2.2.1.mem_nhds U.2.1)),
      continuous_gaugeSeminorm U.2.2.2.1 U.2.2.2.2 (U.2.2.1.mem_nhds U.2.1)⟩
  left_inv p := Subtype.ext (DFunLike.coe_injective p.1.gauge_ball_rclike)
  right_inv U := by
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    apply Subtype.ext
    dsimp only
    exact gaugeSeminorm_ball_one U.2.2.1

/-- Set-builder description of `continuousSeminormEquivOpenBalancedConvexNhds`. -/
theorem continuousSeminormEquivOpenBalancedConvexNhds_def
    (p : {p : Seminorm 𝕜 E // Continuous p}) :
    (continuousSeminormEquivOpenBalancedConvexNhds 𝕜 E p : Set E) = {x : E | p.1 x < 1} :=
  p.1.ball_zero_eq

/-- The forward map of `continuousSeminormEquivOpenBalancedConvexNhds` sends `p` to
`p.ball 0 1`. -/
@[simp, grind =]
theorem continuousSeminormEquivOpenBalancedConvexNhds_apply_coe
    (p : {p : Seminorm 𝕜 E // Continuous p}) :
    (continuousSeminormEquivOpenBalancedConvexNhds 𝕜 E p : Set E) = p.1.ball 0 1 :=
  rfl

/-- The inverse map of `continuousSeminormEquivOpenBalancedConvexNhds` evaluates as `gauge U`. -/
@[simp, grind =]
theorem continuousSeminormEquivOpenBalancedConvexNhds_symm_apply_apply
    (U : {U : Set E // (0 : E) ∈ U ∧ IsOpen U ∧ Balanced 𝕜 U ∧ Convex ℝ U}) (x : E) :
    ((continuousSeminormEquivOpenBalancedConvexNhds 𝕜 E).symm U).1 x = gauge (U : Set E) x :=
  rfl

variable (𝕜 E) in
/-- Canonical bijection between continuous `𝕜`-seminorms and closed `𝕜`-balanced `ℝ`-convex
neighborhoods of `0`, given by `p ↦ p.closedBall 0 1` and `U ↦ gauge U`. -/
noncomputable def continuousSeminormEquivClosedBalancedConvexNhds :
    {p : Seminorm 𝕜 E // Continuous p} ≃
      {U : Set E // U ∈ 𝓝 (0 : E) ∧ IsClosed U ∧ Balanced 𝕜 U ∧ Convex ℝ U} where
  toFun p :=
    ⟨p.1.closedBall 0 1,
      p.1.closedBall_zero_eq ▸ p.1.continuous_iff_setOf_le_one_mem_nhds.mp p.2,
      p.1.closedBall_zero_eq ▸ isClosed_le p.2 continuous_const,
      p.1.balanced_closedBall_zero 1, p.1.convex_closedBall 0 1⟩
  invFun U :=
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    ⟨gaugeSeminorm U.2.2.2.1 U.2.2.2.2 (absorbent_nhds_zero U.2.1),
      continuous_gaugeSeminorm U.2.2.2.1 U.2.2.2.2 U.2.1⟩
  left_inv p := Subtype.ext (DFunLike.coe_injective p.1.gauge_closedBall_rclike)
  right_inv U := by
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    apply Subtype.ext
    dsimp only
    exact gaugeSeminorm_closedBall_one U.2.2.1

/-- Set-builder description of `continuousSeminormEquivClosedBalancedConvexNhds`. -/
theorem continuousSeminormEquivClosedBalancedConvexNhds_def
    (p : {p : Seminorm 𝕜 E // Continuous p}) :
    (continuousSeminormEquivClosedBalancedConvexNhds 𝕜 E p : Set E) = {x : E | p.1 x ≤ 1} :=
  p.1.closedBall_zero_eq

/-- The forward map of `continuousSeminormEquivClosedBalancedConvexNhds` sends `p` to
`p.closedBall 0 1`. -/
@[simp, grind =]
theorem continuousSeminormEquivClosedBalancedConvexNhds_apply_coe
    (p : {p : Seminorm 𝕜 E // Continuous p}) :
    (continuousSeminormEquivClosedBalancedConvexNhds 𝕜 E p : Set E) = p.1.closedBall 0 1 :=
  rfl

/-- The inverse map of `continuousSeminormEquivClosedBalancedConvexNhds` evaluates as `gauge U`. -/
@[simp, grind =]
theorem continuousSeminormEquivClosedBalancedConvexNhds_symm_apply_apply
    (U : {U : Set E // U ∈ 𝓝 (0 : E) ∧ IsClosed U ∧ Balanced 𝕜 U ∧ Convex ℝ U}) (x : E) :
    ((continuousSeminormEquivClosedBalancedConvexNhds 𝕜 E).symm U).1 x = gauge (U : Set E) x :=
  rfl

end ContinuousSeminormBijections

section AxisDiskWitness

/-- The closed complex unit disk along the first coordinate axis in `EuclideanSpace ℂ (Fin 2)`. -/
def axisDiskℂ : Set (EuclideanSpace ℂ (Fin 2)) :=
  {v | ‖v 0‖ ≤ 1 ∧ v 1 = 0}

/-- Definitional unfolding of `axisDiskℂ`. -/
theorem axisDiskℂ_def : axisDiskℂ = {v : EuclideanSpace ℂ (Fin 2) | ‖v 0‖ ≤ 1 ∧ v 1 = 0} :=
  rfl

/-- Membership characterization for `axisDiskℂ`. -/
@[simp, grind =]
theorem mem_axisDiskℂ {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ axisDiskℂ ↔ ‖v 0‖ ≤ 1 ∧ v 1 = 0 :=
  Iff.rfl

/-- `axisDiskℂ` is balanced over `ℂ`. -/
theorem balanced_axisDiskℂ : Balanced ℂ axisDiskℂ := by
  refine balanced_iff_smul_mem.mpr fun a ha v hv ↦ ?_
  rw [mem_axisDiskℂ] at hv ⊢
  refine ⟨?_, ?_⟩
  · simpa [norm_mul] using mul_le_mul ha hv.1 (norm_nonneg _) zero_le_one
  · simp [hv.2]

/-- `axisDiskℂ` is convex over `ℝ`. -/
theorem convex_axisDiskℂ : Convex ℝ axisDiskℂ := by
  intro u hu v hv a b ha hb hab
  rw [mem_axisDiskℂ] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · calc
      ‖(a • u + b • v) 0‖ = ‖a • u 0 + b • v 0‖ := rfl
      _ ≤ ‖a • u 0‖ + ‖b • v 0‖ := norm_add_le _ _
      _ = a * ‖u 0‖ + b * ‖v 0‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact hu.1
        · exact hv.1
      _ = 1 := by linarith
  · simp [hu.2, hv.2]

/-- `axisDiskℂ` is nonempty (it contains `0`). -/
theorem nonempty_axisDiskℂ : axisDiskℂ.Nonempty :=
  ⟨0, by simp⟩

/-- `axisDiskℂ` is not `ℝ`-absorbent in `EuclideanSpace ℂ (Fin 2)` (and hence not `ℂ`-absorbent
by `Absorbent.of_rclike`). -/
theorem not_absorbent_axisDiskℂ : ¬ Absorbent ℝ axisDiskℂ := by
  intro habs
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  rcases (habs e₁).exists_pos with ⟨r, hr, hre₁⟩
  have he₁ : e₁ ∈ r • axisDiskℂ :=
    singleton_subset_iff.mp (hre₁ r (by rw [Real.norm_of_nonneg hr.le]))
  rcases he₁ with ⟨v, hv, hrv⟩
  have h1 : (r • v) 1 = e₁ 1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hrv
  have hv1 : v 1 = 0 := (mem_axisDiskℂ.mp hv).2
  have he1 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hr1 : (r • v) 1 = 0 := by simp [hv1]
  rw [hr1, he1] at h1
  exact zero_ne_one h1

/-- On the 1D complex linear span of `axisDiskℂ`, the Minkowski gauge seminorm equals the modulus
of the first coordinate. -/
theorem gaugeSeminormOnSpan_axisDiskℂ_apply (x : Submodule.span ℂ axisDiskℂ) :
    gaugeSeminormOnSpan balanced_axisDiskℂ convex_axisDiskℂ nonempty_axisDiskℂ x =
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
  have hsnd : ∀ y ∈ Submodule.span ℂ axisDiskℂ, y 1 = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem v hv => exact (mem_axisDiskℂ.mp hv).2
    | zero => simp
    | add u v _ _ ihu ihv => simp [ihu, ihv]
    | smul c u _ ihu => simp [ihu]
  let p : Seminorm ℂ (Submodule.span ℂ axisDiskℂ) :=
    Seminorm.of (fun y : Submodule.span ℂ axisDiskℂ ↦ ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖)
      (fun y z ↦ norm_add_le ((y : EuclideanSpace ℂ (Fin 2)) 0) ((z : EuclideanSpace ℂ (Fin 2)) 0))
      (fun c y ↦ norm_smul c ((y : EuclideanSpace ℂ (Fin 2)) 0))
  have hpre : (Submodule.span ℂ axisDiskℂ).subtype ⁻¹' axisDiskℂ = p.closedBall 0 1 := by
    ext y
    simp only [mem_preimage, Submodule.coe_subtype, mem_axisDiskℂ, Seminorm.mem_closedBall_zero,
      hsnd y.1 y.2, and_true]
    rfl
  change gauge ((Submodule.span ℂ axisDiskℂ).subtype ⁻¹' axisDiskℂ) x = p x
  rw [hpre]
  exact congrFun p.gauge_closedBall_rclike x

end AxisDiskWitness
