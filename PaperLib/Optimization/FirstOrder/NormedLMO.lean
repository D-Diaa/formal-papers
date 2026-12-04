/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Norm-Ball Linear Minimization Oracles, Sharp Operators, Dual Smoothness, and Modular Norms

General-norm linear minimization oracles (LMOs), Fenchel-conjugate subdifferential dualities,
sharp operators, dual-norm gradient smoothness with segment-integration descent, weighted modular
product norms on `PiLp 2 F`, and linear and $O(1/\sqrt{k})$ decay recurrences on real inner
product spaces:

1. **Dual-norm subadditivity and norm balls**: triangle inequalities (`subadd_left`,
   `subadd_right`), automatic lower semicontinuity under `TauCeti.IsDualNormPair`, and norm balls
   `Optimization.normBall` with zero-membership, convexity, closedness, and positive dilation.
2. **Norm-ball LMOs**: compactness-free characterization
   `Optimization.isLinearMinOracle_normBall_iff` for `IsLinearMinOracle (normBall p ρ) s v`,
   radius scaling, and explicit Euclidean witnesses `Optimization.isLinearMinOracle_normBall_norm`.
3. **Fenchel conjugates, subdifferentials, and sharp operators**: exact conjugate
   `Optimization.fenchelConjugate_erealIndicator_normBall` of the norm-ball indicator, bidirectional
   Fenchel–Moreau LMO equivalence, quadratic dual conjugate `Optimization.fenchelConjugate_half_sq`,
   unconditional sharp-operator identities (`Optimization.IsSharpOperator.inner_eq_norm_sq`,
   `Optimization.IsSharpOperator.norm_eq_dual`, `Optimization.IsSharpOperator.inner_eq_dual_sq`),
   homogeneity, and norm-ball LMO correspondence.
4. **Dual-norm smoothness and non-Euclidean descent**: domain-restricted dual-norm Lipschitz
   gradients `Optimization.HasDualLipschitzGradOn` and the convex segment-integration descent lemma
   `Optimization.HasDualLipschitzGradOn.apply_le` without finite-dimensional assumptions.
5. **Modular product max-norms**: block-weighted `Optimization.modularMaxNorm` and dual
   `Optimization.modularSumNorm` on `PiLp 2 F`, dual-norm pairing, and coordinatewise block
   splitting of the modular norm-ball LMO.
6. **Optimization recurrences**: $0$-based and $1$-based constant-bias geometric contraction bounds
   and the $O(1/\sqrt{k})$ square-root decay recurrence bounds.
7. **Witnesses and sharpness counterexamples**: positive LMO, sharp-operator, non-Euclidean descent,
   and `Fin 2` weighted modular-splitting witnesses on `ℝ` and `PiLp 2`, plus sharpness
   counterexamples for the exponent shift `k - 1` and factor `2 * u 1`.

## Main declarations

- **Dual norms & balls**: `TauCeti.IsDualNormPair.subadd_left`, `.subadd_right`,
  `.lowerSemicontinuous_left`, `.lowerSemicontinuous_right`, `Optimization.normBall`,
  `Optimization.zero_mem_normBall`, `Optimization.convex_normBall`,
  `Optimization.isClosed_normBall`, `Optimization.normBall_smul_eq`.
- **Norm-ball LMOs**: `Optimization.isLinearMinOracle_normBall_iff`,
  `Optimization.IsLinearMinOracle.inner_eq_neg_mul_dual`,
  `Optimization.isLinearMinOracle_normBall_smul_iff`,
  `Optimization.IsLinearMinOracle.scale_normBall_radius`,
  `Optimization.isLinearMinOracle_normBall_norm`.
- **Conjugates, subdifferentials & sharp operators**:
  `Optimization.fenchelConjugate_erealIndicator_normBall`,
  `Optimization.IsLinearMinOracle.mem_subdifferential_fenchelConjugate_erealIndicator`,
  `Optimization.mem_subdifferential_fenchelConjugate_erealIndicator_iff`,
  `Optimization.IsSharpOperator`, `Optimization.fenchelConjugate_half_sq`,
  `Optimization.IsSharpOperator.mem_subdifferential_fenchelConjugate_half_sq`,
  `Optimization.isSharpOperator_iff_mem_subdifferential_fenchelConjugate_half_sq`,
  `Optimization.IsSharpOperator.norm_le_dual`, `.inner_eq_dual_sq`, `.norm_eq_dual`,
  `.inner_eq_norm_sq`, `Optimization.isSharpOperator_iff_norm_le_and_inner_eq`,
  `Optimization.IsSharpOperator.smul`, `Optimization.isSharpOperator_of_isLinearMinOracle_normBall`,
  `Optimization.isSharpOperator_iff_isLinearMinOracle_normBall`.
- **Dual smoothness & modular norms**: `Optimization.HasDualLipschitzGradOn`,
  `Optimization.HasDualLipschitzGradOn.apply_le`, `Optimization.modularMaxNorm`,
  `Optimization.modularSumNorm`, `Optimization.isDualNormPair_modularMaxNorm_modularSumNorm`,
  `Optimization.isLinearMinOracle_normBall_modularMaxNorm_iff`.
- **Recurrences & witnesses**: `Optimization.le_of_linear_recurrence_const_zero`,
  `Optimization.le_of_linear_recurrence_const`,
  `Optimization.le_div_sqrt_of_sqrt_decay_recurrence`,
  `Optimization.le_four_mul_div_sqrt_of_sqrt_decay_recurrence`,
  `Optimization.isLinearMinOracle_normBall_real_witness`,
  `Optimization.isSharpOperator_real_witness`,
  `Optimization.hasDualLipschitzGradOn_real_apply_le_witness`,
  `Optimization.isLinearMinOracle_normBall_modularMaxNorm_fin2_witness`,
  `Optimization.isSharpOperator_modularMaxNorm_fin2_witness`,
  `Optimization.exists_linear_recurrence_const_pow_self_false`,
  `Optimization.exists_sqrt_decay_recurrence_without_two_mul_false`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

/-! ### 1. Dual-norm subadditivity, lower semicontinuity, and norm balls -/

namespace TauCeti.IsDualNormPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ}

/-- Subadditivity (triangle inequality) of the left norm in a dual-norm pair. -/
theorem subadd_left (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    p (x + y) ≤ p x + p y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hle⟩ := hd.exists_dual_left (x + y) hε
  have hpv : (p x + p y) * q v ≤ p x + p y :=
    mul_le_of_le_one_right (add_nonneg (hd.nonneg_left x) (hd.nonneg_left y)) hv
  rw [inner_add_left] at hle
  linarith [hd.inner_le x v, hd.inner_le y v]

/-- Subadditivity (triangle inequality) of the right norm in a dual-norm pair. -/
theorem subadd_right (hd : TauCeti.IsDualNormPair p q) (u v : E) :
    q (u + v) ≤ q u + q v :=
  hd.symm.subadd_left u v

/-- Triangle inequality for subtraction of the left norm in a dual-norm pair. -/
theorem sub_left_le (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg]
  simpa only [hd.neg_left y] using hd.subadd_left x (-y)

/-- Reverse triangle inequality for the left norm in a dual-norm pair. -/
theorem abs_sub_left (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    |p x - p y| ≤ p (x - y) := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := hd.subadd_left (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, hd.neg_left] at h
    linarith
  · have h := hd.subadd_left (x - y) y
    rw [sub_add_cancel] at h
    linarith

/-- The left norm in a dual-norm pair is lower semicontinuous in the ambient norm topology. -/
theorem lowerSemicontinuous_left (hd : TauCeti.IsDualNormPair p q) :
    LowerSemicontinuous p := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  by_cases hr : r < 0
  · have hemp : p ⁻¹' Set.Iic r = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le (hd.nonneg_left x)
    exact hemp ▸ isClosed_empty
  · have heq : p ⁻¹' Set.Iic r = ⋂ (v : E), ⋂ (_ : q v ≤ 1), {x : E | ⟪x, v⟫_ℝ ≤ r} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hx v hv ↦ ((hd.inner_le x v).trans
        (mul_le_of_le_one_right (hd.nonneg_left x) hv)).trans hx, fun hall ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨v, hv, hle⟩ := hd.exists_dual_left x hε
      linarith [hall v hv]
    rw [heq]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- The right norm in a dual-norm pair is lower semicontinuous in the ambient norm topology. -/
theorem lowerSemicontinuous_right (hd : TauCeti.IsDualNormPair p q) :
    LowerSemicontinuous q :=
  hd.symm.lowerSemicontinuous_left

end TauCeti.IsDualNormPair

namespace Optimization

section NormBall

/-- Closed norm ball `{x : E | p x ≤ ρ}` of radius `ρ` with respect to `p : E → ℝ`. -/
def normBall {E : Type*} (p : E → ℝ) (ρ : ℝ) : Set E := {x : E | p x ≤ ρ}

/-- Defining set-comprehension formula for `Optimization.normBall`. -/
theorem normBall_def {E : Type*} (p : E → ℝ) (ρ : ℝ) : normBall p ρ = {x : E | p x ≤ ρ} := rfl

/-- Membership characterization for `Optimization.normBall`. -/
@[simp, grind =]
theorem mem_normBall_iff {E : Type*} {p : E → ℝ} {ρ : ℝ} {x : E} :
    x ∈ normBall p ρ ↔ p x ≤ ρ := Iff.rfl

/-- For the ambient norm on a seminormed additive group, `normBall norm ρ` equals
`Metric.closedBall 0 ρ`. -/
theorem normBall_norm_eq_closedBall {E : Type*} [SeminormedAddCommGroup E] (ρ : ℝ) :
    normBall (norm : E → ℝ) ρ = Metric.closedBall (0 : E) ρ := by
  ext x; simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ}

/-- Zero belongs to `normBall p ρ` whenever `0 ≤ ρ` and `(p, q)` is a dual-norm pair. -/
theorem zero_mem_normBall (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : E) ∈ normBall p ρ := by
  simpa [normBall_def, hd.map_zero_left] using hρ

/-- Every norm ball `normBall p ρ` of a dual-norm pair is convex. -/
theorem convex_normBall (hd : TauCeti.IsDualNormPair p q) (ρ : ℝ) : Convex ℝ (normBall p ρ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_normBall_iff] at hx hy ⊢
  calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := hd.subadd_left _ _
    _ = a * p x + b * p y := by
        rw [hd.smul_left a x, hd.smul_left b y, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ρ + b * ρ := by nlinarith
    _ = ρ := by rw [← add_mul, hab, one_mul]

/-- Every norm ball `normBall p ρ` of a dual-norm pair is closed in the norm topology. -/
theorem isClosed_normBall (hd : TauCeti.IsDualNormPair p q) (ρ : ℝ) : IsClosed (normBall p ρ) :=
  hd.lowerSemicontinuous_left.isClosed_preimage ρ

/-- Positive scalar dilation of a norm ball scales its radius:
`c • normBall p ρ = normBall p (c * ρ)` for `0 < c`. -/
theorem normBall_smul_eq (hd : TauCeti.IsDualNormPair p q) {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    c • normBall p ρ = normBall p (c * ρ) := by
  ext y
  rw [Set.mem_smul_set, mem_normBall_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_normBall_iff] at hx
    rw [hd.smul_left, abs_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hx hc.le
  · intro hy
    refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    rw [mem_normBall_iff, hd.smul_left, abs_of_nonneg (inv_nonneg.2 hc.le), inv_mul_le_iff₀ hc]
    exact hy

end NormBall

/-! ### 2. Norm-ball linear minimization oracles -/

section NormBallLMO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ}

/-- **Norm-ball LMO characterization (without compactness)**: for any dual-norm pair `(p, q)` and
nonnegative radius `0 ≤ ρ`, a vector `v : E` minimizes `z ↦ ⟪s, z⟫_ℝ` over `normBall p ρ` if and
only if `p v ≤ ρ` and `⟪s, v⟫_ℝ = -(ρ * q s)`. -/
theorem isLinearMinOracle_normBall_iff (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s v : E} :
    IsLinearMinOracle (normBall p ρ) s v ↔ p v ≤ ρ ∧ ⟪s, v⟫_ℝ = -(ρ * q s) := by
  have hlower : ∀ z : E, p z ≤ ρ → -(ρ * q s) ≤ ⟪s, z⟫_ℝ := fun z hz ↦ by
    have h1 := hd.inner_le z (-s)
    rw [hd.neg_right s, inner_neg_right, real_inner_comm] at h1
    have h2 : p z * q s ≤ ρ * q s := mul_le_mul_of_nonneg_right hz (hd.nonneg_right s)
    linarith
  constructor
  · intro hv
    refine ⟨hv.mem, le_antisymm ?_ (hlower v hv.mem)⟩
    rcases hρ.eq_or_lt with rfl | hρ_pos
    · simpa using hv.inner_le (zero_mem_normBall hd le_rfl)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x₀, hx₀, hq⟩ := hd.exists_dual_right s (div_pos hε hρ_pos)
      have hx_mem : (-ρ) • x₀ ∈ normBall p ρ := by
        rw [mem_normBall_iff, hd.smul_left, abs_neg, abs_of_nonneg hρ]
        exact mul_le_of_le_one_right hρ hx₀
      have hmin := hv.inner_le hx_mem
      rw [inner_smul_right] at hmin
      rw [real_inner_comm] at hq
      have hmul : ρ * (q s - ε / ρ) ≤ ρ * ⟪s, x₀⟫_ℝ := mul_le_mul_of_nonneg_left hq hρ
      have hcancel : ρ * (q s - ε / ρ) = ρ * q s - ε := by field_simp [hρ_pos.ne']
      linarith
  · rintro ⟨hpv, heq⟩
    exact ⟨hpv, fun z hz ↦ heq.symm ▸ hlower z hz⟩

/-- At any LMO solution `v` on `normBall p ρ` (`0 ≤ ρ`), `⟪s, v⟫_ℝ = -(ρ * q s)`. -/
theorem IsLinearMinOracle.inner_eq_neg_mul_dual (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {s v : E} (hv : IsLinearMinOracle (normBall p ρ) s v) :
    ⟪s, v⟫_ℝ = -(ρ * q s) :=
  ((isLinearMinOracle_normBall_iff hd hρ).1 hv).2

/-- Positive dilation equivalence for norm-ball LMOs (`0 < a`): `a • v` is an LMO vertex on
`normBall p (a * ρ)` if and only if `v` is an LMO vertex on `normBall p ρ`. -/
theorem isLinearMinOracle_normBall_smul_iff (hd : TauCeti.IsDualNormPair p q) {a : ℝ} (ha : 0 < a)
    {ρ : ℝ} {s v : E} :
    IsLinearMinOracle (normBall p (a * ρ)) s (a • v) ↔ IsLinearMinOracle (normBall p ρ) s v := by
  rw [isLinearMinOracle_iff, isLinearMinOracle_iff, mem_normBall_iff, mem_normBall_iff,
    hd.smul_left, abs_of_nonneg ha.le, mul_le_mul_iff_right₀ ha]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hmem : p (a • z) ≤ a * ρ := by
      rw [hd.smul_left, abs_of_nonneg ha.le]; exact mul_le_mul_of_nonneg_left hz ha.le
    have hle := h (a • z) hmem
    rw [inner_smul_right, inner_smul_right] at hle
    exact (mul_le_mul_iff_right₀ ha).1 hle
  · have hmem : p (a⁻¹ • z) ≤ ρ := by
      rw [hd.smul_left, abs_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha]; exact hz
    have hle' := mul_le_mul_of_nonneg_left (h (a⁻¹ • z) hmem) ha.le
    rw [← inner_smul_right, ← inner_smul_right, smul_inv_smul₀ ha.ne'] at hle'
    exact hle'

/-- Nonnegative radius scaling for norm-ball LMOs: if `v` is an LMO vertex on `normBall p ρ` and
`0 ≤ a`, then `a • v` is an LMO vertex on `normBall p (a * ρ)` (including `a = 0`). -/
theorem IsLinearMinOracle.smul_normBall (hd : TauCeti.IsDualNormPair p q) {ρ a : ℝ} (ha : 0 ≤ a)
    {s v : E} (hv : IsLinearMinOracle (normBall p ρ) s v) :
    IsLinearMinOracle (normBall p (a * ρ)) s (a • v) := by
  have hρ : 0 ≤ ρ := (hd.nonneg_left v).trans hv.mem
  rw [isLinearMinOracle_normBall_iff hd (mul_nonneg ha hρ), hd.smul_left, abs_of_nonneg ha,
    inner_smul_right, hv.inner_eq_neg_mul_dual hd hρ]
  exact ⟨mul_le_mul_of_nonneg_left hv.mem ha, by ring⟩

/-- Scaling a unit-ball LMO vertex `u` (`IsLinearMinOracle (normBall p 1) s u`) by any
nonnegative radius `0 ≤ ρ` yields an LMO vertex `ρ • u` on `normBall p ρ`. -/
theorem IsLinearMinOracle.scale_normBall_radius (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {s u : E} (hu : IsLinearMinOracle (normBall p 1) s u) :
    IsLinearMinOracle (normBall p ρ) s (ρ • u) := by
  simpa only [mul_one] using hu.smul_normBall hd hρ

/-- Explicit closed-form LMO solution on the Euclidean closed ball `normBall norm ρ` (`0 ≤ ρ`):
`if s = 0 then 0 else -(ρ / ‖s‖) • s`. -/
theorem isLinearMinOracle_normBall_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (s : E) :
    IsLinearMinOracle (normBall (norm : E → ℝ) ρ) s
      (by classical exact if s = 0 then 0 else -(ρ / ‖s‖) • s) := by
  classical
  rw [isLinearMinOracle_normBall_iff TauCeti.isDualNormPair_norm hρ]
  by_cases hs : s = 0
  · simp [hs, hρ]
  · have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs
    simp only [hs, ↓reduceIte, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hρ hsn.le),
      div_mul_cancel₀ _ hsn.ne', le_refl, inner_smul_right, real_inner_self_eq_norm_sq, true_and]
    field_simp [hsn.ne']

end NormBallLMO

/-! ### 3. Fenchel conjugates, subdifferential LMOs, and sharp operators -/

section SubdiffSharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ}

/-- The Fenchel conjugate of the extended-real indicator `TauCeti.erealIndicator (normBall p ρ)`
for a dual-norm pair `(p, q)` and `0 ≤ ρ` is `s ↦ ((ρ * q s : ℝ) : EReal)`. -/
theorem fenchelConjugate_erealIndicator_normBall (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (s : E) :
    TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator (normBall p ρ)) s =
      ((ρ * q s : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_) ?_
  · by_cases hx : x ∈ normBall p ρ
    · rw [TauCeti.erealIndicator_of_mem hx, sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
      exact (hd.inner_le x s).trans (mul_le_mul_of_nonneg_right hx (hd.nonneg_right s))
    · rw [TauCeti.erealIndicator_of_notMem hx, EReal.sub_top]
      exact bot_le
  · rcases hρ.eq_or_lt with rfl | hρ_pos
    · simpa [zero_mem_normBall hd le_rfl] using TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (TauCeti.erealIndicator (normBall p 0)) 0 s
    · refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hr
      obtain ⟨x₀, hx₀, hq⟩ := hd.exists_dual_right s (div_pos (sub_pos.2 hr) hρ_pos)
      have hx_mem : ρ • x₀ ∈ normBall p ρ := by
        rw [mem_normBall_iff, hd.smul_left, abs_of_nonneg hρ]
        exact mul_le_of_le_one_right hρ hx₀
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (TauCeti.erealIndicator (normBall p ρ)) (ρ • x₀) s
      rw [TauCeti.erealIndicator_of_mem hx_mem, sub_zero, innerₗ_apply_apply,
        inner_smul_left, RCLike.conj_to_real] at hsub
      have hmul : ρ * (q s - (ρ * q s - r) / ρ) ≤ ρ * ⟪x₀, s⟫_ℝ :=
        mul_le_mul_of_nonneg_left hq hρ
      have hcancel : ρ * (q s - (ρ * q s - r) / ρ) = r := by field_simp [hρ_pos.ne']; ring
      exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hsub

/-- `v` is an LMO vertex on `D` in direction `s` if and only if `-s` is a subgradient of
`TauCeti.erealIndicator D` at `v`. -/
theorem isLinearMinOracle_iff_neg_mem_subdifferential_erealIndicator (D : Set E) (s v : E) :
    IsLinearMinOracle D s v ↔
      -s ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.erealIndicator D) v := by
  rw [isLinearMinOracle_iff, TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨hv, hmin⟩
    refine ⟨TauCeti.erealIndicator_ne_bot D v, by simp [hv], fun x' ↦ ?_⟩
    rw [TauCeti.erealIndicator_of_mem hv, zero_add]
    by_cases hx' : x' ∈ D
    · rw [TauCeti.erealIndicator_of_mem hx', ← EReal.coe_zero, EReal.coe_le_coe_iff,
        innerₗ_apply_apply, inner_neg_right, neg_nonpos, real_inner_comm, inner_sub_right]
      linarith [hmin x' hx']
    · rw [TauCeti.erealIndicator_of_notMem hx']
      exact le_top
  · rintro ⟨_, hvtop, hsub⟩
    have hv : v ∈ D := by
      by_contra hnv
      exact hvtop (TauCeti.erealIndicator_of_notMem hnv)
    refine ⟨hv, fun z hz ↦ ?_⟩
    have hle := hsub z
    rw [TauCeti.erealIndicator_of_mem hv, TauCeti.erealIndicator_of_mem hz, zero_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_neg_right, neg_nonpos,
      real_inner_comm, inner_sub_right] at hle
    linarith

/-- Forward subdifferential LMO inclusion (valid for any set `D : Set E`): if
`IsLinearMinOracle D s v`, then `v` is a subgradient of `(TauCeti.erealIndicator D)⋆` at `-s`. -/
theorem IsLinearMinOracle.mem_subdifferential_fenchelConjugate_erealIndicator {D : Set E} {s v : E}
    (hv : IsLinearMinOracle D s v) :
    v ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator D)) (-s) := by
  have hmem := (isLinearMinOracle_iff_neg_mem_subdifferential_erealIndicator D s v).1 hv
  simpa only [flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hmem

/-- **Subdifferential LMO equivalence** on a real Hilbert space (`[CompleteSpace E]`): for a closed
convex set `D : Set E` (including `D = ∅`), `v` belongs to the subdifferential of `(ι_D)⋆` at `-s`
if and only if `IsLinearMinOracle D s v`. -/
theorem mem_subdifferential_fenchelConjugate_erealIndicator_iff [CompleteSpace E] {D : Set E}
    (hDc : Convex ℝ D) (hDcl : IsClosed D) (s v : E) :
    v ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator D)) (-s) ↔
      IsLinearMinOracle D s v := by
  by_cases hD : D = ∅
  · subst hD
    have hbot : TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator (∅ : Set E)) (-s) =
        ⊥ :=
      (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ E)).2 fun x ↦ by simp
    rw [TauCeti.subdifferential_eq_empty_of_eq_bot (innerₗ E) hbot]
    simp
  · have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      (TauCeti.convex_epigraph_erealIndicator_iff.2 hDc)
      (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hDcl)
      (TauCeti.erealIndicator_ne_bot D)
    rw [isLinearMinOracle_iff_neg_mem_subdifferential_erealIndicator]
    have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E)
      (f := TauCeti.erealIndicator D) (x := v) (y := -s)
      (by rw [flip_innerₗ]; exact congrFun hbiconj v)
    simpa only [flip_innerₗ] using hiff

/-- Sharp operator predicate for `p : E → ℝ`: `v` maximizes `x ↦ ⟪s, x⟫_ℝ - 1 / 2 * (p x) ^ 2`
over `E`. -/
def IsSharpOperator (p : E → ℝ) (s v : E) : Prop :=
  ∀ x : E, ⟪s, x⟫_ℝ - 1 / 2 * (p x) ^ 2 ≤ ⟪s, v⟫_ℝ - 1 / 2 * (p v) ^ 2

/-- Defining formula for `Optimization.IsSharpOperator`. -/
theorem isSharpOperator_def (p : E → ℝ) (s v : E) :
    IsSharpOperator p s v =
      (∀ x : E, ⟪s, x⟫_ℝ - 1 / 2 * (p x) ^ 2 ≤ ⟪s, v⟫_ℝ - 1 / 2 * (p v) ^ 2) := rfl

/-- Characterization of `Optimization.IsSharpOperator`. -/
@[simp, grind =]
theorem isSharpOperator_iff {p : E → ℝ} {s v : E} :
    IsSharpOperator p s v ↔
      ∀ x : E, ⟪s, x⟫_ℝ - 1 / 2 * (p x) ^ 2 ≤ ⟪s, v⟫_ℝ - 1 / 2 * (p v) ^ 2 := Iff.rfl

/-- `IsSharpOperator p s v` holds if and only if `s` belongs to the subdifferential of
`x ↦ 1 / 2 * (p x) ^ 2` at `v`. -/
theorem isSharpOperator_iff_mem_subdifferential_half_sq (p : E → ℝ) (s v : E) :
    IsSharpOperator p s v ↔
      s ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) v := by
  rw [isSharpOperator_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun x ↦ ?_
  rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm x s, real_inner_comm v s]
  constructor <;> intro h <;> linarith

/-- The Fenchel conjugate of `x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)` for a dual-norm pair `(p, q)`
is `s ↦ ((1 / 2 * (q s) ^ 2 : ℝ) : EReal)`. -/
theorem fenchelConjugate_half_sq (hd : TauCeti.IsDualNormPair p q) (s : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) s =
      ((1 / 2 * (q s) ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ 1 / 2 * (p x - q s) ^ 2 := by positivity
    linarith [hd.inner_le x s]
  · rcases (hd.nonneg_right s).eq_or_lt with hq0 | hq_pos
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) 0 s
      rw [innerₗ_apply_apply, inner_zero_left, hd.map_zero_left, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, EReal.coe_zero, sub_zero] at h0
      simpa only [← hq0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, EReal.coe_zero] using h0
    · refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hr
      set δ : ℝ := 1 / 2 * (q s) ^ 2 - r
      obtain ⟨x₀, hx₀, hqx⟩ := hd.exists_dual_right s (div_pos (sub_pos.2 hr) hq_pos)
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E)
        (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) (q s • x₀) s
      rw [innerₗ_apply_apply, inner_smul_left, RCLike.conj_to_real, ← EReal.coe_sub] at hsub
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
      have hp_le : p (q s • x₀) ≤ q s := by
        rw [hd.smul_left, abs_of_nonneg hq_pos.le]
        exact mul_le_of_le_one_right hq_pos.le hx₀
      have hp_sq : (p (q s • x₀)) ^ 2 ≤ (q s) ^ 2 :=
        sq_le_sq' (by linarith [hd.nonneg_left (q s • x₀)]) hp_le
      have hmul : q s * (q s - δ / q s) ≤ q s * ⟪x₀, s⟫_ℝ :=
        mul_le_mul_of_nonneg_left hqx hq_pos.le
      have hcancel : q s * (q s - δ / q s) = (q s) ^ 2 - δ := by field_simp [hq_pos.ne']
      dsimp only [δ] at hcancel
      linarith

/-- Forward conjugate-subdifferential inclusion for `IsSharpOperator` (unconditional). -/
theorem IsSharpOperator.mem_subdifferential_fenchelConjugate_half_sq {p : E → ℝ} {s v : E}
    (hv : IsSharpOperator p s v) :
    v ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal))) s := by
  have hmem := (isSharpOperator_iff_mem_subdifferential_half_sq p s v).1 hv
  simpa only [flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hmem

/-- Forward subdifferential inclusion of `IsSharpOperator p s v` into `∂(1/2 * q^2)(s)` for any
dual-norm pair `(p, q)`. -/
theorem IsSharpOperator.mem_subdifferential_half_dual_sq (hd : TauCeti.IsDualNormPair p q)
    {s v : E} (hv : IsSharpOperator p s v) :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ ((1 / 2 * (q y) ^ 2 : ℝ) : EReal)) s := by
  have hfun : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) =
      fun y ↦ ((1 / 2 * (q y) ^ 2 : ℝ) : EReal) := funext (fenchelConjugate_half_sq hd)
  simpa only [hfun] using hv.mem_subdifferential_fenchelConjugate_half_sq

private lemma convexOn_half_sq_of_nonneg_convexOn {p : E → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp_conv : ConvexOn ℝ Set.univ p) :
    ConvexOn ℝ Set.univ (fun x : E ↦ 1 / 2 * (p x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : p (a • x + b • y) ≤ a * p x + b * p y := by
    simpa only [smul_eq_mul] using hp_conv.2 (mem_univ x) (mem_univ y) ha hb hab
  have hsq1 : (p (a • x + b • y)) ^ 2 ≤ (a * p x + b * p y) ^ 2 :=
    sq_le_sq' (by linarith [hp0 (a • x + b • y), mul_nonneg ha (hp0 x), mul_nonneg hb (hp0 y)])
      hlin
  have hsq2 : (a * p x + b * p y) ^ 2 ≤ a * (p x) ^ 2 + b * (p y) ^ 2 := by
    have hrem : a * (p x) ^ 2 + b * (p y) ^ 2 - (a * p x + b * p y) ^ 2 =
        a * b * (p x - p y) ^ 2 := by
      have : a * (p x) ^ 2 + b * (p y) ^ 2 = (a + b) * (a * (p x) ^ 2 + b * (p y) ^ 2) := by
        rw [hab, one_mul]
      nlinarith
    have hnn : 0 ≤ a * b * (p x - p y) ^ 2 := by positivity
    linarith
  simp only [smul_eq_mul]
  linarith

private lemma lowerSemicontinuous_half_sq_ereal {F : Type*} [TopologicalSpace F] {p : F → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp_lsc : LowerSemicontinuous p) :
    LowerSemicontinuous (fun x : F ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | top => simp [isClosed_univ]
  | bot =>
    have hemp : (fun x : F ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, EReal.coe_ne_bot, mem_empty_iff_false]
    exact hemp ▸ isClosed_empty
  | coe r =>
    by_cases hr : r < 0
    · have hemp : (fun x : F ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) ⁻¹' Set.Iic (r : EReal) = ∅ := by
        ext x
        simp only [mem_preimage, mem_Iic, EReal.coe_le_coe_iff, mem_empty_iff_false, iff_false,
          not_le]
        have hnn : 0 ≤ 1 / 2 * (p x) ^ 2 := by positivity
        linarith
      exact hemp ▸ isClosed_empty
    · have hr0 : 0 ≤ r := le_of_not_gt hr
      have heq : (fun x : F ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) ⁻¹' Set.Iic (r : EReal) =
          p ⁻¹' Set.Iic (Real.sqrt (2 * r)) := by
        ext x
        simp only [mem_preimage, mem_Iic, EReal.coe_le_coe_iff]
        refine ⟨fun hx ↦ Real.le_sqrt_of_sq_le (by linarith), fun hx ↦ ?_⟩
        have hsq := pow_le_pow_left₀ (hp0 x) hx 2
        rw [Real.sq_sqrt (by linarith)] at hsq
        linarith
      exact heq ▸ hp_lsc.isClosed_preimage (Real.sqrt (2 * r))

/-- General Fenchel–Moreau equivalence for `IsSharpOperator` on a real Hilbert space
(`[CompleteSpace E]`): for any nonnegative convex lower semicontinuous `p : E → ℝ`,
`IsSharpOperator p s v` if and only if `v ∈ ∂((1/2 * p^2)⋆)(s)`. -/
theorem isSharpOperator_iff_mem_subdifferential_fenchelConjugate_half_sq_of_lsc [CompleteSpace E]
    {p : E → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp_conv : ConvexOn ℝ Set.univ p)
    (hp_lsc : LowerSemicontinuous p) (s v : E) :
    IsSharpOperator p s v ↔
      v ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal))) s := by
  have hepi : Convex ℝ {pair : E × ℝ | ((1 / 2 * (p pair.1) ^ 2 : ℝ) : EReal) ≤ pair.2} := by
    intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have hc := (convexOn_half_sq_of_nonneg_convexOn hp0 hp_conv).2 (mem_univ x₁) (mem_univ x₂)
      ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hc ⊢
    nlinarith
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hepi
    (lowerSemicontinuous_half_sq_ereal hp0 hp_lsc) (fun _ ↦ EReal.coe_ne_bot _)
  rw [isSharpOperator_iff_mem_subdifferential_half_sq]
  have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E)
    (f := fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) (x := v) (y := s)
    (by rw [flip_innerₗ]; exact congrFun hbiconj v)
  simpa only [flip_innerₗ] using hiff.symm

/-- **Fenchel–Moreau characterization of `IsSharpOperator`** on a real Hilbert space for a dual-norm
pair `(p, q)`: `IsSharpOperator p s v` holds if and only if `v ∈ ∂((1/2 * p^2)⋆)(s)`. -/
theorem isSharpOperator_iff_mem_subdifferential_fenchelConjugate_half_sq [CompleteSpace E]
    (hd : TauCeti.IsDualNormPair p q) (s v : E) :
    IsSharpOperator p s v ↔
      v ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal))) s := by
  have hp_conv : ConvexOn ℝ Set.univ p := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa only [smul_eq_mul, hd.smul_left, abs_of_nonneg ha, abs_of_nonneg hb] using
      hd.subadd_left (a • x) (b • y)⟩
  exact isSharpOperator_iff_mem_subdifferential_fenchelConjugate_half_sq_of_lsc hd.nonneg_left
    hp_conv hd.lowerSemicontinuous_left s v

/-- **Dual quadratic subdifferential characterization of `IsSharpOperator`** on a real Hilbert
space for a dual-norm pair `(p, q)`: `IsSharpOperator p s v` if and only if
`v ∈ ∂(1/2 * q^2)(s)`. -/
theorem isSharpOperator_iff_mem_subdifferential_half_dual_sq [CompleteSpace E]
    (hd : TauCeti.IsDualNormPair p q) (s v : E) :
    IsSharpOperator p s v ↔
      v ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ ((1 / 2 * (q y) ^ 2 : ℝ) : EReal)) s := by
  have hfun : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((1 / 2 * (p x) ^ 2 : ℝ) : EReal)) =
      fun y ↦ ((1 / 2 * (q y) ^ 2 : ℝ) : EReal) := funext (fenchelConjugate_half_sq hd)
  rw [← hfun]
  exact isSharpOperator_iff_mem_subdifferential_fenchelConjugate_half_sq hd s v

/-- At any sharp-operator output `v`, `⟪s, v⟫_ℝ = (p v) ^ 2` (unconditionally for any homogeneous
`p`). -/
theorem IsSharpOperator.inner_eq_norm_sq_of_smul {p : E → ℝ}
    (hp_smul : ∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) {s v : E} (hv : IsSharpOperator p s v) :
    ⟪s, v⟫_ℝ = (p v) ^ 2 := by
  have hpos : ∀ ε : ℝ, 0 < ε → ⟪s, v⟫_ℝ - (p v) ^ 2 ≤ ε / 2 * (p v) ^ 2 := fun ε hε ↦ by
    have htest := hv ((1 + ε) • v)
    rw [inner_smul_right, hp_smul, abs_of_nonneg (by linarith)] at htest
    exact le_of_mul_le_mul_left (by linarith : ε * (⟪s, v⟫_ℝ - (p v) ^ 2) ≤ ε * (ε / 2 * (p v) ^ 2))
      hε
  have hneg : ∀ ε : ℝ, 0 < ε → (p v) ^ 2 - ⟪s, v⟫_ℝ ≤ ε / 2 * (p v) ^ 2 := fun ε hε ↦ by
    set δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    have htest := hv ((1 - δ) • v)
    rw [inner_smul_right, hp_smul, abs_of_nonneg (sub_nonneg.2 (min_le_right ε 1))] at htest
    have hle := le_of_mul_le_mul_left
      (by linarith : δ * ((p v) ^ 2 - ⟪s, v⟫_ℝ) ≤ δ * (δ / 2 * (p v) ^ 2)) hδ
    exact hle.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left ε 1) zero_le_two) (sq_nonneg _))
  have hle_zero : ∀ a b : ℝ, 0 ≤ b → (∀ ε > 0, a ≤ ε / 2 * b) → a ≤ 0 := fun a b hb hall ↦ by
    by_contra! hgt
    rcases hb.eq_or_lt with rfl | hb_pos
    · linarith [hall 1 zero_lt_one]
    · have hbad := hall (a / b) (div_pos hgt hb_pos)
      have hcancel : (a / b) / 2 * b = a / 2 := by field_simp [hb_pos.ne']
      linarith
  have h1 := hle_zero (⟪s, v⟫_ℝ - (p v) ^ 2) ((p v) ^ 2) (sq_nonneg _) hpos
  have h2 := hle_zero ((p v) ^ 2 - ⟪s, v⟫_ℝ) ((p v) ^ 2) (sq_nonneg _) hneg
  linarith

/-- At any sharp-operator output `v` for a dual-norm pair `(p, q)`, `⟪s, v⟫_ℝ = (p v) ^ 2`. -/
theorem IsSharpOperator.inner_eq_norm_sq (hd : TauCeti.IsDualNormPair p q) {s v : E}
    (hv : IsSharpOperator p s v) : ⟪s, v⟫_ℝ = (p v) ^ 2 :=
  hv.inner_eq_norm_sq_of_smul hd.smul_left

/-- At any sharp-operator output `v` for a dual-norm pair `(p, q)`, `p v ≤ q s`. -/
theorem IsSharpOperator.norm_le_dual (hd : TauCeti.IsDualNormPair p q) {s v : E}
    (hv : IsSharpOperator p s v) : p v ≤ q s := by
  rcases (hd.nonneg_left v).eq_or_lt with hp0 | hp_pos
  · rw [← hp0]; exact hd.nonneg_right s
  · have hle : (p v) ^ 2 ≤ p v * q s := by
      rw [← hv.inner_eq_norm_sq hd, real_inner_comm]; exact hd.inner_le v s
    nlinarith

/-- At any sharp-operator output `v` for a dual-norm pair `(p, q)`, `p v = q s`. -/
theorem IsSharpOperator.norm_eq_dual (hd : TauCeti.IsDualNormPair p q) {s v : E}
    (hv : IsSharpOperator p s v) : p v = q s := by
  refine le_antisymm (hv.norm_le_dual hd) ?_
  have hlower : 1 / 2 * (q s) ^ 2 ≤ ⟪s, v⟫_ℝ - 1 / 2 * (p v) ^ 2 := by
    rcases (hd.nonneg_right s).eq_or_lt with hq0 | hq_pos
    · rw [← hq0]; simpa [hd.map_zero_left] using hv 0
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨w, hw, hqw⟩ := hd.exists_dual_right s (div_pos hε hq_pos)
      have htest := hv (q s • w)
      rw [inner_smul_right, hd.smul_left, abs_of_nonneg hq_pos.le, real_inner_comm] at htest
      have hp_sq : (q s * p w) ^ 2 ≤ (q s) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg hq_pos.le (hd.nonneg_left w)])
          (mul_le_of_le_one_right hq_pos.le hw)
      have hmul : q s * (q s - ε / q s) ≤ q s * ⟪w, s⟫_ℝ :=
        mul_le_mul_of_nonneg_left hqw hq_pos.le
      have hcancel : q s * (q s - ε / q s) = (q s) ^ 2 - ε := by field_simp [hq_pos.ne']
      linarith
  rw [hv.inner_eq_norm_sq hd] at hlower
  by_contra! hlt
  nlinarith [hd.nonneg_left v, hd.nonneg_right s]

/-- At any sharp-operator output `v` for a dual-norm pair `(p, q)`, `⟪s, v⟫_ℝ = (q s) ^ 2`. -/
theorem IsSharpOperator.inner_eq_dual_sq (hd : TauCeti.IsDualNormPair p q) {s v : E}
    (hv : IsSharpOperator p s v) : ⟪s, v⟫_ℝ = (q s) ^ 2 := by
  rw [hv.inner_eq_norm_sq hd, hv.norm_eq_dual hd]

/-- **Sharp-operator equivalence** for any dual-norm pair `(p, q)` (no completeness assumption):
`IsSharpOperator p s v` if and only if `p v ≤ q s` and `⟪s, v⟫_ℝ = (q s) ^ 2`. -/
theorem isSharpOperator_iff_norm_le_and_inner_eq (hd : TauCeti.IsDualNormPair p q) {s v : E} :
    IsSharpOperator p s v ↔ p v ≤ q s ∧ ⟪s, v⟫_ℝ = (q s) ^ 2 := by
  refine ⟨fun hv ↦ ⟨hv.norm_le_dual hd, hv.inner_eq_dual_sq hd⟩, fun ⟨hpv, hinner⟩ x ↦ ?_⟩
  have hsq : 0 ≤ 1 / 2 * (p x - q s) ^ 2 := by positivity
  have hin := hd.inner_le x s
  rw [real_inner_comm] at hin
  have hp_sq : (p v) ^ 2 ≤ (q s) ^ 2 :=
    sq_le_sq' (by linarith [hd.nonneg_left v, hd.nonneg_right s]) hpv
  linarith

/-- Positive and negative homogeneous scaling of `IsSharpOperator` for any homogeneous `p`:
if `IsSharpOperator p s v`, then `IsSharpOperator p (a • s) (a • v)` for all `a : ℝ`. -/
theorem IsSharpOperator.smul {p : E → ℝ} (hp_smul : ∀ (c : ℝ) (x : E), p (c • x) = |c| * p x)
    {s v : E} (hv : IsSharpOperator p s v) (a : ℝ) : IsSharpOperator p (a • s) (a • v) := by
  intro x
  by_cases ha : a = 0
  · subst ha
    have hp0 : p 0 = 0 := by simpa using hp_smul 0 0
    have hnn : 0 ≤ 1 / 2 * (p x) ^ 2 := by positivity
    simp only [zero_smul, inner_zero_left, hp0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
    linarith
  · have htest := hv (a⁻¹ • x)
    rw [inner_smul_right, hp_smul a⁻¹ x, abs_inv] at htest
    have hmul := mul_le_mul_of_nonneg_left htest (sq_nonneg a)
    have ha_abs : a ^ 2 * |a|⁻¹ ^ 2 = 1 := by
      rw [← sq_abs a, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (abs_ne_zero.2 ha))]
    have hinv : a ^ 2 * a⁻¹ = a := by field_simp [ha]
    have hlhs : a ^ 2 * (a⁻¹ * ⟪s, x⟫_ℝ - 1 / 2 * (|a|⁻¹ * p x) ^ 2) =
        ⟪a • s, x⟫_ℝ - 1 / 2 * (p x) ^ 2 := by
      rw [inner_smul_left, RCLike.conj_to_real]
      calc a ^ 2 * (a⁻¹ * ⟪s, x⟫_ℝ - 1 / 2 * (|a|⁻¹ * p x) ^ 2)
          = (a ^ 2 * a⁻¹) * ⟪s, x⟫_ℝ - 1 / 2 * (a ^ 2 * |a|⁻¹ ^ 2) * (p x) ^ 2 := by ring
        _ = a * ⟪s, x⟫_ℝ - 1 / 2 * (p x) ^ 2 := by rw [hinv, ha_abs, mul_one]
    have hrhs : a ^ 2 * (⟪s, v⟫_ℝ - 1 / 2 * (p v) ^ 2) =
        ⟪a • s, a • v⟫_ℝ - 1 / 2 * (p (a • v)) ^ 2 := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right, hp_smul a v, mul_pow, sq_abs]
      ring
    linarith

/-- Obtaining a sharp-operator solution from a norm-ball LMO vertex (`0 < ρ`):
`IsLinearMinOracle (normBall p ρ) s u → IsSharpOperator p s ((-(q s / ρ)) • u)`. -/
theorem isSharpOperator_of_isLinearMinOracle_normBall (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ}
    (hρ : 0 < ρ) {s u : E} (hu : IsLinearMinOracle (normBall p ρ) s u) :
    IsSharpOperator p s ((-(q s / ρ)) • u) := by
  rw [isSharpOperator_iff_norm_le_and_inner_eq hd]
  rw [isLinearMinOracle_normBall_iff hd hρ.le] at hu
  refine ⟨?_, ?_⟩
  · rw [hd.smul_left, abs_neg, abs_of_nonneg (div_nonneg (hd.nonneg_right s) hρ.le)]
    calc q s / ρ * p u ≤ q s / ρ * ρ :=
          mul_le_mul_of_nonneg_left hu.1 (div_nonneg (hd.nonneg_right s) hρ.le)
      _ = q s := div_mul_cancel₀ _ hρ.ne'
  · rw [inner_smul_right, hu.2]
    field_simp [hρ.ne']

/-- **Equivalence between sharp operator and norm-ball LMO** (`0 < ρ`, `0 < q s`):
`IsSharpOperator p s v ↔ IsLinearMinOracle (normBall p ρ) s ((-(ρ / q s)) • v)`. -/
theorem isSharpOperator_iff_isLinearMinOracle_normBall (hd : TauCeti.IsDualNormPair p q) {ρ : ℝ}
    (hρ : 0 < ρ) {s v : E} (hqs : 0 < q s) :
    IsSharpOperator p s v ↔ IsLinearMinOracle (normBall p ρ) s ((-(ρ / q s)) • v) := by
  rw [isSharpOperator_iff_norm_le_and_inner_eq hd, isLinearMinOracle_normBall_iff hd hρ.le]
  have hdiv : 0 < ρ / q s := div_pos hρ hqs
  rw [hd.smul_left, abs_neg, abs_of_nonneg hdiv.le, inner_smul_right]
  constructor
  · rintro ⟨hpv, hinner⟩
    refine ⟨(mul_le_mul_of_nonneg_left hpv hdiv.le).trans_eq (div_mul_cancel₀ _ hqs.ne'), ?_⟩
    rw [hinner]; field_simp [hqs.ne']
  · rintro ⟨hpv, hinner⟩
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hpv (div_pos hqs hρ).le
      have hc1 : q s / ρ * (ρ / q s * p v) = p v := by field_simp [hρ.ne', hqs.ne']
      have hc2 : q s / ρ * ρ = q s := by field_simp [hρ.ne']
      linarith
    · have hmul := congrArg (fun t : ℝ ↦ -(q s / ρ) * t) hinner
      have hl : -(q s / ρ) * (-(ρ / q s) * ⟪s, v⟫_ℝ) = ⟪s, v⟫_ℝ := by
        field_simp [hρ.ne', hqs.ne']
      have hr : -(q s / ρ) * -(ρ * q s) = (q s) ^ 2 := by field_simp [hρ.ne']
      linarith

end SubdiffSharp

/-! ### 4. Dual-norm smoothness and non-Euclidean descent lemma -/

section DualLipschitzGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted dual-norm `L`-smoothness on `X : Set E` with respect to `(p, q)`:
`0 ≤ L`, `f` has Fréchet derivative `innerSL ℝ (g x)` at every `x ∈ X`, and
`q (g x - g y) ≤ L * p (x - y)` for all `x, y ∈ X`. -/
def HasDualLipschitzGradOn (p q : E → ℝ) (L : ℝ) (f : E → ℝ) (g : E → E) (X : Set E) : Prop :=
  0 ≤ L ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ X, ∀ y ∈ X, q (g x - g y) ≤ L * p (x - y)

/-- Defining formula for `Optimization.HasDualLipschitzGradOn`. -/
theorem hasDualLipschitzGradOn_def (p q : E → ℝ) (L : ℝ) (f : E → ℝ) (g : E → E) (X : Set E) :
    HasDualLipschitzGradOn p q L f g X =
      (0 ≤ L ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, q (g x - g y) ≤ L * p (x - y)) := rfl

/-- Characterization of `Optimization.HasDualLipschitzGradOn`. -/
@[simp, grind =]
theorem hasDualLipschitzGradOn_iff {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E} {X : Set E} :
    HasDualLipschitzGradOn p q L f g X ↔
      0 ≤ L ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, q (g x - g y) ≤ L * p (x - y) := Iff.rfl

namespace HasDualLipschitzGradOn

variable {p q : E → ℝ} {L L' : ℝ} {f : E → ℝ} {g : E → E} {X X' : Set E}

/-- Nonnegativity of the smoothness constant `L`. -/
theorem nonneg (h : HasDualLipschitzGradOn p q L f g X) : 0 ≤ L := h.1

/-- Fréchet differentiability of `f` with Riesz gradient `g x` at every `x ∈ X`. -/
theorem hasFDerivAt (h : HasDualLipschitzGradOn p q L f g X) {x : E} (hx : x ∈ X) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.1 x hx

/-- Dual-norm gradient Lipschitz estimate `q (g x - g y) ≤ L * p (x - y)` on `X`. -/
theorem dual_norm_sub_le (h : HasDualLipschitzGradOn p q L f g X) {x y : E} (hx : x ∈ X)
    (hy : y ∈ X) : q (g x - g y) ≤ L * p (x - y) := h.2.2 x hx y hy

/-- Domain restriction of `HasDualLipschitzGradOn` to any subset `X' ⊆ X`. -/
theorem subset (h : HasDualLipschitzGradOn p q L f g X) (hX' : X' ⊆ X) :
    HasDualLipschitzGradOn p q L f g X' :=
  ⟨h.nonneg, fun _ hx ↦ h.hasFDerivAt (hX' hx),
    fun _ hx _ hy ↦ h.dual_norm_sub_le (hX' hx) (hX' hy)⟩

/-- Increasing `L ≤ L'` preserves `HasDualLipschitzGradOn` when `0 ≤ p`. -/
theorem mono_const (h : HasDualLipschitzGradOn p q L f g X) (hp0 : ∀ z, 0 ≤ p z) (hLL' : L ≤ L') :
    HasDualLipschitzGradOn p q L' f g X :=
  ⟨h.nonneg.trans hLL', fun _ hx ↦ h.hasFDerivAt hx, fun _ hx _ hy ↦
    (h.dual_norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right hLL' (hp0 _))⟩

/-- Negating `(f, g)` preserves `HasDualLipschitzGradOn` for a dual-norm pair `(p, q)`. -/
theorem neg (h : HasDualLipschitzGradOn p q L f g X) (hd : TauCeti.IsDualNormPair p q) :
    HasDualLipschitzGradOn p q L (-f) (-g) X := by
  refine ⟨h.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt hx).neg
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (g x) (g y), hd.neg_right]
    exact h.dual_norm_sub_le hx hy

/-- Global Euclidean `L`-smoothness (`TauCeti.HasLipschitzGrad L f g`) implies
`HasDualLipschitzGradOn norm norm L f g X` on any subset `X`. -/
theorem of_hasLipschitzGrad (h : TauCeti.HasLipschitzGrad L f g) :
    HasDualLipschitzGradOn norm norm L f g X :=
  ⟨h.nonneg, fun x _ ↦ h.hasFDerivAt x, fun x _ y _ ↦ h.lipschitz x y⟩

/-- **Non-Euclidean descent lemma** (without finite-dimensionality): if `(f, g)` satisfies
`HasDualLipschitzGradOn p q L f g X` with dual-norm pair `(p, q)` on a convex set `X`, then
for all `x, y ∈ X`, `f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * (p (y - x)) ^ 2`. -/
theorem apply_le (h : HasDualLipschitzGradOn p q L f g X) (hd : TauCeti.IsDualNormPair p q)
    (hX : Convex ℝ X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * (p (y - x)) ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - t * ⟪g x, y - x⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem : x + t • (y - x) ∈ X := hX.add_smul_sub_mem hx hy ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) ⟪g (x + t • (y - x)), y - x⟫_ℝ t := by
      simpa [Function.comp_def] using (h.hasFDerivAt hmem).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫_ℝ) ⟪g x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, y - x⟫_ℝ
    simpa only [ψ, ψ', inner_sub_left] using hcomp.fun_sub hlin
  have hbound : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |ψ' t₁ - ψ' t₂| ≤ (L * (p (y - x)) ^ 2) * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hm1 := hX.add_smul_sub_mem hx hy ht₁
    have hm2 := hX.add_smul_sub_mem hx hy ht₂
    have hq_le : q (g (x + t₁ • (y - x)) - g (x + t₂ • (y - x))) ≤
        L * |t₁ - t₂| * p (y - x) := by
      have hlip := h.dual_norm_sub_le hm1 hm2
      rw [show (x + t₁ • (y - x)) - (x + t₂ • (y - x)) = (t₁ - t₂) • (y - x) by module,
        hd.smul_left] at hlip
      linarith
    have hdiff : ψ' t₁ - ψ' t₂ =
        ⟪y - x, g (x + t₁ • (y - x)) - g (x + t₂ • (y - x))⟫_ℝ := by
      dsimp only [ψ']
      rw [← inner_sub_left, real_inner_comm]
      congr 1
      abel
    have hring : p (y - x) * (L * |t₁ - t₂| * p (y - x)) = (L * (p (y - x)) ^ 2) * |t₁ - t₂| := by
      ring
    have hmul := mul_le_mul_of_nonneg_left hq_le (hd.nonneg_left (y - x))
    refine abs_le.2 ⟨?_, ?_⟩
    · have h1 := hd.inner_le (y - x) (-(g (x + t₁ • (y - x)) - g (x + t₂ • (y - x))))
      rw [hd.neg_right, inner_neg_right, ← hdiff] at h1
      linarith
    · have h1 := hd.inner_le (y - x) (g (x + t₁ • (y - x)) - g (x + t₂ • (y - x)))
      rw [← hdiff] at h1
      linarith
  have hcont : ContinuousOn ψ' (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    set C := L * (p (y - x)) ^ 2
    have hC : 0 ≤ C := mul_nonneg h.nonneg (sq_nonneg _)
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t' ht' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 : C * |t' - t| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist.le hC
    have hring : C * (ε / (C + 1)) + ε / (C + 1) = ε := by
      have hden : C + 1 ≠ 0 := by linarith
      field_simp [hden]
    linarith [hbound t' ht' t ht, show (0 : ℝ) < ε / (C + 1) from div_pos hε (by linarith)]
  have hint : IntervalIntegrable ψ' volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hMaj : IntervalIntegrable (fun t : ℝ ↦ t * (L * (p (y - x)) ^ 2)) volume 0 1 :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hmono : (∫ t in (0 : ℝ)..1, ψ' t) ≤ ∫ t in (0 : ℝ)..1, t * (L * (p (y - x)) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint hMaj fun t ht ↦ ?_
    have hlip := h.dual_norm_sub_le (hX.add_smul_sub_mem hx hy ht) hx
    rw [add_sub_cancel_left, hd.smul_left, abs_of_nonneg ht.1] at hlip
    have hin := hd.inner_le (y - x) (g (x + t • (y - x)) - g x)
    rw [real_inner_comm] at hin
    exact hin.trans ((mul_le_mul_of_nonneg_left hlip (hd.nonneg_left (y - x))).trans_eq (by ring))
  have hrhs : (∫ t in (0 : ℝ)..1, t * (L * (p (y - x)) ^ 2)) = L / 2 * (p (y - x)) ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  have hlhs : ψ 1 - ψ 0 = f y - f x - ⟪g x, y - x⟫_ℝ := by
    simp only [ψ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  linarith

/-- Two-sided dual-norm Taylor sandwich on a convex set `X`. -/
theorem abs_sub_sub_inner_le (h : HasDualLipschitzGradOn p q L f g X)
    (hd : TauCeti.IsDualNormPair p q) (hX : Convex ℝ X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ L / 2 * (p (y - x)) ^ 2 := by
  refine abs_le.2 ⟨?_, by linarith [h.apply_le hd hX hx hy]⟩
  have hneg := (h.neg hd).apply_le hd hX hx hy
  simp only [Pi.neg_apply, inner_neg_left] at hneg
  linarith

end HasDualLipschitzGradOn

end DualLipschitzGrad

/-! ### 5. Modular product max-norm and sum dual norm on `PiLp 2 F` -/

section ModularNorms

variable {ι : Type*} [Fintype ι] {F : ι → Type*}

/-- Block-weighted modular max-norm on `PiLp 2 F`: `max_{i : ι} (p i (x i) / ρ i)` (evaluating to
`0` when `ι` is empty, `0 ≤ p i`, and `0 < ρ i`). -/
def modularMaxNorm (p : ∀ i, F i → ℝ) (ρ : ι → ℝ) (x : PiLp 2 F) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (p i (x i) / ρ i) : ℝ≥0) : ℝ)

/-- Defining formula for `Optimization.modularMaxNorm`. -/
theorem modularMaxNorm_def (p : ∀ i, F i → ℝ) (ρ : ι → ℝ) (x : PiLp 2 F) :
    modularMaxNorm p ρ x =
      ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (p i (x i) / ρ i) : ℝ≥0) : ℝ) := rfl

/-- `modularMaxNorm` is unconditionally nonnegative. -/
theorem modularMaxNorm_nonneg (p : ∀ i, F i → ℝ) (ρ : ι → ℝ) (x : PiLp 2 F) :
    0 ≤ modularMaxNorm p ρ x := NNReal.coe_nonneg _

/-- Block-weighted modular sum dual norm `∑ i : ι, ρ i * q i (s i)` on `PiLp 2 F`. -/
def modularSumNorm (q : ∀ i, F i → ℝ) (ρ : ι → ℝ) (s : PiLp 2 F) : ℝ :=
  ∑ i : ι, ρ i * q i (s i)

/-- Defining formula for `Optimization.modularSumNorm`. -/
theorem modularSumNorm_def (q : ∀ i, F i → ℝ) (ρ : ι → ℝ) (s : PiLp 2 F) :
    modularSumNorm q ρ s = ∑ i : ι, ρ i * q i (s i) := rfl

/-- `modularSumNorm` is nonnegative whenever `0 ≤ ρ i` and `0 ≤ q i`. -/
theorem modularSumNorm_nonneg {q : ∀ i, F i → ℝ} (hq : ∀ i v, 0 ≤ q i v) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (s : PiLp 2 F) : 0 ≤ modularSumNorm q ρ s :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i) (hq i (s i))

/-- Each normalized block norm `p i (x i) / ρ i` is bounded above by `modularMaxNorm p ρ x`
when `0 ≤ p i` and `0 < ρ i`. -/
theorem div_le_modularMaxNorm {p : ∀ i, F i → ℝ} (hp : ∀ i v, 0 ≤ p i v) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (x : PiLp 2 F) (i : ι) :
    p i (x i) / ρ i ≤ modularMaxNorm p ρ x := by
  have hnn : 0 ≤ p i (x i) / ρ i := div_nonneg (hp i (x i)) (hρ i).le
  have hle : Real.toNNReal (p i (x i) / ρ i) ≤
      Finset.univ.sup fun j : ι ↦ Real.toNNReal (p j (x j) / ρ j) :=
    Finset.le_sup (f := fun j : ι ↦ Real.toNNReal (p j (x j) / ρ j)) (Finset.mem_univ i)
  calc p i (x i) / ρ i = ((Real.toNNReal (p i (x i) / ρ i) : ℝ≥0) : ℝ) :=
        (Real.coe_toNNReal _ hnn).symm
    _ ≤ modularMaxNorm p ρ x := NNReal.coe_le_coe.2 hle

/-- Upper-bound characterization of `modularMaxNorm`: `modularMaxNorm p ρ x ≤ C` if and only if
`0 ≤ C` and `p i (x i) / ρ i ≤ C` for every `i : ι` (when `0 ≤ p i` and `0 < ρ i`). -/
theorem modularMaxNorm_le_iff {p : ∀ i, F i → ℝ} (hp : ∀ i v, 0 ≤ p i v) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) {x : PiLp 2 F} {C : ℝ} :
    modularMaxNorm p ρ x ≤ C ↔ 0 ≤ C ∧ ∀ i : ι, p i (x i) / ρ i ≤ C := by
  refine ⟨fun hC ↦ ⟨(modularMaxNorm_nonneg p ρ x).trans hC,
    fun i ↦ (div_le_modularMaxNorm hp hρ x i).trans hC⟩, fun ⟨hC, hall⟩ ↦ ?_⟩
  rw [modularMaxNorm_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe]
  exact Finset.sup_le fun i _ ↦ (Real.toNNReal_le_toNNReal_iff hC).2 (hall i)

variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

/-- **Modular dual-norm pair theorem on `PiLp 2 F`**: if `(p i, q i)` is a dual-norm pair on each
block `F i` and `0 < ρ i`, then `(modularMaxNorm p ρ, modularSumNorm q ρ)` is a dual-norm pair on
`PiLp 2 F`. -/
theorem isDualNormPair_modularMaxNorm_modularSumNorm {p q : ∀ i, F i → ℝ}
    (hd : ∀ i, TauCeti.IsDualNormPair (p i) (q i)) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) :
    TauCeti.IsDualNormPair (modularMaxNorm p ρ) (modularSumNorm q ρ) := by
  classical
  have hp0 : ∀ i v, 0 ≤ p i v := fun i ↦ (hd i).nonneg_left
  have hq0 : ∀ i v, 0 ≤ q i v := fun i ↦ (hd i).nonneg_right
  refine ⟨modularMaxNorm_nonneg p ρ, modularSumNorm_nonneg hq0 (fun i ↦ (hρ i).le), ?_, ?_, ?_, ?_,
    ?_⟩
  · intro c x
    have hle : ∀ (d : ℝ) (y : PiLp 2 F), modularMaxNorm p ρ (d • y) ≤ |d| * modularMaxNorm p ρ y :=
      fun d y ↦ (modularMaxNorm_le_iff hp0 hρ).2
        ⟨mul_nonneg (abs_nonneg d) (modularMaxNorm_nonneg p ρ y), fun i ↦ by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, (hd i).smul_left, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_modularMaxNorm hp0 hρ y i) (abs_nonneg d)⟩
    by_cases hc : c = 0
    · subst hc; exact le_antisymm (by simpa using hle 0 x) (by simp [modularMaxNorm_nonneg])
    · refine le_antisymm (hle c x) ?_
      have hback := hle c⁻¹ (c • x)
      rw [inv_smul_smul₀ hc, abs_inv, mul_comm |c|⁻¹] at hback
      linarith [(le_mul_inv_iff₀ (abs_pos.2 hc)).1 hback]
  · intro c s
    simp only [modularSumNorm_def, WithLp.ofLp_smul, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hd i).smul_right]; ring
  · intro x s
    rw [PiLp.inner_apply, modularSumNorm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := (hd i).inner_le (x i) (s i)
    have h2 : p i (x i) * q i (s i) = (p i (x i) / ρ i) * (ρ i * q i (s i)) := by
      field_simp [(hρ i).ne']
    have h3 : (p i (x i) / ρ i) * (ρ i * q i (s i)) ≤
        modularMaxNorm p ρ x * (ρ i * q i (s i)) :=
      mul_le_mul_of_nonneg_right (div_le_modularMaxNorm hp0 hρ x i)
        (mul_nonneg (hρ i).le (hq0 i (s i)))
    linarith
  · intro x ε hε
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun i : ι ↦ Real.toNNReal (p i (x i) / ρ i))
      have hmax : modularMaxNorm p ρ x = p i₀ (x i₀) / ρ i₀ := by
        rw [modularMaxNorm_def, ← Finset.sup'_eq_sup hne, hi₀,
          Real.coe_toNNReal _ (div_nonneg (hp0 i₀ (x i₀)) (hρ i₀).le)]
      obtain ⟨v₀, hv₀, hqx⟩ := (hd i₀).exists_dual_left (x i₀) (mul_pos hε (hρ i₀))
      let s : PiLp 2 F := WithLp.toLp 2 (Function.update (0 : ∀ i, F i) i₀ ((ρ i₀)⁻¹ • v₀))
      refine ⟨s, ?_, ?_⟩
      · rw [modularSumNorm_def, Finset.sum_eq_single i₀]
        · simp only [s, Function.update_self, (hd i₀).smul_right,
            abs_of_nonneg (inv_nonneg.2 (hρ i₀).le)]
          have hcancel : ρ i₀ * ((ρ i₀)⁻¹ * q i₀ v₀) = q i₀ v₀ := by field_simp [(hρ i₀).ne']
          linarith
        · intro i _ hi
          simp [s, Function.update_of_ne hi, (hd i).map_zero_right]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      · rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
        · simp only [s, Function.update_self, inner_smul_right]
          have hmul : (ρ i₀)⁻¹ * (p i₀ (x i₀) - ε * ρ i₀) ≤ (ρ i₀)⁻¹ * ⟪x i₀, v₀⟫_ℝ :=
            mul_le_mul_of_nonneg_left hqx (inv_nonneg.2 (hρ i₀).le)
          have hcancel : (ρ i₀)⁻¹ * (p i₀ (x i₀) - ε * ρ i₀) = p i₀ (x i₀) / ρ i₀ - ε := by
            field_simp [(hρ i₀).ne']
          linarith
        · intro i _ hi
          simp [s, Function.update_of_ne hi]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
      refine ⟨0, ?_, ?_⟩
      · simp [modularSumNorm_def]
      · simp only [modularMaxNorm_def, Finset.univ_eq_empty, Finset.sup_empty, NNReal.bot_eq_zero,
          NNReal.coe_zero, zero_sub, inner_zero_right]
        linarith
  · intro s ε hε
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_pos.2 hne
      have hex : ∀ i : ι, ∃ u : F i,
          p i u ≤ 1 ∧ q i (s i) - ε / ((Fintype.card ι : ℝ) * ρ i) ≤ ⟪u, s i⟫_ℝ :=
        fun i ↦ (hd i).exists_dual_right (s i) (div_pos hε (mul_pos hcard (hρ i)))
      choose u hu1 huin using hex
      let x : PiLp 2 F := WithLp.toLp 2 (fun i ↦ ρ i • u i)
      refine ⟨x, ?_, ?_⟩
      · refine (modularMaxNorm_le_iff hp0 hρ).2 ⟨zero_le_one, fun i ↦ ?_⟩
        simp only [x, (hd i).smul_left, abs_of_nonneg (hρ i).le]
        have hcancel : ρ i * p i (u i) / ρ i = p i (u i) := by field_simp [(hρ i).ne']
        linarith [hu1 i]
      · rw [PiLp.inner_apply, modularSumNorm_def]
        have hsum : ∑ i : ι, (ρ i * q i (s i) - ε / (Fintype.card ι : ℝ)) ≤
            ∑ i : ι, ⟪x i, s i⟫_ℝ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [x, inner_smul_left, RCLike.conj_to_real]
          have hmul := mul_le_mul_of_nonneg_left (huin i) (hρ i).le
          have hcancel : ρ i * (q i (s i) - ε / ((Fintype.card ι : ℝ) * ρ i)) =
              ρ i * q i (s i) - ε / (Fintype.card ι : ℝ) := by
            field_simp [(hρ i).ne', hcard.ne']
          linarith
        have hconst : ∑ _i : ι, ε / (Fintype.card ι : ℝ) = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard.ne']
        rw [Finset.sum_sub_distrib, hconst] at hsum
        exact hsum
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
      refine ⟨0, ?_, ?_⟩
      · simp [modularMaxNorm_def]
      · simp only [modularSumNorm_def, Finset.univ_eq_empty, Finset.sum_empty, zero_sub,
          inner_zero_left]
        linarith

/-- **Modular norm-ball LMO block splitting**: for `0 ≤ r` and `0 < ρ i`, minimizing `⟪s, ·⟫_ℝ`
over `normBall (modularMaxNorm p ρ) r` splits into independent LMOs on `normBall (p i) (r * ρ i)`
for every block `i : ι`. -/
theorem isLinearMinOracle_normBall_modularMaxNorm_iff {p q : ∀ i, F i → ℝ}
    (hd : ∀ i, TauCeti.IsDualNormPair (p i) (q i)) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    {r : ℝ} (hr : 0 ≤ r) (s v : PiLp 2 F) :
    IsLinearMinOracle (normBall (modularMaxNorm p ρ) r) s v ↔
      ∀ i : ι, IsLinearMinOracle (normBall (p i) (r * ρ i)) (s i) (v i) := by
  have hmod := isDualNormPair_modularMaxNorm_modularSumNorm hd hρ
  rw [isLinearMinOracle_normBall_iff hmod hr, modularMaxNorm_le_iff (fun i ↦ (hd i).nonneg_left) hρ]
  simp_rw [isLinearMinOracle_normBall_iff (hd _) (mul_nonneg hr (hρ _).le)]
  have hdiv_iff : ∀ i : ι, p i (v i) / ρ i ≤ r ↔ p i (v i) ≤ r * ρ i := fun i ↦ div_le_iff₀ (hρ i)
  constructor
  · rintro ⟨⟨_, hv⟩, hsum⟩ i
    refine ⟨(hdiv_iff i).1 (hv i), ?_⟩
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ ⟪s j, v j⟫_ℝ + r * ρ j * q j (s j) := by
      intro j _
      have hj := (hd j).inner_le (v j) (-s j)
      rw [(hd j).neg_right (s j), inner_neg_right, real_inner_comm] at hj
      have hj2 : p j (v j) * q j (s j) ≤ (r * ρ j) * q j (s j) :=
        mul_le_mul_of_nonneg_right ((hdiv_iff j).1 (hv j)) ((hd j).nonneg_right (s j))
      linarith
    have hsum0 : ∑ j : ι, (⟪s j, v j⟫_ℝ + r * ρ j * q j (s j)) = 0 := by
      rw [Finset.sum_add_distrib, ← PiLp.inner_apply, hsum, modularSumNorm_def, Finset.mul_sum]
      have hring : ∑ j : ι, r * (ρ j * q j (s j)) = ∑ j : ι, r * ρ j * q j (s j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    linarith [(Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1 hsum0 i (Finset.mem_univ i)]
  · intro hall
    refine ⟨⟨hr, fun i ↦ (hdiv_iff i).2 (hall i).1⟩, ?_⟩
    rw [PiLp.inner_apply, modularSumNorm_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hall i).2]; ring

end ModularNorms

/-! ### 6. Linear and square-root decay optimization recurrences -/

section Recurrences

/-- Zero-based geometric contraction recurrence with nonnegative additive bias: if `0 ≤ η`,
`0 < β ≤ 1`, and `u (j + 1) ≤ (1 - β) * u j + η` for all `j : ℕ`, then
`u k ≤ η / β + (1 - β) ^ k * u 0` for every `k : ℕ`. -/
theorem le_of_linear_recurrence_const_zero {u : ℕ → ℝ} {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hrec : ∀ j : ℕ, u (j + 1) ≤ (1 - β) * u j + η) (k : ℕ) :
    u k ≤ η / β + (1 - β) ^ k * u 0 := by
  induction k with
  | zero =>
    have hdiv : 0 ≤ η / β := div_nonneg hη hβ0.le
    simp only [pow_zero, one_mul]
    linarith
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hβ1)
    have hcancel : (1 - β) * (η / β) + η = η / β := by field_simp [hβ0.ne']; ring
    rw [pow_succ']
    nlinarith [hrec k]

/-- One-based geometric contraction recurrence with nonnegative additive bias: if `0 ≤ η`,
`0 < β ≤ 1`, and `u j ≤ (1 - β) * u (j - 1) + η` for all `2 ≤ j`, then for every `1 ≤ k`,
`u k ≤ η / β + (1 - β) ^ (k - 1) * u 1`. -/
theorem le_of_linear_recurrence_const {u : ℕ → ℝ} {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hrec : ∀ j : ℕ, 2 ≤ j → u j ≤ (1 - β) * u (j - 1) + η) {k : ℕ}
    (hk : 1 ≤ k) :
    u k ≤ η / β + (1 - β) ^ (k - 1) * u 1 := by
  have hw := le_of_linear_recurrence_const_zero (u := fun n ↦ u (n + 1)) hη hβ0 hβ1
    (fun j ↦ by simpa using hrec (j + 2) (by omega)) (k - 1)
  rwa [Nat.sub_add_cancel hk] at hw

private lemma sqrt_decay_step_factor {k : ℕ} (hk : 4 ≤ k) :
    (1 - 1 / (2 * Real.sqrt k)) * (1 + 1 / (2 * ((k : ℝ) - 1))) ≤ 1 - 1 / (4 * Real.sqrt k) := by
  have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt k := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt k := by linarith
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
  have hdiff : (1 - 1 / (4 * Real.sqrt k)) -
      (1 - 1 / (2 * Real.sqrt k)) * (1 + 1 / (2 * ((k : ℝ) - 1))) =
      (Real.sqrt k - 2) / (4 * ((k : ℝ) - 1)) := by
    field_simp [hsqrt_pos.ne', hkm1_pos.ne']; nlinarith [hsq]
  linarith [div_nonneg (sub_nonneg.2 hsqrt_ge) (by linarith : (0 : ℝ) ≤ 4 * ((k : ℝ) - 1))]

private lemma sqrt_decay_ratio_le {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt k / Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 1 + 1 / (2 * ((k : ℝ) - 1)) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hsqrt_km1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    rw [hkm1_cast]; exact Real.sqrt_pos.2 hkm1_pos
  rw [div_le_iff₀ hsqrt_km1_pos]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hsqrt_km1_pos.le)
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity), hkm1_cast]
  have hdiff : (1 + 1 / (2 * ((k : ℝ) - 1))) ^ 2 * ((k : ℝ) - 1) - (k : ℝ) =
      1 / (4 * ((k : ℝ) - 1)) := by field_simp [hkm1_pos.ne']; ring
  linarith [show (0 : ℝ) ≤ 1 / (4 * ((k : ℝ) - 1)) by positivity]

/-- **$O(1/\sqrt{k})$ square-root decay recurrence**: if `0 ≤ c` and
`u j ≤ (1 - 1 / (2 * √j)) * u (j - 1) + c / j` for all `2 ≤ j`, then for all `1 ≤ k`,
`u k ≤ max (2 * u 1) (4 * c) / √k`. -/
theorem le_div_sqrt_of_sqrt_decay_recurrence {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hrec : ∀ j : ℕ, 2 ≤ j → u j ≤ (1 - 1 / (2 * Real.sqrt j)) * u (j - 1) + c / j)
    {k : ℕ} (hk : 1 ≤ k) :
    u k ≤ max (2 * u 1) (4 * c) / Real.sqrt k := by
  set Q : ℝ := max (2 * u 1) (4 * c)
  have hQ_nn : 0 ≤ Q := le_trans (mul_nonneg (by norm_num) hc) (le_max_right _ _)
  have hu1_le : u 1 ≤ Q / 2 := by linarith [le_max_left (2 * u 1) (4 * c)]
  have hc_le : c ≤ Q / 4 := by linarith [le_max_right (2 * u 1) (4 * c)]
  have one_sub_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ 1 - 1 / (2 * Real.sqrt n) := fun n hn ↦ by
    have h1 : 1 ≤ Real.sqrt n := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    have hdiv : 1 / (2 * Real.sqrt n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hu2_le : u 2 ≤ 5 / 8 * Q := by
    have h2 := hrec 2 (by norm_num)
    simp only [Nat.reduceSub, Nat.cast_ofNat] at h2
    have hs1 := mul_le_mul_of_nonneg_left hu1_le (one_sub_nn 2 (by norm_num))
    have hs2 : (1 - 1 / (2 * Real.sqrt 2)) * (Q / 2) ≤ Q / 2 :=
      mul_le_of_le_one_left (by linarith)
        (by linarith [show 0 ≤ 1 / (2 * Real.sqrt 2) by positivity])
    linarith
  have hu3_le : u 3 ≤ 53 / 96 * Q := by
    have h3 := hrec 3 (by norm_num)
    simp only [Nat.reduceSub, Nat.cast_ofNat] at h3
    have hsqrt3_hi : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hcoef_ub : 1 - 1 / (2 * Real.sqrt 3) ≤ 3 / 4 := by
      have hinv : (1 : ℝ) / 4 ≤ 1 / (2 * Real.sqrt 3) := by
        rw [one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
      linarith
    have hs1 := mul_le_mul_of_nonneg_left hu2_le (one_sub_nn 3 (by norm_num))
    have hs2 := mul_le_mul_of_nonneg_right hcoef_ub (by positivity : 0 ≤ 5 / 8 * Q)
    linarith
  have hmain : ∀ m : ℕ, 1 ≤ m → u m ≤ Q / Real.sqrt m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases le_or_gt m 3 with hm3 | hm4
      · rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
        · simp only [Nat.cast_one, Real.sqrt_one, div_one]; linarith
        · have h58 : (5 : ℝ) / 8 ≤ 1 / Real.sqrt 2 := by
            rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          exact hu2_le.trans ((mul_le_mul_of_nonneg_right h58 hQ_nn).trans_eq
            (by rw [one_div_mul_eq_div, Nat.cast_ofNat]))
        · have h53 : (53 : ℝ) / 96 ≤ 1 / Real.sqrt 3 := by
            rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          exact hu3_le.trans ((mul_le_mul_of_nonneg_right h53 hQ_nn).trans_eq
            (by rw [one_div_mul_eq_div, Nat.cast_ofNat]))
      · have ihm1 := ih (m - 1) (by omega) (by omega)
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.2 hm_pos
        have hcoef_nn := one_sub_nn m (by omega)
        have h1 : u m ≤ (1 - 1 / (2 * Real.sqrt m)) * (Q / Real.sqrt ((m - 1 : ℕ) : ℝ)) +
            Q / (4 * m) := by
          have hs1 := mul_le_mul_of_nonneg_left ihm1 hcoef_nn
          have hs2 : c / m ≤ Q / (4 * m) := by
            rw [show Q / (4 * m) = (Q / 4) / m by ring]
            exact div_le_div_of_nonneg_right hc_le hm_pos.le
          linarith [hrec m (by omega)]
        have hkm1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) :=
          Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m - 1))
        have hinv : Q / Real.sqrt ((m - 1 : ℕ) : ℝ) ≤
            (1 + 1 / (2 * ((m : ℝ) - 1))) * (Q / Real.sqrt m) := by
          have hdiv : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) ≤
              (1 + 1 / (2 * ((m : ℝ) - 1))) / Real.sqrt m := by
            rw [div_le_div_iff₀ hkm1_pos hsqrt_m_pos, one_mul]
            exact (div_le_iff₀ hkm1_pos).1 (sqrt_decay_ratio_le (k := m) (by omega))
          calc Q / Real.sqrt ((m - 1 : ℕ) : ℝ) = Q * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ)) := by ring
            _ ≤ Q * ((1 + 1 / (2 * ((m : ℝ) - 1))) / Real.sqrt m) :=
                mul_le_mul_of_nonneg_left hdiv hQ_nn
            _ = (1 + 1 / (2 * ((m : ℝ) - 1))) * (Q / Real.sqrt m) := by ring
        have h2 : (1 - 1 / (2 * Real.sqrt m)) * (Q / Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
            (1 - 1 / (4 * Real.sqrt m)) * (Q / Real.sqrt m) := by
          calc (1 - 1 / (2 * Real.sqrt m)) * (Q / Real.sqrt ((m - 1 : ℕ) : ℝ))
              ≤ (1 - 1 / (2 * Real.sqrt m)) *
                  ((1 + 1 / (2 * ((m : ℝ) - 1))) * (Q / Real.sqrt m)) :=
                mul_le_mul_of_nonneg_left hinv hcoef_nn
            _ = ((1 - 1 / (2 * Real.sqrt m)) * (1 + 1 / (2 * ((m : ℝ) - 1)))) *
                  (Q / Real.sqrt m) := by ring
            _ ≤ (1 - 1 / (4 * Real.sqrt m)) * (Q / Real.sqrt m) :=
                mul_le_mul_of_nonneg_right (sqrt_decay_step_factor hm4)
                  (div_nonneg hQ_nn hsqrt_m_pos.le)
        have hcancel : (1 - 1 / (4 * Real.sqrt m)) * (Q / Real.sqrt m) + Q / (4 * m) =
            Q / Real.sqrt m := by
          have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
          field_simp [hsqrt_m_pos.ne', hm_pos.ne']; nlinarith [hsq]
        linarith
  exact hmain k hk

/-- Simplified $O(1/\sqrt{k})$ decay bound when the initial iterate satisfies `u 1 ≤ 2 * c`:
`u k ≤ 4 * c / √k` for every `1 ≤ k`. -/
theorem le_four_mul_div_sqrt_of_sqrt_decay_recurrence {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu1 : u 1 ≤ 2 * c)
    (hrec : ∀ j : ℕ, 2 ≤ j → u j ≤ (1 - 1 / (2 * Real.sqrt j)) * u (j - 1) + c / j)
    {k : ℕ} (hk : 1 ≤ k) :
    u k ≤ 4 * c / Real.sqrt k := by
  have h := le_div_sqrt_of_sqrt_decay_recurrence hc hrec hk
  rwa [max_eq_right (by linarith)] at h

end Recurrences

/-! ### 7. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Rescaled Euclidean norms `x ↦ a * ‖x‖` and `v ↦ a⁻¹ * ‖v‖` (`0 < a`) form a dual-norm pair
on any real inner product space. -/
theorem isDualNormPair_smul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) :
    TauCeti.IsDualNormPair (fun x : E ↦ a * ‖x‖) (fun v : E ↦ a⁻¹ * ‖v‖) := by
  refine TauCeti.IsDualNormPair.of_exists_dual_eq
    (fun x ↦ mul_nonneg ha.le (norm_nonneg x))
    (fun v ↦ mul_nonneg (inv_nonneg.2 ha.le) (norm_nonneg v))
    (fun c x ↦ by rw [norm_smul, Real.norm_eq_abs]; ring)
    (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs]; ring)
    (fun x v ↦ ?_) (fun x ↦ ?_) (fun v ↦ ?_)
  · have hmul : (a * ‖x‖) * (a⁻¹ * ‖v‖) = ‖x‖ * ‖v‖ := by field_simp [ha.ne']
    exact hmul ▸ real_inner_le_norm x v
  · by_cases hx : x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      refine ⟨(a / ‖x‖) • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha.le hxn.le), div_mul_cancel₀ _ hxn.ne',
          inv_mul_cancel₀ ha.ne']
      · rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hxn.ne']
  · by_cases hv : v = 0
    · exact ⟨0, by simp, by simp [hv]⟩
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine ⟨(a⁻¹ / ‖v‖) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (inv_nonneg.2 ha.le) hvn.le),
          div_mul_cancel₀ _ hvn.ne', mul_inv_cancel₀ ha.ne']
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; field_simp [hvn.ne']

/-- Concrete positive LMO witness on `ℝ`: `3` is an LMO vertex on `normBall norm 3` in direction
`-2`. -/
theorem isLinearMinOracle_normBall_real_witness :
    IsLinearMinOracle (normBall (norm : ℝ → ℝ) 3) (-2 : ℝ) 3 := by
  have h := isLinearMinOracle_normBall_norm (E := ℝ) (by norm_num : (0 : ℝ) ≤ 3) (-2 : ℝ)
  have hne : (-2 : ℝ) ≠ 0 := by norm_num
  simpa [hne, norm_neg, Real.norm_of_nonneg, smul_eq_mul] using h

/-- Concrete sharp-operator witness on `ℝ`: `IsSharpOperator norm 3 3`. -/
theorem isSharpOperator_real_witness : IsSharpOperator (norm : ℝ → ℝ) (3 : ℝ) 3 := by
  rw [isSharpOperator_iff_norm_le_and_inner_eq TauCeti.isDualNormPair_norm]
  norm_num [Real.norm_eq_abs, inner]

/-- Concrete non-Euclidean dual-norm smoothness and descent witness on `ℝ`: for
`f x = 1 / 2 * x ^ 2`, `g x = x`, `p x = 2 * |x|`, `q v = 2⁻¹ * |v|`, and `L = 1 / 4`, `(f, g)`
satisfies `HasDualLipschitzGradOn p q (1 / 4) f g (Set.Icc (-2) 2)` and descent at `(-1, 2)`. -/
theorem hasDualLipschitzGradOn_real_apply_le_witness :
    HasDualLipschitzGradOn (fun x : ℝ ↦ 2 * ‖x‖) (fun v : ℝ ↦ (2 : ℝ)⁻¹ * ‖v‖) (1 / 4)
      (fun x : ℝ ↦ 1 / 2 * x ^ 2) id (Set.Icc (-2) 2) ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (-1 : ℝ) ^ 2 + ⟪(-1 : ℝ), 2 - (-1 : ℝ)⟫_ℝ +
          (1 / 4) / 2 * (2 * ‖2 - (-1 : ℝ)‖) ^ 2 := by
  have hdual := isDualNormPair_smul_norm (E := ℝ) (by norm_num : (0 : ℝ) < 2)
  have hsmooth : HasDualLipschitzGradOn (fun x : ℝ ↦ 2 * ‖x‖) (fun v : ℝ ↦ (2 : ℝ)⁻¹ * ‖v‖)
      (1 / 4) (fun x : ℝ ↦ 1 / 2 * x ^ 2) id (Set.Icc (-2) 2) := by
    refine ⟨by norm_num, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · have hd : HasDerivAt (fun z : ℝ ↦ 1 / 2 * z ^ 2) x x := by
        convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
        simp
      rw [hasFDerivAt_iff_hasDerivAt]
      simpa [innerSL_apply_apply, inner] using hd
    · simp only [id_eq]; linarith
  exact ⟨hsmooth, hsmooth.apply_le hdual (convex_Icc (-2) 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩⟩

/-- Concrete weighted modular-splitting LMO witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` with block
weights `(2, 3)`, radius `5`, and direction `(-1, 4)`: the LMO vertex splits coordinatewise into
`(10, -15)`. -/
theorem isLinearMinOracle_normBall_modularMaxNorm_fin2_witness :
    IsLinearMinOracle
      (normBall (modularMaxNorm (fun _ : Fin 2 ↦ (norm : ℝ → ℝ))
        (fun i : Fin 2 ↦ if i = 0 then 2 else 3)) 5)
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -1 else 4))
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 10 else -15)) := by
  have hw : ∀ i : Fin 2, 0 < (if i = 0 then (2 : ℝ) else 3) := fun i ↦ by fin_cases i <;> norm_num
  rw [isLinearMinOracle_normBall_modularMaxNorm_iff (fun _ ↦ TauCeti.isDualNormPair_norm)
    hw (by norm_num)]
  intro i
  rw [isLinearMinOracle_normBall_iff TauCeti.isDualNormPair_norm
    (mul_nonneg (by norm_num) (hw i).le)]
  fin_cases i <;> norm_num [inner]

/-- Concrete weighted modular sharp-operator witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` induced from
the modular norm-ball LMO vertex `(10, -15)` scaled by `-(14 / 5)`. -/
theorem isSharpOperator_modularMaxNorm_fin2_witness :
    IsSharpOperator
      (modularMaxNorm (fun _ : Fin 2 ↦ (norm : ℝ → ℝ))
        (fun i : Fin 2 ↦ if i = 0 then 2 else 3))
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -1 else 4))
      ((-(14 / 5 : ℝ)) • WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 10 else -15)) := by
  have hw : ∀ i : Fin 2, 0 < (if i = 0 then (2 : ℝ) else 3) := fun i ↦ by fin_cases i <;> norm_num
  have hmod := isDualNormPair_modularMaxNorm_modularSumNorm
    (F := fun _ : Fin 2 ↦ ℝ) (fun _ ↦ TauCeti.isDualNormPair_norm) hw
  have hq : modularSumNorm (fun _ : Fin 2 ↦ (norm : ℝ → ℝ))
      (fun i : Fin 2 ↦ if i = 0 then 2 else 3)
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -1 else 4)) = 14 := by
    simp [modularSumNorm_def, Fin.sum_univ_two]
    norm_num
  have hsharp := isSharpOperator_of_isLinearMinOracle_normBall hmod (by norm_num : (0 : ℝ) < 5)
    isLinearMinOracle_normBall_modularMaxNorm_fin2_witness
  simpa only [hq] using hsharp

/-- **Sharpness counterexample for the exponent `k - 1` in `le_of_linear_recurrence_const`**:
replacing `(1 - β) ^ (k - 1)` by `(1 - β) ^ k` fails already at `k = 2` for a nonnegative sequence
with `u 1 = 1`, `η = 1 / 100 > 0`, and `β = 1 / 2 ∈ (0, 1)`. -/
theorem exists_linear_recurrence_const_pow_self_false :
    ∃ (u : ℕ → ℝ) (η β : ℝ) (k : ℕ),
      (∀ j : ℕ, 1 ≤ j → 0 ≤ u j) ∧ 0 < η ∧ 0 < β ∧ β < 1 ∧ 2 ≤ k ∧
      (∀ j : ℕ, 2 ≤ j → u j ≤ (1 - β) * u (j - 1) + η) ∧
      η / β + (1 - β) ^ k * u 1 < u k := by
  let u : ℕ → ℝ := Nat.rec 0 (fun j val ↦ if j = 0 then 1 else (1 - 1 / 2) * val + 1 / 100)
  have hu_nn : ∀ j : ℕ, 0 ≤ u j := fun j ↦ by
    induction j with
    | zero => norm_num [u]
    | succ j ih =>
      change 0 ≤ if j = 0 then (1 : ℝ) else (1 - 1 / 2) * u j + 1 / 100
      split_ifs <;> linarith
  refine ⟨u, 1 / 100, 1 / 2, 2, fun j _ ↦ hu_nn j, by norm_num, by norm_num, by norm_num,
    by norm_num, fun j hj ↦ ?_, ?_⟩
  · cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => omega
      | succ m => simp [u]
  · have hu1 : u 1 = 1 := by simp [u]
    have hu2 : u 2 = 51 / 100 := by
      change (if (1 : ℕ) = 0 then (1 : ℝ) else (1 - 1 / 2) * u 1 + 1 / 100) = 51 / 100
      rw [hu1]; norm_num
    rw [hu1, hu2]; norm_num

/-- **Sharpness counterexample for the factor `2 * u 1` in `le_div_sqrt_of_sqrt_decay_recurrence`**:
replacing `max (2 * u 1) (4 * c)` by `max (u 1) (4 * c)` fails already at `k = 2` for a
nonnegative sequence satisfying the recurrence for all `1 ≤ j` with `u 0 = 6`, `u 1 = 4`, and
`c = 1 > 0`. -/
theorem exists_sqrt_decay_recurrence_without_two_mul_false :
    ∃ (u : ℕ → ℝ) (c : ℝ), 0 < c ∧ (∀ j : ℕ, 0 ≤ u j) ∧
      (∀ j : ℕ, 1 ≤ j → u j ≤ (1 - 1 / (2 * Real.sqrt j)) * u (j - 1) + c / j) ∧
      max (u 1) (4 * c) / Real.sqrt 2 < u 2 := by
  let u : ℕ → ℝ := Nat.rec 6 fun j val ↦
    (1 - 1 / (2 * Real.sqrt (j + 1))) * val + 1 / (j + 1)
  have hu_nn : ∀ j : ℕ, 0 ≤ u j := fun j ↦ by
    induction j with
    | zero => norm_num [u]
    | succ j ih =>
      change 0 ≤ (1 - 1 / (2 * Real.sqrt (j + 1))) * u j + 1 / (j + 1)
      have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hsq : 1 ≤ Real.sqrt ((j : ℝ) + 1) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
      have hcoef : 0 ≤ 1 - 1 / (2 * Real.sqrt ((j : ℝ) + 1)) := by
        have hdiv : 1 / (2 * Real.sqrt ((j : ℝ) + 1)) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith)
        linarith
      exact add_nonneg (mul_nonneg hcoef ih) (by positivity)
  have hu1 : u 1 = 4 := by
    change (1 - 1 / (2 * Real.sqrt ((0 : ℕ) + 1))) * 6 + 1 / ((0 : ℕ) + 1) = 4; norm_num
  have hu2 : u 2 = (1 - 1 / (2 * Real.sqrt 2)) * 4 + 1 / 2 := by
    change (1 - 1 / (2 * Real.sqrt ((1 : ℕ) + 1))) * u 1 + 1 / ((1 : ℕ) + 1) = _
    rw [hu1]; norm_num
  refine ⟨u, 1, zero_lt_one, hu_nn, fun j hj ↦ ?_, ?_⟩
  · cases j with
    | zero => omega
    | succ j' =>
      change (1 - 1 / (2 * Real.sqrt ((j' : ℝ) + 1))) * u j' + 1 / ((j' : ℝ) + 1) ≤ _; simp
  · rw [hu1, hu2]
    norm_num only [max_self]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hlt : 6 < 9 / 2 * Real.sqrt 2 := by
      have hsq : (6 : ℝ) ^ 2 < (9 / 2 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    rw [div_lt_iff₀ hsqrt2_pos]
    calc 4 < 9 / 2 * Real.sqrt 2 - 2 := by linarith
      _ = ((1 - 1 / (2 * Real.sqrt 2)) * 4 + 1 / 2) * Real.sqrt 2 := by
          field_simp [hsqrt2_pos.ne']; ring

end Witnesses

end Optimization

end
