/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Moduli of Continuity and the Banach Space `C_ρ[0, 1]`

This module defines admissible moduli of continuity `ρ : ℝ → ℝ` and constructs the Banach space
`C_ρ[0, 1]` (`IntegralHolder.ModulusSpace`) of functions on `unitInterval` with finite
`ρ`-modulus seminorm, proving automatic continuity from finiteness of the difference-quotient
supremum, continuous linear embedding into `C(unitInterval, ℝ)`, and norm completeness.

## Main declarations

* `IntegralHolder.IsModulusOfContinuity`, `IntegralHolder.isModulusOfContinuity_iff`,
  `IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg`,
  `IntegralHolder.IsModulusOfContinuity.tendsto_nhdsWithin_zero`,
  `IntegralHolder.isModulusOfContinuity_rpow`, `IntegralHolder.isModulusOfContinuity_id`,
  `IntegralHolder.isModulusOfContinuity_smul_of_pos`: admissible moduli of continuity `ρ : ℝ → ℝ`.
* `IntegralHolder.modulusSemiNorm`, `IntegralHolder.MemModulusSpace`,
  `IntegralHolder.modulusNorm`: extended `ρ`-modulus seminorm, membership predicate, and norm.
* `IntegralHolder.continuous_of_iSup_div_modulus_ne_top`,
  `IntegralHolder.memModulusSpace_mk_of_iSup_div_modulus_ne_top`: automatic continuity on `[0, 1]`
  from finiteness of the `ρ`-difference-quotient supremum.
* `IntegralHolder.abs_sub_le_modulusSemiNorm_mul`, `IntegralHolder.abs_sub_le_modulusNorm_mul`,
  `IntegralHolder.norm_le_modulusNorm_mul`, `IntegralHolder.ModulusSpace`: increment bounds,
  continuous embedding `C_ρ[0, 1] ↪ C[0, 1]`, and Banach space structure on `ModulusSpace ρ`.
-/

@[expose] public section

namespace IntegralHolder

open Filter Metric Set Topology
open scoped ENNReal NNReal

section ModulusOfContinuity

/-- Admissible modulus of continuity `ρ : ℝ → ℝ`: `ρ 0 = 0`, strictly positive on `(0, ∞)`,
nondecreasing on `[0, ∞)`, and right-continuous at `0`. -/
class IsModulusOfContinuity (ρ : ℝ → ℝ) : Prop where
  /-- Vanishing at `0`. -/
  map_zero : ρ 0 = 0
  /-- Strict positivity for strictly positive arguments. -/
  pos_of_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < ρ ε
  /-- Monotonicity on `[0, ∞)`. -/
  monotoneOn : MonotoneOn ρ (Set.Ici 0)
  /-- Right-continuity at `0` within `[0, ∞)`. -/
  continuousWithinAt_zero : ContinuousWithinAt ρ (Set.Ici 0) 0

@[grind =]
theorem isModulusOfContinuity_iff {ρ : ℝ → ℝ} :
    IsModulusOfContinuity ρ ↔
      ρ 0 = 0 ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < ρ ε) ∧ MonotoneOn ρ (Set.Ici 0) ∧
        ContinuousWithinAt ρ (Set.Ici 0) 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every admissible modulus of continuity `ρ` is nonnegative on `[0, ∞)`. -/
theorem IsModulusOfContinuity.nonneg_of_nonneg {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ ρ ε := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · exact (IsModulusOfContinuity.map_zero (ρ := ρ)).symm.le
  · exact (IsModulusOfContinuity.pos_of_pos hpos).le

/-- Every admissible modulus of continuity `ρ` tends to `0` along `𝓝[≥] 0`. -/
theorem IsModulusOfContinuity.tendsto_nhdsWithin_zero {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ] :
    Tendsto ρ (𝓝[≥] 0) (𝓝 0) := by
  have ht := (IsModulusOfContinuity.continuousWithinAt_zero (ρ := ρ)).tendsto
  rwa [IsModulusOfContinuity.map_zero (ρ := ρ)] at ht

/-- Power functions `t ↦ t ^ γ` (`0 < γ`) are admissible moduli of continuity. -/
theorem isModulusOfContinuity_rpow {γ : ℝ} (hγ : 0 < γ) :
    IsModulusOfContinuity (fun t : ℝ ↦ t ^ γ) where
  map_zero := Real.zero_rpow hγ.ne'
  pos_of_pos _ hε := Real.rpow_pos_of_pos hε γ
  monotoneOn _ hx _ _ hxy := Real.rpow_le_rpow hx hxy hγ.le
  continuousWithinAt_zero := (Real.continuousAt_rpow_const _ _ (Or.inr hγ.le)).continuousWithinAt

/-- The identity map `t ↦ t` is an admissible modulus of continuity. -/
theorem isModulusOfContinuity_id : IsModulusOfContinuity (fun t : ℝ ↦ t) where
  map_zero := rfl
  pos_of_pos _ hε := hε
  monotoneOn := monotone_id.monotoneOn _
  continuousWithinAt_zero := continuous_id.continuousWithinAt

/-- Canonical Lipschitz modulus instance `t ↦ t` on `ℝ`. -/
instance (priority := low) instIsModulusOfContinuityId : IsModulusOfContinuity (fun t : ℝ ↦ t) :=
  isModulusOfContinuity_id

/-- Positive scalar multiples of an admissible modulus of continuity are admissible. -/
theorem isModulusOfContinuity_smul_of_pos {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ] {c : ℝ}
    (hc : 0 < c) : IsModulusOfContinuity (fun t ↦ c * ρ t) where
  map_zero := by simp [IsModulusOfContinuity.map_zero (ρ := ρ)]
  pos_of_pos _ hε := mul_pos hc (IsModulusOfContinuity.pos_of_pos hε)
  monotoneOn _ hx _ hy hxy :=
    mul_le_mul_of_nonneg_left (IsModulusOfContinuity.monotoneOn hx hy hxy) hc.le
  continuousWithinAt_zero :=
    continuousWithinAt_const.mul (IsModulusOfContinuity.continuousWithinAt_zero (ρ := ρ))

end ModulusOfContinuity

section ModulusSpaceDefs

/-- Extended `ρ`-modulus seminorm of `x : C(unitInterval, ℝ)` in `ℝ≥0∞`. -/
noncomputable def modulusSemiNorm (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) : ℝ≥0∞ :=
  ⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
    ENNReal.ofReal (|x t - x s| / ρ (dist t s))

/-- Definitional expansion of `IntegralHolder.modulusSemiNorm`. -/
theorem modulusSemiNorm_def (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) :
    modulusSemiNorm ρ x = ⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
      ENNReal.ofReal (|x t - x s| / ρ (dist t s)) := rfl

/-- Membership predicate for the modulus-of-continuity space `C_ρ[0, 1]`. -/
def MemModulusSpace (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) : Prop := modulusSemiNorm ρ x ≠ ⊤

/-- Definitional expansion of `IntegralHolder.MemModulusSpace`. -/
theorem memModulusSpace_def (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) :
    MemModulusSpace ρ x = (modulusSemiNorm ρ x ≠ ⊤) := rfl

@[simp, grind =] theorem memModulusSpace_iff (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) :
    MemModulusSpace ρ x ↔ modulusSemiNorm ρ x ≠ ⊤ := Iff.rfl

/-- Norm `|x 0| + (modulusSemiNorm ρ x).toReal` on `C_ρ[0, 1]`. -/
noncomputable def modulusNorm (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) : ℝ :=
  |x 0| + (modulusSemiNorm ρ x).toReal

/-- Definitional expansion of `IntegralHolder.modulusNorm`. -/
theorem modulusNorm_def (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) :
    modulusNorm ρ x = |x 0| + (modulusSemiNorm ρ x).toReal := rfl

/-- The modulus norm `modulusNorm ρ x` is always nonnegative. -/
theorem modulusNorm_nonneg (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) : 0 ≤ modulusNorm ρ x :=
  add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

/-- Any bare function `x : unitInterval → ℝ` whose `ρ`-difference-quotient supremum is finite
for an admissible modulus of continuity `ρ` is automatically continuous on `unitInterval`. -/
theorem continuous_of_iSup_div_modulus_ne_top {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x : unitInterval → ℝ}
    (hx : (⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
      ENNReal.ofReal (|x t - x s| / ρ (dist t s))) ≠ ⊤) :
    Continuous x := by
  let S : ℝ≥0∞ := ⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
    ENNReal.ofReal (|x t - x s| / ρ (dist t s))
  let K : ℝ := S.toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hinc : ∀ t s : unitInterval, |x t - x s| ≤ K * ρ (dist t s) := fun t s ↦ by
    rcases eq_or_ne t s with rfl | hts
    · simp [IsModulusOfContinuity.map_zero (ρ := ρ)]
    · have hle : ENNReal.ofReal (|x t - x s| / ρ (dist t s)) ≤ S :=
        le_iSup_of_le t (le_iSup_of_le s (le_iSup_of_le hts le_rfl))
      exact (div_le_iff₀ (IsModulusOfContinuity.pos_of_pos (dist_pos.mpr hts))).mp
        ((ENNReal.ofReal_le_iff_le_toReal hx).mp hle)
  have hlim : Tendsto (fun u : ℝ ↦ (K + 1) * ρ u) (𝓝[≥] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (IsModulusOfContinuity.tendsto_nhdsWithin_zero (ρ := ρ))
  refine Metric.continuous_iff.mpr fun s ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hρ_nn : 0 ≤ ρ (dist t s) := IsModulusOfContinuity.nonneg_of_nonneg dist_nonneg
  have hlt : |(K + 1) * ρ (dist t s)| < ε := by
    simpa only [Real.dist_eq, sub_zero] using hclose dist_nonneg
      (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using ht)
  rw [Real.dist_eq]
  calc |x t - x s| ≤ K * ρ (dist t s) := hinc t s
    _ ≤ (K + 1) * ρ (dist t s) := mul_le_mul_of_nonneg_right (by linarith) hρ_nn
    _ ≤ |(K + 1) * ρ (dist t s)| := le_abs_self _
    _ < ε := hlt

/-- Every bare function `x : unitInterval → ℝ` with finite `ρ`-difference-quotient supremum
for an admissible modulus `ρ` defines an element of `C_ρ[0, 1]`. -/
theorem memModulusSpace_mk_of_iSup_div_modulus_ne_top {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x : unitInterval → ℝ}
    (hx : (⨆ (t : unitInterval) (s : unitInterval) (_ : t ≠ s),
      ENNReal.ofReal (|x t - x s| / ρ (dist t s))) ≠ ⊤) :
    MemModulusSpace ρ ⟨x, continuous_of_iSup_div_modulus_ne_top hx⟩ :=
  hx

/-- Increment bound `|x t - x s| ≤ (modulusSemiNorm ρ x).toReal * ρ (dist t s)`. -/
theorem abs_sub_le_modulusSemiNorm_mul {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) (t s : unitInterval) :
    |x t - x s| ≤ (modulusSemiNorm ρ x).toReal * ρ (dist t s) := by
  rcases eq_or_ne t s with rfl | hts
  · simp [IsModulusOfContinuity.map_zero (ρ := ρ)]
  · have hle : ENNReal.ofReal (|x t - x s| / ρ (dist t s)) ≤ modulusSemiNorm ρ x := by
      rw [modulusSemiNorm_def]; exact le_iSup_of_le t (le_iSup_of_le s (le_iSup_of_le hts le_rfl))
    exact (div_le_iff₀ (IsModulusOfContinuity.pos_of_pos (dist_pos.mpr hts))).mp
      ((ENNReal.ofReal_le_iff_le_toReal hx).mp hle)

/-- Increment bound `|x t - x s| ≤ modulusNorm ρ x * ρ (dist t s)`. -/
theorem abs_sub_le_modulusNorm_mul {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) (t s : unitInterval) :
    |x t - x s| ≤ modulusNorm ρ x * ρ (dist t s) :=
  (abs_sub_le_modulusSemiNorm_mul hx t s).trans <| mul_le_mul_of_nonneg_right
    (by rw [modulusNorm_def]; exact le_add_of_nonneg_left (abs_nonneg _))
    (IsModulusOfContinuity.nonneg_of_nonneg dist_nonneg)

/-- Continuous embedding bound `‖x‖ ≤ max 1 (ρ 1) * modulusNorm ρ x` for `x ∈ C_ρ[0, 1]`. -/
theorem norm_le_modulusNorm_mul {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) :
    ‖x‖ ≤ max 1 (ρ 1) * modulusNorm ρ x := by
  refine (x.norm_le (mul_nonneg (le_max_of_le_left zero_le_one)
    (modulusNorm_nonneg ρ x))).mpr fun t ↦ ?_
  have hdist : dist t 0 ≤ 1 := by
    simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.2.1] using t.2.2
  have hsub : |x t - x 0| ≤ (modulusSemiNorm ρ x).toReal * ρ 1 :=
    (abs_sub_le_modulusSemiNorm_mul hx t 0).trans (mul_le_mul_of_nonneg_left
      (IsModulusOfContinuity.monotoneOn dist_nonneg zero_le_one hdist) ENNReal.toReal_nonneg)
  have htri : |x t| ≤ |x 0| + |x t - x 0| := by
    simpa only [add_sub_cancel] using abs_add_le (x 0) (x t - x 0)
  calc ‖x t‖ = |x t| := Real.norm_eq_abs _
    _ ≤ |x 0| + (modulusSemiNorm ρ x).toReal * ρ 1 := htri.trans (add_le_add le_rfl hsub)
    _ ≤ max 1 (ρ 1) * |x 0| + (modulusSemiNorm ρ x).toReal * max 1 (ρ 1) :=
      add_le_add (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ENNReal.toReal_nonneg)
    _ = max 1 (ρ 1) * modulusNorm ρ x := by rw [modulusNorm_def]; ring

@[simp, grind =] theorem modulusSemiNorm_zero (ρ : ℝ → ℝ) : modulusSemiNorm ρ 0 = 0 := by
  simp [modulusSemiNorm_def]

/-- The zero function belongs to `C_ρ[0, 1]`. -/
theorem memModulusSpace_zero (ρ : ℝ → ℝ) : MemModulusSpace ρ 0 := by simp

@[simp, grind =] theorem modulusNorm_zero (ρ : ℝ → ℝ) : modulusNorm ρ 0 = 0 := by
  simp [modulusNorm_def]

@[simp, grind =] theorem modulusSemiNorm_neg (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) :
    modulusSemiNorm ρ (-x) = modulusSemiNorm ρ x := by
  simp only [modulusSemiNorm_def, ContinuousMap.neg_apply]
  congr 1; ext t; congr 1; ext s; congr 1; ext _; rw [neg_sub_neg, abs_sub_comm]

/-- Negation preserves membership in `C_ρ[0, 1]`. -/
theorem memModulusSpace_neg {ρ : ℝ → ℝ} {x : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) :
    MemModulusSpace ρ (-x) := by simpa [MemModulusSpace] using hx

@[simp, grind =] theorem modulusNorm_neg (ρ : ℝ → ℝ) (x : C(unitInterval, ℝ)) :
    modulusNorm ρ (-x) = modulusNorm ρ x := by simp [modulusNorm_def]

/-- Subadditivity of `modulusSemiNorm` for an admissible modulus `ρ`. -/
theorem modulusSemiNorm_add_le {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ] (x y : C(unitInterval, ℝ)) :
    modulusSemiNorm ρ (x + y) ≤ modulusSemiNorm ρ x + modulusSemiNorm ρ y := by
  rw [modulusSemiNorm_def]
  refine iSup_le fun t ↦ iSup_le fun s ↦ iSup_le fun hts ↦ ?_
  have hnn : 0 ≤ ρ (dist t s) := IsModulusOfContinuity.nonneg_of_nonneg dist_nonneg
  have hpt : |(x + y) t - (x + y) s| / ρ (dist t s) ≤
      |x t - x s| / ρ (dist t s) + |y t - y s| / ρ (dist t s) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hnn
    simpa only [ContinuousMap.add_apply, add_sub_add_comm] using abs_add_le (x t - x s) (y t - y s)
  refine (ENNReal.ofReal_le_ofReal hpt).trans ?_
  rw [ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hnn) (div_nonneg (abs_nonneg _) hnn)]
  gcongr <;> rw [modulusSemiNorm_def] <;>
    exact le_iSup_of_le t (le_iSup_of_le s (le_iSup_of_le hts le_rfl))

/-- Addition preserves membership in `C_ρ[0, 1]`. -/
theorem memModulusSpace_add {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x y : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) (hy : MemModulusSpace ρ y) :
    MemModulusSpace ρ (x + y) := by
  rw [memModulusSpace_iff, ← lt_top_iff_ne_top] at hx hy ⊢
  exact (modulusSemiNorm_add_le x y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

/-- Subtraction preserves membership in `C_ρ[0, 1]`. -/
theorem memModulusSpace_sub {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x y : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) (hy : MemModulusSpace ρ y) :
    MemModulusSpace ρ (x - y) := by
  rw [sub_eq_add_neg]; exact memModulusSpace_add hx (memModulusSpace_neg hy)

/-- Scalar homogeneity of `modulusSemiNorm`. -/
theorem modulusSemiNorm_smul (ρ : ℝ → ℝ) (c : ℝ) (x : C(unitInterval, ℝ)) :
    modulusSemiNorm ρ (c • x) = ENNReal.ofReal |c| * modulusSemiNorm ρ x := by
  simp only [modulusSemiNorm_def, ContinuousMap.smul_apply, smul_eq_mul]
  have hmul : ∀ t s : unitInterval, ENNReal.ofReal (|c * x t - c * x s| / ρ (dist t s)) =
      ENNReal.ofReal |c| * ENNReal.ofReal (|x t - x s| / ρ (dist t s)) := fun t s ↦ by
    rw [← mul_sub, abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c)]
  simp_rw [hmul, ← ENNReal.mul_iSup]

/-- Scalar multiplication preserves membership in `C_ρ[0, 1]`. -/
theorem memModulusSpace_smul {ρ : ℝ → ℝ} (c : ℝ) {x : C(unitInterval, ℝ)}
    (hx : MemModulusSpace ρ x) : MemModulusSpace ρ (c • x) := by
  rw [memModulusSpace_iff, modulusSemiNorm_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx

/-- Triangle inequality for `modulusNorm` on `C_ρ[0, 1]`. -/
theorem modulusNorm_add_le {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x y : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) (hy : MemModulusSpace ρ y) :
    modulusNorm ρ (x + y) ≤ modulusNorm ρ x + modulusNorm ρ y := by
  have hsemi := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
    (modulusSemiNorm_add_le x y)).trans_eq (ENNReal.toReal_add hx hy)
  calc modulusNorm ρ (x + y)
      ≤ (|x 0| + |y 0|) + ((modulusSemiNorm ρ x).toReal + (modulusSemiNorm ρ y).toReal) :=
        add_le_add (abs_add_le (x 0) (y 0)) hsemi
    _ = modulusNorm ρ x + modulusNorm ρ y := by simp only [modulusNorm_def]; ring

/-- Absolute homogeneity of `modulusNorm`. -/
theorem modulusNorm_smul (ρ : ℝ → ℝ) (c : ℝ) (x : C(unitInterval, ℝ)) :
    modulusNorm ρ (c • x) = |c| * modulusNorm ρ x := by
  rw [modulusNorm_def, modulusNorm_def, ContinuousMap.smul_apply, smul_eq_mul, abs_mul,
    modulusSemiNorm_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), mul_add]

/-- Definiteness of `modulusNorm` on `C_ρ[0, 1]`. -/
theorem modulusNorm_eq_zero_iff {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]
    {x : C(unitInterval, ℝ)} (hx : MemModulusSpace ρ x) : modulusNorm ρ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp <| le_antisymm
    ((norm_le_modulusNorm_mul hx).trans_eq (by rw [h, mul_zero])) (norm_nonneg x),
   fun h ↦ h ▸ modulusNorm_zero ρ⟩

end ModulusSpaceDefs

/-- The Banach space `C_ρ[0, 1]` of continuous functions on `unitInterval` with finite
`ρ`-modulus seminorm. -/
structure ModulusSpace (ρ : ℝ → ℝ) where
  /-- The underlying continuous function on `unitInterval`. -/
  toContinuousMap : C(unitInterval, ℝ)
  /-- Finiteness of the `ρ`-modulus seminorm. -/
  mem : MemModulusSpace ρ toContinuousMap

private lemma abs_apply_zero_sub_le_of_tendsto {u : ℕ → C(unitInterval, ℝ)}
    {F : C(unitInterval, ℝ)} (hF : Tendsto u atTop (𝓝 F)) (N : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, |(u n - u N) 0| ≤ C) : |(F - u N) 0| ≤ C := by
  have hev : Tendsto (fun n ↦ u n 0) atTop (𝓝 (F 0)) :=
    ((continuous_eval_const (0 : unitInterval)).tendsto F).comp hF
  have hsub : Tendsto (fun n ↦ (u n - u N) 0) atTop (𝓝 ((F - u N) 0)) := by
    simpa only [ContinuousMap.sub_apply] using hev.sub tendsto_const_nhds
  exact le_of_tendsto hsub.abs ((eventually_ge_atTop N).mono hbound)

namespace ModulusSpace

section BasicOps

variable {ρ : ℝ → ℝ}

/-- Function coercion viewing `x : ModulusSpace ρ` as a function `unitInterval → ℝ`. -/
instance instFunLike : FunLike (ModulusSpace ρ) unitInterval ℝ where
  coe x := x.toContinuousMap
  coe_injective x y h := by cases x; cases y; congr; exact DFunLike.coe_injective h

@[simp] theorem toContinuousMap_apply (x : ModulusSpace ρ) (t : unitInterval) :
    x.toContinuousMap t = x t := rfl

@[simp] theorem coe_mk (f : C(unitInterval, ℝ)) (hf : MemModulusSpace ρ f) :
    ⇑(⟨f, hf⟩ : ModulusSpace ρ) = f := rfl

/-- Pointwise extensionality on `ModulusSpace ρ`. -/
@[ext] theorem ext {x y : ModulusSpace ρ} (h : ∀ t, x t = y t) : x = y := DFunLike.ext x y h

/-- Injectivity of `ModulusSpace.toContinuousMap`. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : ModulusSpace ρ → C(unitInterval, ℝ)) :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t

/-- Zero element of `ModulusSpace ρ`. -/
instance instZero : Zero (ModulusSpace ρ) := ⟨⟨0, memModulusSpace_zero ρ⟩⟩

/-- Pointwise negation on `ModulusSpace ρ`. -/
instance instNeg : Neg (ModulusSpace ρ) := ⟨fun x ↦ ⟨-x.toContinuousMap, memModulusSpace_neg x.mem⟩⟩

/-- Real scalar multiplication on `ModulusSpace ρ`. -/
instance instSMul : SMul ℝ (ModulusSpace ρ) :=
  ⟨fun c x ↦ ⟨c • x.toContinuousMap, memModulusSpace_smul c x.mem⟩⟩

/-- Natural-number scalar multiplication on `ModulusSpace ρ`. -/
instance instSMulNat : SMul ℕ (ModulusSpace ρ) := ⟨fun n x ↦ ⟨n • x.toContinuousMap, by
  rw [← Nat.cast_smul_eq_nsmul ℝ]; exact memModulusSpace_smul (n : ℝ) x.mem⟩⟩

/-- Integer scalar multiplication on `ModulusSpace ρ`. -/
instance instSMulInt : SMul ℤ (ModulusSpace ρ) := ⟨fun n x ↦ ⟨n • x.toContinuousMap, by
  rw [← Int.cast_smul_eq_zsmul ℝ]; exact memModulusSpace_smul (n : ℝ) x.mem⟩⟩

@[simp] theorem toContinuousMap_zero : (0 : ModulusSpace ρ).toContinuousMap = 0 := rfl

@[simp] theorem toContinuousMap_neg (x : ModulusSpace ρ) :
    (-x).toContinuousMap = -x.toContinuousMap := rfl

@[simp] theorem toContinuousMap_smul (c : ℝ) (x : ModulusSpace ρ) :
    (c • x).toContinuousMap = c • x.toContinuousMap := rfl

@[simp] theorem zero_apply (t : unitInterval) : (0 : ModulusSpace ρ) t = 0 := rfl

@[simp] theorem neg_apply (x : ModulusSpace ρ) (t : unitInterval) : (-x) t = -x t := rfl

@[simp] theorem smul_apply (c : ℝ) (x : ModulusSpace ρ) (t : unitInterval) :
    (c • x) t = c * x t := rfl

/-- The norm on `ModulusSpace ρ`, defined by `modulusNorm ρ`. -/
noncomputable instance instNorm : Norm (ModulusSpace ρ) where
  norm x := modulusNorm ρ x.toContinuousMap

/-- Expansion of the norm on `ModulusSpace ρ`. -/
theorem norm_def (x : ModulusSpace ρ) :
    ‖x‖ = |x 0| + (modulusSemiNorm ρ x.toContinuousMap).toReal := rfl

end BasicOps

section Banach

variable {ρ : ℝ → ℝ} [IsModulusOfContinuity ρ]

/-- Pointwise addition on `ModulusSpace ρ`. -/
instance instAdd : Add (ModulusSpace ρ) :=
  ⟨fun x y ↦ ⟨x.toContinuousMap + y.toContinuousMap, memModulusSpace_add x.mem y.mem⟩⟩

/-- Pointwise subtraction on `ModulusSpace ρ`. -/
instance instSub : Sub (ModulusSpace ρ) :=
  ⟨fun x y ↦ ⟨x.toContinuousMap - y.toContinuousMap, memModulusSpace_sub x.mem y.mem⟩⟩

@[simp] theorem toContinuousMap_add (x y : ModulusSpace ρ) :
    (x + y).toContinuousMap = x.toContinuousMap + y.toContinuousMap := rfl

@[simp] theorem toContinuousMap_sub (x y : ModulusSpace ρ) :
    (x - y).toContinuousMap = x.toContinuousMap - y.toContinuousMap := rfl

@[simp] theorem add_apply (x y : ModulusSpace ρ) (t : unitInterval) : (x + y) t = x t + y t := rfl

@[simp] theorem sub_apply (x y : ModulusSpace ρ) (t : unitInterval) : (x - y) t = x t - y t := rfl

/-- Additive commutative group structure on `ModulusSpace ρ`. -/
instance instAddCommGroup : AddCommGroup (ModulusSpace ρ) :=
  Function.Injective.addCommGroup toContinuousMap toContinuousMap_injective
    toContinuousMap_zero toContinuousMap_add toContinuousMap_neg toContinuousMap_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `ModulusSpace ρ`. -/
instance instModule : Module ℝ (ModulusSpace ρ) :=
  Function.Injective.module ℝ
    ({ toFun := toContinuousMap, map_zero' := toContinuousMap_zero,
       map_add' := toContinuousMap_add } : ModulusSpace ρ →+ C(unitInterval, ℝ))
    toContinuousMap_injective toContinuousMap_smul

/-- Normed additive commutative group structure on `ModulusSpace ρ`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ModulusSpace ρ) :=
  let core : NormedSpace.Core ℝ (ModulusSpace ρ) :=
    { norm_nonneg := fun x ↦ modulusNorm_nonneg ρ x.toContinuousMap
      norm_smul := fun c x ↦ modulusNorm_smul ρ c x.toContinuousMap
      norm_triangle := fun x y ↦ modulusNorm_add_le x.mem y.mem
      norm_eq_zero_iff := fun x ↦ by
        change modulusNorm ρ x.toContinuousMap = 0 ↔ x = 0
        rw [modulusNorm_eq_zero_iff x.mem]
        exact ⟨fun h ↦ toContinuousMap_injective h, fun h ↦ by rw [h, toContinuousMap_zero]⟩ }
  NormedAddCommGroup.ofCore core

/-- Real normed vector space structure on `ModulusSpace ρ`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ModulusSpace ρ) where
  toModule := inferInstance
  norm_smul_le c x := (modulusNorm_smul ρ c x.toContinuousMap).le

/-- The uniform norm on `C(unitInterval, ℝ)` is bounded by `max 1 (ρ 1) * ‖x‖`. -/
theorem norm_toContinuousMap_le (x : ModulusSpace ρ) :
    ‖x.toContinuousMap‖ ≤ max 1 (ρ 1) * ‖x‖ := norm_le_modulusNorm_mul x.mem

private noncomputable def toContinuousMapCLM : ModulusSpace ρ →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMap, map_add' := toContinuousMap_add, map_smul' := toContinuousMap_smul }
    (max 1 (ρ 1)) norm_toContinuousMap_le

/-- Continuity of the canonical embedding `ModulusSpace ρ → C(unitInterval, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : ModulusSpace ρ → C(unitInterval, ℝ)) :=
  (toContinuousMapCLM (ρ := ρ)).continuous

private lemma modulusSemiNorm_sub_limit_le {u : ℕ → ModulusSpace ρ} {F : C(unitInterval, ℝ)}
    (hF : Tendsto (fun n ↦ (u n).toContinuousMap) atTop (𝓝 F)) (N : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    modulusSemiNorm ρ (F - (u N).toContinuousMap) ≤ ENNReal.ofReal C := by
  rw [modulusSemiNorm_def]; refine iSup_le fun t ↦ iSup_le fun s ↦ iSup_le fun hts ↦ ?_
  have ht : Tendsto (fun n ↦ (u n).toContinuousMap t) atTop (𝓝 (F t)) :=
    ((continuous_eval_const t).tendsto F).comp hF
  have hs : Tendsto (fun n ↦ (u n).toContinuousMap s) atTop (𝓝 (F s)) :=
    ((continuous_eval_const s).tendsto F).comp hF
  have hlim : Tendsto (fun n ↦ |(u n - u N).toContinuousMap t - (u n - u N).toContinuousMap s|)
      atTop (𝓝 |(F - (u N).toContinuousMap) t - (F - (u N).toContinuousMap) s|) := by
    simpa only [toContinuousMap_sub, ContinuousMap.sub_apply] using
      ((ht.sub tendsto_const_nhds).sub (hs.sub tendsto_const_nhds)).abs
  have hinc : |(F - (u N).toContinuousMap) t - (F - (u N).toContinuousMap) s| ≤ C * ρ (dist t s) :=
    le_of_tendsto hlim <| (eventually_ge_atTop N).mono fun n hn ↦
      (abs_sub_le_modulusNorm_mul (u n - u N).mem t s).trans
        (mul_le_mul_of_nonneg_right (hbound n hn)
          (IsModulusOfContinuity.nonneg_of_nonneg dist_nonneg))
  exact ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (IsModulusOfContinuity.pos_of_pos (dist_pos.mpr hts))).mpr hinc)

/-- Completeness of `ModulusSpace ρ` for any admissible modulus of continuity `ρ`. -/
noncomputable instance instCompleteSpace : CompleteSpace (ModulusSpace ρ) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete
      ((toContinuousMapCLM (ρ := ρ)).uniformContinuous.comp_cauchySeq hu)
    have hF' : Tendsto (fun n ↦ (u n).toContinuousMap) atTop (𝓝 F) := hF
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hsub₁ : MemModulusSpace ρ (F - (u N₁).toContinuousMap) := by
      rw [memModulusSpace_iff, ← lt_top_iff_ne_top]
      exact (modulusSemiNorm_sub_limit_le hF' N₁ fun n hn ↦ by
        simpa only [dist_eq_norm] using (hN₁ n hn N₁ le_rfl).le).trans_lt ENNReal.ofReal_lt_top
    refine ⟨⟨F, by simpa only [sub_add_cancel] using memModulusSpace_add hsub₁ (u N₁).mem⟩,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : ∀ m ≥ n, ‖u m - u n‖ ≤ ε / 3 := fun m hm ↦ by
      simpa only [dist_eq_norm] using (hN m (hn.trans hm) n hn).le
    have hsemi : (modulusSemiNorm ρ (F - (u n).toContinuousMap)).toReal ≤ ε / 3 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (modulusSemiNorm_sub_limit_le hF' n hbound)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hzero : |(F - (u n).toContinuousMap) 0| ≤ ε / 3 :=
      abs_apply_zero_sub_le_of_tendsto hF' n fun m hm ↦ by
        have h0 :
            |((u m).toContinuousMap - (u n).toContinuousMap) 0| ≤ ‖u m - u n‖ := by
          rw [← toContinuousMap_sub, norm_def, toContinuousMap_apply]
          exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        exact h0.trans (hbound m hm)
    rw [dist_comm, dist_eq_norm]
    change modulusNorm ρ (F - (u n).toContinuousMap) < ε; rw [modulusNorm_def]; linarith

end Banach

end ModulusSpace

end IntegralHolder
