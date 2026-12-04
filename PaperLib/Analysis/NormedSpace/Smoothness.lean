module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Directional Norm Tangents and Smooth Normed Spaces

This module develops one-sided directional tangent functionals of the norm, the Ascoli--Mazur
support-functional representation theorem, smooth normed spaces (`NormedSpace.IsSmoothNorm`),
canonical conjugate-homogeneous duality maps, James's right-additivity characterization of
smoothness, and the Šmulian--Klee duality between smoothness and strict convexity.

In any real seminormed space `E`, convexity of the norm implies that the difference quotients
`(‖x + t • y‖ - ‖x‖) / t` are monotone for `t > 0` and converge as `t → 0⁺` to the upper
directional tangent `NormedSpace.normTangentPos x y`, while `(‖x‖ - ‖x - t • y‖) / t` decreases as
`t > 0` increases and converges as `t → 0⁺` to `NormedSpace.normTangentNeg x y`. By the
Ascoli--Mazur theorem, the closed interval `[normTangentNeg x y, normTangentPos x y]` coincides
with `{f y | ‖f‖ ≤ 1 ∧ f x = ‖x‖}`. Consequently, at any vector with `0 < ‖x‖`, uniqueness of the
duality set `TauCeti.dualitySet ℝ x`, equality `normTangentNeg x y = normTangentPos x y` for all
`y`, and Gâteaux differentiability of the norm at `x` are equivalent. Globally, `IsSmoothNorm E`
is equivalent to uniqueness of `TauCeti.dualitySet 𝕜 x` over `RCLike 𝕜`, to right-additivity of
`NormedSpace.IsBirkhoffOrthogonal 𝕜`, and (when `E` is reflexive and normed) to strict convexity of
`StrongDual 𝕜 E`.

## Main declarations

* `NormedSpace.normTangentPos`, `NormedSpace.normTangentNeg`: upper and lower directional tangent
  slopes of the norm.
* `NormedSpace.tendsto_norm_sub_div_nhdsGT_zero`,
  `NormedSpace.tendsto_norm_sub_norm_sub_div_nhdsGT_zero`,
  `NormedSpace.normTangentPos_add_smul_self`, `NormedSpace.normTangentNeg_add_smul_self`:
  one-sided derivative limits and radial shift laws.
* `NormedSpace.exists_dual_norm_le_one_apply_eq_of_mem_Icc`,
  `NormedSpace.isGreatest_normTangentPos`, `NormedSpace.isLeast_normTangentNeg`: Ascoli--Mazur
  intermediate-slope and extremal support-functional representation.
* `NormedSpace.IsSmoothNorm`, `NormedSpace.dualityMap`: smooth normed spaces and the canonical
  conjugate-homogeneous duality map `E → StrongDual 𝕜 E`.
* `NormedSpace.dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos`,
  `NormedSpace.dualitySet_subsingleton_iff_exists_hasDerivAt`: Gâteaux differentiability
  characterizations of pointwise smoothness.
* `NormedSpace.isSmoothNorm_iff_isBirkhoffOrthogonal_add_right`: James's right-additivity theorem.
* `NormedSpace.isSmoothNorm_of_strictConvexSpace_strongDual`,
  `NormedSpace.strictConvexSpace_of_isSmoothNorm_strongDual`,
  `NormedSpace.isSmoothNorm_iff_strictConvexSpace_strongDual`,
  `NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual`: Šmulian--Klee duality.
* `InnerProductSpace.isSmoothNorm`, `NormedSpace.not_isSmoothNorm_pi_fin_two`: inner-product
  smoothness instance and explicit failure on `Fin 2 → ℝ`.
-/

public section

open Filter Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace NormedSpace

/-! ### One-sided directional tangents of the norm -/

section NormTangents

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The upper (right) directional tangent slope `τ₊(x, y) = inf_{t > 0} (‖x + t • y‖ - ‖x‖) / t`
of the norm at `x` in direction `y`. -/
noncomputable def normTangentPos (x y : E) : ℝ :=
  sInf ((fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) '' Set.Ioi 0)

/-- The lower (left) directional tangent slope `τ₋(x, y) = sup_{t > 0} (‖x‖ - ‖x - t • y‖) / t`
of the norm at `x` in direction `y`. -/
noncomputable def normTangentNeg (x y : E) : ℝ :=
  sSup ((fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) '' Set.Ioi 0)

/-- Defining infimum formula for `normTangentPos`. -/
theorem normTangentPos_def (x y : E) :
    normTangentPos x y = sInf ((fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) '' Set.Ioi 0) := by rfl

/-- Defining supremum formula for `normTangentNeg`. -/
theorem normTangentNeg_def (x y : E) :
    normTangentNeg x y = sSup ((fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) '' Set.Ioi 0) := by rfl

private lemma bddBelow_image_norm_add_smul_sub_div (x y : E) :
    BddBelow ((fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) '' Set.Ioi 0) := by
  refine ⟨-‖y‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := ht
  rw [le_div_iff₀ ht_pos]
  have htri : ‖x‖ - ‖x + t • y‖ ≤ ‖t • y‖ := by
    simpa [sub_add_cancel_left, norm_neg] using norm_sub_norm_le x (x + t • y)
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
  nlinarith

private lemma bddAbove_image_norm_sub_norm_sub_div (x y : E) :
    BddAbove ((fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) '' Set.Ioi 0) := by
  refine ⟨‖y‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := ht
  rw [div_le_iff₀ ht_pos]
  have htri : ‖x‖ ≤ ‖x - t • y‖ + ‖t • y‖ := by
    simpa using norm_add_le (x - t • y) (t • y)
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
  nlinarith

/-- Convexity of the norm makes the right difference quotient `(‖x + t • y‖ - ‖x‖) / t` monotone
on `(0, ∞)`. -/
theorem monotoneOn_norm_add_smul_sub_div (x y : E) :
    MonotoneOn (fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hs_pos : 0 < s := hs
  have ht_pos : 0 < t := ht
  have hcomb : x + s • y = (1 - s / t) • x + (s / t) • (x + t • y) := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
    abel
  have h1 : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
  have h2 : 0 ≤ s / t := div_nonneg hs_pos.le ht_pos.le
  have htri : ‖x + s • y‖ ≤ (1 - s / t) * ‖x‖ + (s / t) * ‖x + t • y‖ := by
    calc
      ‖x + s • y‖ = ‖(1 - s / t) • x + (s / t) • (x + t • y)‖ := by rw [← hcomb]
      _ ≤ ‖(1 - s / t) • x‖ + ‖(s / t) • (x + t • y)‖ := norm_add_le _ _
      _ = (1 - s / t) * ‖x‖ + (s / t) * ‖x + t • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hmul : t * ‖x + s • y‖ ≤ (t - s) * ‖x‖ + s * ‖x + t • y‖ := by
    have hm := mul_le_mul_of_nonneg_left htri ht_pos.le
    have h1' : t * (1 - s / t) = t - s := by field_simp [ht_pos.ne']
    have h2' : t * (s / t) = s := mul_div_cancel₀ s ht_pos.ne'
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1', h2'] at hm
    exact hm
  rw [div_le_div_iff₀ hs_pos ht_pos]
  nlinarith

/-- The lower directional tangent satisfies `τ₋(x, y) = -τ₊(x, -y)`. -/
theorem normTangentNeg_eq_neg_normTangentPos_neg (x y : E) :
    normTangentNeg x y = -normTangentPos x (-y) := by
  have hset :
      ((fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) '' Set.Ioi 0) =
        -((fun t : ℝ ↦ (‖x + t • (-y)‖ - ‖x‖) / t) '' Set.Ioi 0) := by
    ext r
    simp only [Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by rw [smul_neg, ← sub_eq_add_neg]; ring⟩
    · rintro ⟨t, ht, hr⟩
      refine ⟨t, ht, ?_⟩
      rw [smul_neg, ← sub_eq_add_neg] at hr
      have hneg : (‖x‖ - ‖x - t • y‖) / t = -((‖x - t • y‖ - ‖x‖) / t) := by ring
      rw [hneg, hr, neg_neg]
  rw [normTangentNeg_def, normTangentPos_def, hset, Real.sSup_neg]

/-- Convexity of the norm makes the left difference quotient `(‖x‖ - ‖x - t • y‖) / t` antitone
on `(0, ∞)`. -/
theorem antitoneOn_norm_sub_norm_sub_smul_div (x y : E) :
    AntitoneOn (fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hmono :
      (‖x + s • (-y)‖ - ‖x‖) / s ≤ (‖x + t • (-y)‖ - ‖x‖) / t :=
    monotoneOn_norm_add_smul_sub_div x (-y) hs ht hst
  change (‖x‖ - ‖x - t • y‖) / t ≤ (‖x‖ - ‖x - s • y‖) / s
  have heq : ∀ u : ℝ, (‖x‖ - ‖x - u • y‖) / u = -((‖x + u • (-y)‖ - ‖x‖) / u) := fun u ↦ by
    rw [smul_neg, ← sub_eq_add_neg]; ring
  rw [heq t, heq s]
  exact neg_le_neg hmono

/-- Every positive step size bounds `normTangentPos x y` from above. -/
theorem normTangentPos_le_div (x y : E) {t : ℝ} (ht : 0 < t) :
    normTangentPos x y ≤ (‖x + t • y‖ - ‖x‖) / t :=
  csInf_le (bddBelow_image_norm_add_smul_sub_div x y) ⟨t, ht, rfl⟩

/-- Every positive step size bounds `normTangentNeg x y` from below. -/
theorem div_le_normTangentNeg (x y : E) {t : ℝ} (ht : 0 < t) :
    (‖x‖ - ‖x - t • y‖) / t ≤ normTangentNeg x y :=
  le_csSup (bddAbove_image_norm_sub_norm_sub_div x y) ⟨t, ht, rfl⟩

/-- `normTangentPos x y` is bounded above by `‖y‖`. -/
theorem normTangentPos_le_norm (x y : E) : normTangentPos x y ≤ ‖y‖ := by
  refine (normTangentPos_le_div x y zero_lt_one).trans ?_
  simpa using sub_le_iff_le_add'.2 (norm_add_le x y)

/-- `normTangentNeg x y` is bounded below by `-‖y‖`. -/
theorem neg_norm_le_normTangentNeg (x y : E) : -‖y‖ ≤ normTangentNeg x y := by
  rw [normTangentNeg_eq_neg_normTangentPos_neg, neg_le_neg_iff]
  simpa using normTangentPos_le_norm x (-y)

/-- The lower directional tangent never exceeds the upper directional tangent. -/
theorem normTangentNeg_le_normTangentPos (x y : E) : normTangentNeg x y ≤ normTangentPos x y := by
  refine csSup_le (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine le_csInf (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs_pos : 0 < s := hs
  have ht_pos : 0 < t := ht
  have hcomb : (s + t) • x = t • (x + s • y) + s • (x - t • y) := by
    rw [add_smul, smul_add, smul_sub, smul_smul, smul_smul, mul_comm t s]
    abel
  have htri : (s + t) * ‖x‖ ≤ t * ‖x + s • y‖ + s * ‖x - t • y‖ := by
    calc
      (s + t) * ‖x‖ = ‖(s + t) • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (add_pos hs_pos ht_pos).le]
      _ = ‖t • (x + s • y) + s • (x - t • y)‖ := by rw [hcomb]
      _ ≤ ‖t • (x + s • y)‖ + ‖s • (x - t • y)‖ := norm_add_le _ _
      _ = t * ‖x + s • y‖ + s * ‖x - t • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hs_pos.le]
  rw [div_le_div_iff₀ ht_pos hs_pos]
  nlinarith

/-- Right-hand derivative convergence `(‖x + t • y‖ - ‖x‖) / t → normTangentPos x y` as
`t → 0⁺`. -/
theorem tendsto_norm_sub_div_nhdsGT_zero (x y : E) :
    Tendsto (fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) (𝓝[>] 0) (𝓝 (normTangentPos x y)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb.trans_le (normTangentPos_le_div x y ht)
  · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (bddBelow_image_norm_add_smul_sub_div x y)
        (Set.Nonempty.image _ ⟨1, zero_lt_one⟩)).mp hb
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact (monotoneOn_norm_add_smul_sub_div x y ht.1 ht₀ ht.2.le).trans_lt hlt

/-- Right-hand convergence `(‖x‖ - ‖x - t • y‖) / t → normTangentNeg x y` as `t → 0⁺`. -/
theorem tendsto_norm_sub_norm_sub_div_nhdsGT_zero (x y : E) :
    Tendsto (fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) (𝓝[>] 0) (𝓝 (normTangentNeg x y)) := by
  rw [normTangentNeg_eq_neg_normTangentPos_neg]
  have heq :
      (fun t : ℝ ↦ (‖x‖ - ‖x - t • y‖) / t) =
        fun t : ℝ ↦ -((‖x + t • (-y)‖ - ‖x‖) / t) := by
    ext t
    rw [smul_neg, ← sub_eq_add_neg]
    ring
  rw [heq]
  exact (tendsto_norm_sub_div_nhdsGT_zero x (-y)).neg

/-- Left-hand derivative convergence `(‖x + t • y‖ - ‖x‖) / t → normTangentNeg x y` as
`t → 0⁻`. -/
theorem tendsto_norm_sub_div_nhdsLT_zero (x y : E) :
    Tendsto (fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t) (𝓝[<] 0) (𝓝 (normTangentNeg x y)) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using continuous_neg.tendsto (0 : ℝ) :
          Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ neg_pos.mpr ht⟩
  refine ((tendsto_norm_sub_norm_sub_div_nhdsGT_zero x y).comp hneg).congr fun t ↦ ?_
  dsimp; rw [neg_smul, sub_neg_eq_add]; ring

/-- At the origin, the upper directional tangent equals `‖y‖`. -/
@[simp]
theorem normTangentPos_zero_left (y : E) : normTangentPos 0 y = ‖y‖ := by
  have hlim : Tendsto (fun _ : ℝ ↦ ‖y‖) (𝓝[>] 0) (𝓝 ‖y‖) := tendsto_const_nhds
  have hev : (fun t : ℝ ↦ (‖(0 : E) + t • y‖ - ‖(0 : E)‖) / t) =ᶠ[𝓝[>] 0] fun _ ↦ ‖y‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le,
      mul_div_cancel_left₀ _ ht.ne']
  exact tendsto_nhds_unique (tendsto_norm_sub_div_nhdsGT_zero 0 y) (hlim.congr' hev.symm)

/-- At the origin, the lower directional tangent equals `-‖y‖`. -/
@[simp]
theorem normTangentNeg_zero_left (y : E) : normTangentNeg 0 y = -‖y‖ := by
  rw [normTangentNeg_eq_neg_normTangentPos_neg, normTangentPos_zero_left, norm_neg]

/-- Along the zero direction, the upper directional tangent vanishes. -/
@[simp]
theorem normTangentPos_zero_right (x : E) : normTangentPos x 0 = 0 := by
  have hlim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have hev : (fun t : ℝ ↦ (‖x + t • (0 : E)‖ - ‖x‖) / t) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t _
    simp
  exact tendsto_nhds_unique (tendsto_norm_sub_div_nhdsGT_zero x 0) (hlim.congr' hev.symm)

/-- Along the zero direction, the lower directional tangent vanishes. -/
@[simp]
theorem normTangentNeg_zero_right (x : E) : normTangentNeg x 0 = 0 := by
  rw [normTangentNeg_eq_neg_normTangentPos_neg, neg_zero, normTangentPos_zero_right, neg_zero]

/-- `normTangentPos` is positively homogeneous in its second argument. -/
theorem normTangentPos_smul_right_of_nonneg (x y : E) {c : ℝ} (hc : 0 ≤ c) :
    normTangentPos x (c • y) = c * normTangentPos x y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hmul : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa using (continuous_const_mul c).tendsto (0 : ℝ) :
            Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos hc_pos ht⟩
    have hcomp := ((tendsto_norm_sub_div_nhdsGT_zero x y).comp hmul).const_mul c
    have hev :
        (fun t : ℝ ↦ c * ((‖x + (c * t) • y‖ - ‖x‖) / (c * t))) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ (‖x + t • (c • y)‖ - ‖x‖) / t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul, mul_comm t c]
      field_simp [hc_pos.ne', ht.ne']
    exact tendsto_nhds_unique (tendsto_norm_sub_div_nhdsGT_zero x (c • y)) (hcomp.congr' hev)

/-- `normTangentNeg` is positively homogeneous in its second argument. -/
theorem normTangentNeg_smul_right_of_nonneg (x y : E) {c : ℝ} (hc : 0 ≤ c) :
    normTangentNeg x (c • y) = c * normTangentNeg x y := by
  rw [normTangentNeg_eq_neg_normTangentPos_neg, ← smul_neg,
    normTangentPos_smul_right_of_nonneg x (-y) hc, normTangentNeg_eq_neg_normTangentPos_neg]
  ring

/-- `normTangentPos` is invariant under positive rescaling of its base point. -/
theorem normTangentPos_smul_left_of_pos (x y : E) {c : ℝ} (hc : 0 < c) :
    normTangentPos (c • x) y = normTangentPos x y := by
  have hdiv : Tendsto (fun t : ℝ ↦ t / c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using (continuous_id.div_const c).tendsto (0 : ℝ) :
          Tendsto (fun t : ℝ ↦ t / c) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ div_pos ht hc⟩
  have hcomp := (tendsto_norm_sub_div_nhdsGT_zero x y).comp hdiv
  have hev :
      (fun t : ℝ ↦ (‖x + (t / c) • y‖ - ‖x‖) / (t / c)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (‖c • x + t • y‖ - ‖c • x‖) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsm : c • x + t • y = c • (x + (t / c) • y) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
    rw [hsm, norm_smul, norm_smul, Real.norm_of_nonneg hc.le]
    field_simp [hc.ne', ht.ne']
  exact tendsto_nhds_unique (tendsto_norm_sub_div_nhdsGT_zero (c • x) y) (hcomp.congr' hev)

/-- `normTangentPos` is subadditive in its direction argument. -/
theorem normTangentPos_add_le (x y z : E) :
    normTangentPos x (y + z) ≤ normTangentPos x y + normTangentPos x z := by
  have hmul : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using (continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ) :
          Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos zero_lt_two ht⟩
  have hy := (tendsto_norm_sub_div_nhdsGT_zero x y).comp hmul
  have hz := (tendsto_norm_sub_div_nhdsGT_zero x z).comp hmul
  refine le_of_tendsto_of_tendsto (tendsto_norm_sub_div_nhdsGT_zero x (y + z)) (hy.add hz) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp
  have hcomb : (2 : ℝ) • (x + t • (y + z)) = (x + (2 * t) • y) + (x + (2 * t) • z) := by
    rw [two_smul, smul_add, mul_smul, mul_smul, two_smul, two_smul]
    abel
  have htri : 2 * ‖x + t • (y + z)‖ ≤ ‖x + (2 * t) • y‖ + ‖x + (2 * t) • z‖ := by
    calc
      2 * ‖x + t • (y + z)‖ = ‖(2 : ℝ) • (x + t • (y + z))‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ = ‖(x + (2 * t) • y) + (x + (2 * t) • z)‖ := by rw [hcomb]
      _ ≤ ‖x + (2 * t) • y‖ + ‖x + (2 * t) • z‖ := norm_add_le _ _
  have hsum :
      (‖x + (2 * t) • y‖ - ‖x‖) / (2 * t) + (‖x + (2 * t) • z‖ - ‖x‖) / (2 * t) =
        (‖x + (2 * t) • y‖ + ‖x + (2 * t) • z‖ - 2 * ‖x‖) / (2 * t) := by
    field_simp [ht.ne']
    ring
  rw [hsum, div_le_div_iff₀ ht (by positivity)]
  nlinarith

/-- **Radial shift law** for `normTangentPos`: shifting the direction by `a • x` shifts the upper
directional tangent by `a * ‖x‖`. -/
theorem normTangentPos_add_smul_self (a : ℝ) (x y : E) :
    normTangentPos x (a • x + y) = a * ‖x‖ + normTangentPos x y := by
  let s : ℝ → ℝ := fun t ↦ t / (1 + t * a)
  have hden_cont : Continuous (fun t : ℝ ↦ 1 + t * a) := by fun_prop
  have hden_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t * a :=
    hden_cont.tendsto 0 |>.eventually (Ioi_mem_nhds (by norm_num))
  have hs_tendsto_nhds : Tendsto s (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt s 0 :=
      ContinuousAt.div continuousAt_id hden_cont.continuousAt (by norm_num)
    simpa [s] using hc.tendsto
  have hs_gt : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto_nhds.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hden_pos] with t (ht : 0 < t) hden
    exact div_pos ht hden
  have hlim := ((tendsto_norm_sub_div_nhdsGT_zero x y).comp hs_gt).const_add (a * ‖x‖)
  have hev :
      (fun t : ℝ ↦ a * ‖x‖ + (‖x + s t • y‖ - ‖x‖) / s t) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (‖x + t • (a • x + y)‖ - ‖x‖) / t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hden_pos] with t (ht : 0 < t) hden
    have hts : (1 + t * a) * s t = t := mul_div_cancel₀ t hden.ne'
    have hcomb : x + t • (a • x + y) = (1 + t * a) • (x + s t • y) := by
      rw [smul_add (1 + t * a), smul_smul, hts, add_smul, one_smul, smul_add, mul_smul, add_assoc]
    rw [hcomb, norm_smul, Real.norm_of_nonneg hden.le]
    dsimp [s]
    field_simp [ht.ne', hden.ne']
    ring
  exact tendsto_nhds_unique (tendsto_norm_sub_div_nhdsGT_zero x (a • x + y)) (hlim.congr' hev)

/-- **Radial shift law** for `normTangentNeg`: shifting the direction by `a • x` shifts the lower
directional tangent by `a * ‖x‖`. -/
theorem normTangentNeg_add_smul_self (a : ℝ) (x y : E) :
    normTangentNeg x (a • x + y) = a * ‖x‖ + normTangentNeg x y := by
  have hneg : -(a • x + y) = (-a) • x + (-y) := by rw [neg_add, neg_smul]
  rw [normTangentNeg_eq_neg_normTangentPos_neg, hneg, normTangentPos_add_smul_self,
    normTangentNeg_eq_neg_normTangentPos_neg]
  ring

/-! ### Ascoli--Mazur support-functional representation -/

/-- Any continuous real-linear functional `f` of norm at most `1` with `f x = ‖x‖` satisfies
`f y ≤ normTangentPos x y`. -/
theorem apply_le_normTangentPos_of_norm_le_one {x : E} {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1)
    (hfx : f x = ‖x‖) (y : E) : f y ≤ normTangentPos x y := by
  refine le_csInf (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := ht
  rw [le_div_iff₀ ht_pos]
  have hle : f (x + t • y) ≤ ‖x + t • y‖ := by
    calc
      f (x + t • y) ≤ ‖f (x + t • y)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x + t • y‖ := f.le_opNorm _
      _ ≤ 1 * ‖x + t • y‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ = ‖x + t • y‖ := one_mul _
  rw [map_add, map_smul, smul_eq_mul, hfx] at hle
  linarith

/-- Any continuous real-linear functional `f` of norm at most `1` with `f x = ‖x‖` satisfies
`normTangentNeg x y ≤ f y`. -/
theorem normTangentNeg_le_apply_of_norm_le_one {x : E} {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1)
    (hfx : f x = ‖x‖) (y : E) : normTangentNeg x y ≤ f y := by
  have hneg := apply_le_normTangentPos_of_norm_le_one hf hfx (-y)
  rw [map_neg] at hneg; rw [normTangentNeg_eq_neg_normTangentPos_neg]; linarith

/-- **Ascoli--Mazur intermediate-slope theorem**: for every `γ` in
`[normTangentNeg x y, normTangentPos x y]`, there exists a norming functional `f : StrongDual ℝ E`
with `‖f‖ ≤ 1`, `f x = ‖x‖`, and `f y = γ`. -/
theorem exists_dual_norm_le_one_apply_eq_of_mem_Icc (x y : E) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (normTangentNeg x y) (normTangentPos x y)) :
    ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = ‖x‖ ∧ f y = γ := by
  have hdom : ∀ a b : ℝ, a * ‖x‖ + b * γ ≤ ‖a • x + b • y‖ := by
    intro a b
    have hb_le : b * γ ≤ normTangentPos x (b • y) := by
      rcases le_or_gt 0 b with hb | hb
      · rw [normTangentPos_smul_right_of_nonneg x y hb]
        exact mul_le_mul_of_nonneg_left hγ.2 hb
      · have hr : 0 ≤ -b := neg_nonneg.mpr hb.le
        have hsm : b • y = (-b) • (-y) := by rw [smul_neg, neg_smul, neg_neg]
        rw [hsm, normTangentPos_smul_right_of_nonneg x (-y) hr]
        have h1 : (-b) * (-γ) ≤ (-b) * (-normTangentNeg x y) :=
          mul_le_mul_of_nonneg_left (neg_le_neg hγ.1) hr
        rw [normTangentNeg_eq_neg_normTangentPos_neg, neg_neg] at h1
        linarith
    calc
      a * ‖x‖ + b * γ ≤ a * ‖x‖ + normTangentPos x (b • y) := by linarith
      _ = normTangentPos x (a • x + b • y) := (normTangentPos_add_smul_self a x (b • y)).symm
      _ ≤ ‖a • x + b • y‖ := normTangentPos_le_norm x (a • x + b • y)
  have habs : ∀ a b : ℝ, |a * ‖x‖ + b * γ| ≤ ‖a • x + b • y‖ := by
    intro a b
    refine abs_le.mpr ⟨?_, hdom a b⟩
    have hneg := hdom (-a) (-b)
    have hcomb : (-a) • x + (-b) • y = -(a • x + b • y) := by rw [neg_smul, neg_smul, ← neg_add]
    rw [hcomb, norm_neg] at hneg
    linarith
  exact exists_strongDual_norm_le_one_of_two_bound x y ‖x‖ γ fun a b ↦ by
    simpa [Real.norm_eq_abs] using habs a b

/-- **Ascoli--Mazur maximum representation**: `normTangentPos x y` is the maximum of `f y` over
all `f : StrongDual ℝ E` with `‖f‖ ≤ 1` and `f x = ‖x‖`. -/
theorem isGreatest_normTangentPos (x y : E) :
    IsGreatest ((fun f : StrongDual ℝ E ↦ f y) '' {f | ‖f‖ ≤ 1 ∧ f x = ‖x‖})
      (normTangentPos x y) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf₁, hf₂, hfy⟩ :=
      exists_dual_norm_le_one_apply_eq_of_mem_Icc x y
        ⟨normTangentNeg_le_normTangentPos x y, le_rfl⟩
    exact ⟨f, ⟨hf₁, hf₂⟩, hfy⟩
  · rintro _ ⟨f, ⟨hf₁, hf₂⟩, rfl⟩
    exact apply_le_normTangentPos_of_norm_le_one hf₁ hf₂ y

/-- **Ascoli--Mazur minimum representation**: `normTangentNeg x y` is the minimum of `f y` over
all `f : StrongDual ℝ E` with `‖f‖ ≤ 1` and `f x = ‖x‖`. -/
theorem isLeast_normTangentNeg (x y : E) :
    IsLeast ((fun f : StrongDual ℝ E ↦ f y) '' {f | ‖f‖ ≤ 1 ∧ f x = ‖x‖})
      (normTangentNeg x y) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf₁, hf₂, hfy⟩ :=
      exists_dual_norm_le_one_apply_eq_of_mem_Icc x y
        ⟨le_rfl, normTangentNeg_le_normTangentPos x y⟩
    exact ⟨f, ⟨hf₁, hf₂⟩, hfy⟩
  · rintro _ ⟨f, ⟨hf₁, hf₂⟩, rfl⟩
    exact normTangentNeg_le_apply_of_norm_le_one hf₁ hf₂ y

end NormTangents

/-! ### Smooth normed spaces, canonical duality map, and Gâteaux differentiability -/

/-- A real seminormed space `E` has a **smooth norm** if for every `x : E`, its normalized real
duality set `TauCeti.dualitySet ℝ x` contains at most one functional (and hence, by Hahn--Banach,
a unique functional). -/
@[mk_iff]
class IsSmoothNorm (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  /-- Every vector has at most one normalized real duality functional. -/
  dualitySet_subsingleton : ∀ x : E, (TauCeti.dualitySet ℝ x).Subsingleton

section RCLikeDuality

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Extending a real continuous linear functional via `StrongDual.extendRCLike` preserves and
reflects membership in `TauCeti.dualitySet`. -/
theorem mem_dualitySet_extendRCLike_iff {x : E} {u : StrongDual ℝ E} :
    (u.extendRCLike : StrongDual 𝕜 E) ∈ TauCeti.dualitySet 𝕜 x ↔ u ∈ TauCeti.dualitySet ℝ x := by
  rw [TauCeti.mem_dualitySet_iff, TauCeti.mem_dualitySet_iff, StrongDual.norm_extendRCLike]
  constructor
  · rintro ⟨hfx, hnorm⟩
    refine ⟨?_, hnorm⟩
    have hre := congrArg RCLike.re hfx
    simpa [sq] using hre
  · rintro ⟨hux, hnorm⟩
    refine ⟨?_, hnorm⟩
    let z : 𝕜 := (u.extendRCLike : StrongDual 𝕜 E) x
    have hre : RCLike.re z = ‖x‖ ^ 2 := by simpa [z] using hux
    have hle : ‖z‖ ≤ ‖x‖ ^ 2 := by
      have hop := (u.extendRCLike : StrongDual 𝕜 E).le_opNorm x
      rw [StrongDual.norm_extendRCLike, hnorm, ← sq] at hop
      exact hop
    have hsq : ‖z‖ ^ 2 ≤ (‖x‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) hle 2
    rw [RCLike.norm_sq_eq_def, hre] at hsq
    have him_sq : RCLike.im z ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have him : RCLike.im z = 0 := sq_eq_zero_iff.mp him_sq
    change z = (‖x‖ : 𝕜) ^ 2
    apply RCLike.ext
    · simp [hre, sq]
    · simp [him, sq]

variable (𝕜) in
/-- Taking real parts via `(StrongDual.extendRCLikeₗᵢ).symm` maps `TauCeti.dualitySet 𝕜 x`
bijectively onto `TauCeti.dualitySet ℝ x`. -/
theorem bijOn_symm_extendRCLike_dualitySet (x : E) :
    Set.BijOn (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).symm
      (TauCeti.dualitySet 𝕜 x) (TauCeti.dualitySet ℝ x) := by
  let Φ := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  refine ⟨fun f hf ↦ ?_, Φ.symm.injective.injOn, fun u hu ↦ ?_⟩
  · have hmem : Φ (Φ.symm f) ∈ TauCeti.dualitySet 𝕜 x := by simpa [Φ] using hf
    exact mem_dualitySet_extendRCLike_iff.mp hmem
  · refine ⟨Φ u, mem_dualitySet_extendRCLike_iff.mpr hu, by simp [Φ]⟩

variable (𝕜) in
/-- Uniqueness of the `𝕜`-linear duality set at `x` is equivalent to uniqueness of the `ℝ`-linear
duality set at `x`. -/
theorem dualitySet_subsingleton_iff {x : E} :
    (TauCeti.dualitySet 𝕜 x).Subsingleton ↔ (TauCeti.dualitySet ℝ x).Subsingleton := by
  let b := bijOn_symm_extendRCLike_dualitySet 𝕜 x
  refine ⟨fun hs u₁ hu₁ u₂ hu₂ ↦ ?_, fun hs f₁ hf₁ f₂ hf₂ ↦ ?_⟩
  · obtain ⟨f₁, hf₁, rfl⟩ := b.surjOn hu₁
    obtain ⟨f₂, hf₂, rfl⟩ := b.surjOn hu₂
    rw [hs hf₁ hf₂]
  · exact b.injOn hf₁ hf₂ (hs (b.mapsTo hf₁) (b.mapsTo hf₂))

variable (𝕜) in
/-- A seminormed space over `𝕜` has a smooth norm if and only if `TauCeti.dualitySet 𝕜 x` is a
subsingleton for every `x : E`. -/
theorem isSmoothNorm_iff_forall_dualitySet_subsingleton :
    IsSmoothNorm E ↔ ∀ x : E, (TauCeti.dualitySet 𝕜 x).Subsingleton := by
  rw [isSmoothNorm_iff]
  exact forall_congr' fun x ↦ (dualitySet_subsingleton_iff 𝕜).symm

end RCLikeDuality

section DualityMap

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [IsSmoothNorm E]

variable (𝕜) in
/-- In a smooth seminormed space over `𝕜`, every vector `x : E` has a unique normalized duality
functional in `TauCeti.dualitySet 𝕜 x`. -/
theorem existsUnique_mem_dualitySet (x : E) :
    ∃! f : StrongDual 𝕜 E, f ∈ TauCeti.dualitySet 𝕜 x := by
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  exact ⟨f, hf, fun g hg ↦
    ((dualitySet_subsingleton_iff 𝕜).mpr (IsSmoothNorm.dualitySet_subsingleton x)) hg hf⟩

variable (𝕜) in
/-- The **canonical duality map** of a smooth seminormed space `E` over `𝕜`, assigning to each
`x : E` the unique functional in `TauCeti.dualitySet 𝕜 x`. -/
noncomputable def dualityMap (x : E) : StrongDual 𝕜 E :=
  (existsUnique_mem_dualitySet 𝕜 x).choose

variable (𝕜) in
/-- `dualityMap 𝕜 x` belongs to `TauCeti.dualitySet 𝕜 x`. -/
theorem dualityMap_mem_dualitySet (x : E) : dualityMap 𝕜 x ∈ TauCeti.dualitySet 𝕜 x :=
  (existsUnique_mem_dualitySet 𝕜 x).choose_spec.1

/-- Any element of `TauCeti.dualitySet 𝕜 x` in a smooth space equals `dualityMap 𝕜 x`. -/
theorem eq_dualityMap_of_mem_dualitySet {x : E} {f : StrongDual 𝕜 E}
    (hf : f ∈ TauCeti.dualitySet 𝕜 x) : f = dualityMap 𝕜 x :=
  (existsUnique_mem_dualitySet 𝕜 x).choose_spec.2 f hf

/-- In a smooth space, membership in `TauCeti.dualitySet 𝕜 x` is equality with `dualityMap 𝕜 x`. -/
theorem mem_dualitySet_iff_eq_dualityMap {x : E} {f : StrongDual 𝕜 E} :
    f ∈ TauCeti.dualitySet 𝕜 x ↔ f = dualityMap 𝕜 x :=
  ⟨eq_dualityMap_of_mem_dualitySet, fun h ↦ h ▸ dualityMap_mem_dualitySet 𝕜 x⟩

/-- `dualityMap` maps `0` to `0`. -/
@[simp]
theorem dualityMap_zero : dualityMap 𝕜 (0 : E) = 0 :=
  (eq_dualityMap_of_mem_dualitySet (by simp [TauCeti.dualitySet_zero])).symm

/-- Evaluating `dualityMap 𝕜 x` at `x` yields `(‖x‖ : 𝕜) ^ 2`. -/
@[simp]
theorem dualityMap_apply_self (x : E) : dualityMap 𝕜 x x = (‖x‖ : 𝕜) ^ 2 :=
  (TauCeti.mem_dualitySet_iff.mp (dualityMap_mem_dualitySet 𝕜 x)).1

/-- The operator norm of `dualityMap 𝕜 x` equals `‖x‖`. -/
@[simp]
theorem norm_dualityMap (x : E) : ‖dualityMap 𝕜 x‖ = ‖x‖ :=
  (TauCeti.mem_dualitySet_iff.mp (dualityMap_mem_dualitySet 𝕜 x)).2

/-- `dualityMap` is conjugate-homogeneous under scalar multiplication. -/
@[simp]
theorem dualityMap_smul (c : 𝕜) (x : E) : dualityMap 𝕜 (c • x) = star c • dualityMap 𝕜 x :=
  (eq_dualityMap_of_mem_dualitySet
    (TauCeti.star_smul_mem_dualitySet (dualityMap_mem_dualitySet 𝕜 x) c)).symm

/-- `dualityMap` commutes with negation. -/
@[simp]
theorem dualityMap_neg (x : E) : dualityMap 𝕜 (-x) = -dualityMap 𝕜 x := by
  rw [← neg_one_smul 𝕜 x, dualityMap_smul, star_neg, star_one, neg_one_smul 𝕜 (dualityMap 𝕜 x)]

end DualityMap

section Gateaux

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_norm_add_smul_zero_iff (x y : E) (L : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) L 0 ↔
      L = normTangentNeg x y ∧ L = normTangentPos x y := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hfun : slope (fun t : ℝ ↦ ‖x + t • y‖) 0 = fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t := by
    ext t
    simp [slope_def_field]
  rw [hfun]
  exact ⟨fun ⟨hlt, hgt⟩ ↦ ⟨tendsto_nhds_unique hlt (tendsto_norm_sub_div_nhdsLT_zero x y),
      tendsto_nhds_unique hgt (tendsto_norm_sub_div_nhdsGT_zero x y)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ tendsto_norm_sub_div_nhdsLT_zero x y,
      h2 ▸ tendsto_norm_sub_div_nhdsGT_zero x y⟩⟩

/-- At any `x` with `0 < ‖x‖`, uniqueness of `TauCeti.dualitySet ℝ x` is equivalent to the
equality `normTangentNeg x y = normTangentPos x y` along every direction `y`. -/
theorem dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos {x : E} (hx : 0 < ‖x‖) :
    (TauCeti.dualitySet ℝ x).Subsingleton ↔ ∀ y : E, normTangentNeg x y = normTangentPos x y := by
  constructor
  · intro hs y
    obtain ⟨g₁, ⟨hg₁_norm, hg₁_x⟩, hg₁_y⟩ := (isLeast_normTangentNeg x y).1
    obtain ⟨g₂, ⟨hg₂_norm, hg₂_x⟩, hg₂_y⟩ := (isGreatest_normTangentPos x y).1
    have h1 : ‖x‖ • g₁ ∈ TauCeti.dualitySet ℝ x := TauCeti.smul_mem_dualitySet hg₁_norm hg₁_x
    have h2 : ‖x‖ • g₂ ∈ TauCeti.dualitySet ℝ x := TauCeti.smul_mem_dualitySet hg₂_norm hg₂_x
    have heq := DFunLike.congr_fun (hs h1 h2) y
    simp only [smul_apply, smul_eq_mul, hg₁_y, hg₂_y] at heq
    exact mul_left_cancel₀ hx.ne' heq
  · intro heq f₁ hf₁ f₂ hf₂
    obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
    obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
    let g₁ : StrongDual ℝ E := ‖x‖⁻¹ • f₁
    let g₂ : StrongDual ℝ E := ‖x‖⁻¹ • f₂
    have hg₁n : ‖g₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), hf₁n, inv_mul_cancel₀ hx.ne']
    have hg₂n : ‖g₂‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), hf₂n, inv_mul_cancel₀ hx.ne']
    have hg₁x : g₁ x = ‖x‖ := by simp [g₁, hf₁x, sq, inv_mul_cancel_left₀ hx.ne']
    have hg₂x : g₂ x = ‖x‖ := by simp [g₂, hf₂x, sq, inv_mul_cancel_left₀ hx.ne']
    ext y
    have hle₁ := normTangentNeg_le_apply_of_norm_le_one hg₁n hg₁x y
    have hge₁ := apply_le_normTangentPos_of_norm_le_one hg₁n hg₁x y
    have hle₂ := normTangentNeg_le_apply_of_norm_le_one hg₂n hg₂x y
    have hge₂ := apply_le_normTangentPos_of_norm_le_one hg₂n hg₂x y
    have hg_eq : g₁ y = g₂ y := by linarith [heq y]
    dsimp [g₁, g₂] at hg_eq
    exact mul_left_cancel₀ (inv_ne_zero hx.ne') hg_eq

/-- At any `x` with `0 < ‖x‖`, uniqueness of `TauCeti.dualitySet ℝ x` is equivalent to Gâteaux
differentiability of the norm at `x`. -/
theorem dualitySet_subsingleton_iff_exists_hasDerivAt {x : E} (hx : 0 < ‖x‖) :
    (TauCeti.dualitySet ℝ x).Subsingleton ↔
      ∃ g : StrongDual ℝ E, ∀ y : E, HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (g y) 0 := by
  rw [dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx]
  constructor
  · intro heq
    obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ x
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    let g : StrongDual ℝ E := ‖x‖⁻¹ • f
    have hgn : ‖g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), hfn, inv_mul_cancel₀ hx.ne']
    have hgx : g x = ‖x‖ := by simp [g, hfx, sq, inv_mul_cancel_left₀ hx.ne']
    refine ⟨g, fun y ↦ (hasDerivAt_norm_add_smul_zero_iff x y (g y)).mpr ?_⟩
    have hle := normTangentNeg_le_apply_of_norm_le_one hgn hgx y
    have hge := apply_le_normTangentPos_of_norm_le_one hgn hgx y
    have hy := heq y
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨g, hg⟩ y
    obtain ⟨h₁, h₂⟩ := (hasDerivAt_norm_add_smul_zero_iff x y (g y)).mp (hg y)
    exact h₁.symm.trans h₂

end Gateaux

/-! ### James's right-additivity theorem and Šmulian--Klee duality -/

section RightAdditivity

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- In a smooth seminormed space, Birkhoff--James orthogonality is right-additive. -/
theorem IsBirkhoffOrthogonal.add_right [IsSmoothNorm E] {x y z : E}
    (hy : IsBirkhoffOrthogonal 𝕜 x y) (hz : IsBirkhoffOrthogonal 𝕜 x z) :
    IsBirkhoffOrthogonal 𝕜 x (y + z) := by
  obtain ⟨f₁, hf₁, hfy⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp hy
  obtain ⟨f₂, hf₂, hfz⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp hz
  rw [eq_dualityMap_of_mem_dualitySet hf₁] at hfy
  rw [eq_dualityMap_of_mem_dualitySet hf₂] at hfz
  exact isBirkhoffOrthogonal_iff_exists_dualitySet.mpr
    ⟨dualityMap 𝕜 x, dualityMap_mem_dualitySet 𝕜 x, by rw [map_add, hfy, hfz, add_zero]⟩

variable (𝕜) in
/-- **James's right-additivity theorem**: `E` has a smooth norm if and only if Birkhoff--James
orthogonality over `𝕜` is right-additive. -/
theorem isSmoothNorm_iff_isBirkhoffOrthogonal_add_right :
    IsSmoothNorm E ↔
      ∀ x y z : E, IsBirkhoffOrthogonal 𝕜 x y → IsBirkhoffOrthogonal 𝕜 x z →
        IsBirkhoffOrthogonal 𝕜 x (y + z) := by
  refine ⟨fun h _ _ _ hy hz ↦ hy.add_right hz, fun hadd ↦ ?_⟩
  rw [isSmoothNorm_iff_forall_dualitySet_subsingleton 𝕜]
  intro x f₁ hf₁ f₂ hf₂
  obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
  obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · ext w
    have h1 : ‖f₁ w‖ ≤ 0 := by simpa [hf₁n, hx] using f₁.le_opNorm w
    have h2 : ‖f₂ w‖ ≤ 0 := by simpa [hf₂n, hx] using f₂.le_opNorm w
    rw [norm_le_zero_iff.mp h1, norm_le_zero_iff.mp h2]
  · have hx2 : ((‖x‖ : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hx)
    ext w
    let c : 𝕜 := ((‖x‖ : 𝕜) ^ 2)⁻¹
    let y : E := w - (c * f₁ w) • x
    let z : E := (c * f₂ w) • x - w
    have hy : IsBirkhoffOrthogonal 𝕜 x y := by
      refine isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f₁, hf₁, ?_⟩
      dsimp [y, c]
      rw [map_sub, map_smul, smul_eq_mul, hf₁x, mul_assoc, mul_comm (f₁ w),
        inv_mul_cancel_left₀ hx2, sub_self]
    have hz : IsBirkhoffOrthogonal 𝕜 x z := by
      refine isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f₂, hf₂, ?_⟩
      dsimp [z, c]
      rw [map_sub, map_smul, smul_eq_mul, hf₂x, mul_assoc, mul_comm (f₂ w),
        inv_mul_cancel_left₀ hx2, sub_self]
    have hyz := hadd x y z hy hz
    have hsum : y + z = (c * (f₂ w - f₁ w)) • x := by
      dsimp [y, z]
      rw [mul_sub, sub_smul]
      abel
    rw [hsum] at hyz
    by_contra hne
    have hc_ne : c * (f₂ w - f₁ w) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hx2) (sub_ne_zero.mpr (Ne.symm hne))
    rw [isBirkhoffOrthogonal_smul_right_iff hc_ne, isBirkhoffOrthogonal_self_iff] at hyz
    exact hx hyz

end RightAdditivity

end NormedSpace

namespace LinearIsometryEquiv

private lemma isSmoothNorm_of_linearIsometryEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    [NormedSpace.IsSmoothNorm F] : NormedSpace.IsSmoothNorm E := by
  rw [NormedSpace.isSmoothNorm_iff_isBirkhoffOrthogonal_add_right ℝ]
  intro x y z hy hz
  rw [← e.isBirkhoffOrthogonal_iff] at hy hz ⊢
  rw [map_add]
  exact hy.add_right hz

/-- Real linear isometric equivalences preserve and reflect smoothness of the norm. -/
theorem isSmoothNorm_iff {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.IsSmoothNorm E ↔ NormedSpace.IsSmoothNorm F :=
  ⟨fun _ ↦ isSmoothNorm_of_linearIsometryEquiv e.symm,
    fun _ ↦ isSmoothNorm_of_linearIsometryEquiv e⟩

end LinearIsometryEquiv

namespace NormedSpace

section SmulianKlee

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E]

/-- **Šmulian--Klee duality (dual strict convexity implies primal smoothness)**: if `StrongDual 𝕜 E`
is strictly convex over `ℝ`, then `E` has a smooth norm. -/
theorem isSmoothNorm_of_strictConvexSpace_strongDual [IsScalarTower ℝ 𝕜 E]
    [StrictConvexSpace ℝ (StrongDual 𝕜 E)] :
    IsSmoothNorm E := by
  rw [isSmoothNorm_iff_forall_dualitySet_subsingleton 𝕜]
  intro x f₁ hf₁ f₂ hf₂
  obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
  obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · rw [hx] at hf₁n hf₂n
    rw [norm_eq_zero.mp hf₁n, norm_eq_zero.mp hf₂n]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    apply eq_of_norm_eq_of_norm_add_eq (hf₁n.trans hf₂n.symm)
    have hupper : ‖f₁ + f₂‖ ≤ ‖f₁‖ + ‖f₂‖ := norm_add_le f₁ f₂
    have hlower : ‖f₁‖ + ‖f₂‖ ≤ ‖f₁ + f₂‖ := by
      have happ : (f₁ + f₂) x = 2 * (‖x‖ : 𝕜) ^ 2 := by
        rw [add_apply, hf₁x, hf₂x, two_mul]
      have hop := (f₁ + f₂).le_opNorm x
      rw [happ, norm_mul, RCLike.norm_ofNat, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at hop
      have hmul : 2 * ‖x‖ ≤ ‖f₁ + f₂‖ := by
        refine le_of_mul_le_mul_right ?_ hx_pos
        linarith
      linarith [hf₁n, hf₂n]
    exact le_antisymm hupper hlower

/-- **Šmulian--Klee duality (dual smoothness implies primal strict convexity)**: if `E` is normed
and `StrongDual 𝕜 E` has a smooth norm, then `E` is strictly convex over `ℝ`. -/
theorem strictConvexSpace_of_isSmoothNorm_strongDual [IsSmoothNorm (StrongDual 𝕜 E)] :
    StrictConvexSpace ℝ E := by
  refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hne hxy ↦ hne ?_
  obtain ⟨f, hfn, hfxy⟩ := exists_dual_vector 𝕜 (x + y) (by rw [hxy]; norm_num)
  rw [hxy, RCLike.ofReal_ofNat] at hfxy
  have hfx_norm : ‖f x‖ ≤ 1 := by simpa [hfn, hx] using f.le_opNorm x
  have hfy_norm : ‖f y‖ ≤ 1 := by simpa [hfn, hy] using f.le_opNorm y
  have hfx_re_le : RCLike.re (f x) ≤ 1 := (RCLike.re_le_norm (f x)).trans hfx_norm
  have hfy_re_le : RCLike.re (f y) ≤ 1 := (RCLike.re_le_norm (f y)).trans hfy_norm
  have hsum_re : RCLike.re (f x) + RCLike.re (f y) = 2 := by
    simpa using congrArg RCLike.re hfxy
  have hval_one : ∀ {z : 𝕜}, ‖z‖ ≤ 1 → RCLike.re z = 1 → z = 1 := by
    intro z hzn hzre
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [RCLike.norm_sq_eq_def, hzre] at hsq
    have him_sq : RCLike.im z ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have him : RCLike.im z = 0 := sq_eq_zero_iff.mp him_sq
    apply RCLike.ext <;> simp [hzre, him]
  have hfx : f x = 1 := hval_one hfx_norm (by linarith)
  have hfy : f y = 1 := hval_one hfy_norm (by linarith)
  let ι := inclusionInDoubleDualLi 𝕜 (E := E)
  have hιx : inclusionInDoubleDual 𝕜 E x ∈ TauCeti.dualitySet 𝕜 f := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨by simp [hfx, hfn], ?_⟩
    change ‖ι x‖ = ‖f‖
    rw [ι.norm_map, hx, hfn]
  have hιy : inclusionInDoubleDual 𝕜 E y ∈ TauCeti.dualitySet 𝕜 f := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨by simp [hfy, hfn], ?_⟩
    change ‖ι y‖ = ‖f‖
    rw [ι.norm_map, hy, hfn]
  have hsub := ((isSmoothNorm_iff_forall_dualitySet_subsingleton 𝕜).mp ‹_›) f
  exact ι.injective (hsub hιx hιy)

variable {𝕜} [IsScalarTower ℝ 𝕜 E]

/-- **Reflexive Šmulian--Klee equivalence (primal smoothness)**: when `E` is reflexive
(`Function.Surjective (inclusionInDoubleDual 𝕜 E)`), `E` has a smooth norm if and only if
`StrongDual 𝕜 E` is strictly convex over `ℝ`. -/
theorem isSmoothNorm_iff_strictConvexSpace_strongDual
    (h_refl : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    IsSmoothNorm E ↔ StrictConvexSpace ℝ (StrongDual 𝕜 E) := by
  refine ⟨fun hE ↦ ?_, fun _ ↦ isSmoothNorm_of_strictConvexSpace_strongDual 𝕜⟩
  let e𝕜 : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜 (E := E)) h_refl
  let eℝ : E ≃ₗᵢ[ℝ] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    { e𝕜.toLinearEquiv.restrictScalars ℝ with norm_map' := e𝕜.norm_map }
  have hBidual : IsSmoothNorm (StrongDual 𝕜 (StrongDual 𝕜 E)) := eℝ.isSmoothNorm_iff.mp hE
  exact strictConvexSpace_of_isSmoothNorm_strongDual 𝕜

/-- **Reflexive Šmulian--Klee equivalence (primal strict convexity)**: when `E` is reflexive
(`Function.Surjective (inclusionInDoubleDual 𝕜 E)`), `E` is strictly convex over `ℝ` if and only if
`StrongDual 𝕜 E` has a smooth norm. -/
theorem strictConvexSpace_iff_isSmoothNorm_strongDual
    (h_refl : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    StrictConvexSpace ℝ E ↔ IsSmoothNorm (StrongDual 𝕜 E) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ strictConvexSpace_of_isSmoothNorm_strongDual 𝕜⟩
  let e𝕜 : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜 (E := E)) h_refl
  let eℝ : E ≃ₗᵢ[ℝ] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    { e𝕜.toLinearEquiv.restrictScalars ℝ with norm_map' := e𝕜.norm_map }
  have hBidual : StrictConvexSpace ℝ (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    eℝ.strictConvexSpace_iff.mp ‹_›
  exact isSmoothNorm_of_strictConvexSpace_strongDual 𝕜

end SmulianKlee

/-! ### Inner-product smoothness and non-smoothness of `ℓ^∞₂` -/

section Examples

/-- Every inner product space over `𝕜` (with compatible real scalar structure) has a smooth
norm. -/
theorem isSmoothNorm_of_innerProductSpace (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    IsSmoothNorm E := by
  rw [isSmoothNorm_iff_isBirkhoffOrthogonal_add_right 𝕜]
  intro x y z hy hz
  rw [isBirkhoffOrthogonal_iff_inner_eq_zero] at hy hz ⊢
  rw [inner_add_right, hy, hz, add_zero]

/-- `Fin 2 → ℝ` equipped with the supremum norm does not have a smooth norm. -/
theorem not_isSmoothNorm_pi_fin_two : ¬ IsSmoothNorm (Fin 2 → ℝ) := by
  rw [isSmoothNorm_iff_isBirkhoffOrthogonal_add_right ℝ]
  intro hadd
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let z : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hy : IsBirkhoffOrthogonal ℝ x y := by
    rw [isBirkhoffOrthogonal_def]
    intro c
    rw [hx_norm]
    have h1 : (1 : ℝ) = ‖(x + c • y) 1‖ := by simp [x, y]
    rw [h1]
    exact norm_le_pi_norm (x + c • y) 1
  have hz : IsBirkhoffOrthogonal ℝ x z := by
    rw [isBirkhoffOrthogonal_def]
    intro c
    rw [hx_norm]
    have h0 : (1 : ℝ) = ‖(x + c • z) 0‖ := by simp [x, z]
    rw [h0]
    exact norm_le_pi_norm (x + c • z) 0
  have hsum : y + z = x := by
    ext i
    fin_cases i <;> simp [x, y, z]
  have hxx : IsBirkhoffOrthogonal ℝ x x := hsum ▸ hadd x y z hy hz
  rw [isBirkhoffOrthogonal_self_iff, hx_norm] at hxx
  exact one_ne_zero hxx

end Examples

end NormedSpace

namespace InnerProductSpace

/-- Every real inner product space has a smooth norm. -/
instance (priority := 100) isSmoothNorm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NormedSpace.IsSmoothNorm E :=
  NormedSpace.isSmoothNorm_of_innerProductSpace ℝ

end InnerProductSpace
