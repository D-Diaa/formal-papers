module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Basic.Real.ConjExponents
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Hyperplane Distance, Finite `ℓ_p` Dual Isometry, and Strict Convexity Projections

This module develops Ascoli's exact duality formulas for the distance from an anchor point `z₀` to
a closed affine hyperplane `{z : E | φ z + β = 0}` and to a closed affine halfspace
`{z : E | φ z + β ≤ 0}` in a real normed vector space `E`, the uniform Hölder dual linear isometric
equivalence identifying `PiLp p (fun _ : ι ↦ ℝ)` with `StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ))` for
conjugate exponents `p, q ∈ [1, ∞]`, antitonicity of finite `ℓ_p` norms in the exponent `p`, and
metric projection uniqueness onto convex sets in strictly convex real normed spaces and in finite
`ℓ_q` products for `1 < q < ∞`.

## Main declarations

* `NormedSpace.abs_apply_add_div_norm_le_norm_sub`,
  `NormedSpace.max_zero_apply_add_div_norm_le_norm_sub`: point-to-hyperplane and point-to-halfspace
  dual-norm lower bounds.
* `NormedSpace.isGLB_norm_sub_hyperplane`, `NormedSpace.infDist_hyperplane`,
  `NormedSpace.csInf_norm_sub_hyperplane`, `NormedSpace.isGLB_norm_sub_halfspace`,
  `NormedSpace.infDist_halfspace`: Ascoli's exact greatest-lower-bound and metric `infDist`
  formulas on arbitrary real normed spaces.
* `NormedSpace.isLeast_norm_sub_hyperplane`, `NormedSpace.isLeast_norm_sub_halfspace`,
  `NormedSpace.apply_add_eq_zero_of_isMinOn_halfspace`: attained minimum distance formulas on
  proper real normed spaces and boundary localization of halfspace minimizers.
* `NormedSpace.eq_of_isMinOn_norm_sub_of_convex`: uniqueness of metric projections onto convex
  subsets of strictly convex real normed spaces.
* `NormedSpace.abs_dotProduct_le_norm_toLp_mul`,
  `NormedSpace.exists_norm_toLp_le_one_dotProduct_eq`,
  `NormedSpace.piLpDualLinearIsometryEquiv`, `NormedSpace.piLpDualContinuousLinearEquiv`:
  uniform finite `PiLp` Hölder inequality, norm attainment across `p ∈ [1, ∞]`, and canonical
  dual linear isometric equivalence.
* `NormedSpace.isLeast_piLp_norm_sub_hyperplane`, `NormedSpace.csInf_piLp_norm_sub_hyperplane`,
  `NormedSpace.isLeast_piLp_norm_sub_halfspace`, `NormedSpace.csInf_piLp_norm_sub_halfspace`:
  attained `ℓ_q` hyperplane and halfspace perturbation formulas for `a ⬝ᵥ z + β = 0` and
  `a ⬝ᵥ z + β ≤ 0`.
* `PiLp.norm_toLp_le_of_seminormed`, `PiLp.norm_toLp_le_norm_toLp_of_le`: antitonicity of finite
  `ℓ_p` norms for `1 ≤ p₁ ≤ p₂ ≤ ∞`.
* `PiLp.strictConvexSpace_pi`, `PiLp.strictConvexSpace_of_one_lt_of_ne_top`,
  `PiLp.eq_of_isMinOn_toLp_sub_of_convex`: strict convexity of finite `ℓ_q` spaces and uniqueness
  of `ℓ_q` metric projections onto convex sets for `1 < q < ∞`.
* `NormedSpace.fin2_hyperplane_distances_l1_l2_linfty`,
  `PiLp.fin2_existsUnique_l2_projection_halfspace`,
  `PiLp.fin2_nonunique_l1_projection_halfspace`, `PiLp.not_strictConvexSpace_fin2_one`,
  `PiLp.fin2_nonunique_linfty_projection_halfspace`, `PiLp.not_strictConvexSpace_fin2_top`:
  concrete `Fin 2` hyperplane distance evaluations and endpoint sharpness witnesses at `q = 1` and
  `q = ∞`.
-/

@[expose] public section

open Real Set
open scoped ENNReal NNReal

namespace NormedSpace

/-! ### Ascoli's hyperplane and halfspace distance formulas -/

section AscoliHyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any nonzero continuous linear functional `φ : StrongDual ℝ E` and scalar `β : ℝ`, the
affine hyperplane `{z : E | φ z + β = 0}` is nonempty. -/
theorem hyperplane_nonempty {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) :
    {z : E | φ z + β = 0}.Nonempty := by
  obtain ⟨w, hw⟩ : ∃ w : E, φ w ≠ 0 := by
    by_contra! h
    exact hφ (ContinuousLinearMap.ext h)
  refine ⟨-(β / φ w) • w, ?_⟩
  simp [div_mul_cancel₀ _ hw]

/-- For any nonzero continuous linear functional `φ : StrongDual ℝ E` and scalar `β : ℝ`, the
closed affine halfspace `{z : E | φ z + β ≤ 0}` is nonempty. -/
theorem halfspace_nonempty {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) :
    {z : E | φ z + β ≤ 0}.Nonempty :=
  (hyperplane_nonempty hφ β).mono fun _ hz ↦ le_of_eq hz

/-- The affine hyperplane `{z : E | φ z + β = 0}` is closed. -/
theorem isClosed_hyperplane (φ : StrongDual ℝ E) (β : ℝ) :
    IsClosed {z : E | φ z + β = 0} :=
  isClosed_eq (φ.continuous.add continuous_const) continuous_const

/-- The affine halfspace `{z : E | φ z + β ≤ 0}` is closed. -/
theorem isClosed_halfspace (φ : StrongDual ℝ E) (β : ℝ) :
    IsClosed {z : E | φ z + β ≤ 0} :=
  isClosed_le (φ.continuous.add continuous_const) continuous_const

/-- The affine hyperplane `{z : E | φ z + β = 0}` is convex over `ℝ`. -/
theorem convex_hyperplane (φ : StrongDual ℝ E) (β : ℝ) :
    Convex ℝ {z : E | φ z + β = 0} := by
  intro x hx y hy a b _ _ hab
  change φ (a • x + b • y) + β = 0
  have hx' : φ x + β = 0 := hx
  have hy' : φ y + β = 0 := hy
  calc
    φ (a • x + b • y) + β = a * φ x + b * φ y + (a + b) * β := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hab, one_mul]
    _ = a * (φ x + β) + b * (φ y + β) := by ring
    _ = 0 := by rw [hx', hy', mul_zero, mul_zero, add_zero]

/-- The affine halfspace `{z : E | φ z + β ≤ 0}` is convex over `ℝ`. -/
theorem convex_halfspace (φ : StrongDual ℝ E) (β : ℝ) :
    Convex ℝ {z : E | φ z + β ≤ 0} := by
  intro x hx y hy a b ha hb hab
  change φ (a • x + b • y) + β ≤ 0
  have hx' : φ x + β ≤ 0 := hx
  have hy' : φ y + β ≤ 0 := hy
  calc
    φ (a • x + b • y) + β = a * φ x + b * φ y + (a + b) * β := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hab, one_mul]
    _ = a * (φ x + β) + b * (φ y + β) := by ring
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx')
      (mul_nonpos_of_nonneg_of_nonpos hb hy')

/-- **Ascoli's hyperplane distance lower bound**: every point `z` on `{z : E | φ z + β = 0}`
for a nonzero functional `φ : StrongDual ℝ E` satisfies `|φ z₀ + β| / ‖φ‖ ≤ ‖z - z₀‖`. -/
theorem abs_apply_add_div_norm_le_norm_sub {φ : StrongDual ℝ E} (hφ : φ ≠ 0) {β : ℝ} (z₀ : E)
    {z : E} (hz : φ z + β = 0) :
    |φ z₀ + β| / ‖φ‖ ≤ ‖z - z₀‖ := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  rw [div_le_iff₀ hφ_pos]
  have hdiff : φ z₀ + β = -φ (z - z₀) := by
    have hz' : β = -φ z := eq_neg_of_add_eq_zero_right hz
    rw [hz', map_sub]
    ring
  calc
    |φ z₀ + β| = |φ (z - z₀)| := by rw [hdiff, abs_neg]
    _ ≤ ‖φ‖ * ‖z - z₀‖ := by simpa using φ.le_opNorm (z - z₀)
    _ = ‖z - z₀‖ * ‖φ‖ := mul_comm _ _

/-- **Halfspace distance lower bound**: every point `z` in `{z : E | φ z + β ≤ 0}` for a nonzero
functional `φ : StrongDual ℝ E` satisfies `max 0 (φ z₀ + β) / ‖φ‖ ≤ ‖z - z₀‖`. -/
theorem max_zero_apply_add_div_norm_le_norm_sub {φ : StrongDual ℝ E} (hφ : φ ≠ 0) {β : ℝ}
    (z₀ : E) {z : E} (hz : φ z + β ≤ 0) :
    max 0 (φ z₀ + β) / ‖φ‖ ≤ ‖z - z₀‖ := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  rcases le_or_gt (φ z₀ + β) 0 with hle | hgt
  · rw [max_eq_left hle, zero_div]
    exact norm_nonneg _
  · rw [max_eq_right hgt.le, div_le_iff₀ hφ_pos]
    have hsub : φ z₀ + β ≤ φ (z₀ - z) := by
      rw [map_sub]
      linarith
    calc
      φ z₀ + β ≤ φ (z₀ - z) := hsub
      _ ≤ |φ (z₀ - z)| := le_abs_self _
      _ ≤ ‖φ‖ * ‖z₀ - z‖ := by simpa using φ.le_opNorm (z₀ - z)
      _ = ‖z - z₀‖ * ‖φ‖ := by rw [norm_sub_rev, mul_comm]

/-- **Ascoli's hyperplane distance formula (`IsGLB`)**: in any real normed space `E`, the greatest
lower bound of `‖z - z₀‖` over `{z : E | φ z + β = 0}` (`φ ≠ 0`) is `|φ z₀ + β| / ‖φ‖`. -/
theorem isGLB_norm_sub_hyperplane {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    IsGLB ((fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β = 0}) (|φ z₀ + β| / ‖φ‖) := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact abs_apply_add_div_norm_le_norm_sub hφ z₀ hz
  · intro b hb
    rcases le_or_gt b 0 with hb0 | hb0
    · exact hb0.trans (div_nonneg (abs_nonneg _) hφ_pos.le)
    · have hop : ‖φ‖ ≤ (|φ z₀ + β| / b) := by
        refine φ.opNorm_le_bound (div_nonneg (abs_nonneg _) hb0.le) fun w ↦ ?_
        rw [Real.norm_eq_abs]
        by_cases hw : φ w = 0
        · rw [hw, abs_zero]
          positivity
        · let zw : E := z₀ - ((φ z₀ + β) / φ w) • w
          have hzw : φ zw + β = 0 := by
            simp [zw, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
          have hb_zw : b ≤ ‖zw - z₀‖ := hb ⟨zw, hzw, rfl⟩
          have hnorm_zw : ‖zw - z₀‖ = |φ z₀ + β| / |φ w| * ‖w‖ := by
            have hsub : zw - z₀ = -(((φ z₀ + β) / φ w) • w) := by simp [zw]
            rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_div]
          rw [hnorm_zw, div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hw)] at hb_zw
          rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
          linarith
      rw [le_div_iff₀ hb0] at hop
      exact (le_div_iff₀ hφ_pos).mpr (by linarith)

/-- **Ascoli's metric `infDist` hyperplane formula**: the metric distance from `z₀` to the closed
affine hyperplane `{z : E | φ z + β = 0}` (`φ ≠ 0`) equals `|φ z₀ + β| / ‖φ‖`. -/
theorem infDist_hyperplane {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    Metric.infDist z₀ {z : E | φ z + β = 0} = |φ z₀ + β| / ‖φ‖ := by
  have hglb := Metric.isGLB_infDist (x := z₀) (hyperplane_nonempty hφ β)
  have himg : (dist z₀ ·) '' {z : E | φ z + β = 0} =
      (fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β = 0} := by
    ext r
    simp [dist_comm z₀, dist_eq_norm]
  rw [himg] at hglb
  exact hglb.unique (isGLB_norm_sub_hyperplane hφ β z₀)

/-- Infimum (`sInf`) formulation of Ascoli's hyperplane distance formula. -/
theorem csInf_norm_sub_hyperplane {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    sInf ((fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β = 0}) = |φ z₀ + β| / ‖φ‖ :=
  (isGLB_norm_sub_hyperplane hφ β z₀).csInf_eq ((hyperplane_nonempty hφ β).image _)

/-- **Halfspace distance formula (`IsGLB`)**: in any real normed space `E`, the greatest lower
bound of `‖z - z₀‖` over `{z : E | φ z + β ≤ 0}` (`φ ≠ 0`) is `max 0 (φ z₀ + β) / ‖φ‖`. -/
theorem isGLB_norm_sub_halfspace {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    IsGLB ((fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β ≤ 0}) (max 0 (φ z₀ + β) / ‖φ‖) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact max_zero_apply_add_div_norm_le_norm_sub hφ z₀ hz
  · intro b hb
    rcases le_or_gt (φ z₀ + β) 0 with hle | hgt
    · rw [max_eq_left hle, zero_div]
      simpa using hb ⟨z₀, hle, rfl⟩
    · have hmax : max 0 (φ z₀ + β) = |φ z₀ + β| := by
        rw [max_eq_right hgt.le, abs_of_pos hgt]
      rw [hmax]
      refine (isGLB_norm_sub_hyperplane hφ β z₀).2 ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hb ⟨z, le_of_eq hz, rfl⟩

/-- **Metric `infDist` halfspace formula**: the metric distance from `z₀` to `{z : E | φ z + β ≤ 0}`
(`φ ≠ 0`) equals `max 0 (φ z₀ + β) / ‖φ‖`. -/
theorem infDist_halfspace {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    Metric.infDist z₀ {z : E | φ z + β ≤ 0} = max 0 (φ z₀ + β) / ‖φ‖ := by
  have hglb := Metric.isGLB_infDist (x := z₀) (halfspace_nonempty hφ β)
  have himg : (dist z₀ ·) '' {z : E | φ z + β ≤ 0} =
      (fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β ≤ 0} := by
    ext r
    simp [dist_comm z₀, dist_eq_norm]
  rw [himg] at hglb
  exact hglb.unique (isGLB_norm_sub_halfspace hφ β z₀)

/-- **Boundary localization of halfspace minimizers**: if `0 ≤ φ z₀ + β` and `z` minimizes
`w ↦ ‖w - z₀‖` over `{w : E | φ w + β ≤ 0}`, then `z` lies on the boundary hyperplane
`φ z + β = 0`. -/
theorem apply_add_eq_zero_of_isMinOn_halfspace {φ : StrongDual ℝ E} {β : ℝ} {z₀ z : E}
    (hz₀ : 0 ≤ φ z₀ + β) (hz : φ z + β ≤ 0)
    (hmin : IsMinOn (fun w ↦ ‖w - z₀‖) {w : E | φ w + β ≤ 0} z) :
    φ z + β = 0 := by
  by_contra hne
  have hlt : φ z + β < 0 := lt_of_le_of_ne hz hne
  have hdenom : 0 < φ z₀ - φ z := by linarith
  have hzne : z ≠ z₀ := by
    intro heq
    subst heq
    linarith
  have hnorm_pos : 0 < ‖z - z₀‖ := norm_sub_pos_iff.mpr hzne
  let t : ℝ := (φ z₀ + β) / (φ z₀ - φ z)
  have ht0 : 0 ≤ t := div_nonneg hz₀ hdenom.le
  have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
  let zt : E := z₀ + t • (z - z₀)
  have hzt_mem : zt ∈ {w : E | φ w + β ≤ 0} := by
    change φ zt + β ≤ 0
    have hzt_eq : φ zt + β = 0 := by
      simp only [zt, map_add, map_smul, map_sub, smul_eq_mul]
      have hmul : t * (φ z - φ z₀) = -(φ z₀ + β) := by
        have : φ z - φ z₀ = -(φ z₀ - φ z) := by ring
        rw [this, mul_neg, div_mul_cancel₀ _ hdenom.ne']
      linarith
    exact hzt_eq.le
  have hzt_norm : ‖zt - z₀‖ < ‖z - z₀‖ := by
    have hsub : zt - z₀ = t • (z - z₀) := by simp [zt]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_lt_of_lt_one_left hnorm_pos ht1
  exact (not_le_of_gt hzt_norm) (isMinOn_iff.mp hmin zt hzt_mem)

end AscoliHyperplane

section AscoliProper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Attained Ascoli hyperplane minimum**: in any proper real normed space `E` (including every
finite-dimensional real normed space), the minimum of `‖z - z₀‖` over `{z : E | φ z + β = 0}`
(`φ ≠ 0`) is attained and equals `|φ z₀ + β| / ‖φ‖`. -/
theorem isLeast_norm_sub_hyperplane {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    IsLeast ((fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β = 0}) (|φ z₀ + β| / ‖φ‖) := by
  refine ⟨?_, (isGLB_norm_sub_hyperplane hφ β z₀).1⟩
  obtain ⟨y, hy, hdist⟩ :=
    (isClosed_hyperplane φ β).exists_infDist_eq_dist (hyperplane_nonempty hφ β) z₀
  refine ⟨y, hy, ?_⟩
  dsimp only
  rw [← dist_eq_norm, dist_comm, ← hdist, infDist_hyperplane hφ β z₀]

/-- **Attained halfspace minimum**: in any proper real normed space `E`, the minimum of `‖z - z₀‖`
over `{z : E | φ z + β ≤ 0}` (`φ ≠ 0`) is attained and equals `max 0 (φ z₀ + β) / ‖φ‖`. -/
theorem isLeast_norm_sub_halfspace {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (β : ℝ) (z₀ : E) :
    IsLeast ((fun z ↦ ‖z - z₀‖) '' {z : E | φ z + β ≤ 0}) (max 0 (φ z₀ + β) / ‖φ‖) := by
  refine ⟨?_, (isGLB_norm_sub_halfspace hφ β z₀).1⟩
  obtain ⟨y, hy, hdist⟩ :=
    (isClosed_halfspace φ β).exists_infDist_eq_dist (halfspace_nonempty hφ β) z₀
  refine ⟨y, hy, ?_⟩
  dsimp only
  rw [← dist_eq_norm, dist_comm, ← hdist, infDist_halfspace hφ β z₀]

end AscoliProper

/-! ### Metric projection uniqueness in strictly convex spaces -/

section StrictConvexProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **Uniqueness of metric projections in strictly convex spaces**: on any convex subset `s` of a
strictly convex real normed space `E`, any two minimizers `z₁, z₂ ∈ s` of `z ↦ ‖z - z₀‖` are
equal. -/
theorem eq_of_isMinOn_norm_sub_of_convex {s : Set E} (hs : Convex ℝ s) {z₀ z₁ z₂ : E}
    (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s)
    (hmin₁ : IsMinOn (fun z ↦ ‖z - z₀‖) s z₁)
    (hmin₂ : IsMinOn (fun z ↦ ‖z - z₀‖) s z₂) :
    z₁ = z₂ := by
  by_contra hne
  have hr : ‖z₁ - z₀‖ = ‖z₂ - z₀‖ :=
    le_antisymm (isMinOn_iff.mp hmin₁ z₂ hz₂) (isMinOn_iff.mp hmin₂ z₁ hz₁)
  let m : E := (2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂
  have hm_mem : m ∈ s :=
    hs hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
  have hm_sub : m - z₀ = (2⁻¹ : ℝ) • (z₁ - z₀) + (2⁻¹ : ℝ) • (z₂ - z₀) := by
    have hone : (2⁻¹ : ℝ) • z₀ + (2⁻¹ : ℝ) • z₀ = z₀ := by
      rw [← add_smul]
      norm_num
    calc
      m - z₀ = ((2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂) - ((2⁻¹ : ℝ) • z₀ + (2⁻¹ : ℝ) • z₀) := by
        rw [hone]
      _ = (2⁻¹ : ℝ) • (z₁ - z₀) + (2⁻¹ : ℝ) • (z₂ - z₀) := by
        simp only [smul_sub]
        abel
  have hsub_ne : z₁ - z₀ ≠ z₂ - z₀ := sub_left_injective.ne hne
  have hlt : ‖m - z₀‖ < ‖z₁ - z₀‖ := by
    rw [hm_sub]
    exact norm_combo_lt_of_ne le_rfl hr.symm.le hsub_ne (by norm_num) (by norm_num) (by norm_num)
  exact (not_le_of_gt hlt) (isMinOn_iff.mp hmin₁ m hm_mem)

end StrictConvexProjection

/-! ### Finite `PiLp` Hölder dual isometry and hyperplane distance -/

section PiLpHolder

variable {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **Uniform finite `PiLp` Hölder inequality**: for Hölder conjugate exponents `p, q : ℝ≥0∞`
(covering `(1, ∞)`, `(p, q)` with `1 < p, q < ∞`, and `(∞, 1)`), every `a, x : ι → ℝ` satisfies
`|a ⬝ᵥ x| ≤ ‖WithLp.toLp p a‖ * ‖WithLp.toLp q x‖`. -/
theorem abs_dotProduct_le_norm_toLp_mul (a x : ι → ℝ) :
    |a ⬝ᵥ x| ≤ ‖WithLp.toLp p a‖ * ‖WithLp.toLp q x‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hsum : |a ⬝ᵥ x| ≤ ∑ i : ι, |a i| * |x i| := by
    calc
      |a ⬝ᵥ x| = |∑ i : ι, a i * x i| := rfl
      _ ≤ ∑ i : ι, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, |a i| * |x i| := Finset.sum_congr rfl fun i _ ↦ abs_mul (a i) (x i)
  refine hsum.trans ?_
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    calc
      ∑ i : ι, |a i| * |x i| ≤ ∑ i : ι, ‖WithLp.toLp ∞ a‖ * |x i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ a) i)
          (abs_nonneg _)
      _ = ‖WithLp.toLp ∞ a‖ * ∑ i : ι, |x i| := (Finset.mul_sum _ _ _).symm
      _ = ‖WithLp.toLp ∞ a‖ * ‖WithLp.toLp 1 x‖ := by
        simp [PiLp.norm_eq_of_L1]
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
      calc
        ∑ i : ι, |a i| * |x i| ≤ ∑ i : ι, |a i| * ‖WithLp.toLp ∞ x‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ x) i)
            (abs_nonneg _)
        _ = (∑ i : ι, |a i|) * ‖WithLp.toLp ∞ x‖ := (Finset.sum_mul _ _ _).symm
        _ = ‖WithLp.toLp 1 a‖ * ‖WithLp.toLp ∞ x‖ := by
          simp [PiLp.norm_eq_of_L1]
    · have hpq : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      calc
        ∑ i : ι, |a i| * |x i|
          ≤ (∑ i : ι, |a i| ^ p.toReal) ^ (1 / p.toReal) *
              (∑ i : ι, |x i| ^ q.toReal) ^ (1 / q.toReal) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
            (fun i _ ↦ abs_nonneg _) (fun i _ ↦ abs_nonneg _)
        _ = ‖WithLp.toLp p a‖ * ‖WithLp.toLp q x‖ := by
          rw [PiLp.norm_eq_sum hpq.pos, PiLp.norm_eq_sum hpq.symm.pos]
          simp

/-- **Norm attainment for the finite `PiLp` pairing**: for Hölder conjugate exponents
`p, q : ℝ≥0∞` and any `a : ι → ℝ`, there exists `x : ι → ℝ` such that `‖WithLp.toLp q x‖ ≤ 1`
and `a ⬝ᵥ x = ‖WithLp.toLp p a‖`. -/
theorem exists_norm_toLp_le_one_dotProduct_eq (a : ι → ℝ) :
    ∃ x : ι → ℝ, ‖WithLp.toLp q x‖ ≤ 1 ∧ a ⬝ᵥ x = ‖WithLp.toLp p a‖ := by
  have hfp : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have hfq : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  by_cases ha0 : a = 0
  · refine ⟨0, ?_, ?_⟩
    · simp
    · subst ha0
      simp
  have hne_ι : Nonempty ι := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    exact ha0 (Subsingleton.elim _ _)
  have haLp_ne : WithLp.toLp p a ≠ 0 := (WithLp.toLp_eq_zero p).not.mpr ha0
  have hM_pos : 0 < ‖WithLp.toLp p a‖ := norm_pos_iff.mpr haLp_ne
  let sgn : ι → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
  have hsgn_abs : ∀ i, |sgn i| = 1 := fun i ↦ by
    dsimp [sgn]
    split_ifs <;> norm_num
  have hsgn_mul : ∀ i, a i * sgn i = |a i| := fun i ↦ by
    dsimp [sgn]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h
      rw [mul_neg_one, abs_of_neg h]
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    refine ⟨sgn, ?_, ?_⟩
    · rw [PiLp.norm_toLp]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, hsgn_abs i]
    · change ∑ i : ι, a i * sgn i = ‖WithLp.toLp 1 a‖
      rw [PiLp.norm_eq_of_L1]
      exact Finset.sum_congr rfl fun i _ ↦ by simpa using hsgn_mul i
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
      classical
      obtain ⟨i₀, -, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ |a i|) Finset.univ_nonempty
      refine ⟨Pi.single i₀ (sgn i₀), ?_, ?_⟩
      · rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, hsgn_abs i₀]
      · rw [dotProduct_single, hsgn_mul i₀, PiLp.norm_eq_ciSup]
        refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt
          (fun i ↦ by simpa using hi₀_max i (Finset.mem_univ i))
          fun w hw ↦ ⟨i₀, by simpa using hw⟩).symm
    · have hp_gt : 1 < p := lt_of_le_of_ne hfp.out (Ne.symm hp1)
      have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp_gt).ne
      have hpq : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      set P : ℝ := p.toReal
      set Q : ℝ := q.toReal
      set M : ℝ := ‖WithLp.toLp p a‖
      have hMP : M ^ P = ∑ i : ι, |a i| ^ P := by
        dsimp [M]
        rw [PiLp.norm_eq_sum hpq.pos]
        have hnonneg : 0 ≤ ∑ i : ι, ‖(WithLp.toLp p a) i‖ ^ P :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
        simp
      let x : ι → ℝ := fun i ↦ sgn i * (|a i| ^ (P - 1) / M ^ (P - 1))
      refine ⟨x, ?_, ?_⟩
      · have hq_sum : ∑ i : ι, |x i| ^ Q = 1 := by
          have hterm : ∀ i : ι, |x i| ^ Q = |a i| ^ P / M ^ P := by
            intro i
            have hx_abs : |x i| = (|a i| / M) ^ (P - 1) := by
              dsimp [x]
              rw [abs_mul, hsgn_abs i, one_mul,
                abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                  (Real.rpow_nonneg hM_pos.le _)),
                Real.div_rpow (abs_nonneg _) hM_pos.le]
            rw [hx_abs, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hM_pos.le),
              hpq.sub_one_mul_conj, Real.div_rpow (abs_nonneg _) hM_pos.le]
          calc
            ∑ i : ι, |x i| ^ Q = ∑ i : ι, |a i| ^ P / M ^ P :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
            _ = (∑ i : ι, |a i| ^ P) / M ^ P := (Finset.sum_div _ _ _).symm
            _ = 1 := by rw [← hMP, div_self (Real.rpow_pos_of_pos hM_pos P).ne']
        rw [PiLp.norm_eq_sum hpq.symm.pos]
        have hnorm_sum : ∑ i : ι, ‖(WithLp.toLp q x) i‖ ^ Q = 1 := by
          simpa using hq_sum
        rw [hnorm_sum, Real.one_rpow]
      · have hterm : ∀ i : ι, a i * x i = |a i| ^ P / M ^ (P - 1) := by
          intro i
          dsimp [x]
          rw [← mul_assoc, hsgn_mul i, ← mul_div_assoc]
          congr 1
          by_cases hai : |a i| = 0
          · rw [hai, zero_mul, Real.zero_rpow hpq.pos.ne']
          · have hai_pos : 0 < |a i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hai)
            calc
              |a i| * |a i| ^ (P - 1) = |a i| ^ (1 : ℝ) * |a i| ^ (P - 1) := by
                rw [Real.rpow_one]
              _ = |a i| ^ P := by rw [← Real.rpow_add hai_pos, add_sub_cancel]
        calc
          a ⬝ᵥ x = ∑ i : ι, a i * x i := rfl
          _ = ∑ i : ι, |a i| ^ P / M ^ (P - 1) := Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (∑ i : ι, |a i| ^ P) / M ^ (P - 1) := (Finset.sum_div _ _ _).symm
          _ = M ^ P / M ^ (P - 1) := by rw [hMP]
          _ = M := by
            rw [← Real.rpow_sub hM_pos, sub_sub_cancel, Real.rpow_one]

end PiLpHolder

section PiLpDualEquiv

variable {ι : Type*} [Fintype ι]

/-- The canonical real-linear isometric equivalence identifying `PiLp p (fun _ : ι ↦ ℝ)` with
`StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ))` via the dot-product pairing, uniformly for all Hölder
conjugate exponents `p, q : ℝ≥0∞`. -/
noncomputable def piLpDualLinearIsometryEquiv (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] :
    PiLp p (fun _ : ι ↦ ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ)) where
  toFun a :=
    LinearMap.mkContinuous
      ({ toFun := fun x ↦ WithLp.ofLp a ⬝ᵥ WithLp.ofLp x
         map_add' := fun x y ↦ by simp [dotProduct_add]
         map_smul' := fun c x ↦ by simp [dotProduct_smul] } :
          PiLp q (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ)
      ‖a‖
      fun x ↦ by
        simpa using
          abs_dotProduct_le_norm_toLp_mul (p := p) (q := q) (WithLp.ofLp a) (WithLp.ofLp x)
  invFun ψ := WithLp.toLp p fun i : ι ↦ ψ (PiLp.basisFun q ℝ ι i)
  left_inv a := by
    classical
    ext i
    change WithLp.ofLp a ⬝ᵥ WithLp.ofLp (PiLp.basisFun q ℝ ι i) = a i
    rw [PiLp.basisFun_apply, PiLp.ofLp_single, dotProduct_single, mul_one]
  right_inv ψ := by
    ext x
    change (∑ i : ι, ψ (PiLp.basisFun q ℝ ι i) * x i) = ψ x
    have hrepr := (PiLp.basisFun q ℝ ι).sum_repr x
    conv_rhs => rw [← hrepr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.basisFun_repr, map_smul, smul_eq_mul, mul_comm]
  map_add' a₁ a₂ := by
    ext x
    change (WithLp.ofLp a₁ + WithLp.ofLp a₂) ⬝ᵥ WithLp.ofLp x =
      WithLp.ofLp a₁ ⬝ᵥ WithLp.ofLp x + WithLp.ofLp a₂ ⬝ᵥ WithLp.ofLp x
    exact add_dotProduct _ _ _
  map_smul' c a := by
    ext x
    change (c • WithLp.ofLp a) ⬝ᵥ WithLp.ofLp x = c * (WithLp.ofLp a ⬝ᵥ WithLp.ofLp x)
    simp [smul_dotProduct]
  norm_map' a := by
    let Φ : StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ)) :=
      LinearMap.mkContinuous
        ({ toFun := fun x ↦ WithLp.ofLp a ⬝ᵥ WithLp.ofLp x
           map_add' := fun x y ↦ by simp [dotProduct_add]
           map_smul' := fun c x ↦ by simp [dotProduct_smul] } :
            PiLp q (fun _ : ι ↦ ℝ) →ₗ[ℝ] ℝ)
        ‖a‖
        fun x ↦ by
          simpa using
            abs_dotProduct_le_norm_toLp_mul (p := p) (q := q) (WithLp.ofLp a) (WithLp.ofLp x)
    change ‖Φ‖ = ‖a‖
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _) ?_
    obtain ⟨x, hx_norm, hx_dot⟩ :=
      exists_norm_toLp_le_one_dotProduct_eq (p := p) (q := q) (WithLp.ofLp a)
    let xLp : PiLp q (fun _ : ι ↦ ℝ) := WithLp.toLp q x
    calc
      ‖a‖ = WithLp.ofLp a ⬝ᵥ x := hx_dot.symm
      _ = Φ xLp := rfl
      _ ≤ |Φ xLp| := le_abs_self _
      _ ≤ ‖Φ‖ * ‖xLp‖ := by simpa using Φ.le_opNorm xLp
      _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg Φ)
      _ = ‖Φ‖ := mul_one _

/-- The continuous linear equivalence underlying `NormedSpace.piLpDualLinearIsometryEquiv`. -/
noncomputable abbrev piLpDualContinuousLinearEquiv (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] :
    PiLp p (fun _ : ι ↦ ℝ) ≃L[ℝ] StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ)) :=
  (piLpDualLinearIsometryEquiv p q).toContinuousLinearEquiv

section PiLpDualAPI

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

@[simp, grind =]
theorem piLpDualLinearIsometryEquiv_apply (a : PiLp p (fun _ : ι ↦ ℝ))
    (x : PiLp q (fun _ : ι ↦ ℝ)) :
    (piLpDualLinearIsometryEquiv p q a) x = WithLp.ofLp a ⬝ᵥ WithLp.ofLp x :=
  rfl

/-- Coordinate-sum evaluation of `NormedSpace.piLpDualLinearIsometryEquiv`. -/
theorem piLpDualLinearIsometryEquiv_apply_eq_sum (a : PiLp p (fun _ : ι ↦ ℝ))
    (x : PiLp q (fun _ : ι ↦ ℝ)) :
    (piLpDualLinearIsometryEquiv p q a) x = ∑ i : ι, a i * x i :=
  rfl

@[simp, grind =]
theorem piLpDualLinearIsometryEquiv_symm_apply
    (ψ : StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ))) (i : ι) :
    ((piLpDualLinearIsometryEquiv p q).symm ψ) i = ψ (PiLp.basisFun q ℝ ι i) :=
  rfl

/-- Componentwise evaluation of `(NormedSpace.piLpDualLinearIsometryEquiv p q).symm` on
single-coordinate basis vectors `PiLp.single q i 1`. -/
theorem piLpDualLinearIsometryEquiv_symm_apply_single [DecidableEq ι]
    (ψ : StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ))) (i : ι) :
    ((piLpDualLinearIsometryEquiv p q).symm ψ) i = ψ (PiLp.single q i 1) := by
  simp

/-- Operator-norm preservation for `NormedSpace.piLpDualLinearIsometryEquiv`. -/
theorem norm_piLpDualLinearIsometryEquiv (a : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖piLpDualLinearIsometryEquiv p q a‖ = ‖a‖ :=
  (piLpDualLinearIsometryEquiv p q).norm_map a

end PiLpDualAPI

end PiLpDualEquiv

section PiLpHyperplaneDistance

variable {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} [p.HolderConjugate q]

omit [p.HolderConjugate q] in
private lemma properSpace_piLp_real [Fact (1 ≤ q)] :
    ProperSpace (PiLp q (fun _ : ι ↦ ℝ)) := by
  have : Module.Finite ℝ (PiLp q (fun _ : ι ↦ ℝ)) :=
    Module.Finite.of_basis (PiLp.basisFun q ℝ ι)
  exact FiniteDimensional.proper ℝ (PiLp q (fun _ : ι ↦ ℝ))

/-- **Attained `PiLp` hyperplane minimum**: for Hölder conjugate `p, q : ℝ≥0∞`, any nonzero
normal vector `a : ι → ℝ`, shift `β : ℝ`, and anchor `z₀ : ι → ℝ`, the minimum `ℓ_q` perturbation
distance `‖WithLp.toLp q (z - z₀)‖` over `{z : ι → ℝ | a ⬝ᵥ z + β = 0}` is attained and equals
`|a ⬝ᵥ z₀ + β| / ‖WithLp.toLp p a‖`. -/
theorem isLeast_piLp_norm_sub_hyperplane {a : ι → ℝ} (ha : a ≠ 0) (β : ℝ) (z₀ : ι → ℝ) :
    IsLeast ((fun z : ι → ℝ ↦ ‖WithLp.toLp q (z - z₀)‖) '' {z : ι → ℝ | a ⬝ᵥ z + β = 0})
      (|a ⬝ᵥ z₀ + β| / ‖WithLp.toLp p a‖) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : ProperSpace (PiLp q (fun _ : ι ↦ ℝ)) := properSpace_piLp_real
  let aLp : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p a
  let φ : StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ)) := piLpDualLinearIsometryEquiv p q aLp
  have haLp : aLp ≠ 0 := (WithLp.toLp_eq_zero p).not.mpr ha
  have hφ : φ ≠ 0 := by simp [φ, haLp]
  have himg :
      ((fun z : ι → ℝ ↦ ‖WithLp.toLp q (z - z₀)‖) '' {z : ι → ℝ | a ⬝ᵥ z + β = 0}) =
        ((fun z : PiLp q (fun _ : ι ↦ ℝ) ↦ ‖z - WithLp.toLp q z₀‖) ''
          {z : PiLp q (fun _ : ι ↦ ℝ) | φ z + β = 0}) := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨WithLp.toLp q z, hz, by dsimp only; rw [← WithLp.toLp_sub]⟩
    · rintro ⟨zLp, hzLp, rfl⟩
      exact ⟨WithLp.ofLp zLp, hzLp, by simp⟩
  rw [himg]
  simpa [φ, aLp, norm_piLpDualLinearIsometryEquiv] using
    isLeast_norm_sub_hyperplane hφ β (WithLp.toLp q z₀)

/-- Infimum (`sInf`) formulation of `NormedSpace.isLeast_piLp_norm_sub_hyperplane`. -/
theorem csInf_piLp_norm_sub_hyperplane {a : ι → ℝ} (ha : a ≠ 0) (β : ℝ) (z₀ : ι → ℝ) :
    sInf ((fun z : ι → ℝ ↦ ‖WithLp.toLp q (z - z₀)‖) '' {z : ι → ℝ | a ⬝ᵥ z + β = 0}) =
      |a ⬝ᵥ z₀ + β| / ‖WithLp.toLp p a‖ :=
  (isLeast_piLp_norm_sub_hyperplane (p := p) (q := q) ha β z₀).csInf_eq

/-- **Attained `PiLp` halfspace minimum**: for Hölder conjugate `p, q : ℝ≥0∞`, any nonzero
normal vector `a : ι → ℝ`, shift `β : ℝ`, and anchor `z₀ : ι → ℝ`, the minimum `ℓ_q` distance
`‖WithLp.toLp q (z - z₀)‖` over `{z : ι → ℝ | a ⬝ᵥ z + β ≤ 0}` is attained and equals
`max 0 (a ⬝ᵥ z₀ + β) / ‖WithLp.toLp p a‖`. -/
theorem isLeast_piLp_norm_sub_halfspace {a : ι → ℝ} (ha : a ≠ 0) (β : ℝ) (z₀ : ι → ℝ) :
    IsLeast ((fun z : ι → ℝ ↦ ‖WithLp.toLp q (z - z₀)‖) '' {z : ι → ℝ | a ⬝ᵥ z + β ≤ 0})
      (max 0 (a ⬝ᵥ z₀ + β) / ‖WithLp.toLp p a‖) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : ProperSpace (PiLp q (fun _ : ι ↦ ℝ)) := properSpace_piLp_real
  let aLp : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p a
  let φ : StrongDual ℝ (PiLp q (fun _ : ι ↦ ℝ)) := piLpDualLinearIsometryEquiv p q aLp
  have haLp : aLp ≠ 0 := (WithLp.toLp_eq_zero p).not.mpr ha
  have hφ : φ ≠ 0 := by simp [φ, haLp]
  have himg :
      ((fun z : ι → ℝ ↦ ‖WithLp.toLp q (z - z₀)‖) '' {z : ι → ℝ | a ⬝ᵥ z + β ≤ 0}) =
        ((fun z : PiLp q (fun _ : ι ↦ ℝ) ↦ ‖z - WithLp.toLp q z₀‖) ''
          {z : PiLp q (fun _ : ι ↦ ℝ) | φ z + β ≤ 0}) := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨WithLp.toLp q z, hz, by dsimp only; rw [← WithLp.toLp_sub]⟩
    · rintro ⟨zLp, hzLp, rfl⟩
      exact ⟨WithLp.ofLp zLp, hzLp, by simp⟩
  rw [himg]
  simpa [φ, aLp, norm_piLpDualLinearIsometryEquiv] using
    isLeast_norm_sub_halfspace hφ β (WithLp.toLp q z₀)

/-- Infimum (`sInf`) formulation of `NormedSpace.isLeast_piLp_norm_sub_halfspace`. -/
theorem csInf_piLp_norm_sub_halfspace {a : ι → ℝ} (ha : a ≠ 0) (β : ℝ) (z₀ : ι → ℝ) :
    sInf ((fun z : ι → ℝ ↦ ‖WithLp.toLp q (z - z₀)‖) '' {z : ι → ℝ | a ⬝ᵥ z + β ≤ 0}) =
      max 0 (a ⬝ᵥ z₀ + β) / ‖WithLp.toLp p a‖ :=
  (isLeast_piLp_norm_sub_halfspace (p := p) (q := q) ha β z₀).csInf_eq

end PiLpHyperplaneDistance

end NormedSpace

namespace PiLp

/-! ### Exponent antitonicity and strict convexity of finite `PiLp` spaces -/

section Antitone

variable {ι : Type*} [Fintype ι] {p₁ p₂ : ℝ≥0∞}

/-- **Exponent antitonicity for finite `PiLp` products of seminormed groups**: for
`1 ≤ p₁ ≤ p₂ ≤ ∞` and any finite family `x : ∀ i, E i`, one has
`‖WithLp.toLp p₂ x‖ ≤ ‖WithLp.toLp p₁ x‖`. -/
theorem norm_toLp_le_of_seminormed {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (x : ∀ i, E i) :
    ‖WithLp.toLp p₂ x‖ ≤ ‖WithLp.toLp p₁ x‖ := by
  have hfp₁ : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have hfp₂ : Fact (1 ≤ p₂) := ⟨hp₁.trans hp⟩
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · have hx₂ : WithLp.toLp p₂ x = 0 := Subsingleton.elim _ _
    have hx₁ : WithLp.toLp p₁ x = 0 := Subsingleton.elim _ _
    simp [hx₂, hx₁]
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · rw [PiLp.norm_eq_ciSup]
    exact ciSup_le fun i ↦ PiLp.norm_apply_le (WithLp.toLp p₁ x) i
  · have hp₁_top : p₁ ≠ ∞ := fun htop ↦ hp₂_top (top_unique (htop ▸ hp))
    have hp₁_pos : 0 < p₁.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp₁_top hp₁)
    have hp₂_pos : 0 < p₂.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp₂_top (hp₁.trans hp))
    have hpR : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp₂_top hp
    set M : ℝ := ‖WithLp.toLp p₁ x‖
    by_cases hM0 : M = 0
    · have hx0 : ∀ i, ‖x i‖ = 0 := fun i ↦
        le_antisymm ((PiLp.norm_apply_le (WithLp.toLp p₁ x) i).trans_eq hM0) (norm_nonneg _)
      rw [hM0, PiLp.norm_eq_sum hp₂_pos]
      have hsum0 : ∑ i : ι, ‖(WithLp.toLp p₂ x) i‖ ^ p₂.toReal = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          change ‖x i‖ ^ p₂.toReal = 0
          rw [hx0 i, Real.zero_rpow hp₂_pos.ne']
      rw [hsum0, Real.zero_rpow (one_div_ne_zero hp₂_pos.ne')]
    · have hM_pos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM0)
      have hcoord : ∀ i, ‖x i‖ / M ≤ 1 := fun i ↦
        (div_le_one hM_pos).mpr (PiLp.norm_apply_le (WithLp.toLp p₁ x) i)
      have hsum_le : ∑ i : ι, (‖x i‖ / M) ^ p₂.toReal ≤ ∑ i : ι, (‖x i‖ / M) ^ p₁.toReal := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi0 : ‖x i‖ / M = 0
        · rw [hi0, Real.zero_rpow hp₂_pos.ne', Real.zero_rpow hp₁_pos.ne']
        · have hi_pos : 0 < ‖x i‖ / M :=
            lt_of_le_of_ne (div_nonneg (norm_nonneg _) hM_pos.le) (Ne.symm hi0)
          exact Real.rpow_le_rpow_of_exponent_ge hi_pos (hcoord i) hpR
      have hsum_p₁ : ∑ i : ι, (‖x i‖ / M) ^ p₁.toReal = 1 := by
        have hM_pow : M ^ p₁.toReal = ∑ i : ι, ‖x i‖ ^ p₁.toReal := by
          dsimp [M]
          rw [PiLp.norm_eq_sum hp₁_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp₁_pos.ne', Real.rpow_one]
        calc
          ∑ i : ι, (‖x i‖ / M) ^ p₁.toReal
            = ∑ i : ι, ‖x i‖ ^ p₁.toReal / M ^ p₁.toReal :=
              Finset.sum_congr rfl fun i _ ↦ Real.div_rpow (norm_nonneg _) hM_pos.le _
          _ = (∑ i : ι, ‖x i‖ ^ p₁.toReal) / M ^ p₁.toReal := (Finset.sum_div _ _ _).symm
          _ = 1 := by rw [← hM_pow, div_self (Real.rpow_pos_of_pos hM_pos _).ne']
      rw [hsum_p₁] at hsum_le
      have hsum_p₂ : ∑ i : ι, ‖x i‖ ^ p₂.toReal ≤ M ^ p₂.toReal := by
        have hdiv : (∑ i : ι, ‖x i‖ ^ p₂.toReal) / M ^ p₂.toReal ≤ 1 := by
          calc
            (∑ i : ι, ‖x i‖ ^ p₂.toReal) / M ^ p₂.toReal
              = ∑ i : ι, ‖x i‖ ^ p₂.toReal / M ^ p₂.toReal := Finset.sum_div _ _ _
            _ = ∑ i : ι, (‖x i‖ / M) ^ p₂.toReal :=
              Finset.sum_congr rfl fun i _ ↦ (Real.div_rpow (norm_nonneg _) hM_pos.le _).symm
            _ ≤ 1 := hsum_le
        exact (div_le_one (Real.rpow_pos_of_pos hM_pos _)).mp hdiv
      rw [PiLp.norm_eq_sum hp₂_pos]
      calc
        (∑ i : ι, ‖(WithLp.toLp p₂ x) i‖ ^ p₂.toReal) ^ (1 / p₂.toReal)
          ≤ (M ^ p₂.toReal) ^ (1 / p₂.toReal) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum_p₂ (one_div_nonneg.mpr hp₂_pos.le)
        _ = M := by
          rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp₂_pos.ne', Real.rpow_one]

/-- **Exponent antitonicity for finite `ℓ_p` coordinate vectors**: for `1 ≤ p₁ ≤ p₂ ≤ ∞` and
`a : ι → ℝ`, one has `‖WithLp.toLp p₂ a‖ ≤ ‖WithLp.toLp p₁ a‖`. -/
theorem norm_toLp_le_norm_toLp_of_le (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (a : ι → ℝ) :
    ‖WithLp.toLp p₂ a‖ ≤ ‖WithLp.toLp p₁ a‖ :=
  norm_toLp_le_of_seminormed hp₁ hp a

end Antitone

section StrictConvex

variable {ι : Type*} [Fintype ι]

/-- **Strict convexity of finite dependent `PiLp` products**: for `1 < q < ∞` and any finite
family of strictly convex real normed spaces `E i`, the product `PiLp q E` is strictly convex over
`ℝ`. -/
theorem strictConvexSpace_pi {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, StrictConvexSpace ℝ (E i)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq₁ : 1 < q) (hq_top : q ≠ ⊤) :
    StrictConvexSpace ℝ (PiLp q E) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hxy h2 ↦ ?_
  have hqR : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq₁
  have hq0 : 0 < q.toReal := zero_lt_one.trans hqR
  have hsum_eq_one : ∀ {z : PiLp q E}, ‖z‖ = 1 → ∑ i : ι, ‖z i‖ ^ q.toReal = 1 := by
    intro z hz
    have hpow : ‖z‖ ^ q.toReal = 1 := by rw [hz, Real.one_rpow]
    rw [PiLp.norm_eq_sum hq0, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    exact hpow
  have hx_sum : ∑ i : ι, ‖x i‖ ^ q.toReal = 1 := hsum_eq_one hx
  have hy_sum : ∑ i : ι, ‖y i‖ ^ q.toReal = 1 := hsum_eq_one hy
  have hmid_norm : ‖(2⁻¹ : ℝ) • (x + y)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), h2]
    norm_num
  have hmid_sum : ∑ i : ι, ‖(2⁻¹ : ℝ) • x i + (2⁻¹ : ℝ) • y i‖ ^ q.toReal = 1 := by
    simpa [smul_add] using hsum_eq_one hmid_norm
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, x i ≠ y i := by
    by_contra! h
    exact hxy (PiLp.ext h)
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      ‖(2⁻¹ : ℝ) • x i + (2⁻¹ : ℝ) • y i‖ ^ q.toReal ≤
        2⁻¹ * ‖x i‖ ^ q.toReal + 2⁻¹ * ‖y i‖ ^ q.toReal := by
    intro i _
    simpa only [smul_eq_mul] using
      (TauCeti.strictConvexOn_norm_rpow (E := E i) hqR).convexOn.2 (mem_univ (x i))
        (mem_univ (y i)) (by norm_num) (by norm_num) (by norm_num)
  have hlt_i₀ :
      ‖(2⁻¹ : ℝ) • x i₀ + (2⁻¹ : ℝ) • y i₀‖ ^ q.toReal <
        2⁻¹ * ‖x i₀‖ ^ q.toReal + 2⁻¹ * ‖y i₀‖ ^ q.toReal := by
    simpa only [smul_eq_mul] using
      (TauCeti.strictConvexOn_norm_rpow (E := E i₀) hqR).2 (mem_univ (x i₀)) (mem_univ (y i₀))
        hi₀ (by norm_num) (by norm_num) (by norm_num)
  have hsum_lt := Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
  have hrhs :
      ∑ i : ι, (2⁻¹ * ‖x i‖ ^ q.toReal + 2⁻¹ * ‖y i‖ ^ q.toReal) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx_sum, hy_sum]
    norm_num
  linarith

/-- **Strict convexity of `PiLp q (fun _ : ι ↦ ℝ)` for `1 < q < ∞`**. -/
theorem strictConvexSpace_of_one_lt_of_ne_top {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq₁ : 1 < q) (hq_top : q ≠ ⊤) :
    StrictConvexSpace ℝ (PiLp q (fun _ : ι ↦ ℝ)) :=
  strictConvexSpace_pi hq₁ hq_top

/-- **Uniqueness of `ℓ_q` metric projections onto convex subsets of `ι → ℝ` for `1 < q < ∞`**:
any two minimizers `z₁, z₂ ∈ s` of `z ↦ ‖WithLp.toLp q (z - z₀)‖` over a convex set
`s : Set (ι → ℝ)` coincide. -/
theorem eq_of_isMinOn_toLp_sub_of_convex {q : ℝ≥0∞} (hq₁ : 1 < q) (hq_top : q ≠ ⊤)
    {s : Set (ι → ℝ)} (hs : Convex ℝ s) {z₀ z₁ z₂ : ι → ℝ} (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s)
    (hmin₁ : IsMinOn (fun z ↦ ‖WithLp.toLp q (z - z₀)‖) s z₁)
    (hmin₂ : IsMinOn (fun z ↦ ‖WithLp.toLp q (z - z₀)‖) s z₂) :
    z₁ = z₂ := by
  have : Fact (1 ≤ q) := ⟨hq₁.le⟩
  have : StrictConvexSpace ℝ (PiLp q (fun _ : ι ↦ ℝ)) :=
    strictConvexSpace_of_one_lt_of_ne_top hq₁ hq_top
  let sLp : Set (PiLp q (fun _ : ι ↦ ℝ)) := WithLp.toLp q '' s
  have hsLp : Convex ℝ sLp :=
    hs.linear_image (WithLp.linearEquiv q ℝ (ι → ℝ)).symm.toLinearMap
  have hmin₁' : IsMinOn (fun w ↦ ‖w - WithLp.toLp q z₀‖) sLp (WithLp.toLp q z₁) := by
    rw [isMinOn_iff]
    rintro _ ⟨z, hz, rfl⟩
    simpa only [← WithLp.toLp_sub] using isMinOn_iff.mp hmin₁ z hz
  have hmin₂' : IsMinOn (fun w ↦ ‖w - WithLp.toLp q z₀‖) sLp (WithLp.toLp q z₂) := by
    rw [isMinOn_iff]
    rintro _ ⟨z, hz, rfl⟩
    simpa only [← WithLp.toLp_sub] using isMinOn_iff.mp hmin₂ z hz
  have heq :=
    NormedSpace.eq_of_isMinOn_norm_sub_of_convex hsLp ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      hmin₁' hmin₂'
  exact WithLp.toLp_injective q heq

end StrictConvex

end PiLp

/-! ### Concrete `Fin 2` positive and negative benchmark witnesses -/

namespace NormedSpace

private lemma fin2_norm_toLp_top (x y : ℝ) :
    ‖WithLp.toLp ∞ (![x, y] : Fin 2 → ℝ)‖ = max |x| |y| := by
  rw [PiLp.norm_toLp]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg x))).mpr fun i ↦ ?_
    fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 0
  · simpa using norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 1

/-- Concrete `Fin 2` hyperplane distance witness across all three canonical regimes: for the line
`3 z₀ + 4 z₁ - 10 = 0` in `Fin 2 → ℝ` and anchor `0`, the exact attained minimum `ℓ_1`, `ℓ_2`, and
`ℓ_∞` distances are `5 / 2`, `2`, and `10 / 7`, respectively. -/
theorem fin2_hyperplane_distances_l1_l2_linfty :
    IsLeast ((fun z : Fin 2 → ℝ ↦ ‖WithLp.toLp 1 z‖) ''
      {z : Fin 2 → ℝ | ![3, 4] ⬝ᵥ z + (-10 : ℝ) = 0}) (5 / 2 : ℝ) ∧
    IsLeast ((fun z : Fin 2 → ℝ ↦ ‖WithLp.toLp 2 z‖) ''
      {z : Fin 2 → ℝ | ![3, 4] ⬝ᵥ z + (-10 : ℝ) = 0}) (2 : ℝ) ∧
    IsLeast ((fun z : Fin 2 → ℝ ↦ ‖WithLp.toLp ∞ z‖) ''
      {z : Fin 2 → ℝ | ![3, 4] ⬝ᵥ z + (-10 : ℝ) = 0}) (10 / 7 : ℝ) := by
  have ha : (![3, 4] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have h_top : ‖WithLp.toLp ∞ (![3, 4] : Fin 2 → ℝ)‖ = 4 := by
    rw [fin2_norm_toLp_top]; norm_num
  have h_two : ‖WithLp.toLp 2 (![3, 4] : Fin 2 → ℝ)‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    rw [show |(3 : ℝ)| ^ 2 + |(4 : ℝ)| ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_one : ‖WithLp.toLp 1 (![3, 4] : Fin 2 → ℝ)‖ = 7 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num
  have hsub (q : ℝ≥0∞) : (fun z : Fin 2 → ℝ ↦ ‖WithLp.toLp q (z - 0)‖) =
      fun z ↦ ‖WithLp.toLp q z‖ := funext fun z ↦ by rw [sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · have h := isLeast_piLp_norm_sub_hyperplane (p := ∞) (q := 1) ha (-10) 0
    rwa [hsub 1, dotProduct_zero, h_top, show |(0 : ℝ) + -10| / 4 = 5 / 2 by norm_num] at h
  · have h := isLeast_piLp_norm_sub_hyperplane (p := 2) (q := 2) ha (-10) 0
    rwa [hsub 2, dotProduct_zero, h_two, show |(0 : ℝ) + -10| / 5 = 2 by norm_num] at h
  · have h := isLeast_piLp_norm_sub_hyperplane (p := 1) (q := ∞) ha (-10) 0
    rwa [hsub ∞, dotProduct_zero, h_one, show |(0 : ℝ) + -10| / 7 = 10 / 7 by norm_num] at h

end NormedSpace

namespace PiLp

private lemma isMinOn_halfspace_zero_of_norm_eq {p q : ℝ≥0∞} [p.HolderConjugate q]
    {a z : Fin 2 → ℝ} (ha : a ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hnorm : ‖WithLp.toLp q z‖ = β / ‖WithLp.toLp p a‖) :
    IsMinOn (fun w ↦ ‖WithLp.toLp q w‖) {w : Fin 2 → ℝ | a ⬝ᵥ w + β ≤ 0} z := by
  have hleast := NormedSpace.isLeast_piLp_norm_sub_halfspace (p := p) (q := q) ha β 0
  rw [isMinOn_iff]
  intro w hw
  have hlow := hleast.2 ⟨w, hw, rfl⟩
  dsimp only at hlow
  rwa [sub_zero, dotProduct_zero, zero_add, max_eq_right hβ, ← hnorm] at hlow

private lemma not_strictConvexSpace_of_two_halfspace_mins {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hsc : StrictConvexSpace ℝ (PiLp q (fun _ : Fin 2 ↦ ℝ)))
    {a z₁ z₂ : Fin 2 → ℝ} {β : ℝ} (hne : z₁ ≠ z₂)
    (hm₁ : z₁ ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + β ≤ 0})
    (hm₂ : z₂ ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + β ≤ 0})
    (hmin₁ : IsMinOn (fun w ↦ ‖WithLp.toLp q w‖) {z : Fin 2 → ℝ | a ⬝ᵥ z + β ≤ 0} z₁)
    (hmin₂ : IsMinOn (fun w ↦ ‖WithLp.toLp q w‖) {z : Fin 2 → ℝ | a ⬝ᵥ z + β ≤ 0} z₂) :
    False := by
  let φ : StrongDual ℝ (PiLp q (fun _ : Fin 2 ↦ ℝ)) :=
    NormedSpace.piLpDualLinearIsometryEquiv p q (WithLp.toLp p a)
  let sLp : Set (PiLp q (fun _ : Fin 2 ↦ ℝ)) := {w | φ w + β ≤ 0}
  have hsLp : Convex ℝ sLp := NormedSpace.convex_halfspace φ β
  have hm₁' : WithLp.toLp q z₁ ∈ sLp := hm₁
  have hm₂' : WithLp.toLp q z₂ ∈ sLp := hm₂
  have hmin₁' : IsMinOn (fun w ↦ ‖w - 0‖) sLp (WithLp.toLp q z₁) := by
    rw [isMinOn_iff]
    intro w hw
    have hw' : WithLp.ofLp w ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + β ≤ 0} := hw
    simpa [sub_zero] using isMinOn_iff.mp hmin₁ (WithLp.ofLp w) hw'
  have hmin₂' : IsMinOn (fun w ↦ ‖w - 0‖) sLp (WithLp.toLp q z₂) := by
    rw [isMinOn_iff]
    intro w hw
    have hw' : WithLp.ofLp w ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + β ≤ 0} := hw
    simpa [sub_zero] using isMinOn_iff.mp hmin₂ (WithLp.ofLp w) hw'
  exact hne (WithLp.toLp_injective q
    (NormedSpace.eq_of_isMinOn_norm_sub_of_convex hsLp hm₁' hm₂' hmin₁' hmin₂'))

/-- Positive strict-convexity witness on `Fin 2 → ℝ`: the `ℓ_2` metric projection of `0` onto the
closed diagonal halfspace `{z : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ z + 2 ≤ 0}` is uniquely attained at
`![1, 1]` with distance `√2`. -/
theorem fin2_existsUnique_l2_projection_halfspace :
    ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ = √2 ∧
    ∃! z : Fin 2 → ℝ, z ∈ {w : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ w + 2 ≤ 0} ∧
      IsMinOn (fun w ↦ ‖WithLp.toLp 2 w‖) {w : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ w + 2 ≤ 0} z := by
  let a : Fin 2 → ℝ := ![-1, -1]
  let H : Set (Fin 2 → ℝ) := {z | a ⬝ᵥ z + 2 ≤ 0}
  have ha : a ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [a] at this
  have ha_norm : ‖WithLp.toLp 2 a‖ = √2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [a]
  have hz_star_norm : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ = √2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hz_star_mem : (![1, 1] : Fin 2 → ℝ) ∈ H := by
    change a ⬝ᵥ ![1, 1] + 2 ≤ 0
    simp only [a, Fin.sum_univ_two, dotProduct]; norm_num
  have hmin_star : IsMinOn (fun w ↦ ‖WithLp.toLp 2 w‖) H ![1, 1] :=
    isMinOn_halfspace_zero_of_norm_eq (p := 2) (q := 2) ha (by norm_num)
      (by rw [hz_star_norm, ha_norm, div_sqrt])
  have hconv : Convex ℝ H := by
    intro x hx y hy c d hc hd hcd
    change a ⬝ᵥ (c • x + d • y) + 2 ≤ 0
    have hx' : a ⬝ᵥ x + 2 ≤ 0 := hx
    have hy' : a ⬝ᵥ y + 2 ≤ 0 := hy
    calc
      a ⬝ᵥ (c • x + d • y) + 2 = c * (a ⬝ᵥ x) + d * (a ⬝ᵥ y) + (c + d) * 2 := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hcd,
          one_mul]
      _ = c * (a ⬝ᵥ x + 2) + d * (a ⬝ᵥ y + 2) := by ring
      _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx')
        (mul_nonpos_of_nonneg_of_nonpos hd hy')
  refine ⟨hz_star_norm, ![1, 1], ⟨hz_star_mem, hmin_star⟩, ?_⟩
  rintro z ⟨hz_mem, hz_min⟩
  have hsub : (fun w : Fin 2 → ℝ ↦ ‖WithLp.toLp 2 (w - 0)‖) = fun w ↦ ‖WithLp.toLp 2 w‖ :=
    funext fun w ↦ by rw [sub_zero]
  have hz_min' : IsMinOn (fun w ↦ ‖WithLp.toLp 2 (w - 0)‖) H z := by rwa [hsub]
  have hstar_min' : IsMinOn (fun w ↦ ‖WithLp.toLp 2 (w - 0)‖) H ![1, 1] := by rwa [hsub]
  exact eq_of_isMinOn_toLp_sub_of_convex (by norm_num) (by simp) hconv hz_mem hz_star_mem
    hz_min' hstar_min'

/-- Negative endpoint witness at `q = 1` on `Fin 2 → ℝ`: on the closed diagonal halfspace
`{z : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ z + 2 ≤ 0}`, the distinct vectors `![2, 0]` and `![0, 2]` both
attain the minimum `ℓ_1` distance `2` from `0`. -/
theorem fin2_nonunique_l1_projection_halfspace :
    (![2, 0] : Fin 2 → ℝ) ≠ ![0, 2] ∧
    (![2, 0] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ z + 2 ≤ 0} ∧
    (![0, 2] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ z + 2 ≤ 0} ∧
    ‖WithLp.toLp 1 (![2, 0] : Fin 2 → ℝ)‖ = 2 ∧
    ‖WithLp.toLp 1 (![0, 2] : Fin 2 → ℝ)‖ = 2 ∧
    IsMinOn (fun w ↦ ‖WithLp.toLp 1 w‖) {z : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ z + 2 ≤ 0} ![2, 0] ∧
    IsMinOn (fun w ↦ ‖WithLp.toLp 1 w‖) {z : Fin 2 → ℝ | ![-1, -1] ⬝ᵥ z + 2 ≤ 0} ![0, 2] := by
  let a : Fin 2 → ℝ := ![-1, -1]
  have ha : a ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [a] at this
  have ha_top : ‖WithLp.toLp ∞ a‖ = 1 := by rw [NormedSpace.fin2_norm_toLp_top]; norm_num
  have hne : (![2, 0] : Fin 2 → ℝ) ≠ ![0, 2] := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have hm1 : (![2, 0] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + 2 ≤ 0} := by
    change a ⬝ᵥ ![2, 0] + 2 ≤ 0; simp only [a, Fin.sum_univ_two, dotProduct]; norm_num
  have hm2 : (![0, 2] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + 2 ≤ 0} := by
    change a ⬝ᵥ ![0, 2] + 2 ≤ 0; simp only [a, Fin.sum_univ_two, dotProduct]; norm_num
  have hn1 : ‖WithLp.toLp 1 (![2, 0] : Fin 2 → ℝ)‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num
  have hn2 : ‖WithLp.toLp 1 (![0, 2] : Fin 2 → ℝ)‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num
  refine ⟨hne, hm1, hm2, hn1, hn2,
    isMinOn_halfspace_zero_of_norm_eq (p := ∞) (q := 1) ha (by norm_num)
      (by rw [hn1, ha_top, div_one]),
    isMinOn_halfspace_zero_of_norm_eq (p := ∞) (q := 1) ha (by norm_num)
      (by rw [hn2, ha_top, div_one])⟩

/-- Sharpness of `1 < q` in `PiLp.strictConvexSpace_of_one_lt_of_ne_top`:
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is not strictly convex over `ℝ`. -/
theorem not_strictConvexSpace_fin2_one :
    ¬ StrictConvexSpace ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := fun hsc ↦ by
  obtain ⟨hne, hm1, hm2, -, -, hmin1, hmin2⟩ := fin2_nonunique_l1_projection_halfspace
  exact not_strictConvexSpace_of_two_halfspace_mins (p := ∞) (q := 1) hsc hne hm1 hm2 hmin1 hmin2

/-- Negative endpoint witness at `q = ∞` on `Fin 2 → ℝ`: on the closed vertical halfspace
`{z : Fin 2 → ℝ | ![-1, 0] ⬝ᵥ z + 1 ≤ 0}`, the distinct vectors `![1, 1]` and `![1, -1]` both
attain the minimum `ℓ_∞` distance `1` from `0`. -/
theorem fin2_nonunique_linfty_projection_halfspace :
    (![1, 1] : Fin 2 → ℝ) ≠ ![1, -1] ∧
    (![1, 1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ![-1, 0] ⬝ᵥ z + 1 ≤ 0} ∧
    (![1, -1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ![-1, 0] ⬝ᵥ z + 1 ≤ 0} ∧
    ‖WithLp.toLp ∞ (![1, 1] : Fin 2 → ℝ)‖ = 1 ∧
    ‖WithLp.toLp ∞ (![1, -1] : Fin 2 → ℝ)‖ = 1 ∧
    IsMinOn (fun w ↦ ‖WithLp.toLp ∞ w‖) {z : Fin 2 → ℝ | ![-1, 0] ⬝ᵥ z + 1 ≤ 0} ![1, 1] ∧
    IsMinOn (fun w ↦ ‖WithLp.toLp ∞ w‖) {z : Fin 2 → ℝ | ![-1, 0] ⬝ᵥ z + 1 ≤ 0} ![1, -1] := by
  let a : Fin 2 → ℝ := ![-1, 0]
  have ha : a ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [a] at this
  have ha_one : ‖WithLp.toLp 1 a‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; norm_num [a]
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ ![1, -1] := fun h ↦ by
    have := congr_fun h 1; norm_num at this
  have hm1 : (![1, 1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + 1 ≤ 0} := by
    change a ⬝ᵥ ![1, 1] + 1 ≤ 0; simp only [a, Fin.sum_univ_two, dotProduct]; norm_num
  have hm2 : (![1, -1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | a ⬝ᵥ z + 1 ≤ 0} := by
    change a ⬝ᵥ ![1, -1] + 1 ≤ 0; simp only [a, Fin.sum_univ_two, dotProduct]; norm_num
  have hn1 : ‖WithLp.toLp ∞ (![1, 1] : Fin 2 → ℝ)‖ = 1 := by
    rw [NormedSpace.fin2_norm_toLp_top]; norm_num
  have hn2 : ‖WithLp.toLp ∞ (![1, -1] : Fin 2 → ℝ)‖ = 1 := by
    rw [NormedSpace.fin2_norm_toLp_top]; norm_num
  refine ⟨hne, hm1, hm2, hn1, hn2,
    isMinOn_halfspace_zero_of_norm_eq (p := 1) (q := ∞) ha (by norm_num)
      (by rw [hn1, ha_one, div_one]),
    isMinOn_halfspace_zero_of_norm_eq (p := 1) (q := ∞) ha (by norm_num)
      (by rw [hn2, ha_one, div_one])⟩

/-- Sharpness of `q ≠ ∞` in `PiLp.strictConvexSpace_of_one_lt_of_ne_top`:
`PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` is not strictly convex over `ℝ`. -/
theorem not_strictConvexSpace_fin2_top :
    ¬ StrictConvexSpace ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := fun hsc ↦ by
  obtain ⟨hne, hm1, hm2, -, -, hmin1, hmin2⟩ := fin2_nonunique_linfty_projection_halfspace
  exact not_strictConvexSpace_of_two_halfspace_mins (p := 1) (q := ∞) hsc hne hm1 hm2 hmin1 hmin2

end PiLp
