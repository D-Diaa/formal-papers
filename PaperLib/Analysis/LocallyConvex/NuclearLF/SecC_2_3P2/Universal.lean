/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Universal Property, Duality, Hausdorffness, and Completion Compatibility

This module develops the universal property and structural theory of the locally convex projective
tensor product `LocallyConvex.ProjectiveTensor 𝕜 E F` and its separated uniform completion
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F`:

- **Jointly continuous bilinear maps**: `LinearMap.continuousBilinearSubmodule` and the seminorm
  characterization `LinearMap.continuous_uncurry_iff_exists_seminorm_bound`.
- **Universal property, duality, and uniqueness**: `LocallyConvex.ProjectiveTensor.lift`,
  `continuous_lift_iff`, `continuousLinearMapEquivBilinear`, `strongDualEquivBilinear`,
  `topology_unique`, and completed analogues on `LocallyConvex.CompletedProjectiveTensor`.
- **Fundamental `0`-neighborhood basis**:
  `LocallyConvex.ProjectiveTensor.hasBasis_nhds_zero_absConvexHull`.
- **Hausdorffness and separating dual**: `LocallyConvex.ProjectiveTensor.separatingDual`,
  `t2Space`, `isDenseInducing_toCompl`, and `injective_toCompl`.
- **Compatibility with completion of factors**: `LinearMap.extendContinuousBilinear`,
  `LocallyConvex.CompletedProjectiveTensor.completionEquiv`, `completionEquivLeft`, and
  `completionEquivRight`.
- **Scalar unit isomorphisms**: `LocallyConvex.ProjectiveTensor.lidCLE`, `ridCLE`, and
  `LocallyConvex.CompletedProjectiveTensor.lidCLE`, `ridCLE`.

## Source correspondence

- Trèves, *Topological Vector Spaces, Distributions and Kernels*, Ch. 43 (universal property,
  Prop. 43.3, Prop. 43.9) and standard locally convex projective tensor product theory (C.2.3.15).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Jointly continuous bilinear maps -/

namespace LinearMap

section SubmoduleDef

variable {𝕜 E F G : Type*} [CommSemiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]
  [ContinuousAdd G] [ContinuousConstSMul 𝕜 G]

variable (𝕜 E F G) in
/-- The `𝕜`-submodule of jointly continuous bilinear maps `E →ₗ[𝕜] F →ₗ[𝕜] G`. -/
def continuousBilinearSubmodule : Submodule 𝕜 (E →ₗ[𝕜] F →ₗ[𝕜] G) where
  carrier := {B | Continuous fun z : E × F ↦ B z.1 z.2}
  add_mem' {B₁ B₂} h₁ h₂ := by
    change Continuous fun z : E × F ↦ B₁ z.1 z.2 + B₂ z.1 z.2; exact h₁.add h₂
  zero_mem' := by change Continuous fun _ : E × F ↦ (0 : G); exact continuous_const
  smul_mem' c {B} hB := by
    change Continuous fun z : E × F ↦ c • B z.1 z.2; exact hB.const_smul c

@[simp, grind =]
theorem mem_continuousBilinearSubmodule_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] G} :
    B ∈ continuousBilinearSubmodule 𝕜 E F G ↔ Continuous fun z : E × F ↦ B z.1 z.2 := Iff.rfl

end SubmoduleDef

section SeminormBound

private lemma exists_smul_seminorm_lt_one {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup H] [Module 𝕜 H] {a : 𝕜} (ha : 1 < ‖a‖) (s : Seminorm 𝕜 H) {v : H}
    (hsv : s v ≠ 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ s (c • v) < 1 ∧ (‖c‖ : ℝ)⁻¹ ≤ ‖a‖ * s v := by
  have ha0 : 0 < ‖a‖ := zero_lt_one.trans ha
  have hsv_pos : 0 < s v := lt_of_le_of_ne (apply_nonneg s v) (Ne.symm hsv)
  let k : ℤ := Int.floor (Real.log (s v) / Real.log ‖a‖)
  have hloga : 0 < Real.log ‖a‖ := Real.log_pos ha
  have hk_le : (‖a‖ : ℝ) ^ k ≤ s v := by
    calc (‖a‖ : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log ‖a‖) := by
          rw [← Real.rpow_intCast ‖a‖ k, Real.rpow_def_of_pos ha0, mul_comm]
      _ ≤ Real.exp (Real.log (s v)) := Real.exp_le_exp.mpr ((le_div_iff₀ hloga).mp (Int.floor_le _))
      _ = s v := Real.exp_log hsv_pos
  have hk_lt : s v < (‖a‖ : ℝ) ^ (k + 1) := by
    calc s v = Real.exp (Real.log (s v)) := (Real.exp_log hsv_pos).symm
      _ < Real.exp (((k : ℝ) + 1) * Real.log ‖a‖) :=
          Real.exp_lt_exp.mpr ((div_lt_iff₀ hloga).mp (Int.lt_floor_add_one _))
      _ = (‖a‖ : ℝ) ^ (k + 1) := by
          rw [← Real.rpow_intCast ‖a‖ (k + 1), Real.rpow_def_of_pos ha0, mul_comm]; push_cast; rfl
  refine ⟨a ^ (-(k + 1)), zpow_ne_zero _ (norm_ne_zero_iff.mp ha0.ne'), ?_, ?_⟩
  · rw [map_smul_eq_mul, norm_zpow, zpow_neg]
    calc (‖a‖ ^ (k + 1))⁻¹ * s v < (‖a‖ ^ (k + 1))⁻¹ * ‖a‖ ^ (k + 1) :=
          mul_lt_mul_of_pos_left hk_lt (inv_pos.mpr (zpow_pos ha0 _))
      _ = 1 := inv_mul_cancel₀ (zpow_ne_zero _ ha0.ne')
  · rw [norm_zpow, zpow_neg, inv_inv, zpow_add_one₀ ha0.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left hk_le ha0.le

private lemma seminorm_bilinear_le_of_ball_lt_one {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (r : Seminorm 𝕜 G)
    (hball : ∀ x y, p x < 1 → q y < 1 → r (B x y) < 1) :
    ∃ C : ℝ≥0, ∀ x y, r (B x y) ≤ (C : ℝ) * p x * q y := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm 𝕜
  have ha0 : 0 < ‖a‖ := zero_lt_one.trans ha
  refine ⟨‖a‖₊ * ‖a‖₊, fun x y ↦ ?_⟩
  have hsmul_r : ∀ (c₁ c₂ : 𝕜), r (B (c₁ • x) (c₂ • y)) = ‖c₁‖ * ‖c₂‖ * r (B x y) := fun c₁ c₂ ↦ by
    have h1 : B (c₁ • x) (c₂ • y) = c₂ • (c₁ • B x y) := by
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply]
    rw [h1, map_smul_eq_mul, map_smul_eq_mul, ← mul_assoc, mul_comm ‖c₂‖]
  by_cases hpx : p x = 0
  · by_contra! hgt; rw [hpx, mul_zero, zero_mul] at hgt
    obtain ⟨c, hc, hqc⟩ : ∃ c : 𝕜, c ≠ 0 ∧ q (c • y) < 1 := by
      by_cases hqy : q y = 0
      · exact ⟨1, one_ne_zero, by simp [hqy]⟩
      · obtain ⟨c, hc, hqc, _⟩ := exists_smul_seminorm_lt_one ha q hqy; exact ⟨c, hc, hqc⟩
    obtain ⟨d, hd⟩ := NormedField.exists_lt_norm 𝕜 ((‖c‖ * r (B x y))⁻¹)
    have hlt := hball (d • x) (c • y) (by simp [map_smul_eq_mul, hpx]) hqc; rw [hsmul_r] at hlt
    have h1 := (inv_lt_iff_one_lt_mul₀ (mul_pos (norm_pos_iff.mpr hc) hgt)).mp hd
    linarith [mul_assoc ‖d‖ ‖c‖ (r (B x y))]
  · by_cases hqy : q y = 0
    · by_contra! hgt; rw [hqy, mul_zero] at hgt
      obtain ⟨c, hc, hpc, _⟩ := exists_smul_seminorm_lt_one ha p hpx
      obtain ⟨d, hd⟩ := NormedField.exists_lt_norm 𝕜 ((‖c‖ * r (B x y))⁻¹)
      have hlt := hball (c • x) (d • y) hpc (by simp [map_smul_eq_mul, hqy]); rw [hsmul_r] at hlt
      have h1 := (inv_lt_iff_one_lt_mul₀ (mul_pos (norm_pos_iff.mpr hc) hgt)).mp hd
      nlinarith [mul_comm ‖c‖ ‖d‖]
    · obtain ⟨c₁, hc₁, hpc₁, hc₁_le⟩ := exists_smul_seminorm_lt_one ha p hpx
      obtain ⟨c₂, hc₂, hqc₂, hc₂_le⟩ := exists_smul_seminorm_lt_one ha q hqy
      have hlt := hball (c₁ • x) (c₂ • y) hpc₁ hqc₂; rw [hsmul_r] at hlt
      have hpos : 0 < ‖c₁‖ * ‖c₂‖ := mul_pos (norm_pos_iff.mpr hc₁) (norm_pos_iff.mpr hc₂)
      have hr_le : r (B x y) ≤ (‖c₁‖)⁻¹ * (‖c₂‖)⁻¹ := by
        calc r (B x y) = (‖c₁‖ * ‖c₂‖)⁻¹ * ((‖c₁‖ * ‖c₂‖) * r (B x y)) := by
              rw [inv_mul_cancel_left₀ hpos.ne']
          _ ≤ (‖c₁‖ * ‖c₂‖)⁻¹ * 1 := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hpos.le)
          _ = (‖c₁‖)⁻¹ * (‖c₂‖)⁻¹ := by rw [mul_one, mul_inv_rev, mul_comm]
      calc r (B x y) ≤ (‖c₁‖)⁻¹ * (‖c₂‖)⁻¹ := hr_le
        _ ≤ (‖a‖ * p x) * (‖a‖ * q y) :=
            mul_le_mul hc₁_le hc₂_le (inv_nonneg.mpr (norm_nonneg c₂))
              (mul_nonneg ha0.le (apply_nonneg p x))
        _ = ((‖a‖₊ * ‖a‖₊ : ℝ≥0) : ℝ) * p x * q y := by push_cast; ring

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]

/-- A bilinear map between polynormable spaces over a nontrivially normed field is jointly
continuous iff every continuous seminorm on `G` is bounded by a product of continuous seminorms on
`E` and `F`. -/
theorem continuous_uncurry_iff_exists_seminorm_bound (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    Continuous (fun z : E × F ↦ B z.1 z.2) ↔
      ∀ r : Seminorm 𝕜 G, Continuous r →
        ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F),
          Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ p x * q y := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 G
  constructor
  · intro hB r hr
    have h0 : Tendsto (fun z : E × F ↦ B z.1 z.2) (𝓝 (0 : E) ×ˢ 𝓝 (0 : F)) (𝓝 (0 : G)) := by
      rw [← nhds_prod_eq]
      simpa only [map_zero, LinearMap.zero_apply] using hB.tendsto ((0 : E), (0 : F))
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp (h0 (r.ball_mem_nhds hr one_pos))
    obtain ⟨p₀, hp₀, hp₀U⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
    obtain ⟨q₀, hq₀, hq₀V⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp hV
    have hball : ∀ x y, p₀ x < 1 → q₀ y < 1 → r (B x y) < 1 := fun x y hx hy ↦ by
      have hxy : (x, y) ∈ U ×ˢ V := ⟨hp₀U (p₀.mem_ball_zero.mpr hx), hq₀V (q₀.mem_ball_zero.mpr hy)⟩
      exact r.mem_ball_zero.mp (hUV hxy)
    obtain ⟨C, hC⟩ := seminorm_bilinear_le_of_ball_lt_one B p₀ q₀ r hball
    exact ⟨C • p₀, q₀, hp₀.const_smul _, hq₀, fun x y ↦ by
      simpa only [smul_apply, NNReal.smul_def, smul_eq_mul] using hC x y⟩
  · intro hbound
    rw [continuous_iff_continuousAt]; intro ⟨x₀, y₀⟩
    rw [ContinuousAt, (PolynormableSpace.withSeminorms 𝕜 G).tendsto_nhds]; intro ⟨r, hr⟩ ε hε
    obtain ⟨p, q, hp, hq, hle⟩ := hbound r hr
    have hp1 : Continuous fun z : E × F ↦ p (z.1 - x₀) :=
      hp.comp (continuous_fst.sub continuous_const)
    have hq1 : Continuous fun z : E × F ↦ q (z.2 - y₀) :=
      hq.comp (continuous_snd.sub continuous_const)
    have hcont : Continuous fun z : E × F ↦
        p (z.1 - x₀) * q (z.2 - y₀) + p (z.1 - x₀) * q y₀ + p x₀ * q (z.2 - y₀) :=
      ((hp1.mul hq1).add (hp1.mul continuous_const)).add (continuous_const.mul hq1)
    have hval : p (x₀ - x₀) * q (y₀ - y₀) + p (x₀ - x₀) * q y₀ + p x₀ * q (y₀ - y₀) = 0 := by simp
    filter_upwards [(hcont.tendsto (x₀, y₀)).eventually_lt_const (hval ▸ hε)] with z hz
    have hdiff : B z.1 z.2 - B x₀ y₀ =
        B (z.1 - x₀) (z.2 - y₀) + B (z.1 - x₀) y₀ + B x₀ (z.2 - y₀) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    rw [hdiff]
    have h1 := map_add_le_add r (B (z.1 - x₀) (z.2 - y₀) + B (z.1 - x₀) y₀) (B x₀ (z.2 - y₀))
    have h2 := map_add_le_add r (B (z.1 - x₀) (z.2 - y₀)) (B (z.1 - x₀) y₀)
    linarith [hle (z.1 - x₀) (z.2 - y₀), hle (z.1 - x₀) y₀, hle x₀ (z.2 - y₀)]

end SeminormBound

end LinearMap

/-! ### Universal property, duality, and uniqueness of the projective tensor topology -/

namespace LocallyConvex

namespace ProjectiveTensor

section UniversalProperty

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [PolynormableSpace 𝕜 G]

/-- Universal continuous linear lift `ProjectiveTensor 𝕜 E F →L[𝕜] G` of a jointly continuous
bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` between polynormable spaces. -/
noncomputable def lift (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    ProjectiveTensor 𝕜 E F →L[𝕜] G where
  toLinearMap := (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms
      (PolynormableSpace.withSeminorms 𝕜 G) _ fun ⟨r, hr⟩ ↦ ?_
    obtain ⟨p, q, hp, hq, hle⟩ :=
      (LinearMap.continuous_uncurry_iff_exists_seminorm_bound B).mp hB r hr
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change r (TensorProduct.lift B u.toTensorProduct) ≤ (p.projectiveTensor q) u.toTensorProduct
    simpa only [one_mul] using Seminorm.apply_lift_le_mul_projectiveTensor p q r B (C := 1)
      (fun x y ↦ by simpa only [one_mul] using hle x y) u.toTensorProduct

@[simp↓, grind =]
theorem lift_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F ↦ B z.1 z.2)
    (x : E) (y : F) : lift B hB (tmul 𝕜 E F x y) = B x y := TensorProduct.lift.tmul x y

/-- A linear map out of `ProjectiveTensor 𝕜 E F` into a polynormable space `G` is continuous iff
the corresponding bilinear map on `E × F` is jointly continuous. -/
theorem continuous_lift_iff (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    Continuous ((TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap) ↔
      Continuous fun z : E × F ↦ B z.1 z.2 := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  refine ⟨fun hf ↦ ?_, fun hB ↦ (lift B hB).continuous⟩
  have heq : (fun z : E × F ↦ B z.1 z.2) =
      ((TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap) ∘
        fun z : E × F ↦ tmul 𝕜 E F z.1 z.2 := by ext ⟨x, y⟩; simp [tmul_apply]
  rw [heq]; exact hf.comp continuous_tmul

variable (𝕜 E F G) in
/-- Universal linear equivalence identifying `ProjectiveTensor 𝕜 E F →L[𝕜] G` with jointly
continuous bilinear maps `E × F → G`. -/
noncomputable def continuousLinearMapEquivBilinear [ContinuousAdd G] :
    (ProjectiveTensor 𝕜 E F →L[𝕜] G) ≃ₗ[𝕜] LinearMap.continuousBilinearSubmodule 𝕜 E F G where
  toFun f := ⟨(tmul 𝕜 E F).compr₂ f.toLinearMap, by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
    exact f.continuous.comp continuous_tmul⟩
  invFun B := lift B.1 B.2
  left_inv f := continuousLinearMap_ext fun x y ↦ lift_tmul _ _ x y
  right_inv B := Subtype.ext (LinearMap.ext₂ fun x y ↦ lift_tmul B.1 B.2 x y)
  map_add' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ rfl)

@[simp, grind =]
theorem continuousLinearMapEquivBilinear_apply [ContinuousAdd G]
    (f : ProjectiveTensor 𝕜 E F →L[𝕜] G) (x : E) (y : F) :
    (continuousLinearMapEquivBilinear 𝕜 E F G f).1 x y = f (tmul 𝕜 E F x y) := rfl

@[simp↓, grind =]
theorem continuousLinearMapEquivBilinear_symm_apply [ContinuousAdd G]
    (B : LinearMap.continuousBilinearSubmodule 𝕜 E F G) (x : E) (y : F) :
    (continuousLinearMapEquivBilinear 𝕜 E F G).symm B (tmul 𝕜 E F x y) = B.1 x y :=
  lift_tmul B.1 B.2 x y

variable (𝕜 E F) in
/-- Identification of `StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)` with jointly continuous bilinear
forms `E × F → 𝕜`. -/
noncomputable def strongDualEquivBilinear :
    StrongDual 𝕜 (ProjectiveTensor 𝕜 E F) ≃ₗ[𝕜] LinearMap.continuousBilinearSubmodule 𝕜 E F 𝕜 :=
  continuousLinearMapEquivBilinear 𝕜 E F 𝕜

@[simp, grind =]
theorem strongDualEquivBilinear_apply (φ : StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    (strongDualEquivBilinear 𝕜 E F φ).1 x y = φ (tmul 𝕜 E F x y) := rfl

@[simp↓, grind =]
theorem strongDualEquivBilinear_symm_apply (B : LinearMap.continuousBilinearSubmodule 𝕜 E F 𝕜)
    (x : E) (y : F) :
    (strongDualEquivBilinear 𝕜 E F).symm B (tmul 𝕜 E F x y) = B.1 x y := lift_tmul B.1 B.2 x y

end UniversalProperty

/-- **Uniqueness of the projective tensor topology**: if `t` is a polynormable topology on
`E ⊗[𝕜] F` satisfying the universal property for every polynormable `G` in `Type (max u v)`, then
`t` coincides with the topology induced by `ProjectiveTensor 𝕜 E F`. -/
theorem topology_unique.{u, v} {𝕜 : Type*} {E : Type u} {F : Type v} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    (t : TopologicalSpace (E ⊗[𝕜] F)) [@PolynormableSpace 𝕜 (E ⊗[𝕜] F) _ _ _ t]
    (huniv : ∀ (G : Type (max u v)) [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
      [PolynormableSpace 𝕜 G] (f : E ⊗[𝕜] F →ₗ[𝕜] G),
      @Continuous _ _ t _ f ↔ Continuous fun z : E × F ↦ f (z.1 ⊗ₜ[𝕜] z.2)) :
    t = TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have h1 : @Continuous (E ⊗[𝕜] F) (ProjectiveTensor 𝕜 E F) t inferInstance
      (equiv 𝕜 E F).symm.toLinearMap := by
    rw [huniv (ProjectiveTensor 𝕜 E F) (equiv 𝕜 E F).symm.toLinearMap]; exact continuous_tmul
  have hle₁ : t ≤ TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance :=
    continuous_iff_le_induced.mp h1
  have hB : @Continuous (E × F) (E ⊗[𝕜] F) inferInstance t
      fun z : E × F ↦ (z.1 ⊗ₜ[𝕜] z.2 : E ⊗[𝕜] F) :=
    (@huniv (E ⊗[𝕜] F) _ _ t _ (LinearMap.id : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)).mp
      (@continuous_id (E ⊗[𝕜] F) t)
  have h2 : @Continuous (ProjectiveTensor 𝕜 E F) (E ⊗[𝕜] F) inferInstance t
      (equiv 𝕜 E F).toLinearMap := by
    let _ : TopologicalSpace (E ⊗[𝕜] F) := t
    let B : E →ₗ[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F := TensorProduct.mk 𝕜 E F
    have hl : (TensorProduct.lift B).comp (equiv 𝕜 E F).toLinearMap =
        (equiv 𝕜 E F).toLinearMap := by ext x y; simp [B]
    rw [← hl]; exact (continuous_lift_iff B).mpr hB
  have hle₂ : TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance ≤ t :=
    (@continuous_id_iff_le (E ⊗[𝕜] F)
      (TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance) t).mp <|
      @Continuous.comp (E ⊗[𝕜] F) (ProjectiveTensor 𝕜 E F) (E ⊗[𝕜] F)
        (TopologicalSpace.induced (equiv 𝕜 E F).symm inferInstance) inferInstance t
        _ _ h2 (@continuous_induced_dom _ _ (equiv 𝕜 E F).symm inferInstance)
  exact le_antisymm hle₁ hle₂

end ProjectiveTensor

namespace CompletedProjectiveTensor

section UniversalProperty

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
  [PolynormableSpace 𝕜 G] [T2Space G] [CompleteSpace G]

/-- Universal continuous linear lift `CompletedProjectiveTensor 𝕜 E F →L[𝕜] G` of a jointly
continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G` into a complete Hausdorff polynormable space `G`.
-/
noncomputable def lift (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] G := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  exact (ProjectiveTensor.lift B hB).fromCompletion

@[simp↓, grind =]
theorem lift_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F ↦ B z.1 z.2)
    (x : E) (y : F) : lift B hB (tmul 𝕜 E F x y) = B x y := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  change (ProjectiveTensor.lift B hB).fromCompletion
    ((ProjectiveTensor.tmul 𝕜 E F x y : ProjectiveTensor 𝕜 E F) :
      CompletedProjectiveTensor 𝕜 E F) = B x y
  rw [ContinuousLinearMap.fromCompletion_apply_coe, ProjectiveTensor.lift_tmul]

variable (𝕜 E F G) in
/-- Universal linear equivalence identifying `CompletedProjectiveTensor 𝕜 E F →L[𝕜] G` with
jointly continuous bilinear maps `E × F → G` for complete Hausdorff polynormable `G`. -/
noncomputable def continuousLinearMapEquivBilinear :
    (CompletedProjectiveTensor 𝕜 E F →L[𝕜] G) ≃ₗ[𝕜]
      LinearMap.continuousBilinearSubmodule 𝕜 E F G where
  toFun f := ⟨(tmul 𝕜 E F).compr₂ f.toLinearMap, by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
    exact f.continuous.comp continuous_tmul⟩
  invFun B := lift B.1 B.2
  left_inv f := continuousLinearMap_ext fun x y ↦ lift_tmul _ _ x y
  right_inv B := Subtype.ext (LinearMap.ext₂ fun x y ↦ lift_tmul B.1 B.2 x y)
  map_add' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext₂ fun _ _ ↦ rfl)

@[simp, grind =]
theorem continuousLinearMapEquivBilinear_apply (f : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G)
    (x : E) (y : F) : (continuousLinearMapEquivBilinear 𝕜 E F G f).1 x y = f (tmul 𝕜 E F x y) := rfl

@[simp↓, grind =]
theorem continuousLinearMapEquivBilinear_symm_apply
    (B : LinearMap.continuousBilinearSubmodule 𝕜 E F G) (x : E) (y : F) :
    (continuousLinearMapEquivBilinear 𝕜 E F G).symm B (tmul 𝕜 E F x y) = B.1 x y :=
  lift_tmul B.1 B.2 x y

variable (𝕜 E F) in
/-- Identification of `StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)` with jointly continuous
bilinear forms `E × F → 𝕜` (for complete `𝕜`). -/
noncomputable def strongDualEquivBilinear [CompleteSpace 𝕜] :
    StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F) ≃ₗ[𝕜]
      LinearMap.continuousBilinearSubmodule 𝕜 E F 𝕜 :=
  continuousLinearMapEquivBilinear 𝕜 E F 𝕜

@[simp, grind =]
theorem strongDualEquivBilinear_apply [CompleteSpace 𝕜]
    (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    (strongDualEquivBilinear 𝕜 E F φ).1 x y = φ (tmul 𝕜 E F x y) := rfl

@[simp↓, grind =]
theorem strongDualEquivBilinear_symm_apply [CompleteSpace 𝕜]
    (B : LinearMap.continuousBilinearSubmodule 𝕜 E F 𝕜) (x : E) (y : F) :
    (strongDualEquivBilinear 𝕜 E F).symm B (tmul 𝕜 E F x y) = B.1 x y := lift_tmul B.1 B.2 x y

end UniversalProperty

end CompletedProjectiveTensor

/-! ### Fundamental system of `0`-neighborhoods via absolutely convex hulls -/

namespace ProjectiveTensor

section AbsConvexBasis

private lemma absConvexHull_image_equiv_symm {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] (s : Set (E ⊗[𝕜] F)) :
    (equiv 𝕜 E F).symm '' absConvexHull 𝕜 s = absConvexHull 𝕜 ((equiv 𝕜 E F).symm '' s) := by
  let e := (equiv 𝕜 E F).symm
  refine subset_antisymm ?_ ?_
  · rw [Set.image_subset_iff]
    refine absConvexHull_min (fun z hz ↦ subset_absConvexHull ⟨z, hz, rfl⟩)
      ⟨balanced_iff_smul_mem.mpr fun c hc z hz ↦ by
        change e (c • z) ∈ absConvexHull 𝕜 (e '' s); rw [map_smul]
        exact (balanced_absConvexHull (𝕜 := 𝕜)).smul_mem hc hz,
        (convex_absConvexHull (𝕜 := 𝕜)).linear_preimage e.toLinearMap⟩
  · refine absConvexHull_min (Set.image_mono subset_absConvexHull)
      ⟨balanced_iff_smul_mem.mpr fun c hc u hu ↦ by
        rcases hu with ⟨z, hz, rfl⟩
        exact ⟨c • z, (balanced_absConvexHull (𝕜 := 𝕜)).smul_mem hc hz, map_smul e c z⟩,
        (convex_absConvexHull (𝕜 := 𝕜)).linear_image e.toLinearMap⟩

private lemma seminorm_ball_eq_absConvexHull {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (seminorm p q).ball 0 (r₁ * r₂) =
      absConvexHull 𝕜 (Set.image2 (fun x y ↦ tmul 𝕜 E F x y) (p.ball 0 r₁) (q.ball 0 r₂)) := by
  have h1 : (seminorm p q).ball 0 (r₁ * r₂) =
      (equiv 𝕜 E F).symm '' ((p.projectiveTensor q).ball 0 (r₁ * r₂)) := by
    ext u; simp only [Seminorm.mem_ball_zero, seminorm_apply, Set.mem_image, equiv_symm_apply]
    exact ⟨fun hu ↦ ⟨u.toTensorProduct, hu, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩
  have h2 : (equiv 𝕜 E F).symm '' Set.image2 (· ⊗ₜ[𝕜] ·) (p.ball 0 r₁) (q.ball 0 r₂) =
      Set.image2 (fun x y ↦ tmul 𝕜 E F x y) (p.ball 0 r₁) (q.ball 0 r₂) := by
    ext u; simp only [Set.mem_image, Set.mem_image2, equiv_symm_apply, tmul_apply]
    exact ⟨by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩,
      by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x ⊗ₜ[𝕜] y, ⟨x, hx, y, hy, rfl⟩, rfl⟩⟩
  rw [h1, Seminorm.projectiveTensor_ball_eq_absConvexHull p q hr₁ hr₂,
    absConvexHull_image_equiv_symm, h2]

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]

/-- **Fundamental `0`-neighborhood basis of the projective tensor topology** (C.2.3.15): if `U` and
`V` are neighborhood bases of `0` in polynormable spaces `E` and `F` over `[RCLike 𝕜]`, then the
absolutely convex hulls of `tmul '' (U i × V j)` form a `0`-neighborhood basis in
`ProjectiveTensor 𝕜 E F`. -/
theorem hasBasis_nhds_zero_absConvexHull {pE : ι → Prop} {U : ι → Set E}
    {pF : κ → Prop} {V : κ → Set F}
    (hE : (𝓝 (0 : E)).HasBasis pE U) (hF : (𝓝 (0 : F)).HasBasis pF V) :
    (𝓝 (0 : ProjectiveTensor 𝕜 E F)).HasBasis (fun ij : ι × κ ↦ pE ij.1 ∧ pF ij.2)
      (fun ij ↦ absConvexHull 𝕜
        (Set.image2 (fun x y ↦ tmul 𝕜 E F x y) (U ij.1) (V ij.2))) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  refine (PolynormableSpace.hasBasis_zero_ball 𝕜 (ProjectiveTensor 𝕜 E F)).to_hasBasis ?_ ?_
  · intro s hs
    obtain ⟨t, C, hC_ne, hs_le⟩ := Seminorm.bound_of_continuous withSeminorms s hs
    let p : Seminorm 𝕜 E := t.sup fun pq ↦ pq.1.1
    let q : Seminorm 𝕜 F := t.sup fun pq ↦ pq.2.1
    have hp : Continuous p := Seminorm.continuous_finsetSup fun pq _ ↦ pq.1.2
    have hq : Continuous q := Seminorm.continuous_finsetSup fun pq _ ↦ pq.2.2
    have ht_le : t.sup (seminormFamily 𝕜 E F) ≤ seminorm p q :=
      Finset.sup_le fun pq hpq u ↦ Seminorm.projectiveTensor_mono
        (Finset.le_sup (f := fun a : {p : Seminorm 𝕜 E // Continuous p} ×
          {q : Seminorm 𝕜 F // Continuous q} ↦ a.1.1) hpq)
        (Finset.le_sup (f := fun a : {p : Seminorm 𝕜 E // Continuous p} ×
          {q : Seminorm 𝕜 F // Continuous q} ↦ a.2.1) hpq) u.toTensorProduct
    have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne)
    obtain ⟨i, hi, hi_sub⟩ := hE.mem_iff.mp (p.ball_mem_nhds hp (inv_pos.mpr hC_pos))
    obtain ⟨j, hj, hj_sub⟩ := hF.mem_iff.mp (q.ball_mem_nhds hq one_pos)
    refine ⟨(i, j), ⟨hi, hj⟩, ?_⟩
    have hsub1 : absConvexHull 𝕜 (Set.image2 (fun x y ↦ tmul 𝕜 E F x y) (U i) (V j)) ⊆
        (seminorm p q).ball 0 ((C : ℝ)⁻¹ * 1) := by
      rw [seminorm_ball_eq_absConvexHull p q (inv_pos.mpr hC_pos) one_pos]
      exact absConvexHull_mono (Set.image2_subset hi_sub hj_sub)
    refine hsub1.trans fun u hu ↦ ?_
    rw [Seminorm.mem_ball_zero, mul_one] at hu; rw [Seminorm.mem_ball_zero]
    calc s u ≤ (C : ℝ) * (t.sup (seminormFamily 𝕜 E F)) u := hs_le u
      _ ≤ (C : ℝ) * seminorm p q u := mul_le_mul_of_nonneg_left (ht_le u) hC_pos.le
      _ < (C : ℝ) * (C : ℝ)⁻¹ := mul_lt_mul_of_pos_left hu hC_pos
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  · rintro ⟨i, j⟩ ⟨hi, hj⟩
    obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp (hE.mem_of_mem hi)
    obtain ⟨q, hq, hqV⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp (hF.mem_of_mem hj)
    refine ⟨seminorm p q, continuous_seminorm hp hq, ?_⟩
    have h1 : (seminorm p q).ball 0 (1 * 1) = (seminorm p q).ball 0 1 := by rw [one_mul]
    rw [← h1, seminorm_ball_eq_absConvexHull p q one_pos one_pos]
    exact absConvexHull_mono (Set.image2_subset hpU hqV)

end AbsConvexBasis

/-! ### Hausdorffness and separating dual -/

section Hausdorff

private lemma separatingDual_of_polynormable {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T1Space X] :
    SeparatingDual 𝕜 X where
  exists_ne_zero' x hx := by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 X
    let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
    have : IsScalarTower ℝ 𝕜 X := ⟨fun r c v ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace ℝ X := (PolynormableSpace.withSeminorms 𝕜 X).toLocallyConvexSpace
    obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
    exact ⟨f, fun h0 ↦ by simp [h0] at hf⟩

/-- The projective tensor product of spaces with separating continuous duals over a nontrivially
normed field has separating continuous dual. -/
theorem separatingDual_of_separatingDual {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [SeparatingDual 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    [SeparatingDual 𝕜 F] :
    SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) where
  exists_ne_zero' u hu := by
    classical
    have hne : u.toTensorProduct ≠ 0 := fun h0 ↦ hu (ext h0)
    obtain ⟨M', N', hM', hN', hmem⟩ := TensorProduct.exists_finite_submodule_of_setFinite
      {u.toTensorProduct} (Set.finite_singleton _)
    obtain ⟨w, hw⟩ := hmem (Set.mem_singleton _)
    have hw_ne : w ≠ 0 := fun h0 ↦ hne (by rw [← hw, h0, map_zero])
    let bM := Module.finBasis 𝕜 M'; let bN := Module.finBasis 𝕜 N'; let bMN := bM.tensorProduct bN
    obtain ⟨⟨i₀, j₀⟩, hij⟩ : ∃ ij, bMN.repr w ij ≠ 0 := by
      by_contra! hzero; exact hw_ne (bMN.repr.injective (by ext ij; simp [hzero ij]))
    obtain ⟨f, hf⟩ :=
      (SeparatingDual.dualMap_surjective_iff (R := 𝕜) (V := E) (W := M') (f := M'.subtype)).mpr
        Subtype.val_injective (bM.coord i₀)
    obtain ⟨g, hg⟩ :=
      (SeparatingDual.dualMap_surjective_iff (R := 𝕜) (V := F) (W := N') (f := N'.subtype)).mpr
        Subtype.val_injective (bN.coord j₀)
    let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
      LinearMap.mk₂ 𝕜 (fun x y ↦ f x * g y)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
    have hB : Continuous fun z : E × F ↦ B z.1 z.2 :=
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
    refine ⟨lift B hB, ?_⟩
    have heval : ∀ v : M' ⊗[𝕜] N',
        lift B hB ⟨TensorProduct.mapIncl M' N' v⟩ = bMN.repr v (i₀, j₀) := fun v ↦ by
      induction v with
      | tmul x y =>
        have hfx : f x = bM.coord i₀ x := DFunLike.congr_fun hf x
        have hgy : g y = bN.coord j₀ y := DFunLike.congr_fun hg y
        change TensorProduct.lift B ((x : E) ⊗ₜ[𝕜] (y : F)) = _
        rw [TensorProduct.lift.tmul]; change f x * g y = _; rw [hfx, hgy]
        simp [bMN, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
      | add v₁ v₂ h₁ h₂ => simp only [map_add, mk_add, h₁, h₂, Finsupp.add_apply]
    rw [ext hw.symm, heval w]; exact hij

/-- Over `[RCLike 𝕜]`, the projective tensor product of Hausdorff polynormable spaces has
separating continuous dual. -/
theorem separatingDual {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F] :
    SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_polynormable
  have : SeparatingDual 𝕜 F := separatingDual_of_polynormable
  exact separatingDual_of_separatingDual

/-- **Hausdorffness of projective tensor products** (`[Tre, Prop. 43.3]`): over `[RCLike 𝕜]`, the
projective tensor product of two Hausdorff polynormable spaces is Hausdorff. -/
theorem t2Space {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (ProjectiveTensor 𝕜 E F) := by
  have : SeparatingDual 𝕜 (ProjectiveTensor 𝕜 E F) := separatingDual
  exact SeparatingDual.t2Space (R := 𝕜)

/-- The canonical completion map `ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F` is
dense and topology-inducing. -/
theorem isDenseInducing_toCompl {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    IsDenseInducing
      (UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)) :=
  UniformSpace.Completion.isDenseInducing_coe

/-- For Hausdorff polynormable spaces over `[RCLike 𝕜]`, the canonical completion map
`ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F` is injective. -/
theorem injective_toCompl {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F] :
    Function.Injective
      (UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)) := by
  have : T2Space (ProjectiveTensor 𝕜 E F) := t2Space
  exact UniformSpace.Completion.coe_injective (ProjectiveTensor 𝕜 E F)

end Hausdorff

end ProjectiveTensor

end LocallyConvex

/-! ### Compatibility with completion of the factors (`[Tre, Prop. 43.9]`) -/

namespace LinearMap

section ExtendLeft

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
  [UniformContinuousConstSMul 𝕜 G] [T2Space G] [CompleteSpace G]

/-- Unique jointly continuous bilinear extension of `B : E →ₗ[𝕜] F →ₗ[𝕜] G` in the first variable
to `UniformSpace.Completion E →ₗ[𝕜] F →ₗ[𝕜] G`. -/
noncomputable def extendContinuousBilinearLeft (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    UniformSpace.Completion E →ₗ[𝕜] F →ₗ[𝕜] G :=
  let φ : F → UniformSpace.Completion E →L[𝕜] G := fun y ↦
    (ContinuousLinearMap.mk (B.flip y)
      (hB.comp (continuous_id.prodMk continuous_const))).fromCompletion
  LinearMap.mk₂ 𝕜 (fun x y ↦ φ y x)
    (fun x₁ x₂ y ↦ (φ y).map_add x₁ x₂) (fun c x y ↦ (φ y).map_smul c x)
    (fun x y₁ y₂ ↦ by
      induction x using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (φ (y₁ + y₂)).continuous ((φ y₁).continuous.add (φ y₂).continuous)
      | ih a =>
        simp only [φ, ContinuousLinearMap.fromCompletion_apply_coe]; exact map_add (B a) _ _)
    (fun c x y ↦ by
      induction x using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (φ (c • y)).continuous ((φ y).continuous.const_smul c)
      | ih a =>
        simp only [φ, ContinuousLinearMap.fromCompletion_apply_coe]; exact map_smul (B a) c y)

@[simp, grind =]
theorem extendContinuousBilinearLeft_coe (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) (x : E) (y : F) :
    extendContinuousBilinearLeft B hB (x : UniformSpace.Completion E) y = B x y :=
  ContinuousLinearMap.fromCompletion_apply_coe _ x

/-- Joint continuity of `LinearMap.extendContinuousBilinearLeft`. -/
@[fun_prop]
theorem continuous_extendContinuousBilinearLeft [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    [PolynormableSpace 𝕜 G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    Continuous (fun z : UniformSpace.Completion E × F ↦
      extendContinuousBilinearLeft B hB z.1 z.2) := by
  have : PolynormableSpace 𝕜 (UniformSpace.Completion E) :=
    (PolynormableSpace.withSeminorms 𝕜 E).polynormableSpace_completion
  rw [continuous_uncurry_iff_exists_seminorm_bound]; intro r hr
  obtain ⟨p, q, hp, hq, hle⟩ := (continuous_uncurry_iff_exists_seminorm_bound B).mp hB r hr
  refine ⟨p.completion hp, q, p.continuous_completion hp, hq, fun x y ↦ ?_⟩
  let φy : UniformSpace.Completion E →L[𝕜] G :=
    (ContinuousLinearMap.mk (B.flip y)
      (hB.comp (continuous_id.prodMk continuous_const))).fromCompletion
  change r (φy x) ≤ p.completion hp x * q y
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (hr.comp φy.continuous) ((p.continuous_completion hp).mul continuous_const)
  | ih a =>
    have hφ : φy (a : UniformSpace.Completion E) = B a y :=
      ContinuousLinearMap.fromCompletion_apply_coe _ a
    rw [hφ, Seminorm.completion_coe]; exact hle a y

end ExtendLeft

section ExtendRight

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [UniformContinuousConstSMul 𝕜 F] [AddCommGroup G] [Module 𝕜 G] [UniformSpace G]
  [IsUniformAddGroup G] [UniformContinuousConstSMul 𝕜 G] [T2Space G] [CompleteSpace G]

/-- Unique jointly continuous bilinear extension of `B : E →ₗ[𝕜] F →ₗ[𝕜] G` in the second variable
to `E →ₗ[𝕜] UniformSpace.Completion F →ₗ[𝕜] G`. -/
noncomputable def extendContinuousBilinearRight (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    E →ₗ[𝕜] UniformSpace.Completion F →ₗ[𝕜] G :=
  (extendContinuousBilinearLeft B.flip (hB.comp continuous_swap)).flip

@[simp, grind =]
theorem extendContinuousBilinearRight_coe (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) (x : E) (y : F) :
    extendContinuousBilinearRight B hB x (y : UniformSpace.Completion F) = B x y :=
  extendContinuousBilinearLeft_coe B.flip (hB.comp continuous_swap) y x

/-- Joint continuity of `LinearMap.extendContinuousBilinearRight`. -/
@[fun_prop]
theorem continuous_extendContinuousBilinearRight [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    [PolynormableSpace 𝕜 G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    Continuous (fun z : E × UniformSpace.Completion F ↦
      extendContinuousBilinearRight B hB z.1 z.2) := by
  have heq : (fun z : E × UniformSpace.Completion F ↦ extendContinuousBilinearRight B hB z.1 z.2) =
      (fun z : UniformSpace.Completion F × E ↦
        extendContinuousBilinearLeft B.flip (hB.comp continuous_swap) z.1 z.2) ∘ Prod.swap := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk, extendContinuousBilinearRight, flip_apply]
  rw [heq]
  exact (continuous_extendContinuousBilinearLeft B.flip
    (hB.comp continuous_swap)).comp continuous_swap

end ExtendRight

section ExtendBoth

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
  [PolynormableSpace 𝕜 G] [T2Space G] [CompleteSpace G]

/-- Unique jointly continuous bilinear extension of `B : E →ₗ[𝕜] F →ₗ[𝕜] G` (into complete
Hausdorff polynormable `G`) to `UniformSpace.Completion E →ₗ[𝕜] UniformSpace.Completion F →ₗ[𝕜] G`.
-/
noncomputable def extendContinuousBilinear (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    UniformSpace.Completion E →ₗ[𝕜] UniformSpace.Completion F →ₗ[𝕜] G :=
  let _ := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  extendContinuousBilinearRight (extendContinuousBilinearLeft B hB)
    (continuous_extendContinuousBilinearLeft B hB)

/-- Joint continuity of `LinearMap.extendContinuousBilinear`. -/
@[fun_prop]
theorem continuous_extendContinuousBilinear (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) :
    Continuous (fun z : UniformSpace.Completion E × UniformSpace.Completion F ↦
      extendContinuousBilinear B hB z.1 z.2) := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  have : PolynormableSpace 𝕜 (UniformSpace.Completion E) :=
    (PolynormableSpace.withSeminorms 𝕜 E).polynormableSpace_completion
  exact continuous_extendContinuousBilinearRight (extendContinuousBilinearLeft B hB)
    (continuous_extendContinuousBilinearLeft B hB)

@[simp, grind =]
theorem extendContinuousBilinear_coe (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2) (x : E) (y : F) :
    extendContinuousBilinear B hB (x : UniformSpace.Completion E) (y : UniformSpace.Completion F) =
      B x y := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  rw [extendContinuousBilinear, extendContinuousBilinearRight_coe, extendContinuousBilinearLeft_coe]

/-- Uniqueness of jointly continuous bilinear extensions to `Completion E × Completion F`. -/
theorem extendContinuousBilinear_unique (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous fun z : E × F ↦ B z.1 z.2)
    (B' : UniformSpace.Completion E →ₗ[𝕜] UniformSpace.Completion F →ₗ[𝕜] G)
    (hB'_cont : Continuous fun z : UniformSpace.Completion E × UniformSpace.Completion F ↦
      B' z.1 z.2)
    (hB'_coe : ∀ (x : E) (y : F),
      B' (x : UniformSpace.Completion E) (y : UniformSpace.Completion F) = B x y) :
    B' = extendContinuousBilinear B hB := by
  ext x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq hB'_cont (continuous_extendContinuousBilinear B hB)
  | ih a b => rw [hB'_coe, extendContinuousBilinear_coe]

end ExtendBoth

end LinearMap

namespace LocallyConvex.CompletedProjectiveTensor

section LeftCompletion

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]

variable (𝕜 E F) in
/-- One-sided left completion isomorphism `Ê ⊗̂_π F ≃L[𝕜] E ⊗̂_π F`. -/
noncomputable def completionEquivLeft :
    CompletedProjectiveTensor 𝕜 (UniformSpace.Completion E) F ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 E F := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have : PolynormableSpace 𝕜 (UniformSpace.Completion E) :=
    (PolynormableSpace.withSeminorms 𝕜 E).polynormableSpace_completion
  let toCLM := lift (LinearMap.extendContinuousBilinearLeft (tmul 𝕜 E F) continuous_tmul)
    (LinearMap.continuous_extendContinuousBilinearLeft (tmul 𝕜 E F) continuous_tmul)
  let invCLM := map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
    (ContinuousLinearMap.id 𝕜 F)
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    have hty : Continuous fun z : UniformSpace.Completion E ↦
        tmul 𝕜 (UniformSpace.Completion E) F z y :=
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left y)
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq ((invCLM.comp toCLM).continuous.comp hty) hty
    | ih a =>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toCLM, invCLM,
        lift_tmul, LinearMap.extendContinuousBilinearLeft_coe, map_tmul,
        UniformSpace.Completion.coe_toComplL]
  have hright : toCLM.comp invCLM = ContinuousLinearMap.id 𝕜 _ :=
    continuousLinearMap_ext fun a b ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toCLM, invCLM,
        map_tmul, UniformSpace.Completion.coe_toComplL, lift_tmul,
        LinearMap.extendContinuousBilinearLeft_coe]
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun u ↦ DFunLike.congr_fun hleft u) (fun u ↦ DFunLike.congr_fun hright u)

@[simp↓, grind =]
theorem completionEquivLeft_tmul (x : E) (y : F) :
    completionEquivLeft 𝕜 E F
        (tmul 𝕜 (UniformSpace.Completion E) F (x : UniformSpace.Completion E) y) =
      tmul 𝕜 E F x y := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have : PolynormableSpace 𝕜 (UniformSpace.Completion E) :=
    (PolynormableSpace.withSeminorms 𝕜 E).polynormableSpace_completion
  change lift (LinearMap.extendContinuousBilinearLeft (tmul 𝕜 E F) continuous_tmul) _
    (tmul 𝕜 (UniformSpace.Completion E) F x y) = tmul 𝕜 E F x y
  rw [lift_tmul, LinearMap.extendContinuousBilinearLeft_coe]

@[simp↓, grind =]
theorem completionEquivLeft_symm_tmul (x : E) (y : F) :
    (completionEquivLeft 𝕜 E F).symm (tmul 𝕜 E F x y) =
      tmul 𝕜 (UniformSpace.Completion E) F (x : UniformSpace.Completion E) y := by
  change map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
    (ContinuousLinearMap.id 𝕜 F) (tmul 𝕜 E F x y) = _
  rw [map_tmul]; rfl

end LeftCompletion

section RightCompletion

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F]

variable (𝕜 E F) in
/-- One-sided right completion isomorphism `E ⊗̂_π F̂ ≃L[𝕜] E ⊗̂_π F`. -/
noncomputable def completionEquivRight :
    CompletedProjectiveTensor 𝕜 E (UniformSpace.Completion F) ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 E F := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : PolynormableSpace 𝕜 (UniformSpace.Completion F) :=
    (PolynormableSpace.withSeminorms 𝕜 F).polynormableSpace_completion
  let toCLM := lift (LinearMap.extendContinuousBilinearRight (tmul 𝕜 E F) continuous_tmul)
    (LinearMap.continuous_extendContinuousBilinearRight (tmul 𝕜 E F) continuous_tmul)
  let invCLM := map (ContinuousLinearMap.id 𝕜 E)
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := F))
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    have htx : Continuous fun z : UniformSpace.Completion F ↦
        tmul 𝕜 E (UniformSpace.Completion F) x z :=
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_right x)
    induction y using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq ((invCLM.comp toCLM).continuous.comp htx) htx
    | ih b =>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toCLM, invCLM,
        lift_tmul, LinearMap.extendContinuousBilinearRight_coe, map_tmul,
        UniformSpace.Completion.coe_toComplL]
  have hright : toCLM.comp invCLM = ContinuousLinearMap.id 𝕜 _ :=
    continuousLinearMap_ext fun a b ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, toCLM, invCLM,
        map_tmul, UniformSpace.Completion.coe_toComplL, lift_tmul,
        LinearMap.extendContinuousBilinearRight_coe]
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun u ↦ DFunLike.congr_fun hleft u) (fun u ↦ DFunLike.congr_fun hright u)

@[simp↓, grind =]
theorem completionEquivRight_tmul (x : E) (y : F) :
    completionEquivRight 𝕜 E F
        (tmul 𝕜 E (UniformSpace.Completion F) x (y : UniformSpace.Completion F)) =
      tmul 𝕜 E F x y := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have : PolynormableSpace 𝕜 (UniformSpace.Completion F) :=
    (PolynormableSpace.withSeminorms 𝕜 F).polynormableSpace_completion
  change lift (LinearMap.extendContinuousBilinearRight (tmul 𝕜 E F) continuous_tmul) _
    (tmul 𝕜 E (UniformSpace.Completion F) x y) = tmul 𝕜 E F x y
  rw [lift_tmul, LinearMap.extendContinuousBilinearRight_coe]

@[simp↓, grind =]
theorem completionEquivRight_symm_tmul (x : E) (y : F) :
    (completionEquivRight 𝕜 E F).symm (tmul 𝕜 E F x y) =
      tmul 𝕜 E (UniformSpace.Completion F) x (y : UniformSpace.Completion F) := by
  change map (ContinuousLinearMap.id 𝕜 E)
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := F)) (tmul 𝕜 E F x y) = _
  rw [map_tmul]; rfl

end RightCompletion

section BothCompletion

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [UniformContinuousConstSMul 𝕜 F] [PolynormableSpace 𝕜 F]

variable (𝕜 E F) in
/-- **Compatibility of completed projective tensor products with completions of both factors**
(`[Tre, Prop. 43.9]`): `Ê ⊗̂_π F̂ ≃L[𝕜] E ⊗̂_π F`. -/
noncomputable def completionEquiv :
    CompletedProjectiveTensor 𝕜 (UniformSpace.Completion E) (UniformSpace.Completion F) ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 E F :=
  let _ : PolynormableSpace 𝕜 (UniformSpace.Completion F) :=
    (PolynormableSpace.withSeminorms 𝕜 F).polynormableSpace_completion
  (completionEquivLeft 𝕜 E (UniformSpace.Completion F)).trans (completionEquivRight 𝕜 E F)

@[simp↓, grind =]
theorem completionEquiv_tmul (x : E) (y : F) :
    completionEquiv 𝕜 E F (tmul 𝕜 (UniformSpace.Completion E) (UniformSpace.Completion F)
        (x : UniformSpace.Completion E) (y : UniformSpace.Completion F)) =
      tmul 𝕜 E F x y := by
  have : PolynormableSpace 𝕜 (UniformSpace.Completion F) :=
    (PolynormableSpace.withSeminorms 𝕜 F).polynormableSpace_completion
  change completionEquivRight 𝕜 E F (completionEquivLeft 𝕜 E (UniformSpace.Completion F)
    (tmul 𝕜 (UniformSpace.Completion E) (UniformSpace.Completion F) x y)) = tmul 𝕜 E F x y
  rw [completionEquivLeft_tmul, completionEquivRight_tmul]

@[simp↓, grind =]
theorem completionEquiv_symm_tmul (x : E) (y : F) :
    (completionEquiv 𝕜 E F).symm (tmul 𝕜 E F x y) =
      tmul 𝕜 (UniformSpace.Completion E) (UniformSpace.Completion F)
        (x : UniformSpace.Completion E) (y : UniformSpace.Completion F) := by
  have : PolynormableSpace 𝕜 (UniformSpace.Completion F) :=
    (PolynormableSpace.withSeminorms 𝕜 F).polynormableSpace_completion
  change (completionEquivLeft 𝕜 E (UniformSpace.Completion F)).symm
    ((completionEquivRight 𝕜 E F).symm (tmul 𝕜 E F x y)) = _
  rw [completionEquivRight_symm_tmul, completionEquivLeft_symm_tmul]

end BothCompletion

end LocallyConvex.CompletedProjectiveTensor

/-! ### Scalar unit isomorphisms -/

namespace LocallyConvex

section ScalarUnits

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]

variable (𝕜 E) in
/-- Left scalar unit isomorphism `ProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E` sending `tmul c x` to `c • x`. -/
noncomputable def ProjectiveTensor.lidCLE : ProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have hsmul : Continuous fun z : 𝕜 × E ↦ LinearMap.lsmul 𝕜 E z.1 z.2 :=
    continuous_fst.smul continuous_snd
  let toCLM := ProjectiveTensor.lift (LinearMap.lsmul 𝕜 E) hsmul
  let invCLM : E →L[𝕜] ProjectiveTensor 𝕜 𝕜 E :=
    { toLinearMap := ProjectiveTensor.tmul 𝕜 𝕜 E 1
      cont := ProjectiveTensor.continuous_tmul_right 1 }
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
    ProjectiveTensor.continuousLinearMap_ext fun c x ↦ by
      change ProjectiveTensor.tmul 𝕜 𝕜 E 1
        (ProjectiveTensor.lift (LinearMap.lsmul 𝕜 E) hsmul (ProjectiveTensor.tmul 𝕜 𝕜 E c x)) = _
      rw [ProjectiveTensor.lift_tmul, LinearMap.lsmul_apply]
      apply ProjectiveTensor.ext; simp [TensorProduct.smul_tmul']
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun u ↦ DFunLike.congr_fun hleft u)
    fun x ↦ by
      change ProjectiveTensor.lift (LinearMap.lsmul 𝕜 E) hsmul (ProjectiveTensor.tmul 𝕜 𝕜 E 1 x) = x
      rw [ProjectiveTensor.lift_tmul, LinearMap.lsmul_apply, one_smul]

@[simp↓, grind =]
theorem ProjectiveTensor.lidCLE_tmul (c : 𝕜) (x : E) :
    ProjectiveTensor.lidCLE 𝕜 E (ProjectiveTensor.tmul 𝕜 𝕜 E c x) = c • x :=
  ProjectiveTensor.lift_tmul (LinearMap.lsmul 𝕜 E) (continuous_fst.smul continuous_snd) c x

@[simp, grind =]
theorem ProjectiveTensor.lidCLE_symm_apply (x : E) :
    (ProjectiveTensor.lidCLE 𝕜 E).symm x = ProjectiveTensor.tmul 𝕜 𝕜 E 1 x := rfl

variable (𝕜 E) in
/-- Right scalar unit isomorphism `ProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E` sending `tmul x c` to `c • x`.
-/
noncomputable def ProjectiveTensor.ridCLE : ProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have hsmul : Continuous fun z : E × 𝕜 ↦ (LinearMap.lsmul 𝕜 E).flip z.1 z.2 :=
    continuous_snd.smul continuous_fst
  let toCLM := ProjectiveTensor.lift (LinearMap.lsmul 𝕜 E).flip hsmul
  let invCLM : E →L[𝕜] ProjectiveTensor 𝕜 E 𝕜 :=
    { toLinearMap := (ProjectiveTensor.tmul 𝕜 E 𝕜).flip 1
      cont := ProjectiveTensor.continuous_tmul_left 1 }
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
    ProjectiveTensor.continuousLinearMap_ext fun x c ↦ by
      change ProjectiveTensor.tmul 𝕜 E 𝕜
        (ProjectiveTensor.lift (LinearMap.lsmul 𝕜 E).flip hsmul
          (ProjectiveTensor.tmul 𝕜 E 𝕜 x c)) 1 = _
      rw [ProjectiveTensor.lift_tmul, LinearMap.flip_apply, LinearMap.lsmul_apply]
      apply ProjectiveTensor.ext; change (c • x) ⊗ₜ[𝕜] (1 : 𝕜) = x ⊗ₜ[𝕜] c
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun u ↦ DFunLike.congr_fun hleft u)
    fun x ↦ by
      change ProjectiveTensor.lift (LinearMap.lsmul 𝕜 E).flip hsmul
        (ProjectiveTensor.tmul 𝕜 E 𝕜 x 1) = x
      rw [ProjectiveTensor.lift_tmul, LinearMap.flip_apply, LinearMap.lsmul_apply, one_smul]

@[simp↓, grind =]
theorem ProjectiveTensor.ridCLE_tmul (x : E) (c : 𝕜) :
    ProjectiveTensor.ridCLE 𝕜 E (ProjectiveTensor.tmul 𝕜 E 𝕜 x c) = c • x :=
  ProjectiveTensor.lift_tmul (LinearMap.lsmul 𝕜 E).flip (continuous_snd.smul continuous_fst) x c

@[simp, grind =]
theorem ProjectiveTensor.ridCLE_symm_apply (x : E) :
    (ProjectiveTensor.ridCLE 𝕜 E).symm x = ProjectiveTensor.tmul 𝕜 E 𝕜 x 1 := rfl

end ScalarUnits

section CompletedScalarUnits

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace 𝕜 E] [T2Space E] [CompleteSpace E]

variable (𝕜 E) in
/-- Left scalar unit isomorphism `CompletedProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E` for complete Hausdorff
polynormable `E`, sending `tmul c x` to `c • x`. -/
noncomputable def CompletedProjectiveTensor.lidCLE :
    CompletedProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E := by
  have hsmul : Continuous fun z : 𝕜 × E ↦ LinearMap.lsmul 𝕜 E z.1 z.2 :=
    continuous_fst.smul continuous_snd
  let toCLM := CompletedProjectiveTensor.lift (LinearMap.lsmul 𝕜 E) hsmul
  let invCLM := (UniformSpace.Completion.toComplL (S := 𝕜)).comp
    (ProjectiveTensor.lidCLE 𝕜 E).symm.toContinuousLinearMap
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun c x ↦ by
      change CompletedProjectiveTensor.tmul 𝕜 𝕜 E 1
        (CompletedProjectiveTensor.lift (LinearMap.lsmul 𝕜 E) hsmul
          (CompletedProjectiveTensor.tmul 𝕜 𝕜 E c x)) = _
      rw [CompletedProjectiveTensor.lift_tmul, LinearMap.lsmul_apply,
        CompletedProjectiveTensor.tmul_apply, CompletedProjectiveTensor.tmul_apply]
      congr 1; apply ProjectiveTensor.ext; simp [TensorProduct.smul_tmul']
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun u ↦ DFunLike.congr_fun hleft u)
    fun x ↦ by
      change CompletedProjectiveTensor.lift (LinearMap.lsmul 𝕜 E) hsmul
        (CompletedProjectiveTensor.tmul 𝕜 𝕜 E 1 x) = x
      rw [CompletedProjectiveTensor.lift_tmul, LinearMap.lsmul_apply, one_smul]

@[simp↓, grind =]
theorem CompletedProjectiveTensor.lidCLE_tmul (c : 𝕜) (x : E) :
    CompletedProjectiveTensor.lidCLE 𝕜 E (CompletedProjectiveTensor.tmul 𝕜 𝕜 E c x) = c • x :=
  CompletedProjectiveTensor.lift_tmul (LinearMap.lsmul 𝕜 E) (continuous_fst.smul continuous_snd) c x

@[simp, grind =]
theorem CompletedProjectiveTensor.lidCLE_symm_apply (x : E) :
    (CompletedProjectiveTensor.lidCLE 𝕜 E).symm x = CompletedProjectiveTensor.tmul 𝕜 𝕜 E 1 x := rfl

variable (𝕜 E) in
/-- Right scalar unit isomorphism `CompletedProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E` for complete Hausdorff
polynormable `E`, sending `tmul x c` to `c • x`. -/
noncomputable def CompletedProjectiveTensor.ridCLE :
    CompletedProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E := by
  have hsmul : Continuous fun z : E × 𝕜 ↦ (LinearMap.lsmul 𝕜 E).flip z.1 z.2 :=
    continuous_snd.smul continuous_fst
  let toCLM := CompletedProjectiveTensor.lift (LinearMap.lsmul 𝕜 E).flip hsmul
  let invCLM := (UniformSpace.Completion.toComplL (S := 𝕜)).comp
    (ProjectiveTensor.ridCLE 𝕜 E).symm.toContinuousLinearMap
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun x c ↦ by
      change CompletedProjectiveTensor.tmul 𝕜 E 𝕜
        (CompletedProjectiveTensor.lift (LinearMap.lsmul 𝕜 E).flip hsmul
          (CompletedProjectiveTensor.tmul 𝕜 E 𝕜 x c)) 1 = _
      rw [CompletedProjectiveTensor.lift_tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
        CompletedProjectiveTensor.tmul_apply, CompletedProjectiveTensor.tmul_apply]
      congr 1; apply ProjectiveTensor.ext; change (c • x) ⊗ₜ[𝕜] (1 : 𝕜) = x ⊗ₜ[𝕜] c
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun u ↦ DFunLike.congr_fun hleft u)
    fun x ↦ by
      change CompletedProjectiveTensor.lift (LinearMap.lsmul 𝕜 E).flip hsmul
        (CompletedProjectiveTensor.tmul 𝕜 E 𝕜 x 1) = x
      rw [CompletedProjectiveTensor.lift_tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
        one_smul]

@[simp↓, grind =]
theorem CompletedProjectiveTensor.ridCLE_tmul (x : E) (c : 𝕜) :
    CompletedProjectiveTensor.ridCLE 𝕜 E (CompletedProjectiveTensor.tmul 𝕜 E 𝕜 x c) = c • x :=
  CompletedProjectiveTensor.lift_tmul (LinearMap.lsmul 𝕜 E).flip
    (continuous_snd.smul continuous_fst) x c

@[simp, grind =]
theorem CompletedProjectiveTensor.ridCLE_symm_apply (x : E) :
    (CompletedProjectiveTensor.ridCLE 𝕜 E).symm x = CompletedProjectiveTensor.tmul 𝕜 E 𝕜 x 1 := rfl

end CompletedScalarUnits

end LocallyConvex
