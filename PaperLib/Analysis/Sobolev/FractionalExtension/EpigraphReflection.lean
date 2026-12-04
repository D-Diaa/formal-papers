/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Normal Reflection Across a Lipschitz Epigraph in $W^{s,2}$

For a finite-dimensional real inner product space `E₀` and an `L`-Lipschitz graph `φ : E₀ → ℝ`,
this module develops the normal reflection `MeasureTheory.normalGraphReflection φ` and the even
reflection extension `MeasureTheory.normalGraphReflectExt φ` across the graph
`{z : WithLp 2 (ℝ × E₀) | z.fst = φ z.snd}`, proving measure preservation, zero Lebesgue measure of
the graph, bi-Lipschitz distance bounds on both sides of the interface, and the bounded `W^{s,2}`
extension theorem `MeasureTheory.exists_memWsp_univ_normalGraphReflectExt`.

## Main declarations

* `MeasureTheory.normalGraphReflection`, `MeasureTheory.normalGraphReflection_def`,
  `MeasureTheory.normalGraphReflection_fst`, `MeasureTheory.normalGraphReflection_snd`,
  `MeasureTheory.normalGraphReflection_involutive`,
  `MeasureTheory.normalGraphReflection_mem_epigraph_iff`,
  `MeasureTheory.normalGraphReflection_mem_normalCylinder`.
* `MeasureTheory.measurePreserving_normalGraphReflection`,
  `MeasureTheory.volume_normalGraph_eq_zero`,
  `MeasureTheory.norm_normalGraphReflection_sub_le`,
  `MeasureTheory.norm_normalGraphReflection_sub_le_of_lt`.
* `MeasureTheory.normalGraphReflectExt`, `MeasureTheory.normalGraphReflectExt_def`,
  `MeasureTheory.normalGraphReflectExt_of_gt`, `MeasureTheory.normalGraphReflectExt_of_lt`,
  `MeasureTheory.normalGraphReflectExt_of_eq`,
  `MeasureTheory.exists_memWsp_univ_normalGraphReflectExt`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

section EpigraphReflection

/-- Normal reflection `(t, y') ↦ (2 φ y' - t, y')` across the graph `t = φ y'` in
`WithLp 2 (ℝ × E₀)`. -/
def normalGraphReflection {E₀ : Type*} (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) :
    WithLp 2 (ℝ × E₀) :=
  WithLp.toLp 2 (2 * φ z.snd - z.fst, z.snd)

/-- Unfolding lemma for `MeasureTheory.normalGraphReflection`. -/
theorem normalGraphReflection_def {E₀ : Type*} (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) :
    normalGraphReflection φ z = WithLp.toLp 2 (2 * φ z.snd - z.fst, z.snd) := by
  rfl

@[simp, grind =]
theorem normalGraphReflection_fst {E₀ : Type*} (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) :
    (normalGraphReflection φ z).fst = 2 * φ z.snd - z.fst := by
  rfl

@[simp, grind =]
theorem normalGraphReflection_snd {E₀ : Type*} (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) :
    (normalGraphReflection φ z).snd = z.snd := by
  rfl

/-- `MeasureTheory.normalGraphReflection` is an involution. -/
@[simp, grind =]
theorem normalGraphReflection_involutive {E₀ : Type*} (φ : E₀ → ℝ) (z : WithLp 2 (ℝ × E₀)) :
    normalGraphReflection φ (normalGraphReflection φ z) = z := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- `normalGraphReflection φ` maps the strict hypograph `z.fst < φ z.snd` onto the strict epigraph
`φ z.snd < z.fst` and vice versa. -/
theorem normalGraphReflection_mem_epigraph_iff {E₀ : Type*} (φ : E₀ → ℝ)
    (z : WithLp 2 (ℝ × E₀)) :
    φ (normalGraphReflection φ z).snd < (normalGraphReflection φ z).fst ↔ z.fst < φ z.snd := by
  simp only [normalGraphReflection_fst, normalGraphReflection_snd]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Normal reflection across a centered `L`-Lipschitz graph (`φ 0 = 0`) maps the shortened normal
cylinder `normalCylinder (a - 2 * L * b) b` into `normalCylinder a b`. -/
theorem normalGraphReflection_mem_normalCylinder {E₀ : Type*} [SeminormedAddCommGroup E₀]
    {L : ℝ≥0} {φ : E₀ → ℝ} (h0 : φ 0 = 0) (hφ : LipschitzWith L φ) {a b : ℝ}
    {z : WithLp 2 (ℝ × E₀)} (hz : z ∈ normalCylinder (a - 2 * (L : ℝ) * b) b) :
    normalGraphReflection φ z ∈ normalCylinder a b := by
  rw [mem_normalCylinder] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  have hheight : |φ z.snd| ≤ (L : ℝ) * b := by
    have hd := hφ.dist_le_mul z.snd 0
    rw [h0, Real.dist_eq, sub_zero, dist_zero_right] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left h3.le L.coe_nonneg)
  simp only [normalGraphReflection_fst, normalGraphReflection_snd]
  refine ⟨?_, ?_, h3⟩ <;> linarith [abs_le.mp hheight]

private def negFstLinearIsometryEquiv (E₀ : Type*)
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] :
    WithLp 2 (ℝ × E₀) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E₀) where
  toFun z := WithLp.toLp 2 (-z.fst, z.snd)
  invFun z := WithLp.toLp 2 (-z.fst, z.snd)
  left_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp
  right_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_add' z₁ z₂ := by apply WithLp.ofLp_injective 2; ext <;> simp; ring
  map_smul' c z := by apply WithLp.ofLp_injective 2; ext <;> simp [mul_neg]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private def normalGraphReflectionHomeomorph {E₀ : Type*} [TopologicalSpace E₀] {φ : E₀ → ℝ}
    (hφ : Continuous φ) : WithLp 2 (ℝ × E₀) ≃ₜ WithLp 2 (ℝ × E₀) where
  toFun := normalGraphReflection φ
  invFun := normalGraphReflection φ
  left_inv := normalGraphReflection_involutive φ
  right_inv := normalGraphReflection_involutive φ
  continuous_toFun := by
    have hc : Continuous (fun z : WithLp 2 (ℝ × E₀) ↦ (2 * φ z.snd - z.fst, z.snd)) :=
      ((continuous_const.mul (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)).sub
        (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst).prodMk (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd
    exact (WithLp.prod_continuous_toLp 2 ℝ E₀).comp hc
  continuous_invFun := by
    have hc : Continuous (fun z : WithLp 2 (ℝ × E₀) ↦ (2 * φ z.snd - z.fst, z.snd)) :=
      ((continuous_const.mul (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)).sub
        (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst).prodMk (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd
    exact (WithLp.prod_continuous_toLp 2 ℝ E₀).comp hc

/-- Normal reflection across a continuous graph `φ : E₀ → ℝ` preserves Lebesgue measure on
`WithLp 2 (ℝ × E₀)`. -/
theorem measurePreserving_normalGraphReflection {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {φ : E₀ → ℝ} (hφ : Continuous φ) :
    MeasurePreserving (normalGraphReflection φ) volume volume := by
  convert (measurePreserving_graphFlattening_symm φ hφ).comp
    ((negFstLinearIsometryEquiv E₀).measurePreserving.comp
      (measurePreserving_graphFlattening φ hφ)) using 1
  funext z
  apply WithLp.ofLp_injective 2
  ext
  · change (normalGraphReflection φ z).fst =
      ((graphFlattening φ hφ).symm (negFstLinearIsometryEquiv E₀ (graphFlattening φ hφ z))).fst
    simp only [normalGraphReflection_fst, graphFlattening_apply, graphFlattening_symm_apply,
      negFstLinearIsometryEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd]
    ring
  · change (normalGraphReflection φ z).snd =
      ((graphFlattening φ hφ).symm (negFstLinearIsometryEquiv E₀ (graphFlattening φ hφ z))).snd
    simp only [normalGraphReflection_snd, graphFlattening_apply, graphFlattening_symm_apply,
      negFstLinearIsometryEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd]

/-- The graph `{z : WithLp 2 (ℝ × E₀) | z.fst = φ z.snd}` of any continuous `φ : E₀ → ℝ` has
Lebesgue measure zero. -/
theorem volume_normalGraph_eq_zero {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {φ : E₀ → ℝ} (hφ : Continuous φ) :
    (volume : Measure (WithLp 2 (ℝ × E₀))) {z | z.fst = φ z.snd} = 0 := by
  let H : Submodule ℝ (WithLp 2 (ℝ × E₀)) := LinearMap.ker (WithLp.fstL 2 ℝ ℝ E₀).toLinearMap
  have hH_closed : IsClosed (H : Set (WithLp 2 (ℝ × E₀))) :=
    isClosed_eq (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst continuous_const
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : E₀)) ∈ H := htop ▸ Submodule.mem_top
    have h10 : (1 : ℝ) = 0 := hmem
    norm_num at h10
  have hpre : {z : WithLp 2 (ℝ × E₀) | z.fst = φ z.snd} =
      (graphFlattening φ hφ) ⁻¹' (H : Set (WithLp 2 (ℝ × E₀))) := by
    ext z
    simp only [mem_preimage, SetLike.mem_coe, H, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      WithLp.fstL_apply, graphFlattening_apply, WithLp.toLp_fst, mem_ofPred_eq, sub_eq_zero]
  rw [hpre, (measurePreserving_graphFlattening φ hφ).measure_preimage
    hH_closed.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_submodule volume H hH_ne_top

private theorem norm_le_abs_fst_add_norm_snd {E₀ : Type*} [NormedAddCommGroup E₀]
    (w : WithLp 2 (ℝ × E₀)) : ‖w‖ ≤ |w.fst| + ‖w.snd‖ := by
  have hsq : ‖w‖ ^ 2 ≤ (|w.fst| + ‖w.snd‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    nlinarith [abs_nonneg w.fst, norm_nonneg w.snd]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Global Lipschitz distance bound for `MeasureTheory.normalGraphReflection` across an
`L`-Lipschitz graph: `‖R z₁ - R z₂‖ ≤ (2 * L + 1) * ‖z₁ - z₂‖`. -/
theorem norm_normalGraphReflection_sub_le {E₀ : Type*} [NormedAddCommGroup E₀]
    {L : ℝ≥0} {φ : E₀ → ℝ} (hφ : LipschitzWith L φ) (z₁ z₂ : WithLp 2 (ℝ × E₀)) :
    ‖normalGraphReflection φ z₁ - normalGraphReflection φ z₂‖ ≤
      (2 * (L : ℝ) + 1) * ‖z₁ - z₂‖ := by
  have hdecomp : normalGraphReflection φ z₁ - normalGraphReflection φ z₂ =
      WithLp.toLp 2 (-(z₁.fst - z₂.fst), z₁.snd - z₂.snd) +
        WithLp.toLp 2 (2 * (φ z₁.snd - φ z₂.snd), (0 : E₀)) := by
    apply WithLp.ofLp_injective 2
    ext
    · change (normalGraphReflection φ z₁).fst - (normalGraphReflection φ z₂).fst =
        -(z₁.fst - z₂.fst) + 2 * (φ z₁.snd - φ z₂.snd)
      rw [normalGraphReflection_fst, normalGraphReflection_fst]
      ring
    · simp
  have h1 : ‖WithLp.toLp 2 (-(z₁.fst - z₂.fst), z₁.snd - z₂.snd)‖ = ‖z₁ - z₂‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, Real.norm_eq_abs, sq_abs,
      WithLp.sub_fst, WithLp.sub_snd]
  have h2 : ‖WithLp.toLp 2 (2 * (φ z₁.snd - φ z₂.snd), (0 : E₀))‖ ≤
      2 * (L : ℝ) * ‖z₁ - z₂‖ := by
    rw [WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hlip : |φ z₁.snd - φ z₂.snd| ≤ (L : ℝ) * ‖z₁.snd - z₂.snd‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul z₁.snd z₂.snd
    have hsnd : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := WithLp.norm_snd_le (x := z₁ - z₂)
    calc 2 * |φ z₁.snd - φ z₂.snd| ≤ 2 * ((L : ℝ) * ‖z₁.snd - z₂.snd‖) := by gcongr
      _ ≤ 2 * ((L : ℝ) * ‖z₁ - z₂‖) := by gcongr
      _ = 2 * (L : ℝ) * ‖z₁ - z₂‖ := by ring
  calc ‖normalGraphReflection φ z₁ - normalGraphReflection φ z₂‖
      ≤ ‖WithLp.toLp 2 (-(z₁.fst - z₂.fst), z₁.snd - z₂.snd)‖ +
          ‖WithLp.toLp 2 (2 * (φ z₁.snd - φ z₂.snd), (0 : E₀))‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ ≤ ‖z₁ - z₂‖ + 2 * (L : ℝ) * ‖z₁ - z₂‖ := add_le_add h1.le h2
    _ = (2 * (L : ℝ) + 1) * ‖z₁ - z₂‖ := by ring

/-- Cross-interface distance bound for `MeasureTheory.normalGraphReflection`: for `z₁` strictly
below the graph (`z₁.fst < φ z₁.snd`) and `z₂` strictly above the graph (`φ z₂.snd < z₂.fst`),
`‖normalGraphReflection φ z₁ - z₂‖ ≤ (2 * L + 2) * ‖z₁ - z₂‖`. -/
theorem norm_normalGraphReflection_sub_le_of_lt {E₀ : Type*} [NormedAddCommGroup E₀]
    {L : ℝ≥0} {φ : E₀ → ℝ} (hφ : LipschitzWith L φ) {z₁ z₂ : WithLp 2 (ℝ × E₀)}
    (hz₁ : z₁.fst < φ z₁.snd) (hz₂ : φ z₂.snd < z₂.fst) :
    ‖normalGraphReflection φ z₁ - z₂‖ ≤ (2 * (L : ℝ) + 2) * ‖z₁ - z₂‖ := by
  set d₁ : ℝ := φ z₁.snd - z₁.fst
  set d₂ : ℝ := z₂.fst - φ z₂.snd
  have hd₁ : 0 < d₁ := sub_pos.mpr hz₁
  have hd₂ : 0 < d₂ := sub_pos.mpr hz₂
  have hlip : |φ z₁.snd - φ z₂.snd| ≤ (L : ℝ) * ‖z₁.snd - z₂.snd‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul z₁.snd z₂.snd
  have hfst_id : (normalGraphReflection φ z₁ - z₂).fst =
      (d₁ - d₂) + (φ z₁.snd - φ z₂.snd) := by
    change (2 * φ z₁.snd - z₁.fst) - z₂.fst = _
    dsimp only [d₁, d₂]; ring
  have hd_abs : |d₁ - d₂| ≤ d₁ + d₂ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_sum : d₁ + d₂ ≤ |z₁.fst - z₂.fst| + |φ z₁.snd - φ z₂.snd| := by
    have hid : d₁ + d₂ = -(z₁.fst - z₂.fst) + (φ z₁.snd - φ z₂.snd) := by
      dsimp only [d₁, d₂]; ring
    rw [hid]
    exact (le_abs_self _).trans ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
  have hfst_le : |(normalGraphReflection φ z₁ - z₂).fst| ≤
      (2 * (L : ℝ) + 1) * ‖z₁ - z₂‖ := by
    have hf1 : |z₁.fst - z₂.fst| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using WithLp.norm_fst_le (x := z₁ - z₂)
    have hs1 : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := WithLp.norm_snd_le (x := z₁ - z₂)
    calc |(normalGraphReflection φ z₁ - z₂).fst|
        ≤ |d₁ - d₂| + |φ z₁.snd - φ z₂.snd| := by rw [hfst_id]; exact abs_add_le _ _
      _ ≤ |z₁.fst - z₂.fst| + 2 * |φ z₁.snd - φ z₂.snd| := by linarith
      _ ≤ ‖z₁ - z₂‖ + 2 * ((L : ℝ) * ‖z₁.snd - z₂.snd‖) := by gcongr
      _ ≤ ‖z₁ - z₂‖ + 2 * ((L : ℝ) * ‖z₁ - z₂‖) := by gcongr
      _ = (2 * (L : ℝ) + 1) * ‖z₁ - z₂‖ := by ring
  have hsnd_le : ‖(normalGraphReflection φ z₁ - z₂).snd‖ ≤ ‖z₁ - z₂‖ :=
    WithLp.norm_snd_le (x := z₁ - z₂)
  calc ‖normalGraphReflection φ z₁ - z₂‖
      ≤ |(normalGraphReflection φ z₁ - z₂).fst| + ‖(normalGraphReflection φ z₁ - z₂).snd‖ :=
        norm_le_abs_fst_add_norm_snd _
    _ ≤ (2 * (L : ℝ) + 1) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := add_le_add hfst_le hsnd_le
    _ = (2 * (L : ℝ) + 2) * ‖z₁ - z₂‖ := by ring

/-- Even reflection extension across the graph `z.fst = φ z.snd` on `WithLp 2 (ℝ × E₀)` (set to
`0` on the measure-zero interface `z.fst = φ z.snd`). -/
def normalGraphReflectExt {E₀ : Type*} (φ : E₀ → ℝ) (v : WithLp 2 (ℝ × E₀) → ℝ)
    (z : WithLp 2 (ℝ × E₀)) : ℝ :=
  if φ z.snd < z.fst then v z
  else if z.fst < φ z.snd then v (normalGraphReflection φ z)
  else 0

/-- Unfolding lemma for `MeasureTheory.normalGraphReflectExt`. -/
theorem normalGraphReflectExt_def {E₀ : Type*} (φ : E₀ → ℝ) (v : WithLp 2 (ℝ × E₀) → ℝ)
    (z : WithLp 2 (ℝ × E₀)) :
    normalGraphReflectExt φ v z =
      if φ z.snd < z.fst then v z
      else if z.fst < φ z.snd then v (normalGraphReflection φ z)
      else 0 := by
  rfl

@[simp]
theorem normalGraphReflectExt_of_gt {E₀ : Type*} (φ : E₀ → ℝ) (v : WithLp 2 (ℝ × E₀) → ℝ)
    {z : WithLp 2 (ℝ × E₀)} (hz : φ z.snd < z.fst) :
    normalGraphReflectExt φ v z = v z := by
  simp [normalGraphReflectExt_def, hz]

/-- Below the graph `z.fst < φ z.snd`, `normalGraphReflectExt φ v` reflects across the graph via
`normalGraphReflection φ`. -/
theorem normalGraphReflectExt_of_lt {E₀ : Type*} (φ : E₀ → ℝ) (v : WithLp 2 (ℝ × E₀) → ℝ)
    {z : WithLp 2 (ℝ × E₀)} (hz : z.fst < φ z.snd) :
    normalGraphReflectExt φ v z = v (normalGraphReflection φ z) := by
  simp [normalGraphReflectExt_def, hz, not_lt_of_gt hz]

/-- On the graph `z.fst = φ z.snd`, `normalGraphReflectExt φ v` vanishes. -/
theorem normalGraphReflectExt_of_eq {E₀ : Type*} (φ : E₀ → ℝ) (v : WithLp 2 (ℝ × E₀) → ℝ)
    {z : WithLp 2 (ℝ × E₀)} (hz : z.fst = φ z.snd) :
    normalGraphReflectExt φ v z = 0 := by
  simp [normalGraphReflectExt_def, hz]

private theorem memLp_and_integral_sq_normalGraphReflectExt {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {φ : E₀ → ℝ} (hφ_cont : Continuous φ) {v : WithLp 2 (ℝ × E₀) → ℝ}
    (hv_lp : MemLp v (ENNReal.ofReal 2) (volume.restrict {z | φ z.snd < z.fst})) :
    MemLp (normalGraphReflectExt φ v) (ENNReal.ofReal 2) (volume.restrict Set.univ) ∧
      ∫ z, |normalGraphReflectExt φ v z| ^ 2 ∂volume =
        2 * ∫ z in {z | φ z.snd < z.fst}, |v z| ^ 2 ∂volume := by
  let M := WithLp 2 (ℝ × E₀)
  set G : Set M := {z | φ z.snd < z.fst}
  set R : M → M := normalGraphReflection φ
  have hG_open : IsOpen G := isOpen_lt
    (hφ_cont.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
    (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
  have hmp_R : MeasurePreserving R volume volume := measurePreserving_normalGraphReflection hφ_cont
  have hemb_R : MeasurableEmbedding R :=
    (normalGraphReflectionHomeomorph hφ_cont).measurableEmbedding
  set w : M → ℝ := normalGraphReflectExt φ v
  have hw_decomp : w = G.indicator v + fun z ↦ G.indicator v (R z) := by
    ext z
    rcases lt_trichotomy (φ z.snd) z.fst with hgt | heq | hlt
    · have hzG : z ∈ G := hgt
      have hRz : R z ∉ G := by
        change ¬ φ (normalGraphReflection φ z).snd < (normalGraphReflection φ z).fst
        rw [normalGraphReflection_mem_epigraph_iff]; exact not_lt_of_gt hgt
      simp [w, normalGraphReflectExt_of_gt φ v hgt, indicator_of_mem hzG, indicator_of_notMem hRz]
    · have hzG : z ∉ G := by simp [G, heq]
      have hRz : R z ∉ G := by
        change ¬ φ (normalGraphReflection φ z).snd < (normalGraphReflection φ z).fst
        rw [normalGraphReflection_mem_epigraph_iff]; simp [heq]
      simp [w, normalGraphReflectExt_of_eq φ v heq.symm, indicator_of_notMem hzG,
        indicator_of_notMem hRz]
    · have hzG : z ∉ G := fun h ↦ lt_asymm h hlt
      have hRz : R z ∈ G := (normalGraphReflection_mem_epigraph_iff φ z).mpr hlt
      simp [w, R, normalGraphReflectExt_of_lt φ v hlt, indicator_of_notMem hzG,
        indicator_of_mem hRz]
  have hv_ind_lp : MemLp (G.indicator v) (ENNReal.ofReal 2) volume :=
    (memLp_indicator_iff_restrict hG_open.measurableSet.nullMeasurableSet).mpr hv_lp
  have hw_lp : MemLp w (ENNReal.ofReal 2) (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ, hw_decomp]
    exact hv_ind_lp.add (hv_ind_lp.comp_measurePreserving hmp_R)
  refine ⟨hw_lp, ?_⟩
  have hsq_decomp : (fun z : M ↦ |w z| ^ 2) =
      fun z ↦ G.indicator (fun x ↦ |v x| ^ 2) z + G.indicator (fun x ↦ |v x| ^ 2) (R z) := by
    ext z
    rcases lt_trichotomy (φ z.snd) z.fst with hgt | heq | hlt
    · have hzG : z ∈ G := hgt
      have hRz : R z ∉ G := by
        change ¬ φ (normalGraphReflection φ z).snd < (normalGraphReflection φ z).fst
        rw [normalGraphReflection_mem_epigraph_iff]; exact not_lt_of_gt hgt
      simp [w, normalGraphReflectExt_of_gt φ v hgt, indicator_of_mem hzG, indicator_of_notMem hRz]
    · have hzG : z ∉ G := by simp [G, heq]
      have hRz : R z ∉ G := by
        change ¬ φ (normalGraphReflection φ z).snd < (normalGraphReflection φ z).fst
        rw [normalGraphReflection_mem_epigraph_iff]; simp [heq]
      simp [w, normalGraphReflectExt_of_eq φ v heq.symm, indicator_of_notMem hzG,
        indicator_of_notMem hRz]
    · have hzG : z ∉ G := fun h ↦ lt_asymm h hlt
      have hRz : R z ∈ G := (normalGraphReflection_mem_epigraph_iff φ z).mpr hlt
      simp [w, R, normalGraphReflectExt_of_lt φ v hlt, indicator_of_notMem hzG,
        indicator_of_mem hRz]
  have hint1 : Integrable (G.indicator (fun x ↦ |v x| ^ 2)) volume :=
    (integrable_indicator_iff hG_open.measurableSet).mpr (by
      simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs,
        IntegrableOn] using hv_lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top)
  have hint2 : Integrable (fun z ↦ G.indicator (fun x ↦ |v x| ^ 2) (R z)) volume :=
    (hmp_R.integrable_comp_emb hemb_R).mpr hint1
  rw [hsq_decomp, integral_add hint1 hint2, hmp_R.integral_comp hemb_R,
    integral_indicator hG_open.measurableSet, two_mul]

private theorem enorm_sq_div_rpow_le_of_norm_sub_le {M : Type*} [NormedAddCommGroup M]
    (v : M → ℝ) {α c : ℝ} (hα_pos : 0 < α) (hc : 0 < c) {a b z₁ z₂ : M}
    (hdist : ‖a - b‖ ≤ c * ‖z₁ - z₂‖) :
    ‖v a - v b‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ≤
      ENNReal.ofReal (c ^ α) * (‖v a - v b‖ₑ ^ (2 : ℝ) / ‖a - b‖ₑ ^ α) := by
  by_cases hab : a = b
  · subst hab; simp [ENNReal.zero_rpow_of_pos zero_lt_two, ENNReal.zero_div]
  · have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hz_pos : 0 < ‖z₁ - z₂‖ := by nlinarith
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
    gcongr
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos hz_pos, ENNReal.ofReal_rpow_of_pos hab_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le α)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : ‖z₁ - z₂‖⁻¹ ≤ c * ‖a - b‖⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hz_pos hab_pos]
      linarith
    calc ‖z₁ - z₂‖ ^ (-α) = (‖z₁ - z₂‖⁻¹) ^ α := by
          rw [Real.inv_rpow hz_pos.le, Real.rpow_neg hz_pos.le]
      _ ≤ (c * ‖a - b‖⁻¹) ^ α := Real.rpow_le_rpow (by positivity) hdiv hα_pos.le
      _ = c ^ α * ‖a - b‖ ^ (-α) := by
          rw [Real.mul_rpow hc.le (by positivity), Real.inv_rpow hab_pos.le,
            Real.rpow_neg hab_pos.le]

private theorem gagliardoEnergy_univ_eq_quadrant_sum {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {φ : E₀ → ℝ} (hφ_cont : Continuous φ) {s : ℝ} {w : WithLp 2 (ℝ × E₀) → ℝ}
    (hw_m : AEMeasurable w volume) :
    let M := WithLp 2 (ℝ × E₀)
    let G : Set M := {z | φ z.snd < z.fst}
    let Gneg : Set M := {z | z.fst < φ z.snd}
    let α : ℝ := (Module.finrank ℝ M : ℝ) + 2 * s
    gagliardoEnergy 2 s Set.univ w =
      (∫⁻ z₁ in G, ∫⁻ z₂ in G, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) +
      (∫⁻ z₁ in G, ∫⁻ z₂ in Gneg, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) +
      (∫⁻ z₁ in Gneg, ∫⁻ z₂ in G, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) +
      (∫⁻ z₁ in Gneg, ∫⁻ z₂ in Gneg,
        ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) := by
  dsimp only
  let M := WithLp 2 (ℝ × E₀)
  set G : Set M := {z | φ z.snd < z.fst}
  set Gneg : Set M := {z | z.fst < φ z.snd}
  set Γ : Set M := {z | z.fst = φ z.snd}
  set α : ℝ := (Module.finrank ℝ M : ℝ) + 2 * s
  have hG_open : IsOpen G := isOpen_lt
    (hφ_cont.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
    (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
  have hGneg_open : IsOpen Gneg := isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
    (hφ_cont.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
  have hGGneg_disj : Disjoint G Gneg :=
    Set.disjoint_left.mpr fun z (h1 : φ z.snd < z.fst) (h2 : z.fst < φ z.snd) ↦ lt_asymm h1 h2
  have hsplit_univ : ∀ F : M → ℝ≥0∞,
      ∫⁻ z : M, F z ∂volume = (∫⁻ z in G, F z ∂volume) + (∫⁻ z in Gneg, F z ∂volume) :=
    fun F ↦ by
      have hc : (G ∪ Gneg)ᶜ = Γ := by
        ext z
        simp only [G, Gneg, Γ, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt]
        exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
      rw [← lintegral_add_compl F (hG_open.union hGneg_open).measurableSet, hc,
        setLIntegral_measure_zero Γ F (volume_normalGraph_eq_zero hφ_cont), add_zero,
        lintegral_union hGneg_open.measurableSet hGGneg_disj]
  have hw_eq : w =ᵐ[volume] hw_m.mk w := hw_m.ae_eq_mk
  have hcongr_univ : gagliardoEnergy 2 s Set.univ w =
      gagliardoEnergy 2 s Set.univ (hw_m.mk w) :=
    gagliardoEnergy_congr_ae (by simpa using hw_eq)
  have hcongr_blk : ∀ S₁ S₂ : Set M,
      ∫⁻ z₁ in S₁, ∫⁻ z₂ in S₂, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume =
      ∫⁻ z₁ in S₁, ∫⁻ z₂ in S₂,
        ‖hw_m.mk w z₁ - hw_m.mk w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume :=
    fun S₁ S₂ ↦ by
      refine lintegral_congr_ae ((ae_restrict_of_ae hw_eq).mono fun z₁ hz₁ ↦
        lintegral_congr_ae ((ae_restrict_of_ae hw_eq).mono fun z₂ hz₂ ↦ ?_))
      dsimp only; rw [hz₁, hz₂]
  rw [hcongr_univ, hcongr_blk G G, hcongr_blk G Gneg, hcongr_blk Gneg G, hcongr_blk Gneg Gneg]
  generalize hw' : hw_m.mk w = w'
  have hw'_m : Measurable w' := hw' ▸ hw_m.measurable_mk
  have hF_m : Measurable (fun p : M × M ↦
      ‖w' p.1 - w' p.2‖ₑ ^ (2 : ℝ) / ‖p.1 - p.2‖ₑ ^ α) :=
    ((((hw'_m.comp measurable_fst).sub
      (hw'_m.comp measurable_snd)).eNorm).pow_const (2 : ℝ)).div
      ((measurable_fst.sub measurable_snd).eNorm.pow_const _)
  have hm_inG : Measurable (fun z₁ : M ↦
      ∫⁻ z₂ in G, ‖w' z₁ - w' z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume) :=
    hF_m.lintegral_prod_right' (ν := volume.restrict G)
  rw [gagliardoEnergy_def, Measure.restrict_univ, hsplit_univ]
  have hin : ∀ z₁ : M,
      ∫⁻ z₂ : M, ‖w' z₁ - w' z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume =
      (∫⁻ z₂ in G, ‖w' z₁ - w' z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume) +
      (∫⁻ z₂ in Gneg, ‖w' z₁ - w' z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume) := fun _ ↦
    hsplit_univ _
  rw [lintegral_congr hin, lintegral_congr hin, lintegral_add_left hm_inG,
    lintegral_add_left hm_inG]
  ac_rfl

/-- **Whole-space `W^{s,2}` extension from a Lipschitz epigraph via normal graph reflection.**
For any `L`-Lipschitz `φ : E₀ → ℝ` and `0 < s`, there exists `C > 0` depending only on `E₀`, `L`,
and `s` such that every `v ∈ W^{s,2}({z | φ z.snd < z.fst})` extends via
`normalGraphReflectExt φ v` to `W^{s,2}(Set.univ)` with doubled `L²` norm squared and controlled
Gagliardo energy. -/
theorem exists_memWsp_univ_normalGraphReflectExt {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {L : ℝ≥0} {φ : E₀ → ℝ} (hφ : LipschitzWith L φ) {s : ℝ} (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : WithLp 2 (ℝ × E₀) → ℝ},
      MemWsp 2 s {z | φ z.snd < z.fst} v →
      MemWsp 2 s Set.univ (normalGraphReflectExt φ v) ∧
        (∀ z, φ z.snd < z.fst → normalGraphReflectExt φ v z = v z) ∧
        ∫ z, |normalGraphReflectExt φ v z| ^ 2 ∂volume =
          2 * ∫ z in {z | φ z.snd < z.fst}, |v z| ^ 2 ∂volume ∧
        (gagliardoEnergy 2 s Set.univ (normalGraphReflectExt φ v)).toReal ≤
          C * (gagliardoEnergy 2 s {z | φ z.snd < z.fst} v).toReal := by
  let M := WithLp 2 (ℝ × E₀)
  set G : Set M := {z | φ z.snd < z.fst}
  set Gneg : Set M := {z | z.fst < φ z.snd}
  set R : M → M := normalGraphReflection φ
  have hG_open : IsOpen G := isOpen_lt (hφ.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
    (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
  have hGneg_open : IsOpen Gneg := isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
    (hφ.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
  have hmp_R : MeasurePreserving R volume volume :=
    measurePreserving_normalGraphReflection hφ.continuous
  have hemb_R : MeasurableEmbedding R :=
    (normalGraphReflectionHomeomorph hφ.continuous).measurableEmbedding
  have hchg_Gneg : ∀ F : M → ℝ≥0∞,
      ∫⁻ z in Gneg, F (R z) ∂volume = ∫⁻ w in G, F w ∂volume := fun F ↦ by
    rw [← lintegral_indicator hGneg_open.measurableSet,
      ← lintegral_indicator hG_open.measurableSet]
    have hind : Gneg.indicator (fun z ↦ F (R z)) = fun z ↦ G.indicator F (R z) := by
      ext z
      by_cases hz : z ∈ Gneg
      · have hRz : R z ∈ G := (normalGraphReflection_mem_epigraph_iff φ z).mpr hz
        simp [indicator_of_mem hz, indicator_of_mem hRz]
      · have hRz : R z ∉ G := fun h ↦ hz ((normalGraphReflection_mem_epigraph_iff φ z).mp h)
        simp [indicator_of_notMem hz, indicator_of_notMem hRz]
    rw [hind, hmp_R.lintegral_comp_emb hemb_R]
  set α : ℝ := (Module.finrank ℝ M : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  set C₁ : ℝ := (2 * (L : ℝ) + 1) ^ α
  set C₂ : ℝ := (2 * (L : ℝ) + 2) ^ α
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) α
  have hC₂_pos : 0 < C₂ := Real.rpow_pos_of_pos (by positivity) α
  set C : ℝ := 1 + C₁ + 2 * C₂
  refine ⟨C, by positivity, fun {v} hv ↦ ?_⟩
  set w : M → ℝ := normalGraphReflectExt φ v
  obtain ⟨hw_lp, hl2_eq⟩ := memLp_and_integral_sq_normalGraphReflectExt hφ.continuous hv.memLp
  have hGG :
      ∫⁻ z₁ in G, ∫⁻ z₂ in G, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume =
        gagliardoEnergy 2 s G v := by
    rw [gagliardoEnergy_def]
    refine setLIntegral_congr_fun hG_open.measurableSet fun z₁ hz₁ ↦
      setLIntegral_congr_fun hG_open.measurableSet fun z₂ hz₂ ↦ ?_
    change ‖normalGraphReflectExt φ v z₁ - normalGraphReflectExt φ v z₂‖ₑ ^ (2 : ℝ) /
        ‖z₁ - z₂‖ₑ ^ α = _
    rw [normalGraphReflectExt_of_gt φ v hz₁, normalGraphReflectExt_of_gt φ v hz₂]
  have hGnegGneg :
      ∫⁻ z₁ in Gneg, ∫⁻ z₂ in Gneg,
        ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume ≤
      ENNReal.ofReal C₁ * gagliardoEnergy 2 s G v := by
    have h1 :
        ∫⁻ z₁ in Gneg, ∫⁻ z₂ in Gneg,
          ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume ≤
        ∫⁻ z₁ in Gneg, ∫⁻ z₂ in Gneg,
          ENNReal.ofReal C₁ *
            (‖v (R z₁) - v (R z₂)‖ₑ ^ (2 : ℝ) / ‖R z₁ - R z₂‖ₑ ^ α) ∂volume ∂volume := by
      refine setLIntegral_mono' hGneg_open.measurableSet fun z₁ hz₁ ↦
        setLIntegral_mono' hGneg_open.measurableSet fun z₂ hz₂ ↦ ?_
      change ‖normalGraphReflectExt φ v z₁ - normalGraphReflectExt φ v z₂‖ₑ ^ (2 : ℝ) /
          ‖z₁ - z₂‖ₑ ^ α ≤ _
      rw [normalGraphReflectExt_of_lt φ v hz₁, normalGraphReflectExt_of_lt φ v hz₂]
      exact enorm_sq_div_rpow_le_of_norm_sub_le v hα_pos (by positivity : 0 < 2 * (L : ℝ) + 1)
        (norm_normalGraphReflection_sub_le hφ z₁ z₂)
    refine h1.trans_eq ?_
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [gagliardoEnergy_def]
    congr 1
    calc ∫⁻ z₁ in Gneg, ∫⁻ z₂ in Gneg,
            ‖v (R z₁) - v (R z₂)‖ₑ ^ (2 : ℝ) / ‖R z₁ - R z₂‖ₑ ^ α ∂volume ∂volume
        = ∫⁻ z₁ in Gneg, ∫⁻ w₂ in G,
            ‖v (R z₁) - v w₂‖ₑ ^ (2 : ℝ) / ‖R z₁ - w₂‖ₑ ^ α ∂volume ∂volume :=
          lintegral_congr fun z₁ ↦
            hchg_Gneg (fun w₂ ↦ ‖v (R z₁) - v w₂‖ₑ ^ (2 : ℝ) / ‖R z₁ - w₂‖ₑ ^ α)
      _ = ∫⁻ w₁ in G, ∫⁻ w₂ in G,
            ‖v w₁ - v w₂‖ₑ ^ (2 : ℝ) / ‖w₁ - w₂‖ₑ ^ α ∂volume ∂volume :=
          hchg_Gneg (fun w₁ ↦ ∫⁻ w₂ in G, ‖v w₁ - v w₂‖ₑ ^ (2 : ℝ) / ‖w₁ - w₂‖ₑ ^ α)
  have hGnegG :
      ∫⁻ z₁ in Gneg, ∫⁻ z₂ in G,
        ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume ≤
      ENNReal.ofReal C₂ * gagliardoEnergy 2 s G v := by
    have h1 :
        ∫⁻ z₁ in Gneg, ∫⁻ z₂ in G,
          ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume ≤
        ∫⁻ z₁ in Gneg, ∫⁻ z₂ in G,
          ENNReal.ofReal C₂ *
            (‖v (R z₁) - v z₂‖ₑ ^ (2 : ℝ) / ‖R z₁ - z₂‖ₑ ^ α) ∂volume ∂volume := by
      refine setLIntegral_mono' hGneg_open.measurableSet fun z₁ hz₁ ↦
        setLIntegral_mono' hG_open.measurableSet fun z₂ hz₂ ↦ ?_
      change ‖normalGraphReflectExt φ v z₁ - normalGraphReflectExt φ v z₂‖ₑ ^ (2 : ℝ) /
          ‖z₁ - z₂‖ₑ ^ α ≤ _
      rw [normalGraphReflectExt_of_lt φ v hz₁, normalGraphReflectExt_of_gt φ v hz₂]
      exact enorm_sq_div_rpow_le_of_norm_sub_le v hα_pos (by positivity : 0 < 2 * (L : ℝ) + 2)
        (norm_normalGraphReflection_sub_le_of_lt hφ hz₁ hz₂)
    refine h1.trans_eq ?_
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [gagliardoEnergy_def]
    congr 1
    exact hchg_Gneg (fun w₁ ↦ ∫⁻ z₂ in G, ‖v w₁ - v z₂‖ₑ ^ (2 : ℝ) / ‖w₁ - z₂‖ₑ ^ α ∂volume)
  have hGGneg :
      ∫⁻ z₁ in G, ∫⁻ z₂ in Gneg,
        ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume ≤
      ENNReal.ofReal C₂ * gagliardoEnergy 2 s G v := by
    have h1 :
        ∫⁻ z₁ in G, ∫⁻ z₂ in Gneg,
          ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume ≤
        ∫⁻ z₁ in G, ∫⁻ z₂ in Gneg,
          ENNReal.ofReal C₂ *
            (‖v z₁ - v (R z₂)‖ₑ ^ (2 : ℝ) / ‖z₁ - R z₂‖ₑ ^ α) ∂volume ∂volume := by
      refine setLIntegral_mono' hG_open.measurableSet fun z₁ hz₁ ↦
        setLIntegral_mono' hGneg_open.measurableSet fun z₂ hz₂ ↦ ?_
      change ‖normalGraphReflectExt φ v z₁ - normalGraphReflectExt φ v z₂‖ₑ ^ (2 : ℝ) /
          ‖z₁ - z₂‖ₑ ^ α ≤ _
      rw [normalGraphReflectExt_of_gt φ v hz₁, normalGraphReflectExt_of_lt φ v hz₂]
      have hd : ‖z₁ - R z₂‖ ≤ (2 * (L : ℝ) + 2) * ‖z₁ - z₂‖ := by
        rw [norm_sub_rev z₁ (R z₂), norm_sub_rev z₁ z₂]
        exact norm_normalGraphReflection_sub_le_of_lt hφ hz₂ hz₁
      exact enorm_sq_div_rpow_le_of_norm_sub_le v hα_pos (by positivity : 0 < 2 * (L : ℝ) + 2) hd
    refine h1.trans_eq ?_
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [gagliardoEnergy_def]
    congr 1
    exact lintegral_congr fun z₁ ↦
      hchg_Gneg (fun w₂ ↦ ‖v z₁ - v w₂‖ₑ ^ (2 : ℝ) / ‖z₁ - w₂‖ₑ ^ α)
  have hw_m : AEMeasurable w volume := by
    rw [Measure.restrict_univ] at hw_lp
    exact hw_lp.aestronglyMeasurable.aemeasurable
  have hgag_le : gagliardoEnergy 2 s Set.univ w ≤
      ENNReal.ofReal C * gagliardoEnergy 2 s G v := by
    rw [gagliardoEnergy_univ_eq_quadrant_sum hφ.continuous hw_m]
    calc (∫⁻ z₁ in G, ∫⁻ z₂ in G, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) +
          (∫⁻ z₁ in G, ∫⁻ z₂ in Gneg, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) +
          (∫⁻ z₁ in Gneg, ∫⁻ z₂ in G, ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume) +
          (∫⁻ z₁ in Gneg, ∫⁻ z₂ in Gneg,
            ‖w z₁ - w z₂‖ₑ ^ (2 : ℝ) / ‖z₁ - z₂‖ₑ ^ α ∂volume ∂volume)
        ≤ gagliardoEnergy 2 s G v + ENNReal.ofReal C₂ * gagliardoEnergy 2 s G v +
            ENNReal.ofReal C₂ * gagliardoEnergy 2 s G v +
            ENNReal.ofReal C₁ * gagliardoEnergy 2 s G v := by
          rw [hGG]; gcongr
      _ = ENNReal.ofReal C * gagliardoEnergy 2 s G v := by
          have hC_eq : ENNReal.ofReal C =
              1 + ENNReal.ofReal C₁ + ENNReal.ofReal C₂ + ENNReal.ofReal C₂ := by
            dsimp only [C]
            rw [show 1 + C₁ + 2 * C₂ = (1 + C₁) + C₂ + C₂ by ring,
              ENNReal.ofReal_add (by positivity) hC₂_pos.le,
              ENNReal.ofReal_add (by positivity) hC₂_pos.le,
              ENNReal.ofReal_add zero_le_one hC₁_pos.le, ENNReal.ofReal_one]
          rw [hC_eq]; ring
  have hrhs_ne : ENNReal.ofReal C * gagliardoEnergy 2 s G v ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.gagliardoEnergy_ne_top
  refine ⟨(memWsp_iff _ _ _ _).mpr ⟨hw_lp, ne_top_of_le_ne_top hrhs_ne hgag_le⟩,
    fun z hz ↦ normalGraphReflectExt_of_gt φ v hz, hl2_eq, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs_ne hgag_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal

end EpigraphReflection

end MeasureTheory
