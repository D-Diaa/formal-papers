/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachRadonNikodym.Defs
public import PaperLib.Analysis.Normed.DiameterTwo.Basic
public import PaperLib.Analysis.Normed.IsometricAction
public import PaperLib.Analysis.NormedSpace.KadecKlee

/-!
# General Set Slices, SCD Operators, and Daugavet Slice Thickness Indices

This module develops three reusable geometric tools on normed spaces over `ℝ` and `ℂ`:

1. **Real-part slices of general subsets, operator pullbacks, and two-point functionals**
   (`NormedSpace.setSlice`, `NormedSpace.IsSliceOfSet`):
   - Proves $\sup_{z \in B_X} \mathrm{Re}\,f(z) = \|f\|$ (`NormedSpace.sSup_re_image_closedBall`),
     unifies `NormedSpace.setSlice` over `ℝ` with `PaperLib.BanachRadonNikodym.slice` and
     `PaperLib.NormedSpace.slice`, establishes the Kadets slice-pullback identities under
     continuous linear maps (`NormedSpace.preimage_setSlice_image`,
     `NormedSpace.preimage_setSlice_closure_image`) together with unit-sphere normalization
     (`NormedSpace.exists_sphere_slice_of_setSlice_closedBall`,
     `NormedSpace.exists_sphere_slice_preimage_setSlice`), and proves the two-point norm-sum
     functional witness `NormedSpace.exists_dual_sphere_re_gt_of_norm_add_gt`.
2. **Slicely countably determined (SCD) sets and operators**
   (`NormedSpace.IsDeterminingSliceSeq`, `NormedSpace.IsSCDSet`, `NormedSpace.IsSCDOperator`):
   - Formalizes the Avilés–Kadets–Martín–Merí–Shepelska (2010) definitions of determining slice
     sequences, SCD sets, and SCD operators over `RCLike 𝕜`, together with singleton and zero
     witnesses (`NormedSpace.isSCDSet_singleton`, `NormedSpace.isSCDOperator_zero`).
3. **Pointwise Daugavet constant and Haller et al. / Choi–Jung slice thickness indices**
   (`Daugavet.pointDaugavetConstant`, `Daugavet.sliceThicknessIndex`,
   `Daugavet.weakStarSlice`, `Daugavet.weakStarSliceThicknessIndex`):
   - Proves bounds in `[0, 2]`, Choi–Jung Proposition 2.14
     ($\mathcal{T}^s(E) = \inf_{x \in S_E} dc(x)$), the Daugavet equivalence
     $\mathcal{T}^s(E) = 2 \iff \text{Daugavet slice property}$, Choi–Jung Lemma 2.8 ($dc(y) = 0$
     for denting points $y \in \mathrm{dent}(B_E)$), and Choi–Jung Proposition 2.10
     ($dc(x) = 0$ on $S_E$ when $E$ is locally uniformly convex).

## Main declarations

* `NormedSpace.setSlice`, `NormedSpace.IsSliceOfSet`,
  `NormedSpace.sSup_re_image_closedBall`, `NormedSpace.setSlice_closedBall_eq`,
  `NormedSpace.setSlice_real_eq_set_slice`, `NormedSpace.preimage_setSlice_image`,
  `NormedSpace.preimage_setSlice_closure_image`,
  `NormedSpace.exists_sphere_slice_of_setSlice_closedBall`,
  `NormedSpace.exists_sphere_slice_preimage_setSlice`,
  `NormedSpace.exists_dual_sphere_re_gt_of_norm_add_gt`.
* `NormedSpace.IsDeterminingSliceSeq`, `NormedSpace.IsSCDSet`, `NormedSpace.IsSCDOperator`,
  `NormedSpace.isSCDSet_singleton`, `NormedSpace.isSCDOperator_zero`.
* `Daugavet.pointDaugavetConstant`, `Daugavet.sliceThicknessIndex`,
  `Daugavet.weakStarSlice`, `Daugavet.weakStarSliceThicknessIndex`,
  `Daugavet.sliceThicknessIndex_eq_sInf_pointDaugavetConstant`,
  `Daugavet.sliceThicknessIndex_eq_two_iff`,
  `Daugavet.pointDaugavetConstant_eq_zero_of_mem_dentingPoints`,
  `Daugavet.pointDaugavetConstant_eq_zero_of_isLocallyUniformlyConvex`.
-/

@[expose] public section

noncomputable section

open Metric
open scoped Topology

namespace NormedSpace

/-! ### Section 1: General Real-Part Set Slices, Pullbacks, and Functional Witnesses -/

section SetSlices

/-- The **slice** of a subset `C : Set X` of a seminormed `𝕜`-space (`RCLike 𝕜`) determined by
`f : StrongDual 𝕜 X` and width `α : ℝ`:
`{x ∈ C | BddAbove ((fun z ↦ RCLike.re (f z)) '' C) ∧ sSup ... - α < RCLike.re (f x)}`. -/
def setSlice {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (C : Set X) (f : StrongDual 𝕜 X) (α : ℝ) : Set X :=
  {x ∈ C |
    BddAbove ((fun z ↦ RCLike.re (f z)) '' C) ∧
      sSup ((fun z ↦ RCLike.re (f z)) '' C) - α < RCLike.re (f x)}

/-- Definitional unfolding of `NormedSpace.setSlice`. -/
theorem setSlice_def {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (C : Set X) (f : StrongDual 𝕜 X) (α : ℝ) :
    setSlice C f α =
      {x ∈ C |
        BddAbove ((fun z ↦ RCLike.re (f z)) '' C) ∧
          sSup ((fun z ↦ RCLike.re (f z)) '' C) - α < RCLike.re (f x)} :=
  rfl

/-- Membership characterization for `NormedSpace.setSlice`. -/
@[simp, grind =]
theorem mem_setSlice_iff {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {C : Set X} {f : StrongDual 𝕜 X} {α : ℝ} {x : X} :
    x ∈ setSlice C f α ↔
      x ∈ C ∧
        BddAbove ((fun z ↦ RCLike.re (f z)) '' C) ∧
          sSup ((fun z ↦ RCLike.re (f z)) '' C) - α < RCLike.re (f x) :=
  Iff.rfl

/-- A subset `S : Set X` is a **slice** of `C : Set X` over `𝕜` if `S = setSlice C f α` for some
`f : StrongDual 𝕜 X` and `α > 0`. -/
def IsSliceOfSet (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S C : Set X) : Prop :=
  ∃ (f : StrongDual 𝕜 X) (α : ℝ), 0 < α ∧ S = setSlice C f α

/-- Definitional unfolding of `NormedSpace.IsSliceOfSet`. -/
theorem isSliceOfSet_def (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (S C : Set X) :
    IsSliceOfSet 𝕜 S C = (∃ (f : StrongDual 𝕜 X) (α : ℝ), 0 < α ∧ S = setSlice C f α) :=
  rfl

/-- Equivalence characterization of `NormedSpace.IsSliceOfSet`. -/
@[simp, grind =]
theorem isSliceOfSet_iff {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S C : Set X} :
    IsSliceOfSet 𝕜 S C ↔ ∃ (f : StrongDual 𝕜 X) (α : ℝ), 0 < α ∧ S = setSlice C f α :=
  Iff.rfl

private lemma bddAbove_re_image {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {C : Set X} (hC : Bornology.IsBounded C) (f : StrongDual 𝕜 X) :
    BddAbove ((fun z ↦ RCLike.re (f z)) '' C) := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall (0 : X)
  refine ⟨‖f‖ * max R 0, ?_⟩
  rintro _ ⟨z, hzC, rfl⟩
  have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hzC)).trans (le_max_left R 0)
  calc
    RCLike.re (f z) ≤ ‖f z‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ ‖f‖ * max R 0 := mul_le_mul_of_nonneg_left hzR (norm_nonneg f)

/-- On any seminormed `𝕜`-space (`RCLike 𝕜`), the supremum of `z ↦ RCLike.re (f z)` over the closed
unit ball `Metric.closedBall (0 : X) 1` equals the dual norm `‖f‖`. -/
theorem sSup_re_image_closedBall {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (f : StrongDual 𝕜 X) :
    sSup ((fun z ↦ RCLike.re (f z)) '' Metric.closedBall (0 : X) 1) = ‖f‖ := by
  let S : Set ℝ := (fun z ↦ RCLike.re (f z)) '' Metric.closedBall (0 : X) 1
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, mem_closedBall_self zero_le_one, by simp⟩
  have hbdd : BddAbove S := bddAbove_re_image isBounded_closedBall f
  have hle : sSup S ≤ ‖f‖ := by
    refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    calc
      RCLike.re (f z) ≤ ‖f z‖ := RCLike.re_le_norm _
      _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
      _ ≤ ‖f‖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg f)
      _ = ‖f‖ := mul_one _
  refine le_antisymm hle ?_
  have h0_le : 0 ≤ sSup S := le_csSup hbdd h0_mem
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz_gt⟩ := f.exists_mul_lt_of_lt_opNorm h0_le hlt
  have hfz_pos : 0 < ‖f z‖ :=
    lt_of_le_of_lt (mul_nonneg h0_le (norm_nonneg z)) hz_gt
  have hfz_ne : f z ≠ 0 := norm_ne_zero_iff.mp hfz_pos.ne'
  have hz_pos : 0 < ‖z‖ := by
    by_contra hle0
    have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg z)
    have hfz0 : ‖f z‖ ≤ 0 := by simpa [hz0] using f.le_opNorm z
    linarith
  let c : 𝕜 := ((‖f z‖ : 𝕜) / f z) * ((‖z‖ : 𝕜)⁻¹)
  let w : X := c • z
  have hw_ball : w ∈ Metric.closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul]
    have hc_norm : ‖c‖ = ‖z‖⁻¹ := by
      dsimp [c]
      rw [norm_mul, norm_div, norm_inv, RCLike.norm_ofReal, abs_of_pos hfz_pos,
        div_self hfz_pos.ne', one_mul, RCLike.norm_ofReal, abs_of_pos hz_pos]
    rw [hc_norm, inv_mul_cancel₀ hz_pos.ne']
  have hfw : RCLike.re (f w) = ‖f z‖ / ‖z‖ := by
    have hval : f w = (((‖f z‖ / ‖z‖ : ℝ) : 𝕜)) := by
      dsimp [w, c]
      rw [map_smul, smul_eq_mul, mul_assoc, mul_comm ((‖z‖ : 𝕜)⁻¹) (f z), ← mul_assoc,
        div_mul_cancel₀ _ hfz_ne]
      push_cast
      ring
    rw [hval, RCLike.ofReal_re]
  have hw_le : RCLike.re (f w) ≤ sSup S := le_csSup hbdd ⟨w, hw_ball, rfl⟩
  have hgt_div : sSup S < ‖f z‖ / ‖z‖ := (lt_div_iff₀ hz_pos).mpr hz_gt
  linarith

/-- Explicit description of `setSlice (closedBall 0 1) f α` via `‖f‖ - α < RCLike.re (f x)`. -/
theorem setSlice_closedBall_eq {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (f : StrongDual 𝕜 X) (α : ℝ) :
    setSlice (Metric.closedBall (0 : X) 1) f α =
      {x ∈ Metric.closedBall (0 : X) 1 | ‖f‖ - α < RCLike.re (f x)} := by
  ext x
  have hbdd : BddAbove ((fun z ↦ RCLike.re (f z)) '' Metric.closedBall (0 : X) 1) :=
    bddAbove_re_image isBounded_closedBall f
  simp [mem_setSlice_iff, hbdd, sSup_re_image_closedBall]

/-- Over `ℝ`, `NormedSpace.setSlice` coincides with `PaperLib.BanachRadonNikodym.slice` and on
`closedBall 0 1` with norm-one functionals coincides with `PaperLib.NormedSpace.slice`. -/
theorem setSlice_real_eq_set_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (f : StrongDual ℝ E) (α : ℝ) :
    setSlice C f α = PaperLib.BanachRadonNikodym.slice C f α ∧
      (f ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        setSlice (Metric.closedBall (0 : E) 1) f α = PaperLib.NormedSpace.slice f α) := by
  refine ⟨rfl, fun hf ↦ ?_⟩
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  ext x
  simp [setSlice_closedBall_eq, hfn, PaperLib.NormedSpace.mem_slice_iff]

/-- **Kadets Slice Pullback Identity (Direct Image).** Pulling back a slice of `T '' C` along
`T : X →L[𝕜] Y` inside `C` yields `setSlice C (yStar.comp T) α`. -/
theorem preimage_setSlice_image {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (C : Set X) (yStar : StrongDual 𝕜 Y) (α : ℝ) :
    C ∩ T ⁻¹' setSlice (T '' C) yStar α = setSlice C (yStar.comp T) α := by
  have himg : ((fun y ↦ RCLike.re (yStar y)) '' (T '' C)) =
      (fun x ↦ RCLike.re ((yStar.comp T) x)) '' C := by
    ext r
    simp [Set.mem_image]
  ext x
  constructor
  · rintro ⟨hxC, _, hbdd, hgt⟩
    exact ⟨hxC, himg ▸ hbdd, himg ▸ hgt⟩
  · rintro ⟨hxC, hbdd, hgt⟩
    exact ⟨hxC, ⟨x, hxC, rfl⟩, himg.symm ▸ hbdd, himg.symm ▸ hgt⟩

/-- **Kadets Slice Pullback Identity (Closure of Image).** For any bounded nonempty `C : Set X`,
pulling back a slice of `closure (T '' C)` along `T : X →L[𝕜] Y` inside `C` yields
`setSlice C (yStar.comp T) α`. -/
theorem preimage_setSlice_closure_image {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) {C : Set X} (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C)
    (yStar : StrongDual 𝕜 Y) (α : ℝ) :
    C ∩ T ⁻¹' setSlice (closure (T '' C)) yStar α = setSlice C (yStar.comp T) α := by
  let K : Set Y := T '' C
  let φ : Y → ℝ := fun y ↦ RCLike.re (yStar y)
  have hK_ne : K.Nonempty := hC_ne.image T
  have hK_bdd : Bornology.IsBounded K := T.lipschitzWith.isBounded_image hC_bdd
  have hcl_bdd : Bornology.IsBounded (closure K) := hK_bdd.closure
  have hbdd_K : BddAbove (φ '' K) := bddAbove_re_image hK_bdd yStar
  have hbdd_cl : BddAbove (φ '' closure K) := bddAbove_re_image hcl_bdd yStar
  have hφ_cont : Continuous φ := RCLike.continuous_re.comp yStar.continuous
  have hsup_eq : sSup (φ '' closure K) = sSup (φ '' K) := by
    apply le_antisymm
    · refine csSup_le ((hK_ne.closure).image φ) ?_
      intro r hr
      have hr_cl : r ∈ closure (φ '' K) := image_closure_subset_closure_image hφ_cont hr
      have hsub : closure (φ '' K) ⊆ Set.Iic (sSup (φ '' K)) :=
        closure_minimal (fun _ ht ↦ le_csSup hbdd_K ht) isClosed_Iic
      exact hsub hr_cl
    · exact csSup_le_csSup hbdd_cl (hK_ne.image φ) (Set.image_mono subset_closure)
  rw [← preimage_setSlice_image T C yStar α]
  ext x
  constructor
  · rintro ⟨hxC, _, _, hgt⟩
    exact ⟨hxC, ⟨x, hxC, rfl⟩, hbdd_K, hsup_eq ▸ hgt⟩
  · rintro ⟨hxC, hxK, _, hgt⟩
    exact ⟨hxC, subset_closure hxK, hbdd_cl, hsup_eq.symm ▸ hgt⟩

/-- **Unit-Sphere Normalization of Unit-Ball Slices.** On any nontrivial normed `𝕜`-space `X`
(`RCLike 𝕜`), every `setSlice (closedBall 0 1) f α` with `0 < α` (even when `f = 0`) can be written
as `{x ∈ closedBall 0 1 | 1 - δ < RCLike.re (xStar x)}` for some `xStar ∈ S_{X^*}` and `δ > 0`. -/
theorem exists_sphere_slice_of_setSlice_closedBall {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    (f : StrongDual 𝕜 X) {α : ℝ} (hα : 0 < α) :
    ∃ xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1, ∃ δ : ℝ, 0 < δ ∧
      setSlice (Metric.closedBall (0 : X) 1) f α =
        {x ∈ Metric.closedBall (0 : X) 1 | 1 - δ < RCLike.re (xStar x)} := by
  rw [setSlice_closedBall_eq]
  by_cases hf0 : ‖f‖ = 0
  · have hfeq : f = 0 := norm_eq_zero.mp hf0
    subst hfeq
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : X := ((‖v‖ : 𝕜)⁻¹) • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨xStar, hxStar_norm, -⟩ := exists_dual_vector 𝕜 u (by rw [hu]; exact one_ne_zero)
    refine ⟨xStar, mem_sphere_zero_iff_norm.mpr hxStar_norm, 3, by norm_num, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, norm_zero, zero_sub, zero_apply, map_zero,
      neg_lt_zero, hα, and_true]
    refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
    have hx_le : ‖xStar x‖ ≤ 1 := by
      calc
        ‖xStar x‖ ≤ ‖xStar‖ * ‖x‖ := xStar.le_opNorm x
        _ ≤ 1 * 1 := by rw [hxStar_norm]; linarith [mem_closedBall_zero_iff.mp hx]
        _ = 1 := one_mul 1
    have hre_ge : -1 ≤ RCLike.re (xStar x) := by
      have habs : |RCLike.re (xStar x)| ≤ 1 := (RCLike.abs_re_le_norm _).trans hx_le
      linarith [abs_le.mp habs]
    linarith
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let xStar : StrongDual 𝕜 X := ((‖f‖ : 𝕜)⁻¹) • f
    have hxStar_norm : ‖xStar‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
    refine ⟨xStar, mem_sphere_zero_iff_norm.mpr hxStar_norm, α / ‖f‖, div_pos hα hf_pos, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hre_xStar : RCLike.re (xStar x) = RCLike.re (f x) / ‖f‖ := by
      dsimp [xStar]
      rw [smul_apply, smul_eq_mul, ← RCLike.ofReal_inv, RCLike.re_ofReal_mul, inv_mul_eq_div]
    have hsub_div : 1 - α / ‖f‖ = (‖f‖ - α) / ‖f‖ := by field_simp [hf_pos.ne']
    rw [hre_xStar, hsub_div, div_lt_div_iff_of_pos_right hf_pos]

/-- **Unit-Sphere Pullback of Operator Slices.** For any `T : X →L[𝕜] Y` on a nontrivial normed
`𝕜`-space `X` and any slice `S` of `T '' B_X` or `closure (T '' B_X)`, the pullback
`B_X ∩ T ⁻¹' S` is of the form `{x ∈ B_X | 1 - δ < RCLike.re (xStar x)}` with `xStar ∈ S_{X^*}`
and `δ > 0`. -/
theorem exists_sphere_slice_preimage_setSlice {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) {S : Set Y}
    (hS : IsSliceOfSet 𝕜 S (T '' Metric.closedBall (0 : X) 1) ∨
      IsSliceOfSet 𝕜 S (closure (T '' Metric.closedBall (0 : X) 1))) :
    ∃ xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1, ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (0 : X) 1 ∩ T ⁻¹' S =
        {x ∈ Metric.closedBall (0 : X) 1 | 1 - δ < RCLike.re (xStar x)} := by
  rcases hS with ⟨yStar, α, hα, rfl⟩ | ⟨yStar, α, hα, rfl⟩
  · rw [preimage_setSlice_image]
    exact exists_sphere_slice_of_setSlice_closedBall (yStar.comp T) hα
  · rw [preimage_setSlice_closure_image T ⟨0, mem_closedBall_self zero_le_one⟩ isBounded_closedBall]
    exact exists_sphere_slice_of_setSlice_closedBall (yStar.comp T) hα

/-- **Two-Point Norm-Sum Functional Witness.** On a nontrivial normed `𝕜`-space `X` (`RCLike 𝕜`),
if `x, y ∈ closedBall 0 1` satisfy `2 - ε < ‖x + y‖`, there exists `xStar ∈ S_{X^*}` with
`1 - ε < RCLike.re (xStar x)` and `1 - ε < RCLike.re (xStar y)`. -/
theorem exists_dual_sphere_re_gt_of_norm_add_gt {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    {x y : X} (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : X) 1)
    {ε : ℝ} (hsum : 2 - ε < ‖x + y‖) :
    ∃ xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
      1 - ε < RCLike.re (xStar x) ∧ 1 - ε < RCLike.re (xStar y) := by
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  by_cases hxy0 : x + y = 0
  · rw [hxy0, norm_zero] at hsum
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : X := ((‖v‖ : 𝕜)⁻¹) • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨xStar, hxStar_norm, -⟩ := exists_dual_vector 𝕜 u (by rw [hu]; exact one_ne_zero)
    have hge : ∀ z : X, ‖z‖ ≤ 1 → -1 ≤ RCLike.re (xStar z) := fun z hz ↦ by
      have h1 : ‖xStar z‖ ≤ 1 := by
        calc
          ‖xStar z‖ ≤ ‖xStar‖ * ‖z‖ := xStar.le_opNorm z
          _ ≤ 1 * 1 := by rw [hxStar_norm]; linarith
          _ = 1 := one_mul 1
      have habs : |RCLike.re (xStar z)| ≤ 1 := (RCLike.abs_re_le_norm _).trans h1
      linarith [abs_le.mp habs]
    exact ⟨xStar, mem_sphere_zero_iff_norm.mpr hxStar_norm,
      by linarith [hge x hx1], by linarith [hge y hy1]⟩
  · have hxy_pos : 0 < ‖x + y‖ := norm_pos_iff.mpr hxy0
    let u : X := ((‖x + y‖ : 𝕜)⁻¹) • (x + y)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hxy_pos,
        inv_mul_cancel₀ hxy_pos.ne']
    obtain ⟨xStar, hxStar_norm, hxStar_u⟩ :=
      exists_dual_vector 𝕜 u (by rw [hu]; exact one_ne_zero)
    have hxStar_u1 : xStar u = 1 := by simpa [hu] using hxStar_u
    have hxStar_xy : RCLike.re (xStar x) + RCLike.re (xStar y) = ‖x + y‖ := by
      have hcast : (‖x + y‖ : 𝕜) ≠ 0 := by exact_mod_cast hxy_pos.ne'
      have hval : xStar (x + y) = (‖x + y‖ : 𝕜) := by
        have hrel : (‖x + y‖ : 𝕜) • u = x + y := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hcast, one_smul]
        calc
          xStar (x + y) = xStar ((‖x + y‖ : 𝕜) • u) := by rw [hrel]
          _ = (‖x + y‖ : 𝕜) := by rw [map_smul, hxStar_u1, smul_eq_mul, mul_one]
      have hre := congrArg RCLike.re hval
      rwa [map_add, map_add, RCLike.ofReal_re] at hre
    have hle_one : ∀ z : X, ‖z‖ ≤ 1 → RCLike.re (xStar z) ≤ 1 := fun z hz ↦ by
      calc
        RCLike.re (xStar z) ≤ ‖xStar z‖ := RCLike.re_le_norm _
        _ ≤ ‖xStar‖ * ‖z‖ := xStar.le_opNorm z
        _ ≤ 1 * 1 := by rw [hxStar_norm]; linarith
        _ = 1 := one_mul 1
    exact ⟨xStar, mem_sphere_zero_iff_norm.mpr hxStar_norm,
      by linarith [hle_one y hy1], by linarith [hle_one x hx1]⟩

end SetSlices

/-! ### Section 2: Slicely Countably Determined (SCD) Sets and Operators -/

section SCD

/-- A sequence `S : ℕ → Set Y` is a **determining sequence of slices** for `A : Set Y` over `𝕜`
if every `S n` is a slice of `A` (`IsSliceOfSet 𝕜 (S n) A`) and every `B ⊆ A` intersecting all
`S n` satisfies `A ⊆ closure (convexHull ℝ B)`. -/
def IsDeterminingSliceSeq (𝕜 : Type*) [RCLike 𝕜] {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [Module ℝ Y] (S : ℕ → Set Y) (A : Set Y) : Prop :=
  (∀ n : ℕ, IsSliceOfSet 𝕜 (S n) A) ∧
    ∀ B : Set Y, B ⊆ A → (∀ n : ℕ, (B ∩ S n).Nonempty) → A ⊆ closure (convexHull ℝ B)

/-- A subset `A : Set Y` is **slicely countably determined (SCD)** over `𝕜` (Avilés–Kadets–Martín–
Merí–Shepelska 2010) if `A` is bounded, convex over `ℝ`, and either empty or admits a determining
sequence of slices. -/
def IsSCDSet (𝕜 : Type*) [RCLike 𝕜] {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [Module ℝ Y] (A : Set Y) : Prop :=
  Bornology.IsBounded A ∧ Convex ℝ A ∧
    (A = ∅ ∨ ∃ S : ℕ → Set Y, IsDeterminingSliceSeq 𝕜 S A)

/-- Definitional unfolding of `NormedSpace.IsSCDSet`. -/
theorem isSCDSet_def (𝕜 : Type*) [RCLike 𝕜] {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [Module ℝ Y] (A : Set Y) :
    IsSCDSet 𝕜 A =
      (Bornology.IsBounded A ∧ Convex ℝ A ∧
        (A = ∅ ∨ ∃ S : ℕ → Set Y, IsDeterminingSliceSeq 𝕜 S A)) :=
  rfl

/-- A continuous linear operator `T : X →L[𝕜] Y` is **slicely countably determined (SCD)** if
`T '' Metric.closedBall (0 : X) 1` is an SCD set in `Y`. -/
def IsSCDOperator {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Module ℝ Y]
    (T : X →L[𝕜] Y) : Prop :=
  IsSCDSet 𝕜 (T '' Metric.closedBall (0 : X) 1)

/-- Definitional unfolding of `NormedSpace.IsSCDOperator`. -/
theorem isSCDOperator_def {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Module ℝ Y]
    (T : X →L[𝕜] Y) :
    IsSCDOperator T = IsSCDSet 𝕜 (T '' Metric.closedBall (0 : X) 1) :=
  rfl

/-- Every singleton `{y}` in a seminormed `𝕜`-space is an SCD set. -/
theorem isSCDSet_singleton (𝕜 : Type*) [RCLike 𝕜] {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [Module ℝ Y] (y : Y) :
    IsSCDSet 𝕜 ({y} : Set Y) := by
  refine ⟨Bornology.isBounded_singleton, convex_singleton y, Or.inr ⟨fun _ ↦ {y}, ?_, ?_⟩⟩
  · intro _
    refine ⟨0, 1, zero_lt_one, ?_⟩
    ext z
    simp [mem_setSlice_iff]
  · intro B _ hne
    obtain ⟨w, hwB, hwy⟩ := hne 0
    rw [Set.mem_singleton_iff.mp hwy] at hwB
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact subset_closure (subset_convexHull ℝ B hwB)

/-- The zero operator `0 : X →L[𝕜] Y` is an SCD operator. -/
theorem isSCDOperator_zero (𝕜 X Y : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Module ℝ Y] :
    IsSCDOperator (0 : X →L[𝕜] Y) := by
  rw [isSCDOperator_def]
  have himg : (0 : X →L[𝕜] Y) '' Metric.closedBall (0 : X) 1 = {0} :=
    Set.Nonempty.image_const ⟨0, mem_closedBall_self zero_le_one⟩ 0
  rw [himg]
  exact isSCDSet_singleton 𝕜 (0 : Y)

end SCD

end NormedSpace

/-! ### Section 3: Pointwise Daugavet Constant and Slice Thickness Indices -/

namespace Daugavet

section ThicknessDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **pointwise Daugavet constant** $dc(x) = \inf_S \sup_{y \in S} \|x - y\|$ of `x : E` over
unit-ball slices `PaperLib.NormedSpace.slice xStar δ` (`xStar ∈ S_{E^*}`, `δ > 0`), introduced by
Choi and Jung (2024). -/
def pointDaugavetConstant (x : E) : ℝ :=
  sInf {t : ℝ | ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ δ : ℝ, 0 < δ ∧
    sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) = t}

/-- Definitional unfolding of `Daugavet.pointDaugavetConstant`. -/
theorem pointDaugavetConstant_def (x : E) :
    pointDaugavetConstant x =
      sInf {t : ℝ | ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ δ : ℝ, 0 < δ ∧
        sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) = t} :=
  rfl

variable (E) in
/-- The **slice thickness index** $\mathcal{T}^s(E)$ of a real seminormed space `E` (Haller,
Langemets, Lima, Nadel, and Rueda Zoca 2021). -/
def sliceThicknessIndex : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ x ∈ Metric.sphere (0 : E) 1,
    ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ δ : ℝ, 0 < δ ∧
      PaperLib.NormedSpace.slice xStar δ ⊆ Metric.ball x r}

variable (E) in
/-- Definitional unfolding of `Daugavet.sliceThicknessIndex`. -/
theorem sliceThicknessIndex_def :
    sliceThicknessIndex E =
      sInf {r : ℝ | 0 < r ∧ ∃ x ∈ Metric.sphere (0 : E) 1,
        ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ δ : ℝ, 0 < δ ∧
          PaperLib.NormedSpace.slice xStar δ ⊆ Metric.ball x r} :=
  rfl

/-- The **weak$^*$-slice** $S(B_{E^*}, x, \delta) = \{y^* \in B_{E^*} : 1 - \delta < y^*(x)\}$ of
the dual unit ball of a real seminormed space `E`. -/
def weakStarSlice (x : E) (δ : ℝ) : Set (StrongDual ℝ E) :=
  {yStar : StrongDual ℝ E | ‖yStar‖ ≤ 1 ∧ 1 - δ < yStar x}

/-- Definitional unfolding of `Daugavet.weakStarSlice`. -/
theorem weakStarSlice_def (x : E) (δ : ℝ) :
    weakStarSlice x δ = {yStar : StrongDual ℝ E | ‖yStar‖ ≤ 1 ∧ 1 - δ < yStar x} :=
  rfl

variable (E) in
/-- The **weak$^*$-slice thickness index** $\mathcal{T}_{w^*}^s(E)$ of a real seminormed space `E`
(Haller, Langemets, Lima, Nadel, and Rueda Zoca 2021). -/
def weakStarSliceThicknessIndex : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1,
    ∃ x ∈ Metric.sphere (0 : E) 1, ∃ δ : ℝ, 0 < δ ∧
      weakStarSlice x δ ⊆ Metric.ball xStar r}

variable (E) in
/-- Definitional unfolding of `Daugavet.weakStarSliceThicknessIndex`. -/
theorem weakStarSliceThicknessIndex_def :
    weakStarSliceThicknessIndex E =
      sInf {r : ℝ | 0 < r ∧ ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1,
        ∃ x ∈ Metric.sphere (0 : E) 1, ∃ δ : ℝ, 0 < δ ∧
          weakStarSlice x δ ⊆ Metric.ball xStar r} :=
  rfl

end ThicknessDefs

section ChoiJung

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_sphere_and_dual [Nontrivial E] :
    ∃ x ∈ Metric.sphere (0 : E) 1, ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, xStar x = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : E := ‖v‖⁻¹ • v
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨xStar, hxStar_norm, hxStar_val⟩ :=
    exists_dual_vector ℝ x (by rw [hx_norm]; exact one_ne_zero)
  have hxStar_x : xStar x = 1 := by simpa [hx_norm] using hxStar_val
  exact ⟨x, mem_sphere_zero_iff_norm.mpr hx_norm,
    xStar, mem_sphere_zero_iff_norm.mpr hxStar_norm, hxStar_x⟩

private lemma bddAbove_norm_sub_slice (x : E) (xStar : StrongDual ℝ E) (δ : ℝ) :
    BddAbove ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) := by
  refine ⟨‖x‖ + 1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  calc
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ ‖x‖ + 1 := by linarith [hy.1]

private lemma sSup_norm_sub_slice_nonneg (x : E) {xStar : StrongDual ℝ E}
    (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) := by
  obtain ⟨y₀, hy₀, -⟩ := PaperLib.NormedSpace.exists_mem_slice_norm_eq_one hxStar hδ
  exact (norm_nonneg (x - y₀)).trans
    (le_csSup (bddAbove_norm_sub_slice x xStar δ) ⟨y₀, hy₀, rfl⟩)

private lemma sSup_norm_sub_slice_le_two {x : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    {xStar : StrongDual ℝ E} (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) ≤ 2 := by
  obtain ⟨y₀, hy₀, -⟩ := PaperLib.NormedSpace.exists_mem_slice_norm_eq_one hxStar hδ
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  refine csSup_le ⟨‖x - y₀‖, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  calc
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := by linarith [hy.1]
    _ = 2 := by norm_num

/-- Nonnegativity of `pointDaugavetConstant`: `0 ≤ pointDaugavetConstant x` for all `x : E`. -/
theorem pointDaugavetConstant_nonneg (x : E) : 0 ≤ pointDaugavetConstant x := by
  rw [pointDaugavetConstant_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨xStar, hxStar, δ, hδ, rfl⟩
  exact sSup_norm_sub_slice_nonneg x hxStar hδ

/-- Upper bound `pointDaugavetConstant x ≤ 2` for every unit vector `x ∈ S_E`. -/
theorem pointDaugavetConstant_le_two {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    pointDaugavetConstant x ≤ 2 := by
  have hnt : Nontrivial E := by
    refine ⟨⟨x, 0, fun h0 ↦ ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx
    exact zero_ne_one hx
  obtain ⟨_, _, xStar, hxStar, -⟩ := @exists_sphere_and_dual E _ _ hnt
  have hmem : pointDaugavetConstant x ≤
      sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar 1) := by
    refine csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar, 1, zero_lt_one, rfl⟩
    rintro _ ⟨yStar, hyStar, δ, hδ, rfl⟩
    exact sSup_norm_sub_slice_nonneg x hyStar hδ
  exact hmem.trans (sSup_norm_sub_slice_le_two hx hxStar zero_lt_one)

/-- Nonnegativity of `sliceThicknessIndex E`. -/
theorem sliceThicknessIndex_nonneg : 0 ≤ sliceThicknessIndex E := by
  rw [sliceThicknessIndex_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Upper bound `sliceThicknessIndex E ≤ 2` on any nontrivial real normed space. -/
theorem sliceThicknessIndex_le_two [Nontrivial E] : sliceThicknessIndex E ≤ 2 := by
  obtain ⟨x, hx, xStar, hxStar, -⟩ := exists_sphere_and_dual (E := E)
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨by linarith, x, hx, xStar, hxStar, 1, zero_lt_one, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    _ ≤ 1 + 1 := by linarith [hy.1]
    _ < 2 + ε := by linarith

/-- Nonnegativity of `weakStarSliceThicknessIndex E`. -/
theorem weakStarSliceThicknessIndex_nonneg : 0 ≤ weakStarSliceThicknessIndex E := by
  rw [weakStarSliceThicknessIndex_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Upper bound `weakStarSliceThicknessIndex E ≤ 2` on any nontrivial real normed space. -/
theorem weakStarSliceThicknessIndex_le_two [Nontrivial E] :
    weakStarSliceThicknessIndex E ≤ 2 := by
  obtain ⟨x, hx, xStar, hxStar, -⟩ := exists_sphere_and_dual (E := E)
  have hxStar1 : ‖xStar‖ = 1 := mem_sphere_zero_iff_norm.mp hxStar
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩
    ⟨by linarith, xStar, hxStar, x, hx, 1, zero_lt_one, ?_⟩
  intro yStar hyStar
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖yStar - xStar‖ ≤ ‖yStar‖ + ‖xStar‖ := norm_sub_le yStar xStar
    _ ≤ 1 + 1 := by linarith [hyStar.1]
    _ < 2 + ε := by linarith

/-- **Choi–Jung Proposition 2.14.** On any nontrivial real normed space `E`,
`sliceThicknessIndex E = sInf (pointDaugavetConstant '' Metric.sphere (0 : E) 1)`. -/
theorem sliceThicknessIndex_eq_sInf_pointDaugavetConstant [Nontrivial E] :
    sliceThicknessIndex E = sInf (pointDaugavetConstant '' Metric.sphere (0 : E) 1) := by
  obtain ⟨x₀, hx₀, xStar₀, hxStar₀, -⟩ := exists_sphere_and_dual (E := E)
  have hx₀1 : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hA_ne : {r : ℝ | 0 < r ∧ ∃ x ∈ Metric.sphere (0 : E) 1,
      ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ δ : ℝ, 0 < δ ∧
        PaperLib.NormedSpace.slice xStar δ ⊆ Metric.ball x r}.Nonempty := by
    refine ⟨3, by norm_num, x₀, hx₀, xStar₀, hxStar₀, 1, zero_lt_one, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
      _ ≤ 1 + 1 := by linarith [hy.1]
      _ < 3 := by norm_num
  have hB_bdd : BddBelow (pointDaugavetConstant '' Metric.sphere (0 : E) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact pointDaugavetConstant_nonneg x
  apply le_antisymm
  · refine le_csInf ⟨pointDaugavetConstant x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ⟨_, xStar₀, hxStar₀, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨xStar, hxStar, δ, hδ, rfl⟩
    let t : ℝ := sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ)
    have ht_nn : 0 ≤ t := sSup_norm_sub_slice_nonneg x hxStar hδ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩
      ⟨by linarith, x, hx, xStar, hxStar, δ, hδ, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have hy_le : ‖x - y‖ ≤ t :=
      le_csSup (bddAbove_norm_sub_slice x xStar δ) ⟨y, hy, rfl⟩
    linarith
  · refine le_csInf hA_ne ?_
    rintro r ⟨_, x, hx, xStar, hxStar, δ, hδ, hsub⟩
    obtain ⟨y₀, hy₀, -⟩ := PaperLib.NormedSpace.exists_mem_slice_norm_eq_one hxStar hδ
    have ht_le : sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) ≤ r := by
      refine csSup_le ⟨‖x - y₀‖, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_ball : y ∈ Metric.ball x r := hsub hy
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
      exact hy_ball.le
    have hdc_le : pointDaugavetConstant x ≤
        sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) := by
      refine csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar, δ, hδ, rfl⟩
      rintro _ ⟨yStar, hyStar, γ, hγ, rfl⟩
      exact sSup_norm_sub_slice_nonneg x hyStar hγ
    exact (csInf_le hB_bdd ⟨x, hx, rfl⟩).trans (hdc_le.trans ht_le)

/-- On any nontrivial real normed space `E`, `sliceThicknessIndex E = 2` holds if and only if `E`
satisfies the slice Daugavet property `PaperLib.NormedSpace.HasDaugavetProperty E`. -/
theorem sliceThicknessIndex_eq_two_iff [Nontrivial E] :
    sliceThicknessIndex E = 2 ↔ PaperLib.NormedSpace.HasDaugavetProperty E := by
  rw [sliceThicknessIndex_eq_sInf_pointDaugavetConstant,
    PaperLib.NormedSpace.hasDaugavetProperty_iff]
  obtain ⟨x₀, hx₀, xStar₀, hxStar₀, -⟩ := exists_sphere_and_dual (E := E)
  have hB_bdd : BddBelow (pointDaugavetConstant '' Metric.sphere (0 : E) 1) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact pointDaugavetConstant_nonneg x⟩
  constructor
  · intro h2 x hx xStar hxStar α hα ε hε
    have hdc_ge : 2 ≤ pointDaugavetConstant x := by
      rw [← h2]
      exact csInf_le hB_bdd ⟨x, hx, rfl⟩
    have hsup_ge : 2 ≤ sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar α) := by
      refine hdc_ge.trans (csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar, α, hα, rfl⟩)
      rintro _ ⟨yStar, hyStar, δ, hδ, rfl⟩
      exact sSup_norm_sub_slice_nonneg x hyStar hδ
    obtain ⟨y₀, hy₀, -⟩ := PaperLib.NormedSpace.exists_mem_slice_norm_eq_one hxStar hα
    have hlt : 2 - ε < sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar α) := by
      linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ :=
      exists_lt_of_lt_csSup
        (s := (fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar α)
        ⟨‖x - y₀‖, y₀, hy₀, rfl⟩ hlt
    exact ⟨y, hy, hy_gt.le⟩
  · intro hall
    apply le_antisymm
    · exact (csInf_le hB_bdd ⟨x₀, hx₀, rfl⟩).trans (pointDaugavetConstant_le_two hx₀)
    · refine le_csInf ⟨pointDaugavetConstant x₀, x₀, hx₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      refine le_csInf ⟨_, xStar₀, hxStar₀, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨xStar, hxStar, δ, hδ, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨y, hy, hy_gt⟩ := hall x hx xStar hxStar δ hδ (ε / 2) (half_pos hε)
      have hy_le : ‖x - y‖ ≤ sSup ((fun z ↦ ‖x - z‖) '' PaperLib.NormedSpace.slice xStar δ) :=
        le_csSup (bddAbove_norm_sub_slice x xStar δ) ⟨y, hy, rfl⟩
      linarith

/-- **Choi–Jung Lemma 2.8.** Every denting point `y` of the closed unit ball of a nontrivial real
normed space `E` satisfies `pointDaugavetConstant y = 0`. -/
theorem pointDaugavetConstant_eq_zero_of_mem_dentingPoints [Nontrivial E]
    {y : E} (hy : y ∈ PaperLib.BanachRadonNikodym.dentingPoints (Metric.closedBall (0 : E) 1)) :
    pointDaugavetConstant y = 0 := by
  refine le_antisymm ?_ (pointDaugavetConstant_nonneg y)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let η : ℝ := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  obtain ⟨-, hslice⟩ := PaperLib.BanachRadonNikodym.mem_dentingPoints_iff_exists_slice.mp hy
  obtain ⟨f, α, hα, -, hsub⟩ := hslice η hη
  have hf_ne : f ≠ 0 := by
    intro hf0
    subst hf0
    have hall_ball : Metric.closedBall (0 : E) 1 ⊆ Metric.ball y η := by
      intro z hz
      apply hsub
      have hbdd : BddAbove ((0 : StrongDual ℝ E) '' Metric.closedBall (0 : E) 1) :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
      exact ⟨hz, hbdd, by simp [hα]⟩
    obtain ⟨u, hu, -⟩ := exists_sphere_and_dual (E := E)
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hu_ball : u ∈ Metric.ball y η := hall_ball (sphere_subset_closedBall hu)
    have hnegu_ball : -u ∈ Metric.ball y η := by
      have hnegu : -u ∈ Metric.sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hu
      exact hall_ball (sphere_subset_closedBall hnegu)
    have h2 : (2 : ℝ) = dist u (-u) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul,
        Real.norm_of_nonneg (by norm_num), hu_norm, mul_one]
    have htri : dist u (-u) < η + η :=
      (dist_triangle_right u (-u) y).trans_lt (add_lt_add (Metric.mem_ball.mp hu_ball)
        (Metric.mem_ball.mp hnegu_ball))
    have hη_le : η ≤ 1 := min_le_right ε 1
    linarith
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  let xStar : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hxStar_sph : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
      inv_mul_cancel₀ hf_pos.ne']
  let δ : ℝ := α / ‖f‖
  have hδ : 0 < δ := div_pos hα hf_pos
  have hslice_eq :
      PaperLib.NormedSpace.slice xStar δ =
        PaperLib.BanachRadonNikodym.slice (Metric.closedBall (0 : E) 1) f α := by
    rw [← (NormedSpace.setSlice_real_eq_set_slice (Metric.closedBall (0 : E) 1) f α).1,
      NormedSpace.setSlice_closedBall_eq]
    ext z
    simp only [PaperLib.NormedSpace.mem_slice_iff, Set.mem_ofPred_eq, mem_closedBall_zero_iff,
      RCLike.re_to_real]
    refine and_congr_right fun _ ↦ ?_
    have hxStar_z : xStar z = f z / ‖f‖ := by
      dsimp [xStar]; rw [smul_apply, smul_eq_mul, inv_mul_eq_div]
    have hsub_div : 1 - α / ‖f‖ = (‖f‖ - α) / ‖f‖ := by field_simp [hf_pos.ne']
    dsimp [δ]
    rw [hxStar_z, hsub_div, div_lt_div_iff_of_pos_right hf_pos]
  obtain ⟨y₀, hy₀, -⟩ := PaperLib.NormedSpace.exists_mem_slice_norm_eq_one hxStar_sph hδ
  have hsup_le : sSup ((fun z ↦ ‖y - z‖) '' PaperLib.NormedSpace.slice xStar δ) ≤ ε := by
    refine csSup_le ⟨‖y - y₀‖, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_ball : z ∈ Metric.ball y η := hsub (hslice_eq ▸ hz)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz_ball
    exact hz_ball.le.trans (min_le_left ε 1)
  have hdc_le : pointDaugavetConstant y ≤
      sSup ((fun z ↦ ‖y - z‖) '' PaperLib.NormedSpace.slice xStar δ) := by
    refine csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar_sph, δ, hδ, rfl⟩
    rintro _ ⟨yStar, hyStar, γ, hγ, rfl⟩
    exact sSup_norm_sub_slice_nonneg y hyStar hγ
  exact hdc_le.trans hsup_le

/-- **Choi–Jung Proposition 2.10 (Unit-Sphere Case).** On a locally uniformly convex real normed
space `E`, every unit vector `x ∈ S_E` satisfies `pointDaugavetConstant x = 0`. -/
theorem pointDaugavetConstant_eq_zero_of_isLocallyUniformlyConvex
    [NormedSpace.IsLocallyUniformlyConvex E] {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    pointDaugavetConstant x = 0 := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨xStar, hxStar_norm, hxStar_val⟩ :=
    exists_dual_vector ℝ x (by rw [hx_norm]; exact one_ne_zero)
  have hxStar_x : xStar x = 1 := by simpa [hx_norm] using hxStar_val
  have hxStar_sph : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 :=
    mem_sphere_zero_iff_norm.mpr hxStar_norm
  refine le_antisymm ?_ (pointDaugavetConstant_nonneg x)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hlur⟩ := NormedSpace.exists_forall_closedBall_norm_add_le_two_sub hx_norm hε
  obtain ⟨y₀, hy₀, -⟩ := PaperLib.NormedSpace.exists_mem_slice_norm_eq_one hxStar_sph hδ
  have hsup_le : sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) ≤ ε := by
    refine csSup_le ⟨‖x - y₀‖, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    by_contra hgt
    push Not at hgt
    have hsum_le : ‖x + y‖ ≤ 2 - δ := hlur hy.1 hgt.le
    have hsum_gt : 2 - δ < ‖x + y‖ := by
      calc
        2 - δ < 1 + xStar y := by linarith [hy.2]
        _ = xStar (x + y) := by rw [map_add, hxStar_x]
        _ ≤ ‖xStar (x + y)‖ := Real.le_norm_self _
        _ ≤ ‖xStar‖ * ‖x + y‖ := xStar.le_opNorm (x + y)
        _ = ‖x + y‖ := by rw [hxStar_norm, one_mul]
    linarith
  have hdc_le : pointDaugavetConstant x ≤
      sSup ((fun y ↦ ‖x - y‖) '' PaperLib.NormedSpace.slice xStar δ) := by
    refine csInf_le ⟨0, ?_⟩ ⟨xStar, hxStar_sph, δ, hδ, rfl⟩
    rintro _ ⟨yStar, hyStar, γ, hγ, rfl⟩
    exact sSup_norm_sub_slice_nonneg x hyStar hγ
  exact hdc_le.trans hsup_le

end ChoiJung

end Daugavet

end
