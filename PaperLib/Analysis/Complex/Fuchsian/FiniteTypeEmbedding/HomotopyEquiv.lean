/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Gluing
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Radial Homeomorphism and Homotopy Equivalence for Glued Fuchsian Surfaces

Building on `PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Gluing`, this file
constructs an explicit piecewise-linear radial stretching isotopy on each funnel collar
`{w : FunnelPuncturedDisc D j | ‖w‖ ≤ r₀ j}` (`r₀ j = (1 + R_j) / 2`) fixing the exterior
pointwise. This yields:

1. An explicit homeomorphism `Fuchsian.gluedHomeomorph : GluedSurface Γ D ≃ₜ orbitRel.Quotient Γ ℍ`.
2. An explicit homotopy equivalence
   `Fuchsian.gluedHomotopyEquiv :`
   `ContinuousMap.HomotopyEquiv (orbitRel.Quotient Γ ℍ) (GluedSurface Γ D)`
   whose forward map is the holomorphic open embedding `Fuchsian.gluedIncl D`.

## Main declarations

* `Fuchsian.funnelCollarRadius` — collar cut-off radius `(1 + R_j) / 2 ∈ (1, R_j)`.
* `Fuchsian.gluedHomeomorph` — explicit radial homeomorphism `GluedSurface Γ D ≃ₜ Γ \ ℍ`.
* `Fuchsian.gluedHomotopyEquiv` — explicit homotopy equivalence `Γ \ ℍ ≃ₕ GluedSurface Γ D`
  extending `gluedIncl D`.

## Source correspondence

* The holomorphic embedding `Γ \ ℍ ↪ S_∞` is a homotopy equivalence (in fact isotopic to a
  homeomorphism).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups NNReal UpperHalfPlane

namespace Fuchsian

variable {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ)

/-- Collar radius `r₀ j = (1 + R_j) / 2 ∈ (1, R_j)` outside which the radial homeomorphism fixes
points of `GluedSurface Γ D` pointwise. -/
def funnelCollarRadius (j : Fin D.numFunnels) : ℝ :=
  (1 + D.funnelOuterRadius j) / 2

/-- Definitional unfolding of `funnelCollarRadius`. -/
theorem funnelCollarRadius_def (j : Fin D.numFunnels) :
    funnelCollarRadius D j = (1 + D.funnelOuterRadius j) / 2 := rfl

theorem one_lt_funnelCollarRadius (j : Fin D.numFunnels) : 1 < funnelCollarRadius D j := by
  rw [funnelCollarRadius_def]; linarith [D.one_lt_funnelOuterRadius j]

theorem funnelCollarRadius_lt_outer (j : Fin D.numFunnels) :
    funnelCollarRadius D j < D.funnelOuterRadius j := by
  rw [funnelCollarRadius_def]; linarith [D.one_lt_funnelOuterRadius j]

/-- Piecewise-linear radial map stretching `(0, r₀]` onto `(1, r₀]` and fixing `[r₀, ∞)`. -/
def radialStretch (r₀ r : ℝ) : ℝ :=
  if r ≤ r₀ then 1 + (r₀ - 1) / r₀ * r else r

/-- Definitional unfolding of `radialStretch`. -/
theorem radialStretch_def (r₀ r : ℝ) :
    radialStretch r₀ r = if r ≤ r₀ then 1 + (r₀ - 1) / r₀ * r else r := rfl

/-- Piecewise-linear inverse shrinking `(1, r₀]` onto `(0, r₀]` and fixing `[r₀, ∞)`. -/
def radialShrink (r₀ r : ℝ) : ℝ :=
  if r ≤ r₀ then (r - 1) * r₀ / (r₀ - 1) else r

/-- Definitional unfolding of `radialShrink`. -/
theorem radialShrink_def (r₀ r : ℝ) :
    radialShrink r₀ r = if r ≤ r₀ then (r - 1) * r₀ / (r₀ - 1) else r := rfl

theorem continuous_radialStretch {r₀ : ℝ} (hr₀ : 1 < r₀) : Continuous (radialStretch r₀) := by
  have h0 : r₀ ≠ 0 := (zero_lt_one.trans hr₀).ne'
  refine continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_id
    fun r hr ↦ ?_
  rw [hr]; field_simp; ring

theorem continuous_radialShrink {r₀ : ℝ} (hr₀ : 1 < r₀) : Continuous (radialShrink r₀) := by
  have h1 : r₀ - 1 ≠ 0 := (sub_pos.mpr hr₀).ne'
  refine continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_id
    fun r hr ↦ ?_
  rw [hr]; field_simp

theorem radialStretch_bounds {r₀ R r : ℝ} (hr₀ : 1 < r₀) (hR : r₀ < R)
    (hpos : 0 < r) (hlt : r < R) : 1 < radialStretch r₀ r ∧ radialStretch r₀ r < R := by
  rw [radialStretch_def]
  split_ifs with h
  · have hslope : 0 < (r₀ - 1) / r₀ := div_pos (sub_pos.mpr hr₀) (zero_lt_one.trans hr₀)
    have hle : (r₀ - 1) / r₀ * r ≤ r₀ - 1 := by
      calc (r₀ - 1) / r₀ * r ≤ (r₀ - 1) / r₀ * r₀ := mul_le_mul_of_nonneg_left h hslope.le
        _ = r₀ - 1 := div_mul_cancel₀ _ (zero_lt_one.trans hr₀).ne'
    exact ⟨by nlinarith, by linarith⟩
  · exact ⟨hr₀.trans (lt_of_not_ge h), hlt⟩

theorem radialShrink_bounds {r₀ R r : ℝ} (hr₀ : 1 < r₀) (hR : r₀ < R)
    (h1 : 1 < r) (hlt : r < R) : 0 < radialShrink r₀ r ∧ radialShrink r₀ r < R := by
  rw [radialShrink_def]
  split_ifs with h
  · have hpos : 0 < (r - 1) * r₀ / (r₀ - 1) :=
      div_pos (mul_pos (sub_pos.mpr h1) (zero_lt_one.trans hr₀)) (sub_pos.mpr hr₀)
    have hle : (r - 1) * r₀ / (r₀ - 1) ≤ r₀ := by
      rw [div_le_iff₀ (sub_pos.mpr hr₀)]; nlinarith [zero_lt_one.trans hr₀]
    exact ⟨hpos, hle.trans_lt hR⟩
  · exact ⟨(zero_lt_one.trans hr₀).trans (lt_of_not_ge h), hlt⟩

theorem radialShrink_radialStretch {r₀ r : ℝ} (hr₀ : 1 < r₀) :
    radialShrink r₀ (radialStretch r₀ r) = r := by
  have h0 : r₀ ≠ 0 := (zero_lt_one.trans hr₀).ne'
  have h1 : r₀ - 1 ≠ 0 := (sub_pos.mpr hr₀).ne'
  rw [radialStretch_def, radialShrink_def]
  by_cases hA : r ≤ r₀
  · rw [ite_eq_left hA]
    have hslope : 0 < (r₀ - 1) / r₀ := div_pos (sub_pos.mpr hr₀) (zero_lt_one.trans hr₀)
    have hle : 1 + (r₀ - 1) / r₀ * r ≤ r₀ := by
      have : (r₀ - 1) / r₀ * r ≤ r₀ - 1 := by
        calc (r₀ - 1) / r₀ * r ≤ (r₀ - 1) / r₀ * r₀ := mul_le_mul_of_nonneg_left hA hslope.le
          _ = r₀ - 1 := div_mul_cancel₀ _ h0
      linarith
    rw [ite_eq_left hle]; field_simp; ring
  · rw [ite_eq_right hA, ite_eq_right hA]

theorem radialStretch_radialShrink {r₀ r : ℝ} (hr₀ : 1 < r₀) :
    radialStretch r₀ (radialShrink r₀ r) = r := by
  have h0 : r₀ ≠ 0 := (zero_lt_one.trans hr₀).ne'
  have h1' : r₀ - 1 ≠ 0 := (sub_pos.mpr hr₀).ne'
  rw [radialShrink_def, radialStretch_def]
  by_cases hA : r ≤ r₀
  · rw [ite_eq_left hA]
    have hle : (r - 1) * r₀ / (r₀ - 1) ≤ r₀ := by
      rw [div_le_iff₀ (sub_pos.mpr hr₀)]; nlinarith [zero_lt_one.trans hr₀]
    rw [ite_eq_left hle]; field_simp; ring
  · rw [ite_eq_right hA, ite_eq_right hA]

/-- Linear radial isotopy on `FunnelPuncturedDisc D j` from `id` (`t = 0`) to `radialStretch`
(`t = 1`). -/
def patchRadialHomotopy (j : Fin D.numFunnels) (t : unitInterval)
    (w : FunnelPuncturedDisc D j) : FunnelPuncturedDisc D j :=
  let s : ℝ := (1 - (t : ℝ)) * ‖w.1‖ + (t : ℝ) * radialStretch (funnelCollarRadius D j) ‖w.1‖
  ⟨((s / ‖w.1‖ : ℝ) : ℂ) * w.1, by
    have hst := radialStretch_bounds (one_lt_funnelCollarRadius D j)
      (funnelCollarRadius_lt_outer D j) w.2.1 w.2.2
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
      · simp [s, ← ht0, w.2.1]
      · nlinarith [t.2.2, zero_lt_one.trans hst.1, w.2.1]
    have hs_lt : s < D.funnelOuterRadius j := by
      rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
      · simp [s, ← ht0, w.2.2]
      · nlinarith [t.2.2, hst.2, w.2.2]
    rw [mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hs_pos.le w.2.1.le), div_mul_cancel₀ _ w.2.1.ne']
    exact ⟨hs_pos, hs_lt⟩⟩

/-- Definitional unfolding of `patchRadialHomotopy`. -/
theorem patchRadialHomotopy_val (j : Fin D.numFunnels) (t : unitInterval)
    (w : FunnelPuncturedDisc D j) :
    (patchRadialHomotopy D j t w : ℂ) =
      ((((1 - (t : ℝ)) * ‖w.1‖ + (t : ℝ) * radialStretch (funnelCollarRadius D j) ‖w.1‖) /
        ‖w.1‖ : ℝ) : ℂ) * w.1 := rfl

theorem norm_patchRadialHomotopy (j : Fin D.numFunnels) (t : unitInterval)
    (w : FunnelPuncturedDisc D j) :
    ‖(patchRadialHomotopy D j t w).1‖ =
      (1 - (t : ℝ)) * ‖w.1‖ + (t : ℝ) * radialStretch (funnelCollarRadius D j) ‖w.1‖ := by
  have hst := radialStretch_bounds (one_lt_funnelCollarRadius D j)
    (funnelCollarRadius_lt_outer D j) w.2.1 w.2.2
  have hs_pos : 0 < (1 - (t : ℝ)) * ‖w.1‖ +
      (t : ℝ) * radialStretch (funnelCollarRadius D j) ‖w.1‖ := by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · simp [← ht0, w.2.1]
    · nlinarith [t.2.2, zero_lt_one.trans hst.1, w.2.1]
  rw [patchRadialHomotopy_val, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hs_pos.le w.2.1.le), div_mul_cancel₀ _ w.2.1.ne']

theorem continuous_patchRadialHomotopy (j : Fin D.numFunnels) :
    Continuous (fun p : unitInterval × FunnelPuncturedDisc D j ↦
      patchRadialHomotopy D j p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hnorm : Continuous (fun p : unitInterval × FunnelPuncturedDisc D j ↦ ‖p.2.1‖) :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  have hstretch := (continuous_radialStretch (one_lt_funnelCollarRadius D j)).comp hnorm
  have ht : Continuous (fun p : unitInterval × FunnelPuncturedDisc D j ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (Complex.continuous_ofReal.comp
    ((((continuous_const.sub ht).mul hnorm).add (ht.mul hstretch)).div hnorm
      (fun p ↦ p.2.2.1.ne'))).mul (continuous_subtype_val.comp continuous_snd)

@[simp]
theorem patchRadialHomotopy_zero (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j) :
    patchRadialHomotopy D j 0 w = w := by
  ext
  rw [patchRadialHomotopy_val]
  simp [div_self w.2.1.ne']

theorem patchRadialHomotopy_of_collar_le (j : Fin D.numFunnels) (t : unitInterval)
    {w : FunnelPuncturedDisc D j} (hw : funnelCollarRadius D j ≤ ‖w.1‖) :
    patchRadialHomotopy D j t w = w := by
  have hst : radialStretch (funnelCollarRadius D j) ‖w.1‖ = ‖w.1‖ := by
    rw [radialStretch_def]
    split_ifs with h
    · have h0 : funnelCollarRadius D j ≠ 0 :=
        (zero_lt_one.trans (one_lt_funnelCollarRadius D j)).ne'
      rw [le_antisymm h hw]; field_simp; ring
    · rfl
  ext
  rw [patchRadialHomotopy_val, hst]
  have hlin : (1 - (t : ℝ)) * ‖w.1‖ + (t : ℝ) * ‖w.1‖ = ‖w.1‖ := by ring
  rw [hlin, div_self w.2.1.ne', Complex.ofReal_one, one_mul]

/-- Radial shrinking inverse on the annulus `{w : FunnelPuncturedDisc D j | 1 < ‖w.1‖}`. -/
def patchRadialShrink (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j)
    (hw1 : 1 < ‖w.1‖) : FunnelPuncturedDisc D j :=
  ⟨((radialShrink (funnelCollarRadius D j) ‖w.1‖ / ‖w.1‖ : ℝ) : ℂ) * w.1, by
    have hsh := radialShrink_bounds (one_lt_funnelCollarRadius D j)
      (funnelCollarRadius_lt_outer D j) hw1 w.2.2
    rw [mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hsh.1.le w.2.1.le), div_mul_cancel₀ _ w.2.1.ne']
    exact hsh⟩

/-- Definitional unfolding of `patchRadialShrink`. -/
theorem patchRadialShrink_val (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j)
    (hw1 : 1 < ‖w.1‖) :
    (patchRadialShrink D j w hw1 : ℂ) =
      ((radialShrink (funnelCollarRadius D j) ‖w.1‖ / ‖w.1‖ : ℝ) : ℂ) * w.1 := rfl

theorem norm_patchRadialShrink (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j)
    (hw1 : 1 < ‖w.1‖) :
    ‖(patchRadialShrink D j w hw1).1‖ = radialShrink (funnelCollarRadius D j) ‖w.1‖ := by
  have hsh := radialShrink_bounds (one_lt_funnelCollarRadius D j)
    (funnelCollarRadius_lt_outer D j) hw1 w.2.2
  rw [patchRadialShrink_val, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hsh.1.le w.2.1.le), div_mul_cancel₀ _ w.2.1.ne']

theorem patchRadialHomotopy_one_shrink (j : Fin D.numFunnels)
    (w : FunnelPuncturedDisc D j) (hw1 : 1 < ‖w.1‖) :
    patchRadialHomotopy D j 1 (patchRadialShrink D j w hw1) = w := by
  have hsh := radialShrink_bounds (one_lt_funnelCollarRadius D j)
    (funnelCollarRadius_lt_outer D j) hw1 w.2.2
  ext
  rw [patchRadialHomotopy_val, norm_patchRadialShrink D j w hw1,
    radialStretch_radialShrink (one_lt_funnelCollarRadius D j),
    patchRadialShrink_val]
  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  have hsh_ne : (radialShrink (funnelCollarRadius D j) ‖w.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsh.1.ne'
  have hw_ne : (‖w.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.2.1.ne'
  push_cast; field_simp

theorem patchRadialShrink_homotopy_one (j : Fin D.numFunnels)
    (w : FunnelPuncturedDisc D j) (hw1 : 1 < ‖(patchRadialHomotopy D j 1 w).1‖) :
    patchRadialShrink D j (patchRadialHomotopy D j 1 w) hw1 = w := by
  have hst := radialStretch_bounds (one_lt_funnelCollarRadius D j)
    (funnelCollarRadius_lt_outer D j) w.2.1 w.2.2
  have hnorm : ‖(patchRadialHomotopy D j 1 w).1‖ =
      radialStretch (funnelCollarRadius D j) ‖w.1‖ := by
    simpa using norm_patchRadialHomotopy D j 1 w
  ext
  rw [patchRadialShrink_val, hnorm,
    radialShrink_radialStretch (one_lt_funnelCollarRadius D j),
    patchRadialHomotopy_val]
  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  have hst_ne : (radialStretch (funnelCollarRadius D j) ‖w.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hst.1).ne'
  have hw_ne : (‖w.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.2.1.ne'
  push_cast; field_simp

/-- The radial homotopy `unitInterval × GluedSurface Γ D → GluedSurface Γ D` pushing each funnel
collar radially outward from `id` (`t = 0`) into `range (gluedIncl D)` (`t = 1`). -/
def gluedRadialHomotopyFun (t : unitInterval) (x : GluedSurface Γ D) :
    GluedSurface Γ D :=
  @dite _ (∃ j w, funnelPatch D j w = x) (Classical.propDecidable _)
    (fun h ↦ funnelPatch D h.choose (patchRadialHomotopy D h.choose t h.choose_spec.choose))
    (fun _ ↦ x)

/-- Definitional unfolding of `gluedRadialHomotopyFun`. -/
theorem gluedRadialHomotopyFun_def (t : unitInterval) (x : GluedSurface Γ D) :
    gluedRadialHomotopyFun D t x =
      @dite _ (∃ j w, funnelPatch D j w = x) (Classical.propDecidable _)
        (fun h ↦ funnelPatch D h.choose (patchRadialHomotopy D h.choose t h.choose_spec.choose))
        (fun _ ↦ x) := rfl

theorem funnelPatch_eq_congr {α : Type*}
    (F : ∀ j : Fin D.numFunnels, FunnelPuncturedDisc D j → α)
    {j₁ j₂ : Fin D.numFunnels}
    {w₁ : FunnelPuncturedDisc D j₁} {w₂ : FunnelPuncturedDisc D j₂}
    (h : funnelPatch D j₁ w₁ = funnelPatch D j₂ w₂) :
    F j₁ w₁ = F j₂ w₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_range_funnelPatch D hne) ⟨w₁, rfl⟩ ⟨w₂, h.symm⟩
  subst hj
  rw [funnelPatch_injective D j₁ h]

theorem gluedRadialHomotopyFun_funnelPatch (t : unitInterval) (j : Fin D.numFunnels)
    (w : FunnelPuncturedDisc D j) :
    gluedRadialHomotopyFun D t (funnelPatch D j w) =
      funnelPatch D j (patchRadialHomotopy D j t w) := by
  classical
  have h : ∃ j' w', funnelPatch D j' w' = funnelPatch D j w := ⟨j, w, rfl⟩
  rw [gluedRadialHomotopyFun_def, dite_eq_left h]
  exact funnelPatch_eq_congr D (fun j' w' ↦ funnelPatch D j' (patchRadialHomotopy D j' t w'))
    h.choose_spec.choose_spec

theorem gluedRadialHomotopyFun_eq_self_of_not_mem_collar (t : unitInterval)
    {x : GluedSurface Γ D}
    (hx : ∀ j : Fin D.numFunnels,
      x ∉ funnelPatch D j '' {w : FunnelPuncturedDisc D j | ‖w.1‖ ≤ funnelCollarRadius D j}) :
    gluedRadialHomotopyFun D t x = x := by
  classical
  by_cases h : ∃ j w, funnelPatch D j w = x
  · obtain ⟨j, w, rfl⟩ := h
    rw [gluedRadialHomotopyFun_funnelPatch]
    have hgt : funnelCollarRadius D j < ‖w.1‖ := by
      by_contra hle; rw [not_lt] at hle; exact hx j ⟨w, hle, rfl⟩
    rw [patchRadialHomotopy_of_collar_le D j t hgt.le]
  · rw [gluedRadialHomotopyFun_def, dite_eq_right h]

theorem continuous_gluedRadialHomotopyFun [DiscreteTopology Γ] :
    Continuous (fun p : unitInterval × GluedSurface Γ D ↦ gluedRadialHomotopyFun D p.1 p.2) := by
  let U_out : Set (GluedSurface Γ D) :=
    (⋃ j : Fin D.numFunnels,
      funnelPatch D j '' {w : FunnelPuncturedDisc D j | ‖w.1‖ ≤ funnelCollarRadius D j})ᶜ
  have hU_out_open : IsOpen U_out :=
    (isClosed_iUnion_of_finite (fun j ↦ isClosed_funnelSubcollar D j
      (one_lt_funnelCollarRadius D j) (funnelCollarRadius_lt_outer D j))).isOpen_compl
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, x₀⟩
  by_cases hx : ∃ j w, funnelPatch D j w = x₀
  · obtain ⟨j, w₀, rfl⟩ := hx
    have hopen : IsOpen (Set.univ ×ˢ Set.range (funnelPatch D j) :
        Set (unitInterval × GluedSurface Γ D)) :=
      isOpen_univ.prod (isOpenEmbedding_funnelPatch D j).isOpen_range
    have hcont_on : ContinuousOn
        (fun p : unitInterval × GluedSurface Γ D ↦ gluedRadialHomotopyFun D p.1 p.2)
        (Set.univ ×ˢ Set.range (funnelPatch D j)) := by
      have hprod_emb : IsOpenEmbedding
          (Prod.map (id : unitInterval → unitInterval) (funnelPatch D j)) :=
        IsOpenEmbedding.id.prodMap (isOpenEmbedding_funnelPatch D j)
      have hcont_sub : Continuous
          ((Set.range (Prod.map (id : unitInterval → unitInterval) (funnelPatch D j))).domRestrict
            (fun p : unitInterval × GluedSurface Γ D ↦ gluedRadialHomotopyFun D p.1 p.2)) := by
        let e := hprod_emb.isEmbedding.toHomeomorph
        have heq :
            ((Set.range (Prod.map (id : unitInterval → unitInterval) (funnelPatch D j))).domRestrict
              (fun p : unitInterval × GluedSurface Γ D ↦ gluedRadialHomotopyFun D p.1 p.2)) =
            (fun q : unitInterval × FunnelPuncturedDisc D j ↦
              funnelPatch D j (patchRadialHomotopy D j q.1 q.2)) ∘ e.symm := by
          funext y
          rcases y with ⟨p, q, hpq⟩
          have hsymm : e.symm ⟨p, q, hpq⟩ = q := by
            apply e.injective
            simp only [Homeomorph.apply_symm_apply]
            exact Subtype.ext hpq.symm
          rw [Set.domRestrict_apply, Function.comp_apply, hsymm]
          dsimp only
          rw [← hpq]
          exact gluedRadialHomotopyFun_funnelPatch D q.1 j q.2
        rw [heq]
        exact ((continuous_funnelPatch D j).comp (continuous_patchRadialHomotopy D j)).comp
          e.symm.continuous
      have hrange : Set.range (Prod.map (id : unitInterval → unitInterval) (funnelPatch D j)) =
          Set.univ ×ˢ Set.range (funnelPatch D j) := by
        ext ⟨t, x⟩; simp
      rw [← hrange]
      exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
    exact hcont_on.continuousAt (hopen.mem_nhds ⟨trivial, Set.mem_range_self w₀⟩)
  · have hx_out : x₀ ∈ U_out := by
      simp only [U_out, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rintro j ⟨w, -, hw⟩; exact hx ⟨j, w, hw⟩
    refine continuousAt_snd.congr ?_
    filter_upwards [(isOpen_univ.prod hU_out_open).mem_nhds ⟨trivial, hx_out⟩] with p hp
    have hp_out := hp.2
    simp only [U_out, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hp_out
    exact (gluedRadialHomotopyFun_eq_self_of_not_mem_collar D p.1 hp_out).symm

theorem gluedRadialHomotopyFun_one_mem_range_gluedIncl (x : GluedSurface Γ D) :
    gluedRadialHomotopyFun D 1 x ∈ Set.range (gluedIncl D) := by
  by_cases h : ∃ j w, funnelPatch D j w = x
  · obtain ⟨j, w, rfl⟩ := h
    rw [gluedRadialHomotopyFun_funnelPatch]
    have hst := radialStretch_bounds (one_lt_funnelCollarRadius D j)
      (funnelCollarRadius_lt_outer D j) w.2.1 w.2.2
    rw [funnelPatch_of_one_lt_norm D j _ (by simpa [norm_patchRadialHomotopy] using hst.1)]
    exact Set.mem_range_self _
  · rcases gluedIncl_or_funnelPatch_cover D x with ⟨p, rfl⟩ | ⟨j, w, hw⟩
    · rw [gluedRadialHomotopyFun_def, dite_eq_right h]; exact Set.mem_range_self p
    · exact (h ⟨j, w, hw⟩).elim

/-- Explicit radial homeomorphism `GluedSurface Γ D ≃ₜ orbitRel.Quotient Γ ℍ` stretching each
punctured disc `{0 < ‖w‖ < R_j}` onto the funnel annulus `{1 < ‖w‖ < R_j}` while fixing the
complement of the collars pointwise. -/
def gluedHomeomorph [DiscreteTopology Γ] :
    GluedSurface Γ D ≃ₜ orbitRel.Quotient Γ ℍ := by
  classical
  let toFun : GluedSurface Γ D → orbitRel.Quotient Γ ℍ := fun x ↦
    (gluedRadialHomotopyFun_one_mem_range_gluedIncl D x).choose
  have htoFun_spec : ∀ x, gluedIncl D (toFun x) = gluedRadialHomotopyFun D 1 x := fun x ↦
    (gluedRadialHomotopyFun_one_mem_range_gluedIncl D x).choose_spec
  let invFun : orbitRel.Quotient Γ ℍ → GluedSurface Γ D := fun p ↦
    if h : ∃ j w, funnelPatch D j w = gluedIncl D p then
      let j := h.choose
      let w := h.choose_spec.choose
      have hw1 : 1 < ‖w.1‖ := by
        have : w ∈ funnelPatch D j ⁻¹' Set.range (gluedIncl D) :=
          ⟨p, h.choose_spec.choose_spec.symm⟩
        rwa [funnelPatch_preimage_range_gluedIncl] at this
      funnelPatch D j (patchRadialShrink D j w hw1)
    else gluedIncl D p
  have hinv_funnel : ∀ (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j) (hw1 : 1 < ‖w.1‖),
      invFun (funnelAnnulusToQuotient D j w.1 hw1 w.2.2) =
        funnelPatch D j (patchRadialShrink D j w hw1) := by
    intro j w hw1
    have h : ∃ j' w',
        funnelPatch D j' w' = gluedIncl D (funnelAnnulusToQuotient D j w.1 hw1 w.2.2) :=
      ⟨j, w, funnelPatch_of_one_lt_norm D j w hw1⟩
    simp only [invFun, dite_eq_left h]
    have heq := funnelPatch_eq_congr D
      (fun j' w' ↦ if h1 : 1 < ‖w'.1‖ then funnelPatch D j' (patchRadialShrink D j' w' h1)
        else funnelPatch D j' w')
      (h.choose_spec.choose_spec.trans (funnelPatch_of_one_lt_norm D j w hw1).symm)
    have h1c : 1 < ‖h.choose_spec.choose.1‖ := by
      have : h.choose_spec.choose ∈ funnelPatch D h.choose ⁻¹' Set.range (gluedIncl D) :=
        ⟨funnelAnnulusToQuotient D j w.1 hw1 w.2.2, h.choose_spec.choose_spec.symm⟩
      rwa [funnelPatch_preimage_range_gluedIncl] at this
    simpa only [dite_eq_left h1c, dite_eq_left hw1] using heq
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases h : ∃ j w, funnelPatch D j w = x
    · obtain ⟨j, w, rfl⟩ := h
      have hst := radialStretch_bounds (one_lt_funnelCollarRadius D j)
        (funnelCollarRadius_lt_outer D j) w.2.1 w.2.2
      have h1 : 1 < ‖(patchRadialHomotopy D j 1 w).1‖ := by
        simpa [norm_patchRadialHomotopy] using hst.1
      have hto : toFun (funnelPatch D j w) =
          funnelAnnulusToQuotient D j (patchRadialHomotopy D j 1 w).1 h1
            (patchRadialHomotopy D j 1 w).2.2 := by
        apply gluedIncl_injective D
        rw [htoFun_spec, gluedRadialHomotopyFun_funnelPatch, funnelPatch_of_one_lt_norm D j _ h1]
        rfl
      rw [hto, hinv_funnel, patchRadialShrink_homotopy_one]
    · rcases gluedIncl_or_funnelPatch_cover D x with ⟨p, rfl⟩ | ⟨j, w, hw⟩
      · have hto : toFun (gluedIncl D p) = p :=
          gluedIncl_injective D (by rw [htoFun_spec, gluedRadialHomotopyFun_def, dite_eq_right h])
        rw [hto]; simp only [invFun, dite_eq_right h]
      · exact (h ⟨j, w, hw⟩).elim
  have hright : Function.RightInverse invFun toFun := by
    intro p
    apply gluedIncl_injective D
    rw [htoFun_spec]
    by_cases h : ∃ j w, funnelPatch D j w = gluedIncl D p
    · obtain ⟨j, w, hw⟩ := h
      have hw1 : 1 < ‖w.1‖ := by
        have : w ∈ funnelPatch D j ⁻¹' Set.range (gluedIncl D) := ⟨p, hw.symm⟩
        rwa [funnelPatch_preimage_range_gluedIncl] at this
      have hp_eq : p = funnelAnnulusToQuotient D j w.1 hw1 w.2.2 :=
        gluedIncl_injective D (by rw [← hw, funnelPatch_of_one_lt_norm D j w hw1, gluedIncl_def])
      rw [hp_eq, hinv_funnel, gluedRadialHomotopyFun_funnelPatch,
        patchRadialHomotopy_one_shrink, ← hp_eq, hw]
    · simp only [invFun, dite_eq_right h]
      rw [gluedRadialHomotopyFun_def, dite_eq_right h]
  have hto_cont : Continuous toFun := by
    rw [(isOpenEmbedding_gluedIncl D).isInducing.continuous_iff]
    rw [show gluedIncl D ∘ toFun = fun x ↦ gluedRadialHomotopyFun D 1 x from funext htoFun_spec]
    exact (continuous_gluedRadialHomotopyFun D).comp (continuous_const.prodMk continuous_id)
  have hinv_cont : Continuous invFun := by
    let U_out : Set (orbitRel.Quotient Γ ℍ) :=
      gluedIncl D ⁻¹' (⋃ j : Fin D.numFunnels,
        funnelPatch D j '' {w : FunnelPuncturedDisc D j | ‖w.1‖ ≤ funnelCollarRadius D j})ᶜ
    have hU_out_open : IsOpen U_out :=
      (isClosed_iUnion_of_finite (fun j ↦ isClosed_funnelSubcollar D j
        (one_lt_funnelCollarRadius D j) (funnelCollarRadius_lt_outer D j))).isOpen_compl.preimage
        (continuous_gluedIncl D)
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases h : ∃ j w, funnelPatch D j w = gluedIncl D p₀
    · obtain ⟨j, w₀, hw₀⟩ := h
      have hU_open : IsOpen (gluedIncl D ⁻¹' Set.range (funnelPatch D j)) :=
        (isOpenEmbedding_funnelPatch D j).isOpen_range.preimage (continuous_gluedIncl D)
      let φ : OpenPartialHomeomorph (GluedSurface Γ D) (FunnelPuncturedDisc D j) :=
        ((isOpenEmbedding_funnelPatch D j).toOpenPartialHomeomorph _).symm
      have hφp₀ : φ (gluedIncl D p₀) = w₀ := by
        rw [← hw₀]; exact (isOpenEmbedding_funnelPatch D j).toOpenPartialHomeomorph_left_inv _
      have hφ_cont : ContinuousAt (fun p ↦ φ (gluedIncl D p)) p₀ :=
        (φ.continuousAt (by simp [φ, ← hw₀])).comp (continuous_gluedIncl D).continuousAt
      have hshrink_cont : ContinuousAt
          (fun w : FunnelPuncturedDisc D j ↦
            ((radialShrink (funnelCollarRadius D j) ‖w.1‖ / ‖w.1‖ : ℝ) : ℂ) * w.1)
          (φ (gluedIncl D p₀)) := by
        have hnorm : ContinuousAt (fun w : FunnelPuncturedDisc D j ↦ ‖w.1‖)
            (φ (gluedIncl D p₀)) :=
          continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt
        have hsh :=
          (continuous_radialShrink (one_lt_funnelCollarRadius D j)).continuousAt.comp hnorm
        exact (Complex.continuous_ofReal.continuousAt.comp
          (hsh.div hnorm (φ (gluedIncl D p₀)).2.1.ne')).mul continuous_subtype_val.continuousAt
      have hval_cont : ContinuousAt (fun p ↦
          ((radialShrink (funnelCollarRadius D j) ‖(φ (gluedIncl D p)).1‖ /
            ‖(φ (gluedIncl D p)).1‖ : ℝ) : ℂ) * (φ (gluedIncl D p)).1) p₀ :=
        ContinuousAt.comp (g := fun w : FunnelPuncturedDisc D j ↦
          ((radialShrink (funnelCollarRadius D j) ‖w.1‖ / ‖w.1‖ : ℝ) : ℂ) * w.1)
          (f := fun p ↦ φ (gluedIncl D p)) hshrink_cont hφ_cont
      let gP : orbitRel.Quotient Γ ℍ → FunnelPuncturedDisc D j := fun p ↦
        if hp : p ∈ gluedIncl D ⁻¹' Set.range (funnelPatch D j) then
          let w := φ (gluedIncl D p)
          have hw1 : 1 < ‖w.1‖ := by
            obtain ⟨u, hu⟩ := hp
            have hφu : w = u := by
              dsimp only [w]; rw [← hu]
              exact (isOpenEmbedding_funnelPatch D j).toOpenPartialHomeomorph_left_inv _
            have : u ∈ funnelPatch D j ⁻¹' Set.range (gluedIncl D) := ⟨p, hu.symm⟩
            rw [funnelPatch_preimage_range_gluedIncl] at this; rwa [hφu]
          patchRadialShrink D j w hw1
        else w₀
      have hcont_P : ContinuousAt gP p₀ := by
        rw [(isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal.isInducing.continuousAt_iff]
        refine hval_cont.congr ?_
        filter_upwards [hU_open.mem_nhds ⟨w₀, hw₀⟩] with p hp
        simp only [Function.comp_apply, gP, dite_eq_left hp, patchRadialShrink_val]
      refine ((continuous_funnelPatch D j).continuousAt.comp hcont_P).congr ?_
      filter_upwards [hU_open.mem_nhds ⟨w₀, hw₀⟩] with p hp
      obtain ⟨w, hw⟩ := hp
      have hφw : φ (gluedIncl D p) = w := by
        rw [← hw]; exact (isOpenEmbedding_funnelPatch D j).toOpenPartialHomeomorph_left_inv _
      have hw1 : 1 < ‖w.1‖ := by
        have : w ∈ funnelPatch D j ⁻¹' Set.range (gluedIncl D) := ⟨p, hw.symm⟩
        rwa [funnelPatch_preimage_range_gluedIncl] at this
      have hp_eq : p = funnelAnnulusToQuotient D j w.1 hw1 w.2.2 :=
        gluedIncl_injective D (by rw [← hw, funnelPatch_of_one_lt_norm D j w hw1, gluedIncl_def])
      have hgp : gP p = patchRadialShrink D j w hw1 := by
        have hmem : p ∈ gluedIncl D ⁻¹' Set.range (funnelPatch D j) := ⟨w, hw⟩
        ext
        simp only [gP, dite_eq_left hmem, patchRadialShrink_val]
        rw [hφw]
      rw [Function.comp_apply, hgp, hp_eq, hinv_funnel]
    · have hp₀_out : p₀ ∈ U_out := by
        simp only [U_out, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        rintro j ⟨w, -, hw⟩; exact h ⟨j, w, hw⟩
      refine (continuous_gluedIncl D).continuousAt.congr ?_
      filter_upwards [hU_out_open.mem_nhds hp₀_out] with p hp
      by_cases h' : ∃ j w, funnelPatch D j w = gluedIncl D p
      · obtain ⟨j, w, hw⟩ := h'
        have hgt : funnelCollarRadius D j < ‖w.1‖ := by
          by_contra hle; rw [not_lt] at hle
          simp only [U_out, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hp
          exact hp j ⟨w, hle, hw⟩
        have hw1 : 1 < ‖w.1‖ := (one_lt_funnelCollarRadius D j).trans hgt
        have hp_eq : p = funnelAnnulusToQuotient D j w.1 hw1 w.2.2 :=
          gluedIncl_injective D (by rw [← hw, funnelPatch_of_one_lt_norm D j w hw1, gluedIncl_def])
        rw [hp_eq, hinv_funnel, ← hp_eq, ← hw]
        congr 1; ext
        rw [patchRadialShrink_val, radialShrink_def, ite_eq_right (not_le_of_gt hgt),
          div_self w.2.1.ne', Complex.ofReal_one, one_mul]
      · simp only [invFun, dite_eq_right h']
  exact {
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hto_cont
    continuous_invFun := hinv_cont }

theorem gluedIncl_gluedHomeomorph [DiscreteTopology Γ] (x : GluedSurface Γ D) :
    gluedIncl D (gluedHomeomorph D x) = gluedRadialHomotopyFun D 1 x := by
  change gluedIncl D (gluedRadialHomotopyFun_one_mem_range_gluedIncl D x).choose = _
  exact (gluedRadialHomotopyFun_one_mem_range_gluedIncl D x).choose_spec

/-- Explicit homotopy equivalence `orbitRel.Quotient Γ ℍ ≃ₕ GluedSurface Γ D` whose forward map
is `gluedIncl D` and whose homotopy inverse is `gluedHomeomorph D`. -/
def gluedHomotopyEquiv [DiscreteTopology Γ] :
    ContinuousMap.HomotopyEquiv (orbitRel.Quotient Γ ℍ) (GluedSurface Γ D) where
  toFun := ⟨gluedIncl D, continuous_gluedIncl D⟩
  invFun := ⟨gluedHomeomorph D, (gluedHomeomorph D).continuous⟩
  left_inv := by
    have hmem : ∀ (t : unitInterval) (p : orbitRel.Quotient Γ ℍ),
        gluedRadialHomotopyFun D t (gluedIncl D p) ∈ Set.range (gluedIncl D) := by
      intro t p
      by_cases h : ∃ j w, funnelPatch D j w = gluedIncl D p
      · obtain ⟨j, w, hw⟩ := h
        have hw1 : 1 < ‖w.1‖ := by
          have : w ∈ funnelPatch D j ⁻¹' Set.range (gluedIncl D) := ⟨p, hw.symm⟩
          rwa [funnelPatch_preimage_range_gluedIncl] at this
        have hst := radialStretch_bounds (one_lt_funnelCollarRadius D j)
          (funnelCollarRadius_lt_outer D j) w.2.1 w.2.2
        have ht1 : 1 < ‖(patchRadialHomotopy D j t w).1‖ := by
          rw [norm_patchRadialHomotopy]
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1' : (t : ℝ) ≤ 1 := t.2.2
          rcases eq_or_lt_of_le ht1' with h_eq | h_lt
          · simp [h_eq, hst.1]
          · have h1 : 1 - (t : ℝ) < (1 - (t : ℝ)) * ‖w.1‖ := by nlinarith
            have h2 : (t : ℝ) ≤ (t : ℝ) * radialStretch (funnelCollarRadius D j) ‖w.1‖ := by
              nlinarith [hst.1]
            linarith
        rw [← hw, gluedRadialHomotopyFun_funnelPatch, funnelPatch_of_one_lt_norm D j _ ht1]
        exact Set.mem_range_self _
      · rw [gluedRadialHomotopyFun_def, dite_eq_right h]; exact Set.mem_range_self p
    let Hfun : unitInterval × orbitRel.Quotient Γ ℍ → orbitRel.Quotient Γ ℍ :=
      fun ⟨t, p⟩ ↦ (hmem t p).choose
    have hH_spec : ∀ t p, gluedIncl D (Hfun (t, p)) = gluedRadialHomotopyFun D t (gluedIncl D p) :=
      fun t p ↦ (hmem t p).choose_spec
    have hH_cont : Continuous Hfun := by
      rw [(isOpenEmbedding_gluedIncl D).isInducing.continuous_iff]
      rw [show gluedIncl D ∘ Hfun = fun x ↦ gluedRadialHomotopyFun D x.1 (gluedIncl D x.2) from
        funext fun ⟨t, p⟩ ↦ hH_spec t p]
      exact (continuous_gluedRadialHomotopyFun D).comp
        (continuous_fst.prodMk ((continuous_gluedIncl D).comp continuous_snd))
    refine ⟨(ContinuousMap.Homotopy.symm
      { toFun := Hfun
        continuous_toFun := hH_cont
        map_zero_left p := by
          apply gluedIncl_injective D
          rw [hH_spec]
          by_cases h : ∃ j w, funnelPatch D j w = gluedIncl D p
          · obtain ⟨j, w, hw⟩ := h
            rw [← hw, gluedRadialHomotopyFun_funnelPatch, patchRadialHomotopy_zero, hw]; rfl
          · rw [gluedRadialHomotopyFun_def, dite_eq_right h]; rfl
        map_one_left p := by
          apply gluedIncl_injective D
          rw [hH_spec, ← gluedIncl_gluedHomeomorph]; rfl })⟩
  right_inv := by
    refine ⟨(ContinuousMap.Homotopy.symm
      { toFun := fun p ↦ gluedRadialHomotopyFun D p.1 p.2
        continuous_toFun := continuous_gluedRadialHomotopyFun D
        map_zero_left x := by
          by_cases h : ∃ j w, funnelPatch D j w = x
          · obtain ⟨j, w, rfl⟩ := h
            rw [gluedRadialHomotopyFun_funnelPatch, patchRadialHomotopy_zero]; rfl
          · rw [gluedRadialHomotopyFun_def, dite_eq_right h]; rfl
        map_one_left x := (gluedIncl_gluedHomeomorph D x).symm })⟩

/-- The forward map of `gluedHomotopyEquiv D` is `gluedIncl D`. -/
@[simp]
theorem gluedHomotopyEquiv_toFun [DiscreteTopology Γ] (p : orbitRel.Quotient Γ ℍ) :
    gluedHomotopyEquiv D p = gluedIncl D p := rfl

/-- The homotopy inverse of `gluedHomotopyEquiv D` is `gluedHomeomorph D`. -/
@[simp]
theorem gluedHomotopyEquiv_invFun [DiscreteTopology Γ] (x : GluedSurface Γ D) :
    (gluedHomotopyEquiv D).symm x = gluedHomeomorph D x := rfl

end Fuchsian
