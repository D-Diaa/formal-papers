/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Euclidean Shells, Radial Scaling, and Standard Morse Handle-Complement Geometry

This module develops Euclidean spherical shells, radial scaling homeomorphisms, and the
Gompf--Stipsicz §6.2 local model of a Morse-index-$i$ critical point and its handle exterior
directly on canonical `EuclideanSpace ℝ (Fin d)` carriers.

## Main declarations

* `PaperLib.LowDimTopology.MorseHandle.closedShell`,
  `PaperLib.LowDimTopology.MorseHandle.openShell`,
  `PaperLib.LowDimTopology.MorseHandle.isCompact_closedShell`,
  `PaperLib.LowDimTopology.MorseHandle.closedBall_union_closedShell`,
  `PaperLib.LowDimTopology.MorseHandle.closedBall_inter_closedShell`,
  `PaperLib.LowDimTopology.MorseHandle.openShell_euclideanFinZero_eq_empty`,
  `PaperLib.LowDimTopology.MorseHandle.radialScaleBallHomeomorph`,
  `PaperLib.LowDimTopology.MorseHandle.radialScaleShellHomeomorph`.
* `PaperLib.LowDimTopology.MorseHandle.morseHandleBall`,
  `PaperLib.LowDimTopology.MorseHandle.standardCriticalSubmanifold`,
  `PaperLib.LowDimTopology.MorseHandle.standardCriticalNbhd`,
  `PaperLib.LowDimTopology.MorseHandle.morseHandleExterior`,
  `PaperLib.LowDimTopology.MorseHandle.attachingSphereXZ`,
  `PaperLib.LowDimTopology.MorseHandle.coreDiskXZ`,
  `PaperLib.LowDimTopology.MorseHandle.handleCore`,
  `PaperLib.LowDimTopology.MorseHandle.handleCocore`,
  `PaperLib.LowDimTopology.MorseHandle.isCompact_standardCriticalSubmanifold`,
  `PaperLib.LowDimTopology.MorseHandle.isOpen_preimage_standardCriticalNbhd`,
  `PaperLib.LowDimTopology.MorseHandle.isCompact_morseHandleExterior`,
  `PaperLib.LowDimTopology.MorseHandle.handleCore_subset_morseHandleExterior`,
  `PaperLib.LowDimTopology.MorseHandle.handleCocore_subset_morseHandleExterior`,
  `PaperLib.LowDimTopology.MorseHandle.handleCore_inter_handleCocore`,
  `PaperLib.LowDimTopology.MorseHandle.beltDisk_sdiff_standardCriticalNbhd`,
  `PaperLib.LowDimTopology.MorseHandle.handleCocore_inter_topSlice`,
  `PaperLib.LowDimTopology.MorseHandle.handleCore_inter_bottomSlice`,
  `PaperLib.LowDimTopology.MorseHandle.handleCore_inter_levelTwoDelta`.
-/

public section

noncomputable section

open Metric Set Topology

namespace PaperLib.LowDimTopology.MorseHandle

/-! ### 1. Euclidean Balls, Spheres, Shells, and Radial Scaling -/

section Shells

section ExplicitE

variable (E : Type*) [SeminormedAddCommGroup E]

/-- The closed spherical shell `{x : E | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` centered at the origin. -/
def closedShell (r₁ r₂ : ℝ) : Set E := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

/-- The open spherical shell `{x : E | r₁ < ‖x‖ ∧ ‖x‖ < r₂}` centered at the origin. -/
def openShell (r₁ r₂ : ℝ) : Set E := {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

theorem isClosed_closedShell (r₁ r₂ : ℝ) : IsClosed (closedShell E r₁ r₂) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isOpen_openShell (r₁ r₂ : ℝ) : IsOpen (openShell E r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem closedShell_subset_closedBall (r₁ r₂ : ℝ) :
    closedShell E r₁ r₂ ⊆ closedBall (0 : E) r₂ := fun _ hx ↦ by
  simpa [mem_closedBall_zero_iff] using hx.2

theorem openShell_subset_closedShell (r₁ r₂ : ℝ) : openShell E r₁ r₂ ⊆ closedShell E r₁ r₂ :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- In a proper seminormed additive commutative group, every closed spherical shell is compact. -/
theorem isCompact_closedShell [ProperSpace E] (r₁ r₂ : ℝ) : IsCompact (closedShell E r₁ r₂) :=
  (isCompact_closedBall (0 : E) r₂).of_isClosed_subset
    (isClosed_closedShell E r₁ r₂) (closedShell_subset_closedBall E r₁ r₂)

@[simp] theorem closedShell_self (r : ℝ) : closedShell E r r = sphere (0 : E) r := by
  ext x; rw [closedShell, mem_sphere_zero_iff_norm, le_antisymm_iff]; exact and_comm

end ExplicitE

section ImplicitE

variable {E : Type*} [SeminormedAddCommGroup E]

@[simp, grind =] theorem mem_closedShell_iff {r₁ r₂ : ℝ} {x : E} :
    x ∈ closedShell E r₁ r₂ ↔ r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂ := by rfl

@[simp, grind =] theorem mem_openShell_iff {r₁ r₂ : ℝ} {x : E} :
    x ∈ openShell E r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by rfl

theorem closedShell_eq_empty_of_lt {r₁ r₂ : ℝ} (h : r₂ < r₁) : closedShell E r₁ r₂ = ∅ := by
  ext x; simp only [mem_closedShell_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hx; linarith

theorem sphere_subset_closedShell_left {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    sphere (0 : E) r₁ ⊆ closedShell E r₁ r₂ := fun _ hx ↦ by
  rw [mem_sphere_zero_iff_norm] at hx; exact ⟨hx.ge, hx.le.trans h⟩

theorem sphere_subset_closedShell_right {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    sphere (0 : E) r₂ ⊆ closedShell E r₁ r₂ := fun _ hx ↦ by
  rw [mem_sphere_zero_iff_norm] at hx; exact ⟨h.trans hx.ge, hx.le⟩

/-- For `r₁ ≤ r₂`, `closedBall 0 r₁` and `closedShell E r₁ r₂` cover `closedBall 0 r₂`. -/
theorem closedBall_union_closedShell {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedBall (0 : E) r₁ ∪ closedShell E r₁ r₂ = closedBall (0 : E) r₂ := by
  ext x; simp only [mem_union, mem_closedBall_zero_iff, mem_closedShell_iff]
  exact ⟨fun hx ↦ hx.elim (fun h1 ↦ h1.trans h) (fun h2 ↦ h2.2),
    fun hx ↦ (le_total ‖x‖ r₁).imp id (fun hge ↦ ⟨hge, hx⟩)⟩

/-- For `r₁ ≤ r₂`, `closedBall 0 r₁` meets `closedShell E r₁ r₂` along `sphere 0 r₁`. -/
theorem closedBall_inter_closedShell {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedBall (0 : E) r₁ ∩ closedShell E r₁ r₂ = sphere (0 : E) r₁ := by
  ext x; simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_closedShell_iff,
    mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun hx ↦ ⟨hx.le, hx.ge, hx.le.trans h⟩⟩

/-- In dimension zero, any open spherical shell with nonnegative inner radius is empty. -/
@[simp] theorem openShell_euclideanFinZero_eq_empty {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    openShell (EuclideanSpace ℝ (Fin 0)) r₁ r₂ = ∅ := by
  ext x; have hx : x = 0 := Subsingleton.elim x 0
  simp only [mem_openShell_iff, hx, norm_zero, mem_empty_iff_false, iff_false, not_and]
  intro hlt; linarith

end ImplicitE

end Shells

section RadialScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smul_mem_closedBall_of_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {x : E} (hx : x ∈ closedBall (0 : E) r₁) : (r₂ / r₁) • x ∈ closedBall (0 : E) r₂ := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr₂ hr₁).le]
  simpa [div_mul_cancel₀ r₂ hr₁.ne'] using
    mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (div_pos hr₂ hr₁).le

private lemma smul_mem_closedShell_of_pos {r₁ r₂ c : ℝ} (hc : 0 < c) {x : E}
    (hx : x ∈ closedShell E r₁ r₂) : c • x ∈ closedShell E (c * r₁) (c * r₂) := by
  rw [mem_closedShell_iff, norm_smul, Real.norm_of_nonneg hc.le]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 hc.le, mul_le_mul_of_nonneg_left hx.2 hc.le⟩

private lemma inv_smul_mem_closedShell_of_pos {r₁ r₂ c : ℝ} (hc : 0 < c) {y : E}
    (hy : y ∈ closedShell E (c * r₁) (c * r₂)) : c⁻¹ • y ∈ closedShell E r₁ r₂ := by
  have hinv : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  rw [mem_closedShell_iff, norm_smul, Real.norm_of_nonneg hinv]
  exact ⟨by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hy.1 hinv,
    by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hy.2 hinv⟩

/-- Explicit radial scaling homeomorphism `closedBall (0 : E) r₁ ≃ₜ closedBall (0 : E) r₂`
sending `x ↦ (r₂ / r₁) • x` for positive radii `r₁, r₂`. -/
def radialScaleBallHomeomorph {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    closedBall (0 : E) r₁ ≃ₜ closedBall (0 : E) r₂ where
  toFun x := ⟨(r₂ / r₁) • (x : E), smul_mem_closedBall_of_pos hr₁ hr₂ x.2⟩
  invFun y := ⟨(r₁ / r₂) • (y : E), smul_mem_closedBall_of_pos hr₂ hr₁ y.2⟩
  left_inv x := Subtype.ext <| by
    simp only [smul_smul]; rw [div_mul_div_comm, mul_comm r₁ r₂, div_self (mul_pos hr₂ hr₁).ne',
      one_smul]
  right_inv y := Subtype.ext <| by
    simp only [smul_smul]; rw [div_mul_div_comm, mul_comm r₂ r₁, div_self (mul_pos hr₁ hr₂).ne',
      one_smul]
  continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

@[simp] theorem coe_radialScaleBallHomeomorph_apply {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (x : closedBall (0 : E) r₁) : (radialScaleBallHomeomorph hr₁ hr₂ x : E) = (r₂ / r₁) • x := by
  rfl

theorem coe_radialScaleBallHomeomorph_symm_apply {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (y : closedBall (0 : E) r₂) :
    ((radialScaleBallHomeomorph hr₁ hr₂).symm y : E) = (r₁ / r₂) • (y : E) := by rfl

@[simp] theorem radialScaleBallHomeomorph_self {r : ℝ} (hr : 0 < r) :
    radialScaleBallHomeomorph (E := E) hr hr = Homeomorph.refl _ := by ext x; simp [div_self hr.ne']

@[simp] theorem radialScaleBallHomeomorph_symm {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (radialScaleBallHomeomorph (E := E) hr₁ hr₂).symm = radialScaleBallHomeomorph hr₂ hr₁ := by
  ext y; rfl

@[simp] theorem radialScaleBallHomeomorph_trans {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) :
    (radialScaleBallHomeomorph (E := E) hr₁ hr₂).trans (radialScaleBallHomeomorph hr₂ hr₃) =
      radialScaleBallHomeomorph hr₁ hr₃ := by
  ext x; simp only [Homeomorph.trans_apply, coe_radialScaleBallHomeomorph_apply, smul_smul]
  congr 1; field_simp [hr₁.ne', hr₂.ne']

/-- Radial scaling maps `sphere 0 r₁` onto `sphere 0 r₂`. -/
theorem mem_sphere_radialScaleBallHomeomorph_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (x : closedBall (0 : E) r₁) :
    (radialScaleBallHomeomorph hr₁ hr₂ x : E) ∈ sphere (0 : E) r₂ ↔
      (x : E) ∈ sphere (0 : E) r₁ := by
  simp only [mem_sphere_zero_iff_norm, coe_radialScaleBallHomeomorph_apply, norm_smul,
    Real.norm_of_nonneg (div_pos hr₂ hr₁).le]
  refine ⟨fun h ↦ mul_left_cancel₀ hr₂.ne' ?_, fun h ↦ by rw [h, div_mul_cancel₀ r₂ hr₁.ne']⟩
  have h1 := congrArg (· * r₁) h; rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hr₁.ne'] at h1

/-- Explicit radial scaling homeomorphism `closedShell E r₁ r₂ ≃ₜ closedShell E (c * r₁) (c * r₂)`
given by scalar multiplication by a positive factor `c`. -/
def radialScaleShellHomeomorph {r₁ r₂ c : ℝ} (hc : 0 < c) :
    closedShell E r₁ r₂ ≃ₜ closedShell E (c * r₁) (c * r₂) where
  toFun x := ⟨c • (x : E), smul_mem_closedShell_of_pos hc x.2⟩
  invFun y := ⟨c⁻¹ • (y : E), inv_smul_mem_closedShell_of_pos hc y.2⟩
  left_inv x := Subtype.ext <| by
    change c⁻¹ • c • (x : E) = x; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  right_inv y := Subtype.ext <| by
    change c • c⁻¹ • (y : E) = y; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

@[simp] theorem coe_radialScaleShellHomeomorph_apply {r₁ r₂ c : ℝ} (hc : 0 < c)
    (x : closedShell E r₁ r₂) : (radialScaleShellHomeomorph hc x : E) = c • (x : E) := by rfl

@[simp] theorem coe_radialScaleShellHomeomorph_symm_apply {r₁ r₂ c : ℝ} (hc : 0 < c)
    (y : closedShell E (c * r₁) (c * r₂)) :
    ((radialScaleShellHomeomorph hc).symm y : E) = c⁻¹ • (y : E) := by rfl

end RadialScaling

/-! ### 2. Standard Morse-Index-`i` Handle-Complement Model (Gompf--Stipsicz §6.2) -/

section MorseHandleModel

variable (i j m : ℕ)

/-- Ambient Euclidean ball `{(x, y, z) ∈ ℝⁱ × ℝʲ × ℝᵐ | ‖x‖² + ‖y‖² + ‖z‖² ≤ R²}`. -/
def morseHandleBall (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ R ^ 2}

@[simp, grind =] theorem mem_morseHandleBall_iff {R : ℝ}
    {p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)} :
    p ∈ morseHandleBall i j m R ↔ ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ R ^ 2 := by rfl

theorem isClosed_morseHandleBall (R : ℝ) : IsClosed (morseHandleBall i j m R) :=
  isClosed_le ((((continuous_norm.comp continuous_fst).pow 2).add
    ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2)).add
    ((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2)) continuous_const

theorem isCompact_morseHandleBall {R : ℝ} (hR : 0 ≤ R) : IsCompact (morseHandleBall i j m R) := by
  have hsub : morseHandleBall i j m R ⊆ closedBall 0 R ×ˢ (closedBall 0 R ×ˢ closedBall 0 R) := by
    intro p hp; rw [mem_morseHandleBall_iff] at hp
    refine ⟨?_, ?_, ?_⟩ <;> rw [mem_closedBall_zero_iff] <;>
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖]) hR
  exact ((isCompact_closedBall 0 R).prod ((isCompact_closedBall 0 R).prod
    (isCompact_closedBall 0 R))).of_isClosed_subset (isClosed_morseHandleBall i j m R) hsub

/-- Standard properly embedded `(i + j)`-submanifold `Σ_i ⊆ (ℝⁱ × ℝʲ × ℝᵐ) × [-1, 1]` with a
unique Morse-index-`i` critical point at height `t = 0`. -/
def standardCriticalSubmanifold :
    Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
  {q | q.2 ∈ Icc (-1 : ℝ) 1 ∧ q.1.2.2 = 0 ∧
    (0 < q.2 → ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2.1‖ = 1) ∧ (q.2 = 0 → ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2.1‖ ≤ 1) ∧
    (q.2 < 0 → ‖q.1.1‖ = 1 ∧ ‖q.1.2.1‖ ≤ 1)}

@[grind =] theorem mem_standardCriticalSubmanifold_iff
    {q : (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ} :
    q ∈ standardCriticalSubmanifold i j m ↔
      q.2 ∈ Icc (-1 : ℝ) 1 ∧ q.1.2.2 = 0 ∧ (0 < q.2 → ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2.1‖ = 1) ∧
      (q.2 = 0 → ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2.1‖ ≤ 1) ∧ (q.2 < 0 → ‖q.1.1‖ = 1 ∧ ‖q.1.2.1‖ ≤ 1) := by rfl

/-- Decomposition of `standardCriticalSubmanifold i j m` into three compact product blocks. -/
theorem standardCriticalSubmanifold_eq_union :
    standardCriticalSubmanifold i j m =
      ((closedBall 0 1 ×ˢ (sphere 0 1 ×ˢ {0})) ×ˢ Icc (0 : ℝ) 1) ∪
      ((closedBall 0 1 ×ˢ (closedBall 0 1 ×ˢ {0})) ×ˢ ({0} : Set ℝ)) ∪
      ((sphere 0 1 ×ˢ (closedBall 0 1 ×ˢ {0})) ×ˢ Icc (-1 : ℝ) 0) := by
  ext ⟨⟨x, y, z⟩, t⟩
  simp only [mem_standardCriticalSubmanifold_iff, mem_union, mem_prod, mem_closedBall_zero_iff,
    mem_sphere_zero_iff_norm, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨⟨ht1, ht2⟩, rfl, hpos, hzero, hneg⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inr ⟨⟨(hneg hlt).1, (hneg hlt).2, rfl⟩, ⟨ht1, hlt.le⟩⟩
    · exact Or.inl (Or.inr ⟨⟨(hzero rfl).1, (hzero rfl).2, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨⟨(hpos hgt).1, (hpos hgt).2, rfl⟩, ⟨hgt.le, ht2⟩⟩)
  · rintro ((⟨⟨hx, hy, rfl⟩, ht0, ht1⟩ | ⟨⟨hx, hy, rfl⟩, rfl⟩) | ⟨⟨hx, hy, rfl⟩, ht1, ht0⟩)
    · exact ⟨⟨by linarith, ht1⟩, rfl, fun _ ↦ ⟨hx, hy⟩, fun _ ↦ ⟨hx, hy.le⟩,
        fun hlt ↦ (not_lt_of_ge ht0 hlt).elim⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, rfl, fun h ↦ (lt_irrefl _ h).elim,
        fun _ ↦ ⟨hx, hy⟩, fun h ↦ (lt_irrefl _ h).elim⟩
    · exact ⟨⟨ht1, by linarith⟩, rfl, fun hgt ↦ (not_lt_of_ge ht0 hgt).elim,
        fun _ ↦ ⟨hx.le, hy⟩, fun _ ↦ ⟨hx, hy⟩⟩

/-- `standardCriticalSubmanifold` lies in `morseHandleBall i j m R ×ˢ [-1, 1]` for `√2 ≤ R`. -/
theorem standardCriticalSubmanifold_subset_ball_prod {R : ℝ} (hR : Real.sqrt 2 ≤ R) :
    standardCriticalSubmanifold i j m ⊆ morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1 := by
  intro q hq; rcases (mem_standardCriticalSubmanifold_iff i j m).mp hq with ⟨ht, hz, hp, hz0, hn⟩
  have hxy : ‖q.1.1‖ ≤ 1 ∧ ‖q.1.2.1‖ ≤ 1 := by
    rcases lt_trichotomy q.2 0 with hlt | heq | hgt
    · exact ⟨(hn hlt).1.le, (hn hlt).2⟩
    · exact hz0 heq
    · exact ⟨(hp hgt).1, (hp hgt).2.le⟩
  refine ⟨?_, ht⟩; rw [mem_morseHandleBall_iff, hz, norm_zero]
  have hR2 : 2 ≤ R ^ 2 := by
    simpa [pow_two, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      mul_self_le_mul_self (Real.sqrt_nonneg 2) hR
  nlinarith [norm_nonneg q.1.1, norm_nonneg q.1.2.1, hxy.1, hxy.2]

theorem isClosed_standardCriticalSubmanifold : IsClosed (standardCriticalSubmanifold i j m) := by
  rw [standardCriticalSubmanifold_eq_union]
  exact (((isClosed_closedBall.prod (isClosed_sphere.prod isClosed_singleton)).prod
      isClosed_Icc).union ((isClosed_closedBall.prod
        (isClosed_closedBall.prod isClosed_singleton)).prod isClosed_singleton)).union
    ((isClosed_sphere.prod (isClosed_closedBall.prod isClosed_singleton)).prod isClosed_Icc)

theorem isCompact_standardCriticalSubmanifold : IsCompact (standardCriticalSubmanifold i j m) := by
  rw [standardCriticalSubmanifold_eq_union]
  exact ((((isCompact_closedBall 0 1).prod ((isCompact_sphere 0 1).prod isCompact_singleton)).prod
      isCompact_Icc).union (((isCompact_closedBall 0 1).prod
        ((isCompact_closedBall 0 1).prod isCompact_singleton)).prod isCompact_singleton)).union
    (((isCompact_sphere 0 1).prod ((isCompact_closedBall 0 1).prod isCompact_singleton)).prod
      isCompact_Icc)

/-- Explicit open `δ`-tubular neighborhood `𝓝_δ(Σ_i)` in `morseHandleBall i j m R ×ˢ [-1, 1]`. -/
def standardCriticalNbhd (R δ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
  {q | q.1 ∈ morseHandleBall i j m R ∧ q.2 ∈ Icc (-1 : ℝ) 1 ∧ ‖q.1.2.2‖ < δ ∧
    (δ ≤ q.2 → ‖q.1.1‖ < 1 + δ ∧ 1 - δ < ‖q.1.2.1‖ ∧ ‖q.1.2.1‖ < 1 + δ) ∧
    (-δ < q.2 ∧ q.2 < δ → ‖q.1.1‖ < 1 + δ ∧ ‖q.1.2.1‖ < 1 + δ) ∧
    (q.2 ≤ -δ → 1 - δ < ‖q.1.1‖ ∧ ‖q.1.1‖ < 1 + δ ∧ ‖q.1.2.1‖ < 1 + δ)}

@[grind =] theorem mem_standardCriticalNbhd_iff {R δ : ℝ}
    {q : (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ} :
    q ∈ standardCriticalNbhd i j m R δ ↔
      q.1 ∈ morseHandleBall i j m R ∧ q.2 ∈ Icc (-1 : ℝ) 1 ∧ ‖q.1.2.2‖ < δ ∧
      (δ ≤ q.2 → ‖q.1.1‖ < 1 + δ ∧ 1 - δ < ‖q.1.2.1‖ ∧ ‖q.1.2.1‖ < 1 + δ) ∧
      (-δ < q.2 ∧ q.2 < δ → ‖q.1.1‖ < 1 + δ ∧ ‖q.1.2.1‖ < 1 + δ) ∧
      (q.2 ≤ -δ → 1 - δ < ‖q.1.1‖ ∧ ‖q.1.1‖ < 1 + δ ∧ ‖q.1.2.1‖ < 1 + δ) := by rfl

/-- `standardCriticalSubmanifold` lies in `standardCriticalNbhd` for `0 < δ` and `√2 ≤ R`. -/
theorem standardCriticalSubmanifold_subset_standardCriticalNbhd {R δ : ℝ}
    (hR : Real.sqrt 2 ≤ R) (hδ : 0 < δ) :
    standardCriticalSubmanifold i j m ⊆ standardCriticalNbhd i j m R δ := by
  intro q hq
  have hball := standardCriticalSubmanifold_subset_ball_prod i j m hR hq
  rcases (mem_standardCriticalSubmanifold_iff i j m).mp hq with ⟨ht, hz, hpos, hzero, hneg⟩
  refine ⟨hball.1, ht, by simpa [hz] using hδ, ?_, ?_, ?_⟩
  · intro hge; have hgt := lt_of_lt_of_le hδ hge
    exact ⟨by linarith [(hpos hgt).1], by linarith [(hpos hgt).2], by linarith [(hpos hgt).2]⟩
  · intro _; rcases lt_trichotomy q.2 0 with hlt | heq | hgt
    · exact ⟨by linarith [(hneg hlt).1], by linarith [(hneg hlt).2]⟩
    · exact ⟨by linarith [(hzero heq).1], by linarith [(hzero heq).2]⟩
    · exact ⟨by linarith [(hpos hgt).1], by linarith [(hpos hgt).2]⟩
  · intro hle; have hlt := lt_of_le_of_lt hle (neg_lt_zero.mpr hδ)
    exact ⟨by linarith [(hneg hlt).1], by linarith [(hneg hlt).1], by linarith [(hneg hlt).2]⟩

private def standardCriticalNbhdOpen (δ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
  ((ball 0 (1 + δ) ×ˢ (openShell _ (1 - δ) (1 + δ) ×ˢ ball 0 δ)) ×ˢ Ioi (0 : ℝ)) ∪
  ((ball 0 (1 + δ) ×ˢ (ball 0 (1 + δ) ×ˢ ball 0 δ)) ×ˢ Ioo (-δ) δ) ∪
  ((openShell _ (1 - δ) (1 + δ) ×ˢ (ball 0 (1 + δ) ×ˢ ball 0 δ)) ×ˢ Iio (0 : ℝ))

private lemma isOpen_standardCriticalNbhdOpen (δ : ℝ) : IsOpen (standardCriticalNbhdOpen i j m δ) :=
  (((isOpen_ball.prod ((isOpen_openShell _ _ _).prod isOpen_ball)).prod isOpen_Ioi).union
    ((isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).prod isOpen_Ioo)).union
    (((isOpen_openShell _ _ _).prod (isOpen_ball.prod isOpen_ball)).prod isOpen_Iio)

private lemma standardCriticalNbhd_eq_inter_open {R δ : ℝ} (hδ : 0 < δ) :
    standardCriticalNbhd i j m R δ =
      (morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1) ∩ standardCriticalNbhdOpen i j m δ := by
  ext ⟨⟨x, y, z⟩, t⟩
  simp only [mem_standardCriticalNbhd_iff, mem_inter_iff, mem_prod, standardCriticalNbhdOpen,
    mem_union, mem_ball_zero_iff, mem_openShell_iff, mem_Ioi, mem_Ioo, mem_Iio]
  constructor
  · rintro ⟨hB, ht, hz, hup, hmid, hlow⟩; refine ⟨⟨hB, ht⟩, ?_⟩
    by_cases h1 : δ ≤ t
    · exact Or.inl (Or.inl ⟨⟨(hup h1).1, (hup h1).2, hz⟩, lt_of_lt_of_le hδ h1⟩)
    · by_cases h2 : t ≤ -δ
      · exact Or.inr ⟨⟨⟨(hlow h2).1, (hlow h2).2.1⟩, (hlow h2).2.2, hz⟩,
          lt_of_le_of_lt h2 (neg_lt_zero.mpr hδ)⟩
      · have hm : -δ < t ∧ t < δ := ⟨lt_of_not_ge h2, lt_of_not_ge h1⟩
        exact Or.inl (Or.inr ⟨⟨(hmid hm).1, (hmid hm).2, hz⟩, hm⟩)
  · rintro ⟨⟨hB, ht⟩, ((⟨⟨hx, ⟨hy1, hy2⟩, hz⟩, hgt⟩ | ⟨⟨hx, hy, hz⟩, hm⟩) |
      ⟨⟨⟨hx1, hx2⟩, hy, hz⟩, hlt⟩)⟩
    · exact ⟨hB, ht, hz, fun _ ↦ ⟨hx, hy1, hy2⟩, fun _ ↦ ⟨hx, hy2⟩,
        fun hle ↦ (not_lt_of_ge hle (lt_trans (neg_lt_zero.mpr hδ) hgt)).elim⟩
    · exact ⟨hB, ht, hz, fun hge ↦ (not_lt_of_ge hge hm.2).elim, fun _ ↦ ⟨hx, hy⟩,
        fun hle ↦ (not_lt_of_ge hle hm.1).elim⟩
    · exact ⟨hB, ht, hz, fun hge ↦ (not_lt_of_ge hge (lt_trans hlt hδ)).elim,
        fun _ ↦ ⟨hx2, hy⟩, fun _ ↦ ⟨hx1, hx2, hy⟩⟩

/-- For `0 < δ`, `standardCriticalNbhd` is relatively open in `morseHandleBall ×ˢ [-1, 1]`. -/
theorem isOpen_preimage_standardCriticalNbhd {R δ : ℝ} (hδ : 0 < δ) :
    IsOpen (((↑) : ↑(morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1) → _) ⁻¹'
      standardCriticalNbhd i j m R δ) := by
  have hpre : (((↑) : ↑(morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1) → _) ⁻¹'
        standardCriticalNbhd i j m R δ) =
      (((↑) : ↑(morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1) → _) ⁻¹'
        standardCriticalNbhdOpen i j m δ) := by
    ext q; simp [standardCriticalNbhd_eq_inter_open i j m hδ]
  rw [hpre]; exact (isOpen_standardCriticalNbhdOpen i j m δ).preimage continuous_subtype_val

/-- The local Morse handle exterior `(B_R × [-1, 1]) \ 𝓝_δ(Σ_i)`. -/
def morseHandleExterior (R δ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
  (morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1) \ standardCriticalNbhd i j m R δ

@[simp, grind =] theorem mem_morseHandleExterior_iff {R δ : ℝ}
    {q : (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ} :
    q ∈ morseHandleExterior i j m R δ ↔
      (q.1 ∈ morseHandleBall i j m R ∧ q.2 ∈ Icc (-1 : ℝ) 1) ∧
        q ∉ standardCriticalNbhd i j m R δ := by rfl

theorem isClosed_morseHandleExterior {R δ : ℝ} (hδ : 0 < δ) :
    IsClosed (morseHandleExterior i j m R δ) := by
  have heq : morseHandleExterior i j m R δ =
      (morseHandleBall i j m R ×ˢ Icc (-1 : ℝ) 1) ∩ (standardCriticalNbhdOpen i j m δ)ᶜ := by
    ext q; simp [morseHandleExterior, standardCriticalNbhd_eq_inter_open i j m hδ]
  rw [heq]; exact ((isClosed_morseHandleBall i j m R).prod isClosed_Icc).inter
    (isOpen_standardCriticalNbhdOpen i j m δ).isClosed_compl

theorem isCompact_morseHandleExterior {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    IsCompact (morseHandleExterior i j m R δ) :=
  ((isCompact_morseHandleBall i j m hR).prod isCompact_Icc).of_isClosed_subset
    (isClosed_morseHandleExterior i j m hδ) sdiff_subset

/-- The attaching sphere `S_{xz} = {(x, 0, z) | ‖x‖² + ‖z‖² = ρ}` of squared radius `ρ`. -/
def attachingSphereXZ (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.2.1 = 0 ∧ ‖p.1‖ ^ 2 + ‖p.2.2‖ ^ 2 = ρ}

/-- The core disk `D_{xz} = {(x, 0, z) | ‖x‖² + ‖z‖² ≤ ρ}` of squared radius `ρ`. -/
def coreDiskXZ (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.2.1 = 0 ∧ ‖p.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ ρ}

@[simp, grind =] theorem mem_attachingSphereXZ_iff {ρ : ℝ}
    {p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)} :
    p ∈ attachingSphereXZ i j m ρ ↔ p.2.1 = 0 ∧ ‖p.1‖ ^ 2 + ‖p.2.2‖ ^ 2 = ρ := by rfl

@[simp, grind =] theorem mem_coreDiskXZ_iff {ρ : ℝ}
    {p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)} :
    p ∈ coreDiskXZ i j m ρ ↔ p.2.1 = 0 ∧ ‖p.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ ρ := by rfl

theorem attachingSphereXZ_subset_coreDiskXZ (ρ : ℝ) :
    attachingSphereXZ i j m ρ ⊆ coreDiskXZ i j m ρ := fun _ hp ↦ ⟨hp.1, hp.2.le⟩

theorem coreDiskXZ_subset_morseHandleBall {ρ R : ℝ} (hρR : ρ ≤ R ^ 2) :
    coreDiskXZ i j m ρ ⊆ morseHandleBall i j m R := fun p hp ↦ by
  rw [mem_morseHandleBall_iff, hp.1, norm_zero]; linarith [hp.2]

theorem isClosed_attachingSphereXZ (ρ : ℝ) : IsClosed (attachingSphereXZ i j m ρ) :=
  (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter <|
    isClosed_eq (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2)) continuous_const

theorem isClosed_coreDiskXZ (ρ : ℝ) : IsClosed (coreDiskXZ i j m ρ) :=
  (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter <|
    isClosed_le (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2)) continuous_const

theorem isCompact_coreDiskXZ {ρ : ℝ} (hρ : 0 ≤ ρ) : IsCompact (coreDiskXZ i j m ρ) :=
  (isCompact_morseHandleBall i j m (Real.sqrt_nonneg ρ)).of_isClosed_subset
    (isClosed_coreDiskXZ i j m ρ)
    (coreDiskXZ_subset_morseHandleBall i j m (by rw [Real.sq_sqrt hρ]))

theorem isCompact_attachingSphereXZ {ρ : ℝ} (hρ : 0 ≤ ρ) : IsCompact (attachingSphereXZ i j m ρ) :=
  (isCompact_coreDiskXZ i j m hρ).of_isClosed_subset
    (isClosed_attachingSphereXZ i j m ρ) (attachingSphereXZ_subset_coreDiskXZ i j m ρ)

/-- The core of the `(i + m)`-handle: `(S_{xz} × [-1 + ε, 2δ)) ∪ (D_{xz} × {2δ})`. -/
def handleCore (ρ ε δ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
  (attachingSphereXZ i j m ρ ×ˢ Ico (-1 + ε) (2 * δ)) ∪ (coreDiskXZ i j m ρ ×ˢ ({2 * δ} : Set ℝ))

/-- The cocore of the `(i + m)`-handle: `{0} × (1 - δ) Bʲ × {0} × [δ, 1]`. -/
def handleCocore (δ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
  ({0} ×ˢ (closedBall 0 (1 - δ) ×ˢ {0})) ×ˢ Icc δ 1

@[simp, grind =] theorem mem_handleCore_iff {ρ ε δ : ℝ}
    {q : (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ} :
    q ∈ handleCore i j m ρ ε δ ↔
      (q.1 ∈ attachingSphereXZ i j m ρ ∧ q.2 ∈ Ico (-1 + ε) (2 * δ)) ∨
        (q.1 ∈ coreDiskXZ i j m ρ ∧ q.2 = 2 * δ) := by simp [handleCore]

@[grind =] theorem mem_handleCocore_iff {δ : ℝ}
    {q : (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)) × ℝ} :
    q ∈ handleCocore i j m δ ↔ q.1.1 = 0 ∧ ‖q.1.2.1‖ ≤ 1 - δ ∧ q.1.2.2 = 0 ∧ q.2 ∈ Icc δ 1 := by
  simp [handleCocore, and_assoc]

theorem handleCore_eq_closed_union (ρ ε δ : ℝ) :
    handleCore i j m ρ ε δ =
      (attachingSphereXZ i j m ρ ×ˢ Icc (-1 + ε) (2 * δ)) ∪
        (coreDiskXZ i j m ρ ×ˢ ({2 * δ} : Set ℝ)) := by
  ext ⟨p, t⟩; simp only [mem_handleCore_iff, mem_union, mem_prod, mem_Ico, mem_Icc,
    mem_singleton_iff]
  refine ⟨fun h ↦ h.imp (fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, h2.le⟩) id, ?_⟩
  rintro (⟨hp, h1, h2⟩ | ⟨hp, rfl⟩)
  · rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact Or.inr ⟨attachingSphereXZ_subset_coreDiskXZ i j m ρ hp, rfl⟩
    · exact Or.inl ⟨hp, h1, hlt⟩
  · exact Or.inr ⟨hp, rfl⟩

theorem isClosed_handleCore (ρ ε δ : ℝ) : IsClosed (handleCore i j m ρ ε δ) := by
  rw [handleCore_eq_closed_union]; exact ((isClosed_attachingSphereXZ i j m ρ).prod
    isClosed_Icc).union ((isClosed_coreDiskXZ i j m ρ).prod isClosed_singleton)

theorem isCompact_handleCore {ρ : ℝ} (hρ : 0 ≤ ρ) (ε δ : ℝ) :
    IsCompact (handleCore i j m ρ ε δ) := by
  rw [handleCore_eq_closed_union]; exact ((isCompact_attachingSphereXZ i j m hρ).prod
    isCompact_Icc).union ((isCompact_coreDiskXZ i j m hρ).prod isCompact_singleton)

theorem isClosed_handleCocore (δ : ℝ) : IsClosed (handleCocore i j m δ) :=
  (isClosed_singleton.prod (isClosed_closedBall.prod isClosed_singleton)).prod isClosed_Icc

theorem isCompact_handleCocore (δ : ℝ) : IsCompact (handleCocore i j m δ) :=
  (isCompact_singleton.prod ((isCompact_closedBall 0 (1 - δ)).prod isCompact_singleton)).prod
    isCompact_Icc

/-- The handle core lies inside `morseHandleExterior` under sharp separation bounds
`0 < δ`, `2 * δ ≤ 1`, `0 ≤ ε`, `(1 + δ)² + δ² ≤ ρ`, and `ρ ≤ R²`. -/
theorem handleCore_subset_morseHandleExterior {R ρ ε δ : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ ≤ 1) (hε : 0 ≤ ε) (hsep : (1 + δ) ^ 2 + δ ^ 2 ≤ ρ)
    (hρR : ρ ≤ R ^ 2) : handleCore i j m ρ ε δ ⊆ morseHandleExterior i j m R δ := by
  rintro ⟨⟨x, y, z⟩, t⟩ hq; rw [mem_handleCore_iff] at hq; rw [mem_morseHandleExterior_iff]
  rcases hq with ⟨⟨rfl, hxz⟩, ht1, ht2⟩ | ⟨⟨rfl, hxz⟩, rfl⟩
  · refine ⟨⟨by rw [mem_morseHandleBall_iff, norm_zero]; linarith, ⟨by linarith, by linarith⟩⟩,
      fun hnb ↦ ?_⟩
    rcases (mem_standardCriticalNbhd_iff i j m).mp hnb with ⟨_, _, hz, hup, hmid, hlow⟩
    have hx : ‖x‖ < 1 + δ := by
      by_cases h1 : δ ≤ t
      · exact (hup h1).1
      · by_cases h2 : t ≤ -δ
        · exact (hlow h2).2.1
        · exact (hmid ⟨lt_of_not_ge h2, lt_of_not_ge h1⟩).1
    nlinarith [norm_nonneg x, norm_nonneg z]
  · refine ⟨⟨by rw [mem_morseHandleBall_iff, norm_zero]; linarith, ⟨by linarith, h2δ⟩⟩,
      fun hnb ↦ ?_⟩
    have hy := ((mem_standardCriticalNbhd_iff i j m).mp hnb).2.2.2.1 (by linarith : δ ≤ 2 * δ)
    rw [norm_zero] at hy; linarith [hy.2.1]

/-- The handle cocore lies in `morseHandleExterior` for `0 < δ`, `δ ≤ 1`, and `1 - δ ≤ R`. -/
theorem handleCocore_subset_morseHandleExterior {R δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 - δ ≤ R) :
    handleCocore i j m δ ⊆ morseHandleExterior i j m R δ := by
  rintro ⟨⟨x, y, z⟩, t⟩ hq; rcases (mem_handleCocore_iff i j m).mp hq with ⟨rfl, hy, rfl, ht1, ht2⟩
  rw [mem_morseHandleExterior_iff]; refine ⟨⟨?_, ⟨by linarith, ht2⟩⟩, fun hnb ↦ ?_⟩
  · rw [mem_morseHandleBall_iff]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, add_zero]; nlinarith [norm_nonneg y]
  · linarith [((mem_standardCriticalNbhd_iff i j m).mp hnb).2.2.2.1 ht1]

/-- **Unique transverse core--cocore intersection (Gompf--Stipsicz §6.2)**: for `0 < δ`,
`2 * δ ≤ 1`, and `0 < ρ`, `handleCore` and `handleCocore` meet in `{((0, 0, 0), 2 * δ)}`. -/
theorem handleCore_inter_handleCocore {ρ ε δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ 1) (hρ : 0 < ρ) :
    handleCore i j m ρ ε δ ∩ handleCocore i j m δ =
      {(((0 : EuclideanSpace ℝ (Fin i)), (0 : EuclideanSpace ℝ (Fin j)),
          (0 : EuclideanSpace ℝ (Fin m))), 2 * δ)} := by
  ext ⟨⟨x, y, z⟩, t⟩; simp only [mem_inter_iff, mem_handleCore_iff, mem_handleCocore_iff,
    mem_attachingSphereXZ_iff, mem_coreDiskXZ_iff, mem_Ico, mem_Icc, mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨⟨rfl, hxz⟩, _, _⟩ | ⟨⟨rfl, _⟩, rfl⟩), rfl, _, rfl, _, _⟩
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        at hxz; linarith
    · exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨Or.inr ⟨⟨rfl, by simp [hρ.le]⟩, rfl⟩, rfl, by rw [norm_zero]; linarith, rfl,
      by linarith, h2δ⟩

/-- **Top-slice belt-disk formula (Gompf--Stipsicz §6.2)**: for `0 < δ < 1` and `1 ≤ R`, removing
`standardCriticalNbhd` from `{0} × Bʲ × {0} × {1}` yields `{0} × (1 - δ) Bʲ × {0} × {1}`. -/
theorem beltDisk_sdiff_standardCriticalNbhd {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R) :
    (({(0 : EuclideanSpace ℝ (Fin i))} ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin j)) 1 ×ˢ
          {(0 : EuclideanSpace ℝ (Fin m))})) ×ˢ ({1} : Set ℝ)) \
      standardCriticalNbhd i j m R δ =
    ({(0 : EuclideanSpace ℝ (Fin i))} ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin j)) (1 - δ) ×ˢ
        {(0 : EuclideanSpace ℝ (Fin m))})) ×ˢ ({1} : Set ℝ) := by
  ext ⟨⟨x, y, z⟩, t⟩; simp only [mem_sdiff, mem_prod, mem_singleton_iff, mem_closedBall_zero_iff,
    mem_standardCriticalNbhd_iff, mem_morseHandleBall_iff, mem_Icc]
  constructor
  · rintro ⟨⟨⟨rfl, hy, rfl⟩, rfl⟩, hnot⟩; refine ⟨⟨rfl, ?_, rfl⟩, rfl⟩
    by_contra hlt; push Not at hlt; apply hnot
    refine ⟨?_, ⟨by norm_num, le_rfl⟩, by simpa using hδ,
      fun _ ↦ ⟨by simpa using (by linarith : (0 : ℝ) < 1 + δ), hlt, by linarith⟩,
      fun hmid ↦ by linarith [hmid.2], fun hle ↦ by linarith⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      add_zero]; nlinarith [norm_nonneg y]
  · rintro ⟨⟨rfl, hy, rfl⟩, rfl⟩
    exact ⟨⟨⟨rfl, by linarith, rfl⟩, rfl⟩, fun hnb ↦ by linarith [(hnb.2.2.2.1 hδ1.le).2.1]⟩

/-- The intersection of `handleCocore` with `t = 1` is `{0} × (1 - δ) Bʲ × {0} × {1}`. -/
theorem handleCocore_inter_topSlice {δ : ℝ} (hδ1 : δ ≤ 1) :
    handleCocore i j m δ ∩ (univ ×ˢ ({1} : Set ℝ)) =
      ({(0 : EuclideanSpace ℝ (Fin i))} ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin j)) (1 - δ) ×ˢ
          {(0 : EuclideanSpace ℝ (Fin m))})) ×ˢ ({1} : Set ℝ) := by
  ext ⟨⟨x, y, z⟩, t⟩; simp only [mem_inter_iff, mem_handleCocore_iff, mem_prod, mem_univ,
    mem_singleton_iff, true_and, mem_closedBall_zero_iff, mem_Icc]
  exact ⟨fun ⟨⟨hx, hy, hz, _, _⟩, ht⟩ ↦ ⟨⟨hx, hy, hz⟩, ht⟩,
    fun ⟨⟨hx, hy, hz⟩, ht⟩ ↦ ⟨⟨hx, hy, hz, ht ▸ hδ1, ht ▸ le_rfl⟩, ht⟩⟩

/-- The intersection of `handleCore` with `t = -1 + ε` is `S_{xz} × {-1 + ε}`. -/
theorem handleCore_inter_bottomSlice {ρ ε δ : ℝ} (h : -1 + ε < 2 * δ) :
    handleCore i j m ρ ε δ ∩ (univ ×ˢ ({-1 + ε} : Set ℝ)) =
      attachingSphereXZ i j m ρ ×ˢ ({-1 + ε} : Set ℝ) := by
  ext ⟨p, t⟩; simp only [mem_inter_iff, mem_handleCore_iff, mem_prod, mem_univ, mem_singleton_iff,
    true_and, mem_Ico]
  exact ⟨fun ⟨h1, ht⟩ ↦ h1.elim (fun ⟨hp, _, _⟩ ↦ ⟨hp, ht⟩) (fun ⟨_, h2⟩ ↦ by linarith [h2]),
    fun ⟨hp, ht⟩ ↦ ⟨Or.inl ⟨hp, ht ▸ le_rfl, ht ▸ h⟩, ht⟩⟩

/-- The intersection of `handleCore` with `t = 2 * δ` is `D_{xz} × {2 * δ}`. -/
theorem handleCore_inter_levelTwoDelta (ρ ε δ : ℝ) :
    handleCore i j m ρ ε δ ∩ (univ ×ˢ ({2 * δ} : Set ℝ)) =
      coreDiskXZ i j m ρ ×ˢ ({2 * δ} : Set ℝ) := by
  ext ⟨p, t⟩; simp only [mem_inter_iff, mem_handleCore_iff, mem_prod, mem_univ, mem_singleton_iff,
    true_and, mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun ⟨_, _, hlt⟩ ↦ (lt_irrefl _ (h2 ▸ hlt)).elim)
      (fun ⟨hp, _⟩ ↦ ⟨hp, h2⟩), fun ⟨hp, h2⟩ ↦ ⟨Or.inr ⟨hp, h2⟩, h2⟩⟩

/-- Top-slice membership characterization of `morseHandleExterior i j m R δ` at `t = 1`. -/
theorem mem_morseHandleExterior_topSlice_iff {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin m)} :
    (p, (1 : ℝ)) ∈ morseHandleExterior i j m R δ ↔
      p ∈ morseHandleBall i j m R ∧
        ¬ (‖p.2.2‖ < δ ∧ ‖p.1‖ < 1 + δ ∧ 1 - δ < ‖p.2.1‖ ∧ ‖p.2.1‖ < 1 + δ) := by
  simp only [mem_morseHandleExterior_iff, mem_standardCriticalNbhd_iff, mem_Icc]
  have ht : (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨by norm_num, le_rfl⟩
  exact ⟨fun ⟨⟨hB, _⟩, hnot⟩ ↦ ⟨hB, fun ⟨hz, hx, hy1, hy2⟩ ↦ hnot
      ⟨hB, ht, hz, fun _ ↦ ⟨hx, hy1, hy2⟩, fun hmid ↦ (not_lt_of_ge hδ1 hmid.2).elim,
        fun hle ↦ by linarith⟩⟩,
    fun ⟨hB, hnot⟩ ↦ ⟨⟨hB, ht⟩, fun hnb ↦ hnot ⟨hnb.2.2.1, hnb.2.2.2.1 hδ1⟩⟩⟩

end MorseHandleModel

/-! ### 3. Concrete Non-Vacuity and Dimension Witnesses -/

section Witnesses

/-- Positive and negative membership witnesses for `closedShell ℝ 1 2`. -/
private theorem closedShell_real_witness :
    (1 : ℝ) ∈ closedShell ℝ 1 2 ∧ (0 : ℝ) ∉ closedShell ℝ 1 2 := by simp [closedShell]

/-- Radial scaling of the unit disk in `EuclideanSpace ℝ (Fin 2)` to radius `2` doubles norms. -/
private theorem radialScaleBallHomeomorph_euclideanTwo_witness :
    ∃ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(radialScaleBallHomeomorph zero_lt_one zero_lt_two x : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨⟨v, by rw [mem_closedBall_zero_iff, hv]⟩, ?_⟩
  rw [coe_radialScaleBallHomeomorph_apply, div_one, norm_smul, Real.norm_of_nonneg zero_le_two,
    hv, mul_one]

private lemma witness_params (i j m : ℕ) :
    handleCore i j m (11 / 10) (1 / 10) (1 / 100) ⊆
      morseHandleExterior i j m (Real.sqrt 2) (1 / 100) ∧
    handleCocore i j m (1 / 100) ⊆ morseHandleExterior i j m (Real.sqrt 2) (1 / 100) ∧
    handleCore i j m (11 / 10) (1 / 10) (1 / 100) ∩ handleCocore i j m (1 / 100) =
      {(((0 : EuclideanSpace ℝ (Fin i)), (0 : EuclideanSpace ℝ (Fin j)),
          (0 : EuclideanSpace ℝ (Fin m))), 2 * (1 / 100 : ℝ))} := by
  have hR2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨handleCore_subset_morseHandleExterior i j m (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hR2]; norm_num),
    handleCocore_subset_morseHandleExterior i j m (by norm_num) (by norm_num)
      (le_of_sq_le_sq (by rw [hR2]; norm_num) (Real.sqrt_nonneg 2)),
    handleCore_inter_handleCocore i j m (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete 5-dimensional handle-complement witness for `(i, j, m) = (1, 2, 1)`. -/
private theorem morseHandle_dim121_witness :
    (standardCriticalSubmanifold 1 2 1).Nonempty ∧
    handleCore 1 2 1 (11 / 10) (1 / 10) (1 / 100) ⊆
      morseHandleExterior 1 2 1 (Real.sqrt 2) (1 / 100) ∧
    handleCocore 1 2 1 (1 / 100) ⊆ morseHandleExterior 1 2 1 (Real.sqrt 2) (1 / 100) ∧
    handleCore 1 2 1 (11 / 10) (1 / 10) (1 / 100) ∩ handleCocore 1 2 1 (1 / 100) =
      {(((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2)),
          (0 : EuclideanSpace ℝ (Fin 1))), 2 * (1 / 100 : ℝ))} :=
  ⟨⟨(((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 1))), 0), by simp [mem_standardCriticalSubmanifold_iff]⟩,
    witness_params 1 2 1⟩

/-- Concrete 5-dimensional handle-complement witness for `(i, j, m) = (2, 1, 1)`. -/
private theorem morseHandle_dim211_witness :
    (attachingSphereXZ 2 1 1 (11 / 10)).Nonempty ∧
    handleCore 2 1 1 (11 / 10) (1 / 10) (1 / 100) ⊆
      morseHandleExterior 2 1 1 (Real.sqrt 2) (1 / 100) ∧
    handleCocore 2 1 1 (1 / 100) ⊆ morseHandleExterior 2 1 1 (Real.sqrt 2) (1 / 100) ∧
    handleCore 2 1 1 (11 / 10) (1 / 10) (1 / 100) ∩ handleCocore 2 1 1 (1 / 100) =
      {(((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin 1))), 2 * (1 / 100 : ℝ))} := by
  refine ⟨⟨(EuclideanSpace.single 0 (Real.sqrt (11 / 10)), 0, 0), ?_⟩, witness_params 2 1 1⟩
  rw [mem_attachingSphereXZ_iff]; refine ⟨rfl, ?_⟩
  have hnorm : ‖(EuclideanSpace.single 0 (Real.sqrt (11 / 10)) : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (11 / 10) := by simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnorm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 10), norm_zero]; ring

end Witnesses

end PaperLib.LowDimTopology.MorseHandle
