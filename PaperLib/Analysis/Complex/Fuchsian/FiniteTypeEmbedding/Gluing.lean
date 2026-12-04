/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding.Decomposition
public import TauCeti.Geometry.Manifold.Gluing.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Gluing Punctured Discs onto Funnels of a Finite-Type Fuchsian Surface

Given a discrete subgroup `Γ ≤ PSL(2, ℝ)` equipped with a `FunnelCuspDecomposition Γ`, this file
constructs the glued Riemann surface `Fuchsian.GluedSurface Γ D` obtained by attaching a punctured
closed unit disc `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ 1}` to each funnel annulus
`{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < exp (2π θ_j / log a_j)}` along `Fuchsian.funnelToAnnulus`.

The construction proceeds in two stages:

1. **Coinduced glued topology, separation, and second countability**:
   realizes `GluedSurface Γ D` as
   `(orbitRel.Quotient Γ ℍ) ⊕ (Σ j, {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ ≤ 1})`
   with the topology coinduced from `gluedIncl` and the punctured-disc patches `funnelPatch`,
   proves every patch is an open embedding, and deduces `T2Space`, `SecondCountableTopology`,
   and `PathConnectedSpace`.
2. **Complex-analytic manifold structure**:
   transports the complex-analytic atlases of `orbitRel.Quotient Γ ℍ` and the punctured discs
   `{0 < ‖w‖ < R_j}` along the open embeddings via
   `TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding`, establishing
   `IsManifold 𝓘(ℂ) ω (GluedSurface Γ D)` and holomorphy of `gluedIncl` and `funnelPatch`.

## Main declarations

* `Fuchsian.GluedSurface`, `Fuchsian.gluedIncl`, `Fuchsian.FunnelPuncturedDisc`,
  `Fuchsian.funnelPatch`, `Fuchsian.funnelChart` — the glued punctured-disc Riemann surface and
  its canonical open embeddings and funnel charts.
* `Fuchsian.instTopologicalSpaceGluedSurface`, `Fuchsian.instT2SpaceGluedSurface`,
  `Fuchsian.instSecondCountableTopologyGluedSurface`,
  `Fuchsian.instPathConnectedSpaceGluedSurface`, `Fuchsian.instChartedSpaceGluedSurface`,
  `Fuchsian.instIsManifoldGluedSurface` — Riemann surface instances on `GluedSurface Γ D`.
* `Fuchsian.isOpenEmbedding_gluedIncl`, `Fuchsian.contMDiff_gluedIncl`,
  `Fuchsian.mdifferentiable_gluedIncl`, `Fuchsian.isOpenEmbedding_funnelPatch`,
  `Fuchsian.contMDiff_funnelPatch`, `Fuchsian.mdifferentiable_funnelPatch`,
  `Fuchsian.isClosed_funnelSubcollar` — open-embedding, holomorphy, and collar-closedness theorems.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MulAction Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups NNReal UpperHalfPlane

namespace Fuchsian

/-! ### 1. The Glued Punctured-Disc Space and Its Patch Embeddings -/

/-- The glued punctured-disc Riemann surface obtained from `Γ \ ℍ` by attaching a punctured closed
unit disc `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ 1}` to each funnel end `j : Fin D.numFunnels`. -/
def GluedSurface (Γ : Subgroup PSL(2, ℝ)) (D : FunnelCuspDecomposition Γ) : Type :=
  orbitRel.Quotient Γ ℍ ⊕ (Σ _j : Fin D.numFunnels, {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ ≤ 1})

/-- Definitional unfolding of `GluedSurface`. -/
theorem GluedSurface_def (Γ : Subgroup PSL(2, ℝ)) (D : FunnelCuspDecomposition Γ) :
    GluedSurface Γ D =
      (orbitRel.Quotient Γ ℍ ⊕ (Σ _j : Fin D.numFunnels, {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ ≤ 1})) := rfl

/-- The canonical open inclusion `Γ \ ℍ ↪ GluedSurface Γ D`. -/
def gluedIncl {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ) :
    orbitRel.Quotient Γ ℍ → GluedSurface Γ D :=
  Sum.inl

/-- Definitional unfolding of `gluedIncl`. -/
theorem gluedIncl_def {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ)
    (p : orbitRel.Quotient Γ ℍ) : gluedIncl D p = Sum.inl p := rfl

/-- `gluedIncl D` is injective. -/
theorem gluedIncl_injective {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ) :
    Function.Injective (gluedIncl D) :=
  Sum.inl_injective

/-- The open punctured disc `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R_j}` serving as the coordinate chart of
the `j`-th glued funnel end. -/
abbrev FunnelPuncturedDisc {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ)
    (j : Fin D.numFunnels) : Type :=
  Set.Elem {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < D.funnelOuterRadius j}

section GluedSurfaceConstruction

variable {Γ : Subgroup PSL(2, ℝ)} (D : FunnelCuspDecomposition Γ)

/-- Openness of the punctured disc `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R_j}` in `ℂ`. -/
theorem isOpen_funnelPuncturedDisc (j : Fin D.numFunnels) :
    IsOpen {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < D.funnelOuterRadius j} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Nonemptiness of every `FunnelPuncturedDisc D j` (witnessed by `1`). -/
instance instNonemptyFunnelPuncturedDisc (j : Fin D.numFunnels) :
    Nonempty (FunnelPuncturedDisc D j) :=
  ⟨⟨1, by simp, by simpa using D.one_lt_funnelOuterRadius j⟩⟩

/-- Single-chart complex manifold structure on `FunnelPuncturedDisc D j`. -/
instance instChartedSpaceFunnelPuncturedDisc (j : Fin D.numFunnels) :
    ChartedSpace ℂ (FunnelPuncturedDisc D j) :=
  (isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal.singletonChartedSpace

/-- Complex-analytic manifold structure on `FunnelPuncturedDisc D j`. -/
instance instIsManifoldFunnelPuncturedDisc (j : Fin D.numFunnels) :
    IsManifold 𝓘(ℂ) ω (FunnelPuncturedDisc D j) :=
  (isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal.isManifold_singleton

/-- Helper sending a point `w` of the open annulus `1 < ‖w‖ < R_j` to its `Γ`-orbit in `Γ \ ℍ`
via `annulusToFunnel`. -/
def funnelAnnulusToQuotient (j : Fin D.numFunnels) (w : ℂ) (hw₁ : 1 < ‖w‖)
    (hw₂ : ‖w‖ < D.funnelOuterRadius j) : orbitRel.Quotient Γ ℍ :=
  let hspec := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
    (D.funnelAngle_lt_pi j).le hw₁ hw₂
  Quotient.mk (orbitRel Γ ℍ)
    ((D.funnelScaling j)⁻¹ • ⟨annulusToFunnel (D.funnelScale j) w, hspec.1⟩)

/-- Definitional unfolding of `funnelAnnulusToQuotient`. -/
theorem funnelAnnulusToQuotient_def (j : Fin D.numFunnels) (w : ℂ) (hw₁ : 1 < ‖w‖)
    (hw₂ : ‖w‖ < D.funnelOuterRadius j) :
    funnelAnnulusToQuotient D j w hw₁ hw₂ =
      Quotient.mk (orbitRel Γ ℍ)
        ((D.funnelScaling j)⁻¹ •
          ⟨annulusToFunnel (D.funnelScale j) w,
            (annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
              (D.funnelAngle_lt_pi j).le hw₁ hw₂).1⟩) := rfl

/-- Any point `z` of the `j`-th funnel sector satisfies `1 < ‖funnelToAnnulus a_j (g_j • z)‖ < R_j`
and maps back to `Quotient.mk _ z` under `funnelAnnulusToQuotient`. -/
theorem funnelAnnulusToQuotient_funnelToAnnulus {j : Fin D.numFunnels} {z : ℍ}
    (hz : z ∈ D.funnelSector j) :
    ∃ (hw₁ : 1 < ‖funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)‖)
      (hw₂ : ‖funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)‖ <
        D.funnelOuterRadius j),
      funnelAnnulusToQuotient D j
        (funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)) hw₁ hw₂ =
        Quotient.mk (orbitRel Γ ℍ) z := by
  have hmem : funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ) ∈
      funnelToAnnulus (D.funnelScale j) '' {ζ : ℂ | 0 < ζ.im ∧ ζ.arg < D.funnelAngle j} :=
    ⟨((D.funnelScaling j • z : ℍ) : ℂ), ⟨(D.funnelScaling j • z).im_pos, hz⟩, rfl⟩
  rw [image_funnelToAnnulus_sector (D.one_lt_funnelScale j) (D.funnelAngle_lt_pi j).le] at hmem
  have hw₁ : 1 < ‖funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)‖ := hmem.1
  have hw₂ : ‖funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)‖ <
      D.funnelOuterRadius j := hmem.2
  refine ⟨hw₁, hw₂, ?_⟩
  rw [funnelAnnulusToQuotient_def]
  set w := funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)
  have hspec := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
    (D.funnelAngle_lt_pi j).le hw₁ hw₂
  obtain ⟨n, hn⟩ := (funnelToAnnulus_eq_iff (D.one_lt_funnelScale j) hspec.1
    (D.funnelScaling j • z).im_pos).mp hspec.2.2
  refine Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨(D.funnelGen j) ^ n, ?_⟩))
  have hU : D.funnelScaling j • (((D.funnelGen j) ^ n : Γ) • z) =
      ⟨annulusToFunnel (D.funnelScale j) w, hspec.1⟩ :=
    UpperHalfPlane.ext ((D.funnelScaling_funnelGen_zpow j n z).trans hn.symm)
  rw [← hU, inv_smul_smul]

/-- The `j`-th punctured-disc gluing patch `P_j → GluedSurface Γ D`, sending `‖w‖ ≤ 1` into the
attached punctured unit disc and `1 < ‖w‖ < R_j` into the `j`-th funnel of `Γ \ ℍ`. -/
def funnelPatch (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j) : GluedSurface Γ D :=
  if h : ‖w.1‖ ≤ 1 then Sum.inr ⟨j, ⟨w.1, w.2.1, h⟩⟩
  else Sum.inl (funnelAnnulusToQuotient D j w.1 (lt_of_not_ge h) w.2.2)

/-- Definitional unfolding of `funnelPatch`. -/
theorem funnelPatch_def (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j) :
    funnelPatch D j w =
      if h : ‖w.1‖ ≤ 1 then Sum.inr ⟨j, ⟨w.1, w.2.1, h⟩⟩
      else Sum.inl (funnelAnnulusToQuotient D j w.1 (lt_of_not_ge h) w.2.2) := rfl

/-- Evaluation of `funnelPatch` on the attached closed punctured unit disc `‖w‖ ≤ 1`. -/
@[simp]
theorem funnelPatch_of_norm_le_one (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j)
    (h : ‖w.1‖ ≤ 1) : funnelPatch D j w = Sum.inr ⟨j, ⟨w.1, w.2.1, h⟩⟩ := by
  rw [funnelPatch_def, dite_eq_left h]

/-- Evaluation of `funnelPatch` on the overlap annulus `1 < ‖w‖ < R_j`. -/
@[simp]
theorem funnelPatch_of_one_lt_norm (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j)
    (h : 1 < ‖w.1‖) :
    funnelPatch D j w = Sum.inl (funnelAnnulusToQuotient D j w.1 h w.2.2) := by
  rw [funnelPatch_def, dite_eq_right (not_le_of_gt h)]

/-- Compatibility of `funnelPatch` with `funnelToAnnulus` on the `j`-th funnel sector. -/
theorem funnelPatch_funnelToAnnulus {j : Fin D.numFunnels} {z : ℍ} (hz : z ∈ D.funnelSector j) :
    ∃ hw : 0 < ‖funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)‖ ∧
        ‖funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ)‖ <
          D.funnelOuterRadius j,
      funnelPatch D j ⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ), hw⟩ =
        gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z) := by
  obtain ⟨hw₁, hw₂, hq⟩ := funnelAnnulusToQuotient_funnelToAnnulus D hz
  exact ⟨⟨zero_lt_one.trans hw₁, hw₂⟩, by
    rw [funnelPatch_of_one_lt_norm D j _ hw₁, hq, gluedIncl_def]⟩

/-- `funnelAnnulusToQuotient` is injective on the open annulus `1 < ‖w‖ < R_j`. -/
theorem funnelAnnulusToQuotient_injective (j : Fin D.numFunnels) {w₁ w₂ : ℂ}
    (h₁ : 1 < ‖w₁‖) (h₁' : ‖w₁‖ < D.funnelOuterRadius j)
    (h₂ : 1 < ‖w₂‖) (h₂' : ‖w₂‖ < D.funnelOuterRadius j)
    (heq : funnelAnnulusToQuotient D j w₁ h₁ h₁' = funnelAnnulusToQuotient D j w₂ h₂ h₂') :
    w₁ = w₂ := by
  have hs₁ := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
    (D.funnelAngle_lt_pi j).le h₁ h₁'
  have hs₂ := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
    (D.funnelAngle_lt_pi j).le h₂ h₂'
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact heq))
  set z₁ : ℍ := ⟨annulusToFunnel (D.funnelScale j) w₁, hs₁.1⟩
  set z₂ : ℍ := ⟨annulusToFunnel (D.funnelScale j) w₂, hs₂.1⟩
  have hmem : g ∈ Subgroup.zpowers (D.funnelGen j) :=
    D.funnel_preciselyInvariant j g ((D.funnelScaling j)⁻¹ • z₂)
      (by rw [smul_inv_smul]; exact hs₂.2.1) (by rw [hg, smul_inv_smul]; exact hs₁.2.1)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hconj := D.funnelScaling_funnelGen_zpow j n ((D.funnelScaling j)⁻¹ • z₂)
  rw [hg, smul_inv_smul, smul_inv_smul] at hconj
  calc w₁ = funnelToAnnulus (D.funnelScale j) (z₁ : ℂ) := hs₁.2.2.symm
    _ = funnelToAnnulus (D.funnelScale j) ((D.funnelScale j : ℂ) ^ n * (z₂ : ℂ)) := by rw [hconj]
    _ = funnelToAnnulus (D.funnelScale j) (z₂ : ℂ) :=
      funnelToAnnulus_zpow_mul_scaling (D.one_lt_funnelScale j) n z₂.im_pos
    _ = w₂ := hs₂.2.2

/-- Every punctured-disc gluing patch `funnelPatch D j` is injective. -/
theorem funnelPatch_injective (j : Fin D.numFunnels) : Function.Injective (funnelPatch D j) := by
  intro w₁ w₂ h
  by_cases h₁ : ‖w₁.1‖ ≤ 1 <;> by_cases h₂ : ‖w₂.1‖ ≤ 1
  · rw [funnelPatch_of_norm_le_one D j w₁ h₁, funnelPatch_of_norm_le_one D j w₂ h₂] at h
    exact Subtype.ext (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))
  · simp [funnelPatch_of_norm_le_one D j w₁ h₁,
      funnelPatch_of_one_lt_norm D j w₂ (lt_of_not_ge h₂)] at h
  · simp [funnelPatch_of_one_lt_norm D j w₁ (lt_of_not_ge h₁),
      funnelPatch_of_norm_le_one D j w₂ h₂] at h
  · rw [funnelPatch_of_one_lt_norm D j w₁ (lt_of_not_ge h₁),
      funnelPatch_of_one_lt_norm D j w₂ (lt_of_not_ge h₂)] at h
    exact Subtype.ext (funnelAnnulusToQuotient_injective D j _ _ _ _ (Sum.inl.inj h))

/-- Distinct funnel patches have disjoint ranges in `GluedSurface Γ D`. -/
theorem disjoint_range_funnelPatch {j₁ j₂ : Fin D.numFunnels} (hne : j₁ ≠ j₂) :
    Disjoint (Set.range (funnelPatch D j₁)) (Set.range (funnelPatch D j₂)) := by
  rw [Set.disjoint_left]
  rintro x ⟨w₁, rfl⟩ ⟨w₂, h⟩
  by_cases h₁ : ‖w₁.1‖ ≤ 1 <;> by_cases h₂ : ‖w₂.1‖ ≤ 1
  · rw [funnelPatch_of_norm_le_one D j₁ w₁ h₁, funnelPatch_of_norm_le_one D j₂ w₂ h₂] at h
    exact hne (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1.symm
  · simp [funnelPatch_of_norm_le_one D j₁ w₁ h₁,
      funnelPatch_of_one_lt_norm D j₂ w₂ (lt_of_not_ge h₂)] at h
  · simp [funnelPatch_of_one_lt_norm D j₁ w₁ (lt_of_not_ge h₁),
      funnelPatch_of_norm_le_one D j₂ w₂ h₂] at h
  · rw [funnelPatch_of_one_lt_norm D j₁ w₁ (lt_of_not_ge h₁),
      funnelPatch_of_one_lt_norm D j₂ w₂ (lt_of_not_ge h₂)] at h
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (Sum.inl.inj h)))
    have hs₁ := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j₁)
      (D.funnelAngle_lt_pi j₁).le (lt_of_not_ge h₁) w₁.2.2
    have hs₂ := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j₂)
      (D.funnelAngle_lt_pi j₂).le (lt_of_not_ge h₂) w₂.2.2
    exact D.funnel_disjoint j₁ j₂ hne g
      ((D.funnelScaling j₁)⁻¹ • ⟨annulusToFunnel (D.funnelScale j₁) w₁.1, hs₁.1⟩)
      (by rw [smul_inv_smul]; exact hs₁.2.1) (by rw [hg, smul_inv_smul]; exact hs₂.2.1)

/-- The overlap of `range (gluedIncl D)` and `range (funnelPatch D j)` pulls back in `Γ \ ℍ`
to `Quotient.mk '' D.funnelSector j`. -/
theorem gluedIncl_preimage_range_funnelPatch (j : Fin D.numFunnels) :
    gluedIncl D ⁻¹' Set.range (funnelPatch D j) =
      Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j := by
  ext p
  constructor
  · rintro ⟨w, hw⟩
    by_cases hle : ‖w.1‖ ≤ 1
    · rw [funnelPatch_of_norm_le_one D j w hle, gluedIncl_def] at hw
      exact (Sum.inr_ne_inl hw).elim
    · have hw1 : 1 < ‖w.1‖ := lt_of_not_ge hle
      rw [funnelPatch_of_one_lt_norm D j w hw1, gluedIncl_def] at hw
      have hs := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
        (D.funnelAngle_lt_pi j).le hw1 w.2.2
      exact ⟨(D.funnelScaling j)⁻¹ • ⟨annulusToFunnel (D.funnelScale j) w.1, hs.1⟩,
        by rw [FunnelCuspDecomposition.mem_funnelSector_iff, smul_inv_smul]; exact hs.2.1,
        by
          have hq := Sum.inl.inj hw
          rw [funnelAnnulusToQuotient_def] at hq
          exact hq⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hw, heq⟩ := funnelPatch_funnelToAnnulus D hz
    exact ⟨⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ), hw⟩, heq⟩

/-- The overlap of `range (funnelPatch D j)` and `range (gluedIncl D)` pulls back in `P_j`
to `{w : P_j | 1 < ‖w.1‖}`. -/
theorem funnelPatch_preimage_range_gluedIncl (j : Fin D.numFunnels) :
    funnelPatch D j ⁻¹' Set.range (gluedIncl D) = {w : FunnelPuncturedDisc D j | 1 < ‖w.1‖} := by
  ext w
  constructor
  · rintro ⟨p, hp⟩
    by_contra hle
    have hle' : ‖w.1‖ ≤ 1 := not_lt.mp hle
    rw [funnelPatch_of_norm_le_one D j w hle', gluedIncl_def] at hp
    exact Sum.inl_ne_inr hp
  · intro hw
    exact ⟨funnelAnnulusToQuotient D j w.1 hw w.2.2, (funnelPatch_of_one_lt_norm D j w hw).symm⟩

/-- Every point of `GluedSurface Γ D` lies in the image of `gluedIncl D` or of some
`funnelPatch D j`. -/
theorem gluedIncl_or_funnelPatch_cover (x : GluedSurface Γ D) :
    (∃ p : orbitRel.Quotient Γ ℍ, gluedIncl D p = x) ∨
      ∃ (j : Fin D.numFunnels) (w : FunnelPuncturedDisc D j), funnelPatch D j w = x := by
  rcases x with p | ⟨j, w⟩
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨j, ⟨w.1, w.2.1, w.2.2.trans_lt (D.one_lt_funnelOuterRadius j)⟩,
      funnelPatch_of_norm_le_one D j _ w.2.2⟩

/-! ### 2. Local Holomorphy of the Overlap Transitions -/

/-- Locally near any `w₀` in the open annulus `1 < ‖w₀‖ < R_j`, `funnelAnnulusToQuotient D j`
agrees with a holomorphic map `P_j → Γ \ ℍ` built from a shifted branch of `annulusToFunnel`. -/
theorem exists_contMDiffAt_funnelAnnulusToQuotient [DiscreteTopology Γ]
    (j : Fin D.numFunnels) (w₀ : FunnelPuncturedDisc D j) (hw₀ : 1 < ‖w₀.1‖) :
    ∃ T : FunnelPuncturedDisc D j → orbitRel.Quotient Γ ℍ,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T w₀ ∧
      ∀ᶠ w in 𝓝 w₀, gluedIncl D (T w) = funnelPatch D j w := by
  have hs₀ := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
    (D.funnelAngle_lt_pi j).le hw₀ w₀.2.2
  obtain ⟨U, hU_open, hw₀U, s, hs_diff, -, hs_maps, hs_inv⟩ :=
    exists_local_holomorphic_inverse_funnelToAnnulus (D.one_lt_funnelScale j)
      (D.funnelAngle_lt_pi j).le hs₀.1 hs₀.2.1
  rw [hs₀.2.2] at hw₀U
  let T : FunnelPuncturedDisc D j → orbitRel.Quotient Γ ℍ := fun w ↦
    Quotient.mk (orbitRel Γ ℍ) ((D.funnelScaling j)⁻¹ • UpperHalfPlane.ofComplex (s w.1))
  have hopenW : IsOpen ((Subtype.val : FunnelPuncturedDisc D j → ℂ) ⁻¹' U) :=
    hU_open.preimage continuous_subtype_val
  have hT_mdiffOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T
      ((Subtype.val : FunnelPuncturedDisc D j → ℂ) ⁻¹' U) := fun w hw ↦ by
    have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : FunnelPuncturedDisc D j → ℂ) w :=
      ((contMDiff_isOpenEmbedding
        (isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal).of_le
        (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero w
    have hs_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s w.1 :=
      mdifferentiableAt_iff_differentiableAt.mpr (hs_diff.differentiableAt (hU_open.mem_nhds hw))
    have hofC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) UpperHalfPlane.ofComplex (s w.1) :=
      UpperHalfPlane.mdifferentiableAt_ofComplex (hs_maps hw).1
    have hsmul : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ (D.funnelScaling j)⁻¹ • τ)
        (UpperHalfPlane.ofComplex (s w.1)) :=
      ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ∞) (D.funnelScaling j)⁻¹).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero _
    exact ((Subgroup.mdifferentiable_quotientMk Γ _).comp w
      (hsmul.comp w (hofC.comp w (hs_at.comp w hval)))).mdifferentiableWithinAt
  have : IsManifold 𝓘(ℂ) 1 (FunnelPuncturedDisc D j) :=
    IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 (orbitRel.Quotient Γ ℍ) :=
    IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  refine ⟨T, (hT_mdiffOn.contMDiffOn (n := ω) hopenW).contMDiffAt (hopenW.mem_nhds hw₀U), ?_⟩
  have hopen1 : IsOpen {w : FunnelPuncturedDisc D j | 1 < ‖w.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  filter_upwards [(hopen1.inter hopenW).mem_nhds ⟨hw₀, hw₀U⟩] with w ⟨hw1, hwU⟩
  have hsw := hs_maps hwU
  have hofC_eq : UpperHalfPlane.ofComplex (s w.1) = ⟨s w.1, hsw.1⟩ :=
    UpperHalfPlane.ext (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hsw.1])
  have hsec : (D.funnelScaling j)⁻¹ • (⟨s w.1, hsw.1⟩ : ℍ) ∈ D.funnelSector j := by
    rw [FunnelCuspDecomposition.mem_funnelSector_iff, smul_inv_smul]; exact hsw.2
  obtain ⟨hw1', hw2', hq⟩ := funnelAnnulusToQuotient_funnelToAnnulus D hsec
  simp only [smul_inv_smul, UpperHalfPlane.coe_mk, hs_inv w.1 hwU] at hw1' hw2' hq
  rw [funnelPatch_of_one_lt_norm D j w hw1, gluedIncl_def]
  congr 1
  change Quotient.mk (orbitRel Γ ℍ) ((D.funnelScaling j)⁻¹ • UpperHalfPlane.ofComplex (s w.1)) = _
  rw [hofC_eq, ← hq]

/-- Locally near any `p₀ = Quotient.mk _ z₀` with `z₀ ∈ D.funnelSector j`, there is a holomorphic
map `T : Γ \ ℍ → P_j` sending `Quotient.mk _ z` to `funnelToAnnulus a_j (g_j • z)` on the open
sector image `Quotient.mk '' D.funnelSector j`. -/
theorem exists_contMDiffAt_funnelCoord [DiscreteTopology Γ]
    (j : Fin D.numFunnels) {z₀ : ℍ} (hz₀ : z₀ ∈ D.funnelSector j) :
    ∃ T : orbitRel.Quotient Γ ℍ → FunnelPuncturedDisc D j,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T (Quotient.mk (orbitRel Γ ℍ) z₀) ∧
      ∀ z ∈ D.funnelSector j,
        (T (Quotient.mk (orbitRel Γ ℍ) z) : ℂ) =
          funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ) := by
  classical
  let U : Set (orbitRel.Quotient Γ ℍ) := Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j
  have hU_open : IsOpen U :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).isOpenMap _
      (D.isOpen_funnelSector j)
  let T : orbitRel.Quotient Γ ℍ → FunnelPuncturedDisc D j := fun p ↦
    if hp : p ∈ U then
      let z := hp.choose
      ⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ),
        (funnelPatch_funnelToAnnulus D hp.choose_spec.1).choose⟩
    else ⟨1, by simp, by simpa using D.one_lt_funnelOuterRadius j⟩
  have hT_eq : ∀ z ∈ D.funnelSector j,
      (T (Quotient.mk (orbitRel Γ ℍ) z) : ℂ) =
        funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ) := by
    intro z hz
    have hp : Quotient.mk (orbitRel Γ ℍ) z ∈ U := ⟨z, hz, rfl⟩
    simp only [T, dite_eq_left hp]
    set z' := hp.choose
    have hz' : z' ∈ D.funnelSector j := hp.choose_spec.1
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hp.choose_spec.2))
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (D.funnel_preciselyInvariant j g z hz (by rwa [hg]))
    have hconj := D.funnelScaling_funnelGen_zpow j n z
    rw [hg] at hconj
    rw [hconj, funnelToAnnulus_zpow_mul_scaling (D.one_lt_funnelScale j) n
      (D.funnelScaling j • z).im_pos]
  have hopenEmb := (isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal
  have hT_mdiffOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T U := by
    rintro p ⟨z, hz, rfl⟩
    have hval_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((Subtype.val : FunnelPuncturedDisc D j → ℂ) ∘ (T ∘ Quotient.mk (orbitRel Γ ℍ))) z := by
      have hfun : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun τ : ℍ ↦ funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • τ : ℍ) : ℂ)) z := by
        have hf_at : DifferentiableAt ℂ (funnelToAnnulus (D.funnelScale j))
            ((D.funnelScaling j • z : ℍ) : ℂ) :=
          (differentiableOn_funnelToAnnulus (D.funnelScale j)).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (D.funnelScaling j • z).im_pos)
        have hsmul : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ D.funnelScaling j • τ) z :=
          ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ∞) (D.funnelScaling j)).of_le
            (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero z
        exact (mdifferentiableAt_iff_differentiableAt.mpr hf_at).comp z
          ((UpperHalfPlane.mdifferentiable_coe _).comp z hsmul)
      refine hfun.congr_of_eventuallyEq ?_
      filter_upwards [(D.isOpen_funnelSector j).mem_nhds hz] with τ hτ
      exact hT_eq τ hτ
    have hcomp_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (T ∘ Quotient.mk (orbitRel Γ ℍ)) z := by
      have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (hopenEmb.toOpenPartialHomeomorph _).symm
          (T (Quotient.mk (orbitRel Γ ℍ) z) : ℂ) :=
        (((contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℂ)) (n := ω) hopenEmb).contMDiffAt
          (hopenEmb.isOpen_range.mem_nhds (Set.mem_range_self _))).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiableAt one_ne_zero
      refine (hsymm.comp z hval_mdiff).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
      exact (hopenEmb.toOpenPartialHomeomorph_left_inv _).symm
    exact (Subgroup.mdifferentiableAt_of_comp_quotientMk
      (D.stabilizer_eq_bot_of_mem_funnelSector hz) hcomp_mdiff).mdifferentiableWithinAt
  have : IsManifold 𝓘(ℂ) 1 (orbitRel.Quotient Γ ℍ) :=
    IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 (FunnelPuncturedDisc D j) :=
    IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  exact ⟨T, (hT_mdiffOn.contMDiffOn (n := ω) hU_open).contMDiffAt
    (hU_open.mem_nhds ⟨z₀, hz₀, rfl⟩), hT_eq⟩

/-! ### 3. Topology, Separation, Second Countability, and Complex Manifold Structure -/

/-- The gluing topology on `GluedSurface Γ D`, coinduced by `gluedIncl D` and every
`funnelPatch D j`. -/
instance instTopologicalSpaceGluedSurface :
    TopologicalSpace (GluedSurface Γ D) where
  IsOpen U :=
    IsOpen (gluedIncl D ⁻¹' U) ∧ ∀ j : Fin D.numFunnels, IsOpen (funnelPatch D j ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ isOpen_univ⟩
  isOpen_inter _ _ h₁ h₂ := ⟨h₁.1.inter h₂.1, fun j ↦ (h₁.2 j).inter (h₂.2 j)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Set.preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · rw [Set.preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (hS U hU).2 j

/-- Openness in `GluedSurface Γ D` is tested on `gluedIncl D` and on every `funnelPatch D j`. -/
theorem isOpen_gluedSurface_iff {U : Set (GluedSurface Γ D)} :
    IsOpen U ↔
      IsOpen (gluedIncl D ⁻¹' U) ∧ ∀ j : Fin D.numFunnels, IsOpen (funnelPatch D j ⁻¹' U) :=
  Iff.rfl

/-- `gluedIncl D` is continuous for the gluing topology. -/
theorem continuous_gluedIncl : Continuous (gluedIncl D) :=
  ⟨fun _ hU ↦ hU.1⟩

/-- Every `funnelPatch D j` is continuous for the gluing topology. -/
theorem continuous_funnelPatch (j : Fin D.numFunnels) :
    Continuous (funnelPatch D j) :=
  ⟨fun _ hU ↦ hU.2 j⟩

/-- `gluedIncl D : Γ \ ℍ → GluedSurface Γ D` is an open embedding. -/
theorem isOpenEmbedding_gluedIncl [DiscreteTopology Γ] : IsOpenEmbedding (gluedIncl D) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_gluedIncl D)
    (gluedIncl_injective D) fun V hV ↦ ?_
  rw [isOpen_gluedSurface_iff]
  refine ⟨by rwa [Set.preimage_image_eq _ (gluedIncl_injective D)], fun j ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro w₀ ⟨p₀, hp₀V, hp₀eq⟩
  have hw₀1 : 1 < ‖w₀.1‖ := by
    have : w₀ ∈ funnelPatch D j ⁻¹' Set.range (gluedIncl D) := ⟨p₀, hp₀eq⟩
    rwa [funnelPatch_preimage_range_gluedIncl] at this
  obtain ⟨T, hT_diff, hT_ev⟩ := exists_contMDiffAt_funnelAnnulusToQuotient D j w₀ hw₀1
  have hTw₀ : T w₀ = p₀ := gluedIncl_injective D (hT_ev.self_of_nhds.trans hp₀eq.symm)
  filter_upwards [hT_ev, hT_diff.continuousAt.preimage_mem_nhds (hV.mem_nhds (hTw₀.symm ▸ hp₀V))]
    with w hTw hwV
  exact ⟨T w, hwV, hTw⟩

/-- Every punctured-disc patch `funnelPatch D j : P_j → GluedSurface Γ D` is an open embedding. -/
theorem isOpenEmbedding_funnelPatch [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    IsOpenEmbedding (funnelPatch D j) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_funnelPatch D j)
    (funnelPatch_injective D j) fun W hW ↦ ?_
  rw [isOpen_gluedSurface_iff]
  refine ⟨?_, fun j' ↦ ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro p₀ ⟨w₀, hw₀W, hw₀eq⟩
    have hp₀_sec : p₀ ∈ Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j := by
      rw [← gluedIncl_preimage_range_funnelPatch]; exact ⟨w₀, hw₀eq⟩
    obtain ⟨z₀, hz₀, rfl⟩ := hp₀_sec
    obtain ⟨T, hT_diff, hT_eq⟩ := exists_contMDiffAt_funnelCoord D j hz₀
    have hTz₀ : T (Quotient.mk (orbitRel Γ ℍ) z₀) = w₀ := by
      apply funnelPatch_injective D j
      obtain ⟨hw, heq⟩ := funnelPatch_funnelToAnnulus D hz₀
      have hsub : T (Quotient.mk (orbitRel Γ ℍ) z₀) =
          ⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z₀ : ℍ) : ℂ), hw⟩ :=
        Subtype.ext (hT_eq z₀ hz₀)
      rw [hsub, heq, ← hw₀eq]
    have hU_open : IsOpen (Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j) :=
      (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).isOpenMap _
        (D.isOpen_funnelSector j)
    filter_upwards [hU_open.mem_nhds ⟨z₀, hz₀, rfl⟩,
      hT_diff.continuousAt.preimage_mem_nhds (hW.mem_nhds (hTz₀.symm ▸ hw₀W))] with p hpU hpW
    obtain ⟨z, hz, rfl⟩ := hpU
    obtain ⟨hw, heq⟩ := funnelPatch_funnelToAnnulus D hz
    have hsub : T (Quotient.mk (orbitRel Γ ℍ) z) =
        ⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ), hw⟩ :=
      Subtype.ext (hT_eq z hz)
    exact ⟨T (Quotient.mk (orbitRel Γ ℍ) z), hpW, by rw [hsub, heq]⟩
  · by_cases hjj' : j' = j
    · subst hjj'; rwa [Set.preimage_image_eq _ (funnelPatch_injective D j')]
    · have hempty : funnelPatch D j' ⁻¹' (funnelPatch D j '' W) = ∅ := by
        ext w; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w', -, h⟩
        exact Set.disjoint_left.mp (disjoint_range_funnelPatch D hjj') ⟨w, rfl⟩ ⟨w', h⟩
      rw [hempty]; exact isOpen_empty

/-- `GluedSurface Γ D` is second countable, as it is covered by finitely many second-countable
open patches. -/
instance instSecondCountableTopologyGluedSurface [DiscreteTopology Γ] :
    SecondCountableTopology (GluedSurface Γ D) := by
  let U : Option (Fin D.numFunnels) → Set (GluedSurface Γ D) :=
    Option.elim' (Set.range (gluedIncl D)) (fun j ↦ Set.range (funnelPatch D j))
  have hsc : ∀ o, SecondCountableTopology (U o) := by
    rintro (_ | j)
    · exact (isOpenEmbedding_gluedIncl D).isEmbedding.toHomeomorph.symm.secondCountableTopology
    · exact (isOpenEmbedding_funnelPatch D j).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) ?_ ?_
  · rintro (_ | j)
    · exact (isOpenEmbedding_gluedIncl D).isOpen_range
    · exact (isOpenEmbedding_funnelPatch D j).isOpen_range
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    rcases gluedIncl_or_funnelPatch_cover D x with ⟨p, rfl⟩ | ⟨j, w, rfl⟩
    · exact ⟨none, Set.mem_range_self p⟩
    · exact ⟨some j, Set.mem_range_self w⟩

/-- For any `r₁ ∈ (1, R_j)`, the closed funnel collar `{funnelPatch D j w | ‖w‖ ≤ r₁}` is closed
in `GluedSurface Γ D`. -/
theorem isClosed_funnelSubcollar [DiscreteTopology Γ] (j : Fin D.numFunnels) {r₁ : ℝ}
    (hr₁ : 1 < r₁) (hr₁' : r₁ < D.funnelOuterRadius j) :
    IsClosed (funnelPatch D j '' {w : FunnelPuncturedDisc D j | ‖w.1‖ ≤ r₁}) := by
  rw [← isOpen_compl_iff, isOpen_gluedSurface_iff]
  refine ⟨?_, fun j' ↦ ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro p₀ hp₀
    by_cases hp_sec : p₀ ∈ Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j
    · obtain ⟨z₀, hz₀, rfl⟩ := hp_sec
      obtain ⟨T, hT_diff, hT_eq⟩ := exists_contMDiffAt_funnelCoord D j hz₀
      have hgt : r₁ < ‖(T (Quotient.mk (orbitRel Γ ℍ) z₀)).1‖ := by
        by_contra hle; rw [not_lt] at hle
        obtain ⟨hw, heq⟩ := funnelPatch_funnelToAnnulus D hz₀
        refine hp₀ ⟨T (Quotient.mk (orbitRel Γ ℍ) z₀), hle, ?_⟩
        rw [show T (Quotient.mk (orbitRel Γ ℍ) z₀) =
          ⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z₀ : ℍ) : ℂ), hw⟩ from
          Subtype.ext (hT_eq z₀ hz₀), heq]
      have hU_open : IsOpen (Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j) :=
        (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).isOpenMap _
          (D.isOpen_funnelSector j)
      have hV_open : IsOpen {w : FunnelPuncturedDisc D j | r₁ < ‖w.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
      filter_upwards [hU_open.mem_nhds ⟨z₀, hz₀, rfl⟩,
        hT_diff.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hgt)] with p hpU hpV
      rintro ⟨u, (hu_le : ‖u.1‖ ≤ r₁), hu_eq⟩
      obtain ⟨z, hz, rfl⟩ := hpU
      obtain ⟨hw, heq⟩ := funnelPatch_funnelToAnnulus D hz
      have hsub : T (Quotient.mk (orbitRel Γ ℍ) z) = u := by
        apply funnelPatch_injective D j
        rw [show T (Quotient.mk (orbitRel Γ ℍ) z) =
          ⟨funnelToAnnulus (D.funnelScale j) ((D.funnelScaling j • z : ℍ) : ℂ), hw⟩ from
          Subtype.ext (hT_eq z hz), heq, ← hu_eq]
      have hpV' : r₁ < ‖u.1‖ := by simpa [hsub] using hpV
      exact not_lt_of_ge hu_le hpV'
    · set θ₀ : ℝ := Real.log (D.funnelScale j) * Real.log r₁ / (2 * Real.pi)
      have hθ₀_pos : 0 < θ₀ :=
        div_pos (mul_pos (Real.log_pos (D.one_lt_funnelScale j)) (Real.log_pos hr₁)) Real.two_pi_pos
      have hθ₀_lt : θ₀ < D.funnelAngle j := by
        have hlog : Real.log r₁ < 2 * Real.pi * D.funnelAngle j / Real.log (D.funnelScale j) := by
          have := Real.log_lt_log (zero_lt_one.trans hr₁) hr₁'
          rwa [FunnelCuspDecomposition.funnelOuterRadius_def, Real.log_exp] at this
        rw [div_lt_iff₀ Real.two_pi_pos]
        linarith [(lt_div_iff₀ (Real.log_pos (D.one_lt_funnelScale j))).mp hlog]
      obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_le_of_arg_le_of_le_arg hθ₀_pos hθ₀_lt
        (D.funnelAngle_lt_pi j)
      obtain ⟨z₀, rfl⟩ := Quotient.exists_rep p₀
      have hball_open : IsOpen (Quotient.mk (orbitRel Γ ℍ) '' Metric.ball z₀ δ) :=
        (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).isOpenMap _ Metric.isOpen_ball
      filter_upwards [hball_open.mem_nhds ⟨z₀, Metric.mem_ball_self hδ, rfl⟩] with p hpB
      rintro ⟨u, (hu_le : ‖u.1‖ ≤ r₁), hu_eq⟩
      obtain ⟨z, hz, rfl⟩ := hpB
      by_cases hu1 : ‖u.1‖ ≤ 1
      · rw [funnelPatch_of_norm_le_one D j u hu1, gluedIncl_def] at hu_eq
        exact Sum.inr_ne_inl hu_eq
      · rw [funnelPatch_of_one_lt_norm D j u (lt_of_not_ge hu1), gluedIncl_def] at hu_eq
        obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (Sum.inl.inj hu_eq)))
        have hs := annulusToFunnel_mem_sector_and_rightInv (D.one_lt_funnelScale j)
          (D.funnelAngle_lt_pi j).le (lt_of_not_ge hu1) u.2.2
        have harg_le : ((D.funnelScaling j • (g • z) : ℍ) : ℂ).arg ≤ θ₀ := by
          rw [hg, smul_inv_smul]
          have hnorm_eq : ‖funnelToAnnulus (D.funnelScale j)
              (annulusToFunnel (D.funnelScale j) u.1)‖ = ‖u.1‖ := congrArg norm hs.2.2
          rw [norm_funnelToAnnulus] at hnorm_eq
          have hlog_eq : 2 * Real.pi * (annulusToFunnel (D.funnelScale j) u.1).arg /
              Real.log (D.funnelScale j) = Real.log ‖u.1‖ := by
            rw [← Real.log_exp (2 * Real.pi * _ / _), hnorm_eq]
          have hmul : 2 * Real.pi * (annulusToFunnel (D.funnelScale j) u.1).arg =
              Real.log (D.funnelScale j) * Real.log ‖u.1‖ := by
            have := congrArg (· * Real.log (D.funnelScale j)) hlog_eq
            rw [div_mul_cancel₀ _ (Real.log_pos (D.one_lt_funnelScale j)).ne'] at this
            linarith
          rw [le_div_iff₀ Real.two_pi_pos]
          have hle_mul := mul_le_mul_of_nonneg_left (Real.log_le_log u.2.1 hu_le)
            (Real.log_pos (D.one_lt_funnelScale j)).le
          linarith
        have harg_ge : D.funnelAngle j ≤ ((D.funnelScaling j • (g • z₀) : ℍ) : ℂ).arg := by
          by_contra hlt; rw [not_le] at hlt
          exact hp_sec ⟨g • z₀, hlt,
            Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, rfl⟩))⟩
        have hdist := hsep _ _ harg_le harg_ge
        rw [dist_smul, Subgroup.smul_def, Subgroup.smul_def, dist_smul] at hdist
        exact not_lt_of_ge hdist (Metric.mem_ball.mp hz)
  · by_cases hjj' : j' = j
    · subst hjj'
      have heq : funnelPatch D j' ⁻¹'
          (funnelPatch D j' '' {w : FunnelPuncturedDisc D j' | ‖w.1‖ ≤ r₁})ᶜ =
          {w : FunnelPuncturedDisc D j' | r₁ < ‖w.1‖} := by
        ext w
        rw [Set.mem_preimage, Set.mem_compl_iff,
          (funnelPatch_injective D j').mem_set_image, mem_ofPred_eq, mem_ofPred_eq, not_le]
      rw [heq]
      exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
    · have heq : funnelPatch D j' ⁻¹'
          (funnelPatch D j '' {w : FunnelPuncturedDisc D j | ‖w.1‖ ≤ r₁})ᶜ = Set.univ := by
        ext w; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ, iff_true]
        rintro ⟨w', -, h⟩
        exact Set.disjoint_left.mp (disjoint_range_funnelPatch D hjj') ⟨w, rfl⟩ ⟨w', h⟩
      rw [heq]; exact isOpen_univ

private theorem t2_inl_inr [DiscreteTopology Γ] (p : orbitRel.Quotient Γ ℍ)
    (j : Fin D.numFunnels) (w : {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ ≤ 1}) :
    ∃ U V : Set (GluedSurface Γ D), IsOpen U ∧ IsOpen V ∧
      Sum.inl p ∈ U ∧ Sum.inr ⟨j, w⟩ ∈ V ∧ Disjoint U V := by
  let u₂ : FunnelPuncturedDisc D j :=
    ⟨w.1, w.2.1, w.2.2.trans_lt (D.one_lt_funnelOuterRadius j)⟩
  have hu₂ : funnelPatch D j u₂ = Sum.inr ⟨j, w⟩ := funnelPatch_of_norm_le_one D j u₂ w.2.2
  by_cases hp : p ∈ Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j
  · rw [← gluedIncl_preimage_range_funnelPatch] at hp
    obtain ⟨u₁, hu₁⟩ := hp
    have hne : u₁ ≠ u₂ := fun h ↦ Sum.inl_ne_inr (hu₁.symm.trans ((congrArg _ h).trans hu₂))
    obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hne
    exact ⟨funnelPatch D j '' U, funnelPatch D j '' V,
      (isOpenEmbedding_funnelPatch D j).isOpenMap _ hUo,
      (isOpenEmbedding_funnelPatch D j).isOpenMap _ hVo,
      ⟨u₁, h1, hu₁⟩, ⟨u₂, h2, hu₂⟩,
      Set.disjoint_image_of_injective (funnelPatch_injective D j) hdisj⟩
  · set r₁ : ℝ := (1 + D.funnelOuterRadius j) / 2
    have hR : 1 < D.funnelOuterRadius j := D.one_lt_funnelOuterRadius j
    have hr₁ : 1 < r₁ := by dsimp only [r₁]; linarith
    have hr₁' : r₁ < D.funnelOuterRadius j := by dsimp only [r₁]; linarith
    refine ⟨(funnelPatch D j '' {u : FunnelPuncturedDisc D j | ‖u.1‖ ≤ r₁})ᶜ,
      funnelPatch D j '' {u : FunnelPuncturedDisc D j | ‖u.1‖ < r₁},
      (isClosed_funnelSubcollar D j hr₁ hr₁').isOpen_compl,
      (isOpenEmbedding_funnelPatch D j).isOpenMap _
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const),
      ?_, ⟨u₂, w.2.2.trans_lt hr₁, hu₂⟩, ?_⟩
    · rintro ⟨u, -, hu_eq⟩
      exact hp (by rw [← gluedIncl_preimage_range_funnelPatch]; exact ⟨u, hu_eq⟩)
    · rw [Set.disjoint_left]
      rintro x hx ⟨u, (hu : ‖u.1‖ < r₁), rfl⟩
      exact hx ⟨u, hu.le, rfl⟩

/-- `GluedSurface Γ D` is Hausdorff (`T2Space`). -/
instance instT2SpaceGluedSurface [DiscreteTopology Γ] : T2Space (GluedSurface Γ D) where
  t2 x y hxy := by
    rcases x with p | ⟨j₁, w₁⟩ <;> rcases y with q | ⟨j₂, w₂⟩
    · obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ :=
        t2_separation (fun h ↦ hxy (congrArg Sum.inl h))
      exact ⟨gluedIncl D '' U, gluedIncl D '' V,
        (isOpenEmbedding_gluedIncl D).isOpenMap _ hUo,
        (isOpenEmbedding_gluedIncl D).isOpenMap _ hVo,
        ⟨p, hpU, rfl⟩, ⟨q, hqV, rfl⟩, Set.disjoint_image_of_injective (gluedIncl_injective D) hdisj⟩
    · exact t2_inl_inr D p j₂ w₂
    · obtain ⟨U, V, hUo, hVo, hqU, hwV, hdisj⟩ := t2_inl_inr D q j₁ w₁
      exact ⟨V, U, hVo, hUo, hwV, hqU, hdisj.symm⟩
    · by_cases hj : j₁ = j₂
      · subst hj
        let u₁ : FunnelPuncturedDisc D j₁ :=
          ⟨w₁.1, w₁.2.1, w₁.2.2.trans_lt (D.one_lt_funnelOuterRadius j₁)⟩
        let u₂ : FunnelPuncturedDisc D j₁ :=
          ⟨w₂.1, w₂.2.1, w₂.2.2.trans_lt (D.one_lt_funnelOuterRadius j₁)⟩
        have hu₁ : funnelPatch D j₁ u₁ = Sum.inr ⟨j₁, w₁⟩ :=
          funnelPatch_of_norm_le_one D j₁ u₁ w₁.2.2
        have hu₂ : funnelPatch D j₁ u₂ = Sum.inr ⟨j₁, w₂⟩ :=
          funnelPatch_of_norm_le_one D j₁ u₂ w₂.2.2
        obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ :=
          t2_separation (fun h ↦ hxy (hu₁.symm.trans ((congrArg _ h).trans hu₂)))
        exact ⟨funnelPatch D j₁ '' U, funnelPatch D j₁ '' V,
          (isOpenEmbedding_funnelPatch D j₁).isOpenMap _ hUo,
          (isOpenEmbedding_funnelPatch D j₁).isOpenMap _ hVo,
          ⟨u₁, h1, hu₁⟩, ⟨u₂, h2, hu₂⟩,
          Set.disjoint_image_of_injective (funnelPatch_injective D j₁) hdisj⟩
      · exact ⟨Set.range (funnelPatch D j₁), Set.range (funnelPatch D j₂),
          (isOpenEmbedding_funnelPatch D j₁).isOpen_range,
          (isOpenEmbedding_funnelPatch D j₂).isOpen_range,
          ⟨⟨w₁.1, w₁.2.1, w₁.2.2.trans_lt (D.one_lt_funnelOuterRadius j₁)⟩,
            funnelPatch_of_norm_le_one D j₁ _ w₁.2.2⟩,
          ⟨⟨w₂.1, w₂.2.1, w₂.2.2.trans_lt (D.one_lt_funnelOuterRadius j₂)⟩,
            funnelPatch_of_norm_le_one D j₂ _ w₂.2.2⟩,
          disjoint_range_funnelPatch D hj⟩

/-- The punctured disc `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R}` is path-connected for every `R > 0`. -/
private theorem isPathConnected_puncturedDisc {R : ℝ} (hR : 0 < R) :
    IsPathConnected {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} := by
  have hbase : ((R / 2 : ℝ) : ℂ) ∈ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} := by
    rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ⟨by positivity, by linarith⟩
  refine ⟨((R / 2 : ℝ) : ℂ), hbase, fun w hw ↦ ?_⟩
  let γ₁ : Path ((R / 2 : ℝ) : ℂ) ((‖w‖ : ℝ) : ℂ) :=
    { toFun t := (((1 - (t : ℝ)) * (R / 2) + (t : ℝ) * ‖w‖ : ℝ) : ℂ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let γ₂ : Path ((‖w‖ : ℝ) : ℂ) w :=
    { toFun t := (‖w‖ : ℂ) * Complex.exp ((t : ℝ) * w.arg * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa [mul_comm, mul_assoc] using Complex.norm_mul_exp_arg_mul_I w }
  have hγ₁ : ∀ s : unitInterval, γ₁ s ∈ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} := fun s ↦ by
    have hval : 0 < (1 - (s : ℝ)) * (R / 2) + (s : ℝ) * ‖w‖ := by
      rcases eq_or_lt_of_le s.2.1 with hs0 | hspos <;> nlinarith [s.2.2, hR, hw.1]
    have hlt : (1 - (s : ℝ)) * (R / 2) + (s : ℝ) * ‖w‖ < R := by
      rcases eq_or_lt_of_le s.2.1 with hs0 | hspos <;> nlinarith [s.2.2, hR, hw.2]
    change 0 < ‖(((1 - (s : ℝ)) * (R / 2) + (s : ℝ) * ‖w‖ : ℝ) : ℂ)‖ ∧
      ‖(((1 - (s : ℝ)) * (R / 2) + (s : ℝ) * ‖w‖ : ℝ) : ℂ)‖ < R
    rw [Complex.norm_real, Real.norm_of_nonneg hval.le]; exact ⟨hval, hlt⟩
  have hγ₂ : ∀ s : unitInterval, γ₂ s ∈ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} := fun s ↦ by
    change 0 < ‖(‖w‖ : ℂ) * Complex.exp ((s : ℂ) * w.arg * Complex.I)‖ ∧
      ‖(‖w‖ : ℂ) * Complex.exp ((s : ℂ) * w.arg * Complex.I)‖ < R
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.1.le,
      show (s : ℂ) * w.arg * Complex.I = (((s : ℝ) * w.arg : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hw
  exact (JoinedIn.trans ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩)

/-- `GluedSurface Γ D` is path-connected. -/
instance instPathConnectedSpaceGluedSurface :
    PathConnectedSpace (GluedSurface Γ D) := by
  have hpc_Q : PathConnectedSpace (orbitRel.Quotient Γ ℍ) :=
    pathConnectedSpace_iff_univ.mpr <| by
      rw [← Set.image_univ_of_surjective Quotient.mk''_surjective]
      exact (pathConnectedSpace_iff_univ.mp (inferInstance : PathConnectedSpace ℍ)).image
        continuous_quotient_mk'
  have hpc_inl : IsPathConnected (Set.range (gluedIncl D)) := by
    rw [← Set.image_univ]
    exact (pathConnectedSpace_iff_univ.mp hpc_Q).image (continuous_gluedIncl D)
  refine pathConnectedSpace_iff_univ.mpr
    ⟨gluedIncl D (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I), trivial, fun x _ ↦ ?_⟩
  rcases gluedIncl_or_funnelPatch_cover D x with ⟨p, rfl⟩ | ⟨j, w, rfl⟩
  · exact (hpc_inl.joinedIn _ (Set.mem_range_self _) _ (Set.mem_range_self _)).mono
      (Set.subset_univ _)
  · set rmid : ℝ := (1 + D.funnelOuterRadius j) / 2
    have hR : 1 < D.funnelOuterRadius j := D.one_lt_funnelOuterRadius j
    have hrmid_gt : 1 < rmid := by dsimp only [rmid]; linarith
    have hrmid_lt : rmid < D.funnelOuterRadius j := by dsimp only [rmid]; linarith
    let w_mid : FunnelPuncturedDisc D j := ⟨(rmid : ℂ), by
      rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨zero_lt_one.trans hrmid_gt, hrmid_lt⟩⟩
    have hmid_inl : funnelPatch D j w_mid ∈ Set.range (gluedIncl D) := by
      rw [funnelPatch_of_one_lt_norm D j w_mid (by
        change 1 < ‖(rmid : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hrmid_gt)]
      exact Set.mem_range_self _
    have hj1 : JoinedIn Set.univ (gluedIncl D (Quotient.mk (orbitRel Γ ℍ) UpperHalfPlane.I))
        (funnelPatch D j w_mid) :=
      (hpc_inl.joinedIn _ (Set.mem_range_self _) _ hmid_inl).mono (Set.subset_univ _)
    have hpc_P : IsPathConnected (Set.univ : Set (FunnelPuncturedDisc D j)) :=
      pathConnectedSpace_iff_univ.mp
        (isPathConnected_iff_pathConnectedSpace.mp
          (isPathConnected_puncturedDisc (D.funnelOuterRadius_pos j)))
    have hj2 := ((hpc_P.image (continuous_funnelPatch D j)).joinedIn _ ⟨w_mid, trivial, rfl⟩ _
      ⟨w, trivial, rfl⟩).mono (Set.subset_univ _)
    exact hj1.trans hj2

/-- Indexed family of pieces covering `GluedSurface Γ D`: `none` is `Γ \ ℍ` and `some j` is the
`j`-th punctured disc `FunnelPuncturedDisc D j`. -/
def GluedPiece (Γ : Subgroup PSL(2, ℝ)) (D : FunnelCuspDecomposition Γ) :
    Option (Fin D.numFunnels) → Type
  | none => orbitRel.Quotient Γ ℍ
  | some j => FunnelPuncturedDisc D j

/-- Topology on each gluing piece `GluedPiece Γ D idx`. -/
instance instTopologicalSpaceGluedPiece (D : FunnelCuspDecomposition Γ) :
    ∀ idx, TopologicalSpace (GluedPiece Γ D idx)
  | none => inferInstanceAs (TopologicalSpace (orbitRel.Quotient Γ ℍ))
  | some j => inferInstanceAs (TopologicalSpace (FunnelPuncturedDisc D j))

/-- Complex charted-space structure on each gluing piece `GluedPiece Γ D idx`. -/
instance instChartedSpaceGluedPiece [DiscreteTopology Γ] (D : FunnelCuspDecomposition Γ) :
    ∀ idx, ChartedSpace ℂ (GluedPiece Γ D idx)
  | none => inferInstanceAs (ChartedSpace ℂ (orbitRel.Quotient Γ ℍ))
  | some j => instChartedSpaceFunnelPuncturedDisc D j

/-- Complex-analytic manifold structure on each gluing piece `GluedPiece Γ D idx`. -/
instance instIsManifoldGluedPiece [DiscreteTopology Γ] (D : FunnelCuspDecomposition Γ) :
    ∀ idx, IsManifold 𝓘(ℂ) ω (GluedPiece Γ D idx)
  | none => inferInstanceAs (IsManifold 𝓘(ℂ) ω (orbitRel.Quotient Γ ℍ))
  | some j => instIsManifoldFunnelPuncturedDisc D j

/-- Canonical open embedding of each gluing piece into `GluedSurface Γ D`. -/
def gluedPieceMap (D : FunnelCuspDecomposition Γ) :
    ∀ idx, GluedPiece Γ D idx → GluedSurface Γ D
  | none => gluedIncl D
  | some j => funnelPatch D j

/-- On `none`, `gluedPieceMap D` is the inclusion `gluedIncl D`. -/
@[simp]
theorem gluedPieceMap_none : gluedPieceMap D none = gluedIncl D := rfl

/-- On `some j`, `gluedPieceMap D` is the `j`-th patch `funnelPatch D j`. -/
@[simp]
theorem gluedPieceMap_some (j : Fin D.numFunnels) : gluedPieceMap D (some j) = funnelPatch D j :=
  rfl

/-- Every gluing piece map `gluedPieceMap D idx` is an open embedding. -/
theorem isOpenEmbedding_gluedPieceMap [DiscreteTopology Γ] :
    ∀ idx, IsOpenEmbedding (gluedPieceMap D idx)
  | none => isOpenEmbedding_gluedIncl D
  | some j => isOpenEmbedding_funnelPatch D j

/-- The gluing piece maps `gluedPieceMap D idx` jointly cover `GluedSurface Γ D`. -/
theorem gluedPieceMap_cover :
    ∀ x : GluedSurface Γ D, ∃ idx y, gluedPieceMap D idx y = x := fun x ↦ by
  rcases gluedIncl_or_funnelPatch_cover D x with ⟨p, hp⟩ | ⟨j, w, hw⟩
  · exact ⟨none, p, hp⟩
  · exact ⟨some j, w, hw⟩

private theorem gluedPieceMap_holomorphic_transitions [DiscreteTopology Γ] :
    ∀ (i k : Option (Fin D.numFunnels)) (x : GluedPiece Γ D i) (y : GluedPiece Γ D k),
      gluedPieceMap D i x = gluedPieceMap D k y →
      ∃ T : GluedPiece Γ D i → GluedPiece Γ D k,
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧
        gluedPieceMap D k ∘ T =ᶠ[𝓝 x] gluedPieceMap D i := by
  rintro (_ | j₁) (_ | j₂) x y hxy
  · exact ⟨id, contMDiffAt_id, EventuallyEq.rfl⟩
  · have hx_sec : x ∈ Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j₂ := by
      rw [← gluedIncl_preimage_range_funnelPatch]; exact ⟨y, hxy.symm⟩
    obtain ⟨z₀, hz₀, rfl⟩ := hx_sec
    obtain ⟨T, hT_diff, hT_eq⟩ := exists_contMDiffAt_funnelCoord D j₂ hz₀
    refine ⟨T, hT_diff, ?_⟩
    have hU_open : IsOpen (Quotient.mk (orbitRel Γ ℍ) '' D.funnelSector j₂) :=
      (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).isOpenMap _
        (D.isOpen_funnelSector j₂)
    filter_upwards [hU_open.mem_nhds ⟨z₀, hz₀, rfl⟩] with p hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨hw, heq⟩ := funnelPatch_funnelToAnnulus D hz
    change funnelPatch D j₂ (T (Quotient.mk (orbitRel Γ ℍ) z)) =
      gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z)
    rw [show T (Quotient.mk (orbitRel Γ ℍ) z) =
      ⟨funnelToAnnulus (D.funnelScale j₂) ((D.funnelScaling j₂ • z : ℍ) : ℂ), hw⟩ from
      Subtype.ext (hT_eq z hz), heq]
  · have hx1 : 1 < ‖x.1‖ := by
      have : x ∈ funnelPatch D j₁ ⁻¹' Set.range (gluedIncl D) := ⟨y, hxy.symm⟩
      rwa [funnelPatch_preimage_range_gluedIncl] at this
    exact exists_contMDiffAt_funnelAnnulusToQuotient D j₁ x hx1
  · by_cases hjj : j₁ = j₂
    · subst hjj; exact ⟨id, contMDiffAt_id, EventuallyEq.rfl⟩
    · exact (Set.disjoint_left.mp (disjoint_range_funnelPatch D hjj) ⟨x, rfl⟩ ⟨y, hxy.symm⟩).elim

/-- The complex charted-space structure on `GluedSurface Γ D` glued from `Γ \ ℍ` and the
punctured discs `FunnelPuncturedDisc D j`. -/
@[instance_reducible]
instance instChartedSpaceGluedSurface [DiscreteTopology Γ] :
    ChartedSpace ℂ (GluedSurface Γ D) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_gluedPieceMap D) (gluedPieceMap_cover D)

/-- **`GluedSurface Γ D` is a complex-analytic 1-manifold (Riemann surface).** -/
instance instIsManifoldGluedSurface [DiscreteTopology Γ] :
    IsManifold 𝓘(ℂ) ω (GluedSurface Γ D) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_gluedPieceMap D)
    (gluedPieceMap_cover D) (gluedPieceMap_holomorphic_transitions D)

/-- The open inclusion `gluedIncl D : Γ \ ℍ → GluedSurface Γ D` is complex-analytic (`C^ω`). -/
theorem contMDiff_gluedIncl [DiscreteTopology Γ] :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (gluedIncl D) :=
  TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_gluedPieceMap D)
    (gluedPieceMap_cover D) (gluedPieceMap_holomorphic_transitions D) none

/-- The open inclusion `gluedIncl D : Γ \ ℍ → GluedSurface Γ D` is holomorphic. -/
theorem mdifferentiable_gluedIncl [DiscreteTopology Γ] :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (gluedIncl D) :=
  ((contMDiff_gluedIncl D).of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero

/-- Every punctured-disc gluing patch `funnelPatch D j` is complex-analytic (`C^ω`). -/
theorem contMDiff_funnelPatch [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (funnelPatch D j) :=
  TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_gluedPieceMap D)
    (gluedPieceMap_cover D) (gluedPieceMap_holomorphic_transitions D) (some j)

/-- Every punctured-disc gluing patch `funnelPatch D j` is holomorphic. -/
theorem mdifferentiable_funnelPatch [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (funnelPatch D j) :=
  ((contMDiff_funnelPatch D j).of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero

/-- The `j`-th funnel coordinate chart on `GluedSurface Γ D`, mapping `range (funnelPatch D j)`
homeomorphically onto the punctured disc `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R_j}`. -/
def funnelChart [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    OpenPartialHomeomorph (GluedSurface Γ D) ℂ :=
  ((isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    _).lift_openEmbedding (isOpenEmbedding_funnelPatch D j)

/-- Definitional unfolding of `funnelChart`. -/
theorem funnelChart_def [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    funnelChart D j =
      ((isOpen_funnelPuncturedDisc D j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        _).lift_openEmbedding (isOpenEmbedding_funnelPatch D j) := rfl

/-- The source of `funnelChart D j` is `Set.range (funnelPatch D j)`. -/
@[simp]
theorem funnelChart_source [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    (funnelChart D j).source = Set.range (funnelPatch D j) := by
  simp [funnelChart_def]

/-- The target of `funnelChart D j` is `{w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R_j}`. -/
@[simp]
theorem funnelChart_target [DiscreteTopology Γ] (j : Fin D.numFunnels) :
    (funnelChart D j).target = {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < D.funnelOuterRadius j} := by
  simp [funnelChart_def]

/-- Evaluating `funnelChart D j` on `funnelPatch D j w` recovers `w.1`. -/
@[simp]
theorem funnelChart_apply_funnelPatch [DiscreteTopology Γ] (j : Fin D.numFunnels)
    (w : FunnelPuncturedDisc D j) : funnelChart D j (funnelPatch D j w) = w.1 := by
  rw [funnelChart_def, OpenPartialHomeomorph.lift_openEmbedding_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

/-- Evaluating `(funnelChart D j).symm` on `w.1` recovers `funnelPatch D j w`. -/
@[simp]
theorem funnelChart_symm_apply [DiscreteTopology Γ] (j : Fin D.numFunnels)
    (w : FunnelPuncturedDisc D j) : (funnelChart D j).symm w.1 = funnelPatch D j w := by
  rw [funnelChart_def, OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

end GluedSurfaceConstruction

end Fuchsian
