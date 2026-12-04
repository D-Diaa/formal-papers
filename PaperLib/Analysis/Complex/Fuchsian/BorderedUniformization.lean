/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.ThickThinCollar
public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.Interior

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus

/-!
# Bordered Riemann Surface Uniformization and the Cayley Bridge

This module develops uniformization and bordered-interior foundations for Riemann surfaces
together with the Cayley unit-disc bridge for marked Fuchsian translation lengths under standard
Lean axioms:

1. **Exclusive Poincaré–Koebe uniformization trichotomy and bordered Riemann surface interiors**
   (`PaperLib.Complex.poincareKoebe_exclusive_trichotomy`,
   `PaperLib.Complex.borderedInteriorClosedUpperHalfPlaneEquiv`,
   `PaperLib.Complex.borderedInteriorClosedUpperHalfPlaneBiholomorph`,
   `PaperLib.Complex.isSimplyConnectedSpace_borderedInterior_closedUpperHalfPlane`):
   every covering-simply-connected Hausdorff second-countable Riemann surface is biholomorphic to
   **exactly one** of `OnePoint ℂ`, `ℂ`, or `ℍ`; every bordered Riemann surface `M` has an analytic
   boundaryless interior `TauCeti.borderedInterior M`, and on `TauCeti.ClosedUpperHalfPlane` its
   interior is canonically biholomorphic to `ℍ`.
2. **Cayley curvature-`-1` vs curvature-`-4` translation-length bridge**
   (`PaperLib.Fuchsian.cayleyDiscPoint`,
   `PaperLib.Fuchsian.dist_eq_two_mul_hyperbolicDist_cayleyDiscPoint`,
   `PaperLib.Fuchsian.markedTranslationLength_le_two_mul_hyperbolicDist_cayleyDiscPoint`).

## Main definitions

* `PaperLib.Complex.borderedInteriorClosedUpperHalfPlaneEquiv`: canonical bijection identifying
  `TauCeti.borderedInterior TauCeti.ClosedUpperHalfPlane` with `ℍ`.
* `PaperLib.Complex.borderedInteriorClosedUpperHalfPlaneBiholomorph`: canonical biholomorphism
  between `TauCeti.borderedInterior TauCeti.ClosedUpperHalfPlane` and `ℍ`.
* `PaperLib.Fuchsian.cayleyDiscPoint`: Cayley map `z ↦ (z - i) / (z + i)` from `ℍ` into `ℂ`
  taking values in the open unit disc.

## Main results

* `PaperLib.Complex.poincareKoebe_exclusive_trichotomy`: existence and pairwise mutual exclusion of
  the three Poincaré–Koebe model surfaces `OnePoint ℂ`, `ℂ`, and `ℍ`.
* `PaperLib.Complex.coe_borderedInteriorClosedUpperHalfPlaneEquiv`,
  `PaperLib.Complex.coe_borderedInteriorClosedUpperHalfPlaneEquiv_symm`,
  `PaperLib.Complex.coe_borderedInteriorClosedUpperHalfPlaneBiholomorph`,
  `PaperLib.Complex.coe_borderedInteriorClosedUpperHalfPlaneBiholomorph_symm`: coordinate
  evaluations of the bordered upper half-plane interior equivalence and biholomorphism.
* `PaperLib.Complex.isSimplyConnectedSpace_borderedInterior_closedUpperHalfPlane`: covering simple
  connectivity of `TauCeti.borderedInterior TauCeti.ClosedUpperHalfPlane`.
* `PaperLib.Fuchsian.cayleyDiscPoint_apply`,
  `PaperLib.Fuchsian.norm_cayleyDiscPoint_lt_one`, `PaperLib.Fuchsian.cayleyDiscPoint_mem_ball`,
  `PaperLib.Fuchsian.continuous_cayleyDiscPoint`, `PaperLib.Fuchsian.cayleyDiscPoint_injective`:
  rational formula, open-unit-disc range, continuity, and injectivity of `cayleyDiscPoint`.
* `PaperLib.Fuchsian.dist_eq_two_mul_hyperbolicDist_cayleyDiscPoint`: exact factor-of-`2` relation
  between curvature-`-1` upper half-plane distance and curvature-`-4` unit-disc
  `TauCeti.hyperbolicDist`.
* `PaperLib.Fuchsian.markedTranslationLength_le_two_mul_hyperbolicDist_cayleyDiscPoint`: upper
  bound on marked Fuchsian translation lengths via `cayleyDiscPoint`.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, New York, 1979, Chapter 3, §3.
* L. V. Ahlfors and L. Sario, *Riemann Surfaces*, Princeton University Press, Princeton, NJ, 1960.
* A. F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics, vol. 91,
  Springer-Verlag, New York, 1983, ISBN 0-387-90788-2.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., Springer, New York, 1992.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press,
  ISBN 0-521-79540-0, Zbl 1044.55001.
* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), 2nd ed. 2013, Graduate Texts in
  Mathematics, vol. 218, Springer New York, doi:10.1007/978-1-4419-9982-5.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications, vol. 52, American Mathematical Society, Providence, RI, 2012,
  Section 2.4 and Appendix C.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  ISBN 0-07-100276-6.

## Tags

Riemann surface, Poincaré–Koebe uniformization, bordered Riemann surface, Cayley transform,
Fuchsian group, translation length
-/

public section

noncomputable section

open Metric Set TopologicalSpace UpperHalfPlane
open scoped ContDiff Manifold OnePoint Topology UpperHalfPlane

/-! ### 1. Exclusive Poincaré–Koebe Trichotomy and Bordered Riemann Surface Interiors -/

namespace PaperLib.Complex

open TauCeti
open _root_.Complex (continuous_im isEmpty_biholomorph_complex_upperHalfPlane
  isEmpty_biholomorph_riemannSphere_complex isEmpty_biholomorph_riemannSphere_upperHalfPlane
  isSimplyConnectedSpace_upperHalfPlane poincareKoebe_uniformization)

/-- **Exclusive Poincaré–Koebe Uniformization Trichotomy**: every covering-simply-connected
Hausdorff second-countable Riemann surface `S` is biholomorphic to at least one, and **at most
one**, of the three canonical models `OnePoint ℂ`, `ℂ`, and `ℍ`. -/
theorem poincareKoebe_exclusive_trichotomy
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] [SecondCountableTopology S] (hsc : IsSimplyConnectedSpace S) :
    (Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
      Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
      Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) ∧
    ¬ (Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∧ Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
    ¬ (Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∧ Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) ∧
    ¬ (Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∧ Nonempty (S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) := by
  refine ⟨poincareKoebe_uniformization S hsc, ?_, ?_, ?_⟩
  · rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
    exact isEmpty_biholomorph_riemannSphere_complex.false (e₁.symm.trans e₂)
  · rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
    exact isEmpty_biholomorph_riemannSphere_upperHalfPlane.false (e₁.symm.trans e₂)
  · rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
    exact isEmpty_biholomorph_complex_upperHalfPlane.false (e₁.symm.trans e₂)

/-- Underlying bijection identifying `borderedInterior ClosedUpperHalfPlane` with `ℍ`. -/
def borderedInteriorClosedUpperHalfPlaneEquiv :
    borderedInterior ClosedUpperHalfPlane ≃ ℍ where
  toFun z := ⟨(z.1 : ℂ), ClosedUpperHalfPlane.mem_borderedInterior_iff.mp z.2⟩
  invFun w := ⟨⟨(w : ℂ), w.im_pos.le⟩,
    ClosedUpperHalfPlane.mem_borderedInterior_iff.mpr w.im_pos⟩
  left_inv z := by ext; rfl
  right_inv w := by ext; rfl

/-- Complex-coordinate evaluation of `borderedInteriorClosedUpperHalfPlaneEquiv`. -/
@[simp, grind =]
theorem coe_borderedInteriorClosedUpperHalfPlaneEquiv
    (z : borderedInterior ClosedUpperHalfPlane) :
    (borderedInteriorClosedUpperHalfPlaneEquiv z : ℂ) = (z.1 : ℂ) := by
  rfl

/-- Complex-coordinate evaluation of `borderedInteriorClosedUpperHalfPlaneEquiv.symm`. -/
@[simp, grind =]
theorem coe_borderedInteriorClosedUpperHalfPlaneEquiv_symm (w : ℍ) :
    ((borderedInteriorClosedUpperHalfPlaneEquiv.symm w).1 : ℂ) = (w : ℂ) := by
  rfl

/-- Canonical biholomorphism between the complex-analytic interior of `ClosedUpperHalfPlane` and
the open upper half-plane `ℍ`. -/
def borderedInteriorClosedUpperHalfPlaneBiholomorph :
    borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toEquiv := borderedInteriorClosedUpperHalfPlaneEquiv
  contMDiff_toFun := by
    refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe fun x ↦ ?_
    rw [_root_.contMDiffAt_iff]
    refine ⟨(continuous_subtype_val.comp continuous_subtype_val).continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    have hx_im : 0 < ((extChartAt 𝓘(ℂ) x) x).im := by
      rw [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply,
        ClosedUpperHalfPlane.chartAt_borderedInterior_eq_coe]
      exact ClosedUpperHalfPlane.mem_borderedInterior_iff.mp x.2
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx_im)] with z hz
    have hztgt : z ∈ (chartAt ℂ x).target := by
      rw [ClosedUpperHalfPlane.chartAt_borderedInterior_target_eq]; exact hz
    have hsymm : (((chartAt ℂ x).symm z : borderedInterior ClosedUpperHalfPlane).1 : ℂ) = z := by
      have h1 := congrArg (fun y : ClosedUpperHalfPlane ↦ (y : ℂ))
        (chartAt_borderedInterior_symm_apply x hztgt)
      simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply, id_eq,
        coe_closedUpperHalfPlaneModel_symm_of_im_nonneg (le_of_lt hz)] using h1
    simpa only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, id_eq,
      coe_borderedInteriorClosedUpperHalfPlaneEquiv] using hsymm
  contMDiff_invFun w := by
    have hcont : Continuous borderedInteriorClosedUpperHalfPlaneEquiv.symm :=
      Continuous.subtype_mk
        (Continuous.subtype_mk UpperHalfPlane.continuous_coe fun u ↦ u.im_pos.le)
        (fun u ↦ ClosedUpperHalfPlane.mem_borderedInterior_iff.mpr u.im_pos)
    rw [_root_.contMDiffAt_iff]
    refine ⟨hcont.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    have hmem_tgt : (extChartAt 𝓘(ℂ) w) w ∈ (chartAt ℂ w).target := by
      simpa [extChartAt_coe] using mem_chart_target ℂ w
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ w).open_target.mem_nhds hmem_tgt)] with z hz
    have hright : ((chartAt ℂ w).symm z : ℂ) = z := (chartAt ℂ w).right_inv hz
    simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      ClosedUpperHalfPlane.chartAt_borderedInterior_eq_coe,
      coe_borderedInteriorClosedUpperHalfPlaneEquiv_symm, hright, id_eq]

/-- Evaluation of `borderedInteriorClosedUpperHalfPlaneBiholomorph` on complex coordinates. -/
@[simp, grind =]
theorem coe_borderedInteriorClosedUpperHalfPlaneBiholomorph
    (z : borderedInterior ClosedUpperHalfPlane) :
    ((borderedInteriorClosedUpperHalfPlaneBiholomorph z : ℍ) : ℂ) = (z.1 : ℂ) := by
  rfl

/-- Evaluation of `borderedInteriorClosedUpperHalfPlaneBiholomorph.symm` on complex coordinates. -/
@[simp, grind =]
theorem coe_borderedInteriorClosedUpperHalfPlaneBiholomorph_symm (w : ℍ) :
    ((borderedInteriorClosedUpperHalfPlaneBiholomorph.symm w).1 : ℂ) = (w : ℂ) := by
  rfl

/-- Covering simple connectivity of `borderedInterior ClosedUpperHalfPlane`. -/
theorem isSimplyConnectedSpace_borderedInterior_closedUpperHalfPlane :
    IsSimplyConnectedSpace (borderedInterior ClosedUpperHalfPlane) :=
  isSimplyConnectedSpace_of_homeomorph
    borderedInteriorClosedUpperHalfPlaneBiholomorph.symm.toHomeomorph
    isSimplyConnectedSpace_upperHalfPlane

example :
    (Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
      Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
      Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) ∧
    ¬ (Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∧
      Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
    ¬ (Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∧
      Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) ∧
    ¬ (Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∧
      Nonempty (borderedInterior ClosedUpperHalfPlane ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)) :=
  poincareKoebe_exclusive_trichotomy (borderedInterior ClosedUpperHalfPlane)
    isSimplyConnectedSpace_borderedInterior_closedUpperHalfPlane

end PaperLib.Complex

/-! ### 2. Curvature-`-1` vs Curvature-`-4` Cayley Translation-Length Bridge -/

namespace PaperLib.Fuchsian

open _root_.Complex (cayleyBiholomorphBallUpperHalfPlane
  cayleyBiholomorphBallUpperHalfPlane_symm_apply)
open _root_.Fuchsian (dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley markedTranslationLength
  markedTranslationLength_def)

/-- Cayley map `z ↦ (z - i) / (z + i)` from `ℍ` into `ℂ` (taking values in the open unit disc). -/
def cayleyDiscPoint (z : ℍ) : ℂ :=
  (cayleyBiholomorphBallUpperHalfPlane.symm z : ℂ)

/-- Explicit rational formula for `PaperLib.Fuchsian.cayleyDiscPoint`. -/
@[simp, grind =]
theorem cayleyDiscPoint_apply (z : ℍ) :
    cayleyDiscPoint z = ((z : ℂ) - _root_.Complex.I) / ((z : ℂ) + _root_.Complex.I) :=
  cayleyBiholomorphBallUpperHalfPlane_symm_apply z

/-- Every `cayleyDiscPoint z` lies strictly inside the open unit disc `‖w‖ < 1`. -/
theorem norm_cayleyDiscPoint_lt_one (z : ℍ) : ‖cayleyDiscPoint z‖ < 1 := by
  simpa [cayleyDiscPoint, mem_ball_zero_iff] using
    (cayleyBiholomorphBallUpperHalfPlane.symm z).2

/-- Every `cayleyDiscPoint z` belongs to the open unit ball `Metric.ball (0 : ℂ) 1`. -/
theorem cayleyDiscPoint_mem_ball (z : ℍ) : cayleyDiscPoint z ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr (norm_cayleyDiscPoint_lt_one z)

/-- The Cayley unit-disc map `cayleyDiscPoint` is continuous on `ℍ`. -/
@[fun_prop]
theorem continuous_cayleyDiscPoint : Continuous cayleyDiscPoint :=
  continuous_subtype_val.comp cayleyBiholomorphBallUpperHalfPlane.symm.continuous

/-- The Cayley unit-disc map `cayleyDiscPoint` is injective on `ℍ`. -/
theorem cayleyDiscPoint_injective : Function.Injective cayleyDiscPoint :=
  Subtype.coe_injective.comp cayleyBiholomorphBallUpperHalfPlane.symm.injective

/-- The curvature-`-1` upper half-plane distance equals **twice** `TauCeti.hyperbolicDist`
(curvature `-4`) on the unit disc via `cayleyDiscPoint`. -/
theorem dist_eq_two_mul_hyperbolicDist_cayleyDiscPoint (z w : ℍ) :
    dist z w = 2 * TauCeti.hyperbolicDist (cayleyDiscPoint z) (cayleyDiscPoint w) := by
  rw [cayleyDiscPoint_apply, cayleyDiscPoint_apply]
  exact dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley z w

/-- Marked translation length of `γ` under `ρ : G →* PSL(2, ℝ)` is bounded above at every test
point `z ∈ ℍ` by twice the unit-disc `TauCeti.hyperbolicDist` of `cayleyDiscPoint z`. -/
theorem markedTranslationLength_le_two_mul_hyperbolicDist_cayleyDiscPoint
    {G : Type*} [Group G] (ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
    (γ : G) (z : ℍ) :
    markedTranslationLength ρ γ ≤
      2 * TauCeti.hyperbolicDist (cayleyDiscPoint (ρ γ • z)) (cayleyDiscPoint z) := by
  rw [← dist_eq_two_mul_hyperbolicDist_cayleyDiscPoint, markedTranslationLength_def]
  exact Matrix.ProjectiveSpecialLinearGroup.translationLength_le_dist_smul (ρ γ) z

example : cayleyDiscPoint UpperHalfPlane.I = 0 := by
  simp [cayleyDiscPoint_apply]

end PaperLib.Fuchsian
