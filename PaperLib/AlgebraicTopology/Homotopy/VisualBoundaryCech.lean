module

public import PaperLib.AlgebraicTopology.Homotopy.RayCoverNerve

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Unconditional Visual-Boundary Čech Isomorphism for Proper $\mathrm{CAT}(0)$ Spaces

This module proves the unconditional Conner--Fischer isomorphism between the fundamental group at
infinity along a unit-speed geodesic ray `w : Metric.GeodesicRay x₀` in a proper $\mathrm{CAT}(0)$
space `X` and the Čech fundamental group of the visual boundary `Metric.GeodesicRay x₀` pointed at
`w`, under standard Lean axioms.

## Main definitions

- `PaperLib.Metric.visualBoundaryCechForward`: canonical forward homomorphism
  `RayFundamentalGroupAtInfinity X w →* CechCoverFundamentalGroup (GeodesicRay x₀) w`.
- `PaperLib.Metric.visualBoundaryCechBackward`: canonical backward homomorphism
  `CechCoverFundamentalGroup (GeodesicRay x₀) w →* RayFundamentalGroupAtInfinity X w`.
- `PaperLib.Metric.visualBoundaryCechEquiv`: canonical group isomorphism
  `RayFundamentalGroupAtInfinity X w ≃* CechCoverFundamentalGroup (GeodesicRay x₀) w`.

## Main results

- `PaperLib.Metric.visualBoundaryCechForward_apply_eq`,
  `PaperLib.Metric.visualBoundaryCechBackward_apply_eq`: evaluation formulas at covers and compact
  subsets.
- `PaperLib.Metric.visualBoundaryCechForward_comp_backward`,
  `PaperLib.Metric.visualBoundaryCechBackward_comp_forward`: left and right inverse laws.
- `PaperLib.Metric.visualBoundaryCechEquiv_apply`,
  `PaperLib.Metric.visualBoundaryCechEquiv_symm_apply`,
  `PaperLib.Metric.coe_visualBoundaryCechEquiv`,
  `PaperLib.Metric.coe_visualBoundaryCechEquiv_symm`: evaluation and homomorphism coercion lemmas.
- `PaperLib.Metric.conner_fischer_boundary_cech_iso_unconditional`: unconditional existence of the
  Conner--Fischer isomorphism for every proper $\mathrm{CAT}(0)$ space `X : Type u`.

## References

* G. R. Conner and H. Fischer, *The fundamental group of a visual boundary versus the fundamental
  group at infinity*, Topology Appl. **129** (2003), no. 1, 73–78,
  doi:10.1016/S0166-8641(02)00140-2.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin (1999), Chapter II.8,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
-/

public section

open Set Topology ContinuousMap

namespace PaperLib.Metric

open PaperLib.TopologicalSpace _root_.Metric _root_.TopologicalSpace

universe u

section ForwardAndBackward

variable {X : Type u} [MetricSpace X] [ProperSpace X] [TauCeti.IsCATZeroSpace X] {x₀ : X}

private lemma exists_forwardAt_hom (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) :
    ∃ f : RayFundamentalGroupAtInfinity X w →* FundamentalGroup U.nerve.Realization U.baseVertex,
      ∀ (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
        (hrad : ∀ c, 0 < rad c)
        (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
        (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
        (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
          dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
        (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
        (δ : ℝ) (hδ_pos : 0 < δ) (hδ : ∀ c : ↥S, δ ≤ rad c)
        (R : ℝ) (hRr : max 1 r ≤ R)
        (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ)
        (h : RayFundamentalGroupAtInfinity X w),
        f h = rayAtInfinityToNerve w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ
          R hRr hR (h.1 ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩) := by
  classical
  obtain ⟨S₀, hw₀, r₀, hr₀, rad₀, hrad₀, hcov₀, φ₀, _, _, hφ₀0, hφ₀, hsep₀⟩ :=
    exists_rayBallCover_refines w U 1 1 zero_lt_one zero_lt_one
  let δ₀ : ℝ := (Finset.univ : Finset ↥S₀).inf' ⟨⟨w, hw₀⟩, Finset.mem_univ _⟩ rad₀
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hrad₀ c
  have hδ₀ : ∀ c : ↥S₀, δ₀ ≤ rad₀ c := fun c ↦ Finset.inf'_le rad₀ (Finset.mem_univ c)
  have hsep₀' : ∀ c : ↥S₀, c.1 ≠ w → rad₀ c ≤ dist (w ⟨r₀, hr₀.le⟩) (c.1 ⟨r₀, hr₀.le⟩) :=
    fun c hc ↦ by linarith [hrad₀ c, hsep₀ c hc]
  obtain ⟨R₀, hRr₀, hR₀⟩ :=
    exists_closedBall_compl_catZeroContract_mem_rayGoodRegion x₀ S₀ r₀ hr₀ rad₀ δ₀ hδ₀_pos hcov₀
  let B₀ : Compacts X := ⟨closedBall x₀ R₀, isCompact_closedBall x₀ R₀⟩
  let evalB₀ : RayFundamentalGroupAtInfinity X w →*
      FundamentalGroup ↥((B₀ : Set X)ᶜ) (rayTailBasepoint w B₀) :=
    { toFun := fun h ↦ h.1 B₀
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let f : RayFundamentalGroupAtInfinity X w →* FundamentalGroup U.nerve.Realization U.baseVertex :=
    (rayAtInfinityToNerve w U S₀ hw₀ r₀ hr₀ rad₀ hrad₀ hcov₀ φ₀ hφ₀0 hφ₀ hsep₀' δ₀ hδ₀_pos hδ₀
      R₀ hRr₀ hR₀).comp evalB₀
  refine ⟨f, fun S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ R hRr hR h ↦ ?_⟩
  obtain ⟨R₃, hR₃, heq⟩ := rayAtInfinityToNerve_eq_of_refines w (CechOpenCover.Refines.refl U)
    S₀ hw₀ r₀ hr₀ rad₀ hrad₀ hcov₀ φ₀ hφ₀0 hφ₀ hsep₀' δ₀ hδ₀_pos hδ₀ R₀ hRr₀ hR₀
    S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ R hRr hR
  let B : Compacts X := ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩
  let B₃ : Compacts X := ⟨closedBall x₀ R₃, isCompact_closedBall x₀ R₃⟩
  let h₀₃ : B₀ ≤ B₃ := closedBall_subset_closedBall ((le_max_left R₀ R).trans hR₃)
  let h₁₃ : B ≤ B₃ := closedBall_subset_closedBall ((le_max_right R₀ R).trans hR₃)
  have heq_h := DFunLike.congr_fun heq (h.1 B₃)
  simp only [MonoidHom.comp_apply, CechOpenCover.bondingPiOne_refl, MonoidHom.id_apply]
    at heq_h
  have hcoh₀ : rayTailBonding w h₀₃ (h.1 B₃) = h.1 B₀ :=
    (mem_rayTailPiOneSubgroup_iff h.1).mp h.2 h₀₃
  have hcoh₁ : rayTailBonding w h₁₃ (h.1 B₃) = h.1 B :=
    (mem_rayTailPiOneSubgroup_iff h.1).mp h.2 h₁₃
  rw [hcoh₀, hcoh₁] at heq_h
  exact heq_h

private noncomputable def forwardAt (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w) :
    RayFundamentalGroupAtInfinity X w →* FundamentalGroup U.nerve.Realization U.baseVertex :=
  (exists_forwardAt_hom w U).choose

private lemma forwardAt_apply_eq (w : GeodesicRay x₀) (U : CechOpenCover (GeodesicRay x₀) w)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ : ∀ c : ↥S, δ ≤ rad c)
    (R : ℝ) (hRr : max 1 r ≤ R)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ)
    (h : RayFundamentalGroupAtInfinity X w) :
    forwardAt w U h =
      rayAtInfinityToNerve w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ R hRr hR
        (h.1 ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩) :=
  (exists_forwardAt_hom w U).choose_spec S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ
    R hRr hR h

private lemma forwardAt_coherence (w : GeodesicRay x₀)
    {V U : CechOpenCover (GeodesicRay x₀) w} (hVU : V.Refines U)
    (h : RayFundamentalGroupAtInfinity X w) :
    CechOpenCover.bondingPiOne hVU (forwardAt w V h) = forwardAt w U h := by
  classical
  obtain ⟨S₁, hw₁, r₁, hr₁, rad₁, hrad₁, hcov₁, φ₁, _, _, hφ₁0, hφ₁, hsep₁⟩ :=
    exists_rayBallCover_refines w V 1 1 zero_lt_one zero_lt_one
  let δ₁ : ℝ := (Finset.univ : Finset ↥S₁).inf' ⟨⟨w, hw₁⟩, Finset.mem_univ _⟩ rad₁
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hrad₁ c
  have hδ₁ : ∀ c : ↥S₁, δ₁ ≤ rad₁ c := fun c ↦ Finset.inf'_le rad₁ (Finset.mem_univ c)
  have hsep₁' : ∀ c : ↥S₁, c.1 ≠ w → rad₁ c ≤ dist (w ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) :=
    fun c hc ↦ by linarith [hrad₁ c, hsep₁ c hc]
  obtain ⟨R₁, hRr₁, hR₁⟩ :=
    exists_closedBall_compl_catZeroContract_mem_rayGoodRegion x₀ S₁ r₁ hr₁ rad₁ δ₁ hδ₁_pos hcov₁
  obtain ⟨S₂, hw₂, r₂, hr₂, rad₂, hrad₂, hcov₂, φ₂, _, _, hφ₂0, hφ₂, hsep₂⟩ :=
    exists_rayBallCover_refines w U 1 1 zero_lt_one zero_lt_one
  let δ₂ : ℝ := (Finset.univ : Finset ↥S₂).inf' ⟨⟨w, hw₂⟩, Finset.mem_univ _⟩ rad₂
  have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hrad₂ c
  have hδ₂ : ∀ c : ↥S₂, δ₂ ≤ rad₂ c := fun c ↦ Finset.inf'_le rad₂ (Finset.mem_univ c)
  have hsep₂' : ∀ c : ↥S₂, c.1 ≠ w → rad₂ c ≤ dist (w ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) :=
    fun c hc ↦ by linarith [hrad₂ c, hsep₂ c hc]
  obtain ⟨R₂, hRr₂, hR₂⟩ :=
    exists_closedBall_compl_catZeroContract_mem_rayGoodRegion x₀ S₂ r₂ hr₂ rad₂ δ₂ hδ₂_pos hcov₂
  rw [forwardAt_apply_eq w V S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁'
      δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁ h,
    forwardAt_apply_eq w U S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂'
      δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂ h]
  obtain ⟨R₃, hR₃, heq⟩ := rayAtInfinityToNerve_eq_of_refines w hVU
    S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁' δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁
    S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂' δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂
  let B₁ : Compacts X := ⟨closedBall x₀ R₁, isCompact_closedBall x₀ R₁⟩
  let B₂ : Compacts X := ⟨closedBall x₀ R₂, isCompact_closedBall x₀ R₂⟩
  let B₃ : Compacts X := ⟨closedBall x₀ R₃, isCompact_closedBall x₀ R₃⟩
  let h₁₃ : B₁ ≤ B₃ := closedBall_subset_closedBall ((le_max_left R₁ R₂).trans hR₃)
  let h₂₃ : B₂ ≤ B₃ := closedBall_subset_closedBall ((le_max_right R₁ R₂).trans hR₃)
  have heq_h := DFunLike.congr_fun heq (h.1 B₃)
  simp only [MonoidHom.comp_apply] at heq_h
  have hcoh₁ : rayTailBonding w h₁₃ (h.1 B₃) = h.1 B₁ :=
    (mem_rayTailPiOneSubgroup_iff h.1).mp h.2 h₁₃
  have hcoh₂ : rayTailBonding w h₂₃ (h.1 B₃) = h.1 B₂ :=
    (mem_rayTailPiOneSubgroup_iff h.1).mp h.2 h₂₃
  rw [hcoh₁, hcoh₂] at heq_h
  exact heq_h

/-- Canonical forward homomorphism `π₁^∞(X, w) →* π̌₁(R(X, x₀), w)` induced by radial geodesic
contraction and partition-of-unity nerve maps on sufficiently large closed-ball complements. -/
noncomputable def visualBoundaryCechForward (w : GeodesicRay x₀) :
    RayFundamentalGroupAtInfinity X w →* CechCoverFundamentalGroup (GeodesicRay x₀) w where
  toFun h := ⟨fun U ↦ forwardAt w U h,
    (mem_cechCoverFundamentalSubgroup_iff _).mpr fun _ _ hVU ↦ forwardAt_coherence w hVU h⟩
  map_one' := Subtype.ext <| funext fun U ↦ (forwardAt w U).map_one
  map_mul' h₁ h₂ := Subtype.ext <| funext fun U ↦ (forwardAt w U).map_mul h₁ h₂

/-- Evaluation of `PaperLib.Metric.visualBoundaryCechForward` at any pointed open cover `U`
using any admissible double-radius ray-ball cover refinement and capture radius `R`. -/
theorem visualBoundaryCechForward_apply_eq (w : GeodesicRay x₀)
    (U : CechOpenCover (GeodesicRay x₀) w)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (φ : ↥S → U.Idx) (hφ0 : φ ⟨w, hw⟩ = U.base)
    (hφ : ∀ c : ↥S, ∀ η : GeodesicRay x₀,
      dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < 2 * rad c → η ∈ U.sets (φ c))
    (hsep : ∀ c : ↥S, c.1 ≠ w → rad c ≤ dist (w ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ : ∀ c : ↥S, δ ≤ rad c)
    (R : ℝ) (hRr : max 1 r ≤ R)
    (hR : ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ rayGoodRegion x₀ S r hr rad δ)
    (h : RayFundamentalGroupAtInfinity X w) :
    (visualBoundaryCechForward w h).1 U =
      rayAtInfinityToNerve w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ R hRr hR
        (h.1 ⟨closedBall x₀ R, isCompact_closedBall x₀ R⟩) :=
  forwardAt_apply_eq w U S hw r hr rad hrad hcov φ hφ0 hφ hsep δ hδ_pos hδ R hRr hR h

private noncomputable def backwardVal (w : GeodesicRay x₀) (K : Compacts X)
    (R_K : ℝ) (hR_K : 1 ≤ R_K) (hKR : (K : Set X) ⊆ closedBall x₀ R_K)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hr_ge : 2 * R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1) :
    CechCoverFundamentalGroup (GeodesicRay x₀) w →*
      FundamentalGroup (↥((K : Set X)ᶜ)) (rayTailBasepoint w K) :=
  let V := rayBallCover w S hw r hr rad hrad hcov
  let evalV : CechCoverFundamentalGroup (GeodesicRay x₀) w →*
      FundamentalGroup V.nerve.Realization V.baseVertex :=
    { toFun := fun g ↦ g.1 V
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let ht : rayTailEscapeTime w K ≤ r :=
    rayEscapeTime_le_of_subset_closedBall hKR (by linarith [max_le hR_K le_rfl]) w
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht)).symm.toMonoidHom.comp
    ((FundamentalGroup.mapOfEq
        (nerveToComplement w K R_K hKR S hw r hr rad hrad hcov
          (by rwa [max_eq_right hR_K]) hrad_le)
        (nerveToComplement_base w K R_K hKR S hw r hr rad hrad hcov
          (by rwa [max_eq_right hR_K]) hrad_le)).comp
      evalV)

private lemma backwardVal_coherence (w : GeodesicRay x₀) {K₁ K₂ : Compacts X} (h₁₂ : K₁ ≤ K₂)
    (R₁ : ℝ) (hR₁ : 1 ≤ R₁) (hK₁R : (K₁ : Set X) ⊆ closedBall x₀ R₁)
    (R₂ : ℝ) (hR₂ : 1 ≤ R₂) (hK₂R : (K₂ : Set X) ⊆ closedBall x₀ R₂)
    (S₁ : Finset (GeodesicRay x₀)) (hw₁ : w ∈ S₁) (r₁ : ℝ) (hr₁ : 0 < r₁) (rad₁ : ↥S₁ → ℝ)
    (hrad₁ : ∀ c, 0 < rad₁ c)
    (hcov₁ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₁, dist (η ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) < rad₁ c)
    (hr₁_ge : 2 * R₁ + 2 ≤ r₁) (hrad₁_le : ∀ c, rad₁ c ≤ 1)
    (S₂ : Finset (GeodesicRay x₀)) (hw₂ : w ∈ S₂) (r₂ : ℝ) (hr₂ : 0 < r₂) (rad₂ : ↥S₂ → ℝ)
    (hrad₂ : ∀ c, 0 < rad₂ c)
    (hcov₂ : ∀ η : GeodesicRay x₀, ∃ c : ↥S₂, dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < rad₂ c)
    (hr₂_ge : 2 * R₂ + 2 ≤ r₂) (hrad₂_le : ∀ c, rad₂ c ≤ 1)
    (g : CechCoverFundamentalGroup (GeodesicRay x₀) w) :
    rayTailBonding w h₁₂
        (backwardVal w K₂ R₂ hR₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le g) =
      backwardVal w K₁ R₁ hR₁ hK₁R S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ hr₁_ge hrad₁_le g := by
  classical
  let V₁ := rayBallCover w S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
  let V₂ := rayBallCover w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
  obtain ⟨S₃, hw₃, r₃, hr₃, rad₃, hrad₃, hcov₃, φ₃, hr₃_ge, hrad₃_le, hφ₃0, hφ₃, _⟩ :=
    exists_rayBallCover_refines w (V₁.inter V₂) (max r₁ r₂) 1
      (lt_max_of_lt_left hr₁) zero_lt_one
  let V₃ := rayBallCover w S₃ hw₃ r₃ hr₃ rad₃ hrad₃ hcov₃
  have hr₁₃ : r₁ ≤ r₃ := (le_max_left r₁ r₂).trans hr₃_ge
  have hr₂₃ : r₂ ≤ r₃ := (le_max_right r₁ r₂).trans hr₃_ge
  have h₃₁ : V₃.Refines V₁ := by
    rw [CechOpenCover.refines_iff]
    refine ⟨fun c ↦ (φ₃ c).1.1, by simp [V₃, hφ₃0], fun c η hη ↦ ?_⟩
    have hη' : dist (η ⟨r₃, hr₃.le⟩) (c.1 ⟨r₃, hr₃.le⟩) < rad₃ c := hη
    have hmem : η ∈ (V₁.inter V₂).sets (φ₃ c) :=
      hφ₃ c η (lt_trans hη' (lt_two_mul_self (hrad₃ c)))
    rw [CechOpenCover.inter_sets] at hmem
    exact hmem.1
  have h₃₂ : V₃.Refines V₂ := by
    rw [CechOpenCover.refines_iff]
    refine ⟨fun c ↦ (φ₃ c).1.2, by simp [V₃, hφ₃0], fun c η hη ↦ ?_⟩
    have hη' : dist (η ⟨r₃, hr₃.le⟩) (c.1 ⟨r₃, hr₃.le⟩) < rad₃ c := hη
    have hmem : η ∈ (V₁.inter V₂).sets (φ₃ c) :=
      hφ₃ c η (lt_trans hη' (lt_two_mul_self (hrad₃ c)))
    rw [CechOpenCover.inter_sets] at hmem
    exact hmem.2
  have hhom₂ := nerveToComplement_homotopy_of_refines w (le_rfl : K₂ ≤ K₂) R₂ hR₂ hK₂R R₂ hK₂R
    S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le
    S₃ hw₃ r₃ hr₃ rad₃ hrad₃ hcov₃ (by rw [max_eq_right hR₂]; exact hr₂_ge.trans hr₂₃) hrad₃_le
    hr₂₃ h₃₂ (g.1 V₃)
  have hcoh₃₂ : CechOpenCover.bondingPiOne h₃₂ (g.1 V₃) = g.1 V₂ :=
    (mem_cechCoverFundamentalSubgroup_iff g.1).mp g.2 h₃₂
  simp only [rayTailBonding_refl, MonoidHom.id_apply, hcoh₃₂] at hhom₂
  have hhom₁ := nerveToComplement_homotopy_of_refines w h₁₂ R₁ hR₁ hK₁R R₂ hK₂R
    S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ hr₁_ge hrad₁_le
    S₃ hw₃ r₃ hr₃ rad₃ hrad₃ hcov₃ (by rw [max_eq_right hR₂]; exact hr₂_ge.trans hr₂₃) hrad₃_le
    hr₁₃ h₃₁ (g.1 V₃)
  have hcoh₃₁ : CechOpenCover.bondingPiOne h₃₁ (g.1 V₃) = g.1 V₁ :=
    (mem_cechCoverFundamentalSubgroup_iff g.1).mp g.2 h₃₁
  dsimp only at hhom₁
  rw [hcoh₃₁] at hhom₁
  have hL :
      rayTailBonding w h₁₂
          (backwardVal w K₂ R₂ hR₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le g) =
        rayTailBonding w h₁₂
          (backwardVal w K₂ R₂ hR₂ hK₂R S₃ hw₃ r₃ hr₃ rad₃ hrad₃ hcov₃
            (hr₂_ge.trans hr₂₃) hrad₃_le g) :=
    congrArg (rayTailBonding w h₁₂) hhom₂.symm
  exact hL.trans hhom₁

private lemma exists_backwardAt_hom (w : GeodesicRay x₀) (K : Compacts X) :
    ∃ f : CechCoverFundamentalGroup (GeodesicRay x₀) w →*
        FundamentalGroup (↥((K : Set X)ᶜ)) (rayTailBasepoint w K),
      ∀ (R_K : ℝ) (hR_K : 1 ≤ R_K) (hKR : (K : Set X) ⊆ closedBall x₀ R_K)
        (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
        (hrad : ∀ c, 0 < rad c)
        (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
        (hr_ge : 2 * R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1)
        (g : CechCoverFundamentalGroup (GeodesicRay x₀) w),
        f g = backwardVal w K R_K hR_K hKR S hw r hr rad hrad hcov hr_ge hrad_le g := by
  classical
  obtain ⟨R₀, hR₀_max, hKR₀⟩ := exists_closedBall_ge_le x₀ K 1
  have hR₀ : 1 ≤ R₀ := (le_max_left (1 : ℝ) 1).trans hR₀_max
  obtain ⟨S₀, hw₀, r₀, hr₀, rad₀, hrad₀, hcov₀, _, hr₀_ge, hrad₀_le, _, _, _⟩ :=
    exists_rayBallCover_refines w (CechOpenCover.trivial (GeodesicRay x₀) w)
      (2 * R₀ + 2) 1 (by positivity) zero_lt_one
  refine ⟨backwardVal w K R₀ hR₀ hKR₀ S₀ hw₀ r₀ hr₀ rad₀ hrad₀ hcov₀ hr₀_ge hrad₀_le,
    fun R_K hR_K hKR S hw r hr rad hrad hcov hr_ge hrad_le g ↦ ?_⟩
  have hcoh := backwardVal_coherence w (le_rfl : K ≤ K) R_K hR_K hKR R₀ hR₀ hKR₀
    S hw r hr rad hrad hcov hr_ge hrad_le
    S₀ hw₀ r₀ hr₀ rad₀ hrad₀ hcov₀ hr₀_ge hrad₀_le g
  rwa [rayTailBonding_refl, MonoidHom.id_apply] at hcoh

private noncomputable def backwardAt (w : GeodesicRay x₀) (K : Compacts X) :
    CechCoverFundamentalGroup (GeodesicRay x₀) w →*
      FundamentalGroup (↥((K : Set X)ᶜ)) (rayTailBasepoint w K) :=
  (exists_backwardAt_hom w K).choose

private lemma backwardAt_apply_eq (w : GeodesicRay x₀) (K : Compacts X)
    (R_K : ℝ) (hR_K : 1 ≤ R_K) (hKR : (K : Set X) ⊆ closedBall x₀ R_K)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hr_ge : 2 * R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1)
    (g : CechCoverFundamentalGroup (GeodesicRay x₀) w) :
    backwardAt w K g = backwardVal w K R_K hR_K hKR S hw r hr rad hrad hcov hr_ge hrad_le g :=
  (exists_backwardAt_hom w K).choose_spec R_K hR_K hKR S hw r hr rad hrad hcov hr_ge hrad_le g

private lemma backwardAt_coherence (w : GeodesicRay x₀) {K₁ K₂ : Compacts X} (h₁₂ : K₁ ≤ K₂)
    (g : CechCoverFundamentalGroup (GeodesicRay x₀) w) :
    rayTailBonding w h₁₂ (backwardAt w K₂ g) = backwardAt w K₁ g := by
  classical
  obtain ⟨R₁, hR₁_max, hK₁R⟩ := exists_closedBall_ge_le x₀ K₁ 1
  have hR₁ : 1 ≤ R₁ := (le_max_left (1 : ℝ) 1).trans hR₁_max
  obtain ⟨S₁, hw₁, r₁, hr₁, rad₁, hrad₁, hcov₁, _, hr₁_ge, hrad₁_le, _, _, _⟩ :=
    exists_rayBallCover_refines w (CechOpenCover.trivial (GeodesicRay x₀) w)
      (2 * R₁ + 2) 1 (by positivity) zero_lt_one
  obtain ⟨R₂, hR₂_max, hK₂R⟩ := exists_closedBall_ge_le x₀ K₂ 1
  have hR₂ : 1 ≤ R₂ := (le_max_left (1 : ℝ) 1).trans hR₂_max
  obtain ⟨S₂, hw₂, r₂, hr₂, rad₂, hrad₂, hcov₂, _, hr₂_ge, hrad₂_le, _, _, _⟩ :=
    exists_rayBallCover_refines w (CechOpenCover.trivial (GeodesicRay x₀) w)
      (2 * R₂ + 2) 1 (by positivity) zero_lt_one
  rw [backwardAt_apply_eq w K₂ R₂ hR₂ hK₂R S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le g,
    backwardAt_apply_eq w K₁ R₁ hR₁ hK₁R S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ hr₁_ge hrad₁_le g]
  exact backwardVal_coherence w h₁₂ R₁ hR₁ hK₁R R₂ hR₂ hK₂R
    S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ hr₁_ge hrad₁_le
    S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ hr₂_ge hrad₂_le g

/-- Canonical backward homomorphism `π̌₁(R(X, x₀), w) →* π₁^∞(X, w)` induced by barycentric
nerve-to-complement maps on sufficiently fine ray-ball covers and ray-tail basepoint change. -/
noncomputable def visualBoundaryCechBackward (w : GeodesicRay x₀) :
    CechCoverFundamentalGroup (GeodesicRay x₀) w →* RayFundamentalGroupAtInfinity X w where
  toFun g := ⟨fun K ↦ backwardAt w K g,
    (mem_rayTailPiOneSubgroup_iff _).mpr fun _ _ h₁₂ ↦ backwardAt_coherence w h₁₂ g⟩
  map_one' := Subtype.ext <| funext fun K ↦ (backwardAt w K).map_one
  map_mul' g₁ g₂ := Subtype.ext <| funext fun K ↦ (backwardAt w K).map_mul g₁ g₂

/-- Evaluation of `PaperLib.Metric.visualBoundaryCechBackward` on a compact set
`K ⊆ B(x₀, R_K)` using any admissible ray-ball cover at radius `r ≥ 2 * R_K + 2` with radii
bounded by `1`. -/
theorem visualBoundaryCechBackward_apply_eq (w : GeodesicRay x₀) (K : Compacts X)
    (R_K : ℝ) (hR_K : 1 ≤ R_K) (hKR : (K : Set X) ⊆ closedBall x₀ R_K)
    (S : Finset (GeodesicRay x₀)) (hw : w ∈ S) (r : ℝ) (hr : 0 < r) (rad : ↥S → ℝ)
    (hrad : ∀ c, 0 < rad c)
    (hcov : ∀ η : GeodesicRay x₀, ∃ c : ↥S, dist (η ⟨r, hr.le⟩) (c.1 ⟨r, hr.le⟩) < rad c)
    (hr_ge : 2 * R_K + 2 ≤ r) (hrad_le : ∀ c, rad c ≤ 1)
    (g : CechCoverFundamentalGroup (GeodesicRay x₀) w) :
    (visualBoundaryCechBackward w g).1 K =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (rayTailPath w le_rfl (rayEscapeTime_le_of_subset_closedBall hKR
          (by linarith [max_le hR_K le_rfl]) w))).symm
        (FundamentalGroup.mapOfEq
          (nerveToComplement w K R_K hKR S hw r hr rad hrad hcov
            (by rwa [max_eq_right hR_K]) hrad_le)
          (nerveToComplement_base w K R_K hKR S hw r hr rad hrad hcov
            (by rwa [max_eq_right hR_K]) hrad_le)
          (g.1 (rayBallCover w S hw r hr rad hrad hcov))) :=
  backwardAt_apply_eq w K R_K hR_K hKR S hw r hr rad hrad hcov hr_ge hrad_le g

end ForwardAndBackward

section InverseLaws

variable {X : Type u} [MetricSpace X] [ProperSpace X] [TauCeti.IsCATZeroSpace X] {x₀ : X}

/-- Right inverse law: `visualBoundaryCechForward w ∘ visualBoundaryCechBackward w = id`. -/
theorem visualBoundaryCechForward_comp_backward (w : GeodesicRay x₀)
    (t : CechCoverFundamentalGroup (GeodesicRay x₀) w) :
    visualBoundaryCechForward w (visualBoundaryCechBackward w t) = t := by
  classical
  refine Subtype.ext <| funext fun U ↦ ?_
  obtain ⟨S₁, hw₁, r₁, hr₁, rad₁, hrad₁, hcov₁, φ₁, _, _, hφ₁0, hφ₁, hsep₁⟩ :=
    exists_rayBallCover_refines w U 1 1 zero_lt_one zero_lt_one
  let δ₁ : ℝ := (Finset.univ : Finset ↥S₁).inf' ⟨⟨w, hw₁⟩, Finset.mem_univ _⟩ rad₁
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hrad₁ c
  have hδ₁ : ∀ c : ↥S₁, δ₁ ≤ rad₁ c := fun c ↦ Finset.inf'_le rad₁ (Finset.mem_univ c)
  have hsep₁' : ∀ c : ↥S₁, c.1 ≠ w → rad₁ c ≤ dist (w ⟨r₁, hr₁.le⟩) (c.1 ⟨r₁, hr₁.le⟩) :=
    fun c hc ↦ by linarith [hrad₁ c, hsep₁ c hc]
  obtain ⟨R₁, hRr₁, hR₁⟩ :=
    exists_closedBall_compl_catZeroContract_mem_rayGoodRegion x₀ S₁ r₁ hr₁ rad₁ δ₁ hδ₁_pos hcov₁
  have hR₁_ge1 : 1 ≤ R₁ := (le_max_left (1 : ℝ) r₁).trans hRr₁
  have hr₁_le_R₁ : r₁ ≤ R₁ := (le_max_right (1 : ℝ) r₁).trans hRr₁
  let B : Compacts X := ⟨closedBall x₀ R₁, isCompact_closedBall x₀ R₁⟩
  rw [visualBoundaryCechForward_apply_eq w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁'
    δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁]
  obtain ⟨S₂, hw₂, r₂, hr₂, rad₂, hrad₂, hcov₂, φ₂, hr₂_ge, hrad₂_le, hφ₂0, hφ₂, _⟩ :=
    exists_rayBallCover_refines w U (2 * R₁ + 2) (min 1 δ₁) (by positivity)
      (lt_min zero_lt_one hδ₁_pos)
  have hrad₂_le1 : ∀ c, rad₂ c ≤ 1 := fun c ↦ (hrad₂_le c).trans (min_le_left _ _)
  have hr₁₂ : r₁ ≤ r₂ := by linarith
  let V₂ := rayBallCover w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
  have hφ₂_sub : ∀ c : V₂.Idx, V₂.sets c ⊆ U.sets (φ₂ c) := fun c η hη ↦ by
    have hη' : dist (η ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) < rad₂ c := hη
    exact hφ₂ c η (lt_trans hη' (lt_two_mul_self (hrad₂ c)))
  have hV₂U : V₂.Refines U :=
    (CechOpenCover.refines_iff V₂ U).mpr ⟨φ₂, by simp [V₂, hφ₂0], hφ₂_sub⟩
  rw [visualBoundaryCechBackward_apply_eq w B R₁ hR₁_ge1 Subset.rfl S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
    hr₂_ge hrad₂_le1 t, rayAtInfinityToNerve_eq_mapOfEq]
  let f₁ := rayAtInfinityToNerveMap w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁ δ₁ hδ₁ R₁ hR₁
  let F₂ := nerveToComplement w B R₁ Subset.rfl S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
    (by rwa [max_eq_right hR₁_ge1]) hrad₂_le1
  let ht₂ : rayTailEscapeTime w B ≤ r₂ :=
    rayEscapeTime_le_of_subset_closedBall (K := B) Subset.rfl
      (by rw [max_eq_right hR₁_ge1]; linarith) w
  have hf₁_base : f₁ (rayTailBasepoint w B) = U.baseVertex :=
    rayAtInfinityToNerveMap_base w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁'
      δ₁ hδ₁_pos hδ₁ R₁ hRr₁ hR₁
  have hF₂_base : F₂ V₂.baseVertex =
      ⟨w ⟨r₂, hr₂.le⟩, ray_notMem_of_subset_closedBall (K := B) Subset.rfl
        (by rw [max_eq_right hR₁_ge1]; linarith) w⟩ :=
    nerveToComplement_base w B R₁ Subset.rfl S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
      (by rwa [max_eq_right hR₁_ge1]) hrad₂_le1
  have hF₂_base_not : F₂ V₂.baseVertex =
      ⟨w ⟨r₂, mem_Ici.mpr ((rayTailEscapeTime_nonneg w B).trans ht₂)⟩,
        not_mem_of_rayTailEscapeTime_le w B ht₂⟩ := Subtype.ext (congrArg Subtype.val hF₂_base)
  have hf₁_w : f₁ ⟨w ⟨r₂, mem_Ici.mpr ((rayTailEscapeTime_nonneg w B).trans ht₂)⟩,
      not_mem_of_rayTailEscapeTime_le w B ht₂⟩ = U.baseVertex :=
    rayAtInfinityToNerveMap_apply_eq_base w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁ φ₁ hφ₁0 hφ₁ hsep₁'
      δ₁ hδ₁_pos hδ₁ R₁ hR₁ _ (catZeroContract_geodesicRay w hr₁.le hr₂.le hr₁₂)
  have hconst : ∀ u, f₁ (rayTailPath w le_rfl ht₂ u) = U.baseVertex := fun u ↦ by
    refine rayAtInfinityToNerveMap_apply_eq_base w U S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      φ₁ hφ₁0 hφ₁ hsep₁' δ₁ hδ₁_pos hδ₁ R₁ hR₁ _ ?_
    have hB : rayTailEscapeTime w B = R₁ + 1 := rayTailEscapeTime_closedBall w (by linarith)
    have hle : r₁ ≤ (1 - (u : ℝ)) * rayTailEscapeTime w B + (u : ℝ) * r₂ := by
      rw [hB]; nlinarith [u.2.1, sub_nonneg.mpr u.2.2]
    change catZeroContract x₀ r₁ (rayTailPath w le_rfl ht₂ u : X) = w ⟨r₁, hr₁.le⟩
    rw [rayTailPath_apply]
    exact catZeroContract_geodesicRay w hr₁.le _ hle
  rw [mapOfEq_fundamentalGroupMulEquivOfPath_symm_const f₁ (rayTailPath w le_rfl ht₂)
      hf₁_base hf₁_w hconst,
    ← FundamentalGroup.mapOfEq_congr rfl hF₂_base_not hF₂_base (t.1 V₂),
    FundamentalGroup.mapOfEq_comp f₁ F₂ hF₂_base_not hf₁_w (t.1 V₂)]
  let φ₂V : V₂.Idx → U.Idx := φ₂
  let Φ₂ : C(V₂.nerve.Realization, U.nerve.Realization) :=
    (CechOpenCover.nerveSimplicialMap (V := V₂) (U := U) φ₂V hφ₂_sub).realizationMap
  have hΦ₂_base : Φ₂ V₂.baseVertex = U.baseVertex := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
      CechOpenCover.nerveSimplicialMap_apply (V := V₂) (U := U) φ₂V hφ₂_sub V₂.base]
    simp [V₂, φ₂V, hφ₂0]
  have hcomp_base : (f₁.comp F₂) V₂.baseVertex = U.baseVertex := by
    dsimp only [ContinuousMap.comp_apply]
    rw [hF₂_base_not]; exact hf₁_w
  have hbond : CechOpenCover.bondingPiOne hV₂U (t.1 V₂) = t.1 U :=
    (mem_cechCoverFundamentalSubgroup_iff t.1).mp t.2 hV₂U
  rw [← hbond, CechOpenCover.bondingPiOne_eq_of_map hV₂U φ₂V (by simp [V₂, φ₂V, hφ₂0]) hφ₂_sub]
  refine DFunLike.congr_fun ?_ (t.1 V₂)
  let W₁ := rayBallCover w S₁ hw₁ r₁ hr₁ (fun c ↦ 2 * rad₁ c)
    (fun c ↦ mul_pos zero_lt_two (hrad₁ c))
    (fun η ↦ let ⟨c, hc⟩ := hcov₁ η; ⟨c, lt_trans hc (lt_two_mul_self (hrad₁ c))⟩)
  let φ₁W : W₁.Idx → U.Idx := φ₁
  let Afin : Finset U.Idx := Finset.univ.image φ₁ ∪ Finset.univ.image φ₂
  have hsupp₁ : ∀ z : V₂.nerve.Realization, ((f₁.comp F₂) z).1.support ⊆ Afin := fun z ↦ by
    dsimp only [ContinuousMap.comp_apply, f₁]
    rw [rayAtInfinityToNerveMap_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    intro u hu
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
    let cS : ↥S₁ := c
    have hna : (CechOpenCover.nerveSimplicialMap (V := W₁) (U := U) φ₁W
        (fun d η (hη : dist (η ⟨r₁, hr₁.le⟩) (d.1 ⟨r₁, hr₁.le⟩) < 2 * rad₁ d) ↦
          hφ₁ d η hη)) c = φ₁ cS :=
      CechOpenCover.nerveSimplicialMap_apply (V := W₁) (U := U) φ₁W _ c
    change (CechOpenCover.nerveSimplicialMap (V := W₁) (U := U) φ₁W _ c) ∈ Afin
    rw [hna]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₁ (Finset.mem_univ cS))
  have hsupp₂ : ∀ z : V₂.nerve.Realization, (Φ₂ z).1.support ⊆ Afin := fun z ↦ by
    dsimp only [Φ₂]
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    intro u hu
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
    rw [CechOpenCover.nerveSimplicialMap_apply (V := V₂) (U := U) φ₂V hφ₂_sub c]
    let cS : ↥S₂ := c
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ (Finset.mem_univ cS))
  refine nerve_straightLine_pointed_homotopy U.nerve Afin (f₁.comp F₂) Φ₂
    hcomp_base hΦ₂_base hsupp₁ hsupp₂ fun z ↦ ?_
  have hsupp_z := AbstractSimplicialComplex.support_mem V₂.nerve z
  rw [AbstractSimplicialComplex.mem_nerve_iff] at hsupp_z
  obtain ⟨_, η, hη⟩ := hsupp_z
  have hη_mem : ∀ b ∈ z.1.support, η ∈ V₂.sets b := mem_iInter₂.mp hη
  have hF₂_ball : dist (F₂ z).1 (η ⟨r₂, hr₂.le⟩) < min 1 δ₁ := by
    rw [show (F₂ z).1 = catZeroBarycentricMap V₂.nerve (fun b ↦ b.1 ⟨r₂, hr₂.le⟩) z from
      nerveToComplement_apply_val w B R₁ Subset.rfl S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
        (by rwa [max_eq_right hR₁_ge1]) hrad₂_le1 z]
    refine mem_ball.mp (catZeroBarycentricMap_mem_ball V₂.nerve (fun b ↦ b.1 ⟨r₂, hr₂.le⟩)
      (lt_min zero_lt_one hδ₁_pos) fun b hb ↦ ?_)
    have hb_dist : dist (η ⟨r₂, hr₂.le⟩) (b.1 ⟨r₂, hr₂.le⟩) < rad₂ b := hη_mem b hb
    rw [mem_ball, dist_comm]
    exact hb_dist.trans_le (hrad₂_le b)
  have hcontr_dist : dist (η ⟨r₁, hr₁.le⟩) (catZeroContract x₀ r₁ (F₂ z).1) < δ₁ := by
    have hlip := (lipschitzWith_one_catZeroContract x₀ r₁).dist_le_mul (F₂ z).1 (η ⟨r₂, hr₂.le⟩)
    rw [NNReal.coe_one, one_mul, catZeroContract_geodesicRay η hr₁.le hr₂.le hr₁₂,
      dist_comm] at hlip
    exact hlip.trans_lt (hF₂_ball.trans_le (min_le_right _ _))
  rw [AbstractSimplicialComplex.mem_nerve_iff]
  refine ⟨Finset.Nonempty.mono Finset.subset_union_right
      (U.nerve.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem U.nerve (Φ₂ z))).1,
    η, mem_iInter₂.mpr fun u hu ↦ ?_⟩
  rcases Finset.mem_union.mp hu with hu₁ | hu₂
  · dsimp only [ContinuousMap.comp_apply, f₁] at hu₁
    rw [rayAtInfinityToNerveMap_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hu₁
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu₁
    let cS : ↥S₁ := c
    have hna : (CechOpenCover.nerveSimplicialMap (V := W₁) (U := U) φ₁W
        (fun d η (hη : dist (η ⟨r₁, hr₁.le⟩) (d.1 ⟨r₁, hr₁.le⟩) < 2 * rad₁ d) ↦
          hφ₁ d η hη)) c = φ₁ cS :=
      CechOpenCover.nerveSimplicialMap_apply (V := W₁) (U := U) φ₁W _ c
    change η ∈ U.sets (CechOpenCover.nerveSimplicialMap (V := W₁) (U := U) φ₁W _ c)
    rw [hna]
    have hdist_c := rayCoverNerveMap_dist_lt_of_mem_support w S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      δ₁ hδ₁ ⟨catZeroContract x₀ r₁ (F₂ z).1, hR₁ _ (F₂ z).2⟩ hc
    have htri := dist_triangle (η ⟨r₁, hr₁.le⟩) (catZeroContract x₀ r₁ (F₂ z).1)
      (cS.1 ⟨r₁, hr₁.le⟩)
    exact hφ₁ cS η (by linarith [hδ₁ cS])
  · dsimp only [Φ₂] at hu₂
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hu₂
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu₂
    rw [CechOpenCover.nerveSimplicialMap_apply (V := V₂) (U := U) φ₂V hφ₂_sub b]
    exact hφ₂_sub b (hη_mem b hb)

/-- Left inverse law: `visualBoundaryCechBackward w ∘ visualBoundaryCechForward w = id`. -/
theorem visualBoundaryCechBackward_comp_forward (w : GeodesicRay x₀)
    (s : RayFundamentalGroupAtInfinity X w) :
    visualBoundaryCechBackward w (visualBoundaryCechForward w s) = s := by
  classical
  refine Subtype.ext <| funext fun K ↦ ?_
  obtain ⟨R_K, hR_K_max, hKR⟩ := exists_closedBall_ge_le x₀ K 1
  have hR_K : 1 ≤ R_K := (le_max_left (1 : ℝ) 1).trans hR_K_max
  obtain ⟨S₁, hw₁, r₁, hr₁, rad₁, hrad₁, hcov₁, _, hr₁_ge, hrad₁_le, _, _, _⟩ :=
    exists_rayBallCover_refines w (CechOpenCover.trivial (GeodesicRay x₀) w)
      (2 * R_K + 2) 1 (by positivity) zero_lt_one
  let W₁ := rayBallCover w S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
  rw [visualBoundaryCechBackward_apply_eq w K R_K hR_K hKR S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
    hr₁_ge hrad₁_le]
  obtain ⟨S₂, hw₂, r₂, hr₂, rad₂, hrad₂, hcov₂, φ₂, hr₁₂, hrad₂_le, hφ₂0, hφ₂, hsep₂⟩ :=
    exists_rayBallCover_refines w W₁ r₁ 1 hr₁ zero_lt_one
  let δ₂ : ℝ := (Finset.univ : Finset ↥S₂).inf' ⟨⟨w, hw₂⟩, Finset.mem_univ _⟩ rad₂
  have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff _).mpr fun c _ ↦ hrad₂ c
  have hδ₂ : ∀ c : ↥S₂, δ₂ ≤ rad₂ c := fun c ↦ Finset.inf'_le rad₂ (Finset.mem_univ c)
  have hδ₂_le1 : δ₂ ≤ 1 := (hδ₂ ⟨w, hw₂⟩).trans (hrad₂_le ⟨w, hw₂⟩)
  have hsep₂' : ∀ c : ↥S₂, c.1 ≠ w → rad₂ c ≤ dist (w ⟨r₂, hr₂.le⟩) (c.1 ⟨r₂, hr₂.le⟩) :=
    fun c hc ↦ by linarith [hrad₂ c, hsep₂ c hc]
  obtain ⟨R₂, hRr₂, hR₂⟩ :=
    exists_closedBall_compl_catZeroContract_mem_rayGoodRegion x₀ S₂ r₂ hr₂ rad₂ δ₂ hδ₂_pos hcov₂
  have hr₂_le_R₂ : r₂ ≤ R₂ := (le_max_right (1 : ℝ) r₂).trans hRr₂
  let B₂ : Compacts X := ⟨closedBall x₀ R₂, isCompact_closedBall x₀ R₂⟩
  have hKB₂ : K ≤ B₂ := hKR.trans (closedBall_subset_closedBall (by linarith))
  have htB₂ : rayTailEscapeTime w B₂ = R₂ + 1 := rayTailEscapeTime_closedBall w (by linarith)
  have hr₁_le_R₂ : r₁ ≤ rayTailEscapeTime w B₂ := by rw [htB₂]; linarith
  have ht_K : rayTailEscapeTime w K ≤ r₁ :=
    rayEscapeTime_le_of_subset_closedBall hKR (by linarith [max_le hR_K le_rfl]) w
  rw [visualBoundaryCechForward_apply_eq w W₁ S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂'
    δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂ s, rayAtInfinityToNerve_eq_mapOfEq]
  let F₁ := nerveToComplement w K R_K hKR S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
    (by rwa [max_eq_right hR_K]) hrad₁_le
  let f₂ := rayAtInfinityToNerveMap w W₁ S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂ δ₂ hδ₂ R₂ hR₂
  have hF₁_base : F₁ W₁.baseVertex =
      ⟨w ⟨r₁, hr₁.le⟩, ray_notMem_of_subset_closedBall hKR (by linarith [max_le hR_K le_rfl]) w⟩ :=
    nerveToComplement_base w K R_K hKR S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
      (by rwa [max_eq_right hR_K]) hrad₁_le
  have hf₂_base : f₂ (rayTailBasepoint w B₂) = W₁.baseVertex :=
    rayAtInfinityToNerveMap_base w W₁ S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂ φ₂ hφ₂0 hφ₂ hsep₂'
      δ₂ hδ₂_pos hδ₂ R₂ hRr₂ hR₂
  rw [FundamentalGroup.mapOfEq_comp F₁ f₂ hf₂_base hF₁_base (s.1 B₂)]
  let G : C(↥((B₂ : Set X)ᶜ), ↥((K : Set X)ᶜ)) := F₁.comp f₂
  let incl : C(↥((B₂ : Set X)ᶜ), ↥((K : Set X)ᶜ)) :=
    ⟨fun z ↦ ⟨z.1, fun hm ↦ z.2 (hKB₂ hm)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have hG_base : G (rayTailBasepoint w B₂) =
      ⟨w ⟨r₁, mem_Ici.mpr ((rayTailEscapeTime_nonneg w K).trans ht_K)⟩,
        not_mem_of_rayTailEscapeTime_le w K ht_K⟩ :=
    Subtype.ext <| by change (F₁ (f₂ (rayTailBasepoint w B₂))).1 = _; rw [hf₂_base, hF₁_base]
  have hincl_base : incl (rayTailBasepoint w B₂) =
      ⟨w ⟨rayTailEscapeTime w B₂, mem_Ici.mpr (rayTailEscapeTime_nonneg w B₂)⟩,
        not_mem_of_rayTailEscapeTime_le w K (ht_K.trans hr₁_le_R₂)⟩ := rfl
  have hx_dist_pos (x : ↥((B₂ : Set X)ᶜ)) : r₁ < dist x₀ x.1 := by
    have hnot : x.1 ∉ closedBall x₀ R₂ := x.2
    rw [mem_closedBall', not_le] at hnot
    linarith
  have hu_mem (t : unitInterval) (x : ↥((B₂ : Set X)ᶜ)) :
      (1 - (t : ℝ)) + (t : ℝ) * (r₁ / dist x₀ x.1) ∈ Icc (0 : ℝ) 1 := by
    have hd_pos : 0 < dist x₀ x.1 := hr₁.trans (hx_dist_pos x)
    have hdiv_pos : 0 ≤ r₁ / dist x₀ x.1 := div_nonneg hr₁.le hd_pos.le
    have hdiv_le : r₁ / dist x₀ x.1 ≤ 1 := (div_le_one hd_pos).mpr (hx_dist_pos x).le
    exact ⟨add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 hdiv_pos),
      by nlinarith [t.2.1, t.2.2]⟩
  have hH₁_mem (t : unitInterval) (x : ↥((B₂ : Set X)ᶜ)) :
      TauCeti.catZeroGeodesic x₀ x.1 ((1 - (t : ℝ)) + (t : ℝ) * (r₁ / dist x₀ x.1)) ∈
        (K : Set X)ᶜ := by
    intro hm
    have hdx : dist x₀
        (TauCeti.catZeroGeodesic x₀ x.1 ((1 - (t : ℝ)) + (t : ℝ) * (r₁ / dist x₀ x.1))) ≤ R_K := by
      rw [dist_comm]; exact mem_closedBall.mp (hKR hm)
    rw [(TauCeti.isGeodesicSegment_catZeroGeodesic x₀ x.1).dist_source_apply (hu_mem t x)] at hdx
    have hd_pos : 0 < dist x₀ x.1 := hr₁.trans (hx_dist_pos x)
    have hcalc : ((1 - (t : ℝ)) + (t : ℝ) * (r₁ / dist x₀ x.1)) * dist x₀ x.1 =
        (1 - (t : ℝ)) * dist x₀ x.1 + (t : ℝ) * r₁ := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
    have hge : r₁ ≤ (1 - (t : ℝ)) * dist x₀ x.1 + (t : ℝ) * r₁ := by
      nlinarith [t.2.1, sub_nonneg.mpr t.2.2, (hx_dist_pos x).le]
    linarith
  have hH₁_cont : Continuous (fun p : unitInterval × ↥((B₂ : Set X)ᶜ) ↦
      TauCeti.catZeroGeodesic x₀ p.2.1 ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (r₁ / dist x₀ p.2.1))) := by
    have ht_cont : Continuous (fun p : unitInterval × ↥((B₂ : Set X)ᶜ) ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx_cont : Continuous (fun p : unitInterval × ↥((B₂ : Set X)ᶜ) ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hd_ne : ∀ p : unitInterval × ↥((B₂ : Set X)ᶜ), dist x₀ p.2.1 ≠ 0 := fun p ↦
      (hr₁.trans (hx_dist_pos p.2)).ne'
    exact TauCeti.continuous_catZeroGeodesic.comp (continuous_const.prodMk (hx_cont.prodMk
      ((continuous_const.sub ht_cont).add
        (ht_cont.mul (continuous_const.div (continuous_const.dist hx_cont) hd_ne)))))
  have hM_mem (x : ↥((B₂ : Set X)ᶜ)) : catZeroContract x₀ r₁ x.1 ∈ (K : Set X)ᶜ := by
    intro hm
    have hdx : dist x₀ (catZeroContract x₀ r₁ x.1) ≤ R_K := by
      rw [dist_comm]; exact mem_closedBall.mp (hKR hm)
    rw [dist_catZeroContract hr₁.le, min_eq_right (hx_dist_pos x).le] at hdx
    linarith
  let M : C(↥((B₂ : Set X)ᶜ), ↥((K : Set X)ᶜ)) :=
    ⟨fun x ↦ ⟨catZeroContract x₀ r₁ x.1, hM_mem x⟩,
      ((continuous_catZeroContract x₀ r₁).comp continuous_subtype_val).subtype_mk _⟩
  let H₁ : incl.Homotopy M :=
    { toFun := fun p ↦
        ⟨TauCeti.catZeroGeodesic x₀ p.2.1 ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (r₁ / dist x₀ p.2.1)),
          hH₁_mem p.1 p.2⟩
      continuous_toFun := hH₁_cont.subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext <| by
        change TauCeti.catZeroGeodesic x₀ x.1 ((1 - 0) + 0 * (r₁ / dist x₀ x.1)) = x.1
        simp [TauCeti.catZeroGeodesic_one]
      map_one_left := fun x ↦ Subtype.ext <| by
        change TauCeti.catZeroGeodesic x₀ x.1 ((1 - 1) + 1 * (r₁ / dist x₀ x.1)) =
          catZeroContract x₀ r₁ x.1
        rw [catZeroContract_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hx_dist_pos x)))]
        simp }
  have hH₂_mem (t : unitInterval) (x : ↥((B₂ : Set X)ᶜ)) :
      TauCeti.catZeroGeodesic (M x).1 (G x).1 (t : ℝ) ∈ (K : Set X)ᶜ := by
    obtain ⟨_, ⟨η, hη_ball⟩⟩ := mem_rayGoodRegion_iff.mp (hR₂ x.1 x.2)
    have hdist_M : dist (M x).1 (η ⟨r₁, hr₁.le⟩) < 1 := by
      have hlip := (lipschitzWith_one_catZeroContract x₀ r₁).dist_le_mul
        (catZeroContract x₀ r₂ x.1) (η ⟨r₂, hr₂.le⟩)
      rw [NNReal.coe_one, one_mul, catZeroContract_comp x₀ hr₁₂ x.1,
        catZeroContract_geodesicRay η hr₁.le hr₂.le hr₁₂] at hlip
      exact hlip.trans_lt (hη_ball.trans_le hδ₂_le1)
    have hdist_G : dist (G x).1 (η ⟨r₁, hr₁.le⟩) < 1 := by
      change dist (F₁ (f₂ x)).1 (η ⟨r₁, hr₁.le⟩) < 1
      rw [nerveToComplement_apply_val w K R_K hKR S₁ hw₁ r₁ hr₁ rad₁ hrad₁ hcov₁
        (by rwa [max_eq_right hR_K]) hrad₁_le (f₂ x)]
      refine mem_ball.mp (catZeroBarycentricMap_mem_ball W₁.nerve (fun d ↦ d.1 ⟨r₁, hr₁.le⟩)
        one_pos fun d hd ↦ ?_)
      dsimp only [f₂] at hd
      rw [rayAtInfinityToNerveMap_apply,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      let W₂ := rayBallCover w S₂ hw₂ r₂ hr₂ (fun c ↦ 2 * rad₂ c)
        (fun c ↦ mul_pos zero_lt_two (hrad₂ c))
        (fun η ↦ let ⟨c, hc⟩ := hcov₂ η; ⟨c, lt_trans hc (lt_two_mul_self (hrad₂ c))⟩)
      let φ₂W : W₂.Idx → W₁.Idx := φ₂
      let cS : ↥S₂ := c
      have hna : (CechOpenCover.nerveSimplicialMap (V := W₂) (U := W₁) φ₂W
          (fun e η (hη : dist (η ⟨r₂, hr₂.le⟩) (e.1 ⟨r₂, hr₂.le⟩) < 2 * rad₂ e) ↦
            hφ₂ e η hη)) c = φ₂ cS :=
        CechOpenCover.nerveSimplicialMap_apply (V := W₂) (U := W₁) φ₂W _ c
      change ((CechOpenCover.nerveSimplicialMap (V := W₂) (U := W₁) φ₂W _ c).1
        ⟨r₁, hr₁.le⟩) ∈ ball (η ⟨r₁, hr₁.le⟩) 1
      rw [hna]
      have hdist_c := rayCoverNerveMap_dist_lt_of_mem_support w S₂ hw₂ r₂ hr₂ rad₂ hrad₂ hcov₂
        δ₂ hδ₂ ⟨catZeroContract x₀ r₂ x.1, hR₂ x.1 x.2⟩ hc
      have htri := dist_triangle (η ⟨r₂, hr₂.le⟩) (catZeroContract x₀ r₂ x.1) (cS.1 ⟨r₂, hr₂.le⟩)
      have hη_ball' : dist (η ⟨r₂, hr₂.le⟩) (catZeroContract x₀ r₂ x.1) < δ₂ := by
        rwa [dist_comm]
      have hmem_W₁ : dist (η ⟨r₁, hr₁.le⟩) ((φ₂ cS).1 ⟨r₁, hr₁.le⟩) < rad₁ (φ₂ cS) :=
        hφ₂ cS η (by linarith [hδ₂ cS])
      rw [dist_comm] at hmem_W₁
      exact mem_ball.mpr (hmem_W₁.trans_le (hrad₁_le (φ₂ cS)))
    have hconv := isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_closedBall (η ⟨r₁, hr₁.le⟩) 1)
      (TauCeti.isGeodesicSegment_catZeroGeodesic (M x).1 (G x).1)
      (mem_closedBall.mpr hdist_M.le) (mem_closedBall.mpr hdist_G.le) (t : ℝ) t.2
    intro hm
    have hdx : dist x₀ (TauCeti.catZeroGeodesic (M x).1 (G x).1 (t : ℝ)) ≤ R_K := by
      rw [dist_comm]; exact mem_closedBall.mp (hKR hm)
    have htri := dist_triangle x₀ (TauCeti.catZeroGeodesic (M x).1 (G x).1 (t : ℝ)) (η ⟨r₁, hr₁.le⟩)
    rw [η.dist_base_apply] at htri
    have hball_le : dist (TauCeti.catZeroGeodesic (M x).1 (G x).1 (t : ℝ)) (η ⟨r₁, hr₁.le⟩) ≤ 1 :=
      mem_closedBall.mp hconv
    linarith
  let H₂ : M.Homotopy G :=
    { toFun := fun p ↦ ⟨TauCeti.catZeroGeodesic (M p.2).1 (G p.2).1 (p.1 : ℝ), hH₂_mem p.1 p.2⟩
      continuous_toFun := (TauCeti.continuous_catZeroGeodesic.comp
        ((continuous_subtype_val.comp (M.continuous.comp continuous_snd)).prodMk
          ((continuous_subtype_val.comp (G.continuous.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (TauCeti.catZeroGeodesic_zero _ _)
      map_one_left := fun x ↦ Subtype.ext (TauCeti.catZeroGeodesic_one _ _) }
  let H : incl.Homotopy G := H₁.trans H₂
  let τ₁ : unitInterval → ℝ := fun q ↦
    if (q : ℝ) ≤ 1 / 2 then
      (1 - 2 * (q : ℝ)) * rayTailEscapeTime w B₂ + (2 * (q : ℝ)) * r₁
    else r₁
  have hτ₁_cont : Continuous τ₁ := by
    refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const
      fun q hq ↦ by rw [hq]; ring
    exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul
      continuous_const).add ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hτ₁_ge (q : unitInterval) : r₁ ≤ τ₁ q := by
    dsimp only [τ₁]; split_ifs with hq
    · nlinarith [q.2.1, show 0 ≤ 1 - 2 * (q : ℝ) by linarith]
    · exact le_rfl
  have hgeod_ray {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
      TauCeti.catZeroGeodesic x₀ (rayTailBasepoint w B₂).1 α =
        w ⟨max 0 (α * rayTailEscapeTime w B₂), le_max_left _ _⟩ := by
    have ht_pos : 0 < rayTailEscapeTime w B₂ := hr₁.trans_le hr₁_le_R₂
    let σ : ℝ → X := fun u ↦ w ⟨max 0 (u * rayTailEscapeTime w B₂), le_max_left _ _⟩
    have hσ : TauCeti.IsGeodesicSegment σ x₀ (rayTailBasepoint w B₂).1 := by
      refine ⟨by simp [σ], by simp [σ, max_eq_right (rayTailEscapeTime_nonneg w B₂)],
        fun u hu v hv ↦ ?_⟩
      simp only [σ, max_eq_right (mul_nonneg hu.1 (rayTailEscapeTime_nonneg w B₂)),
        max_eq_right (mul_nonneg hv.1 (rayTailEscapeTime_nonneg w B₂)),
        GeodesicRay.dist_apply, GeodesicRay.dist_base_apply,
        ← sub_mul, abs_mul, abs_of_pos ht_pos]
    exact (hσ.eq_catZeroGeodesic hα).symm
  have hH_base (q : unitInterval) :
      (H.evalAt (rayTailBasepoint w B₂) q : X) =
        w ⟨τ₁ q, mem_Ici.mpr (hr₁.le.trans (hτ₁_ge q))⟩ := by
    change (H (q, rayTailBasepoint w B₂) : X) = _
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs with hq
    · dsimp only [H₁]
      let q₂ : unitInterval := ⟨2 * (q : ℝ), by linarith [q.2.1], by linarith⟩
      have hd_b₂ : dist x₀ (rayTailBasepoint w B₂).1 = rayTailEscapeTime w B₂ :=
        w.dist_base_apply _
      have ht_pos : 0 < rayTailEscapeTime w B₂ := hr₁.trans_le hr₁_le_R₂
      change TauCeti.catZeroGeodesic x₀ (rayTailBasepoint w B₂).1
        ((1 - (q₂ : ℝ)) + (q₂ : ℝ) * (r₁ / dist x₀ (rayTailBasepoint w B₂).1)) = _
      rw [hgeod_ray (hu_mem q₂ (rayTailBasepoint w B₂)), hd_b₂]
      refine congrArg w (Subtype.ext ?_)
      have harg :
          ((1 - (q₂ : ℝ)) + (q₂ : ℝ) * (r₁ / rayTailEscapeTime w B₂)) * rayTailEscapeTime w B₂ =
            τ₁ q := by
        simp only [τ₁, hq, ↓reduceIte, q₂]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ ht_pos.ne']
      change max 0 (((1 - (q₂ : ℝ)) + (q₂ : ℝ) * (r₁ / rayTailEscapeTime w B₂)) *
        rayTailEscapeTime w B₂) = τ₁ q
      rw [harg, max_eq_right (hr₁.le.trans (hτ₁_ge q))]
    · have hM_b₂ : (M (rayTailBasepoint w B₂) : X) = w ⟨r₁, hr₁.le⟩ :=
        catZeroContract_geodesicRay w hr₁.le (rayTailEscapeTime_nonneg w B₂) hr₁_le_R₂
      dsimp only [H₂]
      change TauCeti.catZeroGeodesic (M (rayTailBasepoint w B₂)).1
        (G (rayTailBasepoint w B₂)).1 _ = _
      rw [hM_b₂, show (G (rayTailBasepoint w B₂) : X) = w ⟨r₁, hr₁.le⟩ by rw [hG_base],
        TauCeti.catZeroGeodesic_self]
      exact congrArg w (Subtype.ext (by simp only [τ₁, hq, ↓reduceIte]))
  let τ₂ : unitInterval → ℝ := fun q ↦ (q : ℝ) * r₁ + (1 - (q : ℝ)) * rayTailEscapeTime w B₂
  have hτ₂_cont : Continuous τ₂ := (continuous_subtype_val.mul continuous_const).add
    ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  have hτ₂_ge (q : unitInterval) : r₁ ≤ τ₂ q := by
    dsimp only [τ₂]; nlinarith [q.2.1, sub_nonneg.mpr q.2.2]
  let κ : unitInterval × unitInterval → ℝ := fun p ↦ (1 - (p.1 : ℝ)) * τ₂ p.2 + (p.1 : ℝ) * τ₁ p.2
  have hκ_cont : Continuous κ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hτ₂_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hτ₁_cont.comp continuous_snd))
  have hκ_ge (p : unitInterval × unitInterval) : r₁ ≤ κ p := by
    dsimp only [κ]; nlinarith [p.1.2.1, sub_nonneg.mpr p.1.2.2, hτ₁_ge p.2, hτ₂_ge p.2]
  have hp_hom : (((rayTailPath w ht_K hr₁_le_R₂).symm).cast hincl_base hG_base).Homotopic
      (H.evalAt (rayTailBasepoint w B₂)) := by
    refine ⟨{
      toFun := fun p ↦ ⟨w ⟨κ p, mem_Ici.mpr (hr₁.le.trans (hκ_ge p))⟩,
        not_mem_of_rayTailEscapeTime_le w K (ht_K.trans (hκ_ge p))⟩
      continuous_toFun :=
        Continuous.subtype_mk (w.1.continuous.comp (Continuous.subtype_mk hκ_cont _)) _
      map_zero_left := fun q ↦ Subtype.ext <| by
        change w ⟨κ (0, q), _⟩ =
          ((((rayTailPath w ht_K hr₁_le_R₂).symm).cast hincl_base hG_base) q : X)
        rw [Path.cast_coe,
          Path.symm_apply]; dsimp only [Function.comp_apply]; rw [rayTailPath_apply]
        exact congrArg w (Subtype.ext (by simp [κ, τ₂, unitInterval.coe_symm_eq]))
      map_one_left := fun q ↦ Subtype.ext <| by
        change w ⟨κ (1, q), _⟩ = (H.evalAt (rayTailBasepoint w B₂) q : X)
        rw [hH_base q]; exact congrArg w (Subtype.ext (by simp [κ]))
      prop' := fun u q hq ↦ by
        rcases hq with rfl | rfl
        · refine Subtype.ext ?_
          change w ⟨κ (u, 0), _⟩ =
            ((((rayTailPath w ht_K hr₁_le_R₂).symm).cast hincl_base hG_base) 0 : X)
          rw [Path.source, hincl_base]; refine congrArg w (Subtype.ext ?_)
          simp only [κ, τ₂, τ₁]
          split_ifs with h0
          · change (1 - (u : ℝ)) * (0 * r₁ + (1 - 0) * rayTailEscapeTime w B₂) +
              (u : ℝ) * ((1 - 2 * 0) * rayTailEscapeTime w B₂ + 2 * 0 * r₁) = rayTailEscapeTime w B₂
            ring
          · exfalso; exact h0 (by norm_num)
        · refine Subtype.ext ?_
          change w ⟨κ (u, 1), _⟩ =
            ((((rayTailPath w ht_K hr₁_le_R₂).symm).cast hincl_base hG_base) 1 : X)
          rw [Path.target, hG_base]; refine congrArg w (Subtype.ext ?_)
          simp only [κ, τ₂, τ₁]
          split_ifs with h1
          · exfalso; exact (show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num) h1
          · change (1 - (u : ℝ)) * (1 * r₁ + (1 - 1) * rayTailEscapeTime w B₂) + (u : ℝ) * r₁ = r₁
            ring }⟩
  have hmap_eq := fundamentalGroupMulEquivOfPath_mapOfEq_eq incl G hincl_base hG_base
    (rayTailPath w ht_K hr₁_le_R₂).symm H hp_hom (s.1 B₂)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm] at hmap_eq
  rw [← hmap_eq]
  have hhom := rayTailPath_trans_homotopic w le_rfl ht_K hr₁_le_R₂
  have heq_equiv : FundamentalGroup.fundamentalGroupMulEquivOfPath
        (rayTailPath w le_rfl (ht_K.trans hr₁_le_R₂)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht_K)).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w ht_K hr₁_le_R₂)) := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact fundamentalGroupMulEquivOfPath_congr hhom.symm
  change ((FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht_K)).symm
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w ht_K hr₁_le_R₂)).symm
        (FundamentalGroup.mapOfEq incl hincl_base (s.1 B₂)))) = s.1 K
  have htrans_apply :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w le_rfl ht_K)).symm
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath (rayTailPath w ht_K hr₁_le_R₂)).symm
            (FundamentalGroup.mapOfEq incl hincl_base (s.1 B₂))) =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (rayTailPath w le_rfl (ht_K.trans hr₁_le_R₂))).symm
          (FundamentalGroup.mapOfEq incl hincl_base (s.1 B₂)) := by
    rw [heq_equiv]; rfl
  rw [htrans_apply]
  have hrefl_symm :
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (rayTailPath w (K := B₂) le_rfl le_rfl)).symm (s.1 B₂) = s.1 B₂ := by
    rw [fundamentalGroupMulEquivOfPath_congr (rayTailPath_refl_homotopic w le_rfl),
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]; rfl
  have hcomp_bt := DFunLike.congr_fun
    (rayTailBonding_comp_rayTailPath w hKB₂
      (le_rfl : rayTailEscapeTime w B₂ ≤ rayTailEscapeTime w B₂))
    (s.1 B₂)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hrefl_symm] at hcomp_bt
  rw [← hcomp_bt]
  exact (mem_rayTailPiOneSubgroup_iff s.1).mp s.2 hKB₂

end InverseLaws

section Equiv

variable {X : Type u} [MetricSpace X] [ProperSpace X] [TauCeti.IsCATZeroSpace X] {x₀ : X}

/-- Canonical group isomorphism `π₁^∞(X, w) ≃* π̌₁(R(X, x₀), w)` between the fundamental group at
infinity along `w` and the Čech fundamental group of the visual boundary pointed at `w`. -/
noncomputable def visualBoundaryCechEquiv (w : GeodesicRay x₀) :
    RayFundamentalGroupAtInfinity X w ≃* CechCoverFundamentalGroup (GeodesicRay x₀) w where
  toFun := visualBoundaryCechForward w
  invFun := visualBoundaryCechBackward w
  left_inv := visualBoundaryCechBackward_comp_forward w
  right_inv := visualBoundaryCechForward_comp_backward w
  map_mul' := (visualBoundaryCechForward w).map_mul

/-- Forward evaluation of `PaperLib.Metric.visualBoundaryCechEquiv`. -/
@[simp] theorem visualBoundaryCechEquiv_apply (w : GeodesicRay x₀)
    (h : RayFundamentalGroupAtInfinity X w) :
    visualBoundaryCechEquiv w h = visualBoundaryCechForward w h := by
  rw [visualBoundaryCechEquiv]; rfl

/-- Inverse evaluation of `PaperLib.Metric.visualBoundaryCechEquiv`. -/
@[simp] theorem visualBoundaryCechEquiv_symm_apply (w : GeodesicRay x₀)
    (g : CechCoverFundamentalGroup (GeodesicRay x₀) w) :
    (visualBoundaryCechEquiv w).symm g = visualBoundaryCechBackward w g := by
  rw [visualBoundaryCechEquiv]; rfl

/-- Underlying forward `MonoidHom` of `PaperLib.Metric.visualBoundaryCechEquiv`. -/
@[simp] theorem coe_visualBoundaryCechEquiv (w : GeodesicRay x₀) :
    (visualBoundaryCechEquiv w : RayFundamentalGroupAtInfinity X w →*
      CechCoverFundamentalGroup (GeodesicRay x₀) w) = visualBoundaryCechForward w := by
  rw [visualBoundaryCechEquiv]; ext; rfl

/-- Underlying inverse `MonoidHom` of `PaperLib.Metric.visualBoundaryCechEquiv`. -/
@[simp] theorem coe_visualBoundaryCechEquiv_symm (w : GeodesicRay x₀) :
    ((visualBoundaryCechEquiv w).symm : CechCoverFundamentalGroup (GeodesicRay x₀) w →*
      RayFundamentalGroupAtInfinity X w) = visualBoundaryCechBackward w := by
  rw [visualBoundaryCechEquiv]; ext; rfl

end Equiv

section MainTheoremAndWitnesses

/-- **Unconditional Conner--Fischer Visual Boundary Isomorphism Theorem**: for every proper
$\mathrm{CAT}(0)$ metric space `X` and every unit-speed geodesic ray `w : Metric.GeodesicRay x₀`,
without any local connectivity or semilocally-simply-connectedness assumptions on the visual
boundary, `RayFundamentalGroupAtInfinity X w` is isomorphic to
`CechCoverFundamentalGroup (Metric.GeodesicRay x₀) w`. -/
theorem conner_fischer_boundary_cech_iso_unconditional (X : Type u) [MetricSpace X]
    [ProperSpace X] [TauCeti.IsCATZeroSpace X] {x₀ : X} (w : GeodesicRay x₀) :
    Nonempty (RayFundamentalGroupAtInfinity X w ≃* CechCoverFundamentalGroup (GeodesicRay x₀) w) :=
  ⟨visualBoundaryCechEquiv w⟩

private noncomputable def realUnitRay (dir : ℝ) (hdir : |dir| = 1) : GeodesicRay (0 : ℝ) :=
  ⟨⟨fun t ↦ dir * (t : ℝ), continuous_const.mul continuous_subtype_val⟩, by simp, fun s t ↦ by
    dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, ← mul_sub, abs_mul, hdir, one_mul]⟩

private theorem conner_fischer_euclidean_fin2_witness :
    ∃ w₁ w₂ : GeodesicRay (0 : ℝ), w₁ ≠ w₂ ∧
      Nonempty (RayFundamentalGroupAtInfinity ℝ w₁ ≃*
        CechCoverFundamentalGroup (GeodesicRay (0 : ℝ)) w₁) := by
  let w₁ : GeodesicRay (0 : ℝ) := realUnitRay 1 (by norm_num)
  let w₂ : GeodesicRay (0 : ℝ) := realUnitRay (-1) (by norm_num)
  refine ⟨w₁, w₂, ?_, conner_fischer_boundary_cech_iso_unconditional ℝ w₁⟩
  intro heq
  have h1 := congrArg (fun γ : GeodesicRay (0 : ℝ) ↦ γ ⟨1, zero_le_one⟩) heq
  change (1 : ℝ) * (1 : ℝ) = (-1 : ℝ) * (1 : ℝ) at h1
  norm_num at h1

private theorem conner_fischer_euclidean_plane_witness :
    ∃ w₁ w₂ : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)), w₁ ≠ w₂ ∧
      Nonempty (RayFundamentalGroupAtInfinity (EuclideanSpace ℝ (Fin 2)) w₁ ≃*
        CechCoverFundamentalGroup (GeodesicRay (0 : EuclideanSpace ℝ (Fin 2))) w₁) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let mkRay : (v : EuclideanSpace ℝ (Fin 2)) → ‖v‖ = 1 →
      GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)) := fun v hv ↦
    ⟨⟨fun t ↦ (t : ℝ) • v, continuous_subtype_val.smul continuous_const⟩, by simp, fun s t ↦ by
      dsimp only [ContinuousMap.coe_mk]
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]⟩
  let w₁ := mkRay e₀ he₀
  let w₂ := mkRay e₁ he₁
  refine ⟨w₁, w₂, ?_,
    conner_fischer_boundary_cech_iso_unconditional (EuclideanSpace ℝ (Fin 2)) w₁⟩
  intro heq
  have h1 := congrArg (fun γ : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)) ↦
    (γ ⟨1, zero_le_one⟩) 0) heq
  change ((1 : ℝ) • e₀) 0 = ((1 : ℝ) • e₁) 0 at h1
  simp [e₀, e₁] at h1

end MainTheoremAndWitnesses

end PaperLib.Metric
