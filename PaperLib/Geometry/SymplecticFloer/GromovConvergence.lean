/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.BubbleAnalysis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Global Gromov compactness for pseudoholomorphic curves

Combining the local bubbling compactness on discs
(`PaperLib.Geometry.SymplecticFloer.DarbouxCompactness`), connected bubble extraction at
concentration points (`PaperLib.Geometry.SymplecticFloer.BubbleAnalysis`), sphere energy
quantization (`PaperLib.Geometry.SymplecticFloer.NeckAnalysis`), and orientation-preserving
isothermal charts (`PaperLib.Geometry.SymplecticFloer.IsothermalChart`), this module proves
`TauCeti.gromov_pseudoholomorphic_compactness_core`, the global Gromov compactness theorem for
pseudoholomorphic curves from a closed complex-oriented almost complex surface into a closed
symplectic manifold with a tamed almost complex structure.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Theorems 4.1.4 and 4.6.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff EuclideanSpace Manifold Real

namespace TauCeti

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Topological and local-chart helpers -/

/-- Any finite set in a Hausdorff space admits pairwise disjoint open neighborhoods. -/
private theorem exists_pairwise_disjoint_open_nhds {X : Type*} [TopologicalSpace X] [T2Space X]
    (Z : Finset X) :
    ∃ U : X → Set X, (∀ z ∈ Z, IsOpen (U z) ∧ z ∈ U z) ∧
      Pairwise fun a b : Z ↦ Disjoint (U a.1) (U b.1) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ univ, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun a ↦
      False.elim (Finset.notMem_empty a.1 a.2)⟩
  | @insert z s hz ih =>
    obtain ⟨U₀, hU₀_open, hU₀_disj⟩ := ih
    have hsep : ∀ x : s, ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ z ∈ V ∧ x.1 ∈ W ∧ Disjoint V W :=
      fun x ↦ t2_separation fun h ↦ hz (h ▸ x.2)
    choose V W hV_open hW_open hzV hxW hVW using hsep
    let U : X → Set X := fun y ↦
      if y = z then ⋂ x ∈ s.attach, V x
      else if hy : y ∈ s then U₀ y ∩ W ⟨y, hy⟩
      else univ
    refine ⟨U, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · simp only [U, ↓reduceIte, mem_iInter]
        exact ⟨isOpen_biInter_finset fun x _ ↦ hV_open x, fun x _ ↦ hzV x⟩
      · have hne : y ≠ z := fun h ↦ hz (h ▸ hys)
        simp only [U, hne, ↓reduceIte, hys, ↓reduceDIte]
        exact ⟨(hU₀_open y hys).1.inter (hW_open ⟨y, hys⟩), (hU₀_open y hys).2, hxW ⟨y, hys⟩⟩
    · intro a b hab
      have hne_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      rcases Finset.mem_insert.mp a.2 with ha | has <;>
        rcases Finset.mem_insert.mp b.2 with hb | hbs
      · exact False.elim (hne_val (ha.trans hb.symm))
      · have hbne : b.1 ≠ z := fun h ↦ hz (h ▸ hbs)
        simp only [U, ha, ↓reduceIte, hbne, hbs, ↓reduceDIte]
        refine Disjoint.mono ?_ inter_subset_right (hVW ⟨b.1, hbs⟩)
        exact biInter_subset_of_mem (Finset.mem_attach s ⟨b.1, hbs⟩)
      · have hane : a.1 ≠ z := fun h ↦ hz (h ▸ has)
        simp only [U, hb, ↓reduceIte, hane, has, ↓reduceDIte]
        refine Disjoint.mono inter_subset_right ?_ (hVW ⟨a.1, has⟩).symm
        exact biInter_subset_of_mem (Finset.mem_attach s ⟨a.1, has⟩)
      · have hane : a.1 ≠ z := fun h ↦ hz (h ▸ has)
        have hbne : b.1 ≠ z := fun h ↦ hz (h ▸ hbs)
        simp only [U, hane, hbne, ↓reduceIte, has, hbs, ↓reduceDIte]
        have hne' : (⟨a.1, has⟩ : s) ≠ ⟨b.1, hbs⟩ := fun h ↦ hne_val (by injection h)
        exact Disjoint.mono inter_subset_left inter_subset_left (hU₀_disj hne')

section SurfaceChartHelpers

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [BoundarylessManifold I C]
  [T2Space C]
variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [ChartedSpace H C] [IsManifold I ∞ C] [BoundarylessManifold I C] [T2Space C] in
/-- An open image of a sub-ball under an isothermal open embedding is open. -/
private theorem isOpen_image_of_isothermalChart {r : ℝ} {φ : ℂ → C}
    (hφ_emb : IsOpenEmbedding (fun z : ball (0 : ℂ) r ↦ φ z.1))
    {s : Set ℂ} (hs_open : IsOpen s) (hs_sub : s ⊆ ball (0 : ℂ) r) :
    IsOpen (φ '' s) := by
  have heq : φ '' s = (fun z : ball (0 : ℂ) r ↦ φ z.1) '' ((↑) ⁻¹' s) := by
    ext c; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hs_sub hw⟩, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, hw, rfl⟩
  rw [heq]
  exact hφ_emb.isOpenMap _ (hs_open.preimage continuous_subtype_val)

omit [BoundarylessManifold I C] [T2Space C] [FiniteDimensional ℝ E'] in
/-- Smoothness and pseudoholomorphicity descend through an orientation-preserving isothermal
chart. -/
private theorem contMDiffAt_and_isPseudoholomorphicAt_of_isothermalChart
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    {J : SmoothAlmostComplexStructure I' M}
    {r ρ : ℝ} (hρ_le : ρ ≤ r) {φ : ℂ → C}
    (hφ_sm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r))
    (hφ_hol : ∀ z ∈ ball (0 : ℂ) r, IsPseudoholomorphicAt complexAlmostComplexStructure j φ z)
    (hφ_or : ∀ z : ball (0 : ℂ) r,
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) r, isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) r ↦ φ w.1) z)
    {u : C → M} {v : ℂ → M}
    (hv_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (ball (0 : ℂ) ρ))
    (hv_hol : ∀ z ∈ ball (0 : ℂ) ρ, IsPseudoholomorphicAt complexAlmostComplexStructure J v z)
    (hagree : ∀ z ∈ ball (0 : ℂ) ρ, u (φ z) = v z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) :
    ContMDiffAt I I' ∞ u (φ w) ∧ IsPseudoholomorphicAt j J u (φ w) := by
  have hw_r : w ∈ ball (0 : ℂ) r := ball_subset_ball hρ_le hw
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) r, isOpen_ball⟩
  let Φ : U → C := fun z ↦ φ z.1
  have hΦ_sm : ContMDiff 𝓘(ℝ, ℂ) I ∞ Φ := fun z ↦
    (hφ_sm.contMDiffAt (isOpen_ball.mem_nhds z.2)).comp z (contMDiff_subtype_val z)
  obtain ⟨e, he⟩ := (hφ_or ⟨w, hw_r⟩).isInvertible_mfderiv
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ Φ ⟨w, hw_r⟩ :=
    isLocalDiffeomorphAt_of_mfderiv_eq hΦ_sm.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp) he
  have hcomp_sm : ContMDiffAt 𝓘(ℝ, ℂ) I' ∞ (u ∘ Φ) ⟨w, hw_r⟩ := by
    have hnbd : {z : U | z.1 ∈ ball (0 : ℂ) ρ} ∈ 𝓝 (⟨w, hw_r⟩ : U) :=
      (isOpen_ball.preimage continuous_subtype_val).mem_nhds hw
    have hev : (u ∘ Φ) =ᶠ[𝓝 (⟨w, hw_r⟩ : U)] (fun z : U ↦ v z.1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hnbd, fun z hz ↦ hagree z.1 hz⟩
    exact ((hv_sm.contMDiffAt (isOpen_ball.mem_nhds hw)).comp (⟨w, hw_r⟩ : U)
      (contMDiff_subtype_val (⟨w, hw_r⟩ : U))).congr_of_eventuallyEq hev
  have hu_sm : ContMDiffAt I I' ∞ u (φ w) := (hloc.contMDiffAt_comp_iff le_rfl).mp hcomp_sm
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) I φ w) := fun ξ ↦ by
    obtain ⟨η, hη⟩ := e.surjective ξ
    have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) I φ w :=
      (hφ_sm.contMDiffAt (isOpen_ball.mem_nhds hw_r)).mdifferentiableAt (by simp)
    have h1 := DFunLike.congr_fun (mfderiv_comp (⟨w, hw_r⟩ : U) hφd
      ((contMDiff_subtype_val (n := ∞) (U := U) ⟨w, hw_r⟩).mdifferentiableAt (by simp))) η
    rw [ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val] at h1
    exact ⟨Manifold.tangentSpaceOpenEquiv (⟨w, hw_r⟩ : U) η,
      h1.symm.trans ((DFunLike.congr_fun he η).symm.trans hη)⟩
  have hu_diff : MDifferentiableAt I I' u (φ w) := hu_sm.mdifferentiableAt (by simp)
  have hcomp_hol : IsPseudoholomorphicAt complexAlmostComplexStructure J (u ∘ φ) w := by
    have hev : (u ∘ φ) =ᶠ[𝓝 w] v :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) ρ, isOpen_ball.mem_nhds hw, hagree⟩
    refine isPseudoholomorphicAt_iff_mfderiv.2
      ⟨(hv_hol w hw).mdifferentiableAt.congr_of_eventuallyEq hev, fun ξ ↦ ?_⟩
    have hcomm : ∀ {x₁ x₂ : M} (_ : x₁ = x₂)
        {a₁ : TangentSpace I' x₁} {a₂ : TangentSpace I' x₂} (_ : (a₁ : E') = a₂)
        {b₁ : TangentSpace I' x₁} {b₂ : TangentSpace I' x₂} (_ : (b₁ : E') = b₂),
        a₂ = J x₂ b₂ → a₁ = J x₁ b₁ := by
      rintro x _ rfl a₁ a₂ ha b₁ b₂ hb h; exact ha.trans (h.trans (congrArg (J x) hb.symm))
    exact hcomm (hagree w hw) (DFunLike.congr_fun hev.mfderiv_eq _)
      (DFunLike.congr_fun hev.mfderiv_eq _) ((hv_hol w hw).mfderiv_apply_commute ξ)
  refine ⟨hu_sm, isPseudoholomorphicAt_iff_mfderiv.2 ⟨hu_diff, fun ξ ↦ ?_⟩⟩
  obtain ⟨ζ, rfl⟩ := hsurj ξ
  have hchain (z' : TangentSpace 𝓘(ℝ, ℂ) w) : mfderiv 𝓘(ℝ, ℂ) I' (u ∘ φ) w z' =
      mfderiv I I' u (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w z') := by
    rw [mfderiv_comp w hu_diff (hφ_hol w hw_r).mdifferentiableAt, ContinuousLinearMap.comp_apply]
  rw [← (hφ_hol w hw_r).mfderiv_apply_commute ζ, ← hchain,
    hcomp_hol.mfderiv_apply_commute ζ, hchain]; rfl

omit [BoundarylessManifold I C] [T2Space C] [FiniteDimensional ℝ E'] in
/-- Two-sided area comparison for a bump supported in a sub-ball of an isothermal chart. -/
private theorem setIntegral_bump_bounds
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {R ρ₁ ρ₂ : ℝ} {φ : ℂ → C} (hρ₁_le : ρ₁ ≤ ρ₂) (hρ₂_lt : ρ₂ < R)
    (hφ_sm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) R))
    (hφ_emb : IsOpenEmbedding (fun z : ball (0 : ℂ) R ↦ φ z.1))
    (hφ_hol : ∀ z ∈ ball (0 : ℂ) R, IsPseudoholomorphicAt complexAlmostComplexStructure j φ z)
    (hφ_or : ∀ z : ball (0 : ℂ) R,
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) R, isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) R ↦ φ w.1) z)
    {β : C → ℝ} (hβ_sm : ContMDiff I 𝓘(ℝ) ∞ β) (hβ_cpt : HasCompactSupport β)
    (hβ01 : ∀ x, β x ∈ Icc 0 1)
    (hβ_tsupp : tsupport β ⊆ φ '' ball (0 : ℂ) ρ₂)
    (hβ_one : ∀ y ∈ closedBall (0 : ℂ) ρ₁, β (φ y) = 1)
    {v : C → M} (hv : ContMDiff I I' ∞ v) (hv_hol : IsPseudoholomorphic j J v) :
    (∫ y in ball (0 : ℂ) ρ₁, complexAreaDensity σ (v ∘ φ) y ≤
      integralTopForm o (fun x ↦ β x • (SmoothForm.mpullback v hv σ).1 x)) ∧
    (integralTopForm o (fun x ↦ β x • (SmoothForm.mpullback v hv σ).1 x) ≤
      ∫ y in ball (0 : ℂ) ρ₂, complexAreaDensity σ (v ∘ φ) y) := by
  have htsupp_R : tsupport β ⊆ φ '' ball (0 : ℂ) R :=
    hβ_tsupp.trans (image_mono (ball_subset_ball hρ₂_lt.le))
  rw [integralTopForm_funSMul_eq_setIntegral_complexAreaDensity o σ hv
    hφ_sm hφ_emb hφ_or hβ_sm hβ_cpt htsupp_R]
  have hdens_nn : ∀ y ∈ ball (0 : ℂ) R, 0 ≤ complexAreaDensity σ (v ∘ φ) y := fun y hy ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
      ((hv_hol.isPseudoholomorphicAt (φ y)).comp (hφ_hol y hy))
  have hβ_zero : ∀ y ∈ ball (0 : ℂ) R, y ∉ ball (0 : ℂ) ρ₂ → β (φ y) = 0 := by
    intro y hy hy_not
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ hy_not ?_
    obtain ⟨w, hw, hEq⟩ := hβ_tsupp hm
    have : (⟨w, ball_subset_ball hρ₂_lt.le hw⟩ : ball (0 : ℂ) R) = ⟨y, hy⟩ := hφ_emb.injective hEq
    have : w = y := congrArg Subtype.val this
    rwa [← this]
  have heq_ρ₂ : ∫ y in ball (0 : ℂ) R, β (φ y) * complexAreaDensity σ (v ∘ φ) y =
      ∫ y in ball (0 : ℂ) ρ₂, β (φ y) * complexAreaDensity σ (v ∘ φ) y := by
    rw [← integral_indicator isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet]
    congr 1; ext y
    by_cases hy2 : y ∈ ball (0 : ℂ) ρ₂
    · rw [indicator_of_mem (ball_subset_ball hρ₂_lt.le hy2), indicator_of_mem hy2]
    · rw [indicator_of_notMem hy2]
      by_cases hyR : y ∈ ball (0 : ℂ) R
      · rw [indicator_of_mem hyR, hβ_zero y hyR hy2, zero_mul]
      · rw [indicator_of_notMem hyR]
  have hint_ρ₂ : IntegrableOn (complexAreaDensity σ (v ∘ φ)) (ball (0 : ℂ) ρ₂) :=
    (((continuousOn_complexAreaDensity isOpen_ball (hv.comp_contMDiffOn hφ_sm)).mono
      (closedBall_subset_ball hρ₂_lt)).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hint_prod : IntegrableOn (fun y ↦ β (φ y) * complexAreaDensity σ (v ∘ φ) y)
      (ball (0 : ℂ) ρ₂) :=
    (((hβ_sm.continuous.comp_continuousOn hφ_sm.continuousOn).mul
      (continuousOn_complexAreaDensity isOpen_ball (hv.comp_contMDiffOn hφ_sm))).mono
        (closedBall_subset_ball hρ₂_lt)).integrableOn_compact
          (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  rw [heq_ρ₂]
  constructor
  · calc ∫ y in ball (0 : ℂ) ρ₁, complexAreaDensity σ (v ∘ φ) y
        = ∫ y in ball (0 : ℂ) ρ₁, β (φ y) * complexAreaDensity σ (v ∘ φ) y := by
          refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
          rw [hβ_one y (ball_subset_closedBall hy), one_mul]
      _ ≤ ∫ y in ball (0 : ℂ) ρ₂, β (φ y) * complexAreaDensity σ (v ∘ φ) y := by
          refine setIntegral_mono_set hint_prod ?_ (ball_subset_ball hρ₁_le).eventuallySubset
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          exact mul_nonneg (hβ01 (φ y)).1 (hdens_nn y (ball_subset_ball hρ₂_lt.le hy))
  · refine setIntegral_mono_on hint_prod hint_ρ₂ isOpen_ball.measurableSet fun y hy ↦ ?_
    have hnn := hdens_nn y (ball_subset_ball hρ₂_lt.le hy)
    nlinarith [(hβ01 (φ y)).2]

omit [BoundarylessManifold I C] [FiniteDimensional ℝ E'] in
/-- **Coordinate-free energy transfer between overlapping isothermal charts.**
Given two orientation-preserving isothermal charts `(r₁, φ₁)` and `(r₂, φ₂)` matching at
`φ₁ w₁ = φ₂ 0` and any radius `0 < ρ₂ < r₂`, there exists `δ > 0` with
`closedBall w₁ δ ⊆ ball 0 r₁` such that every smooth `J`-holomorphic curve `v : C → M` satisfies
`∫_{ball w₁ δ} complexAreaDensity σ (v ∘ φ₁) ≤ ∫_{ball 0 ρ₂} complexAreaDensity σ (v ∘ φ₂)`. -/
private theorem energy_transfer_to_isothermalChart
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {r₁ r₂ ρ₂ : ℝ} {φ₁ φ₂ : ℂ → C} (hρ₂_pos : 0 < ρ₂) (hρ₂_lt : ρ₂ < r₂)
    (hφ₁_sm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ₁ (ball (0 : ℂ) r₁))
    (hφ₁_emb : IsOpenEmbedding (fun z : ball (0 : ℂ) r₁ ↦ φ₁ z.1))
    (hφ₁_hol : ∀ z ∈ ball (0 : ℂ) r₁, IsPseudoholomorphicAt complexAlmostComplexStructure j φ₁ z)
    (hφ₁_or : ∀ z : ball (0 : ℂ) r₁,
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) r₁, isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) r₁ ↦ φ₁ w.1) z)
    (hφ₂_sm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ₂ (ball (0 : ℂ) r₂))
    (hφ₂_emb : IsOpenEmbedding (fun z : ball (0 : ℂ) r₂ ↦ φ₂ z.1))
    (hφ₂_hol : ∀ z ∈ ball (0 : ℂ) r₂, IsPseudoholomorphicAt complexAlmostComplexStructure j φ₂ z)
    (hφ₂_or : ∀ z : ball (0 : ℂ) r₂,
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) r₂, isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) r₂ ↦ φ₂ w.1) z)
    {w₁ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) r₁) (hmatch : φ₁ w₁ = φ₂ 0) :
    ∃ δ > 0, closedBall w₁ δ ⊆ ball (0 : ℂ) r₁ ∧
      ∀ (v : C → M), ContMDiff I I' ∞ v → IsPseudoholomorphic j J v →
        ∫ z in ball w₁ δ, complexAreaDensity σ (v ∘ φ₁) z ≤
          ∫ y in ball (0 : ℂ) ρ₂, complexAreaDensity σ (v ∘ φ₂) y := by
  have hopen2 : IsOpen (φ₂ '' ball (0 : ℂ) ρ₂) :=
    isOpen_image_of_isothermalChart hφ₂_emb isOpen_ball (ball_subset_ball hρ₂_lt.le)
  have hopen1 : IsOpen (φ₁ '' ball (0 : ℂ) r₁) :=
    isOpen_image_of_isothermalChart hφ₁_emb isOpen_ball Subset.rfl
  have hmem2 : φ₁ w₁ ∈ φ₂ '' ball (0 : ℂ) ρ₂ := by
    rw [hmatch]; exact mem_image_of_mem φ₂ (mem_ball_self hρ₂_pos)
  have hpre_open : IsOpen (ball (0 : ℂ) r₁ ∩ φ₁ ⁻¹' (φ₂ '' ball (0 : ℂ) ρ₂)) :=
    hφ₁_sm.continuousOn.isOpen_inter_preimage isOpen_ball hopen2
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp hpre_open w₁ ⟨hw₁, hmem2⟩
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hcb_sub : closedBall w₁ δ ⊆ ball (0 : ℂ) r₁ ∩ φ₁ ⁻¹' (φ₂ '' ball (0 : ℂ) ρ₂) :=
    (closedBall_subset_ball (half_lt_self hδ₀)).trans hδ₀_sub
  have hK_cpt : IsCompact (φ₁ '' closedBall w₁ δ) :=
    (isCompact_closedBall w₁ δ).image_of_continuousOn
      (hφ₁_sm.continuousOn.mono (hcb_sub.trans inter_subset_left))
  have hKW : φ₁ '' closedBall w₁ δ ⊆ (φ₁ '' ball (0 : ℂ) r₁) ∩ (φ₂ '' ball (0 : ℂ) ρ₂) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem φ₁ (hcb_sub hz).1, (hcb_sub hz).2⟩
  obtain ⟨η, hη_sm, hη1, hη_cpt, hη_tsupp, hη01⟩ :=
    hK_cpt.exists_contMDiff_one_nhds_tsupport_subset I (hopen1.inter hopen2) hKW
  refine ⟨δ, hδ_pos, hcb_sub.trans inter_subset_left, ?_⟩
  intro v hv hv_hol
  have htsupp1 : tsupport η ⊆ φ₁ '' ball (0 : ℂ) r₁ := hη_tsupp.trans inter_subset_left
  have htsupp2_ρ : tsupport η ⊆ φ₂ '' ball (0 : ℂ) ρ₂ := hη_tsupp.trans inter_subset_right
  have hid1 := integralTopForm_funSMul_eq_setIntegral_complexAreaDensity o σ hv
    hφ₁_sm hφ₁_emb hφ₁_or hη_sm hη_cpt htsupp1
  have hdens1_nn : ∀ z ∈ ball (0 : ℂ) r₁, 0 ≤ complexAreaDensity σ (v ∘ φ₁) z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
      ((hv_hol.isPseudoholomorphicAt (φ₁ z)).comp (hφ₁_hol z hz))
  have hint1 : IntegrableOn (fun z ↦ η (φ₁ z) * complexAreaDensity σ (v ∘ φ₁) z)
      (ball (0 : ℂ) r₁) := by
    let K₁ : Set ℂ := ((↑) : ball (0 : ℂ) r₁ → ℂ) ''
      ((fun z : ball (0 : ℂ) r₁ ↦ φ₁ z.1) ⁻¹' tsupport η)
    have hK₁_cpt : IsCompact K₁ :=
      (hφ₁_emb.isInducing.isCompact_preimage' hη_cpt (by
        refine htsupp1.trans ?_; rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)).image
          continuous_subtype_val
    have hK₁_sub : K₁ ⊆ ball (0 : ℂ) r₁ := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hcont1 : ContinuousOn (fun z ↦ η (φ₁ z) * complexAreaDensity σ (v ∘ φ₁) z)
        (ball (0 : ℂ) r₁) :=
      (hη_sm.continuous.comp_continuousOn hφ₁_sm.continuousOn).mul
        (continuousOn_complexAreaDensity isOpen_ball (hv.comp_contMDiffOn hφ₁_sm))
    rw [← integrable_indicator_iff isOpen_ball.measurableSet]
    have hind : (ball (0 : ℂ) r₁).indicator (fun z ↦ η (φ₁ z) * complexAreaDensity σ (v ∘ φ₁) z) =
        K₁.indicator (fun z ↦ η (φ₁ z) * complexAreaDensity σ (v ∘ φ₁) z) := by
      ext z
      by_cases hzk : z ∈ K₁
      · rw [indicator_of_mem (hK₁_sub hzk), indicator_of_mem hzk]
      · rw [indicator_of_notMem hzk]
        by_cases hzb : z ∈ ball (0 : ℂ) r₁
        · rw [indicator_of_mem hzb]
          have h0 : η (φ₁ z) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hzk ⟨⟨z, hzb⟩, hm, rfl⟩
          simp [h0]
        · rw [indicator_of_notMem hzb]
    rw [hind, integrable_indicator_iff hK₁_cpt.isClosed.measurableSet]
    exact (hcont1.mono hK₁_sub).integrableOn_compact hK₁_cpt
  have hupper := (setIntegral_bump_bounds htame (ρ₁ := 0) (ρ₂ := ρ₂) hρ₂_pos.le hρ₂_lt
    hφ₂_sm hφ₂_emb hφ₂_hol hφ₂_or hη_sm hη_cpt hη01 htsupp2_ρ
    (fun y hy ↦ by
      have hy0 : y = 0 := by simpa [closedBall_zero] using hy
      subst hy0; rw [← hmatch]
      exact hη1.self_of_nhdsSet _ (mem_image_of_mem φ₁ (mem_closedBall_self hδ_pos.le)))
    hv hv_hol).2
  calc ∫ z in ball w₁ δ, complexAreaDensity σ (v ∘ φ₁) z
      = ∫ z in ball w₁ δ, η (φ₁ z) * complexAreaDensity σ (v ∘ φ₁) z := by
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
        rw [hη1.self_of_nhdsSet _ (mem_image_of_mem φ₁ (ball_subset_closedBall hz)), one_mul]
    _ ≤ ∫ z in ball (0 : ℂ) r₁, η (φ₁ z) * complexAreaDensity σ (v ∘ φ₁) z := by
        refine setIntegral_mono_set hint1 ?_
          (ball_subset_closedBall.trans (hcb_sub.trans inter_subset_left)).eventuallySubset
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        exact mul_nonneg (hη01 (φ₁ z)).1 (hdens1_nn z hz)
    _ = integralTopForm o (fun x ↦ η x • (SmoothForm.mpullback v hv σ).1 x) := hid1.symm
    _ ≤ ∫ y in ball (0 : ℂ) ρ₂, complexAreaDensity σ (v ∘ φ₂) y := hupper

end SurfaceChartHelpers

/-! ### Iterative bubbling extraction, gluing, and global energy inequality -/

section GlobalCompactness

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [BoundarylessManifold I C]
  [CompactSpace C] [T2Space C]
variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [BoundarylessManifold I' M]
  [T2Space M]

omit [BoundarylessManifold I C] [BoundarylessManifold I' M] [FiniteDimensional ℝ E'] [T2Space M] in
/-- A single isothermal sub-disc of radius `3 * r / 4` has planar area bounded by the global
symplectic area `∫_C u^* σ`. -/
private theorem setIntegral_three_quarters_le_integralTopForm
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {u : C → M} (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u)
    {r : ℝ} (hr : 0 < r) {φ : ℂ → C}
    (hφ_sm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r))
    (hφ_emb : IsOpenEmbedding (fun z : ball (0 : ℂ) r ↦ φ z.1))
    (hφ_hol : ∀ z ∈ ball (0 : ℂ) r, IsPseudoholomorphicAt complexAlmostComplexStructure j φ z)
    (hφ_or : ∀ z : ball (0 : ℂ) r,
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) r, isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) r ↦ φ w.1) z) :
    ∫ z in ball (0 : ℂ) (3 * r / 4), complexAreaDensity σ (u ∘ φ) z ≤
      integralTopForm o (SmoothForm.mpullback u hu σ).1 := by
  have hle := integralTopForm_funSMul_add_sum_setIntegral_le ho htame hu hhol
    (χ := fun _ : C ↦ (0 : ℝ)) contMDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    ({()} : Finset Unit) (fun _ ↦ r) (fun _ ↦ 3 * r / 4) (fun _ ↦ φ)
    (fun _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
    (fun _ _ ↦ hφ_sm) (fun _ _ ↦ hφ_emb) (fun _ _ ↦ hφ_hol) (fun _ _ ↦ hφ_or)
    (fun a b hab ↦ False.elim (hab (Subtype.ext (Subsingleton.elim a.1 b.1))))
    (fun _ _ ↦ by simp)
  have h0 : integralTopForm o (fun c : C ↦ (0 : ℝ) • (SmoothForm.mpullback u hu σ).1 c) = 0 := by
    convert integralTopForm_zero o; simp
  rwa [h0, zero_add, Finset.sum_singleton] at hle

omit [BoundarylessManifold I C] [FiniteDimensional ℝ E'] in
/-- Iteratively extract a common subsequence, local bubbling finsets, and smooth local limits on a
finite family of isothermal charts. -/
private theorem exists_subseq_bubbling_on_finset [Nonempty C]
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
    (A : DarbouxAtlas σ J) (htame : σ.Tames J)
    {δ_M C_M : ℝ} (hδ_M : 0 < δ_M) (hC_M : 0 < C_M)
    (hmean : ∀ {v : ℂ → M} {z₀ : ℂ} {R : ℝ}, 0 < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (ball z₀ R) →
      (∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J v z) →
      IntegrableOn (complexAreaDensity σ v) (ball z₀ R) →
      (∫ z in ball z₀ R, complexAreaDensity σ v z) < δ_M →
      R ^ 2 * complexAreaDensity σ v z₀ ≤ C_M * ∫ z in ball z₀ R, complexAreaDensity σ v z)
    {E_bound : ℝ} {u : ℕ → C → M} (hu : ∀ k, ContMDiff I I' ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, integralTopForm o (SmoothForm.mpullback (u k) (hu k) σ).1 ≤ E_bound)
    (s : Finset C) (r : C → ℝ) (φ : C → ℂ → C)
    (hr : ∀ c ∈ s, 0 < r c)
    (hφ_sm : ∀ c ∈ s, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (φ c) (ball (0 : ℂ) (r c)))
    (hφ_emb : ∀ c ∈ s, IsOpenEmbedding (fun z : ball (0 : ℂ) (r c) ↦ φ c z.1))
    (hφ_hol : ∀ c ∈ s, ∀ z ∈ ball (0 : ℂ) (r c),
      IsPseudoholomorphicAt complexAlmostComplexStructure j (φ c) z)
    (hφ_or : ∀ c ∈ s, ∀ z : ball (0 : ℂ) (r c),
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) (r c), isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) (r c) ↦ φ c w.1) z) :
    ∃ (ψ : ℕ → ℕ) (Z_loc : C → Finset ℂ) (v_loc : C → ℂ → M),
      StrictMono ψ ∧
      ∀ c ∈ s,
        (Z_loc c : Set ℂ) ⊆ ball (0 : ℂ) (3 * r c / 4) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (v_loc c) (ball (0 : ℂ) (3 * r c / 4)) ∧
        (∀ w ∈ ball (0 : ℂ) (3 * r c / 4),
          IsPseudoholomorphicAt complexAlmostComplexStructure J (v_loc c) w) ∧
        (∀ w ∈ Z_loc c, ∀ ε > 0, ∀ᶠ k in atTop,
          δ_M ≤ ∫ z in ball w ε ∩ ball (0 : ℂ) (3 * r c / 4),
            complexAreaDensity σ (u (ψ k) ∘ φ c) z) ∧
        (∀ K, IsCompact K → K ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) →
          (∀ V, IsOpen V → MapsTo (v_loc c) K V →
            ∀ᶠ k in atTop, MapsTo (u (ψ k) ∘ φ c) K V) ∧
          Tendsto (fun k ↦ ∫ z in K,
            |complexAreaDensity σ (u (ψ k) ∘ φ c) z - complexAreaDensity σ (v_loc c) z|)
            atTop (𝓝 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id, fun _ ↦ ∅, fun _ _ ↦ u 0 (Classical.arbitrary C), strictMono_id,
      fun _ hc ↦ False.elim (Finset.notMem_empty _ hc)⟩
  | @insert c₀ s' hc₀ ih =>
    have hsub : ∀ c ∈ s', c ∈ insert c₀ s' := fun _ hc ↦ Finset.mem_insert_of_mem hc
    obtain ⟨ψ₁, Z₁, v₁, hψ₁_mono, hih⟩ := ih (fun c hc ↦ hr c (hsub c hc))
      (fun c hc ↦ hφ_sm c (hsub c hc)) (fun c hc ↦ hφ_emb c (hsub c hc))
      (fun c hc ↦ hφ_hol c (hsub c hc)) (fun c hc ↦ hφ_or c (hsub c hc))
    have hc₀_in : c₀ ∈ insert c₀ s' := Finset.mem_insert_self c₀ s'
    have hr₀ : 0 < r c₀ := hr c₀ hc₀_in
    let ρ₀ : ℝ := 3 * r c₀ / 4
    have hρ₀_lt : ρ₀ < r c₀ := by dsimp [ρ₀]; linarith
    have hu_sm₀ : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u (ψ₁ k) ∘ φ c₀) (ball (0 : ℂ) ρ₀) := fun k ↦
      ((hu (ψ₁ k)).comp_contMDiffOn (hφ_sm c₀ hc₀_in)).mono (ball_subset_ball hρ₀_lt.le)
    have hu_hol₀ : ∀ k, ∀ z ∈ ball (0 : ℂ) ρ₀,
        IsPseudoholomorphicAt complexAlmostComplexStructure J (u (ψ₁ k) ∘ φ c₀) z := fun k z hz ↦
      ((hhol (ψ₁ k)).isPseudoholomorphicAt (φ c₀ z)).comp
        (hφ_hol c₀ hc₀_in z (ball_subset_ball hρ₀_lt.le hz))
    have hu_int₀ : ∀ k, IntegrableOn (complexAreaDensity σ (u (ψ₁ k) ∘ φ c₀)) (ball (0 : ℂ) ρ₀) :=
      fun k ↦ (((continuousOn_complexAreaDensity isOpen_ball
        ((hu (ψ₁ k)).comp_contMDiffOn (hφ_sm c₀ hc₀_in))).mono
          (closedBall_subset_ball hρ₀_lt)).integrableOn_compact
            (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hE₀ : ∀ k, ∫ z in ball (0 : ℂ) ρ₀, complexAreaDensity σ (u (ψ₁ k) ∘ φ c₀) z ≤ E_bound :=
      fun k ↦ (setIntegral_three_quarters_le_integralTopForm ho htame (hu (ψ₁ k)) (hhol (ψ₁ k))
        hr₀ (hφ_sm c₀ hc₀_in) (hφ_emb c₀ hc₀_in) (hφ_hol c₀ hc₀_in) (hφ_or c₀ hc₀_in)).trans
          (hE (ψ₁ k))
    obtain ⟨ψ₂, Z₀, v₀, hv₀_sm, hψ₂_mono, hZ₀_sub, hZ₀_conc, hv₀_hol, -, -, hco₀, hL1₀⟩ :=
      A.exists_subseq_bubbling_finset_of_mean_value htame hδ_M hC_M hmean isOpen_ball
        hu_sm₀ hu_hol₀ hu_int₀ hE₀
    refine ⟨ψ₁ ∘ ψ₂, fun c ↦ if c = c₀ then Z₀ else Z₁ c, fun c ↦ if c = c₀ then v₀ else v₁ c,
      hψ₁_mono.comp hψ₂_mono, ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcs'
    · simp only [↓reduceIte]
      refine ⟨hZ₀_sub, hv₀_sm, hv₀_hol, hZ₀_conc, fun K hK hKsub ↦ ⟨?_, hL1₀ K hK hKsub⟩⟩
      intro V hV hmaps
      let K_sub : Set ↑(ball (0 : ℂ) ρ₀ \ (Z₀ : Set ℂ)) := Subtype.val ⁻¹' K
      have hK_sub_cpt : IsCompact K_sub :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' hK
          (by simpa only [Subtype.range_coe] using hKsub)
      have hev := (ContinuousMap.tendsto_nhds_compactOpen.mp hco₀) K_sub hK_sub_cpt V hV
        (fun p hp ↦ hmaps hp)
      exact hev.mono fun k hk z hz ↦ hk (show (⟨z, hKsub hz⟩ : _) ∈ K_sub from hz)
    · have hne : c ≠ c₀ := fun h ↦ hc₀ (h ▸ hcs')
      simp only [hne, ↓reduceIte]
      obtain ⟨hZ1, hv1_sm, hv1_hol, hZ1_conc, hconv1⟩ := hih c hcs'
      exact ⟨hZ1, hv1_sm, hv1_hol,
        fun w hw ε hε ↦ hψ₂_mono.tendsto_atTop.eventually (hZ1_conc w hw ε hε),
        fun K hK hKsub ↦ ⟨fun V hV hmaps ↦
          hψ₂_mono.tendsto_atTop.eventually ((hconv1 K hK hKsub).1 V hV hmaps),
          (hconv1 K hK hKsub).2.comp hψ₂_mono.tendsto_atTop⟩⟩

omit [BoundarylessManifold I C] [FiniteDimensional ℝ E'] in
/-- Glue local limits across overlapping charts of a finite isothermal cover, verify compact-open
convergence away from the global bubbling finset `Z`, and extract a connected nonconstant bubble
sphere through `u_inf z` at every `z ∈ Z`. -/
private theorem glue_limit_and_extract_bubbles [DecidableEq C]
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}
    (A : DarbouxAtlas σ J) (htame : σ.Tames J)
    {δ_M C_M : ℝ} (hδ_M : 0 < δ_M) (hC_M : 0 < C_M)
    (hmean : ∀ {v : ℂ → M} {z₀ : ℂ} {R : ℝ}, 0 < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (ball z₀ R) →
      (∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J v z) →
      IntegrableOn (complexAreaDensity σ v) (ball z₀ R) →
      (∫ z in ball z₀ R, complexAreaDensity σ v z) < δ_M →
      R ^ 2 * complexAreaDensity σ v z₀ ≤ C_M * ∫ z in ball z₀ R, complexAreaDensity σ v z)
    {E_bound : ℝ} {u : ℕ → C → M} (hu : ∀ k, ContMDiff I I' ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, integralTopForm o (SmoothForm.mpullback (u k) (hu k) σ).1 ≤ E_bound)
    (s : Finset C) (r : C → ℝ) (φ : C → ℂ → C)
    (hr : ∀ c ∈ s, 0 < r c)
    (hφ_sm : ∀ c ∈ s, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (φ c) (ball (0 : ℂ) (r c)))
    (hφ_emb : ∀ c ∈ s, IsOpenEmbedding (fun z : ball (0 : ℂ) (r c) ↦ φ c z.1))
    (hφ_hol : ∀ c ∈ s, ∀ z ∈ ball (0 : ℂ) (r c),
      IsPseudoholomorphicAt complexAlmostComplexStructure j (φ c) z)
    (hφ_or : ∀ c ∈ s, ∀ z : ball (0 : ℂ) (r c),
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) (r c), isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) (r c) ↦ φ c w.1) z)
    (hcov : ∀ x : C, ∃ c ∈ s, x ∈ φ c '' ball (0 : ℂ) (r c / 2))
    {ψ : ℕ → ℕ} {Z_loc : C → Finset ℂ} {v_loc : C → ℂ → M}
    (hloc : ∀ c ∈ s,
      (Z_loc c : Set ℂ) ⊆ ball (0 : ℂ) (3 * r c / 4) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (v_loc c) (ball (0 : ℂ) (3 * r c / 4)) ∧
      (∀ w ∈ ball (0 : ℂ) (3 * r c / 4),
        IsPseudoholomorphicAt complexAlmostComplexStructure J (v_loc c) w) ∧
      (∀ w ∈ Z_loc c, ∀ ε > 0, ∀ᶠ k in atTop,
        δ_M ≤ ∫ z in ball w ε ∩ ball (0 : ℂ) (3 * r c / 4),
          complexAreaDensity σ (u (ψ k) ∘ φ c) z) ∧
      (∀ K, IsCompact K → K ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) →
        (∀ V, IsOpen V → MapsTo (v_loc c) K V →
          ∀ᶠ k in atTop, MapsTo (u (ψ k) ∘ φ c) K V) ∧
        Tendsto (fun k ↦ ∫ z in K,
          |complexAreaDensity σ (u (ψ k) ∘ φ c) z - complexAreaDensity σ (v_loc c) z|)
          atTop (𝓝 0))) :
    let Z : Finset C := s.biUnion fun c ↦ (Z_loc c).image (φ c)
    ∃ (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
      (∀ c ∈ s, ∀ w ∈ ball (0 : ℂ) (3 * r c / 4), u_inf (φ c w) = v_loc c w) ∧
      IsPseudoholomorphic j J u_inf ∧
      (∀ z ∈ Z, ∃ (v_z : S² → M), ContMDiff (𝓡 2) I' ∞ v_z ∧
        IsPseudoholomorphic
          isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v_z ∧
        (¬ ∀ x y, v_z x = v_z y) ∧ u_inf z ∈ Set.range v_z) ∧
      Tendsto
        (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u (ψ k) p.1,
          (hu (ψ k)).continuous.comp continuous_subtype_val⟩ :
            C(↑(Set.univ \ (Z : Set C)), M)))
        atTop
        (𝓝 ⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u_inf p.1,
          hu_inf.continuous.comp continuous_subtype_val⟩) := by
  intro Z
  have hpt : ∀ c ∈ s, ∀ w ∈ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ),
      Tendsto (fun k ↦ u (ψ k) (φ c w)) atTop (𝓝 (v_loc c w)) := by
    intro c hc w hw
    rw [_root_.tendsto_nhds]
    intro V hV hvV
    have hev := ((hloc c hc).2.2.2.2 {w} isCompact_singleton (singleton_subset_iff.mpr hw)).1
      V hV (mapsTo_singleton.mpr hvV)
    exact hev.mono fun k hk ↦ hk rfl
  have hoverlap : ∀ c₁ ∈ s, ∀ c₂ ∈ s, ∀ w₁ ∈ ball (0 : ℂ) (3 * r c₁ / 4),
      ∀ w₂ ∈ ball (0 : ℂ) (3 * r c₂ / 4), φ c₁ w₁ = φ c₂ w₂ → v_loc c₁ w₁ = v_loc c₂ w₂ := by
    intro c₁ hc₁ c₂ hc₂ w₁ hw₁ w₂ hw₂ hEq
    have hopen2 : IsOpen (φ c₂ '' ball (0 : ℂ) (3 * r c₂ / 4)) :=
      isOpen_image_of_isothermalChart (hφ_emb c₂ hc₂) isOpen_ball
        (ball_subset_ball (by linarith [hr c₂ hc₂]))
    have hW_open : IsOpen (ball (0 : ℂ) (3 * r c₁ / 4) ∩
        φ c₁ ⁻¹' (φ c₂ '' ball (0 : ℂ) (3 * r c₂ / 4))) :=
      ((hφ_sm c₁ hc₁).continuousOn.mono
        (ball_subset_ball (by linarith [hr c₁ hc₁]))).isOpen_inter_preimage isOpen_ball hopen2
    obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.isOpen_iff.mp hW_open w₁
      ⟨hw₁, by rw [mem_preimage, hEq]; exact mem_image_of_mem _ hw₂⟩
    let F : Set ℂ := {w ∈ ball (0 : ℂ) (3 * r c₁ / 4) | φ c₁ w ∈ (Z : Set C)}
    have hF_fin : (F \ {w₁}).Finite := by
      refine Set.Finite.of_finite_image (f := φ c₁) (Z.finite_toSet.subset ?_) ?_
      · rintro _ ⟨w, hw, rfl⟩; exact hw.1.2
      · intro a ha b hb hfab
        have ha' : a ∈ ball (0 : ℂ) (r c₁) :=
          ball_subset_ball (by linarith [hr c₁ hc₁]) ha.1.1
        have hb' : b ∈ ball (0 : ℂ) (r c₁) :=
          ball_subset_ball (by linarith [hr c₁ hc₁]) hb.1.1
        exact congrArg Subtype.val
          ((hφ_emb c₁ hc₁).injective (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hfab)
    have hF_open : IsOpen (ball w₁ ε₁ \ (F \ {w₁})) := isOpen_ball.sdiff hF_fin.isClosed
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hF_open w₁ ⟨mem_ball_self hε₁, fun h ↦ h.2 rfl⟩
    let y : ℕ → ℂ := fun n ↦ w₁ + ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hy_in : ∀ n, y n ∈ ball w₁ ε \ {w₁} := fun n ↦ by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hε (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      · intro h0
        have : ((ε / ((n : ℝ) + 2) : ℝ) : ℂ) = 0 := by
          simpa [y] using congrArg (fun z ↦ z - w₁) h0
        have hpos : (0 : ℝ) < ε / ((n : ℝ) + 2) := by positivity
        exact hpos.ne' (Complex.ofReal_eq_zero.mp this)
    have hy_lim : Tendsto y atTop (𝓝 w₁) := by
      have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hr0 : Tendsto (fun n : ℕ ↦ ε / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop htop
      have hc0 : Tendsto (fun n : ℕ ↦ ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr0
      simpa [y] using tendsto_const_nhds.add hc0
    have hy_W : ∀ n, y n ∈ ball (0 : ℂ) (3 * r c₁ / 4) ∧
        φ c₁ (y n) ∈ φ c₂ '' ball (0 : ℂ) (3 * r c₂ / 4) := fun n ↦
      hε₁_sub (hε_sub (hy_in n).1).1
    choose z hz_ball hz_eq using fun n ↦ (hy_W n).2
    have hyn_notZ : ∀ n, φ c₁ (y n) ∉ (Z : Set C) := fun n hm ↦
      (hε_sub (hy_in n).1).2 ⟨⟨(hy_W n).1, hm⟩, (hy_in n).2⟩
    have hv_eq_n : ∀ n, v_loc c₁ (y n) = v_loc c₂ (z n) := fun n ↦ by
      have hy_notloc : y n ∉ (Z_loc c₁ : Set ℂ) := fun hm ↦ hyn_notZ n
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c₁, hc₁, Finset.mem_image_of_mem _ hm⟩))
      have hz_notloc : z n ∉ (Z_loc c₂ : Set ℂ) := fun hm ↦ hyn_notZ n (by
        rw [← hz_eq n]
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c₂, hc₂, Finset.mem_image_of_mem _ hm⟩))
      have hlim1 := hpt c₁ hc₁ (y n) ⟨(hy_W n).1, hy_notloc⟩
      have hlim2 := hpt c₂ hc₂ (z n) ⟨hz_ball n, hz_notloc⟩
      rw [hz_eq n] at hlim2
      exact tendsto_nhds_unique hlim1 hlim2
    have hφ1_lim : Tendsto (fun n ↦ φ c₁ (y n)) atTop (𝓝 (φ c₁ w₁)) :=
      ((hφ_sm c₁ hc₁).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith [hr c₁ hc₁]) hw₁))).tendsto.comp
          hy_lim
    have hz_lim : Tendsto z atTop (𝓝 w₂) := by
      have hsub_z : ∀ n, z n ∈ ball (0 : ℂ) (r c₂) := fun n ↦
        ball_subset_ball (by linarith [hr c₂ hc₂]) (hz_ball n)
      have hw₂' : w₂ ∈ ball (0 : ℂ) (r c₂) := ball_subset_ball (by linarith [hr c₂ hc₂]) hw₂
      have hind : Tendsto (fun n ↦ (⟨z n, hsub_z n⟩ : ball (0 : ℂ) (r c₂))) atTop
          (𝓝 ⟨w₂, hw₂'⟩) := by
        rw [(hφ_emb c₂ hc₂).isInducing.tendsto_nhds_iff]
        simpa [Function.comp_def, hz_eq, hEq] using hφ1_lim
      exact continuous_subtype_val.continuousAt.tendsto.comp hind
    have hlim_v1 : Tendsto (fun n ↦ v_loc c₁ (y n)) atTop (𝓝 (v_loc c₁ w₁)) :=
      ((hloc c₁ hc₁).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hw₁)).tendsto.comp hy_lim
    have hlim_v2 : Tendsto (fun n ↦ v_loc c₂ (z n)) atTop (𝓝 (v_loc c₂ w₂)) :=
      ((hloc c₂ hc₂).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hw₂)).tendsto.comp hz_lim
    simp_rw [hv_eq_n] at hlim_v1
    exact tendsto_nhds_unique hlim_v1 hlim_v2
  choose ch hch_mem hch_img using hcov
  choose wch hwch_ball hwch_eq using hch_img
  let u_inf : C → M := fun x ↦ v_loc (ch x) (wch x)
  have hu_inf_agree : ∀ c ∈ s, ∀ w ∈ ball (0 : ℂ) (3 * r c / 4), u_inf (φ c w) = v_loc c w := by
    intro c hc w hw
    exact hoverlap (ch (φ c w)) (hch_mem (φ c w)) c hc
      (wch (φ c w))
      (ball_subset_ball (by linarith [hr (ch (φ c w)) (hch_mem (φ c w))]) (hwch_ball (φ c w)))
      w hw (hwch_eq (φ c w))
  have hu_sm_hol : ∀ x : C, ContMDiffAt I I' ∞ u_inf x ∧ IsPseudoholomorphicAt j J u_inf x := by
    intro x
    let c := ch x
    have hc : c ∈ s := hch_mem x
    have hres := contMDiffAt_and_isPseudoholomorphicAt_of_isothermalChart
      (by linarith [hr c hc] : 3 * r c / 4 ≤ r c)
      (hφ_sm c hc) (hφ_hol c hc) (hφ_or c hc)
      (hloc c hc).2.1 (hloc c hc).2.2.1 (hu_inf_agree c hc)
      (ball_subset_ball (by linarith [hr c hc]) (hwch_ball x))
    rwa [hwch_eq x] at hres
  have hu_inf_sm : ContMDiff I I' ∞ u_inf := fun x ↦ (hu_sm_hol x).1
  have hu_inf_hol : IsPseudoholomorphic j J u_inf :=
    isPseudoholomorphic_iff.mpr fun x ↦ (hu_sm_hol x).2
  -- Extract a connected nonconstant bubble sphere at every `z ∈ Z`.
  have hbub : ∀ z ∈ Z, ∃ (v_z : S² → M), ContMDiff (𝓡 2) I' ∞ v_z ∧
      IsPseudoholomorphic
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v_z ∧
      (¬ ∀ x y, v_z x = v_z y) ∧ u_inf z ∈ Set.range v_z := by
    intro z hz
    obtain ⟨c, hc, hw_im⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨w₀, hw₀_loc, rfl⟩ := Finset.mem_image.mp hw_im
    have hr_c := hr c hc
    have hw₀_ball : w₀ ∈ ball (0 : ℂ) (3 * r c / 4) := (hloc c hc).1 hw₀_loc
    have hw₀_lt : ‖w₀‖ < 3 * r c / 4 := by simpa [mem_ball, dist_zero_right] using hw₀_ball
    have hopen_p : IsOpen (ball (0 : ℂ) (3 * r c / 4) \ ((Z_loc c : Set ℂ) \ {w₀})) :=
      isOpen_ball.sdiff ((Z_loc c).finite_toSet.sdiff.isClosed)
    obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hopen_p w₀ ⟨hw₀_ball, fun h ↦ h.2 rfl⟩
    let R_z : ℝ := min R₀ ((3 * r c / 4 - ‖w₀‖) / 2)
    have hR_z : 0 < R_z := lt_min hR₀ (by linarith)
    have hR_sub : ball w₀ R_z ⊆ ball (0 : ℂ) (3 * r c / 4) \ ((Z_loc c : Set ℂ) \ {w₀}) :=
      (ball_subset_ball (min_le_left _ _)).trans hR₀_sub
    let u_z : ℕ → ℂ → M := fun k y ↦ u (ψ k) (φ c (w₀ + y))
    let u_z_inf : ℂ → M := fun y ↦ v_loc c (w₀ + y)
    have hshift_ball : ∀ y ∈ ball (0 : ℂ) R_z, w₀ + y ∈ ball (0 : ℂ) (3 * r c / 4) := fun y hy ↦
      (hR_sub (show w₀ + y ∈ ball w₀ R_z by simpa [mem_ball, dist_eq_norm] using hy)).1
    have hshift_punct : ∀ y ∈ ball (0 : ℂ) R_z \ {0},
        w₀ + y ∈ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) := fun y hy ↦ by
      have hm := hR_sub (show w₀ + y ∈ ball w₀ R_z by simpa [mem_ball, dist_eq_norm] using hy.1)
      refine ⟨hm.1, fun hloc_in ↦ hm.2 ⟨hloc_in, fun heq ↦ hy.2 ?_⟩⟩
      simpa using congrArg (fun t ↦ t - w₀) (mem_singleton_iff.mp heq)
    have huz_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u_z k) (ball (0 : ℂ) R_z) := fun k ↦
      ((hu (ψ k)).comp_contMDiffOn (hφ_sm c hc)).comp
        (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)).contMDiffOn
        fun y hy ↦ ball_subset_ball (by linarith) (hshift_ball y hy)
    have huz_hol : ∀ k, ∀ y ∈ ball (0 : ℂ) R_z,
        IsPseudoholomorphicAt complexAlmostComplexStructure J (u_z k) y := fun k y hy ↦ by
      have hcomp := ((hhol (ψ k)).isPseudoholomorphicAt (φ c (w₀ + y))).comp
        (hφ_hol c hc (w₀ + y) (ball_subset_ball (by linarith) (hshift_ball y hy)))
      have h1 := isPseudoholomorphicAt_comp_affine (lam := (1 : ℝ)) (z₀ := w₀) (w := y)
        (by simpa using hcomp)
      simpa [u_z] using h1
    have huz_int : ∀ k, IntegrableOn (complexAreaDensity σ (u_z k)) (ball (0 : ℂ) R_z) := fun k ↦ by
      have hsm_big : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u_z k) (ball (0 : ℂ) (R_z + r c / 8)) := by
        refine ((hu (ψ k)).comp_contMDiffOn (hφ_sm c hc)).comp
          (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)).contMDiffOn fun y hy ↦ ?_
        rw [mem_ball, dist_zero_right] at hy
        rw [mem_preimage, mem_ball, dist_zero_right]
        have htri := norm_add_le w₀ y
        have hRz_le : R_z ≤ (3 * r c / 4 - ‖w₀‖) / 2 := min_le_right _ _
        linarith
      exact (((continuousOn_complexAreaDensity isOpen_ball hsm_big).mono
        (closedBall_subset_ball (by linarith : R_z < R_z + r c / 8))).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have huz_E : ∀ k, ∫ y in ball (0 : ℂ) R_z, complexAreaDensity σ (u_z k) y ≤ E_bound := by
      intro k
      have harea : ∫ y in ball (0 : ℂ) R_z, complexAreaDensity σ (u_z k) y =
          ∫ w in ball w₀ R_z, complexAreaDensity σ (u (ψ k) ∘ φ c) w := by
        have h1 := setIntegral_ball_complexAreaDensity_comp_affine σ (u := u (ψ k) ∘ φ c)
          (z₀ := w₀) (lam := (1 : ℝ)) (R := R_z) one_pos (fun w hw ↦
            (((hhol (ψ k)).isPseudoholomorphicAt (φ c w)).comp
              (hφ_hol c hc w (ball_subset_ball (by linarith)
                (hR_sub (by simpa only [one_mul] using hw)).1))).mdifferentiableAt)
        simpa [u_z] using h1
      rw [harea]
      have hint34 : IntegrableOn (complexAreaDensity σ (u (ψ k) ∘ φ c))
          (ball (0 : ℂ) (3 * r c / 4)) :=
        (((continuousOn_complexAreaDensity isOpen_ball
          ((hu (ψ k)).comp_contMDiffOn (hφ_sm c hc))).mono
            (closedBall_subset_ball (by linarith : 3 * r c / 4 < r c))).integrableOn_compact
              (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      have hle34 : ∫ w in ball w₀ R_z, complexAreaDensity σ (u (ψ k) ∘ φ c) w ≤
          ∫ w in ball (0 : ℂ) (3 * r c / 4), complexAreaDensity σ (u (ψ k) ∘ φ c) w :=
        setIntegral_mono_set hint34
          (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
            complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
              (((hhol (ψ k)).isPseudoholomorphicAt (φ c w)).comp
                (hφ_hol c hc w (ball_subset_ball (by linarith) hw))))
          (hR_sub.trans sdiff_subset).eventuallySubset
      exact hle34.trans ((setIntegral_three_quarters_le_integralTopForm ho htame (hu (ψ k))
        (hhol (ψ k)) hr_c (hφ_sm c hc) (hφ_emb c hc) (hφ_hol c hc) (hφ_or c hc)).trans
          (hE (ψ k)))
    have huz_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_z_inf (ball (0 : ℂ) R_z) :=
      (hloc c hc).2.1.comp (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)).contMDiffOn
        hshift_ball
    have huz_inf_hol : ∀ y ∈ ball (0 : ℂ) R_z,
        IsPseudoholomorphicAt complexAlmostComplexStructure J u_z_inf y := fun y hy ↦ by
      have h1 := isPseudoholomorphicAt_comp_affine (lam := (1 : ℝ)) (z₀ := w₀) (w := y)
        (by simpa using (hloc c hc).2.2.1 (w₀ + y) (hshift_ball y hy))
      simpa [u_z_inf] using h1
    have huz_co : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R_z \ {0} →
        ∀ V, IsOpen V → MapsTo u_z_inf K V → ∀ᶠ k in atTop, MapsTo (u_z k) K V := by
      intro K hK hKsub V hV hmaps
      let K' := (fun y : ℂ ↦ w₀ + y) '' K
      have hK'_sub : K' ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) := by
        rintro _ ⟨y, hy, rfl⟩; exact hshift_punct y (hKsub hy)
      have hev := ((hloc c hc).2.2.2.2 K' (hK.image (continuous_const.add continuous_id)) hK'_sub).1
        V hV (by rintro _ ⟨y, hy, rfl⟩; exact hmaps hy)
      exact hev.mono fun k hk y hy ↦ hk (mem_image_of_mem _ hy)
    have huz_L1 : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R_z \ {0} →
        Tendsto (fun k ↦ ∫ y in K,
          |complexAreaDensity σ (u_z k) y - complexAreaDensity σ u_z_inf y|) atTop (𝓝 0) := by
      intro K hK hKsub
      let K' := (fun y : ℂ ↦ w₀ + y) '' K
      have hK'_sub : K' ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) := by
        rintro _ ⟨y, hy, rfl⟩; exact hshift_punct y (hKsub hy)
      have heq_int : ∀ k, ∫ y in K,
            |complexAreaDensity σ (u_z k) y - complexAreaDensity σ u_z_inf y| =
          ∫ w in K', |complexAreaDensity σ (u (ψ k) ∘ φ c) w -
            complexAreaDensity σ (v_loc c) w| := fun k ↦ by
        have h1 := setIntegral_sq_mul_comp_affine
          (f := fun w ↦ |complexAreaDensity σ (u (ψ k) ∘ φ c) w - complexAreaDensity σ (v_loc c) w|)
          hK.measurableSet w₀ one_pos
        simp only [one_pow, one_mul, one_smul] at h1
        rw [← h1]
        refine setIntegral_congr_fun hK.measurableSet fun y hy ↦ ?_
        have hmd_k := (((hhol (ψ k)).isPseudoholomorphicAt (φ c (w₀ + y))).comp
          (hφ_hol c hc (w₀ + y) (ball_subset_ball (by linarith)
            (hshift_ball y (hKsub hy).1)))).mdifferentiableAt
        have hmd_i := ((hloc c hc).2.2.1 (w₀ + y) (hshift_ball y (hKsub hy).1)).mdifferentiableAt
        have hdk : complexAreaDensity σ (u_z k) y =
            complexAreaDensity σ (u (ψ k) ∘ φ c) (w₀ + y) := by
          have h := complexAreaDensity_comp_affine σ (u := u (ψ k) ∘ φ c) (z₀ := w₀) (w := y)
            (lam := (1 : ℝ)) (by simpa using hmd_k)
          simp only [one_pow, one_mul, one_smul] at h; exact h
        have hdi : complexAreaDensity σ u_z_inf y = complexAreaDensity σ (v_loc c) (w₀ + y) := by
          have h := complexAreaDensity_comp_affine σ (u := v_loc c) (z₀ := w₀) (w := y)
            (lam := (1 : ℝ)) (by simpa using hmd_i)
          simp only [one_pow, one_mul, one_smul] at h; exact h
        rw [hdk, hdi]
      simp_rw [heq_int]
      exact ((hloc c hc).2.2.2.2 K' (hK.image (continuous_const.add continuous_id)) hK'_sub).2
    have huz_conc : ∀ ε > 0, ∀ᶠ k in atTop,
        δ_M ≤ ∫ y in ball (0 : ℂ) ε ∩ ball (0 : ℂ) R_z, complexAreaDensity σ (u_z k) y := by
      intro ε hε
      let ρ := min ε R_z
      have hinter : ball (0 : ℂ) ε ∩ ball (0 : ℂ) R_z = ball (0 : ℂ) ρ := by
        ext y; simp [mem_ball, ρ, lt_min_iff]
      rw [hinter]
      have hball_ρ : ball w₀ ρ ∩ ball (0 : ℂ) (3 * r c / 4) = ball w₀ ρ :=
        inter_eq_left.mpr fun w hw ↦ (hR_sub (ball_subset_ball (min_le_right ε R_z) hw)).1
      have hev := (hloc c hc).2.2.2.1 w₀ hw₀_loc ρ (lt_min hε hR_z)
      rw [hball_ρ] at hev
      refine hev.mono fun k hk ↦ ?_
      have harea : ∫ y in ball (0 : ℂ) ρ, complexAreaDensity σ (u_z k) y =
          ∫ w in ball w₀ ρ, complexAreaDensity σ (u (ψ k) ∘ φ c) w := by
        have h1 := setIntegral_ball_complexAreaDensity_comp_affine σ (u := u (ψ k) ∘ φ c)
          (z₀ := w₀) (lam := (1 : ℝ)) (R := ρ) one_pos (fun w hw ↦
            (((hhol (ψ k)).isPseudoholomorphicAt (φ c w)).comp
              (hφ_hol c hc w (ball_subset_ball (by linarith)
                (hR_sub (ball_subset_ball (min_le_right ε R_z)
                  (by simpa only [one_mul] using hw))).1))).mdifferentiableAt)
        simp only [one_mul, one_smul] at h1; exact h1
      rwa [harea]
    obtain ⟨v_z, hv_z, hv_hol, hv_nc, hv_mem⟩ :=
      A.exists_connected_bubble_at_zero htame hδ_M hC_M hmean hR_z huz_sm huz_hol huz_int huz_E
        huz_inf_sm huz_inf_hol huz_co huz_L1 huz_conc
    rw [show u_z_inf 0 = u_inf (φ c w₀) by simp [u_z_inf, hu_inf_agree c hc w₀ hw₀_ball]] at hv_mem
    exact ⟨v_z, hv_z, hv_hol, hv_nc, hv_mem⟩
  -- Global compact-open convergence on `univ \ Z`.
  have hco_glob : Tendsto
      (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u (ψ k) p.1,
        (hu (ψ k)).continuous.comp continuous_subtype_val⟩ :
          C(↑(Set.univ \ (Z : Set C)), M)))
      atTop
      (𝓝 ⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u_inf p.1,
        hu_inf_sm.continuous.comp continuous_subtype_val⟩) := by
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK V hV hmaps
    have hex_ball : ∀ p ∈ K, ∃ c ∈ s, ∃ w : ℂ, ∃ δ > 0,
        p.1 ∈ φ c '' ball w δ ∧
        closedBall w δ ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) ∧
        MapsTo (v_loc c) (closedBall w δ) V := by
      intro p hp
      let c := ch p.1
      have hc : c ∈ s := hch_mem p.1
      have hw_34 : wch p.1 ∈ ball (0 : ℂ) (3 * r c / 4) :=
        ball_subset_ball (by linarith [hr c hc]) (hwch_ball p.1)
      have hw_notZ : wch p.1 ∉ (Z_loc c : Set ℂ) := fun hm ↦ p.2.2 (by
        rw [← hwch_eq p.1]
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ hm⟩))
      have hopen_loc : IsOpen ((ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ)) ∩
          v_loc c ⁻¹' V) :=
        ((hloc c hc).2.1.continuousOn.mono sdiff_subset).isOpen_inter_preimage
          (isOpen_ball.sdiff (Z_loc c).finite_toSet.isClosed) hV
      have hv_in : v_loc c (wch p.1) ∈ V := by
        have h1 : u_inf p.1 ∈ V := hmaps hp
        rwa [← hwch_eq p.1, hu_inf_agree c hc (wch p.1) hw_34] at h1
      obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ :=
        Metric.isOpen_iff.mp hopen_loc (wch p.1) ⟨⟨hw_34, hw_notZ⟩, hv_in⟩
      refine ⟨c, hc, wch p.1, δ₀ / 2, half_pos hδ₀, ?_, ?_, ?_⟩
      · exact ⟨wch p.1, mem_ball_self (half_pos hδ₀), hwch_eq p.1⟩
      · exact (closedBall_subset_ball (by linarith : δ₀ / 2 < δ₀)).trans
          (hδ₀_sub.trans inter_subset_left)
      · exact (closedBall_subset_ball (by linarith : δ₀ / 2 < δ₀)).trans
          (hδ₀_sub.trans inter_subset_right)
    choose c_p hc_p w_p δ_p hδ_p hp_mem hcb_p hmaps_p using fun p : K ↦ hex_ball p.1 p.2
    let U_p : K → Set ↑(Set.univ \ (Z : Set C)) :=
      fun p ↦ Subtype.val ⁻¹' (φ (c_p p) '' ball (w_p p) (δ_p p))
    have hU_open : ∀ p : K, IsOpen (U_p p) := fun p ↦
      (isOpen_image_of_isothermalChart (hφ_emb (c_p p) (hc_p p)) isOpen_ball
        (ball_subset_closedBall.trans ((hcb_p p).trans
          (sdiff_subset.trans (ball_subset_ball (by linarith [hr _ (hc_p p)])))))).preimage
        continuous_subtype_val
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover U_p hU_open fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hp_mem ⟨x, hx⟩⟩
    have hev_all : ∀ᶠ k in atTop, ∀ p ∈ t,
        MapsTo (u (ψ k) ∘ φ (c_p p)) (closedBall (w_p p) (δ_p p)) V :=
      (Filter.eventually_all_finset t).mpr fun p _ ↦
        ((hloc (c_p p) (hc_p p)).2.2.2.2 (closedBall (w_p p) (δ_p p))
          (isCompact_closedBall _ _) (hcb_p p)).1 V hV (hmaps_p p)
    refine hev_all.mono fun k hk x hx ↦ ?_
    obtain ⟨p, hp_t, hx_U⟩ := mem_iUnion₂.mp (ht_cov hx)
    obtain ⟨y, hy_ball, hy_eq⟩ := hx_U
    change u (ψ k) x.1 ∈ V
    rw [← hy_eq]
    exact hk p hp_t (ball_subset_closedBall hy_ball)
  exact ⟨u_inf, hu_inf_sm, hu_inf_agree, hu_inf_hol, hbub, hco_glob⟩

omit [BoundarylessManifold I' M] [FiniteDimensional ℝ E'] [T2Space M] in
/-- **Global energy inequality with bubbling.**
Under the finite isothermal cover and bubbling data,
`∫_C u_inf^* σ + |Z| · δ_M ≤ E_bound`. -/
private theorem global_energy_bound_of_bubbling [DecidableEq C]
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {δ_M E_bound : ℝ}
    {u : ℕ → C → M} (hu : ∀ k, ContMDiff I I' ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, integralTopForm o (SmoothForm.mpullback (u k) (hu k) σ).1 ≤ E_bound)
    (s : Finset C) (r : C → ℝ) (φ : C → ℂ → C)
    (hr : ∀ c ∈ s, 0 < r c)
    (hφ_sm : ∀ c ∈ s, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (φ c) (ball (0 : ℂ) (r c)))
    (hφ_emb : ∀ c ∈ s, IsOpenEmbedding (fun z : ball (0 : ℂ) (r c) ↦ φ c z.1))
    (hφ_hol : ∀ c ∈ s, ∀ z ∈ ball (0 : ℂ) (r c),
      IsPseudoholomorphicAt complexAlmostComplexStructure j (φ c) z)
    (hφ_or : ∀ c ∈ s, ∀ z : ball (0 : ℂ) (r c),
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) (r c), isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) (r c) ↦ φ c w.1) z)
    (hcov : ∀ x : C, ∃ c ∈ s, x ∈ φ c '' ball (0 : ℂ) (r c / 2))
    {ψ : ℕ → ℕ} {Z_loc : C → Finset ℂ}
    {u_inf : C → M} (hu_inf : ContMDiff I I' ∞ u_inf)
    (hhol_inf : IsPseudoholomorphic j J u_inf)
    (hZ_sub : ∀ c ∈ s, (Z_loc c : Set ℂ) ⊆ ball (0 : ℂ) (3 * r c / 4))
    (hZ_conc : ∀ c ∈ s, ∀ w ∈ Z_loc c, ∀ ε > 0, ∀ᶠ k in atTop,
      δ_M ≤ ∫ z in ball w ε ∩ ball (0 : ℂ) (3 * r c / 4),
        complexAreaDensity σ (u (ψ k) ∘ φ c) z)
    (hL1 : ∀ c ∈ s, ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) →
      Tendsto (fun k ↦ ∫ z in K,
        |complexAreaDensity σ (u (ψ k) ∘ φ c) z - complexAreaDensity σ (u_inf ∘ φ c) z|)
        atTop (𝓝 0)) :
    let Z : Finset C := s.biUnion fun c ↦ (Z_loc c).image (φ c)
    integralTopForm o (SmoothForm.mpullback u_inf hu_inf σ).1 + (Z.card : ℝ) * δ_M ≤ E_bound := by
  intro Z
  let bE := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hint_sm : ∀ (v : C → M) (hv : ContMDiff I I' ∞ v) (f : C → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      IntegrableTopForm (fun x ↦ f x • (SmoothForm.mpullback v hv σ).1 x) := fun v hv f hf ↦
    ((isSmoothForm_funSMul f hf (SmoothForm.mpullback v hv σ)).of_le (m := 0)
      (by simp)).integrableTopForm (isClosed_tsupport _).isCompact bE
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Step 1: Disjoint bumps `β_z` near `Z` with small `u_inf`-area and `≥ δ_M` for `u_{ψ k}`.
  obtain ⟨U_z, hU_open, hU_disj⟩ := exists_pairwise_disjoint_open_nhds Z
  have hex_z : ∀ z : Z, ∃ β_z : C → ℝ, ContMDiff I 𝓘(ℝ) ∞ β_z ∧ (∀ x, β_z x ∈ Icc 0 1) ∧
      tsupport β_z ⊆ U_z z.1 ∧ (∃ W_z : Set C, IsOpen W_z ∧ z.1 ∈ W_z ∧ ∀ x ∈ W_z, β_z x = 1) ∧
      integralTopForm o (fun x ↦ β_z x • (SmoothForm.mpullback u_inf hu_inf σ).1 x) <
        ε / ((Z.card : ℝ) + 1) ∧
      ∀ᶠ k in atTop, δ_M ≤ integralTopForm o
        (fun x ↦ β_z x • (SmoothForm.mpullback (u (ψ k)) (hu (ψ k)) σ).1 x) := by
    intro z
    obtain ⟨R_z, φ_z, hRz_pos, hφz0, hφz_sm, hφz_emb, hφz_hol, hφz_or⟩ :=
      exists_isothermalChart j o ho z.1
    have hpre_U : IsOpen (ball (0 : ℂ) R_z ∩ φ_z ⁻¹' U_z z.1) :=
      hφz_sm.continuousOn.isOpen_inter_preimage isOpen_ball (hU_open z.1 z.2).1
    obtain ⟨r_U, hr_U, hr_U_sub⟩ := Metric.isOpen_iff.mp hpre_U 0
      ⟨mem_ball_self hRz_pos, by rw [mem_preimage, hφz0]; exact (hU_open z.1 z.2).2⟩
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) (R_z / 2)).exists_bound_of_continuousOn
      ((continuousOn_complexAreaDensity isOpen_ball (hu_inf.comp_contMDiffOn hφz_sm)).mono
        (closedBall_subset_ball (by linarith)))
    let B : ℝ := max B₀ 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hZ1_pos : (0 : ℝ) < (Z.card : ℝ) + 1 := Nat.cast_add_one_pos Z.card
    have hdenom_pos : 0 < 2 * ((Z.card : ℝ) + 1) * Real.pi * B :=
      mul_pos (mul_pos (mul_pos two_pos hZ1_pos) Real.pi_pos) hB_pos
    let r_z : ℝ := min (min (R_z / 2) r_U) (√(ε / (2 * ((Z.card : ℝ) + 1) * Real.pi * B)))
    have hrz_pos : 0 < r_z := lt_min (lt_min (half_pos hRz_pos) hr_U)
      (Real.sqrt_pos.mpr (div_pos hε hdenom_pos))
    have hrz_half : r_z ≤ R_z / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hrz_lt : r_z < R_z := lt_of_le_of_lt hrz_half (by linarith)
    have hrz_U : φ_z '' ball (0 : ℂ) r_z ⊆ U_z z.1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hr_U_sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy)).2
    have hinf_small : ∫ y in ball (0 : ℂ) r_z, complexAreaDensity σ (u_inf ∘ φ_z) y <
        ε / ((Z.card : ℝ) + 1) := by
      have hint_rz : IntegrableOn (complexAreaDensity σ (u_inf ∘ φ_z)) (ball (0 : ℂ) r_z) :=
        (((continuousOn_complexAreaDensity isOpen_ball (hu_inf.comp_contMDiffOn hφz_sm)).mono
          (closedBall_subset_ball hrz_lt)).integrableOn_compact
            (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      have hle : ∫ y in ball (0 : ℂ) r_z, complexAreaDensity σ (u_inf ∘ φ_z) y ≤
          ∫ _ in ball (0 : ℂ) r_z, B :=
        setIntegral_mono_on hint_rz (integrableOn_const measure_ball_lt_top.ne)
          measurableSet_ball fun y hy ↦ (le_abs_self _).trans
            ((hB₀ y (ball_subset_closedBall (ball_subset_ball hrz_half hy))).trans
              (le_max_left _ _))
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrz_pos.le,
        ENNReal.coe_toReal, NNReal.coe_real_pi] at hle
      have hsq : r_z ^ 2 ≤ ε / (2 * ((Z.card : ℝ) + 1) * Real.pi * B) := by
        have h1 := mul_self_le_mul_self hrz_pos.le (min_le_right _ _)
        simpa [sq, Real.mul_self_sqrt (div_pos hε hdenom_pos).le] using h1
      have hmul : r_z ^ 2 * (2 * ((Z.card : ℝ) + 1) * Real.pi * B) ≤ ε :=
        (le_div_iff₀ hdenom_pos).mp hsq
      have hhalf : r_z ^ 2 * Real.pi * B ≤ ε / (2 * ((Z.card : ℝ) + 1)) := by
        rw [le_div_iff₀ (mul_pos two_pos hZ1_pos)]; nlinarith
      have hstrict : ε / (2 * ((Z.card : ℝ) + 1)) < ε / ((Z.card : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (mul_pos two_pos hZ1_pos) hZ1_pos]; nlinarith
      linarith
    have hK_z : IsCompact (φ_z '' closedBall (0 : ℂ) (r_z / 4)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hφz_sm.continuousOn.mono (closedBall_subset_ball (by linarith)))
    have hW_z : IsOpen (φ_z '' ball (0 : ℂ) (r_z / 2)) :=
      isOpen_image_of_isothermalChart hφz_emb isOpen_ball (ball_subset_ball (by linarith))
    obtain ⟨β_z, hβ_sm, hβ1, hβ_cpt, hβ_tsupp, hβ01⟩ :=
      hK_z.exists_contMDiff_one_nhds_tsupport_subset I hW_z
        (image_mono (closedBall_subset_ball (by linarith)))
    have hβ_one : ∀ y ∈ closedBall (0 : ℂ) (r_z / 4), β_z (φ_z y) = 1 := fun y hy ↦
      hβ1.self_of_nhdsSet _ (mem_image_of_mem _ hy)
    have hβ_tsupp_rz : tsupport β_z ⊆ φ_z '' ball (0 : ℂ) r_z :=
      hβ_tsupp.trans (image_mono (ball_subset_ball (by linarith)))
    have hβ_inf_lt : integralTopForm o (fun x ↦ β_z x • (SmoothForm.mpullback u_inf hu_inf σ).1 x) <
        ε / ((Z.card : ℝ) + 1) :=
      (setIntegral_bump_bounds htame (by linarith : r_z / 4 ≤ r_z) hrz_lt
        hφz_sm hφz_emb hφz_hol hφz_or hβ_sm hβ_cpt hβ01 hβ_tsupp_rz hβ_one
        hu_inf hhol_inf).2.trans_lt hinf_small
    have hev_β : ∀ᶠ k in atTop, δ_M ≤ integralTopForm o
        (fun x ↦ β_z x • (SmoothForm.mpullback (u (ψ k)) (hu (ψ k)) σ).1 x) := by
      obtain ⟨c, hc, hw_im⟩ := Finset.mem_biUnion.mp z.2
      obtain ⟨w₀, hw₀_loc, hw₀_eq⟩ := Finset.mem_image.mp hw_im
      have hw₀_r : w₀ ∈ ball (0 : ℂ) (r c) :=
        ball_subset_ball (by linarith [hr c hc]) (hZ_sub c hc hw₀_loc)
      obtain ⟨δ, hδ_pos, hδ_cb, htrans⟩ := energy_transfer_to_isothermalChart htame
        (show 0 < r_z / 4 by linarith) (show r_z / 4 < R_z by linarith)
        (hφ_sm c hc) (hφ_emb c hc) (hφ_hol c hc) (hφ_or c hc)
        hφz_sm hφz_emb hφz_hol hφz_or hw₀_r (hw₀_eq.trans hφz0.symm)
      obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w₀ (hZ_sub c hc hw₀_loc)
      let ρ := min δ δ'
      have hρ_pos : 0 < ρ := lt_min hδ_pos hδ'_pos
      have hinter : ball w₀ ρ ∩ ball (0 : ℂ) (3 * r c / 4) = ball w₀ ρ :=
        inter_eq_left.mpr ((ball_subset_ball (min_le_right δ δ')).trans hδ'_sub)
      have hev_c := hZ_conc c hc w₀ hw₀_loc ρ hρ_pos
      rw [hinter] at hev_c
      refine hev_c.mono fun k hk ↦ ?_
      have hint_δ : IntegrableOn (complexAreaDensity σ (u (ψ k) ∘ φ c)) (ball w₀ δ) :=
        (((continuousOn_complexAreaDensity isOpen_ball
          ((hu (ψ k)).comp_contMDiffOn (hφ_sm c hc))).mono hδ_cb).integrableOn_compact
            (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      have hle_δ : ∫ w in ball w₀ ρ, complexAreaDensity σ (u (ψ k) ∘ φ c) w ≤
          ∫ w in ball w₀ δ, complexAreaDensity σ (u (ψ k) ∘ φ c) w :=
        setIntegral_mono_set hint_δ
          (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
            complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
              (((hhol (ψ k)).isPseudoholomorphicAt (φ c w)).comp
                (hφ_hol c hc w (hδ_cb (ball_subset_closedBall hw)))))
          (ball_subset_ball (min_le_left δ δ')).eventuallySubset
      have hle_β := (setIntegral_bump_bounds htame (by linarith : r_z / 4 ≤ r_z) hrz_lt
        hφz_sm hφz_emb hφz_hol hφz_or hβ_sm hβ_cpt hβ01 hβ_tsupp_rz hβ_one
        (hu (ψ k)) (hhol (ψ k))).1
      exact hk.trans (hle_δ.trans ((htrans (u (ψ k)) (hu (ψ k)) (hhol (ψ k))).trans hle_β))
    refine ⟨β_z, hβ_sm, hβ01, hβ_tsupp_rz.trans hrz_U,
      ⟨φ_z '' ball (0 : ℂ) (r_z / 4),
        isOpen_image_of_isothermalChart hφz_emb isOpen_ball (ball_subset_ball (by linarith)),
        by rw [← hφz0]; exact mem_image_of_mem _ (mem_ball_self (by linarith)),
        by rintro _ ⟨y, hy, rfl⟩; exact hβ_one y (ball_subset_closedBall hy)⟩,
      hβ_inf_lt, hev_β⟩
  choose β hβ_sm hβ01 hβ_tsupp hβ_nbd hβ_inf_lt hβ_conc using hex_z
  -- Step 2: Decompose `∫_C v^* σ = ∫_C χ·v^* σ + ∑ ∫_C β_z·v^* σ` for `χ := 1 - ∑ β_z`.
  let χ : C → ℝ := fun x ↦ 1 - ∑ z ∈ Z.attach, β z x
  have hχ_sm : ContMDiff I 𝓘(ℝ) ∞ χ := contMDiff_const.sub (ContMDiff.sum fun z _ ↦ hβ_sm z)
  have hχ_tsupp_notZ : tsupport χ ⊆ (Z : Set C)ᶜ := by
    intro x hx hxZ
    obtain ⟨W, hW_open, hxW, hW1⟩ := hβ_nbd ⟨x, hxZ⟩
    have hzero_on : ∀ y ∈ W ∩ U_z x, χ y = 0 := by
      intro y hy
      have hsum : ∑ z ∈ Z.attach, β z y = β ⟨x, hxZ⟩ y := by
        refine Finset.sum_eq_single (⟨x, hxZ⟩ : Z) (fun z _ hne ↦ ?_)
          (fun h ↦ absurd (Finset.mem_attach Z ⟨x, hxZ⟩) h)
        exact image_eq_zero_of_notMem_tsupport fun hm ↦
          disjoint_left.mp (hU_disj hne) (hβ_tsupp z hm) hy.2
      simp only [χ, hsum, hW1 y hy.1, sub_self]
    have hnbd_in : W ∩ U_z x ∈ 𝓝 x :=
      (hW_open.inter (hU_open x hxZ).1).mem_nhds ⟨hxW, (hU_open x hxZ).2⟩
    have hnot : x ∉ tsupport χ := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact Filter.eventually_of_mem hnbd_in hzero_on
    exact hnot hx
  have hχ_01 : ∀ x, χ x ∈ Icc 0 1 := fun x ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [χ]
      by_cases hmem : ∃ z ∈ Z.attach, x ∈ U_z z.1
      · obtain ⟨z₀, hz₀, hx₀⟩ := hmem
        have hsum : ∑ z ∈ Z.attach, β z x = β z₀ x := by
          refine Finset.sum_eq_single z₀ (fun z _ hne ↦ ?_) (fun h ↦ absurd hz₀ h)
          exact image_eq_zero_of_notMem_tsupport fun hm ↦
            disjoint_left.mp (hU_disj hne) (hβ_tsupp z hm) hx₀
        rw [hsum]; linarith [(hβ01 z₀ x).2]
      · push Not at hmem
        have hsum : ∑ z ∈ Z.attach, β z x = 0 :=
          Finset.sum_eq_zero fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
            hmem z hz (hβ_tsupp z hm)
        linarith
    · have hnn : 0 ≤ ∑ z ∈ Z.attach, β z x := Finset.sum_nonneg fun z _ ↦ (hβ01 z x).1
      dsimp only [χ]; linarith
  have hsplit : ∀ (v : C → M) (hv : ContMDiff I I' ∞ v),
      integralTopForm o (SmoothForm.mpullback v hv σ).1 =
        integralTopForm o (fun x ↦ χ x • (SmoothForm.mpullback v hv σ).1 x) +
          ∑ z ∈ Z.attach,
            integralTopForm o (fun x ↦ β z x • (SmoothForm.mpullback v hv σ).1 x) := by
    intro v hv
    let α := SmoothForm.mpullback v hv σ
    have hdec : α.1 = (fun x ↦ χ x • α.1 x) + ∑ z ∈ Z.attach, (fun x ↦ β z x • α.1 x) := by
      funext x
      simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_smul, ← add_smul, χ,
        sub_add_cancel, one_smul]
    have hint_sum : IntegrableTopForm (∑ z ∈ Z.attach, (fun x ↦ β z x • α.1 x)) :=
      IntegrableTopForm.sum bE _ Z.attach fun z _ ↦ hint_sm v hv (β z) (hβ_sm z)
    conv_lhs => rw [hdec]
    rw [integralTopForm_add_of_integrable o (hint_sm v hv χ hχ_sm) hint_sum,
      integralTopForm_sum o _ Z.attach fun z _ ↦ hint_sm v hv (β z) (hβ_sm z)]
  -- Step 3: Partition `χ = ∑ c ∈ s, η_c` subordinate to `(φ c '' ball 0 (3 * r c / 4)) \ Z`.
  have hex_b : ∀ c : s, ∃ b_c : C → ℝ, ContMDiff I 𝓘(ℝ) ∞ b_c ∧
      (∀ x, b_c x ∈ Icc 0 1) ∧
      tsupport b_c ⊆ (φ c.1 '' ball (0 : ℂ) (3 * r c.1 / 4)) \ (Z : Set C) ∧
      ∀ x ∈ tsupport χ ∩ φ c.1 '' closedBall (0 : ℂ) (r c.1 / 2), b_c x = 1 := by
    intro c
    have hK_c : IsCompact (tsupport χ ∩ φ c.1 '' closedBall (0 : ℂ) (r c.1 / 2)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn ((hφ_sm c.1 c.2).continuousOn.mono
        (closedBall_subset_ball (by linarith [hr c.1 c.2])))).inter_left (isClosed_tsupport χ)
    have hW_c : IsOpen ((φ c.1 '' ball (0 : ℂ) (3 * r c.1 / 4)) \ (Z : Set C)) :=
      (isOpen_image_of_isothermalChart (hφ_emb c.1 c.2) isOpen_ball
        (ball_subset_ball (by linarith [hr c.1 c.2]))).sdiff Z.finite_toSet.isClosed
    have hKW_c : tsupport χ ∩ φ c.1 '' closedBall (0 : ℂ) (r c.1 / 2) ⊆
        (φ c.1 '' ball (0 : ℂ) (3 * r c.1 / 4)) \ (Z : Set C) := fun x hx ↦
      ⟨image_mono (closedBall_subset_ball (by linarith [hr c.1 c.2])) hx.2, hχ_tsupp_notZ hx.1⟩
    obtain ⟨b_c, hb_sm, hb1, -, hb_tsupp, hb01⟩ :=
      hK_c.exists_contMDiff_one_nhds_tsupport_subset I hW_c hKW_c
    exact ⟨b_c, hb_sm, hb01, hb_tsupp, fun x hx ↦ hb1.self_of_nhdsSet _ hx⟩
  choose b_c hb_sm hb01 hb_tsupp hb_one using hex_b
  let K₀ : Set C := {x : C | ∑ c ∈ s.attach, b_c c x ≤ 1 / 2}
  have hK₀_cpt : IsCompact K₀ :=
    (isClosed_le (continuous_finsetSum _ fun c _ ↦ (hb_sm c).continuous)
      continuous_const).isCompact
  have hK₀_sub : K₀ ⊆ (tsupport χ)ᶜ := by
    intro x hx hxχ
    obtain ⟨c, hc, hx_im⟩ := hcov x
    have h1 : b_c ⟨c, hc⟩ x = 1 :=
      hb_one ⟨c, hc⟩ x ⟨hxχ, image_mono ball_subset_closedBall hx_im⟩
    have hle : b_c ⟨c, hc⟩ x ≤ ∑ c' ∈ s.attach, b_c c' x :=
      Finset.single_le_sum (fun c' _ ↦ (hb01 c' x).1) (Finset.mem_attach s ⟨c, hc⟩)
    have hx_le : ∑ c' ∈ s.attach, b_c c' x ≤ 1 / 2 := hx
    linarith
  obtain ⟨b₀, hb₀_sm, hb₀1, -, hb₀_tsupp, hb₀01⟩ :=
    hK₀_cpt.exists_contMDiff_one_nhds_tsupport_subset I (isClosed_tsupport χ).isOpen_compl hK₀_sub
  let S : C → ℝ := fun x ↦ b₀ x + ∑ c ∈ s.attach, b_c c x
  have hS_sm : ContMDiff I 𝓘(ℝ) ∞ S := hb₀_sm.add (ContMDiff.sum fun c _ ↦ hb_sm c)
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    by_cases h : ∑ c ∈ s.attach, b_c c x ≤ 1 / 2
    · have hb0 : b₀ x = 1 := hb₀1.self_of_nhdsSet _ h
      have hnn : 0 ≤ ∑ c ∈ s.attach, b_c c x := Finset.sum_nonneg fun c _ ↦ (hb01 c x).1
      dsimp only [S]; linarith
    · push Not at h
      have hnn : 0 ≤ b₀ x := (hb₀01 x).1
      dsimp only [S]; linarith
  let η : s → C → ℝ := fun c x ↦ χ x * b_c c x / S x
  have hη_sm : ∀ c : s, ContMDiff I 𝓘(ℝ) ∞ (η c) := fun c ↦
    (hχ_sm.mul (hb_sm c)).div₀ hS_sm fun x ↦ (hS_pos x).ne'
  have hη_01 : ∀ c : s, ∀ x, η c x ∈ Icc 0 1 := fun c x ↦ by
    have hleS : b_c c x ≤ S x := by
      have h1 : b_c c x ≤ ∑ c' ∈ s.attach, b_c c' x :=
        Finset.single_le_sum (fun c' _ ↦ (hb01 c' x).1) (Finset.mem_attach s c)
      dsimp only [S]; linarith [(hb₀01 x).1]
    refine ⟨div_nonneg (mul_nonneg (hχ_01 x).1 (hb01 c x).1) (hS_pos x).le, ?_⟩
    rw [div_le_one (hS_pos x)]
    nlinarith [(hχ_01 x).1, (hχ_01 x).2, (hb01 c x).1]
  have hη_tsupp : ∀ c : s,
      tsupport (η c) ⊆ (φ c.1 '' ball (0 : ℂ) (3 * r c.1 / 4)) \ (Z : Set C) := fun c ↦ by
    have hsupp : Function.support (η c) ⊆ Function.support (b_c c) := fun x hx h0 ↦
      hx (by simp [η, h0])
    exact (closure_mono hsupp).trans (hb_tsupp c)
  have hη_sum : ∀ x, ∑ c ∈ s.attach, η c x = χ x := fun x ↦ by
    by_cases hxχ : x ∈ tsupport χ
    · have hb0_zero : b₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hb₀_tsupp hm hxχ
      have hS_eq : S x = ∑ c ∈ s.attach, b_c c x := by simp [S, hb0_zero]
      have hS_ne : S x ≠ 0 := (hS_pos x).ne'
      simp only [η, ← Finset.sum_div, ← Finset.mul_sum, ← hS_eq, mul_div_cancel_right₀ _ hS_ne]
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
      simp [η, hχ0]
  -- Step 4: Show `∫_C η_c · u_{ψ k}^* σ → ∫_C η_c · u_inf^* σ`, hence the same for `χ`.
  have hη_lim : ∀ c : s, Tendsto
      (fun k ↦ integralTopForm o
        (fun x ↦ η c x • (SmoothForm.mpullback (u (ψ k)) (hu (ψ k)) σ).1 x))
      atTop
      (𝓝 (integralTopForm o (fun x ↦ η c x • (SmoothForm.mpullback u_inf hu_inf σ).1 x))) := by
    intro c
    have hr_c := hr c.1 c.2
    have hη_cpt : HasCompactSupport (η c) := (isClosed_tsupport _).isCompact
    have hη_r : tsupport (η c) ⊆ φ c.1 '' ball (0 : ℂ) (r c.1) :=
      (hη_tsupp c).trans (sdiff_subset.trans (image_mono (ball_subset_ball (by linarith))))
    let K_c : Set ℂ := ((↑) : ball (0 : ℂ) (r c.1) → ℂ) ''
      ((fun z : ball (0 : ℂ) (r c.1) ↦ φ c.1 z.1) ⁻¹' tsupport (η c))
    have hK_c_cpt : IsCompact K_c :=
      ((hφ_emb c.1 c.2).isInducing.isCompact_preimage' hη_cpt (by
        refine hη_r.trans ?_; rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)).image
          continuous_subtype_val
    have hK_c_sub : K_c ⊆ ball (0 : ℂ) (3 * r c.1 / 4) \ (Z_loc c.1 : Set ℂ) := by
      rintro _ ⟨⟨z, hz⟩, hz_ts, rfl⟩
      have hm := hη_tsupp c hz_ts
      obtain ⟨w, hw, hEq⟩ := hm.1
      have hw_r : w ∈ ball (0 : ℂ) (r c.1) := ball_subset_ball (by linarith) hw
      have hzw : z = w := congrArg Subtype.val
        ((hφ_emb c.1 c.2).injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw_r⟩) hEq.symm)
      refine ⟨hzw ▸ hw, fun hloc_in ↦ hm.2 ?_⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨c.1, c.2, Finset.mem_image_of_mem _ hloc_in⟩)
    have hK_c_r : K_c ⊆ ball (0 : ℂ) (r c.1) :=
      hK_c_sub.trans (sdiff_subset.trans (ball_subset_ball (by linarith)))
    have hrew : ∀ (v : C → M) (hv : ContMDiff I I' ∞ v),
        integralTopForm o (fun x ↦ η c x • (SmoothForm.mpullback v hv σ).1 x) =
          ∫ z in K_c, η c (φ c.1 z) * complexAreaDensity σ (v ∘ φ c.1) z := by
      intro v hv
      rw [integralTopForm_funSMul_eq_setIntegral_complexAreaDensity o σ hv
        (hφ_sm c.1 c.2) (hφ_emb c.1 c.2) (hφ_or c.1 c.2) (hη_sm c) hη_cpt hη_r]
      rw [← integral_indicator isOpen_ball.measurableSet,
        ← integral_indicator hK_c_cpt.isClosed.measurableSet]
      congr 1; ext z
      by_cases hzk : z ∈ K_c
      · rw [indicator_of_mem (hK_c_r hzk), indicator_of_mem hzk]
      · rw [indicator_of_notMem hzk]
        by_cases hzb : z ∈ ball (0 : ℂ) (r c.1)
        · rw [indicator_of_mem hzb]
          have h0 : η c (φ c.1 z) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hzk ⟨⟨z, hzb⟩, hm, rfl⟩
          simp [h0]
        · rw [indicator_of_notMem hzb]
    simp_rw [hrew]
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hL1_c := Metric.tendsto_nhds.mp (hL1 c.1 c.2 K_c hK_c_cpt hK_c_sub) δ hδ
    refine hL1_c.mono fun k hk ↦ ?_
    have hint_k : IntegrableOn (fun z ↦ η c (φ c.1 z) *
        complexAreaDensity σ (u (ψ k) ∘ φ c.1) z) K_c :=
      (((hη_sm c).continuous.comp_continuousOn (hφ_sm c.1 c.2).continuousOn).mul
        (continuousOn_complexAreaDensity isOpen_ball
          ((hu (ψ k)).comp_contMDiffOn (hφ_sm c.1 c.2))) |>.mono hK_c_r).integrableOn_compact
            hK_c_cpt
    have hint_i : IntegrableOn (fun z ↦ η c (φ c.1 z) *
        complexAreaDensity σ (u_inf ∘ φ c.1) z) K_c :=
      (((hη_sm c).continuous.comp_continuousOn (hφ_sm c.1 c.2).continuousOn).mul
        (continuousOn_complexAreaDensity isOpen_ball
          (hu_inf.comp_contMDiffOn (hφ_sm c.1 c.2))) |>.mono hK_c_r).integrableOn_compact
            hK_c_cpt
    have hint_abs : IntegrableOn (fun z ↦ |complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
        complexAreaDensity σ (u_inf ∘ φ c.1) z|) K_c :=
      (((continuousOn_complexAreaDensity isOpen_ball
          ((hu (ψ k)).comp_contMDiffOn (hφ_sm c.1 c.2))).sub
        (continuousOn_complexAreaDensity isOpen_ball
          (hu_inf.comp_contMDiffOn (hφ_sm c.1 c.2)))).abs.mono hK_c_r).integrableOn_compact
            hK_c_cpt
    rw [Real.dist_eq, ← integral_sub hint_k hint_i]
    have hle1 : |∫ z in K_c, (η c (φ c.1 z) * complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
          η c (φ c.1 z) * complexAreaDensity σ (u_inf ∘ φ c.1) z)| ≤
        ∫ z in K_c, |η c (φ c.1 z) * complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
          η c (φ c.1 z) * complexAreaDensity σ (u_inf ∘ φ c.1) z| :=
      abs_integral_le_integral_abs
    have hle2 : ∫ z in K_c, |η c (φ c.1 z) * complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
          η c (φ c.1 z) * complexAreaDensity σ (u_inf ∘ φ c.1) z| ≤
        ∫ z in K_c, |complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
          complexAreaDensity σ (u_inf ∘ φ c.1) z| := by
      refine setIntegral_mono_on (hint_k.sub hint_i).abs hint_abs hK_c_cpt.isClosed.measurableSet
        fun z _ ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hη_01 c (φ c.1 z)).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hη_01 c (φ c.1 z)).2
    have hnn_int : 0 ≤ ∫ z in K_c, |complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
        complexAreaDensity σ (u_inf ∘ φ c.1) z| :=
      setIntegral_nonneg hK_c_cpt.isClosed.measurableSet fun _ _ ↦ abs_nonneg _
    have hk' : ∫ z in K_c, |complexAreaDensity σ (u (ψ k) ∘ φ c.1) z -
        complexAreaDensity σ (u_inf ∘ φ c.1) z| < δ := by
      simpa [Real.dist_eq, abs_of_nonneg hnn_int] using hk
    linarith
  have hχ_sum_eq : ∀ (v : C → M) (hv : ContMDiff I I' ∞ v),
      integralTopForm o (fun x ↦ χ x • (SmoothForm.mpullback v hv σ).1 x) =
        ∑ c ∈ s.attach, integralTopForm o (fun x ↦ η c x • (SmoothForm.mpullback v hv σ).1 x) := by
    intro v hv
    have hfn : (fun x ↦ χ x • (SmoothForm.mpullback v hv σ).1 x) =
        ∑ c ∈ s.attach, (fun x ↦ η c x • (SmoothForm.mpullback v hv σ).1 x) := by
      funext x; simp only [Finset.sum_apply, ← Finset.sum_smul, hη_sum x]
    rw [hfn, integralTopForm_sum o _ s.attach fun c _ ↦ hint_sm v hv (η c) (hη_sm c)]
  have hχ_lim : Tendsto (fun k ↦ integralTopForm o
        (fun x ↦ χ x • (SmoothForm.mpullback (u (ψ k)) (hu (ψ k)) σ).1 x)) atTop
      (𝓝 (integralTopForm o (fun x ↦ χ x • (SmoothForm.mpullback u_inf hu_inf σ).1 x))) := by
    simp_rw [hχ_sum_eq]; exact tendsto_finsetSum s.attach fun c _ ↦ hη_lim c
  -- Step 5: Combine the limit of `χ` with the `β_z` lower bounds and the `u_inf` tail bound `< ε`.
  have hev_all : ∀ᶠ k in atTop,
      integralTopForm o (fun x ↦ χ x • (SmoothForm.mpullback (u (ψ k)) (hu (ψ k)) σ).1 x) +
        (Z.card : ℝ) * δ_M ≤ E_bound := by
    refine ((Filter.eventually_all_finset Z.attach).mpr fun z _ ↦ hβ_conc z).mono fun k hk ↦ ?_
    have hsum_ge : (Z.card : ℝ) * δ_M ≤ ∑ z ∈ Z.attach, integralTopForm o
        (fun x ↦ β z x • (SmoothForm.mpullback (u (ψ k)) (hu (ψ k)) σ).1 x) := by
      simpa [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] using
        Finset.sum_le_sum fun z hz ↦ hk z hz
    linarith [hsplit (u (ψ k)) (hu (ψ k)), hE (ψ k)]
  have hlim_le : integralTopForm o (fun x ↦ χ x • (SmoothForm.mpullback u_inf hu_inf σ).1 x) +
      (Z.card : ℝ) * δ_M ≤ E_bound :=
    le_of_tendsto (hχ_lim.add_const ((Z.card : ℝ) * δ_M)) hev_all
  have htail_le : ∑ z ∈ Z.attach,
      integralTopForm o (fun x ↦ β z x • (SmoothForm.mpullback u_inf hu_inf σ).1 x) ≤ ε := by
    have h1 : ∑ z ∈ Z.attach,
        integralTopForm o (fun x ↦ β z x • (SmoothForm.mpullback u_inf hu_inf σ).1 x) ≤
        (Z.card : ℝ) * (ε / ((Z.card : ℝ) + 1)) := by
      simpa [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] using
        Finset.sum_le_sum fun z (_ : z ∈ Z.attach) ↦ (hβ_inf_lt z).le
    have h2 : (Z.card : ℝ) * (ε / ((Z.card : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (Nat.cast_add_one_pos Z.card)]; nlinarith
    exact h1.trans h2
  linarith [hsplit u_inf hu_inf]

end GlobalCompactness

/-! ### Main theorem: Gromov compactness core -/

/-- **Gromov's Pseudoholomorphic Curve Compactness Theorem (core form).**
Pure-proof under standard Lean axioms of sphere energy quantization and subsequence compactness
with bubbling for
uniformly energy-bounded sequences of smooth $J$-holomorphic curves from closed complex-oriented
surfaces into closed symplectic manifolds $(M, \sigma, J)$. -/
theorem gromov_pseudoholomorphic_compactness_core.{uE', uH', uM, uE, uH, uC}
    {E' : Type uE'} {H' : Type uH'} {M : Type uM}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    ∃ ħ : ℝ, 0 < ħ ∧
      (∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        IsPseudoholomorphic
          isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v →
        (¬ ∀ x y, v x = v y) →
        ħ ≤ integralTopForm
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (SmoothForm.mpullback v hv σ).1) ∧
      (∀ {E : Type uE} {H : Type uH} {C : Type uC}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
        [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
        (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2)),
        (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
          b 1 = j c (b 0) → b.orientation = o.orientationAt c) →
        ∀ (E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k)),
        (∀ k, IsPseudoholomorphic j J (u k)) →
        (∀ k, integralTopForm o (SmoothForm.mpullback (u k) (hu k) σ).1 ≤ E_bound) →
        ∃ (φ : ℕ → ℕ) (Z : Finset C) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
          StrictMono φ ∧
          IsPseudoholomorphic j J u_inf ∧
          (∀ z ∈ Z, ∃ (v_z : S² → M) (hv_z : ContMDiff (𝓡 2) I' ∞ v_z),
            IsPseudoholomorphic
              isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v_z ∧
            (¬ ∀ x y, v_z x = v_z y) ∧
            ħ ≤ integralTopForm
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
              (SmoothForm.mpullback v_z hv_z σ).1 ∧
            u_inf z ∈ Set.range v_z) ∧
          (Z.card : ℝ) * ħ ≤ E_bound ∧
          integralTopForm o (SmoothForm.mpullback u_inf hu_inf σ).1 +
            (Z.card : ℝ) * ħ ≤ E_bound ∧
          Filter.Tendsto
            (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u (φ k) p.1,
              (hu (φ k)).continuous.comp continuous_subtype_val⟩ :
                C(↑(Set.univ \ (Z : Set C)), M)))
            Filter.atTop
            (nhds ⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u_inf p.1,
              hu_inf.continuous.comp continuous_subtype_val⟩)) := by
  classical
  -- Helper for empty domain `C` (works for both empty and nonempty `M`).
  have hempty_C : ∀ (ħ : ℝ) {E : Type uE} {H : Type uH} {C : Type uC}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
      [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
      (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2)),
      (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
        b 1 = j c (b 0) → b.orientation = o.orientationAt c) →
      IsEmpty C →
      ∀ (E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k)),
      (∀ k, IsPseudoholomorphic j J (u k)) →
      (∀ k, integralTopForm o (SmoothForm.mpullback (u k) (hu k) σ).1 ≤ E_bound) →
      ∃ (φ : ℕ → ℕ) (Z : Finset C) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
        StrictMono φ ∧ IsPseudoholomorphic j J u_inf ∧
        (∀ z ∈ Z, ∃ (v_z : S² → M) (hv_z : ContMDiff (𝓡 2) I' ∞ v_z),
          IsPseudoholomorphic
            isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v_z ∧
          (¬ ∀ x y, v_z x = v_z y) ∧
          ħ ≤ integralTopForm
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
            (SmoothForm.mpullback v_z hv_z σ).1 ∧ u_inf z ∈ Set.range v_z) ∧
        (Z.card : ℝ) * ħ ≤ E_bound ∧
        integralTopForm o (SmoothForm.mpullback u_inf hu_inf σ).1 + (Z.card : ℝ) * ħ ≤ E_bound ∧
        Filter.Tendsto
          (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u (φ k) p.1,
            (hu (φ k)).continuous.comp continuous_subtype_val⟩ :
              C(↑(Set.univ \ (Z : Set C)), M)))
          Filter.atTop
          (nhds ⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u_inf p.1,
            hu_inf.continuous.comp continuous_subtype_val⟩) := by
    intro ħ E H C _ _ _ _ I _ _ _ _ _ _ j o ho hC E_bound u hu hhol hE
    have hnn0 : 0 ≤ integralTopForm o (SmoothForm.mpullback (u 0) (hu 0) σ).1 := by
      simpa using integralTopForm_funSMul_nonneg ho htame (hu 0) (hhol 0)
        (η := fun _ : C ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    refine ⟨id, ∅, u 0, hu 0, strictMono_id, hhol 0,
      fun _ hz ↦ False.elim (Finset.notMem_empty _ hz),
      by simp; linarith [hE 0],
      by rw [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]; exact hE 0, ?_⟩
    have heq : (fun k ↦ (⟨fun p : ↑(Set.univ \ ((∅ : Finset C) : Set C)) ↦ u (id k) p.1,
        (hu (id k)).continuous.comp continuous_subtype_val⟩ :
          C(↑(Set.univ \ ((∅ : Finset C) : Set C)), M))) =
        fun _ ↦ ⟨fun p ↦ u 0 p.1, (hu 0).continuous.comp continuous_subtype_val⟩ := by
      funext k; ext p; exact hC.elim p.1
    rw [heq]; exact tendsto_const_nhds
  -- Case 1: `M` is empty.
  rcases isEmpty_or_nonempty M with hM_empty | hM_ne
  · refine ⟨1, zero_lt_one, fun v _ _ _ ↦ hM_empty.elim (v northPole), ?_⟩
    intro E H C _ _ _ _ I _ _ _ _ _ _ j o ho E_bound u hu hhol hE
    exact hempty_C 1 j o ho ⟨fun c ↦ hM_empty.elim (u 0 c)⟩ E_bound u hu hhol hE
  -- Case 2: `M` is nonempty — construct a `DarbouxAtlas`, sphere quantum, and mean-value threshold.
  obtain ⟨A⟩ := exists_darbouxAtlas σ hσ J htame
  obtain ⟨ħ_sphere, hħ_sphere, hsphere⟩ := A.le_integralTopForm_sphere_of_nonconstant htame
  obtain ⟨δ_M, hδ_M, C_M, hC_M, -, hmean_full⟩ := A.exists_manifold_mean_value htame
  have hmean : ∀ {v : ℂ → M} {z₀ : ℂ} {R : ℝ}, 0 < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (ball z₀ R) →
      (∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J v z) →
      IntegrableOn (complexAreaDensity σ v) (ball z₀ R) →
      (∫ z in ball z₀ R, complexAreaDensity σ v z) < δ_M →
      R ^ 2 * complexAreaDensity σ v z₀ ≤ C_M * ∫ z in ball z₀ R, complexAreaDensity σ v z :=
    fun hR hv hvh hvi hlt ↦ (hmean_full hR hv hvh hvi hlt).2
  let ħ : ℝ := min ħ_sphere δ_M
  refine ⟨ħ, lt_min hħ_sphere hδ_M,
    fun v hv hvh hvnc ↦ (min_le_left _ _).trans (hsphere v hv hvh hvnc), ?_⟩
  intro E H C _ _ _ _ I _ _ _ _ _ _ j o ho E_bound u hu hhol hE
  rcases isEmpty_or_nonempty C with hC_empty | hC_ne
  · exact hempty_C ħ j o ho hC_empty E_bound u hu hhol hE
  -- Main case: both `M` and `C` are nonempty. Cover `C` by finitely many isothermal half-discs.
  choose r φ hr_pos hφ0 hφ_sm hφ_emb hφ_hol hφ_or using fun c : C ↦ exists_isothermalChart j o ho c
  have hopen_half : ∀ c : C, IsOpen (φ c '' ball (0 : ℂ) (r c / 2)) := fun c ↦
    isOpen_image_of_isothermalChart (hφ_emb c) isOpen_ball
      (ball_subset_ball (by linarith [hr_pos c]))
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun c : C ↦ φ c '' ball (0 : ℂ) (r c / 2)) hopen_half fun x _ ↦
      mem_iUnion.mpr ⟨x, ⟨0, mem_ball_self (half_pos (hr_pos x)), hφ0 x⟩⟩
  have hcov : ∀ x : C, ∃ c ∈ s, x ∈ φ c '' ball (0 : ℂ) (r c / 2) := fun x ↦ by
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
    exact ⟨c, hc, hx⟩
  obtain ⟨ψ, Z_loc, v_loc, hψ_mono, hloc⟩ :=
    exists_subseq_bubbling_on_finset ho A htame hδ_M hC_M hmean hu hhol hE s r φ
      (fun c _ ↦ hr_pos c) (fun c _ ↦ hφ_sm c) (fun c _ ↦ hφ_emb c)
      (fun c _ ↦ hφ_hol c) (fun c _ ↦ hφ_or c)
  obtain ⟨u_inf, hu_inf, hu_agree, hhol_inf, hbub, hco_glob⟩ :=
    glue_limit_and_extract_bubbles ho A htame hδ_M hC_M hmean hu hhol hE s r φ
      (fun c _ ↦ hr_pos c) (fun c _ ↦ hφ_sm c) (fun c _ ↦ hφ_emb c)
      (fun c _ ↦ hφ_hol c) (fun c _ ↦ hφ_or c) hcov hloc
  let Z : Finset C := s.biUnion fun c ↦ (Z_loc c).image (φ c)
  have hL1_inf : ∀ c ∈ s, ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) (3 * r c / 4) \ (Z_loc c : Set ℂ) →
      Tendsto (fun k ↦ ∫ z in K,
        |complexAreaDensity σ (u (ψ k) ∘ φ c) z - complexAreaDensity σ (u_inf ∘ φ c) z|)
        atTop (𝓝 0) := by
    intro c hc K hK hKsub
    have heval_congr : ∀ {x₁ x₂ : M} (_ : x₁ = x₂)
        {v₁ : TangentSpace I' x₁} {v₂ : TangentSpace I' x₂} (_ : (v₁ : E') = v₂)
        {w₁ : TangentSpace I' x₁} {w₂ : TangentSpace I' x₂} (_ : (w₁ : E') = w₂),
        SmoothBundleForm.eval₂ σ x₁ v₁ w₁ = SmoothBundleForm.eval₂ σ x₂ v₂ w₂ := by
      rintro x _ rfl v₁ v₂ hv w₁ w₂ hw; exact congr (congrArg _ hv) hw
    have heq_e : ∀ z ∈ K, complexAreaDensity σ (u_inf ∘ φ c) z =
        complexAreaDensity σ (v_loc c) z := fun z hz ↦ by
      have hz34 : z ∈ ball (0 : ℂ) (3 * r c / 4) := (hKsub hz).1
      have hev : (u_inf ∘ φ c) =ᶠ[𝓝 z] v_loc c := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) (3 * r c / 4), isOpen_ball.mem_nhds hz34, hu_agree c hc⟩
      rw [complexAreaDensity_def, complexAreaDensity_def]
      exact heval_congr (hu_agree c hc z hz34) (DFunLike.congr_fun hev.mfderiv_eq (1 : ℂ))
        (DFunLike.congr_fun hev.mfderiv_eq Complex.I)
    have hcongr : ∀ k, ∫ z in K, |complexAreaDensity σ (u (ψ k) ∘ φ c) z -
          complexAreaDensity σ (u_inf ∘ φ c) z| =
        ∫ z in K, |complexAreaDensity σ (u (ψ k) ∘ φ c) z -
          complexAreaDensity σ (v_loc c) z| := fun k ↦
      setIntegral_congr_fun hK.isClosed.measurableSet fun z hz ↦ by rw [heq_e z hz]
    simp_rw [hcongr]
    exact ((hloc c hc).2.2.2.2 K hK hKsub).2
  have henergy_δ : integralTopForm o (SmoothForm.mpullback u_inf hu_inf σ).1 +
      (Z.card : ℝ) * δ_M ≤ E_bound :=
    global_energy_bound_of_bubbling ho htame hu hhol hE s r φ
      (fun c _ ↦ hr_pos c) (fun c _ ↦ hφ_sm c) (fun c _ ↦ hφ_emb c)
      (fun c _ ↦ hφ_hol c) (fun c _ ↦ hφ_or c) hcov hu_inf hhol_inf
      (fun c hc ↦ (hloc c hc).1) (fun c hc ↦ (hloc c hc).2.2.2.1) hL1_inf
  have harea_inf_nn : 0 ≤ integralTopForm o (SmoothForm.mpullback u_inf hu_inf σ).1 := by
    simpa using integralTopForm_funSMul_nonneg ho htame hu_inf hhol_inf
      (η := fun _ : C ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  have hZħ_le : (Z.card : ℝ) * ħ ≤ (Z.card : ℝ) * δ_M :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
  refine ⟨ψ, Z, u_inf, hu_inf, hψ_mono, hhol_inf, ?_, by linarith, by linarith, hco_glob⟩
  intro z hz
  obtain ⟨v_z, hv_z, hv_hol, hv_nc, hv_mem⟩ := hbub z hz
  exact ⟨v_z, hv_z, hv_hol, hv_nc, (min_le_left _ _).trans (hsphere v_z hv_z hv_hol hv_nc), hv_mem⟩

end TauCeti

end
