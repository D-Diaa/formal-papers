module

public import PaperLib.Topology.SurfaceMappingClass.BigonElimination
public import PaperLib.Topology.SurfaceMappingClass.BrickGraph
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Topology.Circle.Degree

/-!
# Hyperbolic Geodesic Lift Geometry, Transverse Crossings, and Annular-Cover Charts

Foundational geometry of lifted simple closed geodesics on `HyperbolicSurface g hg` (`g ≥ 2`)
supporting `GeodesicTaming.lean` and `GeodesicIsotopy.lean`:

1. **Geodesic lift separation and local finiteness**:
   - `smul_hyperbolicAxis_eq_range_geodesicLine`, `halfPlanes_eq_or_swap_of_range_geodesicLine_eq`,
     `exists_finite_axis_translates_inter_compact`,
     `exists_pos_dist_between_disjoint_axis_translates`,
     `disjoint_endpoints_of_disjoint_axis_translates`, `eq_axis_of_bounded_dist_axis`.
2. **Transverse geodesic crossings**:
   - `IsTransverseToGeodesicLifts`, `isTransverseToGeodesicLifts_iff`,
     `injective_equivariant_lift_of_injective_circleMap`,
     `finite_inter_closedGeodesicSet_of_isTransverseToGeodesicLifts`.
3. **Quadratic side-form transversality algebra**:
   - `sideForm_mul_add_I_eq`, `disc_sideForm_fixed_slope`, `disc_sideForm_fixed_height`,
     `exists_sign_change_of_quad_root_disc_ne_zero`, `finite_roots_of_quad_disc_ne_zero`.
4. **Annular-cover complex chart, winding degree, and isotopy transport**:
   - `annularCoverToComplZero`, `coe_annularCoverToComplZero_quot`,
     `norm_annularCoverToComplZero_quot`, `annularCoverToComplZero_image_axis`,
     `isJordanCurve_and_zero_mem_jordanInside_of_equivariant_lift`,
     `exists_surface_ambientIsotopy_of_annularCover_complex`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Real Set
  TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Geodesic Lift Separation and Local Finiteness -/

section GeodesicLiftSeparation

/-- Integer powers of `γ` fix `hyperbolicAxis g hg γ` setwise. -/
theorem zpow_smul_hyperbolicAxis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) :
    (γ ^ n) • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, mul_smul, smul_hyperbolicAxis_self, ih]
  | pred k ih =>
    have hinv : γ⁻¹ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne :=
      inv_smul_eq_iff.mpr (smul_hyperbolicAxis_self g hg γ hγ hne).symm
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]

/-- Deck translate of `hyperbolicAxis g hg γ` equals `Set.range (geodesicLine (δ * h))`. -/
theorem smul_hyperbolicAxis_eq_range_geodesicLine {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (δ : PSL(2, ℝ)) :
    δ • hyperbolicAxis g hg γ hγ hne =
      Set.range (geodesicLine (δ * hyperbolicAxisFrame g hg γ hγ hne)) := by
  rw [hyperbolicAxis_def]
  ext z; simp only [Set.mem_smul_set, Set.mem_range]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, by rw [← hz, smul_geodesicLine]⟩,
    fun ⟨t, ht⟩ ↦ ⟨geodesicLine _ t, ⟨t, rfl⟩, by rw [← ht, smul_geodesicLine]⟩⟩

/-- Two `PSL(2, ℝ)` elements defining the same geodesic line define the same unordered pair of
open half-planes. -/
theorem halfPlanes_eq_or_swap_of_range_geodesicLine_eq {h₁ h₂ : PSL(2, ℝ)}
    (heq : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂)) :
    (leftHalfPlane h₁ = leftHalfPlane h₂ ∧ rightHalfPlane h₁ = rightHalfPlane h₂) ∨
      (leftHalfPlane h₁ = rightHalfPlane h₂ ∧ rightHalfPlane h₁ = leftHalfPlane h₂) := by
  rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left
    exact ⟨(leftHalfPlane_mul_dilation h₁ s).symm, (rightHalfPlane_mul_dilation h₁ s).symm⟩
  · right
    rw [leftHalfPlane_mul_dilation, rightHalfPlane_mul_dilation,
      leftHalfPlane_mul_pslS, rightHalfPlane_mul_pslS]
    exact ⟨rfl, rfl⟩

/-- Two elements of `PSL(2, ℝ)` with the same geodesic line have equal or negated side forms. -/
theorem sideForm_eq_or_neg_of_range_geodesicLine_eq {h₁ h₂ : PSL(2, ℝ)}
    (heq : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂)) :
    (∀ z : ℂ, sideForm h₁ z = sideForm h₂ z) ∨ (∀ z : ℂ, sideForm h₁ z = -sideForm h₂ z) := by
  have hpslS : ∀ (g : PSL(2, ℝ)) (z : ℂ), sideForm (g * pslS) z = -sideForm g z := by
    intro g z
    induction g using QuotientGroup.induction_on with | H A =>
    rw [pslS_def, psl2zToPSL2R_mk, sl2zToPSL2R_apply, ← QuotientGroup.mk_mul, sideForm_mk,
      sideForm_mk]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
    ring
  rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left; intro z; rw [sideForm_mul_dilation]
  · right; intro z; rw [sideForm_mul_dilation, hpslS, neg_neg]

/-- Explicit rational formula `((A : PSL(2, ℝ))⁻¹ • z).re = sideForm A z / normSq (-c z + a)`. -/
theorem re_inv_smul_eq_sideForm_div_normSq (A : SL(2, ℝ)) (z : ℍ) :
    ((A : PSL(2, ℝ))⁻¹ • z : ℍ).re =
      sideForm (A : PSL(2, ℝ)) (z : ℂ) / Complex.normSq (-(A 1 0 : ℂ) * (z : ℂ) + (A 0 0 : ℂ)) ∧
    0 < Complex.normSq (-(A 1 0 : ℂ) * (z : ℂ) + (A 0 0 : ℂ)) := by
  have hne : -(A 1 0 : ℂ) * (z : ℂ) + (A 0 0 : ℂ) ≠ 0 := by
    convert UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹) z using 1
    simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.inv_def,
      Matrix.adjugate_fin_two]
  refine ⟨?_, Complex.normSq_pos.2 hne⟩
  rw [← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul, UpperHalfPlane.re,
    UpperHalfPlane.coe_specialLinearGroup_apply, Matrix.SpecialLinearGroup.SL2_inv_expl,
    sideForm_mk]
  simp [Complex.div_re, Complex.normSq_apply]
  ring

/-- Only finitely many distinct deck translates `δ • hyperbolicAxis g hg γ` meet any compact
subset `K ⊆ ℍ`. -/
theorem exists_finite_axis_translates_inter_compact {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {K : Set ℍ} (hK : IsCompact K) :
    ∃ F : Finset (hyperbolicSurfaceGroup g hg),
      ∀ δ : hyperbolicSurfaceGroup g hg,
        ((δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne ∩ K).Nonempty →
        ∃ δ₀ ∈ F,
          (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne =
            (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne := by
  classical
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  let KL : Set ℍ := geodesicLine h '' Set.Icc 0 ℓ
  have hKL : IsCompact KL := isCompact_Icc.image (isometry_geodesicLine h).continuous
  let Fset : Set (hyperbolicSurfaceGroup g hg) := {η | (η • KL ∩ K).Nonempty}
  have hF_fin : Fset.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hKL hK
  refine ⟨hF_fin.toFinset, fun δ ⟨z, hzδ, hzK⟩ ↦ ?_⟩
  obtain ⟨w, hwL, rfl⟩ := hzδ
  rw [hyperbolicAxis_def] at hwL
  obtain ⟨s, rfl⟩ := hwL
  set n : ℤ := ⌊s / ℓ⌋
  set u : ℝ := s - (n : ℝ) * ℓ
  have hu : u ∈ Set.Icc 0 ℓ := by
    have h1 : (n : ℝ) * ℓ ≤ s := (le_div_iff₀ hℓ).mp (Int.floor_le (s / ℓ))
    have h2 : s < ((n : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (s / ℓ))
    exact ⟨by linarith, by linarith⟩
  have hgs : geodesicLine h s = (γ ^ n) • geodesicLine h u := by
    rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne n u]
    congr 1; dsimp [u]; ring
  let δ₀ : hyperbolicSurfaceGroup g hg := δ * (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ n
  have hδ₀_mem : δ₀ ∈ hF_fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨(δ : PSL(2, ℝ)) • geodesicLine h s, ⟨geodesicLine h u, ⟨u, hu, rfl⟩, ?_⟩, hzK⟩
    change ((δ₀ : PSL(2, ℝ)) • geodesicLine h u) = (δ : PSL(2, ℝ)) • geodesicLine h s
    have hcoe : (δ₀ : PSL(2, ℝ)) = (δ : PSL(2, ℝ)) * γ ^ n := by simp [δ₀]
    rw [hcoe, mul_smul, ← hgs]
  refine ⟨δ₀, hδ₀_mem, ?_⟩
  have hcoe : (δ₀ : PSL(2, ℝ)) = (δ : PSL(2, ℝ)) * γ ^ n := by simp [δ₀]
  rw [hcoe, mul_smul, zpow_smul_hyperbolicAxis hg hγ hne n]

/-- Disjoint deck translates of a simple closed geodesic axis are separated by a uniform positive
hyperbolic distance `ρ₀ > 0`. -/
theorem exists_pos_dist_between_disjoint_axis_translates {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) :
    ∃ ρ₀ > 0, ∀ δ₁ δ₂ : hyperbolicSurfaceGroup g hg,
      (δ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne ≠
        (δ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne →
      ∀ z ∈ (δ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne,
      ∀ w ∈ (δ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne,
        ρ₀ ≤ dist z w := by
  classical
  set L := hyperbolicAxis g hg γ hγ hne
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  let KL : Set ℍ := geodesicLine h '' Set.Icc 0 ℓ
  have hKL_comp : IsCompact KL := isCompact_Icc.image (isometry_geodesicLine h).continuous
  obtain ⟨R, hR⟩ := hKL_comp.isBounded.subset_closedBall (geodesicLine h 0)
  let K1 : Set ℍ := Metric.closedBall (geodesicLine h 0) (R + 2)
  have hK1_comp : IsCompact K1 := isCompact_closedBall (geodesicLine h 0) (R + 2)
  let Fset : Set (hyperbolicSurfaceGroup g hg) :=
    {η | (η • KL ∩ K1).Nonempty ∧ (η : PSL(2, ℝ)) • L ≠ L}
  have hF_fin : Fset.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hKL_comp hK1_comp).subset fun _ h ↦ h.1
  have hpos_one : ∀ η ∈ hF_fin.toFinset,
      ∃ d > 0, ∀ z ∈ KL, ∀ w ∈ (η : PSL(2, ℝ)) • KL, d ≤ dist z w := by
    intro η hη
    have hη' : η ∈ Fset := (Set.Finite.mem_toFinset hF_fin).mp hη
    have hη_disj : Disjoint ((η : PSL(2, ℝ)) • L) L := (hdisj η η.2).resolve_left hη'.2
    have hKL_sub : KL ⊆ L := by
      rintro _ ⟨s, _, rfl⟩; dsimp only [L]; rw [hyperbolicAxis_def]; exact ⟨s, rfl⟩
    have hηKL_comp : IsCompact ((η : PSL(2, ℝ)) • KL) :=
      hKL_comp.image (continuous_const_smul (η : PSL(2, ℝ)))
    have hne1 : KL.Nonempty := ⟨geodesicLine h 0, ⟨0, ⟨le_rfl, hℓ.le⟩, rfl⟩⟩
    have hne2 : ((η : PSL(2, ℝ)) • KL).Nonempty := hne1.image _
    obtain ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, hmin⟩ :=
      (hKL_comp.prod hηKL_comp).exists_isMinOn (hne1.prod hne2)
        (continuous_fst.dist continuous_snd).continuousOn
    have hz₀' : z₀ ∈ KL := hz₀
    have hw₀' : w₀ ∈ (η : PSL(2, ℝ)) • KL := hw₀
    have hne_pt : z₀ ≠ w₀ := fun heq ↦
      Set.disjoint_right.mp hη_disj (hKL_sub hz₀') (heq ▸ Set.smul_set_mono hKL_sub hw₀')
    exact ⟨dist z₀ w₀, dist_pos.mpr hne_pt,
      fun z hz w hw ↦ hmin (show (z, w) ∈ KL ×ˢ ((η : PSL(2, ℝ)) • KL) from ⟨hz, hw⟩)⟩
  choose df hdf_pos hdf_le using hpos_one
  let Dset : Finset ℝ := insert 1 (hF_fin.toFinset.attach.image fun x ↦ df x.1 x.2)
  have hDne : Dset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  set ρ₀ : ℝ := Dset.min' hDne
  have hρ₀_pos : 0 < ρ₀ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨⟨η, hη⟩, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hdf_pos η hη
  refine ⟨ρ₀, hρ₀_pos, fun δ₁ δ₂ hne12 z hz w hw ↦ ?_⟩
  have hne' : ((δ₁⁻¹ * δ₂ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • L ≠ L := by
    intro heq
    apply hne12
    have := congrArg ((δ₁ : PSL(2, ℝ)) • ·) heq
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using this.symm
  obtain ⟨z₁, hz₁, rfl⟩ := hz
  obtain ⟨w₂, hw₂, rfl⟩ := hw
  dsimp only [L] at hz₁ hw₂
  rw [hyperbolicAxis_def] at hz₁ hw₂
  obtain ⟨s₁, rfl⟩ := hz₁
  obtain ⟨s₂, rfl⟩ := hw₂
  set n₁ : ℤ := ⌊s₁ / ℓ⌋; set u₁ : ℝ := s₁ - (n₁ : ℝ) * ℓ
  set n₂ : ℤ := ⌊s₂ / ℓ⌋; set u₂ : ℝ := s₂ - (n₂ : ℝ) * ℓ
  have hu₁ : u₁ ∈ Set.Icc 0 ℓ := by
    have h1 : (n₁ : ℝ) * ℓ ≤ s₁ := (le_div_iff₀ hℓ).mp (Int.floor_le (s₁ / ℓ))
    have h2 : s₁ < ((n₁ : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (s₁ / ℓ))
    exact ⟨by linarith, by linarith⟩
  have hu₂ : u₂ ∈ Set.Icc 0 ℓ := by
    have h1 : (n₂ : ℝ) * ℓ ≤ s₂ := (le_div_iff₀ hℓ).mp (Int.floor_le (s₂ / ℓ))
    have h2 : s₂ < ((n₂ : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (s₂ / ℓ))
    exact ⟨by linarith, by linarith⟩
  have hgs₁ : geodesicLine h s₁ = (γ ^ n₁) • geodesicLine h u₁ := by
    rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne n₁ u₁]; congr 1; dsimp [u₁]; ring
  have hgs₂ : geodesicLine h s₂ = (γ ^ n₂) • geodesicLine h u₂ := by
    rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne n₂ u₂]; congr 1; dsimp [u₂]; ring
  let η : hyperbolicSurfaceGroup g hg :=
    (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ (-n₁) * (δ₁⁻¹ * δ₂) *
      (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ n₂
  have hη_coe : (η : PSL(2, ℝ)) = γ ^ (-n₁) * ((δ₁ : PSL(2, ℝ))⁻¹ * (δ₂ : PSL(2, ℝ))) * γ ^ n₂ := by
    simp [η]
  have hdist_eq :
      dist ((δ₁ : PSL(2, ℝ)) • geodesicLine h s₁) ((δ₂ : PSL(2, ℝ)) • geodesicLine h s₂) =
        dist (geodesicLine h u₁) ((η : PSL(2, ℝ)) • geodesicLine h u₂) := by
    have hl : (γ ^ (-n₁) * (δ₁ : PSL(2, ℝ))⁻¹) • ((δ₁ : PSL(2, ℝ)) • geodesicLine h s₁) =
        geodesicLine h u₁ := by
      rw [hgs₁, mul_smul, inv_smul_smul, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero,
        one_smul]
    have hr : (γ ^ (-n₁) * (δ₁ : PSL(2, ℝ))⁻¹) • ((δ₂ : PSL(2, ℝ)) • geodesicLine h s₂) =
        (η : PSL(2, ℝ)) • geodesicLine h u₂ := by
      rw [hgs₂, hη_coe]; simp [mul_smul]
    rw [← hl, ← hr, dist_smul]
  rw [hdist_eq]
  by_cases hlt1 : dist (geodesicLine h u₁) ((η : PSL(2, ℝ)) • geodesicLine h u₂) ≤ 1
  · have hη_ne : (η : PSL(2, ℝ)) • L ≠ L := by
      intro heq
      apply hne'
      rw [hη_coe, mul_smul, mul_smul, zpow_smul_hyperbolicAxis hg hγ hne n₂] at heq
      have h1 := congrArg ((γ ^ n₁) • ·) heq
      rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
        zpow_smul_hyperbolicAxis hg hγ hne n₁] at h1
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using h1
    have hη_mem : η ∈ hF_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨(η : PSL(2, ℝ)) • geodesicLine h u₂, ⟨geodesicLine h u₂, ⟨u₂, hu₂, rfl⟩, rfl⟩, ?_⟩,
        hη_ne⟩
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_closedBall.mp (hR ⟨u₁, hu₁, rfl⟩)
      have htri := dist_triangle ((η : PSL(2, ℝ)) • geodesicLine h u₂) (geodesicLine h u₁)
        (geodesicLine h 0)
      rw [dist_comm ((η : PSL(2, ℝ)) • geodesicLine h u₂) (geodesicLine h u₁)] at htri
      linarith
    have hρ_le : ρ₀ ≤ df η hη_mem :=
      Finset.min'_le Dset _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨η, hη_mem⟩, Finset.mem_attach _ _, rfl⟩))
    exact hρ_le.trans (hdf_le η hη_mem _ ⟨u₁, hu₁, rfl⟩ _ ⟨geodesicLine h u₂, ⟨u₂, hu₂, rfl⟩, rfl⟩)
  · push Not at hlt1
    have hρ_le : ρ₀ ≤ 1 := Finset.min'_le Dset 1 (Finset.mem_insert_self 1 _)
    linarith

/-- Disjoint deck translates of a simple closed geodesic have disjoint ideal endpoint pairs on
`OnePoint ℝ`. -/
theorem disjoint_endpoints_of_disjoint_axis_translates {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne))
    {δ₁ δ₂ : hyperbolicSurfaceGroup g hg}
    (hne12 : (δ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne ≠
      (δ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne) :
    Disjoint
      ({((δ₁ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne) • ((0 : ℝ) : OnePoint ℝ),
        ((δ₁ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne) • (∞ : OnePoint ℝ)} :
          Set (OnePoint ℝ))
      ({((δ₂ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne) • ((0 : ℝ) : OnePoint ℝ),
        ((δ₂ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne) • (∞ : OnePoint ℝ)} :
          Set (OnePoint ℝ)) := by
  classical
  obtain ⟨ρ₀, hρ₀, hsep⟩ := exists_pos_dist_between_disjoint_axis_translates hg hγ hne hdisj
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set g₁ : PSL(2, ℝ) := (δ₁ : PSL(2, ℝ)) * h
  set g₂ : PSL(2, ℝ) := (δ₂ : PSL(2, ℝ)) * h
  rw [Set.disjoint_left]
  intro ξ hξ₁ hξ₂
  have hξ_ne : ξ ≠ if ξ = ∞ then ((0 : ℝ) : OnePoint ℝ) else ∞ := by
    split_ifs with hξi
    · rw [hξi]; exact (OnePoint.coe_ne_infty 0).symm
    · exact hξi
  obtain ⟨k, _, hk_inf⟩ := exists_smul_zero_eq_and_smul_infty_eq hξ_ne.symm
  have hmem_vert : ∀ g₀ : PSL(2, ℝ),
      ξ ∈ ({g₀ • ((0 : ℝ) : OnePoint ℝ), g₀ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) →
      ∃ x₀ : ℝ, ∀ (y : ℝ) (hy : 0 < y),
        k • UpperHalfPlane.mk ⟨x₀, y⟩ hy ∈ Set.range (geodesicLine g₀) := by
    intro g₀ hξ₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hξ₀
    have hk_mem : (k⁻¹ * g₀) • ((0 : ℝ) : OnePoint ℝ) = ∞ ∨
        (k⁻¹ * g₀) • (∞ : OnePoint ℝ) = ∞ := by
      rcases hξ₀ with h0 | hi
      · left; rw [mul_smul, ← h0, ← hk_inf, inv_smul_smul]
      · right; rw [mul_smul, ← hi, ← hk_inf, inv_smul_smul]
    have hline_vert : ∀ (g' : PSL(2, ℝ)),
        g' • (∞ : OnePoint ℝ) = ∞ →
        ∃ x₀ : ℝ, ∀ (y : ℝ) (hy : 0 < y),
          UpperHalfPlane.mk ⟨x₀, y⟩ hy ∈ Set.range (geodesicLine g') := by
      intro g' hg'
      have h0_ne : g' • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := by
        rw [← hg']; exact fun h0 ↦ OnePoint.coe_ne_infty 0 (MulAction.injective g' h0)
      cases h0 : g' • ((0 : ℝ) : OnePoint ℝ) with
      | infty => exact absurd h0 h0_ne
      | coe x₀ =>
        refine ⟨x₀, fun y hy ↦ ?_⟩
        rw [mem_range_geodesicLine_iff_sideForm_eq_zero,
          sideForm_eq_of_smul_infty_eq_infty h0 hg']
        simp
    rcases hk_mem with h0 | hi
    · have hi' : (k⁻¹ * g₀ * pslS) • (∞ : OnePoint ℝ) = ∞ := by
        rw [mul_smul, pslS_smul_infty, h0]
      obtain ⟨x₀, hx₀⟩ := hline_vert (k⁻¹ * g₀ * pslS) hi'
      refine ⟨x₀, fun y hy ↦ ?_⟩
      have hmem := hx₀ y hy
      rw [range_geodesicLine_mul_pslS] at hmem
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, ?_⟩
      rw [← smul_geodesicLine] at ht
      have h1 := congrArg (k • ·) ht
      simpa only [smul_inv_smul] using h1
    · obtain ⟨x₀, hx₀⟩ := hline_vert (k⁻¹ * g₀) hi
      refine ⟨x₀, fun y hy ↦ ?_⟩
      obtain ⟨t, ht⟩ := hx₀ y hy
      refine ⟨t, ?_⟩
      rw [← smul_geodesicLine] at ht
      have h1 := congrArg (k • ·) ht
      simpa only [smul_inv_smul] using h1
  obtain ⟨x₁, hx₁⟩ := hmem_vert g₁ hξ₁
  obtain ⟨x₂, hx₂⟩ := hmem_vert g₂ hξ₂
  have hsinh : 0 < Real.sinh (ρ₀ / 2) := Real.sinh_pos_iff.mpr (by linarith)
  set y : ℝ := (|x₁ - x₂| + 1) / Real.sinh (ρ₀ / 2)
  have hy : 0 < y := by positivity
  let z₁ : ℍ := UpperHalfPlane.mk ⟨x₁, y⟩ hy
  let z₂ : ℍ := UpperHalfPlane.mk ⟨x₂, y⟩ hy
  have hz₁_mem : k • z₁ ∈ (δ₁ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne := by
    rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact hx₁ y hy
  have hz₂_mem : k • z₂ ∈ (δ₂ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne := by
    rw [smul_hyperbolicAxis_eq_range_geodesicLine]; exact hx₂ y hy
  have hge : ρ₀ ≤ dist (k • z₁) (k • z₂) := hsep δ₁ δ₂ hne12 _ hz₁_mem _ hz₂_mem
  rw [dist_smul] at hge
  have hsinh_le : Real.sinh (ρ₀ / 2) ≤ Real.sinh (dist z₁ z₂ / 2) :=
    Real.sinh_le_sinh.mpr (by linarith)
  rw [UpperHalfPlane.sinh_half_dist] at hsinh_le
  have hcdist : dist (z₁ : ℂ) (z₂ : ℂ) = |x₁ - x₂| := by
    rw [Complex.dist_eq]
    have hsub : (z₁ : ℂ) - (z₂ : ℂ) = ((x₁ - x₂ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₁, z₂]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have him : √(z₁.im * z₂.im) = y := by
    change √(y * y) = y; exact Real.sqrt_mul_self hy.le
  rw [hcdist, him] at hsinh_le
  have hle' : Real.sinh (ρ₀ / 2) * (2 * y) ≤ |x₁ - x₂| :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * y)).mp hsinh_le
  have hmul : Real.sinh (ρ₀ / 2) * (2 * y) = 2 * (|x₁ - x₂| + 1) := by
    dsimp [y]; field_simp [hsinh.ne']
  linarith [abs_nonneg (x₁ - x₂)]

/-- A deck translate `δ • hyperbolicAxis g hg γ` lying within bounded hyperbolic distance of
`hyperbolicAxis g hg γ` must coincide with `hyperbolicAxis g hg γ`. -/
theorem eq_axis_of_bounded_dist_axis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne))
    {δ : hyperbolicSurfaceGroup g hg} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ s : ℝ, ∃ t : ℝ,
      dist (geodesicLine ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne) s)
        (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) t) ≤ M) :
    (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
  by_contra hne_ax
  set h := hyperbolicAxisFrame g hg γ hγ hne
  let C : Set ℍ := Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h)) ∪ Set.range (geodesicLine h)
  have hC_lim : closure (cayleyEmbed '' C) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv (h • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
       (onePointCayleyEquiv (h • (∞ : OnePoint ℝ)) : ℂ)} := by
    refine closure_cayleyEmbed_inter_sphere_of_bounded_dist hM ?_ ?_ ?_
    · rintro _ (⟨s, rfl⟩ | ⟨t, rfl⟩)
      · exact hbdd s
      · exact ⟨t, by rw [dist_self]; exact hM⟩
    · exact fun R ↦ ⟨geodesicLine h R, Or.inr ⟨R, rfl⟩, R, le_rfl, by rw [dist_self]; exact hM⟩
    · exact fun R ↦ ⟨geodesicLine h R, Or.inr ⟨R, rfl⟩, R, le_rfl, by rw [dist_self]; exact hM⟩
  have hsub : closure (cayleyEmbed '' Set.range (geodesicLine ((δ : PSL(2, ℝ)) * h))) ∩
        Metric.sphere (0 : ℂ) 1 ⊆
      closure (cayleyEmbed '' C) ∩ Metric.sphere (0 : ℂ) 1 :=
    Set.inter_subset_inter_left _ (closure_mono (Set.image_mono Set.subset_union_left))
  rw [closure_cayleyEmbed_range_geodesicLine_inter_sphere, hC_lim] at hsub
  have h0_mem : (onePointCayleyEquiv (((δ : PSL(2, ℝ)) * h) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) ∈
      ({(onePointCayleyEquiv (h • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
        (onePointCayleyEquiv (h • (∞ : OnePoint ℝ)) : ℂ)} : Set ℂ) :=
    hsub (Set.mem_insert _ _)
  have hinj : Function.Injective (fun p : OnePoint ℝ ↦ (onePointCayleyEquiv p : ℂ)) :=
    Subtype.val_injective.comp onePointCayleyEquiv.injective
  have h0_pt : ((δ : PSL(2, ℝ)) * h) • ((0 : ℝ) : OnePoint ℝ) ∈
      ({(((1 : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) • ((0 : ℝ) : OnePoint ℝ),
        (((1 : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * h) • (∞ : OnePoint ℝ)} :
          Set (OnePoint ℝ)) := by
    rcases h0_mem with h1 | h2
    · left; simpa using hinj h1
    · right; simpa using hinj h2
  have hdisj_ep := disjoint_endpoints_of_disjoint_axis_translates hg hγ hne hdisj (δ₁ := δ)
    (δ₂ := 1) (by simpa using hne_ax)
  exact Set.disjoint_left.mp hdisj_ep (Set.mem_insert _ _) h0_pt

end GeodesicLiftSeparation

/-! ### Section 2: Transverse Geodesic Crossings and Intersection Finiteness -/

section TransverseCrossings

/-- A lifted curve `c : ℝ → ℍ` crosses the deck translates of `hyperbolicAxis g hg γ`
*transversely* if at every parameter `t₀` where `c t₀ ∈ δ • hyperbolicAxis g hg γ`, the normalized
signed horizontal coordinate `t ↦ ((δ * hyperbolicAxisFrame g hg γ)⁻¹ • c t).re` is strictly
monotone (increasing or decreasing) on some open interval `(t₀ - ε, t₀ + ε)`. -/
def IsTransverseToGeodesicLifts {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (c : ℝ → ℍ) : Prop :=
  ∀ (t₀ : ℝ) (δ : hyperbolicSurfaceGroup g hg),
    c t₀ ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne →
    ∃ ε > 0,
      StrictMonoOn (fun t ↦ (((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • c t).re)
        (Set.Ioo (t₀ - ε) (t₀ + ε)) ∨
      StrictAntiOn (fun t ↦ (((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • c t).re)
        (Set.Ioo (t₀ - ε) (t₀ + ε))

/-- Characterization of `IsTransverseToGeodesicLifts`. -/
@[grind =]
theorem isTransverseToGeodesicLifts_iff {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (c : ℝ → ℍ) :
    IsTransverseToGeodesicLifts hg hγ hne c ↔
      ∀ (t₀ : ℝ) (δ : hyperbolicSurfaceGroup g hg),
        c t₀ ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne →
        ∃ ε > 0,
          StrictMonoOn (fun t ↦ (((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • c t).re)
            (Set.Ioo (t₀ - ε) (t₀ + ε)) ∨
          StrictAntiOn (fun t ↦ (((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • c t).re)
            (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
  Iff.rfl

/-- Strict monotone transversality implies passing strictly from one open half-plane of
`δ * hyperbolicAxisFrame g hg γ` to the other across `t₀`. -/
theorem exists_halfPlane_crossing_of_isTransverseToGeodesicLifts {g : ℕ} (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} {hγ : γ ∈ hyperbolicSurfaceGroup g hg} {hne : γ ≠ 1} {c : ℝ → ℍ}
    (htrans : IsTransverseToGeodesicLifts hg hγ hne c) {t₀ : ℝ} {δ : hyperbolicSurfaceGroup g hg}
    (hmem : c t₀ ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γ hγ hne) :
    ∃ ε > 0,
      ((∀ t ∈ Set.Ioo (t₀ - ε) t₀,
          c t ∈ leftHalfPlane ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)) ∧
       (∀ t ∈ Set.Ioo t₀ (t₀ + ε),
          c t ∈ rightHalfPlane ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne))) ∨
      ((∀ t ∈ Set.Ioo (t₀ - ε) t₀,
          c t ∈ rightHalfPlane ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)) ∧
       (∀ t ∈ Set.Ioo t₀ (t₀ + ε),
          c t ∈ leftHalfPlane ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne))) := by
  obtain ⟨ε, hε, hmono⟩ := htrans t₀ δ hmem
  have hre0 : (((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γ hγ hne)⁻¹ • c t₀).re = 0 := by
    rw [smul_hyperbolicAxis_eq_range_geodesicLine] at hmem
    exact (mem_range_geodesicLine_iff _ _).mp hmem
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, ?_⟩
  rcases hmono with hinc | hdec
  · left
    exact ⟨fun t ht ↦ (mem_leftHalfPlane_iff _ _).mpr
        (hre0 ▸ hinc ⟨ht.1, by linarith [ht.2]⟩ ht₀ ht.2),
      fun t ht ↦ (mem_rightHalfPlane_iff _ _).mpr
        (hre0 ▸ hinc ht₀ ⟨by linarith [ht.1], ht.2⟩ ht.1)⟩
  · right
    exact ⟨fun t ht ↦ (mem_rightHalfPlane_iff _ _).mpr
        (hre0 ▸ hdec ⟨ht.1, by linarith [ht.2]⟩ ht₀ ht.2),
      fun t ht ↦ (mem_leftHalfPlane_iff _ _).mpr
        (hre0 ▸ hdec ht₀ ⟨by linarith [ht.1], ht.2⟩ ht.1)⟩

/-- Any equivariant lift `c : C(ℝ, ℍ)` of an injective loop `f : C(Circle, HyperbolicSurface g hg)`
with nontrivial deck element `γ ≠ 1` is injective. -/
theorem injective_equivariant_lift_of_injective_circleMap {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    Function.Injective c := by
  intro t₁ t₂ hct
  have hf : f (Circle.exp (2 * Real.pi * t₁)) = f (Circle.exp (2 * Real.pi * t₂)) := by
    rw [← hproj t₁, ← hproj t₂, hct]
  obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hf_inj hf)
  have hpow : (γ ^ m) • c t₂ = c t₂ := by
    rw [← eq_zpow_smul_of_add_one hper m t₂, ← hm, hct]
  have h1 : γ ^ m = 1 :=
    (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c t₂)) _ hpow
  have hm0 : m = 0 := by
    by_contra hmne
    exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg γ.2 hne hmne (congrArg Subtype.val h1)
  rw [hm, hm0, Int.cast_zero, add_zero]

/-- A curve lifting transversely to the geodesic family of `γ` meets `closedGeodesicSet hg γ`
in finitely many points on the surface. -/
theorem finite_inter_closedGeodesicSet_of_isTransverseToGeodesicLifts {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (htrans : IsTransverseToGeodesicLifts hg γ.2 hne c) :
    (Set.range f ∩ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne).Finite := by
  have hprim := isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
  have hdisj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  obtain ⟨ρ₀, hρ₀, hsep⟩ := exists_pos_dist_between_disjoint_axis_translates hg γ.2 hne hdisj
  set G := closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne
  have hG_cl : IsClosed G :=
    (isSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg γ.2 hne hprim
      hdisj).isCompact.isClosed
  let A : Set ℝ := Set.Icc 0 1 ∩ (hyperbolicSurfaceProj g hg ∘ c) ⁻¹' G
  have hA_comp : IsCompact A :=
    isCompact_Icc.inter_right (hG_cl.preimage
      ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp c.continuous))
  have hisol : ∀ t₀ ∈ A, ∃ ε > 0, ∀ t ∈ A, |t - t₀| < ε → t = t₀ := by
    intro t₀ ⟨_, ht₀G⟩
    have ht₀' : hyperbolicSurfaceProj g hg (c t₀) ∈ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne :=
      ht₀G
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at ht₀'
    obtain ⟨w, hwL, hw_eq⟩ := ht₀'
    obtain ⟨δ₀, hδ₀⟩ := (hyperbolicSurfaceProj_eq_iff g hg (c t₀) w).mp hw_eq.symm
    have hc_mem : c t₀ ∈ (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne :=
      ⟨w, hwL, hδ₀⟩
    obtain ⟨ε₁, hε₁, hcross⟩ :=
      exists_halfPlane_crossing_of_isTransverseToGeodesicLifts hg htrans hc_mem
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.continuous_iff.mp c.continuous t₀ (ρ₀ / 2) (by linarith)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ⟨_, htG⟩ hdist ↦ ?_⟩
    by_contra hne_t
    have hlt1 : |t - t₀| < ε₁ := hdist.trans_le (min_le_left _ _)
    have hlt2 : |t - t₀| < ε₂ := hdist.trans_le (min_le_right _ _)
    have hnot_ax0 : c t ∉ (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
      rw [smul_hyperbolicAxis_eq_range_geodesicLine]
      have hsub : t ∈ Set.Ioo (t₀ - ε₁) t₀ ∨ t ∈ Set.Ioo t₀ (t₀ + ε₁) := by
        rw [abs_lt] at hlt1
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · exact Or.inl ⟨by linarith, hlt⟩
        · exact Or.inr ⟨hgt, by linarith⟩
      rcases hcross with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · rcases hsub with hm | hm
        · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL t hm)
        · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine _) (hR t hm)
      · rcases hsub with hm | hm
        · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine _) (hR t hm)
        · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL t hm)
    have ht' : hyperbolicSurfaceProj g hg (c t) ∈ closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne :=
      htG
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at ht'
    obtain ⟨w', hw'L, hw'_eq⟩ := ht'
    obtain ⟨δ', hδ'⟩ := (hyperbolicSurfaceProj_eq_iff g hg (c t) w').mp hw'_eq.symm
    have hct_mem : c t ∈ (δ' : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne :=
      ⟨w', hw'L, hδ'⟩
    have hne_ax : (δ₀ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne ≠
        (δ' : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := fun heq ↦
      hnot_ax0 (heq ▸ hct_mem)
    have hge := hsep δ₀ δ' hne_ax (c t₀) hc_mem (c t) hct_mem
    have hlt := hball t (by simpa [Real.dist_eq] using hlt2)
    rw [dist_comm] at hlt
    linarith
  choose εf hεf_pos hεf_isol using hisol
  have hA_fin : A.Finite := by
    let cov : A → Set ℝ := fun t ↦ Metric.ball t.1 (εf t.1 t.2)
    obtain ⟨s, hs⟩ := hA_comp.elim_finite_subcover cov (fun _ ↦ isOpen_ball)
      fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hεf_pos t ht)⟩
    have hsub : A ⊆ Subtype.val '' (s : Set A) := by
      intro t ht
      obtain ⟨u, hus, htu⟩ := Set.mem_iUnion₂.mp (hs ht)
      have htu' : |t - u.1| < εf u.1 u.2 := by
        dsimp only [cov] at htu; rwa [Metric.mem_ball, Real.dist_eq] at htu
      have heq : t = u.1 := hεf_isol u.1 u.2 t ht htu'
      exact ⟨u, hus, heq.symm⟩
    exact (s.finite_toSet.image Subtype.val).subset hsub
  have hsub_img : Set.range f ∩ G ⊆ (hyperbolicSurfaceProj g hg ∘ c) '' A := by
    rintro _ ⟨⟨u, rfl⟩, huG⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    set s := θ / (2 * Real.pi)
    set t := s - (⌊s⌋ : ℝ)
    have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
    have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp θ := by
      have hθ : θ = 2 * Real.pi * s := by dsimp [s]; field_simp [h2pi]
      rw [hθ, circleExp2Pi_eq_iff]
      exact ⟨-⌊s⌋, by rw [Int.cast_neg]; change s - (⌊s⌋ : ℝ) = s + -(⌊s⌋ : ℝ); ring⟩
    refine ⟨t, ⟨htI, ?_⟩, ?_⟩
    · change hyperbolicSurfaceProj g hg (c t) ∈ G
      rw [hproj t, hexp]; exact huG
    · change hyperbolicSurfaceProj g hg (c t) = f (Circle.exp θ)
      rw [hproj t, hexp]
  exact (hA_fin.image _).subset hsub_img

end TransverseCrossings

/-! ### Section 3: Quadratic Side-Form Transversality Algebra -/

section QuadraticTransversality

/-- Evaluates `sideForm (A : PSL(2, ℝ))` along upper-half-plane coordinates `Y * (s + I)`. -/
theorem sideForm_mul_add_I_eq (A : SL(2, ℝ)) (Y s : ℝ) :
    sideForm (A : PSL(2, ℝ)) (((Y * s : ℝ) : ℂ) + ((Y : ℝ) : ℂ) * Complex.I) =
      -(A 1 0 * A 1 1) * (s ^ 2 + 1) * Y ^ 2 +
        (A 0 0 * A 1 1 + A 0 1 * A 1 0) * s * Y - A 0 0 * A 0 1 := by
  rw [sideForm_mk, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_add, add_zero]
  ring

/-- Discriminant of `Y ↦ sideForm [A] (Y * (s + I))` equals `s ^ 2 - 4 * a * b * c * d`. -/
theorem disc_sideForm_fixed_slope (A : SL(2, ℝ)) (s : ℝ) :
    ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * s) ^ 2 -
      4 * (-(A 1 0 * A 1 1) * (s ^ 2 + 1)) * (-(A 0 0 * A 0 1)) =
      s ^ 2 - 4 * (A 0 0 * A 0 1 * A 1 0 * A 1 1) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  linear_combination (s ^ 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1)) * hdet

/-- Discriminant of `s ↦ sideForm [A] (Y * (s + I))` equals `Y ^ 2 * (1 - 4 * c^2 * d^2 * Y^2)`. -/
theorem disc_sideForm_fixed_height (A : SL(2, ℝ)) (Y : ℝ) :
    ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * Y) ^ 2 -
      4 * (-(A 1 0 * A 1 1) * Y ^ 2) * (-(A 1 0 * A 1 1) * Y ^ 2 - A 0 0 * A 0 1) =
      Y ^ 2 * (1 - 4 * (A 1 0 * A 1 1) ^ 2 * Y ^ 2) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  linear_combination (Y ^ 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1)) * hdet

/-- Purely algebraic sign-change lemma: a quadratic `a u^2 + b u + c` with nonzero discriminant
strictly changes sign across every root `u₀`. -/
theorem exists_sign_change_of_quad_root_disc_ne_zero {a b c u₀ : ℝ}
    (hroot : a * u₀ ^ 2 + b * u₀ + c = 0) (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    ∃ δ > 0,
      ((∀ u ∈ Set.Ioo (u₀ - δ) u₀, a * u ^ 2 + b * u + c < 0) ∧
       (∀ u ∈ Set.Ioo u₀ (u₀ + δ), 0 < a * u ^ 2 + b * u + c)) ∨
      ((∀ u ∈ Set.Ioo (u₀ - δ) u₀, 0 < a * u ^ 2 + b * u + c) ∧
       (∀ u ∈ Set.Ioo u₀ (u₀ + δ), a * u ^ 2 + b * u + c < 0)) := by
  set d := 2 * a * u₀ + b
  have hd_sq : d ^ 2 = b ^ 2 - 4 * a * c := by
    dsimp [d]; linear_combination 4 * a * hroot
  have hd_ne : d ≠ 0 := fun h0 ↦ hdisc (by rw [← hd_sq, h0]; norm_num)
  have hfac : ∀ u : ℝ, a * u ^ 2 + b * u + c = (u - u₀) * (d + a * (u - u₀)) := fun u ↦ by
    dsimp [d]; linear_combination hroot
  set δ : ℝ := |d| / (2 * (|a| + 1))
  have hδ : 0 < δ := div_pos (abs_pos.mpr hd_ne) (by positivity)
  have ha_bound : ∀ u : ℝ, |u - u₀| < δ → |a * (u - u₀)| < |d| / 2 := fun u hu ↦ by
    rw [abs_mul]
    have h1 : |a| < |a| + 1 := by linarith
    have h2 : |a| * |u - u₀| < (|a| + 1) * δ := by
      nlinarith [abs_nonneg a, abs_nonneg (u - u₀)]
    have h3 : (|a| + 1) * δ = |d| / 2 := by
      dsimp [δ]; field_simp [show (|a| + 1 : ℝ) ≠ 0 by positivity]
    linarith
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · refine ⟨δ, hδ, Or.inr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩⟩
    · rw [hfac u]
      have habs : |u - u₀| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 := (abs_lt.mp (ha_bound u habs)).2
      rw [abs_of_neg hd_neg] at h2
      exact mul_pos_of_neg_of_neg (by linarith [hu.2]) (by linarith)
    · rw [hfac u]
      have habs : |u - u₀| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 := (abs_lt.mp (ha_bound u habs)).2
      rw [abs_of_neg hd_neg] at h2
      exact mul_neg_of_pos_of_neg (by linarith [hu.1]) (by linarith)
  · refine ⟨δ, hδ, Or.inl ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩⟩
    · rw [hfac u]
      have habs : |u - u₀| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h1 := (abs_lt.mp (ha_bound u habs)).1
      rw [abs_of_pos hd_pos] at h1
      exact mul_neg_of_neg_of_pos (by linarith [hu.2]) (by linarith)
    · rw [hfac u]
      have habs : |u - u₀| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h1 := (abs_lt.mp (ha_bound u habs)).1
      rw [abs_of_pos hd_pos] at h1
      exact mul_pos (by linarith [hu.1]) (by linarith)

/-- A rational function `(a u² + b u + c) / (d u² + e u + f)` at a simple root `u₀` of the
numerator with positive denominator is strictly monotone on a neighborhood of `u₀`. -/
theorem exists_strictMono_or_strictAnti_of_quad_div_pos {a b c d e f u₀ : ℝ}
    (hroot : a * u₀ ^ 2 + b * u₀ + c = 0) (hdisc : b ^ 2 - 4 * a * c ≠ 0)
    (hden : 0 < d * u₀ ^ 2 + e * u₀ + f) :
    ∃ δ > 0,
      StrictMonoOn (fun u ↦ (a * u ^ 2 + b * u + c) / (d * u ^ 2 + e * u + f))
        (Set.Ioo (u₀ - δ) (u₀ + δ)) ∨
      StrictAntiOn (fun u ↦ (a * u ^ 2 + b * u + c) / (d * u ^ 2 + e * u + f))
        (Set.Ioo (u₀ - δ) (u₀ + δ)) := by
  let P : ℝ → ℝ := fun u ↦ a * u ^ 2 + b * u + c
  let Q : ℝ → ℝ := fun u ↦ d * u ^ 2 + e * u + f
  let F : ℝ × ℝ → ℝ := fun p ↦
    (a * (p.1 + p.2) + b) * Q p.1 - P p.1 * (d * (p.1 + p.2) + e)
  have hd_ne : 2 * a * u₀ + b ≠ 0 := fun h0 ↦
    hdisc (by linear_combination (2 * a * u₀ + b) * h0 - 4 * a * hroot)
  have hF0 : F (u₀, u₀) = (2 * a * u₀ + b) * Q u₀ := by
    dsimp only [F, P, Q]; rw [hroot]; ring
  have hF0_ne : F (u₀, u₀) ≠ 0 := hF0 ▸ mul_ne_zero hd_ne hden.ne'
  have hQ_cont : Continuous Q := by fun_prop
  have hF_cont : Continuous F := by fun_prop
  obtain ⟨δ₁, hδ₁, hQ_pos⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hQ_cont) u₀ hden
  rcases lt_or_gt_of_ne hF0_ne with hF_neg | hF_pos
  · obtain ⟨δ₂, hδ₂, hF_lt⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hF_cont) (u₀, u₀) hF_neg
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Or.inr fun v₁ hv₁ v₂ hv₂ hlt ↦ ?_⟩
    have hQv₁ : 0 < Q v₁ := hQ_pos (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hv₁.1, min_le_left δ₁ δ₂], by linarith [hv₁.2, min_le_left δ₁ δ₂]⟩))
    have hQv₂ : 0 < Q v₂ := hQ_pos (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hv₂.1, min_le_left δ₁ δ₂], by linarith [hv₂.2, min_le_left δ₁ δ₂]⟩))
    have hFv : F (v₁, v₂) < 0 := hF_lt (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hv₁.1, min_le_right δ₁ δ₂],
                  by linarith [hv₁.2, min_le_right δ₁ δ₂]⟩,
             by rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hv₂.1, min_le_right δ₁ δ₂],
                  by linarith [hv₂.2, min_le_right δ₁ δ₂]⟩⟩))
    have hnum : P v₂ * Q v₁ - P v₁ * Q v₂ = (v₂ - v₁) * F (v₁, v₂) := by
      dsimp only [P, Q, F]; ring
    have hdiff : P v₂ / Q v₂ - P v₁ / Q v₁ = (P v₂ * Q v₁ - P v₁ * Q v₂) / (Q v₁ * Q v₂) := by
      field_simp [hQv₁.ne', hQv₂.ne']
    have hneg : P v₂ / Q v₂ - P v₁ / Q v₁ < 0 := by
      rw [hdiff, hnum]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hFv) (mul_pos hQv₁ hQv₂)
    linarith
  · obtain ⟨δ₂, hδ₂, hF_gt⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hF_cont) (u₀, u₀) hF_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Or.inl fun v₁ hv₁ v₂ hv₂ hlt ↦ ?_⟩
    have hQv₁ : 0 < Q v₁ := hQ_pos (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hv₁.1, min_le_left δ₁ δ₂], by linarith [hv₁.2, min_le_left δ₁ δ₂]⟩))
    have hQv₂ : 0 < Q v₂ := hQ_pos (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hv₂.1, min_le_left δ₁ δ₂], by linarith [hv₂.2, min_le_left δ₁ δ₂]⟩))
    have hFv : 0 < F (v₁, v₂) := hF_gt (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hv₁.1, min_le_right δ₁ δ₂],
                  by linarith [hv₁.2, min_le_right δ₁ δ₂]⟩,
             by rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hv₂.1, min_le_right δ₁ δ₂],
                  by linarith [hv₂.2, min_le_right δ₁ δ₂]⟩⟩))
    have hnum : P v₂ * Q v₁ - P v₁ * Q v₂ = (v₂ - v₁) * F (v₁, v₂) := by
      dsimp only [P, Q, F]; ring
    have hdiff : P v₂ / Q v₂ - P v₁ / Q v₁ = (P v₂ * Q v₁ - P v₁ * Q v₂) / (Q v₁ * Q v₂) := by
      field_simp [hQv₁.ne', hQv₂.ne']
    have hpos : 0 < P v₂ / Q v₂ - P v₁ / Q v₁ := by
      rw [hdiff, hnum]
      exact div_pos (mul_pos (by linarith) hFv) (mul_pos hQv₁ hQv₂)
    linarith

/-- A quadratic `a u^2 + b u + c` with nonzero discriminant has finitely many real roots. -/
theorem finite_roots_of_quad_disc_ne_zero {a b c : ℝ} (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    ({u : ℝ | a * u ^ 2 + b * u + c = 0}).Finite := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h ↦ hdisc (by simp [h])
    refine (Set.finite_singleton (-c / b)).subset fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq, zero_mul, zero_add] at hu
    simp only [Set.mem_singleton_iff]
    field_simp [hb]; linarith
  · refine ((Set.finite_singleton ((-b + √(b ^ 2 - 4 * a * c)) / (2 * a))).union
      (Set.finite_singleton ((-b - √(b ^ 2 - 4 * a * c)) / (2 * a)))).subset fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu
    have hsq : (2 * a * u + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * hu
    have hnn : 0 ≤ b ^ 2 - 4 * a * c := hsq ▸ sq_nonneg _
    have hsq' : (2 * a * u + b) ^ 2 = (√(b ^ 2 - 4 * a * c)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hnn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
    · left; simp only [Set.mem_singleton_iff]; field_simp [ha]; linarith
    · right; simp only [Set.mem_singleton_iff]; field_simp [ha]; linarith

end QuadraticTransversality

/-! ### Section 4: Annular-Cover Complex Chart, Winding Degree, and Isotopy Transport -/

section AnnularCoverChart

/-- Exponential polar homeomorphism `Circle × ℝ ≃ₜ {z : ℂ | z ≠ 0}`, `(u, r) ↦ exp r • u`. -/
def polarCylinderHomeo : Circle × ℝ ≃ₜ ({z : ℂ | z ≠ 0} : Set ℂ) where
  toFun p := ⟨Real.exp p.2 • (p.1 : ℂ), norm_pos_iff.mp (by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]
    exact Real.exp_pos _)⟩
  invFun z :=
    (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]⟩,
     Real.log ‖(z : ℂ)‖)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖Real.exp p.2 • (p.1 : ℂ)‖⁻¹ • (Real.exp p.2 • (p.1 : ℂ)) = (p.1 : ℂ)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one,
        smul_smul, inv_mul_cancel₀ (Real.exp_pos p.2).ne', one_smul]
    · change Real.log ‖Real.exp p.2 • (p.1 : ℂ)‖ = p.2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one,
        Real.log_exp]
  right_inv z := Subtype.ext <| by
    change Real.exp (Real.log ‖(z : ℂ)‖) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = (z : ℂ)
    rw [Real.exp_log (norm_pos_iff.mpr z.2), smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.2), one_smul]
  continuous_toFun :=
    ((Real.continuous_exp.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  continuous_invFun :=
    (((continuous_norm.comp continuous_subtype_val).inv₀
      (fun z ↦ norm_ne_zero_iff.mpr z.2)).smul continuous_subtype_val).subtype_mk (fun z ↦ by
        simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
          mem_sphere_zero_iff_norm]
        change ‖‖(z : ℂ)‖⁻¹ • (z : ℂ)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)])
      |>.prodMk ((continuous_norm.comp continuous_subtype_val).log
        fun z ↦ norm_ne_zero_iff.mpr z.2)

/-- Explicit homeomorphism `AnnularCover hg γ hγ hne ≃ₜ {z : ℂ | z ≠ 0}` sending the lifted axis
`hyperbolicAxis g hg γ` onto the unit circle `Metric.sphere (0 : ℂ) 1`. -/
def annularCoverToComplZero {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    AnnularCover hg γ hγ hne ≃ₜ ({z : ℂ | z ≠ 0} : Set ℂ) :=
  (annularCoverHomeo hg γ hγ hne).trans polarCylinderHomeo

@[simp] theorem coe_annularCoverToComplZero_quot {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (z : ℍ) :
    let h := hyperbolicAxisFrame g hg γ hγ hne
    let ℓ := hyperbolicTranslationLength g hg γ hγ hne
    (annularCoverToComplZero hg γ hγ hne (annularCoverQuot hg γ hγ hne z) : ℂ) =
      Real.exp ((h⁻¹ • z).re / (h⁻¹ • z).im) •
        (Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • z).im / ℓ)) : ℂ) := by
  dsimp only [annularCoverToComplZero, Homeomorph.trans_apply]
  rw [annularCoverHomeo_apply_quot]
  rfl

theorem norm_annularCoverToComplZero_quot {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (z : ℍ) :
    let h := hyperbolicAxisFrame g hg γ hγ hne
    ‖(annularCoverToComplZero hg γ hγ hne (annularCoverQuot hg γ hγ hne z) : ℂ)‖ =
      Real.exp ((h⁻¹ • z).re / (h⁻¹ • z).im) := by
  dsimp only
  rw [coe_annularCoverToComplZero_quot, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Circle.norm_coe, mul_one]

/-- Under `annularCoverToComplZero`, the lifted geodesic axis maps to `Metric.sphere (0 : ℂ) 1`. -/
theorem annularCoverToComplZero_image_axis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    (fun z : ℍ ↦ (annularCoverToComplZero hg γ hγ hne (annularCoverQuot hg γ hγ hne z) : ℂ)) ''
        hyperbolicAxis g hg γ hγ hne =
      Metric.sphere (0 : ℂ) 1 := by
  have heq : (fun z : ℍ ↦
        (annularCoverToComplZero hg γ hγ hne (annularCoverQuot hg γ hγ hne z) : ℂ)) ''
      hyperbolicAxis g hg γ hγ hne =
      (fun p : Circle × ℝ ↦ (polarCylinderHomeo p : ℂ)) '' (annularCoverHomeo hg γ hγ hne ''
        (annularCoverQuot hg γ hγ hne '' hyperbolicAxis g hg γ hγ hne)) := by
    ext w; simp only [Set.mem_image, annularCoverToComplZero, Homeomorph.trans_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z),
        ⟨annularCoverQuot hg γ hγ hne z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [heq, annularCoverHomeo_image_axis hg hγ hne]
  ext w; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
    mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨u, r⟩, rfl, rfl⟩
    change ‖Real.exp 0 • (u : ℂ)‖ = 1
    rw [Real.exp_zero, one_smul, Circle.norm_coe]
  · intro hw
    refine ⟨(⟨w, by simpa [Submonoid.unitSphere] using hw⟩, 0), rfl, ?_⟩
    change Real.exp 0 • w = w
    rw [Real.exp_zero, one_smul]

/-- For an injective loop `f : C(Circle, HyperbolicSurface g hg)` with `γ`-equivariant lift
`c : C(ℝ, ℍ)` (`γ ≠ 1`), its image in `ℂ \ {0}` via `annularCoverToComplZero` is a Jordan curve
enclosing `0`. -/
theorem isJordanCurve_and_zero_mem_jordanInside_of_equivariant_lift {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    let Γ : Set ℂ :=
      (fun z : ℍ ↦
        (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
          (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne z) : ℂ)) '' Set.range c
    IsJordanCurve Γ ∧ (0 : ℂ) ∈ jordanInside Γ := by
  intro Γ
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_per : ∀ t : ℝ, q (c (t + 1)) = q (c t) := fun t ↦ by
    rw [hper t]
    exact Quotient.sound ⟨⟨γ, Subgroup.mem_zpowers γ⟩, rfl⟩
  let ft : C(Circle, AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne) :=
    descendPeriodicCircle (fun t ↦ q (c t)) (hq_cont.comp c.continuous) hq_per
  have hft_proj : ∀ u : Circle, pA (ft u) = f u := fun u ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
    dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
    exact hproj _
  have hft_inj : Function.Injective ft := fun u₁ u₂ hu ↦
    hf_inj (by rw [← hft_proj u₁, ← hft_proj u₂, hu])
  let gC : C(Circle, ℂ) :=
    ⟨fun u ↦ (e (ft u) : ℂ), continuous_subtype_val.comp (e.continuous.comp ft.continuous)⟩
  have hgC_inj : Function.Injective gC :=
    Subtype.val_injective.comp (e.injective.comp hft_inj)
  have hgC_rg : Set.range gC = Γ := by
    ext w; simp only [Set.mem_range, Set.mem_image, Γ, gC, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set t := θ / (2 * Real.pi)
      have hθ : θ = 2 * Real.pi * t := by dsimp [t]; field_simp [h2pi]
      refine ⟨c t, ⟨t, rfl⟩, ?_⟩
      rw [hθ]; dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
      dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
  have hJ : IsJordanCurve Γ := by
    rw [isJordanCurve_iff, ← hgC_rg]
    let eqv : Circle ≃ Set.range gC := Equiv.ofInjective gC hgC_inj
    have heqv_cont : Continuous eqv := gC.continuous.subtype_mk (fun u ↦ Set.mem_range_self u)
    exact ⟨heqv_cont.homeoOfEquivCompactToT2.symm⟩
  refine ⟨hJ, ?_⟩
  let γP : Path (gC 1) (gC 1) :=
    { toFun := fun t ↦ gC (Circle.exp (2 * Real.pi * (t : ℝ)))
      continuous_toFun := gC.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))
      source' := by simp
      target' := by simp }
  have hγP_rg : Set.range γP = Γ := by
    rw [← hgC_rg]; ext w; simp only [Set.mem_range, γP, Path.coe_mk_mk]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      set s := θ / (2 * Real.pi)
      set t := s - (⌊s⌋ : ℝ)
      have htI : t ∈ I := ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
      refine ⟨⟨t, htI⟩, congrArg gC ?_⟩
      have hθ : θ = 2 * Real.pi * s := by dsimp [s]; field_simp [h2pi]
      rw [hθ, circleExp2Pi_eq_iff]
      exact ⟨-⌊s⌋, by rw [Int.cast_neg]; change s - (⌊s⌋ : ℝ) = s + -(⌊s⌋ : ℝ); ring⟩
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  let θ : I → ℝ := fun t ↦ 2 * Real.pi * (Real.log (h⁻¹ • c (t : ℝ)).im / ℓ)
  have hθ_cont : Continuous θ := by
    have him : Continuous (fun t : I ↦ (h⁻¹ • c (t : ℝ)).im) :=
      Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul h⁻¹).comp (c.continuous.comp continuous_subtype_val)))
    have hlog : Continuous (fun t : I ↦ Real.log (h⁻¹ • c (t : ℝ)).im) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (Real.continuousAt_log (h⁻¹ • c (t : ℝ)).im_pos.ne').comp (f := fun s : I ↦
          (h⁻¹ • c (s : ℝ)).im) him.continuousAt
    exact continuous_const.mul (hlog.div_const ℓ)
  have hθ_diff : θ 1 - θ 0 = (1 : ℤ) * (2 * Real.pi) := by
    have hact : h⁻¹ • c 1 = (h⁻¹ * (γ : PSL(2, ℝ)) * h) • (h⁻¹ • c 0) := by
      have h1 := hper 0; rw [zero_add] at h1; rw [h1]
      change h⁻¹ • ((γ : PSL(2, ℝ)) • c 0) = _
      simp [mul_smul, smul_inv_smul]
    have him1 : (h⁻¹ • c 1).im = Real.exp ℓ * (h⁻¹ • c 0).im := by
      have hcoe := coe_conj_zpow_smul_hyperbolicAxisFrame hg γ.2 hne 1 (h⁻¹ • c 0)
      simp only [zpow_one, Int.cast_one, one_mul] at hcoe
      rw [hact, UpperHalfPlane.im, hcoe, Complex.im_ofReal_mul]; rfl
    dsimp only [θ, Set.Icc.coe_one, Set.Icc.coe_zero]
    rw [him1, Real.log_mul (Real.exp_ne_zero _) (h⁻¹ • c 0).im_pos.ne', Real.log_exp]
    field_simp [hℓ.ne']; ring
  let uP : Path (Circle.exp (θ 0)) (Circle.exp (θ 0)) :=
    { toFun := fun t ↦ Circle.exp (θ t)
      continuous_toFun := Circle.exp.continuous.comp hθ_cont
      source' := rfl
      target' := by
        rw [Circle.exp_eq_exp]
        exact ⟨1, by linarith [hθ_diff]⟩ }
  have hdeg : Circle.degree uP = 1 :=
    Circle.degree_eq_of_sub_eq uP hθ_cont (fun _ ↦ rfl) hθ_diff
  have hγP_val : ∀ t : I, γP t = (e (q (c (t : ℝ))) : ℂ) := fun t ↦ by
    change (e (ft (Circle.exp (2 * Real.pi * (t : ℝ)))) : ℂ) = _
    dsimp [ft]; rw [descendPeriodicCircle_apply_exp]
  rw [← hγP_rg]
  refine mem_jordanInside_of_degree_ne_zero γP (hγP_rg ▸ hJ)
    (fun t ↦ hγP_val t ▸ (e (q (c (t : ℝ)))).2) uP (fun t ↦ ?_) (by rw [hdeg]; norm_num)
  rw [hγP_val t, norm_annularCoverToComplZero_quot, coe_annularCoverToComplZero_quot]
  have hexp_ne : ((Real.exp ((h⁻¹ • c (t : ℝ)).re / (h⁻¹ • c (t : ℝ)).im) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero _
  change (Circle.exp (θ t) : ℂ) =
    (((Real.exp _ : ℝ) : ℂ) * (Circle.exp (θ t) : ℂ)) / ((Real.exp _ : ℝ) : ℂ)
  rw [mul_div_cancel_left₀ _ hexp_ne]

/-- Push a compactly supported ambient isotopy of `ℂ` inside an open injectivity chart
`W_A ⊆ AnnularCover` down to `HyperbolicSurface g hg` and simultaneously track the lifted
`γ`-equivariant curve in `ℍ`. -/
theorem exists_surface_ambientIsotopy_of_annularCover_complex {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    {W_A : Set (AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne)}
    (hW_open : IsOpen W_A)
    (hW_inj : Set.InjOn (annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne) W_A)
    {K_ℂ : Set ℂ} (hK_comp : IsCompact K_ℂ)
    (hK_sub : K_ℂ ⊆ Subtype.val '' (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne '' W_A))
    (Φ_ℂ : AmbientIsotopy ℂ)
    (hsupp : ∀ (t : I) (z : ℂ), z ∉ K_ℂ → Φ_ℂ.toContinuousMap (t, z) = z) :
    ∃ Φ_S : AmbientIsotopy (HyperbolicSurface g hg),
      (∀ (t : I) (a : AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne), a ∈ W_A →
        ∃ (ha : Φ_ℂ.toContinuousMap (t, (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne a : ℂ))
            ≠ 0),
        Φ_S.toContinuousMap (t, annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne a) =
          annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
            ((annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne).symm
              ⟨Φ_ℂ.toContinuousMap (t, (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne a : ℂ)),
                ha⟩)) ∧
      (∀ {f : C(Circle, HyperbolicSurface g hg)} {c : C(ℝ, ℍ)},
        (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) →
        (∀ t : ℝ, c (t + 1) = γ • c t) →
        (∀ t : ℝ, annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c t) ∈ W_A) →
        ∃ c' : C(ℝ, ℍ),
          (∀ t : ℝ, hyperbolicSurfaceProj g hg (c' t) =
            Φ_S.finalHomeomorph (f (Circle.exp (2 * Real.pi * t)))) ∧
          (∀ t : ℝ, c' (t + 1) = γ • c' t) ∧
          (∀ t : ℝ,
            (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
              (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c' t)) : ℂ) =
            Φ_ℂ.finalHomeomorph
              (annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
                (annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne (c t)) : ℂ))) := by
  classical
  let e := annularCoverToComplZero hg (γ : PSL(2, ℝ)) γ.2 hne
  let pA := annularCoverProj hg (γ : PSL(2, ℝ)) γ.2 hne
  let q := annularCoverQuot hg (γ : PSL(2, ℝ)) γ.2 hne
  let U : Set ℂ := Subtype.val '' (e '' W_A)
  have hU_open : IsOpen U :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ hW_open)
  have hU_ne0 : ∀ z ∈ U, z ≠ 0 := by
    rintro _ ⟨w, -, rfl⟩; exact w.2
  let pC : ℂ → HyperbolicSurface g hg := fun z ↦
    if hz : z ≠ 0 then pA (e.symm ⟨z, hz⟩) else hyperbolicSurfaceProj g hg (geodesicLine 1 0)
  have hpC_openEmb : Topology.IsOpenEmbedding (U.domRestrict pC) := by
    have hpA_oe : Topology.IsOpenEmbedding (W_A.domRestrict pA) :=
      isOpenEmbedding_restrict_of_isLocalHomeomorph_injOn
        (isCoveringMap_annularCoverProj hg γ.2 hne).isLocalHomeomorph hW_open hW_inj
    let eUW : U ≃ₜ W_A :=
      { toFun := fun z ↦ ⟨e.symm ⟨z.1, hU_ne0 z.1 z.2⟩, by
          obtain ⟨w, ⟨a, ha, hwa⟩, hzw⟩ := z.2
          have : (⟨z.1, hU_ne0 z.1 z.2⟩ : {w : ℂ | w ≠ 0}) = e a :=
            Subtype.ext (hzw.symm.trans (congrArg Subtype.val hwa.symm))
          rw [this, e.symm_apply_apply]; exact ha⟩
        invFun := fun a ↦ ⟨(e a.1 : ℂ), ⟨e a.1, ⟨a.1, a.2, rfl⟩, rfl⟩⟩
        left_inv := fun z ↦ Subtype.ext <| by
          change (e (e.symm ⟨z.1, hU_ne0 z.1 z.2⟩) : ℂ) = z.1
          exact congrArg Subtype.val (e.apply_symm_apply _)
        right_inv := fun a ↦ Subtype.ext <| by
          change e.symm (e a.1) = a.1; exact e.symm_apply_apply _
        continuous_toFun :=
          continuous_induced_rng.mpr (e.symm.continuous.comp
            (continuous_induced_rng.mpr continuous_subtype_val))
        continuous_invFun :=
          continuous_induced_rng.mpr
            ((continuous_subtype_val (p := fun z : ℂ ↦ z ≠ 0)).comp
              (e.continuous.comp continuous_subtype_val)) }
    have hcomp : U.domRestrict pC = (W_A.domRestrict pA) ∘ eUW := by
      ext z; change pC z.1 = pA (e.symm ⟨z.1, hU_ne0 z.1 z.2⟩)
      dsimp only [pC]; split_ifs with hz
      · rfl
      · exact absurd (hU_ne0 z.1 z.2) hz
    rw [hcomp]
    exact hpA_oe.comp eUW.isOpenEmbedding
  let Φ_S := pushAmbientIsotopyOn hU_open hpC_openEmb hK_comp hK_sub Φ_ℂ hsupp
  have hΦℂ_mem_U : ∀ (t : I) (z : ℂ), z ∈ U → Φ_ℂ.toContinuousMap (t, z) ∈ U := by
    intro t z hzU
    by_cases hzK : z ∈ K_ℂ
    · refine hK_sub ?_
      by_contra hnot
      have h1 := hsupp t (Φ_ℂ.toContinuousMap (t, z)) hnot
      have h2 : Φ_ℂ.homeomorph t (Φ_ℂ.toContinuousMap (t, z)) = Φ_ℂ.homeomorph t z := by
        simp only [AmbientIsotopy.homeomorph_apply, h1]
      exact hnot (((Φ_ℂ.homeomorph t).injective h2).symm ▸ hzK)
    · rw [hsupp t z hzK]; exact hzU
  have hact : ∀ (t : I) (a : AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne), a ∈ W_A →
      ∃ (ha : Φ_ℂ.toContinuousMap (t, (e a : ℂ)) ≠ 0),
        Φ_S.toContinuousMap (t, pA a) = pA (e.symm ⟨Φ_ℂ.toContinuousMap (t, (e a : ℂ)), ha⟩) := by
    intro t a haW
    have hzU : (e a : ℂ) ∈ U := ⟨e a, ⟨a, haW, rfl⟩, rfl⟩
    have hne0 : Φ_ℂ.toContinuousMap (t, (e a : ℂ)) ≠ 0 := hU_ne0 _ (hΦℂ_mem_U t _ hzU)
    refine ⟨hne0, ?_⟩
    have hp : pC (e a : ℂ) = pA a := by
      dsimp only [pC]; split_ifs with hz
      · rw [Subtype.coe_eta, e.symm_apply_apply]
      · exact absurd (e a).2 hz
    rw [← hp]
    have hpush := pushAmbientIsotopyOn_apply_of_mem hU_open hpC_openEmb hK_comp hK_sub Φ_ℂ hsupp
      t hzU
    change Φ_S.toContinuousMap (t, pC (e a : ℂ)) = pC (Φ_ℂ.toContinuousMap (t, (e a : ℂ))) at hpush
    rw [hpush]; dsimp only [pC]; split_ifs
    rfl
  refine ⟨Φ_S, hact, ?_⟩
  intro f c hproj hper hcW
  let H : C(I × Circle, HyperbolicSurface g hg) :=
    ⟨fun p ↦ Φ_S.toContinuousMap (p.1, f p.2),
      Φ_S.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  have hz0 : hyperbolicSurfaceProj g hg (c 0) = H (0, 1) := by
    change hyperbolicSurfaceProj g hg (c 0) = Φ_S.toContinuousMap (0, f 1)
    rw [Φ_S.map_zero_left]
    simpa [mul_zero] using hproj 0
  obtain ⟨Ht, δ, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg H hz0
  have hHt0 : ∀ t : ℝ, Ht (0, t) = c t := fun t ↦ by
    have hcomp : hyperbolicSurfaceProj g hg ∘ (fun s ↦ Ht (0, s)) =
        hyperbolicSurfaceProj g hg ∘ c := by
      ext s; simp only [Function.comp_apply, hHp, hproj]
      change Φ_S.toContinuousMap (0, f _) = _
      exact Φ_S.map_zero_left _
    exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c.continuous hcomp 0 hH0) t
  have hδ : δ = γ := by
    have h1 : δ • c 0 = γ • c 0 := by
      rw [← hper 0, zero_add, ← hHt0 1, ← hHt0 0, ← hHper 0 0, zero_add]
    have h2 : (γ⁻¹ * δ) • c 0 = c 0 := by rw [mul_smul, h1, inv_smul_smul]
    have h3 : γ⁻¹ * δ = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c 0)) _ h2
    exact (inv_mul_eq_one.mp h3).symm
  let c' : C(ℝ, ℍ) :=
    ⟨fun t ↦ Ht (1, t), Ht.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨c', fun t ↦ by
      simpa [c', H, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hHp 1 t,
    fun t ↦ by simpa [c', hδ] using hHper 1 t, fun t ↦ ?_⟩
  let lift1 : I × ℝ → AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne := fun p ↦ q (Ht p)
  let lift2 : I × ℝ → AnnularCover hg (γ : PSL(2, ℝ)) γ.2 hne := fun p ↦
    e.symm ⟨Φ_ℂ.toContinuousMap (p.1, (e (q (c p.2)) : ℂ)),
      hU_ne0 _ (hΦℂ_mem_U p.1 _ ⟨e (q (c p.2)), ⟨q (c p.2), hcW p.2, rfl⟩, rfl⟩)⟩
  have hlift1_cont : Continuous lift1 := continuous_quot_mk.comp Ht.continuous
  have hlift2_cont : Continuous lift2 :=
    e.symm.continuous.comp (continuous_induced_rng.mpr (Φ_ℂ.toContinuousMap.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (e.continuous.comp (continuous_quot_mk.comp (c.continuous.comp continuous_snd)))))))
  have hcomp_lift : pA ∘ lift1 = pA ∘ lift2 := by
    ext ⟨s, r⟩
    simp only [Function.comp_apply, lift1, lift2]
    change hyperbolicSurfaceProj g hg (Ht (s, r)) = _
    rw [hHp s r]
    change Φ_S.toContinuousMap (s, f (Circle.exp (2 * Real.pi * r))) = _
    rw [← hproj r]
    obtain ⟨ha, heq⟩ := hact s (q (c r)) (hcW r)
    exact heq
  have h0_eq : lift1 (0, 0) = lift2 (0, 0) := by
    dsimp only [lift1, lift2]
    rw [hH0]
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (Φ_ℂ.map_zero_left _).symm
  have hlift_eq := congrFun ((isCoveringMap_annularCoverProj hg γ.2 hne).eq_of_comp_eq
    hlift1_cont hlift2_cont hcomp_lift (0, 0) h0_eq) (1, t)
  have hval := congrArg (fun a ↦ (e a : ℂ)) hlift_eq
  change (e (q (c' t)) : ℂ) = (e (lift2 (1, t)) : ℂ) at hval
  change (e (q (c' t)) : ℂ) = Φ_ℂ.finalHomeomorph (e (q (c t)) : ℂ)
  rw [hval, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
  exact congrArg Subtype.val (e.apply_symm_apply _)

end AnnularCoverChart

end TopologicalSpace
