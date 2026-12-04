module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalAtlasExt

/-!
# Arbitrary-Horizon Canonical Linear Neumann Solver on the Smooth Cylinder

This module establishes arbitrary-horizon canonical linear Neumann IBVP solvability on the smooth
infinite cylinder `cylDomain Ω = ℝ × Ω` (`n ≥ 2`) by gluing canonical `reconstructAtlas`
short-time solutions across uniform steps `δ₀` via `glueParabolicC2`.

## Main declarations

* `TauCeti.PDE.restrictHolderL`, `TauCeti.PDE.restrictHolderL_def`,
  `TauCeti.PDE.restrictHolderL_apply`, `TauCeti.PDE.norm_restrictHolderL_le_one`: continuous
  linear restriction of `HolderSpace` maps to subslabs, with definitional unfolding, pointwise
  evaluation normal form, and unit operator-norm bound.
* `TauCeti.PDE.cylParabolicOpL_restrictL`: commutation of `cylParabolicOpL` with slab restriction
  `restrictL`.
* `TauCeti.PDE.exists_cylNeumann_sol`: arbitrary-horizon existence of a canonical
  (`reconstructAtlas`-fixed) `ParabolicC2HolderSpace (1 / 2)` solution of the linear cylindrical
  Neumann IBVP on `closure (cylDomain Ω) × [a, b]`.
* `TauCeti.PDE.norm_spatialTrace_le_of_reconstructAtlas_eq_on_closure`: uniform atlas-dependent
  spatial-trace norm control for canonical `reconstructAtlas`-fixed functions matching a
  Neumann-compatible profile on `closure (cylDomain Ω)`.
-/

public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped NNReal ContDiff BoundedContinuousFunction Laplacian

namespace TauCeti.PDE

section LinearNeumannIBVP

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Restriction of a `HolderSpace` map on `slab a b` to a subslab `slab a' b'`. -/
def restrictHolderL {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    HolderSpace α (slab (E := E) a b) F →L[ℝ] HolderSpace α (slab (E := E) a' b') F :=
  HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (slab_subset_slab (E := E) ha hb))

/-- Definitional unfolding of `restrictHolderL` as `HolderSpace.compLipschitzL` along the slab
inclusion. -/
theorem restrictHolderL_def {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    restrictHolderL (α := α) (E := E) (F := F) ha hb =
      HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (slab_subset_slab (E := E) ha hb)) := by
  rw [restrictHolderL]

/-- Pointwise evaluation of the subslab restriction `restrictHolderL ha hb f` at `p`. -/
@[simp]
theorem restrictHolderL_apply {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (f : HolderSpace α (slab (E := E) a b) F) (p : slab (E := E) a' b') :
    restrictHolderL ha hb f p = f (inclusion (slab_subset_slab ha hb) p) := by
  simp [restrictHolderL]

/-- The subslab restriction operator `restrictHolderL ha hb` has operator norm at most `1`. -/
theorem norm_restrictHolderL_le_one {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    ‖restrictHolderL (α := α) (E := E) (F := F) ha hb‖ ≤ 1 :=
  HolderSpace.norm_compLipschitzL_le_one
    (LipschitzWith.inclusion (slab_subset_slab (E := E) ha hb))

/-- `cylParabolicOpL` commutes with slab restriction `restrictL`. -/
theorem cylParabolicOpL_restrictL (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) {a b a' b' : ℝ} {hab : a < b}
    (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a' b') :
    cylParabolicOpL hn A (hasLocalizedCylDrift_iff.mp hk).2.1
        (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        Λ hab' (restrictL ha hb hab' u) p =
      cylParabolicOpL hn A (hasLocalizedCylDrift_iff.mp hk).2.1
        (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        Λ hab u (inclusion (slab_subset_slab ha hb) p) := by
  rw [cylParabolicOpL_eq_euclidean, cylParabolicOpL_eq_euclidean,
    euclideanParabolicOperatorL_apply, euclideanParabolicOperatorL_apply]
  simp only [timeDerivL_restrictL, spatialFDerivL_restrictL, spatialSecondFDerivL_restrictL,
    restrictL_apply, HolderSpace.const_apply, cylDriftField_apply]

private lemma restrictL_glueParabolicC2_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (u₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
    (hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    restrictL le_rfl hbc.le hab (glueParabolicC2 hab hbc u₁ u₂ hval hdt) = u₁ := by
  ext p
  rw [restrictL_apply]
  have h1 : inclusion (slab_subset_slab le_rfl hbc.le) p =
      slabMk (p : ParabolicSpaceTime _).space
        ⟨(slabTime p : ℝ), (slabTime p).2.1, (slabTime p).2.2.trans hbc.le⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk])
      (by simp [time_slabMk, coe_slabTime]))
  rw [h1, glueParabolicC2_apply_left hab hbc u₁ u₂ hval hdt, slabMk_space_slabTime]

private lemma restrictL_glueParabolicC2_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (u₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
    (hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    restrictL hab.le le_rfl hbc (glueParabolicC2 hab hbc u₁ u₂ hval hdt) = u₂ := by
  ext p
  rw [restrictL_apply]
  have h1 : inclusion (slab_subset_slab hab.le le_rfl) p =
      slabMk (p : ParabolicSpaceTime _).space
        ⟨(slabTime p : ℝ), hab.le.trans (slabTime p).2.1, (slabTime p).2.2⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk])
      (by simp [time_slabMk, coe_slabTime]))
  rw [h1, glueParabolicC2_apply_right hab hbc u₁ u₂ hval hdt, slabMk_space_slabTime]

private lemma cylNeumann_step_glue (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a c) ℝ)
    (u₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (u₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hbc)
    (hu₁_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u₁ (slabMk x t)))
    (hu₂_neu : ∀ t : Icc b c, HasHomogLateralNeumann Ω (fun x ↦ u₂ (slabMk x t)))
    (hrec₁ : reconstructAtlas hn A u₁ hu₁_neu = u₁)
    (hrec₂ : reconstructAtlas hn A u₂ hu₂_neu = u₂)
    (hpde₁ : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            Λ hab u₁ p =
          restrictHolderL le_rfl hbc.le f p)
    (hpde₂ : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) b c,
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            Λ hbc u₂ p =
          restrictHolderL hab.le le_rfl f p)
    (hseam : ∀ x ∈ closure (cylDomain Ω),
      u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
        u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (hab.trans hbc),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a c,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            Λ (hab.trans hbc) u p = f p) ∧
      (∀ x, u (slabMk x ⟨a, left_mem_Icc.mpr (hab.trans hbc).le⟩) =
        u₁ (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩)) ∧
      ∃ hu_neu : ∀ t : Icc a c, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)),
        reconstructAtlas hn A u hu_neu = u := by
  have hn0 : 0 < n := by omega
  have hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := fun x ↦ by
    rw [← hrec₁, ← hrec₂]
    exact reconstructAtlas_eq_at_seam hn A u₁ u₂ hu₁_neu hu₂_neu hseam x
  have hdt_cl : ∀ x ∈ closure (cylDomain Ω),
      timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
        timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := fun x hx ↦ by
    have hp1 := hpde₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) (by simpa [space_slabMk] using hx)
    have hp2 := hpde₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) (by simpa [space_slabMk] using hx)
    have hf_eq : restrictHolderL le_rfl hbc.le f (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
        restrictHolderL hab.le le_rfl f (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := by
      rw [restrictHolderL_apply, restrictHolderL_apply]
      congr 1
      exact Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [time_slabMk]))
    have hfun : (fun y ↦ u₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩)) =
        fun y ↦ u₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩) := funext hval
    rw [cylParabolicOpL_apply, space_slabMk, slabTime_slabMk] at hp1
    rw [cylParabolicOpL_apply, space_slabMk, slabTime_slabMk] at hp2
    rw [hfun, hval x] at hp1
    linarith
  have hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := fun x ↦ by
    rw [← hrec₁, ← hrec₂]
    exact timeDerivL_reconstructAtlas_eq_at_seam hn A u₁ u₂ hu₁_neu hu₂_neu hdt_cl x
  let u := glueParabolicC2 hab hbc u₁ u₂ hval hdt
  have hresL : restrictL le_rfl hbc.le hab u = u₁ :=
    restrictL_glueParabolicC2_left hab hbc u₁ u₂ hval hdt
  have hresR : restrictL hab.le le_rfl hbc u = u₂ :=
    restrictL_glueParabolicC2_right hab hbc u₁ u₂ hval hdt
  have hu_neu : ∀ t : Icc a c, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)) := fun t ↦ by
    by_cases htb : (t : ℝ) ≤ b
    · have hEq : (fun x ↦ u (slabMk x t)) = fun x ↦ u₁ (slabMk x ⟨t, t.2.1, htb⟩) :=
        funext fun x ↦ glueParabolicC2_apply_left hab hbc u₁ u₂ hval hdt x ⟨t, t.2.1, htb⟩
      rw [hEq]; exact hu₁_neu ⟨t, t.2.1, htb⟩
    · have hbt : b ≤ (t : ℝ) := le_of_not_ge htb
      have hEq : (fun x ↦ u (slabMk x t)) = fun x ↦ u₂ (slabMk x ⟨t, hbt, t.2.2⟩) :=
        funext fun x ↦ glueParabolicC2_apply_right hab hbc u₁ u₂ hval hdt x ⟨t, hbt, t.2.2⟩
      rw [hEq]; exact hu₂_neu ⟨t, hbt, t.2.2⟩
  refine ⟨u, ?_, ?_, hu_neu, ?_⟩
  · intro p hp
    by_cases htb : (slabTime p : ℝ) ≤ b
    · let p₁ : slab (E := EuclideanSpace ℝ (Fin n)) a b :=
        slabMk (p : ParabolicSpaceTime _).space ⟨slabTime p, (slabTime p).2.1, htb⟩
      have hinc : inclusion (slab_subset_slab le_rfl hbc.le) p₁ = p :=
        Subtype.ext (ParabolicSpaceTime.ext (by simp [p₁, space_slabMk])
          (by simp [p₁, time_slabMk, coe_slabTime]))
      have h1 := cylParabolicOpL_restrictL hn0 A hk Λ le_rfl hbc.le hab u p₁
      rw [hresL, hinc] at h1
      rw [← h1, hpde₁ p₁ (by simpa [p₁, space_slabMk] using hp), restrictHolderL_apply, hinc]
    · have hbt : b ≤ (slabTime p : ℝ) := le_of_not_ge htb
      let p₂ : slab (E := EuclideanSpace ℝ (Fin n)) b c :=
        slabMk (p : ParabolicSpaceTime _).space ⟨slabTime p, hbt, (slabTime p).2.2⟩
      have hinc : inclusion (slab_subset_slab hab.le le_rfl) p₂ = p :=
        Subtype.ext (ParabolicSpaceTime.ext (by simp [p₂, space_slabMk])
          (by simp [p₂, time_slabMk, coe_slabTime]))
      have h1 := cylParabolicOpL_restrictL hn0 A hk Λ hab.le le_rfl hbc u p₂
      rw [hresR, hinc] at h1
      rw [← h1, hpde₂ p₂ (by simpa [p₂, space_slabMk] using hp), restrictHolderL_apply, hinc]
  · intro x
    exact glueParabolicC2_apply_left hab hbc u₁ u₂ hval hdt x ⟨a, left_mem_Icc.mpr hab.le⟩
  · ext p
    by_cases htb : (slabTime p : ℝ) ≤ b
    · let p₁ : slab (E := EuclideanSpace ℝ (Fin n)) a b :=
        slabMk (p : ParabolicSpaceTime _).space ⟨slabTime p, (slabTime p).2.1, htb⟩
      have hinc : inclusion (slab_subset_slab le_rfl hbc.le) p₁ = p :=
        Subtype.ext (ParabolicSpaceTime.ext (by simp [p₁, space_slabMk])
          (by simp [p₁, time_slabMk, coe_slabTime]))
      have hres_neu : ∀ t : Icc a b,
          HasHomogLateralNeumann Ω (fun x ↦ restrictL le_rfl hbc.le hab u (slabMk x t)) := by
        simpa [hresL] using hu₁_neu
      have hr := congrArg (fun v ↦ v p₁)
        (restrictL_reconstructAtlas hn A le_rfl hbc.le hab u hu_neu hres_neu)
      rw [restrictL_apply, hinc] at hr
      have h1 : restrictL le_rfl hbc.le hab u p₁ = u p := by rw [restrictL_apply, hinc]
      rw [hr, ← h1]
      have heq1 : reconstructAtlas hn A (restrictL le_rfl hbc.le hab u) hres_neu =
          reconstructAtlas hn A u₁ hu₁_neu := by
        refine reconstructAtlas_congr_on_closure hn A hres_neu hu₁_neu fun q _ ↦ ?_
        rw [hresL]
      rw [heq1, hrec₁, hresL]
    · have hbt : b ≤ (slabTime p : ℝ) := le_of_not_ge htb
      let p₂ : slab (E := EuclideanSpace ℝ (Fin n)) b c :=
        slabMk (p : ParabolicSpaceTime _).space ⟨slabTime p, hbt, (slabTime p).2.2⟩
      have hinc : inclusion (slab_subset_slab hab.le le_rfl) p₂ = p :=
        Subtype.ext (ParabolicSpaceTime.ext (by simp [p₂, space_slabMk])
          (by simp [p₂, time_slabMk, coe_slabTime]))
      have hres_neu : ∀ t : Icc b c,
          HasHomogLateralNeumann Ω (fun x ↦ restrictL hab.le le_rfl hbc u (slabMk x t)) := by
        simpa [hresR] using hu₂_neu
      have hr := congrArg (fun v ↦ v p₂)
        (restrictL_reconstructAtlas hn A hab.le le_rfl hbc u hu_neu hres_neu)
      rw [restrictL_apply, hinc] at hr
      have h1 : restrictL hab.le le_rfl hbc u p₂ = u p := by rw [restrictL_apply, hinc]
      rw [hr, ← h1]
      have heq2 : reconstructAtlas hn A (restrictL hab.le le_rfl hbc u) hres_neu =
          reconstructAtlas hn A u₂ hu₂_neu := by
        refine reconstructAtlas_congr_on_closure hn A hres_neu hu₂_neu fun q _ ↦ ?_
        rw [hresR]
      rw [heq2, hrec₂, hresR]

/-- **Arbitrary-horizon canonical linear Neumann IBVP existence on `ℝ × Ω`**: for `n ≥ 2`, a smooth
bounded cross-section `Ω ⊆ ℝⁿ⁻¹` with `FermiAtlas` `A`, a localized `C¹` drift `k` on `[-x₀, 0]`,
a shift `Λ : ℝ`, any `a < b`, forcing `f ∈ HolderSpace (1 / 2) (slab a b) ℝ`, and initial datum
`u₀ ∈ CkHolderSpace 2 (1 / 2)` satisfying `HasHomogLateralNeumann Ω u₀`, there exists a canonical
`ParabolicC2HolderSpace (1 / 2)` solution `u` (`reconstructAtlas hn A u hu_neu = u`) of
`(∂ₜ - Δ + ⟪k, ∇·⟫ + Λ) u = f` (`cylParabolicOpL`) on `closure (cylDomain Ω) × [a, b]` with
`u(·, a) = u₀` on `closure (cylDomain Ω)` and homogeneous lateral Neumann BC at every time slice. -/
theorem exists_cylNeumann_sol (hn : 2 ≤ n) (hΩ : IsSmoothBoundedDomain Ω)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) (Λ : ℝ) {a b : ℝ} (hab : a < b)
    (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ)
    (u₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ)
    (hu₀_neu : HasHomogLateralNeumann Ω u₀) :
    ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            Λ hab u p = f p) ∧
      (∀ x ∈ closure (cylDomain Ω),
        u (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = u₀ x) ∧
      ∃ hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)),
        reconstructAtlas hn A u hu_neu = u := by
  obtain ⟨δ₀, hδ₀_pos, -, hshort⟩ := exists_shortTime_cylNeumann_sol hn hΩ A hk Λ
  have hbase : ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ δ₀ →
      ∀ (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
        (v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        HasHomogLateralNeumann Ω v₀ →
        ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht,
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
            (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
              cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
                (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
                Λ ht u p = g p) ∧
          (∀ x ∈ closure (cylDomain Ω),
            u (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = v₀ x) ∧
          ∃ hu_neu : ∀ t : Icc t₀ t₁, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)),
            reconstructAtlas hn A u hu_neu = u := fun {t₀ t₁} ht hlen g v₀ hv₀ ↦ by
    obtain ⟨u_raw, hpde, hinit, hneu⟩ := hshort ht hlen g v₀ hv₀
    let ũ := reconstructAtlas hn A u_raw hneu
    have hũ_neu : ∀ t : Icc t₀ t₁, HasHomogLateralNeumann Ω (fun x ↦ ũ (slabMk x t)) :=
      hasHomogLateralNeumann_reconstructAtlas hn hΩ A u_raw hneu
    refine ⟨ũ, ?_, ?_, hũ_neu, reconstructAtlas_idempotent hn hΩ A u_raw hneu⟩
    · intro p hp
      rw [cylParabolicOpL_reconstructAtlas_eq_on_closure hn hΩ A hk Λ ht u_raw hneu hp, hpde p hp]
    · intro x hx
      rw [reconstructAtlas_eq_on_closure hn A u_raw hneu (by simpa [space_slabMk] using hx)]
      simpa [spatialTrace_apply] using congrFun (congrArg DFunLike.coe hinit) x
  have hind : ∀ N : ℕ, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ ((N : ℝ) + 1) * δ₀ →
      ∀ (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
        (v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
        HasHomogLateralNeumann Ω v₀ →
        ∃ u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ ht,
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁,
            (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
              cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
                (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
                Λ ht u p = g p) ∧
          (∀ x ∈ closure (cylDomain Ω),
            u (slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = v₀ x) ∧
          ∃ hu_neu : ∀ t : Icc t₀ t₁, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)),
            reconstructAtlas hn A u hu_neu = u := by
    intro N
    induction N with
    | zero =>
      intro t₀ t₁ ht hlen g v₀ hv₀
      exact hbase ht (by simpa using hlen) g v₀ hv₀
    | succ N ih =>
      intro t₀ t₁ ht hlen g v₀ hv₀
      by_cases hshort_step : t₁ - t₀ ≤ δ₀
      · exact hbase ht hshort_step g v₀ hv₀
      · have hmid1 : t₀ < t₀ + δ₀ := by linarith
        have hmid2 : t₀ + δ₀ < t₁ := by linarith
        have hlen2 : t₁ - (t₀ + δ₀) ≤ ((N : ℝ) + 1) * δ₀ := by
          push_cast at hlen; linarith
        obtain ⟨u₁, hpde₁, hinit₁, hu₁_neu, hrec₁⟩ :=
          hbase hmid1 (by linarith) (restrictHolderL le_rfl hmid2.le g) v₀ hv₀
        have hv₁_neu : HasHomogLateralNeumann Ω
            (u₁.spatialTrace ⟨t₀ + δ₀, right_mem_Icc.mpr hmid1.le⟩) := by
          have heq : (u₁.spatialTrace ⟨t₀ + δ₀, right_mem_Icc.mpr hmid1.le⟩ :
              EuclideanSpace ℝ (Fin n) → ℝ) =
              fun x ↦ u₁ (slabMk x ⟨t₀ + δ₀, right_mem_Icc.mpr hmid1.le⟩) := by
            ext x; exact spatialTrace_apply _ _ _
          rw [heq]; exact hu₁_neu ⟨t₀ + δ₀, right_mem_Icc.mpr hmid1.le⟩
        obtain ⟨u₂, hpde₂, hinit₂, hu₂_neu, hrec₂⟩ :=
          ih hmid2 hlen2 (restrictHolderL hmid1.le le_rfl g)
            (u₁.spatialTrace ⟨t₀ + δ₀, right_mem_Icc.mpr hmid1.le⟩) hv₁_neu
        have hseam : ∀ x ∈ closure (cylDomain Ω),
            u₁ (slabMk x ⟨t₀ + δ₀, right_mem_Icc.mpr hmid1.le⟩) =
              u₂ (slabMk x ⟨t₀ + δ₀, left_mem_Icc.mpr hmid2.le⟩) := fun x hx ↦ by
          rw [hinit₂ x hx, spatialTrace_apply]
        obtain ⟨u, hpde, hinit, hu_neu, hrec⟩ :=
          cylNeumann_step_glue hn A hk Λ hmid1 hmid2 g u₁ u₂ hu₁_neu hu₂_neu
            hrec₁ hrec₂ hpde₁ hpde₂ hseam
        exact ⟨u, hpde, fun x hx ↦ (hinit x).trans (hinit₁ x hx), hu_neu, hrec⟩
  let N : ℕ := Nat.floor ((b - a) / δ₀)
  have hlenN : b - a ≤ ((N : ℝ) + 1) * δ₀ := by
    have hlt : (b - a) / δ₀ < (N : ℝ) + 1 := Nat.lt_floor_add_one ((b - a) / δ₀)
    have hmul := mul_le_mul_of_nonneg_right hlt.le hδ₀_pos.le
    rwa [div_mul_cancel₀ _ hδ₀_pos.ne'] at hmul
  exact hind N hab hlenN f u₀ hu₀_neu

/-- Any canonical `ParabolicC2HolderSpace (1 / 2)` function `u`
(`reconstructAtlas hn A u hu_neu = u`) whose spatial slice at `t ∈ [a, b]` agrees on
`closure (cylDomain Ω)` with a Neumann-compatible `u₀ ∈ CkHolderSpace 2 (1 / 2)` has global trace
norm controlled by `‖u₀‖`, with constant `C_tr > 0` depending only on `A`. -/
theorem norm_spatialTrace_le_of_reconstructAtlas_eq_on_closure (hn : 2 ≤ n)
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ {a b : ℝ} {hab : a < b}
      (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
      (hu_neu : ∀ t : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ u (slabMk x t)))
      (t : Icc a b)
      (u₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ),
      HasHomogLateralNeumann Ω u₀ →
      reconstructAtlas hn A u hu_neu = u →
      (∀ x ∈ closure (cylDomain Ω), u (slabMk x t) = u₀ x) →
      ‖u.spatialTrace t‖ ≤ C_tr * ‖u₀‖ := by
  obtain ⟨C_p, hC_p_pos, hpieces⟩ := exists_norm_atlasPieces_and_trace_le hn A
  refine ⟨C_p, hC_p_pos, fun {a b} {hab} u hu_neu t u₀ hu₀_neu hrec hagree ↦ ?_⟩
  let U₀ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab :=
    constTimeParabolicC2 hab u₀
  have hU₀_neu : ∀ s : Icc a b, HasHomogLateralNeumann Ω (fun x ↦ U₀ (slabMk x s)) := fun s ↦ by
    have heq : (fun x ↦ U₀ (slabMk x s)) = u₀ := by
      ext x; rw [constTimeParabolicC2_apply, space_slabMk]
    rwa [heq]
  have htr_eq : u.spatialTrace t = (reconstructAtlas hn A U₀ hU₀_neu).spatialTrace t := by
    ext x
    rw [spatialTrace_apply, spatialTrace_apply, ← hrec, reconstructAtlas_apply,
      reconstructAtlas_apply]
    simp only [space_slabMk, slabTime_slabMk]
    congr 1
    · by_cases hψ0 : A.psi0 (cylCrossProj x) = 0
      · simp [hψ0]
      · have hmem : x ∈ closure (cylDomain Ω) := by
          rw [closure_cylDomain (by omega : 0 < n)]
          exact subset_closure (A.tsupport_psi0_subset (subset_tsupport _ hψ0))
        rw [hagree x hmem, constTimeParabolicC2_apply, space_slabMk]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      let w := absNormal hn (cylInvFunExt A m x)
      by_cases hpc : pullCutoff A m (A.psi m) (cylCrossProj w) = 0
      · simp [w, hpc]
      · have hw_nn : 0 ≤ w ⟨1, by omega⟩ := by
          dsimp only [w]; rw [absNormal_apply]; simp
        have hmem := cylToFunExt_mem_closure_of_pullCutoff_ne_zero hn A m hw_nn hpc
        rw [hagree (cylToFunExt A m w) hmem, constTimeParabolicC2_apply, space_slabMk]
  rw [htr_eq]
  have htr_u0 : U₀.spatialTrace t = u₀ := spatialTrace_constTimeParabolicC2 hab u₀ t
  simpa [htr_u0] using (hpieces U₀ hU₀_neu).2.2 t |>.2.2

end LinearNeumannIBVP

end TauCeti.PDE

end
end
