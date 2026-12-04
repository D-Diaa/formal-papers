module

public import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic

import PaperLib.Topology.SurfaceMappingClass.CrossCoords
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import PaperLib.Topology.SurfaceMappingClass.PantsCollar
import PaperLib.Topology.SurfaceMappingClass.PlanarThreeHole
import PaperLib.Topology.SurfaceMappingClass.RibbonOne
import PaperLib.Topology.SurfaceMappingClass.RibbonTwo

/-!
# Subsurface Expansion for One-Crossing and Two-Opposite-Crossing Geodesics

Combines the ribbon neighborhoods (`RibbonOne`, `RibbonTwo`), embedded geodesic-collar annuli
(`PantsCollar`), and the canonical geodesic intersection bridge (`PantsGeodesic`) to establish the
two subsurface-expansion theorems on `HyperbolicSurface g hg` (`g ≥ 2`):

1. `TopologicalSpace.surfaceCrossingSign_swap` and
   `TopologicalSpace.geomIntersectionNum_self_eq_zero_hyperbolic`: sign anti-symmetry under curve
   swap and vanishing self-intersection number of every essential curve class on
   `HyperbolicSurface g hg`.
2. `TopologicalSpace.exists_subsurface_inter_eq_one`: given two simple closed geodesics `A, B`
   meeting in `1` point and a finite curve system `F` disjoint from `A ∪ B`, constructs the
   canonical boundary geodesic `θ` disjoint from `A ∪ B`, compatible with `F`, such that every
   curve disjoint from `A` and `θ` is also disjoint from `B`.
3. `TopologicalSpace.exists_subsurface_inter_eq_two_opposite`: given `A, B` meeting in `2`
   opposite-sign points and `F` disjoint from `A ∪ B`, constructs the four canonical boundary
   geodesics `θ : Fin 4 → _` disjoint from `A ∪ B`, compatible with `F`, such that every curve
   disjoint from `A` and all `θ r` is disjoint from `B`, and no curve disjoint from all `θ r`
   meets `A` in `1` point.

## Main declarations

- `TopologicalSpace.surfaceCrossingSign_swap`
- `TopologicalSpace.geomIntersectionNum_self_eq_zero_hyperbolic`
- `TopologicalSpace.exists_subsurface_inter_eq_one`
- `TopologicalSpace.exists_subsurface_inter_eq_two_opposite`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Geodesic Lift, Punctured-Circle Connectedness, and Sign Symmetry Helpers -/

section SubsurfaceHelpers

private lemma closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg}
    (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t)
    (α : EssentialCurveClass (HyperbolicSurface g hg))
    (hdisj : Disjoint (Set.range f) (geodesicSet hg α)) :
    closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne = geodesicSet hg α ∨
      Disjoint (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) (geodesicSet hg α) := by
  let rA := geodesicRep hg α
  have hcont_gl : Continuous (geodesicLine (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)) := by
    rw [show geodesicLine (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one) =
        fun s ↦ geodesicCoordInv (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one) (s, 0) from
      funext fun s ↦ (geodesicCoordInv_zero _ s).symm]
    exact (geodesicCoordsHomeo _).symm.continuous.comp (continuous_id.prodMk continuous_const)
  let cA : C(ℝ, ℍ) :=
    ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)
      (t * hyperbolicTranslationLength g hg rA.γ rA.mem rA.ne_one),
      hcont_gl.comp (continuous_id.mul continuous_const)⟩
  have hprojA : ∀ t : ℝ, hyperbolicSurfaceProj g hg (cA t) =
      closedGeodesicMap hg rA.γ rA.mem rA.ne_one (Circle.exp (2 * Real.pi * t)) := fun t ↦ by
    change hyperbolicSurfaceProj g hg (geodesicLine _ _) = _
    rw [closedGeodesicMap_apply_exp]
  have hperA : ∀ t : ℝ, cA (t + 1) = (⟨rA.γ, rA.mem⟩ : hyperbolicSurfaceGroup g hg) • cA t :=
    fun t ↦ by
      change geodesicLine _ ((t + 1) * _) =
        (⟨rA.γ, rA.mem⟩ : hyperbolicSurfaceGroup g hg) • geodesicLine _ (t * _)
      rw [add_mul, one_mul, Subgroup.smul_def]
      simpa only [zpow_one, Int.cast_one, one_mul] using
        (zpow_smul_geodesicLine_hyperbolicAxisFrame hg rA.mem rA.ne_one 1 _).symm
  have hdisj' : Disjoint (Set.range f)
      (Set.range (closedGeodesicMap hg rA.γ rA.mem rA.ne_one)) := by
    rwa [← closedGeodesicSet_eq_range, ← geodesicSet_def]
  exact closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges hg hdisj' hne rA.ne_one hproj hprojA
    hper hperA

private lemma exists_curveClass_eq_closedGeodesicSet {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    ∃ θ : EssentialCurveClass (HyperbolicSurface g hg),
      closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne = geodesicSet hg θ := by
  have hprim := isPrimitiveHyp_of_injective_circleMap hg hf_inj hne hproj hper
  have hdisj := axis_disjoint_of_injective_circleMap hg hf_inj hne hproj hper
  let hG := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg γ.2 hne hprim hdisj
  let θ : EssentialCurveClass (HyperbolicSurface g hg) :=
    EssentialCurveClass.mk (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) hG
  exact ⟨θ, closedGeodesicSet_eq_geodesicSet_of_mk_eq hg γ.2 hne hprim hdisj rfl⟩

private lemma isClosed_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsClosed (geodesicSet hg α) :=
  (geodesicSet_isEssential hg α).1.isCompact.isClosed

private lemma isConnected_sdiff_singleton_of_isSimpleClosedCurve {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : IsSimpleClosedCurve D) {x : X} (hx : x ∈ D) :
    IsConnected (D \ {x}) := by
  obtain ⟨φ⟩ := hD
  let u₀ : Circle := φ.symm ⟨x, hx⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective u₀
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let gmap : ℝ → X := fun t ↦ (φ (Circle.exp t) : X)
  have hg_cont : Continuous gmap :=
    continuous_subtype_val.comp (φ.continuous.comp Circle.exp.continuous)
  have himg : gmap '' Set.Ioo θ₀ (θ₀ + 2 * Real.pi) = D \ {x} := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(φ (Circle.exp t)).2, ?_⟩
      intro heq
      have hsub : φ (Circle.exp t) = ⟨x, hx⟩ := Subtype.ext heq
      have hu : Circle.exp t = Circle.exp θ₀ := by
        rw [hθ₀]; exact φ.injective (hsub.trans (φ.apply_symm_apply ⟨x, hx⟩).symm)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hu
      have hdiff : t - θ₀ = (k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : (0 : ℝ) < (k : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith [ht.1]
        exact pos_of_mul_pos_left this h2pi.le
      have hk1 : (k : ℝ) < 1 := by
        have : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
        exact lt_of_mul_lt_mul_right this h2pi.le
      have hk_int1 : (1 : ℤ) ≤ k := Int.add_one_le_iff.mpr (by exact_mod_cast hk0)
      have hk_int2 : k < 1 := by exact_mod_cast hk1
      omega
    · rintro ⟨hyD, hyx⟩
      let u : Circle := φ.symm ⟨y, hyD⟩
      have hu_ne : u ≠ u₀ := fun h ↦ hyx (congrArg Subtype.val (φ.symm.injective h))
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
      let k : ℤ := ⌊(θ - θ₀) / (2 * Real.pi)⌋
      let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hfl_le : (k : ℝ) ≤ (θ - θ₀) / (2 * Real.pi) := Int.floor_le _
      have hlt_fl : (θ - θ₀) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have ht_ge : θ₀ ≤ t := by
        have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ - θ₀ := (le_div_iff₀ h2pi).mp hfl_le
        dsimp only [t]; linarith
      have ht_lt : t < θ₀ + 2 * Real.pi := by
        have h1 : θ - θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt_fl
        dsimp only [t]; linarith
      have hexp_t : Circle.exp t = u := by
        have ht_eq : t = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
        rw [ht_eq, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hθ]
      have ht_gt : θ₀ < t := lt_of_le_of_ne ht_ge fun heq ↦
        hu_ne (hexp_t.symm.trans (heq ▸ hθ₀))
      exact ⟨t, ⟨ht_gt, ht_lt⟩, by
        dsimp only [gmap]; rw [hexp_t]; exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyD⟩)⟩
  rw [← himg]
  exact (isConnected_Ioo (by linarith)).image gmap hg_cont.continuousOn

/-- Swapping two distinct intersecting simple closed geodesics negates `surfaceCrossingSign` at
every intersection point. -/
theorem surfaceCrossingSign_swap {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hne : α ≠ β)
    {x : HyperbolicSurface g hg} (hx : x ∈ geodesicSet hg α ∩ geodesicSet hg β) :
    let rA := geodesicRep hg α
    let rB := geodesicRep hg β
    have hneAB : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
        closedGeodesicSet hg rB.γ rB.mem rB.ne_one := fun h ↦
      hne ((geodesicSet_eq_iff hg).mp h)
    surfaceCrossingSign hg rB.mem rB.ne_one rA.mem rA.ne_one hneAB.symm x =
      !(surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x) := by
  intro rA rB hneAB
  have hxA : x ∈ closedGeodesicSet hg rA.γ rA.mem rA.ne_one := hx.1
  have hxB : x ∈ closedGeodesicSet hg rB.γ rB.mem rB.ne_one := hx.2
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA hxB
  obtain ⟨zA, hzA, hzAp⟩ := hxA
  obtain ⟨zB, hzB, hzBp⟩ := hxB
  obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg zA zB).mp (hzAp.trans hzBp.symm)
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set hB := hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one
  have hzA_in_δB : zA ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg rB.γ rB.mem rB.ne_one :=
    ⟨zB, hzB, hδ⟩
  have hzB_in_δinvA :
      zB ∈ ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
        hyperbolicAxis g hg rA.γ rA.mem rA.ne_one :=
    ⟨zA, hzA, by
      change ((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • zA = zB
      rw [Subgroup.coe_inv, ← hδ, Subgroup.smul_def, inv_smul_smul]⟩
  have h1 := surfaceCrossingSign_eq_true_iff_not_crossingSign hg rA.mem rA.ne_one rA.axis_disj
    rB.mem rB.ne_one rB.axis_disj hneAB hzAp hzA hzA_in_δB
  have h2 := surfaceCrossingSign_eq_true_iff_not_crossingSign hg rB.mem rB.ne_one rB.axis_disj
    rA.mem rA.ne_one rA.axis_disj hneAB.symm hzBp hzB hzB_in_δinvA
  have hLne : Set.range (geodesicLine hA) ≠ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * hB)) := by
    intro heq
    apply hneAB
    rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg rB.γ rB.mem rB.ne_one := by
        rw [smul_hyperbolicAxis_eq_range_geodesicLine, ← heq]; exact hw
      obtain ⟨u, hu, rfl⟩ := hw'
      exact ⟨u, hu, (hyperbolicSurfaceProj_smul g hg δ u).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : (δ : PSL(2, ℝ)) • w ∈ Set.range (geodesicLine hA) := by
        rw [heq, ← smul_hyperbolicAxis_eq_range_geodesicLine]; exact ⟨w, hw, rfl⟩
      exact ⟨_, hw', hyperbolicSurfaceProj_smul g hg δ w⟩
  have hLint :
      (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine ((δ : PSL(2, ℝ)) * hB))).Nonempty :=
    ⟨zA, hzA, by rwa [← smul_hyperbolicAxis_eq_range_geodesicLine]⟩
  have hshift := crossingSign_mul_left (δ : PSL(2, ℝ)) hB
    (((δ⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) * hA)
  simp only [Subgroup.coe_inv, ← mul_assoc, mul_inv_cancel, one_mul] at hshift
  have hswap := crossingSign_swap hLne hLint
  rw [Subgroup.coe_inv] at h2
  change surfaceCrossingSign hg rB.mem rB.ne_one rA.mem rA.ne_one hneAB.symm x = true ↔
    ¬ crossingSign hB ((δ : PSL(2, ℝ))⁻¹ * hA) at h2
  rw [← hshift, hswap] at h2
  cases hsA : surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x <;>
    cases hsB : surfaceCrossingSign hg rB.mem rB.ne_one rA.mem rA.ne_one hneAB.symm x
  · exfalso
    have hpos : crossingSign hA ((δ : PSL(2, ℝ)) * hB) := by
      by_contra hn; exact Bool.false_ne_true (hsA ▸ h1.mpr hn)
    have htrue := h2.mpr (not_not.mpr hpos)
    rw [hsB] at htrue; exact Bool.false_ne_true htrue
  · rfl
  · rfl
  · exfalso
    have hn : ¬ crossingSign hA ((δ : PSL(2, ℝ)) * hB) := h1.mp hsA
    have hnn : ¬ ¬ crossingSign hA ((δ : PSL(2, ℝ)) * hB) := h2.mp hsB
    exact hnn hn

/-- Every essential curve class on a closed hyperbolic surface `HyperbolicSurface g hg` has
geometric self-intersection number `0` (disjoint parallel copy in an embedded geodesic collar). -/
theorem geomIntersectionNum_self_eq_zero_hyperbolic {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    geomIntersectionNum α α = 0 := by
  let rA := geodesicRep hg α
  set h := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set ℓ := hyperbolicTranslationLength g hg rA.γ rA.mem rA.ne_one
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg rA.γ rA.mem rA.ne_one
  obtain ⟨δ, hδ, hemb⟩ := exists_geodesicCollar_openEmbedding hg
    rA.mem rA.ne_one rA.prim rA.axis_disj
  let e := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  let p := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let q := annularCoverQuot hg rA.γ rA.mem rA.ne_one
  let U : Set (AnnularCover hg rA.γ rA.mem rA.ne_one) := e ⁻¹' (Set.univ ×ˢ Set.Ioo (-δ) δ)
  have hmem_half : ∀ u : Circle, e.symm (u, δ / 2) ∈ U := fun u ↦ by
    change e (e.symm (u, δ / 2)) ∈ Set.univ ×ˢ Set.Ioo (-δ) δ
    rw [e.apply_symm_apply]
    exact ⟨trivial, by linarith, by linarith⟩
  let f : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ p (e.symm (u, δ / 2)),
      (isCoveringMap_annularCoverProj hg rA.mem rA.ne_one).continuous.comp
        (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ hu ↦ by
    have hsub : (⟨e.symm (u₁, δ / 2), hmem_half u₁⟩ : U) = ⟨e.symm (u₂, δ / 2), hmem_half u₂⟩ :=
      hemb.injective hu
    have hval : e.symm (u₁, δ / 2) = e.symm (u₂, δ / 2) := congrArg Subtype.val hsub
    exact congrArg Prod.fst (e.symm.injective hval)
  have hf_disj : Disjoint (Set.range f) (closedGeodesicSet hg rA.γ rA.mem rA.ne_one) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hxA
    rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hxA
    obtain ⟨z, hz, hzp⟩ := hxA
    have hqz_e : (e (q z)).2 = 0 := by
      have h1 : e (q z) ∈ e '' (q '' hyperbolicAxis g hg rA.γ rA.mem rA.ne_one) :=
        ⟨q z, ⟨z, hz, rfl⟩, rfl⟩
      rw [annularCoverHomeo_image_axis hg rA.mem rA.ne_one] at h1
      exact h1.2
    have hqz_U : q z ∈ U := ⟨trivial, by rw [hqz_e]; linarith, by rw [hqz_e]; linarith⟩
    have hpeq : p (q z) = p (e.symm (u, δ / 2)) := by
      dsimp only [p, q]; rw [annularCoverProj_quot]; exact hzp
    have hqeq : q z = e.symm (u, δ / 2) :=
      congrArg Subtype.val
        (hemb.injective (a₁ := ⟨q z, hqz_U⟩) (a₂ := ⟨e.symm (u, δ / 2), hmem_half u⟩) hpeq)
    have h2 : (e (q z)).2 = δ / 2 := by rw [hqeq, e.apply_symm_apply]
    linarith
  let c : C(ℝ, ℍ) :=
    ⟨fun t ↦ geodesicCoordInv h (t * ℓ, δ / 2),
      (geodesicCoordsHomeo h).symm.continuous.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const)⟩
  have hc_proj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)) :=
    fun t ↦ by
      have heq : e (q (c t)) = (Circle.exp (2 * Real.pi * t), δ / 2) := by
        change annularCoverHomeo hg rA.γ rA.mem rA.ne_one
            (annularCoverQuot hg rA.γ rA.mem rA.ne_one (geodesicCoordInv h (t * ℓ, δ / 2))) = _
        rw [annularCoverHomeo_apply_geodesicCoord]
        change (Circle.exp (2 * Real.pi *
            (geodesicCoordS h (geodesicCoordInv h (t * ℓ, δ / 2)) / ℓ)),
          geodesicCoordR h (geodesicCoordInv h (t * ℓ, δ / 2))) = _
        rw [geodesicCoordS_geodesicCoordInv, geodesicCoordR_geodesicCoordInv,
          mul_div_cancel_right₀ t hℓ.ne']
      have hqe : q (c t) = e.symm (Circle.exp (2 * Real.pi * t), δ / 2) :=
        e.injective (by rw [heq, e.apply_symm_apply])
      change p (q (c t)) = p (e.symm (Circle.exp (2 * Real.pi * t), δ / 2))
      rw [hqe]
  have hc_per : ∀ t : ℝ, c (t + 1) = (⟨rA.γ, rA.mem⟩ : hyperbolicSurfaceGroup g hg) • c t :=
    fun t ↦ by
      apply (geodesicCoordsHomeo h).injective
      apply Prod.ext
      · change geodesicCoordS h (geodesicCoordInv h ((t + 1) * ℓ, δ / 2)) =
          geodesicCoordS h (rA.γ • geodesicCoordInv h (t * ℓ, δ / 2))
        have hs := geodesicCoordS_zpow_smul hg rA.mem rA.ne_one 1
          (geodesicCoordInv h (t * ℓ, δ / 2))
        simp only [zpow_one, Int.cast_one, one_mul] at hs
        change geodesicCoordS h (rA.γ • geodesicCoordInv h (t * ℓ, δ / 2)) =
          geodesicCoordS h (geodesicCoordInv h (t * ℓ, δ / 2)) + ℓ at hs
        rw [hs, geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv]
        ring
      · change geodesicCoordR h (geodesicCoordInv h ((t + 1) * ℓ, δ / 2)) =
          geodesicCoordR h (rA.γ • geodesicCoordInv h (t * ℓ, δ / 2))
        have hr := geodesicCoordR_zpow_smul hg rA.mem rA.ne_one 1
          (geodesicCoordInv h (t * ℓ, δ / 2))
        simp only [zpow_one] at hr
        change geodesicCoordR h (rA.γ • geodesicCoordInv h (t * ℓ, δ / 2)) =
          geodesicCoordR h (geodesicCoordInv h (t * ℓ, δ / 2)) at hr
        rw [hr, geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv]
  obtain ⟨_, _, _, _, _, _, hiso, _⟩ := exists_embedded_annulus_between_curve_and_geodesic hg
    hf_inj rA.ne_one hc_proj hc_per hf_disj
  obtain ⟨Φ, hΦ⟩ := hiso.symm
  have hf_ess : IsEssentialSimpleClosedCurve (Set.range f) :=
    hΦ ▸ (geodesicSet_isEssential hg α).image Φ.finalHomeomorph
  rw [geomIntersectionNum_eq_zero_iff]
  refine ⟨Set.range f, hf_ess, geodesicSet hg α, geodesicSet_isEssential hg α, ?_,
    mk_geodesicSet hg α, hf_disj⟩
  rw [← mk_geodesicSet hg α]
  exact EssentialCurveClass.mk_eq_mk_iff.mpr hiso

end SubsurfaceHelpers

/-! ### Section 2: Subsurface Expansion for One Crossing and Two Opposite Crossings -/

section SubsurfaceExpansion

/-- **Subsurface expansion for one crossing**: if `α ≠ β` have `|geodesicSet α ∩ geodesicSet β| = 1`
and every curve in `F` is disjoint from `α` and `β`, there exists a canonical geodesic boundary
class `θ` disjoint from `α` and `β`, equal to or disjoint from every `E ∈ F`, such that every
curve class `δ` disjoint from `α` and `θ` is also disjoint from `β`. -/
theorem exists_subsurface_inter_eq_one {g : ℕ} (hg : 2 ≤ g)
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hne : α ≠ β)
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1)
    (hFA : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg α))
    (hFB : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg β)) :
    ∃ θ : EssentialCurveClass (HyperbolicSurface g hg),
      Disjoint (geodesicSet hg θ) (geodesicSet hg α) ∧
      Disjoint (geodesicSet hg θ) (geodesicSet hg β) ∧
      (∀ E ∈ F, θ = E ∨ Disjoint (geodesicSet hg θ) (geodesicSet hg E)) ∧
      ∀ δ : EssentialCurveClass (HyperbolicSurface g hg),
        Disjoint (geodesicSet hg δ) (geodesicSet hg α) →
        Disjoint (geodesicSet hg δ) (geodesicSet hg θ) →
        Disjoint (geodesicSet hg δ) (geodesicSet hg β) := by
  let rA := geodesicRep hg α
  let rB := geodesicRep hg β
  set A := geodesicSet hg α
  set B := geodesicSet hg β
  have hneAB : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
      closedGeodesicSet hg rB.γ rB.mem rB.ne_one := fun h ↦
    hne ((geodesicSet_eq_iff hg).mp h)
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hcover⟩ := exists_crossing_lift_of_inter_eq_one hg
    rA.mem rA.ne_one rB.mem rB.ne_one hneAB hcard
  obtain ⟨γ, hγ_ne, hraw⟩ := exists_ribbon_inter_eq_one_raw hg
    rA.mem rA.ne_one rA.prim rA.axis_disj rB.mem rB.ne_one rB.prim rB.axis_disj
    hδ₀ hne₀ hint₀ hcover
  -- Call 1: avoid `F` to obtain boundary class `θ` and disjointness from `A, B, F`.
  let U₁ : Set (HyperbolicSurface g hg) := (⋃ E ∈ F, geodesicSet hg E)ᶜ
  have hU₁_open : IsOpen U₁ :=
    (F.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E).isOpen_compl
  have hAB_U₁ : A ∪ B ⊆ U₁ := by
    intro x hx hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨E, hEF, hxE⟩ := hmem
    rcases hx with hxA | hxB
    · exact Set.disjoint_left.mp (hFA E hEF) hxE hxA
    · exact Set.disjoint_left.mp (hFB E hEF) hxE hxB
  obtain ⟨_, _, f₀, c₀, _, _, hR₀_sub, _, _, _, _, hf₀_inj, hf₀_proj, hf₀_per, hf₀_R, hf₀_disj,
      _, _, _, _, _, _, _, _⟩ := hraw hU₁_open hAB_U₁
  obtain ⟨θ, hG_eq⟩ := exists_curveClass_eq_closedGeodesicSet hg hf₀_inj hγ_ne hf₀_proj hf₀_per
  set G := geodesicSet hg θ
  have hGA_or := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg hγ_ne
    hf₀_proj hf₀_per α (hf₀_disj.mono_right Set.subset_union_left)
  have hGB_or := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg hγ_ne
    hf₀_proj hf₀_per β (hf₀_disj.mono_right Set.subset_union_right)
  rw [hG_eq] at hGA_or hGB_or
  have hAB_ne : (A ∩ B).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hGA : Disjoint G A := hGA_or.resolve_left fun heq ↦ hne <| by
    rcases hGB_or with heqB | hdisjB
    · exact (geodesicSet_eq_iff hg).mp (heq.symm.trans heqB)
    · obtain ⟨x, hxA, hxB⟩ := hAB_ne
      exact absurd hxB (Set.disjoint_left.mp hdisjB (heq.symm ▸ hxA))
  have hGB : Disjoint G B := hGB_or.resolve_left fun heq ↦ hne <| by
    rcases hGA_or with heqA | hdisjA
    · exact (geodesicSet_eq_iff hg).mp (heqA.symm.trans heq)
    · obtain ⟨x, hxA, hxB⟩ := hAB_ne
      exact absurd hxA (Set.disjoint_left.mp hdisjA (heq.symm ▸ hxB))
  have hGF : ∀ E ∈ F, θ = E ∨ Disjoint G (geodesicSet hg E) := by
    intro E hEF
    have hf₀E : Disjoint (Set.range f₀) (geodesicSet hg E) :=
      Set.disjoint_left.mpr fun x hxf hxE ↦ hR₀_sub (hf₀_R hxf) (Set.mem_biUnion hEF hxE)
    have hGE := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg hγ_ne
      hf₀_proj hf₀_per E hf₀E
    rw [hG_eq] at hGE
    exact hGE.imp (fun h ↦ (geodesicSet_eq_iff hg).mp h) id
  -- Call 2: avoid `G` to attach the embedded open annulus between `Set.range f` and `G`.
  have hU₂_open : IsOpen Gᶜ := (isClosed_geodesicSet hg θ).isOpen_compl
  have hAB_U₂ : A ∪ B ⊆ Gᶜ := Set.union_subset hGA.subset_compl_left hGB.subset_compl_left
  obtain ⟨R_open, N, f, c, O, hRo, hR_sub, hNo, hNc, hAB_N, hNR, hf_inj, hf_proj, hf_per,
      hf_R, hf_disjAB, hfrN, hOo, hOc, hOR, hON, hOf, hR_eq, hclass⟩ := hraw hU₂_open hAB_U₂
  have hR_disjG : Disjoint R_open G := Set.disjoint_left.mpr fun x hxR hxG ↦ hR_sub hxR hxG
  obtain ⟨Ann, hAnn_o, hAnn_c, hAnn_disj, hAnn_fr, hAnn_geod, hAnn_iso, hAnn_push⟩ :=
    exists_embedded_annulus_between_curve_and_geodesic hg hf_inj hγ_ne hf_proj hf_per
      (hG_eq ▸ hR_disjG.mono_left hf_R)
  rw [hG_eq] at hAnn_disj hAnn_fr hAnn_geod hAnn_iso hAnn_push
  have hAnn_disjA : Disjoint Ann A := by
    have hAneG : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠ G := fun h ↦ by
      obtain ⟨x, hxA, _⟩ := hAB_ne
      exact Set.disjoint_left.mp hGA (h ▸ hxA) hxA
    have hA_disj : Disjoint (closedGeodesicSet hg rA.γ rA.mem rA.ne_one) (G ∪ Set.range f) :=
      Set.disjoint_union_right.mpr
        ⟨hGA.symm, (hf_disjAB.mono_right Set.subset_union_left).symm⟩
    exact hAnn_geod rA.mem rA.ne_one hAneG hA_disj
  have hAnn_disjN : Disjoint Ann N := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_i
    have hN_fr : Disjoint N (frontier Ann) := by
      rw [hAnn_fr, Set.disjoint_union_right]
      exact ⟨hR_disjG.mono_left hNR,
        hfrN ▸ Set.disjoint_left.mpr fun x hxN hxfr ↦ hxfr.2 (by rwa [hNo.interior_eq])⟩
    have hsub : N ⊆ Ann := subset_open_of_isConnected_disjoint_frontier hAnn_o hNc hN_fr
      (Set.inter_comm Ann N ▸ Set.nonempty_iff_ne_empty.mpr hne_i)
    obtain ⟨x, hxA, _⟩ := hAB_ne
    exact Set.disjoint_left.mp hAnn_disjA (hsub (hAB_N (Or.inl hxA))) hxA
  have hO_sub_Ann : O ⊆ Ann := by
    have hf1_cl : f 1 ∈ closure Ann :=
      (hAnn_fr ▸ Or.inr ⟨1, rfl⟩ : f 1 ∈ frontier Ann).1
    obtain ⟨y, hyR, hyAnn⟩ :=
      _root_.mem_closure_iff.mp hf1_cl R_open hRo (hf_R ⟨1, rfl⟩)
    have hyO : y ∈ O := by
      rw [hR_eq] at hyR
      rcases hyR with (hyN | hyf) | hyO
      · exact (Set.disjoint_left.mp hAnn_disjN hyAnn hyN).elim
      · exact (Set.disjoint_left.mp hAnn_disj hyAnn (Or.inr hyf)).elim
      · exact hyO
    have hO_fr : Disjoint O (frontier Ann) := by
      rw [hAnn_fr, Set.disjoint_union_right]
      exact ⟨hR_disjG.mono_left hOR, hOf⟩
    exact subset_open_of_isConnected_disjoint_frontier hAnn_o hOc hO_fr ⟨y, hyO, hyAnn⟩
  let Ω : Set (HyperbolicSurface g hg) := R_open ∪ Ann
  have hΩ_open : IsOpen Ω := hRo.union hAnn_o
  have hΩ_eq : Ω = N ∪ Set.range f ∪ Ann := by
    ext x; dsimp only [Ω]; rw [hR_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hO_sub_Ann h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
  have hΩ_fr : frontier Ω ⊆ G := by
    intro x hx
    have hx_cl : x ∈ closure N ∪ closure (Set.range f) ∪ closure Ann := by
      have h1 := hx.1
      rw [hΩ_eq, closure_union, closure_union] at h1
      exact h1
    have hx_notΩ : x ∉ Ω := by
      have h2 := hx.2
      rwa [hΩ_open.interior_eq] at h2
    have hclN_sub : closure N ⊆ Ω := by
      rw [closure_eq_self_union_frontier, hfrN, hΩ_eq]
      exact Set.subset_union_left
    have hclf_sub : closure (Set.range f) ⊆ Ω := by
      rw [(isCompact_range f.continuous).isClosed.closure_eq, hΩ_eq]
      exact Set.subset_union_right.trans Set.subset_union_left
    rcases hx_cl with (hxN | hxf) | hxAnn
    · exact (hx_notΩ (hclN_sub hxN)).elim
    · exact (hx_notΩ (hclf_sub hxf)).elim
    · have hx_frAnn : x ∈ frontier Ann :=
        ⟨hxAnn, fun h ↦ hx_notΩ (hΩ_eq ▸ Or.inr (hAnn_o.interior_eq ▸ h))⟩
      rw [hAnn_fr] at hx_frAnn
      rcases hx_frAnn with hxG | hxf
      · exact hxG
      · exact (hx_notΩ (hΩ_eq ▸ Or.inl (Or.inr hxf))).elim
  refine ⟨θ, hGA, hGB, hGF, fun δ hDA hDG ↦ ?_⟩
  set D := geodesicSet hg δ
  by_contra hnotDB
  have hDB_ne : (D ∩ B).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hnotDB
  have hD_Ω : D ⊆ Ω := by
    obtain ⟨x₀, hx₀D, hx₀B⟩ := hDB_ne
    exact subset_open_of_isConnected_disjoint_frontier hΩ_open
      (geodesicSet_isEssential hg δ).1.isConnected (hDG.mono_right hΩ_fr)
      ⟨x₀, hx₀D, Or.inl (hNR (hAB_N (Or.inr hx₀B)))⟩
  let V : Set (HyperbolicSurface g hg) := R_open \ A
  have hV_open : IsOpen V := hRo.sdiff (isClosed_geodesicSet hg α)
  have hf_subV : Set.range f ⊆ V := fun x hxf ↦
    ⟨hf_R hxf, fun hxA ↦ Set.disjoint_left.mp hf_disjAB hxf (Or.inl hxA)⟩
  obtain ⟨K, Φ, _, hK_sub, _, hsupp, hpush_in, hkeep_out⟩ :=
    hAnn_push hV_open hf_subV (geodesicSet_isEssential hg δ).1.isCompact hDG
  have hΦ_img : Φ.finalHomeomorph '' D ⊆ R_open \ A := by
    rintro _ ⟨x, hxD, rfl⟩
    by_cases hxAF : x ∈ Ann ∪ Set.range f
    · exact (hpush_in x ⟨hxD, hxAF⟩).1
    · by_cases hxK : x ∈ K
      · have hΦx_K : Φ.finalHomeomorph x ∈ K := by
          by_contra hnot
          have h1 : Φ.finalHomeomorph (Φ.finalHomeomorph x) = Φ.finalHomeomorph x := by
            rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
            exact hsupp 1 (Φ.finalHomeomorph x) hnot
          exact hnot ((Φ.finalHomeomorph.injective h1).symm ▸ hxK)
        rcases hK_sub hΦx_K with hA | hV
        · exact (hkeep_out x hxAF (Or.inl hA)).elim
        · exact hV
      · have hfix : Φ.finalHomeomorph x = x := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact hsupp 1 x hxK
        rw [hfix]
        have hxΩ := hD_Ω hxD
        rw [hΩ_eq] at hxΩ
        refine ⟨?_, fun hxA ↦ Set.disjoint_left.mp hDA hxD hxA⟩
        rcases hxΩ with (hxN | hxf) | hxAnn
        · exact hNR hxN
        · exact (hxAF (Or.inr hxf)).elim
        · exact (hxAF (Or.inl hxAnn)).elim
  have hD'_ess : IsEssentialSimpleClosedCurve (Φ.finalHomeomorph '' D) :=
    (geodesicSet_isEssential hg δ).image Φ.finalHomeomorph
  have hD_iso_D' : IsAmbientlyIsotopicSet D (Φ.finalHomeomorph '' D) := ⟨Φ, rfl⟩
  rcases hclass (Φ.finalHomeomorph '' D) hD'_ess hΦ_img with hDA_iso | hDf_iso
  · have hδ_eq : δ = α := by
      rw [← mk_geodesicSet hg δ, ← mk_geodesicSet hg α]
      exact EssentialCurveClass.mk_eq_mk_iff.mpr (hD_iso_D'.trans hDA_iso)
    obtain ⟨x, hxA, _⟩ := hAB_ne
    dsimp only [D] at hDA
    exact Set.disjoint_left.mp hDA (hδ_eq ▸ hxA) hxA
  · have hδ_eq : δ = θ := by
      rw [← mk_geodesicSet hg δ, ← mk_geodesicSet hg θ]
      exact EssentialCurveClass.mk_eq_mk_iff.mpr ((hD_iso_D'.trans hDf_iso).trans hAnn_iso)
    obtain ⟨x, hxG⟩ := (geodesicSet_isEssential hg θ).1.nonempty
    dsimp only [D] at hDG
    exact Set.disjoint_left.mp hDG (hδ_eq ▸ hxG) hxG

/-- **Subsurface expansion for two opposite-sign crossings**: if `α ≠ β` have
`|geodesicSet α ∩ geodesicSet β| = 2` with opposite `surfaceCrossingSign`, and every curve in `F`
is disjoint from `α` and `β`, there exist four canonical geodesic boundary classes `θ : Fin 4 → _`
disjoint from `α` and `β`, equal to or disjoint from every `E ∈ F`, such that:
1. every curve class `δ` disjoint from `α` and all `θ r` is also disjoint from `β`;
2. no curve class `δ` disjoint from all `θ r` satisfies `|geodesicSet δ ∩ geodesicSet α| = 1`. -/
theorem exists_subsurface_inter_eq_two_opposite {g : ℕ} (hg : 2 ≤ g)
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    {α β : EssentialCurveClass (HyperbolicSurface g hg)} (hne : α ≠ β)
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 2)
    (hopp :
      let rA := geodesicRep hg α
      let rB := geodesicRep hg β
      have hneAB : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
          closedGeodesicSet hg rB.γ rB.mem rB.ne_one := fun h ↦
        hne ((geodesicSet_eq_iff hg).mp h)
      ∀ x ∈ geodesicSet hg α ∩ geodesicSet hg β, ∀ y ∈ geodesicSet hg α ∩ geodesicSet hg β,
        x ≠ y →
          surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x ≠
            surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB y)
    (hFA : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg α))
    (hFB : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg β)) :
    ∃ θ : Fin 4 → EssentialCurveClass (HyperbolicSurface g hg),
      (∀ r : Fin 4, Disjoint (geodesicSet hg (θ r)) (geodesicSet hg α)) ∧
      (∀ r : Fin 4, Disjoint (geodesicSet hg (θ r)) (geodesicSet hg β)) ∧
      (∀ r : Fin 4, ∀ E ∈ F, θ r = E ∨ Disjoint (geodesicSet hg (θ r)) (geodesicSet hg E)) ∧
      (∀ δ : EssentialCurveClass (HyperbolicSurface g hg),
        Disjoint (geodesicSet hg δ) (geodesicSet hg α) →
        (∀ r : Fin 4, Disjoint (geodesicSet hg δ) (geodesicSet hg (θ r))) →
        Disjoint (geodesicSet hg δ) (geodesicSet hg β)) ∧
      (∀ δ : EssentialCurveClass (HyperbolicSurface g hg),
        (∀ r : Fin 4, Disjoint (geodesicSet hg δ) (geodesicSet hg (θ r))) →
        (geodesicSet hg δ ∩ geodesicSet hg α).ncard ≠ 1) := by
  classical
  let rA := geodesicRep hg α
  let rB := geodesicRep hg β
  set A := geodesicSet hg α
  set B := geodesicSet hg β
  have hneAB : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
      closedGeodesicSet hg rB.γ rB.mem rB.ne_one := fun h ↦
    hne ((geodesicSet_eq_iff hg).mp h)
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hne₁, hint₁, hne₂, hint₂, hpos₁, hneg₂, hpx_ne, hcover⟩ :=
    exists_crossing_lifts_of_inter_eq_two_opposite hg rA.mem rA.ne_one rA.axis_disj
      rB.mem rB.ne_one rB.axis_disj hneAB hcard hopp
  obtain ⟨γ, hγ_ne, hraw⟩ := exists_ribbon_inter_eq_two_opposite_raw hg
    rA.mem rA.ne_one rA.prim rA.axis_disj rB.mem rB.ne_one rB.prim rB.axis_disj
    hδ₁ hδ₂ hne₁ hint₁ hne₂ hint₂ hpos₁ hneg₂ hpx_ne hcover
  -- Call 1: avoid `F` to obtain boundary classes `θ r` and pairwise compatibility.
  let U₁ : Set (HyperbolicSurface g hg) := (⋃ E ∈ F, geodesicSet hg E)ᶜ
  have hU₁_open : IsOpen U₁ :=
    (F.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E).isOpen_compl
  have hAB_U₁ : A ∪ B ⊆ U₁ := by
    intro x hx hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨E, hEF, hxE⟩ := hmem
    rcases hx with hxA | hxB
    · exact Set.disjoint_left.mp (hFA E hEF) hxE hxA
    · exact Set.disjoint_left.mp (hFB E hEF) hxE hxB
  obtain ⟨_, _, f₀, c₀, _, _, hR₀_sub, _, _, _, _, hf₀, _, _, _, hf₀_pair, _, _, _, _⟩ :=
    hraw hU₁_open hAB_U₁
  have hθ_ex : ∀ r : Fin 4, ∃ θr : EssentialCurveClass (HyperbolicSurface g hg),
      closedGeodesicSet hg (γ r : PSL(2, ℝ)) (γ r).2 (hγ_ne r) = geodesicSet hg θr := fun r ↦
    exists_curveClass_eq_closedGeodesicSet hg (hf₀ r).1 (hγ_ne r) (hf₀ r).2.1 (hf₀ r).2.2.1
  let θ : Fin 4 → EssentialCurveClass (HyperbolicSurface g hg) := fun r ↦ (hθ_ex r).choose
  have hG_eq : ∀ r : Fin 4,
      closedGeodesicSet hg (γ r : PSL(2, ℝ)) (γ r).2 (hγ_ne r) = geodesicSet hg (θ r) :=
    fun r ↦ (hθ_ex r).choose_spec
  let G : Fin 4 → Set (HyperbolicSurface g hg) := fun r ↦ geodesicSet hg (θ r)
  have hAB_ne : (A ∩ B).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hGA : ∀ r : Fin 4, Disjoint (G r) A := fun r ↦ by
    have h1 := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg (hγ_ne r)
      (hf₀ r).2.1 (hf₀ r).2.2.1 α ((hf₀ r).2.2.2.2.mono_right Set.subset_union_left)
    have h2 := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg (hγ_ne r)
      (hf₀ r).2.1 (hf₀ r).2.2.1 β ((hf₀ r).2.2.2.2.mono_right Set.subset_union_right)
    rw [hG_eq r] at h1 h2
    exact h1.resolve_left fun heq ↦ hne <| by
      rcases h2 with heqB | hdisjB
      · exact (geodesicSet_eq_iff hg).mp (heq.symm.trans heqB)
      · obtain ⟨x, hxA, hxB⟩ := hAB_ne
        exact absurd hxB (Set.disjoint_left.mp hdisjB (heq.symm ▸ hxA))
  have hGB : ∀ r : Fin 4, Disjoint (G r) B := fun r ↦ by
    have h1 := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg (hγ_ne r)
      (hf₀ r).2.1 (hf₀ r).2.2.1 α ((hf₀ r).2.2.2.2.mono_right Set.subset_union_left)
    have h2 := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg (hγ_ne r)
      (hf₀ r).2.1 (hf₀ r).2.2.1 β ((hf₀ r).2.2.2.2.mono_right Set.subset_union_right)
    rw [hG_eq r] at h1 h2
    exact h2.resolve_left fun heq ↦ hne <| by
      rcases h1 with heqA | hdisjA
      · exact (geodesicSet_eq_iff hg).mp (heqA.symm.trans heq)
      · obtain ⟨x, hxA, hxB⟩ := hAB_ne
        exact absurd hxA (Set.disjoint_left.mp hdisjA (heq.symm ▸ hxB))
  have hGF : ∀ r : Fin 4, ∀ E ∈ F, θ r = E ∨ Disjoint (G r) (geodesicSet hg E) := fun r E hEF ↦ by
    have hf₀E : Disjoint (Set.range (f₀ r)) (geodesicSet hg E) :=
      Set.disjoint_left.mpr fun x hxf hxE ↦ hR₀_sub ((hf₀ r).2.2.2.1 hxf) (Set.mem_biUnion hEF hxE)
    have hGE := closedGeodesicSet_eq_or_disjoint_geodesicSet_of_disjoint_range hg (hγ_ne r)
      (hf₀ r).2.1 (hf₀ r).2.2.1 E hf₀E
    rw [hG_eq r] at hGE
    exact hGE.imp (fun h ↦ (geodesicSet_eq_iff hg).mp h) id
  have hGG : ∀ r s : Fin 4, G r = G s ∨ Disjoint (G r) (G s) := fun r s ↦ by
    by_cases hrs : r = s
    · exact Or.inl (hrs ▸ rfl)
    · have h1 := closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges hg (hf₀_pair hrs)
        (hγ_ne r) (hγ_ne s) (hf₀ r).2.1 (hf₀ s).2.1 (hf₀ r).2.2.1 (hf₀ s).2.2.1
      rwa [hG_eq r, hG_eq s] at h1
  -- Call 2: avoid `⋃ r, G r` and attach the four embedded open annuli.
  let U₂ : Set (HyperbolicSurface g hg) := (⋃ r : Fin 4, G r)ᶜ
  have hU₂_open : IsOpen U₂ :=
    (isClosed_iUnion_of_finite fun r : Fin 4 ↦ isClosed_geodesicSet hg (θ r)).isOpen_compl
  have hAB_U₂ : A ∪ B ⊆ U₂ := by
    intro x hx hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨r, hxr⟩ := hmem
    rcases hx with hxA | hxB
    · exact Set.disjoint_left.mp (hGA r) hxr hxA
    · exact Set.disjoint_left.mp (hGB r) hxr hxB
  obtain ⟨R_open, N, f, c, O, hRo, hR_sub, hNo, hNc, hAB_N, hNR, hf, hfrN, hO, hO_pair,
      hf_pair, hR_eq, hclass, hNFO_open, W, η, hη_pos, hWt_o, hWf_o, hW_disj, hW_eq,
      hO01, hO23, hW_pos, hW_neg⟩ := hraw hU₂_open hAB_U₂
  have hR_disjG : ∀ r : Fin 4, Disjoint R_open (G r) := fun r ↦
    Set.disjoint_left.mpr fun x hxR hxG ↦ hR_sub hxR (Set.mem_iUnion.mpr ⟨r, hxG⟩)
  have hAnn_ex : ∀ r : Fin 4,
      ∃ Ann : Set (HyperbolicSurface g hg),
        IsOpen Ann ∧ IsConnected Ann ∧ Disjoint Ann (G r ∪ Set.range (f r)) ∧
        frontier Ann = G r ∪ Set.range (f r) ∧
        (∀ {γ' : PSL(2, ℝ)} (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg) (hne' : γ' ≠ 1),
          closedGeodesicSet hg γ' hγ' hne' ≠ G r →
          Disjoint (closedGeodesicSet hg γ' hγ' hne') (G r ∪ Set.range (f r)) →
          Disjoint Ann (closedGeodesicSet hg γ' hγ' hne')) ∧
        IsAmbientlyIsotopicSet (Set.range (f r)) (G r) ∧
        (∀ {V D : Set (HyperbolicSurface g hg)},
          IsOpen V → Set.range (f r) ⊆ V → IsCompact D → Disjoint D (G r) →
          ∃ (K : Set (HyperbolicSurface g hg)) (Φ : AmbientIsotopy (HyperbolicSurface g hg)),
            IsCompact K ∧ K ⊆ Ann ∪ V ∧ Disjoint K (G r) ∧
            (∀ (t : I) (x : HyperbolicSurface g hg), x ∉ K → Φ.toContinuousMap (t, x) = x) ∧
            (∀ x ∈ D ∩ (Ann ∪ Set.range (f r)), Φ.finalHomeomorph x ∈ V \ (Ann ∪ Set.range (f r))) ∧
            (∀ x : HyperbolicSurface g hg, x ∉ Ann ∪ Set.range (f r) →
              Φ.finalHomeomorph x ∉ Ann ∪ Set.range (f r))) := fun r ↦ by
    have h := exists_embedded_annulus_between_curve_and_geodesic hg (hf r).1 (hγ_ne r)
      (hf r).2.1 (hf r).2.2.1 (hG_eq r ▸ (hR_disjG r).mono_left (hf r).2.2.2.1)
    simpa only [hG_eq r] using h
  let Ann : Fin 4 → Set (HyperbolicSurface g hg) := fun r ↦ (hAnn_ex r).choose
  have hAnn_o : ∀ r, IsOpen (Ann r) := fun r ↦ (hAnn_ex r).choose_spec.1
  have hAnn_c : ∀ r, IsConnected (Ann r) := fun r ↦ (hAnn_ex r).choose_spec.2.1
  have hAnn_disj : ∀ r, Disjoint (Ann r) (G r ∪ Set.range (f r)) :=
    fun r ↦ (hAnn_ex r).choose_spec.2.2.1
  have hAnn_fr : ∀ r, frontier (Ann r) = G r ∪ Set.range (f r) :=
    fun r ↦ (hAnn_ex r).choose_spec.2.2.2.1
  have hAnn_geod : ∀ r {γ' : PSL(2, ℝ)} (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg) (hne' : γ' ≠ 1),
      closedGeodesicSet hg γ' hγ' hne' ≠ G r →
      Disjoint (closedGeodesicSet hg γ' hγ' hne') (G r ∪ Set.range (f r)) →
      Disjoint (Ann r) (closedGeodesicSet hg γ' hγ' hne') :=
    fun r ↦ (hAnn_ex r).choose_spec.2.2.2.2.1
  have hAnn_iso : ∀ r, IsAmbientlyIsotopicSet (Set.range (f r)) (G r) :=
    fun r ↦ (hAnn_ex r).choose_spec.2.2.2.2.2.1
  have hAnn_push : ∀ r {V D : Set (HyperbolicSurface g hg)},
      IsOpen V → Set.range (f r) ⊆ V → IsCompact D → Disjoint D (G r) →
      ∃ (K : Set (HyperbolicSurface g hg)) (Φ : AmbientIsotopy (HyperbolicSurface g hg)),
        IsCompact K ∧ K ⊆ Ann r ∪ V ∧ Disjoint K (G r) ∧
        (∀ (t : I) (x : HyperbolicSurface g hg), x ∉ K → Φ.toContinuousMap (t, x) = x) ∧
        (∀ x ∈ D ∩ (Ann r ∪ Set.range (f r)), Φ.finalHomeomorph x ∈ V \ (Ann r ∪ Set.range (f r))) ∧
        (∀ x : HyperbolicSurface g hg, x ∉ Ann r ∪ Set.range (f r) →
          Φ.finalHomeomorph x ∉ Ann r ∪ Set.range (f r)) :=
    fun r ↦ (hAnn_ex r).choose_spec.2.2.2.2.2.2
  -- Disjointness chain: `Ann r` avoids `A`, `N`, `closure N`, every `Set.range (f s)`, every `G s`,
  -- contains `O r`, and the `Ann r` are pairwise disjoint.
  have hAnn_disjA : ∀ r, Disjoint (Ann r) A := fun r ↦ by
    have hAneG : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠ G r := fun h ↦ by
      obtain ⟨x, hxA, _⟩ := hAB_ne
      exact Set.disjoint_left.mp (hGA r) (h ▸ hxA) hxA
    have hAd : Disjoint (closedGeodesicSet hg rA.γ rA.mem rA.ne_one) (G r ∪ Set.range (f r)) :=
      Set.disjoint_union_right.mpr
        ⟨(hGA r).symm, ((hf r).2.2.2.2.mono_right Set.subset_union_left).symm⟩
    exact hAnn_geod r rA.mem rA.ne_one hAneG hAd
  have hAnn_disjN : ∀ r, Disjoint (Ann r) N := fun r ↦ by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_i
    have hN_fr : Disjoint N (frontier (Ann r)) := by
      rw [hAnn_fr r, Set.disjoint_union_right]
      refine ⟨(hR_disjG r).mono_left hNR, Set.disjoint_left.mpr fun x hxN hxf ↦ ?_⟩
      have hxfr : x ∈ frontier N := hfrN ▸ Set.mem_iUnion.mpr ⟨r, hxf⟩
      exact hxfr.2 (by rwa [hNo.interior_eq])
    have hsub : N ⊆ Ann r := subset_open_of_isConnected_disjoint_frontier (hAnn_o r) hNc hN_fr
      (Set.inter_comm (Ann r) N ▸ Set.nonempty_iff_ne_empty.mpr hne_i)
    obtain ⟨x, hxA, _⟩ := hAB_ne
    exact Set.disjoint_left.mp (hAnn_disjA r) (hsub (hAB_N (Or.inl hxA))) hxA
  have hAnn_disj_f : ∀ r s : Fin 4, Disjoint (Ann r) (Set.range (f s)) := fun r s ↦
    Set.disjoint_left.mpr fun x hxAnn hxf ↦ by
      have hxcl : x ∈ closure N := (hfrN ▸ Set.mem_iUnion.mpr ⟨s, hxf⟩ : x ∈ frontier N).1
      obtain ⟨y, hyAnn, hyN⟩ := _root_.mem_closure_iff.mp hxcl (Ann r) (hAnn_o r) hxAnn
      exact Set.disjoint_left.mp (hAnn_disjN r) hyAnn hyN
  have hAnn_disj_G : ∀ r s : Fin 4, Disjoint (Ann r) (G s) := fun r s ↦ by
    rcases hGG s r with heq | hdsr
    · rw [heq]; exact (hAnn_disj r).mono_right Set.subset_union_left
    · have hne_sr : closedGeodesicSet hg (geodesicRep hg (θ s)).γ (geodesicRep hg (θ s)).mem
          (geodesicRep hg (θ s)).ne_one ≠ G r := fun h ↦ by
        obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg (θ s)).1.nonempty
        exact Set.disjoint_left.mp hdsr hx (h ▸ hx)
      have hdisj_sr : Disjoint (closedGeodesicSet hg (geodesicRep hg (θ s)).γ
          (geodesicRep hg (θ s)).mem (geodesicRep hg (θ s)).ne_one) (G r ∪ Set.range (f r)) :=
        Set.disjoint_union_right.mpr ⟨hdsr, ((hR_disjG s).mono_left (hf r).2.2.2.1).symm⟩
      exact hAnn_geod r (geodesicRep hg (θ s)).mem (geodesicRep hg (θ s)).ne_one hne_sr hdisj_sr
  have hO_sub_Ann : ∀ r : Fin 4, O r ⊆ Ann r := fun r ↦ by
    have hf1_cl : f r 1 ∈ closure (Ann r) :=
      (hAnn_fr r ▸ Or.inr ⟨1, rfl⟩ : f r 1 ∈ frontier (Ann r)).1
    obtain ⟨y, hyU, hyAnn⟩ := _root_.mem_closure_iff.mp hf1_cl
      (N ∪ Set.range (f r) ∪ O r) (hNFO_open r) (Or.inl (Or.inr ⟨1, rfl⟩))
    have hyO : y ∈ O r := by
      rcases hyU with (hyN | hyf) | hyO
      · exact (Set.disjoint_left.mp (hAnn_disjN r) hyAnn hyN).elim
      · exact (Set.disjoint_left.mp (hAnn_disj r) hyAnn (Or.inr hyf)).elim
      · exact hyO
    have hO_fr : Disjoint (O r) (frontier (Ann r)) := by
      rw [hAnn_fr r, Set.disjoint_union_right]
      exact ⟨(hR_disjG r).mono_left (hO r).2.2.1, (hO r).2.2.2.2 r⟩
    exact subset_open_of_isConnected_disjoint_frontier (hAnn_o r) (hO r).2.1 hO_fr ⟨y, hyO, hyAnn⟩
  have hAnn_pair : Pairwise (fun r s : Fin 4 ↦ Disjoint (Ann r) (Ann s)) := fun r s hrs ↦
    disjoint_embedded_annuli (hAnn_o r) (hAnn_o s) (hAnn_c r) (hAnn_c s)
      (hAnn_fr r) (hAnn_fr s) ⟨f r 1, 1, rfl⟩ (hf_pair hrs)
      ((hR_disjG s).mono_left (hf r).2.2.2.1)
      (Set.disjoint_union_right.mpr ⟨hAnn_disj_G r s, hAnn_disj_f r s⟩)
      (Set.disjoint_union_right.mpr ⟨hAnn_disj_G s r, hAnn_disj_f s r⟩)
  -- Assemble the open subsurface `Ω = R_open ∪ ⋃ r, Ann r`.
  let Ω : Set (HyperbolicSurface g hg) := R_open ∪ ⋃ r : Fin 4, Ann r
  have hΩ_open : IsOpen Ω := hRo.union (isOpen_iUnion hAnn_o)
  have hΩ_eq : Ω = N ∪ (⋃ r : Fin 4, Set.range (f r)) ∪ ⋃ r : Fin 4, Ann r := by
    ext x; dsimp only [Ω]; rw [hR_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp h
        exact Or.inr (Set.mem_iUnion.mpr ⟨r, hO_sub_Ann r hr⟩)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
  have hΩ_fr : frontier Ω ⊆ ⋃ r : Fin 4, G r := by
    intro x hx
    have hx_cl : x ∈ closure N ∪ (⋃ r : Fin 4, closure (Set.range (f r))) ∪
        ⋃ r : Fin 4, closure (Ann r) := by
      have h1 := hx.1
      rw [hΩ_eq, closure_union, closure_union, closure_iUnion_of_finite,
        closure_iUnion_of_finite] at h1
      exact h1
    have hx_notΩ : x ∉ Ω := by
      have h2 := hx.2
      rwa [hΩ_open.interior_eq] at h2
    have hclN_sub : closure N ⊆ Ω := by
      rw [closure_eq_self_union_frontier, hfrN, hΩ_eq]
      exact Set.subset_union_left
    rcases hx_cl with (hxN | hxf) | hxAnn
    · exact (hx_notΩ (hclN_sub hxN)).elim
    · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxf
      rw [(isCompact_range (f r).continuous).isClosed.closure_eq] at hxr
      exact (hx_notΩ (hΩ_eq ▸ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hxr⟩)))).elim
    · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxAnn
      have hx_fr : x ∈ frontier (Ann r) := ⟨hxr, fun h ↦
        hx_notΩ (hΩ_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨r, (hAnn_o r).interior_eq ▸ h⟩))⟩
      rw [hAnn_fr r] at hx_fr
      rcases hx_fr with hxG | hxf
      · exact Set.mem_iUnion.mpr ⟨r, hxG⟩
      · exact (hx_notΩ (hΩ_eq ▸ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hxf⟩)))).elim
  refine ⟨θ, hGA, hGB, hGF, ?_, ?_⟩
  · -- Clause 1: every curve disjoint from `A` and all `G r` is disjoint from `B`.
    intro δ hDA hDG
    set D := geodesicSet hg δ
    by_contra hnotDB
    have hDB_ne : (D ∩ B).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hnotDB
    have hD_Ω : D ⊆ Ω := by
      obtain ⟨x₀, hx₀D, hx₀B⟩ := hDB_ne
      exact subset_open_of_isConnected_disjoint_frontier hΩ_open
        (geodesicSet_isEssential hg δ).1.isConnected
        ((Set.disjoint_iUnion_right.mpr hDG).mono_right hΩ_fr)
        ⟨x₀, hx₀D, Or.inl (hNR (hAB_N (Or.inr hx₀B)))⟩
    -- Sequential annulus push clearing `T : Finset (Fin 4)` one annulus at a time.
    let S : Finset (Fin 4) → Set (HyperbolicSurface g hg) := fun T ↦
      (N \ A) ∪ ⋃ j ∈ T, (Ann j ∪ Set.range (f j))
    have hpush_finset : ∀ T : Finset (Fin 4), ∀ D₀ : Set (HyperbolicSurface g hg),
        IsCompact D₀ → D₀ ⊆ S T → (∀ s : Fin 4, Disjoint D₀ (G s)) →
        ∃ D₁ : Set (HyperbolicSurface g hg),
          IsAmbientlyIsotopicSet D₀ D₁ ∧ D₁ ⊆ N \ A := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro D₀ _ hD₀_sub _
        refine ⟨D₀, IsAmbientlyIsotopicSet.refl _, ?_⟩
        simpa only [S, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.union_empty] using hD₀_sub
      | @insert r T hrT ih =>
        intro D₀ hD₀_comp hD₀_sub hD₀_disj
        let V : Set (HyperbolicSurface g hg) := (N ∪ Set.range (f r) ∪ O r) \ A
        have hV_open : IsOpen V := (hNFO_open r).sdiff (isClosed_geodesicSet hg α)
        have hf_subV : Set.range (f r) ⊆ V := fun x hxf ↦
          ⟨Or.inl (Or.inr hxf), fun hxA ↦ Set.disjoint_left.mp (hf r).2.2.2.2 hxf (Or.inl hxA)⟩
        have hV_sdiff : V \ (Ann r ∪ Set.range (f r)) ⊆ N \ A := by
          rintro x ⟨⟨(hxN | hxf) | hxO, hxA⟩, hx_not⟩
          · exact ⟨hxN, hxA⟩
          · exact (hx_not (Or.inr hxf)).elim
          · exact (hx_not (Or.inl (hO_sub_Ann r hxO))).elim
        obtain ⟨K, Φ, _, hK_sub, _, hsupp, hpush_in, hkeep_out⟩ :=
          hAnn_push r hV_open hf_subV hD₀_comp (hD₀_disj r)
        have hV_subR : V ⊆ R_open := fun x ⟨hx, _⟩ ↦ by
          rw [hR_eq]
          rcases hx with (hxN | hxf) | hxO
          · exact Or.inl (Or.inl hxN)
          · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hxf⟩))
          · exact Or.inr (Set.mem_iUnion.mpr ⟨r, hxO⟩)
        have hK_disjG : ∀ s : Fin 4, Disjoint K (G s) := fun s ↦
          (Set.disjoint_union_left.mpr ⟨hAnn_disj_G r s, (hR_disjG s).mono_left hV_subR⟩).mono_left
            hK_sub
        have hΦ_img : Φ.finalHomeomorph '' D₀ ⊆ S T := by
          rintro _ ⟨x, hxD₀, rfl⟩
          by_cases hxAF : x ∈ Ann r ∪ Set.range (f r)
          · exact Or.inl (hV_sdiff (hpush_in x ⟨hxD₀, hxAF⟩))
          · by_cases hxK : x ∈ K
            · have hΦx_K : Φ.finalHomeomorph x ∈ K := by
                by_contra hnot
                have h1 : Φ.finalHomeomorph (Φ.finalHomeomorph x) = Φ.finalHomeomorph x := by
                  rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
                  exact hsupp 1 (Φ.finalHomeomorph x) hnot
                exact hnot ((Φ.finalHomeomorph.injective h1).symm ▸ hxK)
              have hnot_out := hkeep_out x hxAF
              rcases hK_sub hΦx_K with hA | hV
              · exact (hnot_out (Or.inl hA)).elim
              · exact Or.inl (hV_sdiff ⟨hV, hnot_out⟩)
            · have hfix : Φ.finalHomeomorph x = x := by
                rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
                exact hsupp 1 x hxK
              rw [hfix]
              rcases hD₀_sub hxD₀ with hNA | hU
              · exact Or.inl hNA
              · simp only [Set.mem_iUnion, Finset.mem_insert] at hU
                obtain ⟨j, rfl | hjT, hxj⟩ := hU
                · exact (hxAF hxj).elim
                · exact Or.inr (Set.mem_biUnion hjT hxj)
        have hΦ_disj : ∀ s : Fin 4, Disjoint (Φ.finalHomeomorph '' D₀) (G s) := fun s ↦ by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hxD₀, rfl⟩ hxGs
          have hnotK : Φ.finalHomeomorph x ∉ K :=
            fun hmem ↦ Set.disjoint_left.mp (hK_disjG s) hmem hxGs
          have hfix : Φ.finalHomeomorph (Φ.finalHomeomorph x) = Φ.finalHomeomorph x := by
            rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
            exact hsupp 1 (Φ.finalHomeomorph x) hnotK
          have hxeq : Φ.finalHomeomorph x = x := Φ.finalHomeomorph.injective hfix
          exact Set.disjoint_left.mp (hD₀_disj s) hxD₀ (hxeq ▸ hxGs)
        obtain ⟨D₁, hD₁_iso, hD₁_sub⟩ := ih (Φ.finalHomeomorph '' D₀)
          (hD₀_comp.image Φ.finalHomeomorph.continuous) hΦ_img hΦ_disj
        exact ⟨D₁, IsAmbientlyIsotopicSet.trans ⟨Φ, rfl⟩ hD₁_iso, hD₁_sub⟩
    have hD_S : D ⊆ S Finset.univ := fun x hxD ↦ by
      have hxΩ := hD_Ω hxD
      rw [hΩ_eq] at hxΩ
      rcases hxΩ with (hxN | hxf) | hxAnn
      · exact Or.inl ⟨hxN, fun hxA ↦ Set.disjoint_left.mp hDA hxD hxA⟩
      · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxf
        exact Or.inr (Set.mem_biUnion (Finset.mem_univ r) (Or.inr hxr))
      · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxAnn
        exact Or.inr (Set.mem_biUnion (Finset.mem_univ r) (Or.inl hxr))
    obtain ⟨D₁, hD_iso, hD₁_sub⟩ := hpush_finset Finset.univ D
      (geodesicSet_isEssential hg δ).1.isCompact hD_S hDG
    have ⟨Φ₁, hΦ₁⟩ := hD_iso
    have hD₁_ess : IsEssentialSimpleClosedCurve D₁ :=
      hΦ₁ ▸ (geodesicSet_isEssential hg δ).image Φ₁.finalHomeomorph
    have hD₁_subR : D₁ ⊆ R_open \ A := fun x hx ↦ ⟨hNR (hD₁_sub hx).1, (hD₁_sub hx).2⟩
    rcases hclass D₁ hD₁_ess hD₁_subR with hDA_iso | ⟨r, hDf_iso⟩
    · have hδ_eq : δ = α := by
        rw [← mk_geodesicSet hg δ, ← mk_geodesicSet hg α]
        exact EssentialCurveClass.mk_eq_mk_iff.mpr (hD_iso.trans hDA_iso)
      obtain ⟨x, hxA, _⟩ := hAB_ne
      dsimp only [D] at hDA
      exact Set.disjoint_left.mp hDA (hδ_eq ▸ hxA) hxA
    · have hδ_eq : δ = θ r := by
        rw [← mk_geodesicSet hg δ, ← mk_geodesicSet hg (θ r)]
        exact EssentialCurveClass.mk_eq_mk_iff.mpr ((hD_iso.trans hDf_iso).trans (hAnn_iso r))
      obtain ⟨x, hxG⟩ := (geodesicSet_isEssential hg (θ r)).1.nonempty
      dsimp only [D] at hDG
      exact Set.disjoint_left.mp (hDG r) (hδ_eq ▸ hxG) hxG
  · -- Clause 2: no curve disjoint from all `G r` meets `A` in exactly `1` point.
    intro δ hDG hcard1
    set D := geodesicSet hg δ
    obtain ⟨x₀, hx₀_eq⟩ := Set.ncard_eq_one.mp hcard1
    have hx₀_mem : x₀ ∈ D ∩ A := hx₀_eq ▸ Set.mem_singleton x₀
    have hδ_ne_α : δ ≠ α := by
      rintro rfl
      have hne_s : D ≠ {x₀} := fun h ↦
        not_isEssentialSimpleClosedCurve_singleton x₀ (h ▸ geodesicSet_isEssential hg δ)
      rw [Set.inter_self] at hx₀_eq
      exact hne_s hx₀_eq
    have hD_Ω : D ⊆ Ω := subset_open_of_isConnected_disjoint_frontier hΩ_open
      (geodesicSet_isEssential hg δ).1.isConnected
      ((Set.disjoint_iUnion_right.mpr hDG).mono_right hΩ_fr)
      ⟨x₀, hx₀_mem.1, Or.inl (hNR (hAB_N (Or.inl hx₀_mem.2)))⟩
    let Ω_pos : Set (HyperbolicSurface g hg) := W true ∪ Ann 0 ∪ Ann 1
    let Ω_neg : Set (HyperbolicSurface g hg) := W false ∪ Ann 2 ∪ Ann 3
    have hΩp_o : IsOpen Ω_pos := (hWt_o.union (hAnn_o 0)).union (hAnn_o 1)
    have hΩn_o : IsOpen Ω_neg := (hWf_o.union (hAnn_o 2)).union (hAnn_o 3)
    have hW_disj_Ann : ∀ (b : Bool) (j : Fin 4),
        (b = true → j = 2 ∨ j = 3) → (b = false → j = 0 ∨ j = 1) →
        Disjoint (W b) (Ann j) := fun b j ht hf_b ↦ by
      rw [Set.disjoint_left]
      intro x hxW hxAnn
      have hxR : x ∈ R_open := by
        have hmem : x ∈ R_open \ closedGeodesicSet hg rA.γ rA.mem rA.ne_one := by
          rw [hW_eq]; cases b <;> [exact Or.inr hxW; exact Or.inl hxW]
        exact hmem.1
      rw [hR_eq] at hxR
      rcases hxR with (hxN | hxf) | hxO
      · exact Set.disjoint_left.mp (hAnn_disjN j) hxAnn hxN
      · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxf
        exact Set.disjoint_left.mp (hAnn_disj_f j r) hxAnn hxr
      · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxO
        have hrj : r = j := by
          by_contra hne_rj
          exact Set.disjoint_left.mp (hAnn_pair hne_rj) (hO_sub_Ann r hxr) hxAnn
        subst hrj
        cases b with
        | true =>
          have hxWf : x ∈ W false :=
            hO23 (by rcases ht rfl with rfl | rfl <;> [exact Or.inl hxr; exact Or.inr hxr])
          exact Set.disjoint_left.mp hW_disj hxW hxWf
        | false =>
          have hxWt : x ∈ W true :=
            hO01 (by rcases hf_b rfl with rfl | rfl <;> [exact Or.inl hxr; exact Or.inr hxr])
          exact Set.disjoint_left.mp hW_disj hxWt hxW
    have hΩ_disj : Disjoint Ω_pos Ω_neg := by
      have hd1 : Disjoint (W true) (Ann 2) := hW_disj_Ann true 2 (fun _ ↦ Or.inl rfl) (by decide)
      have hd2 : Disjoint (W true) (Ann 3) := hW_disj_Ann true 3 (fun _ ↦ Or.inr rfl) (by decide)
      have hd3 : Disjoint (Ann 0) (W false) :=
        (hW_disj_Ann false 0 (by decide) (fun _ ↦ Or.inl rfl)).symm
      have hd4 : Disjoint (Ann 1) (W false) :=
        (hW_disj_Ann false 1 (by decide) (fun _ ↦ Or.inr rfl)).symm
      have h02 : Disjoint (Ann 0) (Ann 2) := hAnn_pair (by decide)
      have h03 : Disjoint (Ann 0) (Ann 3) := hAnn_pair (by decide)
      have h12 : Disjoint (Ann 1) (Ann 2) := hAnn_pair (by decide)
      have h13 : Disjoint (Ann 1) (Ann 3) := hAnn_pair (by decide)
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hW_disj, hd1⟩, hd2⟩,
         Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hd3, h02⟩, h03⟩⟩,
        Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hd4, h12⟩, h13⟩⟩
    have hD_sdiff_sub : D \ {x₀} ⊆ Ω_pos ∪ Ω_neg := fun x ⟨hxD, hxne⟩ ↦ by
      have hxA : x ∉ A := fun hA ↦ hxne (by
        have hmem : x ∈ ({x₀} : Set _) := hx₀_eq ▸ ⟨hxD, hA⟩
        exact hmem)
      rcases hD_Ω hxD with hxR | hxAnn
      · have hxW : x ∈ W true ∪ W false := hW_eq ▸ ⟨hxR, hxA⟩
        rcases hxW with ht | hf_w
        · exact Or.inl (Or.inl (Or.inl ht))
        · exact Or.inr (Or.inl (Or.inl hf_w))
      · obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxAnn
        fin_cases r
        · exact Or.inl (Or.inl (Or.inr hxr))
        · exact Or.inl (Or.inr hxr)
        · exact Or.inr (Or.inl (Or.inr hxr))
        · exact Or.inr (Or.inr hxr)
    -- Exhibit points of `(D \ {x₀}) ∩ Ω_pos` and `(D \ {x₀}) ∩ Ω_neg` via `crossCoordsHomeo`.
    let rD := geodesicRep hg δ
    have hneAD : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
        closedGeodesicSet hg rD.γ rD.mem rD.ne_one := fun h ↦
      hδ_ne_α ((geodesicSet_eq_iff hg).mp h.symm)
    have hcardAD : (closedGeodesicSet hg rA.γ rA.mem rA.ne_one ∩
        closedGeodesicSet hg rD.γ rD.mem rD.ne_one).ncard = 1 := by
      simpa only [A, D, geodesicSet_def, Set.inter_comm] using hcard1
    obtain ⟨μ, hμ, hneAD_L, hintAD_L, _⟩ := exists_crossing_lift_of_inter_eq_one hg
      rA.mem rA.ne_one rD.mem rD.ne_one hneAD hcardAD
    set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
    set hD := hyperbolicAxisFrame g hg rD.γ rD.mem rD.ne_one
    set z₁ := crossCoordsHomeo hA (μ * hD) hneAD_L hintAD_L (η / 2, 0)
    set z₂ := crossCoordsHomeo hA (μ * hD) hneAD_L hintAD_L (-(η / 2), 0)
    have hmem_D : ∀ r : ℝ,
        hyperbolicSurfaceProj g hg (crossCoordsHomeo hA (μ * hD) hneAD_L hintAD_L (r, 0)) ∈ D :=
      fun r ↦ by
        dsimp only [D]; rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis]
        refine ⟨μ⁻¹ • crossCoordsHomeo hA (μ * hD) hneAD_L hintAD_L (r, 0),
          (mem_range_geodesicLine_iff hD _).mpr ?_,
          hyperbolicSurfaceProj_smul g hg ⟨μ⁻¹, Subgroup.inv_mem _ hμ⟩ _⟩
        rw [← geodesicCoordR_mul_smul μ, smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
    have hz₁_W : hyperbolicSurfaceProj g hg z₁ ∈ W true :=
      hW_pos z₁ (by rw [geodesicCoordR_crossCoordsHomeo_left]; linarith)
        (by rw [geodesicCoordR_crossCoordsHomeo_left]; linarith)
    have hz₂_W : hyperbolicSurfaceProj g hg z₂ ∈ W false :=
      hW_neg z₂ (by rw [geodesicCoordR_crossCoordsHomeo_left]; linarith)
        (by rw [geodesicCoordR_crossCoordsHomeo_left]; linarith)
    have hz₁_notA : hyperbolicSurfaceProj g hg z₁ ∉ A := by
      have h1 : hyperbolicSurfaceProj g hg z₁ ∈ R_open \ A := hW_eq.symm ▸ Or.inl hz₁_W
      exact h1.2
    have hz₂_notA : hyperbolicSurfaceProj g hg z₂ ∉ A := by
      have h2 : hyperbolicSurfaceProj g hg z₂ ∈ R_open \ A := hW_eq.symm ▸ Or.inr hz₂_W
      exact h2.2
    have hne_pos : ((D \ {x₀}) ∩ Ω_pos).Nonempty :=
      ⟨hyperbolicSurfaceProj g hg z₁,
        ⟨hmem_D (η / 2), fun h ↦ hz₁_notA (h ▸ hx₀_mem.2)⟩, Or.inl (Or.inl hz₁_W)⟩
    have hne_neg : ((D \ {x₀}) ∩ Ω_neg).Nonempty :=
      ⟨hyperbolicSurfaceProj g hg z₂,
        ⟨hmem_D (-(η / 2)), fun h ↦ hz₂_notA (h ▸ hx₀_mem.2)⟩, Or.inl (Or.inl hz₂_W)⟩
    have hconn := isConnected_sdiff_singleton_of_isSimpleClosedCurve
      (geodesicSet_isEssential hg δ).1 hx₀_mem.1
    obtain ⟨y, _, hy_p, hy_n⟩ := hconn.isPreconnected Ω_pos Ω_neg hΩp_o hΩn_o hD_sdiff_sub
      hne_pos hne_neg
    exact Set.disjoint_left.mp hΩ_disj hy_p hy_n

end SubsurfaceExpansion

end TopologicalSpace
