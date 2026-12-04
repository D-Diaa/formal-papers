module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollar
public import PaperLib.Topology.SurfaceMappingClass.PantsSurgery

import PaperLib.Topology.SurfaceMappingClass.GeodesicIsotopy
import PaperLib.Topology.SurfaceMappingClass.GeodesicLift
import PaperLib.Topology.SurfaceMappingClass.GeodesicTaming
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import PaperLib.Topology.SurfaceMappingClass.SurfaceChartShortcut

/-!
# Transverse Collar Crossings and Relative Non-Separation

Reusable hyperbolic-geometry lemmas on `TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

1. `TopologicalSpace.isAmbientlyIsotopicSet_closedGeodesicSet_of_equivariant_lift`: any injective
   circle loop with `γ`-equivariant lift (`γ ≠ 1`) is ambiently isotopic to
   `closedGeodesicSet hg γ`.
2. `TopologicalSpace.exists_essential_and_inter_eq_one_of_collar_crossing`: an injective loop
   meeting `geodesicSet hg α` in a single point and crossing from one side of an open geodesic
   collar to the other is essential, distinct from `α`, and has geometric intersection `1` with `α`.
3. `TopologicalSpace.isNonSeparatingRel_of_inter_eq_one_closed`: if `K` is closed with `Kᶜ`
   connected and `α, β` are disjoint from `K` with
   `(geodesicSet hg α ∩ geodesicSet hg β).ncard = 1`, then `(geodesicSet hg α ∪ K)ᶜ` is connected.
-/

@[expose] public section

open Filter Topology UpperHalfPlane TauCeti TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval OnePoint

namespace TopologicalSpace

/-! ### Section 1: Transverse Collar Crossing Implies Essential and Geometric Intersection `1` -/

section CollarCrossing

/-- Any injective loop `f : C(Circle, HyperbolicSurface g hg)` admitting a `γ`-equivariant lift
`c : C(ℝ, ℍ)` with `γ ≠ 1` has range ambiently isotopic to `closedGeodesicSet hg γ`. -/
theorem isAmbientlyIsotopicSet_closedGeodesicSet_of_equivariant_lift {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    IsAmbientlyIsotopicSet (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) := by
  obtain ⟨Φ₁, c₁, hc₁_proj, hc₁_per, htrans₁, hfin₁⟩ :=
    exists_ambientlyIsotopic_transverse_to_closedGeodesic hg hf_inj hne hproj hper
  let f₁ : C(Circle, HyperbolicSurface g hg) := Φ₁.final.comp f
  have hf₁_eq : ∀ u : Circle, f₁ u = Φ₁.finalHomeomorph (f u) := fun u ↦ by
    simp [f₁, AmbientIsotopy.finalHomeomorph_apply]
  have hf₁_inj : Function.Injective f₁ := fun a b hab ↦
    hf_inj (Φ₁.finalHomeomorph.injective (by rwa [← hf₁_eq, ← hf₁_eq]))
  have hrg₁ : Set.range f₁ = Φ₁.finalHomeomorph '' Set.range f := by
    ext x; simp only [Set.mem_range, Set.mem_image, hf₁_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hc₁_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₁ t) =
      f₁ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₁_proj t).trans (hf₁_eq _).symm
  obtain ⟨Φ₂, c₂, _, hc₂_proj, hc₂_per, hdisj₂⟩ :=
    exists_ambientIsotopy_disjoint_closedGeodesic_fixing hg hf₁_inj hne hc₁_proj' hc₁_per htrans₁
      (hrg₁ ▸ hfin₁) isClosed_empty (fun _ h ↦ False.elim h) (Set.empty_disjoint _)
      (Set.empty_disjoint _)
  let f₂ : C(Circle, HyperbolicSurface g hg) := Φ₂.final.comp f₁
  have hf₂_eq : ∀ u : Circle, f₂ u = Φ₂.finalHomeomorph (f₁ u) := fun u ↦ by
    simp [f₂, AmbientIsotopy.finalHomeomorph_apply]
  have hf₂_inj : Function.Injective f₂ := fun a b hab ↦
    hf₁_inj (Φ₂.finalHomeomorph.injective (by rwa [← hf₂_eq, ← hf₂_eq]))
  have hrg₂ : Set.range f₂ = Φ₂.finalHomeomorph '' Set.range f₁ := by
    ext x; simp only [Set.mem_range, Set.mem_image, hf₂_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f₁ u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hc₂_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₂ t) =
      f₂ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₂_proj t).trans (hf₂_eq _).symm
  have hiso₃ := isAmbientlyIsotopicSet_closedGeodesicSet_of_disjoint hg hf₂_inj hne hc₂_proj'
    hc₂_per (hrg₂ ▸ hdisj₂)
  have hiso₁₂ : IsAmbientlyIsotopicSet (Set.range f) (Set.range f₂) :=
    ⟨Φ₁.trans Φ₂, by
      rw [hrg₂, hrg₁, AmbientIsotopy.finalHomeomorph_trans]
      exact Set.image_comp Φ₂.finalHomeomorph Φ₁.finalHomeomorph (Set.range f)⟩
  exact hiso₁₂.trans hiso₃

private lemma exists_essential_and_inter_eq_one_of_collar_crossing_pos {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg))
    {δ η : ℝ} (hδ : 0 < δ) (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (hφ_oe : let rA := geodesicRep hg α
      Topology.IsOpenEmbedding (fun q : Circle × Set.Ioo (-δ) δ ↦
        annularCoverProj hg rA.γ rA.mem rA.ne_one
          ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))))
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    (hinter : Set.range f ∩ geodesicSet hg α = {f 1})
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) η,
      let rA := geodesicRep hg α
      f (Circle.exp (2 * Real.pi * t)) ∈
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg rA.γ rA.mem rA.ne_one
            ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))) ''
          (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | 0 < r.1}))
    (hneg : ∀ t ∈ Set.Ioo (-η) (0 : ℝ),
      let rA := geodesicRep hg α
      f (Circle.exp (2 * Real.pi * t)) ∈
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg rA.γ rA.mem rA.ne_one
            ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))) ''
          (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | r.1 < 0})) :
    ∃ h_ess : IsEssentialSimpleClosedCurve (Set.range f),
      let ζ := EssentialCurveClass.mk (Set.range f) h_ess
      ζ ≠ α ∧ (geodesicSet hg ζ ∩ geodesicSet hg α).ncard = 1 := by
  set rA := geodesicRep hg α
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set axA := hyperbolicAxis g hg rA.γ rA.mem rA.ne_one
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg := fun q ↦ pA (eA.symm (q.1, q.2.1))
  have haxA_def : axA = Set.range (geodesicLine hA) := hyperbolicAxis_def g hg rA.γ rA.mem rA.ne_one
  have hf1_mem : f 1 ∈ geodesicSet hg α := by
    have : f 1 ∈ Set.range f ∩ geodesicSet hg α := by rw [hinter]; exact Set.mem_singleton _
    exact this.2
  rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis] at hf1_mem
  obtain ⟨z₀, hz₀_ax, hz₀_proj⟩ := hf1_mem
  obtain ⟨c_lift, γ, hc0, hc_proj, hc_per⟩ := exists_equivariant_lift_circleMap hg f hz₀_proj
  have hcoordR_cont : Continuous (fun t : ℝ ↦ geodesicCoordR hA (c_lift t)) :=
    (continuous_snd.comp (geodesicCoordsHomeo hA).continuous).comp c_lift.continuous
  have hcoordR0 : geodesicCoordR hA (c_lift 0) = 0 := by
    rw [hc0]; exact (mem_range_geodesicLine_iff hA z₀).mp (haxA_def ▸ hz₀_ax)
  have hopen_δ : IsOpen ((fun t : ℝ ↦ geodesicCoordR hA (c_lift t)) ⁻¹' Set.Ioo (-δ) δ) :=
    isOpen_Ioo.preimage hcoordR_cont
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp hopen_δ 0
    (by simp [hcoordR0, hδ])
  set η' : ℝ := min (η / 2) (ε₀ / 2)
  have hη'_pos : 0 < η' := lt_min (half_pos hη_pos) (half_pos hε₀_pos)
  have hη'_lt_η : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hη'_lt_ε : η' < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)
  have hφ_of_small : ∀ {t : ℝ} (ht : |t| < ε₀),
      φ ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (c_lift t))).1,
        ⟨geodesicCoordR hA (c_lift t),
          hε₀_ball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩) =
        f (Circle.exp (2 * Real.pi * t)) := by
    intro t ht
    have h2 : (eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (c_lift t))).2 =
        geodesicCoordR hA (c_lift t) := by
      change (annularCoverHomeo hg rA.γ rA.mem rA.ne_one _).2 = _
      rw [annularCoverHomeo_apply_geodesicCoord hg rA.mem rA.ne_one]
    have hpair : ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (c_lift t))).1,
        geodesicCoordR hA (c_lift t)) = eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (c_lift t)) :=
      Prod.ext rfl h2.symm
    change pA (eA.symm ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (c_lift t))).1,
      geodesicCoordR hA (c_lift t))) = _
    rw [hpair, eA.symm_apply_apply]
    exact (annularCoverProj_quot hg rA.mem rA.ne_one (c_lift t)).trans (hc_proj t)
  have hc_pos_rhp : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) η' → c_lift t ∈ rightHalfPlane hA := by
    intro t ht
    obtain ⟨q, ⟨-, hq_pos⟩, hq_eq⟩ := hpos t ⟨ht.1, ht.2.trans hη'_lt_η⟩
    have ht_abs : |t| < ε₀ := by rw [abs_of_pos ht.1]; exact ht.2.trans hη'_lt_ε
    have hEq := hφ_oe.injective ((hφ_of_small ht_abs).trans hq_eq.symm)
    have hR : geodesicCoordR hA (c_lift t) = q.2.1 :=
      congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) hEq
    rw [mem_rightHalfPlane_iff]
    have hposR : 0 < geodesicCoordR hA (c_lift t) := hR ▸ hq_pos
    exact (div_pos_iff_of_pos_right (hA⁻¹ • c_lift t).im_pos).mp hposR
  have hc_neg_lhp : ∀ {t : ℝ}, t ∈ Set.Ioo (-η') (0 : ℝ) → c_lift t ∈ leftHalfPlane hA := by
    intro t ht
    obtain ⟨q, ⟨-, hq_neg⟩, hq_eq⟩ := hneg t ⟨by linarith [ht.1, hη'_lt_η], ht.2⟩
    have ht_abs : |t| < ε₀ := by rw [abs_of_neg ht.2]; linarith [ht.1, hη'_lt_ε]
    have hEq := hφ_oe.injective ((hφ_of_small ht_abs).trans hq_eq.symm)
    have hR : geodesicCoordR hA (c_lift t) = q.2.1 :=
      congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) hEq
    rw [mem_leftHalfPlane_iff]
    have hnegR : geodesicCoordR hA (c_lift t) < 0 := hR ▸ hq_neg
    exact (div_neg_iff.mp hnegR).resolve_left
      (fun h ↦ not_lt.mpr (hA⁻¹ • c_lift t).im_pos.le h.2) |>.1
  have hc_not_axA : ∀ {t : ℝ}, (∀ m : ℤ, t ≠ m) → c_lift t ∉ axA := by
    intro t ht hmem
    have hpt : f (Circle.exp (2 * Real.pi * t)) ∈ Set.range f ∩ geodesicSet hg α := by
      refine ⟨⟨_, rfl⟩, ?_⟩
      rw [← hc_proj t, geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨c_lift t, hmem, rfl⟩
    rw [hinter, Set.mem_singleton_iff] at hpt
    have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * 0) := by
      simpa [Circle.exp_zero] using hf_inj hpt
    obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp hexp
    exact ht m (by linarith)
  have hIoo_rhp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c_lift t ∈ rightHalfPlane hA := by
    intro t ht
    have hnot : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c_lift s ∉ axA := fun s hs ↦ hc_not_axA fun m hm ↦ by
      have h1 : (0 : ℝ) < (m : ℝ) := by linarith [hs.1, hm]
      have h2 : (m : ℝ) < (1 : ℝ) := by linarith [hs.2, hm]
      have h1z : (0 : ℤ) < m := by exact_mod_cast h1
      have h2z : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hcov_hp : c_lift '' Set.Ioo (0 : ℝ) 1 ⊆ rightHalfPlane hA ∪ leftHalfPlane hA := by
      rintro _ ⟨s, hs, rfl⟩
      have hu : c_lift s ∈ rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases hu with (h | h) | h
      · exact Or.inl h
      · exact absurd (haxA_def.symm ▸ h) (hnot s hs)
      · exact Or.inr h
    by_contra hnr
    have hnl : c_lift t ∈ leftHalfPlane hA := (hcov_hp ⟨t, ht, rfl⟩).resolve_left hnr
    have hη_mem : η' / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hη'_pos, by linarith⟩
    have hη_r : c_lift (η' / 2) ∈ rightHalfPlane hA :=
      hc_pos_rhp ⟨half_pos hη'_pos, half_lt_self hη'_pos⟩
    obtain ⟨w, -, hw1, hw2⟩ := (isPreconnected_Ioo.image c_lift c_lift.continuous.continuousOn)
      (rightHalfPlane hA) (leftHalfPlane hA) (isOpen_rightHalfPlane hA) (isOpen_leftHalfPlane hA)
      hcov_hp ⟨c_lift (η' / 2), ⟨η' / 2, hη_mem, rfl⟩, hη_r⟩ ⟨c_lift t, ⟨t, ht, rfl⟩, hnl⟩
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA) hw1 hw2
  have hIoo_lhp : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, c_lift t ∈ leftHalfPlane hA := by
    intro t ht
    have hnot : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, c_lift s ∉ axA := fun s hs ↦ hc_not_axA fun m hm ↦ by
      have h1 : (-1 : ℝ) < (m : ℝ) := by linarith [hs.1, hm]
      have h2 : (m : ℝ) < (0 : ℝ) := by linarith [hs.2, hm]
      have h1z : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2z : m < (0 : ℤ) := by exact_mod_cast h2
      omega
    have hcov_hp : c_lift '' Set.Ioo (-1 : ℝ) 0 ⊆ rightHalfPlane hA ∪ leftHalfPlane hA := by
      rintro _ ⟨s, hs, rfl⟩
      have hu : c_lift s ∈ rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases hu with (h | h) | h
      · exact Or.inl h
      · exact absurd (haxA_def.symm ▸ h) (hnot s hs)
      · exact Or.inr h
    by_contra hnl
    have hnr : c_lift t ∈ rightHalfPlane hA := (hcov_hp ⟨t, ht, rfl⟩).resolve_right hnl
    have hη_mem : -(η' / 2) ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨by linarith, neg_lt_zero.mpr (half_pos hη'_pos)⟩
    have hη_l : c_lift (-(η' / 2)) ∈ leftHalfPlane hA :=
      hc_neg_lhp ⟨by linarith [half_lt_self hη'_pos], neg_lt_zero.mpr (half_pos hη'_pos)⟩
    obtain ⟨w, -, hw1, hw2⟩ := (isPreconnected_Ioo.image c_lift c_lift.continuous.continuousOn)
      (rightHalfPlane hA) (leftHalfPlane hA) (isOpen_rightHalfPlane hA) (isOpen_leftHalfPlane hA)
      hcov_hp ⟨c_lift t, ⟨t, ht, rfl⟩, hnr⟩ ⟨c_lift (-(η' / 2)), ⟨-(η' / 2), hη_mem, rfl⟩, hη_l⟩
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA) hw1 hw2
  have hc_neg_mem : c_lift (-(η' / 2)) ∈ leftHalfPlane hA :=
    hIoo_lhp (-(η' / 2)) ⟨by linarith, neg_lt_zero.mpr (half_pos hη'_pos)⟩
  have hc_pos_mem : c_lift (1 - η' / 2) ∈ rightHalfPlane hA :=
    hIoo_rhp (1 - η' / 2) ⟨by linarith, by linarith⟩
  have hc_shift : (γ : PSL(2, ℝ)) • c_lift (-(η' / 2)) = c_lift (1 - η' / 2) := by
    have h := hc_per (-(η' / 2))
    rw [show -(η' / 2) + 1 = 1 - η' / 2 by ring] at h
    exact h.symm
  have hγ_ne : (γ : PSL(2, ℝ)) ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hc_shift
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA)
      (hc_shift ▸ hc_pos_mem) hc_neg_mem
  have h_ess : IsEssentialSimpleClosedCurve (Set.range f) := by
    let e : Circle ≃ₜ Set.range f :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun u ↦ ⟨f u, u, rfl⟩)
          ⟨fun a b h ↦ hf_inj (congrArg Subtype.val h), fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩)
        (continuous_induced_rng.mpr f.continuous)
    refine ⟨⟨e⟩, fun ⟨x, ⟨H⟩⟩ ↦ hγ_ne ?_⟩
    refine (nullhomotopic_circleMap_iff_deck_eq_one hg hc_proj hc_per).mp ⟨x, ⟨?_⟩⟩
    exact
      { toFun := fun p ↦ H (p.1, e p.2)
        continuous_toFun :=
          H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
        map_zero_left := fun u ↦ H.apply_zero (e u)
        map_one_left := fun u ↦ H.apply_one (e u) }
  have hγ_ax_ne : (γ : PSL(2, ℝ)) • axA ≠ axA := by
    intro heq
    have hstab : (γ : PSL(2, ℝ)) ∈ axisStabilizer g hg rA.γ rA.mem rA.ne_one := ⟨γ.2, heq⟩
    obtain ⟨γ₀, hγ₀prim, hγ₀gen, _⟩ := exists_primitive_generator_axisStabilizer hg rA.mem rA.ne_one
    have hγ₀_ax : hyperbolicAxis g hg γ₀ hγ₀prim.1 hγ₀prim.2.1 = axA :=
      (hyperbolicAxis_eq_of_smul_eq hg hγ₀prim.1 hγ₀prim.2.1
        ((hγ₀gen ▸ Subgroup.mem_zpowers γ₀ :
          γ₀ ∈ axisStabilizer g hg rA.γ rA.mem rA.ne_one).2)).symm
    have hγ₀_eq := eq_or_eq_inv_of_isPrimitiveHyp_of_axis_eq hg hγ₀prim rA.prim hγ₀_ax
    rw [hγ₀gen] at hstab
    have hpow : (γ : PSL(2, ℝ)) ∈ Subgroup.zpowers rA.γ := by
      rcases hγ₀_eq with h1 | h1
      · exact h1 ▸ hstab
      · rw [h1, Subgroup.zpowers_inv]; exact hstab
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hpow
    have hR_eq : geodesicCoordR hA ((γ : PSL(2, ℝ)) • c_lift (-(η' / 2))) =
        geodesicCoordR hA (c_lift (-(η' / 2))) := by
      rw [← hm]; exact geodesicCoordR_zpow_smul hg rA.mem rA.ne_one m _
    rw [hc_shift] at hR_eq
    have hposR : 0 < geodesicCoordR hA (c_lift (1 - η' / 2)) :=
      div_pos ((mem_rightHalfPlane_iff hA _).mp hc_pos_mem) (hA⁻¹ • c_lift (1 - η' / 2)).im_pos
    have hnegR : geodesicCoordR hA (c_lift (-(η' / 2))) < 0 :=
      div_neg_of_neg_of_pos ((mem_leftHalfPlane_iff hA _).mp hc_neg_mem)
        (hA⁻¹ • c_lift (-(η' / 2))).im_pos
    linarith
  have hγ_ax_disj : Disjoint ((γ : PSL(2, ℝ)) • axA) axA :=
    (rA.axis_disj (γ : PSL(2, ℝ)) γ.2).resolve_left hγ_ax_ne
  have hγinv_ax_ne : (γ : PSL(2, ℝ))⁻¹ • axA ≠ axA := fun heq ↦ hγ_ax_ne <| by
    have := congrArg ((γ : PSL(2, ℝ)) • ·) heq
    rw [smul_inv_smul] at this; exact this.symm
  have hγinv_ax_disj : Disjoint ((γ : PSL(2, ℝ))⁻¹ • axA) axA :=
    (rA.axis_disj (γ : PSL(2, ℝ))⁻¹ ((hyperbolicSurfaceGroup g hg).inv_mem γ.2)).resolve_left
      hγinv_ax_ne
  have hγ_c0_ax : (γ : PSL(2, ℝ)) • c_lift 0 ∈ (γ : PSL(2, ℝ)) • axA :=
    ⟨c_lift 0, hc0.symm ▸ hz₀_ax, rfl⟩
  have hγ_c0_rhp : (γ : PSL(2, ℝ)) • c_lift 0 ∈ rightHalfPlane hA := by
    have h1 : (γ : PSL(2, ℝ)) • c_lift 0 = c_lift 1 := (hc_per 0).symm.trans (by ring_nf)
    have hu : (γ : PSL(2, ℝ)) • c_lift 0 ∈
        rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
      rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
    rcases hu with (hr | hax) | hl
    · exact hr
    · exact absurd (haxA_def.symm ▸ hax) (Set.disjoint_left.mp hγ_ax_disj hγ_c0_ax)
    · exfalso
      have hopen : IsOpen (c_lift ⁻¹' leftHalfPlane hA) :=
        (isOpen_leftHalfPlane hA).preimage c_lift.continuous
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 1 (by rwa [Set.mem_preimage, ← h1])
      set s : ℝ := 1 - min (ε / 2) (1 / 2)
      have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε_pos) (by norm_num)
      exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA)
        (hIoo_rhp s ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩)
        (hε_sub (by rw [Metric.mem_ball, Real.dist_eq, show s - 1 = -min (ε / 2) (1 / 2) by ring,
          abs_neg, abs_of_pos hmin_pos]; linarith [min_le_left (ε / 2) (1 / 2)]))
  have hγ_ax_sub_rhp : (γ : PSL(2, ℝ)) • Set.range (geodesicLine hA) ⊆ rightHalfPlane hA := by
    rw [← haxA_def]
    have hconn : IsPreconnected ((γ : PSL(2, ℝ)) • axA) :=
      (haxA_def.symm ▸
        (isConnected_range (isometry_geodesicLine hA).continuous).isPreconnected).image _
        (continuous_const_smul (γ : PSL(2, ℝ))).continuousOn
    intro z hz
    by_contra hnr
    have hcov_hp : (γ : PSL(2, ℝ)) • axA ⊆ rightHalfPlane hA ∪ leftHalfPlane hA := fun w hw ↦ by
      have hu : w ∈ rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases hu with (hr | hax) | hl
      · exact Or.inl hr
      · exact absurd (haxA_def.symm ▸ hax) (Set.disjoint_left.mp hγ_ax_disj hw)
      · exact Or.inr hl
    obtain ⟨w, -, hw1, hw2⟩ := hconn (rightHalfPlane hA) (leftHalfPlane hA)
      (isOpen_rightHalfPlane hA) (isOpen_leftHalfPlane hA) hcov_hp
      ⟨_, hγ_c0_ax, hγ_c0_rhp⟩ ⟨z, hz, (hcov_hp hz).resolve_left hnr⟩
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA) hw1 hw2
  have hγinv_ax_sub_lhp : (γ : PSL(2, ℝ))⁻¹ • axA ⊆ leftHalfPlane hA := by
    have hconn : IsPreconnected ((γ : PSL(2, ℝ))⁻¹ • axA) :=
      (haxA_def.symm ▸
        (isConnected_range (isometry_geodesicLine hA).continuous).isPreconnected).image _
        (continuous_const_smul (γ : PSL(2, ℝ))⁻¹).continuousOn
    have hγinv_c0_ax : (γ : PSL(2, ℝ))⁻¹ • c_lift 0 ∈ (γ : PSL(2, ℝ))⁻¹ • axA :=
      ⟨c_lift 0, hc0.symm ▸ hz₀_ax, rfl⟩
    have hγinv_c0_lhp : (γ : PSL(2, ℝ))⁻¹ • c_lift 0 ∈ leftHalfPlane hA := by
      have h1 : (γ : PSL(2, ℝ))⁻¹ • c_lift 0 = c_lift (-1) := by
        have hp := hc_per (-1); rw [show (-1 : ℝ) + 1 = 0 by ring] at hp
        rw [hp, Subgroup.smul_def, inv_smul_smul]
      have hu : (γ : PSL(2, ℝ))⁻¹ • c_lift 0 ∈
          rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases hu with (hr | hax) | hl
      · exfalso
        have hopen : IsOpen (c_lift ⁻¹' rightHalfPlane hA) :=
          (isOpen_rightHalfPlane hA).preimage c_lift.continuous
        obtain ⟨ε, hε_pos, hε_sub⟩ :=
          Metric.isOpen_iff.mp hopen (-1) (by rwa [Set.mem_preimage, ← h1])
        set s : ℝ := -1 + min (ε / 2) (1 / 2)
        have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε_pos) (by norm_num)
        exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA)
          (hε_sub (by
            rw [Metric.mem_ball, Real.dist_eq, show s - (-1) = min (ε / 2) (1 / 2) by ring,
            abs_of_pos hmin_pos]; linarith [min_le_left (ε / 2) (1 / 2)]))
          (hIoo_lhp s ⟨by linarith, by linarith [min_le_right (ε / 2) (1 / 2)]⟩)
      · exact absurd (haxA_def.symm ▸ hax) (Set.disjoint_left.mp hγinv_ax_disj hγinv_c0_ax)
      · exact hl
    intro z hz
    by_contra hnl
    have hcov_hp : (γ : PSL(2, ℝ))⁻¹ • axA ⊆ rightHalfPlane hA ∪ leftHalfPlane hA := fun w hw ↦ by
      have hu : w ∈ rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases hu with (hr | hax) | hl
      · exact Or.inl hr
      · exact absurd (haxA_def.symm ▸ hax) (Set.disjoint_left.mp hγinv_ax_disj hw)
      · exact Or.inr hl
    obtain ⟨w, -, hw1, hw2⟩ := hconn (rightHalfPlane hA) (leftHalfPlane hA)
      (isOpen_rightHalfPlane hA) (isOpen_leftHalfPlane hA) hcov_hp
      ⟨z, hz, (hcov_hp hz).resolve_right hnl⟩ ⟨_, hγinv_c0_ax, hγinv_c0_lhp⟩
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA) hw1 hw2
  have hγ_rhp_sub : (γ : PSL(2, ℝ)) • rightHalfPlane hA ⊆ rightHalfPlane hA := by
    have hdisj_ax : Disjoint ((γ : PSL(2, ℝ)) • rightHalfPlane hA) axA := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hax
      exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA)
        hw (hγinv_ax_sub_lhp ⟨(γ : PSL(2, ℝ)) • w, hax, inv_smul_smul _ _⟩)
    have hconn : IsPreconnected ((γ : PSL(2, ℝ)) • rightHalfPlane hA) :=
      (isPreconnected_rightHalfPlane hA).image _
        (continuous_const_smul (γ : PSL(2, ℝ))).continuousOn
    have hcov_hp : (γ : PSL(2, ℝ)) • rightHalfPlane hA ⊆
        rightHalfPlane hA ∪ leftHalfPlane hA := fun w hw ↦ by
      have hu : w ∈ rightHalfPlane hA ∪ Set.range (geodesicLine hA) ∪ leftHalfPlane hA := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      rcases hu with (hr | hax) | hl
      · exact Or.inl hr
      · exact absurd (haxA_def.symm ▸ hax) (Set.disjoint_left.mp hdisj_ax hw)
      · exact Or.inr hl
    have hopen : IsOpen ((fun t : ℝ ↦ (γ : PSL(2, ℝ)) • c_lift t) ⁻¹' rightHalfPlane hA) :=
      (isOpen_rightHalfPlane hA).preimage
        ((continuous_const_smul (γ : PSL(2, ℝ))).comp c_lift.continuous)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 0 hγ_c0_rhp
    set s : ℝ := min (ε / 2) (η' / 2)
    have hs_pos : 0 < s := lt_min (half_pos hε_pos) (half_pos hη'_pos)
    have hw_mem : (γ : PSL(2, ℝ)) • c_lift s ∈ (γ : PSL(2, ℝ)) • rightHalfPlane hA :=
      ⟨c_lift s, hc_pos_rhp ⟨hs_pos, (min_le_right _ _).trans_lt (half_lt_self hη'_pos)⟩, rfl⟩
    have hw_rhp : (γ : PSL(2, ℝ)) • c_lift s ∈ rightHalfPlane hA :=
      hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
                 exact (min_le_left _ _).trans_lt (half_lt_self hε_pos))
    intro z hz
    by_contra hnr
    obtain ⟨w, -, hw1, hw2⟩ := hconn (rightHalfPlane hA) (leftHalfPlane hA)
      (isOpen_rightHalfPlane hA) (isOpen_leftHalfPlane hA) hcov_hp
      ⟨_, hw_mem, hw_rhp⟩ ⟨z, hz, (hcov_hp hz).resolve_left hnr⟩
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane hA) hw1 hw2
  obtain ⟨z_int, hz_intγ, hz_intA⟩ :=
    halfPlane_nesting_right_inter_axis hg γ.2 hγ_ne rA.mem rA.ne_one hγ_ax_sub_rhp hγ_rhp_sub
  have hG_inter_ne : (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hγ_ne ∩ geodesicSet hg α).Nonempty :=
    ⟨hyperbolicSurfaceProj g hg z_int,
      by rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨z_int, hz_intγ, rfl⟩,
      by
        rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨z_int, hz_intA, rfl⟩⟩
  have hprim : IsPrimitiveHyp g hg (γ : PSL(2, ℝ)) :=
    isPrimitiveHyp_of_injective_circleMap hg hf_inj hγ_ne hc_proj hc_per
  have hax_disj := axis_disjoint_of_injective_circleMap hg hf_inj hγ_ne hc_proj hc_per
  have hiso := isAmbientlyIsotopicSet_closedGeodesicSet_of_equivariant_lift hg hf_inj hγ_ne
    hc_proj hc_per
  refine ⟨h_ess, ?_⟩
  set ζ : EssentialCurveClass (HyperbolicSurface g hg) := EssentialCurveClass.mk (Set.range f) h_ess
  have hG_eq : closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hγ_ne = geodesicSet hg ζ :=
    closedGeodesicSet_eq_geodesicSet_of_mk_eq hg γ.2 hγ_ne hprim hax_disj
      (EssentialCurveClass.mk_eq_mk_iff.mpr hiso.symm)
  have hζ_ne_α : ζ ≠ α := by
    intro hEq
    have hGe : closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hγ_ne = geodesicSet hg α :=
      hG_eq.trans (congrArg _ hEq)
    have haxγ_ne_axA : hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne ≠ axA := fun heq ↦
      hγ_ax_ne (by rw [← heq, smul_hyperbolicAxis_self])
    obtain ⟨ρ₀, hρ₀, hsep⟩ :=
      exists_pos_dist_between_disjoint_axis_translates hg rA.mem rA.ne_one rA.axis_disj
    have hpre : hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne ⊆
        ⋃ δ : hyperbolicSurfaceGroup g hg, (δ : PSL(2, ℝ)) • axA := fun z hz ↦ by
      have hp : hyperbolicSurfaceProj g hg z ∈ geodesicSet hg α := by
        rw [← hGe, closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨z, hz, rfl⟩
      rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis] at hp
      obtain ⟨w, hwA, hwp⟩ := hp
      obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hwp.symm
      exact Set.mem_iUnion.mpr ⟨δ, w, hwA, hδ⟩
    let U₁ : Set ℍ := ⋃ w ∈ axA, Metric.ball w (ρ₀ / 2)
    let U₂ : Set ℍ := ⋃ (δ : hyperbolicSurfaceGroup g hg) (_ : (δ : PSL(2, ℝ)) • axA ≠ axA),
      ⋃ w ∈ (δ : PSL(2, ℝ)) • axA, Metric.ball w (ρ₀ / 2)
    have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hU₂_open : IsOpen U₂ :=
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hdisjU : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [U₁, U₂, Set.mem_iUnion, exists_prop] at hz1 hz2
      obtain ⟨w₁, hw₁, hd₁⟩ := hz1
      obtain ⟨δ, hδne, w₂, hw₂, hd₂⟩ := hz2
      have hsep' :=
        hsep δ 1 (by simpa [one_smul] using hδne) w₂ hw₂ w₁ (by simpa [one_smul] using hw₁)
      have htri := dist_triangle w₂ z w₁
      rw [Metric.mem_ball] at hd₁ hd₂
      rw [dist_comm w₂ z] at htri
      linarith
    have hcovU : hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne ⊆ U₁ ∪ U₂ := fun z hz ↦ by
      obtain ⟨δ, hδ⟩ := Set.mem_iUnion.mp (hpre hz)
      by_cases hδeq : (δ : PSL(2, ℝ)) • axA = axA
      · exact Or.inl (Set.mem_biUnion (hδeq ▸ hδ) (Metric.mem_ball_self (half_pos hρ₀)))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨δ, Set.mem_iUnion.mpr ⟨hδeq,
          Set.mem_biUnion hδ (Metric.mem_ball_self (half_pos hρ₀))⟩⟩)
    have haxγ_sub_axA : hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne ⊆ axA := fun z hz ↦ by
      have hz_U₁ : z ∈ U₁ := by
        by_contra hnot
        have hz_U₂ : z ∈ U₂ := (hcovU hz).resolve_left hnot
        have hconn : IsPreconnected (hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne) := by
          rw [hyperbolicAxis_def]
          exact (isConnected_range (isometry_geodesicLine _).continuous).isPreconnected
        obtain ⟨w, -, hw1, hw2⟩ := hconn U₁ U₂ hU₁_open hU₂_open hcovU
          ⟨z_int, hz_intγ,
            Set.mem_biUnion (haxA_def.symm ▸ hz_intA) (Metric.mem_ball_self (half_pos hρ₀))⟩
          ⟨z, hz, hz_U₂⟩
        exact Set.disjoint_left.mp hdisjU hw1 hw2
      obtain ⟨δ, hδ⟩ := Set.mem_iUnion.mp (hpre hz)
      by_cases hδeq : (δ : PSL(2, ℝ)) • axA = axA
      · exact hδeq ▸ hδ
      · exfalso
        exact Set.disjoint_left.mp hdisjU hz_U₁
          (Set.mem_iUnion.mpr ⟨δ, Set.mem_iUnion.mpr ⟨hδeq,
            Set.mem_biUnion hδ (Metric.mem_ball_self (half_pos hρ₀))⟩⟩)
    have hsub_sing : (hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne ∩ axA).Subsingleton :=
      geodesicLine_inter_subsingleton haxγ_ne_axA
    have h01 : geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne) 0 ≠
        geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hγ_ne) 1 := fun h ↦ by
      have := (isometry_geodesicLine _).injective h; norm_num at this
    exact h01 (hsub_sing ⟨⟨0, rfl⟩, haxγ_sub_axA ⟨0, rfl⟩⟩ ⟨⟨1, rfl⟩, haxγ_sub_axA ⟨1, rfl⟩⟩)
  refine ⟨hζ_ne_α, ?_⟩
  have henc_eq : geomIntersectionNum ζ α = (geodesicSet hg ζ ∩ geodesicSet hg α).encard :=
    geomIntersectionNum_eq_encard_geodesicSet hg hζ_ne_α
  have henc_le : (geodesicSet hg ζ ∩ geodesicSet hg α).encard ≤ 1 := by
    calc (geodesicSet hg ζ ∩ geodesicSet hg α).encard
        = geomIntersectionNum ζ α := henc_eq.symm
      _ ≤ (Set.range f ∩ geodesicSet hg α).encard :=
          geomIntersectionNum_le_encard rfl (mk_geodesicSet hg α)
      _ = ({f 1} : Set (HyperbolicSurface g hg)).encard := by rw [hinter]
      _ = 1 := Set.encard_singleton (f 1)
  have henc_pos : 1 ≤ (geodesicSet hg ζ ∩ geodesicSet hg α).encard :=
    Set.one_le_encard_iff_nonempty.mpr (hG_eq ▸ hG_inter_ne)
  have henc_one : (geodesicSet hg ζ ∩ geodesicSet hg α).encard = 1 :=
    le_antisymm henc_le henc_pos
  rw [Set.ncard_def, henc_one]; rfl

/-- **Transverse single-crossing criterion** (arbitrary basepoint `u₀ : Circle` and crossing sign
`posSide : Bool`): if an injective loop `f : C(Circle, HyperbolicSurface g hg)` meets
`geodesicSet hg α` only at `f u₀` and crosses from one side of an open geodesic collar around
`geodesicSet hg α` to the other side near `u₀`, then `Set.range f` is essential, its class `ζ` is
distinct from `α`, and `(geodesicSet hg ζ ∩ geodesicSet hg α).ncard = 1`. -/
theorem exists_essential_and_inter_eq_one_of_collar_crossing {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg))
    {δ η : ℝ} (hδ : 0 < δ) (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    (hφ_oe : let rA := geodesicRep hg α
      Topology.IsOpenEmbedding (fun q : Circle × Set.Ioo (-δ) δ ↦
        annularCoverProj hg rA.γ rA.mem rA.ne_one
          ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))))
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {u₀ : Circle} (posSide : Bool)
    (hinter : Set.range f ∩ geodesicSet hg α = {f u₀})
    (hside₁ : ∀ t ∈ Set.Ioo (0 : ℝ) η,
      let rA := geodesicRep hg α
      f (u₀ * Circle.exp (2 * Real.pi * t)) ∈
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg rA.γ rA.mem rA.ne_one
            ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))) ''
          (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | if posSide then 0 < r.1 else r.1 < 0}))
    (hside₂ : ∀ t ∈ Set.Ioo (-η) (0 : ℝ),
      let rA := geodesicRep hg α
      f (u₀ * Circle.exp (2 * Real.pi * t)) ∈
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg rA.γ rA.mem rA.ne_one
            ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))) ''
          (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | if posSide then r.1 < 0 else 0 < r.1})) :
    ∃ h_ess : IsEssentialSimpleClosedCurve (Set.range f),
      let ζ := EssentialCurveClass.mk (Set.range f) h_ess
      ζ ≠ α ∧ (geodesicSet hg ζ ∩ geodesicSet hg α).ncard = 1 := by
  let rot : Circle ≃ₜ Circle :=
    if posSide then Homeomorph.mulLeft u₀
    else (Homeomorph.inv Circle).trans (Homeomorph.mulLeft u₀)
  let f' : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ f (rot u), f.continuous.comp rot.continuous⟩
  have hf'_inj : Function.Injective f' := hf_inj.comp rot.injective
  have hf'_rg : Set.range f' = Set.range f :=
    rot.surjective.range_comp f
  have hf'1 : f' 1 = f u₀ := by
    cases posSide <;> simp [f', rot]
  have hinter' : Set.range f' ∩ geodesicSet hg α = {f' 1} := by
    rw [hf'_rg, hf'1]; exact hinter
  have hpos' : ∀ t ∈ Set.Ioo (0 : ℝ) η,
      let rA := geodesicRep hg α
      f' (Circle.exp (2 * Real.pi * t)) ∈
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg rA.γ rA.mem rA.ne_one
            ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))) ''
          (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | 0 < r.1}) := by
    intro t ht
    cases posSide
    · have h1 : f' (Circle.exp (2 * Real.pi * t)) = f (u₀ * Circle.exp (2 * Real.pi * (-t))) := by
        change f (u₀ * (Circle.exp (2 * Real.pi * t))⁻¹) = _
        rw [← Circle.exp_neg, mul_neg]
      rw [h1]
      simpa using hside₂ (-t) ⟨by linarith [ht.2], neg_lt_zero.mpr ht.1⟩
    · have h1 : f' (Circle.exp (2 * Real.pi * t)) = f (u₀ * Circle.exp (2 * Real.pi * t)) := rfl
      rw [h1]
      simpa using hside₁ t ht
  have hneg' : ∀ t ∈ Set.Ioo (-η) (0 : ℝ),
      let rA := geodesicRep hg α
      f' (Circle.exp (2 * Real.pi * t)) ∈
        (fun q : Circle × Set.Ioo (-δ) δ ↦
          annularCoverProj hg rA.γ rA.mem rA.ne_one
            ((annularCoverHomeo hg rA.γ rA.mem rA.ne_one).symm (q.1, q.2.1))) ''
          (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | r.1 < 0}) := by
    intro t ht
    cases posSide
    · have h1 : f' (Circle.exp (2 * Real.pi * t)) = f (u₀ * Circle.exp (2 * Real.pi * (-t))) := by
        change f (u₀ * (Circle.exp (2 * Real.pi * t))⁻¹) = _
        rw [← Circle.exp_neg, mul_neg]
      rw [h1]
      simpa using hside₁ (-t) ⟨neg_pos.mpr ht.2, by linarith [ht.1]⟩
    · have h1 : f' (Circle.exp (2 * Real.pi * t)) = f (u₀ * Circle.exp (2 * Real.pi * t)) := rfl
      rw [h1]
      simpa using hside₂ t ht
  obtain ⟨h_ess', hne', hcard'⟩ :=
    exists_essential_and_inter_eq_one_of_collar_crossing_pos hg α hδ hη_pos hη_lt hφ_oe hf'_inj
      hinter' hpos' hneg'
  refine ⟨hf'_rg ▸ h_ess', ?_⟩
  have hmk : EssentialCurveClass.mk (Set.range f) (hf'_rg ▸ h_ess') =
      EssentialCurveClass.mk (Set.range f') h_ess' := by
    rw [EssentialCurveClass.mk_eq_mk_iff, hf'_rg]; exact IsAmbientlyIsotopicSet.refl _
  rw [hmk]; exact ⟨hne', hcard'⟩

end CollarCrossing

/-! ### Section 2: Relative Non-Separation from a 1-Crossing Dual Curve -/

section RelNonSeparating

private lemma isConnected_sdiff_singleton_of_isSimpleClosedCurve_core {X : Type*}
    [TopologicalSpace X] {D : Set X} (hD : IsSimpleClosedCurve D) {x : X} (hx : x ∈ D) :
    IsConnected (D \ {x}) := by
  obtain ⟨φ⟩ := hD
  let u₀ : Circle := φ.symm ⟨x, hx⟩
  have hconn := Homeomorph.MappingClassGroup.isConnected_circle_sdiff_singleton u₀
  have himg : (fun u : Circle ↦ (φ u : X)) '' ({u₀}ᶜ : Set Circle) = D \ {x} := by
    ext y; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(φ u).2, fun hEq ↦ hu ?_⟩
      have h1 : φ u = ⟨x, hx⟩ := Subtype.ext hEq
      have h2 := congrArg φ.symm h1
      rwa [φ.symm_apply_apply] at h2
    · rintro ⟨hyD, hyx⟩
      refine ⟨φ.symm ⟨y, hyD⟩, fun hEq ↦ hyx ?_, congrArg Subtype.val (φ.apply_symm_apply _)⟩
      exact congrArg Subtype.val (φ.symm.injective hEq)
  rw [← himg]
  exact hconn.image _ (continuous_subtype_val.comp φ.continuous).continuousOn

/-- If `K ⊆ HyperbolicSurface g hg` is closed with `Kᶜ` connected, and `α, β` are essential curve
classes disjoint from `K` with `(geodesicSet hg α ∩ geodesicSet hg β).ncard = 1`, then
`(geodesicSet hg α ∪ K)ᶜ` is connected. -/
theorem isNonSeparatingRel_of_inter_eq_one_closed {g : ℕ} (hg : 2 ≤ g)
    {K : Set (HyperbolicSurface g hg)} (hK : IsClosed K) (hK_conn : IsConnected Kᶜ)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hα_disj : Disjoint (geodesicSet hg α) K) (hβ_disj : Disjoint (geodesicSet hg β) K)
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1) :
    IsConnected ((geodesicSet hg α ∪ K)ᶜ) := by
  set A := geodesicSet hg α
  set B := geodesicSet hg β
  have hA_ne_B : A ≠ B := by
    intro hAB
    rw [hAB, Set.inter_self] at hcard
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard
    exact not_isEssentialSimpleClosedCurve_singleton p (hp ▸ geodesicSet_isEssential hg β)
  obtain ⟨δ, hδ, hφ_oe, hφ_disj, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α hK hα_disj
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg :=
    fun q ↦ pA (eA.symm (q.1, q.2.1))
  have hφ_core' : φ '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = A := hφ_core
  let U_neg : Set (HyperbolicSurface g hg) := φ '' (Set.univ ×ˢ {t : Set.Ioo (-δ) δ | t.1 < 0})
  let U_pos : Set (HyperbolicSurface g hg) := φ '' (Set.univ ×ˢ {t : Set.Ioo (-δ) δ | 0 < t.1})
  have hU_neg_conn : IsConnected U_neg := by
    have hI : IsConnected {t : Set.Ioo (-δ) δ | t.1 < 0} := by
      let j : Set.Ioo (-δ) 0 → Set.Ioo (-δ) δ := fun t ↦ ⟨t.1, t.2.1, t.2.2.trans hδ⟩
      have hj_rng : Set.range j = {t : Set.Ioo (-δ) δ | t.1 < 0} := by
        ext t; exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2.2, fun ht ↦ ⟨⟨t.1, t.2.1, ht⟩, rfl⟩⟩
      rw [← hj_rng]
      have : ConnectedSpace (Set.Ioo (-δ) 0) :=
        Subtype.connectedSpace (isConnected_Ioo (neg_lt_zero.mpr hδ))
      exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
    exact (isConnected_univ.prod hI).image φ hφ_oe.continuous.continuousOn
  have hU_pos_conn : IsConnected U_pos := by
    have hI : IsConnected {t : Set.Ioo (-δ) δ | 0 < t.1} := by
      let j : Set.Ioo 0 δ → Set.Ioo (-δ) δ := fun t ↦ ⟨t.1, (neg_lt_zero.mpr hδ).trans t.2.1, t.2.2⟩
      have hj_rng : Set.range j = {t : Set.Ioo (-δ) δ | 0 < t.1} := by
        ext t; exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2.1, fun ht ↦ ⟨⟨t.1, ht, t.2.2⟩, rfl⟩⟩
      rw [← hj_rng]
      have : ConnectedSpace (Set.Ioo 0 δ) := Subtype.connectedSpace (isConnected_Ioo hδ)
      exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
    exact (isConnected_univ.prod hI).image φ hφ_oe.continuous.continuousOn
  have hU_neg_sub : U_neg ⊆ (A ∪ K)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ (hA | hKm)
    · rw [← hφ_core'] at hA
      obtain ⟨q₀, hq₀, heq⟩ := hA
      have h0 : q.2.1 = 0 := by rw [hφ_oe.injective heq.symm]; exact congrArg Subtype.val hq₀.2
      have hlt : q.2.1 < 0 := hq.2
      linarith
    · exact Set.disjoint_left.mp hφ_disj ⟨q, rfl⟩ hKm
  have hU_pos_sub : U_pos ⊆ (A ∪ K)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ (hA | hKm)
    · rw [← hφ_core'] at hA
      obtain ⟨q₀, hq₀, heq⟩ := hA
      have h0 : q.2.1 = 0 := by rw [hφ_oe.injective heq.symm]; exact congrArg Subtype.val hq₀.2
      have hgt : 0 < q.2.1 := hq.2
      linarith
    · exact Set.disjoint_left.mp hφ_disj ⟨q, rfl⟩ hKm
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hcover⟩ :=
    exists_crossing_lift_of_inter_eq_one hg rA.mem rA.ne_one rB.mem rB.ne_one hA_ne_B hcard
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set hB := hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one
  set Φ := crossCoordsHomeo hA (δ₀ * hB) hne₀ hint₀
  set x₀ := hyperbolicSurfaceProj g hg (Φ (0, 0))
  have hx₀_mem : x₀ ∈ A ∩ B := by
    refine ⟨?_, ?_⟩
    · rw [show A = closedGeodesicSet hg rA.γ rA.mem rA.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨Φ (0, 0), (crossCoordsHomeo_zero_mem hne₀ hint₀).1, rfl⟩
    · rw [show B = closedGeodesicSet hg rB.γ rB.mem rB.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨δ₀⁻¹ • Φ (0, 0), ?_,
        hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ (Φ (0, 0))⟩
      rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, ← geodesicCoordR_mul_smul δ₀,
        smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
  have hB_sdiff_sub : B \ {x₀} ⊆ (A ∪ K)ᶜ := fun y ⟨hyB, hyx⟩ hAK ↦
    hAK.elim (fun hyA ↦ hyx (hcover ⟨hyA, hyB⟩)) (Set.disjoint_left.mp hβ_disj hyB)
  have hB_sdiff_conn : IsConnected (B \ {x₀}) :=
    isConnected_sdiff_singleton_of_isSimpleClosedCurve_core
      (geodesicSet_isEssential hg β).1 hx₀_mem.2
  have hpt : ∀ r : ℝ, |r| < δ → r ≠ 0 →
      hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ B \ {x₀} ∧
        (r < 0 → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_neg) ∧
        (0 < r → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_pos) := by
    intro r hr hne0
    have hrIoo : r ∈ Set.Ioo (-δ) δ := abs_lt.mp hr
    have hmemB : hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ B := by
      rw [show B = closedGeodesicSet hg rB.γ rB.mem rB.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨δ₀⁻¹ • Φ (r, 0), ?_,
        hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ (Φ (r, 0))⟩
      rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, ← geodesicCoordR_mul_smul δ₀,
        smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
    have hφ_eq : φ ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1,
        ⟨r, hrIoo⟩) = hyperbolicSurfaceProj g hg (Φ (r, 0)) := by
      have h2 : (eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).2 = r := by
        change (annularCoverHomeo hg rA.γ rA.mem rA.ne_one _).2 = r
        rw [annularCoverHomeo_apply_geodesicCoord hg rA.mem rA.ne_one,
          geodesicCoordR_crossCoordsHomeo_left]
      have hpair : ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1, r) =
          eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0))) :=
        Prod.ext rfl h2.symm
      change pA (eA.symm ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1, r)) = _
      rw [hpair, eA.symm_apply_apply]
      exact annularCoverProj_quot hg rA.mem rA.ne_one (Φ (r, 0))
    have hneg : r < 0 → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_neg := fun hlt ↦
      ⟨(_, ⟨r, hrIoo⟩), ⟨trivial, hlt⟩, hφ_eq⟩
    have hpos : 0 < r → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_pos := fun hgt ↦
      ⟨(_, ⟨r, hrIoo⟩), ⟨trivial, hgt⟩, hφ_eq⟩
    have hnotA : hyperbolicSurfaceProj g hg (Φ (r, 0)) ∉ A := fun hmemA ↦ by
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hU_neg_sub (hneg hlt) (Or.inl hmemA)
      · exact hU_pos_sub (hpos hgt) (Or.inl hmemA)
    exact ⟨⟨hmemB, fun heq ↦ hnotA (heq ▸ hx₀_mem.1)⟩, hneg, hpos⟩
  have h1 := hpt (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    (neg_ne_zero.mpr (half_pos hδ).ne')
  have h2 := hpt (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ) (half_pos hδ).ne'
  let C : Set (HyperbolicSurface g hg) := U_neg ∪ (B \ {x₀}) ∪ U_pos
  have hC_conn : IsConnected C :=
    (hU_neg_conn.union ⟨_, h1.2.1 (neg_lt_zero.mpr (half_pos hδ)), h1.1⟩ hB_sdiff_conn).union
      ⟨_, Or.inr h2.1, h2.2.2 (half_pos hδ)⟩ hU_pos_conn
  have hC_sub : C ⊆ (A ∪ K)ᶜ :=
    Set.union_subset (Set.union_subset hU_neg_sub hB_sdiff_sub) hU_pos_sub
  refine ⟨hC_conn.nonempty.mono hC_sub, ?_⟩
  intro V₁ V₂ hV₁ hV₂ hcov hne1 hne2
  by_contra hdisjV
  rw [Set.not_nonempty_iff_eq_empty] at hdisjV
  have hC_cov : C ⊆ V₁ ∪ V₂ := hC_sub.trans hcov
  have hC_side : C ⊆ V₁ ∨ C ⊆ V₂ := by
    by_cases h1C : (C ∩ V₁).Nonempty
    · by_cases h2C : (C ∩ V₂).Nonempty
      · obtain ⟨y, hyC, hy1, hy2⟩ := hC_conn.isPreconnected V₁ V₂ hV₁ hV₂ hC_cov h1C h2C
        have : y ∈ (A ∪ K)ᶜ ∩ (V₁ ∩ V₂) := ⟨hC_sub hyC, hy1, hy2⟩
        rw [hdisjV] at this; exact (Set.notMem_empty y this).elim
      · left; intro y hyC
        exact (hC_cov hyC).resolve_right fun hy2 ↦ h2C ⟨y, hyC, hy2⟩
    · right; intro y hyC
      exact (hC_cov hyC).resolve_left fun hy1 ↦ h1C ⟨y, hyC, hy1⟩
  have hAK_closed : IsClosed (A ∪ K) :=
    ((geodesicSet_isEssential hg α).1.isCompact.isClosed).union hK
  have hsep : ∀ W₁ W₂ : Set (HyperbolicSurface g hg),
      IsOpen W₁ → IsOpen W₂ → (A ∪ K)ᶜ ⊆ W₁ ∪ W₂ → (A ∪ K)ᶜ ∩ (W₁ ∩ W₂) = ∅ →
      ((A ∪ K)ᶜ ∩ W₂).Nonempty → C ⊆ W₁ → False := by
    intro W₁ W₂ hW₁ hW₂ hWcov hWdisj hW₂ne hCW₁
    let W₂' : Set (HyperbolicSurface g hg) := W₂ ∩ (A ∪ K)ᶜ
    have hW₂'_open : IsOpen W₂' := hW₂.inter hAK_closed.isOpen_compl
    let W₁' : Set (HyperbolicSurface g hg) := (W₁ ∩ (A ∪ K)ᶜ) ∪ Set.range φ
    have hW₁'_open : IsOpen W₁' := (hW₁.inter hAK_closed.isOpen_compl).union hφ_oe.isOpen_range
    have hW_disj : Disjoint W₁' W₂' := by
      rw [Set.disjoint_left]
      rintro y (⟨hy1, hyAc⟩ | ⟨q, rfl⟩) ⟨hy2, hyAc'⟩
      · have : y ∈ (A ∪ K)ᶜ ∩ (W₁ ∩ W₂) := ⟨hyAc, hy1, hy2⟩
        rw [hWdisj] at this; exact (Set.notMem_empty y this).elim
      · rcases lt_trichotomy q.2.1 0 with hlt | heq0 | hgt
        · have hy1 : φ q ∈ W₁ := hCW₁ (Or.inl (Or.inl ⟨q, ⟨trivial, hlt⟩, rfl⟩))
          have : φ q ∈ (A ∪ K)ᶜ ∩ (W₁ ∩ W₂) := ⟨hyAc', hy1, hy2⟩
          rw [hWdisj] at this; exact (Set.notMem_empty _ this).elim
        · exact hyAc' (Or.inl (hφ_core' ▸ ⟨q, ⟨trivial, Subtype.ext heq0⟩, rfl⟩))
        · have hy1 : φ q ∈ W₁ := hCW₁ (Or.inr ⟨q, ⟨trivial, hgt⟩, rfl⟩)
          have : φ q ∈ (A ∪ K)ᶜ ∩ (W₁ ∩ W₂) := ⟨hyAc', hy1, hy2⟩
          rw [hWdisj] at this; exact (Set.notMem_empty _ this).elim
    have hW_cov : Kᶜ ⊆ W₁' ∪ W₂' := fun y hyKc ↦ by
      by_cases hyA : y ∈ A
      · left; right; rw [← hφ_core'] at hyA; obtain ⟨q, _, rfl⟩ := hyA; exact ⟨q, rfl⟩
      · have hyAKc : y ∈ (A ∪ K)ᶜ := fun h ↦ h.elim hyA hyKc
        rcases hWcov hyAKc with hy1 | hy2
        · left; left; exact ⟨hy1, hyAKc⟩
        · right; exact ⟨hy2, hyAKc⟩
    have hW₁'_ne : (Kᶜ ∩ W₁').Nonempty := by
      obtain ⟨y, hyA⟩ := (geodesicSet_isEssential hg α).1.nonempty
      have hyKc : y ∈ Kᶜ := Set.disjoint_left.mp hα_disj hyA
      rw [← hφ_core] at hyA; obtain ⟨q, _, rfl⟩ := hyA
      exact ⟨φ q, hyKc, Or.inr ⟨q, rfl⟩⟩
    have hW₂'_ne : (Kᶜ ∩ W₂').Nonempty := by
      obtain ⟨y, hyAKc, hy2⟩ := hW₂ne
      exact ⟨y, fun hyK ↦ hyAKc (Or.inr hyK), hy2, hyAKc⟩
    obtain ⟨y, -, hy1, hy2⟩ :=
      hK_conn.isPreconnected W₁' W₂' hW₁'_open hW₂'_open hW_cov hW₁'_ne hW₂'_ne
    exact Set.disjoint_left.mp hW_disj hy1 hy2
  rcases hC_side with hC1 | hC2
  · exact hsep V₁ V₂ hV₁ hV₂ hcov hdisjV hne2 hC1
  · exact hsep V₂ V₁ hV₂ hV₁ (by rwa [Set.union_comm V₂ V₁])
      (by rwa [Set.inter_comm V₂ V₁]) hne1 hC2

end RelNonSeparating

end TopologicalSpace
