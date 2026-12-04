module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleArcCrossing
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleDescentDegree

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.ApollonianOtherDisks
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleDiskRealign
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceCut
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Moving a Single-Seam-Crossing Curve onto a Handle Longitude via Lickorish Twists

Given `e : HandleSurface g ≃ₜ HyperbolicSurface g hg` (`2 ≤ g`) aligning each `handleSeamCurve g k`
with `geodesicSet hg (a k)`, and an essential curve class `β` disjoint from all `a j` (`j ≠ i`)
and meeting `geodesicSet hg (a i)` in a single point, constructs a product of Lickorish Dehn twists
`Φ : HandleSurface g ≃ₜ HandleSurface g` (`mk Φ ∈ Subgroup.closure (handleLickorishTwists g)`)
carrying `e.symm '' geodesicSet hg β` onto the canonical longitude `handleLongitudeCurve g i`.

## Main declarations

- `TopologicalSpace.exists_lickorishTwist_move_handleLongitude`
-/

@[expose] public section

noncomputable section

open Complex Metric Set TauCeti Topology
open scoped OnePoint unitInterval

namespace TopologicalSpace

section ArcMoveHelpers

private lemma mapsTo_handleComplDisks_of_fixes_disks {g : ℕ} (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x)
    {x : OnePoint ℂ} (hx : x ∈ handleComplDisks g) :
    f x ∈ handleComplDisks g := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, hk⟩
  have heq : f x = x := f.injective (hf (f x) (mem_iUnion.mpr ⟨k, hk⟩))
  rw [heq] at hk
  exact hx (mem_iUnion.mpr ⟨k, hk⟩)

private lemma handleSurfaceDescend_handleComplDisksIncl {g : ℕ}
    (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, f x = x)
    (x : handleComplDisks g) :
    handleSurfaceDescend g f hf (handleComplDisksIncl g x) =
      handleComplDisksIncl g ⟨f x.1, mapsTo_handleComplDisks_of_fixes_disks f hf x.2⟩ := rfl

private lemma onePointHomeomorph_restrictToComplex (f : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hf_inf : f ∞ = ∞) :
    ∃ g : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, (g z : OnePoint ℂ) = f (z : OnePoint ℂ)) ∧
      (∀ z : ℂ, (g.symm z : OnePoint ℂ) = f.symm (z : OnePoint ℂ)) := by
  have hf_ne (z : ℂ) : f (z : OnePoint ℂ) ≠ ∞ := fun h ↦
    OnePoint.coe_ne_infty z (f.injective (h.trans hf_inf.symm))
  have hfs_inf : f.symm ∞ = ∞ := f.symm_apply_eq.mpr hf_inf.symm
  have hfs_ne (z : ℂ) : f.symm (z : OnePoint ℂ) ≠ ∞ := fun h ↦
    OnePoint.coe_ne_infty z (f.symm.injective (h.trans hfs_inf.symm))
  have hcoe_f (z : ℂ) :
      ((OnePoint.affineChart (f (z : OnePoint ℂ)) : ℂ) : OnePoint ℂ) = f (z : OnePoint ℂ) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hf_ne z)
    rw [← hw, OnePoint.affineChart_coe]
  have hcoe_fs (z : ℂ) :
      ((OnePoint.affineChart (f.symm (z : OnePoint ℂ)) : ℂ) : OnePoint ℂ) =
        f.symm (z : OnePoint ℂ) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hfs_ne z)
    rw [← hw, OnePoint.affineChart_coe]
  let g : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ OnePoint.affineChart (f (z : OnePoint ℂ))
      invFun := fun z ↦ OnePoint.affineChart (f.symm (z : OnePoint ℂ))
      left_inv := fun z ↦ OnePoint.coe_injective <| by
        rw [hcoe_fs, hcoe_f, f.symm_apply_apply]
      right_inv := fun z ↦ OnePoint.coe_injective <| by
        rw [hcoe_f, hcoe_fs, f.apply_symm_apply]
      continuous_toFun :=
        OnePoint.affineChart.continuousOn.comp_continuous
          (f.continuous.comp OnePoint.continuous_coe) fun z ↦ by
            rw [OnePoint.affineChart_source]; exact hf_ne z
      continuous_invFun :=
        OnePoint.affineChart.continuousOn.comp_continuous
          (f.symm.continuous.comp OnePoint.continuous_coe) fun z ↦ by
            rw [OnePoint.affineChart_source]; exact hfs_ne z }
  exact ⟨g, hcoe_f, hcoe_fs⟩

private lemma handleLongitudeCurve_eq_insert {g : ℕ} (i : Fin g) :
    handleLongitudeCurve g i =
      insert (handleBasePt g i)
        (Subtype.val '' ((handleComplSeamsHomeomorph g).symm ''
          (Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) ''
            (handleLongitudeSeg i.1 '' Set.Ioo (0 : I) 1))))) := by
  have hmem_compl (t : I) (ht : t ∈ Set.Ioo (0 : I) 1) :
      (handleLongitudeSeg i.1 t : OnePoint ℂ) ∈ handleComplDisks g :=
    handleLongitudeSeg_mem_handleComplDisks (g := g) (j := i)
      (Subtype.mk_lt_mk.mp ht.1) (Subtype.mk_lt_mk.mp ht.2)
  have hbase_mem : handleBasePt g i ∈ handleLongitudeCurve g i :=
    ⟨0, (handleLongitudeLoop g i).source⟩
  ext q
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage]
  constructor
  · intro hq
    by_cases hqb : q = handleBasePt g i
    · exact Or.inl hqb
    · right
      obtain ⟨t, rfl⟩ := mem_handleLongitudeCurve_iff.mp hq
      have ht0 : t ≠ 0 := fun h ↦ hqb <| by
        rw [h]
        exact (handleLongitudeLoop g i).source
      have ht1 : t ≠ 1 := fun h ↦ hqb <| by
        rw [h]
        exact (handleLongitudeLoop g i).target
      have ht : t ∈ Set.Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext (by simpa using h.symm))),
         lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext (by simpa using h)))⟩
      let x : handleComplDisks g := ⟨(handleLongitudeSeg i.1 t : OnePoint ℂ), hmem_compl t ht⟩
      refine ⟨(handleComplSeamsHomeomorph g).symm x, ⟨x, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rfl
  · rintro (rfl | ⟨y, ⟨x, hx_img, rfl⟩, rfl⟩)
    · exact hbase_mem
    · obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := hx_img
      refine mem_handleLongitudeCurve_iff.mpr ⟨t, ?_⟩
      change handleQuot g ⟨x.1, handleComplDisks_subset_handleDomain g x.2⟩ = _
      exact congrArg (handleQuot g) (Subtype.ext hxt.symm)

private lemma apolloniusMoebius_image_handleLongitudeSeg_Ioo (i : ℕ) :
    apolloniusMoebius i '' (((↑) : ℂ → OnePoint ℂ) ''
        (handleLongitudeSeg i '' Set.Ioo (0 : I) 1)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        ((fun t : I ↦ ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ)) ''
          Set.Ioo (0 : I) 1) := by
  let seg : I → ℂ := fun t ↦ ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ)
  have hseg_Ioo (t : I) (ht : t ∈ Set.Ioo (0 : I) 1) :
      seg t ∈ openAnnulus apollR1 apollR2 := by
    rw [mem_openAnnulus_iff, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [t.2.1, apollR1_pos, apollR1_lt_apollR2])]
    have ht0 : (0 : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
    exact ⟨by nlinarith [apollR1_lt_apollR2], by nlinarith [apollR1_lt_apollR2]⟩
  have hseg0 : seg 0 = (apollR1 : ℂ) := by simp [seg]
  have hseg1 : seg 1 = (apollR2 : ℂ) := by simp [seg]
  have hlon_open (t : I) (ht : t ∈ Set.Ioo (0 : I) 1) :
      apolloniusMoebius i (handleLongitudeSeg i t : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' openAnnulus apollR1 apollR2 := by
    rw [apolloniusMoebius_mem_openAnnulus_iff]
    have hre : (handleLongitudeSeg i t).re = 4 * ((2 * i : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) := by
      rw [handleLongitudeSeg_def, Complex.ofReal_re]
    have ht0 : (0 : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
    constructor
    · rintro ⟨w, hw, hweq⟩
      have hzw := OnePoint.coe_injective hweq
      rw [Metric.mem_closedBall, dist_eq_norm, hzw] at hw
      have habs := (Complex.abs_re_le_norm (handleLongitudeSeg i t -
        (4 * ((2 * i : ℕ) : ℝ) : ℂ))).trans hw
      simp only [sub_re, hre, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
        sub_zero] at habs
      linarith [(abs_le.mp habs).2]
    · rintro ⟨w, hw, hweq⟩
      have hzw := OnePoint.coe_injective hweq
      rw [Metric.mem_closedBall, dist_eq_norm, hzw] at hw
      have habs := (Complex.abs_re_le_norm (handleLongitudeSeg i t -
        (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ))).trans hw
      simp only [sub_re, hre, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
        sub_zero] at habs
      push_cast at habs
      linarith [(abs_le.mp habs).1]
  have himg := apolloniusMoebius_image_handleLongitudeSeg i
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    have hy_rng : apolloniusMoebius i (handleLongitudeSeg i t : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' Set.range seg := by
      rw [← himg]
      exact ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨w, ⟨s, rfl⟩, hws⟩ := hy_rng
    have hs_open : seg s ∈ openAnnulus apollR1 apollR2 := by
      obtain ⟨u, hu, huw⟩ := hws ▸ hlon_open t ht
      rwa [← OnePoint.coe_injective huw]
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [h, hseg0, mem_openAnnulus_iff, Complex.norm_real,
        Real.norm_of_nonneg apollR1_pos.le] at hs_open
      linarith [hs_open.1]
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h, hseg1, mem_openAnnulus_iff, Complex.norm_real,
        Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at hs_open
      linarith [hs_open.2]
    have hs_Ioo : s ∈ Set.Ioo (0 : I) 1 :=
      ⟨lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext (by simpa using h.symm))),
       lt_of_le_of_ne s.2.2 (fun h ↦ hs1 (Subtype.ext (by simpa using h)))⟩
    exact ⟨seg s, ⟨s, hs_Ioo, rfl⟩, hws⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hx_rng : (apolloniusMoebius i).symm (seg s : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' Set.range (handleLongitudeSeg i) := by
      have h1 : (seg s : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Set.range seg :=
        ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [← himg] at h1
      obtain ⟨x, hx, hxy⟩ := h1
      rwa [← hxy, (apolloniusMoebius i).symm_apply_apply]
    obtain ⟨_, ⟨t, rfl⟩, hxt⟩ := hx_rng
    have hM_eq : apolloniusMoebius i (handleLongitudeSeg i t : OnePoint ℂ) = (seg s : OnePoint ℂ) :=
      ((apolloniusMoebius i).symm_apply_eq.mp hxt.symm).symm
    have ht0 : t ≠ 0 := fun h ↦ by
      rw [h, handleLongitudeSeg_zero, apolloniusMoebius_seamLeftPt_one] at hM_eq
      have heq := OnePoint.coe_injective hM_eq
      have ho := hseg_Ioo s hs
      rw [← heq, mem_openAnnulus_iff, Complex.norm_real,
        Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at ho
      linarith [ho.2]
    have ht1 : t ≠ 1 := fun h ↦ by
      rw [h, handleLongitudeSeg_one, apolloniusMoebius_seamRightPt_one] at hM_eq
      have heq := OnePoint.coe_injective hM_eq
      have ho := hseg_Ioo s hs
      rw [← heq, mem_openAnnulus_iff, Complex.norm_real,
        Real.norm_of_nonneg apollR1_pos.le] at ho
      linarith [ho.1]
    have ht_Ioo : t ∈ Set.Ioo (0 : I) 1 :=
      ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext (by simpa using h.symm))),
       lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext (by simpa using h)))⟩
    exact ⟨(handleLongitudeSeg i t : OnePoint ℂ), ⟨_, ⟨t, ht_Ioo, rfl⟩, rfl⟩, hM_eq⟩

end ArcMoveHelpers

section MainArcMove

/-- **Moving a single-seam-crossing curve onto `handleLongitudeCurve g i`**: given a homeomorphism
`e : HandleSurface g ≃ₜ HyperbolicSurface g hg` (`2 ≤ g`) sending each `handleSeamCurve g k` onto
`geodesicSet hg (a k)`, and an essential curve class `β` disjoint from `geodesicSet hg (a j)` for
all `j ≠ i` and meeting `geodesicSet hg (a i)` in a single point, there exists a homeomorphism `Φ`
with `mk Φ ∈ Subgroup.closure (handleLickorishTwists g)` carrying `e.symm '' geodesicSet hg β`
onto `handleLongitudeCurve g i`. -/
theorem exists_lickorishTwist_move_handleLongitude {g : ℕ} (hg : 2 ≤ g)
    (e : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (he : ∀ k : Fin g, e '' handleSeamCurve g k = geodesicSet hg (a k))
    (i : Fin g) (β : EssentialCurveClass (HyperbolicSurface g hg))
    (hdisj : ∀ j : Fin g, j ≠ i → Disjoint (geodesicSet hg (a j)) (geodesicSet hg β))
    (hcard : (geodesicSet hg (a i) ∩ geodesicSet hg β).ncard = 1) :
    ∃ Φ : HandleSurface g ≃ₜ HandleSurface g,
      Homeomorph.MappingClassGroup.mk Φ ∈
        Subgroup.closure
          (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) ∧
      Φ '' (e.symm '' geodesicSet hg β) = handleLongitudeCurve g i := by
  classical
  obtain ⟨h_rot, α, hh_iso, -, -, -, -, -,
      hα_inj, hα0, hα1, hα_open, hα_disks, hrel_bwd, _⟩ :=
    exists_seam_rotation_and_spanning_arc hg e a he i β hdisj hcard
  set C₁ : Set (HandleSurface g) := h_rot '' (e.symm '' geodesicSet hg β)
  obtain ⟨φ_arc, hφ_iso, hφ_fix, hφ_inf, hφ_seg⟩ :=
    exists_homeomorph_onePoint_annulus_spanning_arc
      apollR1_pos apollR1_lt_apollR2 hα_inj hα0 hα1 hα_open
  obtain ⟨ψ_fwd, hψ_coe, hψ_symm_coe⟩ := onePointHomeomorph_restrictToComplex φ_arc hφ_inf
  let ψ_arc : ℂ ≃ₜ ℂ := ψ_fwd.symm
  have hψ_arc_coe (z : ℂ) : (ψ_arc z : OnePoint ℂ) = φ_arc.symm (z : OnePoint ℂ) :=
    hψ_symm_coe z
  let seg : I → ℂ := fun t ↦ ((apollR1 + (t : ℝ) * (apollR2 - apollR1) : ℝ) : ℂ)
  have hseg_Ioo (t : I) (ht : t ∈ Set.Ioo (0 : I) 1) : seg t ∈ openAnnulus apollR1 apollR2 := by
    rw [mem_openAnnulus_iff, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [t.2.1, apollR1_pos, apollR1_lt_apollR2])]
    have ht0 : (0 : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp ht.1
    have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
    exact ⟨by nlinarith [apollR1_lt_apollR2], by nlinarith [apollR1_lt_apollR2]⟩
  have hφ_Ioo : φ_arc '' (((↑) : ℂ → OnePoint ℂ) '' (seg '' Set.Ioo (0 : I) 1)) =
      ((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1) := by
    have hseg0 : seg 0 = (apollR1 : ℂ) := by simp [seg]
    have hseg1 : seg 1 = (apollR2 : ℂ) := by simp [seg]
    have hfix0 : φ_arc ((apollR1 : ℂ) : OnePoint ℂ) = ((apollR1 : ℂ) : OnePoint ℂ) :=
      hφ_fix apollR1 fun h ↦ by
        rw [mem_openAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg apollR1_pos.le] at h
        exact lt_irrefl _ h.1
    have hfix1 : φ_arc ((apollR2 : ℂ) : OnePoint ℂ) = ((apollR2 : ℂ) : OnePoint ℂ) :=
      hφ_fix apollR2 fun h ↦ by
        rw [mem_openAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at h
        exact lt_irrefl _ h.2
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      have hy_rng : φ_arc (seg t : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Set.range α := by
        rw [← hφ_seg]; exact ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨w, ⟨s, rfl⟩, hws⟩ := hy_rng
      have hs0 : s ≠ 0 := fun h ↦ by
        rw [h, hα0, ← hfix0] at hws
        have heq := OnePoint.coe_injective (φ_arc.injective hws)
        have ho := hseg_Ioo t ht
        rw [← heq, mem_openAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg apollR1_pos.le] at ho
        linarith [ho.1]
      have hs1 : s ≠ 1 := fun h ↦ by
        rw [h, hα1, ← hfix1] at hws
        have heq := OnePoint.coe_injective (φ_arc.injective hws)
        have ho := hseg_Ioo t ht
        rw [← heq, mem_openAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at ho
        linarith [ho.2]
      have hs_Ioo : s ∈ Set.Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext (by simpa using h.symm))),
         lt_of_le_of_ne s.2.2 (fun h ↦ hs1 (Subtype.ext (by simpa using h)))⟩
      exact ⟨α s, ⟨s, hs_Ioo, rfl⟩, hws⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hx_rng : φ_arc.symm (α s : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Set.range seg := by
        have h1 : (α s : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Set.range α :=
          ⟨_, ⟨s, rfl⟩, rfl⟩
        rw [← hφ_seg] at h1
        obtain ⟨x, hx, hxy⟩ := h1
        rwa [← hxy, φ_arc.symm_apply_apply]
      obtain ⟨_, ⟨t, rfl⟩, hxt⟩ := hx_rng
      have hφ_eq : φ_arc (seg t : OnePoint ℂ) = (α s : OnePoint ℂ) :=
        (φ_arc.symm_apply_eq.mp hxt.symm).symm
      have ht0 : t ≠ 0 := fun h ↦ by
        rw [h, hseg0, hfix0] at hφ_eq
        have heq := OnePoint.coe_injective hφ_eq
        have ho := hα_open s hs
        rw [← heq, mem_openAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg apollR1_pos.le] at ho
        linarith [ho.1]
      have ht1 : t ≠ 1 := fun h ↦ by
        rw [h, hseg1, hfix1] at hφ_eq
        have heq := OnePoint.coe_injective hφ_eq
        have ho := hα_open s hs
        rw [← heq, mem_openAnnulus_iff, Complex.norm_real,
          Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at ho
        linarith [ho.2]
      have ht_Ioo : t ∈ Set.Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext (by simpa using h.symm))),
         lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext (by simpa using h)))⟩
      exact ⟨(seg t : OnePoint ℂ), ⟨_, ⟨t, ht_Ioo, rfl⟩, rfl⟩, hφ_eq⟩
  have hφ_symm_Ioo : φ_arc.symm '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1)) =
      ((↑) : ℂ → OnePoint ℂ) '' (seg '' Set.Ioo (0 : I) 1) := by
    rw [← hφ_Ioo]
    exact φ_arc.toEquiv.symm_image_image _
  have hψ_arc_range_α : ψ_arc '' Set.range α = Set.range seg := by
    apply Set.image_injective.mpr OnePoint.coe_injective
    have h1 : ((↑) : ℂ → OnePoint ℂ) '' (ψ_arc '' Set.range α) =
        φ_arc.symm '' (((↑) : ℂ → OnePoint ℂ) '' Set.range α) := by
      ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, (hψ_arc_coe z).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨ψ_arc z, ⟨z, hz, rfl⟩, hψ_arc_coe z⟩
    rw [h1, ← hφ_seg]
    exact φ_arc.toEquiv.symm_image_image _
  have hψ_arc_open (z : ℂ) : z ∈ openAnnulus apollR1 apollR2 →
      ψ_arc z ∈ openAnnulus apollR1 apollR2 := by
    intro hz
    by_contra hnot
    have hfix := hφ_fix (ψ_arc z) hnot
    have hcoe : (ψ_arc z : OnePoint ℂ) = (z : OnePoint ℂ) := by
      have h1 := hψ_coe (ψ_arc z)
      rw [show ψ_fwd (ψ_arc z) = z from ψ_fwd.apply_symm_apply z] at h1
      exact hfix.symm.trans h1.symm
    rw [OnePoint.coe_injective hcoe] at hnot
    exact hnot hz
  -- Parametrize the non-handle disks via `Fin n`.
  let KType := {k : Fin (2 * g) // k.1 ≠ 2 * i.1 ∧ k.1 ≠ 2 * i.1 + 1}
  let eK : KType ≃ Fin (Fintype.card KType) := Fintype.equivFin KType
  let n : ℕ := Fintype.card KType
  let kIdx : Fin n → Fin (2 * g) := fun m ↦ (eK.symm m).1
  have hk1 (m : Fin n) : (kIdx m).1 ≠ 2 * i.1 := (eK.symm m).2.1
  have hk2 (m : Fin n) : (kIdx m).1 ≠ 2 * i.1 + 1 := (eK.symm m).2.2
  let c : Fin n → ℂ := fun m ↦ apollDiskCenter i.1 (kIdx m).1
  let r : Fin n → ℝ := fun m ↦ apollDiskRadius i.1 (kIdx m).1
  have hr (m : Fin n) : 0 < r m := apollDiskRadius_pos (hk1 m) (hk2 m)
  have hB_sub (m : Fin n) : Metric.closedBall (c m) (r m) ⊆ slitOpenAnnulus :=
    closedBall_apollDisk_subset_slitOpenAnnulus (hk1 m) (hk2 m)
  have hB_disj : Pairwise fun j m ↦
      Disjoint (Metric.closedBall (c j) (r j)) (Metric.closedBall (c m) (r m)) := by
    intro j m hjm
    have hne : (kIdx j).1 ≠ (kIdx m).1 := fun h ↦
      hjm (eK.symm.injective (Subtype.ext (Fin.ext h)))
    exact disjoint_closedBall_apollDisk (hk1 j) (hk2 j) (hk1 m) (hk2 m) hne
  let J : Fin n → Set ℂ := fun m ↦ ψ_arc '' Metric.sphere (c m) (r m)
  have hJ_jordan (m : Fin n) : TauCeti.IsJordanCurve (J m) :=
    (TauCeti.isJordanCurve_sphere (c m) (hr m)).image_homeomorph ψ_arc
  have hJ_fh (m : Fin n) : filledHull (J m) = ψ_arc '' Metric.closedBall (c m) (r m) := by
    dsimp only [J]
    rw [← TauCeti.image_filledHull_homeomorph, filledHull_sphere (c m) (hr m).le]
  have hslit_iff (z : ℂ) : z ∈ slitOpenAnnulus ↔
      z ∈ openAnnulus apollR1 apollR2 ∧ z ∉ Set.range seg := by
    have h2 := apolloniusMoebius_mem_openAnnulus_iff i.1
      ((apolloniusMoebius i.1).symm (z : OnePoint ℂ))
    rw [(apolloniusMoebius i.1).apply_symm_apply, OnePoint.coe_injective.mem_set_image] at h2
    have hseg_rng : (z ∈ Set.range seg) ↔
        ((apolloniusMoebius i.1).symm (z : OnePoint ℂ) ∈
          ((↑) : ℂ → OnePoint ℂ) '' Set.range (handleLongitudeSeg i.1)) := by
      rw [← OnePoint.coe_injective.mem_set_image (f := ((↑) : ℂ → OnePoint ℂ)),
        ← apolloniusMoebius_image_handleLongitudeSeg i.1]
      exact ⟨fun h ↦ by
        obtain ⟨y, hy, hyz⟩ := h
        rwa [← hyz, (apolloniusMoebius i.1).symm_apply_apply],
        fun h ↦ by
        have h' := Set.mem_image_of_mem (apolloniusMoebius i.1) h
        rwa [(apolloniusMoebius i.1).apply_symm_apply] at h'⟩
    rw [← OnePoint.coe_injective.mem_set_image (f := ((↑) : ℂ → OnePoint ℂ)),
      ← (apolloniusMoebius i.1).apply_symm_apply (z : OnePoint ℂ),
      apolloniusMoebius_mem_slitOpenAnnulus_iff, h2, hseg_rng]
    tauto
  have hJ_sub (m : Fin n) : filledHull (J m) ⊆ slitOpenAnnulus := by
    rw [hJ_fh m]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw_open, _⟩ := (hslit_iff w).mp (hB_sub m hw)
    refine (hslit_iff (ψ_arc w)).mpr ⟨hψ_arc_open w hw_open, ?_⟩
    rw [← hψ_arc_range_α]
    rintro ⟨_, ⟨t, rfl⟩, ht⟩
    have hwt : w = α t := ψ_arc.injective ht.symm
    subst hwt
    have ht0 : t ≠ 0 := fun h0 ↦ by
      have ho := hw_open
      rw [h0, hα0, mem_openAnnulus_iff, Complex.norm_real,
        Real.norm_of_nonneg apollR1_pos.le] at ho
      linarith [ho.1]
    have ht1 : t ≠ 1 := fun h1 ↦ by
      have ho := hw_open
      rw [h1, hα1, mem_openAnnulus_iff, Complex.norm_real,
        Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at ho
      linarith [ho.2]
    have ht_Ioo : t ∈ Set.Ioo (0 : I) 1 :=
      ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext (by simpa using h.symm))),
       lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext (by simpa using h)))⟩
    have hmem_disk :
        (α t : OnePoint ℂ) ∈ apolloniusMoebius i.1 '' puncturedSphereDisk (kIdx m).1 := by
      rw [apolloniusMoebius_image_puncturedSphereDisk (hk1 m) (hk2 m)]
      exact ⟨α t, hw, rfl⟩
    exact hα_disks t ht_Ioo (kIdx m) (hk1 m) (hk2 m) hmem_disk
  have hJ_disj : Pairwise fun j m ↦ Disjoint (filledHull (J j)) (filledHull (J m)) := by
    intro j m hjm
    rw [hJ_fh j, hJ_fh m]
    exact Set.disjoint_image_of_injective ψ_arc.injective (hB_disj hjm)
  obtain ⟨ψ_realign, hψr_iso, hψr_fix, hψr_inf, hψr_disks⟩ :=
    exists_onePointHomeomorph_realign_jordanDisks
      isOpen_slitOpenAnnulus isConnected_slitOpenAnnulus J hJ_jordan hJ_sub hJ_disj
      c r hr hB_sub hB_disj
  let g_ann : OnePoint ℂ ≃ₜ OnePoint ℂ := ψ_realign * φ_arc.symm
  have hg_ann_iso : g_ann ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    mul_mem hψr_iso (inv_mem hφ_iso)
  have hg_ann_disks (m : Fin n) :
      g_ann '' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c m) (r m)) =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c m) (r m) := by
    have h1 : φ_arc.symm '' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c m) (r m)) =
        ((↑) : ℂ → OnePoint ℂ) '' filledHull (J m) := by
      rw [hJ_fh m]
      ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨ψ_arc z, ⟨z, hz, rfl⟩, hψ_arc_coe z⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, (hψ_arc_coe z).symm⟩
    have hcomp_ann : g_ann '' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c m) (r m)) =
        ψ_realign ''
          (φ_arc.symm '' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c m) (r m))) := by
      ext y; simp [g_ann]
    rw [hcomp_ann, h1]
    exact hψr_disks m
  obtain ⟨g_str, hgs_iso, hgs_fix, hgs_inf, hgs_disks⟩ :=
    exists_onePointHomeomorph_straighten_disks isOpen_slitOpenAnnulus c r hr hB_sub hB_disj
      g_ann hg_ann_iso hg_ann_disks
  let G_ann : OnePoint ℂ ≃ₜ OnePoint ℂ := g_str * g_ann
  have hG_iso : G_ann ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    mul_mem hgs_iso hg_ann_iso
  have hG_fix_open (z : ℂ) (hz : z ∉ openAnnulus apollR1 apollR2) :
      G_ann (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
    have hzs : z ∉ slitOpenAnnulus := fun h ↦ hz ((hslit_iff z).mp h).1
    have hφs : φ_arc.symm (z : OnePoint ℂ) = (z : OnePoint ℂ) :=
      φ_arc.symm_apply_eq.mpr (hφ_fix z hz).symm
    change g_str (ψ_realign (φ_arc.symm (z : OnePoint ℂ))) = (z : OnePoint ℂ)
    rw [hφs, hψr_fix z hzs, hgs_fix z hzs]
  have hG_fix_inf : G_ann OnePoint.infty = OnePoint.infty := by
    have hφs_inf : φ_arc.symm OnePoint.infty = OnePoint.infty := φ_arc.symm_apply_eq.mpr hφ_inf.symm
    change g_str (ψ_realign (φ_arc.symm OnePoint.infty)) = OnePoint.infty
    rw [hφs_inf, hψr_inf, hgs_inf]
  have hG_fix_disks (m : Fin n) (z : ℂ) (hz : z ∈ Metric.closedBall (c m) (r m)) :
      G_ann (z : OnePoint ℂ) = (z : OnePoint ℂ) :=
    hgs_disks m z hz
  have hG_seg : G_ann '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1)) =
      ((↑) : ℂ → OnePoint ℂ) '' (seg '' Set.Ioo (0 : I) 1) := by
    have hfix_seg : ∀ x ∈ ((↑) : ℂ → OnePoint ℂ) '' (seg '' Set.Ioo (0 : I) 1),
        (g_str * ψ_realign) x = x := by
      rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
      have hnot : seg t ∉ slitOpenAnnulus := fun h ↦ ((hslit_iff (seg t)).mp h).2 ⟨t, rfl⟩
      change g_str (ψ_realign (seg t : OnePoint ℂ)) = (seg t : OnePoint ℂ)
      rw [hψr_fix _ hnot, hgs_fix _ hnot]
    have hcomp_seg : G_ann '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1)) =
        (g_str * ψ_realign) ''
          (φ_arc.symm '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1))) := by
      ext y; simp [G_ann, g_ann]
    rw [hcomp_seg, hφ_symm_Ioo]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [hfix_seg x hx]
    · intro hy; exact ⟨y, hy, hfix_seg y hy⟩
  let M : OnePoint ℂ ≃ₜ OnePoint ℂ := apolloniusMoebius i.1
  let F_inv : OnePoint ℂ ≃ₜ OnePoint ℂ := M.symm * G_ann * M
  have hF_iso : F_inv ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
    have heq : F_inv = M⁻¹ * G_ann * M := rfl
    rw [heq]
    simpa [mul_assoc] using
      (Homeomorph.instNormalIsotopyIdentitySubgroup (OnePoint ℂ)).conj_mem G_ann hG_iso M⁻¹
  have hF_fix : ∀ x ∈ ⋃ k : Fin (2 * g), puncturedSphereDisk k.1, F_inv x = x := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨k, hk⟩
    have hfix_G : G_ann (M x) = M x := by
      by_cases h1 : k.1 = 2 * i.1
      · have hnot : M x ∉ ((↑) : ℂ → OnePoint ℂ) '' openAnnulus apollR1 apollR2 := by
          rw [apolloniusMoebius_mem_openAnnulus_iff]
          intro ⟨h2i, _⟩
          apply h2i
          rwa [puncturedSphereDisk_def, h1] at hk
        induction hMx : M x using OnePoint.rec with
        | infty => exact hG_fix_inf
        | coe w =>
          apply hG_fix_open w
          intro hw
          exact hnot ⟨w, hw, hMx.symm⟩
      · by_cases h2 : k.1 = 2 * i.1 + 1
        · have hnot : M x ∉ ((↑) : ℂ → OnePoint ℂ) '' openAnnulus apollR1 apollR2 := by
            rw [apolloniusMoebius_mem_openAnnulus_iff]
            intro ⟨_, h2i1⟩
            apply h2i1
            rwa [puncturedSphereDisk_def, h2] at hk
          induction hMx : M x using OnePoint.rec with
          | infty => exact hG_fix_inf
          | coe w =>
            apply hG_fix_open w
            intro hw
            exact hnot ⟨w, hw, hMx.symm⟩
        · let m : Fin n := eK ⟨k, h1, h2⟩
          have hkm : kIdx m = k := by
            dsimp only [kIdx, m]
            simp
          have hmem : M x ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c m) (r m) := by
            dsimp only [c, r]
            rw [hkm, apolloniusMoebius_mem_closedBall_apollDisk_iff h1 h2]
            exact hk
          obtain ⟨w, hw, hwx⟩ := hmem
          rw [← hwx]
          exact hG_fix_disks m w hw
    change M.symm (G_ann (M x)) = x
    rw [hfix_G, M.symm_apply_apply]
  have hF_img : F_inv '' (M.symm '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1))) =
      ((↑) : ℂ → OnePoint ℂ) '' (handleLongitudeSeg i.1 '' Set.Ioo (0 : I) 1) := by
    have h1 : F_inv '' (M.symm '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1))) =
        M.symm '' (G_ann '' (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1))) := by
      ext y; simp only [Set.mem_image, F_inv, Homeomorph.mul_apply]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨G_ann z, ⟨z, hz, rfl⟩, by simp⟩
      · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨M.symm z, ⟨z, hz, rfl⟩, by simp⟩
    rw [h1, hG_seg, ← apolloniusMoebius_image_handleLongitudeSeg_Ioo i.1]
    exact M.toEquiv.symm_image_image _
  let Φ_inv : HandleSurface g ≃ₜ HandleSurface g := handleSurfaceDescend g F_inv hF_fix
  have hΦ_inv_deg : (handleSurfaceOrientation g).degree (handleSurfaceOrientation g)
      finrank_real_complex (Φ_inv : C(HandleSurface g, HandleSurface g)) = 1 :=
    degree_handleSurfaceDescend g F_inv hF_iso hF_fix (handleSurfaceOrientation g)
  have hΦ_inv_seams : ∀ k : Fin g, ∀ q ∈ handleSeamCurve g k, Φ_inv q = q :=
    fun k _ hq ↦ handleSurfaceDescend_fixes_seam g F_inv hF_fix k hq
  have hΦ_inv_mem : Homeomorph.MappingClassGroup.mk Φ_inv ∈
      Subgroup.closure
        (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) := by
    have hcut := mappingClassGroup_mem_closure_seams_and_braids_of_fixes_seams
      (by omega : 1 ≤ g) Φ_inv hΦ_inv_deg hΦ_inv_seams
    refine Subgroup.closure_mono ?_ hcut
    rintro x (⟨k, rfl⟩ | ⟨j, n', hjn, rfl⟩)
    · exact handleSeamAndBraidTwists_subset_handleLickorishTwists g
        (mk_seamTwist_mem_handleSeamAndBraidTwists g k)
    · exact handleSeamAndBraidTwists_subset_handleLickorishTwists g
        (mk_descend_braidTwist_mem_handleSeamAndBraidTwists g j n' hjn)
  have hΦ_inv_C₁ : Φ_inv '' C₁ = handleLongitudeCurve g i := by
    have hbase_seam : handleBasePt g i ∈ handleSeamCurve g i :=
      mem_handleSeamCurve_iff.mpr ⟨1, rfl⟩
    rw [hrel_bwd, handleLongitudeCurve_eq_insert i, Set.image_insert_eq,
      hΦ_inv_seams i (handleBasePt g i) hbase_seam]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      have hdesc : Φ_inv (handleComplDisksIncl g x) = handleComplDisksIncl g
          ⟨F_inv x.1, mapsTo_handleComplDisks_of_fixes_disks F_inv hF_fix x.2⟩ :=
        handleSurfaceDescend_handleComplDisksIncl F_inv hF_fix x
      have hmem : F_inv x.1 ∈
          ((↑) : ℂ → OnePoint ℂ) '' (handleLongitudeSeg i.1 '' Set.Ioo (0 : I) 1) := by
        rw [← hF_img]; exact ⟨x.1, hx, rfl⟩
      refine ⟨(handleComplSeamsHomeomorph g).symm
          ⟨F_inv x.1, mapsTo_handleComplDisks_of_fixes_disks F_inv hF_fix x.2⟩,
        ⟨⟨F_inv x.1, mapsTo_handleComplDisks_of_fixes_disks F_inv hF_fix x.2⟩, hmem, rfl⟩, ?_⟩
      change handleComplDisksIncl g
          ⟨F_inv x.1, mapsTo_handleComplDisks_of_fixes_disks F_inv hF_fix x.2⟩ =
        Φ_inv ((handleComplSeamsHomeomorph g).symm x).1
      have hval : ((handleComplSeamsHomeomorph g).symm x).1 = handleComplDisksIncl g x := rfl
      rw [hval, hdesc]
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      have hx'_img : x'.1 ∈ F_inv '' (M.symm ''
          (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1))) := hF_img.symm ▸ hx'
      obtain ⟨z, hz, hzx⟩ := hx'_img
      have hz_compl : z ∈ handleComplDisks g := fun hmem ↦ by
        have hz_fix := hF_fix z hmem
        rw [hz_fix] at hzx
        exact x'.2 (hzx.symm ▸ hmem)
      let x : handleComplDisks g := ⟨z, hz_compl⟩
      have hx_eq : (⟨F_inv x.1, mapsTo_handleComplDisks_of_fixes_disks F_inv hF_fix x.2⟩ :
          handleComplDisks g) = x' := Subtype.ext hzx
      refine ⟨handleComplDisksIncl g x,
        ⟨(handleComplSeamsHomeomorph g).symm x, ⟨x, hz, rfl⟩, rfl⟩, ?_⟩
      rw [handleSurfaceDescend_handleComplDisksIncl, hx_eq]
      rfl
  let Φ : HandleSurface g ≃ₜ HandleSurface g := h_rot.trans Φ_inv
  have hh_one : Homeomorph.MappingClassGroup.mk h_rot = 1 :=
    Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr
      (Homeomorph.mem_isotopyIdentitySubgroup_iff.mp hh_iso)
  refine ⟨Φ, ?_, ?_⟩
  · have hmul : Homeomorph.MappingClassGroup.mk Φ =
        Homeomorph.MappingClassGroup.mk Φ_inv * Homeomorph.MappingClassGroup.mk h_rot :=
      map_mul Homeomorph.MappingClassGroup.mk Φ_inv h_rot
    rw [hmul, hh_one, mul_one]
    exact hΦ_inv_mem
  · change (Φ_inv ∘ h_rot) '' (e.symm '' geodesicSet hg β) = handleLongitudeCurve g i
    rw [Set.image_comp]
    exact hΦ_inv_C₁

end MainArcMove

end TopologicalSpace
