module

public import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.GenusZeroClassification
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceBridge

import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveChain
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleArcMove
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleDescentDegree
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceCut
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceHomology
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceProjections
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.MultiCurveStraightening
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PantsCutSystem
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistRibbon
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistUniqueness
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

/-!
# Full Assembly of the Dehn–Lickorish Finite Dehn Twist Generation Theorem

Assembles the pure-proof under standard Lean axioms of
`TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation`
across all closed oriented topological surfaces $S$ of genus $g \ge 0$:

1. **Genus $0$**: via `lickorish_dehnTwist_generation_genus_zero`.
2. **Genus $1$**: via `exists_torus_or_hyperbolicSurface_homeomorph` and
   `lickorish_dehnTwist_generation_torus`.
3. **Genus $g \ge 2$** (`TopologicalSpace.HyperbolicSurface g hg`):
   - Straighten the $g$ seam curves of `HandleSurface g` onto a standard geodesic cut system
     `C₀ = image a₀` via an initial homeomorphism `e' : HandleSurface g ≃ₜ HyperbolicSurface g hg`,
     defining the finite Dehn-twist generator set `F := (handleLickorishTwists g).image (congr e')`.
   - Maintain a framing invariant `P C` across cut-system swaps (`CutSystemAdj`) and 1-crossing
     curve chains (`exists_nonSepChain_rel`), using `exists_lickorishTwist_move_handleLongitude`,
     `dehnTwist_mem_subgroup_of_orbit`, and `exists_dehnTwist_swap_of_inter_eq_one` to show that
     every Dehn twist along a non-separating curve belongs to `H := Subgroup.closure F`.
   - For any `x ∈ o.orientedMappingClassSubgroup hE`, use
     `exists_dehnTwist_tuple_align_nonSep`, `exists_ambientIsotopy_fix_geodesic_setwise_family`,
     `exists_dehnTwist_reverse_orientation_rel_nonSep` (with
     `exists_ambientIsotopy_straighten_curve_fixing`), and
     `exists_ambientIsotopy_fix_geodesic_pointwise_of_setwise_and_orient` to adjust `x` inside `H`
     to a mapping class represented by a homeomorphism fixing every geodesic `geodesicSet hg (a₀ i)`
     pointwise, then transport to `HandleSurface g` via `e'.symm` and finish with
     `mappingClassGroup_mem_closure_seams_and_braids_of_fixes_seams`.

## Main declarations

- `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_hyperbolicSurface`
- `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_proved`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped MatrixGroups unitInterval

namespace TauCeti.HomologicalOrientation

section HyperbolicSurfaceProof

open TopologicalSpace

private lemma pairwise_disjoint_of_seam_images {g : ℕ} (hg : 2 ≤ g)
    (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (e : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (he : ∀ k : Fin g, e '' handleSeamCurve g k = geodesicSet hg (a k)) :
    Pairwise fun i j ↦ Disjoint (geodesicSet hg (a i)) (geodesicSet hg (a j)) := by
  intro i j hij
  rw [← he i, ← he j]
  exact Set.disjoint_image_of_injective e.injective (pairwise_disjoint_handleSeamCurve g hij)

private lemma injective_of_seam_images {g : ℕ} (hg : 2 ≤ g)
    (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (e : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (he : ∀ k : Fin g, e '' handleSeamCurve g k = geodesicSet hg (a k)) :
    Function.Injective a := by
  intro i j hij
  by_contra hne
  have hdisj : Disjoint (geodesicSet hg (a i)) (geodesicSet hg (a j)) :=
    pairwise_disjoint_of_seam_images hg a e he hne
  rw [hij] at hdisj
  obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg (a j)).1.nonempty
  exact Set.disjoint_left.mp hdisj hx hx

private lemma isCutSystem_of_seam_images {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (e : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (he : ∀ k : Fin g, e '' handleSeamCurve g k = geodesicSet hg (a k)) :
    IsCutSystem hg (Finset.univ.image a) := by
  have ha_inj := injective_of_seam_images hg a e he
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  · intro α hα β hβ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hβ
    exact pairwise_disjoint_of_seam_images hg a e he (fun hij ↦ hne (congrArg a hij))
  · have hU : (⋃ E ∈ Finset.univ.image a, geodesicSet hg E) =
        e '' (⋃ i : Fin g, handleSeamCurve g i) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hx⟩
        rw [← he i] at hx; obtain ⟨y, hy, hyx⟩ := hx; exact ⟨y, ⟨i, hy⟩, hyx⟩
      · rintro ⟨y, ⟨i, hy⟩, hyx⟩
        exact ⟨a i, ⟨i, rfl⟩, he i ▸ ⟨y, hy, hyx⟩⟩
    have hc : (⋃ E ∈ Finset.univ.image a, geodesicSet hg E)ᶜ =
        e '' (⋃ i : Fin g, handleSeamCurve g i)ᶜ := by
      rw [hU, Set.image_compl_eq e.bijective]
    rw [hc]
    exact (isConnected_compl_iUnion_handleSeamCurve g).image e e.continuous.continuousOn

private lemma isClosed_geodesicSet_assembly {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsClosed (geodesicSet hg α) := by
  rw [geodesicSet_def, closedGeodesicSet_eq_range]
  exact (isCompact_range (closedGeodesicMap hg (geodesicRep hg α).γ (geodesicRep hg α).mem
    (geodesicRep hg α).ne_one).continuous).isClosed

private lemma dehnTwist_seam_mem_closure {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))]
    (e' : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (H : Subgroup (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)))
    (hH_def : H = Subgroup.closure
      (((handleLickorishTwists g).image (Homeomorph.MappingClassGroup.congr e') :
        Finset (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) :
        Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))))
    {f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg}
    (hf : Homeomorph.MappingClassGroup.mk f ∈ H)
    (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (he : ∀ k : Fin g, (e'.trans f) '' handleSeamCurve g k = geodesicSet hg (a k))
    (k : Fin g) :
    ∃ (ι₀ : C(CompactAnnulus, HyperbolicSurface g hg))
      (hι₀ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₀)
      (h₀ : IsEssentialSimpleClosedCurve
        (ι₀ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}))),
      EssentialCurveClass.mk _ h₀ = a k ∧
      Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1) ∈ H := by
  let e_u := e'.trans f
  let ι₀ : C(CompactAnnulus, HyperbolicSurface g hg) :=
    (e_u : C(HandleSurface g, HyperbolicSurface g hg)).comp (handleSeamCollar g k)
  have hι₀ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι₀ :=
    ((isAnnularCollar_handleSeamCollar g k).comp_homeomorph e_u).to_empty
  have hcore_img :
      ι₀ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg (a k) := by
    change (e_u ∘ handleSeamCollar g k) '' _ = _
    rw [Set.image_comp, handleSeamCollar_core, he k]
  have h₀ : IsEssentialSimpleClosedCurve
      (ι₀ '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) :=
    hcore_img ▸ geodesicSet_isEssential hg (a k)
  have ha_eq : EssentialCurveClass.mk _ h₀ = a k := by
    rw [← mk_geodesicSet hg (a k), EssentialCurveClass.mk_eq_mk_iff, hcore_img]
    exact IsAmbientlyIsotopicSet.refl _
  have htwist_mem : Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1) ∈ H := by
    have hseam_mem : Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleSeamCollar g k).twistHomeomorph 1) ∈
        (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) :=
      handleSeamAndBraidTwists_subset_handleLickorishTwists g
        (mk_seamTwist_mem_handleSeamAndBraidTwists g k)
    have hcongr_e' : Homeomorph.MappingClassGroup.congr e'
        (Homeomorph.MappingClassGroup.mk
          ((isAnnularCollar_handleSeamCollar g k).twistHomeomorph 1)) ∈ H := by
      rw [hH_def]
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hseam_mem))
    have htwist_eq : Homeomorph.homeoCongr e_u
        ((isAnnularCollar_handleSeamCollar g k).twistHomeomorph 1) =
        hι₀.twistHomeomorph 1 := by
      have h1 := (isAnnularCollar_handleSeamCollar g k).homeoCongr_twistHomeomorph e_u 1
      have h2 := IsAnnularCollar.twistHomeomorph_congr_set
        ((isAnnularCollar_handleSeamCollar g k).comp_homeomorph e_u) hι₀ 1
      exact h1.trans h2
    have hcongr_eq : Homeomorph.MappingClassGroup.mk (hι₀.twistHomeomorph 1) =
        Homeomorph.MappingClassGroup.mk f *
          Homeomorph.MappingClassGroup.congr e'
            (Homeomorph.MappingClassGroup.mk
              ((isAnnularCollar_handleSeamCollar g k).twistHomeomorph 1)) *
          (Homeomorph.MappingClassGroup.mk f)⁻¹ := by
      rw [Homeomorph.MappingClassGroup.congr_mk, ← map_inv, ← map_mul, ← map_mul, ← htwist_eq]
      apply congrArg Homeomorph.MappingClassGroup.mk
      ext x
      rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply,
        Homeomorph.homeoCongr_apply_apply, Homeomorph.homeoCongr_apply_apply]
      rfl
    rw [hcongr_eq]
    exact H.mul_mem (H.mul_mem hf hcongr_e') (H.inv_mem hf)
  exact ⟨ι₀, hι₀, h₀, ha_eq, htwist_mem⟩

private lemma dehnTwist_mem_of_congr_handleLickorish {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))]
    (e' : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (H : Subgroup (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)))
    (hH_def : H = Subgroup.closure
      (((handleLickorishTwists g).image (Homeomorph.MappingClassGroup.congr e') :
        Finset (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) :
        Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))))
    {f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg}
    (hf : Homeomorph.MappingClassGroup.mk f ∈ H)
    {x : Homeomorph.MappingClassGroup (HandleSurface g)}
    (hx : x ∈ (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g)))) :
    Homeomorph.MappingClassGroup.congr (e'.trans f) x ∈ H := by
  rw [Homeomorph.MappingClassGroup.congr_trans, MulEquiv.trans_apply]
  obtain ⟨h, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ x
  have h1 : Homeomorph.MappingClassGroup.congr e' (Homeomorph.MappingClassGroup.mk h) ∈ H := by
    rw [hH_def]
    exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  have hcongr_eq : Homeomorph.MappingClassGroup.congr f
      (Homeomorph.MappingClassGroup.congr e' (Homeomorph.MappingClassGroup.mk h)) =
      Homeomorph.MappingClassGroup.mk f *
        Homeomorph.MappingClassGroup.congr e' (Homeomorph.MappingClassGroup.mk h) *
        (Homeomorph.MappingClassGroup.mk f)⁻¹ := by
    rw [Homeomorph.MappingClassGroup.congr_mk, Homeomorph.MappingClassGroup.congr_mk,
      ← map_inv, ← map_mul, ← map_mul]
    apply congrArg Homeomorph.MappingClassGroup.mk
    ext y
    simp [Homeomorph.homeoCongr_apply_apply]
  rw [hcongr_eq]
  exact H.mul_mem (H.mul_mem hf h1) (H.inv_mem hf)

private lemma nonSepDehnTwistGeneratorSet_subset_handleClosure {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))]
    (e' : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (a₀ : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (he' : ∀ k : Fin g, e' '' handleSeamCurve g k = geodesicSet hg (a₀ k)) :
    nonSepDehnTwistGeneratorSet g hg ⊆
      (Subgroup.closure
        (((handleLickorishTwists g).image (Homeomorph.MappingClassGroup.congr e') :
          Finset (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) :
          Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) :
        Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) := by
  classical
  set H : Subgroup (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)) :=
    Subgroup.closure
      (((handleLickorishTwists g).image (Homeomorph.MappingClassGroup.congr e') :
        Finset (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) :
        Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)))
  let P : Finset (EssentialCurveClass (HyperbolicSurface g hg)) → Prop := fun C ↦
    ∃ (f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg)
      (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg)),
      Homeomorph.MappingClassGroup.mk f ∈ H ∧
      (∀ k : Fin g, (e'.trans f) '' handleSeamCurve g k = geodesicSet hg (a k)) ∧
      Finset.univ.image a = C
  have hP₀ : P (Finset.univ.image a₀) := by
    refine ⟨1, a₀, ?_, fun k ↦ ?_, rfl⟩
    · rw [map_one]; exact H.one_mem
    · change e' '' handleSeamCurve g k = geodesicSet hg (a₀ k)
      exact he' k
  have hP_step : ∀ {C₁ C₂ : Finset (EssentialCurveClass (HyperbolicSurface g hg))},
      P C₁ → CutSystemAdj hg C₁ C₂ → P C₂ := by
    rintro C₁ C₂ ⟨f, a, hf_mem, he_a, rfl⟩ ⟨hC₁, hC₂, α, hαC₁, β, hβC₂, herase⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hαC₁
    have ha_inj : Function.Injective a := injective_of_seam_images hg a (e'.trans f) he_a
    let F_rem : Finset (EssentialCurveClass (HyperbolicSurface g hg)) :=
      (Finset.univ.erase k).image a
    have hF_rem_eq₁ : F_rem = (Finset.univ.image a).erase (a k) := by
      ext E; simp only [F_rem, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and,
        and_true]
      constructor
      · rintro ⟨j, hjk, rfl⟩
        exact ⟨fun h ↦ hjk (ha_inj h), j, rfl⟩
      · rintro ⟨hne, j, rfl⟩
        exact ⟨j, fun h ↦ hne (congrArg a h), rfl⟩
    have hF_rem_eq₂ : F_rem = C₂.erase β := hF_rem_eq₁.trans herase
    have hF_sub₁ : F_rem ⊆ Finset.univ.image a := by
      rw [hF_rem_eq₁]; exact Finset.erase_subset _ _
    have hK_conn : IsConnected ((⋃ E ∈ F_rem, geodesicSet hg E)ᶜ) :=
      isConnected_compl_biUnion_subset hg hF_sub₁ hC₁.2.2
    have haF : ∀ E ∈ F_rem, Disjoint (geodesicSet hg (a k)) (geodesicSet hg E) := by
      intro E hE
      rw [hF_rem_eq₁] at hE
      have hne : a k ≠ E := (Finset.mem_erase.mp hE).1.symm
      exact hC₁.2.1 (a k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        E (Finset.erase_subset _ _ hE) hne
    have hβF : ∀ E ∈ F_rem, Disjoint (geodesicSet hg β) (geodesicSet hg E) := by
      intro E hE
      rw [hF_rem_eq₂] at hE
      have hne : β ≠ E := (Finset.mem_erase.mp hE).1.symm
      exact hC₂.2.1 β hβC₂ E (Finset.erase_subset _ _ hE) hne
    have hU_eq₁ : (geodesicSet hg (a k) ∪ ⋃ E ∈ F_rem, geodesicSet hg E) =
        ⋃ E ∈ Finset.univ.image a, geodesicSet hg E := by
      rw [hF_rem_eq₁]
      ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_erase]
      constructor
      · rintro (hx | ⟨E, ⟨-, hE⟩, hx⟩)
        · exact ⟨a k, Finset.mem_image_of_mem _ (Finset.mem_univ k), hx⟩
        · exact ⟨E, hE, hx⟩
      · rintro ⟨E, hE, hx⟩
        by_cases heq : E = a k
        · exact Or.inl (heq ▸ hx)
        · exact Or.inr ⟨E, ⟨heq, hE⟩, hx⟩
    have hU_eq₂ : (geodesicSet hg β ∪ ⋃ E ∈ F_rem, geodesicSet hg E) =
        ⋃ E ∈ C₂, geodesicSet hg E := by
      rw [hF_rem_eq₂]
      ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_erase]
      constructor
      · rintro (hx | ⟨E, ⟨-, hE⟩, hx⟩)
        · exact ⟨β, hβC₂, hx⟩
        · exact ⟨E, hE, hx⟩
      · rintro ⟨E, hE, hx⟩
        by_cases heq : E = β
        · exact Or.inl (heq ▸ hx)
        · exact Or.inr ⟨E, ⟨heq, hE⟩, hx⟩
    have hconn_a : IsConnected ((geodesicSet hg (a k) ∪ ⋃ E ∈ F_rem, geodesicSet hg E)ᶜ) := by
      rw [hU_eq₁]; exact hC₁.2.2
    have hconn_β : IsConnected ((geodesicSet hg β ∪ ⋃ E ∈ F_rem, geodesicSet hg E)ᶜ) := by
      rw [hU_eq₂]; exact hC₂.2.2
    have hchain := exists_nonSepChain_rel hg F_rem hK_conn haF hβF hconn_a hconn_β
    clear haF hconn_a
    have hQ : ∀ u : EssentialCurveClass (HyperbolicSurface g hg),
        Relation.ReflTransGen (fun u v : EssentialCurveClass (HyperbolicSurface g hg) ↦
          (∀ E ∈ F_rem, Disjoint (geodesicSet hg u) (geodesicSet hg E)) ∧
          (∀ E ∈ F_rem, Disjoint (geodesicSet hg v) (geodesicSet hg E)) ∧
          (geodesicSet hg u ∩ geodesicSet hg v).ncard = 1) (a k) u →
        ∃ (f_u : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg)
          (a_u : Fin g → EssentialCurveClass (HyperbolicSurface g hg)),
          Homeomorph.MappingClassGroup.mk f_u ∈ H ∧
          (∀ j : Fin g, (e'.trans f_u) '' handleSeamCurve g j = geodesicSet hg (a_u j)) ∧
          a_u k = u ∧
          (∀ j : Fin g, j ≠ k → a_u j = a j) := by
      intro u hu_rel
      induction hu_rel with
      | refl => exact ⟨f, a, hf_mem, he_a, rfl, fun _ _ ↦ rfl⟩
      | @tail u v _ huv ih =>
        obtain ⟨f_u, a_u, hf_u_mem, he_u, hau_k, hau_other⟩ := ih
        let e_u : HandleSurface g ≃ₜ HyperbolicSurface g hg := e'.trans f_u
        have hdisj_u : ∀ j : Fin g, j ≠ k →
            Disjoint (geodesicSet hg (a_u j)) (geodesicSet hg v) := by
          intro j hjk
          rw [hau_other j hjk]
          have hjF : a j ∈ F_rem :=
            Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩
          exact (huv.2.1 (a j) hjF).symm
        have hcard_uv : (geodesicSet hg (a_u k) ∩ geodesicSet hg v).ncard = 1 := by
          rw [hau_k]; exact huv.2.2
        obtain ⟨Φ_mv, hΦ_mv_mem, hΦ_mv_img⟩ :=
          exists_lickorishTwist_move_handleLongitude hg e_u a_u he_u k v hdisj_u hcard_uv
        have htwist_u := dehnTwist_seam_mem_closure hg e' H rfl hf_u_mem a_u he_u k
        rw [hau_k] at htwist_u
        let e_mv : HandleSurface g ≃ₜ HyperbolicSurface g hg := Φ_mv.symm.trans e_u
        let ι_lon : C(CompactAnnulus, HyperbolicSurface g hg) :=
          (e_mv : C(HandleSurface g, HyperbolicSurface g hg)).comp (handleLongitudeCollar g k)
        have hι_lon : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_lon :=
          ((isAnnularCollar_handleLongitudeCollar g k).comp_homeomorph e_mv).to_empty
        have hlon_core :
            ι_lon '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
              geodesicSet hg v := by
          change (e_u ∘ Φ_mv.symm ∘ handleLongitudeCollar g k) '' _ = _
          rw [Set.image_comp, Set.image_comp, handleLongitudeCollar_core, ← hΦ_mv_img]
          ext y
          simp only [Set.mem_image, exists_exists_and_eq_and, Φ_mv.symm_apply_apply,
            e_u.apply_symm_apply, exists_eq_right]
        have hlon_ess : IsEssentialSimpleClosedCurve
            (ι_lon '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) :=
          hlon_core ▸ geodesicSet_isEssential hg v
        have hlon_mk : EssentialCurveClass.mk _ hlon_ess = v := by
          rw [← mk_geodesicSet hg v, EssentialCurveClass.mk_eq_mk_iff, hlon_core]
          exact IsAmbientlyIsotopicSet.refl _
        have hΦ_congr_mem : Homeomorph.MappingClassGroup.congr e_u
            (Homeomorph.MappingClassGroup.mk Φ_mv) ∈ H := by
          have hmem : ∀ y ∈ Subgroup.closure
                (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))),
              Homeomorph.MappingClassGroup.congr e_u y ∈ H := by
            intro y hy
            induction hy using Subgroup.closure_induction with
            | mem y hy => exact dehnTwist_mem_of_congr_handleLickorish hg e' H rfl hf_u_mem hy
            | one => rw [map_one]; exact H.one_mem
            | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact H.mul_mem ih1 ih2
            | inv _ _ ih => rw [map_inv]; exact H.inv_mem ih
          exact hmem _ hΦ_mv_mem
        have hι_lon_mem : Homeomorph.MappingClassGroup.mk (hι_lon.twistHomeomorph 1) ∈ H := by
          have hlon_base : Homeomorph.MappingClassGroup.mk
              ((isAnnularCollar_handleLongitudeCollar g k).twistHomeomorph 1) ∈
              (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) :=
            mk_longitudeTwist_mem_handleLickorishTwists g k
          have h1 : Homeomorph.MappingClassGroup.congr e_u
              (Homeomorph.MappingClassGroup.mk
                ((isAnnularCollar_handleLongitudeCollar g k).twistHomeomorph 1)) ∈ H :=
            dehnTwist_mem_of_congr_handleLickorish hg e' H rfl hf_u_mem hlon_base
          have hcongr_inv : Homeomorph.MappingClassGroup.congr e_u
              ((Homeomorph.MappingClassGroup.mk Φ_mv)⁻¹ *
                Homeomorph.MappingClassGroup.mk
                  ((isAnnularCollar_handleLongitudeCollar g k).twistHomeomorph 1) *
                Homeomorph.MappingClassGroup.mk Φ_mv) ∈ H := by
            rw [map_mul, map_mul, map_inv]
            exact H.mul_mem (H.mul_mem (H.inv_mem hΦ_congr_mem) h1) hΦ_congr_mem
          have heq_twist : Homeomorph.MappingClassGroup.mk (hι_lon.twistHomeomorph 1) =
              Homeomorph.MappingClassGroup.congr e_u
                ((Homeomorph.MappingClassGroup.mk Φ_mv)⁻¹ *
                  Homeomorph.MappingClassGroup.mk
                    ((isAnnularCollar_handleLongitudeCollar g k).twistHomeomorph 1) *
                  Homeomorph.MappingClassGroup.mk Φ_mv) := by
            rw [← map_inv, ← map_mul, ← map_mul, Homeomorph.MappingClassGroup.congr_mk]
            have htwist_eq : Homeomorph.homeoCongr e_mv
                ((isAnnularCollar_handleLongitudeCollar g k).twistHomeomorph 1) =
                hι_lon.twistHomeomorph 1 := by
              have hA :=
                (isAnnularCollar_handleLongitudeCollar g k).homeoCongr_twistHomeomorph e_mv 1
              have hB := IsAnnularCollar.twistHomeomorph_congr_set
                ((isAnnularCollar_handleLongitudeCollar g k).comp_homeomorph e_mv) hι_lon 1
              exact hA.trans hB
            rw [← htwist_eq]
            apply congrArg Homeomorph.MappingClassGroup.mk
            ext y
            simp only [e_mv, Homeomorph.homeoCongr_apply_apply, Homeomorph.mul_apply,
              Homeomorph.inv_apply, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
              Homeomorph.symm_symm]
          rwa [heq_twist]
        let K_rem : Set (HyperbolicSurface g hg) := ⋃ E ∈ F_rem, geodesicSet hg E
        have hK_closed : IsClosed K_rem :=
          F_rem.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet_assembly hg E
        have hdisj_swap : Disjoint (geodesicSet hg u ∪ geodesicSet hg v) K_rem :=
          Set.disjoint_union_left.mpr
            ⟨Set.disjoint_iUnion₂_right.mpr huv.1, Set.disjoint_iUnion₂_right.mpr huv.2.1⟩
        obtain ⟨ι_u, ι_v, hι_u, hι_v, ε₁, ε₂, -, -,
            hcore_u, hcore_v, -, -, hswap_smul, hswap_fix⟩ :=
          exists_dehnTwist_swap_of_inter_eq_one hg huv.2.2 hK_closed hdisj_swap
        have hcore_u_ess : IsEssentialSimpleClosedCurve
            (ι_u '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) := by
          rw [hcore_u]; exact geodesicSet_isEssential hg u
        have hcore_u_mk : EssentialCurveClass.mk _ hcore_u_ess =
            (1 : Homeomorph.MappingClassGroup (HyperbolicSurface g hg)) • u := by
          rw [one_smul, ← mk_geodesicSet hg u, EssentialCurveClass.mk_eq_mk_iff, hcore_u]
          exact IsAmbientlyIsotopicSet.refl _
        have hTu_mem : Homeomorph.MappingClassGroup.mk (hι_u.twistHomeomorph 1) ∈ H :=
          dehnTwist_mem_subgroup_of_orbit hg H htwist_u H.one_mem hι_u hcore_u_ess hcore_u_mk
        have hcore_v_ess : IsEssentialSimpleClosedCurve
            (ι_v '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) := by
          rw [hcore_v]; exact geodesicSet_isEssential hg v
        have hcore_v_mk : EssentialCurveClass.mk _ hcore_v_ess =
            (1 : Homeomorph.MappingClassGroup (HyperbolicSurface g hg)) • v := by
          rw [one_smul, ← mk_geodesicSet hg v, EssentialCurveClass.mk_eq_mk_iff, hcore_v]
          exact IsAmbientlyIsotopicSet.refl _
        have hTv_mem : Homeomorph.MappingClassGroup.mk (hι_v.twistHomeomorph 1) ∈ H :=
          dehnTwist_mem_subgroup_of_orbit hg H ⟨ι_lon, hι_lon, hlon_ess, hlon_mk, hι_lon_mem⟩
            H.one_mem hι_v hcore_v_ess hcore_v_mk
        let swap : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
          hι_u.twistHomeomorph ε₁ * hι_v.twistHomeomorph ε₂
        have hzpow_mk {ι' : C(CompactAnnulus, HyperbolicSurface g hg)}
            (hι' : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι') (ε : ℤ) :
            Homeomorph.MappingClassGroup.mk (hι'.twistHomeomorph ε) =
              Homeomorph.MappingClassGroup.mk (hι'.twistHomeomorph 1) ^ ε := by
          have h := hι'.mappingClassDehnTwistHom.map_zpow (Multiplicative.ofAdd 1) ε
          have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ ε = Multiplicative.ofAdd ε := by
            rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
          rw [hpow, IsAnnularCollar.mappingClassDehnTwistHom_ofAdd] at h
          rw [IsAnnularCollar.mappingClassDehnTwistHom_ofAdd] at h
          exact h
        have hswap_mk_eq : Homeomorph.MappingClassGroup.mk swap =
            Homeomorph.MappingClassGroup.mk (hι_u.twistHomeomorph 1) ^ ε₁ *
              Homeomorph.MappingClassGroup.mk (hι_v.twistHomeomorph 1) ^ ε₂ := by
          change Homeomorph.MappingClassGroup.mk
              (hι_u.twistHomeomorph ε₁ * hι_v.twistHomeomorph ε₂) = _
          rw [map_mul, hzpow_mk hι_u ε₁, hzpow_mk hι_v ε₂]
        have hswap_mem : Homeomorph.MappingClassGroup.mk swap ∈ H := by
          rw [hswap_mk_eq]
          exact H.mul_mem (H.zpow_mem hTu_mem ε₁) (H.zpow_mem hTv_mem ε₂)
        let a_v : Fin g → EssentialCurveClass (HyperbolicSurface g hg) :=
          Function.update a_u k v
        let C_raw : Fin g → Set (HyperbolicSurface g hg) :=
          fun j ↦ (e_u.trans swap) '' handleSeamCurve g j
        have hC_ess : ∀ j : Fin g, IsEssentialSimpleClosedCurve (C_raw j) := fun j ↦
          (isEssentialSimpleClosedCurve_handleSeamCurve g j).image (e_u.trans swap)
        have hC_disj : Pairwise fun i j ↦ Disjoint (C_raw i) (C_raw j) := fun i j hij ↦
          Set.disjoint_image_of_injective (e_u.trans swap).injective
            (pairwise_disjoint_handleSeamCurve g hij)
        have hC_mk : ∀ j : Fin g, EssentialCurveClass.mk (C_raw j) (hC_ess j) = a_v j := by
          intro j
          have hC_raw_eq : C_raw j = swap '' geodesicSet hg (a_u j) := by
            rw [← he_u j, ← Set.image_comp]
            rfl
          by_cases hjk : j = k
          · subst hjk
            dsimp only [a_v]
            rw [Function.update_self]
            have hC_raw_u : C_raw j = swap '' geodesicSet hg u := by
              rw [hC_raw_eq, hau_k]
            have hC_ess_u : IsEssentialSimpleClosedCurve (swap '' geodesicSet hg u) :=
              (geodesicSet_isEssential hg u).image swap
            have hmk_eq : EssentialCurveClass.mk (C_raw j) (hC_ess j) =
                EssentialCurveClass.mk (swap '' geodesicSet hg u) hC_ess_u := by
              rw [EssentialCurveClass.mk_eq_mk_iff, hC_raw_u]
              exact IsAmbientlyIsotopicSet.refl _
            have hsmul : Homeomorph.MappingClassGroup.mk swap • u =
                EssentialCurveClass.mk (swap '' geodesicSet hg u) hC_ess_u := by
              conv_lhs => rw [← mk_geodesicSet hg u]
              exact EssentialCurveClass.smul_mk swap _ _
            exact hmk_eq.trans (hsmul.symm.trans (by rw [hswap_mk_eq]; exact hswap_smul))
          · dsimp only [a_v]
            rw [Function.update_of_ne hjk, hau_other j hjk]
            have hC_raw_a : C_raw j = swap '' geodesicSet hg (a j) := by
              rw [hC_raw_eq, hau_other j hjk]
            have haj_sub : geodesicSet hg (a j) ⊆ K_rem :=
              Set.subset_biUnion_of_mem
                (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩)
            have hfix_j : swap '' geodesicSet hg (a j) = geodesicSet hg (a j) := by
              ext z; simp only [Set.mem_image]
              exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (hswap_fix y (haj_sub hy)).symm ▸ hy,
                fun hz ↦ ⟨z, hz, hswap_fix z (haj_sub hz)⟩⟩
            rw [← mk_geodesicSet hg (a j), EssentialCurveClass.mk_eq_mk_iff, hC_raw_a, hfix_j]
            exact IsAmbientlyIsotopicSet.refl _
        have hC_inj : Function.Injective
            (fun j ↦ EssentialCurveClass.mk (C_raw j) (hC_ess j)) := by
          intro i j hij
          dsimp only at hij
          rw [hC_mk i, hC_mk j] at hij
          by_contra hne
          have hdj : Disjoint (geodesicSet hg (a_v i)) (geodesicSet hg (a_v j)) := by
            dsimp only [a_v]
            by_cases hik : i = k <;> by_cases hjk : j = k
            · exact absurd (hik.trans hjk.symm) hne
            · subst hik; rw [Function.update_self, Function.update_of_ne hjk, hau_other j hjk]
              exact huv.2.1 (a j) (Finset.mem_image.mpr
                ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩)
            · subst hjk; rw [Function.update_of_ne hik, Function.update_self, hau_other i hik]
              exact (huv.2.1 (a i) (Finset.mem_image.mpr
                ⟨i, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩, rfl⟩)).symm
            · rw [Function.update_of_ne hik, Function.update_of_ne hjk,
                hau_other i hik, hau_other j hjk]
              exact hC₁.2.1 (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
                (a j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
                (fun heq ↦ hne (ha_inj heq))
          rw [hij] at hdj
          obtain ⟨z, hz⟩ := (geodesicSet_isEssential hg (a_v j)).1.nonempty
          exact Set.disjoint_left.mp hdj hz hz
        obtain ⟨Φ_str, hΦ_str⟩ :=
          exists_ambientIsotopy_straighten_disjoint_curves hg g C_raw hC_ess hC_disj hC_inj
        let f_v : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
          (f_u.trans swap).trans Φ_str.finalHomeomorph
        have hf_v_mem : Homeomorph.MappingClassGroup.mk f_v ∈ H := by
          have hm1 : Homeomorph.MappingClassGroup.mk f_v =
              Homeomorph.MappingClassGroup.mk Φ_str.finalHomeomorph *
                (Homeomorph.MappingClassGroup.mk swap *
                  Homeomorph.MappingClassGroup.mk f_u) := by
            change Homeomorph.MappingClassGroup.mk (Φ_str.finalHomeomorph * (swap * f_u)) = _
            rw [map_mul, map_mul]
          have hΦ_one : Homeomorph.MappingClassGroup.mk Φ_str.finalHomeomorph = 1 :=
            Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ_str, rfl⟩
          rw [hm1, hΦ_one, one_mul]
          exact H.mul_mem hswap_mem hf_u_mem
        refine ⟨f_v, a_v, hf_v_mem, fun j ↦ ?_, Function.update_self k v a_u,
          fun j hjk ↦ (Function.update_of_ne hjk v a_u).trans (hau_other j hjk)⟩
        change (Φ_str.finalHomeomorph ∘ (e_u.trans swap)) '' handleSeamCurve g j = _
        rw [Set.image_comp]
        exact (hΦ_str j).trans (by rw [hC_mk j])
    obtain ⟨f_final, a_final, hf_final_mem, he_final, ha_k, ha_other⟩ := hQ β hchain
    refine ⟨f_final, a_final, hf_final_mem, he_final, ?_⟩
    have himg_eq : Finset.univ.image a_final = insert β F_rem := by
      ext E
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hjk : j = k
        · subst hjk; exact Or.inl ha_k
        · right; rw [ha_other j hjk]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩
      · rintro (rfl | hE)
        · exact ⟨k, ha_k⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
          exact ⟨j, ha_other j (Finset.mem_erase.mp hj).1⟩
    rw [himg_eq, hF_rem_eq₂, Finset.insert_erase hβC₂]
  have hP_all : ∀ C : Finset (EssentialCurveClass (HyperbolicSurface g hg)),
      IsCutSystem hg C → P C := by
    intro C hC
    have hreach := cutSystem_reachable hg (isCutSystem_of_seam_images hg a₀ e' he') hC
    clear hC
    induction hreach with
    | refl => exact hP₀
    | @tail B D _ hadj ih => exact hP_step ih hadj
  rintro x hx
  obtain ⟨γ, ι, hι, hcore_ess, hγ_ns, hcore_eq, rfl⟩ :=
    (mem_nonSepDehnTwistGeneratorSet_iff (hg := hg)).mp hx
  obtain ⟨C, hC_sys, hγC⟩ := exists_cutSystem_mem_of_isNonSeparatingCurve hg hγ_ns
  obtain ⟨f, a, hf_mem, he_a, himg_a⟩ := hP_all C hC_sys
  rw [← himg_a] at hγC
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hγC
  have hbase := dehnTwist_seam_mem_closure hg e' H rfl hf_mem a he_a k
  have hcore_eq' : EssentialCurveClass.mk _ hcore_ess =
      (1 : Homeomorph.MappingClassGroup (HyperbolicSurface g hg)) • a k := by
    rw [one_smul]; exact hcore_eq
  exact dehnTwist_mem_subgroup_of_orbit hg H hbase H.one_mem hι hcore_ess hcore_eq'

private lemma induced_circleOrientationHom_comp {X : Type*} [TopologicalSpace X]
    {S : Set X} {f g : X ≃ₜ X} (hf : f '' S = S) (hg : g '' S = S)
    (e : Circle ≃ₜ S) :
    Homeomorph.circleOrientationHom
      ((e.trans (((f.trans g).image S).trans (Homeomorph.setCongr
        (by change (g ∘ f) '' S = S; rw [Set.image_comp, hf, hg])))).trans e.symm) =
      Homeomorph.circleOrientationHom
        ((e.trans ((g.image S).trans (Homeomorph.setCongr hg))).trans e.symm) *
      Homeomorph.circleOrientationHom
        ((e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm) := by
  have hfg : (f.trans g) '' S = S := by
    change (g ∘ f) '' S = S; rw [Set.image_comp, hf, hg]
  have heq :
      (e.trans (((f.trans g).image S).trans (Homeomorph.setCongr hfg))).trans e.symm =
      ((e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm).trans
        ((e.trans ((g.image S).trans (Homeomorph.setCongr hg))).trans e.symm) := by
    ext u
    have h1 : (e.trans (((f.trans g).image S).trans (Homeomorph.setCongr hfg))).trans e.symm u =
        (((e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm).trans
          ((e.trans ((g.image S).trans (Homeomorph.setCongr hg))).trans e.symm)) u := by
      apply e.injective
      apply Subtype.ext
      simp only [Homeomorph.trans_apply, e.apply_symm_apply]
      rfl
    exact congrArg (fun z : Circle ↦ (z : ℂ)) h1
  rw [heq, Homeomorph.circleOrientationHom_trans]

private lemma forall_circleOrientationHom_eq_one_of_exists {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X ≃ₜ X} (hf : f '' S = S) (e₀ : Circle ≃ₜ S)
    (horient : Homeomorph.circleOrientationHom
      ((e₀.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e₀.symm) = 1)
    (e : Circle ≃ₜ S) :
    Homeomorph.circleOrientationHom
      ((e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm) = 1 := by
  let ψ : Circle ≃ₜ Circle := e.trans e₀.symm
  have hconj : (e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm =
      ψ.trans (((e₀.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e₀.symm).trans
        ψ.symm) := by
    ext u
    have h1 : (e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm u =
        (ψ.trans (((e₀.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e₀.symm).trans
          ψ.symm)) u := by
      apply e.injective
      apply Subtype.ext
      simp only [ψ, Homeomorph.trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
        e₀.apply_symm_apply, e.apply_symm_apply]
    exact congrArg (fun z : Circle ↦ (z : ℂ)) h1
  rw [hconj, Homeomorph.circleOrientationHom_trans, Homeomorph.circleOrientationHom_trans,
    horient, mul_one, ← Homeomorph.circleOrientationHom_trans, ψ.self_trans_symm,
    Homeomorph.circleOrientationHom_refl]

private lemma induced_circleOrientationHom_eq_one_of_fix {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X ≃ₜ X} (hf : f '' S = S) (hfix : ∀ x ∈ S, f x = x) (e : Circle ≃ₜ S) :
    Homeomorph.circleOrientationHom
      ((e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm) = 1 := by
  have hid : (e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm =
      Homeomorph.refl Circle := by
    ext u
    have h1 : (e.trans ((f.image S).trans (Homeomorph.setCongr hf))).trans e.symm u = u := by
      apply e.injective
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, e.apply_symm_apply]
      apply Subtype.ext
      exact hfix (e u : X) (e u).2
    rw [h1]; rfl
  rw [hid, Homeomorph.circleOrientationHom_refl]

/-- **Genus-$g \ge 2$ Dehn–Lickorish theorem on `HyperbolicSurface g hg`**: for any $2$-dimensional
charted-space structure and homological orientation on `TopologicalSpace.HyperbolicSurface g hg`,
`o.orientedMappingClassSubgroup hE` is generated by the finitely many Dehn twists
`(handleLickorishTwists g).image (congr e')`. -/
theorem lickorish_dehnTwist_generation_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (HyperbolicSurface g hg)]
    (o : HomologicalOrientation (HyperbolicSurface g hg) E 2) (hE : Module.finrank ℝ E = 2) :
    ∃ F : Finset (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)),
      (F : Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) ⊆
        Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (HyperbolicSurface g hg) ∧
      Subgroup.closure (F : Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) =
        o.orientedMappingClassSubgroup hE := by
  classical
  obtain ⟨e₀⟩ := exists_hyperbolicSurface_homeomorph_handleSurface hg
  let C_raw : Fin g → Set (HyperbolicSurface g hg) := fun i ↦ e₀ '' handleSeamCurve g i
  have hC_ess : ∀ i : Fin g, IsEssentialSimpleClosedCurve (C_raw i) := fun i ↦
    (isEssentialSimpleClosedCurve_handleSeamCurve g i).image e₀
  have hC_disj : Pairwise fun i j ↦ Disjoint (C_raw i) (C_raw j) := fun i j hij ↦
    Set.disjoint_image_of_injective e₀.injective (pairwise_disjoint_handleSeamCurve g hij)
  let a₀ : Fin g → EssentialCurveClass (HyperbolicSurface g hg) :=
    fun i ↦ EssentialCurveClass.mk (C_raw i) (hC_ess i)
  have ha₀_inj : Function.Injective a₀ := fun i j hij ↦ by
    by_contra hne
    have hiso : IsAmbientlyIsotopicSet (e₀.symm '' (e₀ '' handleSeamCurve g i))
        (e₀.symm '' (e₀ '' handleSeamCurve g j)) :=
      (EssentialCurveClass.mk_eq_mk_iff.mp hij).image e₀.symm
    have hsimp (k : Fin g) : e₀.symm '' (e₀ '' handleSeamCurve g k) = handleSeamCurve g k := by
      rw [← Set.image_comp, show e₀.symm ∘ e₀ = id from funext e₀.symm_apply_apply, Set.image_id]
    rw [hsimp i, hsimp j] at hiso
    exact not_isAmbientlyIsotopicSet_handleSeam_ne hne hiso
  obtain ⟨Φ₀, hΦ₀⟩ :=
    exists_ambientIsotopy_straighten_disjoint_curves hg g C_raw hC_ess hC_disj ha₀_inj
  let e' : HandleSurface g ≃ₜ HyperbolicSurface g hg := e₀.trans Φ₀.finalHomeomorph
  have he' : ∀ k : Fin g, e' '' handleSeamCurve g k = geodesicSet hg (a₀ k) := fun k ↦ by
    change (Φ₀.finalHomeomorph ∘ e₀) '' handleSeamCurve g k = geodesicSet hg (a₀ k)
    rw [Set.image_comp]; exact hΦ₀ k
  let F : Finset (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)) :=
    (handleLickorishTwists g).image (Homeomorph.MappingClassGroup.congr e')
  have hF_sub : (F : Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg))) ⊆
      Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (HyperbolicSurface g hg) := by
    rw [Finset.coe_image, ← Homeomorph.MappingClassGroup.congr_dehnTwistGeneratorSet e']
    exact Set.image_mono (handleLickorishTwists_subset_dehnTwistGeneratorSet g)
  set H := Subgroup.closure (F : Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)))
  have hH_le : H ≤ o.orientedMappingClassSubgroup hE :=
    (Subgroup.closure_mono hF_sub).trans
      (o.closure_dehnTwistGeneratorSet_le_orientedMappingClassSubgroup hE)
  have hnonSep_le : Subgroup.closure (nonSepDehnTwistGeneratorSet g hg) ≤ H :=
    (Subgroup.closure_le H).mpr (nonSepDehnTwistGeneratorSet_subset_handleClosure hg e' a₀ he')
  have ha₀_disj : Pairwise fun i j ↦ Disjoint (geodesicSet hg (a₀ i)) (geodesicSet hg (a₀ j)) :=
    pairwise_disjoint_of_seam_images hg a₀ e' he'
  have hC₀_sys : IsCutSystem hg (Finset.univ.image a₀) := isCutSystem_of_seam_images hg a₀ e' he'
  have hC₀_conn : IsConnected ((⋃ i : Fin g, geodesicSet hg (a₀ i))ᶜ) := by
    have hU : (⋃ i : Fin g, geodesicSet hg (a₀ i)) =
        ⋃ E ∈ Finset.univ.image a₀, geodesicSet hg E := by
      ext y; simp [Finset.mem_image]
    rw [hU]; exact hC₀_sys.2.2
  refine ⟨F, hF_sub, le_antisymm hH_le fun x hx ↦ ?_⟩
  obtain ⟨f₀, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ x
  let β : Fin g → EssentialCurveClass (HyperbolicSurface g hg) :=
    fun i ↦ Homeomorph.MappingClassGroup.mk f₀ • a₀ i
  have hβ_inj : Function.Injective β := fun i j hij ↦
    ha₀_inj (MulAction.injective (Homeomorph.MappingClassGroup.mk f₀) hij)
  let C_β : Fin g → Set (HyperbolicSurface g hg) := fun i ↦ f₀ '' geodesicSet hg (a₀ i)
  have hCβ_ess : ∀ i : Fin g, IsEssentialSimpleClosedCurve (C_β i) := fun i ↦
    (geodesicSet_isEssential hg (a₀ i)).image f₀
  have hCβ_disj : Pairwise fun i j ↦ Disjoint (C_β i) (C_β j) := fun i j hij ↦
    Set.disjoint_image_of_injective f₀.injective (ha₀_disj hij)
  have hCβ_mk : ∀ i : Fin g, EssentialCurveClass.mk (C_β i) (hCβ_ess i) = β i := fun i ↦ by
    conv_rhs => dsimp only [β]; rw [← mk_geodesicSet hg (a₀ i)]
    exact (EssentialCurveClass.smul_mk f₀ _ _).symm
  have hCβ_inj : Function.Injective (fun i ↦ EssentialCurveClass.mk (C_β i) (hCβ_ess i)) := by
    intro i j hij; dsimp only at hij; rw [hCβ_mk i, hCβ_mk j] at hij; exact hβ_inj hij
  obtain ⟨Φ_β, hΦ_β⟩ :=
    exists_ambientIsotopy_straighten_disjoint_curves hg g C_β hCβ_ess hCβ_disj hCβ_inj
  have hβ_disj : Pairwise fun i j ↦ Disjoint (geodesicSet hg (β i)) (geodesicSet hg (β j)) := by
    intro i j hij
    have heq_k (k : Fin g) :
        (f₀.trans Φ_β.finalHomeomorph) '' geodesicSet hg (a₀ k) = geodesicSet hg (β k) := by
      change (Φ_β.finalHomeomorph ∘ f₀) '' geodesicSet hg (a₀ k) = _
      rw [Set.image_comp]; exact (hΦ_β k).trans (by rw [hCβ_mk k])
    rw [← heq_k i, ← heq_k j]
    exact Set.disjoint_image_of_injective (f₀.trans Φ_β.finalHomeomorph).injective
      (ha₀_disj hij)
  have hβ_conn : IsConnected ((⋃ i : Fin g, geodesicSet hg (β i))ᶜ) := by
    have hU : (⋃ i : Fin g, geodesicSet hg (β i)) =
        (f₀.trans Φ_β.finalHomeomorph) '' (⋃ i : Fin g, geodesicSet hg (a₀ i)) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨i, hy⟩
        have hy' : y ∈ (f₀.trans Φ_β.finalHomeomorph) '' geodesicSet hg (a₀ i) := by
          change y ∈ (Φ_β.finalHomeomorph ∘ f₀) '' geodesicSet hg (a₀ i)
          rw [Set.image_comp, hΦ_β i, hCβ_mk i]; exact hy
        obtain ⟨z, hz, hzy⟩ := hy'
        exact ⟨z, ⟨i, hz⟩, hzy⟩
      · rintro ⟨z, ⟨i, hz⟩, rfl⟩
        refine ⟨i, ?_⟩
        rw [← hCβ_mk i, ← hΦ_β i, ← Set.image_comp]
        exact ⟨z, hz, rfl⟩
    rw [hU, ← Set.image_compl_eq (f₀.trans Φ_β.finalHomeomorph).bijective]
    exact hC₀_conn.image _ (f₀.trans Φ_β.finalHomeomorph).continuous.continuousOn
  obtain ⟨d₁, hd₁_nonSep, hd₁_align⟩ :=
    exists_dehnTwist_tuple_align_nonSep hg g a₀ β ha₀_disj hβ_disj hC₀_conn hβ_conn
  have hd₁_mem : Homeomorph.MappingClassGroup.mk d₁ ∈ H := hnonSep_le hd₁_nonSep
  let g₁ : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg := d₁⁻¹ * f₀
  have hg₁_fix : ∀ i : Fin g, Homeomorph.MappingClassGroup.mk g₁ • a₀ i = a₀ i := by
    intro i
    change Homeomorph.MappingClassGroup.mk (d₁⁻¹ * f₀) • a₀ i = a₀ i
    rw [map_mul, map_inv, mul_smul]
    change (Homeomorph.MappingClassGroup.mk d₁)⁻¹ • β i = a₀ i
    rw [← hd₁_align i, inv_smul_smul]
  obtain ⟨Φ_set, hΦ_set⟩ :=
    exists_ambientIsotopy_fix_geodesic_setwise_family hg g a₀ ha₀_disj g₁ hg₁_fix
  let g₂ : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg := g₁.trans Φ_set.finalHomeomorph
  have hg₂_mk : Homeomorph.MappingClassGroup.mk g₂ =
      (Homeomorph.MappingClassGroup.mk d₁)⁻¹ * Homeomorph.MappingClassGroup.mk f₀ := by
    change Homeomorph.MappingClassGroup.mk (Φ_set.finalHomeomorph * (d₁⁻¹ * f₀)) = _
    have hΦ_one : Homeomorph.MappingClassGroup.mk Φ_set.finalHomeomorph = 1 :=
      Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ_set, rfl⟩
    rw [map_mul, map_mul, map_inv, hΦ_one, one_mul]
  let e_i : (i : Fin g) → Circle ≃ₜ geodesicSet hg (a₀ i) :=
    fun i ↦ Classical.choice (geodesicSet_isEssential hg (a₀ i)).1
  have hstep : ∀ m : ℕ, m ≤ g →
      ∃ (g_m : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg)
        (himg : ∀ i : Fin g, g_m '' geodesicSet hg (a₀ i) = geodesicSet hg (a₀ i)),
        Homeomorph.MappingClassGroup.mk g_m * (Homeomorph.MappingClassGroup.mk g₂)⁻¹ ∈ H ∧
        ∀ i : Fin g, i.val < m →
          Homeomorph.circleOrientationHom
            (((e_i i).trans ((g_m.image (geodesicSet hg (a₀ i))).trans
              (Homeomorph.setCongr (himg i)))).trans (e_i i).symm) = 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨g₂, hΦ_set, by rw [mul_inv_cancel]; exact H.one_mem,
        fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨g_m, himg_m, hgm_mem, hori_m⟩ := ih (Nat.le_of_succ_le hm)
      let i₀ : Fin g := ⟨m, hm⟩
      let sgn₀ : ℤˣ := Homeomorph.circleOrientationHom
        (((e_i i₀).trans ((g_m.image (geodesicSet hg (a₀ i₀))).trans
          (Homeomorph.setCongr (himg_m i₀)))).trans (e_i i₀).symm)
      by_cases hsgn : sgn₀ = 1
      · refine ⟨g_m, himg_m, hgm_mem, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hori_m i hlt
        · have hi₀ : i = i₀ := Fin.ext heq
          subst hi₀; exact hsgn
      · have hsgn_neg : sgn₀ = -1 := (Int.units_eq_one_or sgn₀).resolve_left hsgn
        let F_i₀ : Finset (EssentialCurveClass (HyperbolicSurface g hg)) :=
          (Finset.univ.erase i₀).image a₀
        have ha₀F : ∀ E ∈ F_i₀, Disjoint (geodesicSet hg (a₀ i₀)) (geodesicSet hg E) := by
          intro E hE
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
          exact ha₀_disj (Finset.mem_erase.mp hj).1.symm
        have hconn_i₀ : IsConnected ((geodesicSet hg (a₀ i₀) ∪
            ⋃ E ∈ F_i₀, geodesicSet hg E)ᶜ) := by
          have hU : (geodesicSet hg (a₀ i₀) ∪ ⋃ E ∈ F_i₀, geodesicSet hg E) =
              ⋃ i : Fin g, geodesicSet hg (a₀ i) := by
            ext y
            simp only [F_i₀, Set.mem_union, Set.mem_iUnion, Finset.mem_image, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · rintro (hy | ⟨_, ⟨j, -, rfl⟩, hy⟩)
              · exact ⟨i₀, hy⟩
              · exact ⟨j, hy⟩
            · rintro ⟨j, hy⟩
              by_cases hj : j = i₀
              · exact Or.inl (hj ▸ hy)
              · exact Or.inr ⟨a₀ j, ⟨j, hj, rfl⟩, hy⟩
          rw [hU]; exact hC₀_conn
        obtain ⟨h_rev, hh_nonSep, hh_fix, hh_smul, horient_rev⟩ :=
          exists_dehnTwist_reverse_orientation_rel_nonSep hg F_i₀ ha₀F hconn_i₀
        let K_fix : Set (HyperbolicSurface g hg) := ⋃ E ∈ F_i₀, geodesicSet hg E
        have hK_closed : IsClosed K_fix :=
          F_i₀.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet_assembly hg E
        have hK_geod : ∀ x ∈ K_fix, ∃ (γ' : PSL(2, ℝ)) (hγ' : γ' ∈ hyperbolicSurfaceGroup g hg)
            (hne' : γ' ≠ 1), x ∈ closedGeodesicSet hg γ' hγ' hne' ∧
              closedGeodesicSet hg γ' hγ' hne' ⊆ K_fix := by
          intro x hxK
          obtain ⟨E, hEF, hxE⟩ := Set.mem_iUnion₂.mp hxK
          exact ⟨(geodesicRep hg E).γ, (geodesicRep hg E).mem, (geodesicRep hg E).ne_one,
            hxE, fun y hy ↦ Set.mem_biUnion hEF (by rw [geodesicSet_def]; exact hy)⟩
        let C' : Set (HyperbolicSurface g hg) := h_rev '' geodesicSet hg (a₀ i₀)
        have hC'_ess : IsEssentialSimpleClosedCurve C' :=
          (geodesicSet_isEssential hg (a₀ i₀)).image h_rev
        have hC'_mk : EssentialCurveClass.mk C' hC'_ess = a₀ i₀ := by
          have hsmul : Homeomorph.MappingClassGroup.mk h_rev • a₀ i₀ =
              EssentialCurveClass.mk C' hC'_ess := by
            conv_lhs => rw [← mk_geodesicSet hg (a₀ i₀)]
            exact EssentialCurveClass.smul_mk h_rev _ _
          exact hsmul.symm.trans hh_smul
        have hK_disj_G : Disjoint K_fix (geodesicSet hg (EssentialCurveClass.mk C' hC'_ess)) := by
          rw [hC'_mk, Set.disjoint_iUnion₂_left]
          intro E hEF
          exact (ha₀F E hEF).symm
        have hK_disj_C' : Disjoint K_fix C' := by
          rw [Set.disjoint_left]
          rintro x hxK ⟨y, hy, hyx⟩
          have hfix_x := hh_fix x hxK
          have hxy : y = x := h_rev.injective (hyx.trans hfix_x.symm)
          rw [hxy] at hy
          obtain ⟨E, hEF, hxE⟩ := Set.mem_iUnion₂.mp hxK
          exact Set.disjoint_left.mp (ha₀F E hEF) hy hxE
        obtain ⟨Φ_str, hΦ_str_fix, hΦ_str_img⟩ :=
          exists_ambientIsotopy_straighten_curve_fixing hg hC'_ess hK_closed hK_geod
            hK_disj_C' hK_disj_G
        let k_rev : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
          h_rev.trans Φ_str.finalHomeomorph
        have hk_img_i₀ : k_rev '' geodesicSet hg (a₀ i₀) = geodesicSet hg (a₀ i₀) := by
          change (Φ_str.finalHomeomorph ∘ h_rev) '' geodesicSet hg (a₀ i₀) = _
          rw [Set.image_comp]
          exact hΦ_str_img.trans (by rw [hC'_mk])
        have hk_fix_other : ∀ j : Fin g, j ≠ i₀ → ∀ x ∈ geodesicSet hg (a₀ j),
            k_rev x = x := by
          intro j hj x hx
          have hxK : x ∈ K_fix :=
            Set.mem_biUnion (Finset.mem_image.mpr
              ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) hx
          change Φ_str.finalHomeomorph (h_rev x) = x
          rw [hh_fix x hxK, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact hΦ_str_fix 1 x hxK
        have hk_img : ∀ i : Fin g, k_rev '' geodesicSet hg (a₀ i) = geodesicSet hg (a₀ i) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; exact hk_img_i₀
          · ext x; simp only [Set.mem_image]
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hk_fix_other i hi y hy).symm ▸ hy,
              fun hx ↦ ⟨x, hx, hk_fix_other i hi x hx⟩⟩
        let g_next : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg := g_m.trans k_rev
        have himg_next : ∀ i : Fin g, g_next '' geodesicSet hg (a₀ i) =
            geodesicSet hg (a₀ i) := fun i ↦ by
          change (k_rev ∘ g_m) '' geodesicSet hg (a₀ i) = _
          rw [Set.image_comp, himg_m i, hk_img i]
        refine ⟨g_next, himg_next, ?_, fun i hi ↦ ?_⟩
        · have hk_mem : Homeomorph.MappingClassGroup.mk k_rev ∈ H := by
            have hΦ_one : Homeomorph.MappingClassGroup.mk Φ_str.finalHomeomorph = 1 :=
              Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ_str, rfl⟩
            have hm1 : Homeomorph.MappingClassGroup.mk k_rev =
                Homeomorph.MappingClassGroup.mk Φ_str.finalHomeomorph *
                  Homeomorph.MappingClassGroup.mk h_rev := by
              change Homeomorph.MappingClassGroup.mk (Φ_str.finalHomeomorph * h_rev) = _
              rw [map_mul]
            rw [hm1, hΦ_one, one_mul]
            exact hnonSep_le hh_nonSep
          have hg_next_eq : Homeomorph.MappingClassGroup.mk g_next *
              (Homeomorph.MappingClassGroup.mk g₂)⁻¹ =
              Homeomorph.MappingClassGroup.mk k_rev *
                (Homeomorph.MappingClassGroup.mk g_m *
                  (Homeomorph.MappingClassGroup.mk g₂)⁻¹) := by
            change Homeomorph.MappingClassGroup.mk (k_rev * g_m) * _ = _
            rw [map_mul, mul_assoc]
          rw [hg_next_eq]
          exact H.mul_mem hk_mem hgm_mem
        · rw [induced_circleOrientationHom_comp (himg_m i) (hk_img i) (e_i i)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hlt
            rw [induced_circleOrientationHom_eq_one_of_fix (hk_img i) (hk_fix_other i hne),
              one_mul, hori_m i hlt]
          · have hi₀ : i = i₀ := Fin.ext heq
            subst hi₀
            change Homeomorph.circleOrientationHom
                (((e_i i₀).trans ((k_rev.image (geodesicSet hg (a₀ i₀))).trans
                  (Homeomorph.setCongr (hk_img i₀)))).trans (e_i i₀).symm) * sgn₀ = 1
            rw [horient_rev Φ_str hk_img_i₀ (e_i i₀), hsgn_neg]
            decide
  obtain ⟨g_final, himg_final, hg_final_mem, hori_final⟩ := hstep g le_rfl
  have hori_all : ∀ (i : Fin g) (e : Circle ≃ₜ geodesicSet hg (a₀ i)),
      Homeomorph.circleOrientationHom
        ((e.trans ((g_final.image (geodesicSet hg (a₀ i))).trans
          (Homeomorph.setCongr (himg_final i)))).trans e.symm) = 1 := fun i e ↦
    forall_circleOrientationHom_eq_one_of_exists (himg_final i) (e_i i)
      (hori_final i i.isLt) e
  obtain ⟨Φ_pt, hΦ_pt⟩ :=
    exists_ambientIsotopy_fix_geodesic_pointwise_of_setwise_and_orient hg g a₀ ha₀_disj
      g_final himg_final hori_all
  let g_pt : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
    g_final.trans Φ_pt.finalHomeomorph
  have hg_pt_mk : Homeomorph.MappingClassGroup.mk g_pt =
      Homeomorph.MappingClassGroup.mk g_final := by
    change Homeomorph.MappingClassGroup.mk (Φ_pt.finalHomeomorph * g_final) = _
    have hΦ_one : Homeomorph.MappingClassGroup.mk Φ_pt.finalHomeomorph = 1 :=
      Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Φ_pt, rfl⟩
    rw [map_mul, hΦ_one, one_mul]
  have hg_pt_oriented : Homeomorph.MappingClassGroup.mk g_pt ∈
      o.orientedMappingClassSubgroup hE := by
    have hg₂_oriented : Homeomorph.MappingClassGroup.mk g₂ ∈
        o.orientedMappingClassSubgroup hE := by
      rw [hg₂_mk]
      exact (o.orientedMappingClassSubgroup hE).mul_mem
        ((o.orientedMappingClassSubgroup hE).inv_mem (hH_le hd₁_mem)) hx
    have hdiff_oriented : Homeomorph.MappingClassGroup.mk g_final *
        (Homeomorph.MappingClassGroup.mk g₂)⁻¹ ∈ o.orientedMappingClassSubgroup hE :=
      hH_le hg_final_mem
    have heq_mul : Homeomorph.MappingClassGroup.mk g_pt =
        (Homeomorph.MappingClassGroup.mk g_final * (Homeomorph.MappingClassGroup.mk g₂)⁻¹) *
          Homeomorph.MappingClassGroup.mk g₂ := by
      rw [hg_pt_mk, inv_mul_cancel_right]
    rw [heq_mul]
    exact (o.orientedMappingClassSubgroup hE).mul_mem hdiff_oriented hg₂_oriented
  have hg_pt_deg : o.degree o hE (g_pt : C(HyperbolicSurface g hg, HyperbolicSurface g hg)) = 1 :=
    (o.mk_mem_orientedMappingClassSubgroup_iff hE).mp hg_pt_oriented
  let f_handle : HandleSurface g ≃ₜ HandleSurface g := Homeomorph.homeoCongr e'.symm g_pt
  have hf_handle_deg : (handleSurfaceOrientation g).degree (handleSurfaceOrientation g)
      finrank_real_complex (f_handle : C(HandleSurface g, HandleSurface g)) = 1 := by
    rw [o.degree_homeoCongr (handleSurfaceOrientation g) hE finrank_real_complex e'.symm g_pt]
    exact hg_pt_deg
  have hf_handle_fix : ∀ i : Fin g, ∀ q ∈ handleSeamCurve g i, f_handle q = q := by
    intro i q hq
    have hmem : e' q ∈ geodesicSet hg (a₀ i) := he' i ▸ ⟨q, hq, rfl⟩
    have hfix_pt : g_pt (e' q) = e' q := hΦ_pt i (e' q) hmem
    change Homeomorph.homeoCongr e'.symm g_pt q = q
    rw [Homeomorph.homeoCongr_apply_apply, Homeomorph.symm_symm, hfix_pt, e'.symm_apply_apply]
  have hf_handle_cut := mappingClassGroup_mem_closure_seams_and_braids_of_fixes_seams
    (by omega : 1 ≤ g) f_handle hf_handle_deg hf_handle_fix
  have hf_handle_mem : Homeomorph.MappingClassGroup.mk f_handle ∈
      Subgroup.closure
        (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) := by
    refine Subgroup.closure_mono ?_ hf_handle_cut
    rintro y (⟨k, rfl⟩ | ⟨j, n', hjn, rfl⟩)
    · exact handleSeamAndBraidTwists_subset_handleLickorishTwists g
        (mk_seamTwist_mem_handleSeamAndBraidTwists g k)
    · exact handleSeamAndBraidTwists_subset_handleLickorishTwists g
        (mk_descend_braidTwist_mem_handleSeamAndBraidTwists g j n' hjn)
  have hg_pt_mem_H : Homeomorph.MappingClassGroup.mk g_pt ∈ H := by
    have heq : Homeomorph.MappingClassGroup.mk g_pt =
        Homeomorph.MappingClassGroup.congr e' (Homeomorph.MappingClassGroup.mk f_handle) := by
      rw [Homeomorph.MappingClassGroup.congr_mk]
      apply congrArg Homeomorph.MappingClassGroup.mk
      ext y
      simp [f_handle, Homeomorph.homeoCongr_apply_apply]
    rw [heq]
    have hcongr_mem : ∀ z ∈ Subgroup.closure
          (handleLickorishTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))),
        Homeomorph.MappingClassGroup.congr e' z ∈ H := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem y hy =>
        exact Subgroup.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | one => rw [map_one]; exact H.one_mem
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact H.mul_mem ih1 ih2
      | inv _ _ ih => rw [map_inv]; exact H.inv_mem ih
    exact hcongr_mem _ hf_handle_mem
  have hg₂_mem_H : Homeomorph.MappingClassGroup.mk g₂ ∈ H := by
    have heq : Homeomorph.MappingClassGroup.mk g₂ =
        (Homeomorph.MappingClassGroup.mk g_final *
          (Homeomorph.MappingClassGroup.mk g₂)⁻¹)⁻¹ *
          Homeomorph.MappingClassGroup.mk g_pt := by
      rw [hg_pt_mk, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [heq]
    exact H.mul_mem (H.inv_mem hg_final_mem) hg_pt_mem_H
  have hf₀_eq : Homeomorph.MappingClassGroup.mk f₀ =
      Homeomorph.MappingClassGroup.mk d₁ * Homeomorph.MappingClassGroup.mk g₂ := by
    rw [hg₂_mk, mul_inv_cancel_left]
  rw [hf₀_eq]
  exact H.mul_mem hd₁_mem hg₂_mem_H

end HyperbolicSurfaceProof

section MainTheorem

/-- **standard Lean axioms Dehn–Lickorish Finite Dehn Twist Generation Theorem**: on every
compact,
path-connected, Hausdorff oriented $2$-manifold $S$ without boundary (modeled on a $2$-dimensional
real normed space $E$ with homological orientation $o$), there exists a finite set $F$ of
implanted Dehn twists in `dehnTwistGeneratorSet S` whose subgroup closure equals the oriented
mapping class group `o.orientedMappingClassSubgroup hE`. -/
theorem lickorish_dehnTwist_generation_proved
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2) :
    ∃ F : Finset (Homeomorph.MappingClassGroup S),
      (F : Set (Homeomorph.MappingClassGroup S)) ⊆
        Homeomorph.MappingClassGroup.dehnTwistGeneratorSet S ∧
      Subgroup.closure (F : Set (Homeomorph.MappingClassGroup S)) =
        o.orientedMappingClassSubgroup hE := by
  by_cases h0 : TauCeti.surfaceGenus S = 0
  · exact o.lickorish_dehnTwist_generation_genus_zero hE h0
  · have hpos : 1 ≤ TauCeti.surfaceGenus S := Nat.one_le_iff_ne_zero.mpr h0
    rcases Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph
        hE ⟨o⟩ hpos with ⟨⟨eT⟩⟩ | ⟨g, hg2, ⟨eH⟩⟩
    · let _ : ChartedSpace E (Circle × Circle) := eT.chartedSpace
      let o' : HomologicalOrientation (Circle × Circle) E 2 := o.comap eT.symm.isOpenEmbedding
      exact o.lickorish_dehnTwist_generation_of_homeomorph o' hE hE eT
        (o'.lickorish_dehnTwist_generation_torus hE)
    · let eSH : S ≃ₜ TopologicalSpace.HyperbolicSurface g hg2 :=
        eH.trans (TopologicalSpace.hyperbolicSurfaceEquivRealization g hg2).symm
      let _ : ChartedSpace E (TopologicalSpace.HyperbolicSurface g hg2) := eSH.chartedSpace
      let o' : HomologicalOrientation (TopologicalSpace.HyperbolicSurface g hg2) E 2 :=
        o.comap eSH.symm.isOpenEmbedding
      exact o.lickorish_dehnTwist_generation_of_homeomorph o' hE hE eSH
        (lickorish_dehnTwist_generation_hyperbolicSurface hg2 o' hE)

end MainTheorem

end TauCeti.HomologicalOrientation
