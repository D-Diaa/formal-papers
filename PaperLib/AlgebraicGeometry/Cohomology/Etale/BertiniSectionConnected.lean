/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.QuadricBertini
public import PaperLib.AlgebraicGeometry.Geometrically.Connected
public import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.Hypersurface
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreDuality
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Enriques–Zariski–Severi Connectedness and Iterated Bertini Curves Through Two Points

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves
Hartshorne III.7.9 connectedness (`d ≥ 2`), iterated Bertini smooth connected curves through two
closed points, ground realizations (`ℙ^d`, `ℙ¹ × ℙ¹`, quadric in `ℙ³`), and `d = 1` sharpness.
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry MvPolynomial HomogeneousLocalization
open TauCeti.AlgebraicGeometry.AbelianVariety
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
universe u
/-! ### Section 1: Enriques–Zariski–Severi and Hartshorne III.7.9 Connectedness -/
/-- If every idempotent global section on a scheme `Z` is `0` or `1`, then `Z` is preconnected. -/
theorem preconnectedSpace_of_forall_isIdempotentElem_globalSections (Z : Scheme.{u})
    (hidem : ∀ e : Γ(Z, ⊤), IsIdempotentElem e → e = 0 ∨ e = 1) : PreconnectedSpace Z := by
  refine ⟨fun U V hU hV hUV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩; by_contra hdisj
  have hdisj' : U ∩ V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z h ↦ hdisj ⟨z, trivial, h⟩
  let U' : Z.Opens := ⟨U, hU⟩; let V' : Z.Opens := ⟨V, hV⟩
  obtain ⟨e, he, -⟩ := Z.sheaf.existsUnique_gluing' (fun b : Bool ↦ if b then U' else V') ⊤
    (fun _ ↦ homOfLE le_top) (fun z _ ↦ (hUV (Set.mem_univ z)).elim
      (fun h ↦ Opens.mem_iSup.mpr ⟨true, h⟩) (fun h ↦ Opens.mem_iSup.mpr ⟨false, h⟩))
    (fun b ↦ if b then 1 else 0) (fun b₁ b₂ ↦ by
      cases b₁ <;> cases b₂ <;> first | rfl | exact Z.IsSheaf.section_ext fun z hz ↦
        (Set.notMem_empty z (hdisj' ▸ by first | exact ⟨hz.1, hz.2⟩ | exact ⟨hz.2, hz.1⟩)).elim)
  have heU : Z.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op e = 1 := he true
  have heV : Z.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op e = 0 := he false
  have hbot (W : Z.Opens) (z : Z) (hz : z ∈ W) (h : (0 : Γ(Z, W)) = 1) : False := by
    have h' := congrArg (Z.presheaf.germ W z hz) h
    rw [map_zero, map_one] at h'; exact zero_ne_one h'
  rcases hidem e (Z.IsSheaf.section_ext fun z _ ↦ (hUV (Set.mem_univ z)).elim
    (fun h ↦ ⟨U', le_top, h, by simp only [map_mul, heU, mul_one]⟩)
    (fun h ↦ ⟨V', le_top, h, by simp only [map_mul, heV, mul_zero]⟩)) with h0 | h1
  · exact hbot U' x hxU (by rw [← heU, h0, map_zero])
  · exact hbot V' y hyV (by rw [← heV, h1, map_one])

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) : Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((Scheme.Modules.cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
    |>.subsingleton_congr

private lemma not_subsingleton_of_smooth_pos {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {d : ℕ} (hd : 1 ≤ d) [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))]
    [Nonempty Y] [Subsingleton Y] : False := by
  have hle : topologicalKrullDim Y ≤ 0 := iSup_le fun p ↦ by
    suffices p.length = 0 by rw [this]; exact le_rfl
    by_contra hne; obtain ⟨a, ha⟩ := (p ⟨0, by omega⟩).isIrreducible.nonempty
    obtain ⟨b, hb⟩ := (p ⟨1, by omega⟩).isIrreducible.nonempty
    exact (p.strictMono (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩)).ne
      (SetLike.ext fun z ↦ ⟨fun _ ↦ Subsingleton.elim z b ▸ hb, fun _ ↦ Subsingleton.elim z a ▸ ha⟩)
  have h : (d : WithBot ℕ∞) ≤ 0 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := d) (Y ↘ Spec (.of k)) ▸ hle
  exact absurd (by exact_mod_cast h : d ≤ 0) (by omega)

/-- **Enriques–Severi–Zariski Vanishing (Hartshorne III.7.8)**: `H¹(Y, L^{⊗(-m)}) = 0` (`m ≫ 0`). -/
theorem enriques_severi_zariski_vanishing {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
    (d : ℕ) (hd : 2 ≤ d) [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))]
    (L : InvertibleSheaf Y) (hL : L.IsAmple) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (Cohomology (L.zpow (-m)).obj 1) := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  have _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  let ω := canonicalSheaf k Y; let M : _root_.SheafOfModules Y.ringCatSheaf := ω.obj
  have _ : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) ω.obj := ω.property
  have _ : ω.obj.IsCoherent := (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType
    _).mpr ⟨inferInstance, inferInstanceAs M.IsFiniteType⟩
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_of_isAmple (R := k) L hL ω.obj; refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨eSD⟩ := nonempty_serre_duality_invertible k d (L.zpow (-m)) 1 (by omega)
  obtain ⟨eLm⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk (L.zpow (-m)).dual =
    LineBundleClass.mk (L.zpow m) by rw [← LineBundleClass.inv_mk, InvertibleSheaf.mk_zpow,
      InvertibleSheaf.mk_zpow, ← zpow_neg, neg_neg])
  have _ := (subsingleton_cohomology_congr (whiskerRightIso eLm ω.obj ≪≫ β_ (L.zpow m).obj ω.obj)
    (d - 1)).mpr (hm₀ m hm (d - 1) (by omega))
  exact eSD.toEquiv.subsingleton_congr.mpr ⟨fun _ _ ↦ LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- **Hartshorne III.7.9 (Preconnectedness)**: ample effective Cartier divisors are preconnected. -/
theorem preconnectedSpace_subscheme_of_isEffectiveCartier_isAmple {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [ConnectedSpace Y]
    (d : ℕ) (hd : 2 ≤ d) [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))]
    (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier) (hL : hI.toInvertibleSheaf.dual.IsAmple) :
    PreconnectedSpace I.subscheme := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  obtain ⟨m₀, hm₀⟩ := enriques_severi_zariski_vanishing (k := k) d hd hI.toInvertibleSheaf.dual hL
  let m : ℕ := max 1 m₀.toNat; have hIm := TauCeti.isEffectiveCartier_pow hI m
  obtain ⟨eIm⟩ := LineBundleClass.mk_eq_mk_iff.mp (show LineBundleClass.mk hIm.toInvertibleSheaf =
    LineBundleClass.mk (hI.toInvertibleSheaf.dual.zpow (-(m : ℤ))) by
    rw [LineBundleClass.mk_toInvertibleSheaf_pow hI m, InvertibleSheaf.mk_zpow,
      ← LineBundleClass.inv_mk, inv_zpow', neg_neg, zpow_natCast])
  have hH1 : Subsingleton (Cohomology (I ^ m).sheaf 1) := hIm.toInvertibleSheaf_obj ▸
    (subsingleton_cohomology_congr eIm 1).mpr
      (hm₀ m (le_trans (Int.self_le_toNat m₀) (by exact_mod_cast le_max_right 1 _)))
  have hsurj : Function.Surjective (I ^ m).subschemeι.appTop.hom :=
    Scheme.Modules.sections_surjective (I ^ m).shortExact_toPushforwardSubscheme hH1
  have _ : IsReduced Y := (Y ↘ Spec (.of k)).isReduced_of_smooth
  have hpre_m : PreconnectedSpace (I ^ m).subscheme :=
    preconnectedSpace_of_forall_isIdempotentElem_globalSections _ fun e he ↦ by
      obtain ⟨a, rfl⟩ := hsurj e; by_cases ha : a = 0
      · exact Or.inl (by rw [ha, map_zero])
      · obtain ⟨b, hb⟩ :=
          (Y.isField_globalSections_of_isReduced_of_connectedSpace k).mul_inv_cancel ha
        exact Or.inr ((isUnit_iff_exists_inv.mpr ⟨_, by rw [← map_mul, hb, map_one]⟩
          ).mul_left_cancel (he.eq.trans (mul_one _).symm))
  have hsupp : ∀ n, 1 ≤ n → (I ^ n).support = I.support := fun n hn ↦ by
    induction n with | zero => omega | succ r ih =>
      cases r with | zero => simp | succ r =>
        rw [pow_succ, Scheme.IdealSheafData.support_mul, ih (by omega), sup_idem]
  have hiff (K : Y.IdealSheafData) : PreconnectedSpace K.subscheme ↔
      _root_.IsPreconnected (Set.range K.subschemeι) := by
    rw [preconnectedSpace_iff_univ, ← Set.image_univ,
      ← K.subschemeι.isClosedEmbedding.isInducing.isPreconnected_image]
  rwa [hiff I, Scheme.IdealSheafData.range_subschemeι, ← hsupp m (le_max_left 1 _),
    ← Scheme.IdealSheafData.range_subschemeι, ← hiff (I ^ m)]

/-- **Hartshorne III.7.9 (Connectedness)**: ample effective Cartier divisors are connected. -/
theorem connectedSpace_subscheme_of_isEffectiveCartier_isAmple {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [ConnectedSpace Y]
    (d : ℕ) (hd : 2 ≤ d) [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))]
    (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier) (hL : hI.toInvertibleSheaf.dual.IsAmple) :
    ConnectedSpace I.subscheme := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  have _ := preconnectedSpace_subscheme_of_isEffectiveCartier_isAmple (k := k) d hd I hI hL
  refine ⟨?_⟩; by_contra hemp; rw [not_nonempty_iff] at hemp
  have hmk1 : LineBundleClass.mk hI.toInvertibleSheaf.dual = 1 := by
    rw [← LineBundleClass.inv_mk, inv_eq_one, LineBundleClass.mk_toInvertibleSheaf_congr hI
      (Scheme.IdealSheafData.isEffectiveCartier_top Y)
      (by rw [← I.ker_subschemeι, I.subschemeι.ker_eq_top_iff_isEmpty.mpr hemp]),
      LineBundleClass.mk_toInvertibleSheaf_top]
  have _ := LineBundleClass.isAmple_one_iff.mp (hmk1 ▸ InvertibleSheaf.isAmple_iff.mp hL)
  have _ : IsReduced Y := (Y ↘ Spec (.of k)).isReduced_of_smooth
  let _ : Field Γ(Y, ⊤) := (Y.isField_globalSections_of_isReduced_of_connectedSpace k).toField
  have _ : Subsingleton (Spec Γ(Y, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(Y, ⊤)))
  have _ : Subsingleton Y := Function.Injective.subsingleton Y.toSpecΓ.isOpenEmbedding.injective
  exact not_subsingleton_of_smooth_pos (k := k) (Y := Y) (d := d) (by omega)

/-- Projective hypersurface section `Y ×_{ℙ^N} V₊(H)` of `f : Y ⟶ ℙ^N_K`. -/
abbrev hypersurfaceSection {K : Type u} [CommRing K] {N e : ℕ} {Y : Scheme.{u}}
    (f : Y ⟶ projSpace K N) (H : MvPolynomial (Fin (N + 1)) K) (hH : H.IsHomogeneous e) :
    Scheme.{u} := pullback f (projectiveHypersurface.ι hH)

/-- Closed immersion `Y ×_{ℙ^N} V₊(H) ⟶ Y` of a projective hypersurface section. -/
abbrev hypersurfaceSectionProj {K : Type u} [CommRing K] {N e : ℕ} {Y : Scheme.{u}}
    (f : Y ⟶ projSpace K N) (H : MvPolynomial (Fin (N + 1)) K) (hH : H.IsHomogeneous e) :
    hypersurfaceSection f H hH ⟶ Y := pullback.fst f (projectiveHypersurface.ι hH)

private lemma mem_support_ker_iota_iff {k : Type u} [Field k] {N e : ℕ}
    {H : MvPolynomial (Fin (N + 1)) k} (hH : H.IsHomogeneous e) (z : projSpace k N) :
    z ∈ ((projectiveHypersurface.ι hH).ker.support : Set (projSpace k N)) ↔
      H ∈ z.asHomogeneousIdeal := by
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_X_eq_top k N).symm ▸ Opens.mem_top z)
  change z ∈ (projectiveHypersurface.ι hH).ker.supportSet ↔ _
  rw [(projectiveHypersurface.ι hH).ker.mem_supportSet_iff_of_mem
      (U := projectiveHypersurface.chartAffineOpen k l) hl,
    projectiveHypersurface.ker_ideal_basicOpen, Scheme.zeroLocus_span,
    show Set.singleton _ = {_} from rfl, Scheme.zeroLocus_singleton, Set.mem_compl_iff,
    SetLike.mem_coe, projectiveHypersurface.chartEquationAway_def,
    Proj.basicOpen_awayToSection_mk (X_mem_projSpaceGraded k N l) e H (by simpa using hH),
    Proj.basicOpen_mul, Opens.mem_inf, not_and, Proj.mem_basicOpen, Proj.mem_basicOpen, not_not]
  exact ⟨fun h ↦ h hl, fun h _ ↦ h⟩

/-- **Finite-Morphism Hypersurface Connectedness**: `Y ×_{ℙ^N} V₊(H)` is connected (`d ≥ 2`). -/
theorem connectedSpace_hypersurfaceSection_of_isFinite {k : Type u} [Field k] {N e : ℕ}
    (he : 1 ≤ e) {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
    [ConnectedSpace Y] (d : ℕ) (hd : 2 ≤ d) [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))]
    (f : Y ⟶ projSpace k N) [IsFinite f] (H : MvPolynomial (Fin (N + 1)) k)
    (hH : H.IsHomogeneous e) : ConnectedSpace (hypersurfaceSection f H hH) := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  have _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have _ := isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of k))
  have _ := isIntegral_of_connected_of_isRegularLocalRing_stalk Y
  let A := projSpaceGraded k N; let ιH := projectiveHypersurface.ι hH
  by_cases hgen : f (genericPoint Y) ∈ ιH.ker.support
  · exact ((hypersurfaceSectionProj f H hH).isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective
      fun y ↦ by
        have hfy : f y ∈ (ιH.ker.support : Set (projSpace k N)) :=
          (genericPoint_specializes y).map f.continuous |>.mem_closed ιH.ker.support.isClosed hgen
        rw [Scheme.Hom.support_ker, ιH.isClosedEmbedding.isClosed_range.closure_eq] at hfy
        obtain ⟨z, hz⟩ := hfy; exact let ⟨w, hw, _⟩ :=
          Scheme.Pullback.exists_preimage_pullback y z hz.symm; ⟨w, hw⟩).connectedSpace_iff.mpr
            inferInstance
  · have hH0 : H ≠ 0 := fun h ↦ hgen ((mem_support_ker_iota_iff hH _).mpr
      (h ▸ (f (genericPoint Y)).asHomogeneousIdeal.zero_mem))
    have hreg := projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hH hH0
    have hEC := projectiveHypersurface.isEffectiveCartier_ker hH hreg
    have hEC_Y := hEC.comap_of_isIntegral f hgen
    let O1 : InvertibleSheaf (projSpace k N) := ⟨Proj.twistingSheaf A 1, inferInstance⟩
    have _ : CompactSpace Y := compactSpace_of_universallyClosed (Y ↘ Spec (.of k))
    have hL_ample : hEC_Y.toInvertibleSheaf.dual.IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.inv_mk,
        ← hEC.pullback_mk_toInvertibleSheaf hEC_Y,
        projectiveHypersurface.lineBundleClass_ker_eq_zpow hH hreg,
        ← LineBundleClass.pullbackHom_apply, map_zpow, LineBundleClass.pullbackHom_apply,
        ← zpow_neg, neg_neg, zpow_natCast]
      have hcov : ⨆ l : ULift.{u} (Fin (N + 1)), Proj.basicOpen A (X l.down) = ⊤ :=
        (Equiv.ulift.iSup_comp (g := fun j : Fin (N + 1) ↦ Proj.basicOpen A (X j))).trans
          (iSup_basicOpen_projSpace_eq_top k N)
      refine ⟨inferInstance, fun y ↦ ?_⟩
      obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top (f y))
      let hX := X_mem_projSpaceGraded k N; let L := (InvertibleSheaf.pullback f).obj O1
      let sY : Γ(L.obj, ⊤) := f.pullbackSectionsLE O1.obj ⊤ ⊤ f.preimage_top.ge
        (Proj.toTwistingSheaf A rfl ⊤ ⟨X l.down, hX _⟩)
      have hlocY : L.obj.nonvanishingLocus sY = f ⁻¹ᵁ Proj.basicOpen A (X l.down) := by
        change ((Scheme.Modules.pullback f).obj O1.obj).nonvanishingLocus sY = _
        rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
        exact congrArg (f ⁻¹ᵁ ·) (Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
          (fun i : ULift.{u} _ ↦ X i.down) (fun i ↦ hX i.down) hcov 1 ⟨X l.down, hX _⟩)
      refine ⟨1, Nat.one_pos, L.npow e, by rw [pow_one, InvertibleSheaf.mk_npow,
          LineBundleClass.pullback_mk], L.npowSection e ⊤ sY,
        by rwa [L.nonvanishingLocus_npowSection_of_pos (by omega) ⊤ sY, hlocY], ?_⟩
      rw [L.nonvanishingLocus_npowSection_of_pos (by omega) ⊤ sY, hlocY]
      exact (Proj.isAffineOpen_basicOpen A (X l.down) (hX _) one_pos).preimage f
    let eIso : (ιH.ker.comap f).subscheme ≅ hypersurfaceSection f H hH := ιH.ker.comapIso f ≪≫
      asIso (pullback.map f ιH.ker.subschemeι f ιH (𝟙 Y) (asIso ιH.toImage).inv (𝟙 _) (by simp)
        (by rw [Category.comp_id, Iso.eq_inv_comp]; exact ιH.toImage_imageι))
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso eIso)).connectedSpace_iff.mp
      (connectedSpace_subscheme_of_isEffectiveCartier_isAmple (k := k) d hd _ hEC_Y hL_ample)
section HypersurfaceCorollaries
variable {k : Type u} [Field k] {N e : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [Y.IsProjectiveOver k] [ConnectedSpace Y]
/-- Connectedness of a projective hypersurface section `Y ∩ V₊(H)` (`d ≥ 2`, `e ≥ 1`). -/
theorem connectedSpace_hypersurfaceSection (he : 1 ≤ e) (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] (i_Y : Y ⟶ projSpace k N)
    [IsClosedImmersion i_Y] (H : MvPolynomial (Fin (N + 1)) k) (hH : H.IsHomogeneous e) :
    ConnectedSpace (hypersurfaceSection i_Y H hH) :=
  connectedSpace_hypersurfaceSection_of_isFinite he d hd i_Y H hH

/-- Preconnectedness of a projective hypersurface section `Y ∩ V₊(H)` (`d ≥ 2`, `e ≥ 1`). -/
theorem preconnectedSpace_hypersurfaceSection (he : 1 ≤ e) (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] (i_Y : Y ⟶ projSpace k N)
    [IsClosedImmersion i_Y] (H : MvPolynomial (Fin (N + 1)) k) (hH : H.IsHomogeneous e) :
    PreconnectedSpace (hypersurfaceSection i_Y H hH) :=
  (connectedSpace_hypersurfaceSection he d hd i_Y H hH).toPreconnectedSpace

/-- **Hyperplane Section Connectedness (`e = 1`)**: `Y ∩ V₊(L)` is connected for `d ≥ 2`. -/
theorem connectedSpace_hyperplaneSection (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] (i_Y : Y ⟶ projSpace k N)
    [IsClosedImmersion i_Y] (L : MvPolynomial (Fin (N + 1)) k) (hL : L.IsHomogeneous 1) :
    ConnectedSpace (hypersurfaceSection i_Y L hL) :=
  connectedSpace_hypersurfaceSection le_rfl d hd i_Y L hL

/-- Connectedness of `QuadricBertini.hypersurfaceSlice i_Y Q hQ` (`d ≥ 2`). -/
theorem connectedSpace_quadricHypersurfaceSlice (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] (i_Y : Y ⟶ projSpace k N)
    [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of k))] (Q : MvPolynomial (Fin (N + 1)) k)
    (hQ : Q ∈ projSpaceGraded k N 2) : ConnectedSpace (hypersurfaceSlice i_Y Q hQ) := by
  have hQ' : Q.IsHomogeneous 2 := (mem_homogeneousSubmodule 2 Q).mp hQ
  have hconn := connectedSpace_hypersurfaceSection (by omega : 1 ≤ 2) d hd i_Y Q hQ'
  let ιQ := projectiveHypersurface.ι hQ'
  have hrng : Set.range (sliceProj i_Y Q hQ) = Set.range (hypersurfaceSectionProj i_Y Q hQ') := by
    ext y; rw [mem_range_sliceProj_iff, ← mem_support_ker_iota_iff hQ' (i_Y y),
      Scheme.Hom.support_ker, ιQ.isClosedEmbedding.isClosed_range.closure_eq]
    exact ⟨fun ⟨z, hz⟩ ↦ let ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
      ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨pullback.snd i_Y ιQ w, by
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hw]⟩⟩
  have _ : PreconnectedSpace (hypersurfaceSlice i_Y Q hQ) := preconnectedSpace_iff_univ.mpr (by
    rw [← (sliceProj i_Y Q hQ).isClosedEmbedding.isInducing.isPreconnected_image, Set.image_univ,
      hrng, ← Set.image_univ, (hypersurfaceSectionProj i_Y Q hQ').isClosedEmbedding.isInducing
        |>.isPreconnected_image]
    exact hconn.isPreconnected_univ)
  exact ⟨(Set.range_nonempty_iff_nonempty (f := sliceProj _ _ _)).mp (hrng ▸ Set.range_nonempty _)⟩
end HypersurfaceCorollaries
/-- Over algebraically closed `Ω`, hypersurface sections (`d ≥ 2`, `e ≥ 1`) are geom. connected. -/
theorem geometricallyConnected_hypersurfaceSection {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {N e : ℕ} (he : 1 ≤ e) {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))] [Y.IsProjectiveOver Ω]
    [GeometricallyConnected (Y ↘ Spec (.of Ω))] (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of Ω))] (i_Y : Y ⟶ projSpace Ω N)
    [IsClosedImmersion i_Y] (H : MvPolynomial (Fin (N + 1)) Ω) (hH : H.IsHomogeneous e) :
    GeometricallyConnected (hypersurfaceSectionProj i_Y H hH ≫ (Y ↘ Spec (.of Ω))) := by
  have _ := (geometricallyConnected_iff_connectedSpace_of_isAlgClosed (Y ↘ Spec (.of Ω))).mp ‹_›
  have _ := connectedSpace_hypersurfaceSection he d hd i_Y H hH
  exact (geometricallyConnected_iff_connectedSpace_of_isAlgClosed _).mpr inferInstance

/-! ### Section 2: Iterated Bertini Smooth Connected Curve Through Two Closed Points -/

private def botGradedFwd (K : Type u) [CommRing K] (d : ℕ) :
    (⊥ : HomogeneousIdeal (projSpaceGraded K d)).quotientGrading →+*ᵍ projSpaceGraded K d :=
  ⟨(RingEquiv.quotientBot _).toRingHom, fun {_ _} hq ↦ by
    obtain ⟨p, hp, hqp⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hq
    rw [← hqp]; simpa using hp⟩

private def projSpaceIsoProjectiveSpace (K : Type u) [CommRing K] (d : ℕ) :
    projSpace K d ≅ projectiveSpace K d :=
  Proj.mapIso (botGradedFwd K d) (projectiveHypersurface.quotientGradedHom ⊥)
    (fun x ↦ show botGradedFwd K d (projectiveHypersurface.quotientGradedHom ⊥ x) = x from
      (RingEquiv.quotientBot _).apply_symm_apply x)
    (fun x ↦ show projectiveHypersurface.quotientGradedHom ⊥ (botGradedFwd K d x) = x from
      (RingEquiv.quotientBot _).symm_apply_apply x)

private lemma projSpaceIsoProjectiveSpace_over (K : Type u) [CommRing K] (d : ℕ) :
    (projSpaceIsoProjectiveSpace K d).hom.IsOver (Spec (.of K)) := ⟨by
  change (Proj.mapIso (botGradedFwd K d) _ _ _).hom ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff _
  rw [Proj.mapIso_hom]; exact Proj.map_toSpecCoeff _ _ _ fun _ ↦ Subtype.ext rfl⟩

/-- The `a`-th coordinate point `[0 : … : 1 : … : 0] : Spec K ⟶ ℙ^N_K`. -/
@[expose] def coordPoint (K : Type u) [Field K] (N : ℕ) (a : Fin (N + 1)) :
    Spec (.of K) ⟶ projSpace K N :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin N → K))) ≫
    (projSpaceChartIso K N a).inv ≫ (Proj.basicOpen (projSpaceGraded K N) (X a)).ι

/-- Each coordinate point `coordPoint K N a` is a section of `ℙ^N_K ⟶ Spec K`. -/
@[simp] theorem coordPoint_over (K : Type u) [Field K] (N : ℕ) (a : Fin (N + 1)) :
    coordPoint K N a ≫ (projSpace K N ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  simp only [coordPoint, projSpaceChartIso_inv_eq, Category.assoc]
  rw [Proj.basicOpenIsoSpec_inv_ι_assoc,
    show (projSpace K N ↘ Spec (.of K)) = Proj.toSpecCoeff (projSpaceGraded K N) from rfl,
    Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, show (MvPolynomial.eval (0 : Fin N → K)).comp
      ((projSpaceAwayEquiv K N a).toRingHom.comp (algebraMap K _)) = RingHom.id K from
      RingHom.ext fun c ↦ by simp [(projSpaceAwayEquiv K N a).commutes, MvPolynomial.algebraMap_eq],
    CommRingCat.ofHom_id, Spec.map_id]

private lemma mem_chartPoint_iff_eval {K : Type u} [Field K] {N d : ℕ} (a : Fin (N + 1))
    (c : Fin N → K) (hd : 0 < d) {p : MvPolynomial (Fin (N + 1)) K}
    (hp : p ∈ projSpaceGraded K N d) :
    p ∈ ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)) ≫ (projSpaceChartIso K N a).inv ≫
        (Proj.basicOpen (projSpaceGraded K N) (X a)).ι)
        (IsLocalRing.closedPoint K)).asHomogeneousIdeal ↔
      MvPolynomial.eval (a.insertNth (1 : K) c) p = 0 := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K; let hX := X_mem_projSpaceGraded K N a
  change p ∈ ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)) ≫ (projSpaceChartIso K N a).inv ≫
    (Proj.basicOpen (projSpaceGraded K N) (X a)).ι) pt).asHomogeneousIdeal ↔ _
  rw [← not_iff_not, ← Proj.mem_basicOpen (𝒜 := projSpaceGraded K N), projSpaceChartIso_inv_eq,
    Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen _ hX one_pos hp hd]
  have hmk : Away.isLocalizationElem hX hp = Away.mk (projSpaceGraded K N) hX d p
      (by simpa using hp) := by
    apply HomogeneousLocalization.val_injective; simp [Away.isLocalizationElem, Away.val_mk]
  change (MvPolynomial.eval c) (projSpaceAwayEquiv K N a (Away.isLocalizationElem hX hp)) ∉
    IsLocalRing.maximalIdeal K ↔ _
  rw [hmk, projSpaceAwayEquiv_mk, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  change MvPolynomial.aeval c (TauCeti.dehomogenize a p) ≠ 0 ↔ _
  rw [TauCeti.aeval_dehomogenize]; rfl

private lemma coordPoint_apply_mem_iff {K : Type u} [Field K] {N d : ℕ} (a : Fin (N + 1))
    (hd : 0 < d) {p : MvPolynomial (Fin (N + 1)) K} (hp : p ∈ projSpaceGraded K N d) :
    p ∈ (coordPoint K N a (IsLocalRing.closedPoint K)).asHomogeneousIdeal ↔
      MvPolynomial.eval (Pi.single a (1 : K) : Fin (N + 1) → K) p = 0 := by
  have hins : a.insertNth (1 : K) (0 : Fin N → K) = (Pi.single a (1 : K) : Fin (N + 1) → K) := by
    ext j; by_cases hja : j = a
    · subst hja; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hja; simp [Fin.succAbove_ne]
  simpa [coordPoint, hins] using mem_chartPoint_iff_eval a (0 : Fin N → K) hd hp

private lemma eq_coordPoint_of_forall_X_mem {K : Type u} [Field K] {N : ℕ} (a : Fin (N + 1))
    {z : projSpace K N} (hall : ∀ j : Fin (N + 1), j ≠ a → X j ∈ z.asHomogeneousIdeal) :
    z = coordPoint K N a (IsLocalRing.closedPoint K) := by
  have hXa : X a ∉ z.asHomogeneousIdeal := fun ha ↦ by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp
      ((iSup_basicOpen_projSpace_eq_top K N).symm ▸ Opens.mem_top z)
    exact hl (if hla : l = a then hla ▸ ha else hall l hla)
  let mk := Ideal.Quotient.mk z.asHomogeneousIdeal.toIdeal; let φ := mk.comp C
  have _ : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime
  have hmk_eq (p : MvPolynomial (Fin (N + 1)) K) :
      mk p = MvPolynomial.eval (mk (X a) • (Pi.single a 1 : Fin (N + 1) → _)) (p.map φ) := by
    rw [eval_map]; change mk p = MvPolynomial.eval₂Hom φ (mk (X a) • Pi.single a 1) p
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp [φ]) fun j ↦ by
      simp only [eval₂Hom_X']; by_cases hj : j = a
      · subst hj; simp
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj, mul_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hall j hj)) p
  refine ProjectiveSpectrum.ext_of_mem_pos fun d hd p hp ↦ ?_; rw [coordPoint_apply_mem_iff a hd hp]
  have hev : mk p = mk (X a) ^ d * φ (MvPolynomial.eval (Pi.single a (1 : K)) p) := by
    rw [hmk_eq, (((mem_homogeneousSubmodule d p).mp hp).map φ).eval_smul, eval_map]
    congr 1; change MvPolynomial.eval₂Hom φ (Pi.single a 1) p =
      (φ.comp (MvPolynomial.eval (Pi.single a (1 : K)))) p
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun j ↦ by
      simp only [eval₂Hom_X', RingHom.comp_apply, eval_X]; by_cases hj : j = a <;> simp [hj]) p
  rw [show p ∈ z.asHomogeneousIdeal ↔ mk p = 0 from Ideal.Quotient.eq_zero_iff_mem.symm, hev,
    mul_eq_zero, pow_eq_zero_iff hd.ne', or_iff_right (mt Ideal.Quotient.eq_zero_iff_mem.mp hXa)]
  exact ⟨fun h ↦ by_contra fun hne ↦ z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    (Ideal.Quotient.eq_zero_iff_mem.mp h) ((isUnit_iff_ne_zero.mpr hne).map C)),
    fun h ↦ by rw [h, map_zero]⟩

/-- **Two-point coordinate projective embedding**: any projective `Y / Ω` over algebraically closed
`Ω` with distinct `x ≠ y : Spec Ω ⟶ Y` embeds via `j_Y : Y ↪ ℙ^N_Ω` sending `x ↦ e_{b₀}` and
`y ↦ e_{b₁}` with `b₀ ≠ b₁`. -/
theorem exists_two_point_coord_projSpace_embedding {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))] [Y.IsProjectiveOver Ω]
    {x y : Spec (.of Ω) ⟶ Y} (hx : x ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
    (hy : y ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))) (hxy : x ≠ y) :
    ∃ (N : ℕ) (b₀ b₁ : Fin (N + 1)) (j_Y : Y ⟶ projSpace Ω N),
      b₀ ≠ b₁ ∧ IsClosedImmersion j_Y ∧ j_Y.IsOver (Spec (.of Ω)) ∧
        x ≫ j_Y = coordPoint Ω N b₀ ∧ y ≫ j_Y = coordPoint Ω N b₁ := by
  let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  obtain ⟨N, i₀, _, hov₀, hx₀⟩ := exists_centered_projSpace_embedding x hx
  obtain ⟨k, hk⟩ := exists_X_succ_notMem_of_ne_coordPointZero (show i₀ (y pt) ≠
    coordPointZero Ω N pt from fun h ↦ hxy (section_eq_of_apply_eq hx hy
      (i₀.isClosedEmbedding.injective (by change (x ≫ i₀) pt = _; rw [hx₀]; exact h.symm))))
  let a : Fin (N + 1) := k.succ; have ha0 : a ≠ 0 := Fin.succ_ne_zero k
  let Wa := Proj.basicOpen (projSpaceGraded Ω N) (X a); let ch := projSpaceChartIso Ω N a
  let yW : Spec (.of Ω) ⟶ (Wa : Scheme.{u}) := IsOpenImmersion.lift Wa.ι (y ≫ i₀) (by
    rintro _ ⟨q, rfl⟩; rw [Subsingleton.elim q pt]
    exact Set.mem_range.mpr ⟨⟨_, (Proj.mem_basicOpen (projSpaceGraded Ω N) (X a) _).mpr hk⟩, rfl⟩)
  have hyW : yW ≫ Wa.ι = y ≫ i₀ := IsOpenImmersion.lift_fac _ _ _
  let φ := Spec.preimage (yW ≫ ch.hom); let c : Fin N → Ω := fun j ↦ φ.hom (X j)
  have hφ : φ = CommRingCat.ofHom (MvPolynomial.eval c) := CommRingCat.hom_ext
    (MvPolynomial.ringHom_ext (fun r ↦ by
      have hcomp : CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin N) Ω)) ≫ φ = 𝟙 _ :=
        Spec.map_injective (by rw [Spec.map_comp, Spec.map_id, Spec.map_preimage, Category.assoc,
          projSpaceChartIso_hom_over, ← Category.assoc, hyW, Category.assoc, hov₀.comp_over, hy])
      simpa [MvPolynomial.algebraMap_eq] using ConcreteCategory.congr_hom hcomp r)
      (fun j ↦ by simp [c]))
  have hy_fac : y ≫ i₀ = Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)) ≫ ch.inv ≫ Wa.ι := by
    rw [← hφ, Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, hyW]
  let v : Fin (N + 1) → Ω := a.insertNth (1 : Ω) c
  let fSh (s : Ω) (j : Fin (N + 1)) := if j = a then X a else X j + C (s * v j) * X a
  let gSh (s : Ω) : projSpaceGraded Ω N →+*ᵍ projSpaceGraded Ω N :=
    ⟨(MvPolynomial.aeval (fSh s)).toRingHom, fun {m _} hp ↦ (mem_homogeneousSubmodule m _).mpr <|
      one_mul m ▸ ((mem_homogeneousSubmodule m _).mp hp).aeval (fSh s) fun j ↦ by
        dsimp only [fSh]; split_ifs
        · exact isHomogeneous_X Ω a
        · exact (isHomogeneous_X Ω j).add (isHomogeneous_C_mul_X (s * v j) a)⟩
  have hSh_inv (s : Ω) : (MvPolynomial.aeval (fSh s)).comp (MvPolynomial.aeval (fSh (-s))) =
      AlgHom.id Ω _ := MvPolynomial.algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, fSh]; split_ifs with h
    · simp [h]
    · simp only [map_add, map_mul, aeval_X, h, ↓reduceIte, neg_mul, map_neg, aeval_C,
        MvPolynomial.algebraMap_eq]; ring
  let isoS : projSpace Ω N ≅ projSpace Ω N := Proj.mapIso (gSh (-1)) (gSh 1)
    (fun p ↦ show (gSh (-1)) ((gSh 1) p) = p from by
      have h := AlgHom.congr_fun (hSh_inv (-1)) p; rwa [neg_neg] at h)
    (fun p ↦ show (gSh 1) ((gSh (-1)) p) = p from AlgHom.congr_fun (hSh_inv 1) p)
  have _ : isoS.hom.IsOver (Spec (.of Ω)) := ⟨by
    change (Proj.mapIso (gSh (-1)) (gSh 1) _ _).hom ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff _
    rw [Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (AlgHom.commutes _ r)⟩
  let i₁ : Y ⟶ projSpace Ω N := i₀ ≫ isoS.hom
  have hi₁ (w : Y) (j : Fin (N + 1)) :
      X j ∈ (i₁ w).asHomogeneousIdeal ↔ gSh (-1) (X j) ∈ (i₀ w).asHomogeneousIdeal := by
    dsimp only [i₁, isoS]; rw [Scheme.Hom.comp_apply, Proj.mapIso_hom]; rfl
  have hpt (z : Spec (.of Ω) ⟶ Y) (hz : z ≫ (Y ↘ Spec (.of Ω)) = 𝟙 _) (b : Fin (N + 1))
      (h : ∀ j, j ≠ b → gSh (-1) (X j) ∈ (i₀ (z pt)).asHomogeneousIdeal) :
      z ≫ i₁ = coordPoint Ω N b := section_eq_of_apply_eq
    (by rw [Category.assoc, (inferInstance : i₁.IsOver _).comp_over, hz]) (coordPoint_over Ω N b)
    (eq_coordPoint_of_forall_X_mem b fun j hj ↦ (hi₁ (z pt) j).mpr (h j hj))
  refine ⟨N, 0, a, i₁, ha0.symm, inferInstance, inferInstance,
    hpt x hx 0 fun j hj ↦ ?_, hpt y hy a fun j hj ↦ ?_⟩
  · rw [show i₀ (x pt) = coordPointZero Ω N pt by rw [← hx₀]; rfl]
    exact (coordPointZero_apply_mem_iff N one_pos ((gSh (-1)).map_mem (X_mem_projSpaceGraded Ω N
      j))).mpr (by change MvPolynomial.eval (Pi.single 0 (1 : Ω)) (MvPolynomial.aeval (fSh (-1))
        (X j)) = 0; rw [aeval_X]; dsimp only [fSh]; split_ifs <;> simp [hj, ha0])
  · rw [show i₀ (y pt) = (y ≫ i₀) pt from rfl, hy_fac]
    exact (mem_chartPoint_iff_eval a c one_pos ((gSh (-1)).map_mem (X_mem_projSpaceGraded Ω N
      j))).mpr (by change MvPolynomial.eval v (MvPolynomial.aeval (fSh (-1)) (X j)) = 0
                   rw [aeval_X]; simp [fSh, hj, show v a = 1 by simp [v]])

private abbrev QuadIdx2 (N : ℕ) (b₀ b₁ : Fin (N + 1)) : Type :=
  { p : Fin (N + 1) × Fin (N + 1) // p ≠ (b₀, b₀) ∧ p ≠ (b₁, b₁) }

private def quadMonomial2 (K : Type u) [CommSemiring K] {N : ℕ} {b₀ b₁ : Fin (N + 1)}
    (p : QuadIdx2 N b₀ b₁) : MvPolynomial (Fin (N + 1)) K := X p.1.1 * X p.1.2

private lemma quadRightInv_away {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {N : ℕ} {b₀ b₁ l : Fin (N + 1)} (hl0 : l ≠ b₀) (hl1 : l ≠ b₁)
    (φ : MvPolynomial (Fin N) K →ₐ[K] A) :
    ∃ RU : Matrix (QuadIdx2 N b₀ b₁) (Fin (N + 1)) A,
      Matrix.of (fun a : Fin (N + 1) ↦ fun r : QuadIdx2 N b₀ b₁ ↦
        Fin.cases (motive := fun _ ↦ A) (φ (TauCeti.dehomogenize l (quadMonomial2 K r)))
          (fun j ↦ φ (pderiv j (TauCeti.dehomogenize l (quadMonomial2 K r)))) a) * RU = 1 := by
  let ell : QuadIdx2 N b₀ b₁ :=
    ⟨(l, l), ⟨fun h ↦ hl0 (congrArg Prod.fst h), fun h ↦ hl1 (congrArg Prod.fst h)⟩⟩
  let el (j : Fin N) : QuadIdx2 N b₀ b₁ :=
    ⟨(l.succAbove j, l), ⟨fun h ↦ hl0 (congrArg Prod.snd h), fun h ↦ hl1 (congrArg Prod.snd h)⟩⟩
  have h1 : TauCeti.dehomogenize (R := K) l (quadMonomial2 K ell) = 1 := by
    simp [quadMonomial2, ell, map_mul, TauCeti.dehomogenize_X]
  have hX (j : Fin N) : TauCeti.dehomogenize (R := K) l (quadMonomial2 K (el j)) = X j := by
    simp [quadMonomial2, el, map_mul, TauCeti.dehomogenize_X]
  refine ⟨Matrix.of (fun r b ↦ Fin.cases (motive := fun _ ↦ A) (if r = ell then (1 : A) else 0)
    (fun j ↦ (if r = el j then (1 : A) else 0) - (if r = ell then φ (X j) else 0)) b), ?_⟩
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [h1, mul_ite]
  · simp [h1, hX, mul_sub, Finset.sum_sub_distrib, mul_ite, (Fin.succ_ne_zero j).symm]
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h1, Derivation.map_one_eq_zero,
      map_zero, Fin.succ_ne_zero]
  · simp only [Matrix.of_apply, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h1, hX, pderiv_X,
      Derivation.map_one_eq_zero, map_zero, zero_mul, sub_zero, Fin.succ_inj, Pi.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma exists_nonzero_poly_quad_regular_at_basepoint {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] {d N : ℕ} (hd : 0 < d) [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    {b₀ b₁ : Fin (N + 1)} (a : Fin (N + 1)) (φ : MvPolynomial (Fin N) K →ₐ[K] A)
    (hspan : Submodule.span A (Set.range (fun j : Fin N ↦ KaehlerDifferential.D K A (φ (X j)))) = ⊤)
    (Q : Ideal A) [Q.IsPrime] :
    ∃ G : MvPolynomial (QuadIdx2 N b₀ b₁) K, G ≠ 0 ∧ ∀ t : QuadIdx2 N b₀ b₁ → K,
      MvPolynomial.eval t G ≠ 0 → ∃ D : Derivation K A A,
        D (φ (∑ r : QuadIdx2 N b₀ b₁, C (t r) * TauCeti.dehomogenize a (quadMonomial2 K r)))
          ∉ Q := by
  have : Nontrivial A := ⟨0, 1, fun h ↦ (inferInstance : Q.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem Q (h ▸ Q.zero_mem) isUnit_one)⟩
  obtain ⟨D, _, hJM⟩ := exists_derivations_rightInv_of_isStandardSmooth (d := d) φ hspan
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, D i₀ (φ (X j₀)) ∉ Q := by
    by_contra! hall
    refine (inferInstance : Q.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem Q ?_ isUnit_one)
    have h := congrFun (congrFun hJM i₀) i₀
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq] at h
    exact h ▸ Q.sum_mem fun j _ ↦ Q.mul_mem_right _ (hall j)
  let ea : QuadIdx2 N b₀ b₁ := ⟨(a, a.succAbove j₀), ⟨fun h ↦ Fin.succAbove_ne a j₀
    ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm), fun h ↦ Fin.succAbove_ne a j₀
    ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm)⟩⟩
  let v (r : QuadIdx2 N b₀ b₁) : A := D i₀ (φ (TauCeti.dehomogenize a (quadMonomial2 K r)))
  obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_linear_poly_notMem_prime (K := K) Q v ⟨ea, by
    simpa [v, quadMonomial2, ea, map_mul, TauCeti.dehomogenize_X] using hj₀⟩
  refine ⟨G, hG_ne, fun t ht ↦ ⟨D i₀, ?_⟩⟩
  suffices D i₀ (φ (∑ r, C (t r) * TauCeti.dehomogenize a (quadMonomial2 K r))) = ∑ r, t r • v r
    from this ▸ hG t ht
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def (R := K)]
  exact (D i₀).toLinearMap.map_smul (t r) _

/-- **Single Two-Point Quadric Bertini Slicing Step**: cuts a connected smooth projective
embedding (`d ≥ 2`) sending `x ↦ e_{b₀}`, `y ↦ e_{b₁}` (`b₀ ≠ b₁`) by a quadric through `x, y`. -/
theorem exists_smooth_connected_quadric_bertini_slice_two_points {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {N d : ℕ} (hd : 2 ≤ d) {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))]
    [Y.IsProjectiveOver Ω] [ConnectedSpace Y] [SmoothOfRelativeDimension d (Y ↘ Spec (.of Ω))]
    {b₀ b₁ : Fin (N + 1)} (hb : b₀ ≠ b₁) (j_Y : Y ⟶ projSpace Ω N) [IsClosedImmersion j_Y]
    [j_Y.IsOver (Spec (.of Ω))] {x y : Spec (.of Ω) ⟶ Y}
    (hx : x ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
    (hy : y ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
    (hx_emb : x ≫ j_Y = coordPoint Ω N b₀) (hy_emb : y ≫ j_Y = coordPoint Ω N b₁) :
    ∃ (Q : MvPolynomial (Fin (N + 1)) Ω) (hQ : Q ∈ projSpaceGraded Ω N 2),
      let Y' := hypersurfaceSlice j_Y Q hQ; let j := sliceProj j_Y Q hQ
      let _ : Y'.Over (Spec (.of Ω)) := ⟨j ≫ (Y ↘ Spec (.of Ω))⟩
      IsClosedImmersion j ∧ j.IsOver (Spec (.of Ω)) ∧ Y'.IsProjectiveOver Ω ∧
        SmoothOfRelativeDimension (d - 1) (Y' ↘ Spec (.of Ω)) ∧ ConnectedSpace Y' ∧
        (∃ x' : Spec (.of Ω) ⟶ Y', x' ≫ j = x) ∧ (∃ y' : Spec (.of Ω) ⟶ Y', y' ≫ j = y) := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of Ω))
  have _ : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of Ω))
  let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω; let base := Y.baseRingToStructurePresheaf Ω
  let U (l : Fin (N + 1)) := Proj.basicOpen (projSpaceGraded Ω N) (X l)
  have hsm_top : (Y ↘ Spec (.of Ω)).smoothLocus = ⊤ := Scheme.Hom.smoothLocus_eq_top_iff.mpr ‹_›
  have _ : SmoothOfRelativeDimension d ((⊤ : Y.Opens).ι ≫ (Y ↘ Spec (.of Ω))) :=
    smoothOfRelativeDimension_of_open_subset_smoothLocus ⊤ (hsm_top ▸ le_rfl) d fun z _ hz ↦
      ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
        (Y ↘ Spec (.of Ω)) d).mp inferInstance).2 z hz
  have haff_pre (l : Fin (N + 1)) : IsAffineOpen (j_Y ⁻¹ᵁ U l) := (Proj.isAffineOpen_basicOpen
    (projSpaceGraded Ω N) (X l) (X_mem_projSpaceGraded Ω N l) one_pos).preimage j_Y
  let Qfn (t : QuadIdx2 N b₀ b₁ → Ω) := ∑ r : QuadIdx2 N b₀ b₁, C (t r) * quadMonomial2 Ω r
  let NotSq (l : Fin (N + 1)) (h : Γ(Y, j_Y ⁻¹ᵁ U l)) (t : QuadIdx2 N b₀ b₁ → Ω)
      (w : Y.basicOpen h) : Prop :=
    let V := Y.basicOpen h; let p := (((haff_pre l).basicOpen h).primeIdealOf w).asIdeal
    let _ : Algebra Ω Γ(Y, V) := (base.app (op V)).hom.toAlgebra
    algebraMap Γ(Y, V) (Localization.AtPrime p)
      (chartCoordAlgHom j_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l (Qfn t))) ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ 2
  have hdehom_sum (l : Fin (N + 1)) (t : QuadIdx2 N b₀ b₁ → Ω) : TauCeti.dehomogenize l (Qfn t) =
      ∑ r : QuadIdx2 N b₀ b₁, C (t r) * TauCeti.dehomogenize l (quadMonomial2 Ω r) := by
    simp only [Qfn, map_sum, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hbase_poly (a : Fin (N + 1)) (z : Spec (.of Ω) ⟶ Y) (hz_emb : z ≫ j_Y = coordPoint Ω N a) :
      ∃ (h : Γ(Y, j_Y ⁻¹ᵁ U a)) (G : MvPolynomial (QuadIdx2 N b₀ b₁) Ω), z pt ∈ Y.basicOpen h ∧
        G ≠ 0 ∧ ∀ t, MvPolynomial.eval t G ≠ 0 → ∀ hzV : z pt ∈ Y.basicOpen h,
          NotSq a h t ⟨z pt, hzV⟩ := by
    obtain ⟨h, hz_h, -, hh_sm⟩ := exists_standardSmooth_basicOpen_of_mem_open j_Y ⊤ d a trivial
      (show j_Y (z pt) ∈ U a by rw [Proj.mem_basicOpen, ← Scheme.Hom.comp_apply, hz_emb,
        coordPoint_apply_mem_iff a one_pos (X_mem_projSpaceGraded Ω N a)]; simp)
    let V := Y.basicOpen h; let _ : Algebra Ω Γ(Y, V) := (base.app (op V)).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension d Ω Γ(Y, V) := hh_sm.toAlgebra
    obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_quad_regular_at_basepoint (K := Ω) (d := d)
      (b₀ := b₀) (b₁ := b₁) (by omega) a (chartCoordAlgHom j_Y a V (Y.basicOpen_le h))
      (span_kaehlerDifferential_chartCoordAlgHom_basicOpen j_Y a h)
      (((haff_pre a).basicOpen h).primeIdealOf ⟨z pt, hz_h⟩).asIdeal
    exact ⟨h, G, hz_h, hG_ne, fun t ht _ ↦ let ⟨D, hD⟩ := hG t ht
      by dsimp only [NotSq]; rw [hdehom_sum]; exact D.algebraMap_notMem_maximalIdeal_sq hD⟩
  obtain ⟨h0, G0, hx_h0, hG0_ne, hG0⟩ := hbase_poly b₀ x hx_emb
  obtain ⟨h1, G1, hy_h1, hG1_ne, hG1⟩ := hbase_poly b₁ y hy_emb
  let S_away : Set Y := { z : Y | ∃ l : Fin (N + 1), l ≠ b₀ ∧ l ≠ b₁ ∧ j_Y z ∈ U l }
  have hcov_pt (z : ↥S_away) :
      ∃ (l : Fin (N + 1)) (h : Γ(Y, j_Y ⁻¹ᵁ U l)) (G : MvPolynomial (QuadIdx2 N b₀ b₁) Ω),
        z.1 ∈ Y.basicOpen h ∧ G ≠ 0 ∧ ∀ t, MvPolynomial.eval t G ≠ 0 → ∀ w : Y.basicOpen h,
          (let V := Y.basicOpen h; let _ : Algebra Ω Γ(Y, V) := (base.app (op V)).hom.toAlgebra
           chartCoordAlgHom j_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l (Qfn t)) ∈
             (((haff_pre l).basicOpen h).primeIdealOf w).asIdeal) → NotSq l h t w := by
    obtain ⟨l, hl0, hl1, hl⟩ := z.2
    obtain ⟨h_l, hz_hl, -, hhl_sm⟩ :=
      exists_standardSmooth_basicOpen_of_mem_open j_Y ⊤ d l trivial hl
    let V := Y.basicOpen h_l; let _ : Algebra Ω Γ(Y, V) := (base.app (op V)).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension d Ω Γ(Y, V) := hhl_sm.toAlgebra
    obtain ⟨RU, hRU⟩ := quadRightInv_away hl0 hl1 (chartCoordAlgHom j_Y l V (Y.basicOpen_le h_l))
    obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_regular_quotient_of_span_rightInv (K := Ω) (d := d)
      (chartCoordAlgHom j_Y l V (Y.basicOpen_le h_l))
      (span_kaehlerDifferential_chartCoordAlgHom_basicOpen j_Y l h_l)
      (fun r : QuadIdx2 N b₀ b₁ ↦ TauCeti.dehomogenize l (quadMonomial2 Ω r)) RU hRU
    exact ⟨l, h_l, G, hz_hl, hG_ne, fun t ht w hw ↦ by
      dsimp only [NotSq] at hw ⊢; rw [hdehom_sum] at hw ⊢
      exact (hG t ht).2 (((haff_pre l).basicOpen h_l).primeIdealOf w).asIdeal hw⟩
  choose l_pt h_pt G_pt hz_pt hG_ne_pt hG_pt using hcov_pt
  obtain ⟨S_cov, hS_cov⟩ := (TopologicalSpace.NoetherianSpace.isCompact S_away).elim_finite_subcover
    (fun z : ↥S_away ↦ (Y.basicOpen (h_pt z) : Set Y)) (fun z ↦ (Y.basicOpen (h_pt z)).isOpen)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hz_pt ⟨z, hz⟩⟩)
  let e01 : QuadIdx2 N b₀ b₁ := ⟨(b₀, b₁),
    ⟨fun h ↦ hb (congrArg Prod.snd h).symm, fun h ↦ hb (congrArg Prod.fst h)⟩⟩
  let e10 : QuadIdx2 N b₀ b₁ := ⟨(b₁, b₀),
    ⟨fun h ↦ hb (congrArg Prod.fst h).symm, fun h ↦ hb (congrArg Prod.snd h)⟩⟩
  have he01_ne : e01 ≠ e10 := fun h ↦ hb (congrArg (fun q : QuadIdx2 N b₀ b₁ ↦ q.1.1) h)
  have hGsec_ne : (X e01 + X e10 : MvPolynomial (QuadIdx2 N b₀ b₁) Ω) ≠ 0 := fun h ↦ by
    have := congrArg (MvPolynomial.eval (Pi.single e01 (1 : Ω))) h; simp [he01_ne.symm] at this
  obtain ⟨t, ht_tot⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    hG0_ne hG1_ne) hGsec_ne) (Finset.prod_ne_zero_iff.mpr fun z _ ↦ hG_ne_pt z) :
      G0 * G1 * (X e01 + X e10) * ∏ z ∈ S_cov, G_pt z ≠ 0)
  let Q := Qfn t; have hQ : Q ∈ projSpaceGraded Ω N 2 := (mem_homogeneousSubmodule 2 _).mpr <|
    MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦
      ((isHomogeneous_X Ω r.1.1).mul (isHomogeneous_X Ω r.1.2)).C_mul (t r)
  let Y' := hypersurfaceSlice j_Y Q hQ; let j := sliceProj j_Y Q hQ
  let _ : Y'.Over (Spec (.of Ω)) := ⟨j ≫ (Y ↘ Spec (.of Ω))⟩
  have _ : j.IsOver (Spec (.of Ω)) := ⟨rfl⟩
  have _ := Scheme.IsProjectiveOver.of_isClosedImmersion Ω j
  have _ : LocallyOfFiniteType (Y' ↘ Spec (.of Ω)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ (Y ↘ Spec (.of Ω))))
  have _ := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    (inferInstance : LocallyOfFiniteType (Y' ↘ Spec (.of Ω)))
  have hreg_dim (w : Y') : w ∈ (Y' ↘ Spec (.of Ω)).smoothLocus ∧
      ringKrullDim (Y'.presheaf.stalk w) + 1 = ringKrullDim (Y.presheaf.stalk (j w)) := by
    have hj_sm : j w ∈ (Y ↘ Spec (.of Ω)).smoothLocus := hsm_top ▸ trivial
    have hbase_step {a : Fin (N + 1)} {h : Γ(Y, j_Y ⁻¹ᵁ U a)} {z : Y} (hzV : z ∈ Y.basicOpen h)
        (hwz : j w = z) (hns : NotSq a h t ⟨z, hzV⟩) :=
      slice_regular_and_dim_drop_at_point j_Y hQ a (Y.basicOpen h) ((haff_pre a).basicOpen h)
        (Y.basicOpen_le h) w (hwz ▸ hzV) hj_sm (by rwa [show (⟨j w, hwz ▸ hzV⟩ :
          (Y.basicOpen h : Scheme.{u})) = ⟨z, hzV⟩ from Subtype.ext hwz])
    by_cases hwx : j w = x pt
    · exact hbase_step hx_h0 hwx (hG0 t (fun h ↦ ht_tot (by simp [h])) hx_h0)
    · by_cases hwy : j w = y pt
      · exact hbase_step hy_h1 hwy (hG1 t (fun h ↦ ht_tot (by simp [h])) hy_h1)
      · have hw_away : j w ∈ S_away := by
          by_contra hnot
          have hall (l : Fin (N + 1)) (h0 : l ≠ b₀) (h1 : l ≠ b₁) :
              X l ∈ (j_Y (j w)).asHomogeneousIdeal :=
            by_contra fun hmem ↦ hnot ⟨l, h0, h1, (Proj.mem_basicOpen _ _ _).mpr hmem⟩
          have hb_out {a c : Fin (N + 1)}
              (ha : ∀ l, l ≠ a → l ≠ c → X l ∈ (j_Y (j w)).asHomogeneousIdeal)
              (z : Spec (.of Ω) ⟶ Y) (hz : z ≫ j_Y = coordPoint Ω N c) (hneq : j w ≠ z pt) :
              X a ∉ (j_Y (j w)).asHomogeneousIdeal := fun h0 ↦ hneq (j_Y.isClosedEmbedding.injective
            ((eq_coordPoint_of_forall_X_mem c fun l hl ↦ if hla : l = a then hla ▸ h0
              else ha l hla hl).trans (by rw [← hz]; rfl)))
          have hrest : ∑ r ∈ (Finset.univ.erase e01).erase e10, C (t r) * quadMonomial2 Ω r ∈
              (j_Y (j w)).asHomogeneousIdeal.toIdeal := Ideal.sum_mem _ fun r hr ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
            have hor : (r.1.1 ≠ b₀ ∧ r.1.1 ≠ b₁) ∨ (r.1.2 ≠ b₀ ∧ r.1.2 ≠ b₁) := by
              by_contra! h; rcases eq_or_ne r.1.1 b₀ with h1 | h1 <;>
                rcases eq_or_ne r.1.2 b₀ with h2 | h2
              · exact r.2.1 (Prod.ext h1 h2)
              · exact hr.2 (Subtype.ext (Prod.ext h1 (h.2 h2)))
              · exact hr.1 (Subtype.ext (Prod.ext (h.1 h1) h2))
              · exact r.2.2 (Prod.ext (h.1 h1) (h.2 h2))
            exact Ideal.mul_mem_left _ _ (hor.elim (fun h ↦ Ideal.mul_mem_right _ _
              (hall _ h.1 h.2)) (fun h ↦ Ideal.mul_mem_left _ _ (hall _ h.1 h.2)))
          have hdecomp : Q = C (t e01 + t e10) * (X b₀ * X b₁) +
              ∑ r ∈ (Finset.univ.erase e01).erase e10, C (t r) * quadMonomial2 Ω r := by
            dsimp only [Q, Qfn]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e01),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01_ne.symm, Finset.mem_univ e10⟩)]
            simp only [quadMonomial2, e01, e10, map_add]; ring
          rcases (j_Y (j w)).isPrime.mem_or_mem (show C (t e01 + t e10) * (X b₀ * X b₁) ∈
              (j_Y (j w)).asHomogeneousIdeal.toIdeal by
            simpa [hdecomp] using (j_Y (j w)).asHomogeneousIdeal.toIdeal.sub_mem
              ((mem_range_sliceProj_iff j_Y Q hQ (j w)).mp ⟨w, rfl⟩) hrest) with hC | hXX
          · exact (j_Y (j w)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC
              ((isUnit_iff_ne_zero.mpr (fun h0 ↦ ht_tot (by simp [h0]))).map C))
          · exact ((j_Y (j w)).isPrime.mem_or_mem hXX).elim
              (hb_out hall y hy_emb hwy) (hb_out (fun l h1 h2 ↦ hall l h2 h1) x hx_emb hwx)
        obtain ⟨z0, hz0_mem, hwV⟩ := Set.mem_iUnion₂.mp (hS_cov hw_away)
        let l := l_pt z0; let h := h_pt z0; let V := Y.basicOpen h
        have hVaff := (haff_pre l).basicOpen h
        let _ : Algebra Ω Γ(Y, V) := (base.app (op V)).hom.toAlgebra
        have hf_mem : chartCoordAlgHom j_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l Q) ∈
            (hVaff.primeIdealOf ⟨j w, hwV⟩).asIdeal := by
          obtain ⟨eC, heC⟩ := hypersurfaceSlice_chart_iso j_Y Q hQ l V hVaff (Y.basicOpen_le h)
          let f := chartCoordAlgHom j_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l Q)
          let wV : (sliceProj j_Y Q hQ ⁻¹ᵁ V : Scheme.{u}) := ⟨w, hwV⟩
          have hq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) (eC.hom wV) =
              hVaff.primeIdealOf ⟨j w, hwV⟩ := by
            change (eC.hom ≫ Spec.map _) wV = _; rw [heC, Scheme.Hom.comp_apply]
            exact congrArg hVaff.primeIdealOf (Subtype.ext (by
              change V.ι ((sliceProj j_Y Q hQ ∣_ V) wV) = j w
              rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl))
          rw [← hq]; change Ideal.Quotient.mk (Ideal.span {f}) f ∈ (eC.hom wV).asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
          exact zero_mem _
        exact slice_regular_and_dim_drop_at_point j_Y hQ l V hVaff (Y.basicOpen_le h) w hwV hj_sm
          (hG_pt z0 t (fun h0 ↦ ht_tot (by
            simp [(map_prod _ _ _).trans (Finset.prod_eq_zero hz0_mem h0)])) ⟨j w, hwV⟩ hf_mem)
  have hY'_sm_d : SmoothOfRelativeDimension (d - 1) (Y' ↘ Spec (.of Ω)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ _).mpr
      ⟨Scheme.Hom.smoothLocus_eq_top_iff.mp (eq_top_iff.mpr fun w _ ↦ (hreg_dim w).1),
        fun w hw_cl ↦ by
        have hdrop := (hreg_dim w).2
        have hjcl : IsClosed ({j w} : Set Y) := by
          simpa only [Set.image_singleton] using j.isClosedEmbedding.isClosedMap {w} hw_cl
        rw [((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
          (Y ↘ Spec (.of Ω)) d).mp inferInstance).2 (j w) hjcl] at hdrop
        cases hst : ringKrullDim (Y'.presheaf.stalk w) with
        | bot => simp [hst] at hdrop
        | coe v => cases v with
          | top => exact absurd (WithBot.coe_injective (by simpa [hst] using hdrop))
                     (ENat.top_ne_natCast d)
          | coe n => rw [hst] at hdrop; have : n + 1 = d := by exact_mod_cast hdrop
                     rw [show n = d - 1 by omega]; rfl⟩
  have hlift (z : Spec (.of Ω) ⟶ Y) (hz : z ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
      (a : Fin (N + 1)) (ha : a = b₀ ∨ a = b₁) (hz_emb : z ≫ j_Y = coordPoint Ω N a) :
      ∃ z' : Spec (.of Ω) ⟶ Y', z' ≫ j = z := by
    obtain ⟨w, hw⟩ := (mem_range_sliceProj_iff j_Y Q hQ (z pt)).mpr (by
      rw [show j_Y (z pt) = coordPoint Ω N a pt by rw [← hz_emb]; rfl,
        coordPoint_apply_mem_iff a (by omega) hQ]
      simp only [Q, Qfn, map_sum, map_mul, eval_C, quadMonomial2, eval_X, Pi.single_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : r.1.1 = a → r.1.2 ≠ a := fun h1 h2 ↦ ha.elim
        (fun h ↦ r.2.1 (Prod.ext (h1.trans h) (h2.trans h)))
        (fun h ↦ r.2.2 (Prod.ext (h1.trans h) (h2.trans h)))
      by_cases h1 : r.1.1 = a <;> simp [h1, hnot])
    have hw_cl : IsClosed ({w} : Set Y') := (Set.ext fun u ↦ by
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hw]
      exact j.isClosedEmbedding.injective.eq_iff.symm : ({w} : Set Y') = j ⁻¹' {z pt}) ▸
        (isClosed_singleton_of_section hz).preimage j.continuous
    exact ⟨pointOfClosedPoint (Y' ↘ Spec (.of Ω)) w hw_cl, section_eq_of_apply_eq
      (by rw [Category.assoc]; exact pointOfClosedPoint_comp (Y' ↘ Spec (.of Ω)) w hw_cl) hz
      (by change j (pointOfClosedPoint (Y' ↘ Spec (.of Ω)) w hw_cl pt) = z pt
          rw [pointOfClosedPoint_apply, hw])⟩
  exact ⟨Q, hQ, inferInstance, inferInstance, inferInstance, hY'_sm_d,
    connectedSpace_quadricHypersurfaceSlice d hd j_Y Q hQ,
    hlift x hx b₀ (Or.inl rfl) hx_emb, hlift y hy b₁ (Or.inr rfl) hy_emb⟩

/-- Existence of a smooth geom. connected integral projective curve `C ↪ Y` containing `x, y`. -/
abbrev HasSmoothConnectedCurveThrough (Ω : Type u) [Field Ω] {Y : Scheme.{u}}
    [Y.Over (Spec (.of Ω))] (x y : Y) : Prop :=
  ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of Ω))) (j : C ⟶ Y),
    IsClosedImmersion j ∧ j.IsOver (Spec (.of Ω)) ∧ C.IsProjectiveOver Ω ∧
    SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω)) ∧ ConnectedSpace C ∧
    GeometricallyConnected (C ↘ Spec (.of Ω)) ∧ IsIntegral C ∧ x ∈ Set.range j ∧ y ∈ Set.range j

/-- **Iterated Bertini Smooth Connected Curve Through Two `Ω`-Points**: for geom. connected smooth
projective `Y / Ω` (`d ≥ 2`), any `x, y : Spec Ω ⟶ Y` factor through a smooth connected curve. -/
theorem exists_smooth_connected_curve_through_two_points {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 2 ≤ d) {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))] [Y.IsProjectiveOver Ω]
    [GeometricallyConnected (Y ↘ Spec (.of Ω))] [SmoothOfRelativeDimension d (Y ↘ Spec (.of Ω))]
    (x y : Spec (.of Ω) ⟶ Y) (hx : x ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)))
    (hy : y ≫ (Y ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))) :
    ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of Ω))) (j : C ⟶ Y),
      IsClosedImmersion j ∧ j.IsOver (Spec (.of Ω)) ∧ C.IsProjectiveOver Ω ∧
      SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω)) ∧ ConnectedSpace C ∧
      GeometricallyConnected (C ↘ Spec (.of Ω)) ∧ IsIntegral C ∧
      (∃ x_C : Spec (.of Ω) ⟶ C, x_C ≫ j = x) ∧ (∃ y_C : Spec (.of Ω) ⟶ C, y_C ≫ j = y) := by
  have hind : ∀ (k : ℕ) {Z : Scheme.{u}} [Z.Over (Spec (.of Ω))] [Z.IsProjectiveOver Ω]
      [ConnectedSpace Z] [SmoothOfRelativeDimension (k + 1) (Z ↘ Spec (.of Ω))]
      {u v : Spec (.of Ω) ⟶ Z}, u ≫ (Z ↘ Spec (.of Ω)) = 𝟙 _ → v ≫ (Z ↘ Spec (.of Ω)) = 𝟙 _ →
      u ≠ v → ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of Ω))) (j : C ⟶ Z), IsClosedImmersion j ∧
        j.IsOver (Spec (.of Ω)) ∧ C.IsProjectiveOver Ω ∧ SmoothOfRelativeDimension 1
        (C ↘ Spec (.of Ω)) ∧ ConnectedSpace C ∧ (∃ uC : Spec (.of Ω) ⟶ C, uC ≫ j = u) ∧
        (∃ vC : Spec (.of Ω) ⟶ C, vC ≫ j = v) := fun k ↦ by
    induction k with
    | zero => intro Z _ _ _ _ u v _ _ _; exact ⟨Z, inferInstance, 𝟙 Z, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, ⟨u, Category.comp_id u⟩,
        ⟨v, Category.comp_id v⟩⟩
    | succ k ih =>
      intro Z _ _ _ _ u v hu hv huv
      obtain ⟨_, _, _, j_Z, hb, _, _, hu_e, hv_e⟩ :=
        exists_two_point_coord_projSpace_embedding hu hv huv
      obtain ⟨Q, hQ, _, hov_j, hpr', hsm', hco', ⟨u', hu'⟩, ⟨v', hv'⟩⟩ :=
        exists_smooth_connected_quadric_bertini_slice_two_points (by omega : 2 ≤ k + 2)
          hb j_Z hu hv hu_e hv_e
      let _ : (hypersurfaceSlice j_Z Q hQ).Over (Spec (.of Ω)) :=
        ⟨sliceProj j_Z Q hQ ≫ (Z ↘ Spec (.of Ω))⟩
      obtain ⟨C, _, jC, _, hovC, hprC, hsmC, hcoC, ⟨uC, huC⟩, ⟨vC, hvC⟩⟩ := @ih _ _ hpr' hco' hsm'
        u' v' (by change u' ≫ _ ≫ _ = _; rw [← Category.assoc, hu', hu])
        (by change v' ≫ _ ≫ _ = _; rw [← Category.assoc, hv', hv])
        (fun h ↦ huv (by rw [← hu', ← hv', h]))
      exact ⟨C, inferInstance, jC ≫ sliceProj j_Z Q hQ, inferInstance,
        ⟨by rw [Category.assoc, hov_j.comp_over, hovC.comp_over]⟩, hprC, hsmC, hcoC,
        ⟨uC, by rw [← Category.assoc, huC, hu']⟩, ⟨vC, by rw [← Category.assoc, hvC, hv']⟩⟩
  have _ := (geometricallyConnected_iff_connectedSpace_of_isAlgClosed (Y ↘ Spec (.of Ω))).mp ‹_›
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  obtain ⟨y₁, hy₁, hxy₁, hy_cases⟩ :
      ∃ y₁ : Spec (.of Ω) ⟶ Y, y₁ ≫ (Y ↘ Spec (.of Ω)) = 𝟙 _ ∧ x ≠ y₁ ∧ (y = x ∨ y = y₁) := by
    by_cases hxy : x = y
    · let _ := SmoothOfRelativeDimension.smooth (k + 1) (Y ↘ Spec (.of Ω))
      let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω
      have hU_ne : ({x pt}ᶜ : Set Y).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
        have _ : Subsingleton Y := ⟨fun a b ↦ (show a ∈ ({x pt} : Set Y) from hemp ▸ trivial).trans
          (show b ∈ ({x pt} : Set Y) from hemp ▸ trivial).symm⟩
        exact not_subsingleton_of_smooth_pos (k := Ω) (Y := Y) (d := k + 1) (by omega)
      have _ := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of Ω))
      obtain ⟨y₀, hy₀_ne, hy₀_cl⟩ := nonempty_inter_closedPoints hU_ne
        (isClosed_singleton_of_section hx).isOpen_compl.isLocallyClosed
      exact ⟨pointOfClosedPoint (Y ↘ Spec (.of Ω)) y₀ hy₀_cl,
        pointOfClosedPoint_comp (Y ↘ Spec (.of Ω)) y₀ hy₀_cl,
        fun h ↦ hy₀_ne (by rw [← pointOfClosedPoint_apply (Y ↘ Spec (.of Ω)) y₀ hy₀_cl pt, ← h]
                           rfl), Or.inl hxy.symm⟩
    · exact ⟨y, hy, hxy, Or.inr rfl⟩
  obtain ⟨C, _, j, hcl, hov, hpr, hsm, hco, hxC, hyC⟩ := hind k hx hy₁ hxy₁
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have _ := isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of Ω))
  exact ⟨C, inferInstance, j, hcl, hov, hpr, hsm, hco,
    (geometricallyConnected_iff_connectedSpace_of_isAlgClosed _).mpr hco,
    isIntegral_of_connected_of_isRegularLocalRing_stalk C, hxC,
    hy_cases.elim (fun h ↦ h ▸ hxC) (fun h ↦ h ▸ hyC)⟩

/-- **Iterated Bertini Smooth Connected Curve Through Two Closed Points** (`d ≥ 2`). -/
theorem exists_smooth_connected_curve_through_two_closedPoints {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {d : ℕ} (hd : 2 ≤ d) {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))]
    [Y.IsProjectiveOver Ω] [GeometricallyConnected (Y ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of Ω))]
    {x y : Y} (hx : IsClosed ({x} : Set Y)) (hy : IsClosed ({y} : Set Y)) :
    HasSmoothConnectedCurveThrough Ω x y := by
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of Ω)); let f := Y ↘ Spec (.of Ω)
  obtain ⟨C, _, j, hcl, hov, hpr, hsm, hco, hgc, hint, ⟨xC, hxC⟩, ⟨yC, hyC⟩⟩ :=
    exists_smooth_connected_curve_through_two_points hd (pointOfClosedPoint f x hx)
      (pointOfClosedPoint f y hy) (pointOfClosedPoint_comp f x hx) (pointOfClosedPoint_comp f y hy)
  let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  exact ⟨C, inferInstance, j, hcl, hov, hpr, hsm, hco, hgc, hint,
    ⟨xC pt, by change (xC ≫ j) pt = x; rw [hxC, pointOfClosedPoint_apply]⟩,
    ⟨yC pt, by change (yC ≫ j) pt = y; rw [hyC, pointOfClosedPoint_apply]⟩⟩

/-! ### Section 3: Closed Ground Realizations and `d = 1` Drop-One Sharpness -/

/-- Projective `d`-space `ℙ^d_K` is projective over `K`. -/
theorem isProjectiveOver_projSpace (K : Type u) [CommRing K] (d : ℕ) :
    (projSpace K d).IsProjectiveOver K :=
  have _ := projSpaceIsoProjectiveSpace_over K d
  Scheme.IsProjectiveOver.of_isClosedImmersion K (projSpaceIsoProjectiveSpace K d).hom

/-- Projective `d`-space `ℙ^d_K` is smooth of relative dimension `d` over `Spec K`. -/
theorem smoothOfRelativeDimension_projSpace (K : Type u) [Field K] (d : ℕ) :
    SmoothOfRelativeDimension d (projSpace K d ↘ Spec (.of K)) := by
  let U : Fin (d + 1) → (projSpace K d).Opens := fun l ↦ Proj.basicOpen (projSpaceGraded K d) (X l)
  let 𝒰 := (projSpace K d).openCoverOfIsOpenCover U (iSup_basicOpen_projSpace_eq_top K d)
  let fA := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))
  have (l : 𝒰.I₀) : IsAffine (𝒰.X l) := by
    let l' : Fin (d + 1) := l; exact Proj.isAffineOpen_basicOpen (projSpaceGraded K d) (X l')
      (X_mem_projSpaceGraded K d l') one_pos
  have _ : SmoothOfRelativeDimension d fA :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mpr ⟨{1}, by simp, fun t _ ↦
      (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway d)
        |>.right _ t _ ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr
          (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension d K _))⟩
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension d) 𝒰 fun l ↦ ?_
  let l' : Fin (d + 1) := l
  have hinv : (projSpaceChartIso K d l').inv ≫ (U l').ι ≫ (projSpace K d ↘ Spec (.of K)) = fA := by
    dsimp only [U, fA]; rw [projSpaceChartIso_inv_eq, Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι_assoc,
      show (projSpace K d ↘ Spec (.of K)) = Proj.toSpecCoeff (projSpaceGraded K d) from rfl,
      Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun c ↦ (projSpaceAwayEquiv K d l').commutes c
  have hchart : SmoothOfRelativeDimension d ((U l').ι ≫ (projSpace K d ↘ Spec (.of K))) := by
    rw [← Iso.hom_inv_id_assoc (projSpaceChartIso K d l') ((U l').ι ≫ _), hinv]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) ((projSpaceChartIso K d l').hom ≫ fA))
  exact (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension d)).mp hchart

private lemma connectedSpace_projSpace (K : Type u) [Field K] (d : ℕ) :
    ConnectedSpace (projSpace K d) := by
  have hirr : HomogeneousIdeal.irrelevant (projSpaceGraded K d) ≠ ⊥ := fun h ↦
    X_ne_zero (0 : Fin (d + 1)) (Ideal.mem_bot.mp (h ▸ (show (X (0 : Fin (d + 1)) :
      MvPolynomial (Fin (d + 1)) K) ∈ HomogeneousIdeal.irrelevant (projSpaceGraded K d) by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply, DirectSum.decompose_of_mem
        (projSpaceGraded K d) (X_mem_projSpaceGraded K d 0)]
      exact congrArg Subtype.val (DirectSum.of_eq_of_ne (β := fun n : ℕ ↦ projSpaceGraded K d n)
        (1 : ℕ) (0 : ℕ) _ one_ne_zero.symm))))
  have _ := Proj.isIntegral_of_isDomain (projSpaceGraded K d) hirr; infer_instance

/-- **Ground realization 1 (`ℙ^d`, `d ≥ 2`)** over `Ω = AlgebraicClosure ℚ`. -/
theorem projSpace_section_connected_and_curve (d : ℕ) (hd : 2 ≤ d) :
    let Ω := AlgebraicClosure ℚ
    (∀ (e : ℕ), 1 ≤ e → ∀ (H : MvPolynomial (Fin (d + 1)) Ω) (hH : H.IsHomogeneous e),
      ConnectedSpace (hypersurfaceSection (𝟙 (projSpace Ω d)) H hH)) ∧
    (∀ {x y : projSpace Ω d}, IsClosed ({x} : Set (projSpace Ω d)) →
      IsClosed ({y} : Set (projSpace Ω d)) → HasSmoothConnectedCurveThrough Ω x y) := by
  intro Ω; have _ := isProjectiveOver_projSpace Ω d
  have _ := smoothOfRelativeDimension_projSpace Ω d; have _ := connectedSpace_projSpace Ω d
  have _ := (geometricallyConnected_iff_connectedSpace_of_isAlgClosed
    (projSpace Ω d ↘ Spec (.of Ω))).mpr inferInstance
  exact ⟨fun _ he H hH ↦ connectedSpace_hypersurfaceSection he d hd (𝟙 _) H hH,
    fun hx hy ↦ exists_smooth_connected_curve_through_two_closedPoints (Ω := Ω) hd hx hy⟩

/-- **Ground realization 2 (`ℙ¹ × ℙ¹`)** via Segre embedding over `Ω = AlgebraicClosure ℚ`. -/
theorem projLineProd_segre_section_connected_and_curve :
    let Ω := AlgebraicClosure ℚ
    let S := pullback (projectiveSpace Ω 1 ↘ Spec (.of Ω)) (projectiveSpace Ω 1 ↘ Spec (.of Ω))
    SmoothOfRelativeDimension 2 (S ↘ Spec (.of Ω)) ∧ S.IsProjectiveOver Ω ∧
      GeometricallyConnected (S ↘ Spec (.of Ω)) ∧
      (∃ i_S : S ⟶ projSpace Ω 3, IsClosedImmersion i_S ∧ i_S.IsOver (Spec (.of Ω)) ∧
        ∀ (e : ℕ), 1 ≤ e → ∀ (H : MvPolynomial (Fin 4) Ω) (hH : H.IsHomogeneous e),
          ConnectedSpace (hypersurfaceSection i_S H hH)) ∧
      (∀ {x y : S}, IsClosed ({x} : Set S) → IsClosed ({y} : Set S) →
        HasSmoothConnectedCurveThrough Ω x y) := by
  intro Ω S; let P1 := projectiveSpace Ω 1; let e := projSpaceIsoProjectiveSpace Ω
  let i_S : S ⟶ projSpace Ω 3 := segreEmbedding Ω 1 1 ≫ (e 3).inv
  have _ := smoothOfRelativeDimension_projSpace Ω 1
  have hcomp (m : ℕ) : (e m).inv ≫ (projSpace Ω m ↘ Spec (.of Ω)) = projectiveSpace Ω m ↘ _ :=
    (Iso.inv_comp_eq _).mpr (projSpaceIsoProjectiveSpace_over Ω m).comp_over.symm
  have _ : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of Ω)) := by
    simpa only [zero_add, hcomp 1] using (inferInstance :
      SmoothOfRelativeDimension (0 + 1) ((e 1).inv ≫ (projSpace Ω 1 ↘ Spec (.of Ω))))
  have _ : SmoothOfRelativeDimension 2 (S ↘ Spec (.of Ω)) := inferInstanceAs
    (SmoothOfRelativeDimension (1 + 1) (pullback.snd _ _ ≫ (P1 ↘ Spec (.of Ω))))
  have _ : (segreEmbedding Ω 1 1).IsOver (Spec (.of Ω)) := ⟨segreEmbedding_over Ω 1 1⟩
  have _ := Scheme.IsProjectiveOver.of_isClosedImmersion Ω (segreEmbedding Ω 1 1)
  have _ : ConnectedSpace P1 := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
    (e 1))).connectedSpace_iff.mp (connectedSpace_projSpace Ω 1)
  have _ := (geometricallyConnected_iff_connectedSpace_of_isAlgClosed (P1 ↘ Spec (.of Ω))).mpr ‹_›
  have _ := GeometricallyConnected.connectedSpace_pullback_of_field
    (P1 ↘ Spec (.of Ω)) (P1 ↘ Spec (.of Ω))
  have _ := (geometricallyConnected_iff_connectedSpace_of_isAlgClosed (S ↘ Spec (.of Ω))).mpr ‹_›
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨i_S, inferInstance,
    ⟨by dsimp only [i_S]; rw [Category.assoc, hcomp 3, segreEmbedding_over]; rfl⟩,
    fun _ he H hH ↦ connectedSpace_hypersurfaceSection he 2 le_rfl i_S H hH⟩,
    fun hx hy ↦ exists_smooth_connected_curve_through_two_closedPoints (Ω := Ω) (d := 2)
      le_rfl hx hy⟩

/-- **Ground realization 3 (smooth quadric surface in `ℙ³`)** over `Ω = AlgebraicClosure ℚ`. -/
theorem quadricSurface_section_connected_and_curve :
    let Ω := AlgebraicClosure ℚ
    let F : MvPolynomial (Fin 4) Ω := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2
    have hF : F.IsHomogeneous 2 := (((isHomogeneous_X_pow (R := Ω) 0 2).add
      (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2)).add (isHomogeneous_X_pow 3 2)
    let Q := projectiveHypersurface hF
    SmoothOfRelativeDimension 2 (Q ↘ Spec (.of Ω)) ∧ Q.IsProjectiveOver Ω ∧
      GeometricallyConnected (Q ↘ Spec (.of Ω)) ∧
      (∀ (e : ℕ), 1 ≤ e → ∀ (H : MvPolynomial (Fin 4) Ω) (hH : H.IsHomogeneous e),
        ConnectedSpace (hypersurfaceSection (projectiveHypersurface.ι hF) H hH)) ∧
      (∀ {x y : Q}, IsClosed ({x} : Set Q) → IsClosed ({y} : Set Q) →
        HasSmoothConnectedCurveThrough Ω x y) := by
  intro Ω F hF Q
  have hsm_crit : ∀ b : Fin 4 → Ω, b ≠ 0 → MvPolynomial.aeval b F = 0 →
      ∃ j, MvPolynomial.aeval b (pderiv j F) ≠ 0 := fun b hb _ ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    exact ⟨j, by rw [show pderiv j F = 2 * X j by fin_cases j <;> simp [F, pderiv_X, two_mul],
      map_mul, map_ofNat, aeval_X]; exact mul_ne_zero (by norm_num) hj⟩
  have hsm2 := projectiveHypersurface.smoothOfRelativeDimension (K := Ω) (n := 2) hF hsm_crit
  have _ := projectiveHypersurface.isIntegral (K := Ω) (n := 2) hF hsm_crit (by decide) (by decide)
  have _ := isProjectiveOver_projSpace Ω 3
  have _ := Scheme.IsProjectiveOver.of_isClosedImmersion Ω (projectiveHypersurface.ι hF)
  have _ := (geometricallyConnected_iff_connectedSpace_of_isAlgClosed (Q ↘ Spec (.of Ω))).mpr
    inferInstance
  exact ⟨hsm2, inferInstance, inferInstance, fun _ he H hH ↦
    connectedSpace_hypersurfaceSection he 2 le_rfl (projectiveHypersurface.ι hF) H hH,
    fun hx hy ↦ exists_smooth_connected_curve_through_two_closedPoints (Ω := Ω) (d := 2)
      le_rfl hx hy⟩

/-- Separable binary homogeneous form `∏ i : Fin e, (X₁ - rᵢ X₀)` of degree `e` on `ℙ¹_K`. -/
@[expose] def separableBinaryForm {K : Type u} [CommRing K] {e : ℕ} (r : Fin e → K) :
    MvPolynomial (Fin 2) K := ∏ i : Fin e, (X 1 - C (r i) * X 0)

/-- Homogeneity of `separableBinaryForm r` of degree `e`. -/
theorem isHomogeneous_separableBinaryForm {K : Type u} [CommRing K] {e : ℕ} (r : Fin e → K) :
    (separableBinaryForm r).IsHomogeneous e := by
  simpa [separableBinaryForm] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin e ↦ (X 1 - C (r i) * X 0 : MvPolynomial (Fin 2) K)) (fun _ ↦ 1) fun i _ ↦
      (isHomogeneous_X K 1).sub (isHomogeneous_C_mul_X (r i) 0)

/-- **Drop-one sharpness at `d = 1`**: for any field `K`, `e ≥ 2`, and injective `r : Fin e → K`,
`ℙ¹_K ∩ V₊(∏ (X₁ - rᵢ X₀))` has cardinality `e` and is disconnected (`¬ PreconnectedSpace`). -/
theorem not_preconnectedSpace_projLine_separableBinaryForm {K : Type u} [Field K] {e : ℕ}
    (he : 2 ≤ e) {r : Fin e → K} (hr : Function.Injective r) :
    let H := separableBinaryForm r; let hH := isHomogeneous_separableBinaryForm r
    Nat.card (hypersurfaceSection (𝟙 (projSpace K 1)) H hH) = e ∧
      ¬ PreconnectedSpace (hypersurfaceSection (𝟙 (projSpace K 1)) H hH) := by
  intro H hH; let I := projectiveHypersurface.ideal hH; let mk := Ideal.Quotient.mk I.toIdeal
  have hU0_top : Proj.basicOpen I.quotientGrading (mk (X 0)) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    rw [Proj.mem_basicOpen]; intro h0
    obtain ⟨i, -, hi⟩ := z.isPrime.prod_mem_iff.mp (show ∏ i : Fin e, mk (X 1 - C (r i) * X 0) ∈
      z.asHomogeneousIdeal.toIdeal by
      rw [← map_prod, show (∏ i : Fin e, (X 1 - C (r i) * X 0)) = H from rfl,
        show mk H = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
      exact zero_mem _)
    have hmul : mk (C (r i) * X 0) ∈ z.asHomogeneousIdeal.toIdeal := by
      rw [map_mul]; exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _ h0
    have h1 : mk (X 1) ∈ z.asHomogeneousIdeal.toIdeal := by
      simpa [map_sub] using z.asHomogeneousIdeal.toIdeal.add_mem hi hmul
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (I.iSup_basicOpen_eq_top.symm ▸ Opens.mem_top z)
    fin_cases l <;> [exact hl h0; exact hl h1]
  let ePoly : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K := (MvPolynomial.finSuccEquiv K 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))
  let pX : Polynomial K := Polynomial.X; let pC := (Polynomial.C : K →+* Polynomial K)
  let h : Polynomial K := ∏ i : Fin e, (pX - pC (r i))
  have hdehom : ePoly (TauCeti.dehomogenize 0 H) = h := by
    simp only [H, separableBinaryForm, map_prod, map_sub, map_mul, h]
    refine Finset.prod_congr rfl fun i _ ↦ by
      rw [show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl, TauCeti.dehomogenize_X,
        TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
        show ePoly (X 0) = pX by simp [ePoly, pX, MvPolynomial.finSuccEquiv_X_zero],
        show ePoly (C (r i)) = pC (r i) by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl, map_one, mul_one]
  let eQuot : MvPolynomial (Fin 1) K ⧸ Ideal.span {TauCeti.dehomogenize 0 H} ≃+*
      Polynomial K ⧸ Ideal.span {h} := Ideal.quotientEquiv _ (Ideal.span {h}) ePoly.toRingEquiv
    (by rw [Ideal.map_span, Set.image_singleton]
        exact congrArg (fun p ↦ Ideal.span {p}) hdehom.symm)
  let hHomeo : hypersurfaceSection (𝟙 (projSpace K 1)) H hH ≃ₜ
      PrimeSpectrum (Polynomial K ⧸ Ideal.span {h}) :=
    TopCat.homeoOfIso <| Scheme.forgetToTop.mapIso
      (asIso (pullback.snd (𝟙 (projSpace K 1)) (projectiveHypersurface.ι hH)) ≪≫
      (Scheme.topIso _).symm ≪≫ eqToIso (congrArg Scheme.Opens.toScheme hU0_top.symm) ≪≫
      Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading 0) one_pos ≪≫
      Scheme.Spec.mapIso
        (projectiveHypersurface.chartAwayAlgEquiv hH 0).symm.toRingEquiv.toCommRingCatIso.op ≪≫
      Scheme.Spec.mapIso eQuot.symm.toCommRingCatIso.op)
  let q := Ideal.Quotient.mk (Ideal.span {h})
  let M (i : Fin e) : Ideal (Polynomial K) := Ideal.span {pX - pC (r i)}
  have hM (i : Fin e) : (M i).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C (r i))
  have hker (i : Fin e) : RingHom.ker q ≤ M i := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let P (i : Fin e) : PrimeSpectrum (Polynomial K ⧸ Ideal.span {h}) :=
    ⟨(M i).map q, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker i)⟩
  have hcm (i : Fin e) : (P i).asIdeal.comap q = M i :=
    (Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective (M i)).trans
      (sup_eq_left.mpr (hker i))
  have hmem (i j : Fin e) : pX - pC (r i) ∈ M j ↔ i = j :=
    ⟨fun h ↦ hr <| by
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h
      have hev := congrArg (Polynomial.eval (r j)) hg
      simp only [pX, pC, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, sub_self, zero_mul, sub_eq_zero] at hev; exact hev.symm,
     fun h ↦ h ▸ Ideal.subset_span rfl⟩
  have hinj : Function.Injective P := fun i j hij ↦
    (hmem i j).mp (by rw [← hcm j, ← hij, hcm i]; exact Ideal.subset_span rfl)
  have hsurj : Function.Surjective P := fun Q ↦ by
    obtain ⟨i, -, hi⟩ := (Q.isPrime.comap q).prod_mem_iff.mp (show h ∈ Q.asIdeal.comap q by
      change q h ∈ Q.asIdeal; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
      exact zero_mem _)
    exact ⟨i, PrimeSpectrum.ext (by rw [show (P i).asIdeal = (M i).map q from rfl,
      (hM i).eq_of_le (Q.isPrime.comap q).ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        hi)), Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective])⟩
  refine ⟨by rw [Nat.card_congr (hHomeo.toEquiv.trans (Equiv.ofBijective P ⟨hinj, hsurj⟩).symm),
    Nat.card_fin], fun hpre ↦ ?_⟩
  have hpre' : PreconnectedSpace (PrimeSpectrum (Polynomial K ⧸ Ideal.span {h})) :=
    preconnectedSpace_iff_univ.mpr (by
      rw [← hHomeo.range_coe, ← Set.image_univ]
      exact hpre.isPreconnected_univ.image hHomeo hHomeo.continuous.continuousOn)
  let z0 : Fin e := ⟨0, by omega⟩; let f0 := q (pX - pC (r z0))
  let g0 := q (∏ j ∈ Finset.univ.erase z0, (pX - pC (r j)))
  have hnotU (i : Fin e) (hi : i ≠ z0) : P i ∈ (PrimeSpectrum.basicOpen f0 : Set _) := fun h ↦
    hi ((hmem z0 i).mp (by rwa [← hcm i])).symm
  have hnotV : P z0 ∈ (PrimeSpectrum.basicOpen g0 : Set _) := fun h ↦ by
    obtain ⟨j, hj, hmj⟩ := (hM z0).isPrime.prod_mem_iff.mp (show _ ∈ M z0 by rwa [← hcm z0])
    exact (Finset.mem_erase.mp hj).1 ((hmem j z0).mp hmj)
  obtain ⟨Q, -, hQU, hQV⟩ := hpre'.isPreconnected_univ _ _ (PrimeSpectrum.basicOpen f0).isOpen
    (PrimeSpectrum.basicOpen g0).isOpen (fun Q _ ↦ by
      obtain ⟨i, rfl⟩ := hsurj Q; exact if hi : i = z0 then Or.inr (hi ▸ hnotV)
        else Or.inl (hnotU i hi)) ⟨P ⟨1, by omega⟩, trivial, hnotU _ (by simp [z0])⟩
    ⟨P z0, trivial, hnotV⟩
  exact Q.isPrime.mul_notMem hQU hQV (by
    rw [← map_mul, Finset.mul_prod_erase Finset.univ (fun j ↦ pX - pC (r j)) (Finset.mem_univ z0),
      show q h = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
    exact zero_mem _)

/-- Concrete closed ground sharpness on `ℙ¹` over `AlgebraicClosure ℚ` (`X₁² - X₀²`). -/
theorem not_preconnectedSpace_projLine_quadric_section :
    let Ω := AlgebraicClosure ℚ; let r : Fin 2 → Ω := ![1, -1]
    let H := separableBinaryForm r; let hH := isHomogeneous_separableBinaryForm r
    Nat.card (hypersurfaceSection (𝟙 (projSpace Ω 1)) H hH) = 2 ∧
      ¬ PreconnectedSpace (hypersurfaceSection (𝟙 (projSpace Ω 1)) H hH) :=
  not_preconnectedSpace_projLine_separableBinaryForm (K := AlgebraicClosure ℚ) le_rfl
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij)
end PaperLib.AlgebraicGeometry.Cohomology.Etale
