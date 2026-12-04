module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.SmoothSite

import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Reduced Closed Complements and Elementary Distinguished Squares

This module defines the reduced closed complement $(X \setminus j(U))_{\mathrm{red}}$ of an open
immersion `j : U ⟶ X`, constructs the induced map on reduced complements for any Cartesian square
with an open immersion leg, characterizes when that map is an isomorphism via complement bijection
and residue-field isomorphisms, and develops elementary distinguished (Nisnevich) squares on
`Scheme.{u}` and `SmoothOver S`.

## Main declarations

- `AlgebraicGeometry.closedComplementIdeal`, `AlgebraicGeometry.reducedClosedComplement`,
  `AlgebraicGeometry.reducedClosedComplementι`, `AlgebraicGeometry.range_reducedClosedComplementι`:
  vanishing ideal sheaf and reduced closed complement of an open immersion.
- `AlgebraicGeometry.isOpenImmersion_snd_of_isPullback`,
  `AlgebraicGeometry.range_snd_of_isPullback`, `AlgebraicGeometry.reducedComplementMap`,
  `AlgebraicGeometry.reducedComplementMap_ι`, `AlgebraicGeometry.isPullback_reducedComplementMap`,
  `AlgebraicGeometry.isIso_reducedComplementMap_iff`: functoriality, pullback stability, and
  point-set / residue-field isomorphism criterion on reduced complements.
- `AlgebraicGeometry.IsElementaryDistinguishedSquare`,
  `AlgebraicGeometry.isElementaryDistinguishedSquare_iff_bijOn`,
  `AlgebraicGeometry.isNisnevichCovering_of_isElementaryDistinguishedSquare`,
  `AlgebraicGeometry.isElementaryDistinguishedSquare_of_isOpenImmersion`,
  `AlgebraicGeometry.SmoothOver.IsElementaryDistinguishedSquare`,
  `AlgebraicGeometry.SmoothOver.isNisnevichCovering_of_distinguishedSquare`: elementary
  distinguished squares in `Scheme.{u}` and `SmoothOver S`.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace
  AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

section DistinguishedSquares

private lemma isPurelyInseparable_residueFieldMap_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    [IsIso (f.residueFieldMap x)] : (f.residueFieldMap x).hom.IsPurelyInseparable := by
  algebraize [(f.residueFieldMap x).hom]
  have hbij : Function.Bijective (algebraMap (Y.residueField (f x)) (X.residueField x)) :=
    ConcreteCategory.bijective_of_isIso (f.residueFieldMap x)
  rw [RingHom.IsPurelyInseparable, isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
  intro σ₁ σ₂; ext a; obtain ⟨b, rfl⟩ := hbij.2 a; rw [AlgHom.commutes, AlgHom.commutes]

private lemma isReduced_of_smooth_of_isReduced {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] [IsReduced Y] : IsReduced X := by
  let 𝒰Y := Y.affineOpenCover
  let 𝒰 := 𝒰Y.openCover.pullback₁ f
  refine @IsReduced.of_openCover X 𝒰 fun i ↦ ?_
  have hYred : IsReduced (Spec (𝒰Y.X i)) :=
    @isReduced_of_isOpenImmersion _ _ (𝒰Y.f i) (𝒰Y.map_prop i) ‹_›
  have : _root_.IsReduced (𝒰Y.X i) := (affine_isReduced_iff (𝒰Y.X i)).mp hYred
  have : _root_.IsReduced Γ(Spec (𝒰Y.X i), ⊤) :=
    isReduced_of_injective (Scheme.ΓSpecIso (𝒰Y.X i)).hom.hom
      (Scheme.ΓSpecIso (𝒰Y.X i)).commRingCatIsoToRingEquiv.injective
  let 𝒰V := (𝒰.X i).affineOpenCover
  refine @IsReduced.of_openCover (𝒰.X i) 𝒰V.openCover fun j ↦ ?_
  let g : Spec (𝒰V.X j) ⟶ Spec (𝒰Y.X i) := 𝒰V.f j ≫ pullback.snd f (𝒰Y.f i)
  have : IsOpenImmersion (𝒰V.f j) := 𝒰V.map_prop j
  have h_snd : Smooth (pullback.snd f (𝒰Y.f i)) := inferInstance
  have hg : Smooth g := MorphismProperty.comp_mem @Smooth _ _ inferInstance h_snd
  let _ : Algebra Γ(Spec (𝒰Y.X i), ⊤) Γ(Spec (𝒰V.X j), ⊤) := g.appTop.hom.toAlgebra
  have : Algebra.Smooth Γ(Spec (𝒰Y.X i), ⊤) Γ(Spec (𝒰V.X j), ⊤) :=
    (HasRingHomProperty.appTop @Smooth g hg).toAlgebra
  have : _root_.IsReduced Γ(Spec (𝒰V.X j), ⊤) :=
    TauCeti.isReduced_of_smooth Γ(Spec (𝒰Y.X i), ⊤) Γ(Spec (𝒰V.X j), ⊤)
  exact isReduced_of_isAffine_isReduced (Spec (𝒰V.X j))

/-- The vanishing ideal sheaf of `(Set.range j)ᶜ` for an open immersion `j : U ⟶ X`. -/
def closedComplementIdeal {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩

/-- Definitional expansion of `closedComplementIdeal j` as the vanishing ideal sheaf of
`(Set.range j)ᶜ`. -/
theorem closedComplementIdeal_def {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    closedComplementIdeal j = Scheme.IdealSheafData.vanishingIdeal
      ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩ := rfl

/-- `(closedComplementIdeal j).subscheme` is a reduced scheme. -/
instance instIsReducedSubschemeClosedComplementIdeal {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : IsReduced (closedComplementIdeal j).subscheme := by
  dsimp [closedComplementIdeal]; infer_instance

/-- The reduced induced closed subscheme $(X \setminus j(U))_{\mathrm{red}}$ on the complement of
an open immersion `j : U ⟶ X`. -/
def reducedClosedComplement {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] : Scheme.{u} :=
  (closedComplementIdeal j).subscheme

/-- Definitional expansion of `reducedClosedComplement j` as
`(closedComplementIdeal j).subscheme`. -/
theorem reducedClosedComplement_def {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    reducedClosedComplement j = (closedComplementIdeal j).subscheme := rfl

/-- The canonical closed immersion $(X \setminus j(U))_{\mathrm{red}} \hookrightarrow X$. -/
def reducedClosedComplementι {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    reducedClosedComplement j ⟶ X := (closedComplementIdeal j).subschemeι

/-- Definitional expansion of `reducedClosedComplementι j` as
`(closedComplementIdeal j).subschemeι`. -/
theorem reducedClosedComplementι_def {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    reducedClosedComplementι j = (closedComplementIdeal j).subschemeι := rfl

/-- `reducedClosedComplementι j` is a closed immersion of schemes. -/
instance instIsClosedImmersionReducedClosedComplementι {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : IsClosedImmersion (reducedClosedComplementι j) :=
  inferInstanceAs (IsClosedImmersion (closedComplementIdeal j).subschemeι)

/-- `reducedClosedComplement j` is a reduced scheme. -/
instance instIsReducedReducedClosedComplement {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : IsReduced (reducedClosedComplement j) :=
  inferInstanceAs (IsReduced (closedComplementIdeal j).subscheme)

/-- The set-theoretic range of `reducedClosedComplementι j` is the complement `(Set.range j)ᶜ`. -/
@[simp, grind =]
theorem range_reducedClosedComplementι {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Set.range (reducedClosedComplementι j) = (Set.range j)ᶜ := by
  change Set.range (closedComplementIdeal j).subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- In a Cartesian square `(r, q, j, p)` with `IsOpenImmersion j`, `q` is an open immersion. -/
theorem isOpenImmersion_snd_of_isPullback {W U V X : Scheme.{u}}
    {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    [IsOpenImmersion j] (h : IsPullback r q j p) : IsOpenImmersion q :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h ‹_›

/-- In any Cartesian square `(r, q, j, p)` of schemes, `Set.range q = p ⁻¹' Set.range j`. -/
theorem range_snd_of_isPullback {W U V X : Scheme.{u}}
    {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsPullback r q j p) : Set.range q = p ⁻¹' Set.range j := by
  ext v; simp only [Set.mem_range, Set.mem_preimage]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨r w, by rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h.w]⟩,
    fun ⟨u, huv⟩ ↦ ?_⟩
  obtain ⟨z, _, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback u v huv
  exact ⟨h.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd, hz₂]⟩

/-- For a Cartesian square `(r, q, j, p)` with `IsOpenImmersion j`, the induced scheme morphism
$(V \setminus q(W))_{\mathrm{red}} \to (X \setminus j(U))_{\mathrm{red}}$ on reduced complements. -/
def reducedComplementMap {W U V X : Scheme.{u}} (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X)
    [IsOpenImmersion j] (h : IsPullback r q j p) :
    have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
    reducedClosedComplement q ⟶ reducedClosedComplement j :=
  have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
  IsClosedImmersion.lift (reducedClosedComplementι j) (reducedClosedComplementι q ≫ p) <| by
    have hker : (reducedClosedComplementι j).ker = closedComplementIdeal j :=
      (closedComplementIdeal j).ker_subschemeι
    rw [hker]
    refine Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ ?_
    rintro _ ⟨z, rfl⟩
    have hz : reducedClosedComplementι q z ∈ (Set.range q)ᶜ :=
      (range_reducedClosedComplementι q) ▸ ⟨z, rfl⟩
    rwa [range_snd_of_isPullback h, Set.mem_compl_iff, Set.mem_preimage] at hz

/-- `reducedComplementMap r q j p h` commutes with the closed immersions of the reduced closed
complements and `p`. -/
@[reassoc (attr := simp)]
theorem reducedComplementMap_ι {W U V X : Scheme.{u}} (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X)
    (p : V ⟶ X) [IsOpenImmersion j] (h : IsPullback r q j p) :
    have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
    reducedComplementMap r q j p h ≫ reducedClosedComplementι j =
      reducedClosedComplementι q ≫ p := by
  have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
  exact IsClosedImmersion.lift_fac _ _ _

/-- When `p : V ⟶ X` is étale and `(r, q, j, p)` is Cartesian with `IsOpenImmersion j`, the square
relating `(V \ q(W))_red` and `(X \ j(U))_red` is itself a pullback square. -/
theorem isPullback_reducedComplementMap {W U V X : Scheme.{u}}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X)
    [IsOpenImmersion j] [Etale p] (h : IsPullback r q j p) :
    have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
    IsPullback (reducedClosedComplementι q) (reducedComplementMap r q j p h)
      p (reducedClosedComplementι j) := by
  have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
  refine isPullback_of_isClosedImmersion _ _ _ _ (reducedComplementMap_ι r q j p h).symm ?_
  have hker_j : (reducedClosedComplementι j).ker = closedComplementIdeal j :=
    (closedComplementIdeal j).ker_subschemeι
  have hker_q : (reducedClosedComplementι q).ker = closedComplementIdeal q :=
    (closedComplementIdeal q).ker_subschemeι
  rw [hker_j, hker_q]
  have : IsReduced (pullback p (closedComplementIdeal j).subschemeι) :=
    isReduced_of_smooth_of_isReduced (pullback.snd p (closedComplementIdeal j).subschemeι)
  have hred : IsReduced ((closedComplementIdeal j).comap p).subscheme :=
    isReduced_of_isOpenImmersion ((closedComplementIdeal j).comapIso p).hom
  have hrad := (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq
    ((closedComplementIdeal j).comap p)).mp hred
  rw [← Scheme.IdealSheafData.vanishingIdeal_support] at hrad
  rw [← hrad, Scheme.IdealSheafData.support_comap]
  congr 1; ext v
  simp only [Closeds.coe_preimage, Set.mem_preimage, closedComplementIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
    Set.mem_compl_iff, range_snd_of_isPullback h]

/-- **Point-set and residue-field characterization of the reduced complement isomorphism.**
For a Cartesian square `(r, q, j, p)` with `IsOpenImmersion j` and `Etale p`, the induced morphism
`reducedComplementMap r q j p h : (V \ q(W))_red ⟶ (X \ j(U))_red` is an isomorphism of schemes if
and only if `p` maps `(Set.range q)ᶜ` bijectively onto `(Set.range j)ᶜ` and induces residue-field
isomorphisms `κ(p(v)) ≅ κ(v)` at all `v ∈ V` with `p v ∉ Set.range j`. -/
theorem isIso_reducedComplementMap_iff {W U V X : Scheme.{u}}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X)
    [IsOpenImmersion j] [Etale p] (h : IsPullback r q j p) :
    (have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
     IsIso (reducedComplementMap r q j p h)) ↔
      Set.BijOn p (Set.range q)ᶜ (Set.range j)ᶜ ∧
        ∀ v : V, p v ∉ Set.range j → IsIso (p.residueFieldMap v) := by
  have : IsOpenImmersion q := isOpenImmersion_snd_of_isPullback h
  let f := reducedComplementMap r q j p h
  have hfac : f ≫ reducedClosedComplementι j = reducedClosedComplementι q ≫ p :=
    reducedComplementMap_ι r q j p h
  have : Etale f :=
    MorphismProperty.of_isPullback (P := @Etale) (isPullback_reducedComplementMap r q j p h) ‹_›
  have hrange_q := range_reducedClosedComplementι q
  have hrange_j := range_reducedClosedComplementι j
  have hinj_q : Function.Injective (reducedClosedComplementι q) :=
    (reducedClosedComplementι q).isClosedEmbedding.injective
  have hinj_j : Function.Injective (reducedClosedComplementι j) :=
    (reducedClosedComplementι j).isClosedEmbedding.injective
  have hiso_closed_j (z) : IsIso ((reducedClosedComplementι j).residueFieldMap z) :=
    @Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks _ _ (reducedClosedComplementι j)
      (inferInstance : IsClosedImmersion (reducedClosedComplementι j)).toSurjectiveOnStalks z
  refine ⟨fun hiso ↦ ⟨⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hpv ↦ ?_, fun x hx ↦ ?_⟩, fun v hv ↦ ?_⟩,
    fun ⟨hbij, hres⟩ ↦ ?_⟩
  · rwa [range_snd_of_isPullback h, Set.mem_compl_iff, Set.mem_preimage] at hv
  · rw [← hrange_q] at hv₁ hv₂; obtain ⟨z₁, rfl⟩ := hv₁; obtain ⟨z₂, rfl⟩ := hv₂
    have hfj : (f ≫ reducedClosedComplementι j) z₁ = (f ≫ reducedClosedComplementι j) z₂ := by
      rw [hfac]; exact hpv
    exact congrArg _ ((Scheme.homeoOfIso (asIso f)).bijective.1 (hinj_j hfj))
  · rw [← hrange_j] at hx; obtain ⟨z, rfl⟩ := hx
    refine ⟨reducedClosedComplementι q (inv f z), ?_, ?_⟩
    · rw [← hrange_q]; exact ⟨inv f z, rfl⟩
    · change (reducedClosedComplementι q ≫ p) (inv f z) = reducedClosedComplementι j z
      rw [← hfac]; change reducedClosedComplementι j ((inv f ≫ f) z) = _; rw [IsIso.inv_hom_id]; rfl
  · have hvq : v ∈ Set.range (reducedClosedComplementι q) := by
      rwa [hrange_q, range_snd_of_isPullback h, Set.mem_compl_iff, Set.mem_preimage]
    obtain ⟨z, rfl⟩ := hvq
    have hiso_fj : IsIso ((f ≫ reducedClosedComplementι j).residueFieldMap z) := by
      rw [Scheme.residueFieldMap_comp]; exact IsIso.comp_isIso' (hiso_closed_j (f z)) inferInstance
    have : IsIso ((reducedClosedComplementι q ≫ p).residueFieldMap z) := hfac ▸ hiso_fj
    exact Scheme.Hom.isIso_residueFieldMap_of_comp (reducedClosedComplementι q) p z
  · have : Surjective f := ⟨fun z ↦ by
      have hz : reducedClosedComplementι j z ∈ (Set.range j)ᶜ := by rw [← hrange_j]; exact ⟨z, rfl⟩
      obtain ⟨v, hvq, hpv⟩ := hbij.surjOn hz
      rw [← hrange_q] at hvq; obtain ⟨w, rfl⟩ := hvq
      exact ⟨w, hinj_j (by change (f ≫ reducedClosedComplementι j) w = _; rw [hfac]; exact hpv)⟩⟩
    have h_inj_f : Function.Injective f := fun w₁ w₂ hw ↦ by
      have hw1 : reducedClosedComplementι q w₁ ∈ (Set.range q)ᶜ := by
        rw [← hrange_q]; exact ⟨w₁, rfl⟩
      have hw2 : reducedClosedComplementι q w₂ ∈ (Set.range q)ᶜ := by
        rw [← hrange_q]; exact ⟨w₂, rfl⟩
      refine hinj_q (hbij.injOn hw1 hw2 ?_)
      change (reducedClosedComplementι q ≫ p) w₁ = (reducedClosedComplementι q ≫ p) w₂
      rw [← hfac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw]
    have h_insep_f (w) : (f.residueFieldMap w).hom.IsPurelyInseparable := by
      have hw' : reducedClosedComplementι q w ∈ (Set.range q)ᶜ := by
        rw [← hrange_q]; exact ⟨w, rfl⟩
      have hwq : p (reducedClosedComplementι q w) ∉ Set.range j := by
        rwa [range_snd_of_isPullback h, Set.mem_compl_iff, Set.mem_preimage] at hw'
      have hiso_q : IsIso ((reducedClosedComplementι q).residueFieldMap w) :=
        @Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks _ _ (reducedClosedComplementι q)
          (inferInstance : IsClosedImmersion (reducedClosedComplementι q)).toSurjectiveOnStalks w
      have hiso_comp : IsIso ((reducedClosedComplementι q ≫ p).residueFieldMap w) := by
        rw [Scheme.residueFieldMap_comp]; exact IsIso.comp_isIso' (hres _ hwq) hiso_q
      have hiso_fcomp : IsIso ((f ≫ reducedClosedComplementι j).residueFieldMap w) :=
        hfac.symm ▸ hiso_comp
      have : IsIso (f.residueFieldMap w) := by
        rw [Scheme.residueFieldMap_comp] at hiso_fcomp
        exact @IsIso.of_isIso_comp_left _ _ _ _ _
          ((reducedClosedComplementι j).residueFieldMap (f w)) (f.residueFieldMap w)
          (hiso_closed_j (f w)) hiso_fcomp
      exact isPurelyInseparable_residueFieldMap_of_isIso f w
    have : UniversallyInjective f :=
      ((tfae_universallyInjective f).out 3 1
        (a := Function.Injective f ∧ ∀ w, (f.residueFieldMap w).hom.IsPurelyInseparable)
        (b := UniversallyInjective f)).mp ⟨h_inj_f, h_insep_f⟩
    exact isIso_of_etale_of_universallyInjective_of_surjective f

/-- An **elementary distinguished (Nisnevich) square** in `Scheme.{u}` is a Cartesian square
`r ≫ j = q ≫ p` where `j : U ⟶ X` is an open immersion, `p : V ⟶ X` is étale, and the induced
morphism `reducedComplementMap : (V \ q(W))_red ⟶ (X \ j(U))_red` on reduced closed complements is
an isomorphism of schemes. -/
structure IsElementaryDistinguishedSquare {W U V X : Scheme.{u}}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X) : Prop where
  /-- `j : U ⟶ X` is an open immersion. -/
  isOpenImmersion_j : IsOpenImmersion j := by infer_instance
  /-- `p : V ⟶ X` is an étale morphism. -/
  etale_p : Etale p := by infer_instance
  /-- The square `r ≫ j = q ≫ p` is Cartesian. -/
  isPullback : IsPullback r q j p
  /-- `p` restricts to an isomorphism on the reduced closed complements. -/
  isIso_reducedComplementMap :
    have := isOpenImmersion_j
    have := isOpenImmersion_snd_of_isPullback isPullback
    IsIso (reducedComplementMap r q j p isPullback)

/-- Point-set and residue-field equivalence for `IsElementaryDistinguishedSquare`. -/
theorem isElementaryDistinguishedSquare_iff_bijOn {W U V X : Scheme.{u}}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X) :
    IsElementaryDistinguishedSquare r q j p ↔
      IsOpenImmersion j ∧ Etale p ∧ IsPullback r q j p ∧
        Set.BijOn p (Set.range q)ᶜ (Set.range j)ᶜ ∧
        ∀ v : V, p v ∉ Set.range j → IsIso (p.residueFieldMap v) := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hp, hpb, hbij, hres⟩ ↦
    ⟨hj, hp, hpb, (isIso_reducedComplementMap_iff r q j p hpb).mpr ⟨hbij, hres⟩⟩⟩
  have := h.isOpenImmersion_j; have := h.etale_p
  obtain ⟨hbij, hres⟩ :=
    (isIso_reducedComplementMap_iff r q j p h.isPullback).mp h.isIso_reducedComplementMap
  exact ⟨‹_›, ‹_›, h.isPullback, hbij, hres⟩

/-- Every elementary distinguished square `(r, q, j, p)` defines a two-arrow Nisnevich covering
`{j : U ⟶ X, p : V ⟶ X}` indexed by `Bool` (`false ↦ j`, `true ↦ p`). -/
theorem isNisnevichCovering_of_isElementaryDistinguishedSquare {W U V X : Scheme.{u}}
    {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare r q j p) :
    IsNisnevichCovering (ι := Bool) (X := fun b ↦ Bool.rec U V b) (fun b ↦ Bool.rec j p b) := by
  obtain ⟨hj, hp, _, hbij, hres⟩ := (isElementaryDistinguishedSquare_iff_bijOn r q j p).mp h
  refine ⟨fun b ↦ by cases b <;> dsimp <;> infer_instance, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx; exact ⟨false, u, rfl, inferInstance⟩
  · obtain ⟨v, _, rfl⟩ := hbij.surjOn hx; exact ⟨true, v, rfl, hres v hx⟩

/-- **Zariski distinguished square constructor.** Any Cartesian square of open immersions
`j : U ⟶ X` and `p : V ⟶ X` whose open images cover `X` (`j.opensRange ⊔ p.opensRange = ⊤`) is an
elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_of_isOpenImmersion {W U V X : Scheme.{u}}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion p]
    (hpb : IsPullback r q j p) (hcov : j.opensRange ⊔ p.opensRange = ⊤) :
    IsElementaryDistinguishedSquare r q j p := by
  rw [isElementaryDistinguishedSquare_iff_bijOn]
  have hunion : Set.range j ∪ Set.range p = Set.univ := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      ← TopologicalSpace.Opens.coe_sup, hcov, TopologicalSpace.Opens.coe_top]
  refine ⟨‹_›, inferInstance, hpb, ⟨fun v hv ↦ ?_,
    fun _ _ _ _ hpv ↦ p.isOpenEmbedding.injective hpv, fun x hx ↦ ?_⟩, fun _ _ ↦ inferInstance⟩
  · rwa [range_snd_of_isPullback hpb, Set.mem_compl_iff, Set.mem_preimage] at hv
  · obtain ⟨v, rfl⟩ := (hunion.symm ▸ Set.mem_univ x).resolve_left hx
    exact ⟨v, by rwa [range_snd_of_isPullback hpb, Set.mem_compl_iff, Set.mem_preimage], rfl⟩

namespace SmoothOver

/-- An **elementary distinguished square** in `SmoothOver S` is a square whose underlying scheme
morphisms form an elementary distinguished square. -/
def IsElementaryDistinguishedSquare {S : Scheme.{u}} {W U V X : SmoothOver S}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X) : Prop :=
  AlgebraicGeometry.IsElementaryDistinguishedSquare
    ((forgetToScheme S).map r) ((forgetToScheme S).map q)
    ((forgetToScheme S).map j) ((forgetToScheme S).map p)

/-- A square in `SmoothOver S` is an elementary distinguished square if and only if its image under
`SmoothOver.forgetToScheme S` is an elementary distinguished square of schemes. -/
@[grind =]
theorem isElementaryDistinguishedSquare_iff {S : Scheme.{u}} {W U V X : SmoothOver S}
    {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X} :
    IsElementaryDistinguishedSquare r q j p ↔
      AlgebraicGeometry.IsElementaryDistinguishedSquare
        ((forgetToScheme S).map r) ((forgetToScheme S).map q)
        ((forgetToScheme S).map j) ((forgetToScheme S).map p) := Iff.rfl

/-- Every elementary distinguished square in `SmoothOver S` yields a two-arrow Nisnevich covering
in `SmoothOver S`. -/
theorem isNisnevichCovering_of_distinguishedSquare {S : Scheme.{u}}
    {W U V X : SmoothOver S} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare r q j p) :
    IsNisnevichCovering (U := fun b : Bool ↦ Bool.rec U V b)
      (fun b ↦ Bool.rec j p b) := by
  have hcov := AlgebraicGeometry.isNisnevichCovering_of_isElementaryDistinguishedSquare h
  refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
  · cases b
    · exact hcov.etale false
    · exact hcov.etale true
  · obtain ⟨b, y, hy, hiso⟩ := hcov.exists_isIso x
    cases b
    · exact ⟨false, y, hy, hiso⟩
    · exact ⟨true, y, hy, hiso⟩

end SmoothOver

end DistinguishedSquares

end AlgebraicGeometry
