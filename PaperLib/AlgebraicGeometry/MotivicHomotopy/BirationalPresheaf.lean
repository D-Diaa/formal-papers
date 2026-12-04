module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.SmoothSite

import Mathlib.AlgebraicGeometry.Birational.RationalMap
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Birational Presheaves, Elementary $\mathbb{A}^1$-Invariance, and Nisnevich Sheaf Property

This module develops dense open immersions and birational presheaves on the smooth Nisnevich site
$\mathrm{Sm}_S$ (`AlgebraicGeometry.SmoothOver S`), proving Asok--Morel's elementary
$\mathbb{A}^1$-invariance theorem (inverting dense open immersions forces $\mathbb{A}^1$-homotopy
invariance), generic-point sections of Nisnevich coverings over a field, and the Nisnevich sheaf
criterion for birational presheaves.

## Main declarations

- `AlgebraicGeometry.SmoothOver.IsDenseOpenImmersion`,
  `AlgebraicGeometry.SmoothOver.denseOpenImmersions`: dense open immersions in $\mathrm{Sm}_S$
  and their closure under identities, composition, isomorphisms, base change along universally open
  (in particular \'etale and smooth) morphisms, binary products, and $\mathbb{G}_{m,S}
  \hookrightarrow \mathbb{A}^1_S$.
- `AlgebraicGeometry.SmoothOver.IsBirationalPresheaf`,
  `AlgebraicGeometry.SmoothOver.isA1Invariant_of_denseOpen_bijective`,
  `AlgebraicGeometry.SmoothOver.IsBirationalPresheaf.isA1Invariant`: birational presheaves on
  $\mathrm{Sm}_S$ and the elementary proof that inverting dense open immersions forces
  $\mathbb{A}^1$-homotopy invariance.
- `AlgebraicGeometry.SmoothOver.exists_denseOpenImmersion_section_of_isNisnevichCovering`,
  `AlgebraicGeometry.SmoothOver.isSheaf_of_isBirationalPresheaf`: generic-point sections of
  Nisnevich coverings over a field and the Nisnevich sheaf property of birational presheaves.
- `AlgebraicGeometry.SmoothOver.isBirationalPresheaf_constPUnit`,
  `AlgebraicGeometry.SmoothOver.not_isBirationalPresheaf_yoneda_affineLine_rat`: positive and
  negative witnesses over $\mathbb{Q}$.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
  TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.SmoothOver

/-! ### 1. Dense Open Immersions in `SmoothOver S` -/

section DenseOpenImmersion

variable {S : Scheme.{u}}

/-- A morphism `j : U ⟶ X` in `SmoothOver S` is a dense open immersion if its underlying morphism
of schemes is an open immersion with dense topological range. -/
def IsDenseOpenImmersion {U X : SmoothOver S} (j : U ⟶ X) : Prop :=
  IsOpenImmersion ((forgetToScheme S).map j) ∧ Dense (Set.range ((forgetToScheme S).map j))

/-- Definitional expansion of `SmoothOver.IsDenseOpenImmersion`. -/
theorem isDenseOpenImmersion_def {U X : SmoothOver S} (j : U ⟶ X) :
    IsDenseOpenImmersion j ↔
      IsOpenImmersion ((forgetToScheme S).map j) ∧
        Dense (Set.range ((forgetToScheme S).map j)) := Iff.rfl

/-- Characterization of dense open immersions in `SmoothOver S`. -/
@[grind =]
theorem isDenseOpenImmersion_iff {U X : SmoothOver S} {j : U ⟶ X} :
    IsDenseOpenImmersion j ↔
      IsOpenImmersion ((forgetToScheme S).map j) ∧
        Dense (Set.range ((forgetToScheme S).map j)) := Iff.rfl

/-- The morphism property of dense open immersions in `SmoothOver S`. -/
def denseOpenImmersions (S : Scheme.{u}) : MorphismProperty (SmoothOver S) :=
  fun _ _ j ↦ IsDenseOpenImmersion j

/-- Definitional expansion of `SmoothOver.denseOpenImmersions`. -/
theorem denseOpenImmersions_def (S : Scheme.{u}) :
    denseOpenImmersions S = fun _ _ j ↦ IsDenseOpenImmersion j := rfl

/-- Membership in `denseOpenImmersions S` is equivalent to `IsDenseOpenImmersion`. -/
@[simp, grind =]
theorem denseOpenImmersions_iff {U X : SmoothOver S} {j : U ⟶ X} :
    denseOpenImmersions S j ↔ IsDenseOpenImmersion j := Iff.rfl

/-- Every isomorphism in `SmoothOver S` is a dense open immersion. -/
theorem isDenseOpenImmersion_of_isIso {U X : SmoothOver S} (j : U ⟶ X) [IsIso j] :
    IsDenseOpenImmersion j := by
  refine ⟨inferInstance, ?_⟩
  have hrange : Set.range ((forgetToScheme S).map j) = Set.univ :=
    Set.range_eq_univ.mpr fun x ↦ ⟨inv ((forgetToScheme S).map j) x, by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  rw [hrange]; exact dense_univ

/-- Every identity morphism in `SmoothOver S` is a dense open immersion. -/
@[simp]
theorem isDenseOpenImmersion_id (X : SmoothOver S) : IsDenseOpenImmersion (𝟙 X) :=
  isDenseOpenImmersion_of_isIso (𝟙 X)

/-- Dense open immersions in `SmoothOver S` are closed under composition. -/
theorem isDenseOpenImmersion_comp {W U X : SmoothOver S} {j₁ : W ⟶ U} {j₂ : U ⟶ X}
    (h₁ : IsDenseOpenImmersion j₁) (h₂ : IsDenseOpenImmersion j₂) :
    IsDenseOpenImmersion (j₁ ≫ j₂) := by
  have : IsOpenImmersion ((forgetToScheme S).map j₁) := h₁.1
  have : IsOpenImmersion ((forgetToScheme S).map j₂) := h₂.1
  refine ⟨by rw [(forgetToScheme S).map_comp]; infer_instance, ?_⟩
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨_, hxV, ⟨u, rfl⟩⟩ := dense_iff_inter_open.mp h₂.2 V hV hVne
  obtain ⟨_, huV, ⟨w, rfl⟩⟩ := dense_iff_inter_open.mp h₁.2 _
    (hV.preimage ((forgetToScheme S).map j₂).continuous) ⟨u, hxV⟩
  exact ⟨((forgetToScheme S).map (j₁ ≫ j₂)) w,
    by rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_apply]; exact huV, ⟨w, rfl⟩⟩

/-- `denseOpenImmersions S` contains all identity morphisms. -/
instance instContainsIdentitiesDenseOpenImmersions (S : Scheme.{u}) :
    (denseOpenImmersions S).ContainsIdentities where
  id_mem := isDenseOpenImmersion_id

/-- `denseOpenImmersions S` is closed under composition. -/
instance instIsStableUnderCompositionDenseOpenImmersions (S : Scheme.{u}) :
    (denseOpenImmersions S).IsStableUnderComposition where
  comp_mem _ _ h₁ h₂ := isDenseOpenImmersion_comp h₁ h₂

/-- `denseOpenImmersions S` is a multiplicative morphism property. -/
instance instIsMultiplicativeDenseOpenImmersions (S : Scheme.{u}) :
    (denseOpenImmersions S).IsMultiplicative where

/-- `denseOpenImmersions S` respects isomorphisms on both sides. -/
instance instRespectsIsoDenseOpenImmersions (S : Scheme.{u}) :
    (denseOpenImmersions S).RespectsIso where
  precomp _ _ _ h := isDenseOpenImmersion_comp (isDenseOpenImmersion_of_isIso _) h
  postcomp _ _ _ h := isDenseOpenImmersion_comp h (isDenseOpenImmersion_of_isIso _)

private lemma range_eq_preimage_of_isPullback_isOpenImmersion {W U Y X : Scheme.{u}}
    {q : W ⟶ U} {j' : W ⟶ Y} {j : U ⟶ X} {p : Y ⟶ X}
    (hpb : IsPullback q j' j p) [IsOpenImmersion j] :
    Set.range j' = p ⁻¹' Set.range j := by
  ext y
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨q w, by rw [← hw, ← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]⟩,
    fun ⟨u, hu⟩ ↦ ?_⟩
  let φ : Spec (Y.residueField y) ⟶ U :=
    Spec.map (inv (j.residueFieldMap u) ≫ (X.residueFieldCongr hu).hom ≫ p.residueFieldMap y) ≫
      U.fromSpecResidueField u
  have hφ : φ ≫ j = Y.fromSpecResidueField y ≫ p := by
    dsimp only [φ]
    rw [Category.assoc, ← j.SpecMap_residueFieldMap_fromSpecResidueField u,
      ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, Spec.map_comp_assoc,
      X.residueFieldCongr_fromSpecResidueField hu, p.SpecMap_residueFieldMap_fromSpecResidueField y]
  let lift : Spec (Y.residueField y) ⟶ W := hpb.lift φ (Y.fromSpecResidueField y) hφ
  let ξ : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
  exact ⟨lift ξ, by rw [← Scheme.Hom.comp_apply, hpb.lift_snd, Scheme.fromSpecResidueField_apply]⟩

/-- Pulling back a dense open immersion along a morphism whose underlying scheme map is universally
open yields a dense open immersion. -/
theorem isDenseOpenImmersion_of_isPullback_universallyOpen {W U Y X : SmoothOver S}
    {q : W ⟶ U} {j' : W ⟶ Y} {j : U ⟶ X} {p : Y ⟶ X}
    (hpb : IsPullback q j' j p) (hj : IsDenseOpenImmersion j)
    [UniversallyOpen ((forgetToScheme S).map p)] :
    IsDenseOpenImmersion j' := by
  have : IsOpenImmersion ((forgetToScheme S).map j) := hj.1
  have : IsOpenImmersion ((forget S).map j).left := hj.1
  have : Etale ((forget S).map j).left := inferInstance
  have : Smooth ((forget S).map j).left := SmoothOfRelativeDimension.smooth 0 _
  let _ := createsPullbackOfSmoothLeft j p
  have : PreservesLimit (cospan j p) (forgetToScheme S) := by
    rw [forgetToScheme_def]; exact Limits.comp_preservesLimit (forget S) (Over.forget S)
  have hpbS := Functor.map_isPullback (forgetToScheme S) hpb
  refine ⟨MorphismProperty.of_isPullback hpbS hj.1, ?_⟩
  rw [range_eq_preimage_of_isPullback_isOpenImmersion hpbS, dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨_, ⟨y, hyV, rfl⟩, hx⟩ :=
    dense_iff_inter_open.mp hj.2 _ (((forgetToScheme S).map p).isOpenMap V hV) (hVne.image _)
  exact ⟨y, hyV, hx⟩

/-- Pulling back a dense open immersion along an \'etale morphism in `SmoothOver S` yields a dense
open immersion. -/
theorem isDenseOpenImmersion_of_isPullback_etale {W U Y X : SmoothOver S}
    {q : W ⟶ U} {j' : W ⟶ Y} {j : U ⟶ X} {p : Y ⟶ X}
    (hpb : IsPullback q j' j p) (hj : IsDenseOpenImmersion j)
    [Etale ((forgetToScheme S).map p)] :
    IsDenseOpenImmersion j' :=
  isDenseOpenImmersion_of_isPullback_universallyOpen hpb hj

/-- Pulling back a dense open immersion along a smooth morphism in `SmoothOver S` yields a dense
open immersion. -/
theorem isDenseOpenImmersion_of_isPullback_smooth {W U Y X : SmoothOver S}
    {q : W ⟶ U} {j' : W ⟶ Y} {j : U ⟶ X} {p : Y ⟶ X}
    (hpb : IsPullback q j' j p) (hj : IsDenseOpenImmersion j)
    [Smooth ((forgetToScheme S).map p)] :
    IsDenseOpenImmersion j' :=
  isDenseOpenImmersion_of_isPullback_universallyOpen hpb hj

private lemma isPullback_prod_forget (X Y : SmoothOver S) :
    IsPullback ((forgetToScheme S).map (Limits.prod.fst : X ⨯ Y ⟶ X))
      ((forgetToScheme S).map (Limits.prod.snd : X ⨯ Y ⟶ Y))
      ((forget S).obj X).hom ((forget S).obj Y).hom := by
  let _ := createsBinaryProduct X Y
  let c : BinaryFan ((forget S).obj X) ((forget S).obj Y) :=
    BinaryFan.mk ((forget S).map (Limits.prod.fst : X ⨯ Y ⟶ X))
      ((forget S).map (Limits.prod.snd : X ⨯ Y ⟶ Y))
  have hlim' : IsLimit ((Cone.postcompose (diagramIsoPair (pair X Y ⋙ forget S)).hom).obj
      ((forget S).mapCone (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) Limits.prod.snd))) :=
    (IsLimit.postcomposeHomEquiv (diagramIsoPair (pair X Y ⋙ forget S)) _).symm
      (isLimitOfPreserves (forget S) (prodIsProd X Y))
  exact Over.isPullback_of_binaryFan_isLimit c (IsLimit.ofIsoLimit hlim'
    (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [c])))

private lemma isPullback_prod_map_id_right {U X Y : SmoothOver S} (j : U ⟶ X) :
    IsPullback (Limits.prod.fst : U ⨯ Y ⟶ U) (Limits.prod.map j (𝟙 Y)) j
      (Limits.prod.fst : X ⨯ Y ⟶ X) :=
  IsPullback.of_isLimit (c := PullbackCone.mk Limits.prod.fst (Limits.prod.map j (𝟙 Y)) (by simp))
    <| PullbackCone.IsLimit.mk _ (fun s ↦ Limits.prod.lift s.fst (s.snd ≫ Limits.prod.snd))
      (fun _ ↦ by simp) (fun s ↦ by ext <;> simp [s.condition])
      (fun _ _ h₁ h₂ ↦ by ext <;> [simpa using h₁; simpa using congrArg (· ≫ Limits.prod.snd) h₂])

private lemma isPullback_prod_map_id_left {X U Y : SmoothOver S} (j : U ⟶ Y) :
    IsPullback (Limits.prod.snd : X ⨯ U ⟶ U) (Limits.prod.map (𝟙 X) j) j
      (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
  IsPullback.of_isLimit (c := PullbackCone.mk Limits.prod.snd (Limits.prod.map (𝟙 X) j) (by simp))
    <| PullbackCone.IsLimit.mk _ (fun s ↦ Limits.prod.lift (s.snd ≫ Limits.prod.fst) s.fst)
      (fun _ ↦ by simp) (fun s ↦ by ext <;> simp [s.condition])
      (fun _ _ h₁ h₂ ↦ by ext <;> [simpa using congrArg (· ≫ Limits.prod.fst) h₂; simpa using h₁])

/-- The binary product of two dense open immersions in `SmoothOver S` is a dense open immersion. -/
theorem isDenseOpenImmersion_prod_map {U₁ X₁ U₂ X₂ : SmoothOver S}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂}
    (h₁ : IsDenseOpenImmersion j₁) (h₂ : IsDenseOpenImmersion j₂) :
    IsDenseOpenImmersion (Limits.prod.map j₁ j₂) := by
  have heq : Limits.prod.map j₁ j₂ =
      Limits.prod.map j₁ (𝟙 U₂) ≫ Limits.prod.map (𝟙 X₁) j₂ := by ext <;> simp
  rw [heq]
  have : Smooth ((forgetToScheme S).map (Limits.prod.fst : X₁ ⨯ U₂ ⟶ X₁)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_forget X₁ U₂).flip
      (instSmoothHom S U₂)
  have : Smooth ((forgetToScheme S).map (Limits.prod.snd : X₁ ⨯ X₂ ⟶ X₂)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_forget X₁ X₂)
      (instSmoothHom S X₁)
  exact isDenseOpenImmersion_comp
    (isDenseOpenImmersion_of_isPullback_smooth (isPullback_prod_map_id_right j₁) h₁)
    (isDenseOpenImmersion_of_isPullback_smooth (isPullback_prod_map_id_left j₂) h₂)

private lemma dense_basicOpen_mvPolynomial_X (R : Type u) [CommRing R] :
    Dense (((Spec (.of (MvPolynomial PUnit.{u + 1} R))).basicOpen
        ((Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit)) :
      (Spec (.of (MvPolynomial PUnit.{u + 1} R))).Opens) :
      Set (Spec (.of (MvPolynomial PUnit.{u + 1} R)))) := by
  rw [basicOpen_eq_of_affine]
  change Dense (PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R) :
    Set (PrimeSpectrum (MvPolynomial PUnit.{u + 1} R)))
  rw [dense_iff_inter_open]
  intro V hV ⟨p, hpV⟩
  obtain ⟨_, ⟨f, rfl⟩, hfp, hfV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpV hV
  have hf_not_nil : ¬ IsNilpotent f := fun ⟨n, hn⟩ ↦
    hfp (p.isPrime.mem_of_pow_mem n (by rw [hn]; exact p.asIdeal.zero_mem))
  have hxf_not_nil : ¬ IsNilpotent (MvPolynomial.X PUnit.unit * f) := fun ⟨n, hn⟩ ↦
    hf_not_nil ⟨n, (MvPolynomial.isRegular_X_pow (R := R) (n := PUnit.unit) n).left
      (by simpa [mul_pow, mul_zero] using hn)⟩
  have hne : ((PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit * f) :
      Set (PrimeSpectrum (MvPolynomial PUnit.{u + 1} R)))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hxf_not_nil
    change MvPolynomial.X PUnit.unit * f ∈ nilradical (MvPolynomial PUnit.{u + 1} R)
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    by_contra hmem
    have hq : (⟨J, hJ⟩ : PrimeSpectrum _) ∈
        (PrimeSpectrum.basicOpen (MvPolynomial.X PUnit.unit * f) : Set _) := hmem
    rw [hempty] at hq; exact hq
  obtain ⟨q, hq⟩ := hne
  rw [PrimeSpectrum.basicOpen_mul] at hq
  exact ⟨q, hfV hq.2, hq.1⟩

/-- The canonical open immersion $\mathbb{G}_{m,S} \hookrightarrow \mathbb{A}^1_S$ is a dense open
immersion in `SmoothOver S` over any base scheme $S$. -/
theorem isDenseOpenImmersion_multiplicativeGroupι (S : Scheme.{u}) :
    IsDenseOpenImmersion (multiplicativeGroupι S) := by
  change IsOpenImmersion ((𝔸(PUnit.{u + 1}; S)).basicOpen
      (AffineSpace.coord S PUnit.unit)).ι ∧
    Dense (Set.range ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι)
  refine ⟨inferInstance, ?_⟩
  rw [Scheme.Opens.range_ι, dense_iff_inter_open]
  intro V hV ⟨x, hxV⟩
  let s : S := (𝔸(PUnit.{u + 1}; S) ↘ S) x
  let i := S.affineCover.idx s
  let g : S.affineCover.X i ⟶ S := S.affineCover.f i
  obtain ⟨t, ht⟩ := S.affineCover.covers s
  let m := AffineSpace.map PUnit.{u + 1} g
  let e := AffineSpace.isoOfIsAffine PUnit.{u + 1} (S.affineCover.X i)
  let f := e.inv ≫ m
  have hx_mem : x ∈ Set.range f := by
    have hxm : x ∈ Set.range m := by
      rw [range_eq_preimage_of_isPullback_isOpenImmersion
        (AffineSpace.isPullback_map (n := PUnit.{u + 1}) g).flip]
      exact ⟨t, ht⟩
    obtain ⟨w, hw⟩ := hxm
    refine ⟨e.hom w, ?_⟩
    rw [← hw]
    change (e.inv ≫ m) (e.hom w) = m w
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, e.hom_inv_id, Category.id_comp]
  obtain ⟨y, hy⟩ := hx_mem
  obtain ⟨q, hqV, hqX⟩ := dense_iff_inter_open.mp
    (dense_basicOpen_mvPolynomial_X Γ(S.affineCover.X i, ⊤)) (f ⁻¹' V) (hV.preimage f.continuous)
    ⟨y, by rw [Set.mem_preimage, hy]; exact hxV⟩
  refine ⟨f q, hqV, ?_⟩
  have hcoord : f.appTop (AffineSpace.coord S PUnit.unit) =
      (Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit) := by
    dsimp only [f]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    exact AffineSpace.isoOfIsAffine_inv_appTop_coord _ PUnit.unit
  have hmem : q ∈ f ⁻¹ᵁ (𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit) := by
    rw [Scheme.preimage_basicOpen_top, hcoord]; exact hqX
  exact hmem

end DenseOpenImmersion

/-! ### 2. Birational Presheaves and Elementary $\mathbb{A}^1$-Invariance -/

section BirationalPresheaf

variable {S : Scheme.{u}}

/-- A presheaf of types `F : (SmoothOver S)ᵒᵖ ⥤ Type v` is a birational presheaf if it maps every
dense open immersion to a bijection and sends every finite pairwise disjoint open cover of an
object `X : SmoothOver S` to a bijection onto the product of sections over the pieces. -/
def IsBirationalPresheaf (F : (SmoothOver S)ᵒᵖ ⥤ Type v) : Prop :=
  (∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X), IsDenseOpenImmersion j → Function.Bijective (F.map j.op)) ∧
  (∀ (X : SmoothOver S) (n : ℕ) (U : Fin n → SmoothOver S) (j : ∀ i, U i ⟶ X),
    (∀ i, IsOpenImmersion ((forgetToScheme S).map (j i))) →
    (Pairwise fun i₁ i₂ ↦ Disjoint (Set.range ((forgetToScheme S).map (j i₁)))
      (Set.range ((forgetToScheme S).map (j i₂)))) →
    (⋃ i, Set.range ((forgetToScheme S).map (j i))) = Set.univ →
    Function.Bijective (fun (s : F.obj (op X)) (i : Fin n) ↦ F.map (j i).op s))

/-- Definitional expansion of `SmoothOver.IsBirationalPresheaf`. -/
theorem isBirationalPresheaf_def (F : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    IsBirationalPresheaf F ↔
      (∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X),
        IsDenseOpenImmersion j → Function.Bijective (F.map j.op)) ∧
      (∀ (X : SmoothOver S) (n : ℕ) (U : Fin n → SmoothOver S) (j : ∀ i, U i ⟶ X),
        (∀ i, IsOpenImmersion ((forgetToScheme S).map (j i))) →
        (Pairwise fun i₁ i₂ ↦ Disjoint (Set.range ((forgetToScheme S).map (j i₁)))
          (Set.range ((forgetToScheme S).map (j i₂)))) →
        (⋃ i, Set.range ((forgetToScheme S).map (j i))) = Set.univ →
        Function.Bijective (fun (s : F.obj (op X)) (i : Fin n) ↦ F.map (j i).op s)) := Iff.rfl

/-- Characterization of birational presheaves on `SmoothOver S`. -/
@[grind =]
theorem isBirationalPresheaf_iff {F : (SmoothOver S)ᵒᵖ ⥤ Type v} :
    IsBirationalPresheaf F ↔
      (∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X),
        IsDenseOpenImmersion j → Function.Bijective (F.map j.op)) ∧
      (∀ (X : SmoothOver S) (n : ℕ) (U : Fin n → SmoothOver S) (j : ∀ i, U i ⟶ X),
        (∀ i, IsOpenImmersion ((forgetToScheme S).map (j i))) →
        (Pairwise fun i₁ i₂ ↦ Disjoint (Set.range ((forgetToScheme S).map (j i₁)))
          (Set.range ((forgetToScheme S).map (j i₂)))) →
        (⋃ i, Set.range ((forgetToScheme S).map (j i))) = Set.univ →
        Function.Bijective (fun (s : F.obj (op X)) (i : Fin n) ↦ F.map (j i).op s)) := Iff.rfl

/-- A birational presheaf restricts bijectively along any dense open immersion. -/
theorem IsBirationalPresheaf.bijective_of_isDenseOpenImmersion {F : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (hF : IsBirationalPresheaf F) {U X : SmoothOver S} (j : U ⟶ X)
    (hj : IsDenseOpenImmersion j) : Function.Bijective (F.map j.op) :=
  hF.1 j hj

/-- A birational presheaf maps any finite pairwise disjoint open cover indexed by an arbitrary
finite type to a bijection onto the product of sections. -/
theorem IsBirationalPresheaf.bijective_of_finite_disjoint_open_cover
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} (hF : IsBirationalPresheaf F)
    (X : SmoothOver S) {ι : Type*} [Finite ι] (U : ι → SmoothOver S) (j : ∀ i, U i ⟶ X)
    (hopen : ∀ i, IsOpenImmersion ((forgetToScheme S).map (j i)))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (Set.range ((forgetToScheme S).map (j i₁)))
      (Set.range ((forgetToScheme S).map (j i₂))))
    (hcov : (⋃ i, Set.range ((forgetToScheme S).map (j i))) = Set.univ) :
    Function.Bijective (fun (s : F.obj (op X)) (i : ι) ↦ F.map (j i).op s) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hbij := hF.2 X n (fun k ↦ U (e.symm k)) (fun k ↦ j (e.symm k))
    (fun k ↦ hopen (e.symm k))
    (fun k₁ k₂ hk ↦ hdisj (fun h ↦ hk (e.symm.injective h)))
    (by
      rw [← hcov]; ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by rwa [e.symm_apply_apply]⟩⟩)
  refine ⟨fun s₁ s₂ hs ↦ hbij.1 (funext fun k ↦ congrFun hs (e.symm k)), fun g ↦ ?_⟩
  obtain ⟨s, hs⟩ := hbij.2 (fun k ↦ g (e.symm k))
  refine ⟨s, funext fun i ↦ ?_⟩
  have h := congrFun hs (e i); dsimp only at h
  have hi : e.symm (e i) = i := e.symm_apply_apply i
  exact hi ▸ h

private def toAffineLine {Y : SmoothOver S}
    (a : Γ((forgetToScheme S).obj Y, ⊤)) : Y ⟶ affineLine S :=
  homMk (AffineSpace.homOfVector ((forget S).obj Y).hom (fun _ ↦ a))
    (AffineSpace.homOfVector_over _ _)

private lemma toAffineLine_appTop_coord {Y : SmoothOver S}
    (a : Γ((forgetToScheme S).obj Y, ⊤)) :
    ((forgetToScheme S).map (toAffineLine a)).appTop (AffineSpace.coord S PUnit.unit) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private lemma toAffineLine_ext {Y : SmoothOver S} {f g : Y ⟶ affineLine S}
    (h : ((forgetToScheme S).map f).appTop (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map g).appTop (AffineSpace.coord S PUnit.unit)) : f = g := by
  apply (forget S).map_injective; apply Over.OverMorphism.ext; apply AffineSpace.hom_ext
  · exact (Over.w ((forget S).map f)).trans (Over.w ((forget S).map g)).symm
  · rintro ⟨⟩; exact h

private lemma comp_toAffineLine {Z Y : SmoothOver S} (f : Z ⟶ Y)
    (a : Γ((forgetToScheme S).obj Y, ⊤)) :
    f ≫ toAffineLine a = toAffineLine (((forgetToScheme S).map f).appTop a) := by
  apply toAffineLine_ext
  have h1 : ((forgetToScheme S).map (f ≫ toAffineLine a)).appTop
      (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map f).appTop
        (((forgetToScheme S).map (toAffineLine a)).appTop (AffineSpace.coord S PUnit.unit)) := by
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_appTop]; rfl
  rw [h1, toAffineLine_appTop_coord, toAffineLine_appTop_coord]

private lemma isUnit_multiplicativeGroup_coord (S : Scheme.{u}) :
    IsUnit (((forgetToScheme S).map (multiplicativeGroupι S)).appTop
      (AffineSpace.coord S PUnit.unit)) := by
  let A := 𝔸(PUnit.{u + 1}; S)
  let t : Γ(A, ⊤) := AffineSpace.coord S PUnit.unit
  let U : A.Opens := A.basicOpen t
  change IsUnit (A.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) (y := ⊤) le_top).op t)
  have hle : U.ι ''ᵁ ⊤ ≤ U := U.ι_image_top.le
  have hfac : (homOfLE (x := U.ι ''ᵁ ⊤) (y := ⊤) le_top).op =
      (homOfLE (x := U) (y := ⊤) le_top).op ≫ (homOfLE hle).op := rfl
  rw [hfac, A.presheaf.map_comp, CommRingCat.comp_apply]
  exact (RingedSpace.isUnit_res_basicOpen A.toRingedSpace t).map
    (A.presheaf.map (homOfLE hle).op).hom

/-- **Asok--Morel Elementary $\mathbb{A}^1$-Invariance Theorem.** If a presheaf
`F : (SmoothOver S)ᵒᵖ ⥤ Type v` sends every dense open immersion in `SmoothOver S` to a
bijection, then `F` is $\mathbb{A}^1$-homotopy invariant: for every `X : SmoothOver S`, the
projection `X ⨯ affineLine S ⟶ X` induces a bijection `F(X) ≃ F(X ⨯ 𝔸¹_S)`. -/
theorem isA1Invariant_of_denseOpen_bijective (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (hF : ∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X),
      IsDenseOpenImmersion j → Function.Bijective (F.map j.op))
    (X : SmoothOver S) :
    Function.Bijective (F.map (Limits.prod.fst : X ⨯ affineLine S ⟶ X).op) := by
  let A1 := affineLine S; let Gm := multiplicativeGroup S; let ιGm := multiplicativeGroupι S
  let t : Γ((forgetToScheme S).obj A1, ⊤) := AffineSpace.coord S PUnit.unit
  let E : SmoothOver S := (X ⨯ A1) ⨯ A1; let W : SmoothOver S := (X ⨯ A1) ⨯ Gm
  let j : W ⟶ E := Limits.prod.map (𝟙 (X ⨯ A1)) ιGm
  have hj : IsDenseOpenImmersion j :=
    isDenseOpenImmersion_prod_map (isDenseOpenImmersion_id _)
      (isDenseOpenImmersion_multiplicativeGroupι S)
  let xE := ((forgetToScheme S).map (Limits.prod.fst ≫ Limits.prod.snd : E ⟶ A1)).appTop t
  let yE := ((forgetToScheme S).map (Limits.prod.snd : E ⟶ A1)).appTop t
  let xW := ((forgetToScheme S).map (Limits.prod.fst ≫ Limits.prod.snd : W ⟶ A1)).appTop t
  let yW := ((forgetToScheme S).map (Limits.prod.snd ≫ ιGm : W ⟶ A1)).appTop t
  obtain ⟨uGm, huGm⟩ := isUnit_multiplicativeGroup_coord S
  let yWinv := ((forgetToScheme S).map (Limits.prod.snd : W ⟶ Gm)).appTop (uGm⁻¹ : _)
  have hyW_mul : yW * yWinv = 1 := by
    dsimp only [yW, yWinv]
    rw [(forgetToScheme S).map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← huGm,
      ← map_mul, Units.mul_inv, map_one]
  let rho : W ⟶ X ⨯ A1 :=
    Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) (toAffineLine (xW * yWinv))
  let tildeSigma : E ⟶ E :=
    Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
      (toAffineLine (xE * yE))) Limits.prod.snd
  let tildeSigmaW : W ⟶ W :=
    Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
      (toAffineLine (xW * yW))) Limits.prod.snd
  let p12 : E ⟶ X ⨯ A1 := Limits.prod.fst
  let iv0 : X ⨯ A1 ⟶ E := Limits.prod.lift (𝟙 (X ⨯ A1)) (toAffineLine 0)
  let i00 : X ⟶ E := Limits.prod.lift (Limits.prod.lift (𝟙 X) (toAffineLine 0)) (toAffineLine 0)
  let z0 : X ⟶ X ⨯ A1 := Limits.prod.lift (𝟙 X) (toAffineLine 0)
  have h1 : tildeSigmaW ≫ j = j ≫ tildeSigma := by
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext
      · simp [tildeSigmaW, tildeSigma, j]
      · simp only [Category.assoc, Limits.prod.map_fst, Category.comp_id, Limits.prod.lift_fst,
          Limits.prod.lift_snd, tildeSigmaW, tildeSigma, j]
        rw [comp_toAffineLine]; apply toAffineLine_ext
        rw [toAffineLine_appTop_coord, toAffineLine_appTop_coord, map_mul]
        dsimp only [xE, yE, xW, yW]
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← (forgetToScheme S).map_comp,
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← (forgetToScheme S).map_comp]
        simp only [Limits.prod.map_fst_assoc, Category.id_comp, Limits.prod.map_snd]
    · simp [tildeSigmaW, tildeSigma, j]
  have h2 : tildeSigmaW ≫ rho = j ≫ p12 := by
    apply Limits.prod.hom_ext
    · simp [tildeSigmaW, rho, j, p12]
    · simp only [Category.assoc, Limits.prod.lift_snd, tildeSigmaW, rho, j, p12,
        Limits.prod.map_fst, Category.comp_id]
      rw [comp_toAffineLine]; apply toAffineLine_ext; rw [toAffineLine_appTop_coord, map_mul]
      have hx : ((forgetToScheme S).map tildeSigmaW).appTop xW = xW * yW := by
        dsimp only [xW]
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← (forgetToScheme S).map_comp]
        have : tildeSigmaW ≫ Limits.prod.fst ≫ Limits.prod.snd = toAffineLine (xW * yW) := by
          simp [tildeSigmaW]
        rw [this, toAffineLine_appTop_coord]
      have hy : ((forgetToScheme S).map tildeSigmaW).appTop yWinv = yWinv := by
        dsimp only [yWinv]
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← (forgetToScheme S).map_comp]
        have : tildeSigmaW ≫ Limits.prod.snd = Limits.prod.snd := by simp [tildeSigmaW]
        rw [this]
      rw [hx, hy, mul_assoc, hyW_mul, mul_one]
  have h3 : iv0 ≫ p12 = 𝟙 (X ⨯ A1) := by simp [iv0, p12]
  have h4 : iv0 ≫ tildeSigma = Limits.prod.fst ≫ i00 := by
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext
      · simp [iv0, tildeSigma, i00]
      · simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd, iv0, tildeSigma, i00]
        rw [comp_toAffineLine, comp_toAffineLine]; apply toAffineLine_ext
        rw [toAffineLine_appTop_coord, toAffineLine_appTop_coord, map_mul, map_zero]
        have hy0 : ((forgetToScheme S).map iv0).appTop yE = 0 := by
          dsimp only [yE]
          rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← (forgetToScheme S).map_comp]
          have : iv0 ≫ Limits.prod.snd = toAffineLine 0 := by simp [iv0]
          rw [this, toAffineLine_appTop_coord]
        rw [hy0, mul_zero]
    · simp only [Category.assoc, Limits.prod.lift_snd, iv0, tildeSigma, i00]
      rw [comp_toAffineLine]; apply toAffineLine_ext
      rw [toAffineLine_appTop_coord, toAffineLine_appTop_coord, map_zero]
  have hz0 : z0 ≫ Limits.prod.fst = 𝟙 X := by simp [z0]
  have hcomp_app : ∀ {A B C : SmoothOver S} (f : A ⟶ B) (g : B ⟶ C) (x : F.obj (op C)),
      F.map f.op (F.map g.op x) = F.map (f ≫ g).op x := fun f g x ↦ by
    rw [op_comp, F.map_comp, types_comp_apply]
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_⟩
  · have h := congrArg (F.map z0.op) hab
    rw [hcomp_app, hcomp_app, hz0, op_id, F.map_id] at h; exact h
  · obtain ⟨T, hT⟩ := (hF j hj).2 (F.map rho.op s)
    have hEq : F.map tildeSigma.op T = F.map p12.op s := (hF j hj).1 <| by
      rw [hcomp_app, ← h1, ← hcomp_app, hT, hcomp_app, h2, ← hcomp_app]
    refine ⟨F.map i00.op T, ?_⟩
    rw [hcomp_app, ← h4, ← hcomp_app, hEq, hcomp_app, h3, op_id, F.map_id]; rfl

/-- Every birational presheaf on `SmoothOver S` is $\mathbb{A}^1$-homotopy invariant. -/
theorem IsBirationalPresheaf.isA1Invariant {F : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (hF : IsBirationalPresheaf F) (X : SmoothOver S) :
    Function.Bijective (F.map (Limits.prod.fst : X ⨯ affineLine S ⟶ X).op) :=
  isA1Invariant_of_denseOpen_bijective F hF.1 X

end BirationalPresheaf

/-! ### 3. Generic-Point Sections and Nisnevich Sheaf Property -/

section NisnevichSheaf

variable {k : Type u} [Field k]

private lemma isNoetherian_forgetLeft (X : SmoothOver (Spec (.of k))) :
    IsNoetherian ((forget (Spec (.of k))).obj X).left :=
  have := instLocallyOfFiniteTypeHom (Spec (.of k)) X
  have := instQuasiCompactHom (Spec (.of k)) X
  isNoetherian_of_finiteType ((forget (Spec (.of k))).obj X).hom

private lemma isRegular_forgetLeft (X : SmoothOver (Spec (.of k))) :
    IsRegular ((forget (Spec (.of k))).obj X).left :=
  have := instSmoothHom (Spec (.of k)) X
  IsRegular.of_smooth ((forget (Spec (.of k))).obj X).hom

private def compOpens (X : SmoothOver (Spec (.of k)))
    (c : ConnectedComponents ((forget (Spec (.of k))).obj X).left) :
    (((forget (Spec (.of k))).obj X).left).Opens :=
  have : IsNoetherian ((forget (Spec (.of k))).obj X).left := isNoetherian_forgetLeft X
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]; exact isOpen_connectedComponent⟩

private lemma isIntegral_compOpens (X : SmoothOver (Spec (.of k)))
    (c : ConnectedComponents ((forget (Spec (.of k))).obj X).left) :
    IsIntegral (compOpens X c).toScheme := by
  have : IsNoetherian ((forget (Spec (.of k))).obj X).left := isNoetherian_forgetLeft X
  have : IsRegular ((forget (Spec (.of k))).obj X).left := isRegular_forgetLeft X
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset : ((compOpens X (ConnectedComponents.mk x) :
      Set ((forget (Spec (.of k))).obj X).left)) = connectedComponent x :=
    connectedComponents_preimage_singleton
  have hconn : ConnectedSpace (compOpens X (ConnectedComponents.mk x)).toScheme :=
    isConnected_iff_connectedSpace.mp (hset.symm ▸ isConnected_connectedComponent)
  have hreg : IsRegular (compOpens X (ConnectedComponents.mk x)).toScheme := IsRegular.opens _
  have := hreg.toIsLocallyNoetherian
  have := hreg.isRegularLocalRing_stalk
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

private lemma exists_open_section_on_integral {C U : Scheme.{u}} [IsIntegral C]
    (p : U ⟶ C) [LocallyOfFiniteType p]
    (u : U) (hpu : p u = genericPoint C) (hiso : IsIso (p.residueFieldMap u)) :
    ∃ (V : C.Opens) (_ : Dense (V : Set C)) (s : V.toScheme ⟶ U), s ≫ p = V.ι := by
  let η : C := genericPoint C
  have hres_iso : IsIso (C.residue η) := (ConcreteCategory.isIso_iff_bijective (C.residue η)).mpr
    ⟨(C.residue η).hom.injective, IsLocalRing.residue_surjective⟩
  let φ : Spec (C.presheaf.stalk η) ⟶ U :=
    Spec.map (inv (p.residueFieldMap u) ≫ (C.residueFieldCongr hpu).hom ≫ inv (C.residue η)) ≫
      U.fromSpecResidueField u
  have hφ : φ ≫ p = C.fromSpecStalk η ≫ 𝟙 C := by
    dsimp only [φ]
    rw [Category.comp_id, Category.assoc, ← p.SpecMap_residueFieldMap_fromSpecResidueField u,
      ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, Spec.map_comp_assoc,
      C.residueFieldCongr_fromSpecResidueField hpu]
    dsimp only [Scheme.fromSpecResidueField]
    rw [← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  let pm : C.PartialMap U := Scheme.PartialMap.ofFromSpecStalk (𝟙 C) p φ hφ
  exact ⟨pm.domain, pm.dense_domain, pm.hom, by
    simpa [Category.comp_id] using Scheme.PartialMap.ofFromSpecStalk_comp (𝟙 C) p φ hφ⟩

private lemma exists_compOpens_section {X : SmoothOver (Spec (.of k))} {ι : Type*}
    {U : ι → SmoothOver (Spec (.of k))} (p : ∀ i, U i ⟶ X) (hp : IsNisnevichCovering p)
    (c : ConnectedComponents ((forget (Spec (.of k))).obj X).left) :
    ∃ (i : ι) (Vc : (((forget (Spec (.of k))).obj X).left).Opens)
      (_ : Vc ≤ compOpens X c) (_ : (Vc : Set ((forget (Spec (.of k))).obj X).left).Nonempty)
      (sc : Vc.toScheme ⟶ ((forget (Spec (.of k))).obj (U i)).left),
      sc ≫ ((forget (Spec (.of k))).map (p i)).left = Vc.ι := by
  let X₀ := ((forget (Spec (.of k))).obj X).left
  let C := (compOpens X c).toScheme
  have hInt : IsIntegral C := isIntegral_compOpens X c
  let ηC : C := genericPoint C
  obtain ⟨i, u₀, hpu₀, hiso₀⟩ := hp.exists_isIso ((compOpens X c).ι ηC)
  let U₀ := ((forget (Spec (.of k))).obj (U i)).left
  let p₀ : U₀ ⟶ X₀ := ((forget (Spec (.of k))).map (p i)).left
  let u : U₀ := u₀; have hpu : p₀ u = (compOpens X c).ι ηC := hpu₀
  have hiso : IsIso (p₀.residueFieldMap u) := hiso₀; have : Etale p₀ := hp.etale i
  let p_C : pullback p₀ (compOpens X c).ι ⟶ C := pullback.snd p₀ (compOpens X c).ι
  let f_iso : C.residueField ηC ⟶ U₀.residueField u :=
    inv ((compOpens X c).ι.residueFieldMap ηC) ≫
      (X₀.residueFieldCongr hpu.symm).hom ≫ p₀.residueFieldMap u
  have : IsIso f_iso := inferInstance
  let u_lift_map : Spec (U₀.residueField u) ⟶ pullback p₀ (compOpens X c).ι :=
    pullback.lift (U₀.fromSpecResidueField u) (Spec.map f_iso ≫ C.fromSpecResidueField ηC) (by
      dsimp only [f_iso]
      rw [Category.assoc, ← (compOpens X c).ι.SpecMap_residueFieldMap_fromSpecResidueField ηC,
        ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, Spec.map_comp_assoc,
        X₀.residueFieldCongr_fromSpecResidueField hpu.symm,
        p₀.SpecMap_residueFieldMap_fromSpecResidueField u])
  let ξu : Spec (U₀.residueField u) := IsLocalRing.closedPoint (U₀.residueField u)
  let uC := u_lift_map ξu
  have hpCu : p_C uC = ηC := by
    dsimp only [uC, p_C]
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have hfst_uC : pullback.fst p₀ (compOpens X c).ι uC = u := by
    dsimp only [uC]
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.fromSpecResidueField_apply]
  have hiso_pC : IsIso (p_C.residueFieldMap uC) := by
    have h1 : IsIso ((pullback.fst p₀ (compOpens X c).ι ≫ p₀).residueFieldMap uC) := by
      rw [Scheme.residueFieldMap_comp]
      have hfst : IsIso (p₀.residueFieldMap (pullback.fst p₀ (compOpens X c).ι uC)) :=
        hfst_uC.symm ▸ hiso
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hfst inferInstance
    have hcomp : IsIso ((p_C ≫ (compOpens X c).ι).residueFieldMap uC) := by
      rwa [show p_C ≫ (compOpens X c).ι = pullback.fst p₀ (compOpens X c).ι ≫ p₀ from
        pullback.condition.symm]
    rw [Scheme.residueFieldMap_comp] at hcomp
    have hι : IsIso (((compOpens X c).ι).residueFieldMap (p_C uC)) := hpCu.symm ▸ inferInstance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hι hcomp
  obtain ⟨W, hW_dense, sW, hsW⟩ := exists_open_section_on_integral p_C uC hpCu hiso_pC
  let Vc : X₀.Opens := (compOpens X c).ι ''ᵁ W
  let isoW : W.toScheme ≅ Vc.toScheme :=
    IsOpenImmersion.isoOfRangeEq (W.ι ≫ (compOpens X c).ι) Vc.ι (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]; rfl)
  refine ⟨i, Vc, fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2,
    by obtain ⟨w, hw⟩ := hW_dense.nonempty; exact ⟨(compOpens X c).ι w, ⟨w, hw, rfl⟩⟩,
    isoW.inv ≫ sW ≫ pullback.fst p₀ (compOpens X c).ι, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hsW]
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (W.ι ≫ (compOpens X c).ι) Vc.ι _

private lemma dense_iSup_of_compOpens (X : SmoothOver (Spec (.of k)))
    (Vc : ConnectedComponents ((forget (Spec (.of k))).obj X).left →
      (((forget (Spec (.of k))).obj X).left).Opens)
    (hVc_le : ∀ c, Vc c ≤ compOpens X c)
    (hVc_ne : ∀ c, (Vc c : Set ((forget (Spec (.of k))).obj X).left).Nonempty) :
    Dense ((⨆ c, Vc c : (((forget (Spec (.of k))).obj X).left).Opens) :
      Set ((forget (Spec (.of k))).obj X).left) := by
  rw [dense_iff_inter_open]; intro W hW ⟨x, hxW⟩
  let c := ConnectedComponents.mk x
  have : IsIntegral (compOpens X c).toScheme := isIntegral_compOpens X c
  obtain ⟨y, hy⟩ := hVc_ne c
  obtain ⟨z, -, hzW, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ _ _
    (hW.preimage (compOpens X c).ι.continuous) ((Vc c).isOpen.preimage (compOpens X c).ι.continuous)
    ⟨⟨x, rfl⟩, trivial, hxW⟩ ⟨⟨y, hVc_le c hy⟩, trivial, hy⟩
  exact ⟨(compOpens X c).ι z, hzW, Opens.mem_iSup.mpr ⟨c, hzV⟩⟩

/-- Every Nisnevich covering `p : U ⟶ X` in `SmoothOver (Spec (.of k))` admits a section over a
dense open immersion `j : V ⟶ X`. -/
theorem exists_denseOpenImmersion_section_of_isNisnevichCovering
    {U X : SmoothOver (Spec (.of k))} (p : U ⟶ X)
    (hp : IsNisnevichCovering (fun _ : PUnit.{1} ↦ p)) :
    ∃ (V : SmoothOver (Spec (.of k))) (j : V ⟶ X) (s : V ⟶ U),
      IsDenseOpenImmersion j ∧ s ≫ p = j := by
  let S := Spec (.of k)
  let X₀ := ((forget S).obj X).left; let U₀ := ((forget S).obj U).left
  let p₀ : U₀ ⟶ X₀ := ((forget S).map p).left
  have : IsNoetherian X₀ := isNoetherian_forgetLeft X
  have hsec := fun c ↦ exists_compOpens_section (fun _ : PUnit.{1} ↦ p) hp c
  choose _ Vc hVc_le hVc_ne sc hsc using hsec
  let Vopen : X₀.Opens := ⨆ c, Vc c
  have hV_dense : Dense (Vopen : Set X₀) := dense_iSup_of_compOpens X Vc hVc_le hVc_ne
  let VcInV : ConnectedComponents X₀ → Vopen.toScheme.Opens := fun c ↦ Vopen.ι ⁻¹ᵁ Vc c
  have hVcInV_cov : (⨆ c, VcInV c) = ⊤ := by
    ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨c, hc⟩ := (Opens.mem_iSup (s := Vc)).mp v.2; exact Opens.mem_iSup.mpr ⟨c, hc⟩
  let 𝒰 := Vopen.toScheme.openCoverOfIsOpenCover VcInV hVcInV_cov
  let isoC : ∀ c, (VcInV c).toScheme ≅ (Vc c).toScheme := fun c ↦
    IsOpenImmersion.isoOfRangeEq ((VcInV c).ι ≫ Vopen.ι) (Vc c).ι (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]
      ext x
      exact ⟨fun ⟨⟨_, _⟩, h, h'⟩ ↦ h' ▸ h, fun hx ↦ ⟨⟨x, Opens.mem_iSup.mpr ⟨c, hx⟩⟩, hx, rfl⟩⟩)
  let sc' : ∀ c : 𝒰.I₀, (𝒰.X c) ⟶ U₀ := fun c ↦ (isoC c).hom ≫ sc c
  have hglue : ∀ c₁ c₂ : 𝒰.I₀,
      pullback.fst (𝒰.f c₁) (𝒰.f c₂) ≫ sc' c₁ = pullback.snd (𝒰.f c₁) (𝒰.f c₂) ≫ sc' c₂ := by
    intro c₁ c₂
    by_cases h : c₁ = c₂
    · subst h; have : IsOpenImmersion (𝒰.f c₁) := 𝒰.map_prop c₁
      rw [(cancel_mono (𝒰.f c₁)).mp pullback.condition]
    · have : IsEmpty (Limits.pullback (𝒰.f c₁) (𝒰.f c₂) : Scheme.{u}) := ⟨fun z ↦ h <| by
        have hz₁ : ((𝒰.f c₁) (pullback.fst (𝒰.f c₁) (𝒰.f c₂) z)).1 ∈ compOpens X c₁ :=
          hVc_le c₁ (pullback.fst (𝒰.f c₁) (𝒰.f c₂) z).2
        have hz₂ : ((𝒰.f c₂) (pullback.snd (𝒰.f c₁) (𝒰.f c₂) z)).1 ∈ compOpens X c₂ :=
          hVc_le c₂ (pullback.snd (𝒰.f c₁) (𝒰.f c₂) z).2
        have heq : 𝒰.f c₁ (pullback.fst (𝒰.f c₁) (𝒰.f c₂) z) =
            𝒰.f c₂ (pullback.snd (𝒰.f c₁) (𝒰.f c₂) z) := by
          rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
        rw [heq] at hz₁
        exact (Set.mem_singleton_iff.mp hz₁).symm.trans (Set.mem_singleton_iff.mp hz₂)⟩
      exact isInitialOfIsEmpty.hom_ext _ _
  let s₀ : Vopen.toScheme ⟶ U₀ := 𝒰.glueMorphisms sc' hglue
  have hs₀ : s₀ ≫ p₀ = Vopen.ι := by
    apply 𝒰.hom_ext; intro c; dsimp only [s₀]
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    let c' : ConnectedComponents X₀ := c
    change ((isoC c').hom ≫ sc c') ≫ p₀ = (VcInV c').ι ≫ Vopen.ι
    rw [Category.assoc, hsc c']
    exact IsOpenImmersion.isoOfRangeEq_hom_fac ((VcInV c').ι ≫ Vopen.ι) (Vc c').ι _
  let V : SmoothOver S := openSubscheme X Vopen.ι
  let j : V ⟶ X := openSubschemeι X Vopen.ι
  let s : V ⟶ U := homMk s₀ (by
    change s₀ ≫ ((forget S).obj U).hom = Vopen.ι ≫ ((forget S).obj X).hom
    rw [← Over.w ((forget S).map p), reassoc_of% hs₀])
  refine ⟨V, j, s, ⟨by change IsOpenImmersion Vopen.ι; infer_instance,
    by change Dense (Set.range Vopen.ι); rw [Scheme.Opens.range_ι]; exact hV_dense⟩, ?_⟩
  exact (forget S).map_injective (Over.OverMorphism.ext hs₀)

/-- **Asok--Morel Nisnevich Sheaf Criterion.** Every birational presheaf on
`SmoothOver (Spec (.of k))` is a sheaf for the smooth Nisnevich Grothendieck topology. -/
theorem isSheaf_of_isBirationalPresheaf (F : (SmoothOver (Spec (.of k)))ᵒᵖ ⥤ Type v)
    (hF : IsBirationalPresheaf F) :
    Presieve.IsSheaf (smoothNisnevichTopology (Spec (.of k))) F := by
  let S := Spec (.of k)
  rw [smoothNisnevichTopology_def,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro X R hR
  obtain ⟨ι, U, p, rfl⟩ := R.exists_eq_ofArrows
  have hp : IsNisnevichCovering p := ofArrows_mem_smoothNisnevichPrecoverage_iff.mp hR
  rw [Presieve.isSheafFor_arrows_iff]; intro t hcompat
  let X₀ := ((forget S).obj X).left
  have : IsNoetherian X₀ := isNoetherian_forgetLeft X
  have : Finite (ConnectedComponents X₀) := TauCeti.finite_connectedComponents_of_noetherianSpace
  have hsec := fun c ↦ exists_compOpens_section p hp c
  choose ic Vc hVc_le hVc_ne sc hsc using hsec
  let Vopen : X₀.Opens := ⨆ c, Vc c
  have hV_dense : Dense (Vopen : Set X₀) := dense_iSup_of_compOpens X Vc hVc_le hVc_ne
  let V : SmoothOver S := openSubscheme X Vopen.ι
  let jV : V ⟶ X := openSubschemeι X Vopen.ι
  have hjV_dense : IsDenseOpenImmersion jV :=
    ⟨by change IsOpenImmersion Vopen.ι; infer_instance,
     by change Dense (Set.range Vopen.ι); rw [Scheme.Opens.range_ι]; exact hV_dense⟩
  let VcObj : ConnectedComponents X₀ → SmoothOver S := fun c ↦ openSubscheme X (Vc c).ι
  let jVc_V : ∀ c, VcObj c ⟶ V := fun c ↦ homMk (X₀.homOfLE (le_iSup Vc c)) (by
    change X₀.homOfLE (le_iSup Vc c) ≫ Vopen.ι ≫ ((forget S).obj X).hom =
      (Vc c).ι ≫ ((forget S).obj X).hom
    rw [Scheme.homOfLE_ι_assoc])
  have hjVc_V_apply : ∀ c (y : (Vc c).toScheme),
      (((forgetToScheme S).map (jVc_V c)) y : Vopen.toScheme).1 = y.1 :=
    fun c y ↦ Scheme.homOfLE_apply (le_iSup Vc c) y
  let sVc : ∀ c, VcObj c ⟶ U (ic c) := fun c ↦ homMk (sc c) (by
    change sc c ≫ ((forget S).obj (U (ic c))).hom = (Vc c).ι ≫ ((forget S).obj X).hom
    rw [← Over.w ((forget S).map (p (ic c))), reassoc_of% (hsc c)])
  have hsVc_comp : ∀ c, sVc c ≫ p (ic c) = jVc_V c ≫ jV := fun c ↦
    (forget S).map_injective <| Over.OverMorphism.ext <| by
      change sc c ≫ ((forget S).map (p (ic c))).left = X₀.homOfLE (le_iSup Vc c) ≫ Vopen.ι
      rw [hsc c, Scheme.homOfLE_ι]
  have hV_bij := hF.bijective_of_finite_disjoint_open_cover V VcObj jVc_V
    (fun c ↦ by change IsOpenImmersion (X₀.homOfLE (le_iSup Vc c)); infer_instance)
    (fun c₁ c₂ hne ↦ Set.disjoint_left.mpr fun v h1 h2 ↦ by
      rcases h1 with ⟨y₁, h1⟩; rcases h2 with ⟨y₂, h2⟩
      have h1' : y₁.1 ∈ compOpens X c₁ := hVc_le c₁ y₁.2
      have hv1 : y₁.1 = v.1 := (hjVc_V_apply c₁ y₁).symm.trans (congrArg Subtype.val h1)
      have hv2 : y₂.1 = v.1 := (hjVc_V_apply c₂ y₂).symm.trans (congrArg Subtype.val h2)
      have h2' : y₁.1 ∈ compOpens X c₂ := (hv2.trans hv1.symm) ▸ hVc_le c₂ y₂.2
      exact hne ((Set.mem_singleton_iff.mp h1').symm.trans (Set.mem_singleton_iff.mp h2')))
    (by
      ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨c, hc⟩ := (Opens.mem_iSup (s := Vc)).mp v.2
      exact ⟨c, ⟨v.1, hc⟩, Subtype.ext (hjVc_V_apply c ⟨v.1, hc⟩)⟩)
  obtain ⟨xV, hxV⟩ := hV_bij.2 (fun c ↦ F.map (sVc c).op (t (ic c)))
  obtain ⟨x, hx⟩ := (hF.1 jV hjV_dense).2 xV
  have hx_c : ∀ c, F.map (jVc_V c ≫ jV).op x = F.map (sVc c).op (t (ic c)) := fun c ↦ by
    rw [op_comp, F.map_comp, types_comp_apply, hx]; exact congrFun hxV c
  refine ⟨x, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · let Ui₀ := ((forget S).obj (U i)).left
    let pi₀ : Ui₀ ⟶ X₀ := ((forget S).map (p i)).left
    have : IsNoetherian Ui₀ := isNoetherian_forgetLeft (U i)
    have : Etale pi₀ := hp.etale i
    let Wiopen : Ui₀.Opens := pi₀ ⁻¹ᵁ Vopen
    let Wi : SmoothOver S := openSubscheme (U i) Wiopen.ι
    let jWi : Wi ⟶ U i := openSubschemeι (U i) Wiopen.ι
    have hjWi_dense : IsDenseOpenImmersion jWi :=
      ⟨by change IsOpenImmersion Wiopen.ι; infer_instance, by
        change Dense (Set.range Wiopen.ι); rw [Scheme.Opens.range_ι, dense_iff_inter_open]
        intro G hG hGne
        obtain ⟨_, ⟨u, huG, rfl⟩, hzV⟩ :=
          dense_iff_inter_open.mp hV_dense _ (pi₀.isOpenMap G hG) (hGne.image _)
        exact ⟨u, huG, hzV⟩⟩
    let WicOpen : ConnectedComponents X₀ → Ui₀.Opens := fun c ↦ pi₀ ⁻¹ᵁ Vc c
    let Wic : ConnectedComponents X₀ → SmoothOver S := fun c ↦ openSubscheme (U i) (WicOpen c).ι
    have hWic_le : ∀ c, WicOpen c ≤ Wiopen := fun c _ hu ↦ Opens.mem_iSup.mpr ⟨c, hu⟩
    let jWic : ∀ c, Wic c ⟶ Wi := fun c ↦ homMk (Ui₀.homOfLE (hWic_le c)) (by
      change Ui₀.homOfLE (hWic_le c) ≫ Wiopen.ι ≫ ((forget S).obj (U i)).hom =
        (WicOpen c).ι ≫ ((forget S).obj (U i)).hom
      rw [Scheme.homOfLE_ι_assoc])
    have hjWic_apply : ∀ c (u : (WicOpen c).toScheme),
        (((forgetToScheme S).map (jWic c)) u : Wiopen.toScheme).1 = u.1 :=
      fun c u ↦ Scheme.homOfLE_apply (hWic_le c) u
    have hW_bij := hF.bijective_of_finite_disjoint_open_cover Wi Wic jWic
      (fun c ↦ by change IsOpenImmersion (Ui₀.homOfLE (hWic_le c)); infer_instance)
      (fun c₁ c₂ hne ↦ Set.disjoint_left.mpr fun w h1 h2 ↦ by
        rcases h1 with ⟨u₁, h1⟩; rcases h2 with ⟨u₂, h2⟩
        have h1' : pi₀ u₁.1 ∈ compOpens X c₁ := hVc_le c₁ u₁.2
        have hw1 : u₁.1 = w.1 := (hjWic_apply c₁ u₁).symm.trans (congrArg Subtype.val h1)
        have hw2 : u₂.1 = w.1 := (hjWic_apply c₂ u₂).symm.trans (congrArg Subtype.val h2)
        have h2' : pi₀ u₁.1 ∈ compOpens X c₂ := (hw2.trans hw1.symm) ▸ hVc_le c₂ u₂.2
        exact hne ((Set.mem_singleton_iff.mp h1').symm.trans (Set.mem_singleton_iff.mp h2')))
      (by
        ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨c, hc⟩ := (Opens.mem_iSup (s := Vc)).mp w.2
        exact ⟨c, ⟨w.1, hc⟩, Subtype.ext (hjWic_apply c ⟨w.1, hc⟩)⟩)
    apply (hF.1 jWi hjWi_dense).1; apply hW_bij.1; funext c
    let qic : Wic c ⟶ VcObj c := homMk (pi₀ ∣_ Vc c) (by
      change (pi₀ ∣_ Vc c) ≫ (Vc c).ι ≫ ((forget S).obj X).hom =
        (WicOpen c).ι ≫ ((forget S).obj (U i)).hom
      rw [morphismRestrict_ι_assoc, Over.w ((forget S).map (p i))])
    have hsq : (jWic c ≫ jWi) ≫ p i = (qic ≫ sVc c) ≫ p (ic c) := by
      rw [Category.assoc, Category.assoc, hsVc_comp]
      apply (forget S).map_injective; apply Over.OverMorphism.ext
      simp only [Functor.map_comp, Over.comp_left]
      change Ui₀.homOfLE (hWic_le c) ≫ Wiopen.ι ≫ pi₀ =
        (pi₀ ∣_ Vc c) ≫ X₀.homOfLE (le_iSup Vc c) ≫ Vopen.ι
      rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
    have hcomp_t := hcompat i (ic c) (Wic c) (jWic c ≫ jWi) (qic ≫ sVc c) hsq
    change F.map (jWic c).op (F.map jWi.op (F.map (p i).op x)) =
      F.map (jWic c).op (F.map jWi.op (t i))
    have hL : F.map (jWic c).op (F.map jWi.op (F.map (p i).op x)) =
        F.map ((jWic c ≫ jWi) ≫ p i).op x := by simp only [op_comp, F.map_comp, types_comp_apply]
    have hR' : F.map (jWic c).op (F.map jWi.op (t i)) = F.map (jWic c ≫ jWi).op (t i) := by
      simp only [op_comp, F.map_comp, types_comp_apply]
    rw [hL, hR', hsq, Category.assoc, hsVc_comp, hcomp_t, op_comp, F.map_comp, types_comp_apply,
      hx_c c, ← types_comp_apply (F.map (sVc c).op) (F.map qic.op), ← F.map_comp, ← op_comp]
  · apply (hF.1 jV hjV_dense).1; apply hV_bij.1; funext c
    change F.map (jVc_V c).op (F.map jV.op y) = F.map (jVc_V c).op (F.map jV.op x)
    have hyc : F.map (jVc_V c).op (F.map jV.op y) = F.map (sVc c).op (t (ic c)) := by
      rw [← types_comp_apply (F.map jV.op) (F.map (jVc_V c).op), ← F.map_comp, ← op_comp,
        ← hsVc_comp c, op_comp, F.map_comp, types_comp_apply, hy (ic c)]
    rw [hyc, hx]; exact (congrFun hxV c).symm

end NisnevichSheaf

/-! ### 4. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the constant `PUnit` presheaf on `SmoothOver S` is a birational presheaf. -/
theorem isBirationalPresheaf_constPUnit (S : Scheme.{u}) :
    IsBirationalPresheaf ((Functor.const (SmoothOver S)ᵒᵖ).obj PUnit.{v + 1}) :=
  ⟨fun _ _ _ _ ↦ Function.bijective_id, fun _ _ _ _ _ _ _ ↦
    ⟨fun a b _ ↦ by cases a; cases b; rfl, fun _ ↦ ⟨PUnit.unit, funext fun _ ↦ rfl⟩⟩⟩

/-- Negative witness over `ℚ`: the representable presheaf `yoneda.obj (affineLine (Spec (.of ℚ)))`
is not a birational presheaf, because the inverse coordinate $t^{-1}$ on $\mathbb{G}_{m,\mathbb{Q}}$
does not extend to $\mathbb{A}^1_{\mathbb{Q}}$. -/
theorem not_isBirationalPresheaf_yoneda_affineLine_rat :
    ¬ IsBirationalPresheaf (yoneda.obj (affineLine (Spec (.of ℚ)))) := by
  intro hbir
  let S := Spec (.of ℚ)
  let A1 := affineLine S; let Gm := multiplicativeGroup S; let ιGm := multiplicativeGroupι S
  let t : Γ((forgetToScheme S).obj A1, ⊤) := AffineSpace.coord S PUnit.unit
  obtain ⟨uGm, huGm⟩ := isUnit_multiplicativeGroup_coord S
  let g : Gm ⟶ A1 := toAffineLine (uGm⁻¹).val
  obtain ⟨f, hf⟩ := (hbir.1 ιGm (isDenseOpenImmersion_multiplicativeGroupι S)).2 g
  let a : Γ((forgetToScheme S).obj A1, ⊤) := ((forgetToScheme S).map f).appTop t
  have hmul_Gm : ((forgetToScheme S).map ιGm).appTop (t * a) = 1 := by
    rw [map_mul, ← huGm]
    have ha : ((forgetToScheme S).map ιGm).appTop a = (uGm⁻¹).val := by
      dsimp only [a]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← (forgetToScheme S).map_comp,
        show ιGm ≫ f = g from hf, toAffineLine_appTop_coord]
    rw [ha, Units.mul_inv]
  have hA1_int : IsIntegral ((forgetToScheme S).obj A1) := by
    change IsIntegral 𝔸(PUnit.{1}; Spec (.of ℚ))
    let e := AffineSpace.SpecIso PUnit.{1} (.of ℚ)
    have : IsIntegral (Spec (.of (MvPolynomial PUnit.{1} ℚ))) :=
      (affine_isIntegral_iff (.of (MvPolynomial PUnit.{1} ℚ))).mpr inferInstance
    have : Nonempty 𝔸(PUnit.{1}; Spec (.of ℚ)) := Nonempty.map e.inv inferInstance
    exact isIntegral_of_isOpenImmersion e.hom
  have hGm_ne : Nonempty ((forgetToScheme S).obj Gm) := by
    have : Nonempty ((forgetToScheme S).obj A1) := hA1_int.nonempty
    obtain ⟨_, _, ⟨x, rfl⟩⟩ := dense_iff_inter_open.mp
      (isDenseOpenImmersion_multiplicativeGroupι S).2 Set.univ isOpen_univ Set.univ_nonempty
    exact ⟨x⟩
  have hmul_A1 : t * a = 1 := by
    let U := (𝔸(PUnit.{1}; S)).basicOpen t
    have hne' : Nonempty (U.ι ''ᵁ ⊤ : (𝔸(PUnit.{1}; S)).Opens) := by
      obtain ⟨x⟩ := hGm_ne; exact ⟨⟨U.ι x, ⟨x, trivial, rfl⟩⟩⟩
    have hinj : Function.Injective (((forgetToScheme S).map ιGm).appTop) := by
      change Function.Injective U.ι.appTop
      rw [Scheme.Opens.ι_appTop]
      exact map_injective_of_isIntegral 𝔸(PUnit.{1}; S) (homOfLE le_top)
    exact hinj (by rw [hmul_Gm, map_one])
  let z0 : base S ⟶ A1 := toAffineLine 0
  have h01 : (0 : Γ(Spec (.of ℚ), ⊤)) = 1 := by
    have h := congrArg (((forgetToScheme S).map z0).appTop) hmul_A1
    rw [map_mul, map_one, toAffineLine_appTop_coord, zero_mul] at h; exact h
  have hQ : (0 : ℚ) = 1 := by
    have h := congrArg (Scheme.ΓSpecIso (.of ℚ)).hom.hom h01
    rw [map_zero, map_one] at h; exact h
  exact zero_ne_one hQ

end Witnesses

end AlgebraicGeometry.SmoothOver
