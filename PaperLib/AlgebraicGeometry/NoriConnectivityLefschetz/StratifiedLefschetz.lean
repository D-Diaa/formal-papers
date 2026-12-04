module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.Topology.Sheaves.SupportedCohomology

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Relative Blowup Twist Ampleness, Supported Localization, and Stratified Lefschetz Theory

When a variety `Y` or a hypersurface section acquires singularities, passing to a projective
resolution or blowup `μ : Z ⟶ Y` introduces exceptional divisors, while topological Lefschetz
arguments pass to smooth complements `Y \ T` and stratified homology sequences. This module
establishes unconditional scheme-theoretic relative ampleness and uniform twist ampleness along
compositions of morphisms, projective bundles, and finite-type blowups, together with supported
cohomology localization and Goresky–MacPherson / Borel–Moore stratified Lefschetz consequences:

* a Picard class `a ∈ Pic(Y)` is `f`-ample (`LineBundleClass.IsRelativelyAmple f a`) if its
  pullback to `f ⁻¹ᵁ U` is ample for every affine open `U ⊆ S`; relative ampleness implies
  quasi-compactness of `f`, agrees with absolute ampleness over an affine base, holds for every
  pulled-back class along an affine morphism (since every Picard class on an affine scheme is
  ample), and is closed under products, positive powers, globally generated twists, precomposition
  with affine morphisms, and base restriction to open subschemes;
* for any quasi-separated morphism `μ : Z ⟶ Y`, ample class `b ∈ Pic(Y)`, and `μ`-ample class
  `m ∈ Pic(Z)`, there exists `a₀ ≥ 1` such that `m * (pullback μ b) ^ a` is ample on `Z` for all
  `a ≥ a₀`; in particular `[𝒪(1)]` is relatively ample on every finite-type projective bundle
  `ℙ_Y(E) ⟶ Y` and finite-type blowup `Bl_I(Y) ⟶ Y`, making `[𝒪_{Bl_I(Y)}(1)] * (π^* b) ^ a`
  ample for all sufficiently large `a`;
* on any topological space `X`, vanishing of cohomology with closed supports `H_S^n(W, F)` and
  `H_S^{n+1}(W, F)` makes restriction `H^n(W, F) →+ H^n(W \ S, F)` bijective, surjectivity of
  restriction plus `H^{n+1}(W, F) = 0` forces `H_S^{n+1}(W, F) = 0`, and vanishing of
  `H_S^m(W \ T, F)` makes support enlargement `H_T^{m+1}(W, F) →+ H_S^{m+1}(W, F)` injective;
* Borel–Moore exactness along closed immersions `T ↪ Y` combined with Goresky–MacPherson complement
  Lefschetz connectivity and Poincaré–Lefschetz duality forces vanishing of open Borel–Moore
  homology `H^{\mathrm{BM}}_{2m+1}(Y \ T) = 0`, injectivity of fundamental-class pushforward
  `H_{2m}(T) →+ H_{2m}(Y)`, and `R`-linear independence of pushed-forward component bases, while
  complete-intersection section Lefschetz connectivity gives sub-middle rigidity below degree `d`
  and is sharp in middle degree `2r = d = 2 ≤ N = 3` (modeled by the two rulings of a smooth
  quadric surface in `ℙ³`).

## Main declarations

* `LineBundleClass.IsRelativelyAmple`, `LineBundleClass.isAmple_of_isAffine`,
  `LineBundleClass.IsRelativelyAmple.quasiCompact`,
  `LineBundleClass.isRelativelyAmple_iff_isAmple_of_isAffine`,
  `LineBundleClass.IsRelativelyAmple.pullback_of_isAffineHom`:
  relative ampleness on `Pic(Y)` and affine/open permanence laws.
* `LineBundleClass.IsRelativelyAmple.exists_forall_ge_mul_pullback_pow_isAmple`,
  `Scheme.isRelativelyAmple_projectiveBundleTwistingSheaf_one`,
  `Scheme.IdealSheafData.isRelativelyAmple_blowup_twistingSheaf_one`,
  `Scheme.IdealSheafData.exists_forall_ge_blowup_twist_isAmple`:
  uniform twist ampleness over an ample base, projective bundles, and finite-type blowups.
* `CategoryTheory.Sheaf.bijective_cohomologyPresheaf_map_of_subsingleton_supportedH`,
  `CategoryTheory.Sheaf.cohomologyPresheafMapAddEquivOfSubsingletonSupportedH`,
  `CategoryTheory.Sheaf.subsingleton_supportedH_succ_of_surjective`,
  `CategoryTheory.Sheaf.supportedHMap_succ_injective_of_subsingleton`:
  supported sheaf cohomology localization and nested-support injectivity.
* `AlgebraicGeometry.IsBorelMooreExact`, `AlgebraicGeometry.HasComplementLefschetz`,
  `AlgebraicGeometry.HasSectionLefschetz`,
  `AlgebraicGeometry.subsingleton_hypBM_of_hasComplementLefschetz`,
  `AlgebraicGeometry.injective_pushforward_of_hasComplementLefschetz`,
  `AlgebraicGeometry.linearIndependent_pushforward_basis`,
  `AlgebraicGeometry.ker_eq_bot_of_hasSectionLefschetz`,
  `AlgebraicGeometry.eq_of_pushforward_eq_of_two_mul_lt`,
  `AlgebraicGeometry.exists_quadric_middle_dimension_sharpness`:
  stratified Borel–Moore / Goresky–MacPherson Lefschetz consequences and middle-dimension sharpness.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

/-! ### Relatively ample Picard classes and permanence properties -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

section RelativeAmpleness

variable {Z Y S : Scheme.{u}}

/-- A Picard class `a ∈ Pic(Y)` is **relatively ample** along a morphism of schemes `f : Y ⟶ S`
(or `f`-ample) if for every affine open subscheme `U ⊆ S`, the restricted Picard class
`LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a` is ample on the open subscheme `f ⁻¹ᵁ U.1`. -/
def IsRelativelyAmple (f : Y ⟶ S) (a : LineBundleClass Y) : Prop :=
  ∀ U : S.affineOpens, (LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a).IsAmple

/-- Definitional expansion of `LineBundleClass.IsRelativelyAmple`. -/
theorem isRelativelyAmple_def (f : Y ⟶ S) (a : LineBundleClass Y) :
    a.IsRelativelyAmple f =
      ∀ U : S.affineOpens, (LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a).IsAmple := by rfl

/-- Unpacking characterization of `LineBundleClass.IsRelativelyAmple`. -/
@[grind =]
theorem isRelativelyAmple_iff {f : Y ⟶ S} {a : LineBundleClass Y} :
    a.IsRelativelyAmple f ↔
      ∀ U : S.affineOpens, (LineBundleClass.pullback (f ⁻¹ᵁ U.1).ι a).IsAmple := Iff.rfl

/-- Any morphism `f : Y ⟶ S` carrying an `f`-ample Picard class `a ∈ Pic(Y)` is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) : QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun U hU ↦
    isCompact_iff_compactSpace.mpr (ha ⟨U, hU⟩).compactSpace

/-- When the base scheme `S` is affine, a Picard class `a ∈ Pic(Y)` is `f`-ample if and only if
`a` is ample on `Y`. -/
@[simp]
theorem isRelativelyAmple_iff_isAmple_of_isAffine [IsAffine S] {f : Y ⟶ S}
    {a : LineBundleClass Y} :
    a.IsRelativelyAmple f ↔ a.IsAmple := by
  constructor
  · intro ha
    have htop := ha ⟨⊤, isAffineOpen_top S⟩
    have hrange : Set.range ⇑(f ⁻¹ᵁ (⊤ : S.Opens)).ι = Set.range ⇑(𝟙 Y) := by
      rw [Scheme.Opens.range_ι, f.preimage_top, Opens.coe_top, Scheme.Hom.id_base, TopCat.coe_id,
        Set.range_id]
    let e := IsOpenImmersion.isoOfRangeEq (𝟙 Y) (f ⁻¹ᵁ (⊤ : S.Opens)).ι hrange.symm
    have he : e.hom ≫ (f ⁻¹ᵁ (⊤ : S.Opens)).ι = 𝟙 Y :=
      IsOpenImmersion.isoOfRangeEq_hom_fac (𝟙 Y) (f ⁻¹ᵁ (⊤ : S.Opens)).ι hrange.symm
    simpa only [pullback_comp, he, pullback_id] using htop.pullback_of_isAffineHom e.hom
  · intro ha U
    have : CompactSpace Y := ha.compactSpace
    have : QuasiSeparatedSpace Y := ha.quasiSeparatedSpace
    have : CompactSpace (f ⁻¹ᵁ U.1) :=
      isCompact_iff_compactSpace.mp
        ((quasiCompact_of_compactSpace f).isCompact_preimage _ U.1.isOpen U.2.isCompact)
    exact ha.pullback_of_isOpenImmersion (f ⁻¹ᵁ U.1).ι

/-- On any affine scheme `X`, every Picard class `c ∈ Pic(X)` is ample: asymptotic global
generation for the ample unit class `1 ∈ Pic(X)` makes `1 ^ N * c = c` globally generated, hence
`c = 1 * c` is ample. -/
theorem isAmple_of_isAffine {X : Scheme.{u}} [IsAffine X] (c : LineBundleClass X) : c.IsAmple := by
  obtain ⟨F, rfl⟩ := mk_surjective c
  obtain ⟨N, -, hgen⟩ := (isAmple_one (X := X)).exists_forall_ge_isGloballyGenerated F
  have hFgen : F.IsGloballyGenerated :=
    (hgen N le_rfl F (by rw [one_pow, one_mul])).1
  simpa only [one_mul] using (isAmple_one (X := X)).mul_of_isGloballyGenerated hFgen

/-- Along an affine morphism `f : Y ⟶ S`, the trivial class `1 ∈ Pic(Y)` is `f`-ample. -/
theorem isRelativelyAmple_one_of_isAffineHom (f : Y ⟶ S) [IsAffineHom f] :
    (1 : LineBundleClass Y).IsRelativelyAmple f := by
  intro U
  have : IsAffine (f ⁻¹ᵁ U.1) := U.2.preimage f
  rw [pullback_one]
  exact isAmple_one

/-- Along an affine morphism `f : Y ⟶ S`, the pullback `pullback f c` of every Picard class
`c ∈ Pic(S)` is `f`-ample. -/
theorem isRelativelyAmple_pullback_of_isAffineHom (f : Y ⟶ S) [IsAffineHom f]
    (c : LineBundleClass S) :
    (LineBundleClass.pullback f c).IsRelativelyAmple f := by
  intro U
  have : IsAffine (f ⁻¹ᵁ U.1) := U.2.preimage f
  exact isAmple_of_isAffine _

/-- Precomposing with an affine morphism `g : Z ⟶ Y` preserves relative ampleness: if `a ∈ Pic(Y)`
is `f`-ample, then `pullback g a ∈ Pic(Z)` is `(g ≫ f)`-ample. -/
theorem IsRelativelyAmple.pullback_of_isAffineHom {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) (g : Z ⟶ Y) [IsAffineHom g] :
    (LineBundleClass.pullback g a).IsRelativelyAmple (g ≫ f) := by
  intro U
  let V : Y.Opens := f ⁻¹ᵁ U.1
  have : IsAffineHom (g ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict g V).flip ‹_›
  have hrange : Set.range ⇑((g ≫ f) ⁻¹ᵁ U.1).ι = Set.range ⇑(g ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq ((g ≫ f) ⁻¹ᵁ U.1).ι (g ⁻¹ᵁ V).ι hrange
  have he : e.hom ≫ (g ⁻¹ᵁ V).ι ≫ g = ((g ≫ f) ⁻¹ᵁ U.1).ι ≫ g := by
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [pullback_comp, ← he, ← morphismRestrict_ι g V, ← Category.assoc, ← pullback_comp,
    ← pullback_comp]
  exact ((ha U).pullback_of_isAffineHom (g ∣_ V)).pullback_of_isAffineHom e.hom

/-- Relative ampleness along `f` is closed under multiplication in `Pic(Y)`. -/
theorem IsRelativelyAmple.mul {f : Y ⟶ S} {a b : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) (hb : b.IsRelativelyAmple f) :
    (a * b).IsRelativelyAmple f := fun U ↦ by
  rw [pullback_mul]
  exact (ha U).mul (hb U)

/-- Every positive power `a ^ n` (`0 < n`) of an `f`-ample class `a ∈ Pic(Y)` is `f`-ample. -/
theorem IsRelativelyAmple.pow {f : Y ⟶ S} {a : LineBundleClass Y} {n : ℕ} (hn : 0 < n)
    (ha : a.IsRelativelyAmple f) :
    (a ^ n).IsRelativelyAmple f := fun U ↦ by
  rw [← pullbackHom_apply, map_pow, pullbackHom_apply]
  exact (ha U).pow hn

private lemma isGloballyGenerated_pullback {M : InvertibleSheaf Y} (hM : M.IsGloballyGenerated)
    (g : Z ⟶ Y) :
    ((InvertibleSheaf.pullback g).obj M).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff]
  intro z
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hM (g.base z)
  have htop : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤ := g.preimage_top.symm.le
  refine ⟨g.pullbackSectionsLE M.obj ⊤ ⊤ htop s, ?_⟩
  rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE g M ⊤ ⊤ htop s, top_inf_eq]
  exact hs

/-- Tensoring an `f`-ample class `a ∈ Pic(Y)` with the class of a globally generated invertible
sheaf `M` on `Y` yields an `f`-ample class `a * mk M`. -/
theorem IsRelativelyAmple.mul_of_isGloballyGenerated {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) {M : InvertibleSheaf Y} (hM : M.IsGloballyGenerated) :
    (a * LineBundleClass.mk M).IsRelativelyAmple f := fun U ↦ by
  rw [pullback_mul, pullback_mk]
  exact (ha U).mul_of_isGloballyGenerated (isGloballyGenerated_pullback hM (f ⁻¹ᵁ U.1).ι)

/-- Relative ampleness is preserved under restriction over any open subscheme `U ⊆ S`: if
`a ∈ Pic(Y)` is `f`-ample, then `pullback (f ⁻¹ᵁ U).ι a` is `(f ∣_ U)`-ample. -/
theorem IsRelativelyAmple.morphismRestrict {f : Y ⟶ S} {a : LineBundleClass Y}
    (ha : a.IsRelativelyAmple f) (U : S.Opens) :
    (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsRelativelyAmple (f ∣_ U) := by
  intro V
  let W : S.affineOpens := ⟨U.ι ''ᵁ V.1, (U.ι.isAffineOpen_iff_of_isOpenImmersion).mpr V.2⟩
  have hrange : Set.range ⇑(((f ∣_ U) ⁻¹ᵁ V.1).ι ≫ (f ⁻¹ᵁ U).ι) =
      Set.range ⇑(f ⁻¹ᵁ W.1).ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨z, hzU⟩, hzV, rfl⟩
      refine ⟨(f ∣_ U).base ⟨z, hzU⟩, hzV, ?_⟩
      exact congrArg (fun k : (f ⁻¹ᵁ U).toScheme ⟶ S ↦ k.base ⟨z, hzU⟩) (morphismRestrict_ι f U)
    · rintro ⟨w, hwV, hfw⟩
      have hyU : y ∈ f ⁻¹ᵁ U := by
        change f.base y ∈ U
        rw [← hfw]
        exact w.2
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      have hwu : U.ι.base ((f ∣_ U).base ⟨y, hyU⟩) = U.ι.base w := by
        have hpt :=
          congrArg (fun k : (f ⁻¹ᵁ U).toScheme ⟶ S ↦ k.base ⟨y, hyU⟩) (morphismRestrict_ι f U)
        exact hpt.trans hfw.symm
      have heqw : (f ∣_ U).base ⟨y, hyU⟩ = w := Subtype.ext hwu
      change (f ∣_ U).base ⟨y, hyU⟩ ∈ V.1
      rw [heqw]
      exact hwV
  let eOpen := IsOpenImmersion.isoOfRangeEq (((f ∣_ U) ⁻¹ᵁ V.1).ι ≫ (f ⁻¹ᵁ U).ι)
    (f ⁻¹ᵁ W.1).ι hrange
  have heOpen : eOpen.hom ≫ (f ⁻¹ᵁ W.1).ι = ((f ∣_ U) ⁻¹ᵁ V.1).ι ≫ (f ⁻¹ᵁ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  rw [pullback_comp, ← heOpen, ← pullback_comp]
  exact (ha W).pullback_of_isAffineHom eOpen.hom

end RelativeAmpleness

/-! ### Uniform twist ampleness over an ample base -/

section UniformTwistAmpleness

private lemma exists_section_nonvanishingLocus_eq_image {Z : Scheme.{u}} (V : Z.Opens)
    (N : InvertibleSheaf Z) (w₀ : Γ(((InvertibleSheaf.pullback V.ι).obj N).obj, ⊤)) :
    ∃ w : Γ(N.obj, V),
      N.obj.nonvanishingLocus w =
        V.ι ''ᵁ (((InvertibleSheaf.pullback V.ι).obj N).obj.nonvanishingLocus w₀) := by
  let φ : N.obj.restrict V.ι ≅ ((InvertibleSheaf.pullback V.ι).obj N).obj :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app N.obj
  let hpre : V.ι ⁻¹ᵁ V = ⊤ := eq_top_iff.mpr fun z _ ↦ z.2
  let w₁ : Γ(N.obj.restrict V.ι, V.ι ⁻¹ᵁ V) :=
    (N.obj.restrict V.ι).presheaf.map (eqToHom hpre).op (φ.inv.app ⊤ w₀)
  have : IsIso (((Scheme.Modules.restrictAdjunction V.ι).unit.app N.obj).app V) :=
    Scheme.Modules.isIso_restrictAdjunction_unit_app_app V N.obj le_rfl
  obtain ⟨w', hw⟩ :=
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.restrictAdjunction V.ι).unit.app N.obj).app V)).2 w₁
  let w : Γ(N.obj, V) := w'
  have hp : V.ι.pullbackSections N.obj V w =
      ((InvertibleSheaf.pullback V.ι).obj N).obj.presheaf.map (eqToHom hpre).op w₀ := by
    have hu₀ := congr($((Scheme.Modules.restrictAdjunction V.ι).unit_leftAdjointUniq_hom_app
      (Scheme.Modules.pullbackPushforwardAdjunction V.ι) N.obj).app V w)
    have hφ : φ.hom.app (V.ι ⁻¹ᵁ V) w₁ =
        ((InvertibleSheaf.pullback V.ι).obj N).obj.presheaf.map (eqToHom hpre).op w₀ := by
      dsimp only [w₁]
      have hnat := φ.hom.mapPresheaf.naturality_apply (eqToHom hpre).op (φ.inv.app ⊤ w₀)
      exact hnat.trans (congrArg _ (congr($(φ.inv_hom_id).app ⊤ w₀)))
    exact (V.ι.pullbackSections_apply N.obj V w).trans
      (hu₀.symm.trans ((congrArg (φ.hom.app _) hw).trans hφ))
  have hnv : V.ι ⁻¹ᵁ N.obj.nonvanishingLocus w =
      ((InvertibleSheaf.pullback V.ι).obj N).obj.nonvanishingLocus w₀ := by
    rw [← InvertibleSheaf.nonvanishingLocus_pullbackSections V.ι N V w, hp,
      Scheme.Modules.nonvanishingLocus_map, hpre, top_inf_eq]
  refine ⟨w, ?_⟩
  rw [← hnv, V.ι.image_preimage_eq_opensRange_inf, V.opensRange_ι,
    inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le w)]

/-- **Uniform twist ampleness over an ample base.** Let `μ : Z ⟶ Y` be a quasi-separated morphism
of schemes, let `b ∈ Pic(Y)` be ample on `Y`, and let `m ∈ Pic(Z)` be `μ`-ample. Then there exists
an integer threshold `a₀ ≥ 1` such that `m * (pullback μ b) ^ a` is ample on `Z` for all `a ≥ a₀`.
-/
theorem IsRelativelyAmple.exists_forall_ge_mul_pullback_pow_isAmple {Z Y : Scheme.{u}}
    {μ : Z ⟶ Y} [QuasiSeparated μ] {b : LineBundleClass Y} (hb : b.IsAmple)
    {m : LineBundleClass Z} (hm : m.IsRelativelyAmple μ) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ ⦃a : ℕ⦄, a₀ ≤ a → (m * (LineBundleClass.pullback μ b) ^ a).IsAmple := by
  classical
  have : QuasiCompact μ := hm.quasiCompact
  have : CompactSpace Y := hb.compactSpace
  have : QuasiSeparatedSpace Y := hb.quasiSeparatedSpace
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace μ
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated μ
  obtain ⟨M, rfl⟩ := mk_surjective m
  choose nBy hnBy By hBy ty hyt hUaff using hb.exists_isAffineOpen_nonvanishingLocus
  let Uy (y : Y) : Y.affineOpens := ⟨(By y).obj.nonvanishingLocus (ty y), hUaff y⟩
  let Bpull (y : Y) : InvertibleSheaf Z := (InvertibleSheaf.pullback μ).obj (By y)
  let sy (y : Y) : Γ((Bpull y).obj, ⊤) := μ.pullbackSections (By y).obj ⊤ (ty y)
  let Vy (y : Y) : Z.Opens := (Bpull y).obj.nonvanishingLocus (sy y)
  have hVy_eq (y : Y) : Vy y = μ ⁻¹ᵁ (Uy y).1 :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections μ (By y) ⊤ (ty y)
  have hmVy (y : Y) : (LineBundleClass.pullback (Vy y).ι (LineBundleClass.mk M)).IsAmple :=
    hVy_eq y ▸ hm (Uy y)
  have hZpt (z : Z) : ∃ (W : Z.Opens) (_ : z ∈ W) (_ : IsAffineOpen W)
      (y : Y) (_ : W ≤ Vy y) (kz : ℕ) (_ : 0 < kz)
      (wz : Γ((InvertibleSheaf.npow M kz).obj, Vy y)),
      (InvertibleSheaf.npow M kz).obj.nonvanishingLocus wz = W := by
    let y : Y := μ.base z
    have hzV : z ∈ Vy y := (hVy_eq y).symm ▸ hyt y
    obtain ⟨kz, hkz, hsec⟩ := (hmVy y).exists_pos_forall_mk_eq ⟨z, hzV⟩
    let Mkz : InvertibleSheaf Z := InvertibleSheaf.npow M kz
    let MkzV : InvertibleSheaf (Vy y).toScheme := (InvertibleSheaf.pullback (Vy y).ι).obj Mkz
    have hmkV : LineBundleClass.mk MkzV =
        (LineBundleClass.pullback (Vy y).ι (LineBundleClass.mk M)) ^ kz := by
      rw [← pullback_mk, InvertibleSheaf.mk_npow, ← pullbackHom_apply, map_pow, pullbackHom_apply]
    obtain ⟨w₀, hzw₀, hw₀aff⟩ := hsec MkzV hmkV
    obtain ⟨wz, hwz⟩ := exists_section_nonvanishingLocus_eq_image (Vy y) Mkz w₀
    have hWaff : IsAffineOpen (Mkz.obj.nonvanishingLocus wz) := by
      rw [hwz]
      exact ((Vy y).ι.isAffineOpen_iff_of_isOpenImmersion).mpr hw₀aff
    have hzW : z ∈ Mkz.obj.nonvanishingLocus wz := by
      rw [hwz]
      exact ⟨⟨z, hzV⟩, hzw₀, rfl⟩
    exact ⟨Mkz.obj.nonvanishingLocus wz, hzW, hWaff, y,
      Scheme.Modules.nonvanishingLocus_le wz, kz, hkz, wz, rfl⟩
  choose Wz hzw hWaff yz hWle kz hkz wz hwz using hZpt
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z : Z ↦ (Wz z : Set Z))
    (fun z ↦ (Wz z).isOpen) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzw z⟩)
  have hext (α : F) : ∃ (q : ℕ) (_ : 1 ≤ q)
      (u₀ : Γ((InvertibleSheaf.tensorPowLeft (Bpull (yz α.1))
        (InvertibleSheaf.npow M (nBy (yz α.1) * kz α.1)) q).obj, ⊤)),
      (InvertibleSheaf.tensorPowLeft (Bpull (yz α.1))
        (InvertibleSheaf.npow M (nBy (yz α.1) * kz α.1)) q).obj.nonvanishingLocus u₀ = Wz α.1 := by
    let z := α.1
    let nα := nBy (yz z)
    let kα := kz z
    let wpow : Γ((InvertibleSheaf.npow (InvertibleSheaf.npow M kα) nα).obj, Vy (yz z)) :=
      InvertibleSheaf.npowSection (InvertibleSheaf.npow M kα) nα (Vy (yz z)) (wz z)
    have hwpow : (InvertibleSheaf.npow (InvertibleSheaf.npow M kα) nα).obj.nonvanishingLocus wpow =
        Wz z :=
      (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ (hnBy (yz z)) _ _).trans (hwz z)
    have hmk_pow : LineBundleClass.mk (InvertibleSheaf.npow (InvertibleSheaf.npow M kα) nα) =
        LineBundleClass.mk (InvertibleSheaf.npow M (nα * kα)) := by
      rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul,
        mul_comm]
    obtain ⟨ePow⟩ := mk_eq_mk_iff.mp hmk_pow
    let w' : Γ((InvertibleSheaf.npow M (nα * kα)).obj, Vy (yz z)) := ePow.hom.app (Vy (yz z)) wpow
    have hw' : (InvertibleSheaf.npow M (nα * kα)).obj.nonvanishingLocus w' = Wz z :=
      (Scheme.Modules.nonvanishingLocus_hom_app ePow wpow).trans hwpow
    obtain ⟨q, hq, u₀, -, hu₀⟩ :=
      InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq
        (Bpull (yz z)) (InvertibleSheaf.npow M (nα * kα)) (sy (yz z)) w'
    exact ⟨q, hq, u₀, hu₀.trans hw'⟩
  choose qα hqα u₀ hu₀ using hext
  let a₀ : ℕ := max 1 (Finset.univ.sup qα)
  refine ⟨a₀, le_max_left _ _, fun {a} ha ↦ ⟨inferInstance, fun x ↦ ?_⟩⟩
  obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  let α : F := ⟨z, hzF⟩
  let nα := nBy (yz z)
  let kα := kz z
  have hqa : qα α ≤ a * kα := by
    have hq_le : qα α ≤ a :=
      (Finset.le_sup (f := qα) (Finset.mem_univ α)).trans ((le_max_right 1 _).trans ha)
    exact hq_le.trans (Nat.le_mul_of_pos_right a (hkz z))
  let r : ℕ := a * kα - qα α
  let Kα := InvertibleSheaf.tensorPowLeft (Bpull (yz z))
    (InvertibleSheaf.npow M (nα * kα)) (qα α)
  let Lfin := InvertibleSheaf.tensorProduct (InvertibleSheaf.npow (Bpull (yz z)) r) Kα
  let u : Γ(Lfin.obj, ⊤) :=
    InvertibleSheaf.tmulSection (InvertibleSheaf.npow (Bpull (yz z)) r) Kα ⊤
      (InvertibleSheaf.npowSection (Bpull (yz z)) r ⊤ (sy (yz z))) (u₀ α)
  have hu : Lfin.obj.nonvanishingLocus u = Wz z := by
    dsimp only [Lfin, u]
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection, hu₀ α]
    rcases r.eq_zero_or_pos with hr0 | hrpos
    · rw [hr0, InvertibleSheaf.nonvanishingLocus_npowSection_zero]
      exact top_inf_eq _
    · rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos _ hrpos]
      exact inf_eq_right.mpr (hWle z)
  have hmkL : LineBundleClass.mk Lfin =
      (LineBundleClass.mk M * (LineBundleClass.pullback μ b) ^ a) ^ (nα * kα) := by
    dsimp only [Lfin, Kα]
    rw [mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_tensorPowLeft,
      InvertibleSheaf.mk_npow, ← mul_assoc, ← pow_add, add_comm r (qα α), Nat.add_sub_of_le hqa]
    have hBp : LineBundleClass.mk (Bpull (yz z)) = (LineBundleClass.pullback μ b) ^ nα := by
      dsimp only [Bpull, nα]
      rw [← pullback_mk, hBy (yz z), ← pullbackHom_apply, map_pow, pullbackHom_apply]
    rw [hBp, ← pow_mul, mul_comm (LineBundleClass.pullback μ b ^ (nα * (a * kα))),
      mul_pow, ← pow_mul, show a * (nα * kα) = nα * (a * kα) by ring]
  exact ⟨nα * kα, Nat.mul_pos (hnBy (yz z)) (hkz z), Lfin, hmkL, u, hu.symm ▸ hxz,
    hu.symm ▸ hWaff z⟩

end UniformTwistAmpleness

end TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Relative ampleness on projective bundles, blowups, and projective-line witnesses -/

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

private theorem isRelativelyAmple_relativeProjTwistingSheaf_one {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hqc : QuasiCompact A.relativeProjToBase) (hA : A.IsGeneratedInDegreeOne) :
    (LineBundleClass.mk
      ⟨A.relativeProjTwistingSheaf 1, A.isInvertible_relativeProjTwistingSheaf hA 1⟩
      ).IsRelativelyAmple A.relativeProjToBase := by
  intro U
  let U' : Y.AffineZariskiSite := ⟨U.1, U.2⟩
  have : IsOpenImmersion (A.relativeProjCover.f U') := A.isOpenImmersion_relativeProjCover_f U'
  have hrange : A.relativeProjToBase ⁻¹ᵁ U.1 = (A.relativeProjCover.f U').opensRange :=
    A.relativeProjToBase_preimage U'
  have hcov : ⨆ b : A.gradedSectionsGrading U'.toOpens 1,
      Proj.basicOpen (A.gradedSectionsGrading U'.toOpens) (b : DirectSum _ _) = ⊤ :=
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
      (CommMon.isGeneratedInDegreeOne_iff.mp hA U'.toOpens U'.2)
  have hcomp_pre : CompactSpace (A.relativeProjToBase ⁻¹ᵁ U.1).toScheme :=
    isCompact_iff_compactSpace.mp
      (@QuasiCompact.isCompact_preimage _ _ A.relativeProjToBase hqc _ U.1.isOpen U.2.isCompact)
  have : CompactSpace (A.relativeProjCover.f U').opensRange.toScheme := hrange ▸ hcomp_pre
  have : CompactSpace (Proj (A.gradedSectionsGrading U'.toOpens)) :=
    (A.relativeProjCover.f U').isoOpensRange.inv.homeomorph.compactSpace
  let Lrel : InvertibleSheaf A.relativeProj :=
    ⟨A.relativeProjTwistingSheaf 1, A.isInvertible_relativeProjTwistingSheaf hA 1⟩
  let Lchart : InvertibleSheaf (Proj (A.gradedSectionsGrading U'.toOpens)) :=
    ⟨Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun b : A.gradedSectionsGrading U'.toOpens 1 ↦ (b : DirectSum _ _)) (fun b ↦ b.2) hcov 1⟩
  have hample_chart : (LineBundleClass.mk Lchart).IsAmple :=
    Proj.isAmple_twistingSheaf
      (fun b : A.gradedSectionsGrading U'.toOpens 1 ↦ (b : DirectSum _ _)) (fun b ↦ b.2) hcov
      Nat.one_pos
  let Lcov : InvertibleSheaf (A.relativeProjCover.X U') :=
    (InvertibleSheaf.pullback (A.relativeProjCover.f U')).obj Lrel
  have hpb_f : LineBundleClass.pullback (A.relativeProjCover.f U') (LineBundleClass.mk Lrel) =
      LineBundleClass.mk Lchart :=
    (LineBundleClass.pullback_mk (A.relativeProjCover.f U') Lrel).trans <|
      (@LineBundleClass.mk_eq_mk_iff (Proj (A.gradedSectionsGrading U'.toOpens)) Lcov Lchart).mpr
        ⟨((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U')).app
          Lrel.obj).symm ≪≫ A.restrictRelativeProjTwistingSheafIso 1 U'⟩
  have hrange_set :
      Set.range ⇑(A.relativeProjToBase ⁻¹ᵁ U.1).ι = Set.range ⇑(A.relativeProjCover.f U') := by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, ← hrange]
  let eOpen :=
    IsOpenImmersion.isoOfRangeEq (A.relativeProjToBase ⁻¹ᵁ U.1).ι (A.relativeProjCover.f U')
      hrange_set
  have heOpen : eOpen.hom ≫ A.relativeProjCover.f U' = (A.relativeProjToBase ⁻¹ᵁ U.1).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (A.relativeProjToBase ⁻¹ᵁ U.1).ι
      (A.relativeProjCover.f U') hrange_set
  rw [← heOpen, ← LineBundleClass.pullback_comp, hpb_f]
  exact hample_chart.pullback_of_isAffineHom eOpen.hom

/-- On the relative projective bundle `ℙ_Y(E) ⟶ Y` of any finite-type quasi-coherent `𝒪_Y`-module
`E`, the canonical twisting class `[𝒪_{ℙ_Y(E)}(1)]` is relatively ample along
`Y.projectiveBundleToBase E`. -/
theorem Scheme.isRelativelyAmple_projectiveBundleTwistingSheaf_one (Y : Scheme.{u})
    (E : QuasicoherentSheaf Y) [E.obj.IsFiniteType] :
    (LineBundleClass.mk
      (⟨Y.projectiveBundleTwistingSheaf E 1, inferInstance⟩ :
        InvertibleSheaf (Y.projectiveBundle E))).IsRelativelyAmple
      (Y.projectiveBundleToBase E) :=
  isRelativelyAmple_relativeProjTwistingSheaf_one ((gradedSymmetricAlgebra Y).obj E).obj
    (inferInstanceAs (QuasiCompact (Y.projectiveBundleToBase E)))
    (Y.isGeneratedInDegreeOne_gradedSymmetricAlgebra E)

namespace Scheme.IdealSheafData

/-- On the blowup `Bl_I(Y) ⟶ Y` along any quasi-coherent ideal sheaf `I` of finite type, the
anti-exceptional blowup twisting class `[𝒪_{Bl_I(Y)}(1)]` is relatively ample along
`I.blowupToBase`. -/
theorem isRelativelyAmple_blowup_twistingSheaf_one {Y : Scheme.{u}} (I : Y.IdealSheafData)
    [I.sheaf.IsFiniteType] :
    (LineBundleClass.mk
      (⟨I.reesAlgebra.obj.relativeProjTwistingSheaf 1, inferInstance⟩ :
        InvertibleSheaf I.blowup)).IsRelativelyAmple I.blowupToBase :=
  isRelativelyAmple_relativeProjTwistingSheaf_one I.reesAlgebra.obj
    (inferInstanceAs (QuasiCompact I.blowupToBase)) I.isGeneratedInDegreeOne_reesAlgebra

/-- **Anti-exceptional blowup twist ampleness.** For any scheme `Y`, ample Picard class
`b ∈ Pic(Y)`, and finite-type quasi-coherent ideal sheaf `I` on `Y`, there exists `a₀ ≥ 1` such
that `[𝒪_{Bl_I(Y)}(1)] * (pullback I.blowupToBase b) ^ a` is ample on `Bl_I(Y)` for all `a ≥ a₀`.
-/
theorem exists_forall_ge_blowup_twist_isAmple {Y : Scheme.{u}} (I : Y.IdealSheafData)
    [I.sheaf.IsFiniteType] {b : LineBundleClass Y} (hb : b.IsAmple) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ ⦃a : ℕ⦄, a₀ ≤ a →
      (LineBundleClass.mk
        (⟨I.reesAlgebra.obj.relativeProjTwistingSheaf 1, inferInstance⟩ :
          InvertibleSheaf I.blowup) *
        (LineBundleClass.pullback I.blowupToBase b) ^ a).IsAmple :=
  (I.isRelativelyAmple_blowup_twistingSheaf_one).exists_forall_ge_mul_pullback_pow_isAmple hb

end Scheme.IdealSheafData

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

section RelativeWitnesses

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

/-- Over any field `K`, `[𝒪(1)] ∈ Pic(ℙ¹_K)` is relatively ample along `ℙ¹_K ↘ Spec K`. -/
theorem isRelativelyAmple_twistingSheaf_one :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ :
        InvertibleSheaf (projectiveLine K))).IsRelativelyAmple
      (projectiveLine K ↘ Spec (.of K)) :=
  (LineBundleClass.isRelativelyAmple_iff_isAmple_of_isAffine).mpr (isAmple_twistingSheaf_one K)

/-- Over any field `K`, the trivial class `1 = [𝒪] ∈ Pic(ℙ¹_K)` is not relatively ample along
`ℙ¹_K ↘ Spec K`. -/
theorem not_isRelativelyAmple_one :
    ¬ (1 : LineBundleClass (projectiveLine K)).IsRelativelyAmple
      (projectiveLine K ↘ Spec (.of K)) := by
  rw [LineBundleClass.isRelativelyAmple_iff_isAmple_of_isAffine]
  exact not_isAmple_one K

/-- Positive `[Nontrivial]` witness on `ℙ¹_ℚ`: `Pic(ℙ¹_ℚ)` is nontrivial and `[𝒪(1)]` is
relatively ample along `ℙ¹_ℚ ↘ Spec ℚ`. -/
theorem exists_isRelativelyAmple_projectiveLine_rat :
    Nontrivial (projectiveLine ℚ) ∧ Nontrivial (LineBundleClass (projectiveLine ℚ)) ∧
      ∃ a : LineBundleClass (projectiveLine ℚ),
        a.IsRelativelyAmple (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  ⟨inferInstance, inferInstance,
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩,
    isRelativelyAmple_twistingSheaf_one ℚ⟩

/-- Negative `[Nontrivial]` witness on `ℙ¹_ℚ`: `1 = [𝒪] ∈ Pic(ℙ¹_ℚ)` is not relatively ample along
`ℙ¹_ℚ ↘ Spec ℚ`. -/
theorem exists_not_isRelativelyAmple_projectiveLine_rat :
    Nontrivial (projectiveLine ℚ) ∧ Nontrivial (LineBundleClass (projectiveLine ℚ)) ∧
      ∃ a : LineBundleClass (projectiveLine ℚ),
        ¬ a.IsRelativelyAmple (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  ⟨inferInstance, inferInstance, 1, not_isRelativelyAmple_one ℚ⟩

end RelativeWitnesses

end TauCeti.AlgebraicGeometry.projectiveLine

/-! ### Supported sheaf cohomology localization and stratum pushforward injectivity -/

namespace CategoryTheory.Sheaf

section SupportedLocalization

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  {T S : Closeds X}

/-- **Supported cohomology localization isomorphism (bijectivity form).** If `H_S^n(W, F) = 0` and
`H_S^{n+1}(W, F) = 0`, then restriction `H^n(W, F) →+ H^n(W \ S, F)` is bijective. -/
theorem bijective_cohomologyPresheaf_map_of_subsingleton_supportedH (S : Closeds X)
    (W : Opens X) (n : ℕ) [Subsingleton (F.supportedH S W n)]
    [Subsingleton (F.supportedH S W (n + 1))] :
    Function.Bijective (((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom :
      F.H' n W →+ F.H' n (W ⊓ S.compl)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ :=
      (relativeH'.exact_toH'_cohomologyPresheaf_map F (S.complInclusion W) n x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (relativeH'.exact_cohomologyPresheaf_map_δ F (S.complInclusion W) (add_comm 1 n) y).mp
      (Subsingleton.elim _ 0)

/-- **Supported cohomology localization isomorphism (bundled `AddEquiv`).** When `H_S^n(W, F)` and
`H_S^{n+1}(W, F)` vanish, restriction induces an isomorphism of abelian groups
`H^n(W, F) ≃+ H^n(W \ S, F)`. -/
noncomputable def cohomologyPresheafMapAddEquivOfSubsingletonSupportedH (S : Closeds X)
    (W : Opens X) (n : ℕ) [Subsingleton (F.supportedH S W n)]
    [Subsingleton (F.supportedH S W (n + 1))] :
    F.H' n W ≃+ F.H' n (W ⊓ S.compl) :=
  AddEquiv.ofBijective (((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom :
    F.H' n W →+ F.H' n (W ⊓ S.compl))
    (F.bijective_cohomologyPresheaf_map_of_subsingleton_supportedH S W n)

/-- Evaluation of `cohomologyPresheafMapAddEquivOfSubsingletonSupportedH` is the cohomology
restriction map `H^n(W, F) →+ H^n(W \ S, F)`. -/
@[simp, grind =]
theorem cohomologyPresheafMapAddEquivOfSubsingletonSupportedH_apply (S : Closeds X)
    (W : Opens X) (n : ℕ) [Subsingleton (F.supportedH S W n)]
    [Subsingleton (F.supportedH S W (n + 1))] (x : F.H' n W) :
    F.cohomologyPresheafMapAddEquivOfSubsingletonSupportedH S W n x =
      ((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom x := by rfl

/-- **Supported cohomology vanishing from surjective restriction.** If restriction
`H^n(W, F) → H^n(W \ S, F)` is surjective and `H^{n+1}(W, F) = 0`, then `H_S^{n+1}(W, F) = 0`. -/
theorem subsingleton_supportedH_succ_of_surjective {S : Closeds X} {W : Opens X} {n : ℕ}
    (hsurj : Function.Surjective (((F.cohomologyPresheaf n).map (S.complInclusion W).op).hom :
      F.H' n W →+ F.H' n (W ⊓ S.compl)))
    [Subsingleton (F.H' (n + 1) W)] :
    Subsingleton (F.supportedH S W (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ :=
    (relativeH'.exact_δ_toH' F (S.complInclusion W) (add_comm 1 n) x).mp (Subsingleton.elim _ 0)
  obtain ⟨z, rfl⟩ := hsurj y
  exact (relativeH'.exact_cohomologyPresheaf_map_δ F (S.complInclusion W)
    (add_comm 1 n)).apply_apply_eq_zero z

/-- **Nested-support pushforward injectivity.** For closed subsets `T ≤ S` in `X`, if
`H_S^m(W \ T, F) = 0`, then the support-enlargement homomorphism
`H_T^{m+1}(W, F) →+ H_S^{m+1}(W, F)` is injective. -/
theorem supportedHMap_succ_injective_of_subsingleton (hTS : T ≤ S) (W : Opens X) (m : ℕ)
    [Subsingleton (F.supportedH S (W ⊓ T.compl) m)] :
    Function.Injective (F.supportedHMap hTS W (m + 1)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (F.exact_supportedHδ_supportedHMap hTS W (add_comm 1 m) x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end SupportedLocalization

end CategoryTheory.Sheaf

/-! ### Borel–Moore localization and Goresky–MacPherson stratified Lefschetz consequences -/

namespace AlgebraicGeometry

section StratifiedLefschetz

/-- Along a closed immersion `i : T ⟶ Y` of schemes, an additive pair of homomorphisms
`boundary : BMOpen →+ HomT` and `pushforward : HomT →+ HomY` is **Borel–Moore exact** if
`Function.Exact boundary pushforward` holds (`ker(pushforward) = range(boundary)`). -/
class IsBorelMooreExact {T Y : Scheme.{u}} (i : T ⟶ Y) [IsClosedImmersion i]
    {BMOpen HomT HomY : Type*} [AddCommGroup BMOpen] [AddCommGroup HomT] [AddCommGroup HomY]
    (boundary : BMOpen →+ HomT) (pushforward : HomT →+ HomY) : Prop where
  /-- Exactness `ker(pushforward) = range(boundary)` of the Borel–Moore localization pair. -/
  exact : Function.Exact boundary pushforward

/-- Unpacking characterization of `AlgebraicGeometry.IsBorelMooreExact`. -/
@[grind =]
theorem isBorelMooreExact_iff {T Y : Scheme.{u}} (i : T ⟶ Y) [IsClosedImmersion i]
    {BMOpen HomT HomY : Type*} [AddCommGroup BMOpen] [AddCommGroup HomT] [AddCommGroup HomY]
    (boundary : BMOpen →+ HomT) (pushforward : HomT →+ HomY) :
    IsBorelMooreExact i boundary pushforward ↔ Function.Exact boundary pushforward :=
  ⟨fun h ↦ h.exact, fun h ↦ ⟨h⟩⟩

/-- A graded family of restriction homomorphisms `restrict k : AmbCoh k →+ HypCoh k` (`k : ℕ`)
satisfies the **complement Lefschetz property** of ambient dimension `N` if `restrict k` is
bijective for every `k : ℕ` with `k + 1 < N`. -/
def HasComplementLefschetz (N : ℕ) {AmbCoh HypCoh : ℕ → Type*}
    [∀ k, AddCommGroup (AmbCoh k)] [∀ k, AddCommGroup (HypCoh k)]
    (restrict : ∀ k : ℕ, AmbCoh k →+ HypCoh k) : Prop :=
  ∀ ⦃k : ℕ⦄, k + 1 < N → Function.Bijective (restrict k)

/-- Definitional expansion of `AlgebraicGeometry.HasComplementLefschetz`. -/
theorem hasComplementLefschetz_def (N : ℕ) {AmbCoh HypCoh : ℕ → Type*}
    [∀ k, AddCommGroup (AmbCoh k)] [∀ k, AddCommGroup (HypCoh k)]
    (restrict : ∀ k : ℕ, AmbCoh k →+ HypCoh k) :
    HasComplementLefschetz N restrict =
      ∀ ⦃k : ℕ⦄, k + 1 < N → Function.Bijective (restrict k) := by rfl

/-- Unpacking characterization of `AlgebraicGeometry.HasComplementLefschetz`. -/
@[grind =]
theorem hasComplementLefschetz_iff {N : ℕ} {AmbCoh HypCoh : ℕ → Type*}
    [∀ k, AddCommGroup (AmbCoh k)] [∀ k, AddCommGroup (HypCoh k)]
    {restrict : ∀ k : ℕ, AmbCoh k →+ HypCoh k} :
    HasComplementLefschetz N restrict ↔ ∀ ⦃k : ℕ⦄, k + 1 < N → Function.Bijective (restrict k) :=
  Iff.rfl

/-- A graded family of pushforward homomorphisms `pushforward k : SecHom k →+ AmbHom k` (`k : ℕ`)
satisfies the **complete-intersection section Lefschetz property** of section dimension `d` in
ambient dimension `N` if `d ≤ N` and `pushforward k` is bijective for every `k < d`. -/
def HasSectionLefschetz (N d : ℕ) {SecHom AmbHom : ℕ → Type*}
    [∀ k, AddCommGroup (SecHom k)] [∀ k, AddCommGroup (AmbHom k)]
    (pushforward : ∀ k : ℕ, SecHom k →+ AmbHom k) : Prop :=
  d ≤ N ∧ ∀ ⦃k : ℕ⦄, k < d → Function.Bijective (pushforward k)

/-- Definitional expansion of `AlgebraicGeometry.HasSectionLefschetz`. -/
theorem hasSectionLefschetz_def (N d : ℕ) {SecHom AmbHom : ℕ → Type*}
    [∀ k, AddCommGroup (SecHom k)] [∀ k, AddCommGroup (AmbHom k)]
    (pushforward : ∀ k : ℕ, SecHom k →+ AmbHom k) :
    HasSectionLefschetz N d pushforward =
      (d ≤ N ∧ ∀ ⦃k : ℕ⦄, k < d → Function.Bijective (pushforward k)) := by rfl

/-- Unpacking characterization of `AlgebraicGeometry.HasSectionLefschetz`. -/
@[grind =]
theorem hasSectionLefschetz_iff {N d : ℕ} {SecHom AmbHom : ℕ → Type*}
    [∀ k, AddCommGroup (SecHom k)] [∀ k, AddCommGroup (AmbHom k)]
    {pushforward : ∀ k : ℕ, SecHom k →+ AmbHom k} :
    HasSectionLefschetz N d pushforward ↔
      d ≤ N ∧ ∀ ⦃k : ℕ⦄, k < d → Function.Bijective (pushforward k) := Iff.rfl

/-- **Complement Poincaré–Lefschetz vanishing.** When `m ≥ 1`, `N = 2 * m + 1`, `restrict`
satisfies the complement Lefschetz property of ambient dimension `N`, the ambient Borel–Moore
sequence `HomPOdd →+ AmbBMOpen →+ HomTHigh` is exact with vanishing outer groups, and
Poincaré–Lefschetz duality identifies `AmbCoh (2 * m - 1) ≃+ AmbBMOpen` and
`HypBMOpen ≃+ HypCoh (2 * m - 1)`, the open hypersurface Borel–Moore group `HypBMOpen` vanishes. -/
theorem subsingleton_hypBM_of_hasComplementLefschetz {m N : ℕ} (hm : 1 ≤ m) (hN : N = 2 * m + 1)
    {AmbCoh HypCoh : ℕ → Type*} [∀ k, AddCommGroup (AmbCoh k)] [∀ k, AddCommGroup (HypCoh k)]
    {restrict : ∀ k : ℕ, AmbCoh k →+ HypCoh k} (hLef : HasComplementLefschetz N restrict)
    {HomPOdd AmbBMOpen HomTHigh HypBMOpen : Type*}
    [AddCommGroup HomPOdd] [AddCommGroup AmbBMOpen] [AddCommGroup HomTHigh] [AddCommGroup HypBMOpen]
    (ambIn : HomPOdd →+ AmbBMOpen) (ambOut : AmbBMOpen →+ HomTHigh)
    (hAmbExact : Function.Exact ambIn ambOut)
    [Subsingleton HomPOdd] [Subsingleton HomTHigh]
    (ambDual : AmbCoh (2 * m - 1) ≃+ AmbBMOpen)
    (hypDual : HypBMOpen ≃+ HypCoh (2 * m - 1)) :
    Subsingleton HypBMOpen := by
  have : Subsingleton AmbBMOpen := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (hAmbExact x).mp (Subsingleton.elim (ambOut x) 0)
    rw [Subsingleton.elim y 0, map_zero]
  have : Subsingleton (AmbCoh (2 * m - 1)) := ambDual.injective.subsingleton
  have hk : (2 * m - 1) + 1 < N := by omega
  have : Subsingleton (HypCoh (2 * m - 1)) :=
    (AddEquiv.ofBijective (restrict (2 * m - 1)) (hLef hk)).symm.injective.subsingleton
  exact hypDual.injective.subsingleton

/-- In any Borel–Moore exact sequence `BMOpen →+ HomT →+ HomY` along a closed immersion `i : T ⟶ Y`,
vanishing of `BMOpen` forces `pushforward` to be injective. -/
theorem injective_pushforward_of_isBorelMooreExact_of_subsingleton {T Y : Scheme.{u}}
    (i : T ⟶ Y) [IsClosedImmersion i]
    {BMOpen HomT HomY : Type*} [AddCommGroup BMOpen] [AddCommGroup HomT] [AddCommGroup HomY]
    (boundary : BMOpen →+ HomT) (pushforward : HomT →+ HomY)
    [hBM : IsBorelMooreExact i boundary pushforward] [Subsingleton BMOpen] :
    Function.Injective pushforward := by
  refine (injective_iff_map_eq_zero pushforward).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (hBM.exact x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

/-- **Fundamental-class pushforward injectivity from complement Lefschetz connectivity.** Under the
hypotheses of `subsingleton_hypBM_of_hasComplementLefschetz`, for any Borel–Moore exact sequence
`HypBMOpen →+ HomT →+ HomY` along a closed immersion `i : T ⟶ Y`, the pushforward `HomT →+ HomY`
is injective. -/
theorem injective_pushforward_of_hasComplementLefschetz {T Y : Scheme.{u}}
    (i : T ⟶ Y) [IsClosedImmersion i] {m N : ℕ} (hm : 1 ≤ m) (hN : N = 2 * m + 1)
    {AmbCoh HypCoh : ℕ → Type*} [∀ k, AddCommGroup (AmbCoh k)] [∀ k, AddCommGroup (HypCoh k)]
    {restrict : ∀ k : ℕ, AmbCoh k →+ HypCoh k} (hLef : HasComplementLefschetz N restrict)
    {HomPOdd AmbBMOpen HomTHigh HypBMOpen HomT HomY : Type*}
    [AddCommGroup HomPOdd] [AddCommGroup AmbBMOpen] [AddCommGroup HomTHigh]
    [AddCommGroup HypBMOpen] [AddCommGroup HomT] [AddCommGroup HomY]
    (ambIn : HomPOdd →+ AmbBMOpen) (ambOut : AmbBMOpen →+ HomTHigh)
    (hAmbExact : Function.Exact ambIn ambOut)
    [Subsingleton HomPOdd] [Subsingleton HomTHigh]
    (ambDual : AmbCoh (2 * m - 1) ≃+ AmbBMOpen)
    (hypDual : HypBMOpen ≃+ HypCoh (2 * m - 1))
    (boundary : HypBMOpen →+ HomT) (pushforward : HomT →+ HomY)
    [IsBorelMooreExact i boundary pushforward] :
    Function.Injective pushforward :=
  have : Subsingleton HypBMOpen :=
    subsingleton_hypBM_of_hasComplementLefschetz hm hN hLef ambIn ambOut hAmbExact ambDual hypDual
  injective_pushforward_of_isBorelMooreExact_of_subsingleton i boundary pushforward

/-- **Linear independence of pushed-forward fundamental component bases.** Along a closed immersion
`i : T ⟶ Y`, if `BMOpen →+ HomT →+ HomY` is Borel–Moore exact with `BMOpen` subsingleton and
`pushforwardLinear : HomT →ₗ[R] HomY` refines `pushforward`, then `pushforwardLinear ∘ b` is
`R`-linearly independent for every `R`-basis `b` of `HomT`. -/
theorem linearIndependent_pushforward_basis {T Y : Scheme.{u}} (i : T ⟶ Y) [IsClosedImmersion i]
    {R : Type*} [Ring R] {BMOpen HomT HomY : Type*}
    [AddCommGroup BMOpen] [AddCommGroup HomT] [AddCommGroup HomY] [Module R HomT] [Module R HomY]
    (boundary : BMOpen →+ HomT) (pushforwardLinear : HomT →ₗ[R] HomY)
    [IsBorelMooreExact i boundary pushforwardLinear.toAddMonoidHom] [Subsingleton BMOpen]
    {ι : Type*} (b : Module.Basis ι R HomT) :
    LinearIndependent R (pushforwardLinear ∘ b) :=
  b.linearIndependent.map' pushforwardLinear <|
    LinearMap.ker_eq_bot.mpr <|
      injective_pushforward_of_isBorelMooreExact_of_subsingleton i boundary
        pushforwardLinear.toAddMonoidHom

/-- Over a nontrivial ring `R`, distinct basis elements `b α` and `b β` (`α ≠ β`) have nonzero
difference after Borel–Moore-injective pushforward `HomT →+ HomY`. -/
theorem pushforward_basis_sub_ne_zero {T Y : Scheme.{u}} (i : T ⟶ Y) [IsClosedImmersion i]
    {R : Type*} [Ring R] [Nontrivial R] {BMOpen HomT HomY : Type*}
    [AddCommGroup BMOpen] [AddCommGroup HomT] [AddCommGroup HomY] [Module R HomT]
    (boundary : BMOpen →+ HomT) (pushforward : HomT →+ HomY)
    [IsBorelMooreExact i boundary pushforward] [Subsingleton BMOpen]
    {ι : Type*} (b : Module.Basis ι R HomT) {α β : ι} (hαβ : α ≠ β) :
    pushforward (b α - b β) ≠ 0 := by
  have hinj := injective_pushforward_of_isBorelMooreExact_of_subsingleton i boundary pushforward
  intro hzero
  have hbeq : b α = b β := sub_eq_zero.mp (hinj (hzero.trans (map_zero pushforward).symm))
  exact hαβ (b.injective hbeq)

/-- **Sub-middle complete-intersection kernel vanishing.** If `pushforward` satisfies the
complete-intersection section Lefschetz property of section dimension `d` in ambient dimension `N`,
then `(pushforward k).ker = ⊥` for every degree `k < d`. -/
theorem ker_eq_bot_of_hasSectionLefschetz {N d : ℕ} {SecHom AmbHom : ℕ → Type*}
    [∀ k, AddCommGroup (SecHom k)] [∀ k, AddCommGroup (AmbHom k)]
    {pushforward : ∀ k : ℕ, SecHom k →+ AmbHom k} (hSec : HasSectionLefschetz N d pushforward)
    {k : ℕ} (hk : k < d) :
    (pushforward k).ker = ⊥ :=
  (AddMonoidHom.ker_eq_bot_iff (pushforward k)).mpr (hSec.2 hk).injective

/-- **Sub-middle cycle-class rigidity.** If `pushforward` satisfies the complete-intersection
section Lefschetz property of section dimension `d` in ambient dimension `N`, any two classes
`c₁, c₂ : SecHom (2 * r)` in even degree `2 * r < d` with equal ambient pushforwards are equal. -/
theorem eq_of_pushforward_eq_of_two_mul_lt {N d r : ℕ} {SecHom AmbHom : ℕ → Type*}
    [∀ k, AddCommGroup (SecHom k)] [∀ k, AddCommGroup (AmbHom k)]
    {pushforward : ∀ k : ℕ, SecHom k →+ AmbHom k} (hSec : HasSectionLefschetz N d pushforward)
    (hr : 2 * r < d) {c₁ c₂ : SecHom (2 * r)}
    (heq : pushforward (2 * r) c₁ = pushforward (2 * r) c₂) :
    c₁ = c₂ :=
  (hSec.2 hr).injective heq

private def quadricSecHom : ℕ → Type
  | 2 => ℤ × ℤ
  | _ => ℤ

private instance instAddCommGroupQuadricSecHom : ∀ k : ℕ, AddCommGroup (quadricSecHom k)
  | 2 => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  | 0 | 1 | _ + 3 => inferInstanceAs (AddCommGroup ℤ)

private def quadricPushforward : ∀ k : ℕ, quadricSecHom k →+ ℤ
  | 2 => AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ
  | 0 | 1 | _ + 3 => AddMonoidHom.id ℤ

/-- **Middle-dimension sharpness at `2r = d = 2 ≤ N = 3` (quadric rulings model).** At section
dimension `d = 2` in ambient dimension `N = 3`, there exist graded homology/cohomology families
satisfying both `HasComplementLefschetz 3` and `HasSectionLefschetz 3 2` whose degree-`2`
pushforward `ℤ × ℤ →+ ℤ` (`(a, b) ↦ a + b`) sends the distinct ruling classes `(1, 0) ≠ (0, 1)` to
the same ambient class `1`. -/
theorem exists_quadric_middle_dimension_sharpness :
    ∃ (AmbCoh HypCoh SecHom AmbHom : ℕ → Type)
      (instAmbCoh : ∀ k, AddCommGroup (AmbCoh k)) (instHypCoh : ∀ k, AddCommGroup (HypCoh k))
      (instSecHom : ∀ k, AddCommGroup (SecHom k)) (instAmbHom : ∀ k, AddCommGroup (AmbHom k)),
      let := instAmbCoh; let := instHypCoh; let := instSecHom; let := instAmbHom
      ∃ (restrict : ∀ k : ℕ, AmbCoh k →+ HypCoh k)
        (pushforward : ∀ k : ℕ, SecHom k →+ AmbHom k)
        (eSec₂ : (ℤ × ℤ) ≃+ SecHom 2) (eAmb₂ : AmbHom 2 ≃+ ℤ),
        HasComplementLefschetz 3 restrict ∧
        HasSectionLefschetz 3 2 pushforward ∧
        eSec₂ (1, 0) ≠ eSec₂ (0, 1) ∧
        eAmb₂ (pushforward 2 (eSec₂ (1, 0))) = 1 ∧
        eAmb₂ (pushforward 2 (eSec₂ (0, 1))) = 1 ∧
        pushforward 2 (eSec₂ (1, 0)) = pushforward 2 (eSec₂ (0, 1)) := by
  refine ⟨fun _ ↦ ℤ, fun _ ↦ ℤ, quadricSecHom, fun _ ↦ ℤ,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    instAddCommGroupQuadricSecHom, fun _ ↦ inferInstance,
    fun _ ↦ AddMonoidHom.id ℤ, quadricPushforward,
    AddEquiv.refl (ℤ × ℤ), AddEquiv.refl ℤ,
    fun _ _ ↦ Function.bijective_id, ⟨by decide, fun k hk ↦ ?_⟩,
    fun h ↦ one_ne_zero (congrArg Prod.fst h), rfl, rfl, rfl⟩
  match k with
  | 0 | 1 => exact Function.bijective_id

/-- Concrete `[Nontrivial]` scheme witness for `IsBorelMooreExact` along the closed immersion
`infinitySection ℚ : Spec ℚ ⟶ ℙ¹_ℚ`: the localization sequence `0 →+ ℤ →+ ℤ` (`∂ = 0`,
`i_* = id_ℤ`) is Borel–Moore exact with injective fundamental-class pushforward. -/
theorem exists_isBorelMooreExact_projectiveLine_rat :
    Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine ℚ) ∧
      Nontrivial ℤ ∧
      IsBorelMooreExact (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℚ)
        (0 : PUnit →+ ℤ) (AddMonoidHom.id ℤ) := by
  refine ⟨inferInstance, inferInstance, ⟨fun x ↦ ?_⟩⟩
  simp only [AddMonoidHom.id_apply, AddMonoidHom.zero_apply, Set.mem_range, exists_const]
  exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩

/-- Negative `[Nontrivial]` scheme witness for `IsBorelMooreExact` along
`infinitySection ℚ : Spec ℚ ⟶ ℙ¹_ℚ`: the pair `(0 : PUnit →+ ℤ, 0 : ℤ →+ ℤ)` is not Borel–Moore
exact since `1 ∈ ker(0)` is not in `range(0)`. -/
theorem exists_not_isBorelMooreExact_projectiveLine_rat :
    Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine ℚ) ∧
      Nontrivial ℤ ∧
      ¬ IsBorelMooreExact (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection ℚ)
        (0 : PUnit →+ ℤ) (0 : ℤ →+ ℤ) := by
  refine ⟨inferInstance, inferInstance, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := (h.exact (1 : ℤ)).mp rfl
  exact one_ne_zero hy.symm

end StratifiedLefschetz

end AlgebraicGeometry

end
