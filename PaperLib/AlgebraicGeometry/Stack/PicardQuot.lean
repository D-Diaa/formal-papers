module

public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import PaperLib.AlgebraicGeometry.Moduli.QuotScheme
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.Meta.Megatheorem
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf

import PaperLib.AlgebraicGeometry.ArtinModuli.FogartySmoothness
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.AffineSpace
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Picard, Grothendieck Quot/Hilbert, and Fogarty Moduli Representability Pillars

Three classical representability pillars on `Scheme.{u}` and `Spaces.IsAlgebraicSpace`, with
(under standard Lean axioms) moduli functors, base cases, and sharpness counterexamples:
- Pillar 1 (`raynaud_artin_picard_representable`) and Pillar 2 (`grothendieck_quot_representable`)
  are `megatheorem` pillars accompanied by `@[megatheorem_corollary]` corollaries
  (Raynaud–Artin Picard representability and Grothendieck Quot/Hilbert representability).
- Pillar 3 (`fogarty_hilb_points_smooth`) is proved under standard Lean axioms via
  `FogartySmoothness`
  (Fogarty smoothness of `Hilb^n` of a smooth quasi-projective surface).

## Main definitions

- Relative representability: `overPresheafOfHom`, `overPresheafOfHomYonedaIso`,
  `IsRepresentedBySchemeOver`, `IsRepresentedByAlgSpaceOver`.
- Pillar 1: `IsCohomologicallyFlatInDimZero`, `relativePicardPresheafType`.
- Pillar 2: `IsRelativelyFlat`, `twistSheaf`, `twistSheafCongr`, `pullbackTwistSheafIso`,
  `HasHilbertPolynomialOverField`, `HasFiberwiseHilbertPolynomial`, `quotSetoid`, `overPullbackMap`,
  `pullbackQuotHom`, `quotPullbackHom`, `quotPullback`, `quotFunctorMap`, `quotFunctor`,
  `hilbFunctor`.
- Pillar 3: `IsFiniteFlatLengthNSubscheme`, `hilbPointsFunctor`.

## Main results

- Relative representability: `IsRepresentedBySchemeOver.toIsRepresentedByAlgSpaceOver`.
- Pillar 1: `isCohomologicallyFlatInDimZero_id`, `isCohomologicallyFlatInDimZero_of_isIso_appTop`,
  `isCohomologicallyFlatInDimZero_of_geometricallyReduced_of_geometricallyConnected`,
  `raynaud_artin_picard_representable`, `exists_picard_algSpace_of_proper_flat`,
  `exists_picard_scheme_of_projective_field`, `isDeligneMumfordStack_discrete_picard`,
  `subsingleton_relativePicardPresheaf_id`, `isRepresentedBySchemeOver_relativePicard_id`,
  `isRepresentedByAlgSpaceOver_relativePicard_id`,
  `isRepresentedBySchemeOver_relativePicard_id_spec_rat`,
  `isRepresentedBySchemeOver_relativePicard_id_affineLine_rat`, `not_isProper_affineLine_rat`,
  `not_isCohomologicallyFlatInDimZero_empty_to_spec_rat`.
- Pillar 2: `IsRelativelyFlat.pullback`, `HasFiberwiseHilbertPolynomial.pullback`,
  `pullback_quot_map_id_coh`, `pullback_quot_map_comp_coh`, `epi_pullbackQuotHom`,
  `quotPullback_prop`, `quotFunctor_map_id`, `quotFunctor_map_comp`,
  `grothendieck_quot_representable`, `grothendieck_hilb_representable`,
  `isProper_quot_of_projective`, `isSeparated_quot_of_projective`,
  `isDeligneMumfordStack_discrete_quot`,
  `isSeparated_and_isProper_affine_quotScheme`, `affine_quotZero_iso_spec`,
  `affine_quotAlgebra_iso_hilb`, `not_isProper_hilbOne_affineLine_rat`.
- Pillar 3: `IsFiniteFlatLengthNSubscheme.comap`, `fogarty_hilb_points_smooth`,
  `smooth_fogarty_hilb_points`, `isDeligneMumfordStack_discrete_fogarty_hilb_points`,
  `smoothOfRelativeDimension_zero_hilbZero_spec_field`,
  `smoothOfRelativeDimension_two_hilbOne_affinePlane`,
  `smoothOfRelativeDimension_two_hilbOne_affinePlane_rat`, `not_formallySmooth_dualNumber`,
  `not_smooth_hilbOne_dualNumber_rat`.

## References

- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of
  K. Kodaira)*, Univ. Tokyo Press / Princeton Univ. Press, 1969, pp. 21–71,
  DOI `10.1515/9781400871230-003`, Thm. 7.3 & Lemma 4.2.
- M. Raynaud, *Spécialisation du foncteur de Picard*, *Publ. Math. IHÉS* **38** (1970), 27–76,
  DOI `10.1007/BF02684651`.
- J. P. Murre, *On contravariant functors from the category of pre-schemes over a field into the
  category of abelian groups (with an application to the Picard functor)*, *Publ. Math. IHÉS*
  **23** (1964), 5–43, DOI `10.1007/BF02684309`.
- S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergeb. Math. Grenzgeb. (3) **21**,
  Springer-Verlag, Berlin, 1990, ISBN `978-3-540-50587-7`, DOI `10.1007/978-3-642-51438-8`,
  Thms. 8.2/3 & 8.3/1.
- A. Grothendieck, *Techniques de construction et théorèmes d'existence en géométrie algébrique IV :
  Les schémas de Hilbert*, *Séminaire Bourbaki* **6** (1960–1961), Exp. No. 221, pp. 249–276
  (reprinted in *FGA*, 1962), Thm. 3.1.
- A. B. Altman and S. L. Kleiman, *Compactifying the Picard scheme*, *Adv. in Math.* **35** (1980),
  no. 1, 50–112, DOI `10.1016/0001-8708(80)90043-2`, Thm. 2.6.
- J. Fogarty, *Algebraic families on an algebraic surface*, *Amer. J. Math.* **90** (1968),
  no. 2, 511–521, DOI `10.2307/2373541`, Thm. 2.4.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory

namespace PaperLib.AlgebraicGeometry.Stack.PicardQuot

open TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry Polynomial

universe u

/-! ### 1. Relative Representability over `S` -/

section RelativeRepresentability

/-- Fiber presheaf on `Over S` attached to `p : M ⟶ yoneda.obj S`. -/
@[expose] def overPresheafOfHom {S : Scheme.{u}} {M : SchemePresheaf.{u}}
    (p : M ⟶ yoneda.obj S) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := {m : M.obj (op T.unop.left) // p.app (op T.unop.left) m = T.unop.hom}
  map {_ _} φ := ↾fun m ↦ ⟨M.map φ.unop.left.op m.1, by
    have hnat := congrArg (fun k ↦ k m.1) (p.naturality φ.unop.left.op)
    change p.app _ (M.map φ.unop.left.op m.1) = φ.unop.left ≫ p.app _ m.1 at hnat
    rw [hnat, m.2, φ.unop.w]⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun m ↦ Subtype.ext (by
    change M.map (𝟙 (op T.unop.left)) m.1 = m.1; rw [M.map_id]; rfl)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun m ↦ Subtype.ext (by
    change M.map (φ.unop.left.op ≫ ψ.unop.left.op) m.1 =
      M.map ψ.unop.left.op (M.map φ.unop.left.op m.1); rw [M.map_comp]; rfl)

/-- Object evaluation of `overPresheafOfHom p` at `T : (Over S)ᵒᵖ`. -/
@[simp, grind =] theorem overPresheafOfHom_obj {S : Scheme.{u}} {M : SchemePresheaf.{u}}
    (p : M ⟶ yoneda.obj S) (T : (Over S)ᵒᵖ) :
    (overPresheafOfHom p).obj T =
      {m : M.obj (op T.unop.left) // p.app (op T.unop.left) m = T.unop.hom} := rfl

/-- Morphism action of `overPresheafOfHom p` along `φ : T₁ ⟶ T₂` in `(Over S)ᵒᵖ`. -/
@[simp, grind =] theorem overPresheafOfHom_map_apply_val {S : Scheme.{u}} {M : SchemePresheaf.{u}}
    (p : M ⟶ yoneda.obj S) {T₁ T₂ : (Over S)ᵒᵖ} (φ : T₁ ⟶ T₂) (m : (overPresheafOfHom p).obj T₁) :
    (dsimp% (overPresheafOfHom p).map φ m).1 = M.map φ.unop.left.op m.1 := rfl

/-- Canonical isomorphism `overPresheafOfHom (yoneda.map π) ≅ yoneda.obj (Over.mk π)`. -/
@[expose] def overPresheafOfHomYonedaIso {P S : Scheme.{u}} (π : P ⟶ S) :
    overPresheafOfHom (yoneda.map π) ≅ yoneda.obj (Over.mk π) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun m ↦ Over.homMk m.1 m.2, invFun := fun f ↦ ⟨f.left, f.w⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Forward evaluation of `overPresheafOfHomYonedaIso π` at `T : (Over S)ᵒᵖ`. -/
@[simp, grind =] theorem overPresheafOfHomYonedaIso_hom_app_apply {P S : Scheme.{u}} (π : P ⟶ S)
    (T : (Over S)ᵒᵖ) (m : (overPresheafOfHom (yoneda.map π)).obj T) :
    (dsimp% (overPresheafOfHomYonedaIso π).hom.app T m) = Over.homMk m.1 m.2 := rfl

/-- Inverse evaluation of `overPresheafOfHomYonedaIso π` at `T : (Over S)ᵒᵖ`. -/
@[simp, grind =] theorem overPresheafOfHomYonedaIso_inv_app_apply {P S : Scheme.{u}} (π : P ⟶ S)
    (T : (Over S)ᵒᵖ) (f : T.unop ⟶ Over.mk π) :
    (dsimp% (overPresheafOfHomYonedaIso π).inv.app T f) = ⟨f.left, f.w⟩ := rfl

/-- `F : (Over S)ᵒᵖ ⥤ Type (u + 1)` is **represented by an `S`-scheme** `(P, π)`. -/
@[expose] def IsRepresentedBySchemeOver {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type (u + 1))
    (P : Scheme.{u}) (π : P ⟶ S) : Prop :=
  Nonempty (yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F)

/-- `F` is represented by `(P, π)` over `S` iff the universe-lifted functor of points
`yoneda.obj (Over.mk π) ⋙ uliftFunctor` is isomorphic to `F`. -/
@[grind =] theorem isRepresentedBySchemeOver_iff {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type (u + 1)) (P : Scheme.{u}) (π : P ⟶ S) :
    IsRepresentedBySchemeOver F P π ↔
      Nonempty (yoneda.obj (Over.mk π) ⋙ uliftFunctor.{u + 1, u} ≅ F) := Iff.rfl

/-- `F : (Over S)ᵒᵖ ⥤ Type (u + 1)` is **represented by an algebraic space over `S`** `(M, p)`. -/
@[expose] def IsRepresentedByAlgSpaceOver {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type (u + 1))
    (M : SchemePresheaf.{u}) (p : M ⟶ yoneda.obj S) : Prop :=
  Spaces.IsAlgebraicSpace M ∧ Nonempty (overPresheafOfHom p ⋙ uliftFunctor.{u + 1, u} ≅ F)

/-- `F` is represented by an algebraic space `(M, p)` over `S` iff `M` is an algebraic space
and `overPresheafOfHom p ⋙ uliftFunctor` is isomorphic to `F`. -/
@[grind =] theorem isRepresentedByAlgSpaceOver_iff {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type (u + 1)) (M : SchemePresheaf.{u}) (p : M ⟶ yoneda.obj S) :
    IsRepresentedByAlgSpaceOver F M p ↔
      Spaces.IsAlgebraicSpace M ∧
        Nonempty (overPresheafOfHom p ⋙ uliftFunctor.{u + 1, u} ≅ F) := Iff.rfl

/-- Every scheme representation over `S` induces an algebraic-space representation over `S`. -/
theorem IsRepresentedBySchemeOver.toIsRepresentedByAlgSpaceOver {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P : Scheme.{u}} {π : P ⟶ S}
    (h : IsRepresentedBySchemeOver F P π) :
    IsRepresentedByAlgSpaceOver F (yoneda.obj P) (yoneda.map π) :=
  ⟨Spaces.IsAlgebraicSpace.yoneda_obj P, let ⟨e⟩ := h
    ⟨Functor.isoWhiskerRight (overPresheafOfHomYonedaIso π) uliftFunctor.{u + 1, u} ≪≫ e⟩⟩

end RelativeRepresentability

/-! ### 2. Pillar 1 — Cohomological Flatness and Raynaud–Artin Picard Representability -/

section PicardRepresentability

/-- `f : X ⟶ S` is **cohomologically flat in dimension `0`** (with `𝒪_S ≅ f_* 𝒪_X` universally)
if for every base change `g : T ⟶ S`, `(pullback.fst g f).app U` is an isomorphism on all `U`. -/
@[expose] def IsCohomologicallyFlatInDimZero {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (U : T.Opens), IsIso ((pullback.fst g f).app U)

/-- `f : X ⟶ S` is cohomologically flat in dimension `0` iff every base-change pullback map
`(pullback.fst g f).app U` is an isomorphism. -/
@[grind =] theorem isCohomologicallyFlatInDimZero_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    IsCohomologicallyFlatInDimZero f ↔
      ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (U : T.Opens), IsIso ((pullback.fst g f).app U) := Iff.rfl

/-- The identity morphism `𝟙 S` is cohomologically flat in dimension `0`. -/
theorem isCohomologicallyFlatInDimZero_id (S : Scheme.{u}) :
    IsCohomologicallyFlatInDimZero (𝟙 S) := fun _ _ _ ↦ inferInstance

/-- Any qcqs `f : X ⟶ Spec K` over a field `K` with `IsIso f.appTop` is cohomologically flat in
dimension `0`. -/
theorem isCohomologicallyFlatInDimZero_of_isIso_appTop {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [QuasiCompact f] [QuasiSeparated f] [IsIso f.appTop] :
    IsCohomologicallyFlatInDimZero f :=
  fun _ g U ↦ isIso_app_pullback_fst_of_isIso_appTop f g U

/-- Any universally closed quasi-separated geometrically reduced and geometrically connected
`f : X ⟶ Spec K` over a field `K` is cohomologically flat in dimension `0`. -/
theorem isCohomologicallyFlatInDimZero_of_geometricallyReduced_of_geometricallyConnected
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [UniversallyClosed f]
    [QuasiSeparated f] [GeometricallyReduced f] [GeometricallyConnected f] :
    IsCohomologicallyFlatInDimZero f :=
  fun _ g U ↦
    Scheme.Hom.isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected f g U

/-- Underlying `Type (u + 1)`-valued presheaf of `relativePicardFppfSheaf f`. -/
@[expose] noncomputable def relativePicardPresheafType {X S : Scheme.{u}} (f : X ⟶ S) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) :=
  (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat.{u + 1}

/-- `relativePicardPresheafType f` is the underlying `Type (u + 1)`-valued presheaf obtained by
forgetting the abelian group structure on `relativePicardFppfSheaf f`. -/
theorem relativePicardPresheafType_def {X S : Scheme.{u}} (f : X ⟶ S) :
    relativePicardPresheafType f =
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat.{u + 1} := rfl

/-- **Raynaud–Artin representability of the relative Picard functor**:
- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of
  K. Kodaira)*, Univ. Tokyo Press / Princeton Univ. Press, 1969, pp. 21–71,
  DOI `10.1515/9781400871230-003`, Thm. 7.3 (algebraic-space representability) & Lemma 4.2
  (group algebraic spaces locally of finite type over a field are schemes);
- M. Raynaud, *Spécialisation du foncteur de Picard*, *Publ. Math. IHÉS* **38** (1970), 27–76,
  DOI `10.1007/BF02684651`;
- J. P. Murre, *On contravariant functors from the category of pre-schemes over a field into the
  category of abelian groups (with an application to the Picard functor)*, *Publ. Math. IHÉS*
  **23** (1964), 5–43, DOI `10.1007/BF02684309`;
- S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergeb. Math. Grenzgeb. (3) **21**,
  Springer-Verlag, Berlin, 1990, ISBN `978-3-540-50587-7`, DOI `10.1007/978-3-642-51438-8`,
  Thm. 8.3/1 (algebraic-space representability over `S`) and Thm. 8.2/3 (scheme representability
  over a field `k` without assuming geometrically integral fibers).

For proper, flat, locally finitely presented `f : X ⟶ S` cohomologically flat in dimension `0`,
`relativePicardFppfSheaf f` is representable by an algebraic space over `S`, and by a scheme when
`S ≅ Spec k` (`Field k`) and `f` is projective. -/
megatheorem raynaud_artin_picard_representable {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hcf : IsCohomologicallyFlatInDimZero f) :
    ∃ (M : SchemePresheaf.{u}) (p : M ⟶ yoneda.obj S),
      IsRepresentedByAlgSpaceOver (relativePicardPresheafType f) M p ∧
        (∀ (k : Type u) [Field k], Nonempty (S ≅ Spec (.of k)) →
          IsProjective f →
            ∃ (P : Scheme.{u}) (π : P ⟶ S),
              Nonempty (M ≅ yoneda.obj P) ∧
                IsRepresentedBySchemeOver (relativePicardPresheafType f) P π)

/-- Proper flat l.f.p. morphisms cohomologically flat in dim `0` have algebraic-space Picard. -/
@[megatheorem_corollary]
theorem exists_picard_algSpace_of_proper_flat {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hcf : IsCohomologicallyFlatInDimZero f) :
    ∃ (M : SchemePresheaf.{u}) (p : M ⟶ yoneda.obj S),
      IsRepresentedByAlgSpaceOver (relativePicardPresheafType f) M p :=
  let ⟨M, p, hM, _⟩ := raynaud_artin_picard_representable f hcf; ⟨M, p, hM⟩

/-- Projective flat morphisms over a field cohomologically flat in dim `0` have scheme Picard. -/
@[megatheorem_corollary]
theorem exists_picard_scheme_of_projective_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProjective f] [Flat f] [LocallyOfFinitePresentation f]
    (hcf : IsCohomologicallyFlatInDimZero f) :
    ∃ (P : Scheme.{u}) (π : P ⟶ Spec (.of k)),
      IsRepresentedBySchemeOver (relativePicardPresheafType f) P π := by
  obtain ⟨_, _, _, hproj⟩ := raynaud_artin_picard_representable f hcf
  obtain ⟨P, π, _, hP⟩ := hproj k ⟨Iso.refl _⟩ inferInstance; exact ⟨P, π, hP⟩

/-- The representing Picard algebraic space defines a Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isDeligneMumfordStack_discrete_picard {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hcf : IsCohomologicallyFlatInDimZero f) :
    ∃ (M : SchemePresheaf.{u}) (p : M ⟶ yoneda.obj S),
      IsRepresentedByAlgSpaceOver (relativePicardPresheafType f) M p ∧
        IsDeligneMumfordStack (discreteSchPseudofunctor M) := by
  obtain ⟨M, p, hM, _⟩ := raynaud_artin_picard_representable f hcf
  exact ⟨M, p, hM, isDeligneMumfordStack_discrete_of_isAlgebraicSpace hM.1⟩

/-- For `𝟙 S`, the relative Picard presheaf `Pic(T ×_S S) / Pic(T)` is trivial on every `T`. -/
theorem subsingleton_relativePicardPresheaf_id (S : Scheme.{u}) (T : (Over S)ᵒᵖ) :
    Subsingleton ((relativePicardPresheaf (𝟙 S)).obj T) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  refine QuotientGroup.eq.mpr ⟨LineBundleClass.pullback (inv (pullback.fst T.unop.hom (𝟙 S)))
    (a⁻¹ * b), ?_⟩
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, IsIso.hom_inv_id,
    LineBundleClass.pullback_id]

/-- Base case (under standard Lean axioms) 1: `relativePicardFppfSheaf (𝟙 S)` is represented by `(S,
𝟙 S)`. -/
theorem isRepresentedBySchemeOver_relativePicard_id (S : Scheme.{u}) :
    IsRepresentedBySchemeOver (relativePicardPresheafType (𝟙 S)) S (𝟙 S) := by
  have hsub : ∀ T : (Over S)ᵒᵖ, Subsingleton ((relativePicardAddPresheaf (𝟙 S)).obj T) := fun T ↦ by
    have h := subsingleton_relativePicardPresheaf_id S T; rw [relativePicardAddPresheaf_eq]
    exact ⟨fun a b ↦ Additive.toMul.injective (@Subsingleton.elim _ h a.toMul b.toMul)⟩
  let pt : AddCommGrpCat.{u + 1} := AddCommGrpCat.of PUnit.{u + 2}
  let ePre : relativePicardAddPresheaf (𝟙 S) ≅ (Functor.const (Over S)ᵒᵖ).obj pt :=
    NatIso.ofComponents (fun T ↦ (AddEquiv.ofBijective (0 : _ →+ PUnit.{u + 2})
      ⟨fun a b _ ↦ @Subsingleton.elim _ (hsub T) a b,
        fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩).toAddCommGrpIso)
      (fun {_ _} _ ↦ by ext _; exact Subsingleton.elim (α := PUnit.{u + 2}) _ _)
  have : IsIso (toSheafify (Scheme.fppfTopology.over S) (relativePicardAddPresheaf (𝟙 S))) :=
    isIso_toSheafify _ ((Presheaf.isSheaf_of_iso_iff ePre).mpr (Presheaf.isSheaf_of_isTerminal _
      (IsTerminal.ofUniqueHom (fun _ ↦ AddCommGrpCat.ofHom 0) (fun _ _ ↦ by ext _))))
  let eSh : (relativePicardFppfSheaf (𝟙 S)).obj ≅ (Functor.const (Over S)ᵒᵖ).obj pt :=
    eqToIso (relativePicardFppfSheaf_obj (𝟙 S)) ≪≫ (asIso (toSheafify _ _)).symm ≪≫ ePre
  refine ⟨NatIso.ofComponents (fun T ↦ Equiv.toIso
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ULift.up (Over.homMk T.unop.hom (Category.comp_id T.unop.hom))
        left_inv := fun ⟨f⟩ ↦ congrArg ULift.up (Over.OverMorphism.ext (by
          have hw := f.w; simp only [Over.mk_hom] at hw; exact hw.symm))
        right_inv := fun _ ↦ Subsingleton.elim (α := PUnit.{u + 2}) _ _ })
      (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subsingleton.elim (α := PUnit.{u + 2}) _ _) ≪≫
    Functor.isoWhiskerRight eSh.symm (forget AddCommGrpCat.{u + 1})⟩

/-- Base case (under standard Lean axioms): `relativePicardFppfSheaf (𝟙 S)` is represented by
`(yoneda.obj S, 𝟙)`. -/
theorem isRepresentedByAlgSpaceOver_relativePicard_id (S : Scheme.{u}) :
    IsRepresentedByAlgSpaceOver (relativePicardPresheafType (𝟙 S))
      (yoneda.obj S) (𝟙 (yoneda.obj S)) := by
  simpa only [yoneda.map_id] using
    (isRepresentedBySchemeOver_relativePicard_id S).toIsRepresentedByAlgSpaceOver

/-- Under standard Lean axioms, concrete base case 2a: `relativePicardFppfSheaf (𝟙 (Spec ℚ))` is
represented. -/
theorem isRepresentedBySchemeOver_relativePicard_id_spec_rat :
    IsRepresentedBySchemeOver
      (relativePicardPresheafType (𝟙 (Spec (CommRingCat.of (ULift.{u} ℚ)))))
      (Spec (CommRingCat.of (ULift.{u} ℚ))) (𝟙 _) :=
  isRepresentedBySchemeOver_relativePicard_id _

/-- Under standard Lean axioms, concrete base case 2b: `relativePicardFppfSheaf (𝟙 𝔸¹_ℚ)` is
represented by `𝔸¹_ℚ`. -/
theorem isRepresentedBySchemeOver_relativePicard_id_affineLine_rat :
    IsRepresentedBySchemeOver
      (relativePicardPresheafType (𝟙 (Spec (CommRingCat.of (Polynomial (ULift.{u} ℚ))))))
      (Spec (CommRingCat.of (Polynomial (ULift.{u} ℚ)))) (𝟙 _) :=
  isRepresentedBySchemeOver_relativePicard_id _

private lemma not_finite_polynomial_of_field (k : Type u) [Field k] :
    ¬ Module.Finite k (Polynomial k) := by
  intro hfin; obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  let N : ℕ := (s.image Polynomial.natDegree).sup id + 1
  have hdeg : ∀ p ∈ Submodule.span k (s : Set (Polynomial k)), p.natDegree < N := by
    intro p hp; induction hp using Submodule.span_induction with
    | mem x hx => exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hx))
    | zero => simp [N]
    | add x y _ _ hx hy => exact lt_of_le_of_lt (Polynomial.natDegree_add_le x y) (max_lt hx hy)
    | smul a x _ hx => exact lt_of_le_of_lt (Polynomial.natDegree_smul_le a x) hx
  have hXN : (X ^ N : Polynomial k).natDegree < N := hdeg (X ^ N) (by rw [hs]; trivial)
  rw [Polynomial.natDegree_X_pow] at hXN; exact lt_irrefl N hXN

/-- Sharpness (under standard Lean axioms) counterexample 1 for Pillar 1: `𝔸¹_ℚ ⟶ Spec ℚ` is flat
and locally of finite presentation, yet fails `IsProper`. -/
theorem not_isProper_affineLine_rat :
    let k := ULift.{u} ℚ
    let f : Spec (CommRingCat.of (Polynomial k)) ⟶ Spec (CommRingCat.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
    Flat f ∧ LocallyOfFinitePresentation f ∧ ¬ IsProper f := by
  intro k f; refine ⟨inferInstance, ?_, fun hprop ↦ not_finite_polynomial_of_field k ?_⟩
  · rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finitePresentation_algebraMap]; infer_instance
  · have hfin : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hprop, inferInstance⟩
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap] at hfin; exact hfin

/-- Sharpness (under standard Lean axioms) counterexample 2 for Pillar 1: `∅ ⟶ Spec ℚ` is proper,
flat, and locally of finite presentation, yet fails `IsCohomologicallyFlatInDimZero`. -/
theorem not_isCohomologicallyFlatInDimZero_empty_to_spec_rat :
    let S : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℚ))
    let f : (⊥_ Scheme.{u}) ⟶ S := initial.to S
    IsProper f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧
      ¬ IsCohomologicallyFlatInDimZero f := by
  intro S f; refine ⟨inferInstance, inferInstance, inferInstance, fun hcf ↦ ?_⟩
  let P : Scheme.{u} := pullback (𝟙 S) f
  have hiso : IsIso ((pullback.fst (𝟙 S) f).app ⊤) := hcf (𝟙 S) ⊤
  have hempty : IsEmpty P := ⟨fun x ↦ isEmptyElim ((pullback.snd (𝟙 S) f) x)⟩
  have : Subsingleton Γ(P, (pullback.fst (𝟙 S) f) ⁻¹ᵁ ⊤) := by
    rw [show (pullback.fst (𝟙 S) f) ⁻¹ᵁ ⊤ = (⊥ : P.Opens) by ext x; exact isEmptyElim x]
    infer_instance
  have : Subsingleton Γ(S, ⊤) := Function.Injective.subsingleton
    (ConcreteCategory.bijective_of_isIso ((pullback.fst (𝟙 S) f).app ⊤)).1
  have : Subsingleton (ULift.{u} ℚ) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℚ))).commRingCatIsoToRingEquiv.symm.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ULift.{u} ℚ) 1)

end PicardRepresentability

/-! ### 3. Pillar 2 — Grothendieck Quot and Hilbert Schemes -/

section GrothendieckQuot

/-- `𝒢 : Y.Modules` is **relatively flat** over `π : Y ⟶ T` if every stalk `𝒢_y` is flat over
`𝒪_{T, π(y)}` via `π.stalkMap y`. -/
@[expose] def IsRelativelyFlat {Y T : Scheme.{u}} (π : Y ⟶ T) (𝒢 : Y.Modules) : Prop :=
  ∀ y : Y,
    @Module.Flat (T.presheaf.stalk (π y)) (𝒢.presheaf.stalk y) _ _
      (Module.compHom _ (π.stalkMap y).hom)

/-- `𝒢` is relatively flat over `π : Y ⟶ T` iff every stalk `𝒢_y` is a flat
`𝒪_{T, π(y)}`-module via `π.stalkMap y`. -/
@[grind =] theorem isRelativelyFlat_iff {Y T : Scheme.{u}} (π : Y ⟶ T) (𝒢 : Y.Modules) :
    IsRelativelyFlat π 𝒢 ↔
      ∀ y : Y,
        @Module.Flat (T.presheaf.stalk (π y)) (𝒢.presheaf.stalk y) _ _
          (Module.compHom _ (π.stalkMap y).hom) := Iff.rfl

private lemma module_flat_of_isLocalization_tower {R S M : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (P : Submonoid R) [IsLocalization P S] [Module.Flat R M] : Module.Flat S M := by
  have hloc : IsLocalizedModule P (LinearMap.id : M →ₗ[R] M) :=
    { map_units := fun s ↦ by
        let u : Sˣ := (IsLocalization.map_units S s).unit
        let invMap : Module.End R M :=
          { toFun := fun m ↦ (↑u⁻¹ : S) • m, map_add' := fun _ _ ↦ smul_add _ _ _
            map_smul' := fun r m ↦ by
              simp only [RingHom.id_apply]
              rw [← algebraMap_smul S r, ← smul_assoc, smul_eq_mul, mul_comm, ← smul_eq_mul,
                smul_assoc, algebraMap_smul] }
        refine ⟨⟨Algebra.lsmul R R M (s : R), invMap, LinearMap.ext fun m ↦ ?_,
          LinearMap.ext fun m ↦ ?_⟩, rfl⟩
        · change (s : R) • ((↑u⁻¹ : S) • m) = m
          rw [← algebraMap_smul S (s : R), ← smul_assoc, smul_eq_mul,
            show algebraMap R S s = (u : S) from (IsLocalization.map_units S s).unit_spec.symm,
            Units.mul_inv u, one_smul]
        · change (↑u⁻¹ : S) • ((s : R) • m) = m
          rw [← algebraMap_smul S (s : R), ← smul_assoc, smul_eq_mul,
            show algebraMap R S s = (u : S) from (IsLocalization.map_units S s).unit_spec.symm,
            Units.inv_mul u, one_smul]
      surj := fun m ↦ ⟨⟨m, 1⟩, by simp⟩, exists_of_eq := fun h ↦ ⟨1, by simpa using h⟩ }
  exact Module.Flat.of_linearEquiv
    (IsLocalizedModule.isBaseChange P S (LinearMap.id : M →ₗ[R] M)).equiv.symm

private lemma germ_appLE_eq_stalkMap {Y T : Scheme.{u}} (f : Y ⟶ T) (U : T.Opens) (V : Y.Opens)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : Y) (hyV : y ∈ V) :
    f.appLE U V hVU ≫ Y.presheaf.germ V y hyV =
      T.presheaf.germ U (f y) (show f y ∈ U from hVU hyV) ≫ f.stalkMap y := by
  rw [Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res, ← f.germ_stalkMap U y (hVU hyV)]

/-- Base-change stability of `IsRelativelyFlat` for quasi-coherent sheaves. -/
theorem IsRelativelyFlat.pullback {Y T Y' T' : Scheme.{u}} {g : Y' ⟶ Y} {f' : Y' ⟶ T'}
    {f : Y ⟶ T} {φ : T' ⟶ T} (H : IsPullback g f' f φ) (𝒢 : Y.Modules) [𝒢.IsQuasicoherent]
    (h𝒢 : IsRelativelyFlat f 𝒢) :
    IsRelativelyFlat f' ((Scheme.Modules.pullback g).obj 𝒢) := by
  intro y'
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, htU, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (φ (f' y'))) isOpen_univ
  obtain ⟨_, ⟨U'₀, hU'₀, rfl⟩, ht'U', hU'U₀⟩ :=
    T'.isBasis_affineOpens.exists_subset_of_mem_open htU (U₀.2.preimage φ.continuous)
  have hgy : g y' ∈ f ⁻¹ᵁ U₀ := by
    change f (g y') ∈ U₀
    have hw : (g ≫ f) y' = (f' ≫ φ) y' := congrFun (congrArg (fun k ↦ k.base) H.w) y'
    simpa [Scheme.Hom.comp_apply] using hw ▸ hU'U₀ ht'U'
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hgyV, hVU₀⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hgy (U₀.2.preimage f.continuous)
  let U : T.Opens := U₀; let U' : T'.Opens := U'₀; let V : Y.Opens := V₀
  have hU : IsAffineOpen U := hU₀; have hU' : IsAffineOpen U' := hU'₀
  have hV : IsAffineOpen V := hV₀; have hU'U : U' ≤ φ ⁻¹ᵁ U := hU'U₀; have hVU : V ≤ f ⁻¹ᵁ U := hVU₀
  let V' : Y'.Opens := g ⁻¹ᵁ V ⊓ f' ⁻¹ᵁ U'; have hy'V' : y' ∈ V' := ⟨hgyV, ht'U'⟩
  let R := Γ(T, U); let R' := Γ(T', U'); let M' := (Scheme.Modules.pullback g).obj 𝒢
  let : Algebra R R' := (φ.appLE U U' hU'U).hom.toAlgebra
  let : Algebra R Γ(Y, V) := (f.appLE U V hVU).hom.toAlgebra
  let : Algebra R' Γ(Y', V') := (f'.appLE U' V' inf_le_right).hom.toAlgebra
  let : Module R Γ(𝒢, V) := Module.compHom _ (algebraMap R Γ(Y, V))
  let : Module R' Γ(M', V') := Module.compHom _ (algebraMap R' Γ(Y', V'))
  let : Module R Γ(M', V') := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R Γ(Y, V) Γ(𝒢, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R' Γ(Y', V') Γ(M', V') := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R' Γ(M', V') := .of_algebraMap_smul fun _ _ ↦ rfl
  have hflatV : Module.Flat R Γ(𝒢, V) := by
    let xP (P : Ideal Γ(Y, V)) [P.IsMaximal] : V := hV.isoSpec.inv ⟨P, inferInstance⟩
    let modR (P : Ideal Γ(Y, V)) [P.IsMaximal] : Module R (𝒢.presheaf.stalk (xP P).1) :=
      Module.compHom _ ((T.presheaf.germ U (f (xP P).1) (hVU (xP P).2) ≫ f.stalkMap (xP P).1).hom)
    exact @Module.flat_of_isLocalized_maximal R Γ(Y, V) _ _ _ Γ(𝒢, V) _ _ _ inferInstance
      (fun P _ ↦ 𝒢.presheaf.stalk (xP P).1) _ (fun P _ ↦ modR P)
      (fun P _ ↦ 𝒢.moduleSectionStalk (xP P)) (fun P _ ↦ by
        let : Module R (𝒢.presheaf.stalk (xP P).1) := modR P
        let : Module Γ(Y, V) (𝒢.presheaf.stalk (xP P).1) := 𝒢.moduleSectionStalk (xP P)
        refine .of_algebraMap_smul fun r m ↦ ?_
        change (Y.presheaf.germ V (xP P).1 (xP P).2 ((f.appLE U V hVU).hom r)) • m = _
        congr 1; exact congrArg (fun k : R ⟶ Y.presheaf.stalk (xP P).1 ↦ k.hom r)
          (germ_appLE_eq_stalkMap f U V hVU (xP P).1 (xP P).2))
      (fun P _ ↦ 𝒢.germₗ (xP P)) (fun P _ ↦ by
        have hxP : (hV.primeIdealOf (xP P)).asIdeal = P :=
          congrArg PrimeSpectrum.asIdeal (Scheme.inv_hom_apply hV.isoSpec ⟨P, inferInstance⟩)
        simpa only [hxP] using 𝒢.isLocalizedModule_germₗ (xP P) hV) (fun P _ ↦ by
        let y := (xP P).1; have hy : f y ∈ U := hVU (xP P).2
        let : Algebra R (T.presheaf.stalk (f y)) := (T.presheaf.germ U (f y) hy).hom.toAlgebra
        have := hU.isLocalization_stalk ⟨f y, hy⟩
        have : Module.Flat R (T.presheaf.stalk (f y)) :=
          IsLocalization.flat _ (hU.primeIdealOf ⟨f y, hy⟩).asIdeal.primeCompl
        let : Module (T.presheaf.stalk (f y)) (𝒢.presheaf.stalk y) :=
          Module.compHom _ (f.stalkMap y).hom
        have : Module.Flat (T.presheaf.stalk (f y)) (𝒢.presheaf.stalk y) := h𝒢 y
        let : Module R (𝒢.presheaf.stalk y) := modR P
        have : IsScalarTower R (T.presheaf.stalk (f y)) (𝒢.presheaf.stalk y) :=
          .of_algebraMap_smul fun _ _ ↦ rfl
        exact Module.Flat.trans R (T.presheaf.stalk (f y)) (𝒢.presheaf.stalk y))
  have hbc := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g 𝒢 H hU hU' hU'U hVU hV rfl
  have : Module.Flat R' Γ(M', V') := Module.Flat.of_linearEquiv hbc.equiv.symm
  have hV'_aff : IsAffineOpen V' := by
    have : IsAffine V.toScheme := hV
    have : IsIso U.toSpecΓ := inferInstanceAs (IsIso hU.isoSpec.hom)
    have : IsIso U'.toSpecΓ := inferInstanceAs (IsIso hU'.isoSpec.hom)
    have hHV := (Scheme.Hom.isPullback_resLE H hU'U hVU rfl).paste_vert
      (IsPullback.of_vert_isIso ⟨(Scheme.Opens.toSpecΓ_SpecMap_appLE φ U U' hU'U).symm⟩)
    have : IsAffineHom (g.resLE V V' inf_le_left) :=
      MorphismProperty.of_isPullback hHV.flip inferInstance
    exact isAffine_of_isAffineHom (g.resLE V V' inf_le_left)
  let : Algebra Γ(Y', V') (Y'.presheaf.stalk y') := (Y'.presheaf.germ V' y' hy'V').hom.toAlgebra
  have := hV'_aff.isLocalization_stalk ⟨y', hy'V'⟩
  have : Module.Flat Γ(Y', V') (Y'.presheaf.stalk y') :=
    IsLocalization.flat _ (hV'_aff.primeIdealOf ⟨y', hy'V'⟩).asIdeal.primeCompl
  let : Algebra R' (T'.presheaf.stalk (f' y')) := (T'.presheaf.germ U' (f' y') ht'U').hom.toAlgebra
  let : Algebra R' (Y'.presheaf.stalk y') :=
    (T'.presheaf.germ U' (f' y') ht'U' ≫ f'.stalkMap y').hom.toAlgebra
  let : Module (T'.presheaf.stalk (f' y')) (M'.presheaf.stalk y') :=
    Module.compHom _ (f'.stalkMap y').hom
  let : Module R' (M'.presheaf.stalk y') :=
    Module.compHom _ ((T'.presheaf.germ U' (f' y') ht'U' ≫ f'.stalkMap y').hom)
  let : Module Γ(Y', V') (M'.presheaf.stalk y') := M'.moduleSectionStalk ⟨y', hy'V'⟩
  have hst : ∀ r : R', (Y'.presheaf.germ V' y' hy'V' ((f'.appLE U' V' inf_le_right).hom r)) =
      (T'.presheaf.germ U' (f' y') ht'U' ≫ f'.stalkMap y').hom r := fun r ↦
    congrArg (fun k : R' ⟶ Y'.presheaf.stalk y' ↦ k.hom r)
      (germ_appLE_eq_stalkMap f' U' V' inf_le_right y' hy'V')
  have : IsScalarTower R' Γ(Y', V') (Y'.presheaf.stalk y') := .of_algebraMap_smul fun r a ↦ by
    change (Y'.presheaf.germ V' y' hy'V' ((f'.appLE U' V' inf_le_right).hom r)) * a = _
    rw [hst r]; rfl
  have : IsScalarTower R' Γ(Y', V') (M'.presheaf.stalk y') := .of_algebraMap_smul fun r m ↦ by
    change (Y'.presheaf.germ V' y' hy'V' ((f'.appLE U' V' inf_le_right).hom r)) • m = _
    rw [hst r]; rfl
  have : IsScalarTower Γ(Y', V') (Y'.presheaf.stalk y') (M'.presheaf.stalk y') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R' (Y'.presheaf.stalk y') (M'.presheaf.stalk y') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R' (T'.presheaf.stalk (f' y')) (M'.presheaf.stalk y') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat R' (TensorProduct Γ(Y', V') (Y'.presheaf.stalk y') Γ(M', V')) :=
    Module.Flat.tensorProduct_of_flat (R := R') (B := Γ(Y', V')) (M := Γ(M', V')) _
  have : Module.Flat R' (M'.presheaf.stalk y') := Module.Flat.of_linearEquiv
    ((M'.isBaseChange_germₗ ⟨y', hy'V'⟩ hV'_aff).equiv.restrictScalars R').symm
  have := hU'.isLocalization_stalk ⟨f' y', ht'U'⟩
  exact module_flat_of_isLocalization_tower
    (P := (hU'.primeIdealOf ⟨f' y', ht'U'⟩).asIdeal.primeCompl)

/-- The `m`-th tensor twist `M ⊗ L^{⊗ m}` of a sheaf of modules `M` by `L`. -/
@[expose] noncomputable def twistSheaf {Y : Scheme.{u}} (M L : Y.Modules) : ℕ → Y.Modules
  | 0 => M
  | m + 1 => twistSheaf M L m ⊗ L

/-- The zeroth tensor twist `twistSheaf M L 0` equals `M`. -/
@[simp, grind =] theorem twistSheaf_zero {Y : Scheme.{u}} (M L : Y.Modules) :
    twistSheaf M L 0 = M := rfl

/-- The `(m + 1)`-st tensor twist `twistSheaf M L (m + 1)` equals `twistSheaf M L m ⊗ L`. -/
@[simp, grind =] theorem twistSheaf_succ {Y : Scheme.{u}} (M L : Y.Modules) (m : ℕ) :
    twistSheaf M L (m + 1) = twistSheaf M L m ⊗ L := rfl

/-- Twisting a quasi-coherent module by a quasi-coherent module preserves quasi-coherence. -/
instance isQuasicoherent_twistSheaf {Y : Scheme.{u}} (M L : Y.Modules) [M.IsQuasicoherent]
    [L.IsQuasicoherent] : ∀ m : ℕ, (twistSheaf M L m).IsQuasicoherent
  | 0 => inferInstanceAs M.IsQuasicoherent
  | m + 1 =>
    have := isQuasicoherent_twistSheaf M L m
    Scheme.Modules.isQuasicoherent_tensorObj (X := Y) (twistSheaf M L m) L

/-- Congruence isomorphism for `twistSheaf`. -/
@[expose] noncomputable def twistSheafCongr {Y : Scheme.{u}} {M₁ M₂ L₁ L₂ : Y.Modules}
    (eM : M₁ ≅ M₂) (eL : L₁ ≅ L₂) : ∀ m : ℕ, twistSheaf M₁ L₁ m ≅ twistSheaf M₂ L₂ m
  | 0 => eM
  | m + 1 => twistSheafCongr eM eL m ⊗ᵢ eL

/-- Pulling back `twistSheaf M L m` commutes with twisting when `L` is quasi-coherent. -/
@[expose] noncomputable def pullbackTwistSheafIso {Z Y : Scheme.{u}} (h : Z ⟶ Y) (M L : Y.Modules)
    [L.IsQuasicoherent] :
    ∀ m : ℕ, (Scheme.Modules.pullback h).obj (twistSheaf M L m) ≅
      twistSheaf ((Scheme.Modules.pullback h).obj M) ((Scheme.Modules.pullback h).obj L) m
  | 0 => Iso.refl _
  | m + 1 =>
    (Scheme.Modules.pullbackTensorRightIso h L).app (twistSheaf M L m) ≪≫
      (pullbackTwistSheafIso h M L m ⊗ᵢ Iso.refl _)

/-- A sheaf `𝒢` on a `k`-scheme `Y` has **Hilbert polynomial `P`** relative to `L`. -/
@[expose] def HasHilbertPolynomialOverField (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] (𝒢 L : Y.Modules) (P : Polynomial ℚ) : Prop :=
  ∃ d : ℕ,
    (∀ m : ℕ, ∀ i ≥ d, Subsingleton (Scheme.Modules.Cohomology (twistSheaf 𝒢 L m) i)) ∧
    (∀ m : ℕ, ∀ i < d, FiniteDimensional k (Scheme.Modules.Cohomology (twistSheaf 𝒢 L m) i)) ∧
    (∀ m : ℕ, (Scheme.Modules.eulerCharBelow k Y (twistSheaf 𝒢 L m) d : ℚ) = P.eval (m : ℚ))

/-- Characterization of `HasHilbertPolynomialOverField k Y 𝒢 L P` in terms of uniform cohomology
vanishing above some degree `d`, finite-dimensionality below `d`, and the Euler characteristic
identity `χ(𝒢 ⊗ L^{⊗ m}) = P(m)`. -/
@[grind =] theorem hasHilbertPolynomialOverField_iff (k : Type u) [Field k]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] (𝒢 L : Y.Modules) (P : Polynomial ℚ) :
    HasHilbertPolynomialOverField k Y 𝒢 L P ↔
      ∃ d : ℕ,
        (∀ m : ℕ, ∀ i ≥ d, Subsingleton (Scheme.Modules.Cohomology (twistSheaf 𝒢 L m) i)) ∧
        (∀ m : ℕ, ∀ i < d, FiniteDimensional k (Scheme.Modules.Cohomology (twistSheaf 𝒢 L m) i)) ∧
        (∀ m : ℕ, (Scheme.Modules.eulerCharBelow k Y (twistSheaf 𝒢 L m) d : ℚ) =
          P.eval (m : ℚ)) := Iff.rfl

/-- `𝒢` on `X_T = T ×_S X` has **fiberwise Hilbert polynomial `P`** relative to `ℒ`. -/
@[expose] def HasFiberwiseHilbertPolynomial {X S : Scheme.{u}} (f : X ⟶ S) (ℒ : InvertibleSheaf X)
    (P : Polynomial ℚ) {T : Over S} (𝒢 : (pullback T.hom f).Modules) : Prop :=
  ∀ t : T.left,
    @HasHilbertPolynomialOverField (T.left.residueField t) _ ((pullback.fst T.hom f).fiber t)
      ((pullback.fst T.hom f).fiberOverSpecResidueField t)
      ((Scheme.Modules.pullback ((pullback.fst T.hom f).fiberι t)).obj 𝒢)
      ((Scheme.Modules.pullback ((pullback.fst T.hom f).fiberι t ≫ pullback.snd T.hom f)).obj ℒ.obj)
      P

/-- `𝒢` has fiberwise Hilbert polynomial `P` relative to `ℒ` iff on every fiber over `t : T.left`
its pullback has Hilbert polynomial `P` relative to the pullback of `ℒ`. -/
@[grind =] theorem hasFiberwiseHilbertPolynomial_iff {X S : Scheme.{u}} (f : X ⟶ S)
    (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) {T : Over S} (𝒢 : (pullback T.hom f).Modules) :
    HasFiberwiseHilbertPolynomial f ℒ P 𝒢 ↔
      ∀ t : T.left,
        @HasHilbertPolynomialOverField (T.left.residueField t) _ ((pullback.fst T.hom f).fiber t)
          ((pullback.fst T.hom f).fiberOverSpecResidueField t)
          ((Scheme.Modules.pullback ((pullback.fst T.hom f).fiberι t)).obj 𝒢)
          ((Scheme.Modules.pullback
            ((pullback.fst T.hom f).fiberι t ≫ pullback.snd T.hom f)).obj ℒ.obj) P := Iff.rfl

/-- The base-change square of `Over.pullback f` along `φ : T' ⟶ T` is cartesian. -/
theorem isPullback_overPullback {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S} (φ : T' ⟶ T) :
    IsPullback ((Over.pullback f).map φ).left (pullback.fst T'.hom f) (pullback.fst T.hom f)
      φ.left := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback T.hom f).flip
  have h : ((Over.pullback f).map φ).left ≫ pullback.snd T.hom f = pullback.snd T'.hom f :=
    pullback.lift_snd _ _ _
  have hw : φ.left ≫ T.hom = T'.hom := φ.w
  simpa only [h, hw] using (IsPullback.of_hasPullback T'.hom f).flip

/-- Base-change invariance of `HasFiberwiseHilbertPolynomial` under `φ : T' ⟶ T`. -/
theorem HasFiberwiseHilbertPolynomial.pullback {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) {T' T : Over S} (φ : T' ⟶ T)
    (𝒢 : (pullback T.hom f).Modules) [𝒢.IsQuasicoherent]
    (h : HasFiberwiseHilbertPolynomial f ℒ P 𝒢) :
    HasFiberwiseHilbertPolynomial f ℒ P
      ((Scheme.Modules.pullback ((Over.pullback f).map φ).left).obj 𝒢) := by
  intro t'
  let g := ((Over.pullback f).map φ).left; let fT := pullback.fst T.hom f
  let fT' := pullback.fst T'.hom f; let t := φ.left t'; let H_φ := isPullback_overPullback f φ
  let hfib : fT'.fiber t' ⟶ fT.fiber t :=
    pullback.map _ _ _ _ g (Spec.map (φ.left.residueFieldMap t')) φ.left H_φ.w.symm
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ.left t').symm
  let : Algebra (T.left.residueField t) (T'.left.residueField t') :=
    (φ.left.residueFieldMap t').hom.toAlgebra
  let := fT.fiberOverSpecResidueField t; let := fT'.fiberOverSpecResidueField t'
  have H_fib : IsPullback hfib (fT'.fiber t' ↘ Spec (.of (T'.left.residueField t')))
      (fT.fiber t ↘ Spec (.of (T.left.residueField t)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (T.left.residueField t) (T'.left.residueField t')))) :=
    isPullback_fiberToSpecResidueField_of_isPullback H_φ t'
  have : IsProper fT := inferInstance
  have : IsProper (fT.fiber t ↘ Spec (.of (T.left.residueField t))) :=
    inferInstanceAs (IsProper (pullback.snd fT (T.left.fromSpecResidueField t)))
  have : CompactSpace (fT.fiber t) :=
    QuasiCompact.compactSpace_of_compactSpace (fT.fiber t ↘ Spec (.of (T.left.residueField t)))
  have : QuasiSeparatedSpace (fT.fiber t) :=
    quasiSeparatedSpace_of_quasiSeparated (fT.fiber t ↘ Spec (.of (T.left.residueField t)))
  have hcomp_ι : hfib ≫ fT.fiberι t = fT'.fiberι t' ≫ g := pullback.lift_fst _ _ _
  have hcomp_p : hfib ≫ fT.fiberι t ≫ pullback.snd T.hom f =
      fT'.fiberι t' ≫ pullback.snd T'.hom f := by
    rw [← Category.assoc, hcomp_ι, Category.assoc]
    exact congrArg (fT'.fiberι t' ≫ ·) (pullback.lift_snd _ _ _)
  let 𝒢_t := (Scheme.Modules.pullback (fT.fiberι t)).obj 𝒢
  let ℒ_t := (Scheme.Modules.pullback (fT.fiberι t ≫ pullback.snd T.hom f)).obj ℒ.obj
  have : ℒ.obj.IsQuasicoherent :=
    let : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) ℒ.obj := ℒ.property
    have : ℒ.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (R := X.ringCatSheaf) (M := ℒ.obj)
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation ℒ.obj
  have : ℒ_t.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback _ ℒ.obj
  have : 𝒢_t.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback _ 𝒢
  let eG := (Scheme.Modules.pullbackComp hfib (fT.fiberι t)).app 𝒢 ≪≫
    (Scheme.Modules.pullbackCongr hcomp_ι).app 𝒢 ≪≫
    (Scheme.Modules.pullbackComp (fT'.fiberι t') g).symm.app 𝒢
  let eL := (Scheme.Modules.pullbackComp hfib (fT.fiberι t ≫ pullback.snd T.hom f)).app ℒ.obj ≪≫
    (Scheme.Modules.pullbackCongr hcomp_p).app ℒ.obj
  let eTw (m : ℕ) := pullbackTwistSheafIso hfib 𝒢_t ℒ_t m ≪≫ twistSheafCongr eG eL m
  obtain ⟨d, hvan, hfd, heul⟩ := h t
  refine ⟨d, fun m i hi ↦ ?_, fun m i hi ↦ ?_, fun m ↦ ?_⟩
  · have : Subsingleton (Scheme.Modules.Cohomology (twistSheaf 𝒢_t ℒ_t m) i) := hvan m i hi
    have : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback hfib).obj (twistSheaf 𝒢_t ℒ_t m)) i) :=
      (cohomologyBaseChangeLinearEquiv H_fib (twistSheaf 𝒢_t ℒ_t m) i).symm.subsingleton
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso (T'.left.residueField t')
      (eTw m) i).symm.subsingleton
  · have : FiniteDimensional (T.left.residueField t)
        (Scheme.Modules.Cohomology (twistSheaf 𝒢_t ℒ_t m) i) := hfd m i hi
    have := finiteDimensional_cohomology_pullback_of_isPullback H_fib (twistSheaf 𝒢_t ℒ_t m) i
    exact (Scheme.Modules.finiteDimensional_cohomology_congr (T'.left.residueField t')
      (eTw m) i).mp inferInstance
  · have hcongr := Scheme.Modules.eulerCharBelow_congr (T'.left.residueField t') (eTw m) d
    have hpb_eul := eulerCharBelow_pullback_eq_of_isPullback H_fib (twistSheaf 𝒢_t ℒ_t m) d
    change (Scheme.Modules.eulerCharBelow (T'.left.residueField t') (fT'.fiber t')
      (twistSheaf ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback (fT'.fiberι t')).obj 𝒢)
        ((Scheme.Modules.pullback (fT'.fiberι t' ≫ pullback.snd T'.hom f)).obj ℒ.obj) m) d : ℚ) = _
    rw [← hcongr, hpb_eul]; exact heul m

/-- Pseudofunctorial identity coherence for pulling back module quotients. -/
theorem pullback_quot_map_id_coh {X Y : Scheme.{u}} {g : Y ⟶ Y} {q : Y ⟶ X}
    (hgid : g = 𝟙 Y) (hg : g ≫ q = q) (ℱ₀ : X.Modules) {𝒢 : Y.Modules}
    (α : (Scheme.Modules.pullback q).obj ℱ₀ ⟶ 𝒢) :
    (Scheme.Modules.pullbackCongr hg).symm.hom.app ℱ₀ ≫
      (Scheme.Modules.pullbackComp g q).inv.app ℱ₀ ≫ (Scheme.Modules.pullback g).map α ≫
      (Scheme.Modules.pullbackCongr hgid).hom.app 𝒢 ≫
      (Scheme.Modules.pullbackId Y).hom.app 𝒢 = α := by
  subst hgid
  have hnat := ((Scheme.Modules.pullbackId Y).hom.naturality α).symm
  have h1 : (Scheme.Modules.pullbackCongr (rfl : 𝟙 Y = 𝟙 Y)).hom.app 𝒢 = 𝟙 _ := rfl
  rw [h1, Category.id_comp ((Scheme.Modules.pullbackId Y).hom.app 𝒢), ← hnat]
  have hru : (Scheme.Modules.pullbackComp (𝟙 Y) q).inv.app ℱ₀ ≫
      (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback q).obj ℱ₀) =
      eqToHom (by rw [Category.id_comp]; rfl) := by
    simpa [Scheme.Modules.pullbackCongr] using
      NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality q) ℱ₀
  have hcomp : (Scheme.Modules.pullbackCongr hg).symm.hom.app ℱ₀ ≫
      (Scheme.Modules.pullbackComp (𝟙 Y) q).inv.app ℱ₀ ≫
      (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback q).obj ℱ₀) = 𝟙 _ := by
    rw [hru]; simp [Scheme.Modules.pullbackCongr]
  simpa only [Category.assoc, CategoryTheory.Functor.id_map] using
    (congrArg (· ≫ α) hcomp).trans (Category.id_comp _)

/-- Pseudofunctorial composition coherence for pulling back module quotients. -/
theorem pullback_quot_map_comp_coh {X Y₁ Y₂ Y₃ : Scheme.{u}}
    {g₁ : Y₂ ⟶ Y₁} {g₂ : Y₃ ⟶ Y₂} {g₁₂ : Y₃ ⟶ Y₁}
    {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X} {q₃ : Y₃ ⟶ X}
    (hgcomp : g₁₂ = g₂ ≫ g₁) (hg₁ : g₁ ≫ q₁ = q₂) (hg₂ : g₂ ≫ q₂ = q₃)
    (hg₁₂ : g₁₂ ≫ q₁ = q₃) (ℱ₀ : X.Modules) {𝒢 : Y₁.Modules}
    (α : (Scheme.Modules.pullback q₁).obj ℱ₀ ⟶ 𝒢) :
    (Scheme.Modules.pullbackCongr hg₁₂).symm.hom.app ℱ₀ ≫
      (Scheme.Modules.pullbackComp g₁₂ q₁).inv.app ℱ₀ ≫ (Scheme.Modules.pullback g₁₂).map α ≫
      (Scheme.Modules.pullbackCongr hgcomp).hom.app 𝒢 ≫
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app 𝒢 =
    (Scheme.Modules.pullbackCongr hg₂).symm.hom.app ℱ₀ ≫
      (Scheme.Modules.pullbackComp g₂ q₂).inv.app ℱ₀ ≫
      (Scheme.Modules.pullback g₂).map
        ((Scheme.Modules.pullbackCongr hg₁).symm.hom.app ℱ₀ ≫
          (Scheme.Modules.pullbackComp g₁ q₁).inv.app ℱ₀ ≫
          (Scheme.Modules.pullback g₁).map α) := by
  subst hgcomp; subst hg₁; subst hg₂
  have hnat := ((Scheme.Modules.pullbackComp g₂ g₁).inv.naturality α).symm
  have h1 : (Scheme.Modules.pullbackCongr (rfl : g₂ ≫ g₁ = g₂ ≫ g₁)).hom.app 𝒢 = 𝟙 _ := rfl
  have h2 : (Scheme.Modules.pullbackCongr (rfl : g₁ ≫ q₁ = g₁ ≫ q₁)).symm.hom.app ℱ₀ = 𝟙 _ := rfl
  have h2' : (Scheme.Modules.pullbackCongr (rfl : g₂ ≫ g₁ ≫ q₁ = g₂ ≫ g₁ ≫ q₁)).symm.hom.app ℱ₀ =
      𝟙 _ := rfl
  rw [h1, Category.id_comp ((Scheme.Modules.pullbackComp g₂ g₁).inv.app 𝒢), ← hnat,
    h2, h2', Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_comp]
  have hassoc := NatTrans.congr_app (Scheme.Modules.pseudofunctor_associativity g₂ g₁ q₁) ℱ₀
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToHom_app] at hassoc
  have h3 : (Scheme.Modules.pullbackComp g₂ (g₁ ≫ q₁)).inv.app ℱ₀ ≫
      (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullbackComp g₁ q₁).inv.app ℱ₀) =
      eqToHom (by rw [Category.assoc]) ≫
      (Scheme.Modules.pullbackComp (g₂ ≫ g₁) q₁).inv.app ℱ₀ ≫
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app ((Scheme.Modules.pullback q₁).obj ℱ₀) := by
    calc (Scheme.Modules.pullbackComp g₂ (g₁ ≫ q₁)).inv.app ℱ₀ ≫
          (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullbackComp g₁ q₁).inv.app ℱ₀)
        = ((Scheme.Modules.pullbackComp g₂ (g₁ ≫ q₁)).inv.app ℱ₀ ≫
            (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullbackComp g₁ q₁).inv.app ℱ₀) ≫
            (Scheme.Modules.pullbackComp g₂ g₁).hom.app ((Scheme.Modules.pullback q₁).obj ℱ₀) ≫
            (Scheme.Modules.pullbackComp (g₂ ≫ g₁) q₁).hom.app ℱ₀) ≫
          (Scheme.Modules.pullbackComp (g₂ ≫ g₁) q₁).inv.app ℱ₀ ≫
          (Scheme.Modules.pullbackComp g₂ g₁).inv.app ((Scheme.Modules.pullback q₁).obj ℱ₀) := by
          simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
          exact (Category.comp_id _).symm
      _ = eqToHom (by rw [Category.assoc]) ≫
          (Scheme.Modules.pullbackComp (g₂ ≫ g₁) q₁).inv.app ℱ₀ ≫
          (Scheme.Modules.pullbackComp g₂ g₁).inv.app ((Scheme.Modules.pullback q₁).obj ℱ₀) :=
        congrArg (· ≫ _) hassoc
  simpa [Scheme.Modules.pullbackCongr, Category.assoc] using
    congrArg (· ≫ (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullback g₁).map α)) h3.symm

/-- Isomorphism equivalence relation on flat finitely presented quotients of `ℱ_T`. -/
@[expose] noncomputable def quotSetoid {X S : Scheme.{u}} (f : X ⟶ S) (ℱ : FinitelyPresentedSheaf X)
    (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) (T : Over S) :
    Setoid {p : Σ 𝒢 : (pullback T.hom f).Modules,
        (Scheme.Modules.pullback (pullback.snd T.hom f)).obj ℱ.obj ⟶ 𝒢 //
      Epi p.2 ∧ p.1.IsFinitePresentation ∧ IsRelativelyFlat (pullback.fst T.hom f) p.1 ∧
        HasFiberwiseHilbertPolynomial f ℒ P p.1} where
  r p q := ∃ e : p.1.1 ≅ q.1.1, p.1.2 ≫ e.hom = q.1.2
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl _, Category.comp_id _⟩
      symm := fun ⟨e, he⟩ ↦
        ⟨e.symm, by rw [← he, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]⟩
      trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦
        ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, ← Category.assoc, h₁, h₂]⟩ }

/-- Pullback morphism on total spaces `T' ×_S X ⟶ T ×_S X` induced by `φ : T' ⟶ T`. -/
@[expose] noncomputable def overPullbackMap {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S}
    (φ : T' ⟶ T) : pullback T'.hom f ⟶ pullback T.hom f :=
  ((Over.pullback f).map φ).left

/-- Compatibility of `overPullbackMap` with the second projection to `X`. -/
theorem overPullbackMap_comp_snd {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S} (φ : T' ⟶ T) :
    overPullbackMap f φ ≫ pullback.snd T.hom f = pullback.snd T'.hom f :=
  pullback.lift_snd _ _ _

/-- `overPullbackMap` preserves identities. -/
theorem overPullbackMap_id {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    overPullbackMap f (𝟙 T) = 𝟙 (pullback T.hom f) := by
  dsimp only [overPullbackMap]
  rw [CategoryTheory.Functor.map_id]; rfl

/-- `overPullbackMap` preserves compositions. -/
theorem overPullbackMap_comp {X S : Scheme.{u}} (f : X ⟶ S) {T₁ T₂ T₃ : Over S}
    (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃) :
    overPullbackMap f (φ ≫ ψ) = overPullbackMap f φ ≫ overPullbackMap f ψ := by
  dsimp only [overPullbackMap]
  rw [CategoryTheory.Functor.map_comp]; rfl

/-- Pulled-back quotient morphism along `g : Y₂ ⟶ Y₁` compatible with `q₁ : Y₁ ⟶ X` and
`q₂ : Y₂ ⟶ X`. -/
@[expose] noncomputable def pullbackQuotHom {X Y₁ Y₂ : Scheme.{u}} {g : Y₂ ⟶ Y₁}
    {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X} (hg : g ≫ q₁ = q₂) (ℱ₀ : X.Modules) {𝒢 : Y₁.Modules}
    (α : (Scheme.Modules.pullback q₁).obj ℱ₀ ⟶ 𝒢) :
    (Scheme.Modules.pullback q₂).obj ℱ₀ ⟶ (Scheme.Modules.pullback g).obj 𝒢 :=
  (Scheme.Modules.pullbackCongr hg).symm.hom.app ℱ₀ ≫
    (Scheme.Modules.pullbackComp g q₁).inv.app ℱ₀ ≫
    (Scheme.Modules.pullback g).map α

/-- Naturality of `pullbackQuotHom` under post-composition in the target module category. -/
theorem pullbackQuotHom_comp {X Y₁ Y₂ : Scheme.{u}} {g : Y₂ ⟶ Y₁}
    {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X} (hg : g ≫ q₁ = q₂) (ℱ₀ : X.Modules) {𝒢₁ 𝒢₂ : Y₁.Modules}
    (α : (Scheme.Modules.pullback q₁).obj ℱ₀ ⟶ 𝒢₁) (β : 𝒢₁ ⟶ 𝒢₂) :
    pullbackQuotHom hg ℱ₀ α ≫ (Scheme.Modules.pullback g).map β =
      pullbackQuotHom hg ℱ₀ (α ≫ β) := by
  simp only [pullbackQuotHom, Category.assoc, ← Functor.map_comp]

/-- Identity coherence for `pullbackQuotHom`. -/
theorem pullbackQuotHom_id_coh {X Y : Scheme.{u}} {g : Y ⟶ Y} {q : Y ⟶ X}
    (hgid : g = 𝟙 Y) (hg : g ≫ q = q) (ℱ₀ : X.Modules) {𝒢 : Y.Modules}
    (α : (Scheme.Modules.pullback q).obj ℱ₀ ⟶ 𝒢) :
    pullbackQuotHom hg ℱ₀ α ≫
      ((Scheme.Modules.pullbackCongr hgid).hom.app 𝒢 ≫
        (Scheme.Modules.pullbackId Y).hom.app 𝒢) = α := by
  simp only [pullbackQuotHom, Category.assoc]
  exact pullback_quot_map_id_coh hgid hg ℱ₀ α

/-- Composition coherence for `pullbackQuotHom`. -/
theorem pullbackQuotHom_comp_coh {X Y₁ Y₂ Y₃ : Scheme.{u}}
    {g₁ : Y₂ ⟶ Y₁} {g₂ : Y₃ ⟶ Y₂} {g₁₂ : Y₃ ⟶ Y₁}
    {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X} {q₃ : Y₃ ⟶ X}
    (hgcomp : g₁₂ = g₂ ≫ g₁) (hg₁ : g₁ ≫ q₁ = q₂) (hg₂ : g₂ ≫ q₂ = q₃)
    (hg₁₂ : g₁₂ ≫ q₁ = q₃) (ℱ₀ : X.Modules) {𝒢 : Y₁.Modules}
    (α : (Scheme.Modules.pullback q₁).obj ℱ₀ ⟶ 𝒢) :
    pullbackQuotHom hg₁₂ ℱ₀ α ≫
      ((Scheme.Modules.pullbackCongr hgcomp).hom.app 𝒢 ≫
        (Scheme.Modules.pullbackComp g₂ g₁).inv.app 𝒢) =
      pullbackQuotHom hg₂ ℱ₀ (pullbackQuotHom hg₁ ℱ₀ α) := by
  simp only [pullbackQuotHom, Category.assoc]
  exact pullback_quot_map_comp_coh hgcomp hg₁ hg₂ hg₁₂ ℱ₀ α

/-- Pulling back an epimorphism via `pullbackQuotHom` yields an epimorphism. -/
theorem epi_pullbackQuotHom {X Y₁ Y₂ : Scheme.{u}} {g : Y₂ ⟶ Y₁}
    {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X} (hg : g ≫ q₁ = q₂) (ℱ₀ : X.Modules) {𝒢 : Y₁.Modules}
    (α : (Scheme.Modules.pullback q₁).obj ℱ₀ ⟶ 𝒢) [Epi α] :
    Epi (pullbackQuotHom hg ℱ₀ α) := by
  have hepi : Epi ((Scheme.Modules.pullback g).map α) := ⟨fun {Z} f₁ f₂ h ↦
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv 𝒢 Z).injective <|
      (cancel_epi α).mp <|
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_left α f₁).symm.trans
          ((congrArg _ h).trans
            ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_left α f₂))⟩
  have h1 : Epi ((Scheme.Modules.pullbackCongr hg).symm.hom.app ℱ₀) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((Scheme.Modules.pullbackCongr hg).symm.app ℱ₀).isIso_hom
  have h2 : Epi ((Scheme.Modules.pullbackComp g q₁).inv.app ℱ₀) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((Scheme.Modules.pullbackComp g q₁).app ℱ₀).isIso_inv
  exact epi_comp' h1 (epi_comp' h2 hepi)

/-- Underlying pulled-back quotient morphism for `quotPullback`. -/
@[expose] noncomputable def quotPullbackHom {X S : Scheme.{u}} (f : X ⟶ S) (ℱ₀ : X.Modules)
    {T' T : Over S} (φ : T' ⟶ T) {𝒢 : (pullback T.hom f).Modules}
    (α : (Scheme.Modules.pullback (pullback.snd T.hom f)).obj ℱ₀ ⟶ 𝒢) :
    (Scheme.Modules.pullback (pullback.snd T'.hom f)).obj ℱ₀ ⟶
      (Scheme.Modules.pullback (overPullbackMap f φ)).obj 𝒢 :=
  pullbackQuotHom (overPullbackMap_comp_snd f φ) ℱ₀ α

/-- Naturality of `quotPullbackHom` under post-composition. -/
theorem quotPullbackHom_comp {X S : Scheme.{u}} (f : X ⟶ S) (ℱ₀ : X.Modules)
    {T' T : Over S} (φ : T' ⟶ T) {𝒢₁ 𝒢₂ : (pullback T.hom f).Modules}
    (α : (Scheme.Modules.pullback (pullback.snd T.hom f)).obj ℱ₀ ⟶ 𝒢₁) (β : 𝒢₁ ⟶ 𝒢₂) :
    quotPullbackHom f ℱ₀ φ α ≫ (Scheme.Modules.pullback (overPullbackMap f φ)).map β =
      quotPullbackHom f ℱ₀ φ (α ≫ β) :=
  pullbackQuotHom_comp (overPullbackMap_comp_snd f φ) ℱ₀ α β

/-- Stability of the `quotSetoid` quotient conditions under base change along `φ : T' ⟶ T`. -/
theorem quotPullback_prop {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ)
    {T' T : Over S} (φ : T' ⟶ T)
    (p : {p : Σ 𝒢 : (pullback T.hom f).Modules,
        (Scheme.Modules.pullback (pullback.snd T.hom f)).obj ℱ.obj ⟶ 𝒢 //
      Epi p.2 ∧ p.1.IsFinitePresentation ∧ IsRelativelyFlat (pullback.fst T.hom f) p.1 ∧
        HasFiberwiseHilbertPolynomial f ℒ P p.1}) :
    let g := overPullbackMap f φ
    Epi (quotPullbackHom f (ℱ.obj : X.Modules) φ p.1.2) ∧
      ((Scheme.Modules.pullback g).obj p.1.1).IsFinitePresentation ∧
      IsRelativelyFlat (pullback.fst T'.hom f) ((Scheme.Modules.pullback g).obj p.1.1) ∧
      HasFiberwiseHilbertPolynomial f ℒ P ((Scheme.Modules.pullback g).obj p.1.1) := by
  intro g
  have : Epi p.1.2 := p.2.1; have : p.1.1.IsFinitePresentation := p.2.2.1
  have : p.1.1.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation p.1.1
  exact ⟨epi_pullbackQuotHom (overPullbackMap_comp_snd f φ) (ℱ.obj : X.Modules) p.1.2,
    Scheme.Modules.isFinitePresentation_pullback g p.1.1,
    IsRelativelyFlat.pullback (isPullback_overPullback f φ) p.1.1 p.2.2.2.1,
    HasFiberwiseHilbertPolynomial.pullback f ℒ P φ p.1.1 p.2.2.2.2⟩

/-- Pullback of a representative quotient in `quotSetoid` along `φ : T' ⟶ T`. -/
@[expose] noncomputable def quotPullback {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ)
    {T' T : Over S} (φ : T' ⟶ T)
    (p : {p : Σ 𝒢 : (pullback T.hom f).Modules,
        (Scheme.Modules.pullback (pullback.snd T.hom f)).obj ℱ.obj ⟶ 𝒢 //
      Epi p.2 ∧ p.1.IsFinitePresentation ∧ IsRelativelyFlat (pullback.fst T.hom f) p.1 ∧
        HasFiberwiseHilbertPolynomial f ℒ P p.1}) :
    {q : Σ 𝒢 : (pullback T'.hom f).Modules,
        (Scheme.Modules.pullback (pullback.snd T'.hom f)).obj ℱ.obj ⟶ 𝒢 //
      Epi q.2 ∧ q.1.IsFinitePresentation ∧ IsRelativelyFlat (pullback.fst T'.hom f) q.1 ∧
        HasFiberwiseHilbertPolynomial f ℒ P q.1} :=
  ⟨⟨(Scheme.Modules.pullback (overPullbackMap f φ)).obj p.1.1,
    quotPullbackHom f (ℱ.obj : X.Modules) φ p.1.2⟩, quotPullback_prop f ℱ ℒ P φ p⟩

/-- Morphism action of `quotFunctor` on equivalence classes of flat quotients. -/
@[expose] noncomputable def quotFunctorMap {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    Quotient (quotSetoid f ℱ ℒ P T.unop) → Quotient (quotSetoid f ℱ ℒ P T'.unop) :=
  Quotient.lift
    (fun p ↦ Quotient.mk (quotSetoid f ℱ ℒ P T'.unop) (quotPullback f ℱ ℒ P φ.unop p))
    (fun p _ ⟨e, he⟩ ↦ Quotient.sound
      ⟨(Scheme.Modules.pullback (overPullbackMap f φ.unop)).mapIso e,
        (quotPullbackHom_comp f (ℱ.obj : X.Modules) φ.unop p.1.2 e.hom).trans
          (congrArg (quotPullbackHom f (ℱ.obj : X.Modules) φ.unop) he)⟩)

/-- `quotFunctorMap` preserves identities on quotient classes. -/
theorem quotFunctor_map_id {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ)
    (T : (Over S)ᵒᵖ) (x : Quotient (quotSetoid f ℱ ℒ P T.unop)) :
    quotFunctorMap f ℱ ℒ P (𝟙 T) x = x := by
  refine Quotient.inductionOn x fun p ↦ Quotient.sound ?_
  have hgid : overPullbackMap f (𝟙 T.unop) = 𝟙 (pullback T.unop.hom f) :=
    overPullbackMap_id f T.unop
  exact ⟨(Scheme.Modules.pullbackCongr hgid).app p.1.1 ≪≫
    (Scheme.Modules.pullbackId (pullback T.unop.hom f)).app p.1.1,
    pullbackQuotHom_id_coh hgid (overPullbackMap_comp_snd f (𝟙 T.unop))
      (ℱ.obj : X.Modules) p.1.2⟩

/-- `quotFunctorMap` preserves compositions on quotient classes. -/
theorem quotFunctor_map_comp {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ)
    {T₁ T₂ T₃ : (Over S)ᵒᵖ} (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃)
    (x : Quotient (quotSetoid f ℱ ℒ P T₁.unop)) :
    quotFunctorMap f ℱ ℒ P (φ ≫ ψ) x =
      quotFunctorMap f ℱ ℒ P ψ (quotFunctorMap f ℱ ℒ P φ x) := by
  refine Quotient.inductionOn x fun p ↦ Quotient.sound ?_
  have hgcomp : overPullbackMap f (ψ.unop ≫ φ.unop) =
      overPullbackMap f ψ.unop ≫ overPullbackMap f φ.unop :=
    overPullbackMap_comp f ψ.unop φ.unop
  exact ⟨(Scheme.Modules.pullbackCongr hgcomp).app p.1.1 ≪≫
    (Scheme.Modules.pullbackComp (overPullbackMap f ψ.unop)
      (overPullbackMap f φ.unop)).symm.app p.1.1,
    pullbackQuotHom_comp_coh hgcomp (overPullbackMap_comp_snd f φ.unop)
      (overPullbackMap_comp_snd f ψ.unop) (overPullbackMap_comp_snd f (ψ.unop ≫ φ.unop))
      (ℱ.obj : X.Modules) p.1.2⟩

/-- **Grothendieck's Quot functor** `Quot^P_{ℱ/X/S} : (Over S)ᵒᵖ ⥤ Type (u + 1)`. -/
@[expose] noncomputable def quotFunctor {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := Quotient (quotSetoid f ℱ ℒ P T.unop)
  map φ := ↾quotFunctorMap f ℱ ℒ P φ
  map_id T := ConcreteCategory.hom_ext _ _ (quotFunctor_map_id f ℱ ℒ P T)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ (quotFunctor_map_comp f ℱ ℒ P φ ψ)

/-- Object evaluation of `quotFunctor f ℱ ℒ P` at `T : (Over S)ᵒᵖ`. -/
@[simp, grind =] theorem quotFunctor_obj {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) (T : (Over S)ᵒᵖ) :
    (quotFunctor f ℱ ℒ P).obj T = Quotient (quotSetoid f ℱ ℒ P T.unop) := rfl

/-- Morphism action of `quotFunctor f ℱ ℒ P` along `φ : T ⟶ T'`. -/
@[simp, grind =] theorem quotFunctor_map_apply {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X) (P : Polynomial ℚ)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') (x : (quotFunctor f ℱ ℒ P).obj T) :
    (dsimp% (quotFunctor f ℱ ℒ P).map φ x) = quotFunctorMap f ℱ ℒ P φ x := rfl

/-- **Grothendieck's Hilbert functor** `Hilb^P_{X/S} := Quot^P_{𝒪_X/X/S}`. -/
@[expose] noncomputable def hilbFunctor {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) : (Over S)ᵒᵖ ⥤ Type (u + 1) :=
  quotFunctor f ((InvertibleSheaf.toFinitelyPresented X).obj (InvertibleSheaf.trivial X)) ℒ P

/-- `hilbFunctor f ℒ P` equals `quotFunctor f 𝒪_X ℒ P` for the trivial invertible sheaf
viewed as a finitely presented `𝒪_X`-module. -/
theorem hilbFunctor_def {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (ℒ : InvertibleSheaf X) (P : Polynomial ℚ) :
    hilbFunctor f ℒ P =
      quotFunctor f ((InvertibleSheaf.toFinitelyPresented X).obj (InvertibleSheaf.trivial X))
        ℒ P := rfl

/-- **Grothendieck's Quot scheme representability theorem**:
- A. Grothendieck, *Techniques de construction et théorèmes d'existence en géométrie algébrique
  IV : Les schémas de Hilbert*, *Séminaire Bourbaki* **6** (1960–1961), Exp. No. 221,
  pp. 249–276 (May 1961; reprinted in *FGA*, 1962), Thm. 3.1;
- A. B. Altman and S. L. Kleiman, *Compactifying the Picard scheme*, *Adv. in Math.* **35** (1980),
  no. 1, 50–112, DOI `10.1016/0001-8708(80)90043-2`, Thm. 2.6.

Over Noetherian `S`, for projective `f : X ⟶ S`, finitely presented `ℱ`, fiberwise ample `ℒ`, and
`P : ℚ[X]`, `quotFunctor f ℱ ℒ P` is representable by a projective `S`-scheme. -/
megatheorem grothendieck_quot_representable {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (Q : Scheme.{u}) (π : Q ⟶ S),
      IsProjective π ∧ IsRepresentedBySchemeOver (quotFunctor f ℱ ℒ P) Q π

/-- **Grothendieck's Hilbert scheme representability theorem** (`ℱ = 𝒪_X`). -/
@[megatheorem_corollary]
theorem grothendieck_hilb_representable {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (H : Scheme.{u}) (π : H ⟶ S),
      IsProjective π ∧ IsRepresentedBySchemeOver (hilbFunctor f ℒ P) H π :=
  grothendieck_quot_representable f
    ((InvertibleSheaf.toFinitelyPresented X).obj (InvertibleSheaf.trivial X)) ℒ hℒ P

/-- Every projective Quot scheme representing `quotFunctor f ℱ ℒ P` is proper over `S`. -/
@[megatheorem_corollary]
theorem isProper_quot_of_projective {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (Q : Scheme.{u}) (π : Q ⟶ S),
      IsProper π ∧ IsRepresentedBySchemeOver (quotFunctor f ℱ ℒ P) Q π := by
  obtain ⟨Q, π, _, hrep⟩ := grothendieck_quot_representable f ℱ ℒ hℒ P
  exact ⟨Q, π, inferInstance, hrep⟩

/-- Every projective Quot scheme representing `quotFunctor f ℱ ℒ P` is separated over `S`. -/
@[megatheorem_corollary]
theorem isSeparated_quot_of_projective {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (Q : Scheme.{u}) (π : Q ⟶ S),
      IsSeparated π ∧ IsRepresentedBySchemeOver (quotFunctor f ℱ ℒ P) Q π := by
  obtain ⟨Q, π, _, hrep⟩ := grothendieck_quot_representable f ℱ ℒ hℒ P
  have : IsProper π := inferInstance; exact ⟨Q, π, inferInstance, hrep⟩

/-- The representing Quot scheme defines a Deligne–Mumford stack via `discreteSchPseudofunctor`. -/
@[megatheorem_corollary]
theorem isDeligneMumfordStack_discrete_quot {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (Q : Scheme.{u}) (π : Q ⟶ S),
      IsProjective π ∧ IsRepresentedBySchemeOver (quotFunctor f ℱ ℒ P) Q π ∧
        IsDeligneMumfordStack (discreteSchPseudofunctor (yoneda.obj Q)) := by
  obtain ⟨Q, π, hproj, hrep⟩ := grothendieck_quot_representable f ℱ ℒ hℒ P
  exact ⟨Q, π, hproj, hrep, isDeligneMumfordStack_discrete_yoneda Q⟩

/-- Base case (under standard Lean axioms) 1 for Pillar 2: `Module.Grassmannian.quotScheme R S E k`
is separated and proper when `S` is finite over `R` and `E` is finite over `S`. -/
theorem isSeparated_and_isProper_affine_quotScheme (R S E : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
    [Module.Finite R S] [Module.Finite S E] (k : ℕ) :
    IsSeparated (Module.Grassmannian.quotToSpec R S E k) ∧
      IsProper (Module.Grassmannian.quotToSpec R S E k) :=
  ⟨Module.Grassmannian.isSeparated_quotToSpec, Module.Grassmannian.isProper_quotToSpec_of_finite⟩

/-- Base case (under standard Lean axioms) 2a for Pillar 2: rank-`0` collapse
`Quot^0_{E/S/R} ≅ Spec R`. -/
theorem affine_quotZero_iso_spec (R S E : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] :
    Nonempty (Module.Grassmannian.quotScheme R S E 0 ≅ Spec (.of R)) :=
  ⟨Module.Grassmannian.quotZeroIsoSpec R S E⟩

/-- Base case (under standard Lean axioms) 2b for Pillar 2: `Quot^k_{S/S/R} ≅ Hilb^k_{S/R}`
over `Spec R`. -/
theorem affine_quotAlgebra_iso_hilb (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (k : ℕ) :
    Nonempty (Over.mk (Module.Grassmannian.quotToSpec R S S k) ≅
      Over.mk (Module.Grassmannian.hilbToSpec R S k)) :=
  ⟨Over.isoMk (Module.Grassmannian.quotAlgebraIsoHilb R S k)
    (Module.Grassmannian.quotAlgebraIsoHilb_hom_hilbToSpec R S k)⟩

/-- Sharpness (under standard Lean axioms) counterexample for Pillar 2: `Hilb¹(𝔸¹_ℚ) ≅ 𝔸¹_ℚ`
fails `IsProper`. -/
theorem not_isProper_hilbOne_affineLine_rat :
    let k := ULift.{u} ℚ
    ¬ IsProper (Module.Grassmannian.hilbToSpec k (Polynomial k) 1) := by
  intro k hprop
  have hcomp : (Module.Grassmannian.hilbOneIsoSpec k (Polynomial k)).inv ≫
      Module.Grassmannian.hilbToSpec k (Polynomial k) 1 =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
    rw [Module.Grassmannian.hilbOneIsoSpec_inv, Module.Grassmannian.specToHilbOne_hilbToSpec]
  have hpropA1 : IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) := by
    rw [← hcomp]; infer_instance
  exact not_isProper_affineLine_rat.2.2 hpropA1

end GrothendieckQuot

/-! ### 4. Pillar 3 — Hilbert Scheme of `n` Points and Fogarty Smoothness -/

section FogartySmoothness

/-- `I` on `X_T = T ×_S X` cuts out a **finite flat length-`n` subscheme** over `T`. -/
@[expose] def IsFiniteFlatLengthNSubscheme {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    {T : Over S} (I : (pullback T.hom f).IdealSheafData) : Prop :=
  let p := I.subschemeι ≫ pullback.fst T.hom f
  IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ ∀ t : T.left, p.finrank t = n

/-- `I` cuts out a finite flat length-`n` subscheme over `T` iff its projection to `T` is finite,
flat, locally of finite presentation, and has fiberwise rank `n`. -/
@[grind =] theorem isFiniteFlatLengthNSubscheme_iff {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    {T : Over S} (I : (pullback T.hom f).IdealSheafData) :
    IsFiniteFlatLengthNSubscheme f n I ↔
      IsFinite (I.subschemeι ≫ pullback.fst T.hom f) ∧
        Flat (I.subschemeι ≫ pullback.fst T.hom f) ∧
        LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst T.hom f) ∧
        ∀ t : T.left, (I.subschemeι ≫ pullback.fst T.hom f).finrank t = n := Iff.rfl

/-- Pulling back a finite flat length-`n` subscheme along `φ : T' ⟶ T`. -/
theorem IsFiniteFlatLengthNSubscheme.comap {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    {T' T : Over S} (φ : T' ⟶ T) {I : (pullback T.hom f).IdealSheafData}
    (hI : IsFiniteFlatLengthNSubscheme f n I) :
    IsFiniteFlatLengthNSubscheme f n (I.comap ((Over.pullback f).map φ).left) := by
  let g := ((Over.pullback f).map φ).left
  have hpb_comap : IsPullback ((I.comapIso g).hom ≫ pullback.snd g I.subschemeι)
      (I.comap g).subschemeι I.subschemeι g := by
    have h0 : IsPullback (I.comapIso g).hom (I.comap g).subschemeι
        (pullback.fst g I.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    simpa only [Category.id_comp] using
      h0.paste_horiz (IsPullback.of_hasPullback g I.subschemeι).flip
  have hpb := hpb_comap.paste_vert (isPullback_overPullback f φ)
  have : IsFinite (I.subschemeι ≫ pullback.fst T.hom f) := hI.1
  have : Flat (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.1
  have : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.2.1
  refine ⟨MorphismProperty.of_isPullback hpb hI.1,
    MorphismProperty.of_isPullback hpb hI.2.1,
    MorphismProperty.of_isPullback hpb hI.2.2.1, fun t' ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t']; exact hI.2.2.2 (φ.left t')

/-- **Hilbert functor of `n` points** `Hilb^n_{X/S} : (Over S)ᵒᵖ ⥤ Type (u + 1)`. -/
@[expose] noncomputable def hilbPointsFunctor {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := ULift.{u + 1, u}
    {I : (pullback T.unop.hom f).IdealSheafData // IsFiniteFlatLengthNSubscheme f n I}
  map {_ _} φ := ↾fun ⟨⟨I, hI⟩⟩ ↦
    ⟨⟨I.comap ((Over.pullback f).map φ.unop).left, hI.comap φ.unop⟩⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun ⟨⟨I, _⟩⟩ ↦ congrArg ULift.up (Subtype.ext (by
    change I.comap ((Over.pullback f).map (𝟙 T.unop)).left = I
    have hgid : ((Over.pullback f).map (𝟙 T.unop)).left = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [hgid, Scheme.IdealSheafData.comap_id]))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun ⟨⟨I, _⟩⟩ ↦ congrArg ULift.up (Subtype.ext (by
    change I.comap ((Over.pullback f).map (ψ.unop ≫ φ.unop)).left =
      (I.comap ((Over.pullback f).map φ.unop).left).comap ((Over.pullback f).map ψ.unop).left
    have hgcomp : ((Over.pullback f).map (ψ.unop ≫ φ.unop)).left =
        ((Over.pullback f).map ψ.unop).left ≫ ((Over.pullback f).map φ.unop).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [hgcomp, Scheme.IdealSheafData.comap_comp]))

/-- Object evaluation of `hilbPointsFunctor f n` at `T : (Over S)ᵒᵖ`. -/
@[simp, grind =] theorem hilbPointsFunctor_obj {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    (T : (Over S)ᵒᵖ) :
    (hilbPointsFunctor f n).obj T =
      ULift.{u + 1, u}
        {I : (pullback T.unop.hom f).IdealSheafData // IsFiniteFlatLengthNSubscheme f n I} := rfl

/-- Morphism action of `hilbPointsFunctor f n` along `φ : T ⟶ T'`, given by pulling back ideal
sheaf data via `comap`. -/
@[simp, grind =] theorem hilbPointsFunctor_map_apply {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') (x : (hilbPointsFunctor f n).obj T) :
    (dsimp% (hilbPointsFunctor f n).map φ x) =
      ⟨⟨x.down.1.comap ((Over.pullback f).map φ.unop).left, x.down.2.comap φ.unop⟩⟩ := rfl

/-- **Fogarty's smoothness theorem** (J. Fogarty, *Algebraic families on an algebraic surface*,
*Amer. J. Math.* **90** (1968), no. 2, 511–521, DOI `10.2307/2373541`, Thm. 2.4): for a smooth
quasi-projective surface `f : X ⟶ Spec k` over a field `k` and `n : ℕ`, `hilbPointsFunctor f n` is
representable by a quasi-projective `k`-scheme smooth of relative dimension `2 * n`. -/
theorem fogarty_hilb_points_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f] (n : ℕ) :
    ∃ (H : Scheme.{u}) (π : H ⟶ Spec (.of k)),
      IsQuasiProjective π ∧ SmoothOfRelativeDimension (2 * n) π ∧
        IsRepresentedBySchemeOver (hilbPointsFunctor f n) H π := by
  obtain ⟨R, hqp, hsm⟩ := fogarty_hilb_points_smooth_rep f n
  refine ⟨R.scheme, R.toBase, hqp, hsm,
    ⟨NatIso.ofComponents (fun T ↦ ?_) (fun {T₁ T₂} g ↦ ?_)⟩⟩
  · exact
      { hom := ↾fun ⟨φ⟩ ↦
          ⟨⟨R.univIdeal.comap ((Over.pullback f).map φ).left,
            IsFiniteFlatLengthNSubscheme.comap φ R.univ_valid⟩⟩
        inv := ↾fun ⟨⟨I, hI⟩⟩ ↦ ⟨(R.existsUnique T.unop I hI).choose⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨φ⟩ ↦
          congrArg ULift.up <| ((R.existsUnique T.unop _
            (IsFiniteFlatLengthNSubscheme.comap φ R.univ_valid)).choose_spec.2 φ rfl).symm
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨⟨I, hI⟩⟩ ↦
          congrArg ULift.up <| Subtype.ext (R.existsUnique T.unop I hI).choose_spec.1 }
  · refine ConcreteCategory.hom_ext _ _ fun ⟨φ⟩ ↦ congrArg ULift.up <| Subtype.ext ?_
    change R.univIdeal.comap ((Over.pullback f).map (g.unop ≫ φ)).left =
      (R.univIdeal.comap ((Over.pullback f).map φ).left).comap ((Over.pullback f).map g.unop).left
    have hcomp : ((Over.pullback f).map (g.unop ≫ φ)).left =
        ((Over.pullback f).map g.unop).left ≫ ((Over.pullback f).map φ).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [hcomp, Scheme.IdealSheafData.comap_comp]

/-- The Hilbert scheme of `n` points on a smooth quasi-projective surface is smooth over `k`. -/
theorem smooth_fogarty_hilb_points {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f] (n : ℕ) :
    ∃ (H : Scheme.{u}) (π : H ⟶ Spec (.of k)),
      Smooth π ∧ IsRepresentedBySchemeOver (hilbPointsFunctor f n) H π := by
  obtain ⟨H, π, _, hsm, hrep⟩ := fogarty_hilb_points_smooth f n
  exact ⟨H, π, SmoothOfRelativeDimension.smooth (2 * n) π, hrep⟩

/-- The Hilbert scheme of `n` points on a smooth surface defines a Deligne–Mumford stack. -/
theorem isDeligneMumfordStack_discrete_fogarty_hilb_points {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f] (n : ℕ) :
    ∃ (H : Scheme.{u}) (π : H ⟶ Spec (.of k)),
      SmoothOfRelativeDimension (2 * n) π ∧
        IsRepresentedBySchemeOver (hilbPointsFunctor f n) H π ∧
        IsDeligneMumfordStack (discreteSchPseudofunctor (yoneda.obj H)) := by
  obtain ⟨H, π, _, hsm, hrep⟩ := fogarty_hilb_points_smooth f n
  exact ⟨H, π, hsm, hrep, isDeligneMumfordStack_discrete_yoneda H⟩

/-- Base case (under standard Lean axioms) 1 for Pillar 3 (`n = 0`): `hilbScheme k S 0 ≅ Spec k`,
smooth of dimension `0`. -/
theorem smoothOfRelativeDimension_zero_hilbZero_spec_field (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] :
    Nonempty (Module.Grassmannian.hilbScheme k S 0 ≅ Spec (.of k)) ∧
      SmoothOfRelativeDimension 0 (Module.Grassmannian.hilbToSpec k S 0) :=
  ⟨⟨Module.Grassmannian.hilbZeroIsoSpec k S⟩, inferInstance⟩

/-- Base case (under standard Lean axioms) 2a for Pillar 3 (`n = 1` on `𝔸²_k`):
`hilbScheme k k[X, Y] 1 ≅ 𝔸²_k`, smooth of relative dimension `2 = 2 * 1`. -/
theorem smoothOfRelativeDimension_two_hilbOne_affinePlane (k : Type u) [Field k] :
    Nonempty (Over.mk (Module.Grassmannian.hilbToSpec k (MvPolynomial (Fin 2) k) 1) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))))) ∧
      SmoothOfRelativeDimension 2
        (Module.Grassmannian.hilbToSpec k (MvPolynomial (Fin 2) k) 1) := by
  have hsmA2 : SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    simpa only [Nat.card_fin] using
      Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k (Fin 2)
  refine ⟨⟨Module.Grassmannian.hilbOneOverIsoSpec k (MvPolynomial (Fin 2) k)⟩, ?_⟩
  rw [← Module.Grassmannian.hilbOneToSpec_specMap_algebraMap k (MvPolynomial (Fin 2) k)]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) _)

/-- Under standard Lean axioms, concrete base case 2b for Pillar 3 (`n = 1` on `𝔸²_ℚ`). -/
theorem smoothOfRelativeDimension_two_hilbOne_affinePlane_rat :
    SmoothOfRelativeDimension 2
      (Module.Grassmannian.hilbToSpec (ULift.{u} ℚ) (MvPolynomial (Fin 2) (ULift.{u} ℚ)) 1) :=
  (smoothOfRelativeDimension_two_hilbOne_affinePlane (ULift.{u} ℚ)).2

/-- Under standard Lean axioms, obstruction: over any field `k`, `DualNumber k` is not formally
smooth over `k`. -/
theorem not_formallySmooth_dualNumber (k : Type u) [Field k] :
    ¬ Algebra.FormallySmooth k (DualNumber k) := by
  intro hfs
  let J : Ideal (Polynomial k) := Ideal.span {(X : Polynomial k) ^ 3}
  let B := Polynomial k ⧸ J; let xB : B := Ideal.Quotient.mk J X
  let I : Ideal B := Ideal.span {xB ^ 2}
  have hx3 : xB ^ 3 = 0 := by
    change (Ideal.Quotient.mk J X) ^ 3 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton _)
  have hI2 : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, Ideal.span_singleton_pow, Ideal.span_le]
    intro y hy; rcases Set.mem_singleton_iff.mp hy with rfl
    rw [SetLike.mem_coe, Ideal.mem_bot, show (xB ^ 2) ^ 2 = xB ^ 3 * xB by ring, hx3, zero_mul]
  let g : DualNumber k →ₐ[k] B ⧸ I :=
    DualNumber.lift ⟨⟨Algebra.ofId k (B ⧸ I), Ideal.Quotient.mk I xB⟩, by
      rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _),
      fun r ↦ (Algebra.commutes r (Ideal.Quotient.mk I xB)).symm⟩
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective (R := k) (A := DualNumber k) I hI2 g
  have hfeps : Ideal.Quotient.mk I (f DualNumber.eps) = Ideal.Quotient.mk I xB := by
    simpa [g, DualNumber.lift_apply_eps] using AlgHom.congr_fun hf DualNumber.eps
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hfeps)
  have hfeq : f DualNumber.eps = xB + xB ^ 2 * r := eq_add_of_sub_eq' hr
  have hsq : f DualNumber.eps * f DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hx2 : xB ^ 2 = 0 := by
    have hcalc : (xB + xB ^ 2 * r) * (xB + xB ^ 2 * r) = xB ^ 2 := by
      calc (xB + xB ^ 2 * r) * (xB + xB ^ 2 * r)
          = xB ^ 2 + 2 * (xB ^ 3 * r) + xB ^ 3 * (xB * r ^ 2) := by ring
        _ = xB ^ 2 := by rw [hx3]; ring
    rw [← hcalc, ← hfeq, hsq]
  have hdiv : (X : Polynomial k) ^ 3 ∣ (X : Polynomial k) ^ 2 := by
    rw [← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [xB] using hx2)
  have hdeg := Polynomial.natDegree_le_of_dvd hdiv (pow_ne_zero 2 Polynomial.X_ne_zero)
  simp only [Polynomial.natDegree_X_pow] at hdeg; omega

/-- Sharpness (under standard Lean axioms) counterexample for Pillar 3:
`Hilb¹(Spec (ℚ[ε]/(ε²)))` is not smooth. -/
theorem not_smooth_hilbOne_dualNumber_rat :
    let k := ULift.{u} ℚ
    ¬ Smooth (Module.Grassmannian.hilbToSpec k (DualNumber k) 1) := by
  intro k hsm
  have hcomp : (Module.Grassmannian.hilbOneIsoSpec k (DualNumber k)).inv ≫
      Module.Grassmannian.hilbToSpec k (DualNumber k) 1 =
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := by
    rw [Module.Grassmannian.hilbOneIsoSpec_inv, Module.Grassmannian.specToHilbOne_hilbToSpec]
  have hsmSpec : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) := by
    rw [← hcomp]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom] at hsmSpec
  exact not_formallySmooth_dualNumber k
    (RingHom.formallySmooth_algebraMap.mp hsmSpec.formallySmooth)

end FogartySmoothness

end PaperLib.AlgebraicGeometry.Stack.PicardQuot
