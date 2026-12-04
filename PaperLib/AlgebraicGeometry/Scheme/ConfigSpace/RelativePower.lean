module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.SectionTupleScheme

import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Relative Configuration Powers and Generalized Diagonal Morphisms

Given a morphism of schemes `f : X ⟶ S` and a finite index type `I`, the *relative configuration
power* `PaperLib.AlgebraicGeometry.relConfigSpace f I` (`X^I_S`) is the underlying scheme of the
categorical product `PaperLib.AlgebraicGeometry.relConfigOver f I = ∏ᶜ (fun _ : I ↦ Over.mk f)`
in `Over S`, equipped with its structure morphism
`PaperLib.AlgebraicGeometry.relConfigHom f I : relConfigSpace f I ⟶ S`, coordinate projections
`PaperLib.AlgebraicGeometry.relConfigProj f I i : relConfigSpace f I ⟶ X`, and universal lifting
operator `PaperLib.AlgebraicGeometry.relConfigLift`.

We construct the canonical boundary isomorphisms `PaperLib.AlgebraicGeometry.relConfigEmptyIso`
(`X^I_S ≅ S` for `IsEmpty I`) and `PaperLib.AlgebraicGeometry.relConfigUniqueIso` (`X^I_S ≅ X`
for `Unique I`), together with `PaperLib.AlgebraicGeometry.relConfigIsoSectionTupleScheme`
bridging `relConfigSpace f ι` to `TauCeti.AlgebraicGeometry.sectionTupleScheme f ι`. By
finite-product induction in `Over S`, any `MorphismProperty` containing identities and stable
under composition and base change transfers from `f` to `relConfigHom f I`
(`PaperLib.AlgebraicGeometry.relConfigHom_hasProperty`), giving instances for separated, smooth,
proper, flat, and locally-of-finite-type morphisms.

Contravariantly associated to any map `φ : I → J` between finite index types is the *generalized
diagonal morphism*
`PaperLib.AlgebraicGeometry.relConfigDiag f φ : relConfigSpace f J ⟶ relConfigSpace f I` sending
`(x_j)_{j ∈ J}` to `(x_{φ(i)})_{i ∈ I}`, promoting equivalences `e : I ≃ J` to isomorphisms
`PaperLib.AlgebraicGeometry.relConfigEquivIso f e`. When `φ` is surjective, `relConfigDiag f φ`
is unconditionally a monomorphism (`PaperLib.AlgebraicGeometry.mono_relConfigDiag`), test-scheme
morphisms factoring through `relConfigDiag f φ` are characterized by fiberwise coordinate
agreement (`PaperLib.AlgebraicGeometry.exists_factor_relConfigDiag_iff`), and section retraction
via `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id` shows that `relConfigDiag f φ`
is a closed immersion whenever `f` is separated
(`PaperLib.AlgebraicGeometry.isClosedImmersion_relConfigDiag`). Using `K`-rational sections
`PaperLib.AlgebraicGeometry.affineLinePoint` of `𝔸¹_K → Spec K`, we give positive and negative
monomorphism and closed-immersion witnesses on `𝔸¹_K` over any field `K`.

## Main definitions

* `PaperLib.AlgebraicGeometry.relConfigOver`, `PaperLib.AlgebraicGeometry.relConfigSpace`,
  `PaperLib.AlgebraicGeometry.relConfigHom`, `PaperLib.AlgebraicGeometry.relConfigProj`,
  `PaperLib.AlgebraicGeometry.relConfigLift`: the `I`-indexed relative configuration power `X^I_S`
  in `Over S`, structure morphism to `S`, coordinate projections to `X`, and universal lift.
* `PaperLib.AlgebraicGeometry.relConfigEmptyIso`,
  `PaperLib.AlgebraicGeometry.relConfigUniqueIso`,
  `PaperLib.AlgebraicGeometry.relConfigIsoSectionTupleScheme`: boundary isomorphisms and
  comparison with `TauCeti.AlgebraicGeometry.sectionTupleScheme`.
* `PaperLib.AlgebraicGeometry.relConfigDiag`, `PaperLib.AlgebraicGeometry.relConfigEquivIso`:
  generalized diagonal morphisms `Δ_φ : X^J_S ⟶ X^I_S` and reindexing isomorphisms along `I ≃ J`.
* `PaperLib.AlgebraicGeometry.affineLinePoint`: `K`-rational points of `𝔸¹_K`.

## Main results

* `PaperLib.AlgebraicGeometry.relConfigSpace_hom_ext`,
  `PaperLib.AlgebraicGeometry.relConfigSpace_hom_ext_of_nonempty`: coordinate extensionality into
  `X^I_S`.
* `PaperLib.AlgebraicGeometry.relConfigHom_hasProperty`,
  `PaperLib.AlgebraicGeometry.instIsSeparatedRelConfigHom`,
  `PaperLib.AlgebraicGeometry.instSmoothRelConfigHom`,
  `PaperLib.AlgebraicGeometry.instIsProperRelConfigHom`,
  `PaperLib.AlgebraicGeometry.instFlatRelConfigHom`,
  `PaperLib.AlgebraicGeometry.instLocallyOfFiniteTypeRelConfigHom`: permanence of morphism
  properties.
* `PaperLib.AlgebraicGeometry.mono_relConfigDiag`,
  `PaperLib.AlgebraicGeometry.exists_factor_relConfigDiag_iff`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_relConfigDiag`: monomorphicity, functor-of-points
  factorization, and closed-immersion theorem for surjective marking maps.
* `PaperLib.AlgebraicGeometry.affineLinePoint_ne_of_ne`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_relConfigDiag_affineLine_finTwo_finOne`,
  `PaperLib.AlgebraicGeometry.mono_relConfigDiag_affineLine_finTwo_finOne`,
  `PaperLib.AlgebraicGeometry.not_mono_relConfigDiag_affineLine_const_zero`,
  `PaperLib.AlgebraicGeometry.not_isClosedImmersion_relConfigDiag_affineLine_const_zero`:
  positive and negative diagonal witnesses on `𝔸¹_K` over any field `K`.

## References

* W. Fulton and R. MacPherson, *A Compactification of Configuration Spaces*,
  Annals of Mathematics (1994), `doi:10.2307/2946631`.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : I. Le langage des
  schémas*, Publications Mathématiques de l'IHÉS (1960), `doi:10.1007/bf02684778`.
* R. Hartshorne, *Algebraic Geometry*, Springer (1977), `doi:10.1007/978-1-4757-3849-0`.
-/

public section

open CategoryTheory Limits

universe u

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### 1. Relative Configuration Powers in `Over S` -/

section RelativePower

/-- The relative `I`-indexed configuration power of a scheme morphism `f : X ⟶ S` in `Over S`,
defined as the categorical product `∏ᶜ (fun _ : I ↦ Over.mk f)`. -/
@[expose] noncomputable def relConfigOver {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    Over S :=
  ∏ᶜ (fun _ : I ↦ Over.mk f)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.relConfigOver`. -/
lemma relConfigOver_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    relConfigOver f I = ∏ᶜ (fun _ : I ↦ Over.mk f) := rfl

/-- The relative `I`-indexed configuration power `X^I_S` of a scheme morphism `f : X ⟶ S` over a
finite index type `I`, defined as the underlying scheme of
`PaperLib.AlgebraicGeometry.relConfigOver f I`. -/
@[expose] noncomputable def relConfigSpace {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    Scheme.{u} :=
  (relConfigOver f I).left

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.relConfigSpace`. -/
lemma relConfigSpace_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    relConfigSpace f I = (relConfigOver f I).left := rfl

/-- The canonical structure morphism `X^I_S ⟶ S` of
`PaperLib.AlgebraicGeometry.relConfigSpace f I`. -/
@[expose] noncomputable def relConfigHom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    relConfigSpace f I ⟶ S :=
  (relConfigOver f I).hom

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.relConfigHom`. -/
lemma relConfigHom_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    relConfigHom f I = (relConfigOver f I).hom := rfl

/-- The `i`-th coordinate projection `pr_i : X^I_S ⟶ X` from
`PaperLib.AlgebraicGeometry.relConfigSpace`. -/
@[expose] noncomputable def relConfigProj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I]
    (i : I) : relConfigSpace f I ⟶ X :=
  (Pi.π (fun _ : I ↦ Over.mk f) i).left

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.relConfigProj`. -/
lemma relConfigProj_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] (i : I) :
    relConfigProj f I i = (Pi.π (fun _ : I ↦ Over.mk f) i).left := rfl

/-- Every coordinate projection `relConfigProj f I i` commutes with the structure morphisms
to `S`. -/
@[simp, grind =, reassoc]
lemma relConfigProj_comp {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] (i : I) :
    relConfigProj f I i ≫ f = relConfigHom f I :=
  Over.w (Pi.π (fun _ : I ↦ Over.mk f) i)

/-- The universal lift `(p_i)_{i ∈ I} : T ⟶ X^I_S` of an `I`-indexed family of morphisms
`p : I → (T ⟶ X)` over `g : T ⟶ S` satisfying `p i ≫ f = g`. -/
@[expose] noncomputable def relConfigLift {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (g : T ⟶ S) (p : I → (T ⟶ X)) (hp : ∀ i, p i ≫ f = g) : T ⟶ relConfigSpace f I :=
  (Pi.lift (f := fun _ : I ↦ Over.mk f) (P := Over.mk g) (fun i ↦ Over.homMk (p i) (hp i))).left

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.relConfigLift`. -/
lemma relConfigLift_def {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (g : T ⟶ S) (p : I → (T ⟶ X)) (hp : ∀ i, p i ≫ f = g) :
    relConfigLift f g p hp =
      (Pi.lift (f := fun _ : I ↦ Over.mk f) (P := Over.mk g)
        (fun i ↦ Over.homMk (p i) (hp i))).left := rfl

/-- Postcomposing `relConfigLift f g p hp` with the `i`-th projection recovers `p i`. -/
@[simp, grind =, reassoc]
lemma relConfigLift_proj {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (g : T ⟶ S) (p : I → (T ⟶ X)) (hp : ∀ i, p i ≫ f = g) (i : I) :
    relConfigLift f g p hp ≫ relConfigProj f I i = p i := by
  change (Pi.lift (f := fun _ : I ↦ Over.mk f) (P := Over.mk g)
    (fun i ↦ Over.homMk (p i) (hp i)) ≫ Pi.π _ i).left = p i
  rw [limit.lift_π]
  rfl

/-- Postcomposing `relConfigLift f g p hp` with `relConfigHom f I` recovers the base morphism
`g`. -/
@[simp, grind =, reassoc]
lemma relConfigLift_hom {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (g : T ⟶ S) (p : I → (T ⟶ X)) (hp : ∀ i, p i ≫ f = g) :
    relConfigLift f g p hp ≫ relConfigHom f I = g :=
  Over.w (Pi.lift (f := fun _ : I ↦ Over.mk f) (P := Over.mk g) (fun i ↦ Over.homMk (p i) (hp i)))

/-- Universal extensionality for morphisms into `PaperLib.AlgebraicGeometry.relConfigSpace`: two
morphisms `h₁, h₂ : T ⟶ relConfigSpace f I` are equal when they agree over `S` and along every
coordinate projection `relConfigProj f I i`. -/
theorem relConfigSpace_hom_ext {S X T : Scheme.{u}} {f : X ⟶ S} {I : Type*} [Finite I]
    {h₁ h₂ : T ⟶ relConfigSpace f I}
    (hS : h₁ ≫ relConfigHom f I = h₂ ≫ relConfigHom f I)
    (hπ : ∀ i : I, h₁ ≫ relConfigProj f I i = h₂ ≫ relConfigProj f I i) :
    h₁ = h₂ := by
  let m₁ : Over.mk (h₁ ≫ relConfigHom f I) ⟶ relConfigOver f I := Over.homMk h₁ rfl
  let m₂ : Over.mk (h₁ ≫ relConfigHom f I) ⟶ relConfigOver f I := Over.homMk h₂ hS.symm
  exact congrArg CommaMorphism.left
    (Limits.Pi.hom_ext (f := fun _ : I ↦ Over.mk f) m₁ m₂ fun i ↦ Over.OverMorphism.ext (hπ i))

/-- Over a nonempty finite index type `I`, two morphisms into
`PaperLib.AlgebraicGeometry.relConfigSpace f I` are equal whenever they agree along every
coordinate projection `relConfigProj f I i`. -/
theorem relConfigSpace_hom_ext_of_nonempty {S X T : Scheme.{u}} {f : X ⟶ S} {I : Type*}
    [Finite I] [Nonempty I] {h₁ h₂ : T ⟶ relConfigSpace f I}
    (hπ : ∀ i : I, h₁ ≫ relConfigProj f I i = h₂ ≫ relConfigProj f I i) :
    h₁ = h₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine relConfigSpace_hom_ext ?_ hπ
  rw [← relConfigProj_comp f I i₀, ← Category.assoc, hπ i₀, Category.assoc]

end RelativePower

/-! ### 2. Boundary Isomorphisms and `TauCeti` Section-Tuple Bridge -/

section BoundaryAndBridge

/-- Over an empty index type `I`, the relative configuration power `X^I_S` is canonically isomorphic
to the base scheme `S` via `relConfigHom f I`. -/
@[expose] noncomputable def relConfigEmptyIso {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [IsEmpty I] : relConfigSpace f I ≅ S where
  hom := relConfigHom f I
  inv := relConfigLift f (𝟙 S) (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i)
  hom_inv_id := relConfigSpace_hom_ext (by simp) fun i ↦ isEmptyElim i
  inv_hom_id := relConfigLift_hom f (𝟙 S) _ _

/-- The forward morphism of `relConfigEmptyIso f I` is the structure morphism `relConfigHom f I`. -/
@[simp]
lemma relConfigEmptyIso_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [IsEmpty I] :
    (relConfigEmptyIso f I).hom = relConfigHom f I := rfl

/-- The inverse of `relConfigEmptyIso f I` is a section of `relConfigHom f I`. -/
@[simp, reassoc]
lemma relConfigEmptyIso_inv_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [IsEmpty I] :
    (relConfigEmptyIso f I).inv ≫ relConfigHom f I = 𝟙 S :=
  (relConfigEmptyIso f I).inv_hom_id

/-- Over a `Unique` index type `I`, the relative configuration power `X^I_S` is canonically
isomorphic to `X` via projection onto `default : I`. -/
@[expose] noncomputable def relConfigUniqueIso {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Unique I] : relConfigSpace f I ≅ X where
  hom := relConfigProj f I default
  inv := relConfigLift f f (fun _ ↦ 𝟙 X) (fun _ ↦ Category.id_comp f)
  hom_inv_id := relConfigSpace_hom_ext_of_nonempty fun i ↦ by
    rw [Subsingleton.elim i default, Category.assoc, relConfigLift_proj, Category.comp_id,
      Category.id_comp]
  inv_hom_id := relConfigLift_proj f f _ _ default

/-- The forward morphism of `relConfigUniqueIso f I` is `relConfigProj f I default`. -/
@[simp]
lemma relConfigUniqueIso_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Unique I] :
    (relConfigUniqueIso f I).hom = relConfigProj f I default := rfl

/-- `relConfigUniqueIso f I` commutes with the structure morphisms to `S`. -/
@[reassoc]
lemma relConfigUniqueIso_hom_comp {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Unique I] :
    (relConfigUniqueIso f I).hom ≫ f = relConfigHom f I :=
  relConfigProj_comp f I default

/-- Composing `(relConfigUniqueIso f I).inv` with any coordinate projection is `𝟙 X`. -/
@[simp, reassoc]
lemma relConfigUniqueIso_inv_proj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Unique I] (i : I) :
    (relConfigUniqueIso f I).inv ≫ relConfigProj f I i = 𝟙 X :=
  relConfigLift_proj f f _ _ i

/-- Composing `(relConfigUniqueIso f I).inv` with `relConfigHom f I` recovers `f`. -/
@[simp, reassoc]
lemma relConfigUniqueIso_inv_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Unique I] :
    (relConfigUniqueIso f I).inv ≫ relConfigHom f I = f :=
  relConfigLift_hom f f _ _

/-- Canonical isomorphism identifying `PaperLib.AlgebraicGeometry.relConfigSpace f ι` with
`TauCeti.AlgebraicGeometry.sectionTupleScheme f ι` for any `ι : Type` with `[Fintype ι]`. -/
@[expose] noncomputable def relConfigIsoSectionTupleScheme {S X : Scheme.{u}} (f : X ⟶ S)
    (ι : Type) [Fintype ι] :
    relConfigSpace f ι ≅ TauCeti.AlgebraicGeometry.sectionTupleScheme f ι where
  hom := WidePullback.lift (relConfigHom f ι) (relConfigProj f ι) (relConfigProj_comp f ι)
  inv := relConfigLift f (WidePullback.base fun _ : ι ↦ f)
    (WidePullback.π fun _ : ι ↦ f) (WidePullback.π_arrow fun _ : ι ↦ f)
  hom_inv_id := relConfigSpace_hom_ext
    (by rw [Category.assoc, relConfigLift_hom, WidePullback.lift_base, Category.id_comp])
    (fun i ↦ by rw [Category.assoc, relConfigLift_proj, WidePullback.lift_π, Category.id_comp])
  inv_hom_id := WidePullback.hom_ext _ _ _
    (fun i ↦ by rw [Category.assoc, WidePullback.lift_π, relConfigLift_proj, Category.id_comp])
    (by rw [Category.assoc, WidePullback.lift_base, relConfigLift_hom, Category.id_comp])

/-- The forward morphism of `relConfigIsoSectionTupleScheme f ι` intertwines `WidePullback.π` with
`relConfigProj`. -/
@[simp, reassoc]
lemma relConfigIsoSectionTupleScheme_hom_π {S X : Scheme.{u}} (f : X ⟶ S)
    (ι : Type) [Fintype ι] (i : ι) :
    (relConfigIsoSectionTupleScheme f ι).hom ≫ WidePullback.π (fun _ : ι ↦ f) i =
      relConfigProj f ι i :=
  WidePullback.lift_π (fun _ : ι ↦ f) (relConfigHom f ι) (relConfigProj f ι)
    (relConfigProj_comp f ι) i

/-- The forward morphism of `relConfigIsoSectionTupleScheme f ι` intertwines `WidePullback.base`
with `relConfigHom`. -/
@[simp, reassoc]
lemma relConfigIsoSectionTupleScheme_hom_base {S X : Scheme.{u}} (f : X ⟶ S)
    (ι : Type) [Fintype ι] :
    (relConfigIsoSectionTupleScheme f ι).hom ≫ WidePullback.base (fun _ : ι ↦ f) =
      relConfigHom f ι :=
  WidePullback.lift_base (fun _ : ι ↦ f) (relConfigHom f ι) (relConfigProj f ι)
    (relConfigProj_comp f ι)

/-- The inverse of `relConfigIsoSectionTupleScheme f ι` intertwines `relConfigProj` with
`WidePullback.π`. -/
@[simp, reassoc]
lemma relConfigIsoSectionTupleScheme_inv_proj {S X : Scheme.{u}} (f : X ⟶ S)
    (ι : Type) [Fintype ι] (i : ι) :
    (relConfigIsoSectionTupleScheme f ι).inv ≫ relConfigProj f ι i =
      WidePullback.π (fun _ : ι ↦ f) i :=
  relConfigLift_proj f _ _ _ i

/-- The inverse of `relConfigIsoSectionTupleScheme f ι` intertwines `relConfigHom` with
`WidePullback.base`. -/
@[simp, reassoc]
lemma relConfigIsoSectionTupleScheme_inv_hom {S X : Scheme.{u}} (f : X ⟶ S)
    (ι : Type) [Fintype ι] :
    (relConfigIsoSectionTupleScheme f ι).inv ≫ relConfigHom f ι =
      WidePullback.base (fun _ : ι ↦ f) :=
  relConfigLift_hom f _ _ _

end BoundaryAndBridge

/-! ### 3. Permanence of Morphism Properties -/

section Permanence

private lemma over_pi_option_iso {S : Scheme.{u}} {J : Type*} [Finite J]
    (F : Option J → Over S) :
    Nonempty ((∏ᶜ F : Over S) ≅ F none ⨯ ∏ᶜ (fun j : J ↦ F (some j))) := by
  refine ⟨{
    hom := prod.lift (Pi.π F none) (Pi.lift fun j ↦ Pi.π F (some j))
    inv := Pi.lift fun o ↦ Option.casesOn o prod.fst (fun j ↦ prod.snd ≫ Pi.π _ j)
    hom_inv_id := Limits.Pi.hom_ext _ _ fun o ↦ by cases o <;> simp
    inv_hom_id := by
      ext1
      · simp
      · exact Limits.Pi.hom_ext _ _ fun j ↦ by simp }⟩

private lemma over_pi_hom_hasProperty (P : MorphismProperty Scheme.{u})
    [P.ContainsIdentities] [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    {S : Scheme.{u}} {I : Type*} [Finite I] (F : I → Over S)
    (hF : ∀ i, P (F i).hom) : P (∏ᶜ F).hom := by
  revert F
  refine @Finite.induction_empty_option
    (fun (J : Type _) ↦ ∀ [Finite J] (F : J → Over S), (∀ j, P (F j).hom) → P (∏ᶜ F).hom)
    ?_ ?_ ?_ I ‹_› ‹_›
  · intro α β e ih _ F hF
    have : Finite α := Finite.of_equiv β e.symm
    let ePi : (∏ᶜ (F ∘ e) : Over S) ≅ ∏ᶜ F := Pi.whiskerEquiv e (fun j ↦ Iso.refl (F (e j)))
    exact (P.over_iso_iff ePi).mp (ih (F ∘ e) fun j ↦ hF (e j))
  · intro _ F _
    let eTerm : (∏ᶜ F : Over S) ≅ Over.mk (𝟙 S) :=
      { hom := Over.homMk (∏ᶜ F).hom rfl
        inv := Pi.lift fun x ↦ x.elim
        hom_inv_id := Limits.Pi.hom_ext _ _ fun x ↦ x.elim
        inv_hom_id := Over.OverMorphism.ext
          (Over.w (Pi.lift (f := F) (P := Over.mk (𝟙 S)) fun x ↦ x.elim)) }
    exact (P.over_iso_iff eTerm).mpr (P.id_mem S)
  · intro J _ ih _ F hF
    obtain ⟨eOpt⟩ := over_pi_option_iso F
    rw [P.over_iso_iff eOpt]
    let Y := F none
    let Z : Over S := ∏ᶜ (fun j : J ↦ F (some j))
    have hhom : (Y ⨯ Z).hom =
        (Over.prodLeftIsoPullback Y Z).hom ≫ pullback.fst Y.hom Z.hom ≫ Y.hom := by
      rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
    rw [hhom, P.cancel_left_of_respectsIso]
    exact P.comp_mem _ _ (P.pullback_fst Y.hom Z.hom (ih _ fun j ↦ hF (some j))) (hF none)

/-- Any morphism property `P` on `Scheme` that contains identities and is stable under composition
and base change is inherited by `relConfigHom f I : X^I_S ⟶ S` from `f : X ⟶ S` for every finite
index type `I`. -/
theorem relConfigHom_hasProperty (P : MorphismProperty Scheme.{u})
    [P.ContainsIdentities] [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    {S X : Scheme.{u}} {f : X ⟶ S} (hf : P f) (I : Type*) [Finite I] :
    P (relConfigHom f I) :=
  over_pi_hom_hasProperty P (fun _ : I ↦ Over.mk f) fun _ ↦ hf

/-- When `f : X ⟶ S` is separated, `relConfigHom f I : X^I_S ⟶ S` is separated for every finite
index type `I`. -/
@[expose] instance instIsSeparatedRelConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (I : Type*) [Finite I] : IsSeparated (relConfigHom f I) := by
  have : MorphismProperty.ContainsIdentities @IsSeparated.{u} := ⟨fun _ ↦ inferInstance⟩
  exact relConfigHom_hasProperty @IsSeparated.{u} ‹_› I

/-- When `f : X ⟶ S` is smooth, `relConfigHom f I : X^I_S ⟶ S` is smooth for every finite index
type `I`. -/
@[expose] instance instSmoothRelConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (I : Type*) [Finite I] : Smooth (relConfigHom f I) := by
  have : MorphismProperty.ContainsIdentities @Smooth.{u} := ⟨fun _ ↦ inferInstance⟩
  exact relConfigHom_hasProperty @Smooth.{u} ‹_› I

/-- When `f : X ⟶ S` is proper, `relConfigHom f I : X^I_S ⟶ S` is proper for every finite index
type `I`. -/
@[expose] instance instIsProperRelConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (I : Type*) [Finite I] : IsProper (relConfigHom f I) := by
  have : MorphismProperty.ContainsIdentities @IsProper.{u} := ⟨fun _ ↦ inferInstance⟩
  exact relConfigHom_hasProperty @IsProper.{u} ‹_› I

/-- When `f : X ⟶ S` is flat, `relConfigHom f I : X^I_S ⟶ S` is flat for every finite index type
`I`. -/
@[expose] instance instFlatRelConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (I : Type*) [Finite I] : Flat (relConfigHom f I) := by
  have : MorphismProperty.ContainsIdentities @Flat.{u} := ⟨fun _ ↦ inferInstance⟩
  exact relConfigHom_hasProperty @Flat.{u} ‹_› I

/-- When `f : X ⟶ S` is locally of finite type, `relConfigHom f I : X^I_S ⟶ S` is locally of finite
type for every finite index type `I`. -/
@[expose] instance instLocallyOfFiniteTypeRelConfigHom {S X : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (I : Type*) [Finite I] :
    LocallyOfFiniteType (relConfigHom f I) := by
  have : MorphismProperty.ContainsIdentities @LocallyOfFiniteType.{u} := ⟨fun _ ↦ inferInstance⟩
  exact relConfigHom_hasProperty @LocallyOfFiniteType.{u} ‹_› I

end Permanence

/-! ### 4. Generalized Diagonal Morphisms -/

section Diagonals

/-- The generalized diagonal morphism `Δ_φ : X^J_S ⟶ X^I_S` contravariantly associated to a map
`φ : I → J` between finite index types, characterized over `S` by
`relConfigDiag f φ ≫ relConfigProj f I i = relConfigProj f J (φ i)`. -/
@[expose] noncomputable def relConfigDiag {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*} [Finite I]
    [Finite J] (φ : I → J) : relConfigSpace f J ⟶ relConfigSpace f I :=
  relConfigLift f (relConfigHom f J) (fun i ↦ relConfigProj f J (φ i))
    (fun i ↦ relConfigProj_comp f J (φ i))

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.relConfigDiag`. -/
lemma relConfigDiag_def {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*} [Finite I] [Finite J]
    (φ : I → J) :
    relConfigDiag f φ =
      relConfigLift f (relConfigHom f J) (fun i ↦ relConfigProj f J (φ i))
        (fun i ↦ relConfigProj_comp f J (φ i)) := rfl

/-- Postcomposing `relConfigDiag f φ` with the `i`-th projection gives projection `φ i`. -/
@[simp, grind =, reassoc]
lemma relConfigDiag_proj {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*} [Finite I] [Finite J]
    (φ : I → J) (i : I) :
    relConfigDiag f φ ≫ relConfigProj f I i = relConfigProj f J (φ i) :=
  relConfigLift_proj f _ _ _ i

/-- `relConfigDiag f φ` is a morphism over `S`. -/
@[simp, grind =, reassoc]
lemma relConfigDiag_hom {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*} [Finite I] [Finite J]
    (φ : I → J) :
    relConfigDiag f φ ≫ relConfigHom f I = relConfigHom f J :=
  relConfigLift_hom f _ _ _

/-- The generalized diagonal along `id : I → I` is the identity morphism on `X^I_S`. -/
@[simp, grind =]
lemma relConfigDiag_id {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    relConfigDiag f (id : I → I) = 𝟙 (relConfigSpace f I) :=
  relConfigSpace_hom_ext (by simp) fun i ↦ by simp

/-- Contravariant functoriality of `PaperLib.AlgebraicGeometry.relConfigDiag` under composition. -/
@[simp, grind =, reassoc]
lemma relConfigDiag_comp {S X : Scheme.{u}} (f : X ⟶ S) {I J K : Type*}
    [Finite I] [Finite J] [Finite K] (φ : I → J) (ψ : J → K) :
    relConfigDiag f ψ ≫ relConfigDiag f φ = relConfigDiag f (ψ ∘ φ) :=
  relConfigSpace_hom_ext (by simp) fun i ↦ by simp

/-- Canonical reindexing isomorphism `X^J_S ≅ X^I_S` contravariantly induced by an equivalence
`e : I ≃ J` between finite index types. -/
@[expose] noncomputable def relConfigEquivIso {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*}
    [Finite I] [Finite J] (e : I ≃ J) : relConfigSpace f J ≅ relConfigSpace f I where
  hom := relConfigDiag f e
  inv := relConfigDiag f e.symm
  hom_inv_id := by rw [relConfigDiag_comp, e.self_comp_symm, relConfigDiag_id]
  inv_hom_id := by rw [relConfigDiag_comp, e.symm_comp_self, relConfigDiag_id]

/-- The forward morphism of `relConfigEquivIso f e` is `relConfigDiag f e`. -/
@[simp]
lemma relConfigEquivIso_hom {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*}
    [Finite I] [Finite J] (e : I ≃ J) :
    (relConfigEquivIso f e).hom = relConfigDiag f e := rfl

/-- The inverse morphism of `relConfigEquivIso f e` is `relConfigDiag f e.symm`. -/
@[simp]
lemma relConfigEquivIso_inv {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*}
    [Finite I] [Finite J] (e : I ≃ J) :
    (relConfigEquivIso f e).inv = relConfigDiag f e.symm := rfl

/-- Every surjective map `φ : I → J` between finite index types induces a monomorphism
`relConfigDiag f φ : X^J_S ⟶ X^I_S` in `Scheme`, unconditionally on `f : X ⟶ S`. -/
theorem mono_relConfigDiag {S X : Scheme.{u}} (f : X ⟶ S) {I J : Type*} [Finite I] [Finite J]
    {φ : I → J} (hφ : Function.Surjective φ) : Mono (relConfigDiag f φ) where
  right_cancellation u₁ u₂ hu := by
    refine relConfigSpace_hom_ext ?_ fun j ↦ ?_
    · have hS := hu =≫ relConfigHom f I
      rwa [Category.assoc, Category.assoc, relConfigDiag_hom] at hS
    · obtain ⟨i, rfl⟩ := hφ j
      have hπ := hu =≫ relConfigProj f I i
      rwa [Category.assoc, Category.assoc, relConfigDiag_proj] at hπ

/-- Functor-of-points factorization characterization for generalized diagonals: for a surjective map
`φ : I → J` between finite index types, a morphism `t : T ⟶ relConfigSpace f I` factors through
`relConfigDiag f φ` if and only if `t ≫ relConfigProj f I i₁ = t ≫ relConfigProj f I i₂` whenever
`φ i₁ = φ i₂`. -/
theorem exists_factor_relConfigDiag_iff {S X T : Scheme.{u}} (f : X ⟶ S) {I J : Type*}
    [Finite I] [Finite J] {φ : I → J} (hφ : Function.Surjective φ)
    (t : T ⟶ relConfigSpace f I) :
    (∃ u : T ⟶ relConfigSpace f J, u ≫ relConfigDiag f φ = t) ↔
      ∀ i₁ i₂ : I, φ i₁ = φ i₂ → t ≫ relConfigProj f I i₁ = t ≫ relConfigProj f I i₂ := by
  constructor
  · rintro ⟨u, rfl⟩ i₁ i₂ hφeq
    rw [Category.assoc, Category.assoc, relConfigDiag_proj, relConfigDiag_proj, hφeq]
  · intro hconst
    let s : J → I := Function.surjInv hφ
    by_cases hI : Nonempty I
    · refine ⟨relConfigLift f (t ≫ relConfigHom f I)
        (fun j ↦ t ≫ relConfigProj f I (s j)) (fun j ↦ by simp), ?_⟩
      refine relConfigSpace_hom_ext (by simp) fun i ↦ ?_
      rw [Category.assoc, relConfigDiag_proj, relConfigLift_proj]
      exact hconst (s (φ i)) i (Function.surjInv_eq hφ (φ i))
    · have : IsEmpty I := not_nonempty_iff.mp hI
      exact ⟨relConfigLift f (t ≫ relConfigHom f I)
        (fun j ↦ isEmptyElim (s j)) (fun j ↦ isEmptyElim (s j)),
        relConfigSpace_hom_ext (by simp) fun i ↦ isEmptyElim i⟩

/-- Over a separated morphism `f : X ⟶ S`, every surjective map `φ : I → J` between finite index
types induces a closed immersion `relConfigDiag f φ : X^J_S ↪ X^I_S`. -/
theorem isClosedImmersion_relConfigDiag {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I J : Type*} [Finite I] [Finite J] {φ : I → J} (hφ : Function.Surjective φ) :
    IsClosedImmersion (relConfigDiag f φ) := by
  let s : J → I := Function.surjInv hφ
  have hcomp : IsSeparated (relConfigDiag f s ≫ relConfigHom f J) := by
    rw [relConfigDiag_hom]; infer_instance
  have : IsSeparated (relConfigDiag f s) :=
    @IsSeparated.of_comp _ _ _ (relConfigDiag f s) (relConfigHom f J) hcomp
  refine Scheme.Hom.isClosedImmersion_of_comp_eq_id (relConfigDiag f φ) (f := relConfigDiag f s) ?_
  rw [relConfigDiag_comp, Function.comp_surjInv hφ, relConfigDiag_id]

end Diagonals

/-! ### 5. Affine-Line Rational Points and Diagonal Witnesses -/

section AffineLineWitnesses

/-- The `K`-rational point `c : Spec K ⟶ 𝔸¹_K` of `𝔸(ULift.{u} (Fin 1); Spec (.of K))` over a field
`K`. -/
@[expose] noncomputable def affineLinePoint (K : Type u) [Field K] (c : K) :
    Spec (.of K) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (fun _ ↦ c)).toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.affineLinePoint`. -/
lemma affineLinePoint_def (K : Type u) [Field K] (c : K) :
    affineLinePoint K c =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (fun _ ↦ c)).toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv := rfl

/-- Every `K`-rational point `affineLinePoint K c` is a section of `𝔸¹_K ⟶ Spec K`. -/
@[simp, grind =, reassoc]
lemma affineLinePoint_over (K : Type u) [Field K] (c : K) :
    affineLinePoint K c ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) =
      𝟙 (Spec (.of K)) := by
  rw [affineLinePoint_def, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp,
    ← Spec.map_id (.of K)]
  congr 1; ext x
  exact MvPolynomial.aeval_C (fun _ : ULift.{u} (Fin 1) ↦ c) x

/-- Distinct scalars `c₁ ≠ c₂` in a field `K` determine distinct `K`-points of `𝔸¹_K`. -/
theorem affineLinePoint_ne_of_ne (K : Type u) [Field K] {c₁ c₂ : K} (h : c₁ ≠ c₂) :
    affineLinePoint K c₁ ≠ affineLinePoint K c₂ := by
  intro heq
  have heq' := heq =≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).hom
  rw [affineLinePoint_def, affineLinePoint_def, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.comp_id] at heq'
  have hx := ConcreteCategory.congr_hom (Spec.map_injective heq')
    (MvPolynomial.X (ULift.up (0 : Fin 1)))
  change MvPolynomial.aeval (R := K) (fun _ ↦ c₁) (MvPolynomial.X (ULift.up 0)) =
    MvPolynomial.aeval (R := K) (fun _ ↦ c₂) (MvPolynomial.X (ULift.up 0)) at hx
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hx
  exact h hx

/-- Positive witness on `𝔸¹_K`: the binary diagonal `𝔸¹_K ⟶ (𝔸¹_K)^2_K` induced by the unique
surjection `Fin 2 → Fin 1` is a closed immersion over any field `K`. -/
theorem isClosedImmersion_relConfigDiag_affineLine_finTwo_finOne (K : Type u) [Field K] :
    IsClosedImmersion
      (relConfigDiag (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        (fun _ : Fin 2 ↦ (0 : Fin 1))) :=
  isClosedImmersion_relConfigDiag _ fun j ↦ ⟨0, Subsingleton.elim _ j⟩

/-- Positive witness on `𝔸¹_K`: the binary diagonal `𝔸¹_K ⟶ (𝔸¹_K)^2_K` induced by the unique
surjection `Fin 2 → Fin 1` is a monomorphism over any field `K`. -/
theorem mono_relConfigDiag_affineLine_finTwo_finOne (K : Type u) [Field K] :
    Mono
      (relConfigDiag (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        (fun _ : Fin 2 ↦ (0 : Fin 1))) :=
  mono_relConfigDiag _ fun j ↦ ⟨0, Subsingleton.elim _ j⟩

/-- Negative witness on `𝔸¹_K`: for the non-surjective map `fun _ : Fin 1 ↦ (0 : Fin 2)`, the
induced generalized diagonal `(𝔸¹_K)^2_K ⟶ (𝔸¹_K)^1_K` (forgetting coordinate `1`) is not a
monomorphism over any field `K`, since the distinct `K`-points `(0, 0)` and `(0, 1)` have equal
postcomposition. -/
theorem not_mono_relConfigDiag_affineLine_const_zero (K : Type u) [Field K] :
    ¬ Mono
      (relConfigDiag (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        (fun _ : Fin 1 ↦ (0 : Fin 2))) := by
  let f := (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  let t₀ : Spec (.of K) ⟶ relConfigSpace f (Fin 2) :=
    relConfigLift f (𝟙 (Spec (.of K)))
      (fun _ ↦ affineLinePoint K 0) (fun _ ↦ affineLinePoint_over K 0)
  let t₁ : Spec (.of K) ⟶ relConfigSpace f (Fin 2) :=
    relConfigLift f (𝟙 (Spec (.of K)))
      (![affineLinePoint K 0, affineLinePoint K 1])
      (fun i ↦ by fin_cases i <;> exact affineLinePoint_over K _)
  intro hmono
  have hcomp :
      t₀ ≫ relConfigDiag f (fun _ : Fin 1 ↦ (0 : Fin 2)) =
        t₁ ≫ relConfigDiag f (fun _ : Fin 1 ↦ (0 : Fin 2)) := by
    refine relConfigSpace_hom_ext_of_nonempty fun i ↦ ?_
    rw [Category.assoc, Category.assoc, relConfigDiag_proj, relConfigLift_proj, relConfigLift_proj]
    rfl
  have heq : t₀ = t₁ := (@cancel_mono _ _ _ _ _ _ hmono t₀ t₁).mp hcomp
  have h1 := heq =≫ relConfigProj f (Fin 2) 1
  rw [relConfigLift_proj, relConfigLift_proj] at h1
  exact affineLinePoint_ne_of_ne K zero_ne_one h1

/-- Negative witness on `𝔸¹_K`: for the non-surjective map `fun _ : Fin 1 ↦ (0 : Fin 2)`, the
induced generalized diagonal `(𝔸¹_K)^2_K ⟶ (𝔸¹_K)^1_K` is not a closed immersion over any field
`K`. -/
theorem not_isClosedImmersion_relConfigDiag_affineLine_const_zero (K : Type u) [Field K] :
    ¬ IsClosedImmersion
      (relConfigDiag (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        (fun _ : Fin 1 ↦ (0 : Fin 2))) := by
  intro hci
  exact not_mono_relConfigDiag_affineLine_const_zero K inferInstance

end AffineLineWitnesses

end PaperLib.AlgebraicGeometry
