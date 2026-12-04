module

public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

import Mathlib.Algebra.Field.ULift
import PaperLib.Meta.Megatheorem

/-!
# The Keel–Mori Coarse Moduli Space Theorem, Base Cases, and Infinite-Stabilizer Obstructions

This module states the Keel–Mori coarse moduli space theorem for algebraic stacks with finite
inertia as a literature megatheorem (`PaperLib.AlgebraicGeometry.keel_mori_coarse_moduli_space`),
derives its separatedness, uniqueness, and scheme-universal-property corollaries, and proves under
standard Lean axioms:
1. **Base cases**: schemes (`𝔸¹_ℚ`), algebraic spaces, and finite-group affine action prestacks
   `[Spec A / G]` (including the non-fine witness `[𝔸¹_ℚ / (ℤ/2ℤ)]`).
2. **Sharpness counterexamples (`B𝔾_m` and `[𝔸¹/𝔾_m]`)**:
   `PaperLib.AlgebraicGeometry.invertibleSheafStack` (`B𝔾_m`) has infinite stabilizer `ℚˣ` at
   `𝒪_{Spec ℚ}` and fails `HasFiniteInertia` / `HasFiniteDiagonal`;
   `PaperLib.AlgebraicGeometry.lineBundleSectionStack` (`[𝔸¹/𝔾_m]`) has infinite stabilizer at the
   origin, fails `HasFiniteInertia`, admits no separated coarse moduli algebraic space, and admits
   no coarse moduli scheme (even non-separated).

## Main definitions

- Affine action groupoids `[Spec A / G]`:
  `PaperLib.AlgebraicGeometry.AffineActionObj`,
  `PaperLib.AlgebraicGeometry.instGroupoidAffineActionObj`,
  `PaperLib.AlgebraicGeometry.AffineActionObj.toIso`,
  `PaperLib.AlgebraicGeometry.affineActionPullback`,
  `PaperLib.AlgebraicGeometry.affineActionPrestack`,
  `PaperLib.AlgebraicGeometry.instIsInGroupoidsAffineActionPrestack`,
  `PaperLib.AlgebraicGeometry.isoClassPresheafAffineActionPrestackIso`,
  `PaperLib.AlgebraicGeometry.affineActionToQuotient`.
- Classifying stack `B𝔾_m` of invertible sheaves:
  `PaperLib.AlgebraicGeometry.unitInvertibleSheaf`,
  `PaperLib.AlgebraicGeometry.invertiblePullbackId`,
  `PaperLib.AlgebraicGeometry.invertiblePullbackComp`,
  `PaperLib.AlgebraicGeometry.invertibleSheafStack`,
  `PaperLib.AlgebraicGeometry.instIsInGroupoidsInvertibleSheafStack`,
  `PaperLib.AlgebraicGeometry.invertibleSheafStack.trivialObj`,
  `PaperLib.AlgebraicGeometry.autInvertibleSheafStackTrivialMulEquiv`.
- Quotient stack `[𝔸¹/𝔾_m]` of line bundles with global sections:
  `PaperLib.AlgebraicGeometry.LineBundleSection`,
  `PaperLib.AlgebraicGeometry.LineBundleSectionIso`,
  `PaperLib.AlgebraicGeometry.instGroupoidLineBundleSection`,
  `PaperLib.AlgebraicGeometry.LineBundleSectionIso.toIso`,
  `PaperLib.AlgebraicGeometry.lineBundleSectionPullback`,
  `PaperLib.AlgebraicGeometry.lineBundleSectionPullbackId`,
  `PaperLib.AlgebraicGeometry.lineBundleSectionPullbackComp`,
  `PaperLib.AlgebraicGeometry.lineBundleSectionStack`,
  `PaperLib.AlgebraicGeometry.instIsInGroupoidsLineBundleSectionStack`,
  `PaperLib.AlgebraicGeometry.lineBundleSectionStack.ofGlobalSection`,
  `PaperLib.AlgebraicGeometry.pullbackOfGlobalSectionIso`,
  `PaperLib.AlgebraicGeometry.ofGlobalSectionMulUnitIso`,
  `PaperLib.AlgebraicGeometry.autLineBundleSectionZeroMulEquiv`.

## Main results

- Megatheorem and corollaries:
  `PaperLib.AlgebraicGeometry.keel_mori_coarse_moduli_space`,
  `PaperLib.AlgebraicGeometry.keel_mori_separated_of_finite_diagonal`,
  `PaperLib.AlgebraicGeometry.keel_mori_separated_deligneMumford`,
  `PaperLib.AlgebraicGeometry.keel_mori_unique_coarse_moduli_space`,
  `PaperLib.AlgebraicGeometry.keel_mori_scheme_universal_property`.
- Base cases (under standard Lean axioms):
  `PaperLib.AlgebraicGeometry.exists_coarseModuliAlgSpace_discrete_yoneda`,
  `PaperLib.AlgebraicGeometry.exists_separated_coarseModuliAlgSpace_discrete_yoneda`,
  `PaperLib.AlgebraicGeometry.exists_separated_coarseModuliAlgSpace_affineLine_rat`,
  `PaperLib.AlgebraicGeometry.exists_coarseModuliAlgSpace_discrete_of_isAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.finite_aut_affineActionPrestack`,
  `PaperLib.AlgebraicGeometry.isCoarseModuli_affineActionPrestack_of_finite`,
  `PaperLib.AlgebraicGeometry.coarseModuli_not_fine_affineActionPrestack_ratPoly_zmod2`.
- Infinite-stabilizer sharpness counterexamples (under standard Lean axioms):
  `PaperLib.AlgebraicGeometry.infinite_aut_invertibleSheafStack_rat`,
  `PaperLib.AlgebraicGeometry.not_hasFiniteInertia_invertibleSheafStack`,
  `PaperLib.AlgebraicGeometry.not_hasFiniteDiagonal_invertibleSheafStack`,
  `PaperLib.AlgebraicGeometry.infinite_aut_lineBundleSectionStack_zero_rat`,
  `PaperLib.AlgebraicGeometry.not_hasFiniteInertia_lineBundleSectionStack`,
  `PaperLib.AlgebraicGeometry.not_hasFiniteDiagonal_lineBundleSectionStack`,
  `PaperLib.AlgebraicGeometry.ne_isoClass_zero_one_lineBundleSectionStack`,
  `PaperLib.AlgebraicGeometry.not_exists_separated_coarseModuliAlgSpace_lineBundleSectionStack`,
  `PaperLib.AlgebraicGeometry.not_injective_app_spec_algClosed_of_scheme`,
  `PaperLib.AlgebraicGeometry.not_exists_coarseModuliScheme_lineBundleSectionStack`.

## References

- S. Keel and S. Mori, *Quotients by groupoids*, *Ann. of Math.* (2) **145** (1997), no. 1,
  193–213, DOI `10.2307/2951828`, Thm. 1.1.
- D. Rydh, *Existence and properties of geometric quotients*, *J. Algebraic Geom.* **22** (2013),
  629–669, DOI `10.1090/s1056-3911-2013-00615-3`, Thm. 6.12.
- M. Olsson, *Algebraic Spaces and Stacks*, Amer. Math. Soc. Colloq. Publ. **62**, Amer. Math.
  Soc., Providence, RI, 2016, ISBN `9781470427986`, DOI `10.1090/coll/062`.
- G. Laumon and L. Moret-Bailly, *Champs algébriques*, Ergeb. Math. Grenzgeb. (3) **39**,
  Springer-Verlag, Berlin, 2000, ISBN `9783540657613`, DOI `10.1007/978-3-540-24899-6`.
- The Stacks Project Authors, *The Stacks Project*, Tag `0DUT`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory

namespace PaperLib.AlgebraicGeometry

open TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory PaperLib.CategoryTheory.Pseudofunctor
open _root_.AlgebraicGeometry Polynomial

universe u

/-! ### 1. Pillar 2 — Keel–Mori Coarse Moduli Space Megatheorem and Corollaries -/

/-- **Keel–Mori coarse moduli space theorem** (S. Keel and S. Mori, *Quotients by groupoids*,
*Ann. of Math.* (2) **145** (1997), no. 1, 193–213, DOI `10.2307/2951828`, Thm. 1.1; D. Rydh,
*Existence and properties of geometric quotients*, *J. Algebraic Geom.* **22** (2013), 629–669,
DOI `10.1090/s1056-3911-2013-00615-3`, Thm. 6.12; Stacks Project, Tag `0DUT`): every algebraic
stack `𝒳` with finite inertia admits a coarse moduli algebraic space
`φ : π₀(𝒳) ⟶ M ⋙ uliftFunctor`; if `𝒳` has finite diagonal, `M` is separated. -/
megatheorem keel_mori_coarse_moduli_space (𝒳 : SchPseudofunctor.{u})
    (hX : IsAlgebraicStack 𝒳) [HasFiniteInertia 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ (HasFiniteDiagonal 𝒳 → IsSeparatedAlgSpace M)

/-- Every algebraic stack with finite diagonal admits a separated coarse moduli algebraic space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_of_finite_diagonal (𝒳 : SchPseudofunctor.{u})
    (hX : IsAlgebraicStack 𝒳) [hdiag : HasFiniteDiagonal 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  let ⟨M, φ, hφ, hsep⟩ := keel_mori_coarse_moduli_space 𝒳 hX; ⟨M, φ, hφ, hsep hdiag⟩

/-- Every Deligne–Mumford stack with finite diagonal admits a separated coarse moduli space. -/
@[megatheorem_corollary]
theorem keel_mori_separated_deligneMumford (𝒳 : SchPseudofunctor.{u})
    (hX : IsDeligneMumfordStack 𝒳) [HasFiniteDiagonal 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧ IsSeparatedAlgSpace M :=
  keel_mori_separated_of_finite_diagonal 𝒳 hX.toIsAlgebraicStack

/-- Every algebraic stack with finite inertia admits a coarse moduli algebraic space unique up to
unique isomorphism intertwining the presentations. -/
@[megatheorem_corollary]
theorem keel_mori_unique_coarse_moduli_space (𝒳 : SchPseudofunctor.{u})
    (hX : IsAlgebraicStack 𝒳) [HasFiniteInertia 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧
        ∀ (M' : SchemePresheaf.{u})
          (φ' : isoClassPresheaf 𝒳 ⟶ M' ⋙ uliftFunctor.{u + 1, u}),
          IsCoarseModuliAlgSpace 𝒳 φ' →
            ∃! e : M ≅ M', φ ≫ Functor.whiskerRight e.hom uliftFunctor.{u + 1, u} = φ' :=
  let ⟨M, φ, hφ, _⟩ := keel_mori_coarse_moduli_space 𝒳 hX
  ⟨M, φ, hφ, fun _ _ hφ' ↦ ⟨hφ.isoOfIsCoarseModuliAlgSpace hφ',
    hφ.comp_isoOfIsCoarseModuliAlgSpace_hom hφ',
    fun _ he ↦ hφ.isoOfIsCoarseModuliAlgSpace_unique hφ' he⟩⟩

/-- Every algebraic stack with finite inertia admits a coarse moduli algebraic space satisfying the
scheme universal property and geometric-point bijectivity on algebraically closed fields. -/
@[megatheorem_corollary]
theorem keel_mori_scheme_universal_property (𝒳 : SchPseudofunctor.{u})
    (hX : IsAlgebraicStack 𝒳) [HasFiniteInertia 𝒳] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf 𝒳 ⟶ M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace 𝒳 φ ∧
        (∀ (Y : Scheme.{u})
          (ψ : isoClassPresheaf 𝒳 ⟶ yoneda.obj Y ⋙ uliftFunctor.{u + 1, u}),
          ∃! g : M ⟶ yoneda.obj Y,
            φ ≫ Functor.whiskerRight g uliftFunctor.{u + 1, u} = ψ) ∧
        (∀ ⦃Ω : Scheme.{u}⦄, isSpecAlgClosedField Ω → Function.Bijective (φ.app (op Ω))) :=
  let ⟨M, φ, hφ, _⟩ := keel_mori_coarse_moduli_space 𝒳 hX
  ⟨M, φ, hφ, fun _ ψ ↦ hφ.existsUnique_scheme_factor ψ,
    fun _ hΩ ↦ hφ.bijective_isSpecAlgClosedField hΩ⟩

/-! ### 2. Base Cases (under standard Lean axioms): Schemes, Algebraic Spaces, and Finite-Group
Quotients -/

/-- Base case (under standard Lean axioms): every scheme `X` admits a coarse moduli algebraic space
(`yoneda.obj X`). -/
theorem exists_coarseModuliAlgSpace_discrete_yoneda (X : Scheme.{u}) :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf (discreteSchPseudofunctor (yoneda.obj X)) ⟶
        M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace (discreteSchPseudofunctor (yoneda.obj X)) φ :=
  ⟨yoneda.obj X, (isoClassPresheafDiscreteSchIso (yoneda.obj X)).hom,
    isCoarseModuliAlgSpace_discrete_yoneda X⟩

/-- Base case (under standard Lean axioms): every separated scheme admits a separated coarse moduli
algebraic space. -/
theorem exists_separated_coarseModuliAlgSpace_discrete_yoneda (X : Scheme.{u}) [X.IsSeparated] :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf (discreteSchPseudofunctor (yoneda.obj X)) ⟶
        M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace (discreteSchPseudofunctor (yoneda.obj X)) φ ∧
        IsSeparatedAlgSpace M :=
  ⟨yoneda.obj X, (isoClassPresheafDiscreteSchIso (yoneda.obj X)).hom,
    isCoarseModuliAlgSpace_discrete_yoneda X,
    (isSeparatedAlgSpace_yoneda_iff X).mpr inferInstance⟩

/-- Concrete `[Nontrivial]` witness under standard Lean axioms: `𝔸¹_ℚ` admits a separated coarse
moduli space. -/
theorem exists_separated_coarseModuliAlgSpace_affineLine_rat :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf
          (discreteSchPseudofunctor (yoneda.obj (Spec (CommRingCat.of (ULift.{u} ℚ[X]))))) ⟶
        M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace
        (discreteSchPseudofunctor (yoneda.obj (Spec (CommRingCat.of (ULift.{u} ℚ[X]))))) φ ∧
        IsSeparatedAlgSpace M :=
  exists_separated_coarseModuliAlgSpace_discrete_yoneda (Spec (CommRingCat.of (ULift.{u} ℚ[X])))

/-- Base case (under standard Lean axioms): every algebraic space `F` admits a coarse moduli
algebraic space (`F`). -/
theorem exists_coarseModuliAlgSpace_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf (discreteSchPseudofunctor F) ⟶
        M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace (discreteSchPseudofunctor F) φ :=
  ⟨F, (isoClassPresheafDiscreteSchIso F).hom,
    isCoarseModuliAlgSpace_discrete_of_isAlgebraicSpace hF⟩

/-- Objects of the affine action groupoid `[Spec A / G](T)` over `T`, placed in `Type (u + 1)`. -/
@[ext]
structure AffineActionObj (A G : Type u) [CommRing A] [Group G] [MulSemiringAction G A]
    (T : Scheme.{u}) : Type (u + 1) where
  /-- The underlying morphism `T ⟶ Spec A`. -/
  hom : T ⟶ Spec (CommRingCat.of A)

section FiniteGroupAction

open TauCeti.AffineInvariantQuotient PaperLib.AlgebraicGeometry.AffineInvariantQuotient

variable (A G : Type u) [CommRing A] [Group G] [MulSemiringAction G A]

/-- The action groupoid on `AffineActionObj A G T` with arrows `{g : G // x.hom ≫ g = y.hom}`. -/
noncomputable instance instGroupoidAffineActionObj (T : Scheme.{u}) :
    Groupoid.{u} (AffineActionObj A G T) where
  Hom x y := {g : G // x.hom ≫ specComap A G g = y.hom}
  id _ := ⟨1, by rw [specComap_one, Category.comp_id]⟩
  comp f g := ⟨f.1 * g.1, by rw [specComap_mul, ← Category.assoc, f.2, g.2]⟩
  inv := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
    rw [← hg, Category.assoc, ← specComap_mul, mul_inv_cancel, specComap_one, Category.comp_id]⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  inv_comp _ := Subtype.ext (inv_mul_cancel _)
  comp_inv _ := Subtype.ext (mul_inv_cancel _)

/-- Promote a morphism in `AffineActionObj A G T` to a categorical isomorphism. -/
@[expose] noncomputable def AffineActionObj.toIso {T : Scheme.{u}} {x y : AffineActionObj A G T}
    (f : x ⟶ y) : x ≅ y :=
  ⟨f, (instGroupoidAffineActionObj A G T).inv f,
    (instGroupoidAffineActionObj A G T).comp_inv f, (instGroupoidAffineActionObj A G T).inv_comp f⟩

/-- Pullback functor on affine action groupoids along `h : T' ⟶ T` by precomposition. -/
@[expose] noncomputable def affineActionPullback {T' T : Scheme.{u}} (h : T' ⟶ T) :
    AffineActionObj A G T ⥤ AffineActionObj A G T' where
  obj x := ⟨h ≫ x.hom⟩
  map f := ⟨f.1, by rw [Category.assoc, f.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying morphism of an object pulled back along `h` in `affineActionPullback A G h` is
precomposition with `h`. -/
@[simp, grind =]
theorem affineActionPullback_obj_hom {T' T : Scheme.{u}} (h : T' ⟶ T)
    (x : AffineActionObj A G T) : ((affineActionPullback A G h).obj x).hom = h ≫ x.hom := rfl

/-- Pulling back a morphism in `affineActionPullback A G h` preserves the underlying group
element. -/
@[simp, grind =]
theorem affineActionPullback_map_val {T' T : Scheme.{u}} (h : T' ⟶ T)
    {x y : AffineActionObj A G T} (f : x ⟶ y) : ((affineActionPullback A G h).map f).1 = f.1 := rfl

/-- The **affine action prestack** `[Spec A / G] : SchPseudofunctor.{u}` sending `T` to
`AffineActionObj A G T` and pulling back by precomposition. -/
@[expose] noncomputable def affineActionPrestack : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (AffineActionObj A G T.unop))
    (map := fun f ↦ affineActionPullback A G f.unop)
    (mapId := fun T ↦ NatIso.ofComponents
      (fun x ↦ AffineActionObj.toIso A G ⟨1, by
        change (𝟙 T.unop ≫ x.hom) ≫ _ = x.hom
        rw [specComap_one, Category.comp_id, Category.id_comp]⟩)
      (fun f ↦ Subtype.ext ((mul_one f.1).trans (one_mul f.1).symm)))
    (mapComp := fun f g fg hfg ↦ NatIso.ofComponents
      (fun x ↦ AffineActionObj.toIso A G ⟨1, by
        change (fg.unop ≫ x.hom) ≫ _ = g.unop ≫ (f.unop ≫ x.hom)
        rw [specComap_one, Category.comp_id, ← hfg, unop_comp, Category.assoc]⟩)
      (fun k ↦ Subtype.ext ((mul_one k.1).trans (one_mul k.1).symm)))
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ Subtype.ext rfl)
    (fun _ _ _ ↦ Subtype.ext (mul_one (1 : G))) (fun _ _ _ ↦ Subtype.ext (mul_one (1 : G)))

/-- The fiber category of `affineActionPrestack A G` over `T` is `AffineActionObj A G T.as.unop`. -/
@[simp, grind =]
theorem affineActionPrestack_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (affineActionPrestack A G).obj T = Cat.of (AffineActionObj A G T.as.unop) := rfl

/-- The pullback functor of `affineActionPrestack A G` along `f` is
`affineActionPullback A G f.as.unop`. -/
@[simp, grind =]
theorem affineActionPrestack_map_toFunctor {S T : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : S ⟶ T) :
    ((affineActionPrestack A G).map f).toFunctor = affineActionPullback A G f.as.unop := rfl

/-- The affine action prestack `affineActionPrestack A G` is valued in groupoids. -/
instance instIsInGroupoidsAffineActionPrestack :
    IsInGroupoids (affineActionPrestack A G) where
  isGroupoid T := ⟨fun {x y} (f : (x : AffineActionObj A G T.as.unop) ⟶ y) ↦
    ⟨⟨(instGroupoidAffineActionObj A G T.as.unop).inv f,
      (instGroupoidAffineActionObj A G T.as.unop).comp_inv f,
      (instGroupoidAffineActionObj A G T.as.unop).inv_comp f⟩⟩⟩

/-- Natural isomorphism `π₀([Spec A / G]) ≅ orbitModuliFunctor A G ⋙ uliftFunctor`. -/
@[expose] noncomputable def isoClassPresheafAffineActionPrestackIso :
    isoClassPresheaf (affineActionPrestack A G) ≅
      orbitModuliFunctor A G ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      { toFun := _root_.Quotient.lift
          (fun x : AffineActionObj A G T.unop ↦ ULift.up (OrbitHom.mk (G := G) x.hom))
          (fun _ _ ⟨e⟩ ↦ congrArg ULift.up (OrbitHom.mk_eq_mk_iff.mpr ⟨e.hom.1, e.hom.2⟩))
        invFun := fun p ↦ _root_.Quotient.lift (s := orbitHomSetoid A G T.unop)
          (fun f : T.unop ⟶ Spec (CommRingCat.of A) ↦
            IsoClass.mk (ℱ := affineActionPrestack A G) (X := T.unop)
              (⟨f⟩ : AffineActionObj A G T.unop))
          (fun f₁ f₂ ⟨g, hg⟩ ↦ IsoClass.mk_eq_mk_iff.mpr
            ⟨AffineActionObj.toIso A G (⟨g, hg⟩ : (⟨f₁⟩ : AffineActionObj A G T.unop) ⟶ ⟨f₂⟩)⟩)
          p.down
        left_inv := IsoClass.ind fun ⟨_⟩ ↦ rfl
        right_inv := fun ⟨c⟩ ↦ by induction c using OrbitHom.ind with | _ _ => rfl })
    (fun {_ _} _ ↦ by ext c; induction c using IsoClass.ind with | _ _ => rfl)

/-- On an isomorphism class `[x]` over `T`, `isoClassPresheafAffineActionPrestackIso A G` sends
`[x]` to the `G`-orbit of `x.hom`. -/
@[simp, grind =]
theorem isoClassPresheafAffineActionPrestackIso_hom_app_mk_down (T : Scheme.{u})
    (x : AffineActionObj A G T) :
    (dsimp% (isoClassPresheafAffineActionPrestackIso A G).hom.app (op T)
      (IsoClass.mk (ℱ := affineActionPrestack A G) (X := T) x)).down =
      OrbitHom.mk (G := G) x.hom := rfl

/-- When `G` is finite, every object of `affineActionPrestack A G` has finite automorphism group. -/
theorem finite_aut_affineActionPrestack [Finite G] (T : Scheme.{u})
    (x : (affineActionPrestack A G).obj (.mk (op T))) : Finite (Aut x) :=
  Finite.of_injective (fun α : Aut x ↦ α.asIso.hom.1) fun _ _ h ↦ Aut.ext (Iso.ext (Subtype.ext h))

/-- Presentation `π₀([Spec A / G]) ⟶ h_{Spec A^G} ⋙ uliftFunctor` to the invariant quotient. -/
@[expose] noncomputable def affineActionToQuotient :
    isoClassPresheaf (affineActionPrestack A G) ⟶
      yoneda.obj (quotient A G) ⋙ uliftFunctor.{u + 1, u} :=
  (isoClassPresheafAffineActionPrestackIso A G).hom ≫
    Functor.whiskerRight (orbitModuliToQuotient A G) uliftFunctor.{u + 1, u}

/-- Unfolding lemma for `affineActionToQuotient`. -/
theorem affineActionToQuotient_def :
    affineActionToQuotient A G = (isoClassPresheafAffineActionPrestackIso A G).hom ≫
      Functor.whiskerRight (orbitModuliToQuotient A G) uliftFunctor.{u + 1, u} := rfl

/-- Evaluating `affineActionToQuotient A G` on `[x]` over `T` composes `x.hom` with the invariant
quotient projection `projection A G`. -/
@[simp, grind =]
theorem affineActionToQuotient_app_mk_down (T : Scheme.{u}) (x : AffineActionObj A G T) :
    (dsimp% (affineActionToQuotient A G).app (op T)
      (IsoClass.mk (ℱ := affineActionPrestack A G) (X := T) x)).down =
      x.hom ≫ projection A G := rfl

/-- **Finite-group coarse moduli theorem** (under standard Lean axioms): for a finite group `G`
acting on `A`, `affineActionToQuotient A G` gives a coarse moduli scheme presentation of
`[Spec A / G]`. -/
theorem isCoarseModuli_affineActionPrestack_of_finite [Finite G] :
    (∀ (Y : Scheme.{u})
      (ψ : isoClassPresheaf (affineActionPrestack A G) ⟶
        yoneda.obj Y ⋙ uliftFunctor.{u + 1, u}),
      ∃! g : quotient A G ⟶ Y,
        affineActionToQuotient A G ≫
          Functor.whiskerRight (yoneda.map g) uliftFunctor.{u + 1, u} = ψ) ∧
    (∀ ⦃Ω : Scheme.{u}⦄, isSpecAlgClosedField Ω →
      Function.Bijective ((affineActionToQuotient A G).app (op Ω))) := by
  have hcm := isCoarseModuli_orbitModuliToQuotient A G
  refine ⟨fun Y ψ ↦ ?_, fun Ω hΩ ↦ ?_⟩
  · let α := (isoClassPresheafAffineActionPrestackIso A G).inv ≫ ψ
    let ψ₀ : orbitModuliFunctor A G ⟶ yoneda.obj Y :=
      { app := fun T ↦ ↾fun c ↦ (α.app T (ULift.up c)).down
        naturality := fun {_ _} f ↦ by
          ext c; exact congrArg ULift.down (NatTrans.naturality_apply α f (ULift.up c :
            (orbitModuliFunctor A G ⋙ uliftFunctor.{u + 1, u}).obj _)) }
    obtain ⟨g, hg, huniq⟩ := hcm.isCategoricalModuli ψ₀
    refine ⟨g, ?_, fun g' hg' ↦ huniq g' ?_⟩
    · dsimp only; rw [affineActionToQuotient_def, Category.assoc, ← Functor.whiskerRight_comp, hg]
      have hψ₀ : Functor.whiskerRight ψ₀ uliftFunctor.{u + 1, u} = α := by ext _ ⟨_⟩; rfl
      rw [hψ₀]; dsimp only [α]; rw [Iso.hom_inv_id_assoc]
    · have hα : Functor.whiskerRight (orbitModuliToQuotient A G ≫ yoneda.map g')
          uliftFunctor.{u + 1, u} = α := by
        dsimp only [α]
        rw [Functor.whiskerRight_comp, ← hg', affineActionToQuotient_def, Category.assoc,
          Iso.inv_hom_id_assoc]
      ext T c; exact congrArg (fun η ↦ (η.app T (ULift.up c)).down) hα
  · have hbij : Function.Bijective
        ((Functor.whiskerRight (orbitModuliToQuotient A G) uliftFunctor.{u + 1, u}).app (op Ω)) :=
      ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ULift.up ((hcm.bijective_app hΩ).1 (congrArg ULift.down h)),
       fun ⟨y⟩ ↦ let ⟨x, hx⟩ := (hcm.bijective_app hΩ).2 y; ⟨ULift.up x, congrArg ULift.up hx⟩⟩
    exact hbij.comp ((isIso_iff_bijective
      ((isoClassPresheafAffineActionPrestackIso A G).hom.app (op Ω))).mp inferInstance)

/-- Concrete `[Nontrivial]` witness under standard Lean axioms on `ℚ[X]` under `Multiplicative
(ZMod 2)` (`X ↦ -X`):
finite stabilizers everywhere, coarse moduli scheme exists, and not fine moduli. -/
theorem coarseModuli_not_fine_affineActionPrestack_ratPoly_zmod2 :
    IsCoarseModuli isSpecAlgClosedField
      (orbitModuliFunctor ℚ[X] (Multiplicative (ZMod 2)))
      (orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))) ∧
    (∀ (T : Scheme.{0})
      (x : (affineActionPrestack ℚ[X] (Multiplicative (ZMod 2))).obj (.mk (op T))),
      Finite (Aut x)) ∧
    ¬ IsFineModuli (orbitModuliFunctor ℚ[X] (Multiplicative (ZMod 2)))
      (orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))) :=
  ⟨isCoarseModuli_orbitModuliToQuotient_ratPoly_zmod2,
   finite_aut_affineActionPrestack ℚ[X] (Multiplicative (ZMod 2)),
   not_isFineModuli_orbitModuliToQuotient_ratPoly_zmod2⟩

end FiniteGroupAction

/-! ### 3. Unconditional Infinite-Stabilizer Obstructions: `B𝔾_m` and `[𝔸¹/𝔾_m]` -/

/-- The structure sheaf `𝒪_T = 𝟙_ T.Modules` packaged as an object of `InvertibleSheaf T`. -/
@[expose] noncomputable def unitInvertibleSheaf (T : Scheme.{u}) : InvertibleSheaf T :=
  ⟨𝟙_ T.Modules, inferInstance⟩

/-- The underlying `𝒪_T`-module of `unitInvertibleSheaf T` is the monoidal unit `𝟙_ T.Modules`. -/
@[simp, grind =]
theorem unitInvertibleSheaf_obj (T : Scheme.{u}) : (unitInvertibleSheaf T).obj = 𝟙_ T.Modules := rfl

private lemma infinite_of_mulEquiv_globalSections_rat {α : Type u} [Monoid α]
    (e : α ≃* Γ(Spec (CommRingCat.of (ULift.{u} ℚ)), ⊤)ˣ) : Infinite α := by
  have : Infinite (ULift.{u} ℚ)ˣ := Infinite.of_injective
    (fun n : ℕ ↦ Units.mk0 (ULift.up ((n : ℚ) + 1)) fun h ↦ by
      have : (n : ℚ) + 1 = 0 := congrArg ULift.down h
      have : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      linarith)
    fun m n h ↦ Nat.cast_injective (add_right_cancel
      (congrArg (fun v : (ULift.{u} ℚ)ˣ ↦ v.val.down) h : (m : ℚ) + 1 = (n : ℚ) + 1))
  exact (Equiv.infinite_iff ((Units.mapEquiv
    (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).symm.commRingCatIsoToRingEquiv.toMulEquiv).trans
      e.symm).toEquiv).mp inferInstance

private lemma not_hasFiniteInertia_of_infinite_aut {𝒳 : SchPseudofunctor.{u}}
    {x : 𝒳.obj (.mk (op (Spec (CommRingCat.of (ULift.{u} ℚ)))))} (hinf : Infinite (Aut x)) :
    ¬ HasFiniteInertia 𝒳 := fun h ↦
  have : Finite (Aut x) := h.finite_aut_spec_field (ULift.{u} ℚ) x
  @not_finite (Aut x) hinf this

section PullbackCoherence

open Scheme.Modules hiding pullback

/-- Associativity coherence for `pullbackCongr ≪≫ pullbackComp.symm`. -/
theorem pullbackCongr_comp_assoc {S T U V : Scheme.{u}}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (h : op U ⟶ op V)
    (fg : op S ⟶ op U) (gh : op T ⟶ op V) (fgh : op S ⟶ op V)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (M : S.Modules) :
    ((pullbackCongr (f := fgh.unop) (g := h.unop ≫ fg.unop) (by rw [← hfgh]; rfl)).hom.app M ≫
        (pullbackComp h.unop fg.unop).inv.app M) ≫
      (Scheme.Modules.pullback h.unop).map
        ((pullbackCongr (f := fg.unop) (g := g.unop ≫ f.unop) (by rw [← hfg]; rfl)).hom.app M ≫
          (pullbackComp g.unop f.unop).inv.app M) =
      ((pullbackCongr (f := fgh.unop) (g := gh.unop ≫ f.unop) (by rw [← hfgh']; rfl)).hom.app M ≫
        (pullbackComp gh.unop f.unop).inv.app M) ≫
      ((pullbackCongr (f := gh.unop) (g := h.unop ≫ g.unop)
            (by rw [← hgh]; rfl)).hom.app ((Scheme.Modules.pullback f.unop).obj M) ≫
        (pullbackComp h.unop g.unop).inv.app ((Scheme.Modules.pullback f.unop).obj M)) := by
  obtain rfl : fg = f ≫ g := hfg.symm; obtain rfl : gh = g ≫ h := hgh.symm
  obtain rfl : fgh = (f ≫ g) ≫ h := hfgh.symm
  have h1 := pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app h.unop g.unop f.unop M
  rw [← Category.id_comp ((pullbackComp h.unop g.unop).inv.app _)] at h1
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    unop_comp, Category.assoc]
  simpa only [pullbackCongr, eqToIso.hom, eqToHom_app, Category.assoc] using h1

/-- Left unitality coherence for `pullbackCongr ≪≫ pullbackComp.symm`. -/
theorem pullbackCongr_left_unitality {S T : Scheme.{u}} (f : op S ⟶ op T) (hf : 𝟙 (op S) ≫ f = f)
    (M : S.Modules) :
    ((pullbackCongr (f := f.unop) (g := f.unop ≫ (𝟙 (op S)).unop) (by rw [← hf]; rfl)).hom.app M ≫
        (pullbackComp f.unop (𝟙 (op S)).unop).inv.app M) ≫
      (Scheme.Modules.pullback f.unop).map ((pullbackId S).hom.app M) = 𝟙 _ := by
  rw [Category.assoc]
  change (pullbackCongr (f := f.unop) (g := f.unop ≫ 𝟙 S) _).hom.app M ≫
      (pullbackComp f.unop (𝟙 S)).inv.app M ≫
      (Scheme.Modules.pullback f.unop).map ((pullbackId S).hom.app M) = 𝟙 _
  rw [pseudofunctor_left_unitality_app]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl]

/-- Right unitality coherence for `pullbackCongr ≪≫ pullbackComp.symm`. -/
theorem pullbackCongr_right_unitality {S T : Scheme.{u}} (f : op S ⟶ op T) (hf : f ≫ 𝟙 (op T) = f)
    (M : S.Modules) :
    ((pullbackCongr (f := f.unop) (g := (𝟙 (op T)).unop ≫ f.unop) (by rw [← hf]; rfl)).hom.app M ≫
        (pullbackComp (𝟙 (op T)).unop f.unop).inv.app M) ≫
      (pullbackId T).hom.app ((Scheme.Modules.pullback f.unop).obj M) = 𝟙 _ := by
  rw [Category.assoc]
  change (pullbackCongr (f := f.unop) (g := 𝟙 T ≫ f.unop) _).hom.app M ≫
      (pullbackComp (𝟙 T) f.unop).inv.app M ≫
      (pullbackId T).hom.app ((Scheme.Modules.pullback f.unop).obj M) = 𝟙 _
  rw [pseudofunctor_right_unitality_app]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl]

/-- Unit coherence natural isomorphism `InvertibleSheaf.pullback (𝟙 T) ≅ 𝟭 (InvertibleSheaf T)`. -/
@[expose] noncomputable def invertiblePullbackId (T : Scheme.{u}) :
    InvertibleSheaf.pullback (𝟙 T) ≅ 𝟭 (InvertibleSheaf T) :=
  NatIso.ofComponents (fun L ↦ ObjectProperty.isoMk _ ((pullbackId T).app L.obj))
    (fun {_ _} φ ↦ InducedCategory.hom_ext ((pullbackId T).hom.naturality φ.hom))

/-- The underlying module morphism of `(invertiblePullbackId T).hom.app L` is
`(pullbackId T).hom.app L.obj`. -/
@[simp]
theorem invertiblePullbackId_hom_app_hom (T : Scheme.{u}) (L : InvertibleSheaf T) :
    ((invertiblePullbackId T).hom.app L).hom = (pullbackId T).hom.app L.obj := rfl

/-- Composition coherence natural isomorphism for `InvertibleSheaf.pullback`. -/
@[expose] noncomputable def invertiblePullbackComp {S T U : Scheme.{u}}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (fg : op S ⟶ op U) (hfg : f ≫ g = fg) :
    InvertibleSheaf.pullback fg.unop ≅
      InvertibleSheaf.pullback f.unop ⋙ InvertibleSheaf.pullback g.unop :=
  NatIso.ofComponents
    (fun L ↦ ObjectProperty.isoMk _
      ((pullbackCongr (f := fg.unop) (g := g.unop ≫ f.unop) (by rw [← hfg]; rfl)).app L.obj ≪≫
        (pullbackComp g.unop f.unop).symm.app L.obj))
    (fun {_ _} φ ↦ InducedCategory.hom_ext <| by
      obtain rfl : fg = f ≫ g := hfg.symm
      change (Scheme.Modules.pullback (g.unop ≫ f.unop)).map φ.hom ≫
          (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) =
        (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) ≫
          (Scheme.Modules.pullback g.unop).map ((Scheme.Modules.pullback f.unop).map φ.hom)
      rw [Category.id_comp, Category.id_comp]
      exact (pullbackComp g.unop f.unop).inv.naturality φ.hom)

/-- The underlying module morphism of `(invertiblePullbackComp f g fg hfg).hom.app L` factors as
`pullbackCongr` followed by `(pullbackComp g.unop f.unop).inv`. -/
@[simp]
theorem invertiblePullbackComp_hom_app_hom {S T U : Scheme.{u}}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (fg : op S ⟶ op U) (hfg : f ≫ g = fg)
    (L : InvertibleSheaf S) :
    ((invertiblePullbackComp f g fg hfg).hom.app L).hom =
      (pullbackCongr (f := fg.unop) (g := g.unop ≫ f.unop) (by rw [← hfg]; rfl)).hom.app L.obj ≫
        (pullbackComp g.unop f.unop).inv.app L.obj := rfl

/-- The **classifying stack of invertible sheaves** `B𝔾_m : SchPseudofunctor.{u}`, sending `T` to
`Core (InvertibleSheaf T)` and pulling back via `InvertibleSheaf.pullback`. -/
@[expose] noncomputable def invertibleSheafStack : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (Core (InvertibleSheaf T.unop)))
    (map := fun f ↦ (InvertibleSheaf.pullback f.unop).core)
    (mapId := fun T ↦ (invertiblePullbackId T.unop).core ≪≫ Functor.coreId _)
    (mapComp := fun f g fg hfg ↦ (invertiblePullbackComp f g fg hfg).core ≪≫ Functor.coreComp _ _)
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' L ↦ Core.hom_ext <| InducedCategory.hom_ext <| by
      change (((invertiblePullbackComp fg h fgh hfgh).hom.app L.of).hom ≫ 𝟙 _) ≫
          (Scheme.Modules.pullback h.unop).map
            (((invertiblePullbackComp f g fg hfg).hom.app L.of).hom ≫ 𝟙 _) =
        (((invertiblePullbackComp f gh fgh hfgh').hom.app L.of).hom ≫ 𝟙 _) ≫
          (((invertiblePullbackComp g h gh hgh).hom.app _).hom ≫ 𝟙 _)
      simp only [invertiblePullbackComp_hom_app_hom]
      exact pullbackCongr_comp_assoc f g h fg gh fgh hfg hgh hfgh hfgh' L.of.obj)
    (fun f hf L ↦ Core.hom_ext <| InducedCategory.hom_ext <| by
      change (((invertiblePullbackComp (𝟙 _) f f hf).hom.app L.of).hom ≫ 𝟙 _) ≫
          (Scheme.Modules.pullback f.unop).map (((invertiblePullbackId _).hom.app L.of).hom ≫ 𝟙 _)
        = 𝟙 _
      simp only [invertiblePullbackComp_hom_app_hom, invertiblePullbackId_hom_app_hom]
      exact pullbackCongr_left_unitality f hf L.of.obj)
    (fun f hf L ↦ Core.hom_ext <| InducedCategory.hom_ext <| by
      change (((invertiblePullbackComp f (𝟙 _) f hf).hom.app L.of).hom ≫ 𝟙 _) ≫
          (((invertiblePullbackId _).hom.app _).hom ≫ 𝟙 _) = 𝟙 _
      simp only [invertiblePullbackComp_hom_app_hom, invertiblePullbackId_hom_app_hom]
      exact pullbackCongr_right_unitality f hf L.of.obj)

end PullbackCoherence

/-- The fiber category of `invertibleSheafStack` over `T` is `Core (InvertibleSheaf T.as.unop)`. -/
@[simp, grind =]
theorem invertibleSheafStack_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    invertibleSheafStack.obj T = Cat.of (Core (InvertibleSheaf T.as.unop)) := rfl

/-- The pullback functor of `invertibleSheafStack` along `f` is
`(InvertibleSheaf.pullback f.as.unop).core`. -/
@[simp, grind =]
theorem invertibleSheafStack_map_toFunctor {S T : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : S ⟶ T) :
    (invertibleSheafStack.map f).toFunctor = (InvertibleSheaf.pullback f.as.unop).core := rfl

/-- The classifying stack `B𝔾_m = invertibleSheafStack` is valued in groupoids. -/
instance instIsInGroupoidsInvertibleSheafStack :
    IsInGroupoids invertibleSheafStack.{u} where
  isGroupoid T := inferInstanceAs (IsGroupoid (Core (InvertibleSheaf T.as.unop)))

/-- The trivial invertible sheaf `𝒪_T` as a `T`-object of `B𝔾_m = invertibleSheafStack`. -/
@[expose] noncomputable def invertibleSheafStack.trivialObj (T : Scheme.{u}) :
    invertibleSheafStack.obj (.mk (op T)) := Core.mk (unitInvertibleSheaf T)

/-- The underlying invertible sheaf of `invertibleSheafStack.trivialObj T` is
`unitInvertibleSheaf T`. -/
@[simp, grind =]
theorem invertibleSheafStack_trivialObj_of (T : Scheme.{u}) :
    (invertibleSheafStack.trivialObj T).of = unitInvertibleSheaf T := rfl

/-- Over any scheme `T`, `Aut(𝒪_T)` in `B𝔾_m(T)` is canonically isomorphic to `Γ(T, ⊤)ˣ`. -/
@[expose] noncomputable def autInvertibleSheafStackTrivialMulEquiv (T : Scheme.{u}) :
    Aut (invertibleSheafStack.trivialObj T) ≃* Γ(T, ⊤)ˣ :=
  (coreAutMulEquiv (unitInvertibleSheaf T)).trans
    ((fullyFaithfulAutMulEquiv (SheafOfModules.isInvertible T).fullyFaithfulι
      (unitInvertibleSheaf T)).trans
      (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm)

/-- Unfolding lemma for `autInvertibleSheafStackTrivialMulEquiv`. -/
theorem autInvertibleSheafStackTrivialMulEquiv_def (T : Scheme.{u}) :
    autInvertibleSheafStackTrivialMulEquiv T = (coreAutMulEquiv (unitInvertibleSheaf T)).trans
      ((fullyFaithfulAutMulEquiv (SheafOfModules.isInvertible T).fullyFaithfulι
        (unitInvertibleSheaf T)).trans
        (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm) := rfl

/-- Over `Spec (ULift ℚ)`, the automorphism group of the trivial bundle in `B𝔾_m` is infinite. -/
theorem infinite_aut_invertibleSheafStack_rat :
    Infinite (Aut (invertibleSheafStack.trivialObj (Spec (CommRingCat.of (ULift.{u} ℚ))))) :=
  infinite_of_mulEquiv_globalSections_rat (autInvertibleSheafStackTrivialMulEquiv _)

/-- **Sharpness counterexample (`B𝔾_m`)**: `invertibleSheafStack` does NOT have finite inertia. -/
theorem not_hasFiniteInertia_invertibleSheafStack :
    ¬ HasFiniteInertia invertibleSheafStack.{u} :=
  not_hasFiniteInertia_of_infinite_aut infinite_aut_invertibleSheafStack_rat.{u}

/-- **Sharpness counterexample (`B𝔾_m`)**: `invertibleSheafStack` does NOT have finite diagonal. -/
theorem not_hasFiniteDiagonal_invertibleSheafStack :
    ¬ HasFiniteDiagonal invertibleSheafStack.{u} := fun h ↦
  not_hasFiniteInertia_invertibleSheafStack h.toHasFiniteInertia

/-! #### 3B. The Quotient Stack `[𝔸¹/𝔾_m]` (`lineBundleSectionStack`) -/

/-- A `T`-point of `[𝔸¹/𝔾_m]`: an invertible sheaf `ℒ` on `T` with a global section `𝒪_T ⟶ ℒ`. -/
structure LineBundleSection (T : Scheme.{u}) : Type (u + 1) where
  /-- The underlying invertible sheaf on `T`. -/
  bundle : InvertibleSheaf T
  /-- Global section `𝒪_T ⟶ bundle.obj`. -/
  section_ : 𝟙_ T.Modules ⟶ bundle.obj

/-- An isomorphism in `[𝔸¹/𝔾_m](T)` between `(ℒ₁, s₁)` and `(ℒ₂, s₂)`. -/
structure LineBundleSectionIso {T : Scheme.{u}} (x y : LineBundleSection T) : Type u where
  /-- Underlying isomorphism of invertible sheaves `x.bundle ≅ y.bundle`. -/
  iso : x.bundle ≅ y.bundle
  /-- Section compatibility `x.section_ ≫ iso.hom.hom = y.section_`. -/
  comm : x.section_ ≫ iso.hom.hom = y.section_

/-- Extensionality for `LineBundleSectionIso`. -/
@[ext]
theorem LineBundleSectionIso.ext {T : Scheme.{u}} {x y : LineBundleSection T}
    {α β : LineBundleSectionIso x y} (h : α.iso.hom.hom = β.iso.hom.hom) : α = β := by
  rcases α with ⟨i₁, _⟩; rcases β with ⟨i₂, _⟩
  have hi : i₁ = i₂ := Iso.ext (InducedCategory.hom_ext h); subst hi; rfl

/-- The groupoid structure on `LineBundleSection T`. -/
instance instGroupoidLineBundleSection (T : Scheme.{u}) :
    Groupoid.{u} (LineBundleSection T) where
  Hom := LineBundleSectionIso
  id x := ⟨Iso.refl x.bundle, Category.comp_id _⟩
  comp α β := ⟨α.iso ≪≫ β.iso, by
    change _ ≫ (α.iso.hom.hom ≫ β.iso.hom.hom) = _; rw [← Category.assoc, α.comm, β.comm]⟩
  inv α := ⟨α.iso.symm, by
    have h := congrArg (· ≫ α.iso.inv.hom) α.comm
    have hid : α.iso.hom.hom ≫ α.iso.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom α.iso.hom_inv_id
    rw [Category.assoc, hid, Category.comp_id] at h; exact h.symm⟩
  id_comp _ := LineBundleSectionIso.ext (Category.id_comp _)
  comp_id _ := LineBundleSectionIso.ext (Category.comp_id _)
  assoc _ _ _ := LineBundleSectionIso.ext (Category.assoc _ _ _)
  inv_comp α := LineBundleSectionIso.ext (congrArg InducedCategory.Hom.hom α.iso.inv_hom_id)
  comp_inv α := LineBundleSectionIso.ext (congrArg InducedCategory.Hom.hom α.iso.hom_inv_id)

/-- Promote a `LineBundleSectionIso` to a categorical isomorphism in `LineBundleSection T`. -/
@[expose] def LineBundleSectionIso.toIso {T : Scheme.{u}} {x y : LineBundleSection T}
    (e : LineBundleSectionIso x y) : x ≅ y :=
  ⟨e, (instGroupoidLineBundleSection T).inv e, (instGroupoidLineBundleSection T).comp_inv e,
    (instGroupoidLineBundleSection T).inv_comp e⟩

section LineBundleSectionStackDef

open Scheme.Modules hiding pullback

/-- Pullback functor on `LineBundleSection` along `f : T' ⟶ T`. -/
@[expose] noncomputable def lineBundleSectionPullback {T' T : Scheme.{u}} (f : T' ⟶ T) :
    LineBundleSection T ⥤ LineBundleSection T' where
  obj x := ⟨(InvertibleSheaf.pullback f).obj x.bundle,
    (pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map x.section_⟩
  map α :=
    ({ iso := (InvertibleSheaf.pullback f).mapIso α.iso
       comm := by
         change ((pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map _) ≫
             (Scheme.Modules.pullback f).map α.iso.hom.hom =
           (pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map _
         rw [Category.assoc, ← Functor.map_comp, α.comm] } : LineBundleSectionIso _ _)
  map_id _ := LineBundleSectionIso.ext ((Scheme.Modules.pullback f).map_id _)
  map_comp _ _ := LineBundleSectionIso.ext ((Scheme.Modules.pullback f).map_comp _ _)

/-- The underlying invertible sheaf of `(lineBundleSectionPullback f).obj x` is
`(InvertibleSheaf.pullback f).obj x.bundle`. -/
@[simp, grind =]
theorem lineBundleSectionPullback_obj_bundle {T' T : Scheme.{u}} (f : T' ⟶ T)
    (x : LineBundleSection T) :
    ((lineBundleSectionPullback f).obj x).bundle = (InvertibleSheaf.pullback f).obj x.bundle := rfl

/-- The section of `(lineBundleSectionPullback f).obj x` is the pullback of `x.section_`
precomposed with `(pullbackObjUnitIso f).inv`. -/
@[simp, grind =]
theorem lineBundleSectionPullback_obj_section {T' T : Scheme.{u}} (f : T' ⟶ T)
    (x : LineBundleSection T) :
    ((lineBundleSectionPullback f).obj x).section_ =
      (pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map x.section_ := rfl

/-- Unit coherence natural isomorphism for `lineBundleSectionPullback`. -/
@[expose] noncomputable def lineBundleSectionPullbackId (T : Scheme.{u}) :
    lineBundleSectionPullback (𝟙 T) ≅ 𝟭 (LineBundleSection T) :=
  NatIso.ofComponents
    (fun x ↦
      ({ iso := ObjectProperty.isoMk _ ((pullbackId T).app x.bundle.obj)
         comm := by
           change ((pullbackObjUnitIso (𝟙 T)).inv ≫ (Scheme.Modules.pullback (𝟙 T)).map x.section_)
               ≫ (pullbackId T).hom.app x.bundle.obj = x.section_
           rw [Category.assoc, (pullbackId T).hom.naturality x.section_,
             ← pullbackObjUnitIso_id T, Iso.inv_hom_id_assoc]; rfl } :
        LineBundleSectionIso _ _).toIso)
    (fun {_ _} α ↦ LineBundleSectionIso.ext <| by
      change (Scheme.Modules.pullback (𝟙 T)).map α.iso.hom.hom ≫ (pullbackId T).hom.app _ =
        (pullbackId T).hom.app _ ≫ α.iso.hom.hom
      exact (pullbackId T).hom.naturality α.iso.hom.hom)

/-- Composition coherence natural isomorphism for `lineBundleSectionPullback`. -/
@[expose] noncomputable def lineBundleSectionPullbackComp {S T U : Scheme.{u}}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (fg : op S ⟶ op U) (hfg : f ≫ g = fg) :
    lineBundleSectionPullback fg.unop ≅
      lineBundleSectionPullback f.unop ⋙ lineBundleSectionPullback g.unop :=
  NatIso.ofComponents
    (fun x ↦
      ({ iso := ObjectProperty.isoMk _
           ((pullbackCongr (f := fg.unop) (g := g.unop ≫ f.unop) (by rw [← hfg]; rfl)).app
               x.bundle.obj ≪≫ (pullbackComp g.unop f.unop).symm.app x.bundle.obj)
         comm := by
           obtain rfl : fg = f ≫ g := hfg.symm
           change ((pullbackObjUnitIso (g.unop ≫ f.unop)).inv ≫
               (Scheme.Modules.pullback (g.unop ≫ f.unop)).map x.section_) ≫
               (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app x.bundle.obj) =
             (pullbackObjUnitIso g.unop).inv ≫ (Scheme.Modules.pullback g.unop).map
               ((pullbackObjUnitIso f.unop).inv ≫ (Scheme.Modules.pullback f.unop).map x.section_)
           rw [Category.id_comp, Category.assoc,
             (pullbackComp g.unop f.unop).inv.naturality x.section_, Functor.map_comp,
             ← Category.assoc, ← Category.assoc, ← pullbackObjUnitIso_inv_comp g.unop f.unop]
           simp only [Category.assoc, Iso.hom_inv_id_app_assoc]; rfl } :
        LineBundleSectionIso _ _).toIso)
    (fun {_ _} α ↦ LineBundleSectionIso.ext <| by
      obtain rfl : fg = f ≫ g := hfg.symm
      change (Scheme.Modules.pullback (g.unop ≫ f.unop)).map α.iso.hom.hom ≫
          (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) =
        (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) ≫
          (Scheme.Modules.pullback g.unop).map ((Scheme.Modules.pullback f.unop).map α.iso.hom.hom)
      rw [Category.id_comp, Category.id_comp]
      exact (pullbackComp g.unop f.unop).inv.naturality α.iso.hom.hom)

/-- The **quotient stack** `[𝔸¹/𝔾_m] : SchPseudofunctor.{u}` of invertible sheaves with a global
section. -/
@[expose] noncomputable def lineBundleSectionStack : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (LineBundleSection T.unop))
    (map := fun f ↦ lineBundleSectionPullback f.unop)
    (mapId := fun T ↦ lineBundleSectionPullbackId T.unop)
    (mapComp := fun f g fg hfg ↦ lineBundleSectionPullbackComp f g fg hfg)
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' x ↦ LineBundleSectionIso.ext <|
      pullbackCongr_comp_assoc f g h fg gh fgh hfg hgh hfgh hfgh' x.bundle.obj)
    (fun f hf x ↦ LineBundleSectionIso.ext <| pullbackCongr_left_unitality f hf x.bundle.obj)
    (fun f hf x ↦ LineBundleSectionIso.ext <| pullbackCongr_right_unitality f hf x.bundle.obj)

/-- The fiber category of `lineBundleSectionStack` over `T` is `LineBundleSection T.as.unop`. -/
@[simp, grind =]
theorem lineBundleSectionStack_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    lineBundleSectionStack.obj T = Cat.of (LineBundleSection T.as.unop) := rfl

/-- The pullback functor of `lineBundleSectionStack` along `f` is
`lineBundleSectionPullback f.as.unop`. -/
@[simp, grind =]
theorem lineBundleSectionStack_map_toFunctor {S T : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : S ⟶ T) :
    (lineBundleSectionStack.map f).toFunctor = lineBundleSectionPullback f.as.unop := rfl

/-- The quotient stack `[𝔸¹/𝔾_m] = lineBundleSectionStack` is valued in groupoids. -/
instance instIsInGroupoidsLineBundleSectionStack :
    IsInGroupoids lineBundleSectionStack.{u} where
  isGroupoid T := ⟨fun {x y} (f : (x : LineBundleSection T.as.unop) ⟶ y) ↦
    ⟨⟨(instGroupoidLineBundleSection T.as.unop).inv f,
      (instGroupoidLineBundleSection T.as.unop).comp_inv f,
      (instGroupoidLineBundleSection T.as.unop).inv_comp f⟩⟩⟩

/-- The `T`-point `(𝒪_T, a · 1)` of `[𝔸¹/𝔾_m]` determined by a global function `a : Γ(T, ⊤)`. -/
@[expose] noncomputable def lineBundleSectionStack.ofGlobalSection (T : Scheme.{u}) (a : Γ(T, ⊤)) :
    lineBundleSectionStack.obj (.mk (op T)) :=
  ({ bundle := unitInvertibleSheaf T, section_ := globalSectionsSmul (𝟙_ T.Modules) a } :
    LineBundleSection T)

/-- The underlying invertible sheaf of `lineBundleSectionStack.ofGlobalSection T a` is
`unitInvertibleSheaf T`. -/
@[simp, grind =]
theorem lineBundleSectionStack_ofGlobalSection_bundle (T : Scheme.{u}) (a : Γ(T, ⊤)) :
    (lineBundleSectionStack.ofGlobalSection T a : LineBundleSection T).bundle =
      unitInvertibleSheaf T := rfl

/-- The global section of `lineBundleSectionStack.ofGlobalSection T a` is scalar multiplication by
`a` on `𝟙_ T.Modules`. -/
@[simp, grind =]
theorem lineBundleSectionStack_ofGlobalSection_section (T : Scheme.{u}) (a : Γ(T, ⊤)) :
    (lineBundleSectionStack.ofGlobalSection T a : LineBundleSection T).section_ =
      globalSectionsSmul (𝟙_ T.Modules) a := rfl

/-- Pulling back `(𝒪_T, a)` along `f : T' ⟶ T` yields `(𝒪_{T'}, f^♯(a))` up to isomorphism. -/
@[expose] noncomputable def pullbackOfGlobalSectionIso {T' T : Scheme.{u}} (f : T' ⟶ T)
    (a : Γ(T, ⊤)) :
    (lineBundleSectionStack.map f.op.toLoc).toFunctor.obj
        (lineBundleSectionStack.ofGlobalSection T a) ≅
      lineBundleSectionStack.ofGlobalSection T' (f.appTop a) :=
  ({ iso := ObjectProperty.isoMk _ (pullbackObjUnitIso f)
     comm := by
       change ((pullbackObjUnitIso f).inv ≫
           (Scheme.Modules.pullback f).map (globalSectionsSmul (𝟙_ T.Modules) a)) ≫
           (pullbackObjUnitIso f).hom = globalSectionsSmul (𝟙_ T'.Modules) (f.appTop a)
       rw [pullback_map_globalSectionsSmul, Category.assoc, globalSectionsSmul_naturality,
         Iso.inv_hom_id_assoc] } : LineBundleSectionIso _ _).toIso

/-- Scaling a global section `a` by a unit `u : Γ(T, ⊤)ˣ` gives `(𝒪_T, a) ≅ (𝒪_T, u * a)`. -/
@[expose] noncomputable def ofGlobalSectionMulUnitIso (T : Scheme.{u}) (a : Γ(T, ⊤))
    (u : Γ(T, ⊤)ˣ) :
    lineBundleSectionStack.ofGlobalSection T a ≅
      lineBundleSectionStack.ofGlobalSection T ((u : Γ(T, ⊤)) * a) :=
  ({ iso := ObjectProperty.isoMk _ (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) u).asIso
     comm := by
       change globalSectionsSmul (𝟙_ T.Modules) a ≫
           (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) u).asIso.hom =
         globalSectionsSmul (𝟙_ T.Modules) ((u : Γ(T, ⊤)) * a)
       rw [unitsGlobalSectionsMulEquivAut_apply_hom, globalSectionsSmul_mul] } :
    LineBundleSectionIso _ _).toIso

/-- Over any scheme `T`, `Aut(𝒪_T, 0)` in `[𝔸¹/𝔾_m](T)` is canonically isomorphic to `Γ(T, ⊤)ˣ`. -/
@[expose] noncomputable def autLineBundleSectionZeroMulEquiv (T : Scheme.{u}) :
    Aut (lineBundleSectionStack.ofGlobalSection T 0) ≃* Γ(T, ⊤)ˣ :=
  let eBundle : Aut (lineBundleSectionStack.ofGlobalSection T 0) ≃* Aut (unitInvertibleSheaf T) :=
    { toFun := fun α ↦ Aut.of (α.asIso.hom : LineBundleSectionIso _ _).iso
      invFun := fun β ↦
        Aut.of (⟨β.asIso, by
          let g : 𝟙_ T.Modules ⟶ 𝟙_ T.Modules := β.asIso.hom.hom
          change globalSectionsSmul (𝟙_ T.Modules) 0 ≫ g = globalSectionsSmul (𝟙_ T.Modules) 0
          rw [globalSectionsSmul_zero, Limits.zero_comp]⟩ :
            LineBundleSectionIso (lineBundleSectionStack.ofGlobalSection T 0)
              (lineBundleSectionStack.ofGlobalSection T 0)).toIso
      left_inv := fun _ ↦ Aut.ext (Iso.ext (LineBundleSectionIso.ext rfl))
      right_inv := fun _ ↦ Aut.ext (Iso.ext rfl)
      map_mul' := fun _ _ ↦ Aut.ext (Iso.ext rfl) }
  eBundle.trans ((fullyFaithfulAutMulEquiv (SheafOfModules.isInvertible T).fullyFaithfulι
    (unitInvertibleSheaf T)).trans (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm)

/-- Over `Spec (ULift ℚ)`, the stabilizer of the origin `(𝒪, 0)` in `[𝔸¹/𝔾_m]` is infinite. -/
theorem infinite_aut_lineBundleSectionStack_zero_rat :
    Infinite (Aut (lineBundleSectionStack.ofGlobalSection
      (Spec (CommRingCat.of (ULift.{u} ℚ))) 0)) :=
  infinite_of_mulEquiv_globalSections_rat (autLineBundleSectionZeroMulEquiv _)

/-- **Sharpness counterexample (`[𝔸¹/𝔾_m]`)**: `lineBundleSectionStack` does NOT have finite
inertia, because the stabilizer at the origin is `𝔾_m`. -/
theorem not_hasFiniteInertia_lineBundleSectionStack :
    ¬ HasFiniteInertia lineBundleSectionStack.{u} :=
  not_hasFiniteInertia_of_infinite_aut infinite_aut_lineBundleSectionStack_zero_rat.{u}

/-- `lineBundleSectionStack` also fails `HasFiniteDiagonal`. -/
theorem not_hasFiniteDiagonal_lineBundleSectionStack :
    ¬ HasFiniteDiagonal lineBundleSectionStack.{u} := fun h ↦
  not_hasFiniteInertia_lineBundleSectionStack.{u} h.toHasFiniteInertia

/-- Over any nontrivial commutative ring `R`, `(𝒪, 0)` and `(𝒪, 1)` represent distinct isomorphism
classes in `π₀([𝔸¹/𝔾_m])(Spec R)`. -/
theorem ne_isoClass_zero_one_lineBundleSectionStack (R : Type u) [CommRing R] [Nontrivial R] :
    IsoClass.mk (ℱ := lineBundleSectionStack.{u})
        (lineBundleSectionStack.ofGlobalSection (Spec (CommRingCat.of R)) 0) ≠
      IsoClass.mk (ℱ := lineBundleSectionStack.{u})
        (lineBundleSectionStack.ofGlobalSection (Spec (CommRingCat.of R)) 1) := by
  intro heq; obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.mp heq
  let g : 𝟙_ (Spec (CommRingCat.of R)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of R)).Modules :=
    (e.hom : LineBundleSectionIso _ _).iso.hom.hom
  have hcomm : globalSectionsSmul (𝟙_ (Spec (CommRingCat.of R)).Modules) 0 ≫ g =
      globalSectionsSmul (𝟙_ (Spec (CommRingCat.of R)).Modules) 1 :=
    (e.hom : LineBundleSectionIso _ _).comm
  rw [globalSectionsSmul_zero, Limits.zero_comp, ← globalSectionsSmul_zero] at hcomm
  have h01 : (0 : Γ(Spec (CommRingCat.of R), ⊤)) = 1 :=
    globalSectionsAction_injective (𝟙_ (Spec (CommRingCat.of R)).Modules)
      (by simp only [globalSectionsAction_apply, hcomm])
  exact zero_ne_one (show (0 : R) = 1 by
    simpa only [map_zero, map_one] using congrArg (Scheme.ΓSpecIso (.of R)).hom.hom h01)

end LineBundleSectionStackDef

/-! #### 3C. Non-Existence of Separated Coarse Moduli Algebraic Spaces and Coarse Moduli Schemes -/

private instance instIsAlgClosedULiftAlgebraicClosureRat :
    IsAlgClosed (ULift.{u} (AlgebraicClosure ℚ)) :=
  IsAlgClosed.of_exists_root _ fun p _ hirr ↦ by
    let e : ULift.{u} (AlgebraicClosure ℚ) ≃+* AlgebraicClosure ℚ := ULift.ringEquiv
    have hdeg : (p.map e.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.injective]; intro hd
      have hpC := Polynomial.eq_C_of_degree_eq_zero hd
      exact hirr.not_isUnit (hpC ▸ (isUnit_iff_ne_zero.mpr fun h ↦
        hirr.ne_zero (by rw [hpC, h, map_zero])).map Polynomial.C)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) hdeg
    refine ⟨ULift.up r, e.injective ?_⟩; rw [Polynomial.IsRoot.def] at hr
    change e.toRingHom (Polynomial.eval (ULift.up r) p) = e.toRingHom 0
    rw [map_zero, ← Polynomial.eval_map_apply]; exact hr

private instance instCharZeroULiftAlgebraicClosureRat :
    CharZero (ULift.{u} (AlgebraicClosure ℚ)) where
  cast_injective _ _ h := Nat.cast_injective (congrArg ULift.down h)

private lemma ΓSpecIso_inv_hom_apply {R : Type u} [CommRing R] (x : Γ(Spec (.of R), ⊤)) :
    (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom x) = x :=
  congrArg (fun k : Γ(Spec (.of R), ⊤) ⟶ Γ(Spec (.of R), ⊤) ↦ k x)
    (Scheme.ΓSpecIso (.of R)).hom_inv_id

private lemma spec_map_appTop_ΓSpecIso_inv {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      (Scheme.ΓSpecIso (.of S)).inv (φ r) :=
  (congrArg (fun f : CommRingCat.of R ⟶ Γ(Spec (.of S), ⊤) ↦ f r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

private lemma ΓSpecIso_hom_spec_map_appTop {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Γ(Spec (.of R), ⊤)) :
    (Scheme.ΓSpecIso (.of S)).hom ((Spec.map (CommRingCat.ofHom φ)).appTop x) =
      φ ((Scheme.ΓSpecIso (.of R)).hom x) := by
  have h := spec_map_appTop_ΓSpecIso_inv φ ((Scheme.ΓSpecIso (.of R)).hom x)
  rw [ΓSpecIso_inv_hom_apply] at h; rw [h]
  exact congrArg (fun k : CommRingCat.of S ⟶ CommRingCat.of S ↦ k _)
    (Scheme.ΓSpecIso (.of S)).inv_hom_id

private lemma eval_eval₂_C_mul_X {K : Type u} [CommRing K] (c a : K) (q : Polynomial K) :
    Polynomial.eval a (Polynomial.eval₂ Polynomial.C (Polynomial.C c * Polynomial.X) q) =
      Polynomial.eval (c * a) q := by
  induction q using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial _ _ => simp [mul_pow]

private lemma eq_C_of_eval₂_two {K : Type u} [Field K] [CharZero K] {q : Polynomial K}
    (hfix : Polynomial.eval₂ Polynomial.C (Polynomial.C (2 : K) * Polynomial.X) q = q) :
    q = Polynomial.C (q.coeff 0) := by
  have hcoeff : ∀ (p : Polynomial K) n,
      (Polynomial.eval₂ Polynomial.C (Polynomial.C (2 : K) * Polynomial.X) p).coeff n =
        (2 : K) ^ n * p.coeff n := fun p n ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
    | monomial _ _ =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h <;> (try subst h) <;> ring
  ext n; cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ]
    have hcn := (hcoeff q (k + 1)).symm.trans
      (congrArg (fun p : Polynomial K ↦ p.coeff (k + 1)) hfix)
    have hpow_ne : (2 : K) ^ (k + 1) ≠ 1 := fun hp ↦ by
      have : 2 ^ (k + 1) = 1 := Nat.cast_injective (R := K) (by simpa using hp)
      have : 2 ≤ 2 ^ (k + 1) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))
      omega
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hcn, sub_self] :
      ((2 : K) ^ (k + 1) - 1) * q.coeff (k + 1) = 0)).resolve_left (sub_ne_zero.mpr hpow_ne)

private lemma primeSpectrum_eq_ker_eval {K : Type u} [Field K] [IsAlgClosed K]
    (z : PrimeSpectrum (Polynomial K)) (hz : z.asIdeal ≠ ⊥) :
    ∃ a : K, z.asIdeal = RingHom.ker (Polynomial.evalRingHom a) := by
  obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal z.asIdeal
  have hq_span : z.asIdeal = Ideal.span {q} := hq
  have hq_ne : q ≠ 0 := fun h ↦ hz (by rw [hq_span, h, Ideal.span_singleton_eq_bot])
  have hmax : z.asIdeal.IsMaximal := hq_span ▸ PrincipalIdealRing.isMaximal_of_irreducible
    ((Ideal.span_singleton_prime hq_ne).mp (hq_span ▸ z.isPrime)).irreducible
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q fun hd ↦ by
    have hqC := Polynomial.eq_C_of_degree_eq_zero hd
    exact z.isPrime.ne_top <| by
      rw [hq_span, Ideal.span_singleton_eq_top, hqC]
      exact (isUnit_iff_ne_zero.mpr fun h ↦ hq_ne (by rw [hqC, h, map_zero])).map Polynomial.C
  refine ⟨a, hmax.eq_of_le (fun ht ↦ ?_)
    (by rw [hq_span, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact ha)⟩
  have h1 : (1 : Polynomial K) ∈ RingHom.ker (Polynomial.evalRingHom a) := ht ▸ Submodule.mem_top
  simp [RingHom.mem_ker] at h1

private lemma not_injective_of_eval_zero_eq_one {M : SchemePresheaf.{u}}
    (φ : isoClassPresheaf lineBundleSectionStack.{u} ⟶ M ⋙ uliftFunctor.{u + 1, u})
    (h : M.map (Spec.map (CommRingCat.ofHom
          (Polynomial.evalRingHom (0 : ULift.{u} (AlgebraicClosure ℚ))))).op
        (φ.app (op (Spec (CommRingCat.of (Polynomial (ULift.{u} (AlgebraicClosure ℚ))))))
          (IsoClass.mk (lineBundleSectionStack.ofGlobalSection _
            ((Scheme.ΓSpecIso _).inv Polynomial.X)))).down =
      M.map (Spec.map (CommRingCat.ofHom
          (Polynomial.evalRingHom (1 : ULift.{u} (AlgebraicClosure ℚ))))).op
        (φ.app (op (Spec (CommRingCat.of (Polynomial (ULift.{u} (AlgebraicClosure ℚ))))))
          (IsoClass.mk (lineBundleSectionStack.ofGlobalSection _
            ((Scheme.ΓSpecIso _).inv Polynomial.X)))).down) :
    ¬ Function.Injective (φ.app (op (Spec (CommRingCat.of (ULift.{u} (AlgebraicClosure ℚ)))))) := by
  intro hinj
  let Ω := ULift.{u} (AlgebraicClosure ℚ)
  have hpull (a : Ω) :
      (isoClassPresheaf lineBundleSectionStack.{u}).map
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))).op
          (IsoClass.mk (lineBundleSectionStack.ofGlobalSection
            (Spec (CommRingCat.of (Polynomial Ω)))
            ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X))) =
        IsoClass.mk (lineBundleSectionStack.ofGlobalSection
          (Spec (CommRingCat.of Ω)) ((Scheme.ΓSpecIso (.of Ω)).inv a)) := by
    apply IsoClass.mk_eq_mk_iff.mpr
    refine ⟨pullbackOfGlobalSectionIso _ _ ≪≫ eqToIso (congrArg _ ?_)⟩
    change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))).appTop _ = _
    rw [spec_map_appTop_ΓSpecIso_inv]; simp [Polynomial.evalRingHom]
  have hnat (a : Ω) :
      (φ.app (op (Spec (CommRingCat.of Ω)))
        (IsoClass.mk (lineBundleSectionStack.ofGlobalSection
          (Spec (CommRingCat.of Ω)) ((Scheme.ΓSpecIso (.of Ω)).inv a)))).down =
        M.map (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))).op
          (φ.app (op (Spec (CommRingCat.of (Polynomial Ω))))
            (IsoClass.mk (lineBundleSectionStack.ofGlobalSection
              (Spec (CommRingCat.of (Polynomial Ω)))
              ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)))).down := by
    rw [← hpull a]
    exact congrArg
      (fun k ↦ (k (IsoClass.mk (lineBundleSectionStack.ofGlobalSection
        (Spec (CommRingCat.of (Polynomial Ω)))
        ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)))).down)
      (φ.naturality (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))).op)
  have h01 := (hnat 0).trans (h.trans (hnat 1).symm)
  rw [map_zero, map_one] at h01
  exact ne_isoClass_zero_one_lineBundleSectionStack Ω (hinj (ULift.ext h01))

/-- **No separated coarse moduli algebraic space for `[𝔸¹/𝔾_m]`**: no separated algebraic space `M`
can be a coarse moduli algebraic space for `lineBundleSectionStack`. -/
theorem not_exists_separated_coarseModuliAlgSpace_lineBundleSectionStack
    (M : SchemePresheaf.{u}) (hSep : IsSeparatedAlgSpace M)
    (φ : isoClassPresheaf lineBundleSectionStack.{u} ⟶
      M ⋙ uliftFunctor.{u + 1, u}) :
    ¬ IsCoarseModuliAlgSpace lineBundleSectionStack.{u} φ := by
  intro hφ
  let Ω := ULift.{u} (AlgebraicClosure ℚ)
  let SΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let A1 : Scheme.{u} := Spec (CommRingCat.of (Polynomial Ω))
  let Rloc := Localization.Away (Polynomial.X : Polynomial Ω)
  let Gm : Scheme.{u} := Spec (CommRingCat.of Rloc)
  let j : Gm ⟶ A1 := Spec.algebraMap (Polynomial Ω) Rloc
  let p₀ : SΩ ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω)))
  let p₁ : SΩ ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : Ω)))
  let const₁ : A1 ⟶ A1 :=
    Spec.map (CommRingCat.ofHom (Polynomial.C.comp (Polynomial.evalRingHom (1 : Ω))))
  have hp₀_const₁ : p₀ ≫ const₁ = p₁ := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ by
      simp [CommRingCat.hom_comp, Polynomial.evalRingHom]))
  let xUniv : lineBundleSectionStack.obj (.mk (op A1)) :=
    lineBundleSectionStack.ofGlobalSection A1
      ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)
  have hpull_j :
      (isoClassPresheaf lineBundleSectionStack.{u}).map j.op
          (IsoClass.mk xUniv) =
        (isoClassPresheaf lineBundleSectionStack.{u}).map (j ≫ const₁).op
          (IsoClass.mk xUniv) := by
    apply IsoClass.mk_eq_mk_iff.mpr
    let uGm : Γ(Gm, ⊤)ˣ :=
      ((IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial Ω)).map
        (Scheme.ΓSpecIso (.of Rloc)).inv.hom).unit
    have hj_app : j.appTop ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X) =
        (uGm : Γ(Gm, ⊤)) := by
      change (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) Rloc))).appTop _ = _
      rw [spec_map_appTop_ΓSpecIso_inv]; rfl
    have hjc_app : (j ≫ const₁).appTop ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X) =
        1 := by
      change (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) Rloc)) ≫ Spec.map _).appTop _ =
        1
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, spec_map_appTop_ΓSpecIso_inv]
      simp [Polynomial.evalRingHom]
    exact ⟨pullbackOfGlobalSectionIso j _ ≪≫ eqToIso (congrArg _ (hj_app.trans (mul_one _).symm))
      ≪≫ (ofGlobalSectionMulUnitIso Gm 1 uGm).symm ≪≫ eqToIso (congrArg _ hjc_app.symm) ≪≫
      (pullbackOfGlobalSectionIso (j ≫ const₁) _).symm⟩
  let f : yoneda.obj A1 ⟶ M :=
    yonedaEquiv.symm (φ.app (op A1) (IsoClass.mk xUniv)).down
  have hnat_eval : ∀ {T : Scheme.{u}} (h : T ⟶ A1),
      (φ.app (op T) ((isoClassPresheaf lineBundleSectionStack.{u}).map h.op
        (IsoClass.mk xUniv))).down = yonedaEquiv (yoneda.map h ≫ f) := fun h ↦ by
    have hnat : (φ.app (op _) ((isoClassPresheaf lineBundleSectionStack.{u}).map h.op
        (IsoClass.mk xUniv))).down =
        M.map h.op (φ.app (op A1) (IsoClass.mk xUniv)).down :=
      congrArg (fun k ↦ (k (IsoClass.mk xUniv)).down) (φ.naturality h.op)
    rw [hnat, ← Equiv.apply_symm_apply yonedaEquiv
      (φ.app (op A1) (IsoClass.mk xUniv)).down, yonedaEquiv_naturality]
  have hj_eq : yoneda.map j ≫ f = yoneda.map j ≫ (yoneda.map const₁ ≫ f) :=
    yonedaEquiv.injective (by
      rw [← Category.assoc, ← yoneda.map_comp, ← hnat_eval j, ← hnat_eval (j ≫ const₁), hpull_j])
  let g : yoneda.obj A1 ⟶ M ⨯ M := prod.lift f (yoneda.map const₁ ≫ f)
  let hrep := hSep.rep; let E : Scheme.{u} := hrep.pullback g; let e : E ⟶ A1 := hrep.snd g
  have : IsClosedImmersion e := hSep.property_snd g
  have hdiag_j : (yoneda.map j ≫ f) ≫ Limits.diag M = yoneda.map j ≫ g := by
    apply prod.hom_ext <;> simp [g, hj_eq]
  let u : Gm ⟶ E := hrep.lift (yoneda.map j ≫ f) j hdiag_j
  have hue : u ≫ e = j := hrep.lift_snd (yoneda.map j ≫ f) j hdiag_j
  have : IsAffine E := isAffine_of_isAffineHom e
  have hj_inj : Function.Injective j.appTop := by
    have halg := IsLocalization.injective Rloc
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := Ω))))
    intro r₁ r₂ hr
    have h1 := congrArg (Scheme.ΓSpecIso (.of Rloc)).hom hr
    change (Scheme.ΓSpecIso _).hom ((Spec.map (CommRingCat.ofHom (algebraMap _ _))).appTop r₁) =
      (Scheme.ΓSpecIso _).hom ((Spec.map (CommRingCat.ofHom (algebraMap _ _))).appTop r₂) at h1
    rw [ΓSpecIso_hom_spec_map_appTop, ΓSpecIso_hom_spec_map_appTop] at h1
    exact (ΓSpecIso_inv_hom_apply r₁).symm.trans
      ((congrArg (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv (halg h1)).trans
        (ΓSpecIso_inv_hom_apply r₂))
  have : IsIso e.appTop := (ConcreteCategory.isIso_iff_bijective e.appTop).mpr
    ⟨fun _ _ hr ↦ hj_inj <| by rw [← hue, Scheme.Hom.comp_appTop]; exact congrArg u.appTop hr,
     Scheme.Hom.app_surjective e ⊤ (isAffineOpen_top A1)⟩
  have : IsIso e := by
    have heq : e = E.toSpecΓ ≫ Spec.map e.appTop ≫ inv A1.toSpecΓ := by
      rw [← Category.assoc, ← Scheme.toSpecΓ_naturality e, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    rw [heq]; infer_instance
  have hp₀_eq : yoneda.map p₀ ≫ f = yoneda.map p₁ ≫ f := by
    let q : SΩ ⟶ E := p₀ ≫ inv e
    have hq : yoneda.map p₀ ≫ g = yoneda.map q ≫ hrep.fst g ≫ Limits.diag M := by
      rw [hrep.w g, ← Category.assoc, ← yoneda.map_comp]; simp [q, e]
    have h1 : yoneda.map p₀ ≫ f = yoneda.map q ≫ hrep.fst g := by
      simpa [g] using congrArg (· ≫ prod.fst) hq
    have h2 : yoneda.map p₀ ≫ (yoneda.map const₁ ≫ f) = yoneda.map q ≫ hrep.fst g := by
      simpa [g] using congrArg (· ≫ prod.snd) hq
    rw [h1, ← h2, ← Category.assoc, ← yoneda.map_comp, hp₀_const₁]
  refine not_injective_of_eval_zero_eq_one φ ?_ (hφ.bijective_algClosed Ω).1
  rw [← Equiv.apply_symm_apply yonedaEquiv (φ.app (op A1) (IsoClass.mk xUniv)).down,
    yonedaEquiv_naturality, yonedaEquiv_naturality, hp₀_eq]

/-- Over an arbitrary (possibly non-separated) scheme `X`, no natural transformation
`π₀([𝔸¹/𝔾_m]) ⟶ h_X ⋙ uliftFunctor` is injective on `Spec (ULift (AlgebraicClosure ℚ))`-points,
since every `𝔾_m`-invariant morphism `𝔸¹_Ω ⟶ X` factors through a single affine open and is
therefore constant. -/
theorem not_injective_app_spec_algClosed_of_scheme (X : Scheme.{u})
    (φ : isoClassPresheaf lineBundleSectionStack.{u} ⟶
      yoneda.obj X ⋙ uliftFunctor.{u + 1, u}) :
    ¬ Function.Injective (φ.app (op (Spec (CommRingCat.of (ULift.{u} (AlgebraicClosure ℚ)))))) := by
  let Ω := ULift.{u} (AlgebraicClosure ℚ)
  let SΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
  let A1 : Scheme.{u} := Spec (CommRingCat.of (Polynomial Ω))
  let p₀ : SΩ ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω)))
  let p₁ : SΩ ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : Ω)))
  let xUniv : lineBundleSectionStack.obj (.mk (op A1)) :=
    lineBundleSectionStack.ofGlobalSection A1
      ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)
  let f : A1 ⟶ X := (φ.app (op A1) (IsoClass.mk xUniv)).down
  let μ (c : Ωˣ) : A1 ⟶ A1 := Spec.map (CommRingCat.ofHom
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (c : Ω) * Polynomial.X)))
  have hμ_inv (c : Ωˣ) : μ c ≫ f = f := by
    have hnat : (φ.app (op A1) ((isoClassPresheaf lineBundleSectionStack.{u}).map
        (μ c).op (IsoClass.mk xUniv))).down = μ c ≫ f :=
      congrArg (fun k ↦ (k (IsoClass.mk xUniv)).down) (φ.naturality (μ c).op)
    rw [← hnat]
    have hpull : (isoClassPresheaf lineBundleSectionStack.{u}).map (μ c).op
        (IsoClass.mk xUniv) = IsoClass.mk xUniv := by
      apply IsoClass.mk_eq_mk_iff.mpr
      let uc : Γ(A1, ⊤)ˣ :=
        ((c.isUnit.map Polynomial.C).map (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv.hom).unit
      have hμ_app : (μ c).appTop ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X) =
          (uc : Γ(A1, ⊤)) * (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X := by
        change (Spec.map _).appTop _ = _; rw [spec_map_appTop_ΓSpecIso_inv]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_mul]; rfl
      exact ⟨pullbackOfGlobalSectionIso (μ c) _ ≪≫ eqToIso (by rw [hμ_app]) ≪≫
        (ofGlobalSectionMulUnitIso A1 _ uc).symm⟩
    rw [hpull]
  let x₀ : A1 := p₀.base ⟨⊥, Ideal.isPrime_bot⟩
  have hx₀_asIdeal : x₀.asIdeal = RingHom.ker (Polynomial.evalRingHom (0 : Ω)) := rfl
  obtain ⟨_, ⟨(V : X.Opens), hV, rfl⟩, hx₀V, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x₀)) isOpen_univ
  let U : A1.Opens := f ⁻¹ᵁ V
  have hμU (c : Ωˣ) (z : A1) : (μ c).base z ∈ U ↔ z ∈ U := by
    change f.base ((μ c).base z) ∈ V ↔ f.base z ∈ V
    exact (congrArg (fun k : A1 ⟶ X ↦ k.base z) (hμ_inv c)) ▸ Iff.rfl
  have hU_top : ∀ z : A1, z ∈ U := by
    obtain ⟨_, ⟨g, rfl⟩, hx₀g, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx₀V U.isOpen
    have hg_ne : g ≠ 0 := fun h ↦ hx₀g (by rw [hx₀_asIdeal, RingHom.mem_ker, h, map_zero])
    intro z
    by_cases hz_bot : z.asIdeal = ⊥
    · exact hgU (by change g ∉ z.asIdeal; rw [hz_bot]; exact hg_ne)
    · obtain ⟨a, hz_eq⟩ := primeSpectrum_eq_ker_eval z hz_bot
      by_cases ha0 : a = 0
      · exact (PrimeSpectrum.ext (hz_eq.trans (by rw [ha0, ← hx₀_asIdeal])) : z = x₀) ▸ hx₀V
      · have hfin : ({(0 : Ω)} ∪ {x : Ω | g.IsRoot x}).Finite :=
          (Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot hg_ne)
        obtain ⟨b, -, hb_not⟩ := (Set.infinite_univ.sdiff hfin).nonempty
        let zb : A1 := ⟨RingHom.ker (Polynomial.evalRingHom b), RingHom.ker_isPrime _⟩
        have hzbU : zb ∈ U := hgU (by
          change g ∉ RingHom.ker _; simpa [RingHom.mem_ker] using fun h0 ↦ hb_not (Or.inr h0))
        let c : Ωˣ := Units.mk0 (b * a⁻¹)
          (mul_ne_zero (fun h ↦ hb_not (Or.inl h)) (inv_ne_zero ha0))
        have hμz : (μ c).base z = zb := by
          apply PrimeSpectrum.ext; ext h
          change Polynomial.eval₂ Polynomial.C (Polynomial.C (c : Ω) * Polynomial.X) h ∈
            z.asIdeal ↔ Polynomial.eval b h = 0
          rw [hz_eq, RingHom.mem_ker, Polynomial.coe_evalRingHom, eval_eval₂_C_mul_X]
          have hca : (c : Ω) * a = b := by
            change (b * a⁻¹) * a = b; rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
          rw [hca]
        exact (hμU c z).mp (hμz ▸ hzbU)
  have hrange : Set.range f.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hU_top z
  let f' : A1 ⟶ V := IsOpenImmersion.lift V.ι f hrange
  have hf'_comp : f' ≫ V.ι = f := IsOpenImmersion.lift_fac V.ι f hrange
  have hf'_inv (c : Ωˣ) : μ c ≫ f' = f' :=
    (cancel_mono V.ι).mp (by rw [Category.assoc, hf'_comp, hμ_inv c])
  let c₂ : Ωˣ := Units.mk0 (2 : Ω) (by norm_num)
  have hconst : ∀ s : Γ(V, ⊤),
      let q := (Scheme.ΓSpecIso (.of (Polynomial Ω))).hom (f'.appTop s)
      Polynomial.eval (0 : Ω) q = Polynomial.eval (1 : Ω) q := by
    intro s q
    have hfix : Polynomial.eval₂ Polynomial.C (Polynomial.C (2 : Ω) * Polynomial.X) q = q := by
      have h1 := congrArg (fun k : A1 ⟶ V ↦
        (Scheme.ΓSpecIso (.of (Polynomial Ω))).hom (k.appTop s)) (hf'_inv c₂)
      dsimp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1
      have h2 := ΓSpecIso_hom_spec_map_appTop
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (c₂ : Ω) * Polynomial.X)) (f'.appTop s)
      exact h2.symm.trans h1
    rw [eq_C_of_eval₂_two hfix, Polynomial.eval_C, Polynomial.eval_C]
  have hp₀p₁_f : p₀ ≫ f = p₁ ≫ f := by
    have : IsAffine V := hV
    have hp₀p₁_f' : p₀ ≫ f' = p₁ ≫ f' := by
      apply ext_of_isAffine; ext s
      have h1 := ΓSpecIso_hom_spec_map_appTop (Polynomial.evalRingHom (0 : Ω)) (f'.appTop s)
      have h2 := ΓSpecIso_hom_spec_map_appTop (Polynomial.evalRingHom (1 : Ω)) (f'.appTop s)
      change p₀.appTop (f'.appTop s) = p₁.appTop (f'.appTop s)
      exact (ΓSpecIso_inv_hom_apply _).symm.trans
        ((congrArg (Scheme.ΓSpecIso (.of Ω)).inv (h1.trans ((hconst s).trans h2.symm))).trans
          (ΓSpecIso_inv_hom_apply _))
    rw [← hf'_comp, ← Category.assoc, hp₀p₁_f', Category.assoc]
  exact not_injective_of_eval_zero_eq_one φ hp₀p₁_f

/-- **No coarse moduli scheme for `[𝔸¹/𝔾_m]`**: no scheme `X` (even non-separated!) can serve as a
coarse moduli algebraic space for `lineBundleSectionStack`. -/
theorem not_exists_coarseModuliScheme_lineBundleSectionStack (X : Scheme.{u})
    (φ : isoClassPresheaf lineBundleSectionStack.{u} ⟶
      yoneda.obj X ⋙ uliftFunctor.{u + 1, u}) :
    ¬ IsCoarseModuliAlgSpace lineBundleSectionStack.{u} φ := fun hφ ↦
  not_injective_app_spec_algClosed_of_scheme X φ
    (hφ.bijective_algClosed (ULift.{u} (AlgebraicClosure ℚ))).1

end PaperLib.AlgebraicGeometry
