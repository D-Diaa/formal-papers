module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.RepresentationTheory.GrothendieckGroup.CompositionFactors

/-!
# Explicit Calculations and Sharpness Counterexamples for Exact Categories

Following Quillen (1973, §§1–2), Srinivas (1996, Ch. 2), and Weibel (2013, Ch. II, §§6–7 and
Ch. IV, §6), this module carries out explicit calculations of Grothendieck groups, Cartan
homomorphisms, and canonical roof morphisms in `QuillenQ E`, together with module-theoretic
sharpness examples establishing that none of the three foundational hypotheses in algebraic
`K`-theory of exact categories—finite projective dimension in the Resolution/Cartan theorem,
conflation-exactness for functoriality on `K₀(E)` and `Q(E)`, and extension closure for induced
exact structures on full subcategories—can be weakened:

1. **Roof separation in `Q(E)`, Cartan equivalences over fields, and Artinian local coordinates**:
   * Characterization `zeroInflationHom E X = zeroDeflationHom E X ↔ IsZero X` separating the two
     canonical roofs `0 ⟶ X` in `QuillenQ E` whenever `¬ IsZero X`, together with the canonical
     object loop `quillenLoopOfObj E X : QuillenQ.Pi1 E`.
   * Isomorphism `cartanEquivOfField K : K₀(proj K) ≃+ G₀(mod K)` over any field `K` and the
     resulting dimension isomorphism `fgModuleK0EquivIntOfField K : G₀(mod K) ≃+ ℤ`.
   * Over any commutative Artinian local ring `A`, Jordan–Hölder multiplicity at the residue field
     `artinianLocalResidueFG A` induces `artinianLocalFGModuleK0EquivInt A : G₀(mod A) ≃+ ℤ`.
   * Over the non-regular Artinian local ring `ZMod 4` (with nonzero square-zero maximal-ideal
     generator `2`), `K₀(proj (ZMod 4)) ≃+ ℤ` (`zmodFourProjectiveK0EquivInt`) and
     `G₀(mod (ZMod 4)) ≃+ ℤ` (`zmodFourFGModuleK0EquivInt`), while the non-split short exact
     sequence `0 → ZMod 2 →[×2] ZMod 4 → ZMod 2 → 0` (`zmodFourExtensionShortComplex`) forces
     `[ZMod 4] = 2 • [ZMod 2]`, so `cartanMap (ZMod 4)` acts as `n ↦ 2 * n` with index-`2` image
     `2ℤ`, is injective (`injective_cartanMap_zmodFour`) but not surjective
     (`not_surjective_cartanMap_zmodFour`), and `ZMod 2` admits no finite projective resolution
     (`not_admitsFiniteResolution_zmodTwoFG`).
2. **Sharpness of conflation-exactness (`twoTorsionFunctor`)**:
   * The `2`-torsion endofunctor `twoTorsionFunctor : ModuleCat ℤ ⥤ ModuleCat ℤ` (`M ↦ M[2]`) is
     additive (`instAdditiveTwoTorsionFunctor`), conflation-exact on `ExactStructure.split`, and
     preserves all inflations of `ExactStructure.abelian`, yet maps the deflation `ℤ ↠ ZMod 2` of
     `0 → ℤ →[×2] ℤ → ZMod 2 → 0` to `0 ⟶ ZMod 2`, failing deflation preservation, roof leg
     preservation (`not_isDeflation_abelian_twoTorsionFunctor_roof_defl`), and abelian
     conflation-exactness (`not_isConflationExact_abelian_twoTorsionFunctor`).
3. **Sharpness of extension closure (`elementaryTwoTorsionProp`)**:
   * The object property `elementaryTwoTorsionProp` (`∀ x : M, (2 : ℤ) • x = 0`) on `ModuleCat ℤ`
     satisfies `ContainsZero`, `IsClosedUnderSubobjects`, `IsClosedUnderQuotients`,
     `IsClosedUnderIsomorphisms`, `IsClosedUnderBinaryProducts`, and split extension closure, yet
     fails abelian extension closure (`not_isExtensionClosed_abelian_elementaryTwoTorsionProp`) on
     `0 → ZMod 2 →[×2] ZMod 4 → ZMod 2 → 0`.

## Main declarations

* `Algebra.KTheory.SharpnessExamples.zeroInflationHom_eq_zeroDeflationHom_iff_isZero`,
  `Algebra.KTheory.SharpnessExamples.quillenLoopOfObj`
* `Algebra.KTheory.SharpnessExamples.cartanEquivOfField`,
  `Algebra.KTheory.SharpnessExamples.fgModuleK0EquivIntOfField`,
  `Algebra.KTheory.SharpnessExamples.artinianLocalFGModuleK0EquivInt`
* `Algebra.KTheory.SharpnessExamples.zmodFourProjectiveK0EquivInt`,
  `Algebra.KTheory.SharpnessExamples.zmodFourExtensionShortComplex`,
  `Algebra.KTheory.SharpnessExamples.exactK0_zmodFour_eq_two_smul_zmodTwo`,
  `Algebra.KTheory.SharpnessExamples.zmodFourFGModuleK0EquivInt`,
  `Algebra.KTheory.SharpnessExamples.zmodFourCartanIntCoord`,
  `Algebra.KTheory.SharpnessExamples.not_surjective_cartanMap_zmodFour`,
  `Algebra.KTheory.SharpnessExamples.not_admitsFiniteResolution_zmodTwoFG`
* `Algebra.KTheory.SharpnessExamples.twoTorsionFunctor`,
  `Algebra.KTheory.SharpnessExamples.isConflationExact_split_twoTorsionFunctor`,
  `Algebra.KTheory.SharpnessExamples.not_isConflationExact_abelian_twoTorsionFunctor`,
  `Algebra.KTheory.SharpnessExamples.not_isDeflation_abelian_twoTorsionFunctor_roof_defl`
* `Algebra.KTheory.SharpnessExamples.elementaryTwoTorsionProp`,
  `Algebra.KTheory.SharpnessExamples.not_isExtensionClosed_abelian_elementaryTwoTorsionProp`,
  `Algebra.KTheory.SharpnessExamples.not_isClosedUnderExtensions_elementaryTwoTorsionProp`
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.SharpnessExamples

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject
open Algebra.KTheory

universe v u

/-! ### 1. Roof separation in `QuillenQ E` and canonical fundamental-group loops -/

section RoofSeparation

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- In `QuillenQ E`, the canonical zero-inflation morphism `u_X = (0 ↣ X)_!` and zero-deflation
morphism `v_X = (X ↠ 0)^!` from `0` to `X` coincide if and only if `X` is a zero object in `C`. -/
theorem zeroInflationHom_eq_zeroDeflationHom_iff_isZero
    (E : TauCeti.ExactStructure C) (X : C) :
    QuillenQ.zeroInflationHom E X = QuillenQ.zeroDeflationHom E X ↔ IsZero X := by
  change QuillenQ.homMk
      (QuillenRoof.ofInflation (0 : (0 : C) ⟶ X) (QuillenQ.isInflation_zero_to E X)) =
    QuillenQ.homMk
      (QuillenRoof.ofDeflation (0 : X ⟶ (0 : C)) (QuillenQ.isDeflation_to_zero E X)) ↔ IsZero X
  rw [QuillenQ.homMk_eq_homMk_iff]
  constructor
  · rintro ⟨e⟩
    exact (isZero_zero C).of_iso e.iso.symm
  · intro hX
    refine ⟨{ iso := (isZero_zero C).iso hX, defl_comm := ?_, infl_comm := ?_ }⟩
    · exact (isZero_zero C).eq_of_tgt _ _
    · exact (isZero_zero C).eq_of_src _ _

/-- For every non-zero object `X` in `(C, E)`, the canonical morphisms `zeroInflationHom E X` and
`zeroDeflationHom E X` are distinct in `QuillenQ E`. -/
theorem zeroInflationHom_ne_zeroDeflationHom_of_not_isZero
    (E : TauCeti.ExactStructure C) {X : C} (hX : ¬ IsZero X) :
    QuillenQ.zeroInflationHom E X ≠ QuillenQ.zeroDeflationHom E X :=
  mt (zeroInflationHom_eq_zeroDeflationHom_iff_isZero E X).mp hX

/-- The canonical Quillen loop `u_X ≫ v_X⁻¹` in `π₁(BQ(E), 0) = QuillenQ.Pi1 E` attached to an
object `X : C`. -/
def quillenLoopOfObj (E : TauCeti.ExactStructure C) (X : C) : QuillenQ.Pi1 E :=
  FreeGroupoid.homMk (QuillenQ.zeroInflationHom E X) ≫
    Groupoid.inv (FreeGroupoid.homMk (QuillenQ.zeroDeflationHom E X))

/-- At the chosen zero object `0 : C`, `quillenLoopOfObj E 0` is the identity element of
`QuillenQ.Pi1 E`. -/
@[simp]
theorem quillenLoopOfObj_zero (E : TauCeti.ExactStructure C) :
    quillenLoopOfObj E (0 : C) = (1 : QuillenQ.Pi1 E) := by
  have h1 : FreeGroupoid.homMk (QuillenQ.zeroInflationHom E (0 : C)) =
      𝟙 (FreeGroupoid.mk (QuillenQ.mkObj E (0 : C))) := by
    rw [QuillenQ.zeroInflationHom_zero]
    exact (FreeGroupoid.of (QuillenQ E)).map_id (QuillenQ.mkObj E (0 : C))
  have h2 : FreeGroupoid.homMk (QuillenQ.zeroDeflationHom E (0 : C)) =
      𝟙 (FreeGroupoid.mk (QuillenQ.mkObj E (0 : C))) := by
    rw [QuillenQ.zeroDeflationHom_zero]
    exact (FreeGroupoid.of (QuillenQ E)).map_id (QuillenQ.mkObj E (0 : C))
  change FreeGroupoid.homMk (QuillenQ.zeroInflationHom E (0 : C)) ≫
      Groupoid.inv (FreeGroupoid.homMk (QuillenQ.zeroDeflationHom E (0 : C))) =
    𝟙 (FreeGroupoid.mk (QuillenQ.mkObj E (0 : C)))
  rw [h1, h2, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp]

end RoofSeparation

/-! ### 2. Cartan equivalence over fields and Artinian local simple-class coordinates -/

section FieldAndArtinianLocal

/-- Over any field `K`, the Cartan homomorphism `cartanMap K : K₀(proj K) →+ G₀(mod K)` is an
isomorphism of abelian groups. -/
def cartanEquivOfField (K : Type u) [Field K] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure K) ≃+
      TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure K) :=
  AddEquiv.ofBijective (TauCeti.cartanMap K) (TauCeti.cartanMap_bijective_of_isSemisimpleRing K)

@[simp]
theorem cartanEquivOfField_apply (K : Type u) [Field K]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure K)) :
    cartanEquivOfField K x = TauCeti.cartanMap K x := by
  rfl

/-- Over any field `K`, composing `(cartanEquivOfField K).symm` with projective rank over local
rings yields a canonical isomorphism `G₀(mod K) ≃+ ℤ`. -/
def fgModuleK0EquivIntOfField (K : Type u) [Field K] :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure K) ≃+ ℤ :=
  (cartanEquivOfField K).symm.trans (TauCeti.projectiveFinrankEquivOfLocalRing K)

@[simp]
theorem fgModuleK0EquivIntOfField_symm_apply (K : Type u) [Field K] (n : ℤ) :
    (fgModuleK0EquivIntOfField K).symm n = TauCeti.cartanMap K (TauCeti.freeClassHom K n) := by
  change cartanEquivOfField K ((TauCeti.projectiveFinrankEquivOfLocalRing K).symm n) = _
  rw [cartanEquivOfField_apply, TauCeti.projectiveFinrankEquivOfLocalRing_symm_apply]

/-- Over a field `K`, `fgModuleK0EquivIntOfField K` sends the class `[K]` of the one-dimensional
vector space `K` to `1 : ℤ`. -/
@[simp]
theorem fgModuleK0EquivIntOfField_self (K : Type u) [Field K] :
    fgModuleK0EquivIntOfField K (TauCeti.ExactK0.of (FGModuleCat.of K K)) = 1 := by
  apply (fgModuleK0EquivIntOfField K).symm.injective
  rw [AddEquiv.symm_apply_apply, fgModuleK0EquivIntOfField_symm_apply, TauCeti.freeClassHom_one,
    TauCeti.cartanMap_of]
  refine TauCeti.ExactK0.of_congr ((ModuleCat.isFG K).isoMk ?_)
  exact eqToIso (TauCeti.freeUnitObj_obj K).symm

/-- The residue field `A ⧸ IsLocalRing.maximalIdeal A` of a commutative local ring `A`, viewed as
an object of `FGModuleCat A`. -/
def artinianLocalResidueFG (A : Type u) [CommRing A] [IsLocalRing A] : FGModuleCat.{u} A :=
  FGModuleCat.of A (A ⧸ IsLocalRing.maximalIdeal A)

/-- For any commutative local ring `A`, the residue module `artinianLocalResidueFG A` is a simple
`A`-module. -/
theorem isSimpleModule_artinianLocalResidueFG (A : Type u) [CommRing A] [IsLocalRing A] :
    IsSimpleModule A (artinianLocalResidueFG A) := by
  change IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A)
  exact isSimpleModule_iff_quot_maximal.mpr
    ⟨IsLocalRing.maximalIdeal A, IsLocalRing.maximalIdeal.isMaximal A,
      ⟨LinearEquiv.refl A (A ⧸ IsLocalRing.maximalIdeal A)⟩⟩

/-- Over any commutative Artinian local ring `A`, Jordan–Hölder multiplicity at the unique simple
residue module `A ⧸ 𝔪` induces a canonical isomorphism `G₀(mod A) ≃+ ℤ`. -/
def artinianLocalFGModuleK0EquivInt (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure A) ≃+ ℤ :=
  let _ : IsSimpleModule A (artinianLocalResidueFG A) := isSimpleModule_artinianLocalResidueFG A
  AddMonoidHom.toAddEquiv
    (TauCeti.jordanHolderCoordinate A (artinianLocalResidueFG A))
    { toFun := fun n ↦ n • TauCeti.ExactK0.of (artinianLocalResidueFG A)
      map_zero' := zero_smul ℤ _
      map_add' := fun m n ↦ add_zsmul _ m n }
    (TauCeti.ExactK0.hom_ext fun M ↦ by
      apply TauCeti.ExactK0.ext_jordanHolderCoordinate
      intro S hS
      let _ : IsSimpleModule A S := hS
      obtain ⟨eS⟩ := TauCeti.IsSimpleModule.nonempty_linearEquiv_quot_maximalIdeal (A := A) S
      have heq : TauCeti.jordanHolderCoordinate A S =
          TauCeti.jordanHolderCoordinate A (artinianLocalResidueFG A) :=
        TauCeti.jordanHolderCoordinate_congr A S eS
      change TauCeti.jordanHolderCoordinate A S
          (TauCeti.jordanHolderCoordinate A (artinianLocalResidueFG A) (TauCeti.ExactK0.of M) •
            TauCeti.ExactK0.of (artinianLocalResidueFG A)) =
        TauCeti.jordanHolderCoordinate A S (TauCeti.ExactK0.of M)
      rw [heq, map_zsmul, TauCeti.jordanHolderCoordinate_self A (artinianLocalResidueFG A),
        smul_eq_mul, mul_one])
    (AddMonoidHom.ext_int <| by
      change TauCeti.jordanHolderCoordinate A (artinianLocalResidueFG A)
          ((1 : ℤ) • TauCeti.ExactK0.of (artinianLocalResidueFG A)) = 1
      rw [one_smul, TauCeti.jordanHolderCoordinate_self A (artinianLocalResidueFG A)])

@[simp]
theorem artinianLocalFGModuleK0EquivInt_residue (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] :
    artinianLocalFGModuleK0EquivInt A (TauCeti.ExactK0.of (artinianLocalResidueFG A)) = 1 := by
  let _ : IsSimpleModule A (artinianLocalResidueFG A) := isSimpleModule_artinianLocalResidueFG A
  change TauCeti.jordanHolderCoordinate A (artinianLocalResidueFG A)
      (TauCeti.ExactK0.of (artinianLocalResidueFG A)) = 1
  exact TauCeti.jordanHolderCoordinate_self A (artinianLocalResidueFG A)

@[simp]
theorem artinianLocalFGModuleK0EquivInt_symm_apply (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (n : ℤ) :
    (artinianLocalFGModuleK0EquivInt A).symm n =
      n • TauCeti.ExactK0.of (artinianLocalResidueFG A) := by
  rfl

end FieldAndArtinianLocal

/-! ### 3. Explicit calculation and index-`2` Cartan failure over `R = ZMod 4` -/

section ZModFourCalculation

/-- `ZMod 4` is a commutative local ring: every residue `a ∈ ZMod 4` is either a unit (`1` or `3`)
or satisfies `IsUnit (1 - a)` (`0` or `2`). -/
theorem isLocalRing_zmodFour : IsLocalRing (ZMod 4) := by
  let _ : Fact (1 < 4) := ⟨by decide⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  have ha : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have h3 : (3 : ZMod 4) = -1 := by decide
  have h12 : (1 : ZMod 4) - 2 = -1 := by decide
  rcases ha a with rfl | rfl | rfl | rfl
  · refine Or.inr ?_
    rw [sub_zero]
    exact isUnit_one
  · exact Or.inl isUnit_one
  · refine Or.inr ?_
    rw [h12]
    exact isUnit_one.neg
  · refine Or.inl ?_
    rw [h3]
    exact isUnit_one.neg

/-- Non-regularity witness on `ZMod 4`: the maximal-ideal generator `(2 : ZMod 4)` is nonzero yet
has square zero. -/
theorem two_zmodFour_ne_zero_and_sq_eq_zero :
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0 := by
  decide

/-- Projective `K₀` of the Artinian local ring `ZMod 4` is canonically isomorphic to `ℤ`,
generated by `[ZMod 4]`. -/
def zmodFourProjectiveK0EquivInt :
    TauCeti.ExactK0.{0} (TauCeti.finiteProjectiveModulesExactStructure (ZMod 4)) ≃+ ℤ :=
  let _ : IsLocalRing (ZMod 4) := isLocalRing_zmodFour
  TauCeti.projectiveFinrankEquivOfLocalRing (ZMod 4)

@[simp]
theorem zmodFourProjectiveK0EquivInt_symm_apply (n : ℤ) :
    zmodFourProjectiveK0EquivInt.symm n = TauCeti.freeClassHom (ZMod 4) n := by
  rfl

/-- Canonical ring reduction homomorphism `ZMod 4 →+* ZMod 2`. -/
def zmodFourToTwoRingHom : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- `ZMod 2` equipped as a dedicated `(ZMod 4)`-module carrier via `zmodFourToTwoRingHom`. -/
@[ext]
structure ZModTwoModFour : Type where
  /-- Underlying residue mod `2`. -/
  val : ZMod 2
  deriving DecidableEq

/-- Canonical equivalence between `ZModTwoModFour` and `ZMod 2`. -/
def zmodTwoModFourEquiv : ZModTwoModFour ≃ ZMod 2 where
  toFun x := x.val
  invFun y := ⟨y⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Finite enumeration of `ZModTwoModFour` transported from `ZMod 2`. -/
instance instFintypeZModTwoModFour : Fintype ZModTwoModFour :=
  Fintype.ofEquiv (ZMod 2) zmodTwoModFourEquiv.symm

/-- Abelian group structure on `ZModTwoModFour` inherited from `ZMod 2`. -/
instance instAddCommGroupZModTwoModFour : AddCommGroup ZModTwoModFour where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := ZModTwoModFour.ext (add_assoc a.val b.val c.val)
  zero_add a := ZModTwoModFour.ext (zero_add a.val)
  add_zero a := ZModTwoModFour.ext (add_zero a.val)
  nsmul_zero a := ZModTwoModFour.ext (zero_nsmul a.val)
  nsmul_succ n a := ZModTwoModFour.ext (succ_nsmul a.val n)
  zsmul_zero' a := ZModTwoModFour.ext (zero_zsmul a.val)
  zsmul_succ' n a := ZModTwoModFour.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ZModTwoModFour.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := ZModTwoModFour.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := ZModTwoModFour.ext (neg_add_cancel a.val)
  add_comm a b := ZModTwoModFour.ext (add_comm a.val b.val)

/-- Additive equivalence `ZModTwoModFour ≃+ ZMod 2`. -/
def zmodTwoModFourAddEquiv : ZModTwoModFour ≃+ ZMod 2 where
  toEquiv := zmodTwoModFourEquiv
  map_add' _ _ := by rfl

/-- Left `(ZMod 4)`-module structure on `ZModTwoModFour` via reduction modulo `2`. -/
instance instModuleZModFourZModTwoModFour : Module (ZMod 4) ZModTwoModFour where
  smul r x := ⟨zmodFourToTwoRingHom r * x.val⟩
  one_smul x := ZModTwoModFour.ext (by
    change zmodFourToTwoRingHom 1 * x.val = x.val
    rw [map_one, one_mul])
  mul_smul r s x := ZModTwoModFour.ext (by
    change zmodFourToTwoRingHom (r * s) * x.val =
      zmodFourToTwoRingHom r * (zmodFourToTwoRingHom s * x.val)
    rw [map_mul, mul_assoc])
  smul_zero r := ZModTwoModFour.ext (mul_zero _)
  smul_add r x y := ZModTwoModFour.ext (mul_add _ x.val y.val)
  add_smul r s x := ZModTwoModFour.ext (by
    change zmodFourToTwoRingHom (r + s) * x.val =
      zmodFourToTwoRingHom r * x.val + zmodFourToTwoRingHom s * x.val
    rw [map_add, right_distrib])
  zero_smul x := ZModTwoModFour.ext (by
    change zmodFourToTwoRingHom 0 * x.val = 0
    rw [map_zero, zero_mul])

/-- `ZModTwoModFour` is finitely generated over `ZMod 4` as a quotient of the regular module. -/
instance instModuleFiniteZModTwoModFour : Module.Finite (ZMod 4) ZModTwoModFour :=
  Module.Finite.of_surjective
    ({ toFun := fun r : ZMod 4 ↦ ⟨zmodFourToTwoRingHom r⟩
       map_add' := fun r s ↦ ZModTwoModFour.ext (map_add zmodFourToTwoRingHom r s)
       map_smul' := fun r s ↦ ZModTwoModFour.ext (map_mul zmodFourToTwoRingHom r s) } :
      ZMod 4 →ₗ[ZMod 4] ZModTwoModFour)
    (fun x ↦ ⟨x.val.val, ZModTwoModFour.ext (by
      have hv : ∀ y : ZMod 2, zmodFourToTwoRingHom (y.val : ZMod 4) = y := by decide
      exact hv x.val)⟩)

/-- `ZModTwoModFour` is a simple `(ZMod 4)`-module of cardinality `2`. -/
instance instIsSimpleModuleZModTwoModFour : IsSimpleModule (ZMod 4) ZModTwoModFour := by
  let _ : Nontrivial ZModTwoModFour := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top := fun I ↦ ?_ }
  have hx : ∀ x : ZModTwoModFour, x = ⟨0⟩ ∨ x = ⟨1⟩ := by
    intro ⟨v⟩
    have hv : v = 0 ∨ v = 1 := by
      revert v
      decide
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h1 : (⟨1⟩ : ZModTwoModFour) ∈ I
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
    rcases hx x with rfl | rfl
    · exact I.zero_mem
    · exact h1
  · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun x hxI ↦ ?_)
    rcases hx x with rfl | hEq
    · rfl
    · exact absurd (hEq ▸ hxI) h1

/-- `ZMod 2` viewed as an object of `FGModuleCat (ZMod 4)`. -/
def zmodTwoFG : FGModuleCat (ZMod 4) :=
  FGModuleCat.of (ZMod 4) ZModTwoModFour

/-- The regular `(ZMod 4)`-module `ZMod 4` as an object of `FGModuleCat (ZMod 4)`. -/
def zmodFourFG : FGModuleCat (ZMod 4) :=
  FGModuleCat.of (ZMod 4) (ZMod 4)

/-- Multiplication-by-`2` embedding `zmodTwoFG ⟶ zmodFourFG` (`0 ↦ 0`, `1 ↦ 2`). -/
def zmodTwoToFourHom : zmodTwoFG ⟶ zmodFourFG :=
  FGModuleCat.ofHom
    { toFun := fun x : ZModTwoModFour ↦ if x.val = 0 then (0 : ZMod 4) else (2 : ZMod 4)
      map_add' := fun x y ↦ by
        rcases x with ⟨vx⟩
        rcases y with ⟨vy⟩
        change (if vx + vy = (0 : ZMod 2) then (0 : ZMod 4) else 2) =
          (if vx = 0 then 0 else 2) + (if vy = 0 then 0 else 2)
        revert vx vy
        decide
      map_smul' := fun r x ↦ by
        rcases x with ⟨vx⟩
        change (if zmodFourToTwoRingHom r * vx = (0 : ZMod 2) then (0 : ZMod 4) else 2) =
          r * (if vx = 0 then (0 : ZMod 4) else 2)
        revert r vx
        decide }

/-- Modulo-`2` quotient morphism `zmodFourFG ⟶ zmodTwoFG`. -/
def zmodFourToTwoHom : zmodFourFG ⟶ zmodTwoFG :=
  FGModuleCat.ofHom
    { toFun := fun y : ZMod 4 ↦ (⟨zmodFourToTwoRingHom y⟩ : ZModTwoModFour)
      map_add' := fun x y ↦ ZModTwoModFour.ext (map_add zmodFourToTwoRingHom x y)
      map_smul' := fun r y ↦ ZModTwoModFour.ext (map_mul zmodFourToTwoRingHom r y) }

/-- The composite `zmodTwoToFourHom ≫ zmodFourToTwoHom` vanishes. -/
theorem zmodTwoToFour_comp_zmodFourToTwo :
    zmodTwoToFourHom ≫ zmodFourToTwoHom = 0 := by
  ext ⟨vx⟩
  apply ZModTwoModFour.ext
  change zmodFourToTwoRingHom (if vx = (0 : ZMod 2) then (0 : ZMod 4) else 2) = 0
  revert vx
  decide

/-- The non-split short exact sequence `0 → ZMod 2 →[×2] ZMod 4 →[mod 2] ZMod 2 → 0` in
`FGModuleCat (ZMod 4)`. -/
def zmodFourExtensionShortComplex : ShortComplex (FGModuleCat (ZMod 4)) :=
  ShortComplex.mk zmodTwoToFourHom zmodFourToTwoHom zmodTwoToFour_comp_zmodFourToTwo

/-- `0 → ZMod 2 →[×2] ZMod 4 →[mod 2] ZMod 2 → 0` is a conflation in
`finiteModulesExactStructure (ZMod 4)`. -/
theorem conflation_zmodFourExtensionShortComplex :
    (TauCeti.finiteModulesExactStructure (ZMod 4)).Conflation zmodFourExtensionShortComplex := by
  rw [TauCeti.finiteModulesExactStructure_conflation_iff]
  apply ModuleCat.shortComplex_shortExact
  · intro (y : ZMod 4)
    change (⟨zmodFourToTwoRingHom y⟩ : ZModTwoModFour) = ⟨0⟩ ↔
      ∃ x : ZModTwoModFour, (if x.val = 0 then (0 : ZMod 4) else 2) = y
    constructor
    · intro hy
      have hy0 : zmodFourToTwoRingHom y = 0 := congrArg ZModTwoModFour.val hy
      have hcases : ∀ w : ZMod 4, zmodFourToTwoRingHom w = 0 → w = 0 ∨ w = 2 := by decide
      rcases hcases y hy0 with rfl | rfl
      · exact ⟨⟨0⟩, rfl⟩
      · exact ⟨⟨1⟩, by decide⟩
    · rintro ⟨⟨vx⟩, rfl⟩
      apply ZModTwoModFour.ext
      change zmodFourToTwoRingHom (if vx = (0 : ZMod 2) then (0 : ZMod 4) else 2) = 0
      revert vx
      decide
  · intro ⟨vx₁⟩ ⟨vx₂⟩ h
    apply ZModTwoModFour.ext
    change (if vx₁ = (0 : ZMod 2) then (0 : ZMod 4) else 2) =
      (if vx₂ = (0 : ZMod 2) then (0 : ZMod 4) else 2) at h
    revert vx₁ vx₂ h
    decide
  · intro ⟨vx⟩
    refine ⟨(vx.val : ZMod 4), ZModTwoModFour.ext ?_⟩
    change zmodFourToTwoRingHom (vx.val : ZMod 4) = vx
    revert vx
    decide

/-- The extension `0 → ZMod 2 →[×2] ZMod 4 →[mod 2] ZMod 2 → 0` does not split in
`FGModuleCat (ZMod 4)`. -/
theorem isEmpty_splitting_zmodFourExtensionShortComplex :
    IsEmpty zmodFourExtensionShortComplex.Splitting := by
  refine ⟨fun s ↦ ?_⟩
  let φ : ZModTwoModFour →ₗ[ZMod 4] ZMod 4 := s.s.hom.hom
  let y : ZMod 4 := φ ⟨1⟩
  have hsec : s.s ≫ zmodFourToTwoHom = 𝟙 zmodTwoFG := s.s_g
  have h1 : (⟨zmodFourToTwoRingHom y⟩ : ZModTwoModFour) = ⟨1⟩ :=
    congrArg (fun f : zmodTwoFG ⟶ zmodTwoFG ↦ f.hom.hom ⟨1⟩) hsec
  have h1val : zmodFourToTwoRingHom y = 1 := congrArg ZModTwoModFour.val h1
  have htwo_one : (2 : ZMod 4) • (⟨1⟩ : ZModTwoModFour) = 0 := by
    apply ZModTwoModFour.ext
    change zmodFourToTwoRingHom 2 * 1 = 0
    decide
  have hlin : φ ((2 : ZMod 4) • (⟨1⟩ : ZModTwoModFour)) = (2 : ZMod 4) * y :=
    φ.map_smul (2 : ZMod 4) (⟨1⟩ : ZModTwoModFour)
  rw [htwo_one, map_zero] at hlin
  have hcontra : ∀ w : ZMod 4, (2 : ZMod 4) * w = 0 → zmodFourToTwoRingHom w ≠ 1 := by
    decide
  exact hcontra y hlin.symm h1val

/-- In `G₀(mod (ZMod 4))`, the non-split conflation `0 → ZMod 2 →[×2] ZMod 4 → ZMod 2 → 0` forces
`[ZMod 4] = 2 • [ZMod 2]`. -/
theorem exactK0_zmodFour_eq_two_smul_zmodTwo :
    (TauCeti.ExactK0.of zmodFourFG :
        TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4))) =
      2 • TauCeti.ExactK0.of zmodTwoFG := by
  have hconf :
      (TauCeti.ExactK0.of zmodFourFG :
          TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4))) =
        TauCeti.ExactK0.of zmodTwoFG + TauCeti.ExactK0.of zmodTwoFG :=
    TauCeti.ExactK0.of_conflation conflation_zmodFourExtensionShortComplex
  rw [hconf, two_smul]

/-- Canonical Jordan–Hölder isomorphism `G₀(mod (ZMod 4)) ≃+ ℤ` sending the simple class
`[ZMod 2]` to `1`. -/
def zmodFourFGModuleK0EquivInt :
    TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4)) ≃+ ℤ :=
  let _ : IsLocalRing (ZMod 4) := isLocalRing_zmodFour
  let _ : IsSimpleModule (ZMod 4) zmodTwoFG := instIsSimpleModuleZModTwoModFour
  AddMonoidHom.toAddEquiv
    (TauCeti.jordanHolderCoordinate (ZMod 4) zmodTwoFG)
    { toFun := fun n ↦ n • TauCeti.ExactK0.of zmodTwoFG
      map_zero' := zero_smul ℤ _
      map_add' := fun m n ↦ add_zsmul _ m n }
    (TauCeti.ExactK0.hom_ext fun M ↦ by
      apply TauCeti.ExactK0.ext_jordanHolderCoordinate
      intro S hS
      let _ : IsSimpleModule (ZMod 4) S := hS
      obtain ⟨eS⟩ := TauCeti.IsSimpleModule.nonempty_linearEquiv_quot_maximalIdeal (A := ZMod 4) S
      obtain ⟨e2⟩ := TauCeti.IsSimpleModule.nonempty_linearEquiv_quot_maximalIdeal
        (A := ZMod 4) zmodTwoFG
      have heq : TauCeti.jordanHolderCoordinate (ZMod 4) S =
          TauCeti.jordanHolderCoordinate (ZMod 4) zmodTwoFG :=
        TauCeti.jordanHolderCoordinate_congr (ZMod 4) S (eS.trans e2.symm)
      change TauCeti.jordanHolderCoordinate (ZMod 4) S
          (TauCeti.jordanHolderCoordinate (ZMod 4) zmodTwoFG (TauCeti.ExactK0.of M) •
            TauCeti.ExactK0.of zmodTwoFG) =
        TauCeti.jordanHolderCoordinate (ZMod 4) S (TauCeti.ExactK0.of M)
      rw [heq, map_zsmul, TauCeti.jordanHolderCoordinate_self (ZMod 4) zmodTwoFG, smul_eq_mul,
        mul_one])
    (AddMonoidHom.ext_int <| by
      change TauCeti.jordanHolderCoordinate (ZMod 4) zmodTwoFG
          ((1 : ℤ) • TauCeti.ExactK0.of zmodTwoFG) = 1
      rw [one_smul, TauCeti.jordanHolderCoordinate_self (ZMod 4) zmodTwoFG])

@[simp]
theorem zmodFourFGModuleK0EquivInt_zmodTwoFG :
    zmodFourFGModuleK0EquivInt (TauCeti.ExactK0.of zmodTwoFG) = 1 := by
  let _ : IsSimpleModule (ZMod 4) zmodTwoFG := instIsSimpleModuleZModTwoModFour
  change TauCeti.jordanHolderCoordinate (ZMod 4) zmodTwoFG (TauCeti.ExactK0.of zmodTwoFG) = 1
  exact TauCeti.jordanHolderCoordinate_self (ZMod 4) zmodTwoFG

@[simp]
theorem zmodFourFGModuleK0EquivInt_zmodFourFG :
    zmodFourFGModuleK0EquivInt (TauCeti.ExactK0.of zmodFourFG) = 2 := by
  rw [exactK0_zmodFour_eq_two_smul_zmodTwo, map_nsmul, zmodFourFGModuleK0EquivInt_zmodTwoFG,
    nsmul_eq_mul, mul_one]
  rfl

/-- Integer coordinate homomorphism `ℤ →+ ℤ` representing `cartanMap (ZMod 4)` under
`zmodFourProjectiveK0EquivInt` and `zmodFourFGModuleK0EquivInt`. -/
def zmodFourCartanIntCoord : ℤ →+ ℤ :=
  zmodFourFGModuleK0EquivInt.toAddMonoidHom.comp
    ((TauCeti.cartanMap (ZMod 4)).comp zmodFourProjectiveK0EquivInt.symm.toAddMonoidHom)

/-- Under `K₀(proj (ZMod 4)) ≃+ ℤ` and `G₀(mod (ZMod 4)) ≃+ ℤ`, `cartanMap (ZMod 4)` acts as
multiplication by `2` (`n ↦ 2 * n`). -/
@[simp]
theorem zmodFourCartanIntCoord_apply (n : ℤ) :
    zmodFourCartanIntCoord n = 2 * n := by
  have h1 : zmodFourCartanIntCoord 1 = 2 := by
    change zmodFourFGModuleK0EquivInt
        (TauCeti.cartanMap (ZMod 4) (zmodFourProjectiveK0EquivInt.symm 1)) = 2
    rw [zmodFourProjectiveK0EquivInt_symm_apply, TauCeti.freeClassHom_one, TauCeti.cartanMap_of]
    have hiso : (⟨(TauCeti.freeUnitObj (ZMod 4)).obj,
          (ModuleCat.isFG_iff _).mpr
            (TauCeti.finiteProjectiveModules_iff.mp (TauCeti.freeUnitObj (ZMod 4)).property).1⟩ :
          FGModuleCat (ZMod 4)) ≅ zmodFourFG :=
      (ModuleCat.isFG (ZMod 4)).isoMk (eqToIso (TauCeti.freeUnitObj_obj (ZMod 4)))
    rw [TauCeti.ExactK0.of_congr hiso, zmodFourFGModuleK0EquivInt_zmodFourFG]
  have hn : zmodFourCartanIntCoord (n • (1 : ℤ)) = n • zmodFourCartanIntCoord 1 :=
    map_zsmul zmodFourCartanIntCoord n 1
  rw [smul_eq_mul, mul_one, h1, smul_eq_mul, mul_comm] at hn
  exact hn

/-- The image of `zmodFourCartanIntCoord : ℤ →+ ℤ` is the index-`2` subgroup `2ℤ`. -/
theorem range_zmodFourCartanIntCoord_eq_zmultiples_two :
    zmodFourCartanIntCoord.range = AddSubgroup.zmultiples (2 : ℤ) := by
  ext m
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [zmodFourCartanIntCoord_apply]
    refine ⟨n, ?_⟩
    change n * 2 = 2 * n
    omega
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [zmodFourCartanIntCoord_apply]
    change 2 * n = n * 2
    omega

/-- `cartanMap (ZMod 4)` is injective because `n ↦ 2 * n` is injective on `ℤ`. -/
theorem injective_cartanMap_zmodFour :
    Function.Injective (TauCeti.cartanMap (ZMod 4)) := by
  intro x y hxy
  apply zmodFourProjectiveK0EquivInt.injective
  set m := zmodFourProjectiveK0EquivInt x
  set n := zmodFourProjectiveK0EquivInt y
  have hx : zmodFourProjectiveK0EquivInt.symm m = x :=
    zmodFourProjectiveK0EquivInt.symm_apply_apply x
  have hy : zmodFourProjectiveK0EquivInt.symm n = y :=
    zmodFourProjectiveK0EquivInt.symm_apply_apply y
  have hcoord : zmodFourCartanIntCoord m = zmodFourCartanIntCoord n := by
    change zmodFourFGModuleK0EquivInt (TauCeti.cartanMap (ZMod 4)
        (zmodFourProjectiveK0EquivInt.symm m)) =
      zmodFourFGModuleK0EquivInt (TauCeti.cartanMap (ZMod 4)
        (zmodFourProjectiveK0EquivInt.symm n))
    rw [hx, hy, hxy]
  rw [zmodFourCartanIntCoord_apply, zmodFourCartanIntCoord_apply] at hcoord
  omega

/-- The simple module class `[ZMod 2]` does not lie in the image of `cartanMap (ZMod 4)`. -/
theorem not_mem_range_cartanMap_zmodTwoFG :
    TauCeti.ExactK0.of zmodTwoFG ∉ (TauCeti.cartanMap (ZMod 4)).range := by
  rintro ⟨x, hx⟩
  set n := zmodFourProjectiveK0EquivInt x
  have hsymm : zmodFourProjectiveK0EquivInt.symm n = x :=
    zmodFourProjectiveK0EquivInt.symm_apply_apply x
  have hcoord : zmodFourCartanIntCoord n = 1 := by
    change zmodFourFGModuleK0EquivInt
      (TauCeti.cartanMap (ZMod 4) (zmodFourProjectiveK0EquivInt.symm n)) = 1
    rw [hsymm, hx, zmodFourFGModuleK0EquivInt_zmodTwoFG]
  rw [zmodFourCartanIntCoord_apply] at hcoord
  omega

/-- Over `ZMod 4`, the Cartan homomorphism `K₀(proj (ZMod 4)) →+ G₀(mod (ZMod 4))` fails to be
surjective, witnessing the necessity of finite projective dimension in Quillen's Resolution/Cartan
theorem. -/
theorem not_surjective_cartanMap_zmodFour :
    ¬ Function.Surjective (TauCeti.cartanMap (ZMod 4)) := by
  intro hsurj
  exact not_mem_range_cartanMap_zmodTwoFG (hsurj (TauCeti.ExactK0.of zmodTwoFG))

/-- As an immediate consequence of `not_mem_range_cartanMap_zmodTwoFG` and Euler-characteristic
splitting along projective resolutions, `ZMod 2` admits no finite resolution by finitely generated
projective `(ZMod 4)`-modules. -/
theorem not_admitsFiniteResolution_zmodTwoFG :
    ¬ (TauCeti.ExactStructure.abelian (ModuleCat (ZMod 4))).admitsFiniteResolution
        (TauCeti.finiteProjectiveModules (ZMod 4)) zmodTwoFG.obj := by
  intro hres
  apply not_mem_range_cartanMap_zmodTwoFG
  refine ⟨TauCeti.moduleEulerClassOf (ZMod 4) hres, ?_⟩
  rw [TauCeti.cartanMap_moduleEulerClassOf]

end ZModFourCalculation

/-! ### 4. Sharpness 1: additive functor failing conflation-exactness and roof preservation -/

section TwoTorsionFunctorSharpness

/-- The `2`-torsion `ℤ`-submodule `M[2] = ker(2 • id_M) = {x ∈ M | (2 : ℤ) • x = 0}` of a
`ℤ`-module `M`. -/
def twoTorsionSubmodule (M : Type u) [AddCommGroup M] : Submodule ℤ M :=
  LinearMap.ker ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))

@[simp]
theorem mem_twoTorsionSubmodule_iff {M : Type u} [AddCommGroup M] (x : M) :
    x ∈ twoTorsionSubmodule M ↔ (2 : ℤ) • x = 0 :=
  LinearMap.mem_ker

/-- Covariant `2`-torsion endofunctor `T₂ : ModuleCat ℤ ⥤ ModuleCat ℤ` sending `M` to its
`2`-torsion submodule `M[2]`. -/
def twoTorsionFunctor : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} ℤ where
  obj M := ModuleCat.of ℤ (twoTorsionSubmodule M)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.1, by
        rw [mem_twoTorsionSubmodule_iff, ← map_zsmul, (mem_twoTorsionSubmodule_iff x.1).mp x.2,
          map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_zsmul f.hom r x.1) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

/-- `twoTorsionFunctor` is an additive functor on `ModuleCat ℤ`. -/
instance instAdditiveTwoTorsionFunctor : (twoTorsionFunctor.{u}).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    apply Subtype.ext
    change (f + g).hom x.1 = f.hom x.1 + g.hom x.1
    simp)

/-- Because `twoTorsionFunctor` is additive, it is conflation-exact with respect to the split exact
structure on `ModuleCat ℤ`. -/
theorem isConflationExact_split_twoTorsionFunctor :
    (TauCeti.ExactStructure.split (ModuleCat.{u} ℤ)).IsConflationExact
      (TauCeti.ExactStructure.split (ModuleCat.{u} ℤ)) twoTorsionFunctor.{u} :=
  TauCeti.ExactStructure.isConflationExact_split twoTorsionFunctor.{u}

/-- `twoTorsionFunctor` is left-exact on monomorphisms: it preserves all inflations of the
canonical abelian exact structure on `ModuleCat ℤ`. -/
theorem isInflation_abelian_twoTorsionFunctor_map {M N : ModuleCat.{u} ℤ} {i : M ⟶ N}
    (hi : (TauCeti.ExactStructure.abelian (ModuleCat.{u} ℤ)).IsInflation i) :
    (TauCeti.ExactStructure.abelian (ModuleCat.{u} ℤ)).IsInflation
      (twoTorsionFunctor.{u}.map i) := by
  rw [TauCeti.ExactStructure.abelian_isInflation_iff, ModuleCat.mono_iff_injective] at hi ⊢
  intro (x : twoTorsionSubmodule M) (y : twoTorsionSubmodule M) hxy
  apply Subtype.ext
  have hval : i.hom x.1 = i.hom y.1 := congrArg Subtype.val hxy
  exact hi hval

/-- Multiplication-by-`2` endomorphism `ℤ ⟶ ℤ` in `ModuleCat ℤ`. -/
def intMulTwoHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Canonical quotient morphism `ℤ ⟶ ZMod 2` in `ModuleCat ℤ`. -/
def intModTwoQuotHom : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The composite `intMulTwoHom ≫ intModTwoQuotHom` vanishes in `ModuleCat ℤ`. -/
theorem intMulTwo_comp_intModTwoQuot :
    intMulTwoHom ≫ intModTwoQuotHom = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun n ↦ by
    let k : ℤ := n
    change ((2 * k : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul])

/-- The canonical short exact sequence `0 → ℤ →[×2] ℤ →[mod 2] ZMod 2 → 0` in `ModuleCat.{0} ℤ`. -/
def intTimesTwoShortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk intMulTwoHom intModTwoQuotHom intMulTwo_comp_intModTwoQuot

/-- `0 → ℤ →[×2] ℤ →[mod 2] ZMod 2 → 0` is a conflation of `ExactStructure.abelian (ModuleCat ℤ)`.
-/
theorem conflation_intTimesTwoShortComplex :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Conflation intTimesTwoShortComplex := by
  rw [TauCeti.ExactStructure.abelian_conflation]
  apply ModuleCat.shortComplex_shortExact
  · intro (n : ℤ)
    change (n : ZMod 2) = 0 ↔ ∃ k : ℤ, (2 : ℤ) • k = n
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
  · intro m n hmn
    let m' : ℤ := m
    let n' : ℤ := n
    have hmul : (2 : ℤ) * m' = (2 : ℤ) * n' := hmn
    have heq : m' = n' := by omega
    exact heq
  · intro (x : ZMod 2)
    refine ⟨(x.val : ℤ), ?_⟩
    change ((x.val : ℤ) : ZMod 2) = x
    simp

/-- `ℤ[2] = 0`: `twoTorsionFunctor` sends `ℤ` to a zero object in `ModuleCat ℤ`. -/
theorem isZero_twoTorsionFunctor_int :
    IsZero (twoTorsionFunctor.{0}.obj (ModuleCat.of ℤ ℤ)) := by
  let _ : Subsingleton (twoTorsionFunctor.{0}.obj (ModuleCat.of ℤ ℤ)) := by
    refine ⟨fun (x : twoTorsionSubmodule ℤ) (y : twoTorsionSubmodule ℤ) ↦ Subtype.ext ?_⟩
    let kx : ℤ := x.1
    let ky : ℤ := y.1
    have hx : (2 : ℤ) * kx = 0 := (mem_twoTorsionSubmodule_iff x.1).mp x.2
    have hy : (2 : ℤ) * ky = 0 := (mem_twoTorsionSubmodule_iff y.1).mp y.2
    have hxy : kx = ky := by omega
    exact hxy
  exact ModuleCat.isZero_of_subsingleton (twoTorsionFunctor.{0}.obj (ModuleCat.of ℤ ℤ))

/-- `(ZMod 2)[2]` is non-trivial (both `0` and `1` are `2`-torsion in `ZMod 2`). -/
theorem nontrivial_twoTorsionFunctor_zmodTwo :
    Nontrivial (twoTorsionFunctor.{0}.obj (ModuleCat.of ℤ (ZMod 2))) := by
  have h0 : (0 : ZMod 2) ∈ twoTorsionSubmodule (ZMod 2) := by
    rw [mem_twoTorsionSubmodule_iff]
    decide
  have h1 : (1 : ZMod 2) ∈ twoTorsionSubmodule (ZMod 2) := by
    rw [mem_twoTorsionSubmodule_iff]
    decide
  refine @Nontrivial.mk (twoTorsionFunctor.{0}.obj (ModuleCat.of ℤ (ZMod 2)))
    ⟨⟨(0 : ZMod 2), h0⟩, ⟨(1 : ZMod 2), h1⟩, ?_⟩
  intro heq
  have hval : (0 : ZMod 2) = (1 : ZMod 2) := congrArg Subtype.val heq
  exact absurd hval (by decide)

/-- Applying `twoTorsionFunctor` to the epimorphism `ℤ ↠ ZMod 2` yields a morphism `0 ⟶ (ZMod 2)[2]`
that is not an epimorphism in `ModuleCat ℤ`. -/
theorem not_epi_twoTorsionFunctor_map_quotient :
    ¬ Epi (twoTorsionFunctor.{0}.map intTimesTwoShortComplex.g) := by
  rw [ModuleCat.epi_iff_surjective]
  intro hsurj
  have h1 : (1 : ZMod 2) ∈ twoTorsionSubmodule (ZMod 2) := by
    rw [mem_twoTorsionSubmodule_iff]
    decide
  obtain ⟨x, hx⟩ := hsurj (⟨(1 : ZMod 2), h1⟩ : twoTorsionSubmodule (ZMod 2))
  have hx0 : x = 0 := by
    apply Subtype.ext
    let k : ℤ := x.1
    have hmem : (2 : ℤ) * k = 0 := (mem_twoTorsionSubmodule_iff x.1).mp x.2
    have hk : k = 0 := by omega
    exact hk
  rw [hx0, map_zero] at hx
  have hval : (0 : ZMod 2) = (1 : ZMod 2) := congrArg Subtype.val hx
  exact absurd hval (by decide)

/-- `twoTorsionFunctor` fails to preserve deflations of `ExactStructure.abelian (ModuleCat ℤ)`. -/
theorem not_isDeflation_abelian_twoTorsionFunctor_map_quotient :
    ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsDeflation
        (twoTorsionFunctor.{0}.map intTimesTwoShortComplex.g) := by
  rw [TauCeti.ExactStructure.abelian_isDeflation_iff]
  exact not_epi_twoTorsionFunctor_map_quotient

/-- Applying `twoTorsionFunctor` to the conflation `0 → ℤ →[×2] ℤ → ZMod 2 → 0` produces a short
complex `0 → 0 → 0 → ZMod 2 → 0` that is not a conflation in `ExactStructure.abelian`. -/
theorem not_conflation_abelian_map_intTimesTwoShortComplex :
    ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Conflation
        (intTimesTwoShortComplex.map twoTorsionFunctor.{0}) := by
  intro hconf
  have hdefl : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsDeflation
      (intTimesTwoShortComplex.map twoTorsionFunctor.{0}).g :=
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).toConflationClass.isDeflation_g hconf
  exact not_isDeflation_abelian_twoTorsionFunctor_map_quotient hdefl

/-- Despite being additive, split-conflation-exact, and inflation-preserving, `twoTorsionFunctor`
is **not** conflation-exact with respect to `ExactStructure.abelian (ModuleCat ℤ)`. -/
theorem not_isConflationExact_abelian_twoTorsionFunctor :
    ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsConflationExact
        (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)) twoTorsionFunctor.{0} := by
  intro hexact
  exact not_conflation_abelian_map_intTimesTwoShortComplex
    (hexact.map_conflation conflation_intTimesTwoShortComplex)

/-- The contravariant `QuillenRoof` `ZMod 2 ↞ ℤ ↣ ℤ` attached to the deflation `ℤ ↠ ZMod 2` in
`ExactStructure.abelian (ModuleCat ℤ)`. -/
def intModTwoDeflationRoof :
    QuillenRoof (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) :=
  QuillenRoof.ofDeflation intModTwoQuotHom
    ((TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).toConflationClass.isDeflation_g
      conflation_intTimesTwoShortComplex)

/-- Legwise application of the additive functor `twoTorsionFunctor` to `intModTwoDeflationRoof`
preserves its inflation leg yet fails to send its deflation leg to a deflation, showing that
`QuillenRoof` and `QuillenQ` are not functorial for arbitrary additive functors without
conflation-exactness. -/
theorem not_isDeflation_abelian_twoTorsionFunctor_roof_defl :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsInflation
        (twoTorsionFunctor.{0}.map intModTwoDeflationRoof.infl) ∧
      ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsDeflation
          (twoTorsionFunctor.{0}.map intModTwoDeflationRoof.defl) :=
  ⟨isInflation_abelian_twoTorsionFunctor_map intModTwoDeflationRoof.isInflation_infl,
    not_isDeflation_abelian_twoTorsionFunctor_map_quotient⟩

end TwoTorsionFunctorSharpness

/-! ### 5. Sharpness 2: hereditary additive subcategory failing extension closure -/

section ExtensionClosureSharpness

/-- Object property on `ModuleCat ℤ` selecting elementary `2`-torsion abelian groups
`{M | ∀ x : M, (2 : ℤ) • x = 0}`. -/
def elementaryTwoTorsionProp : ObjectProperty (ModuleCat.{u} ℤ) :=
  fun M ↦ ∀ x : M, (2 : ℤ) • x = 0

/-- Characterization of membership in `elementaryTwoTorsionProp`. -/
theorem elementaryTwoTorsionProp_iff (M : ModuleCat.{u} ℤ) :
    elementaryTwoTorsionProp.{u} M ↔ ∀ x : M, (2 : ℤ) • x = 0 := by
  rfl

/-- `elementaryTwoTorsionProp` holds on the zero object `PUnit` of `ModuleCat ℤ`. -/
instance instContainsZeroElementaryTwoTorsionProp :
    (elementaryTwoTorsionProp.{u}).ContainsZero where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_of_subsingleton _,
    fun _ ↦ Subsingleton.elim _ _⟩

/-- `elementaryTwoTorsionProp` is closed under subobjects (monomorphisms) in `ModuleCat ℤ`. -/
instance instIsClosedUnderSubobjectsElementaryTwoTorsionProp :
    (elementaryTwoTorsionProp.{u}).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY x := by
    have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
    apply hinj
    rw [map_zsmul, hY (f.hom x), map_zero]

/-- `elementaryTwoTorsionProp` is closed under quotients (epimorphisms) in `ModuleCat ℤ`. -/
instance instIsClosedUnderQuotientsElementaryTwoTorsionProp :
    (elementaryTwoTorsionProp.{u}).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX y := by
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp inferInstance
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← map_zsmul, hX x, map_zero]

/-- `elementaryTwoTorsionProp` is closed under isomorphisms in `ModuleCat ℤ`. -/
theorem isClosedUnderIsomorphisms_elementaryTwoTorsionProp :
    (elementaryTwoTorsionProp.{u}).IsClosedUnderIsomorphisms :=
  inferInstance

/-- `elementaryTwoTorsionProp` is closed under binary biproducts in `ModuleCat ℤ`. -/
theorem prop_biprod_elementaryTwoTorsionProp {X Y : ModuleCat.{u} ℤ}
    (hX : elementaryTwoTorsionProp.{u} X) (hY : elementaryTwoTorsionProp.{u} Y) :
    elementaryTwoTorsionProp.{u} (X ⊞ Y) := by
  have h2X : (2 : ℤ) • 𝟙 X = 0 := by
    ext x
    exact hX x
  have h2Y : (2 : ℤ) • 𝟙 Y = 0 := by
    ext y
    exact hY y
  have h2XY : (2 : ℤ) • 𝟙 (X ⊞ Y) = 0 := by
    rw [← biprod.total, smul_add]
    have hl : (2 : ℤ) • ((biprod.fst : X ⊞ Y ⟶ X) ≫ (biprod.inl : X ⟶ X ⊞ Y)) = 0 := by
      rw [← Preadditive.zsmul_comp, ← Category.comp_id (biprod.fst : X ⊞ Y ⟶ X),
        ← Preadditive.comp_zsmul, h2X, comp_zero, zero_comp]
    have hr : (2 : ℤ) • ((biprod.snd : X ⊞ Y ⟶ Y) ≫ (biprod.inr : Y ⟶ X ⊞ Y)) = 0 := by
      rw [← Preadditive.zsmul_comp, ← Category.comp_id (biprod.snd : X ⊞ Y ⟶ Y),
        ← Preadditive.comp_zsmul, h2Y, comp_zero, zero_comp]
    rw [hl, hr, add_zero]
  intro z
  have hz := congrArg (fun f : (X ⊞ Y : ModuleCat.{u} ℤ) ⟶ X ⊞ Y ↦ f.hom z) h2XY
  exact hz

/-- `elementaryTwoTorsionProp` is closed under binary products in `ModuleCat ℤ`. -/
instance instIsClosedUnderBinaryProductsElementaryTwoTorsionProp :
    (elementaryTwoTorsionProp.{u}).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod elementaryTwoTorsionProp.{u}
    fun _ _ hX hY ↦ prop_biprod_elementaryTwoTorsionProp hX hY

/-- Because `elementaryTwoTorsionProp` is closed under binary biproducts and isomorphisms, it is
extension-closed for the split exact structure on `ModuleCat ℤ`. -/
theorem isExtensionClosed_split_elementaryTwoTorsionProp :
    (TauCeti.ExactStructure.split (ModuleCat.{u} ℤ)).IsExtensionClosed
      elementaryTwoTorsionProp.{u} :=
  (TauCeti.ExactStructure.isExtensionClosed_split_iff elementaryTwoTorsionProp.{u}).mpr
    fun _ _ hX hY ↦ prop_biprod_elementaryTwoTorsionProp hX hY

/-- Multiplication-by-`2` injection `ZMod 2 ⟶ ZMod 4` in `ModuleCat ℤ`. -/
def intZModTwoToFourHom : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom
    { toFun := fun x : ZMod 2 ↦ if x = 0 then (0 : ZMod 4) else (2 : ZMod 4)
      map_add' := by decide
      map_smul' := fun r x ↦ by
        change (if r • x = (0 : ZMod 2) then (0 : ZMod 4) else 2) =
          r • (if x = (0 : ZMod 2) then (0 : ZMod 4) else 2)
        rw [zsmul_eq_mul, zsmul_eq_mul]
        have hcast : (r : ZMod 2) = zmodFourToTwoRingHom (r : ZMod 4) := by
          simp [zmodFourToTwoRingHom]
        rw [hcast]
        have hfin : ∀ (s : ZMod 4) (v : ZMod 2),
            (if zmodFourToTwoRingHom s * v = 0 then (0 : ZMod 4) else 2) =
              s * (if v = 0 then (0 : ZMod 4) else 2) := by decide
        exact hfin (r : ZMod 4) x }

/-- Modulo-`2` quotient `ZMod 4 ⟶ ZMod 2` in `ModuleCat ℤ`. -/
def intZModFourToTwoHom : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom zmodFourToTwoRingHom.toAddMonoidHom.toIntLinearMap

/-- The composite `intZModTwoToFourHom ≫ intZModFourToTwoHom` vanishes in `ModuleCat ℤ`. -/
theorem intZModTwoToFour_comp_intZModFourToTwo :
    intZModTwoToFourHom ≫ intZModFourToTwoHom = 0 := by
  ext x
  change zmodFourToTwoRingHom (if x = (0 : ZMod 2) then (0 : ZMod 4) else 2) = (0 : ZMod 2)
  revert x
  decide

/-- The short exact sequence `0 → ZMod 2 →[×2] ZMod 4 →[mod 2] ZMod 2 → 0` in `ModuleCat.{0} ℤ`. -/
def intZModTwoFourShortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk intZModTwoToFourHom intZModFourToTwoHom intZModTwoToFour_comp_intZModFourToTwo

/-- `0 → ZMod 2 →[×2] ZMod 4 →[mod 2] ZMod 2 → 0` is a conflation in
`ExactStructure.abelian (ModuleCat ℤ)`. -/
theorem conflation_intZModTwoFourShortComplex :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Conflation intZModTwoFourShortComplex := by
  rw [TauCeti.ExactStructure.abelian_conflation]
  apply ModuleCat.shortComplex_shortExact
  · intro (y : ZMod 4)
    change zmodFourToTwoRingHom y = (0 : ZMod 2) ↔
      ∃ x : ZMod 2, (if x = 0 then (0 : ZMod 4) else 2) = y
    revert y
    decide
  · intro (x₁ : ZMod 2) (x₂ : ZMod 2) h
    have hinj : ∀ a b : ZMod 2,
        (if a = 0 then (0 : ZMod 4) else 2) = (if b = 0 then (0 : ZMod 4) else 2) → a = b := by
      decide
    exact hinj x₁ x₂ h
  · intro (x : ZMod 2)
    change ∃ y : ZMod 4, zmodFourToTwoRingHom y = x
    revert x
    decide

/-- `ZMod 2` satisfies `elementaryTwoTorsionProp` in `ModuleCat ℤ`. -/
theorem elementaryTwoTorsionProp_zmodTwo :
    elementaryTwoTorsionProp.{0} (ModuleCat.of ℤ (ZMod 2)) := by
  intro (x : ZMod 2)
  change (2 : ℤ) • x = (0 : ZMod 2)
  revert x
  decide

/-- `ZMod 4` violates `elementaryTwoTorsionProp` because `(2 : ℤ) • (1 : ZMod 4) = 2 ≠ 0`. -/
theorem not_elementaryTwoTorsionProp_zmodFour :
    ¬ elementaryTwoTorsionProp.{0} (ModuleCat.of ℤ (ZMod 4)) := by
  intro h4
  have h1 : (2 : ℤ) • (1 : ZMod 4) = (0 : ZMod 4) := h4 (1 : ZMod 4)
  exact absurd h1 (by decide)

/-- Despite containing `0` and being closed under isomorphisms, subobjects, quotients, binary
biproducts, and split extensions, `elementaryTwoTorsionProp` is **not** extension-closed for
`ExactStructure.abelian (ModuleCat ℤ)`. -/
theorem not_isExtensionClosed_abelian_elementaryTwoTorsionProp :
    ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsExtensionClosed
        elementaryTwoTorsionProp.{0} := by
  intro hext
  exact not_elementaryTwoTorsionProp_zmodFour
    (hext.prop_X₂ conflation_intZModTwoFourShortComplex
      elementaryTwoTorsionProp_zmodTwo elementaryTwoTorsionProp_zmodTwo)

/-- Equivalently, `elementaryTwoTorsionProp` fails `ObjectProperty.IsClosedUnderExtensions` on
`ModuleCat ℤ`. -/
theorem not_isClosedUnderExtensions_elementaryTwoTorsionProp :
    ¬ (elementaryTwoTorsionProp.{0}).IsClosedUnderExtensions := by
  rw [← TauCeti.ExactStructure.isExtensionClosed_abelian_iff]
  exact not_isExtensionClosed_abelian_elementaryTwoTorsionProp

end ExtensionClosureSharpness

end PaperLib.Algebra.KTheory.SharpnessExamples
