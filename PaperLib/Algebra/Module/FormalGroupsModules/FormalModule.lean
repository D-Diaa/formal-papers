module

public import PaperLib.Algebra.Module.FormalGroupsModules.Endomorphism

/-!
# Formal $A$-Modules, Homomorphisms, Strict Isomorphisms, and Rational Linearization

This module develops the general algebraic theory of one-dimensional **formal $A$-modules**
(Drinfeld, Hazewinkel, Lubin–Tate, Gross–Hopkins) on `FormalGroup R` and `TauCeti.FormalGroupHom`,
building on `PaperLib.Algebra.Module.FormalGroupsModules.Endomorphism`:

1. **Formal $A$-module structures**: `PaperLib.FormalGroup.FormalModule A F`
   (`action : A →+* TauCeti.FormalGroupHom F F`, `tangent_action`), canonical `int` (`Unique`),
   `additive`, scalar restriction `comap`, and base change `map`.
2. **Morphisms and $A$-linear structures**: `PaperLib.FormalGroup.FormalModuleHom`,
   `PaperLib.FormalGroup.FormalModuleIso` (automatic inverse equivariance, `toIso`,
   `ofFormalGroupIso`), `Module A` (`tangentLinearMap`), and `Algebra A` (`tangentAlgHom`).
3. **Rigidity, rational linearization, and sharpness**: `Subsingleton`, `ofFormalGroupHom`,
   `tangentLinearMap_injective`, and `CommRing` under `[HasUniqueDiv R]`; `ofRatAlgebra` and
   unique strict `logIso` over `ℚ`-algebras; plus characteristic-$2$ and non-strictness sharpness
   results (internal concrete witnesses over `ℚ` and `Polynomial (ZMod 2)` are verified privately).

## Main definitions

- `PaperLib.FormalGroup.additiveSMulRingHom`, `PaperLib.FormalGroup.FormalModule`,
  `PaperLib.FormalGroup.FormalModule.int`, `PaperLib.FormalGroup.FormalModule.additive`,
  `PaperLib.FormalGroup.FormalModule.comap`, `PaperLib.FormalGroup.FormalModule.map`
- `PaperLib.FormalGroup.FormalModuleHom`, `PaperLib.FormalGroup.FormalModuleIso`,
  `PaperLib.FormalGroup.FormalModuleIso.IsStrict`, `PaperLib.FormalGroup.FormalModuleHom.id`,
  `PaperLib.FormalGroup.FormalModuleHom.comp`, `PaperLib.FormalGroup.FormalModuleHom.tangent`,
  `PaperLib.FormalGroup.FormalModuleHom.actionHom`, `PaperLib.FormalGroup.FormalModuleHom.toIso`
- `PaperLib.FormalGroup.FormalModule.conjEndRingEquiv`,
  `PaperLib.FormalGroup.FormalModule.ofFormalGroupIso`,
  `PaperLib.FormalGroup.FormalModule.isoOfFormalGroupIso`
- `PaperLib.FormalGroup.FormalModuleHom.tangentLinearMap`,
  `PaperLib.FormalGroup.FormalModuleHom.tangentAlgHom`,
  `PaperLib.FormalGroup.FormalModuleHom.ofFormalGroupHom`,
  `PaperLib.FormalGroup.FormalModuleHom.toFormalGroupHomAddEquiv`,
  `PaperLib.FormalGroup.FormalModuleHom.toFormalGroupEndRingEquiv`
- `PaperLib.FormalGroup.FormalModule.ofRatAlgebra`, `PaperLib.FormalGroup.FormalModule.logIso`

## Main results

- `PaperLib.FormalGroup.FormalModule.instUniqueInt`, `PaperLib.FormalGroup.FormalModule.map_id`,
  `PaperLib.FormalGroup.FormalModule.map_comp`
- `PaperLib.FormalGroup.FormalModuleIso.isUnit_tangent`,
  `PaperLib.FormalGroup.FormalModuleIso.invHom_map_action`,
  `PaperLib.FormalGroup.FormalModuleHom.exists_toHom_eq_iff_isUnit_tangent`,
  `PaperLib.FormalGroup.FormalModuleHom.isUnit_iff_isUnit_tangent`
- `PaperLib.FormalGroup.FormalModuleHom.instAddCommGroup`,
  `PaperLib.FormalGroup.FormalModuleHom.instModule`,
  `PaperLib.FormalGroup.FormalModuleHom.instRing`,
  `PaperLib.FormalGroup.FormalModuleHom.instAlgebra`
- `PaperLib.FormalGroup.FormalModule.instSubsingleton`,
  `PaperLib.FormalGroup.FormalModuleHom.toFormalGroupHom_bijective`,
  `PaperLib.FormalGroup.FormalModuleHom.tangentLinearMap_injective`,
  `PaperLib.FormalGroup.FormalModuleHom.instCommRing`
- `PaperLib.FormalGroup.FormalModule.ofRatAlgebra_action_toPowerSeries`,
  `PaperLib.FormalGroup.FormalModule.instUniqueOfRatAlgebra`,
  `PaperLib.FormalGroup.FormalModule.eq_logIso`
- `PaperLib.FormalGroup.FormalModuleHom.exists_formalGroupHom_not_equivariant_poly_zmod_two`,
  `PaperLib.FormalGroup.FormalModuleIso.exists_not_isStrict`

## References

- V. G. Drinfeld, *Elliptic modules*, Mathematics of the USSR-Sbornik 23 (1974), no. 4, 561–592,
  DOI 10.1070/sm1974v023n04abeh001731.
- M. Hazewinkel, *Formal Groups and Applications*, 2nd ed., AMS Chelsea Publishing, 2012,
  ISBN 978-0-8218-5349-8, DOI 10.1090/chel/375.
- J. Lubin and J. Tate, *Formal Complex Multiplication in Local Fields*, Annals of Mathematics
  81 (1965), no. 2, 380–387, DOI 10.2307/1970622.
- A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, 1968,
  ISBN 3-540-04244-X, DOI 10.1007/bfb0074373.
- M. Strauch, *Deformation spaces of one-dimensional formal modules and their cohomology*,
  Advances in Mathematics 217 (2008), no. 3, 889–951, DOI 10.1016/j.aim.2007.07.005.
-/

public section

open MvPowerSeries
open scoped PaperLib.FormalGroupHom

namespace PaperLib.FormalGroup

open _root_.FormalGroup (𝔾ₐ 𝔾ₐ_toPowerSeries 𝔾ₘ)

/-! ### 1. Formal $A$-module structures on commutative formal group laws -/

/-- Scalar multiplication `c ↦ c • X` as a ring homomorphism into `TauCeti.FormalGroupHom 𝔾ₐ 𝔾ₐ`. -/
@[expose] noncomputable def additiveSMulRingHom (R : Type*) [CommRing R] :
    R →+* TauCeti.FormalGroupHom (𝔾ₐ (R := R)) 𝔾ₐ where
  toFun := additiveSMulHom
  map_one' := by ext1; simp
  map_mul' a b := by
    ext1
    have hb : PowerSeries.HasSubst (b • PowerSeries.X : PowerSeries R) :=
      (additiveSMulHom b).hasSubst
    simp [PowerSeries.subst_smul hb, PowerSeries.subst_X hb, mul_smul]
  map_zero' := by ext1; simp
  map_add' a b := by
    ext1
    have hp : MvPowerSeries.HasSubst ![a • PowerSeries.X, b • PowerSeries.X] :=
      PowerSeries.hasSubst_pair (additiveSMulHom a).zero_constantCoeff
        (additiveSMulHom b).zero_constantCoeff
    simp [MvPowerSeries.subst_add hp, MvPowerSeries.subst_X hp, add_smul]

/-- Evaluation of `additiveSMulRingHom R` at `c` gives `additiveSMulHom c`. -/
@[simp, grind =] theorem additiveSMulRingHom_apply {R : Type*} [CommRing R] (c : R) :
    additiveSMulRingHom R c = additiveSMulHom c := rfl

/-- A **formal $A$-module structure** on a commutative one-dimensional formal group law
`F : FormalGroup R` over a commutative `A`-algebra `R` consists of a ring homomorphism
`action : A →+* TauCeti.FormalGroupHom F F` whose induced action on the tangent space at the origin
agrees with `algebraMap A R`. -/
@[ext]
structure FormalModule (A : Type*) [CommRing A] {R : Type*} [CommRing R] [Algebra A R]
    (F : FormalGroup R) [F.IsComm] where
  /-- The ring homomorphism assigning to each scalar `a : A` its formal endomorphism `[a]_F`. -/
  action : A →+* TauCeti.FormalGroupHom F F
  /-- Compatibility of the formal `A`-action with `algebraMap A R` on the tangent space. -/
  tangent_action : ∀ a : A, PaperLib.FormalGroupHom.tangent (action a) = algebraMap A R a

attribute [simp, grind =] FormalModule.tangent_action

namespace FormalModule

section Basic

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R} [F.IsComm]
  (M : FormalModule A F)

/-- The scalar `0 : A` acts by the zero endomorphism of `F`. -/
@[simp, grind =] theorem action_zero : M.action 0 = 0 := map_zero M.action

/-- The scalar `1 : A` acts by the identity endomorphism of `F`. -/
@[simp, grind =] theorem action_one : M.action 1 = 1 := map_one M.action

/-- Addition in `A` maps to formal addition of endomorphisms of `F`. -/
@[simp, grind =] theorem action_add (a b : A) :
    M.action (a + b) = M.action a + M.action b := map_add M.action a b

/-- Negation in `A` maps to formal negation of endomorphisms of `F`. -/
@[simp, grind =] theorem action_neg (a : A) : M.action (-a) = -M.action a := map_neg M.action a

/-- Subtraction in `A` maps to formal subtraction of endomorphisms of `F`. -/
@[simp, grind =] theorem action_sub (a b : A) :
    M.action (a - b) = M.action a - M.action b := map_sub M.action a b

/-- Multiplication in `A` maps to composition of endomorphisms of `F`. -/
@[simp, grind =] theorem action_mul (a b : A) :
    M.action (a * b) = M.action a * M.action b := map_mul M.action a b

/-- Powers in `A` map to iterated composition of endomorphisms of `F`. -/
@[simp, grind =] theorem action_pow (a : A) (n : ℕ) :
    M.action (a ^ n) = M.action a ^ n := map_pow M.action a n

/-- Natural-number casts in `A` act by `F.nsmulHom`. -/
@[grind =] theorem action_natCast (n : ℕ) :
    M.action n = F.nsmulHom n := map_natCast M.action n

/-- Integer casts in `A` act by `F.zsmulHom`. -/
@[grind =] theorem action_intCast (z : ℤ) :
    M.action z = F.zsmulHom z := map_intCast M.action z

/-- Composing `M.action` with `PaperLib.FormalGroupHom.tangentRingHom` recovers `algebraMap A R`. -/
@[simp, grind =] theorem tangentRingHom_comp_action :
    PaperLib.FormalGroupHom.tangentRingHom.comp M.action = algebraMap A R :=
  RingHom.ext M.tangent_action

/-- Scalar formal endomorphisms of a formal `A`-module commute under composition. -/
theorem action_comp_comm (a b : A) :
    (M.action a).comp (M.action b) = (M.action b).comp (M.action a) := by
  rw [← PaperLib.FormalGroupHom.mul_def, ← PaperLib.FormalGroupHom.mul_def,
    ← action_mul, ← action_mul, mul_comm]

end Basic

section CanonicalAndBaseChange

/-- The canonical formal `ℤ`-module structure on any commutative formal group law `F`. -/
@[expose] noncomputable def int {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] :
    FormalModule ℤ F := ⟨Int.castRingHom (TauCeti.FormalGroupHom F F), fun z ↦ by simp⟩

/-- The canonical formal `ℤ`-module action sends `z : ℤ` to `F.zsmulHom z`. -/
@[simp, grind =] theorem int_action {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (z : ℤ) : (int F).action z = F.zsmulHom z := rfl

/-- `PaperLib.FormalGroup.FormalModule.int F` is the unique formal `ℤ`-module structure on `F`. -/
noncomputable instance instUniqueInt {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm] :
    Unique (FormalModule ℤ F) :=
  ⟨⟨int F⟩, fun M ↦ FormalModule.ext (RingHom.eq_intCast' M.action)⟩

/-- The canonical formal `A`-module structure `a ↦ algebraMap A R a • X` on `𝔾ₐ`. -/
@[expose] noncomputable def additive (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] :
    FormalModule A (𝔾ₐ (R := R)) := ⟨(additiveSMulRingHom R).comp (algebraMap A R), fun a ↦ by simp⟩

/-- The additive formal `A`-module action sends `a` to `additiveSMulHom (algebraMap A R a)`. -/
@[simp, grind =] theorem additive_action (A R : Type*) [CommRing A] [CommRing R] [Algebra A R]
    (a : A) : (additive A R).action a = additiveSMulHom (algebraMap A R a) := rfl

/-- Restriction of scalars of a formal `A`-module along `A₀ → A` in `[IsScalarTower A₀ A R]`. -/
@[expose] noncomputable def comap (A₀ : Type*) [CommRing A₀] {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A₀ A] [Algebra A R] [Algebra A₀ R] [IsScalarTower A₀ A R]
    {F : FormalGroup R} [F.IsComm] (M : FormalModule A F) : FormalModule A₀ F :=
  ⟨M.action.comp (algebraMap A₀ A), fun a₀ ↦ by simp [← IsScalarTower.algebraMap_apply A₀ A R]⟩

/-- Scalar action of `M.comap A₀` agrees with `M.action ∘ algebraMap A₀ A`. -/
@[simp, grind =] theorem comap_action (A₀ : Type*) [CommRing A₀] {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A₀ A] [Algebra A R] [Algebra A₀ R] [IsScalarTower A₀ A R]
    {F : FormalGroup R} [F.IsComm] (M : FormalModule A F) (a₀ : A₀) :
    (M.comap A₀).action a₀ = M.action (algebraMap A₀ A a₀) := rfl

/-- Base change of a formal `A`-module structure along an `A`-algebra map `φ : R →ₐ[A] S`. -/
@[expose] noncomputable def map {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) (φ : R →ₐ[A] S) : FormalModule A (F.map (φ : R →+* S)) where
  action := (PaperLib.FormalGroupHom.endMapRingHom (φ : R →+* S)).comp M.action
  tangent_action a := by
    rw [RingHom.comp_apply, PaperLib.FormalGroupHom.endMapRingHom_apply,
      PaperLib.FormalGroupHom.tangent_map, M.tangent_action]
    exact φ.commutes a

/-- Base change of `M` acts on `a : A` by applying `FormalGroupHom.map φ` to `M.action a`. -/
@[simp, grind =] theorem map_action {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) (φ : R →ₐ[A] S) (a : A) :
    (M.map φ).action a = (M.action a).map (φ : R →+* S) := rfl

/-- Base change along `AlgHom.id A R` acts as the identity on `FormalModule A F`. -/
@[simp] theorem map_id {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F : FormalGroup R} [F.IsComm] (M : FormalModule A F) :
    (M.map (AlgHom.id A R) : FormalModule A F) = M := by
  ext a : 2; exact TauCeti.FormalGroupHom.map_ringHomId (M.action a)

/-- Successive base changes of a formal `A`-module agree with base change along `ψ.comp φ`. -/
@[simp] theorem map_comp {A R S T : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    [Algebra A R] [Algebra A S] [Algebra A T] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) (φ : R →ₐ[A] S) (ψ : S →ₐ[A] T) :
    ((M.map φ).map ψ : FormalModule A (F.map (↑(ψ.comp φ) : R →+* T))) = M.map (ψ.comp φ) := by
  ext a : 2; exact TauCeti.FormalGroupHom.map_map (M.action a) (φ : R →+* S) (ψ : S →+* T)

end CanonicalAndBaseChange

end FormalModule

/-! ### 2. Homomorphisms, strict isomorphisms, and $A$-module / $A$-algebra structures -/

/-- A **homomorphism of formal $A$-modules** from `M` to `N` is a formal group homomorphism
`f : F → G` satisfying `f ∘ [a]_M = [a]_N ∘ f` for all `a : A`. -/
@[ext]
structure FormalModuleHom {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F G : FormalGroup R} [F.IsComm] [G.IsComm]
    (M : FormalModule A F) (N : FormalModule A G) where
  /-- The underlying homomorphism of formal group laws. -/
  toFormalGroupHom : TauCeti.FormalGroupHom F G
  /-- Equivariance with respect to the formal `A`-actions on `M` and `N`. -/
  map_action : ∀ a : A, toFormalGroupHom.comp (M.action a) = (N.action a).comp toFormalGroupHom

/-- An **isomorphism of formal $A$-modules** from `M` to `N` is an isomorphism of formal group laws
whose forward map is `A`-equivariant; its inverse is automatically `A`-equivariant. -/
@[ext]
structure FormalModuleIso {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F G : FormalGroup R} [F.IsComm] [G.IsComm]
    (M : FormalModule A F) (N : FormalModule A G) where
  /-- The underlying isomorphism of formal group laws. -/
  toFormalGroupIso : TauCeti.FormalGroupIso F G
  /-- Equivariance of the forward homomorphism with respect to the formal `A`-actions. -/
  map_action : ∀ a : A,
    toFormalGroupIso.toHom.comp (M.action a) = (N.action a).comp toFormalGroupIso.toHom

namespace FormalModuleHom

section Category

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G H K : FormalGroup R} [F.IsComm] [G.IsComm] [H.IsComm] [K.IsComm]
  {M : FormalModule A F} {N : FormalModule A G} {P : FormalModule A H} {Q : FormalModule A K}

/-- Forgetful injectivity from `FormalModuleHom M N` to `TauCeti.FormalGroupHom F G`. -/
theorem toFormalGroupHom_injective :
    Function.Injective (toFormalGroupHom : FormalModuleHom M N → TauCeti.FormalGroupHom F G) :=
  fun _ _ h ↦ FormalModuleHom.ext h

/-- The identity homomorphism of a formal `A`-module `M`. -/
@[expose] noncomputable def id (M : FormalModule A F) : FormalModuleHom M M :=
  ⟨TauCeti.FormalGroupHom.id F, fun _ ↦ by simp⟩

/-- The underlying formal group homomorphism of `FormalModuleHom.id M` is `FormalGroupHom.id F`. -/
@[simp, grind =] theorem id_toFormalGroupHom (M : FormalModule A F) :
    (id M).toFormalGroupHom = TauCeti.FormalGroupHom.id F := rfl

/-- Composition of homomorphisms of formal `A`-modules. -/
@[expose] noncomputable def comp (g : FormalModuleHom N P) (f : FormalModuleHom M N) :
    FormalModuleHom M P :=
  ⟨g.toFormalGroupHom.comp f.toFormalGroupHom, fun a ↦ by
    rw [TauCeti.FormalGroupHom.comp_assoc, f.map_action a, ← TauCeti.FormalGroupHom.comp_assoc,
      g.map_action a, TauCeti.FormalGroupHom.comp_assoc]⟩

/-- The underlying formal group homomorphism of `g.comp f` is `g.toFormalGroupHom.comp f`. -/
@[simp, grind =] theorem comp_toFormalGroupHom (g : FormalModuleHom N P) (f : FormalModuleHom M N) :
    (g.comp f).toFormalGroupHom = g.toFormalGroupHom.comp f.toFormalGroupHom := rfl

/-- Left identity law for composition of formal `A`-module homomorphisms. -/
@[simp] theorem id_comp (f : FormalModuleHom M N) : (id N).comp f = f :=
  FormalModuleHom.ext (by simp)

/-- Right identity law for composition of formal `A`-module homomorphisms. -/
@[simp] theorem comp_id (f : FormalModuleHom M N) : f.comp (id M) = f :=
  FormalModuleHom.ext (by simp)

/-- Associativity of composition of formal `A`-module homomorphisms. -/
theorem comp_assoc (h : FormalModuleHom P Q) (g : FormalModuleHom N P) (f : FormalModuleHom M N) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  FormalModuleHom.ext (TauCeti.FormalGroupHom.comp_assoc _ _ _)

/-- The tangent scalar `f'(0) ∈ R` of a formal `A`-module homomorphism `f`. -/
@[expose] noncomputable def tangent (f : FormalModuleHom M N) : R :=
  PaperLib.FormalGroupHom.tangent f.toFormalGroupHom

/-- Unfold `FormalModuleHom.tangent` in terms of `PaperLib.FormalGroupHom.tangent`. -/
theorem tangent_def (f : FormalModuleHom M N) :
    f.tangent = PaperLib.FormalGroupHom.tangent f.toFormalGroupHom := rfl

/-- The tangent scalar of `FormalModuleHom.id M` is `1`. -/
@[simp, grind =] theorem tangent_id (M : FormalModule A F) : (id M).tangent = 1 := by
  simp [tangent_def]

/-- Tangent scalars multiply under composition of formal `A`-module homomorphisms. -/
@[simp, grind =] theorem tangent_comp (g : FormalModuleHom N P) (f : FormalModuleHom M N) :
    (g.comp f).tangent = g.tangent * f.tangent := by simp [tangent_def]

/-- Scalar formal endomorphisms `[a]_M` viewed as endomorphisms in `FormalModuleHom M M`. -/
@[expose] noncomputable def actionHom (M : FormalModule A F) (a : A) : FormalModuleHom M M :=
  ⟨M.action a, fun b ↦ M.action_comp_comm a b⟩

/-- The underlying formal group homomorphism of `actionHom M a` is `M.action a`. -/
@[simp, grind =] theorem actionHom_toFormalGroupHom (M : FormalModule A F) (a : A) :
    (actionHom M a).toFormalGroupHom = M.action a := rfl

/-- The tangent scalar of `actionHom M a` is `algebraMap A R a`. -/
@[simp, grind =] theorem tangent_actionHom (M : FormalModule A F) (a : A) :
    (actionHom M a).tangent = algebraMap A R a := M.tangent_action a

end Category

end FormalModuleHom

namespace FormalModuleIso

section Basic

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G H K : FormalGroup R} [F.IsComm] [G.IsComm] [H.IsComm] [K.IsComm]
  {M : FormalModule A F} {N : FormalModule A G} {P : FormalModule A H} {Q : FormalModule A K}

/-- Forgetful injectivity from `FormalModuleIso M N` to `TauCeti.FormalGroupIso F G`. -/
theorem toFormalGroupIso_injective :
    Function.Injective (toFormalGroupIso : FormalModuleIso M N → TauCeti.FormalGroupIso F G) :=
  fun _ _ h ↦ FormalModuleIso.ext h

/-- A formal `A`-module isomorphism is **strict** if its underlying `FormalGroupIso` is strict. -/
abbrev IsStrict (e : FormalModuleIso M N) : Prop := e.toFormalGroupIso.IsStrict

/-- Logical characterization of `FormalModuleIso.IsStrict` via the underlying formal group
isomorphism. -/
theorem isStrict_iff (e : FormalModuleIso M N) :
    e.IsStrict ↔ e.toFormalGroupIso.IsStrict := Iff.rfl

/-- Forward formal `A`-module homomorphism of an isomorphism. -/
@[expose] noncomputable def toHom (e : FormalModuleIso M N) : FormalModuleHom M N :=
  ⟨e.toFormalGroupIso.toHom, e.map_action⟩

/-- The underlying formal group homomorphism of `e.toHom` is `e.toFormalGroupIso.toHom`. -/
@[simp, grind =] theorem toHom_toFormalGroupHom (e : FormalModuleIso M N) :
    e.toHom.toFormalGroupHom = e.toFormalGroupIso.toHom := rfl

/-- The forward homomorphism of a `FormalModuleIso` has invertible tangent scalar in `R`. -/
theorem isUnit_tangent (e : FormalModuleIso M N) : IsUnit e.toHom.tangent := by
  rw [FormalModuleHom.tangent_def, PaperLib.FormalGroupHom.tangent_def, toHom_toFormalGroupHom]
  exact e.toFormalGroupIso.isUnit_coeff_one

/-- The inverse formal group homomorphism of a formal `A`-module isomorphism automatically
intertwines the formal `A`-actions. -/
theorem invHom_map_action (e : FormalModuleIso M N) (a : A) :
    e.toFormalGroupIso.invHom.comp (N.action a) =
      (M.action a).comp e.toFormalGroupIso.invHom := by
  calc
    e.toFormalGroupIso.invHom.comp (N.action a)
        = (e.toFormalGroupIso.invHom.comp ((N.action a).comp e.toFormalGroupIso.toHom)).comp
            e.toFormalGroupIso.invHom := by
          rw [TauCeti.FormalGroupHom.comp_assoc, TauCeti.FormalGroupHom.comp_assoc,
            e.toFormalGroupIso.toHom_comp_invHom, TauCeti.FormalGroupHom.comp_id]
    _ = (e.toFormalGroupIso.invHom.comp (e.toFormalGroupIso.toHom.comp (M.action a))).comp
            e.toFormalGroupIso.invHom := by rw [e.map_action a]
    _ = (M.action a).comp e.toFormalGroupIso.invHom := by
          rw [← TauCeti.FormalGroupHom.comp_assoc e.toFormalGroupIso.invHom,
            e.toFormalGroupIso.invHom_comp_toHom, TauCeti.FormalGroupHom.id_comp]

/-- Inverse formal `A`-module homomorphism of an isomorphism. -/
@[expose] noncomputable def invHom (e : FormalModuleIso M N) : FormalModuleHom N M :=
  ⟨e.toFormalGroupIso.invHom, e.invHom_map_action⟩

/-- The underlying formal group homomorphism of `e.invHom` is `e.toFormalGroupIso.invHom`. -/
@[simp, grind =] theorem invHom_toFormalGroupHom (e : FormalModuleIso M N) :
    e.invHom.toFormalGroupHom = e.toFormalGroupIso.invHom := rfl

/-- Right inverse identity `e.toHom.comp e.invHom = id N`. -/
@[simp] theorem toHom_comp_invHom (e : FormalModuleIso M N) :
    e.toHom.comp e.invHom = FormalModuleHom.id N := FormalModuleHom.ext (by simp)

/-- Left inverse identity `e.invHom.comp e.toHom = id M`. -/
@[simp] theorem invHom_comp_toHom (e : FormalModuleIso M N) :
    e.invHom.comp e.toHom = FormalModuleHom.id M := FormalModuleHom.ext (by simp)

/-- Identity isomorphism of a formal `A`-module. -/
@[expose] noncomputable def refl (M : FormalModule A F) : FormalModuleIso M M :=
  ⟨TauCeti.FormalGroupIso.refl F, fun _ ↦ by simp⟩

/-- The underlying formal group isomorphism of `refl M` is `FormalGroupIso.refl F`. -/
@[simp, grind =] theorem refl_toFormalGroupIso (M : FormalModule A F) :
    (refl M).toFormalGroupIso = TauCeti.FormalGroupIso.refl F := rfl

/-- The forward homomorphism of `refl M` is `FormalModuleHom.id M`. -/
@[simp] theorem refl_toHom (M : FormalModule A F) : (refl M).toHom = FormalModuleHom.id M :=
  FormalModuleHom.ext (by simp)

/-- The identity isomorphism of a formal `A`-module is strict. -/
instance instIsStrictRefl (M : FormalModule A F) : (refl M).IsStrict :=
  inferInstanceAs (TauCeti.FormalGroupIso.refl F).IsStrict

/-- Symmetry of formal `A`-module isomorphisms. -/
@[expose] noncomputable def symm (e : FormalModuleIso M N) : FormalModuleIso N M :=
  ⟨e.toFormalGroupIso.symm, fun a ↦ by simpa using e.invHom_map_action a⟩

/-- The underlying formal group isomorphism of `e.symm` is `e.toFormalGroupIso.symm`. -/
@[simp, grind =] theorem symm_toFormalGroupIso (e : FormalModuleIso M N) :
    e.symm.toFormalGroupIso = e.toFormalGroupIso.symm := rfl

/-- The forward homomorphism of `e.symm` is `e.invHom`. -/
@[simp] theorem symm_toHom (e : FormalModuleIso M N) : e.symm.toHom = e.invHom :=
  FormalModuleHom.ext (by simp)

/-- The inverse homomorphism of `e.symm` is `e.toHom`. -/
@[simp] theorem symm_invHom (e : FormalModuleIso M N) : e.symm.invHom = e.toHom :=
  FormalModuleHom.ext (by simp)

/-- Symmetry of formal `A`-module isomorphisms is involutive. -/
@[simp] theorem symm_symm (e : FormalModuleIso M N) : e.symm.symm = e :=
  FormalModuleIso.ext (by simp)

/-- The inverse of a strict formal `A`-module isomorphism is strict. -/
instance instIsStrictSymm (e : FormalModuleIso M N) [e.IsStrict] : e.symm.IsStrict :=
  inferInstanceAs e.toFormalGroupIso.symm.IsStrict

/-- Diagrammatic composition of formal `A`-module isomorphisms (`e₁` followed by `e₂`). -/
@[expose] noncomputable def trans (e₁ : FormalModuleIso M N) (e₂ : FormalModuleIso N P) :
    FormalModuleIso M P :=
  ⟨e₁.toFormalGroupIso.trans e₂.toFormalGroupIso,
    fun a ↦ by simpa using (e₂.toHom.comp e₁.toHom).map_action a⟩

/-- The underlying formal group isomorphism of `e₁.trans e₂` is the composite isomorphism. -/
@[simp, grind =] theorem trans_toFormalGroupIso (e₁ : FormalModuleIso M N)
    (e₂ : FormalModuleIso N P) :
    (e₁.trans e₂).toFormalGroupIso = e₁.toFormalGroupIso.trans e₂.toFormalGroupIso := rfl

/-- The forward homomorphism of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
@[simp] theorem trans_toHom (e₁ : FormalModuleIso M N) (e₂ : FormalModuleIso N P) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := FormalModuleHom.ext (by simp)

/-- The inverse homomorphism of `e₁.trans e₂` is `e₁.invHom.comp e₂.invHom`. -/
@[simp] theorem trans_invHom (e₁ : FormalModuleIso M N) (e₂ : FormalModuleIso N P) :
    (e₁.trans e₂).invHom = e₁.invHom.comp e₂.invHom := FormalModuleHom.ext (by simp)

/-- Left identity law for `FormalModuleIso.trans`. -/
@[simp] theorem refl_trans (e : FormalModuleIso M N) : (refl M).trans e = e :=
  FormalModuleIso.ext (by simp)

/-- Right identity law for `FormalModuleIso.trans`. -/
@[simp] theorem trans_refl (e : FormalModuleIso M N) : e.trans (refl N) = e :=
  FormalModuleIso.ext (by simp)

/-- Composing a formal `A`-module isomorphism with its inverse yields `refl M`. -/
@[simp] theorem self_trans_symm (e : FormalModuleIso M N) : e.trans e.symm = refl M :=
  FormalModuleIso.ext (by simp)

/-- Composing the inverse of a formal `A`-module isomorphism with itself yields `refl N`. -/
@[simp] theorem symm_trans_self (e : FormalModuleIso M N) : e.symm.trans e = refl N :=
  FormalModuleIso.ext (by simp)

/-- Associativity of composition of formal `A`-module isomorphisms. -/
theorem trans_assoc (e₁ : FormalModuleIso M N) (e₂ : FormalModuleIso N P)
    (e₃ : FormalModuleIso P Q) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  FormalModuleIso.ext (TauCeti.FormalGroupIso.trans_assoc _ _ _)

/-- The composite of two strict formal `A`-module isomorphisms is strict. -/
instance instIsStrictTrans (e₁ : FormalModuleIso M N) (e₂ : FormalModuleIso N P)
    [e₁.IsStrict] [e₂.IsStrict] : (e₁.trans e₂).IsStrict :=
  inferInstanceAs (e₁.toFormalGroupIso.trans e₂.toFormalGroupIso).IsStrict

end Basic

end FormalModuleIso

namespace FormalModuleHom

/-- A `FormalModuleHom` whose tangent scalar is a unit in `R` upgrades to `FormalModuleIso`. -/
@[expose] noncomputable def toIso {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}
    (f : FormalModuleHom M N) (hf : IsUnit f.tangent) : FormalModuleIso M N :=
  ⟨f.toFormalGroupHom.toIso (by rwa [← PaperLib.FormalGroupHom.tangent_def, ← tangent_def]),
    fun a ↦ by simpa using f.map_action a⟩

/-- The underlying formal group isomorphism of `f.toIso hf` is `f.toFormalGroupHom.toIso`. -/
@[simp, grind =] theorem toIso_toFormalGroupIso {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F}
    {N : FormalModule A G} (f : FormalModuleHom M N) (hf : IsUnit f.tangent) :
    (f.toIso hf).toFormalGroupIso = f.toFormalGroupHom.toIso
      (by rwa [← PaperLib.FormalGroupHom.tangent_def, ← tangent_def]) := rfl

/-- The forward homomorphism of `f.toIso hf` recovers `f`. -/
@[simp] theorem toIso_toHom {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}
    (f : FormalModuleHom M N) (hf : IsUnit f.tangent) : (f.toIso hf).toHom = f :=
  FormalModuleHom.ext (by simp)

/-- A `FormalModuleHom` extends to a `FormalModuleIso` iff its tangent scalar is a unit in `R`. -/
theorem exists_toHom_eq_iff_isUnit_tangent {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}
    (f : FormalModuleHom M N) : (∃ e : FormalModuleIso M N, e.toHom = f) ↔ IsUnit f.tangent :=
  ⟨fun ⟨e, he⟩ ↦ he ▸ e.isUnit_tangent, fun hf ↦ ⟨f.toIso hf, f.toIso_toHom hf⟩⟩

end FormalModuleHom

namespace FormalModule

section Transport

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm]

/-- Conjugation of endomorphisms of `F` by `e : F ≅ G`, bundled as a ring isomorphism. -/
@[expose] noncomputable def conjEndRingEquiv (e : TauCeti.FormalGroupIso F G) :
    TauCeti.FormalGroupHom F F ≃+* TauCeti.FormalGroupHom G G where
  toFun φ := (e.toHom.comp φ).comp e.invHom
  invFun ψ := (e.invHom.comp ψ).comp e.toHom
  left_inv φ := by
    simp [TauCeti.FormalGroupHom.comp_assoc, ← TauCeti.FormalGroupHom.comp_assoc e.invHom]
  right_inv ψ := by
    simp [TauCeti.FormalGroupHom.comp_assoc, ← TauCeti.FormalGroupHom.comp_assoc e.toHom]
  map_mul' φ₁ φ₂ := by
    simp only [PaperLib.FormalGroupHom.mul_def]
    have hmid : φ₁.comp φ₂ = (φ₁.comp e.invHom).comp (e.toHom.comp φ₂) := by
      rw [TauCeti.FormalGroupHom.comp_assoc, ← TauCeti.FormalGroupHom.comp_assoc e.invHom,
        e.invHom_comp_toHom, TauCeti.FormalGroupHom.id_comp]
    rw [hmid]
    simp [TauCeti.FormalGroupHom.comp_assoc]
  map_add' φ₁ φ₂ := by rw [PaperLib.FormalGroupHom.comp_add, PaperLib.FormalGroupHom.add_comp]

/-- Forward evaluation of `conjEndRingEquiv e` conjugates by `e.toHom` and `e.invHom`. -/
@[simp, grind =] theorem conjEndRingEquiv_apply (e : TauCeti.FormalGroupIso F G)
    (φ : TauCeti.FormalGroupHom F F) : conjEndRingEquiv e φ = (e.toHom.comp φ).comp e.invHom := rfl

/-- Inverse evaluation of `conjEndRingEquiv e` conjugates by `e.invHom` and `e.toHom`. -/
@[simp, grind =] theorem conjEndRingEquiv_symm_apply (e : TauCeti.FormalGroupIso F G)
    (ψ : TauCeti.FormalGroupHom G G) :
    (conjEndRingEquiv e).symm ψ = (e.invHom.comp ψ).comp e.toHom := rfl

/-- Conjugating an endomorphism by a formal group isomorphism preserves its tangent scalar. -/
theorem tangent_conjEndRingEquiv (e : TauCeti.FormalGroupIso F G)
    (φ : TauCeti.FormalGroupHom F F) :
    PaperLib.FormalGroupHom.tangent (conjEndRingEquiv e φ) =
      PaperLib.FormalGroupHom.tangent φ := by
  have h1 :
      PaperLib.FormalGroupHom.tangent e.toHom * PaperLib.FormalGroupHom.tangent e.invHom = 1 := by
    simpa only [PaperLib.FormalGroupHom.tangent_comp, PaperLib.FormalGroupHom.tangent_id] using
      congrArg PaperLib.FormalGroupHom.tangent e.toHom_comp_invHom
  calc
    PaperLib.FormalGroupHom.tangent (conjEndRingEquiv e φ) =
        PaperLib.FormalGroupHom.tangent e.toHom * PaperLib.FormalGroupHom.tangent φ *
          PaperLib.FormalGroupHom.tangent e.invHom := by simp
    _ = (PaperLib.FormalGroupHom.tangent e.toHom * PaperLib.FormalGroupHom.tangent e.invHom) *
          PaperLib.FormalGroupHom.tangent φ := by ring
    _ = PaperLib.FormalGroupHom.tangent φ := by rw [h1, one_mul]

/-- Transport `M : FormalModule A F` along `e : F ≅ G` via `[a]_M ↦ e ∘ [a]_M ∘ e⁻¹`. -/
@[expose] noncomputable def ofFormalGroupIso (M : FormalModule A F)
    (e : TauCeti.FormalGroupIso F G) : FormalModule A G where
  action := (conjEndRingEquiv e).toRingHom.comp M.action
  tangent_action a := by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      tangent_conjEndRingEquiv, M.tangent_action]

/-- The transported action of `M.ofFormalGroupIso e` is conjugation by `e`. -/
@[simp, grind =] theorem ofFormalGroupIso_action (M : FormalModule A F)
    (e : TauCeti.FormalGroupIso F G) (a : A) :
    (M.ofFormalGroupIso e).action a = (e.toHom.comp (M.action a)).comp e.invHom := rfl

/-- Canonical isomorphism of formal `A`-modules `M ≅ M.ofFormalGroupIso e` lifting `e`. -/
@[expose] noncomputable def isoOfFormalGroupIso (M : FormalModule A F)
    (e : TauCeti.FormalGroupIso F G) : FormalModuleIso M (M.ofFormalGroupIso e) :=
  ⟨e, fun _ ↦ by simp [TauCeti.FormalGroupHom.comp_assoc]⟩

/-- The underlying formal group isomorphism of `M.isoOfFormalGroupIso e` is `e`. -/
@[simp, grind =] theorem isoOfFormalGroupIso_toFormalGroupIso (M : FormalModule A F)
    (e : TauCeti.FormalGroupIso F G) : (M.isoOfFormalGroupIso e).toFormalGroupIso = e := rfl

/-- When `e` is strict, the canonical transport isomorphism `M.isoOfFormalGroupIso e` is strict. -/
instance instIsStrictIsoOfFormalGroupIso (M : FormalModule A F) (e : TauCeti.FormalGroupIso F G)
    [e.IsStrict] : (M.isoOfFormalGroupIso e).IsStrict :=
  inferInstanceAs e.IsStrict

end Transport

end FormalModule

namespace FormalModuleHom

section ModuleAndAlgebra

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}

/-- The zero homomorphism of formal `A`-modules (`toFormalGroupHom = 0`). -/
instance instZero : Zero (FormalModuleHom M N) := ⟨⟨0, fun _ ↦ by simp⟩⟩

/-- The underlying formal group homomorphism of `0 : FormalModuleHom M N` is `0`. -/
@[simp, grind =] theorem zero_toFormalGroupHom :
    (0 : FormalModuleHom M N).toFormalGroupHom = 0 := rfl

/-- The tangent scalar of the zero homomorphism is `0`. -/
@[simp, grind =] theorem tangent_zero : (0 : FormalModuleHom M N).tangent = 0 := by
  simp [tangent_def]

/-- Formal addition of homomorphisms of formal `A`-modules. -/
noncomputable instance instAdd : Add (FormalModuleHom M N) where
  add f g := ⟨f.toFormalGroupHom + g.toFormalGroupHom, fun a ↦ by
    rw [PaperLib.FormalGroupHom.add_comp, PaperLib.FormalGroupHom.comp_add,
      f.map_action a, g.map_action a]⟩

/-- The underlying formal group homomorphism of `f + g` is `f.toFormalGroupHom + g`. -/
@[simp, grind =] theorem add_toFormalGroupHom (f g : FormalModuleHom M N) :
    (f + g).toFormalGroupHom = f.toFormalGroupHom + g.toFormalGroupHom := rfl

/-- The tangent scalar is additive on `FormalModuleHom M N`. -/
@[simp, grind =] theorem tangent_add (f g : FormalModuleHom M N) :
    (f + g).tangent = f.tangent + g.tangent := by simp [tangent_def]

/-- Formal negation of a homomorphism of formal `A`-modules. -/
noncomputable instance instNeg : Neg (FormalModuleHom M N) where
  neg f := ⟨-f.toFormalGroupHom, fun a ↦ by
    rw [PaperLib.FormalGroupHom.neg_comp, PaperLib.FormalGroupHom.comp_neg, f.map_action a]⟩

/-- The underlying formal group homomorphism of `-f` is `-f.toFormalGroupHom`. -/
@[simp, grind =] theorem neg_toFormalGroupHom (f : FormalModuleHom M N) :
    (-f).toFormalGroupHom = -f.toFormalGroupHom := rfl

/-- The tangent scalar preserves negation on `FormalModuleHom M N`. -/
@[simp, grind =] theorem tangent_neg (f : FormalModuleHom M N) : (-f).tangent = -f.tangent := by
  simp [tangent_def]

/-- Formal subtraction of homomorphisms of formal `A`-modules. -/
noncomputable instance instSub : Sub (FormalModuleHom M N) where
  sub f g := ⟨f.toFormalGroupHom - g.toFormalGroupHom, fun a ↦ by
    rw [PaperLib.FormalGroupHom.sub_comp, PaperLib.FormalGroupHom.comp_sub,
      f.map_action a, g.map_action a]⟩

/-- The underlying formal group homomorphism of `f - g` is `f.toFormalGroupHom - g`. -/
@[simp, grind =] theorem sub_toFormalGroupHom (f g : FormalModuleHom M N) :
    (f - g).toFormalGroupHom = f.toFormalGroupHom - g.toFormalGroupHom := rfl

/-- The tangent scalar preserves subtraction on `FormalModuleHom M N`. -/
@[simp, grind =] theorem tangent_sub (f g : FormalModuleHom M N) :
    (f - g).tangent = f.tangent - g.tangent := by simp [tangent_def]

/-- Scalar multiplication `(a • f)(X) = [a]_N(f(X))` of formal `A`-module homomorphisms. -/
noncomputable instance instSMul : SMul A (FormalModuleHom M N) where
  smul a f := ⟨(N.action a).comp f.toFormalGroupHom, fun b ↦ by
    rw [TauCeti.FormalGroupHom.comp_assoc, f.map_action b,
      ← TauCeti.FormalGroupHom.comp_assoc, N.action_comp_comm a b,
      TauCeti.FormalGroupHom.comp_assoc]⟩

/-- The underlying formal group homomorphism of `a • f` is `(N.action a).comp f`. -/
@[simp, grind =] theorem smul_toFormalGroupHom (a : A) (f : FormalModuleHom M N) :
    (a • f).toFormalGroupHom = (N.action a).comp f.toFormalGroupHom := rfl

/-- Scalar multiplication `a • f` also equals pre-composition `f ∘ [a]_M`. -/
theorem smul_toFormalGroupHom_eq_comp_action (a : A) (f : FormalModuleHom M N) :
    (a • f).toFormalGroupHom = f.toFormalGroupHom.comp (M.action a) := (f.map_action a).symm

/-- The tangent scalar is `A`-homogeneous on `FormalModuleHom M N`. -/
@[simp, grind =] theorem tangent_smul (a : A) (f : FormalModuleHom M N) :
    (a • f).tangent = a • f.tangent := by simp [tangent_def, Algebra.smul_def]

/-- Homomorphisms `FormalModuleHom M N` form an abelian group under formal addition. -/
noncomputable instance instAddCommGroup : AddCommGroup (FormalModuleHom M N) where
  add_assoc _ _ _ := FormalModuleHom.ext (_root_.add_assoc _ _ _)
  zero_add _ := FormalModuleHom.ext (_root_.zero_add _)
  add_zero _ := FormalModuleHom.ext (_root_.add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := FormalModuleHom.ext (_root_.sub_eq_add_neg _ _)
  neg_add_cancel _ := FormalModuleHom.ext (_root_.neg_add_cancel _)
  add_comm _ _ := FormalModuleHom.ext (_root_.add_comm _ _)

/-- Left composition with `0` yields `0`. -/
@[simp] theorem zero_comp {H : FormalGroup R} [H.IsComm] {P : FormalModule A H}
    (f : FormalModuleHom M N) : (0 : FormalModuleHom N P).comp f = 0 :=
  FormalModuleHom.ext (by simp)

/-- Right composition with `0` yields `0`. -/
@[simp] theorem comp_zero {H : FormalGroup R} [H.IsComm] {P : FormalModule A H}
    (g : FormalModuleHom N P) : g.comp (0 : FormalModuleHom M N) = 0 :=
  FormalModuleHom.ext (by simp)

/-- Right composition distributes over formal addition of formal `A`-module homomorphisms. -/
theorem add_comp {H : FormalGroup R} [H.IsComm] {P : FormalModule A H}
    (g₁ g₂ : FormalModuleHom N P) (f : FormalModuleHom M N) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f :=
  FormalModuleHom.ext (PaperLib.FormalGroupHom.add_comp _ _ _)

/-- Left composition distributes over formal addition of formal `A`-module homomorphisms. -/
theorem comp_add {H : FormalGroup R} [H.IsComm] {P : FormalModule A H}
    (g : FormalModuleHom N P) (f₁ f₂ : FormalModuleHom M N) :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ :=
  FormalModuleHom.ext (PaperLib.FormalGroupHom.comp_add _ _ _)

/-- Genuine `A`-module structure `a • f = [a]_N ∘ f = f ∘ [a]_M` on `FormalModuleHom M N`. -/
noncomputable instance instModule : Module A (FormalModuleHom M N) where
  one_smul _ := FormalModuleHom.ext (by simp [PaperLib.FormalGroupHom.one_def])
  mul_smul _ _ _ := FormalModuleHom.ext
    (by simp [PaperLib.FormalGroupHom.mul_def, TauCeti.FormalGroupHom.comp_assoc])
  smul_zero _ := FormalModuleHom.ext (by simp)
  smul_add _ _ _ := FormalModuleHom.ext (by simp [PaperLib.FormalGroupHom.comp_add])
  add_smul _ _ _ := FormalModuleHom.ext (by simp [PaperLib.FormalGroupHom.add_comp])
  zero_smul _ := FormalModuleHom.ext (by simp)

/-- The tangent map `FormalModuleHom M N →ₗ[A] R` bundled as an `A`-linear map. -/
@[expose] noncomputable def tangentLinearMap (M : FormalModule A F) (N : FormalModule A G) :
    FormalModuleHom M N →ₗ[A] R := ⟨⟨tangent, tangent_add⟩, fun _ _ ↦ by simp⟩

/-- Applying `tangentLinearMap M N` returns `f.tangent`. -/
@[simp, grind =] theorem tangentLinearMap_apply (f : FormalModuleHom M N) :
    tangentLinearMap M N f = f.tangent := rfl

/-- Multiplicative identity `1 = id M` on the endomorphism group `FormalModuleHom M M`. -/
noncomputable instance instOne : One (FormalModuleHom M M) := ⟨id M⟩

/-- Unfold `(1 : FormalModuleHom M M)` as `FormalModuleHom.id M`. -/
theorem one_def : (1 : FormalModuleHom M M) = id M := rfl

/-- The underlying formal group homomorphism of `1 : FormalModuleHom M M` is `1`. -/
@[simp, grind =] theorem one_toFormalGroupHom :
    (1 : FormalModuleHom M M).toFormalGroupHom = 1 := rfl

/-- The tangent scalar of `1 : FormalModuleHom M M` is `1`. -/
@[simp, grind =] theorem tangent_one : (1 : FormalModuleHom M M).tangent = 1 := tangent_id M

/-- Multiplication on `FormalModuleHom M M` is composition: `g * f = g.comp f`. -/
noncomputable instance instMul : Mul (FormalModuleHom M M) := ⟨comp⟩

/-- Unfold multiplication on `FormalModuleHom M M` as `FormalModuleHom.comp`. -/
theorem mul_def (g f : FormalModuleHom M M) : g * f = g.comp f := rfl

/-- The underlying formal group homomorphism of `g * f` is `g.toFormalGroupHom * f`. -/
@[simp, grind =] theorem mul_toFormalGroupHom (g f : FormalModuleHom M M) :
    (g * f).toFormalGroupHom = g.toFormalGroupHom * f.toFormalGroupHom := rfl

/-- The tangent scalar is multiplicative on `FormalModuleHom M M`. -/
@[simp, grind =] theorem tangent_mul (g f : FormalModuleHom M M) :
    (g * f).tangent = g.tangent * f.tangent := tangent_comp g f

/-- Endomorphisms `FormalModuleHom M M` of a formal `A`-module form an associative ring. -/
noncomputable instance instRing : Ring (FormalModuleHom M M) :=
  { instAddCommGroup with
    one := 1, mul := (· * ·), mul_assoc := comp_assoc, one_mul := id_comp, mul_one := comp_id,
    zero_mul := zero_comp, mul_zero := comp_zero, left_distrib := comp_add,
    right_distrib := add_comp }

/-- The underlying formal group homomorphism of `f ^ n` is `f.toFormalGroupHom ^ n`. -/
@[simp, grind =] theorem pow_toFormalGroupHom (f : FormalModuleHom M M) (n : ℕ) :
    (f ^ n).toFormalGroupHom = f.toFormalGroupHom ^ n := by
  induction n with
  | zero => exact one_toFormalGroupHom
  | succ n ih => rw [_root_.pow_succ, _root_.pow_succ, mul_toFormalGroupHom, ih]

/-- The tangent scalar of `f ^ n` is `f.tangent ^ n`. -/
@[simp, grind =] theorem tangent_pow (f : FormalModuleHom M M) (n : ℕ) :
    (f ^ n).tangent = f.tangent ^ n := by
  rw [tangent_def, pow_toFormalGroupHom, PaperLib.FormalGroupHom.tangent_pow, ← tangent_def]

/-- Because `A` is commutative and every `f : FormalModuleHom M M` commutes with `[a]_M`, the
canonical action `a ↦ actionHom M a` makes `FormalModuleHom M M` an `A`-algebra. -/
noncomputable instance instAlgebra : Algebra A (FormalModuleHom M M) :=
  Algebra.ofModule
    (fun _ _ _ ↦ FormalModuleHom.ext
      (by simp [PaperLib.FormalGroupHom.mul_def, TauCeti.FormalGroupHom.comp_assoc]))
    (fun a g _ ↦ FormalModuleHom.ext
      (by simp [PaperLib.FormalGroupHom.mul_def, ← TauCeti.FormalGroupHom.comp_assoc,
        g.map_action a]))

/-- The algebra map `A → FormalModuleHom M M` sends `a` to `actionHom M a`. -/
@[simp, grind =] theorem algebraMap_apply (a : A) :
    algebraMap A (FormalModuleHom M M) a = actionHom M a := by
  rw [Algebra.algebraMap_eq_smul_one]; exact FormalModuleHom.ext (by simp [one_def])

/-- The tangent map `FormalModuleHom M M →ₐ[A] R` bundled as an `A`-algebra homomorphism. -/
@[expose] noncomputable def tangentAlgHom (M : FormalModule A F) : FormalModuleHom M M →ₐ[A] R where
  toFun := tangent
  map_one' := tangent_one
  map_mul' := tangent_mul
  map_zero' := tangent_zero
  map_add' := tangent_add
  commutes' _ := by simp

/-- Applying `tangentAlgHom M` returns `f.tangent`. -/
@[simp, grind =] theorem tangentAlgHom_apply (f : FormalModuleHom M M) :
    tangentAlgHom M f = f.tangent := rfl

/-- An endomorphism `f : FormalModuleHom M M` is a unit iff `IsUnit f.tangent` in `R`. -/
theorem isUnit_iff_isUnit_tangent (f : FormalModuleHom M M) :
    IsUnit f ↔ IsUnit f.tangent :=
  ⟨fun hf ↦ by simpa using hf.map (tangentAlgHom M), fun hf ↦
    let e := f.toIso hf
    ⟨⟨f, e.invHom, by simpa [mul_def, one_def, e] using e.toHom_comp_invHom,
      by simpa [mul_def, one_def, e] using e.invHom_comp_toHom⟩, rfl⟩⟩

end ModuleAndAlgebra

end FormalModuleHom

/-! ### 3. Torsion-free rigidity, rational linearization, and characteristic-$p$ non-uniqueness -/

namespace FormalModule

section Rigidity

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [HasUniqueDiv R]
  {F : FormalGroup R} [F.IsComm]

/-- Over `[HasUniqueDiv R]`, a commutative formal group law `F` admits at most one formal
`A`-module structure because `PaperLib.FormalGroupHom.tangent` is injective. -/
instance instSubsingleton : Subsingleton (FormalModule A F) where
  allEq M₁ M₂ := by
    ext a : 2
    exact PaperLib.FormalGroupHom.tangent_injective (by rw [M₁.tangent_action, M₂.tangent_action])

end Rigidity

end FormalModule

namespace FormalModuleHom

section Rigidity

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [HasUniqueDiv R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm]
  (M : FormalModule A F) (N : FormalModule A G)

/-- Over `[HasUniqueDiv R]`, every homomorphism of formal group laws `F → G` automatically
intertwines any formal `A`-module structures `M` on `F` and `N` on `G`. -/
@[expose] noncomputable def ofFormalGroupHom (f : TauCeti.FormalGroupHom F G) :
    FormalModuleHom M N :=
  ⟨f, fun _ ↦ PaperLib.FormalGroupHom.tangent_injective (by simp [mul_comm])⟩

/-- The underlying formal group homomorphism of `ofFormalGroupHom M N f` is `f`. -/
@[simp, grind =] theorem ofFormalGroupHom_toFormalGroupHom (f : TauCeti.FormalGroupHom F G) :
    (ofFormalGroupHom M N f).toFormalGroupHom = f := rfl

/-- Applying `ofFormalGroupHom M N` to `f.toFormalGroupHom` recovers `f`. -/
@[simp] theorem ofFormalGroupHom_toFormalGroupHom_self (f : FormalModuleHom M N) :
    ofFormalGroupHom M N f.toFormalGroupHom = f := rfl

/-- Over `[HasUniqueDiv R]`, `FormalModuleHom.toFormalGroupHom` is bijective. -/
theorem toFormalGroupHom_bijective :
    Function.Bijective (toFormalGroupHom : FormalModuleHom M N → TauCeti.FormalGroupHom F G) :=
  ⟨toFormalGroupHom_injective, fun f ↦ ⟨ofFormalGroupHom M N f, rfl⟩⟩

/-- Over `[HasUniqueDiv R]`, additive isomorphism `FormalModuleHom M N ≃+ FormalGroupHom F G`. -/
@[expose] noncomputable def toFormalGroupHomAddEquiv :
    FormalModuleHom M N ≃+ TauCeti.FormalGroupHom F G :=
  ⟨⟨toFormalGroupHom, ofFormalGroupHom M N, ofFormalGroupHom_toFormalGroupHom_self M N,
    ofFormalGroupHom_toFormalGroupHom M N⟩, add_toFormalGroupHom⟩

/-- Forward evaluation of `toFormalGroupHomAddEquiv M N` is `toFormalGroupHom`. -/
@[simp] theorem toFormalGroupHomAddEquiv_apply (f : FormalModuleHom M N) :
    toFormalGroupHomAddEquiv M N f = f.toFormalGroupHom := rfl

/-- Inverse evaluation of `toFormalGroupHomAddEquiv M N` is `ofFormalGroupHom M N`. -/
@[simp] theorem toFormalGroupHomAddEquiv_symm_apply (f : TauCeti.FormalGroupHom F G) :
    (toFormalGroupHomAddEquiv M N).symm f = ofFormalGroupHom M N f := rfl

/-- Over `[HasUniqueDiv R]`, `tangentLinearMap M N : FormalModuleHom M N →ₗ[A] R` is injective. -/
theorem tangentLinearMap_injective : Function.Injective (tangentLinearMap M N) := fun _ _ hfg ↦
  toFormalGroupHom_injective <| PaperLib.FormalGroupHom.tangent_injective <| by
    simpa only [tangentLinearMap_apply, tangent_def] using hfg

/-- Over `[HasUniqueDiv R]`, endomorphisms `FormalModuleHom M M` form a commutative ring. -/
noncomputable instance instCommRing {M : FormalModule A F} : CommRing (FormalModuleHom M M) :=
  { instRing with
    mul_comm := fun f g ↦ toFormalGroupHom_injective <| by
      simpa only [mul_toFormalGroupHom] using
        PaperLib.FormalGroupHom.mul_comm_of_hasUniqueDiv f.toFormalGroupHom g.toFormalGroupHom }

/-- Over `[HasUniqueDiv R]`, ring isomorphism `FormalModuleHom M M ≃+* FormalGroupHom F F`. -/
@[expose] noncomputable def toFormalGroupEndRingEquiv :
    FormalModuleHom M M ≃+* TauCeti.FormalGroupHom F F :=
  { toFormalGroupHomAddEquiv M M with map_mul' := mul_toFormalGroupHom }

/-- Forward evaluation of `toFormalGroupEndRingEquiv M` is `toFormalGroupHom`. -/
@[simp] theorem toFormalGroupEndRingEquiv_apply (f : FormalModuleHom M M) :
    toFormalGroupEndRingEquiv M f = f.toFormalGroupHom := rfl

/-- Inverse evaluation of `toFormalGroupEndRingEquiv M` is `ofFormalGroupHom M M`. -/
@[simp] theorem toFormalGroupEndRingEquiv_symm_apply (f : TauCeti.FormalGroupHom F F) :
    (toFormalGroupEndRingEquiv M).symm f = ofFormalGroupHom M M f := rfl

end Rigidity

end FormalModuleHom

namespace FormalModule

section RationalLinearization

variable (A : Type*) [CommRing A] {K : Type*} [CommRing K] [Algebra ℚ K] [Algebra A K]
  (F : FormalGroup K) [F.IsComm]

/-- Over a `ℚ`-algebra `K`, every commutative formal group law `F` carries a canonical formal
`A`-module structure `[a]_F(X) = exp_F(algebraMap A K a • log_F(X))` obtained by transporting
`FormalModule.additive A K` along `F.logIso.symm`. -/
@[expose] noncomputable def ofRatAlgebra : FormalModule A F :=
  (additive A K).ofFormalGroupIso F.logIso.symm

/-- The formal action of `ofRatAlgebra A F` conjugates `additiveSMulHom` by `F.logHom` and
`F.expHom`. -/
@[simp] theorem ofRatAlgebra_action (a : A) :
    (ofRatAlgebra A F).action a =
      (F.expHom.comp (additiveSMulHom (algebraMap A K a))).comp F.logHom := by
  simp [ofRatAlgebra]

/-- Explicit power-series formula `[a]_F(X) = exp_F(algebraMap A K a • log_F(X))`. -/
theorem ofRatAlgebra_action_toPowerSeries (a : A) :
    ((ofRatAlgebra A F).action a).toPowerSeries =
      PowerSeries.subst (algebraMap A K a • F.log) F.exp := by
  have hlog : PowerSeries.HasSubst F.log := .of_constantCoeff_zero F.constantCoeff_log
  have hsmul : PowerSeries.HasSubst (algebraMap A K a • PowerSeries.X : PowerSeries K) :=
    (additiveSMulHom (algebraMap A K a)).hasSubst
  rw [ofRatAlgebra_action, TauCeti.FormalGroupHom.comp_toPowerSeries,
    TauCeti.FormalGroupHom.comp_toPowerSeries, _root_.FormalGroup.expHom_toPowerSeries,
    _root_.FormalGroup.logHom_toPowerSeries, additiveSMulHom_toPowerSeries,
    PowerSeries.subst_comp_subst_apply hsmul hlog, PowerSeries.subst_smul hlog,
    PowerSeries.subst_X hlog]

/-- Over a `ℚ`-algebra `K`, `ofRatAlgebra A F` is the unique `FormalModule A F` structure on `F`. -/
noncomputable instance instUniqueOfRatAlgebra : Unique (FormalModule A F) where
  default := ofRatAlgebra A F
  uniq M :=
    have : HasUniqueDiv K := .of_isTorsionFree ℚ K
    Subsingleton.elim M (ofRatAlgebra A F)

/-- Over a `ℚ`-algebra `K`, `F.logIso` upgrades to a strict `FormalModuleIso` from
`ofRatAlgebra A F` to `additive A K`. -/
@[expose] noncomputable def logIso : FormalModuleIso (ofRatAlgebra A F) (additive A K) :=
  ((additive A K).isoOfFormalGroupIso F.logIso.symm).symm

/-- The underlying formal group isomorphism of `logIso A F` is `F.logIso`. -/
@[simp, grind =] theorem logIso_toFormalGroupIso : (logIso A F).toFormalGroupIso = F.logIso := by
  simp [logIso]

/-- The upgraded logarithm isomorphism `PaperLib.FormalGroup.FormalModule.logIso` is strict. -/
instance instIsStrictLogIso : (logIso A F).IsStrict :=
  inferInstanceAs F.logIso.symm.symm.IsStrict

variable {A F} in
/-- `logIso A F` is the unique strict formal `A`-module isomorphism to `additive A K`. -/
theorem eq_logIso (e : FormalModuleIso (ofRatAlgebra A F) (additive A K)) [e.IsStrict] :
    e = logIso A F :=
  FormalModuleIso.ext ((F.eq_logIso e.toFormalGroupIso).trans (logIso_toFormalGroupIso A F).symm)

end RationalLinearization

section Witnesses

private theorem mulRat_witness :
    ∃ (M : FormalModule ℚ (𝔾ₘ (R := ℚ))) (e : FormalModuleIso M (additive ℚ ℚ))
      (f g : FormalModuleHom M M),
      e.IsStrict ∧ f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ (f + g).tangent = 5 ∧ ((2 : ℚ) • f).tangent = 4 := by
  let M : FormalModule ℚ (𝔾ₘ (R := ℚ)) := ofRatAlgebra ℚ 𝔾ₘ
  let e : FormalModuleIso M (additive ℚ ℚ) := logIso ℚ 𝔾ₘ
  let f : FormalModuleHom M M := FormalModuleHom.actionHom M 2
  let g : FormalModuleHom M M := FormalModuleHom.actionHom M 3
  have hf : f.tangent = 2 := by simp [f]
  have hg : g.tangent = 3 := by simp [g]
  refine ⟨M, e, f, g, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [h0, FormalModuleHom.tangent_zero] at hf; norm_num at hf
  · intro h0; rw [h0, FormalModuleHom.tangent_zero] at hg; norm_num at hg
  · intro hfg; rw [hfg, hg] at hf; norm_num at hf
  · rw [FormalModuleHom.tangent_add, hf, hg]; norm_num
  · rw [FormalModuleHom.tangent_smul, hf]; norm_num

private noncomputable def polyZModTwoFrobEnd :
    TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ where
  toPowerSeries := PowerSeries.X ^ 2
  zero_constantCoeff := by simp
  hom := TauCeti.FormalGroupHom.hom_additive_iff.mpr <| by
    have htwoP : (2 : Polynomial (ZMod 2)) = 0 := by
      change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
      rw [← Polynomial.C_eq_natCast, show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero]
    have htwoMv : (2 : MvPowerSeries (Fin 2) (Polynomial (ZMod 2))) = 0 := by
      rw [← map_ofNat (MvPowerSeries.C : Polynomial (ZMod 2) →+* _) 2, htwoP, map_zero]
    have hF : PowerSeries.HasSubst (𝔾ₐ (R := Polynomial (ZMod 2))).toPowerSeries :=
      .of_constantCoeff_zero (𝔾ₐ (R := Polynomial (ZMod 2))).zero_constantCoeff
    rw [PowerSeries.subst_pow hF, PowerSeries.subst_X hF,
      PowerSeries.subst_pow (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_pow (PowerSeries.HasSubst.X 1),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1), 𝔾ₐ_toPowerSeries, add_sq, htwoMv,
      zero_mul, zero_mul, _root_.add_zero]

private theorem polyZModTwoFrobEnd_toPowerSeries :
    polyZModTwoFrobEnd.toPowerSeries = PowerSeries.X ^ 2 := rfl

private theorem tangent_polyZModTwoFrobEnd :
    PaperLib.FormalGroupHom.tangent polyZModTwoFrobEnd = 0 := by
  simp [PaperLib.FormalGroupHom.tangent_def, polyZModTwoFrobEnd_toPowerSeries,
    PowerSeries.coeff_X_pow]

private theorem additive_poly_zmod_two_nonunique_witness :
    ∃ M₁ M₂ : FormalModule (Polynomial (ZMod 2)) (𝔾ₐ (R := Polynomial (ZMod 2))),
      M₁ = additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) ∧
        M₁ ≠ M₂ ∧
        (M₁.action Polynomial.X).toPowerSeries =
          PowerSeries.C Polynomial.X * PowerSeries.X ∧
        (M₂.action Polynomial.X).toPowerSeries =
          PowerSeries.C Polynomial.X * PowerSeries.X + PowerSeries.X ^ 2 := by
  let φZ : ZMod 2 →+* TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ :=
    (additiveSMulRingHom (Polynomial (ZMod 2))).comp Polynomial.C
  have hcomm_C : ∀ c : ZMod 2,
      ∀ f : TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ, Commute (φZ c) f := by
    intro c f
    fin_cases c
    · change φZ 0 * f = f * φZ 0; rw [map_zero, zero_mul, mul_zero]
    · change φZ 1 * f = f * φZ 1; rw [map_one, one_mul, mul_one]
  let g₁ := additiveSMulHom (Polynomial.X : Polynomial (ZMod 2))
  let g₂ := g₁ + polyZModTwoFrobEnd
  let act₂ : Polynomial (ZMod 2) →+*
      TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ :=
    Polynomial.eval₂RingHom' φZ g₂ (fun c ↦ hcomm_C c g₂)
  have htan₂ : PaperLib.FormalGroupHom.tangentRingHom.comp act₂ =
      RingHom.id (Polynomial (ZMod 2)) := by
    apply Polynomial.ringHom_ext'
    · ext c; simp [act₂, φZ]
    · simp [act₂, g₂, g₁, tangent_polyZModTwoFrobEnd]
  let M₁ : FormalModule (Polynomial (ZMod 2)) (𝔾ₐ (R := Polynomial (ZMod 2))) :=
    additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2))
  let M₂ : FormalModule (Polynomial (ZMod 2)) (𝔾ₐ (R := Polynomial (ZMod 2))) :=
    { action := act₂, tangent_action := fun a ↦ DFunLike.congr_fun htan₂ a }
  have hg₁_ps : g₁.toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X := by
    rw [show g₁ = additiveSMulHom Polynomial.X from rfl, additiveSMulHom_toPowerSeries,
      MvPowerSeries.smul_eq_C_mul]; rfl
  have hM₁X : (M₁.action Polynomial.X).toPowerSeries =
      PowerSeries.C Polynomial.X * PowerSeries.X := by simpa [M₁, g₁] using hg₁_ps
  have hM₂X : M₂.action Polynomial.X = g₂ := by change act₂ Polynomial.X = g₂; simp [act₂]
  have hg₂_ps : g₂.toPowerSeries =
      PowerSeries.C Polynomial.X * PowerSeries.X + PowerSeries.X ^ 2 := by
    have hpair : MvPowerSeries.HasSubst ![g₁.toPowerSeries, polyZModTwoFrobEnd.toPowerSeries] :=
      PowerSeries.hasSubst_pair g₁.zero_constantCoeff polyZModTwoFrobEnd.zero_constantCoeff
    rw [show g₂ = g₁ + polyZModTwoFrobEnd from rfl, PaperLib.FormalGroupHom.add_toPowerSeries,
      𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hpair, MvPowerSeries.subst_X hpair,
      MvPowerSeries.subst_X hpair]
    simp [hg₁_ps, polyZModTwoFrobEnd_toPowerSeries]
  refine ⟨M₁, M₂, rfl, ?_, hM₁X, by rw [hM₂X, hg₂_ps]⟩
  intro hEq
  have hps : (M₁.action Polynomial.X).toPowerSeries = (M₂.action Polynomial.X).toPowerSeries :=
    congrArg (fun M ↦ (M.action Polynomial.X).toPowerSeries) hEq
  rw [hM₁X, hM₂X, hg₂_ps] at hps
  have hc2 := congrArg (PowerSeries.coeff 2) hps
  simp [PowerSeries.coeff_X_pow] at hc2

end Witnesses

end FormalModule

namespace FormalModuleHom

/-- Sharp negative witness over `Polynomial (ZMod 2)`: without `[HasUniqueDiv R]`, the Frobenius
formal group endomorphism `f(T) = T ^ 2` on `𝔾ₐ` does not commute with the standard
`Polynomial (ZMod 2)`-action `PaperLib.FormalGroup.FormalModule.additive`. -/
theorem exists_formalGroupHom_not_equivariant_poly_zmod_two :
    ∃ f : TauCeti.FormalGroupHom (𝔾ₐ (R := Polynomial (ZMod 2))) 𝔾ₐ,
      f.toPowerSeries = PowerSeries.X ^ 2 ∧
        ¬ ∀ a : Polynomial (ZMod 2),
          f.comp ((FormalModule.additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2))).action a) =
            ((FormalModule.additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2))).action a).comp
              f := by
  let f := FormalModule.polyZModTwoFrobEnd
  refine ⟨f, rfl, fun heq ↦ ?_⟩
  have hX := heq Polynomial.X
  simp only [FormalModule.additive_action, Algebra.algebraMap_self, RingHom.id_apply] at hX
  let g := additiveSMulHom (Polynomial.X : Polynomial (ZMod 2))
  have hf_ps : f.toPowerSeries = PowerSeries.X ^ 2 := rfl
  have hg_ps : g.toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X := by
    rw [additiveSMulHom_toPowerSeries, MvPowerSeries.smul_eq_C_mul]; rfl
  have hfg_ps :
      (f.comp g).toPowerSeries = PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 := by
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, hf_ps, PowerSeries.subst_pow g.hasSubst,
      PowerSeries.subst_X g.hasSubst, hg_ps, mul_pow, ← map_pow]
  have hgf_ps :
      (g.comp f).toPowerSeries = PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 := by
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, hg_ps, PowerSeries.subst_mul f.hasSubst,
      PowerSeries.subst_C, PowerSeries.subst_X f.hasSubst, hf_ps]
    rfl
  have hc := congrArg (fun k ↦ (PowerSeries.coeff 2 k.toPowerSeries).coeff 1) hX
  change (PowerSeries.coeff 2 (f.comp g).toPowerSeries).coeff 1 =
      (PowerSeries.coeff 2 (g.comp f).toPowerSeries).coeff 1 at hc
  rw [hfg_ps, hgf_ps, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
  simp [PowerSeries.coeff_X_pow] at hc

end FormalModuleHom

namespace FormalModuleIso

/-- Negative witness over `ℤ`: negation `T ↦ -T` is a formal `ℤ`-module automorphism of
`FormalModule.additive ℤ ℤ` with tangent `-1 ≠ 1`, hence not strict. -/
theorem exists_not_isStrict :
    ∃ e : FormalModuleIso (FormalModule.additive ℤ ℤ) (FormalModule.additive ℤ ℤ),
      ¬ e.IsStrict := by
  let f : FormalModuleHom (FormalModule.additive ℤ ℤ) (FormalModule.additive ℤ ℤ) :=
    FormalModuleHom.actionHom (FormalModule.additive ℤ ℤ) (-1)
  have hf : IsUnit f.tangent := by simp [f]
  refine ⟨f.toIso hf, fun hstrict ↦ ?_⟩
  have h1 : PowerSeries.coeff 1 (f.toIso hf).toFormalGroupIso.toHom.toPowerSeries = 1 :=
    hstrict.coeff_one
  have h2 : PowerSeries.coeff 1 (f.toIso hf).toFormalGroupIso.toHom.toPowerSeries = (-1 : ℤ) := by
    rw [← PaperLib.FormalGroupHom.tangent_def, ← FormalModuleIso.toHom_toFormalGroupHom,
      ← FormalModuleHom.tangent_def, FormalModuleHom.toIso_toHom]
    simp [f]
  omega

end FormalModuleIso

end PaperLib.FormalGroup
