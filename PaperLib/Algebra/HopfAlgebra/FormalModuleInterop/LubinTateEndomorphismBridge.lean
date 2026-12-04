module

public import PaperLib.Algebra.Module.FormalGroupsModules.PointModule

import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality

/-!
# Lubin–Tate and Formal $A$-Module Endomorphism & Point-Module Interoperability Bridge

This module bridges general one-dimensional commutative formal group laws `FormalGroup R`,
formal $A$-modules `PaperLib.FormalGroup.FormalModule A F`, and point/torsion $A$-modules:

1. **Canonical $\mathbb{Z}$-formal module, $[n]_F(X)$ leading coefficients, and $\mathbb{G}_a$
   scalar bridge**:
   - Every commutative formal group law `F : FormalGroup R` carries a canonical formal
     $\mathbb{Z}$-module structure `zFormalModule F` (defined via
     `PaperLib.FormalGroup.FormalModule.int F`), whose action on $n \in \mathbb{Z}$ is
     `F.zsmulHom n` with power series `F.zsmulSeries n`, constant coefficient `0`, and linear
     tangent coefficient `(n : R)` (`zFormalModule_of_formalGroupLaw`).
   - Uniqueness (`zFormalModule_unique`), base change (`zFormalModule_map`), identification with
     `PaperLib.FormalGroup.FormalModule.additive` on $\mathbb{G}_a$ (`zFormalModule_additive_eq`),
     compatibility of `PaperLib.FormalGroup.additiveSMulRingHom R` with integer casts
     (`additiveSMulRingHom_comp_intCast`), and left-invertibility of
     `PaperLib.FormalGroup.additiveSMulRingHom R` under `tangentRingHom`
     (`additiveSMulRingHom_tangent_leftInv`).
   - Automatic $\mathbb{Z}$-equivariance of every formal group homomorphism
     `f : TauCeti.FormalGroupHom F G` over an arbitrary commutative ring `R`
     (`formalGroupHomToZFormalModuleHom`, proved via `TauCeti.FormalGroupHom.subst_zsmulSeries`),
     together with the additive isomorphism `zFormalModuleHomAddEquiv` and strictness-preserving
     isomorphism upgrade `formalGroupIsoToZFormalModuleIso`.

2. **Endomorphism bridges, centralizer characterization, and characteristic-zero tangent
   injectivity**:
   - The forgetful ring homomorphism
     `formalModuleEndToFormalGroupHom M : FormalModuleHom M M →+* TauCeti.FormalGroupHom F F`
     is injective over any commutative ring `R`, has image equal to the centralizer of the scalar
     endomorphisms `[a]_M` (`formalModuleEnd_to_formalGroupHom`,
     `mem_range_formalModuleEndToFormalGroupHom_iff`, the Lubin–Tate centralizer characterization),
     and is a ring isomorphism `zFormalModuleEndRingEquiv F` whenever $A = \mathbb{Z}$ over an
     arbitrary commutative ring `R`.
   - Under `[HasUniqueDiv R]`, `[IsDomain R] [CharZero R]`, or `[Algebra ℚ R]`, the tangent map
     `PaperLib.FormalGroupHom.tangentRingHom` and
     `PaperLib.FormalGroup.FormalModuleHom.tangentAlgHom M` are injective
     (`tangentRingHom_injective_of_hasUniqueDiv`, `tangentRingHom_injective_of_charZero`,
     `tangentRingHom_injective_of_ratAlgebra`,
     `formalModuleEnd_tangentAlgHom_injective_of_hasUniqueDiv`,
     `formalModuleEnd_tangentAlgHom_injective_of_charZero`), forcing both `FormalGroupHom F F`
     and `FormalModuleHom M M` to be commutative and identifying `FormalModuleHom M M` with
     `FormalGroupHom F F` via `formalModuleEndRingEquivOfCharZero`.
   - Over `[IsDomain R] [CharZero R]`, `additiveEndRingEquivOfCharZero` identifies
     $\mathrm{End}(\mathbb{G}_a)$ with `R` with inverse
     `PaperLib.FormalGroup.additiveSMulRingHom R`; over a $\mathbb{Q}$-algebra `K` with
     `[Algebra A K]`, `ratAlgebraFormalModuleEndAlgEquiv` constructs the $A$-algebra isomorphism
     `FormalModuleHom (ofRatAlgebra A F) (ofRatAlgebra A F) ≃ₐ[A] K` sending $f \mapsto f'(0)$ with
     inverse $c \mapsto \exp_F(c \cdot \log_F(X))$.

3. **Point-module, adic-ideal, and rational logarithm functoriality plus concrete witnesses**:
   - Every `f : TauCeti.FormalGroupHom F G` induces unique $\mathbb{Z}$-linear maps on power-series
     points (`pointModuleLinearMap`, `pointModule_functorial_of_formalGroupHom`), topologically
     nilpotent points (`topNilpotentPointModuleLinearMap`), and adic-ideal points
     (`idealPointModuleLinearMap`), upgrading to $\mathbb{Z}$-linear equivalences for
     `TauCeti.FormalGroupIso`.
   - Formal $A$-module isomorphisms induce $A$-linear equivalences on `TopNilpotentPoint B`,
     `IdealPoint I`, `idealTorsion`, `elemTorsion`, `idealPointTorsion`, and
     `idealPointElemTorsion` and preserve ideal membership (`val ∈ I ↔ val ∈ I`), while strict
     isomorphisms additionally have tangent scalar `1` (`strictFormalModuleIso_tangent`).
   - Over a $\mathbb{Q}$-algebra `K`, `ratAlgebraIdealPointLinearEquiv` composes
     `FormalModule.logIso` and `FormalModule.additiveIdealPointLinearEquiv` to linearize
     `(FormalModule.ofRatAlgebra K F).IdealPoint I ≃ₗ[K] I`.
   - Concrete witnesses: a positive witness over $\mathbb{Z}$ for $\mathbb{G}_m$ (exhibiting
     $[2]_{\mathbb{G}_m}(X) = 2 X + X^2$, injectivity of `tangentRingHom` on
     $\mathrm{End}(\mathbb{G}_m)$, and nontrivial action on `Point Unit`), and a sharp
     characteristic-$2$ witness over `ZMod 2` showing the Frobenius endomorphism $X^2$ of
     $\mathbb{G}_a$ is nonzero with tangent `0`, refuting injectivity of `tangentRingHom` in
     characteristic `2`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace RingTheory.FormalGroupInterop

open _root_.FormalGroup PaperLib.FormalGroup MvPowerSeries
open scoped PaperLib.FormalGroupHom

/-! ## Section 1: Canonical $\mathbb{Z}$-Formal Module and $\mathbb{G}_a$ Bridge -/

section ZFormalModule

variable {R : Type*} [CommRing R]

/-- The canonical formal `ℤ`-module structure on a commutative one-dimensional formal group law
`F : FormalGroup R`. -/
noncomputable def zFormalModule (F : FormalGroup R) [F.IsComm] : FormalModule ℤ F :=
  FormalModule.int F

/-- Unfold `zFormalModule F` as `PaperLib.FormalGroup.FormalModule.int F`. -/
theorem zFormalModule_def (F : FormalGroup R) [F.IsComm] :
    zFormalModule F = FormalModule.int F := rfl

/-- On `zFormalModule F`, an integer `n : ℤ` acts by `F.zsmulHom n`. -/
@[simp, grind =] theorem zFormalModule_action (F : FormalGroup R) [F.IsComm] (n : ℤ) :
    (zFormalModule F).action n = F.zsmulHom n := rfl

/-- On `zFormalModule F`, a natural number `m : ℕ` acts by `F.nsmulHom m`. -/
theorem zFormalModule_action_natCast (F : FormalGroup R) [F.IsComm] (m : ℕ) :
    (zFormalModule F).action (m : ℤ) = F.nsmulHom m := by
  rw [zFormalModule_action]
  ext1
  rw [F.zsmulHom_toPowerSeries, F.zsmulSeries_natCast, F.nsmulHom_toPowerSeries]

/-- The underlying power series of `(zFormalModule F).action n` is `F.zsmulSeries n`. -/
theorem zFormalModule_action_toPowerSeries (F : FormalGroup R) [F.IsComm] (n : ℤ) :
    ((zFormalModule F).action n).toPowerSeries = F.zsmulSeries n :=
  F.zsmulHom_toPowerSeries n

/-- The linear coefficient of `[n]_F(X)` in `zFormalModule F` is `(n : R)`. -/
theorem zFormalModule_action_coeff_one (F : FormalGroup R) [F.IsComm] (n : ℤ) :
    PowerSeries.coeff 1 ((zFormalModule F).action n).toPowerSeries = (n : R) := by
  rw [zFormalModule_action_toPowerSeries, F.coeff_one_zsmulSeries n]

/-- The constant coefficient of `[n]_F(X)` in `zFormalModule F` is `0`. -/
theorem zFormalModule_action_constantCoeff (F : FormalGroup R) [F.IsComm] (n : ℤ) :
    PowerSeries.constantCoeff ((zFormalModule F).action n).toPowerSeries = 0 := by
  rw [zFormalModule_action_toPowerSeries, F.constantCoeff_zsmulSeries n]

/-- The tangent scalar of `(zFormalModule F).action n` is `(n : R)`. -/
theorem zFormalModule_action_tangent (F : FormalGroup R) [F.IsComm] (n : ℤ) :
    PaperLib.FormalGroupHom.tangent ((zFormalModule F).action n) = (n : R) := by
  simp [PaperLib.FormalGroupHom.tangent_def]

/-- `zFormalModule F` is the unique `FormalModule ℤ F` structure on `F`. -/
theorem zFormalModule_unique (F : FormalGroup R) [F.IsComm] (M : FormalModule ℤ F) :
    M = zFormalModule F :=
  Subsingleton.elim M (zFormalModule F)

/-- Existence and uniqueness of the canonical formal `ℤ`-module on a commutative formal group law
`F : FormalGroup R`, characterized by `[n]_M(X) = F.zsmulSeries n` with linear coefficient
`(n : R)`. -/
theorem zFormalModule_of_formalGroupLaw (F : FormalGroup R) [F.IsComm] :
    ∃! M : FormalModule ℤ F,
      ∀ n : ℤ,
        (M.action n).toPowerSeries = F.zsmulSeries n ∧
          PowerSeries.coeff 1 (M.action n).toPowerSeries = (n : R) :=
  ⟨zFormalModule F,
    fun n ↦ ⟨zFormalModule_action_toPowerSeries F n, zFormalModule_action_coeff_one F n⟩,
    fun M _ ↦ zFormalModule_unique F M⟩

/-- Base change along `φ : R →+* S` transports `zFormalModule F` to
`zFormalModule (F.map φ)`. -/
theorem zFormalModule_map {S : Type*} [CommRing S] (F : FormalGroup R) [F.IsComm] (φ : R →+* S) :
    (zFormalModule F).map (RingHom.toIntAlgHom φ) = zFormalModule (F.map φ) := by
  ext n : 2
  simp

/-- On the additive formal group law `𝔾ₐ`, `zFormalModule 𝔾ₐ` coincides with
`PaperLib.FormalGroup.FormalModule.additive ℤ R`. -/
theorem zFormalModule_additive_eq :
    zFormalModule (FormalGroup.𝔾ₐ (R := R)) = FormalModule.additive ℤ R := by
  ext n : 3
  rw [zFormalModule_action_toPowerSeries, FormalGroup.zsmulSeries_𝔾ₐ,
    FormalModule.additive_action, additiveSMulHom_toPowerSeries, Algebra.smul_def,
    PowerSeries.algebraMap_eq]
  simp

/-- Precomposing `PaperLib.FormalGroup.additiveSMulRingHom R` with `Int.castRingHom R` recovers the
canonical formal `ℤ`-action on `𝔾ₐ`. -/
theorem additiveSMulRingHom_comp_intCast :
    (additiveSMulRingHom R).comp (Int.castRingHom R) =
      (zFormalModule (FormalGroup.𝔾ₐ (R := R))).action := by
  rw [zFormalModule_additive_eq]
  rfl

/-- `PaperLib.FormalGroupHom.tangentRingHom` is a left inverse to
`PaperLib.FormalGroup.additiveSMulRingHom R`. -/
theorem additiveSMulRingHom_tangent_leftInv :
    (PaperLib.FormalGroupHom.tangentRingHom (F := FormalGroup.𝔾ₐ (R := R))).comp
        (additiveSMulRingHom R) =
      RingHom.id R := by
  ext c
  simp

/-- Every homomorphism of commutative formal group laws `f : TauCeti.FormalGroupHom F G` over an
arbitrary commutative ring `R` automatically intertwines the canonical formal `ℤ`-actions on `F`
and `G`. -/
noncomputable def formalGroupHomToZFormalModuleHom {F G : FormalGroup R} [F.IsComm] [G.IsComm]
    (f : TauCeti.FormalGroupHom F G) :
    FormalModuleHom (zFormalModule F) (zFormalModule G) where
  toFormalGroupHom := f
  map_action n := by
    ext1
    simp only [TauCeti.FormalGroupHom.comp_toPowerSeries, zFormalModule_action,
      F.zsmulHom_toPowerSeries, G.zsmulHom_toPowerSeries]
    exact f.subst_zsmulSeries n

/-- The underlying formal group homomorphism of `formalGroupHomToZFormalModuleHom f` is `f`. -/
@[simp, grind =] theorem formalGroupHomToZFormalModuleHom_toFormalGroupHom
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] (f : TauCeti.FormalGroupHom F G) :
    (formalGroupHomToZFormalModuleHom f).toFormalGroupHom = f := rfl

/-- Over an arbitrary commutative ring `R`, `FormalModuleHom` between canonical formal `ℤ`-modules
is additively isomorphic to `TauCeti.FormalGroupHom F G`. -/
noncomputable def zFormalModuleHomAddEquiv (F G : FormalGroup R) [F.IsComm] [G.IsComm] :
    FormalModuleHom (zFormalModule F) (zFormalModule G) ≃+ TauCeti.FormalGroupHom F G where
  toFun := FormalModuleHom.toFormalGroupHom
  invFun := formalGroupHomToZFormalModuleHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Applying `zFormalModuleHomAddEquiv F G` extracts `toFormalGroupHom`. -/
@[simp, grind =] theorem zFormalModuleHomAddEquiv_apply {F G : FormalGroup R} [F.IsComm] [G.IsComm]
    (f : FormalModuleHom (zFormalModule F) (zFormalModule G)) :
    zFormalModuleHomAddEquiv F G f = f.toFormalGroupHom := rfl

/-- Applying `(zFormalModuleHomAddEquiv F G).symm` promotes `f` to `FormalModuleHom`. -/
@[simp, grind =] theorem zFormalModuleHomAddEquiv_symm_apply {F G : FormalGroup R}
    [F.IsComm] [G.IsComm] (f : TauCeti.FormalGroupHom F G) :
    (zFormalModuleHomAddEquiv F G).symm f = formalGroupHomToZFormalModuleHom f := rfl

/-- Upgrading a formal group isomorphism `e : TauCeti.FormalGroupIso F G` over an arbitrary
commutative ring `R` to an isomorphism of canonical formal `ℤ`-modules. -/
noncomputable def formalGroupIsoToZFormalModuleIso {F G : FormalGroup R} [F.IsComm] [G.IsComm]
    (e : TauCeti.FormalGroupIso F G) :
    FormalModuleIso (zFormalModule F) (zFormalModule G) where
  toFormalGroupIso := e
  map_action n := (formalGroupHomToZFormalModuleHom e.toHom).map_action n

/-- The underlying formal group isomorphism of `formalGroupIsoToZFormalModuleIso e` is `e`. -/
@[simp, grind =] theorem formalGroupIsoToZFormalModuleIso_toFormalGroupIso
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] (e : TauCeti.FormalGroupIso F G) :
    (formalGroupIsoToZFormalModuleIso e).toFormalGroupIso = e := rfl

/-- Upgrading a formal group isomorphism preserves strictness (`IsStrict`). -/
theorem formalGroupIsoToZFormalModuleIso_isStrict_iff {F G : FormalGroup R}
    [F.IsComm] [G.IsComm] (e : TauCeti.FormalGroupIso F G) :
    (formalGroupIsoToZFormalModuleIso e).IsStrict ↔ e.IsStrict := Iff.rfl

end ZFormalModule

/-! ## Section 2: Endomorphism Bridges, Centralizers, and Characteristic-Zero Rigidity -/

section EndomorphismBridges

section ArbitraryCharacteristic

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R} [F.IsComm]

/-- Canonical forgetful ring homomorphism `FormalModuleHom M M →+* TauCeti.FormalGroupHom F F`
for any formal `A`-module `M : FormalModule A F`. -/
noncomputable def formalModuleEndToFormalGroupHom (M : FormalModule A F) :
    FormalModuleHom M M →+* TauCeti.FormalGroupHom F F where
  toFun := FormalModuleHom.toFormalGroupHom
  map_one' := FormalModuleHom.one_toFormalGroupHom
  map_mul' := FormalModuleHom.mul_toFormalGroupHom
  map_zero' := FormalModuleHom.zero_toFormalGroupHom
  map_add' := FormalModuleHom.add_toFormalGroupHom

/-- Evaluating `formalModuleEndToFormalGroupHom M` on `f` extracts `f.toFormalGroupHom`. -/
@[simp, grind =] theorem formalModuleEndToFormalGroupHom_apply (M : FormalModule A F)
    (f : FormalModuleHom M M) :
    formalModuleEndToFormalGroupHom M f = f.toFormalGroupHom := rfl

/-- `formalModuleEndToFormalGroupHom M` is injective over any commutative ring `R`. -/
theorem formalModuleEndToFormalGroupHom_injective (M : FormalModule A F) :
    Function.Injective (formalModuleEndToFormalGroupHom M) :=
  FormalModuleHom.toFormalGroupHom_injective

/-- **Lubin–Tate centralizer characterization**: a formal group endomorphism
`f : TauCeti.FormalGroupHom F F` lies in the image of `formalModuleEndToFormalGroupHom M` if and
only if `f` commutes under composition with every scalar endomorphism `M.action a`. -/
theorem mem_range_formalModuleEndToFormalGroupHom_iff (M : FormalModule A F)
    (f : TauCeti.FormalGroupHom F F) :
    f ∈ Set.range (formalModuleEndToFormalGroupHom M) ↔
      ∀ a : A, f.comp (M.action a) = (M.action a).comp f :=
  ⟨fun ⟨g, hg⟩ a ↦ hg ▸ g.map_action a, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-- Combined injectivity and centralizer characterization of the forgetful ring homomorphism
`formalModuleEndToFormalGroupHom M : FormalModuleHom M M →+* TauCeti.FormalGroupHom F F`. -/
theorem formalModuleEnd_to_formalGroupHom (M : FormalModule A F) :
    Function.Injective (formalModuleEndToFormalGroupHom M) ∧
      ∀ g : TauCeti.FormalGroupHom F F,
        g ∈ Set.range (formalModuleEndToFormalGroupHom M) ↔
          ∀ a : A, g.comp (M.action a) = (M.action a).comp g :=
  ⟨formalModuleEndToFormalGroupHom_injective M, mem_range_formalModuleEndToFormalGroupHom_iff M⟩

/-- Every scalar endomorphism `M.action a` lies in the image of
`formalModuleEndToFormalGroupHom M`. -/
theorem action_mem_range_formalModuleEndToFormalGroupHom (M : FormalModule A F) (a : A) :
    M.action a ∈ Set.range (formalModuleEndToFormalGroupHom M) :=
  ⟨FormalModuleHom.actionHom M a, rfl⟩

/-- `PaperLib.FormalGroupHom.tangentRingHom` factors `FormalModuleHom.tangentAlgHom M` through
`formalModuleEndToFormalGroupHom M`. -/
theorem tangentRingHom_comp_formalModuleEndToFormalGroupHom (M : FormalModule A F) :
    PaperLib.FormalGroupHom.tangentRingHom.comp (formalModuleEndToFormalGroupHom M) =
      (FormalModuleHom.tangentAlgHom M).toRingHom :=
  RingHom.ext fun _ ↦ rfl

end ArbitraryCharacteristic

section ZEndomorphism

variable {R : Type*} [CommRing R]

/-- Over an arbitrary commutative ring `R`, the endomorphism ring of the canonical formal
`ℤ`-module `zFormalModule F` is canonically ring-isomorphic to `TauCeti.FormalGroupHom F F`. -/
noncomputable def zFormalModuleEndRingEquiv (F : FormalGroup R) [F.IsComm] :
    FormalModuleHom (zFormalModule F) (zFormalModule F) ≃+* TauCeti.FormalGroupHom F F where
  toEquiv := (zFormalModuleHomAddEquiv F F).toEquiv
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Applying `zFormalModuleEndRingEquiv F` extracts `toFormalGroupHom`. -/
@[simp, grind =] theorem zFormalModuleEndRingEquiv_apply (F : FormalGroup R) [F.IsComm]
    (f : FormalModuleHom (zFormalModule F) (zFormalModule F)) :
    zFormalModuleEndRingEquiv F f = f.toFormalGroupHom := rfl

/-- Applying `(zFormalModuleEndRingEquiv F).symm` promotes `f` to a `ℤ`-module endomorphism. -/
@[simp, grind =] theorem zFormalModuleEndRingEquiv_symm_apply (F : FormalGroup R) [F.IsComm]
    (f : TauCeti.FormalGroupHom F F) :
    (zFormalModuleEndRingEquiv F).symm f = formalGroupHomToZFormalModuleHom f := rfl

/-- Over an arbitrary commutative ring `R`, `formalModuleEndToFormalGroupHom` on
`zFormalModule F` is bijective. -/
theorem zFormalModuleEndToFormalGroupHom_bijective (F : FormalGroup R) [F.IsComm] :
    Function.Bijective (formalModuleEndToFormalGroupHom (zFormalModule F)) :=
  (zFormalModuleEndRingEquiv F).bijective

end ZEndomorphism

section CharacteristicZeroAndUniqueDiv

/-- Over `[HasUniqueDiv R]`, `PaperLib.FormalGroupHom.tangentRingHom` is injective. -/
theorem tangentRingHom_injective_of_hasUniqueDiv {R : Type*} [CommRing R] [HasUniqueDiv R]
    (F : FormalGroup R) [F.IsComm] :
    Function.Injective (PaperLib.FormalGroupHom.tangentRingHom (F := F)) :=
  PaperLib.FormalGroupHom.tangent_injective

/-- Over an integral domain `R` of characteristic zero (`[IsDomain R] [CharZero R]`),
`PaperLib.FormalGroupHom.tangentRingHom` is injective. -/
theorem tangentRingHom_injective_of_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (F : FormalGroup R) [F.IsComm] :
    Function.Injective (PaperLib.FormalGroupHom.tangentRingHom (F := F)) :=
  let _ := HasUniqueDiv.of_isTorsionFree R R
  PaperLib.FormalGroupHom.tangent_injective

/-- Over a `ℚ`-algebra `K` (`[Algebra ℚ K]`), `PaperLib.FormalGroupHom.tangentRingHom` is
injective. -/
theorem tangentRingHom_injective_of_ratAlgebra {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) [F.IsComm] :
    Function.Injective (PaperLib.FormalGroupHom.tangentRingHom (F := F)) :=
  let _ := HasUniqueDiv.of_isTorsionFree ℚ K
  PaperLib.FormalGroupHom.tangent_injective

/-- Over `[HasUniqueDiv R]`, `FormalModuleHom.tangentAlgHom M` is injective for every formal
`A`-module `M : FormalModule A F`. -/
theorem formalModuleEnd_tangentAlgHom_injective_of_hasUniqueDiv {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A R] [HasUniqueDiv R] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) :
    Function.Injective (FormalModuleHom.tangentAlgHom M) :=
  FormalModuleHom.tangentLinearMap_injective M M

/-- Over an integral domain `R` of characteristic zero (`[IsDomain R] [CharZero R]`),
`FormalModuleHom.tangentAlgHom M` is injective for every formal `A`-module `M`. -/
theorem formalModuleEnd_tangentAlgHom_injective_of_charZero {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A R] [IsDomain R] [CharZero R] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) :
    Function.Injective (FormalModuleHom.tangentAlgHom M) :=
  let _ := HasUniqueDiv.of_isTorsionFree R R
  FormalModuleHom.tangentLinearMap_injective M M

/-- Over an integral domain `R` of characteristic zero, endomorphisms of any commutative formal
group law `F` commute under composition. -/
theorem formalGroupEnd_mul_comm_of_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {F : FormalGroup R} [F.IsComm] (f g : TauCeti.FormalGroupHom F F) :
    f * g = g * f :=
  let _ := HasUniqueDiv.of_isTorsionFree R R
  PaperLib.FormalGroupHom.mul_comm_of_hasUniqueDiv f g

/-- Over an integral domain `R` of characteristic zero, endomorphisms of any formal `A`-module
`M` commute under composition. -/
theorem formalModuleEnd_mul_comm_of_charZero {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [IsDomain R] [CharZero R] {F : FormalGroup R} [F.IsComm] (M : FormalModule A F)
    (f g : FormalModuleHom M M) :
    f * g = g * f :=
  FormalModuleHom.toFormalGroupHom_injective (formalGroupEnd_mul_comm_of_charZero _ _)

/-- Over `[HasUniqueDiv R]`, `formalModuleEndToFormalGroupHom M` is bijective and coincides with
`FormalModuleHom.toFormalGroupEndRingEquiv M`. -/
theorem formalModuleEndToFormalGroupHom_bijective_of_hasUniqueDiv {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A R] [HasUniqueDiv R] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) :
    Function.Bijective (formalModuleEndToFormalGroupHom M) :=
  (FormalModuleHom.toFormalGroupEndRingEquiv M).bijective

/-- Over an integral domain `R` of characteristic zero (`[IsDomain R] [CharZero R]`),
`formalModuleEndToFormalGroupHom M` is bijective for every formal `A`-module `M`. -/
theorem formalModuleEndToFormalGroupHom_bijective_of_charZero {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A R] [IsDomain R] [CharZero R] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) :
    Function.Bijective (formalModuleEndToFormalGroupHom M) :=
  let _ := HasUniqueDiv.of_isTorsionFree R R
  (FormalModuleHom.toFormalGroupEndRingEquiv M).bijective

/-- Over an integral domain `R` of characteristic zero, every formal group endomorphism of `F`
automatically intertwines `M.action` and promotes to `FormalModuleHom M M`, giving a canonical
ring isomorphism `FormalModuleHom M M ≃+* TauCeti.FormalGroupHom F F`. -/
noncomputable def formalModuleEndRingEquivOfCharZero {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] [IsDomain R] [CharZero R] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) :
    FormalModuleHom M M ≃+* TauCeti.FormalGroupHom F F :=
  let _ := HasUniqueDiv.of_isTorsionFree R R
  FormalModuleHom.toFormalGroupEndRingEquiv M

/-- Applying `formalModuleEndRingEquivOfCharZero M` extracts `toFormalGroupHom`. -/
@[simp, grind =] theorem formalModuleEndRingEquivOfCharZero_apply {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A R] [IsDomain R] [CharZero R] {F : FormalGroup R} [F.IsComm]
    (M : FormalModule A F) (f : FormalModuleHom M M) :
    formalModuleEndRingEquivOfCharZero M f = f.toFormalGroupHom := rfl

/-- The underlying formal group endomorphism of
`(formalModuleEndRingEquivOfCharZero M).symm f` is `f`. -/
@[simp, grind =] theorem formalModuleEndRingEquivOfCharZero_symm_toFormalGroupHom
    {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [IsDomain R] [CharZero R]
    {F : FormalGroup R} [F.IsComm] (M : FormalModule A F) (f : TauCeti.FormalGroupHom F F) :
    ((formalModuleEndRingEquivOfCharZero M).symm f).toFormalGroupHom = f := rfl

/-- Over an integral domain `R` of characteristic zero, `TauCeti.FormalGroupHom 𝔾ₐ 𝔾ₐ` is
ring-isomorphic to `R` via the tangent map, with inverse
`PaperLib.FormalGroup.additiveSMulRingHom R`. -/
noncomputable def additiveEndRingEquivOfCharZero (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] :
    TauCeti.FormalGroupHom (FormalGroup.𝔾ₐ (R := R)) FormalGroup.𝔾ₐ ≃+* R :=
  let _ := HasUniqueDiv.of_isTorsionFree R R
  additiveEndRingEquiv

/-- Applying `additiveEndRingEquivOfCharZero R` extracts `PaperLib.FormalGroupHom.tangent f`. -/
@[simp, grind =] theorem additiveEndRingEquivOfCharZero_apply (R : Type*) [CommRing R]
    [IsDomain R] [CharZero R]
    (f : TauCeti.FormalGroupHom (FormalGroup.𝔾ₐ (R := R)) FormalGroup.𝔾ₐ) :
    additiveEndRingEquivOfCharZero R f = PaperLib.FormalGroupHom.tangent f := rfl

/-- The inverse of `additiveEndRingEquivOfCharZero R` agrees with
`PaperLib.FormalGroup.additiveSMulRingHom R`. -/
@[simp, grind =] theorem additiveEndRingEquivOfCharZero_symm_apply (R : Type*) [CommRing R]
    [IsDomain R] [CharZero R] (c : R) :
    (additiveEndRingEquivOfCharZero R).symm c = additiveSMulRingHom R c := rfl

/-- Over a `ℚ`-algebra `K` with `[Algebra A K]`, the tangent map induces an `A`-algebra
isomorphism `FormalModuleHom (FormalModule.ofRatAlgebra A F) (FormalModule.ofRatAlgebra A F)
≃ₐ[A] K`, sending `f ↦ f.tangent` and `c ↦ exp_F(c · log_F(X))`. -/
noncomputable def ratAlgebraFormalModuleEndAlgEquiv (A : Type*) [CommRing A] {K : Type*}
    [CommRing K] [Algebra ℚ K] [Algebra A K] (F : FormalGroup K) [F.IsComm] :
    FormalModuleHom (FormalModule.ofRatAlgebra A F) (FormalModule.ofRatAlgebra A F) ≃ₐ[A] K :=
  let t := FormalModuleHom.tangentAlgHom (FormalModule.ofRatAlgebra A F)
  { toFun := t
    invFun := fun c ↦
      let _ := HasUniqueDiv.of_isTorsionFree ℚ K
      FormalModuleHom.ofFormalGroupHom (FormalModule.ofRatAlgebra A F)
        (FormalModule.ofRatAlgebra A F)
        ((F.expHom.comp (additiveSMulHom c)).comp F.logHom)
    left_inv := fun f ↦ by
      let _ := HasUniqueDiv.of_isTorsionFree ℚ K
      apply FormalModuleHom.toFormalGroupHom_injective
      rw [FormalModuleHom.ofFormalGroupHom_toFormalGroupHom]
      ext1
      have hlog : PowerSeries.HasSubst F.log := .of_constantCoeff_zero F.constantCoeff_log
      have hsmul : PowerSeries.HasSubst (f.tangent • PowerSeries.X : PowerSeries K) :=
        (additiveSMulHom f.tangent).hasSubst
      have htf : t f = f.tangent := rfl
      rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.comp_toPowerSeries,
        F.expHom_toPowerSeries, F.logHom_toPowerSeries, htf,
        additiveSMulHom_toPowerSeries, PowerSeries.subst_comp_subst_apply hsmul hlog,
        PowerSeries.subst_smul hlog, PowerSeries.subst_X hlog, FormalModuleHom.tangent_def,
        PaperLib.FormalGroupHom.tangent_def]
      exact f.toFormalGroupHom.toPowerSeries_eq_subst_exp.symm
    right_inv := fun c ↦ by
      let _ := HasUniqueDiv.of_isTorsionFree ℚ K
      change ((FormalModuleHom.ofFormalGroupHom (FormalModule.ofRatAlgebra A F)
        (FormalModule.ofRatAlgebra A F)
        ((F.expHom.comp (additiveSMulHom c)).comp F.logHom))).tangent = c
      rw [FormalModuleHom.tangent_def, FormalModuleHom.ofFormalGroupHom_toFormalGroupHom,
        PaperLib.FormalGroupHom.tangent_comp, PaperLib.FormalGroupHom.tangent_comp,
        tangent_additiveSMulHom, PaperLib.FormalGroupHom.tangent_def,
        PaperLib.FormalGroupHom.tangent_def, F.expHom_toPowerSeries, F.logHom_toPowerSeries,
        F.coeff_one_exp, F.coeff_one_log, one_mul, mul_one]
    map_mul' := t.map_mul
    map_add' := t.map_add
    commutes' := t.commutes }

/-- Forward evaluation of `ratAlgebraFormalModuleEndAlgEquiv A F` extracts `f.tangent`. -/
@[simp, grind =] theorem ratAlgebraFormalModuleEndAlgEquiv_apply (A : Type*) [CommRing A]
    {K : Type*} [CommRing K] [Algebra ℚ K] [Algebra A K] (F : FormalGroup K) [F.IsComm]
    (f : FormalModuleHom (FormalModule.ofRatAlgebra A F) (FormalModule.ofRatAlgebra A F)) :
    ratAlgebraFormalModuleEndAlgEquiv A F f = f.tangent := rfl

/-- The inverse of `ratAlgebraFormalModuleEndAlgEquiv A F` sends `c : K` to the formal
endomorphism `exp_F(c · log_F(X))`. -/
@[simp, grind =] theorem ratAlgebraFormalModuleEndAlgEquiv_symm_toPowerSeries (A : Type*)
    [CommRing A] {K : Type*} [CommRing K] [Algebra ℚ K] [Algebra A K] (F : FormalGroup K)
    [F.IsComm] (c : K) :
    ((ratAlgebraFormalModuleEndAlgEquiv A F).symm c).toFormalGroupHom.toPowerSeries =
      PowerSeries.subst (c • F.log) F.exp := by
  let _ := HasUniqueDiv.of_isTorsionFree ℚ K
  have hlog : PowerSeries.HasSubst F.log := .of_constantCoeff_zero F.constantCoeff_log
  have hsmul : PowerSeries.HasSubst (c • PowerSeries.X : PowerSeries K) :=
    (additiveSMulHom c).hasSubst
  change ((F.expHom.comp (additiveSMulHom c)).comp F.logHom).toPowerSeries = _
  rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.comp_toPowerSeries,
    F.expHom_toPowerSeries, F.logHom_toPowerSeries, additiveSMulHom_toPowerSeries,
    PowerSeries.subst_comp_subst_apply hsmul hlog, PowerSeries.subst_smul hlog,
    PowerSeries.subst_X hlog]

end CharacteristicZeroAndUniqueDiv

end EndomorphismBridges

/-! ## Section 3: Point-Module, Adic-Ideal, and Rational Logarithm Functoriality -/

section PointModuleFunctoriality

section ZPointFunctoriality

variable {R : Type*} [CommRing R] {F G H : FormalGroup R} [F.IsComm] [G.IsComm] [H.IsComm]

/-- Given any homomorphism `f : TauCeti.FormalGroupHom F G` between commutative formal group laws
over `R` and any index type `σ : Type*`, induces the canonical `ℤ`-linear map
`(zFormalModule F).Point σ →ₗ[ℤ] (zFormalModule G).Point σ`. -/
noncomputable def pointModuleLinearMap (f : TauCeti.FormalGroupHom F G) (σ : Type*) :
    (zFormalModule F).Point σ →ₗ[ℤ] (zFormalModule G).Point σ :=
  (formalGroupHomToZFormalModuleHom f).toPointLinearMap σ

/-- The underlying formal-group point of `pointModuleLinearMap f σ x` is
`f.applyPoint x.toPoint`. -/
@[simp, grind =] theorem pointModuleLinearMap_apply_toPoint (f : TauCeti.FormalGroupHom F G)
    (σ : Type*) (x : (zFormalModule F).Point σ) :
    (pointModuleLinearMap f σ x).toPoint = f.applyPoint x.toPoint := rfl

/-- Existence and uniqueness of the `ℤ`-linear map `(zFormalModule F).Point σ →ₗ[ℤ]
(zFormalModule G).Point σ` induced by evaluation of `f : TauCeti.FormalGroupHom F G`. -/
theorem pointModule_functorial_of_formalGroupHom (f : TauCeti.FormalGroupHom F G) (σ : Type*) :
    ∃! L : (zFormalModule F).Point σ →ₗ[ℤ] (zFormalModule G).Point σ,
      ∀ x : (zFormalModule F).Point σ, (L x).toPoint = f.applyPoint x.toPoint :=
  ⟨pointModuleLinearMap f σ, fun _ ↦ rfl,
    fun _ hL ↦ LinearMap.ext fun x ↦ FormalModule.Point.ext (hL x)⟩

/-- `pointModuleLinearMap` sends `TauCeti.FormalGroupHom.id F` to `LinearMap.id`. -/
@[simp] theorem pointModuleLinearMap_id (F : FormalGroup R) [F.IsComm] (σ : Type*) :
    pointModuleLinearMap (TauCeti.FormalGroupHom.id F) σ = LinearMap.id :=
  LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

/-- `pointModuleLinearMap` respects composition of formal group homomorphisms. -/
@[simp] theorem pointModuleLinearMap_comp (g : TauCeti.FormalGroupHom G H)
    (f : TauCeti.FormalGroupHom F G) (σ : Type*) :
    pointModuleLinearMap (g.comp f) σ =
      (pointModuleLinearMap g σ).comp (pointModuleLinearMap f σ) :=
  LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

/-- `pointModuleLinearMap` is additive in `f : TauCeti.FormalGroupHom F G`. -/
@[simp] theorem pointModuleLinearMap_add (f g : TauCeti.FormalGroupHom F G) (σ : Type*) :
    pointModuleLinearMap (f + g) σ = pointModuleLinearMap f σ + pointModuleLinearMap g σ :=
  LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

/-- `pointModuleLinearMap` preserves negation of homomorphisms. -/
@[simp] theorem pointModuleLinearMap_neg (f : TauCeti.FormalGroupHom F G) (σ : Type*) :
    pointModuleLinearMap (-f) σ = -pointModuleLinearMap f σ :=
  LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

/-- `pointModuleLinearMap` preserves subtraction of homomorphisms. -/
@[simp] theorem pointModuleLinearMap_sub (f g : TauCeti.FormalGroupHom F G) (σ : Type*) :
    pointModuleLinearMap (f - g) σ = pointModuleLinearMap f σ - pointModuleLinearMap g σ :=
  LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

/-- Any formal group isomorphism `e : TauCeti.FormalGroupIso F G` induces a `ℤ`-linear equivalence
`(zFormalModule F).Point σ ≃ₗ[ℤ] (zFormalModule G).Point σ`. -/
noncomputable def pointModuleLinearEquiv (e : TauCeti.FormalGroupIso F G) (σ : Type*) :
    (zFormalModule F).Point σ ≃ₗ[ℤ] (zFormalModule G).Point σ :=
  LinearEquiv.ofLinearMap (pointModuleLinearMap e.toHom σ) (pointModuleLinearMap e.invHom σ)
    (by
      rw [← pointModuleLinearMap_comp, e.toHom_comp_invHom, pointModuleLinearMap_id])
    (by
      rw [← pointModuleLinearMap_comp, e.invHom_comp_toHom, pointModuleLinearMap_id])

/-- Forward evaluation of `pointModuleLinearEquiv e σ` applies
`pointModuleLinearMap e.toHom σ`. -/
@[simp] theorem pointModuleLinearEquiv_apply (e : TauCeti.FormalGroupIso F G) (σ : Type*)
    (x : (zFormalModule F).Point σ) :
    pointModuleLinearEquiv e σ x = pointModuleLinearMap e.toHom σ x := rfl

/-- Inverse evaluation of `pointModuleLinearEquiv e σ` applies
`pointModuleLinearMap e.invHom σ`. -/
@[simp] theorem pointModuleLinearEquiv_symm_apply (e : TauCeti.FormalGroupIso F G) (σ : Type*)
    (y : (zFormalModule G).Point σ) :
    (pointModuleLinearEquiv e σ).symm y = pointModuleLinearMap e.invHom σ y := rfl

section TopNilpotentAndIdeal

variable (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- Given `f : TauCeti.FormalGroupHom F G` between commutative formal group laws over `R`, induces
the canonical `ℤ`-linear map on topologically nilpotent points
`(zFormalModule F).TopNilpotentPoint B →ₗ[ℤ] (zFormalModule G).TopNilpotentPoint B`. -/
noncomputable def topNilpotentPointModuleLinearMap (f : TauCeti.FormalGroupHom F G) :
    (zFormalModule F).TopNilpotentPoint B →ₗ[ℤ] (zFormalModule G).TopNilpotentPoint B :=
  (formalGroupHomToZFormalModuleHom f).toTopNilpotentPointLinearMap B

/-- Underlying point of `topNilpotentPointModuleLinearMap B f x`. -/
@[simp, grind =] theorem topNilpotentPointModuleLinearMap_apply_toPoint
    (f : TauCeti.FormalGroupHom F G) (x : (zFormalModule F).TopNilpotentPoint B) :
    (topNilpotentPointModuleLinearMap B f x).toPoint =
      f.toTopNilpotentPointHom B x.toPoint := rfl

/-- `topNilpotentPointModuleLinearMap B` sends `TauCeti.FormalGroupHom.id F` to `LinearMap.id`. -/
@[simp] theorem topNilpotentPointModuleLinearMap_id (F : FormalGroup R) [F.IsComm] :
    topNilpotentPointModuleLinearMap B (TauCeti.FormalGroupHom.id F) = LinearMap.id :=
  LinearMap.ext fun _ ↦ FormalModule.TopNilpotentPoint.ext (by simp)

/-- `topNilpotentPointModuleLinearMap B` respects composition. -/
@[simp] theorem topNilpotentPointModuleLinearMap_comp (g : TauCeti.FormalGroupHom G H)
    (f : TauCeti.FormalGroupHom F G) :
    topNilpotentPointModuleLinearMap B (g.comp f) =
      (topNilpotentPointModuleLinearMap B g).comp (topNilpotentPointModuleLinearMap B f) :=
  LinearMap.ext fun _ ↦ FormalModule.TopNilpotentPoint.ext (by simp)

/-- Any formal group isomorphism `e : TauCeti.FormalGroupIso F G` induces a `ℤ`-linear equivalence
`(zFormalModule F).TopNilpotentPoint B ≃ₗ[ℤ] (zFormalModule G).TopNilpotentPoint B`. -/
noncomputable def topNilpotentPointModuleLinearEquiv (e : TauCeti.FormalGroupIso F G) :
    (zFormalModule F).TopNilpotentPoint B ≃ₗ[ℤ] (zFormalModule G).TopNilpotentPoint B :=
  LinearEquiv.ofLinearMap (topNilpotentPointModuleLinearMap B e.toHom)
    (topNilpotentPointModuleLinearMap B e.invHom)
    (by
      rw [← topNilpotentPointModuleLinearMap_comp, e.toHom_comp_invHom,
        topNilpotentPointModuleLinearMap_id])
    (by
      rw [← topNilpotentPointModuleLinearMap_comp, e.invHom_comp_toHom,
        topNilpotentPointModuleLinearMap_id])

/-- Forward evaluation of `topNilpotentPointModuleLinearEquiv B e`. -/
@[simp] theorem topNilpotentPointModuleLinearEquiv_apply (e : TauCeti.FormalGroupIso F G)
    (x : (zFormalModule F).TopNilpotentPoint B) :
    topNilpotentPointModuleLinearEquiv B e x =
      topNilpotentPointModuleLinearMap B e.toHom x := rfl

/-- Inverse evaluation of `topNilpotentPointModuleLinearEquiv B e`. -/
@[simp] theorem topNilpotentPointModuleLinearEquiv_symm_apply (e : TauCeti.FormalGroupIso F G)
    (y : (zFormalModule G).TopNilpotentPoint B) :
    (topNilpotentPointModuleLinearEquiv B e).symm y =
      topNilpotentPointModuleLinearMap B e.invHom y := rfl

variable {B}

/-- Given `f : TauCeti.FormalGroupHom F G` between commutative formal group laws over `R` and an
adic ideal `I : Ideal B`, induces the canonical `ℤ`-linear map
`(zFormalModule F).IdealPoint I →ₗ[ℤ] (zFormalModule G).IdealPoint I`. -/
noncomputable def idealPointModuleLinearMap (f : TauCeti.FormalGroupHom F G) (I : Ideal B)
    [Fact (IsAdic I)] :
    (zFormalModule F).IdealPoint I →ₗ[ℤ] (zFormalModule G).IdealPoint I :=
  (formalGroupHomToZFormalModuleHom f).toIdealPointLinearMap I

/-- Underlying point of `idealPointModuleLinearMap f I x`. -/
@[simp, grind =] theorem idealPointModuleLinearMap_apply_toPoint (f : TauCeti.FormalGroupHom F G)
    (I : Ideal B) [Fact (IsAdic I)] (x : (zFormalModule F).IdealPoint I) :
    (idealPointModuleLinearMap f I x).toPoint = f.toIdealPointHom I x.toPoint := rfl

/-- `idealPointModuleLinearMap` sends `TauCeti.FormalGroupHom.id F` to `LinearMap.id`. -/
@[simp] theorem idealPointModuleLinearMap_id (F : FormalGroup R) [F.IsComm] (I : Ideal B)
    [Fact (IsAdic I)] :
    idealPointModuleLinearMap (TauCeti.FormalGroupHom.id F) I = LinearMap.id :=
  LinearMap.ext fun _ ↦ FormalModule.IdealPoint.ext (by simp)

/-- `idealPointModuleLinearMap` respects composition. -/
@[simp] theorem idealPointModuleLinearMap_comp (g : TauCeti.FormalGroupHom G H)
    (f : TauCeti.FormalGroupHom F G) (I : Ideal B) [Fact (IsAdic I)] :
    idealPointModuleLinearMap (g.comp f) I =
      (idealPointModuleLinearMap g I).comp (idealPointModuleLinearMap f I) :=
  LinearMap.ext fun _ ↦ FormalModule.IdealPoint.ext (by simp)

/-- Any formal group isomorphism `e : TauCeti.FormalGroupIso F G` induces a `ℤ`-linear equivalence
`(zFormalModule F).IdealPoint I ≃ₗ[ℤ] (zFormalModule G).IdealPoint I`. -/
noncomputable def idealPointModuleLinearEquiv (e : TauCeti.FormalGroupIso F G) (I : Ideal B)
    [Fact (IsAdic I)] :
    (zFormalModule F).IdealPoint I ≃ₗ[ℤ] (zFormalModule G).IdealPoint I :=
  LinearEquiv.ofLinearMap (idealPointModuleLinearMap e.toHom I)
    (idealPointModuleLinearMap e.invHom I)
    (by
      rw [← idealPointModuleLinearMap_comp, e.toHom_comp_invHom, idealPointModuleLinearMap_id])
    (by
      rw [← idealPointModuleLinearMap_comp, e.invHom_comp_toHom, idealPointModuleLinearMap_id])

/-- Forward evaluation of `idealPointModuleLinearEquiv e I`. -/
@[simp] theorem idealPointModuleLinearEquiv_apply (e : TauCeti.FormalGroupIso F G) (I : Ideal B)
    [Fact (IsAdic I)] (x : (zFormalModule F).IdealPoint I) :
    idealPointModuleLinearEquiv e I x = idealPointModuleLinearMap e.toHom I x := rfl

/-- Inverse evaluation of `idealPointModuleLinearEquiv e I`. -/
@[simp] theorem idealPointModuleLinearEquiv_symm_apply (e : TauCeti.FormalGroupIso F G)
    (I : Ideal B) [Fact (IsAdic I)] (y : (zFormalModule G).IdealPoint I) :
    (idealPointModuleLinearEquiv e I).symm y = idealPointModuleLinearMap e.invHom I y := rfl

end TopNilpotentAndIdeal

end ZPointFunctoriality

section StrictModuleIsoAndRationalLinearization

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}

/-- Any strict formal `A`-module isomorphism `e : FormalModuleIso M N` has tangent scalar `1`. -/
@[simp] theorem strictFormalModuleIso_tangent (e : FormalModuleIso M N) [e.IsStrict] :
    e.toHom.tangent = 1 :=
  TauCeti.FormalGroupIso.IsStrict.coeff_one (f := e.toFormalGroupIso)

section TopologicalAndAdic

variable (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` induces an `A`-linear
equivalence `M.TopNilpotentPoint B ≃ₗ[A] N.TopNilpotentPoint B`. -/
noncomputable def formalModuleIsoTopNilpotentPointEquiv (e : FormalModuleIso M N) :
    M.TopNilpotentPoint B ≃ₗ[A] N.TopNilpotentPoint B :=
  e.toTopNilpotentPointLinearEquiv B

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` (in particular, any strict
isomorphism) preserves ideal membership `val ∈ I ↔ val ∈ I` on topologically nilpotent points. -/
theorem formalModuleIso_val_mem_ideal_iff (e : FormalModuleIso M N) (I : Ideal B)
    (x : M.TopNilpotentPoint B) :
    (e.toTopNilpotentPointLinearEquiv B x).toPoint.val ∈ I ↔ x.toPoint.val ∈ I :=
  e.toFormalGroupIso.val_toTopNilpotentPointHom_mem_iff I x.toPoint

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` induces an `A`-linear
equivalence on `𝔞`-torsion submodules `M.idealTorsion B 𝔞 ≃ₗ[A] N.idealTorsion B 𝔞`. -/
noncomputable def formalModuleIsoIdealTorsionEquiv (e : FormalModuleIso M N) (𝔞 : Ideal A) :
    M.idealTorsion B 𝔞 ≃ₗ[A] N.idealTorsion B 𝔞 :=
  e.idealTorsionLinearEquiv B 𝔞

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` induces an `A`-linear
equivalence on `a`-torsion submodules `M.elemTorsion B a ≃ₗ[A] N.elemTorsion B a`. -/
noncomputable def formalModuleIsoElemTorsionEquiv (e : FormalModuleIso M N) (a : A) :
    M.elemTorsion B a ≃ₗ[A] N.elemTorsion B a :=
  e.elemTorsionLinearEquiv B a

variable {B}

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` induces an `A`-linear
equivalence on adic-ideal points `M.IdealPoint I ≃ₗ[A] N.IdealPoint I`. -/
noncomputable def formalModuleIsoIdealPointEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] : M.IdealPoint I ≃ₗ[A] N.IdealPoint I :=
  e.toIdealPointLinearEquiv I

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` induces an `A`-linear
equivalence on adic-ideal `𝔞`-torsion submodules
`M.idealPointTorsion I 𝔞 ≃ₗ[A] N.idealPointTorsion I 𝔞`. -/
noncomputable def formalModuleIsoIdealPointTorsionEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (𝔞 : Ideal A) :
    M.idealPointTorsion I 𝔞 ≃ₗ[A] N.idealPointTorsion I 𝔞 :=
  e.idealPointTorsionLinearEquiv I 𝔞

/-- Any formal `A`-module isomorphism `e : FormalModuleIso M N` induces an `A`-linear
equivalence on adic-ideal `a`-torsion submodules
`M.idealPointElemTorsion I a ≃ₗ[A] N.idealPointElemTorsion I a`. -/
noncomputable def formalModuleIsoIdealPointElemTorsionEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (a : A) :
    M.idealPointElemTorsion I a ≃ₗ[A] N.idealPointElemTorsion I a :=
  e.idealPointElemTorsionLinearEquiv I a

end TopologicalAndAdic

/-- **Rational logarithm linearization on adic ideal points**: over a `ℚ`-algebra `K`, for any
commutative formal group law `F : FormalGroup K` and any adic ideal `I : Ideal B` of a complete
Hausdorff linearly topologized `K`-algebra `B`, composing `FormalModule.logIso K F` with
`FormalModule.additiveIdealPointLinearEquiv I` yields a canonical `K`-linear isomorphism
`(FormalModule.ofRatAlgebra K F).IdealPoint I ≃ₗ[K] I`. -/
noncomputable def ratAlgebraIdealPointLinearEquiv {K B : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) [F.IsComm] [CommRing B] [Algebra K B] [UniformSpace B]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [IsTopologicalRing B]
    [IsLinearTopology B B] (I : Ideal B) [Fact (IsAdic I)] :
    (FormalModule.ofRatAlgebra K F).IdealPoint I ≃ₗ[K] I :=
  ((FormalModule.logIso K F).toIdealPointLinearEquiv I).trans
    (FormalModule.additiveIdealPointLinearEquiv (R := K) I)

/-- Coercion to `B` of `ratAlgebraIdealPointLinearEquiv F I x` evaluates the formal logarithm
`F.logHom` on the underlying point `x`. -/
@[simp] theorem coe_ratAlgebraIdealPointLinearEquiv {K B : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) [F.IsComm] [CommRing B] [Algebra K B] [UniformSpace B]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [IsTopologicalRing B]
    [IsLinearTopology B B] (I : Ideal B) [Fact (IsAdic I)]
    (x : (FormalModule.ofRatAlgebra K F).IdealPoint I) :
    (ratAlgebraIdealPointLinearEquiv F I x : B) =
      (F.logHom.toTopNilpotentPointHom B x.toPoint.val).val := by
  simp [ratAlgebraIdealPointLinearEquiv]

end StrictModuleIsoAndRationalLinearization

section Witnesses

/-- **Concrete positive witness over `ℤ`**: on the multiplicative formal group law `𝔾ₘ` over `ℤ`,
1. `[2]_{𝔾ₘ}(X) = 2 X + X ^ 2` has leading linear coefficient `2` and quadratic coefficient `1`;
2. `PaperLib.FormalGroupHom.tangentRingHom` is injective on `TauCeti.FormalGroupHom 𝔾ₘ 𝔾ₘ`;
3. `pointModuleLinearMap ((zFormalModule 𝔾ₘ).action 2) Unit` acts nontrivially on the tautological
   univariate point in `Point Unit`. -/
theorem witness_int_multiplicative_zFormalModule :
    let M := zFormalModule (FormalGroup.𝔾ₘ (R := ℤ))
    (M.action 2).toPowerSeries = 2 * PowerSeries.X + PowerSeries.X ^ 2 ∧
      PowerSeries.coeff 1 (M.action 2).toPowerSeries = 2 ∧
      PowerSeries.coeff 2 (M.action 2).toPowerSeries = 1 ∧
      Function.Injective
        (PaperLib.FormalGroupHom.tangentRingHom (F := FormalGroup.𝔾ₘ (R := ℤ))) ∧
      ∃ x : M.Point Unit,
        x ≠ 0 ∧
        pointModuleLinearMap (M.action 2) Unit x ≠ 0 ∧
        (pointModuleLinearMap (M.action 2) Unit x).toPoint.val =
          2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  intro M
  have h2series : (M.action 2).toPowerSeries = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
    change (M.action ((2 : ℕ) : ℤ)).toPowerSeries = _
    rw [zFormalModule_action_natCast, FormalGroup.nsmulHom_toPowerSeries,
      FormalGroup.nsmulSeries_𝔾ₘ]
    ring
  have hc1 : PowerSeries.coeff 1 (M.action 2).toPowerSeries = 2 := by
    rw [h2series]
    simp [PowerSeries.coeff_X_pow]
  have hc2 : PowerSeries.coeff 2 (M.action 2).toPowerSeries = 1 := by
    rw [h2series]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hinj :
      Function.Injective
        (PaperLib.FormalGroupHom.tangentRingHom (F := FormalGroup.𝔾ₘ (R := ℤ))) :=
    tangentRingHom_injective_of_charZero (FormalGroup.𝔾ₘ (R := ℤ))
  let x : M.Point Unit := ⟨(FormalGroup.𝔾ₘ (R := ℤ)).tautologicalPoint⟩
  have hx_val :
      (pointModuleLinearMap (M.action 2) Unit x).toPoint.val =
        2 * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [pointModuleLinearMap_apply_toPoint,
      TauCeti.FormalGroupHom.applyPoint_val, FormalGroup.val_tautologicalPoint, h2series,
      PowerSeries.X_subst]
  refine ⟨h2series, hc1, hc2, hinj, x, ?_, ?_, hx_val⟩
  · intro hx0
    have hc := congrArg
      (fun p : M.Point Unit ↦ PowerSeries.coeff 1 p.toPoint.val) hx0
    simp [x] at hc
  · intro hfx0
    have hc := congrArg
      (fun p : M.Point Unit ↦ PowerSeries.coeff 1 p.toPoint.val) hfx0
    rw [hx_val] at hc
    simp [PowerSeries.coeff_X_pow] at hc

/-- **Sharp negative witness in characteristic `2` over `ZMod 2`**: the Frobenius endomorphism
`f(X) = X ^ 2` of `FormalGroup.𝔾ₐ` over `ZMod 2` is nonzero yet has tangent scalar `0`, proving
`¬ Function.Injective (PaperLib.FormalGroupHom.tangentRingHom (F := (FormalGroup.𝔾ₐ : FormalGroup
(ZMod 2))))`. -/
theorem witness_zmod_two_additive_frobenius_tangent_not_injective :
    (∃ f : TauCeti.FormalGroupHom (FormalGroup.𝔾ₐ (R := ZMod 2)) FormalGroup.𝔾ₐ,
        f.toPowerSeries = PowerSeries.X ^ 2 ∧ f ≠ 0 ∧
          PaperLib.FormalGroupHom.tangent f = 0) ∧
      ¬ Function.Injective
        (PaperLib.FormalGroupHom.tangentRingHom
          (F := (FormalGroup.𝔾ₐ : FormalGroup (ZMod 2)))) := by
  have htwoZ : (2 : ZMod 2) = 0 := by decide
  have htwoMv : (2 : MvPowerSeries (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (MvPowerSeries.C : ZMod 2 →+* _) 2, htwoZ, map_zero]
  let f : TauCeti.FormalGroupHom (FormalGroup.𝔾ₐ (R := ZMod 2)) FormalGroup.𝔾ₐ :=
    { toPowerSeries := PowerSeries.X ^ 2
      zero_constantCoeff := by simp
      hom := TauCeti.FormalGroupHom.hom_additive_iff.mpr <| by
        have hF : PowerSeries.HasSubst (FormalGroup.𝔾ₐ (R := ZMod 2)).toPowerSeries :=
          .of_constantCoeff_zero (FormalGroup.𝔾ₐ (R := ZMod 2)).zero_constantCoeff
        rw [PowerSeries.subst_pow hF, PowerSeries.subst_X hF,
          PowerSeries.subst_pow (PowerSeries.HasSubst.X 0),
          PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
          PowerSeries.subst_pow (PowerSeries.HasSubst.X 1),
          PowerSeries.subst_X (PowerSeries.HasSubst.X 1),
          FormalGroup.𝔾ₐ_toPowerSeries, add_sq, htwoMv, zero_mul, zero_mul, _root_.add_zero] }
  have hfps : f.toPowerSeries = PowerSeries.X ^ 2 := rfl
  have hfne : f ≠ 0 := fun hf0 ↦ by
    have hc := congrArg (fun k ↦ PowerSeries.coeff 2 k.toPowerSeries) hf0
    simp [hfps, PowerSeries.coeff_X_pow] at hc
  have hftan : PaperLib.FormalGroupHom.tangent f = 0 := by
    simp [PaperLib.FormalGroupHom.tangent_def, hfps, PowerSeries.coeff_X_pow]
  refine ⟨⟨f, hfps, hfne, hftan⟩, fun hinj ↦ hfne (hinj ?_)⟩
  simp [hftan]

end Witnesses

end PointModuleFunctoriality

end RingTheory.FormalGroupInterop
