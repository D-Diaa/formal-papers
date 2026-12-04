/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Module.FormalGroupsModules.FrobeniusSeries
public import PaperLib.Algebra.Module.FormalGroupsModules.PointModule

import TauCeti.RingTheory.Huber.Padic.Basic

/-!
# Lubin–Tate Formal $A$-Modules, Endomorphism Algebras, and Division Towers

Let $A$ be a commutative ring, $p$ a prime number, $r \in \mathbb{N}$, and $\pi \in A$ a
Lubin–Tate uniformizer of parameters $(p, r)$ (`PaperLib.IsLubinTateUniformizer p r π`).
Combining `PaperLib.FormalGroup.FormalModule` and its point and torsion modules with
`PaperLib.FrobeniusSeries`, this module develops Lubin–Tate formal $A$-modules, their
characteristic-free endomorphism algebras and strict isomorphisms, and their $\pi^n$-division
towers unconditionally under standard Lean axioms:

1. **Lubin–Tate formal $A$-modules and the cyclotomic formal module**:
   `PaperLib.FrobeniusSeries.formalModule` on `f.formalGroup` (`[a]_f = f.intertwineHom f a`,
   `[π]_f(T) = f(T)`), base change `PaperLib.FrobeniusSeries.baseChangeFormalModule`, and
   `PaperLib.FormalGroup.multiplicativeFormalModule` /
   `PaperLib.FormalGroup.padicMultiplicativeFormalModule` on `FormalGroup.𝔾ₘ`.
2. **Intertwining module morphisms, characteristic-free `Hom_A` linearity, and unique strict
   isomorphism**: `PaperLib.FrobeniusSeries.intertwineModuleHom`, characteristic-free
   $\pi$-equivariance rigidity (`PaperLib.FrobeniusSeries.eq_intertwineHom_of_commute_pi`,
   `PaperLib.FrobeniusSeries.eq_intertwineModuleHom`), `PaperLib.FrobeniusSeries.homLinearEquiv`,
   and the unique strict isomorphism `PaperLib.FrobeniusSeries.strictModuleIso`.
3. **Endomorphism $A$-algebras, automorphisms, and torsion-free full endomorphism rings**:
   characteristic-free commutativity of `PaperLib.FormalGroup.FormalModuleHom`,
   `PaperLib.FrobeniusSeries.endAlgEquiv`, `PaperLib.FrobeniusSeries.endRingEquiv`,
   `PaperLib.FrobeniusSeries.autUnitsEquiv`, `PaperLib.FrobeniusSeries.autEquiv`, and
   torsion-free upgrades `PaperLib.FrobeniusSeries.formalGroupHomAddEquiv` and
   `PaperLib.FrobeniusSeries.formalGroupEndRingEquiv` (plus the `ℤ_[p]` specialization).
4. **Lubin–Tate $\pi^n$-torsion modules $\Lambda_{f, n}$ and division towers**:
   `PaperLib.FrobeniusSeries.piPowTorsion` and `PaperLib.FrobeniusSeries.idealPiPowTorsion`,
   iterated Frobenius-series characterizations, filtrations, $\pi$-transition maps and exact
   kernels, $(A / (\pi^n))$-module structures, model-independence along
   `PaperLib.FrobeniusSeries.strictModuleIso`, and cyclotomic $p^n$-th root-of-unity
   characterizations.

## Main definitions

- `PaperLib.FrobeniusSeries.formalModule`, `PaperLib.FrobeniusSeries.baseChangeFormalModule`,
  `PaperLib.FormalGroup.multiplicativeFormalModule`,
  `PaperLib.FormalGroup.padicMultiplicativeFormalModule`: Lubin–Tate formal $A$-module
  structures, base change, and cyclotomic formal module on `𝔾ₘ`.
- `PaperLib.FrobeniusSeries.intertwineModuleHom`, `PaperLib.FrobeniusSeries.homLinearEquiv`,
  `PaperLib.FrobeniusSeries.strictModuleIso`: intertwining formal $A$-module homomorphisms,
  linear isomorphism with `A`, and canonical strict isomorphisms.
- `PaperLib.FrobeniusSeries.instCommRingFormalModuleEnd`,
  `PaperLib.FrobeniusSeries.endAlgEquiv`, `PaperLib.FrobeniusSeries.endRingEquiv`,
  `PaperLib.FrobeniusSeries.autUnitsEquiv`, `PaperLib.FrobeniusSeries.autEquiv`,
  `PaperLib.FrobeniusSeries.formalGroupHomAddEquiv`,
  `PaperLib.FrobeniusSeries.formalGroupEndRingEquiv`,
  `PaperLib.FrobeniusSeries.padicIntFormalGroupEndRingEquiv`: endomorphism algebras,
  automorphism groups, and torsion-free full formal-group endomorphism identifications.
- `PaperLib.FrobeniusSeries.iterSeries`, `PaperLib.FrobeniusSeries.piPowTorsion`,
  `PaperLib.FrobeniusSeries.idealPiPowTorsion`,
  `PaperLib.FrobeniusSeries.piTransitionLinearMap`,
  `PaperLib.FrobeniusSeries.idealPiTransitionLinearMap`,
  `PaperLib.FrobeniusSeries.piPowTorsionQuotientModule`,
  `PaperLib.FrobeniusSeries.idealPiPowTorsionQuotientModule`,
  `PaperLib.FrobeniusSeries.piPowTorsionLinearEquiv`,
  `PaperLib.FrobeniusSeries.idealPiPowTorsionLinearEquiv`: iterated Frobenius series,
  $\pi^n$-torsion division towers, $\pi$-transition maps, quotient module actions, and
  model-independence equivalences.

## Main results

- `PaperLib.FrobeniusSeries.eq_intertwineHom_of_commute_pi`,
  `PaperLib.FrobeniusSeries.eq_intertwineModuleHom`,
  `PaperLib.FrobeniusSeries.eq_strictModuleIso`: characteristic-free rigidity and uniqueness of
  strict Lubin–Tate formal $A$-module isomorphisms.
- `PaperLib.FrobeniusSeries.endFormalModule_mul_comm`,
  `PaperLib.FrobeniusSeries.eq_intertwineHom_of_hasUniqueDiv`,
  `PaperLib.FrobeniusSeries.eq_strictIso_of_hasUniqueDiv`: commutativity of endomorphisms and
  torsion-free formal-group rigidity.
- `PaperLib.FormalGroup.FormalModule.IdealPoint.subtypeLinearMap_injective`: injectivity of
  the canonical inclusion of adic-ideal points into topologically nilpotent points.
- `PaperLib.FrobeniusSeries.mem_piPowTorsion_iff_eval₂_iterSeries_eq_zero`,
  `PaperLib.FrobeniusSeries.map_subtype_ker_piTransitionLinearMap`,
  `PaperLib.FrobeniusSeries.mem_idealPiPowTorsion_iff_eval₂_iterSeries_eq_zero`,
  `PaperLib.FrobeniusSeries.map_subtype_ker_idealPiTransitionLinearMap`,
  `PaperLib.FrobeniusSeries.mem_cyclotomic_piPowTorsion_iff`,
  `PaperLib.FrobeniusSeries.mem_cyclotomic_idealPiPowTorsion_iff`: iterated-series and
  $p^n$-th root-of-unity characterizations of the Lubin–Tate division tower.

## References

* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978] (1978), Pure and Applied
  Mathematics 78, Academic Press, New York-London, Ch. I, Section 4; Ch. IV, Section 21,
  ISBN 0-12-335150-2, MR506881, Zbl 0454.14020.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Ch. V, Section 1, doi:10.1007/978-3-662-03983-0,
  ISBN 3-540-65399-6.
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) 81
  (1965), 380–387.

## Tags

Lubin-Tate, formal module, Frobenius series, division tower, formal group
-/

public section

open MvPowerSeries _root_.FormalGroup
open PaperLib.FormalGroup (FormalModule FormalModuleHom FormalModuleIso)
open scoped PaperLib.FormalGroupHom

namespace PaperLib

/-! ### 1. Lubin–Tate formal $A$-modules, base change, and the cyclotomic formal module -/

namespace FrobeniusSeries

section FormalModule

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]
  (f : FrobeniusSeries p r π)

/-- The **Lubin–Tate formal $A$-module** `M_f` on `f.formalGroup` over `A`. -/
noncomputable def formalModule : FormalModule A f.formalGroup where
  action :=
    { toFun := f.intertwineHom f
      map_one' := f.intertwineHom_self_one.trans FormalGroupHom.one_def.symm
      map_mul' := fun a b ↦
        (f.intertwineHom_comp f f a b).symm.trans (FormalGroupHom.mul_def _ _).symm
      map_zero' := TauCeti.FormalGroupHom.ext
        ((f.intertwineHom_zero f).trans FormalGroupHom.zero_toPowerSeries.symm)
      map_add' := fun a b ↦ TauCeti.FormalGroupHom.ext <| by
        rw [f.intertwineHom_add f a b, FormalGroupHom.add_toPowerSeries] }
  tangent_action a := by
    rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, FormalGroupHom.tangent_def,
      f.coeff_one_intertwineHom f a, Algebra.algebraMap_self, RingHom.id_apply]

/-- The `A`-action of `formalModule f` sends `a` to `f.intertwineHom f a`. -/
@[simp, grind =] theorem formalModule_action (a : A) :
    (formalModule f).action a = f.intertwineHom f a := by rfl

/-- In `formalModule f`, the uniformizer `π` acts by `[π]_f(T) = f(T)`. -/
theorem formalModule_action_pi_toPowerSeries :
    ((formalModule f).action π).toPowerSeries = f.toPowerSeries := f.intertwineHom_pi

/-- Base-changed Lubin–Tate formal $A$-module `M_{f, R}` on `f.formalGroup.map (algebraMap A R)`. -/
noncomputable def baseChangeFormalModule (R : Type*) [CommRing R] [Algebra A R] :
    FormalModule A (f.formalGroup.map (algebraMap A R)) := (formalModule f).map (Algebra.ofId A R)

/-- Unfold `baseChangeFormalModule f R` as `(formalModule f).map (Algebra.ofId A R)`. -/
theorem baseChangeFormalModule_def (R : Type*) [CommRing R] [Algebra A R] :
    baseChangeFormalModule f R = (formalModule f).map (Algebra.ofId A R) := by rfl

/-- The action of `a : A` on `baseChangeFormalModule f R` is the base change of
`f.intertwineHom f a`. -/
@[simp, grind =] theorem baseChangeFormalModule_action (R : Type*) [CommRing R] [Algebra A R]
    (a : A) :
    (baseChangeFormalModule f R).action a = (f.intertwineHom f a).map (algebraMap A R) := by
  rfl

/-- Base-changing `formalModule f` along `A → A` recovers `formalModule f`. -/
theorem baseChangeFormalModule_self :
    (baseChangeFormalModule f A : FormalModule A f.formalGroup) = formalModule f :=
  (formalModule f).map_id

end FormalModule

end FrobeniusSeries

namespace FormalGroup

section CyclotomicFormalModule

variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [IsLubinTateUniformizer p 1 (p : A)]

/-- Cyclotomic formal $A$-module structure on `𝔾ₘ` obtained by transporting
`PaperLib.FrobeniusSeries.formalModule (PaperLib.FrobeniusSeries.cyclotomic A p)` along
`PaperLib.FrobeniusSeries.formalGroup_cyclotomic`. -/
noncomputable def multiplicativeFormalModule : FormalModule A (𝔾ₘ (R := A)) :=
  (PaperLib.FrobeniusSeries.formalModule (FrobeniusSeries.cyclotomic A p)).ofFormalGroupIso
    <| .ofSubstEqX
      ((TauCeti.FormalGroupHom.id 𝔾ₘ).ofSourceEq
        (FrobeniusSeries.formalGroup_cyclotomic A p).symm)
      ((TauCeti.FormalGroupHom.id _).ofSourceEq (FrobeniusSeries.formalGroup_cyclotomic A p))
      (by simp [PowerSeries.X_subst]) (by simp [PowerSeries.X_subst])

/-- The underlying power series of `(multiplicativeFormalModule A p).action a` agrees with the
cyclotomic intertwining endomorphism for `a`. -/
@[simp, grind =] theorem multiplicativeFormalModule_action_toPowerSeries (a : A) :
    ((multiplicativeFormalModule A p).action a).toPowerSeries =
      ((FrobeniusSeries.cyclotomic A p).intertwineHom
        (FrobeniusSeries.cyclotomic A p) a).toPowerSeries := by
  have hsub := ((FrobeniusSeries.cyclotomic A p).intertwineHom
    (FrobeniusSeries.cyclotomic A p) a).hasSubst
  simp [multiplicativeFormalModule, PowerSeries.X_subst, PowerSeries.subst_X hsub]

/-- On `multiplicativeFormalModule A p`, every natural number `n : ℕ` acts by `𝔾ₘ.nsmulHom n`. -/
theorem multiplicativeFormalModule_action_natCast (n : ℕ) :
    (multiplicativeFormalModule A p).action (n : A) = (𝔾ₘ (R := A)).nsmulHom n :=
  (multiplicativeFormalModule A p).action_natCast n

/-- On `multiplicativeFormalModule A p`, `(n : A)` acts by `(1 + X) ^ n - 1`. -/
theorem multiplicativeFormalModule_action_natCast_toPowerSeries (n : ℕ) :
    ((multiplicativeFormalModule A p).action (n : A)).toPowerSeries =
      (1 + PowerSeries.X) ^ n - 1 := by
  rw [multiplicativeFormalModule_action_natCast, nsmulHom_toPowerSeries, nsmulSeries_𝔾ₘ]

end CyclotomicFormalModule

section PadicCyclotomicFormalModule

variable (p : ℕ) [Fact p.Prime]

/-- The canonical cyclotomic formal `ℤ_[p]`-module structure on `𝔾ₘ` over `ℤ_[p]`. -/
noncomputable def padicMultiplicativeFormalModule : FormalModule ℤ_[p] (𝔾ₘ (R := ℤ_[p])) :=
  multiplicativeFormalModule ℤ_[p] p

/-- Unfold `padicMultiplicativeFormalModule p` as `multiplicativeFormalModule ℤ_[p] p`. -/
theorem padicMultiplicativeFormalModule_def :
    padicMultiplicativeFormalModule p = multiplicativeFormalModule ℤ_[p] p := by rfl

/-- The underlying power series of `(padicMultiplicativeFormalModule p).action a` agrees with the
`ℤ_[p]`-cyclotomic intertwining endomorphism for `a`. -/
@[simp] theorem padicMultiplicativeFormalModule_action_toPowerSeries (a : ℤ_[p]) :
    ((padicMultiplicativeFormalModule p).action a).toPowerSeries =
      ((FrobeniusSeries.cyclotomic ℤ_[p] p).intertwineHom
        (FrobeniusSeries.cyclotomic ℤ_[p] p) a).toPowerSeries :=
  multiplicativeFormalModule_action_toPowerSeries ℤ_[p] p a

/-- Over `ℤ_[p]`, `(n : ℤ_[p])` acts on `padicMultiplicativeFormalModule p` by `(1 + X) ^ n - 1`. -/
theorem padicMultiplicativeFormalModule_action_natCast_toPowerSeries (n : ℕ) :
    ((padicMultiplicativeFormalModule p).action (n : ℤ_[p])).toPowerSeries =
      (1 + PowerSeries.X) ^ n - 1 :=
  multiplicativeFormalModule_action_natCast_toPowerSeries ℤ_[p] p n

end PadicCyclotomicFormalModule

end FormalGroup

namespace FrobeniusSeries

/-! ### 2. Intertwining module morphisms, characteristic-free linearity, and strict isomorphisms -/

section ModuleHomAndIso

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]

/-- The Lubin–Tate intertwining homomorphism `[a]_{g, f}` upgraded to a `FormalModuleHom`. -/
noncomputable def intertwineModuleHom (f g : FrobeniusSeries p r π) (a : A) :
    FormalModuleHom (formalModule g) (formalModule f) :=
  ⟨f.intertwineHom g a, fun b ↦ by
    rw [formalModule_action, formalModule_action, f.intertwineHom_comp,
      f.intertwineHom_comp, mul_comm]⟩

/-- The underlying formal-group homomorphism of `intertwineModuleHom f g a` is
`f.intertwineHom g a`. -/
@[simp, grind =] theorem intertwineModuleHom_toFormalGroupHom (f g : FrobeniusSeries p r π)
    (a : A) : (intertwineModuleHom f g a).toFormalGroupHom = f.intertwineHom g a := by rfl

/-- The tangent scalar of `intertwineModuleHom f g a` is `a`. -/
@[simp, grind =] theorem tangent_intertwineModuleHom (f g : FrobeniusSeries p r π) (a : A) :
    (intertwineModuleHom f g a).tangent = a := by
  rw [FormalModuleHom.tangent_def, FormalGroupHom.tangent_def,
    intertwineModuleHom_toFormalGroupHom, f.coeff_one_intertwineHom]

/-- Intertwining by `0` gives the zero formal-module homomorphism. -/
@[simp, grind =] theorem intertwineModuleHom_zero (f g : FrobeniusSeries p r π) :
    intertwineModuleHom f g 0 = 0 := by
  ext : 2
  rw [intertwineModuleHom_toFormalGroupHom, f.intertwineHom_zero,
    FormalModuleHom.zero_toFormalGroupHom, FormalGroupHom.zero_toPowerSeries]

/-- Intertwining `f` with itself by `1` gives the identity formal-module homomorphism. -/
@[simp, grind =] theorem intertwineModuleHom_self_one (f : FrobeniusSeries p r π) :
    intertwineModuleHom f f 1 = .id (formalModule f) := by ext1; simp

/-- Intertwining formal-module homomorphisms are additive in the scalar parameter. -/
@[simp, grind =] theorem intertwineModuleHom_add (f g : FrobeniusSeries p r π) (a b : A) :
    intertwineModuleHom f g (a + b) =
      intertwineModuleHom f g a + intertwineModuleHom f g b := by
  ext : 2
  rw [intertwineModuleHom_toFormalGroupHom, FormalModuleHom.add_toFormalGroupHom,
    FormalGroupHom.add_toPowerSeries, f.intertwineHom_add g a b]
  rfl

/-- Composition of intertwining formal-module homomorphisms multiplies their scalar parameters. -/
@[simp, grind =] theorem intertwineModuleHom_comp (f g h : FrobeniusSeries p r π) (a b : A) :
    (intertwineModuleHom f g a).comp (intertwineModuleHom g h b) =
      intertwineModuleHom f h (a * b) := by ext1; simp

/-- Scalar multiplication on `intertwineModuleHom f g a` multiplies the parameter by `c`. -/
@[simp, grind =] theorem intertwineModuleHom_smul (f g : FrobeniusSeries p r π) (c a : A) :
    c • intertwineModuleHom f g a = intertwineModuleHom f g (c * a) := by ext1; simp

/-- Intertwining by `-a` negates `intertwineModuleHom f g a`. -/
@[simp, grind =] theorem intertwineModuleHom_neg (f g : FrobeniusSeries p r π) (a : A) :
    intertwineModuleHom f g (-a) = -intertwineModuleHom f g a := by
  rw [eq_neg_iff_add_eq_zero, ← intertwineModuleHom_add, neg_add_cancel,
    intertwineModuleHom_zero]

/-- Intertwining formal-module homomorphisms preserve subtraction in the scalar parameter. -/
@[simp, grind =] theorem intertwineModuleHom_sub (f g : FrobeniusSeries p r π) (a b : A) :
    intertwineModuleHom f g (a - b) =
      intertwineModuleHom f g a - intertwineModuleHom f g b := by
  rw [sub_eq_add_neg, intertwineModuleHom_add, intertwineModuleHom_neg, ← sub_eq_add_neg]

/-- For `g = f`, `intertwineModuleHom f f a` equals
`FormalModuleHom.actionHom (formalModule f) a`. -/
theorem intertwineModuleHom_self_eq_actionHom (f : FrobeniusSeries p r π) (a : A) :
    intertwineModuleHom f f a = FormalModuleHom.actionHom (formalModule f) a := by ext1; rfl

/-- **Characteristic-free $\pi$-equivariance rigidity.** Over any commutative ring `A` with
Lubin–Tate uniformizer `π` (without `[HasUniqueDiv A]`), any formal group homomorphism
`φ : g.formalGroup → f.formalGroup` intertwining the `π`-action equals
`f.intertwineHom g (FormalGroupHom.tangent φ)`. -/
theorem eq_intertwineHom_of_commute_pi (f g : FrobeniusSeries p r π)
    {φ : TauCeti.FormalGroupHom g.formalGroup f.formalGroup}
    (hπ : φ.comp ((formalModule g).action π) = ((formalModule f).action π).comp φ) :
    φ = f.intertwineHom g (FormalGroupHom.tangent φ) := by
  apply TauCeti.FormalGroupHom.ext
  refine f.eq_intertwineHom_of_commute g (FormalGroupHom.tangent φ) φ.zero_constantCoeff
    (FormalGroupHom.tangent_def φ).symm ?_
  simpa only [TauCeti.FormalGroupHom.comp_toPowerSeries, formalModule_action,
    intertwineHom_pi] using congrArg TauCeti.FormalGroupHom.toPowerSeries hπ.symm

/-- **Characteristic-free classification of Lubin–Tate formal $A$-module homomorphisms.** Every
`φ : FormalModuleHom (formalModule g) (formalModule f)` equals
`intertwineModuleHom f g φ.tangent`. -/
theorem eq_intertwineModuleHom (f g : FrobeniusSeries p r π)
    (φ : FormalModuleHom (formalModule g) (formalModule f)) :
    φ = intertwineModuleHom f g φ.tangent := by
  ext1; rw [intertwineModuleHom_toFormalGroupHom, FormalModuleHom.tangent_def]
  exact eq_intertwineHom_of_commute_pi f g (φ.map_action π)

/-- Canonical $A$-linear equivalence
`A ≃ₗ[A] FormalModuleHom (formalModule g) (formalModule f)`. -/
noncomputable def homLinearEquiv (f g : FrobeniusSeries p r π) :
    A ≃ₗ[A] FormalModuleHom (formalModule g) (formalModule f) where
  toFun := intertwineModuleHom f g
  invFun := FormalModuleHom.tangentLinearMap (formalModule g) (formalModule f)
  left_inv a := by simp
  right_inv φ := (eq_intertwineModuleHom f g φ).symm
  map_add' := intertwineModuleHom_add f g
  map_smul' c a := by simp [smul_eq_mul]

/-- Applying `homLinearEquiv f g` to `a : A` yields `intertwineModuleHom f g a`. -/
@[simp, grind =] theorem homLinearEquiv_apply (f g : FrobeniusSeries p r π) (a : A) :
    homLinearEquiv f g a = intertwineModuleHom f g a := by rfl

/-- Applying `(homLinearEquiv f g).symm` to `φ` extracts `φ.tangent`. -/
@[simp, grind =] theorem homLinearEquiv_symm_apply (f g : FrobeniusSeries p r π)
    (φ : FormalModuleHom (formalModule g) (formalModule f)) :
    (homLinearEquiv f g).symm φ = φ.tangent := by rfl

/-- The inverse underlying `A`-linear map of `homLinearEquiv f g` is `tangentLinearMap`. -/
theorem homLinearEquiv_symm_toLinearMap (f g : FrobeniusSeries p r π) :
    (homLinearEquiv f g).symm.toLinearMap =
      FormalModuleHom.tangentLinearMap (formalModule g) (formalModule f) := by rfl

/-- The canonical strict isomorphism `formalModule g ≅ formalModule f` upgrading
`f.strictIso g`. -/
noncomputable def strictModuleIso (f g : FrobeniusSeries p r π) :
    FormalModuleIso (formalModule g) (formalModule f) :=
  ⟨f.strictIso g, fun a ↦ by
    rw [strictIso_toHom]
    exact (intertwineModuleHom f g 1).map_action a⟩

/-- The underlying formal-group isomorphism of `strictModuleIso f g` is `f.strictIso g`. -/
@[simp, grind =] theorem strictModuleIso_toFormalGroupIso (f g : FrobeniusSeries p r π) :
    (strictModuleIso f g).toFormalGroupIso = f.strictIso g := by rfl

/-- The forward homomorphism of `strictModuleIso f g` is `intertwineModuleHom f g 1`. -/
@[simp] theorem strictModuleIso_toHom (f g : FrobeniusSeries p r π) :
    (strictModuleIso f g).toHom = intertwineModuleHom f g 1 := by ext1; simp

/-- The inverse homomorphism of `strictModuleIso f g` is `intertwineModuleHom g f 1`. -/
@[simp] theorem strictModuleIso_invHom (f g : FrobeniusSeries p r π) :
    (strictModuleIso f g).invHom = intertwineModuleHom g f 1 := by ext1; simp

/-- `strictModuleIso f g` is strict. -/
instance instIsStrictStrictModuleIso (f g : FrobeniusSeries p r π) :
    (strictModuleIso f g).IsStrict := inferInstanceAs (f.strictIso g).IsStrict

/-- The canonical strict self-isomorphism of `formalModule f` is reflexivity. -/
@[simp, grind =] theorem strictModuleIso_self (f : FrobeniusSeries p r π) :
    strictModuleIso f f = .refl (formalModule f) := by ext1; simp

/-- The inverse of `strictModuleIso f g` is `strictModuleIso g f`. -/
@[simp, grind =] theorem strictModuleIso_symm (f g : FrobeniusSeries p r π) :
    (strictModuleIso f g).symm = strictModuleIso g f := by ext1; simp

/-- Transitivity of canonical strict Lubin–Tate formal `A`-module isomorphisms. -/
theorem strictModuleIso_trans (f g h : FrobeniusSeries p r π) :
    (strictModuleIso g h).trans (strictModuleIso f g) = strictModuleIso f h := by
  ext1; simp [strictIso_trans]

/-- **Uniqueness of strict Lubin–Tate formal $A$-module isomorphisms.** -/
theorem eq_strictModuleIso (f g : FrobeniusSeries p r π)
    (e : FormalModuleIso (formalModule g) (formalModule f)) [e.IsStrict] :
    e = strictModuleIso f g := by
  apply FormalModuleIso.ext; apply TauCeti.FormalGroupIso.ext
  have htan : e.toHom.tangent = 1 := by
    rw [FormalModuleHom.tangent_def, FormalGroupHom.tangent_def,
      FormalModuleIso.toHom_toFormalGroupHom]
    exact TauCeti.FormalGroupIso.IsStrict.coeff_one (f := e.toFormalGroupIso)
  have hhom := eq_intertwineModuleHom f g e.toHom; rw [htan] at hhom
  simpa only [FormalModuleIso.toHom_toFormalGroupHom, strictModuleIso_toFormalGroupIso,
    strictIso_toHom, intertwineModuleHom_toFormalGroupHom] using
    congrArg FormalModuleHom.toFormalGroupHom hhom

end ModuleHomAndIso

/-! ### 3. Endomorphism $A$-algebras, automorphisms, and torsion-free upgrade -/

section EndomorphismAlgebra

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]
  (f : FrobeniusSeries p r π)

/-- Endomorphisms of a Lubin–Tate formal $A$-module commute in arbitrary characteristic. -/
theorem endFormalModule_mul_comm (φ ψ : FormalModuleHom (formalModule f) (formalModule f)) :
    φ * ψ = ψ * φ := by
  rw [eq_intertwineModuleHom f f φ, eq_intertwineModuleHom f f ψ, FormalModuleHom.mul_def,
    FormalModuleHom.mul_def, intertwineModuleHom_comp, intertwineModuleHom_comp, mul_comm]

/-- `FormalModuleHom (formalModule f) (formalModule f)` is a commutative ring in all
characteristics. -/
noncomputable instance instCommRingFormalModuleEnd :
    CommRing (FormalModuleHom (formalModule f) (formalModule f)) :=
  { FormalModuleHom.instRing with mul_comm := endFormalModule_mul_comm f }

/-- **Lubin–Tate endomorphism $A$-algebra isomorphism** (`tangentAlgHom` inverse). -/
noncomputable def endAlgEquiv : A ≃ₐ[A] FormalModuleHom (formalModule f) (formalModule f) where
  toFun := intertwineModuleHom f f
  invFun := FormalModuleHom.tangentAlgHom (formalModule f)
  left_inv a := by simp
  right_inv φ := (eq_intertwineModuleHom f f φ).symm
  map_mul' a b := by rw [FormalModuleHom.mul_def, intertwineModuleHom_comp]
  map_add' := intertwineModuleHom_add f f
  commutes' a := by
    rw [FormalModuleHom.algebraMap_apply, intertwineModuleHom_self_eq_actionHom,
      Algebra.algebraMap_self, RingHom.id_apply]

/-- Applying `endAlgEquiv f` to `a : A` yields `intertwineModuleHom f f a`. -/
@[simp, grind =] theorem endAlgEquiv_apply (a : A) :
    endAlgEquiv f a = intertwineModuleHom f f a := by rfl

/-- Applying `(endAlgEquiv f).symm` to an endomorphism extracts its tangent scalar. -/
@[simp, grind =] theorem endAlgEquiv_symm_apply
    (φ : FormalModuleHom (formalModule f) (formalModule f)) :
    (endAlgEquiv f).symm φ = φ.tangent := by rfl

/-- The inverse underlying `A`-algebra map of `endAlgEquiv f` is `tangentAlgHom`. -/
theorem endAlgEquiv_symm_toAlgHom :
    (endAlgEquiv f).symm.toAlgHom = FormalModuleHom.tangentAlgHom (formalModule f) := by rfl

/-- Ring isomorphism `A ≃+* FormalModuleHom (formalModule f) (formalModule f)`. -/
noncomputable def endRingEquiv :
    A ≃+* FormalModuleHom (formalModule f) (formalModule f) := (endAlgEquiv f).toRingEquiv

/-- Applying `endRingEquiv f` to `a : A` yields `intertwineModuleHom f f a`. -/
@[simp, grind =] theorem endRingEquiv_apply (a : A) :
    endRingEquiv f a = intertwineModuleHom f f a := by rfl

/-- Applying `(endRingEquiv f).symm` to an endomorphism extracts its tangent scalar. -/
@[simp, grind =] theorem endRingEquiv_symm_apply
    (φ : FormalModuleHom (formalModule f) (formalModule f)) :
    (endRingEquiv f).symm φ = φ.tangent := by rfl

/-- Multiplicative group isomorphism on endomorphism units. -/
noncomputable def autUnitsEquiv :
    Aˣ ≃* (FormalModuleHom (formalModule f) (formalModule f))ˣ :=
  Units.mapEquiv (endRingEquiv f).toMulEquiv

/-- Underlying endomorphism of `autUnitsEquiv f u` is `intertwineModuleHom f f u`. -/
@[simp] theorem autUnitsEquiv_apply_val (u : Aˣ) :
    (autUnitsEquiv f u : FormalModuleHom (formalModule f) (formalModule f)) =
      intertwineModuleHom f f u.val := by rfl

/-- Underlying scalar of `(autUnitsEquiv f).symm u` is `u.val.tangent`. -/
@[simp] theorem autUnitsEquiv_symm_apply_val
    (u : (FormalModuleHom (formalModule f) (formalModule f))ˣ) :
    ((autUnitsEquiv f).symm u : A) = u.val.tangent := by rfl

/-- Explicit equivalence `Aˣ ≃ FormalModuleIso (formalModule f) (formalModule f)`. -/
noncomputable def autEquiv : Aˣ ≃ FormalModuleIso (formalModule f) (formalModule f) where
  toFun u := (intertwineModuleHom f f u.val).toIso
    (by rw [tangent_intertwineModuleHom]; exact u.isUnit)
  invFun e :=
    { val := FormalModuleHom.tangentAlgHom (formalModule f) e.toHom
      inv := FormalModuleHom.tangentAlgHom (formalModule f) e.invHom
      val_inv := by rw [← map_mul, FormalModuleHom.mul_def, e.toHom_comp_invHom,
        ← FormalModuleHom.one_def, map_one]
      inv_val := by rw [← map_mul, FormalModuleHom.mul_def, e.invHom_comp_toHom,
        ← FormalModuleHom.one_def, map_one] }
  left_inv u := Units.ext (by simp)
  right_inv e := by
    apply FormalModuleIso.ext; apply TauCeti.FormalGroupIso.ext
    simpa only [FormalModuleHom.toIso_toFormalGroupIso, TauCeti.FormalGroupHom.toIso_toHom,
      FormalModuleHom.tangentAlgHom_apply, intertwineModuleHom_toFormalGroupHom,
      FormalModuleIso.toHom_toFormalGroupHom] using
      congrArg FormalModuleHom.toFormalGroupHom (eq_intertwineModuleHom f f e.toHom).symm

/-- The forward homomorphism of `autEquiv f u` is `intertwineModuleHom f f u`. -/
@[simp] theorem autEquiv_apply_toHom (u : Aˣ) :
    (autEquiv f u).toHom = intertwineModuleHom f f u.val := by simp [autEquiv]

/-- The underlying scalar of `(autEquiv f).symm e` is `e.toHom.tangent`. -/
@[simp] theorem autEquiv_symm_apply_val (e : FormalModuleIso (formalModule f) (formalModule f)) :
    ((autEquiv f).symm e : A) = e.toHom.tangent := by rfl

/-- The underlying scalar of `((autEquiv f).symm e)⁻¹` is `e.invHom.tangent`. -/
@[simp] theorem autEquiv_symm_apply_coe_inv
    (e : FormalModuleIso (formalModule f) (formalModule f)) :
    (↑((autEquiv f).symm e)⁻¹ : A) = e.invHom.tangent := by rfl

/-- The inverse homomorphism of `autEquiv f u` is `intertwineModuleHom f f u⁻¹`. -/
@[simp] theorem autEquiv_apply_invHom (u : Aˣ) :
    (autEquiv f u).invHom = intertwineModuleHom f f (↑u⁻¹ : A) := by
  rw [eq_intertwineModuleHom f f (autEquiv f u).invHom, ← autEquiv_symm_apply_coe_inv,
    Equiv.symm_apply_apply]

/-- `autEquiv f 1` is the reflexive automorphism of `formalModule f`. -/
@[simp] theorem autEquiv_one : autEquiv f 1 = .refl (formalModule f) := by
  apply FormalModuleIso.ext; apply TauCeti.FormalGroupIso.ext
  exact congrArg FormalModuleHom.toFormalGroupHom
    (by simp : (autEquiv f 1).toHom = (FormalModuleIso.refl (formalModule f)).toHom)

/-- `autEquiv f u⁻¹` is the inverse automorphism `(autEquiv f u).symm`. -/
@[simp] theorem autEquiv_inv (u : Aˣ) : autEquiv f u⁻¹ = (autEquiv f u).symm := by
  apply FormalModuleIso.ext; apply TauCeti.FormalGroupIso.ext
  exact congrArg FormalModuleHom.toFormalGroupHom
    (by simp : (autEquiv f u⁻¹).toHom = (autEquiv f u).symm.toHom)

/-- `autEquiv f` sends multiplication in `Aˣ` to transitivity of automorphisms. -/
@[simp] theorem autEquiv_mul (u v : Aˣ) :
    autEquiv f (u * v) = (autEquiv f u).trans (autEquiv f v) := by
  apply FormalModuleIso.ext; apply TauCeti.FormalGroupIso.ext
  exact congrArg FormalModuleHom.toFormalGroupHom
    (by simp [mul_comm] : (autEquiv f (u * v)).toHom =
      ((autEquiv f u).trans (autEquiv f v)).toHom)

end EndomorphismAlgebra

section TorsionFreeUpgrade

variable {A : Type*} [CommRing A] [HasUniqueDiv A]
  {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]

/-- Over `[HasUniqueDiv A]`, every `φ : TauCeti.FormalGroupHom g.formalGroup f.formalGroup` equals
`f.intertwineHom g (FormalGroupHom.tangent φ)`. -/
theorem eq_intertwineHom_of_hasUniqueDiv (f g : FrobeniusSeries p r π)
    (φ : TauCeti.FormalGroupHom g.formalGroup f.formalGroup) :
    φ = f.intertwineHom g (FormalGroupHom.tangent φ) :=
  congrArg FormalModuleHom.toFormalGroupHom <| eq_intertwineModuleHom f g
    (FormalModuleHom.ofFormalGroupHom (formalModule g) (formalModule f) φ)

/-- Over `[HasUniqueDiv A]`, `A ≃+ TauCeti.FormalGroupHom g.formalGroup f.formalGroup`. -/
noncomputable def formalGroupHomAddEquiv (f g : FrobeniusSeries p r π) :
    A ≃+ TauCeti.FormalGroupHom g.formalGroup f.formalGroup :=
  (homLinearEquiv f g).toAddEquiv.trans
    (FormalModuleHom.toFormalGroupHomAddEquiv (formalModule g) (formalModule f))

/-- Applying `formalGroupHomAddEquiv f g` to `a : A` yields `f.intertwineHom g a`. -/
@[simp, grind =] theorem formalGroupHomAddEquiv_apply (f g : FrobeniusSeries p r π) (a : A) :
    formalGroupHomAddEquiv f g a = f.intertwineHom g a := by rfl

/-- Applying `(formalGroupHomAddEquiv f g).symm` to `φ` extracts `FormalGroupHom.tangent φ`. -/
@[simp, grind =] theorem formalGroupHomAddEquiv_symm_apply (f g : FrobeniusSeries p r π)
    (φ : TauCeti.FormalGroupHom g.formalGroup f.formalGroup) :
    (formalGroupHomAddEquiv f g).symm φ = FormalGroupHom.tangent φ := by rfl

/-- Under `[HasUniqueDiv A]`, `A ≃+* TauCeti.FormalGroupHom f.formalGroup f.formalGroup`. -/
noncomputable def formalGroupEndRingEquiv (f : FrobeniusSeries p r π) :
    A ≃+* TauCeti.FormalGroupHom f.formalGroup f.formalGroup where
  toFun := f.intertwineHom f
  invFun := FormalGroupHom.tangentRingHom
  left_inv a := by simp [FormalGroupHom.tangent_def]
  right_inv φ := (eq_intertwineHom_of_hasUniqueDiv f f φ).symm
  map_mul' a b := by rw [FormalGroupHom.mul_def, f.intertwineHom_comp]
  map_add' := (formalModule f).action.map_add

/-- Applying `formalGroupEndRingEquiv f` to `a : A` yields `f.intertwineHom f a`. -/
@[simp, grind =] theorem formalGroupEndRingEquiv_apply (f : FrobeniusSeries p r π) (a : A) :
    formalGroupEndRingEquiv f a = f.intertwineHom f a := by rfl

/-- Applying `(formalGroupEndRingEquiv f).symm` to `φ` extracts `FormalGroupHom.tangent φ`. -/
@[simp, grind =] theorem formalGroupEndRingEquiv_symm_apply (f : FrobeniusSeries p r π)
    (φ : TauCeti.FormalGroupHom f.formalGroup f.formalGroup) :
    (formalGroupEndRingEquiv f).symm φ = FormalGroupHom.tangent φ := by rfl

/-- Under `[HasUniqueDiv A]`, `f.strictIso g` is the unique strict `TauCeti.FormalGroupIso` from
`g.formalGroup` to `f.formalGroup`. -/
theorem eq_strictIso_of_hasUniqueDiv (f g : FrobeniusSeries p r π)
    (e : TauCeti.FormalGroupIso g.formalGroup f.formalGroup) [e.IsStrict] :
    e = f.strictIso g := by
  ext1
  rw [eq_intertwineHom_of_hasUniqueDiv f g e.toHom, FormalGroupHom.tangent_def,
    TauCeti.FormalGroupIso.IsStrict.coeff_one (f := e), strictIso_toHom]

end TorsionFreeUpgrade

section PadicUpgradeAndWitnesses

/-- Over `ℤ_[p]`, `ℤ_[p] ≃+* TauCeti.FormalGroupHom f.formalGroup f.formalGroup`. -/
noncomputable def padicIntFormalGroupEndRingEquiv {p r : ℕ} [Fact p.Prime] {π : ℤ_[p]}
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) :
    ℤ_[p] ≃+* TauCeti.FormalGroupHom f.formalGroup f.formalGroup :=
  let : HasUniqueDiv ℤ_[p] := IsAddTorsionFree.hasUniqueDiv
  formalGroupEndRingEquiv f

/-- Applying `padicIntFormalGroupEndRingEquiv f` to `a : ℤ_[p]` yields `f.intertwineHom f a`. -/
@[simp] theorem padicIntFormalGroupEndRingEquiv_apply {p r : ℕ} [Fact p.Prime] {π : ℤ_[p]}
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) (a : ℤ_[p]) :
    padicIntFormalGroupEndRingEquiv f a = f.intertwineHom f a := by rfl

/-- Applying `(padicIntFormalGroupEndRingEquiv f).symm` to `φ` extracts
`FormalGroupHom.tangent φ`. -/
@[simp] theorem padicIntFormalGroupEndRingEquiv_symm_apply {p r : ℕ} [Fact p.Prime] {π : ℤ_[p]}
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    (φ : TauCeti.FormalGroupHom f.formalGroup f.formalGroup) :
    (padicIntFormalGroupEndRingEquiv f).symm φ = FormalGroupHom.tangent φ := by rfl

-- Mixed-characteristic `[Nontrivial]` witness over `ℤ_[p]` (`f(T) = p T + T ^ p`).
example (p : ℕ) [Fact p.Prime] :
    let f := FrobeniusSeries.polynomial p 1 one_ne_zero (p : ℤ_[p])
    Nontrivial (TauCeti.FormalGroupHom f.formalGroup f.formalGroup) ∧
      Nonempty (ℤ_[p] ≃+* TauCeti.FormalGroupHom f.formalGroup f.formalGroup) ∧
      ∃ φ ψ : TauCeti.FormalGroupHom f.formalGroup f.formalGroup,
        φ ≠ 0 ∧ ψ ≠ 0 ∧ φ ≠ ψ ∧
          FormalGroupHom.tangent φ = 1 ∧ FormalGroupHom.tangent ψ = p := by
  intro f; let e := padicIntFormalGroupEndRingEquiv f
  refine ⟨e.symm.toEquiv.nontrivial, ⟨e⟩, e (1 : ℤ_[p]), e (p : ℤ_[p]), ?_, ?_, ?_,
    e.symm_apply_apply 1, e.symm_apply_apply (p : ℤ_[p])⟩
  · exact fun h0 ↦
      one_ne_zero (by simpa only [e.symm_apply_apply, map_zero] using congrArg e.symm h0)
  · exact fun h0 ↦ NeZero.ne (p : ℤ_[p])
      (by simpa only [e.symm_apply_apply, map_zero] using congrArg e.symm h0)
  · intro hEq
    have h1p : (1 : ℤ_[p]) = (p : ℤ_[p]) := by
      simpa only [e.symm_apply_apply] using congrArg e.symm hEq
    exact (Fact.out : p.Prime).ne_one (Nat.cast_injective (R := ℤ_[p]) (by simpa using h1p)).symm

-- Equal-characteristic `[Nontrivial]` witness over `(ZMod p)⟦X⟧` (`f(T) = X T + T ^ p`).
example (p : ℕ) [Fact p.Prime] :
    let f := FrobeniusSeries.polynomial p 1 one_ne_zero
      (PowerSeries.X : PowerSeries (ZMod p))
    Nontrivial (FormalModuleHom (formalModule f) (formalModule f)) ∧
      Nonempty (PowerSeries (ZMod p) ≃ₐ[PowerSeries (ZMod p)]
        FormalModuleHom (formalModule f) (formalModule f)) ∧
      ∃ φ ψ : FormalModuleHom (formalModule f) (formalModule f),
        φ ≠ 0 ∧ ψ ≠ 0 ∧ φ ≠ ψ ∧ φ.tangent = 1 ∧ ψ.tangent = PowerSeries.X := by
  intro f; let e := endAlgEquiv f
  refine ⟨e.symm.toEquiv.nontrivial, ⟨e⟩, e (1 : PowerSeries (ZMod p)), e PowerSeries.X,
    ?_, ?_, ?_, e.symm_apply_apply 1, e.symm_apply_apply PowerSeries.X⟩
  · exact fun h0 ↦
      one_ne_zero (by simpa only [e.symm_apply_apply, map_zero] using congrArg e.symm h0)
  · exact fun h0 ↦ PowerSeries.X_ne_zero
      (by simpa only [e.symm_apply_apply, map_zero] using congrArg e.symm h0)
  · intro hEq
    have h1X : (1 : PowerSeries (ZMod p)) = PowerSeries.X := by
      simpa only [e.symm_apply_apply] using congrArg e.symm hEq
    have hc0 := congrArg PowerSeries.constantCoeff h1X; simp at hc0

end PadicUpgradeAndWitnesses

end FrobeniusSeries

/-! ### 4. Lubin–Tate $\pi^n$-torsion modules $\Lambda_{f, n}$ and division towers -/

namespace FormalGroup.FormalModule.IdealPoint

/-- The canonical `A`-linear inclusion `M.IdealPoint I →ₗ[A] M.TopNilpotentPoint B` is
injective. -/
theorem subtypeLinearMap_injective {A R B : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {F : FormalGroup R} [F.IsComm] (M : FormalModule A F)
    [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
    [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]
    (I : Ideal B) [Fact (IsAdic I)] :
    Function.Injective (FormalModule.IdealPoint.subtypeLinearMap M (I := I)) := fun _ _ h ↦
  FormalModule.IdealPoint.ext <| Subtype.ext <|
    congrArg FormalModule.TopNilpotentPoint.toPoint h

end FormalGroup.FormalModule.IdealPoint

namespace FrobeniusSeries

section IteratedSeries

variable {A : Type*} [CommRing A] {p r : ℕ} {π : A}

/-- The $n$-fold compositional iterate $f^{\circ n}(X) \in A\llbracket X \rrbracket$ of `f`. -/
noncomputable def iterSeries (f : FrobeniusSeries p r π) : ℕ → PowerSeries A
  | 0 => PowerSeries.X
  | n + 1 => PowerSeries.subst (iterSeries f n) f.toPowerSeries

/-- The zero-fold compositional iterate `iterSeries f 0` is `PowerSeries.X`. -/
@[simp, grind =] theorem iterSeries_zero (f : FrobeniusSeries p r π) :
    iterSeries f 0 = PowerSeries.X := by rfl

/-- The `(n + 1)`-fold iterate substitutes `iterSeries f n` into `f.toPowerSeries`. -/
@[simp, grind =] theorem iterSeries_succ (f : FrobeniusSeries p r π) (n : ℕ) :
    iterSeries f (n + 1) = PowerSeries.subst (iterSeries f n) f.toPowerSeries := by rfl

/-- The first compositional iterate `iterSeries f 1` equals `f.toPowerSeries`. -/
theorem iterSeries_one (f : FrobeniusSeries p r π) : iterSeries f 1 = f.toPowerSeries := by
  rw [iterSeries_succ, iterSeries_zero, PowerSeries.X_subst]

/-- For every `n : ℕ`, `[π ^ n]_f` has underlying series equal to `iterSeries f n`. -/
@[simp, grind =] theorem intertwineHom_pi_pow_toPowerSeries [Fact p.Prime]
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π) (n : ℕ) :
    (f.intertwineHom f (π ^ n)).toPowerSeries = iterSeries f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← f.intertwineHom_comp f f π (π ^ n),
      TauCeti.FormalGroupHom.comp_toPowerSeries, ih, f.intertwineHom_pi, iterSeries_succ]

end IteratedSeries

private theorem pow_smul_eq_lsmul_pow {A M : Type*} [CommRing A] [AddCommMonoid M] [Module A M]
    (a : A) (n : ℕ) (x : M) :
    (a ^ n) • x = ((LinearMap.lsmul A M a) ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.pow_succ', mul_smul, mul_apply_eq_comp, ih, LinearMap.lsmul_apply]

section TopNilpotentDivisionTower

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]
  (f : FrobeniusSeries p r π)
  (B : Type*) [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- The **$n$-th Lubin–Tate division ($\pi^n$-torsion) $A$-submodule** $\Lambda_{f, n}(B)$. -/
noncomputable def piPowTorsion (n : ℕ) : Submodule A ((formalModule f).TopNilpotentPoint B) :=
  (formalModule f).elemTorsion B (π ^ n)

/-- Unfold `piPowTorsion f B n` as `(formalModule f).elemTorsion B (π ^ n)`. -/
theorem piPowTorsion_def (n : ℕ) :
    piPowTorsion f B n = (formalModule f).elemTorsion B (π ^ n) := by rfl

/-- A point lies in `piPowTorsion f B n` iff `(π ^ n) • x = 0`. -/
@[simp, grind =] theorem mem_piPowTorsion_iff (n : ℕ)
    (x : (formalModule f).TopNilpotentPoint B) :
    x ∈ piPowTorsion f B n ↔ (π ^ n) • x = 0 := by
  rw [piPowTorsion_def, FormalModule.mem_elemTorsion_iff]

/-- Acting by `π ^ n` coincides with the $n$-th power of `LinearMap.lsmul A _ π`. -/
theorem pi_pow_smul_eq_lsmul_pow (n : ℕ) (x : (formalModule f).TopNilpotentPoint B) :
    (π ^ n) • x = ((LinearMap.lsmul A ((formalModule f).TopNilpotentPoint B) π) ^ n) x :=
  pow_smul_eq_lsmul_pow π n x

/-- At level `1`, `x ∈ piPowTorsion f B 1` iff `f.intertwineHom f π` sends `x.toPoint` to `0`. -/
theorem mem_piPowTorsion_one_iff (x : (formalModule f).TopNilpotentPoint B) :
    x ∈ piPowTorsion f B 1 ↔ (f.intertwineHom f π).toTopNilpotentPointHom B x.toPoint = 0 := by
  rw [mem_piPowTorsion_iff, pow_one, FormalModule.TopNilpotentPoint.ext_iff,
    FormalModule.TopNilpotentPoint.toPoint_smul, formalModule_action,
    FormalModule.TopNilpotentPoint.toPoint_zero]

/-- Coordinate series of `(π ^ n) • x`: `HasSum` of `coeff d (iterSeries f n) • x ^ d`. -/
theorem hasSum_iterSeries_pi_pow_smul (n : ℕ) (x : (formalModule f).TopNilpotentPoint B) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d (iterSeries f n) • x.toPoint.val ^ d)
      (((π ^ n) • x).toPoint.val) := by
  simpa only [FormalModule.TopNilpotentPoint.toPoint_smul, formalModule_action,
    intertwineHom_pi_pow_toPowerSeries] using
    (f.intertwineHom f (π ^ n)).hasSum_val_toTopNilpotentPointHom x.toPoint

/-- Coordinate series of `π • x`: `HasSum` of `coeff d f.toPowerSeries • x ^ d`. -/
theorem hasSum_pi_smul (x : (formalModule f).TopNilpotentPoint B) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d f.toPowerSeries • x.toPoint.val ^ d)
      ((π • x).toPoint.val) := by
  simpa only [pow_one, iterSeries_one] using hasSum_iterSeries_pi_pow_smul f B 1 x

/-- `x ∈ piPowTorsion f B n` iff `∑ d, coeff d (iterSeries f n) • x ^ d` sums to `0` in `B`. -/
theorem mem_piPowTorsion_iff_hasSum_iterSeries_zero (n : ℕ)
    (x : (formalModule f).TopNilpotentPoint B) :
    x ∈ piPowTorsion f B n ↔
      HasSum (fun d : ℕ ↦ PowerSeries.coeff d (iterSeries f n) • x.toPoint.val ^ d) 0 := by
  rw [mem_piPowTorsion_iff, FormalModule.TopNilpotentPoint.ext_iff, TopNilpotentPoint.ext_iff,
    FormalModule.TopNilpotentPoint.toPoint_zero, TopNilpotentPoint.val_zero]
  exact ⟨fun h ↦ h ▸ hasSum_iterSeries_pi_pow_smul f B n x,
    (hasSum_iterSeries_pi_pow_smul f B n x).unique⟩

/-- `x ∈ piPowTorsion f B 1` iff `∑ d, coeff d f.toPowerSeries • x ^ d` sums to `0` in `B`. -/
theorem mem_piPowTorsion_one_iff_hasSum_zero (x : (formalModule f).TopNilpotentPoint B) :
    x ∈ piPowTorsion f B 1 ↔
      HasSum (fun d : ℕ ↦ PowerSeries.coeff d f.toPowerSeries • x.toPoint.val ^ d) 0 := by
  simpa only [iterSeries_one] using mem_piPowTorsion_iff_hasSum_iterSeries_zero f B 1 x

variable {B} in
/-- Under a continuous `algebraMap A B`, the coordinate of `(π ^ n) • x` in `B` equals
`PowerSeries.eval₂ (algebraMap A B) x.toPoint.val (iterSeries f n)`. -/
theorem val_pi_pow_smul_eq_eval₂_iterSeries [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalSemiring A] (hcont : Continuous (algebraMap A B)) (n : ℕ)
    (x : (formalModule f).TopNilpotentPoint B) :
    ((π ^ n) • x).toPoint.val =
      PowerSeries.eval₂ (algebraMap A B) x.toPoint.val (iterSeries f n) := by
  refine (hasSum_iterSeries_pi_pow_smul f B n x).unique ?_
  simpa only [Algebra.smul_def] using
    PowerSeries.hasSum_eval₂ hcont x.toPoint.hasEval (iterSeries f n)

variable {B} in
/-- Under a continuous `algebraMap A B`, `x ∈ piPowTorsion f B n` if and only if
`PowerSeries.eval₂ (algebraMap A B) x.toPoint.val (iterSeries f n) = 0` in `B`. -/
theorem mem_piPowTorsion_iff_eval₂_iterSeries_eq_zero [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalSemiring A] (hcont : Continuous (algebraMap A B)) (n : ℕ)
    (x : (formalModule f).TopNilpotentPoint B) :
    x ∈ piPowTorsion f B n ↔
      PowerSeries.eval₂ (algebraMap A B) x.toPoint.val (iterSeries f n) = 0 := by
  rw [mem_piPowTorsion_iff, FormalModule.TopNilpotentPoint.ext_iff, TopNilpotentPoint.ext_iff,
    val_pi_pow_smul_eq_eval₂_iterSeries f hcont n x,
    FormalModule.TopNilpotentPoint.toPoint_zero, TopNilpotentPoint.val_zero]

variable {B} in
/-- Under a continuous `algebraMap A B`, `x ∈ piPowTorsion f B 1` if and only if
`PowerSeries.eval₂ (algebraMap A B) x.toPoint.val f.toPowerSeries = 0` in `B`. -/
theorem mem_piPowTorsion_one_iff_eval₂_eq_zero [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalSemiring A] (hcont : Continuous (algebraMap A B))
    (x : (formalModule f).TopNilpotentPoint B) :
    x ∈ piPowTorsion f B 1 ↔
      PowerSeries.eval₂ (algebraMap A B) x.toPoint.val f.toPowerSeries = 0 := by
  simpa only [iterSeries_one] using mem_piPowTorsion_iff_eval₂_iterSeries_eq_zero f hcont 1 x

/-- At level `0`, the Lubin–Tate division submodule `piPowTorsion f B 0` is trivial (`⊥`). -/
@[simp] theorem piPowTorsion_zero : piPowTorsion f B 0 = ⊥ := by ext x; simp

/-- Monotonicity of the Lubin–Tate division tower `piPowTorsion f B`. -/
theorem piPowTorsion_mono : Monotone (piPowTorsion f B) := fun m n hmn x hx ↦ by
  rw [mem_piPowTorsion_iff] at hx ⊢
  rw [← Nat.sub_add_cancel hmn, pow_add, mul_smul, hx, smul_zero]

/-- `π • x ∈ piPowTorsion f B n` iff `x ∈ piPowTorsion f B (n + 1)`. -/
theorem pi_smul_mem_piPowTorsion_iff (n : ℕ) (x : (formalModule f).TopNilpotentPoint B) :
    π • x ∈ piPowTorsion f B n ↔ x ∈ piPowTorsion f B (n + 1) := by
  rw [mem_piPowTorsion_iff, mem_piPowTorsion_iff, ← mul_smul, ← pow_succ]

/-- The $A$-linear $\pi$-transition map `piPowTorsion f B (n + 1) →ₗ[A] piPowTorsion f B n`. -/
noncomputable def piTransitionLinearMap (n : ℕ) :
    piPowTorsion f B (n + 1) →ₗ[A] piPowTorsion f B n :=
  ⟨⟨fun x ↦ ⟨π • x.val, (pi_smul_mem_piPowTorsion_iff f B n x.val).mpr x.prop⟩,
    fun x y ↦ Subtype.ext (smul_add π x.val y.val)⟩,
    fun a x ↦ Subtype.ext (smul_comm π a x.val)⟩

/-- Coercion of `piTransitionLinearMap f B n x` is `π • x`. -/
@[simp, grind =] theorem coe_piTransitionLinearMap (n : ℕ) (x : piPowTorsion f B (n + 1)) :
    (piTransitionLinearMap f B n x : (formalModule f).TopNilpotentPoint B) =
      π • (x : (formalModule f).TopNilpotentPoint B) := by rfl

/-- Exact kernel membership: `x ∈ ker (piTransitionLinearMap f B n) ↔ x ∈ piPowTorsion f B 1`. -/
@[grind =] theorem mem_ker_piTransitionLinearMap_iff (n : ℕ)
    (x : piPowTorsion f B (n + 1)) :
    x ∈ LinearMap.ker (piTransitionLinearMap f B n) ↔
      (x : (formalModule f).TopNilpotentPoint B) ∈ piPowTorsion f B 1 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_piTransitionLinearMap, Submodule.coe_zero,
    mem_piPowTorsion_iff, pow_one]

/-- Pushing `ker (piTransitionLinearMap f B n)` into `B`-points gives `piPowTorsion f B 1`. -/
@[simp] theorem map_subtype_ker_piTransitionLinearMap (n : ℕ) :
    (LinearMap.ker (piTransitionLinearMap f B n)).map (piPowTorsion f B (n + 1)).subtype =
      piPowTorsion f B 1 := by
  ext x; simp only [Submodule.mem_map, mem_ker_piTransitionLinearMap_iff, Submodule.subtype_apply]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
    fun hx ↦ ⟨⟨x, piPowTorsion_mono f B (Nat.succ_le_succ (Nat.zero_le n)) hx⟩, hx, rfl⟩⟩

/-- The principal ideal `(π ^ n)` annihilates `piPowTorsion f B n`. -/
theorem span_pi_pow_le_annihilator_piPowTorsion (n : ℕ) :
    Ideal.span {π ^ n} ≤ Module.annihilator A (piPowTorsion f B n) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Module.mem_annihilator]
  exact fun x ↦ Subtype.ext ((mem_piPowTorsion_iff f B n x.val).mp x.prop)

/-- Canonical `Module (A ⧸ Ideal.span {π ^ n})` structure on `piPowTorsion f B n`. -/
noncomputable instance piPowTorsionQuotientModule (n : ℕ) :
    Module (A ⧸ Ideal.span {π ^ n}) (piPowTorsion f B n) :=
  Module.IsTorsionBySet.module <|
    (Module.isTorsionBySet_span_singleton_iff (π ^ n)).mpr fun x ↦
      Subtype.ext ((mem_piPowTorsion_iff f B n x.val).mp x.prop)

/-- Quotient scalar multiplication by `a mod (π ^ n)` on `piPowTorsion f B n` is `a • x`. -/
theorem mk_smul_piPowTorsion (n : ℕ) (a : A) (x : piPowTorsion f B n) :
    Ideal.Quotient.mk (Ideal.span {π ^ n}) a • x = a • x := by rfl

/-- Scalar-tower compatibility between `A` and `A ⧸ Ideal.span {π ^ n}` on
`piPowTorsion f B n`. -/
instance piPowTorsionIsScalarTower (n : ℕ) :
    IsScalarTower A (A ⧸ Ideal.span {π ^ n}) (piPowTorsion f B n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end TopNilpotentDivisionTower

section IdealDivisionTower

variable {A B : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]
  (f : FrobeniusSeries p r π) [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]
  (I : Ideal B) [Fact (IsAdic I)]

/-- The **$n$-th Lubin–Tate $\pi^n$-torsion $A$-submodule** $\Lambda_{f, n}(I)$ on `I`. -/
noncomputable def idealPiPowTorsion (n : ℕ) : Submodule A ((formalModule f).IdealPoint I) :=
  (formalModule f).idealPointElemTorsion I (π ^ n)

/-- Unfold `idealPiPowTorsion f I n` as `(formalModule f).idealPointElemTorsion I (π ^ n)`. -/
theorem idealPiPowTorsion_def (n : ℕ) :
    idealPiPowTorsion f I n = (formalModule f).idealPointElemTorsion I (π ^ n) := by rfl

/-- An ideal point lies in `idealPiPowTorsion f I n` iff `(π ^ n) • x = 0`. -/
@[simp, grind =] theorem mem_idealPiPowTorsion_iff (n : ℕ)
    (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I n ↔ (π ^ n) • x = 0 := by
  rw [idealPiPowTorsion_def, FormalModule.mem_idealPointElemTorsion_iff]

/-- `x ∈ idealPiPowTorsion f I n` iff its `TopNilpotentPoint B` image lies in `piPowTorsion`. -/
theorem mem_idealPiPowTorsion_iff_subtypeLinearMap_mem (n : ℕ)
    (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I n ↔
      FormalModule.IdealPoint.subtypeLinearMap (I := I) (formalModule f) x ∈
        piPowTorsion f B n := by
  rw [mem_idealPiPowTorsion_iff, mem_piPowTorsion_iff, ← LinearMap.map_smul,
    ← LinearMap.map_zero (FormalModule.IdealPoint.subtypeLinearMap (I := I) (formalModule f)),
    (PaperLib.FormalGroup.FormalModule.IdealPoint.subtypeLinearMap_injective
      (formalModule f) I).eq_iff]

/-- On `IdealPoint I`, `(π ^ n) • x` equals the $n$-th power of `LinearMap.lsmul A _ π`. -/
theorem ideal_pi_pow_smul_eq_lsmul_pow (n : ℕ) (x : (formalModule f).IdealPoint I) :
    (π ^ n) • x = ((LinearMap.lsmul A ((formalModule f).IdealPoint I) π) ^ n) x :=
  pow_smul_eq_lsmul_pow π n x

/-- At level `1` on `I`, `x ∈ idealPiPowTorsion f I 1` iff `f.intertwineHom f π` kills `x`. -/
theorem mem_idealPiPowTorsion_one_iff (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I 1 ↔ (f.intertwineHom f π).toIdealPointHom I x.toPoint = 0 := by
  rw [mem_idealPiPowTorsion_iff, pow_one, FormalModule.IdealPoint.ext_iff,
    FormalModule.IdealPoint.toPoint_smul, formalModule_action, FormalModule.IdealPoint.toPoint_zero]

/-- `x ∈ idealPiPowTorsion f I n` iff `∑ d, coeff d (iterSeries f n) • x ^ d` sums to `0`. -/
theorem mem_idealPiPowTorsion_iff_hasSum_iterSeries_zero (n : ℕ)
    (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I n ↔
      HasSum (fun d : ℕ ↦ PowerSeries.coeff d (iterSeries f n) • x.toPoint.val.val ^ d) 0 := by
  rw [mem_idealPiPowTorsion_iff_subtypeLinearMap_mem f I n x,
    mem_piPowTorsion_iff_hasSum_iterSeries_zero f B n]
  rfl

/-- `x ∈ idealPiPowTorsion f I 1` iff `∑ d, coeff d f.toPowerSeries • x ^ d` sums to `0`. -/
theorem mem_idealPiPowTorsion_one_iff_hasSum_zero (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I 1 ↔
      HasSum (fun d : ℕ ↦ PowerSeries.coeff d f.toPowerSeries • x.toPoint.val.val ^ d) 0 := by
  simpa only [iterSeries_one] using mem_idealPiPowTorsion_iff_hasSum_iterSeries_zero f I 1 x

/-- Under a continuous `algebraMap A B`, the coordinate in `B` of `(π ^ n) • x` for
`x : (formalModule f).IdealPoint I` equals
`PowerSeries.eval₂ (algebraMap A B) x.toPoint.val.val (iterSeries f n)`. -/
theorem val_ideal_pi_pow_smul_eq_eval₂_iterSeries [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalSemiring A] (hcont : Continuous (algebraMap A B)) (n : ℕ)
    (x : (formalModule f).IdealPoint I) :
    ((π ^ n) • x).toPoint.val.val =
      PowerSeries.eval₂ (algebraMap A B) x.toPoint.val.val (iterSeries f n) := by
  have h := val_pi_pow_smul_eq_eval₂_iterSeries f hcont n
    (FormalModule.IdealPoint.subtypeLinearMap (I := I) (formalModule f) x)
  rwa [← LinearMap.map_smul, FormalModule.IdealPoint.subtypeLinearMap_apply_toPoint] at h

/-- Under a continuous `algebraMap A B`, `x ∈ idealPiPowTorsion f I n` if and only if
`PowerSeries.eval₂ (algebraMap A B) x.toPoint.val.val (iterSeries f n) = 0` in `B`. -/
theorem mem_idealPiPowTorsion_iff_eval₂_iterSeries_eq_zero [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalSemiring A] (hcont : Continuous (algebraMap A B)) (n : ℕ)
    (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I n ↔
      PowerSeries.eval₂ (algebraMap A B) x.toPoint.val.val (iterSeries f n) = 0 := by
  rw [mem_idealPiPowTorsion_iff_subtypeLinearMap_mem f I n x,
    mem_piPowTorsion_iff_eval₂_iterSeries_eq_zero f hcont n]
  rfl

/-- Under a continuous `algebraMap A B`, `x ∈ idealPiPowTorsion f I 1` if and only if
`PowerSeries.eval₂ (algebraMap A B) x.toPoint.val.val f.toPowerSeries = 0` in `B`. -/
theorem mem_idealPiPowTorsion_one_iff_eval₂_eq_zero [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalSemiring A] (hcont : Continuous (algebraMap A B))
    (x : (formalModule f).IdealPoint I) :
    x ∈ idealPiPowTorsion f I 1 ↔
      PowerSeries.eval₂ (algebraMap A B) x.toPoint.val.val f.toPowerSeries = 0 := by
  simpa only [iterSeries_one] using
    mem_idealPiPowTorsion_iff_eval₂_iterSeries_eq_zero f I hcont 1 x

/-- At level `0`, the adic-ideal Lubin–Tate division submodule `idealPiPowTorsion f I 0` is `⊥`. -/
@[simp] theorem idealPiPowTorsion_zero : idealPiPowTorsion f I 0 = ⊥ := by ext x; simp

/-- Monotonicity of the adic-ideal Lubin–Tate division tower `idealPiPowTorsion f I`. -/
theorem idealPiPowTorsion_mono : Monotone (idealPiPowTorsion f I) := fun m n hmn x hx ↦ by
  rw [mem_idealPiPowTorsion_iff_subtypeLinearMap_mem] at hx ⊢
  exact piPowTorsion_mono f B hmn hx

/-- On `IdealPoint I`, `π • x ∈ idealPiPowTorsion f I n` iff
`x ∈ idealPiPowTorsion f I (n + 1)`. -/
theorem pi_smul_mem_idealPiPowTorsion_iff (n : ℕ) (x : (formalModule f).IdealPoint I) :
    π • x ∈ idealPiPowTorsion f I n ↔ x ∈ idealPiPowTorsion f I (n + 1) := by
  rw [mem_idealPiPowTorsion_iff, mem_idealPiPowTorsion_iff, ← mul_smul, ← pow_succ]

/-- The $A$-linear $\pi$-transition map on `idealPiPowTorsion f I`. -/
noncomputable def idealPiTransitionLinearMap (n : ℕ) :
    idealPiPowTorsion f I (n + 1) →ₗ[A] idealPiPowTorsion f I n :=
  ⟨⟨fun x ↦ ⟨π • x.val, (pi_smul_mem_idealPiPowTorsion_iff f I n x.val).mpr x.prop⟩,
    fun x y ↦ Subtype.ext (smul_add π x.val y.val)⟩,
    fun a x ↦ Subtype.ext (smul_comm π a x.val)⟩

/-- Coercion of `idealPiTransitionLinearMap f I n x` is `π • x`. -/
@[simp, grind =] theorem coe_idealPiTransitionLinearMap (n : ℕ)
    (x : idealPiPowTorsion f I (n + 1)) :
    (idealPiTransitionLinearMap f I n x : (formalModule f).IdealPoint I) =
      π • (x : (formalModule f).IdealPoint I) := by rfl

/-- Exact kernel membership of `idealPiTransitionLinearMap f I n`. -/
@[grind =] theorem mem_ker_idealPiTransitionLinearMap_iff (n : ℕ)
    (x : idealPiPowTorsion f I (n + 1)) :
    x ∈ LinearMap.ker (idealPiTransitionLinearMap f I n) ↔
      (x : (formalModule f).IdealPoint I) ∈ idealPiPowTorsion f I 1 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_idealPiTransitionLinearMap, Submodule.coe_zero,
    mem_idealPiPowTorsion_iff, pow_one]

/-- Pushing `ker (idealPiTransitionLinearMap f I n)` to `IdealPoint I` gives level-`1` torsion. -/
@[simp] theorem map_subtype_ker_idealPiTransitionLinearMap (n : ℕ) :
    (LinearMap.ker (idealPiTransitionLinearMap f I n)).map
        (idealPiPowTorsion f I (n + 1)).subtype = idealPiPowTorsion f I 1 := by
  ext x; simp only [Submodule.mem_map, mem_ker_idealPiTransitionLinearMap_iff,
    Submodule.subtype_apply]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
    fun hx ↦ ⟨⟨x, idealPiPowTorsion_mono f I (Nat.succ_le_succ (Nat.zero_le n)) hx⟩, hx, rfl⟩⟩

/-- The principal ideal `(π ^ n)` annihilates `idealPiPowTorsion f I n`. -/
theorem span_pi_pow_le_annihilator_idealPiPowTorsion (n : ℕ) :
    Ideal.span {π ^ n} ≤ Module.annihilator A (idealPiPowTorsion f I n) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Module.mem_annihilator]
  exact fun x ↦ Subtype.ext ((mem_idealPiPowTorsion_iff f I n x.val).mp x.prop)

/-- Canonical `Module (A ⧸ Ideal.span {π ^ n})` structure on `idealPiPowTorsion f I n`. -/
noncomputable instance idealPiPowTorsionQuotientModule (n : ℕ) :
    Module (A ⧸ Ideal.span {π ^ n}) (idealPiPowTorsion f I n) :=
  Module.IsTorsionBySet.module <|
    (Module.isTorsionBySet_span_singleton_iff (π ^ n)).mpr fun x ↦
      Subtype.ext ((mem_idealPiPowTorsion_iff f I n x.val).mp x.prop)

/-- Quotient scalar multiplication by `a mod (π ^ n)` on `idealPiPowTorsion f I n` is `a • x`. -/
theorem mk_smul_idealPiPowTorsion (n : ℕ) (a : A) (x : idealPiPowTorsion f I n) :
    Ideal.Quotient.mk (Ideal.span {π ^ n}) a • x = a • x := by rfl

/-- Scalar-tower compatibility between `A` and `A ⧸ Ideal.span {π ^ n}` on `I`-torsion. -/
instance idealPiPowTorsionIsScalarTower (n : ℕ) :
    IsScalarTower A (A ⧸ Ideal.span {π ^ n}) (idealPiPowTorsion f I n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end IdealDivisionTower

section ModelIndependence

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]
  (f g h : FrobeniusSeries p r π)
  (B : Type*) [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- **Model-independence of Lubin–Tate division modules.** For any Frobenius series `f` and `g` of
parameters `(p, r, π)`, `strictModuleIso f g` restricts to
`piPowTorsion g B n ≃ₗ[A] piPowTorsion f B n`. -/
noncomputable def piPowTorsionLinearEquiv (n : ℕ) :
    piPowTorsion g B n ≃ₗ[A] piPowTorsion f B n :=
  (strictModuleIso f g).elemTorsionLinearEquiv B (π ^ n)

/-- Underlying point of `piPowTorsionLinearEquiv f g B n x`. -/
@[simp] theorem coe_piPowTorsionLinearEquiv (n : ℕ) (x : piPowTorsion g B n) :
    (piPowTorsionLinearEquiv f g B n x : (formalModule f).TopNilpotentPoint B) =
      (strictModuleIso f g).toTopNilpotentPointLinearEquiv B x := by rfl

/-- The inverse of `piPowTorsionLinearEquiv f g B n` is `piPowTorsionLinearEquiv g f B n`. -/
@[simp] theorem piPowTorsionLinearEquiv_symm (n : ℕ) :
    (piPowTorsionLinearEquiv f g B n).symm = piPowTorsionLinearEquiv g f B n := by
  ext1 x; rw [LinearEquiv.symm_apply_eq]; apply Subtype.ext
  simp only [coe_piPowTorsionLinearEquiv, FormalModuleIso.toTopNilpotentPointLinearEquiv_apply,
    strictModuleIso_toHom, ← LinearMap.comp_apply,
    ← FormalModuleHom.toTopNilpotentPointLinearMap_comp, intertwineModuleHom_comp, mul_one,
    intertwineModuleHom_self_one, FormalModuleHom.toTopNilpotentPointLinearMap_id,
    LinearMap.id_coe, id_eq]

/-- The model-independence equivalence from `f` to `f` is `LinearEquiv.refl`. -/
@[simp] theorem piPowTorsionLinearEquiv_self (n : ℕ) :
    piPowTorsionLinearEquiv f f B n = LinearEquiv.refl A (piPowTorsion f B n) := by
  ext1 x; apply Subtype.ext; simp

/-- Transitivity of the model-independence equivalences `piPowTorsionLinearEquiv`. -/
theorem piPowTorsionLinearEquiv_trans (n : ℕ) :
    (piPowTorsionLinearEquiv g h B n).trans (piPowTorsionLinearEquiv f g B n) =
      piPowTorsionLinearEquiv f h B n := by
  ext1 x; apply Subtype.ext
  simp only [LinearEquiv.trans_apply, coe_piPowTorsionLinearEquiv,
    FormalModuleIso.toTopNilpotentPointLinearEquiv_apply, ← LinearMap.comp_apply,
    ← FormalModuleHom.toTopNilpotentPointLinearMap_comp, ← FormalModuleIso.trans_toHom,
    strictModuleIso_trans]

/-- `piPowTorsionLinearEquiv` commutes with the filtration inclusions `m ≤ n`. -/
theorem piPowTorsionLinearEquiv_comp_inclusion {m n : ℕ} (hmn : m ≤ n) :
    (piPowTorsionLinearEquiv f g B n).toLinearMap.comp
        (Submodule.inclusion (piPowTorsion_mono g B hmn)) =
      (Submodule.inclusion (piPowTorsion_mono f B hmn)).comp
        (piPowTorsionLinearEquiv f g B m).toLinearMap := by ext1 x; apply Subtype.ext; rfl

/-- `piPowTorsionLinearEquiv` commutes with the $\pi$-transition maps across levels. -/
theorem piPowTorsionLinearEquiv_comp_piTransition (n : ℕ) :
    (piPowTorsionLinearEquiv f g B n).toLinearMap.comp (piTransitionLinearMap g B n) =
      (piTransitionLinearMap f B n).comp
        (piPowTorsionLinearEquiv f g B (n + 1)).toLinearMap := by
  ext1 x; apply Subtype.ext
  exact ((strictModuleIso f g).toTopNilpotentPointLinearEquiv B).map_smul π x.val

variable {B} (I : Ideal B) [Fact (IsAdic I)]

/-- Model-independence $A$-linear equivalence on an adic ideal `I`. -/
noncomputable def idealPiPowTorsionLinearEquiv (n : ℕ) :
    idealPiPowTorsion g I n ≃ₗ[A] idealPiPowTorsion f I n :=
  (strictModuleIso f g).idealPointElemTorsionLinearEquiv I (π ^ n)

/-- Underlying ideal point of `idealPiPowTorsionLinearEquiv f g I n x`. -/
@[simp] theorem coe_idealPiPowTorsionLinearEquiv (n : ℕ) (x : idealPiPowTorsion g I n) :
    (idealPiPowTorsionLinearEquiv f g I n x : (formalModule f).IdealPoint I) =
      (strictModuleIso f g).toIdealPointLinearEquiv I x := by rfl

/-- The inverse of `idealPiPowTorsionLinearEquiv f g I n` is
`idealPiPowTorsionLinearEquiv g f I n`. -/
@[simp] theorem idealPiPowTorsionLinearEquiv_symm (n : ℕ) :
    (idealPiPowTorsionLinearEquiv f g I n).symm = idealPiPowTorsionLinearEquiv g f I n := by
  ext1 x; rw [LinearEquiv.symm_apply_eq]; apply Subtype.ext
  simp only [coe_idealPiPowTorsionLinearEquiv, FormalModuleIso.toIdealPointLinearEquiv_apply,
    strictModuleIso_toHom, ← LinearMap.comp_apply,
    ← FormalModuleHom.toIdealPointLinearMap_comp, intertwineModuleHom_comp, mul_one,
    intertwineModuleHom_self_one, FormalModuleHom.toIdealPointLinearMap_id, LinearMap.id_coe,
    id_eq]

/-- The adic-ideal model-independence equivalence from `f` to `f` is `LinearEquiv.refl`. -/
@[simp] theorem idealPiPowTorsionLinearEquiv_self (n : ℕ) :
    idealPiPowTorsionLinearEquiv f f I n = LinearEquiv.refl A (idealPiPowTorsion f I n) := by
  ext1 x; apply Subtype.ext; simp

/-- Transitivity of the adic-ideal equivalences `idealPiPowTorsionLinearEquiv`. -/
theorem idealPiPowTorsionLinearEquiv_trans (n : ℕ) :
    (idealPiPowTorsionLinearEquiv g h I n).trans (idealPiPowTorsionLinearEquiv f g I n) =
      idealPiPowTorsionLinearEquiv f h I n := by
  ext1 x; apply Subtype.ext
  simp only [LinearEquiv.trans_apply, coe_idealPiPowTorsionLinearEquiv,
    FormalModuleIso.toIdealPointLinearEquiv_apply, ← LinearMap.comp_apply,
    ← FormalModuleHom.toIdealPointLinearMap_comp, ← FormalModuleIso.trans_toHom,
    strictModuleIso_trans]

/-- `idealPiPowTorsionLinearEquiv` commutes with the filtration inclusions `m ≤ n`. -/
theorem idealPiPowTorsionLinearEquiv_comp_inclusion {m n : ℕ} (hmn : m ≤ n) :
    (idealPiPowTorsionLinearEquiv f g I n).toLinearMap.comp
        (Submodule.inclusion (idealPiPowTorsion_mono g I hmn)) =
      (Submodule.inclusion (idealPiPowTorsion_mono f I hmn)).comp
        (idealPiPowTorsionLinearEquiv f g I m).toLinearMap := by ext1 x; apply Subtype.ext; rfl

/-- `idealPiPowTorsionLinearEquiv` commutes with the adic-ideal $\pi$-transition maps. -/
theorem idealPiPowTorsionLinearEquiv_comp_piTransition (n : ℕ) :
    (idealPiPowTorsionLinearEquiv f g I n).toLinearMap.comp
        (idealPiTransitionLinearMap g I n) =
      (idealPiTransitionLinearMap f I n).comp
        (idealPiPowTorsionLinearEquiv f g I (n + 1)).toLinearMap := by
  ext1 x; apply Subtype.ext
  exact ((strictModuleIso f g).toIdealPointLinearEquiv I).map_smul π x.val

end ModelIndependence

section CyclotomicTorsion

private theorem eval₂_cyclotomic_pow {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [UniformSpace A] [UniformSpace B] (m : ℕ) (b : B) :
    PowerSeries.eval₂ (algebraMap A B) b ((1 + PowerSeries.X : PowerSeries A) ^ m - 1) =
      (1 + b) ^ m - 1 := by
  have hcoe : ((1 + PowerSeries.X : PowerSeries A) ^ m - 1) =
      (((1 + Polynomial.X : Polynomial A) ^ m - 1 : Polynomial A) : PowerSeries A) := by simp
  rw [hcoe, PowerSeries.eval₂_coe]; simp

variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [IsLubinTateUniformizer p 1 (p : A)]
  (B : Type*) [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- **Cyclotomic Lubin–Tate $p^n$-torsion characterization.** Whenever `(p : A)` is a Lubin–Tate
uniformizer of parameters `(p, 1)`, `x ∈ piPowTorsion (cyclotomic A p) B n`
iff `(1 + x) ^ (p ^ n) = 1` in `B`. -/
theorem mem_cyclotomic_piPowTorsion_iff (n : ℕ)
    (x : (formalModule (cyclotomic A p)).TopNilpotentPoint B) :
    x ∈ piPowTorsion (cyclotomic A p) B n ↔
      (1 + x.toPoint.val) ^ (p ^ n) = 1 := by
  let : UniformSpace A := ⊥
  have hps : ((cyclotomic A p).intertwineHom
      (cyclotomic A p) ((p : A) ^ n)).toPowerSeries =
      (1 + PowerSeries.X) ^ (p ^ n) - 1 := by
    rw [← Nat.cast_pow, ← nsmulSeries_formalGroup,
      formalGroup_cyclotomic, nsmulSeries_𝔾ₘ]
  rw [mem_piPowTorsion_iff, FormalModule.TopNilpotentPoint.ext_iff, TopNilpotentPoint.ext_iff,
    FormalModule.TopNilpotentPoint.toPoint_smul, formalModule_action,
    TauCeti.FormalGroupHom.val_toTopNilpotentPointHom, hps,
    eval₂_cyclotomic_pow (p ^ n) x.toPoint.val, FormalModule.TopNilpotentPoint.toPoint_zero,
    TopNilpotentPoint.val_zero, sub_eq_zero]

variable {B} in
/-- **Cyclotomic Lubin–Tate $p^n$-torsion characterization on adic ideals.** -/
theorem mem_cyclotomic_idealPiPowTorsion_iff (I : Ideal B) [Fact (IsAdic I)] (n : ℕ)
    (x : (formalModule (cyclotomic A p)).IdealPoint I) :
    x ∈ idealPiPowTorsion (cyclotomic A p) I n ↔
      (1 + x.toPoint.val.val) ^ (p ^ n) = 1 := by
  rw [mem_idealPiPowTorsion_iff_subtypeLinearMap_mem (cyclotomic A p) I n x,
    mem_cyclotomic_piPowTorsion_iff A p B n]
  rfl

end CyclotomicTorsion

section PadicCyclotomicTorsion

variable (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] [Algebra ℤ_[p] B]
  [UniformSpace B] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
  [IsTopologicalRing B] [IsLinearTopology B B]

/-- Over `ℤ_[p]`, `x ∈ piPowTorsion (cyclotomic ℤ_[p] p) B n` iff
`(1 + x) ^ (p ^ n) = 1` in `B`. -/
theorem mem_cyclotomic_padicInt_piPowTorsion_iff (n : ℕ)
    (x : (formalModule (cyclotomic ℤ_[p] p)).TopNilpotentPoint B) :
    x ∈ piPowTorsion (cyclotomic ℤ_[p] p) B n ↔
      (1 + x.toPoint.val) ^ (p ^ n) = 1 :=
  mem_cyclotomic_piPowTorsion_iff ℤ_[p] p B n x

variable {B} in
/-- Over `ℤ_[p]` on an adic ideal `I`,
`x ∈ idealPiPowTorsion (cyclotomic ℤ_[p] p) I n` iff
`(1 + x) ^ (p ^ n) = 1` in `B`. -/
theorem mem_cyclotomic_padicInt_idealPiPowTorsion_iff (I : Ideal B) [Fact (IsAdic I)] (n : ℕ)
    (x : (formalModule (cyclotomic ℤ_[p] p)).IdealPoint I) :
    x ∈ idealPiPowTorsion (cyclotomic ℤ_[p] p) I n ↔
      (1 + x.toPoint.val.val) ^ (p ^ n) = 1 :=
  mem_cyclotomic_idealPiPowTorsion_iff ℤ_[p] p I n x

-- Concrete `[Nontrivial]` `2`-adic witness: `-2 ∈ ℤ_[2]` lies in `Λ_{f, 1} \ Λ_{f, 0}`.
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nontrivial (piPowTorsion (cyclotomic ℤ_[2] 2) ℤ_[2] 1) ∧
      ∃ x : (formalModule (cyclotomic ℤ_[2] 2)).TopNilpotentPoint ℤ_[2],
        x.toPoint.val = -2 ∧
        x ∉ piPowTorsion (cyclotomic ℤ_[2] 2) ℤ_[2] 0 ∧
        x ∈ piPowTorsion (cyclotomic ℤ_[2] 2) ℤ_[2] 1 ∧
        PowerSeries.eval₂ (algebraMap ℤ_[2] ℤ_[2]) x.toPoint.val
          (cyclotomic ℤ_[2] 2).toPowerSeries = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : PowerSeries.HasEval (-2 : ℤ_[2]) :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr ⟨-1, by ring⟩
  let x : (formalModule (cyclotomic ℤ_[2] 2)).TopNilpotentPoint ℤ_[2] :=
    ⟨⟨-2, hnil⟩⟩
  have hx_ne : x ≠ 0 := fun h0 ↦
    NeZero.ne (2 : ℤ_[2]) <| neg_eq_zero.mp <|
      congrArg
        (fun z :
          (formalModule (cyclotomic ℤ_[2] 2)).TopNilpotentPoint ℤ_[2] ↦
          z.toPoint.val) h0
  have hx0 : x ∉ piPowTorsion (cyclotomic ℤ_[2] 2) ℤ_[2] 0 := by
    rw [piPowTorsion_zero, Submodule.mem_bot]; exact hx_ne
  have hx1 : x ∈ piPowTorsion (cyclotomic ℤ_[2] 2) ℤ_[2] 1 := by
    rw [mem_cyclotomic_padicInt_piPowTorsion_iff]
    change (1 + (-2 : ℤ_[2])) ^ (2 ^ 1) = 1; ring
  have heval : PowerSeries.eval₂ (algebraMap ℤ_[2] ℤ_[2]) x.toPoint.val
      (cyclotomic ℤ_[2] 2).toPowerSeries = 0 :=
    (mem_piPowTorsion_one_iff_eval₂_eq_zero
      (cyclotomic ℤ_[2] 2) continuous_id x).mp hx1
  exact ⟨⟨⟨x, hx1⟩, 0, fun h ↦ hx_ne (congrArg Subtype.val h)⟩, x, rfl, hx0, hx1, heval⟩

end PadicCyclotomicTorsion

end FrobeniusSeries

end PaperLib
