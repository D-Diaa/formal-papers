/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.Closed
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.RepresentationTheory.FDRep.Invariants

import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Monoidal Closure, Internal Hom, and Full-Subcategory Realization for `FDRep`

For a field `k` and a group `G`, the underlying category `FGModuleCat k` of finite-dimensional
`k`-vector spaces is monoidal closed, so `FDRep k G = Action (FGModuleCat k) G` inherits a
canonical `MonoidalClosed` structure from `PaperLib.RepresentationTheory.Action.Closed` via the
conjugation `G`-action on `V.V ⟶[FGModuleCat k] W.V`.

This module develops the concrete representation-theoretic and categorical API of internal `Hom`
objects `(V ⟶[FDRep k G] W)` in `FDRep k G`, their comparison with `Representation.linHom` and
with contragredient rigid tensor products `Vᘁ ⊗ W` and `(ᘁV) ⊗ W`, `k`-linear identifications of
equivariant morphism spaces `(V ⟶ W)` with morphisms out of the monoidal unit and `G`-invariants of
`(V ⟶[FDRep k G] W)`, dimension and character formulas, preservation of internal `Hom` along
`forget₂ (FDRep k G) (FGModuleCat k)` and `Action.res (FGModuleCat k) φ`, and the `R`-linear
categorical equivalence `FDRep R G ≌ Rep.FGSubcategory R G` over any commutative ring `R` and
monoid `G`. All results are established unconditionally under standard Lean axioms.

## Main definitions

* `Rep.isFG`, `Rep.FGSubcategory`: object property of module-finiteness on `Rep.{w} R G` and its
  full subcategory `Rep.FGSubcategory R G`.
* `FDRep.ihomLinearEquiv`, `FDRep.ihomIsoOfLinHom`: `k`-linear equivalence
  `(V ⟶[FDRep k G] W) ≃ₗ[k] (V →ₗ[k] W)` and canonical isomorphism
  `(V ⟶[FDRep k G] W) ≅ FDRep.of (Representation.linHom V.ρ W.ρ)`.
* `FDRep.dualTensorIsoIhom`, `FDRep.leftDualTensorIsoIhom`, `FDRep.rightDualIsoIhomUnit`:
  canonical contraction isomorphisms `Vᘁ ⊗ W ≅ (V ⟶[FDRep k G] W)` and
  `(ᘁV) ⊗ W ≅ (V ⟶[FDRep k G] W)`, and internal-dual isomorphism
  `Vᘁ ≅ (V ⟶[FDRep k G] 𝟙_ (FDRep k G))`.
* `FDRep.homLinearEquivTensorUnitToIhom`, `FDRep.homLinearEquivInvariantsIhom`: canonical
  `k`-linear equivalences `(V ⟶ W) ≃ₗ[k] (𝟙_ (FDRep k G) ⟶ (V ⟶[FDRep k G] W))` and
  `(V ⟶ W) ≃ₗ[k] Representation.invariants (V ⟶[FDRep k G] W).ρ`.
* `FDRep.instMonoidalForget₂FGModuleCat`, `FDRep.forget₂IhomIso`, `FDRep.actionResIhomIso`:
  monoidal structure on `forget₂ (FDRep R G) (FGModuleCat R)` and preservation isomorphisms for
  internal `Hom` along `forget₂ (FDRep k G) (FGModuleCat k)` and `Action.res (FGModuleCat k) φ`.
* `FDRep.toRepFGSubcategory`, `FDRep.fromRepFGSubcategory`, `FDRep.equivRepFGSubcategory`:
  `R`-linear lift of `forget₂ (FDRep R G) (Rep R G)` and `R`-linear equivalence
  `FDRep R G ≌ Rep.FGSubcategory R G` over any commutative ring `R` and monoid `G`.

## Main results

* `Rep.isFG_iff`, `Rep.instIsClosedUnderIsomorphismsIsFG`, `Rep.instContainsZeroIsFG`,
  `Rep.instIsClosedUnderBinaryProductsIsFG`, `Rep.instIsMonoidalIsFG`,
  `Rep.instIsMonoidalClosedIsFG`, `Rep.isFG_trivial_rat_intUnits`,
  `Rep.not_isFG_trivial_rat_intUnits_finsupp`, `Rep.exists_nontrivial_isFG`,
  `Rep.exists_nontrivial_not_isFG`: closure properties of `Rep.isFG` and nontrivial separation
  witnesses.
* `FGModuleCat.ihom_ev_tmul`, `FGModuleCat.ihom_coev_apply`, `FDRep.ihom_ev_tmul`,
  `FDRep.ihom_coev_apply`, `FDRep.ihom_ρ_apply_hom`: pointwise conjugation action and evaluation /
  coevaluation formulas for internal `Hom`.
* `ModuleCat.finrank_hom_of_finiteDimensional`, `FDRep.finrank_ihom`, `FDRep.char_ihom`:
  dimension and trace-character formulas for `(V ⟶[FDRep k G] W)`.
* `FDRep.forget₂_ihomComparison_app`, `FDRep.instIsIsoForget₂IhomComparison`,
  `FDRep.forget₂IhomIso_naturality_right`, `FDRep.actionResIhomIso_naturality_right`,
  `FDRep.actionResIhomIso_naturality_left`: naturality and invertibility of internal-`Hom`
  comparisons for `forget₂` and `Action.res`.
* `FDRep.equivRepFGSubcategory_functor_comp_ι`: factorization of `forget₂ (FDRep R G) (Rep R G)`
  through `Rep.FGSubcategory R G`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys
  and Monographs **205**, American Mathematical Society, 2015, doi:10.1090/surv/205.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer-Verlag, New York, 1977, doi:10.1007/978-1-4684-9458-7, ISBN 978-0-387-90190-9.
-/

public section

open scoped PaperLib.Action
open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u v w

/-! ### Module-Finite Subcategory `Rep.FGSubcategory` of `Rep` -/

namespace Rep

section Ring

variable (R : Type u) (G : Type v) [Ring R] [Monoid G]

/-- The object property on `Rep.{w} R G` cutting out representations whose underlying `R`-module
is finitely generated (`Module.Finite R A`). Over a field `R = k`, this is finite-dimensionality
over `k`. -/
@[expose]
def isFG : ObjectProperty (Rep.{w} R G) := fun A ↦ Module.Finite R A

/-- Definitional equation for `Rep.isFG`. -/
theorem isFG_def (A : Rep.{w} R G) : Rep.isFG R G A = Module.Finite R A := rfl

variable {R G} in
/-- An object `A : Rep.{w} R G` satisfies `Rep.isFG R G` if and only if its underlying `R`-module
is finitely generated. -/
@[simp, grind =]
theorem isFG_iff (A : Rep.{w} R G) : Rep.isFG R G A ↔ Module.Finite R A := Iff.rfl

/-- The full subcategory of `Rep.{u} R G` spanned by representations whose underlying `R`-module is
finitely generated over `R` (finite-dimensional when `R` is a field). -/
abbrev FGSubcategory := (Rep.isFG.{u, v, u} R G).FullSubcategory

variable {R G}

/-- Module-finiteness of `G`-representations is invariant under categorical isomorphisms in
`Rep R G`. -/
instance instIsClosedUnderIsomorphismsIsFG :
    (Rep.isFG.{u, v, w} R G).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hA :=
    have : Module.Finite R _ := hA
    Module.Finite.equiv (Representation.equivOfIso e).toLinearEquiv

/-- The zero representation `Rep.trivial R G PUnit` satisfies `Rep.isFG R G`. -/
instance instContainsZeroIsFG : (Rep.isFG.{u, v, w} R G).ContainsZero where
  exists_zero := ⟨Rep.trivial R G PUnit, (Rep.isZero_iff _).mpr inferInstance,
    inferInstanceAs (Module.Finite R PUnit)⟩

/-- Module-finiteness in `Rep R G` is closed under binary products and biproducts. -/
instance instIsClosedUnderBinaryProductsIsFG :
    (Rep.isFG.{u, v, w} R G).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun X Y hX hY ↦ by
    have : Module.Finite R X := hX
    have : Module.Finite R Y := hY
    have eBiprod : Rep.of (X.ρ.prod Y.ρ) ≅ X ⊞ Y :=
      Rep.prodIsoProduct X Y ≪≫ (Limits.biprod.isoProd X Y).symm
    exact (Rep.isFG.{u, v, w} R G).prop_of_iso eBiprod (inferInstanceAs (Module.Finite R (X × Y)))

end Ring

section MonoidalClosureProperties

/-- Over a commutative ring `R`, `Rep.isFG R G` contains the monoidal unit and is closed under
tensor products in `Rep R G`. -/
instance instIsMonoidalIsFG {R : Type u} {G : Type v} [CommRing R] [Monoid G] :
    (Rep.isFG.{u, v, u} R G).IsMonoidal where
  prop_unit := Module.Finite.self R
  prop_tensor X Y hX hY :=
    have : Module.Finite R X := hX
    have : Module.Finite R Y := hY
    Module.Finite.tensorProduct R X Y

/-- Over a field `k` and a group `G`, `Rep.isFG k G` is closed under internal `Hom` in `Rep k G`. -/
instance instIsMonoidalClosedIsFG {k : Type u} {G : Type v} [Field k] [Group G] :
    (Rep.isFG.{u, v, u} k G).IsMonoidalClosed where
  prop_ihom {X Y} hX hY :=
    have : Module.Finite k X := hX
    have : Module.Finite k Y := hY
    inferInstanceAs (Module.Finite k (X →ₗ[k] Y))

end MonoidalClosureProperties

section Witnesses

/-- Nontrivial positive witness for `Rep.isFG`: the 1-dimensional trivial `ℚ`-representation of the
two-element group `ℤˣ` is finitely generated over `ℚ`. -/
theorem isFG_trivial_rat_intUnits : Rep.isFG ℚ ℤˣ (Rep.trivial ℚ ℤˣ ℚ) := by
  rw [Rep.isFG_iff]; infer_instance

/-- Nontrivial negative witness for `Rep.isFG`: the countable direct-sum trivial `ℚ`-representation
`ℕ →₀ ℚ` of the two-element group `ℤˣ` is not finitely generated over `ℚ`. -/
theorem not_isFG_trivial_rat_intUnits_finsupp :
    ¬ Rep.isFG ℚ ℤˣ (Rep.trivial ℚ ℤˣ (ℕ →₀ ℚ)) := by
  rw [Rep.isFG_iff]
  intro h
  have : Finite ℕ :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/-- Existence of a representation with `[Nontrivial]` underlying carrier satisfying `Rep.isFG` over
`ℚ` for the nontrivial group `ℤˣ`. -/
theorem exists_nontrivial_isFG : ∃ A : Rep.{0} ℚ ℤˣ, Nontrivial A ∧ Rep.isFG ℚ ℤˣ A :=
  ⟨Rep.trivial ℚ ℤˣ ℚ, inferInstanceAs (Nontrivial ℚ), isFG_trivial_rat_intUnits⟩

/-- Existence of a representation with `[Nontrivial]` underlying carrier refuting `Rep.isFG` over
`ℚ` for the nontrivial group `ℤˣ`. -/
theorem exists_nontrivial_not_isFG : ∃ A : Rep.{0} ℚ ℤˣ, Nontrivial A ∧ ¬ Rep.isFG ℚ ℤˣ A :=
  ⟨Rep.trivial ℚ ℤˣ (ℕ →₀ ℚ), inferInstanceAs (Nontrivial (ℕ →₀ ℚ)),
    not_isFG_trivial_rat_intUnits_finsupp⟩

end Witnesses

end Rep

/-! ### Underlying `FGModuleCat` and `ModuleCat` Internal-Hom Evaluations and Dimensions -/

section UnderlyingModuleClosed

variable {k : Type u} [Field k]

/-- Pointwise evaluation of `(ihom.ev X).app Y` in `FGModuleCat k` on a pure tensor `x ⊗ₜ f`. -/
@[simp, grind =]
theorem FGModuleCat.ihom_ev_tmul (X Y : FGModuleCat.{u} k) (x : X) (f : X.obj ⟶ Y.obj) :
    dsimp% ((ihom.ev X).app Y).hom.hom (x ⊗ₜ[k] f) = f.hom x := by
  change ((ihom.ev X.obj).app Y.obj).hom (x ⊗ₜ[k] f) = f.hom x
  rw [ModuleCat.ihom_ev_app]; rfl

/-- Pointwise evaluation of `(ihom.coev X).app Y` in `FGModuleCat k` on vectors `y : Y` and
`x : X`. -/
@[simp, grind =]
theorem FGModuleCat.ihom_coev_apply (X Y : FGModuleCat.{u} k) (y : Y) (x : X) :
    dsimp% (((ihom.coev X).app Y).hom.hom y).hom x = x ⊗ₜ[k] y := by
  change (((ihom.coev X.obj).app Y.obj).hom y).hom x = x ⊗ₜ[k] y
  rw [ModuleCat.ihom_coev_app]; rfl

/-- When `X : ModuleCat k` is finite-dimensional over `k`, the `k`-dimension of `(X ⟶ Y)` equals
`Module.finrank k X * Module.finrank k Y`. -/
@[simp]
theorem ModuleCat.finrank_hom_of_finiteDimensional (X Y : ModuleCat.{u} k)
    [FiniteDimensional k X] :
    Module.finrank k (X ⟶ Y) = Module.finrank k X * Module.finrank k Y := by
  rw [(ModuleCat.homLinearEquiv (S := k)).finrank_eq]
  exact Module.finrank_linearMap k k X Y

end UnderlyingModuleClosed

/-! ### Monoidal Closure, Internal Hom, Rigidity Contraction, and Characters on `FDRep` -/

namespace FDRep

section ForgetMonoidal

variable {R : Type u} {G : Type v} [CommRing R] [Monoid G]

/-- The forgetful functor `forget₂ (FDRep R G) (FGModuleCat R)` inherits the strict
monoidal structure of `Action.forget (FGModuleCat R) G`. -/
instance instMonoidalForget₂FGModuleCat : (forget₂ (FDRep R G) (FGModuleCat R)).Monoidal :=
  inferInstanceAs (Action.forget (FGModuleCat R) G).Monoidal

/-- The lax monoidal unit morphism of `forget₂ (FDRep R G) (FGModuleCat R)` is the identity. -/
@[simp]
theorem forget₂_fgModuleCat_ε :
    Functor.LaxMonoidal.ε (forget₂ (FDRep R G) (FGModuleCat R)) = 𝟙 (𝟙_ (FGModuleCat R)) := rfl

/-- The oplax monoidal unit morphism of `forget₂ (FDRep R G) (FGModuleCat R)` is the identity. -/
@[simp]
theorem forget₂_fgModuleCat_η :
    Functor.OplaxMonoidal.η (forget₂ (FDRep R G) (FGModuleCat R)) = 𝟙 (𝟙_ (FGModuleCat R)) := rfl

/-- The lax monoidal tensor comparator of `forget₂ (FDRep R G) (FGModuleCat R)` at `X` and `Y` is
the identity on `X.V ⊗ Y.V`. -/
@[simp]
theorem forget₂_fgModuleCat_μ (X Y : FDRep R G) :
    Functor.LaxMonoidal.μ (forget₂ (FDRep R G) (FGModuleCat R)) X Y = 𝟙 (X.V ⊗ Y.V) := rfl

/-- The oplax monoidal tensor comparator of `forget₂ (FDRep R G) (FGModuleCat R)` at `X` and `Y` is
the identity on `X.V ⊗ Y.V`. -/
@[simp]
theorem forget₂_fgModuleCat_δ (X Y : FDRep R G) :
    Functor.OplaxMonoidal.δ (forget₂ (FDRep R G) (FGModuleCat R)) X Y = 𝟙 (X.V ⊗ Y.V) := rfl

end ForgetMonoidal

section ClosedField

variable {k : Type u} {G : Type v} [Field k] [Group G]

private theorem fgModuleCat_rightAdjointMate_hom {X Y : FGModuleCat.{u} k} (f : X ⟶ Y) :
    (fᘁ).hom.hom = f.hom.hom.dualMap := by
  apply LinearMap.ext; intro (φ : Module.Dual k Y)
  apply LinearMap.ext; intro (x : X)
  have h := congrArg
    (fun g : Yᘁ ⊗ X ⟶ 𝟙_ (FGModuleCat k) ↦ g.hom.hom (φ ⊗ₜ[k] x))
    (rightAdjointMate_comp_evaluation f)
  simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply] at h
  simp only [FGModuleCat.evaluation_hom_hom, FGModuleCat.whiskerRight_hom_hom] at h
  exact h

/-- The `G`-action on the categorical right dual `Vᘁ` in `FDRep k G` coincides on underlying linear
maps with the contragredient dual representation `Representation.dual V.ρ`. -/
theorem rightDual_ρ (V : FDRep k G) (g : G) :
    (Vᘁ : FDRep k G).ρ g = Representation.dual V.ρ g := by
  have h1 : (Action.ρ (Vᘁ) g).asHom = (Action.ρ V g⁻¹).asHomᘁ := Action.rightDual_ρ V g
  have h2 := congrArg (fun m : (V.Vᘁ : FGModuleCat k) ⟶ V.Vᘁ ↦ m.hom.hom) h1
  rw [fgModuleCat_rightAdjointMate_hom] at h2
  exact h2

/-- The `G`-action on the categorical left dual `ᘁV` in `FDRep k G` coincides on underlying linear
maps with the contragredient dual representation `Representation.dual V.ρ`. -/
theorem leftDual_ρ (V : FDRep k G) (g : G) :
    (ᘁV : FDRep k G).ρ g = Representation.dual V.ρ g := by
  have h1 : (Action.ρ (ᘁV) g).asHom = ᘁ(Action.ρ V g⁻¹).asHom := Action.leftDual_ρ V g
  have h2 := congrArg (fun m : (ᘁV.V : FGModuleCat k) ⟶ ᘁV.V ↦ m.hom.hom) h1
  rw [FGModuleCat.leftAdjointMate_hom] at h2
  exact h2

/-- Canonical `k`-linear equivalence identifying the underlying vector space of the internal `Hom`
representation `(V ⟶[FDRep k G] W)` with `V →ₗ[k] W`. -/
@[expose]
noncomputable def ihomLinearEquiv (V W : FDRep k G) :
    (V ⟶[FDRep k G] W) ≃ₗ[k] (V →ₗ[k] W) := ModuleCat.homLinearEquiv

/-- Definitional equation for `FDRep.ihomLinearEquiv`. -/
theorem ihomLinearEquiv_def (V W : FDRep k G) :
    ihomLinearEquiv V W = ModuleCat.homLinearEquiv := rfl

/-- Forward evaluation of `FDRep.ihomLinearEquiv`: extracts the underlying `k`-linear map
`f.hom`. -/
@[simp, grind =]
theorem ihomLinearEquiv_apply (V W : FDRep k G) (f : V ⟶[FDRep k G] W) :
    dsimp% ihomLinearEquiv V W f = f.hom := rfl

/-- Inverse evaluation of `FDRep.ihomLinearEquiv`: bundles a `k`-linear map via
`ModuleCat.ofHom`. -/
@[simp, grind =]
theorem ihomLinearEquiv_symm_apply (V W : FDRep k G) (f : V →ₗ[k] W) :
    dsimp% (ihomLinearEquiv V W).symm f = ModuleCat.ofHom f := rfl

/-- Conjugation action formula on `(V ⟶[FDRep k G] W)`: `g : G` sends `f` to
`W.ρ g ∘ₗ f.hom ∘ₗ V.ρ g⁻¹`. -/
@[simp, grind =]
theorem ihom_ρ_apply_hom (V W : FDRep k G) (g : G) (f : V ⟶[FDRep k G] W) :
    dsimp% ((V ⟶[FDRep k G] W).ρ g f).hom = W.ρ g ∘ₗ f.hom ∘ₗ V.ρ g⁻¹ := rfl

/-- Pointwise evaluation of the conjugation `G`-action on `(V ⟶[FDRep k G] W)`: `g` maps `f` to
`v ↦ W.ρ g (f.hom (V.ρ g⁻¹ v))`. -/
@[simp, grind =]
theorem ihom_ρ_apply_apply (V W : FDRep k G) (g : G) (f : V ⟶[FDRep k G] W) (v : V) :
    dsimp% (((V ⟶[FDRep k G] W).ρ g f).hom v) = W.ρ g (f.hom (V.ρ g⁻¹ v)) := rfl

/-- Conjugation `G`-action on a bundled `k`-linear map `ModuleCat.ofHom f` in
`(V ⟶[FDRep k G] W)`. -/
@[simp, grind =]
theorem ihom_ρ_ofHom (V W : FDRep k G) (g : G) (f : V →ₗ[k] W) :
    dsimp% (V ⟶[FDRep k G] W).ρ g (ModuleCat.ofHom f) =
      ModuleCat.ofHom (W.ρ g ∘ₗ f ∘ₗ V.ρ g⁻¹) := rfl

/-- Pointwise formula for the `G`-equivariant evaluation morphism
`(ihom.ev V).app W : V ⊗ (V ⟶[FDRep k G] W) ⟶ W` on pure tensors: `v ⊗ₜ f ↦ f(v)`. -/
theorem ihom_ev_tmul (V W : FDRep k G) (v : V) (f : V ⟶[FDRep k G] W) :
    ((ihom.ev V).app W).hom.hom.hom (v ⊗ₜ[k] f) = f.hom v :=
  FGModuleCat.ihom_ev_tmul V.V W.V v f

/-- Pointwise formula for the `G`-equivariant coevaluation morphism
`(ihom.coev V).app U : U ⟶ (V ⟶[FDRep k G] (V ⊗ U))` on underlying vectors: `u ↦ (v ↦ v ⊗ₜ u)`. -/
theorem ihom_coev_apply (V U : FDRep k G) (u : U) (v : V) :
    (((ihom.coev V).app U).hom.hom.hom u).hom v = v ⊗ₜ[k] u :=
  FGModuleCat.ihom_coev_apply V.V U.V u v

/-- Canonical isomorphism in `FDRep k G` between the categorical internal `Hom` object
`(V ⟶[FDRep k G] W)` and the concrete conjugation representation
`FDRep.of (Representation.linHom V.ρ W.ρ)` on `V →ₗ[k] W`. -/
@[expose]
noncomputable def ihomIsoOfLinHom (V W : FDRep k G) :
    (V ⟶[FDRep k G] W) ≅ FDRep.of (Representation.linHom V.ρ W.ρ) :=
  Action.mkIso
    (ObjectProperty.isoMk (P := ModuleCat.isFG k) (ihomLinearEquiv V W).toModuleIso)
    fun _ ↦ FGModuleCat.hom_ext rfl

/-- Definitional equation for `FDRep.ihomIsoOfLinHom`. -/
theorem ihomIsoOfLinHom_def (V W : FDRep k G) :
    ihomIsoOfLinHom V W =
      Action.mkIso
        (ObjectProperty.isoMk (P := ModuleCat.isFG k) (ihomLinearEquiv V W).toModuleIso)
        fun _ ↦ FGModuleCat.hom_ext rfl := rfl

/-- Forward evaluation of `FDRep.ihomIsoOfLinHom` on an element `f : V ⟶[FDRep k G] W`. -/
@[simp, grind =]
theorem ihomIsoOfLinHom_hom_apply (V W : FDRep k G) (f : V ⟶[FDRep k G] W) :
    dsimp% (ihomIsoOfLinHom V W).hom.hom.hom.hom f = f.hom := rfl

/-- Inverse evaluation of `FDRep.ihomIsoOfLinHom` on a `k`-linear map `f : V →ₗ[k] W`. -/
@[simp, grind =]
theorem ihomIsoOfLinHom_inv_apply (V W : FDRep k G) (f : V →ₗ[k] W) :
    dsimp% (ihomIsoOfLinHom V W).inv.hom.hom.hom f = ModuleCat.ofHom f := rfl

/-- Canonical rigidity contraction isomorphism `Vᘁ ⊗ W ≅ (V ⟶[FDRep k G] W)` in `FDRep k G`,
sending a pure tensor `φ ⊗ₜ w` to the linear map `v ↦ φ v • w`. -/
@[expose]
noncomputable def dualTensorIsoIhom (V W : FDRep k G) : Vᘁ ⊗ W ≅ (V ⟶[FDRep k G] W) :=
  Action.mkIso
    (ObjectProperty.isoMk (P := ModuleCat.isFG k)
      ((dualTensorHomEquiv k V W).trans (ihomLinearEquiv V W).symm).toModuleIso)
    fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun t ↦ ModuleCat.hom_ext <| by
      have hcomm := LinearMap.congr_fun (Representation.dualTensorHom_comm V.ρ W.ρ g) t
      have hlhs : ((Vᘁ ⊗ W).ρ g) t = TensorProduct.map (Representation.dual V.ρ g) (W.ρ g) t := by
        rw [FDRep.tensor_ρ, rightDual_ρ]; rfl
      exact (congrArg (dualTensorHom k V W) hlhs).trans hcomm

/-- Forward evaluation of `FDRep.dualTensorIsoIhom` on a pure tensor `φ ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem dualTensorIsoIhom_hom_tmul_apply (V W : FDRep k G) (φ : Module.Dual k V) (w : W) (v : V) :
    dsimp% (((dualTensorIsoIhom V W).hom.hom.hom (φ ⊗ₜ[k] w)).hom v) = φ v • w := rfl

/-- Inverse evaluation of `FDRep.dualTensorIsoIhom` via `(dualTensorHomEquiv k V W).symm`. -/
@[simp, grind =]
theorem dualTensorIsoIhom_inv_apply (V W : FDRep k G) (f : V ⟶[FDRep k G] W) :
    dsimp% (dualTensorIsoIhom V W).inv.hom.hom f = (dualTensorHomEquiv k V W).symm f.hom := rfl

/-- Naturality of `FDRep.dualTensorIsoIhom` in the target representation `W`. -/
@[reassoc]
theorem dualTensorIsoIhom_naturality_right (V : FDRep k G) {W₁ W₂ : FDRep k G} (f : W₁ ⟶ W₂) :
    Vᘁ ◁ f ≫ (dualTensorIsoIhom V W₂).hom = (dualTensorIsoIhom V W₁).hom ≫ (ihom V).map f := by
  refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun (φ : Module.Dual k V) w ↦ ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun (v : V) ↦ ?_)
  change (dualTensorHom k V W₂ (φ ⊗ₜ[k] f.hom.hom.hom w)) v =
    f.hom.hom.hom ((dualTensorHom k V W₁ (φ ⊗ₜ[k] w)) v)
  rw [dualTensorHom_apply, dualTensorHom_apply, map_smul]

/-- Canonical left-dual contraction isomorphism `(ᘁV) ⊗ W ≅ (V ⟶[FDRep k G] W)` in `FDRep k G`,
sending `φ ⊗ₜ w` to `v ↦ φ v • w`. -/
@[expose]
noncomputable def leftDualTensorIsoIhom (V W : FDRep k G) :
    (ᘁV : FDRep k G) ⊗ W ≅ (V ⟶[FDRep k G] W) :=
  Action.mkIso
    (ObjectProperty.isoMk (P := ModuleCat.isFG k)
      ((dualTensorHomEquiv k V W).trans (ihomLinearEquiv V W).symm).toModuleIso)
    fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun t ↦ ModuleCat.hom_ext <| by
      have hcomm := LinearMap.congr_fun (Representation.dualTensorHom_comm V.ρ W.ρ g) t
      have hlhs : (((ᘁV : FDRep k G) ⊗ W).ρ g) t =
          TensorProduct.map (Representation.dual V.ρ g) (W.ρ g) t := by
        rw [FDRep.tensor_ρ, leftDual_ρ]; rfl
      exact (congrArg (dualTensorHom k V W) hlhs).trans hcomm

/-- Forward evaluation of `FDRep.leftDualTensorIsoIhom` on a pure tensor `φ ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem leftDualTensorIsoIhom_hom_tmul_apply (V W : FDRep k G)
    (φ : Module.Dual k V) (w : W) (v : V) :
    dsimp% (((leftDualTensorIsoIhom V W).hom.hom.hom (φ ⊗ₜ[k] w)).hom v) = φ v • w := rfl

/-- Inverse evaluation of `FDRep.leftDualTensorIsoIhom` via `(dualTensorHomEquiv k V W).symm`. -/
@[simp, grind =]
theorem leftDualTensorIsoIhom_inv_apply (V W : FDRep k G) (f : V ⟶[FDRep k G] W) :
    dsimp% (leftDualTensorIsoIhom V W).inv.hom.hom f = (dualTensorHomEquiv k V W).symm f.hom := rfl

/-- Naturality of `FDRep.leftDualTensorIsoIhom` in the target representation `W`. -/
@[reassoc]
theorem leftDualTensorIsoIhom_naturality_right (V : FDRep k G) {W₁ W₂ : FDRep k G} (f : W₁ ⟶ W₂) :
    (ᘁV : FDRep k G) ◁ f ≫ (leftDualTensorIsoIhom V W₂).hom =
      (leftDualTensorIsoIhom V W₁).hom ≫ (ihom V).map f := by
  refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun (φ : Module.Dual k V) w ↦ ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun (v : V) ↦ ?_)
  change (dualTensorHom k V W₂ (φ ⊗ₜ[k] f.hom.hom.hom w)) v =
    f.hom.hom.hom ((dualTensorHom k V W₁ (φ ⊗ₜ[k] w)) v)
  rw [dualTensorHom_apply, dualTensorHom_apply, map_smul]

/-- Canonical isomorphism identifying the contragredient right dual `Vᘁ` in `FDRep k G` with the
internal dual `(V ⟶[FDRep k G] 𝟙_ (FDRep k G))`. -/
@[expose]
noncomputable def rightDualIsoIhomUnit (V : FDRep k G) :
    Vᘁ ≅ (V ⟶[FDRep k G] 𝟙_ (FDRep k G)) :=
  (ρ_ Vᘁ).symm ≪≫ dualTensorIsoIhom V (𝟙_ (FDRep k G))

/-- Definitional equation for `FDRep.rightDualIsoIhomUnit`. -/
theorem rightDualIsoIhomUnit_def (V : FDRep k G) :
    rightDualIsoIhomUnit V = (ρ_ Vᘁ).symm ≪≫ dualTensorIsoIhom V (𝟙_ (FDRep k G)) := rfl

/-- Forward evaluation of `FDRep.rightDualIsoIhomUnit` on a dual functional `φ`. -/
@[simp, grind =]
theorem rightDualIsoIhomUnit_hom_apply (V : FDRep k G) (φ : Module.Dual k V) (v : V) :
    dsimp% (((rightDualIsoIhomUnit V).hom.hom.hom φ).hom v) = φ v := by
  change (dualTensorHom k V k (φ ⊗ₜ[k] (1 : k))) v = φ v
  rw [dualTensorHom_apply, smul_eq_mul, mul_one]

/-- Inverse evaluation of `FDRep.rightDualIsoIhomUnit` on an element of
`V ⟶[FDRep k G] 𝟙_ (FDRep k G)`. -/
@[simp, grind =]
theorem rightDualIsoIhomUnit_inv_apply (V : FDRep k G)
    (f : V ⟶[FDRep k G] 𝟙_ (FDRep k G)) :
    dsimp% ((rightDualIsoIhomUnit V).inv.hom.hom f) = f.hom := by
  apply LinearMap.ext; intro (v : V)
  have h := congrArg (fun g : V ⟶[FDRep k G] 𝟙_ (FDRep k G) ↦ g.hom v)
    (LinearMap.congr_fun
      (congrArg (fun m : (V ⟶[FDRep k G] 𝟙_ (FDRep k G)) ⟶ _ ↦ m.hom.hom.hom)
        (rightDualIsoIhomUnit V).inv_hom_id) f)
  exact (rightDualIsoIhomUnit_hom_apply V _ v).symm.trans h

/-! ### Linear Hom-Space and Invariant Identifications -/

/-- Enriched currying along the monoidal unit identifies `(V ⟶ W)` `k`-linearly with
`(𝟙_ (FDRep k G) ⟶ (V ⟶[FDRep k G] W))`. -/
@[expose]
noncomputable def homLinearEquivTensorUnitToIhom (V W : FDRep k G) :
    (V ⟶ W) ≃ₗ[k] (𝟙_ (FDRep k G) ⟶ (V ⟶[FDRep k G] W)) :=
  { PaperLib.Action.homEquivTensorUnitToIhom V W with
    map_add' _ _ := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
      ModuleCat.hom_ext rfl
    map_smul' _ _ := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
      ModuleCat.hom_ext rfl }

/-- The underlying equivalence of `FDRep.homLinearEquivTensorUnitToIhom` is
`PaperLib.Action.homEquivTensorUnitToIhom`. -/
theorem homLinearEquivTensorUnitToIhom_toEquiv (V W : FDRep k G) :
    (homLinearEquivTensorUnitToIhom V W).toEquiv =
      PaperLib.Action.homEquivTensorUnitToIhom V W := rfl

/-- Pointwise evaluation of `FDRep.homLinearEquivTensorUnitToIhom` on `f : V ⟶ W`, `r : k`, and
`v : V`. -/
@[simp, grind =]
theorem homLinearEquivTensorUnitToIhom_apply (V W : FDRep k G) (f : V ⟶ W) (r : k) (v : V) :
    dsimp% (((homLinearEquivTensorUnitToIhom V W f).hom.hom.hom r).hom v) =
      r • f.hom.hom.hom v := by
  change f.hom.hom.hom ((ρ_ V.V.obj).hom.hom (v ⊗ₜ[k] r)) = r • f.hom.hom.hom v
  rw [show (ρ_ V.V.obj).hom.hom (v ⊗ₜ[k] r) = r • v from rfl, map_smul]

/-- Pointwise inverse evaluation of `FDRep.homLinearEquivTensorUnitToIhom` via evaluation at
`1 : k`. -/
@[simp, grind =]
theorem homLinearEquivTensorUnitToIhom_symm_apply (V W : FDRep k G)
    (g : 𝟙_ (FDRep k G) ⟶ (V ⟶[FDRep k G] W)) (v : V) :
    (((homLinearEquivTensorUnitToIhom V W).symm g).hom.hom.hom v) =
      ((g.hom.hom.hom (1 : k)).hom v) := rfl

/-- Composing enriched currying with evaluation at `1 : k` identifies equivariant morphism spaces
`(V ⟶ W)` in `FDRep k G` `k`-linearly with the `G`-invariants
`Representation.invariants (V ⟶[FDRep k G] W).ρ` of the internal `Hom` representation. -/
@[expose]
noncomputable def homLinearEquivInvariantsIhom (V W : FDRep k G) :
    (V ⟶ W) ≃ₗ[k] Representation.invariants (V ⟶[FDRep k G] W).ρ :=
  homLinearEquivTensorUnitToIhom V W ≪≫ₗ FDRep.tensorUnitHomEquivInvariants (V ⟶[FDRep k G] W)

/-- Definitional equation for `FDRep.homLinearEquivInvariantsIhom`. -/
theorem homLinearEquivInvariantsIhom_def (V W : FDRep k G) :
    homLinearEquivInvariantsIhom V W =
      (homLinearEquivTensorUnitToIhom V W ≪≫ₗ
        FDRep.tensorUnitHomEquivInvariants (V ⟶[FDRep k G] W)) := rfl

/-- Pointwise evaluation of `FDRep.homLinearEquivInvariantsIhom` on `f : V ⟶ W` recovers
`f.hom.hom.hom`. -/
@[simp, grind =]
theorem coe_homLinearEquivInvariantsIhom_apply (V W : FDRep k G) (f : V ⟶ W) (v : V) :
    dsimp% ((homLinearEquivInvariantsIhom V W f : V ⟶[FDRep k G] W).hom v) = f.hom.hom.hom v := by
  have h1 : (homLinearEquivInvariantsIhom V W f : V ⟶[FDRep k G] W) =
      (homLinearEquivTensorUnitToIhom V W f).hom.hom.hom (1 : k) :=
    FDRep.coe_tensorUnitHomEquivInvariants_apply (V ⟶[FDRep k G] W)
      (homLinearEquivTensorUnitToIhom V W f)
  exact (congrArg (fun ψ : V ⟶[FDRep k G] W ↦ ψ.hom v) h1).trans
    ((homLinearEquivTensorUnitToIhom_apply V W f 1 v).trans (one_smul k _))

/-- Pointwise inverse evaluation of `FDRep.homLinearEquivInvariantsIhom` on an invariant
element `φ`. -/
@[simp, grind =]
theorem homLinearEquivInvariantsIhom_symm_apply (V W : FDRep k G)
    (φ : Representation.invariants (V ⟶[FDRep k G] W).ρ) (v : V) :
    dsimp% (((homLinearEquivInvariantsIhom V W).symm φ).hom.hom.hom v) =
      (φ : V ⟶[FDRep k G] W).hom v := by
  have h := FDRep.tensorUnitHomEquivInvariants_symm_apply_hom_hom_hom (V ⟶[FDRep k G] W) φ
  have h1 : (((FDRep.tensorUnitHomEquivInvariants (V ⟶[FDRep k G] W)).symm φ).hom.hom.hom (1 : k)) =
      (φ : V ⟶[FDRep k G] W) :=
    (LinearMap.congr_fun h (1 : k)).trans
      (LinearMap.toSpanSingleton_apply_one k (V ⟶[FDRep k G] W) (φ : V ⟶[FDRep k G] W))
  exact congrArg (fun ψ : V ⟶[FDRep k G] W ↦ ψ.hom v) h1

/-! ### Dimension and Character of Internal Hom -/

/-- The `k`-dimension of the internal `Hom` representation `(V ⟶[FDRep k G] W)` is the product of
the dimensions of `V` and `W`. -/
theorem finrank_ihom (V W : FDRep k G) :
    Module.finrank k (V ⟶[FDRep k G] W) = Module.finrank k V * Module.finrank k W := by
  have : FiniteDimensional k V.V.obj := V.V.property
  exact ModuleCat.finrank_hom_of_finiteDimensional V.V.obj W.V.obj

/-- The trace character of `(V ⟶[FDRep k G] W)` at `g : G` equals
`V.character g⁻¹ * W.character g`. -/
@[simp, grind =]
theorem char_ihom (V W : FDRep k G) (g : G) :
    (V ⟶[FDRep k G] W).character g = V.character g⁻¹ * W.character g := by
  rw [FDRep.char_iso (ihomIsoOfLinHom V W), FDRep.char_linHom]

/-! ### Preservation of Internal Hom Along `forget₂` and `Action.res` -/

/-- The internal-`Hom` comparison morphism of `forget₂ (FDRep k G) (FGModuleCat k)` at `(V, W)` is
the identity on `V.V ⟶[FGModuleCat k] W.V`. -/
@[simp, grind =]
theorem forget₂_ihomComparison_app (V W : FDRep k G) :
    dsimp% ((forget₂ (FDRep k G) (FGModuleCat k)).ihomComparison V).app W =
      𝟙 (V.V ⟶[FGModuleCat k] W.V) := by
  let u : (V.V ⟶[FGModuleCat k] W.V) ⟶ (V.V ⟶[FGModuleCat k] W.V) :=
    ((forget₂ (FDRep k G) (FGModuleCat k)).ihomComparison V).app W
  change u = 𝟙 (V.V ⟶[FGModuleCat k] W.V)
  apply uncurry_injective
  rw [uncurry_id_eq_ev]
  exact (Functor.uncurry_ihomComparison (forget₂ (FDRep k G) (FGModuleCat k)) V W).trans
    (Category.id_comp ((ihom.ev V.V).app W.V))

/-- `forget₂ (FDRep k G) (FGModuleCat k)` preserves internal `Hom` up to canonical isomorphism (with
identity underlying morphism). -/
instance instIsIsoForget₂IhomComparison (V : FDRep k G) :
    IsIso ((forget₂ (FDRep k G) (FGModuleCat k)).ihomComparison V) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  exact ⟨⟨𝟙 (V.V ⟶[FGModuleCat k] W.V),
    (congrArg (· ≫ 𝟙 (V.V ⟶[FGModuleCat k] W.V))
      (forget₂_ihomComparison_app V W)).trans (Category.comp_id _),
    (congrArg (𝟙 (V.V ⟶[FGModuleCat k] W.V) ≫ ·)
      (forget₂_ihomComparison_app V W)).trans (Category.id_comp _)⟩⟩

/-- Canonical isomorphism witnessing preservation of internal `Hom` by
`forget₂ (FDRep k G) (FGModuleCat k)`. -/
@[expose]
noncomputable def forget₂IhomIso (V W : FDRep k G) :
    (forget₂ (FDRep k G) (FGModuleCat k)).obj (V ⟶[FDRep k G] W) ≅
      ((forget₂ (FDRep k G) (FGModuleCat k)).obj V ⟶[FGModuleCat k]
        (forget₂ (FDRep k G) (FGModuleCat k)).obj W) :=
  (asIso ((forget₂ (FDRep k G) (FGModuleCat k)).ihomComparison V)).app W

/-- The forward morphism of `FDRep.forget₂IhomIso` is the identity on
`V.V ⟶[FGModuleCat k] W.V`. -/
@[simp, grind =]
theorem forget₂IhomIso_hom (V W : FDRep k G) :
    (forget₂IhomIso V W).hom = 𝟙 (V.V ⟶[FGModuleCat k] W.V) :=
  forget₂_ihomComparison_app V W

/-- The inverse morphism of `FDRep.forget₂IhomIso` is the identity on
`V.V ⟶[FGModuleCat k] W.V`. -/
@[simp, grind =]
theorem forget₂IhomIso_inv (V W : FDRep k G) :
    (forget₂IhomIso V W).inv = 𝟙 (V.V ⟶[FGModuleCat k] W.V) := by
  let u : (V.V ⟶[FGModuleCat k] W.V) ⟶ (V.V ⟶[FGModuleCat k] W.V) := (forget₂IhomIso V W).inv
  change u = 𝟙 (V.V ⟶[FGModuleCat k] W.V)
  have h : (forget₂IhomIso V W).hom ≫ u = 𝟙 (V.V ⟶[FGModuleCat k] W.V) :=
    (forget₂IhomIso V W).hom_inv_id
  rw [forget₂IhomIso_hom] at h
  exact (Category.id_comp u).symm.trans h

/-- Naturality of `FDRep.forget₂IhomIso` in the target representation `W`. -/
@[reassoc]
theorem forget₂IhomIso_naturality_right (V : FDRep k G) {W₁ W₂ : FDRep k G} (f : W₁ ⟶ W₂) :
    (forget₂ (FDRep k G) (FGModuleCat k)).map ((ihom V).map f) ≫ (forget₂IhomIso V W₂).hom =
      (forget₂IhomIso V W₁).hom ≫
        (ihom ((forget₂ (FDRep k G) (FGModuleCat k)).obj V)).map
          ((forget₂ (FDRep k G) (FGModuleCat k)).map f) :=
  ((forget₂ (FDRep k G) (FGModuleCat k)).ihomComparison V).naturality f

/-- Canonical isomorphism witnessing preservation of internal `Hom` by restriction
`Action.res (FGModuleCat k) φ : FDRep k G ⥤ FDRep k H` along any group homomorphism `φ : H →* G`. -/
@[expose]
noncomputable def actionResIhomIso {H : Type w} [Group H] (φ : H →* G) (V W : FDRep k G) :
    (Action.res (FGModuleCat k) φ).obj (V ⟶[FDRep k G] W) ≅
      ((Action.res (FGModuleCat k) φ).obj V ⟶[FDRep k H]
        (Action.res (FGModuleCat k) φ).obj W) :=
  (asIso ((Action.res (FGModuleCat k) φ).ihomComparison V)).app W

/-- Definitional equation for `FDRep.actionResIhomIso`. -/
theorem actionResIhomIso_def {H : Type w} [Group H] (φ : H →* G) (V W : FDRep k G) :
    actionResIhomIso φ V W =
      (asIso ((Action.res (FGModuleCat k) φ).ihomComparison V)).app W := rfl

/-- The underlying `FGModuleCat k` morphism of `(FDRep.actionResIhomIso φ V W).hom` is the
identity. -/
@[simp, grind =]
theorem actionResIhomIso_hom_hom {H : Type w} [Group H] (φ : H →* G) (V W : FDRep k G) :
    (actionResIhomIso φ V W).hom.hom = 𝟙 (V.V ⟶[FGModuleCat k] W.V) :=
  PaperLib.Action.res_ihomComparison_app_hom φ V W

/-- The underlying `FGModuleCat k` morphism of `(FDRep.actionResIhomIso φ V W).inv` is the
identity. -/
@[simp, grind =]
theorem actionResIhomIso_inv_hom {H : Type w} [Group H] (φ : H →* G) (V W : FDRep k G) :
    (actionResIhomIso φ V W).inv.hom = 𝟙 (V.V ⟶[FGModuleCat k] W.V) := by
  have h := congrArg Action.Hom.hom (actionResIhomIso φ V W).hom_inv_id
  rw [Action.comp_hom, actionResIhomIso_hom_hom, Action.id_hom] at h
  exact (Category.id_comp _).symm.trans h

/-- Covariant naturality of `FDRep.actionResIhomIso` in the target representation `W`. -/
@[reassoc]
theorem actionResIhomIso_naturality_right {H : Type w} [Group H] (φ : H →* G) (V : FDRep k G)
    {W₁ W₂ : FDRep k G} (f : W₁ ⟶ W₂) :
    (Action.res (FGModuleCat k) φ).map ((ihom V).map f) ≫ (actionResIhomIso φ V W₂).hom =
      (actionResIhomIso φ V W₁).hom ≫
        (ihom ((Action.res (FGModuleCat k) φ).obj V)).map
          ((Action.res (FGModuleCat k) φ).map f) :=
  ((Action.res (FGModuleCat k) φ).ihomComparison V).naturality f

/-- Contravariant naturality of `FDRep.actionResIhomIso` in the source representation `V`. -/
@[reassoc]
theorem actionResIhomIso_naturality_left {H : Type w} [Group H] (φ : H →* G)
    {V₁ V₂ : FDRep k G} (f : V₁ ⟶ V₂) (W : FDRep k G) :
    (Action.res (FGModuleCat k) φ).map ((MonoidalClosed.pre f).app W) ≫
        (actionResIhomIso φ V₁ W).hom =
      (actionResIhomIso φ V₂ W).hom ≫
        (MonoidalClosed.pre ((Action.res (FGModuleCat k) φ).map f)).app
          ((Action.res (FGModuleCat k) φ).obj W) :=
  (congrArg (fun τ ↦ τ.app W)
    (Functor.ihomComparison_whiskerLeft (Action.res (FGModuleCat k) φ) f)).symm

end ClosedField

/-! ### Linear Equivalence `FDRep R G ≌ Rep.FGSubcategory R G` -/

section SubcategoryEquivRing

variable (R : Type u) (G : Type v) [Ring R] [Monoid G]

/-- Lift of the forgetful functor `forget₂ (FDRep R G) (Rep R G)` to the full subcategory
`Rep.FGSubcategory R G` of finitely generated `R`-linear representations. -/
@[expose, implicit_reducible]
noncomputable def toRepFGSubcategory : FDRep R G ⥤ Rep.FGSubcategory R G :=
  (Rep.isFG.{u, v, u} R G).lift (forget₂ (FDRep R G) (Rep R G)) fun A ↦
    (Rep.isFG_iff _).mpr (FDRep.moduleFinite_forget₂_obj A)

/-- Definitional equation for `FDRep.toRepFGSubcategory`. -/
theorem toRepFGSubcategory_def :
    toRepFGSubcategory R G =
      (Rep.isFG.{u, v, u} R G).lift (forget₂ (FDRep R G) (Rep R G)) fun A ↦
        (Rep.isFG_iff _).mpr (FDRep.moduleFinite_forget₂_obj A) := rfl

/-- The underlying `Rep R G` object of `(FDRep.toRepFGSubcategory R G).obj V` is
`(forget₂ (FDRep R G) (Rep R G)).obj V`. -/
@[simp, grind =]
theorem toRepFGSubcategory_obj_obj (V : FDRep R G) :
    ((toRepFGSubcategory R G).obj V).obj = (forget₂ (FDRep R G) (Rep R G)).obj V := rfl

/-- The underlying `Rep R G` morphism of `(FDRep.toRepFGSubcategory R G).map f` is
`(forget₂ (FDRep R G) (Rep R G)).map f`. -/
@[simp, grind =]
theorem toRepFGSubcategory_map_hom {V W : FDRep R G} (f : V ⟶ W) :
    ((toRepFGSubcategory R G).map f).hom = (forget₂ (FDRep R G) (Rep R G)).map f := rfl

/-- `FDRep.toRepFGSubcategory R G` factors `forget₂ (FDRep R G) (Rep R G)` on the nose through the
full-subcategory inclusion `(Rep.isFG R G).ι`. -/
@[simp, grind =]
theorem toRepFGSubcategory_comp_ι :
    toRepFGSubcategory R G ⋙ (Rep.isFG.{u, v, u} R G).ι = forget₂ (FDRep R G) (Rep R G) := rfl

/-- `FDRep.toRepFGSubcategory R G` is faithful over any ring `R` and monoid `G`. -/
instance instFaithfulToRepFGSubcategory : (toRepFGSubcategory R G).Faithful :=
  inferInstanceAs ((Rep.isFG.{u, v, u} R G).lift (forget₂ (FDRep R G) (Rep R G)) _).Faithful

/-- `FDRep.toRepFGSubcategory R G` is an additive functor over any ring `R` and monoid `G`. -/
instance instAdditiveToRepFGSubcategory : (toRepFGSubcategory R G).Additive where
  map_add := rfl

end SubcategoryEquivRing

section SubcategoryEquivCommRing

variable (R : Type u) (G : Type v) [CommRing R] [Monoid G]

/-- `FDRep.toRepFGSubcategory R G` is full over any commutative ring `R` and monoid `G`. -/
instance instFullToRepFGSubcategory : (toRepFGSubcategory R G).Full :=
  inferInstanceAs ((Rep.isFG.{u, v, u} R G).lift (forget₂ (FDRep R G) (Rep R G)) _).Full

/-- `FDRep.toRepFGSubcategory R G` is an `R`-linear functor over any commutative ring `R` and
monoid `G`. -/
instance instLinearToRepFGSubcategory : (toRepFGSubcategory R G).Linear R where
  map_smul _ _ := rfl

/-- Inverse functor `Rep.FGSubcategory R G ⥤ FDRep R G` bundling a module-finite object of
`Rep.{u} R G` directly as an object of `FDRep R G` via `FDRep.of`. -/
@[expose, implicit_reducible]
noncomputable def fromRepFGSubcategory : Rep.FGSubcategory R G ⥤ FDRep R G where
  obj A :=
    have : Module.Finite R A.obj := A.property
    FDRep.of A.obj.ρ
  map {A B} f :=
    have : Module.Finite R A.obj := A.property
    have : Module.Finite R B.obj := B.property
    ⟨FGModuleCat.ofHom f.hom.hom.toLinearMap, fun g ↦
      FGModuleCat.hom_ext (f.hom.hom.isIntertwining' g)⟩

/-- The representation action of `(FDRep.fromRepFGSubcategory R G).obj A` agrees with `A.obj.ρ`. -/
@[simp, grind =]
theorem fromRepFGSubcategory_obj_ρ (A : Rep.FGSubcategory R G) :
    ((fromRepFGSubcategory R G).obj A).ρ = A.obj.ρ := rfl

/-- The underlying `R`-linear map of `(FDRep.fromRepFGSubcategory R G).map f` is
`f.hom.hom.toLinearMap`. -/
@[simp, grind =]
theorem fromRepFGSubcategory_map_hom_hom_hom {A B : Rep.FGSubcategory R G} (f : A ⟶ B) :
    ((fromRepFGSubcategory R G).map f).hom.hom.hom = f.hom.hom.toLinearMap := rfl

/-- `FDRep.fromRepFGSubcategory R G` is an additive functor. -/
instance instAdditiveFromRepFGSubcategory : (fromRepFGSubcategory R G).Additive where
  map_add := rfl

/-- `FDRep.fromRepFGSubcategory R G` is an `R`-linear functor. -/
instance instLinearFromRepFGSubcategory : (fromRepFGSubcategory R G).Linear R where
  map_smul _ _ := rfl

/-- Over any commutative ring `R` and monoid `G`, the forgetful functor
`forget₂ (FDRep R G) (Rep R G)` lifts to an `R`-linear equivalence of categories
`FDRep R G ≌ Rep.FGSubcategory R G` onto the full subcategory of finitely generated `R`-linear
representations in `Rep.{u} R G`. -/
@[expose]
noncomputable def equivRepFGSubcategory : FDRep R G ≌ Rep.FGSubcategory R G where
  functor := toRepFGSubcategory R G
  inverse := fromRepFGSubcategory R G
  unitIso := NatIso.ofComponents (fun V ↦ Iso.refl V) fun _ ↦ by ext; rfl
  counitIso := NatIso.ofComponents
    (fun A ↦ (Rep.isFG.{u, v, u} R G).isoMk (Rep.mkIso (Representation.Equiv.refl A.obj.ρ)))
    fun _ ↦ by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

/-- The forward functor of `FDRep.equivRepFGSubcategory R G` is
`FDRep.toRepFGSubcategory R G`. -/
theorem equivRepFGSubcategory_functor :
    (equivRepFGSubcategory R G).functor = toRepFGSubcategory R G := rfl

/-- The inverse functor of `FDRep.equivRepFGSubcategory R G` is
`FDRep.fromRepFGSubcategory R G`. -/
theorem equivRepFGSubcategory_inverse :
    (equivRepFGSubcategory R G).inverse = fromRepFGSubcategory R G := rfl

/-- The forward functor of `FDRep.equivRepFGSubcategory R G` is additive. -/
instance instAdditiveEquivRepFGSubcategoryFunctor :
    (equivRepFGSubcategory R G).functor.Additive :=
  inferInstanceAs (toRepFGSubcategory R G).Additive

/-- The forward functor of `FDRep.equivRepFGSubcategory R G` is `R`-linear. -/
instance instLinearEquivRepFGSubcategoryFunctor :
    (equivRepFGSubcategory R G).functor.Linear R :=
  inferInstanceAs ((toRepFGSubcategory R G).Linear R)

/-- Underlying `Rep R G` object of `(FDRep.equivRepFGSubcategory R G).functor.obj V`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_functor_obj_obj (V : FDRep R G) :
    (((equivRepFGSubcategory R G).functor).obj V).obj =
      (forget₂ (FDRep R G) (Rep R G)).obj V := rfl

/-- Underlying `Rep R G` morphism of `(FDRep.equivRepFGSubcategory R G).functor.map f`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_functor_map_hom {V W : FDRep R G} (f : V ⟶ W) :
    (((equivRepFGSubcategory R G).functor).map f).hom =
      (forget₂ (FDRep R G) (Rep R G)).map f := rfl

/-- Representation action of `(FDRep.equivRepFGSubcategory R G).inverse.obj A`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_inverse_obj_ρ (A : Rep.FGSubcategory R G) :
    (((equivRepFGSubcategory R G).inverse).obj A).ρ = A.obj.ρ := rfl

/-- Underlying `R`-linear map of `(FDRep.equivRepFGSubcategory R G).inverse.map f`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_inverse_map_hom_hom_hom
    {A B : Rep.FGSubcategory R G} (f : A ⟶ B) :
    (((equivRepFGSubcategory R G).inverse).map f).hom.hom.hom = f.hom.hom.toLinearMap := rfl

/-- Composing `(FDRep.equivRepFGSubcategory R G).functor` with the subcategory inclusion recovers
`forget₂ (FDRep R G) (Rep R G)`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_functor_comp_ι :
    (equivRepFGSubcategory R G).functor ⋙ (Rep.isFG.{u, v, u} R G).ι =
      forget₂ (FDRep R G) (Rep R G) := rfl

/-- The unit component of `FDRep.equivRepFGSubcategory R G` at `V` is `𝟙 V`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_unitIso_hom_app (V : FDRep R G) :
    (equivRepFGSubcategory R G).unitIso.hom.app V = 𝟙 V := rfl

/-- The inverse unit component of `FDRep.equivRepFGSubcategory R G` at `V` is `𝟙 V`. -/
@[simp, grind =]
theorem equivRepFGSubcategory_unitIso_inv_app (V : FDRep R G) :
    (equivRepFGSubcategory R G).unitIso.inv.app V = 𝟙 V := rfl

/-- Pointwise evaluation of the counit of `FDRep.equivRepFGSubcategory R G` is the identity. -/
@[simp, grind =]
theorem equivRepFGSubcategory_counitIso_hom_app_apply (A : Rep.FGSubcategory R G) (a : A.obj) :
    dsimp% (((equivRepFGSubcategory R G).counitIso.hom.app A).hom.hom a) = a := rfl

/-- Pointwise evaluation of the inverse counit of `FDRep.equivRepFGSubcategory R G` is the
identity. -/
@[simp, grind =]
theorem equivRepFGSubcategory_counitIso_inv_app_apply (A : Rep.FGSubcategory R G) (a : A.obj) :
    dsimp% (((equivRepFGSubcategory R G).counitIso.inv.app A).hom.hom a) = a := rfl

end SubcategoryEquivCommRing

end FDRep
