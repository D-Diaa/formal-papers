module

public import Mathlib.RingTheory.Smooth.Basic
public import PaperLib.RingTheory.Kaehler.Secondary
public import PaperLib.RingTheory.Smooth.Exal.DerivationTorsor
public import TauCeti.Examples.RingTheory.Extension.SquareZero
public import TauCeti.RingTheory.Extension.SquareZero.Basic

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.Smooth.SquareZero

/-!
# Bridge Between Square-Zero Extensions, Kähler Differentials, and Formal Smoothness

This module connects square-zero algebra extensions (`TauCeti.SquareZeroExtension`), their
morphisms and splittings (`TauCeti.SquareZeroExtension.Hom`,
`TauCeti.SquareZeroExtension.Splitting`), classical Kähler differentials (`KaehlerDifferential`,
`Ω[A⁄R]`), secondary Kähler differentials (`RingTheory.SecondaryKaehlerDifferential`), and
Grothendieck's formal smoothness criterion (`Algebra.FormallySmooth`), proved under standard Lean
axioms.

## Main definitions and results

1. **Splittings, Derivations, and the Kähler Torsor**:
   `splittingDiff`, `splittingAddDer`, `splittingKaehlerDiff`, `splittingAddKaehler`,
   `splittingDiff_eq_derivationEquiv`, functoriality under `f : E ⟶ F` (`splittingEquivOfHom`),
   basepoint and trivial extension equivalences (`splittingEquivDerivation`,
   `splittingEquivKaehlerHom`, `trivialSplittingEquivKaehlerHom`), explicit `AddTorsor`
   `splittingKaehlerAddTorsor`, and `splittingTorsor_over_kaehlerHom`.
2. **Universal Secondary Kähler Maps into Square-Zero Thickenings**:
   `secondaryKaehlerToSplitExtensionMap`, `secondaryKaehlerToTrivSqZeroMap`, relation submodule
   compatibility (`secondaryRelSpan_le_ker_comp_mkQ`, `ker_mkQ_eq_secondaryRelSpan`),
   corepresentability `secondaryKaehler_to_trivialSquareZero`,
   `secondaryKaehlerEquivTrivSqZeroLift`, and `baseEquivKaehler` compatibility.
3. **Grothendieck Infinitesimal Lifting Criterion and Polynomial Algebras**:
   `formalSmooth_iff_squareZeroSplitting`, `formalSmooth_iff_subsingleton_exal`,
   `mvPolynomialSplittingOfPreimage`, `mvPolynomialSplittingEquivFun`,
   `polynomialSplittingOfPreimage`, and `polynomialSplittingEquiv`.
4. **Concrete Examples**:
   Polynomial examples on `ℤ[X]` (`intPolynomialDerivativeSplitting`,
   `intPolynomial_splittingKaehlerDiff_ne_zero`, `intPolynomialSecondaryLift`) and the
   non-smoothness example `not_formallySmooth_int_zmodTwo` via
   `TauCeti.SquareZeroExtension.zmodFour`.
-/

public section

open CategoryTheory TensorProduct
open scoped Polynomial PaperLib.SquareZeroExtension PaperLib.SquareZeroExtension.Splitting

namespace RingTheory.SquareZeroKaehlerInterop

section SplittingsAndTorsor

universe w

variable {R : Type*} {A : Type*} {M : Type*}
  [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]

private lemma kaehlerHom_ext {f g : Ω[A⁄R] →ₗ[A] M}
    (h : ∀ a : A, f (KaehlerDifferential.D R A a) = g (KaehlerDifferential.D R A a)) :
    f = g := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have _ : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  apply Derivation.liftKaehlerDifferential_unique; ext a; exact h a

section WithModuleR

variable [Module R M]

/-- Translating a splitting `s : E.Splitting` by an `R`-derivation `D : Derivation R A M`. -/
def splittingAddDer {E : TauCeti.SquareZeroExtension.{w} R A M}
    (D : Derivation R A M) (s : E.Splitting) : E.Splitting :=
  PaperLib.SquareZeroExtension.Splitting.vadd D s

/-- `splittingAddDer D s` coincides with `D +ᵥ s` from
`PaperLib.RingTheory.Smooth.Exal.DerivationTorsor`. -/
theorem splittingAddDer_eq_vadd {E : TauCeti.SquareZeroExtension.{w} R A M}
    (D : Derivation R A M) (s : E.Splitting) :
    splittingAddDer D s = D +ᵥ s := by
  unfold splittingAddDer; rfl

/-- Evaluation of `(splittingAddDer D s).toAlgHom` on `a : A`. -/
@[simp]
theorem splittingAddDer_toAlgHom_apply {E : TauCeti.SquareZeroExtension.{w} R A M}
    (D : Derivation R A M) (s : E.Splitting) (a : A) :
    (splittingAddDer D s).toAlgHom a = s.toAlgHom a + E.ι (D a) := by
  unfold splittingAddDer
  exact PaperLib.SquareZeroExtension.Splitting.vadd_toAlgHom_apply D s a

/-- The zero derivation acts trivially on splittings. -/
@[simp]
theorem splittingAddDer_zero {E : TauCeti.SquareZeroExtension.{w} R A M} (s : E.Splitting) :
    splittingAddDer (0 : Derivation R A M) s = s := by
  unfold splittingAddDer; exact zero_vadd (Derivation R A M) s

/-- Additive action law for `splittingAddDer`. -/
theorem splittingAddDer_add {E : TauCeti.SquareZeroExtension.{w} R A M}
    (D₁ D₂ : Derivation R A M) (s : E.Splitting) :
    splittingAddDer (D₁ + D₂) s = splittingAddDer D₁ (splittingAddDer D₂ s) := by
  unfold splittingAddDer; exact add_vadd D₁ D₂ s

section WithTower

variable [IsScalarTower R A M]

/-- The `R`-derivation `A → M` measuring the difference `s₁ - s₂` between two splittings of a
square-zero extension `E` of `A` by `M`. -/
noncomputable def splittingDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : Derivation R A M :=
  PaperLib.SquareZeroExtension.Splitting.vsub s₁ s₂

/-- `splittingDiff s₁ s₂` coincides with `s₁ -ᵥ s₂` from
`PaperLib.RingTheory.Smooth.Exal.DerivationTorsor`. -/
theorem splittingDiff_eq_vsub {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) :
    splittingDiff s₁ s₂ = s₁ -ᵥ s₂ := by
  unfold splittingDiff; rfl

/-- Applying `E.ι` to `splittingDiff s₁ s₂ a` recovers `s₁.toAlgHom a - s₂.toAlgHom a`. -/
@[simp]
theorem ι_splittingDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) (a : A) :
    E.ι (splittingDiff s₁ s₂ a) = s₁.toAlgHom a - s₂.toAlgHom a := by
  unfold splittingDiff
  exact PaperLib.SquareZeroExtension.Splitting.ι_vsub_apply s₁ s₂ a

/-- The difference derivation of a splitting with itself vanishes. -/
@[simp]
theorem splittingDiff_self {E : TauCeti.SquareZeroExtension.{w} R A M} (s : E.Splitting) :
    splittingDiff s s = 0 := by
  unfold splittingDiff; exact PaperLib.SquareZeroExtension.Splitting.vsub_self s

/-- Antisymmetry of `splittingDiff`. -/
theorem splittingDiff_antisymm {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : splittingDiff s₁ s₂ = -splittingDiff s₂ s₁ := by
  ext a; apply E.ι_injective; simp [neg_sub]

/-- Cocycle additivity of `splittingDiff`. -/
theorem splittingDiff_add_splittingDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ s₃ : E.Splitting) :
    splittingDiff s₁ s₂ + splittingDiff s₂ s₃ = splittingDiff s₁ s₃ := by
  ext a; apply E.ι_injective; simp [sub_add_sub_cancel]

/-- Two splittings agree if and only if their difference derivation vanishes. -/
theorem splittingDiff_eq_zero_iff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : splittingDiff s₁ s₂ = 0 ↔ s₁ = s₂ := by
  unfold splittingDiff; exact PaperLib.SquareZeroExtension.Splitting.vsub_eq_zero_iff_eq

/-- Recovering `D` from `splittingAddDer D s` and `s`. -/
@[simp]
theorem splittingDiff_splittingAddDer {E : TauCeti.SquareZeroExtension.{w} R A M}
    (D : Derivation R A M) (s : E.Splitting) : splittingDiff (splittingAddDer D s) s = D := by
  unfold splittingDiff splittingAddDer
  exact PaperLib.SquareZeroExtension.Splitting.vadd_vsub' D s

/-- Translating `s₂` by `splittingDiff s₁ s₂` recovers `s₁`. -/
@[simp]
theorem splittingAddDer_splittingDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : splittingAddDer (splittingDiff s₁ s₂) s₂ = s₁ := by
  unfold splittingDiff splittingAddDer
  exact PaperLib.SquareZeroExtension.Splitting.vsub_vadd' s₁ s₂

/-- Equivalence between `splittingAddDer D s₂ = s₁` and `D = splittingDiff s₁ s₂`. -/
theorem splittingAddDer_eq_iff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (D : Derivation R A M) (s₁ s₂ : E.Splitting) :
    splittingAddDer D s₂ = s₁ ↔ D = splittingDiff s₁ s₂ :=
  ⟨by rintro rfl; exact (splittingDiff_splittingAddDer D s₂).symm,
   by rintro rfl; exact splittingAddDer_splittingDiff s₁ s₂⟩

end WithTower

end WithModuleR

/-- The `A`-linear Kähler homomorphism `Ω[A⁄R] →ₗ[A] M` measuring the difference `s₁ - s₂`
between two splittings of a square-zero extension `E` of `A` by `M`. -/
noncomputable def splittingKaehlerDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : Ω[A⁄R] →ₗ[A] M :=
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have _ : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (splittingDiff s₁ s₂).liftKaehlerDifferential

/-- Applying `E.ι` to `splittingKaehlerDiff s₁ s₂ (KaehlerDifferential.D R A a)` recovers
`s₁.toAlgHom a - s₂.toAlgHom a`. -/
@[simp]
theorem ι_splittingKaehlerDiff_D {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) (a : A) :
    E.ι (splittingKaehlerDiff s₁ s₂ (KaehlerDifferential.D R A a)) =
      s₁.toAlgHom a - s₂.toAlgHom a := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have _ : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  unfold splittingKaehlerDiff; rw [Derivation.liftKaehlerDifferential_comp_D, ι_splittingDiff]

/-- Evaluating `splittingKaehlerDiff s₁ s₂` on `KaehlerDifferential.D R A a` recovers
`splittingDiff s₁ s₂ a`. -/
@[simp]
theorem splittingKaehlerDiff_D [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (s₁ s₂ : E.Splitting) (a : A) :
    splittingKaehlerDiff s₁ s₂ (KaehlerDifferential.D R A a) = splittingDiff s₁ s₂ a := by
  apply E.ι_injective; simp

/-- `KaehlerDifferential.linearMapEquivDerivation` maps `splittingKaehlerDiff s₁ s₂` to
`splittingDiff s₁ s₂`. -/
theorem splittingDiff_eq_derivationEquiv [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (s₁ s₂ : E.Splitting) :
    KaehlerDifferential.linearMapEquivDerivation R A (splittingKaehlerDiff s₁ s₂) =
      splittingDiff s₁ s₂ := by ext a; simp

/-- `splittingKaehlerDiff s₁ s₂` is the inverse image of `splittingDiff s₁ s₂` under
`KaehlerDifferential.linearMapEquivDerivation R A`. -/
theorem splittingKaehlerDiff_eq_symm_derivationEquiv [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (s₁ s₂ : E.Splitting) :
    splittingKaehlerDiff s₁ s₂ =
      (KaehlerDifferential.linearMapEquivDerivation R A).symm (splittingDiff s₁ s₂) :=
  (KaehlerDifferential.linearMapEquivDerivation R A).eq_symm_apply.2
    (splittingDiff_eq_derivationEquiv s₁ s₂)

/-- Translating a splitting `s : E.Splitting` by an `A`-linear Kähler homomorphism
`φ : Ω[A⁄R] →ₗ[A] M`. -/
noncomputable def splittingAddKaehler {E : TauCeti.SquareZeroExtension.{w} R A M}
    (φ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting) : E.Splitting :=
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have _ : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  splittingAddDer (KaehlerDifferential.linearMapEquivDerivation R A φ) s

/-- Evaluation of `(splittingAddKaehler φ s).toAlgHom` on `a : A`. -/
@[simp]
theorem splittingAddKaehler_toAlgHom_apply {E : TauCeti.SquareZeroExtension.{w} R A M}
    (φ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting) (a : A) :
    (splittingAddKaehler φ s).toAlgHom a =
      s.toAlgHom a + E.ι (φ (KaehlerDifferential.D R A a)) := by
  unfold splittingAddKaehler; simp

/-- Compatibility between `splittingAddKaehler` and `splittingAddDer`. -/
theorem splittingAddKaehler_eq_splittingAddDer [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (φ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting) :
    splittingAddKaehler φ s =
      splittingAddDer (KaehlerDifferential.linearMapEquivDerivation R A φ) s := by ext a; simp

/-- The difference Kähler homomorphism of a splitting with itself vanishes. -/
@[simp]
theorem splittingKaehlerDiff_self {E : TauCeti.SquareZeroExtension.{w} R A M} (s : E.Splitting) :
    splittingKaehlerDiff s s = 0 := by apply kaehlerHom_ext; intro a; apply E.ι_injective; simp

/-- Antisymmetry of `splittingKaehlerDiff`. -/
theorem splittingKaehlerDiff_antisymm {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : splittingKaehlerDiff s₁ s₂ = -splittingKaehlerDiff s₂ s₁ := by
  apply kaehlerHom_ext; intro a; apply E.ι_injective; simp [neg_sub]

/-- Cocycle additivity of `splittingKaehlerDiff`. -/
theorem splittingKaehlerDiff_add_splittingKaehlerDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ s₃ : E.Splitting) :
    splittingKaehlerDiff s₁ s₂ + splittingKaehlerDiff s₂ s₃ = splittingKaehlerDiff s₁ s₃ := by
  apply kaehlerHom_ext; intro a; apply E.ι_injective; simp [sub_add_sub_cancel]

/-- Two splittings agree if and only if their difference Kähler homomorphism vanishes. -/
theorem splittingKaehlerDiff_eq_zero_iff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) : splittingKaehlerDiff s₁ s₂ = 0 ↔ s₁ = s₂ := by
  constructor
  · intro h; ext a
    have ha : E.ι (splittingKaehlerDiff s₁ s₂ (KaehlerDifferential.D R A a)) = 0 := by simp [h]
    rw [ι_splittingKaehlerDiff_D, sub_eq_zero] at ha; exact ha
  · rintro rfl; exact splittingKaehlerDiff_self s₁

/-- The zero Kähler homomorphism acts trivially on splittings. -/
@[simp]
theorem splittingAddKaehler_zero {E : TauCeti.SquareZeroExtension.{w} R A M} (s : E.Splitting) :
    splittingAddKaehler (0 : Ω[A⁄R] →ₗ[A] M) s = s := by ext a; simp

/-- Additive action law for `splittingAddKaehler`. -/
theorem splittingAddKaehler_add {E : TauCeti.SquareZeroExtension.{w} R A M}
    (φ₁ φ₂ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting) :
    splittingAddKaehler (φ₁ + φ₂) s = splittingAddKaehler φ₁ (splittingAddKaehler φ₂ s) := by
  ext a; simp only [splittingAddKaehler_toAlgHom_apply, LinearMap.add_apply, map_add]; abel

/-- Recovering `φ` from `splittingAddKaehler φ s` and `s`. -/
@[simp]
theorem splittingKaehlerDiff_splittingAddKaehler {E : TauCeti.SquareZeroExtension.{w} R A M}
    (φ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting) :
    splittingKaehlerDiff (splittingAddKaehler φ s) s = φ := by
  apply kaehlerHom_ext; intro a; apply E.ι_injective; simp

/-- Translating `s₂` by `splittingKaehlerDiff s₁ s₂` recovers `s₁`. -/
@[simp]
theorem splittingAddKaehler_splittingKaehlerDiff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s₁ s₂ : E.Splitting) :
    splittingAddKaehler (splittingKaehlerDiff s₁ s₂) s₂ = s₁ := by ext a; simp

/-- Equivalence between `splittingAddKaehler φ s₂ = s₁` and `φ = splittingKaehlerDiff s₁ s₂`. -/
theorem splittingAddKaehler_eq_iff {E : TauCeti.SquareZeroExtension.{w} R A M}
    (φ : Ω[A⁄R] →ₗ[A] M) (s₁ s₂ : E.Splitting) :
    splittingAddKaehler φ s₂ = s₁ ↔ φ = splittingKaehlerDiff s₁ s₂ :=
  ⟨by rintro rfl; exact (splittingKaehlerDiff_splittingAddKaehler φ s₂).symm,
   by rintro rfl; exact splittingAddKaehler_splittingKaehlerDiff s₁ s₂⟩

section Functoriality

variable {E F : TauCeti.SquareZeroExtension.{w} R A M}

/-- `splittingDiff` is invariant under pushing forward splittings along a morphism of extensions. -/
@[simp]
theorem splittingDiff_map [Module R M] [IsScalarTower R A M] (f : E ⟶ F) (s₁ s₂ : E.Splitting) :
    splittingDiff (s₁.map f) (s₂.map f) = splittingDiff s₁ s₂ := by
  unfold splittingDiff; exact PaperLib.SquareZeroExtension.Splitting.vsub_map f s₁ s₂

/-- `splittingKaehlerDiff` is invariant under pushing forward splittings along `f : E ⟶ F`. -/
@[simp]
theorem splittingKaehlerDiff_map (f : E ⟶ F) (s₁ s₂ : E.Splitting) :
    splittingKaehlerDiff (s₁.map f) (s₂.map f) = splittingKaehlerDiff s₁ s₂ := by
  apply kaehlerHom_ext; intro a; apply F.ι_injective
  rw [ι_splittingKaehlerDiff_D, TauCeti.SquareZeroExtension.Splitting.map_toAlgHom,
    TauCeti.SquareZeroExtension.Splitting.map_toAlgHom, AlgHom.comp_apply, AlgHom.comp_apply,
    ← map_sub, ← ι_splittingKaehlerDiff_D, f.toAlgHom_ι]

/-- `splittingAddDer` commutes with pushing forward splittings along `f : E ⟶ F`. -/
@[simp]
theorem splittingAddDer_map [Module R M]
    (f : E ⟶ F) (D : Derivation R A M) (s : E.Splitting) :
    (splittingAddDer D s).map f = splittingAddDer D (s.map f) := by
  unfold splittingAddDer; exact PaperLib.SquareZeroExtension.Splitting.map_vadd f D s

/-- `splittingAddKaehler` commutes with pushing forward splittings along `f : E ⟶ F`. -/
@[simp]
theorem splittingAddKaehler_map (f : E ⟶ F) (φ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting) :
    (splittingAddKaehler φ s).map f = splittingAddKaehler φ (s.map f) := by ext a; simp

/-- Pushing forward a splitting along `f : E ⟶ F` acts via `f.toAlgEquiv`. -/
theorem splitting_map_toAlgEquiv (f : E ⟶ F) (s : E.Splitting) (a : A) :
    (s.map f).toAlgHom a = f.toAlgEquiv (s.toAlgHom a) := by
  rw [TauCeti.SquareZeroExtension.Splitting.map_toAlgHom, AlgHom.comp_apply,
    TauCeti.SquareZeroExtension.Hom.toAlgEquiv_apply]

/-- Transporting a splitting backward along `inv f` acts via `f.toAlgEquiv.symm`. -/
theorem splitting_map_inv_toAlgEquiv (f : E ⟶ F) (t : F.Splitting) (a : A) :
    (t.map (inv f)).toAlgHom a = f.toAlgEquiv.symm (t.toAlgHom a) := by
  apply f.toAlgEquiv.injective; rw [f.toAlgEquiv.apply_symm_apply, ← splitting_map_toAlgEquiv]
  exact congrArg (fun s ↦ s.toAlgHom a) (by ext x; simp : (t.map (inv f)).map f = t)

/-- Bijection between splittings induced by a morphism `f : E ⟶ F` of square-zero extensions. -/
noncomputable def splittingEquivOfHom (f : E ⟶ F) : E.Splitting ≃ F.Splitting :=
  PaperLib.SquareZeroExtension.Splitting.mapEquiv f

/-- `splittingEquivOfHom f` coincides with `PaperLib.SquareZeroExtension.Splitting.mapEquiv f`. -/
theorem splittingEquivOfHom_eq_mapEquiv (f : E ⟶ F) :
    splittingEquivOfHom f = PaperLib.SquareZeroExtension.Splitting.mapEquiv f := by
  unfold splittingEquivOfHom; rfl

/-- Forward evaluation of `splittingEquivOfHom`. -/
@[simp]
theorem splittingEquivOfHom_apply (f : E ⟶ F) (s : E.Splitting) :
    splittingEquivOfHom f s = s.map f := by
  unfold splittingEquivOfHom
  exact PaperLib.SquareZeroExtension.Splitting.mapEquiv_apply f s

/-- Inverse evaluation of `splittingEquivOfHom`. -/
@[simp]
theorem splittingEquivOfHom_symm_apply (f : E ⟶ F) (t : F.Splitting) :
    (splittingEquivOfHom f).symm t = t.map (inv f) := by
  rw [splittingEquivOfHom_eq_mapEquiv, PaperLib.SquareZeroExtension.Splitting.mapEquiv_symm,
    PaperLib.SquareZeroExtension.Splitting.mapEquiv_apply]

end Functoriality

section BasepointEquivs

/-- Basepoint equivalence identifying `E.Splitting` with `Derivation R A M` via a fixed
splitting `s : E.Splitting`. -/
noncomputable def splittingEquivDerivation [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (s : E.Splitting) :
    E.Splitting ≃ Derivation R A M where
  toFun s' := splittingDiff s' s
  invFun D := splittingAddDer D s
  left_inv s' := splittingAddDer_splittingDiff s' s
  right_inv D := splittingDiff_splittingAddDer D s

/-- Forward evaluation of `splittingEquivDerivation`. -/
@[simp]
theorem splittingEquivDerivation_apply [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (s s' : E.Splitting) :
    splittingEquivDerivation s s' = splittingDiff s' s := by
  unfold splittingEquivDerivation; rfl

/-- Inverse evaluation of `splittingEquivDerivation`. -/
@[simp]
theorem splittingEquivDerivation_symm_apply [Module R M] [IsScalarTower R A M]
    {E : TauCeti.SquareZeroExtension.{w} R A M} (s : E.Splitting) (D : Derivation R A M) :
    (splittingEquivDerivation s).symm D = splittingAddDer D s := by
  unfold splittingEquivDerivation; rfl

/-- Basepoint equivalence identifying `E.Splitting` with `Ω[A⁄R] →ₗ[A] M` via a fixed
splitting `s : E.Splitting`. -/
noncomputable def splittingEquivKaehlerHom {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s : E.Splitting) : E.Splitting ≃ (Ω[A⁄R] →ₗ[A] M) where
  toFun s' := splittingKaehlerDiff s' s
  invFun φ := splittingAddKaehler φ s
  left_inv s' := splittingAddKaehler_splittingKaehlerDiff s' s
  right_inv φ := splittingKaehlerDiff_splittingAddKaehler φ s

/-- Forward evaluation of `splittingEquivKaehlerHom`. -/
@[simp]
theorem splittingEquivKaehlerHom_apply {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s s' : E.Splitting) : splittingEquivKaehlerHom s s' = splittingKaehlerDiff s' s := by
  unfold splittingEquivKaehlerHom; rfl

/-- Inverse evaluation of `splittingEquivKaehlerHom`. -/
@[simp]
theorem splittingEquivKaehlerHom_symm_apply {E : TauCeti.SquareZeroExtension.{w} R A M}
    (s : E.Splitting) (φ : Ω[A⁄R] →ₗ[A] M) :
    (splittingEquivKaehlerHom s).symm φ = splittingAddKaehler φ s := by
  unfold splittingEquivKaehlerHom; rfl

section TrivialExtension

variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Canonical equivalence between splittings of the trivial square-zero extension
`TauCeti.SquareZeroExtension.squareZero R A M` and `A`-linear maps `Ω[A⁄R] →ₗ[A] M`. -/
noncomputable def trivialSplittingEquivKaehlerHom :
    (TauCeti.SquareZeroExtension.squareZero R A M).Splitting ≃ (Ω[A⁄R] →ₗ[A] M) :=
  splittingEquivKaehlerHom (TauCeti.SquareZeroExtension.squareZeroSplitting R A M)

/-- Evaluation of `trivialSplittingEquivKaehlerHom s` on `KaehlerDifferential.D R A a`. -/
@[simp]
theorem trivialSplittingEquivKaehlerHom_apply_D
    (s : (TauCeti.SquareZeroExtension.squareZero R A M).Splitting) (a : A) :
    trivialSplittingEquivKaehlerHom s (KaehlerDifferential.D R A a) = (s.toAlgHom a).snd := by
  have h := ι_splittingKaehlerDiff_D s (TauCeti.SquareZeroExtension.squareZeroSplitting R A M) a
  rw [TauCeti.SquareZeroExtension.squareZeroSplitting_toAlgHom] at h
  rw [trivialSplittingEquivKaehlerHom, splittingEquivKaehlerHom_apply]
  exact (congrArg TrivSqZeroExt.snd h).trans (sub_zero _)

/-- First coordinate of `(trivialSplittingEquivKaehlerHom.symm φ).toAlgHom a`. -/
@[simp]
theorem trivialSplittingEquivKaehlerHom_symm_apply_fst (φ : Ω[A⁄R] →ₗ[A] M) (a : A) :
    ((trivialSplittingEquivKaehlerHom.symm φ).toAlgHom a).fst = a := by
  rw [trivialSplittingEquivKaehlerHom, splittingEquivKaehlerHom_symm_apply,
    splittingAddKaehler_toAlgHom_apply, TauCeti.SquareZeroExtension.squareZeroSplitting_toAlgHom,
    TauCeti.SquareZeroExtension.squareZero_ι]
  change (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (φ (KaehlerDifferential.D R A a))).fst = a
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

/-- Second coordinate of `(trivialSplittingEquivKaehlerHom.symm φ).toAlgHom a`. -/
@[simp]
theorem trivialSplittingEquivKaehlerHom_symm_apply_snd (φ : Ω[A⁄R] →ₗ[A] M) (a : A) :
    ((trivialSplittingEquivKaehlerHom.symm φ).toAlgHom a).snd =
      φ (KaehlerDifferential.D R A a) := by
  rw [trivialSplittingEquivKaehlerHom, splittingEquivKaehlerHom_symm_apply,
    splittingAddKaehler_toAlgHom_apply, TauCeti.SquareZeroExtension.squareZeroSplitting_toAlgHom,
    TauCeti.SquareZeroExtension.squareZero_ι]
  change (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (φ (KaehlerDifferential.D R A a))).snd =
    φ (KaehlerDifferential.D R A a)
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

end TrivialExtension

end BasepointEquivs

section Torsor

/-- Explicit `AddTorsor` structure on `E.Splitting` over `Ω[A⁄R] →ₗ[A] M` whenever `E.Splitting`
is nonempty. Registered as an explicit `def` rather than a global instance. -/
@[instance_reducible]
noncomputable def splittingKaehlerAddTorsor
    (E : TauCeti.SquareZeroExtension.{w} R A M) [Nonempty E.Splitting] :
    AddTorsor (Ω[A⁄R] →ₗ[A] M) E.Splitting where
  vadd := splittingAddKaehler; zero_vadd := splittingAddKaehler_zero
  add_vadd := splittingAddKaehler_add; vsub := splittingKaehlerDiff
  nonempty := inferInstance; vsub_vadd' := splittingAddKaehler_splittingKaehlerDiff
  vadd_vsub' := splittingKaehlerDiff_splittingAddKaehler

/-- `E.Splitting` satisfies the affine torsor laws over `Ω[A⁄R] →ₗ[A] M` (identity action of `0`,
additive action law, and unique difference homomorphism between any two splittings). -/
theorem splittingTorsor_over_kaehlerHom (E : TauCeti.SquareZeroExtension.{w} R A M) :
    (∀ s : E.Splitting, splittingAddKaehler (0 : Ω[A⁄R] →ₗ[A] M) s = s) ∧
    (∀ (φ₁ φ₂ : Ω[A⁄R] →ₗ[A] M) (s : E.Splitting),
      splittingAddKaehler (φ₁ + φ₂) s = splittingAddKaehler φ₁ (splittingAddKaehler φ₂ s)) ∧
    (∀ s₁ s₂ : E.Splitting, ∃! φ : Ω[A⁄R] →ₗ[A] M, splittingAddKaehler φ s₂ = s₁) :=
  ⟨splittingAddKaehler_zero, splittingAddKaehler_add, fun s₁ s₂ ↦
    ⟨splittingKaehlerDiff s₁ s₂, splittingAddKaehler_splittingKaehlerDiff s₁ s₂,
      fun φ hφ ↦ (splittingAddKaehler_eq_iff φ s₁ s₂).1 hφ⟩⟩

end Torsor

end SplittingsAndTorsor

section SecondaryKaehlerUniversal

universe w

variable {R : Type*} {A : Type*} {B : Type*} {M : Type*}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [AddCommGroup M] [Module A M]

/-- Algebra lift `(B ⊗[R] A) →ₐ[R] E.Ring` of `RingTheory.tripleMulHom R A B ε` associated
to a split square-zero extension `(E, s)` and an `A`-linear map
`f : SecondaryKaehlerDifferential R A B ε →ₗ[A] M`. -/
noncomputable def secondaryKaehlerToSplitExtensionMap
    (E : TauCeti.SquareZeroExtension.{w} R A M) (s : E.Splitting)
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) :
    (B ⊗[R] A) →ₐ[R] E.Ring where
  toFun x :=
    s.toAlgHom (RingTheory.tripleMulHom R A B ε x) +
      E.ι (f (RingTheory.SecondaryKaehlerDifferential.d ε x))
  map_one' := by
    have h1 : (1 : B ⊗[R] A) = (1 : B) ⊗ₜ[R] (1 : A) := rfl
    rw [h1, RingTheory.SecondaryKaehlerDifferential.d_one_tmul_one, ← h1, map_one, map_one,
      map_zero, map_zero, add_zero]
  map_mul' x y := by
    let μ := RingTheory.tripleMulHom R A B ε
    let d := RingTheory.SecondaryKaehlerDifferential.d ε
    have hmul : d (x * y) = μ x • d y + μ y • d x :=
      RingTheory.SecondaryKaehlerDifferential.d_mul ε x y
    change s.toAlgHom (μ (x * y)) + E.ι (f (d (x * y))) =
      (s.toAlgHom (μ x) + E.ι (f (d x))) * (s.toAlgHom (μ y) + E.ι (f (d y)))
    rw [map_mul, map_mul, hmul, map_add, map_smul, map_smul, map_add]
    have h1 : s.toAlgHom (μ x) * E.ι (f (d y)) = E.ι (μ x • f (d y)) := by
      rw [E.mul_ι, s.π_toAlgHom]
    have h2 : E.ι (f (d x)) * s.toAlgHom (μ y) = E.ι (μ y • f (d x)) := by
      rw [E.ι_mul, s.π_toAlgHom]
    have h3 : E.ι (f (d x)) * E.ι (f (d y)) = 0 := E.ι_mul_ι _ _
    rw [← h1, ← h2]
    calc
      s.toAlgHom (μ x) * s.toAlgHom (μ y) +
          (s.toAlgHom (μ x) * E.ι (f (d y)) + E.ι (f (d x)) * s.toAlgHom (μ y))
        = s.toAlgHom (μ x) * s.toAlgHom (μ y) + s.toAlgHom (μ x) * E.ι (f (d y)) +
            E.ι (f (d x)) * s.toAlgHom (μ y) + E.ι (f (d x)) * E.ι (f (d y)) := by
              rw [h3, add_zero, add_assoc]
      _ = (s.toAlgHom (μ x) + E.ι (f (d x))) * (s.toAlgHom (μ y) + E.ι (f (d y))) := by ring
  map_zero' := by simp only [map_zero, add_zero]
  map_add' x y := by simp only [map_add]; abel
  commutes' r := by
    have hr : algebraMap R (B ⊗[R] A) r = algebraMap R B r ⊗ₜ[R] (1 : A) := rfl
    rw [hr, RingTheory.tripleMulHom_tmul, AlgHom.commutes, mul_one, AlgHom.commutes,
      RingTheory.SecondaryKaehlerDifferential.d_algebraMap_tmul_one, map_zero, map_zero,
      add_zero]

/-- Pointwise formula for `secondaryKaehlerToSplitExtensionMap`. -/
@[simp]
theorem secondaryKaehlerToSplitExtensionMap_apply
    (E : TauCeti.SquareZeroExtension.{w} R A M) (s : E.Splitting)
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M)
    (x : B ⊗[R] A) :
    secondaryKaehlerToSplitExtensionMap E s ε f x =
      s.toAlgHom (RingTheory.tripleMulHom R A B ε x) +
        E.ι (f (RingTheory.SecondaryKaehlerDifferential.d ε x)) := by
  unfold secondaryKaehlerToSplitExtensionMap; rfl

/-- `secondaryKaehlerToSplitExtensionMap` lifts `RingTheory.tripleMulHom R A B ε`. -/
@[simp]
theorem π_comp_secondaryKaehlerToSplitExtensionMap
    (E : TauCeti.SquareZeroExtension.{w} R A M) (s : E.Splitting)
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) :
    E.π.comp (secondaryKaehlerToSplitExtensionMap E s ε f) =
      RingTheory.tripleMulHom R A B ε := by apply AlgHom.ext; intro x; simp

/-- Secondary factor-2 relation for `secondaryKaehlerToSplitExtensionMap`. -/
theorem secondaryKaehlerToSplitExtensionMap_two_tmul_one
    (E : TauCeti.SquareZeroExtension.{w} R A M) (s : E.Splitting)
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) (α : B) :
    (secondaryKaehlerToSplitExtensionMap E s ε f (α ⊗ₜ[R] (1 : A)) - s.toAlgHom (ε α)) +
      (secondaryKaehlerToSplitExtensionMap E s ε f (α ⊗ₜ[R] (1 : A)) - s.toAlgHom (ε α)) =
      secondaryKaehlerToSplitExtensionMap E s ε f ((1 : B) ⊗ₜ[R] ε α) -
        s.toAlgHom (ε α) := by
  simp only [secondaryKaehlerToSplitExtensionMap_apply, RingTheory.tripleMulHom_tmul,
    mul_one, map_one, one_mul, add_sub_cancel_left, ← map_add E.ι]
  rw [← map_add f, RingTheory.SecondaryKaehlerDifferential.d_two_tmul_one]

/-- Every `A`-linear map `f : SecondaryKaehlerDifferential R A B ε →ₗ[A] M` factors through
the quotient by `RingTheory.secondaryRelSpan R A B ε`. -/
theorem secondaryRelSpan_le_ker_comp_mkQ
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) :
    RingTheory.secondaryRelSpan R A B ε ≤
      LinearMap.ker (f.comp (RingTheory.secondaryRelSpan R A B ε).mkQ) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  change f (Submodule.Quotient.mk x) = 0
  rw [(Submodule.Quotient.mk_eq_zero (RingTheory.secondaryRelSpan R A B ε)).2 hx, map_zero]

/-- The kernel of the canonical quotient map `(RingTheory.secondaryRelSpan R A B ε).mkQ` is
`RingTheory.secondaryRelSpan R A B ε`. -/
theorem ker_mkQ_eq_secondaryRelSpan (ε : B →ₐ[R] A) :
    LinearMap.ker (RingTheory.secondaryRelSpan R A B ε).mkQ =
      RingTheory.secondaryRelSpan R A B ε :=
  Submodule.ker_mkQ (RingTheory.secondaryRelSpan R A B ε)

section TrivialTarget

variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Algebra lift `(B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring`
of `RingTheory.tripleMulHom R A B ε` associated to
`f : SecondaryKaehlerDifferential R A B ε →ₗ[A] M`. -/
noncomputable def secondaryKaehlerToTrivSqZeroMap
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) :
    (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring :=
  secondaryKaehlerToSplitExtensionMap
    (TauCeti.SquareZeroExtension.squareZero R A M)
    (TauCeti.SquareZeroExtension.squareZeroSplitting R A M) ε f

/-- First coordinate of `secondaryKaehlerToTrivSqZeroMap ε f x`. -/
@[simp]
theorem secondaryKaehlerToTrivSqZeroMap_fst
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M)
    (x : B ⊗[R] A) :
    (secondaryKaehlerToTrivSqZeroMap ε f x).fst = RingTheory.tripleMulHom R A B ε x := by
  unfold secondaryKaehlerToTrivSqZeroMap
  rw [secondaryKaehlerToSplitExtensionMap_apply,
    TauCeti.SquareZeroExtension.squareZeroSplitting_toAlgHom,
    TauCeti.SquareZeroExtension.squareZero_ι]
  change (TrivSqZeroExt.inl (RingTheory.tripleMulHom R A B ε x) +
    TrivSqZeroExt.inr (f (RingTheory.SecondaryKaehlerDifferential.d ε x))).fst =
    RingTheory.tripleMulHom R A B ε x
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

/-- Second coordinate of `secondaryKaehlerToTrivSqZeroMap ε f x`. -/
@[simp]
theorem secondaryKaehlerToTrivSqZeroMap_snd
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M)
    (x : B ⊗[R] A) :
    (secondaryKaehlerToTrivSqZeroMap ε f x).snd =
      f (RingTheory.SecondaryKaehlerDifferential.d ε x) := by
  unfold secondaryKaehlerToTrivSqZeroMap
  rw [secondaryKaehlerToSplitExtensionMap_apply,
    TauCeti.SquareZeroExtension.squareZeroSplitting_toAlgHom,
    TauCeti.SquareZeroExtension.squareZero_ι]
  change (TrivSqZeroExt.inl (RingTheory.tripleMulHom R A B ε x) +
    TrivSqZeroExt.inr (f (RingTheory.SecondaryKaehlerDifferential.d ε x))).snd =
    f (RingTheory.SecondaryKaehlerDifferential.d ε x)
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- `secondaryKaehlerToTrivSqZeroMap ε f` lifts `RingTheory.tripleMulHom R A B ε`. -/
@[simp]
theorem π_comp_secondaryKaehlerToTrivSqZeroMap
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) :
    (TauCeti.SquareZeroExtension.squareZero R A M).π.comp
        (secondaryKaehlerToTrivSqZeroMap ε f) =
      RingTheory.tripleMulHom R A B ε :=
  π_comp_secondaryKaehlerToSplitExtensionMap _ _ ε f

/-- Secondary factor-2 relation satisfied by `secondaryKaehlerToTrivSqZeroMap ε f`. -/
theorem secondaryKaehlerToTrivSqZeroMap_two_tmul_one
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) (α : B) :
    (secondaryKaehlerToTrivSqZeroMap ε f (α ⊗ₜ[R] (1 : A))).snd +
      (secondaryKaehlerToTrivSqZeroMap ε f (α ⊗ₜ[R] (1 : A))).snd =
      (secondaryKaehlerToTrivSqZeroMap ε f ((1 : B) ⊗ₜ[R] ε α)).snd := by
  simp only [secondaryKaehlerToTrivSqZeroMap_snd]
  rw [← map_add f, RingTheory.SecondaryKaehlerDifferential.d_two_tmul_one]

private def liftSndLinearMap
    (Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring) :
    (B ⊗[R] A) →ₗ[R] M where
  toFun x := (Φ x).snd
  map_add' x y := by change (Φ (x + y)).snd = (Φ x).snd + (Φ y).snd; rw [map_add]; rfl
  map_smul' r x := by change (Φ (r • x)).snd = r • (Φ x).snd; rw [map_smul]; rfl

private theorem liftSndLinearMap_mul (ε : B →ₐ[R] A)
    (Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring)
    (hπ : (TauCeti.SquareZeroExtension.squareZero R A M).π.comp Φ =
      RingTheory.tripleMulHom R A B ε)
    (x y : B ⊗[R] A) :
    liftSndLinearMap Φ (x * y) =
      RingTheory.tripleMulHom R A B ε x • liftSndLinearMap Φ y +
        RingTheory.tripleMulHom R A B ε y • liftSndLinearMap Φ x := by
  change (Φ (x * y)).snd =
    RingTheory.tripleMulHom R A B ε x • (Φ y).snd +
      RingTheory.tripleMulHom R A B ε y • (Φ x).snd
  have hx : (Φ x).fst = RingTheory.tripleMulHom R A B ε x := AlgHom.congr_fun hπ x
  have hy : (Φ y).fst = RingTheory.tripleMulHom R A B ε y := AlgHom.congr_fun hπ y
  rw [map_mul]
  change (Φ x).fst • (Φ y).snd + MulOpposite.op (Φ y).fst • (Φ x).snd = _
  rw [op_smul_eq_smul, hx, hy]

/-- Characterization of when `secondaryKaehlerToTrivSqZeroMap ε f = Φ`. -/
theorem secondaryKaehlerToTrivSqZeroMap_eq_iff
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M)
    (Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring) :
    secondaryKaehlerToTrivSqZeroMap ε f = Φ ↔
      (TauCeti.SquareZeroExtension.squareZero R A M).π.comp Φ =
        RingTheory.tripleMulHom R A B ε ∧
      ∀ x : B ⊗[R] A,
        f (RingTheory.SecondaryKaehlerDifferential.d ε x) = (Φ x).snd := by
  constructor
  · rintro rfl
    exact ⟨π_comp_secondaryKaehlerToTrivSqZeroMap ε f,
      fun x ↦ (secondaryKaehlerToTrivSqZeroMap_snd ε f x).symm⟩
  · rintro ⟨hπ, hsnd⟩
    apply AlgHom.ext; intro x; apply TrivSqZeroExt.ext
    · exact (secondaryKaehlerToTrivSqZeroMap_fst ε f x).trans (AlgHom.congr_fun hπ x).symm
    · exact (secondaryKaehlerToTrivSqZeroMap_snd ε f x).trans (hsnd x)

/-- Universal corepresentability: every `R`-algebra lift
`Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring` of
`RingTheory.tripleMulHom R A B ε` satisfying the secondary factor-2 relation
`(Φ (α ⊗ₜ[R] 1)).snd + (Φ (α ⊗ₜ[R] 1)).snd = (Φ (1 ⊗ₜ[R] ε α)).snd`
factors uniquely through `RingTheory.SecondaryKaehlerDifferential.d ε` via a unique
`A`-linear map `f : SecondaryKaehlerDifferential R A B ε →ₗ[A] M`. -/
theorem secondaryKaehler_to_trivialSquareZero
    (ε : B →ₐ[R] A)
    (Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring)
    (hπ : (TauCeti.SquareZeroExtension.squareZero R A M).π.comp Φ =
      RingTheory.tripleMulHom R A B ε)
    (htwo : ∀ α : B,
      (Φ (α ⊗ₜ[R] (1 : A))).snd + (Φ (α ⊗ₜ[R] (1 : A))).snd =
        (Φ ((1 : B) ⊗ₜ[R] ε α)).snd) :
    ∃! f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M,
      secondaryKaehlerToTrivSqZeroMap ε f = Φ := by
  let f := RingTheory.SecondaryKaehlerDifferential.lift (liftSndLinearMap Φ)
    (liftSndLinearMap_mul ε Φ hπ) htwo
  refine ⟨f, (secondaryKaehlerToTrivSqZeroMap_eq_iff ε f Φ).2 ⟨hπ, fun x ↦ ?_⟩,
    fun g hg ↦ ?_⟩
  · exact RingTheory.SecondaryKaehlerDifferential.lift_d (liftSndLinearMap Φ)
      (liftSndLinearMap_mul ε Φ hπ) htwo x
  · apply RingTheory.SecondaryKaehlerDifferential.hom_ext
    apply LinearMap.ext; intro x
    have hg' := ((secondaryKaehlerToTrivSqZeroMap_eq_iff ε g Φ).1 hg).2 x
    have hf' := RingTheory.SecondaryKaehlerDifferential.lift_d (liftSndLinearMap Φ)
      (liftSndLinearMap_mul ε Φ hπ) htwo x
    exact hg'.trans hf'.symm

/-- Explicit equivalence between `SecondaryKaehlerDifferential R A B ε →ₗ[A] M` and
`R`-algebra lifts `(B ⊗[R] A) →ₐ[R] (squareZero R A M).Ring` of `tripleMulHom R A B ε`
satisfying the secondary factor-2 relation. -/
noncomputable def secondaryKaehlerEquivTrivSqZeroLift (ε : B →ₐ[R] A) :
    (RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) ≃
      { Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring //
        (TauCeti.SquareZeroExtension.squareZero R A M).π.comp Φ =
          RingTheory.tripleMulHom R A B ε ∧
        ∀ α : B,
          (Φ (α ⊗ₜ[R] (1 : A))).snd + (Φ (α ⊗ₜ[R] (1 : A))).snd =
            (Φ ((1 : B) ⊗ₜ[R] ε α)).snd } where
  toFun f :=
    ⟨secondaryKaehlerToTrivSqZeroMap ε f,
      π_comp_secondaryKaehlerToTrivSqZeroMap ε f,
      secondaryKaehlerToTrivSqZeroMap_two_tmul_one ε f⟩
  invFun Φ :=
    RingTheory.SecondaryKaehlerDifferential.lift (liftSndLinearMap Φ.1)
      (liftSndLinearMap_mul ε Φ.1 Φ.2.1) Φ.2.2
  left_inv f := by
    apply RingTheory.SecondaryKaehlerDifferential.hom_ext
    apply LinearMap.ext; intro x; simp [liftSndLinearMap]
  right_inv Φ := by
    apply Subtype.ext; apply AlgHom.ext; intro x; apply TrivSqZeroExt.ext
    · exact (secondaryKaehlerToTrivSqZeroMap_fst ε _ x).trans
        (AlgHom.congr_fun Φ.2.1 x).symm
    · simp [liftSndLinearMap]

/-- Forward evaluation of `secondaryKaehlerEquivTrivSqZeroLift`. -/
@[simp]
theorem secondaryKaehlerEquivTrivSqZeroLift_apply
    (ε : B →ₐ[R] A) (f : RingTheory.SecondaryKaehlerDifferential R A B ε →ₗ[A] M) :
    (secondaryKaehlerEquivTrivSqZeroLift ε f).1 = secondaryKaehlerToTrivSqZeroMap ε f := by
  unfold secondaryKaehlerEquivTrivSqZeroLift; rfl

/-- Inverse evaluation of `secondaryKaehlerEquivTrivSqZeroLift` on
`RingTheory.SecondaryKaehlerDifferential.d ε x`. -/
@[simp]
theorem secondaryKaehlerEquivTrivSqZeroLift_symm_apply_d
    (ε : B →ₐ[R] A)
    (Φ : { Φ : (B ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring //
      (TauCeti.SquareZeroExtension.squareZero R A M).π.comp Φ =
        RingTheory.tripleMulHom R A B ε ∧
      ∀ α : B,
        (Φ (α ⊗ₜ[R] (1 : A))).snd + (Φ (α ⊗ₜ[R] (1 : A))).snd =
          (Φ ((1 : B) ⊗ₜ[R] ε α)).snd })
    (x : B ⊗[R] A) :
    (secondaryKaehlerEquivTrivSqZeroLift ε).symm Φ
      (RingTheory.SecondaryKaehlerDifferential.d ε x) = (Φ.1 x).snd :=
  RingTheory.SecondaryKaehlerDifferential.lift_d (liftSndLinearMap Φ.1)
    (liftSndLinearMap_mul ε Φ.1 Φ.2.1) Φ.2.2 x

/-- Compatibility with `baseEquivKaehler`: when `B = R` and `ε = Algebra.ofId R A`,
precomposing `φ : Ω[A⁄R] →ₗ[A] M` with `baseEquivKaehler` yields the trivial square-zero
splitting associated to `φ` composed with `Algebra.TensorProduct.lid R A`. -/
theorem secondaryKaehlerToTrivSqZeroMap_comp_baseEquivKaehler (φ : Ω[A⁄R] →ₗ[A] M) :
    secondaryKaehlerToTrivSqZeroMap (Algebra.ofId R A)
        (φ.comp
          (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
            (R := R) (A := A)).toLinearMap) =
      (trivialSplittingEquivKaehlerHom.symm φ).toAlgHom.comp
        (Algebra.TensorProduct.lid R A).toAlgHom := by
  apply AlgHom.ext; intro x
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    have hr : (r : R) ⊗ₜ[R] a = r • ((1 : R) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul]; congr 1; apply TrivSqZeroExt.ext <;> simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Compatibility of `trivialSplittingEquivKaehlerHom` with
`secondaryKaehlerEquivTrivSqZeroLift` and `baseEquivKaehler`. -/
theorem trivialSplittingEquivKaehlerHom_comp_secondaryKaehlerLift
    (Φ : { Φ : (R ⊗[R] A) →ₐ[R] (TauCeti.SquareZeroExtension.squareZero R A M).Ring //
      (TauCeti.SquareZeroExtension.squareZero R A M).π.comp Φ =
        RingTheory.tripleMulHom R A R (Algebra.ofId R A) ∧
      ∀ α : R,
        (Φ (α ⊗ₜ[R] (1 : A))).snd + (Φ (α ⊗ₜ[R] (1 : A))).snd =
          (Φ ((1 : R) ⊗ₜ[R] Algebra.ofId R A α)).snd }) :
    let s : (TauCeti.SquareZeroExtension.squareZero R A M).Splitting :=
      { toAlgHom := Φ.1.comp (Algebra.TensorProduct.lid R A).symm.toAlgHom
        π_toAlgHom := fun a ↦ by
          have ha := AlgHom.congr_fun Φ.2.1 ((1 : R) ⊗ₜ[R] a)
          simpa using ha }
    trivialSplittingEquivKaehlerHom s =
      ((secondaryKaehlerEquivTrivSqZeroLift (Algebra.ofId R A)).symm Φ).comp
        (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
          (R := R) (A := A)).symm.toLinearMap := by
  intro s
  apply kaehlerHom_ext; intro a
  rw [trivialSplittingEquivKaehlerHom_apply_D, LinearMap.comp_apply,
    LinearEquiv.coe_coe, RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler_symm_D,
    secondaryKaehlerEquivTrivSqZeroLift_symm_apply_d]
  rfl

end TrivialTarget

end SecondaryKaehlerUniversal

section FormalSmoothnessAndPolynomials

section FormalSmoothness

universe u v w t

/-- Forward direction of Grothendieck's criterion in arbitrary universes: if `A` is formally
smooth over `R`, then every square-zero extension of `A` by any `A`-module `M` splits. -/
theorem nonempty_splitting_of_formallySmooth
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallySmooth R A] {M : Type t} [AddCommGroup M] [Module A M]
    (E : TauCeti.SquareZeroExtension.{w} R A M) : Nonempty E.Splitting :=
  TauCeti.SquareZeroExtension.nonempty_splitting_of_formallySmooth E

/-- If `A` is formally smooth over `R`, then `TauCeti.Exal R A M` is a subsingleton for every
`A`-module `M`. -/
theorem subsingleton_exal_of_formallySmooth
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallySmooth R A] (M : Type t) [AddCommGroup M] [Module A M] :
    Subsingleton (TauCeti.Exal R A M) :=
  inferInstance

/-- Grothendieck's infinitesimal lifting characterization: an `R`-algebra `A` is formally smooth
if and only if every square-zero extension of `A` by an `A`-module `M` splits. -/
theorem formalSmooth_iff_squareZeroSplitting
    (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.FormallySmooth R A ↔
      ∀ (M : Type max u v) [AddCommGroup M] [Module A M]
        (E : TauCeti.SquareZeroExtension.{max u v} R A M), Nonempty E.Splitting :=
  Algebra.FormallySmooth.iff_forall_nonempty_splitting

/-- Characterization of formal smoothness via triviality of `TauCeti.Exal R A M`. -/
theorem formalSmooth_iff_subsingleton_exal
    (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.FormallySmooth R A ↔
      ∀ (M : Type max u v) [AddCommGroup M] [Module A M],
        Subsingleton (TauCeti.Exal R A M) :=
  Algebra.FormallySmooth.iff_forall_subsingleton_exal

end FormalSmoothness

section PolynomialAlgebras

universe w

section Multivariate

variable {R : Type*} {σ : Type*} {M : Type*}
  [CommRing R] [AddCommGroup M] [Module (MvPolynomial σ R) M]

/-- Explicit constructive splitting of a square-zero extension `E` of `MvPolynomial σ R`
determined by preimages `x₀ : σ → E.Ring` of the coordinate variables `MvPolynomial.X i`. -/
def mvPolynomialSplittingOfPreimage
    (E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M)
    (x₀ : σ → E.Ring) (hx₀ : ∀ i : σ, E.π (x₀ i) = MvPolynomial.X i) : E.Splitting where
  toAlgHom := MvPolynomial.aeval x₀
  π_toAlgHom p := by
    have hcomp : E.π.comp (MvPolynomial.aeval x₀) = AlgHom.id R (MvPolynomial σ R) := by
      apply MvPolynomial.algHom_ext; intro i; simp [hx₀ i]
    exact AlgHom.congr_fun hcomp p

/-- Evaluation of `mvPolynomialSplittingOfPreimage` on `MvPolynomial.X i`. -/
@[simp]
theorem mvPolynomialSplittingOfPreimage_toAlgHom_X
    (E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M)
    (x₀ : σ → E.Ring) (hx₀ : ∀ i : σ, E.π (x₀ i) = MvPolynomial.X i) (i : σ) :
    (mvPolynomialSplittingOfPreimage E x₀ hx₀).toAlgHom (MvPolynomial.X i) = x₀ i := by
  unfold mvPolynomialSplittingOfPreimage; exact MvPolynomial.aeval_X x₀ i

/-- Splitting of `E` obtained by choosing preimages of `MvPolynomial.X i`. -/
noncomputable def mvPolynomialSplitting
    (E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M) : E.Splitting :=
  mvPolynomialSplittingOfPreimage E
    (fun i ↦ (E.π_surjective (MvPolynomial.X i)).choose)
    (fun i ↦ (E.π_surjective (MvPolynomial.X i)).choose_spec)

variable (R σ M) in
/-- Canonical equivalence `(Ω[MvPolynomial σ R⁄R] →ₗ[MvPolynomial σ R] M) ≃ (σ → M)` induced
by the coordinate differential basis `KaehlerDifferential.mvPolynomialBasis R σ`. -/
noncomputable def kaehlerHomEquivFun :
    (Ω[MvPolynomial σ R⁄R] →ₗ[MvPolynomial σ R] M) ≃ (σ → M) where
  toFun φ i := φ (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i))
  invFun v := (KaehlerDifferential.mvPolynomialBasis R σ).constr (MvPolynomial σ R) v
  left_inv φ := by
    apply (KaehlerDifferential.mvPolynomialBasis R σ).ext; intro i
    have h := (KaehlerDifferential.mvPolynomialBasis R σ).constr_basis (MvPolynomial σ R)
      (fun j ↦ φ (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j))) i
    simpa [KaehlerDifferential.mvPolynomialBasis_apply] using h
  right_inv v := by
    ext i
    change ((KaehlerDifferential.mvPolynomialBasis R σ).constr (MvPolynomial σ R) v)
      (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) = v i
    rw [← KaehlerDifferential.mvPolynomialBasis_apply]
    exact (KaehlerDifferential.mvPolynomialBasis R σ).constr_basis (MvPolynomial σ R) v i

/-- Forward evaluation of `kaehlerHomEquivFun`. -/
@[simp]
theorem kaehlerHomEquivFun_apply
    (φ : Ω[MvPolynomial σ R⁄R] →ₗ[MvPolynomial σ R] M) (i : σ) :
    kaehlerHomEquivFun R σ M φ i =
      φ (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) := by
  unfold kaehlerHomEquivFun; rfl

/-- Inverse evaluation of `kaehlerHomEquivFun` on `KaehlerDifferential.D R _ (MvPolynomial.X i)`.
-/
@[simp]
theorem kaehlerHomEquivFun_symm_apply_D_X (v : σ → M) (i : σ) :
    (kaehlerHomEquivFun R σ M).symm v
      (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) = v i :=
  congrFun ((kaehlerHomEquivFun R σ M).right_inv v) i

/-- Universal bijection `E.Splitting ≃ (σ → M)` relative to a basepoint splitting
`s₀ : E.Splitting`, factoring through `splittingEquivKaehlerHom s₀` and
`kaehlerHomEquivFun R σ M`. -/
noncomputable def mvPolynomialSplittingEquivFunOfBase
    {E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M}
    (s₀ : E.Splitting) : E.Splitting ≃ (σ → M) :=
  (splittingEquivKaehlerHom s₀).trans (kaehlerHomEquivFun R σ M)

/-- Factorization of `mvPolynomialSplittingEquivFunOfBase` through Kähler homomorphisms. -/
theorem mvPolynomialSplittingEquivFunOfBase_eq_comp
    {E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M} (s₀ s : E.Splitting) :
    mvPolynomialSplittingEquivFunOfBase s₀ s =
      kaehlerHomEquivFun R σ M (splittingKaehlerDiff s s₀) := by
  unfold mvPolynomialSplittingEquivFunOfBase; rfl

/-- The inverse of `mvPolynomialSplittingEquivFunOfBase s₀` equals the constructive
preimage splitting `mvPolynomialSplittingOfPreimage`. -/
theorem mvPolynomialSplittingEquivFunOfBase_symm_eq_ofPreimage
    {E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M}
    (s₀ : E.Splitting) (v : σ → M) :
    (mvPolynomialSplittingEquivFunOfBase s₀).symm v =
      mvPolynomialSplittingOfPreimage E
        (fun i ↦ s₀.toAlgHom (MvPolynomial.X i) + E.ι (v i))
        (fun i ↦ by simp) := by
  ext i; simp [mvPolynomialSplittingEquivFunOfBase]

/-- Universal bijection `E.Splitting ≃ (σ → M)` for any square-zero extension `E` of
`MvPolynomial σ R` by `M`. -/
noncomputable def mvPolynomialSplittingEquivFun
    (E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M) : E.Splitting ≃ (σ → M) :=
  mvPolynomialSplittingEquivFunOfBase (mvPolynomialSplitting E)

/-- Factorization of `mvPolynomialSplittingEquivFun` through Kähler homomorphisms. -/
theorem mvPolynomialSplittingEquivFun_eq_comp
    (E : TauCeti.SquareZeroExtension.{w} R (MvPolynomial σ R) M) (s : E.Splitting) :
    mvPolynomialSplittingEquivFun E s =
      kaehlerHomEquivFun R σ M (splittingKaehlerDiff s (mvPolynomialSplitting E)) := by
  unfold mvPolynomialSplittingEquivFun; rfl

end Multivariate

section Univariate

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]

/-- Explicit constructive splitting of a square-zero extension `E` of `R[X]` determined by a
preimage `x₀ : E.Ring` of `Polynomial.X`. -/
noncomputable def polynomialSplittingOfPreimage
    (E : TauCeti.SquareZeroExtension.{w} R R[X] M)
    (x₀ : E.Ring) (hx₀ : E.π x₀ = Polynomial.X) : E.Splitting where
  toAlgHom := Polynomial.aeval x₀
  π_toAlgHom p := by
    have hcomp : E.π.comp (Polynomial.aeval x₀) = AlgHom.id R R[X] := by
      apply Polynomial.algHom_ext; simp [hx₀]
    exact AlgHom.congr_fun hcomp p

/-- Evaluation of `polynomialSplittingOfPreimage` on `Polynomial.X`. -/
@[simp]
theorem polynomialSplittingOfPreimage_toAlgHom_X
    (E : TauCeti.SquareZeroExtension.{w} R R[X] M)
    (x₀ : E.Ring) (hx₀ : E.π x₀ = Polynomial.X) :
    (polynomialSplittingOfPreimage E x₀ hx₀).toAlgHom Polynomial.X = x₀ := by
  unfold polynomialSplittingOfPreimage; exact Polynomial.aeval_X x₀

/-- Splitting of `E` obtained by choosing a preimage of `Polynomial.X`. -/
noncomputable def polynomialSplitting
    (E : TauCeti.SquareZeroExtension.{w} R R[X] M) : E.Splitting :=
  polynomialSplittingOfPreimage E
    (E.π_surjective Polynomial.X).choose (E.π_surjective Polynomial.X).choose_spec

variable (R M) in
/-- Canonical equivalence `(Ω[R[X]⁄R] →ₗ[R[X]] M) ≃ M` induced by
`KaehlerDifferential.polynomialEquiv R`. -/
noncomputable def kaehlerHomEquivSelf : (Ω[R[X]⁄R] →ₗ[R[X]] M) ≃ M where
  toFun φ := φ (KaehlerDifferential.D R R[X] Polynomial.X)
  invFun m :=
    (LinearMap.ringLmapEquivSelf R[X] ℕ M).symm m ∘ₗ
      (KaehlerDifferential.polynomialEquiv R).toLinearMap
  left_inv φ := by
    ext ω
    obtain ⟨p, rfl⟩ := (KaehlerDifferential.polynomialEquiv R).symm.surjective ω
    simp [map_smul]
  right_inv m := by simp

/-- Forward evaluation of `kaehlerHomEquivSelf`. -/
@[simp]
theorem kaehlerHomEquivSelf_apply (φ : Ω[R[X]⁄R] →ₗ[R[X]] M) :
    kaehlerHomEquivSelf R M φ = φ (KaehlerDifferential.D R R[X] Polynomial.X) := by
  unfold kaehlerHomEquivSelf; rfl

/-- Inverse evaluation of `kaehlerHomEquivSelf` on `KaehlerDifferential.D R R[X] p`. -/
@[simp]
theorem kaehlerHomEquivSelf_symm_apply_D (m : M) (p : R[X]) :
    (kaehlerHomEquivSelf R M).symm m (KaehlerDifferential.D R R[X] p) =
      Polynomial.derivative p • m := by
  unfold kaehlerHomEquivSelf; simp

/-- Universal bijection `E.Splitting ≃ M` relative to a basepoint splitting `s₀ : E.Splitting`,
factoring through `splittingEquivKaehlerHom s₀` and `kaehlerHomEquivSelf R M`. -/
noncomputable def polynomialSplittingEquivOfBase
    {E : TauCeti.SquareZeroExtension.{w} R R[X] M} (s₀ : E.Splitting) : E.Splitting ≃ M :=
  (splittingEquivKaehlerHom s₀).trans (kaehlerHomEquivSelf R M)

/-- Factorization of `polynomialSplittingEquivOfBase` through Kähler homomorphisms. -/
theorem polynomialSplittingEquivOfBase_eq_comp
    {E : TauCeti.SquareZeroExtension.{w} R R[X] M} (s₀ s : E.Splitting) :
    polynomialSplittingEquivOfBase s₀ s =
      kaehlerHomEquivSelf R M (splittingKaehlerDiff s s₀) := by
  unfold polynomialSplittingEquivOfBase; rfl

/-- The inverse of `polynomialSplittingEquivOfBase s₀` equals the constructive preimage
splitting `polynomialSplittingOfPreimage`. -/
theorem polynomialSplittingEquivOfBase_symm_eq_ofPreimage
    {E : TauCeti.SquareZeroExtension.{w} R R[X] M} (s₀ : E.Splitting) (m : M) :
    (polynomialSplittingEquivOfBase s₀).symm m =
      polynomialSplittingOfPreimage E (s₀.toAlgHom Polynomial.X + E.ι m) (by simp) := by
  ext; simp [polynomialSplittingEquivOfBase]

/-- Universal bijection `E.Splitting ≃ M` for any square-zero extension `E` of `R[X]` by `M`.
-/
noncomputable def polynomialSplittingEquiv
    (E : TauCeti.SquareZeroExtension.{w} R R[X] M) : E.Splitting ≃ M :=
  polynomialSplittingEquivOfBase (polynomialSplitting E)

/-- Factorization of `polynomialSplittingEquiv` through Kähler homomorphisms. -/
theorem polynomialSplittingEquiv_eq_comp
    (E : TauCeti.SquareZeroExtension.{w} R R[X] M) (s : E.Splitting) :
    polynomialSplittingEquiv E s =
      kaehlerHomEquivSelf R M (splittingKaehlerDiff s (polynomialSplitting E)) := by
  unfold polynomialSplittingEquiv; rfl

end Univariate

end PolynomialAlgebras

end FormalSmoothnessAndPolynomials

section Witnesses

private local instance instIntPolyTowerOpp : IsScalarTower ℤ (ℤ[X])ᵐᵒᵖ ℤ[X] :=
  ⟨fun r a b ↦ by
    change b * (r • MulOpposite.unop a) = r • (b * MulOpposite.unop a)
    rw [Algebra.smul_def, Algebra.smul_def]
    ring⟩

/-- Nontrivial splitting `P ↦ (P, ∂P)` of `squareZero ℤ ℤ[X] ℤ[X]`. -/
noncomputable def intPolynomialDerivativeSplitting :
    (TauCeti.SquareZeroExtension.squareZero ℤ ℤ[X] ℤ[X]).Splitting :=
  (polynomialSplittingEquivOfBase
    (TauCeti.SquareZeroExtension.squareZeroSplitting ℤ ℤ[X] ℤ[X])).symm (1 : ℤ[X])

/-- Positive witness: `intPolynomialDerivativeSplitting` differs from the trivial zero
splitting `squareZeroSplitting ℤ ℤ[X] ℤ[X]`. -/
theorem intPolynomialDerivativeSplitting_ne_squareZeroSplitting :
    intPolynomialDerivativeSplitting ≠
      TauCeti.SquareZeroExtension.squareZeroSplitting ℤ ℤ[X] ℤ[X] := by
  intro h
  let E := TauCeti.SquareZeroExtension.squareZero ℤ ℤ[X] ℤ[X]
  let s₀ := TauCeti.SquareZeroExtension.squareZeroSplitting ℤ ℤ[X] ℤ[X]
  have h1 : intPolynomialDerivativeSplitting.toAlgHom Polynomial.X =
      s₀.toAlgHom Polynomial.X + E.ι 1 := by
    rw [intPolynomialDerivativeSplitting, polynomialSplittingEquivOfBase_symm_eq_ofPreimage,
      polynomialSplittingOfPreimage_toAlgHom_X]
  have h2 : intPolynomialDerivativeSplitting.toAlgHom Polynomial.X = s₀.toAlgHom Polynomial.X :=
    congrArg (fun s ↦ s.toAlgHom Polynomial.X) h
  have hι : E.ι (1 : ℤ[X]) = 0 := by
    rw [← add_left_cancel_iff (a := s₀.toAlgHom Polynomial.X), add_zero, ← h1, h2]
  exact one_ne_zero (E.ι_injective (hι.trans (map_zero E.ι).symm))

/-- Positive witness: `splittingKaehlerDiff` between `intPolynomialDerivativeSplitting` and
`squareZeroSplitting ℤ ℤ[X] ℤ[X]` is nonzero. -/
theorem intPolynomial_splittingKaehlerDiff_ne_zero :
    splittingKaehlerDiff intPolynomialDerivativeSplitting
      (TauCeti.SquareZeroExtension.squareZeroSplitting ℤ ℤ[X] ℤ[X]) ≠ 0 := by
  intro h
  have hdiff : splittingKaehlerDiff intPolynomialDerivativeSplitting
      (TauCeti.SquareZeroExtension.squareZeroSplitting ℤ ℤ[X] ℤ[X]) =
      (kaehlerHomEquivSelf ℤ ℤ[X]).symm 1 := by
    rw [intPolynomialDerivativeSplitting, polynomialSplittingEquivOfBase,
      Equiv.symm_trans_apply, splittingEquivKaehlerHom_symm_apply,
      splittingKaehlerDiff_splittingAddKaehler]
  have hX := LinearMap.congr_fun (hdiff.symm.trans h)
    (KaehlerDifferential.D ℤ ℤ[X] Polynomial.X)
  simp at hX

/-- Nontrivial secondary Kähler algebra lift `(ℤ ⊗[ℤ] ℤ[X]) →ₐ[ℤ] TrivSqZeroExt ℤ[X] ℤ[X]`
on `Algebra.ofId ℤ ℤ[X]`. -/
noncomputable def intPolynomialSecondaryLift :
    (ℤ ⊗[ℤ] ℤ[X]) →ₐ[ℤ] (TauCeti.SquareZeroExtension.squareZero ℤ ℤ[X] ℤ[X]).Ring :=
  secondaryKaehlerToTrivSqZeroMap (Algebra.ofId ℤ ℤ[X])
    ((KaehlerDifferential.polynomialEquiv ℤ).toLinearMap.comp
      (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
        (R := ℤ) (A := ℤ[X])).toLinearMap)

/-- Positive witness: the secondary component of `intPolynomialSecondaryLift (1 ⊗ₜ[ℤ] X)`
equals `1`. -/
theorem intPolynomialSecondaryLift_snd_one_tmul_X :
    (intPolynomialSecondaryLift ((1 : ℤ) ⊗ₜ[ℤ] Polynomial.X)).snd = 1 := by
  unfold intPolynomialSecondaryLift
  rw [secondaryKaehlerToTrivSqZeroMap_snd, LinearMap.comp_apply]
  change (KaehlerDifferential.polynomialEquiv ℤ)
    (RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
      (RingTheory.SecondaryKaehlerDifferential.d (Algebra.ofId ℤ ℤ[X])
        ((1 : ℤ) ⊗ₜ[ℤ] Polynomial.X))) = 1
  have hd : RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler
      (RingTheory.SecondaryKaehlerDifferential.d (Algebra.ofId ℤ ℤ[X])
        ((1 : ℤ) ⊗ₜ[ℤ] Polynomial.X)) =
      KaehlerDifferential.D ℤ ℤ[X] Polynomial.X := by
    rw [RingTheory.SecondaryKaehlerDifferential.baseEquivKaehler_d]
    exact one_smul ℤ _
  rw [hd, KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]

/-- Positive witness: `intPolynomialSecondaryLift` is distinct from the zero secondary lift. -/
theorem intPolynomialSecondaryLift_ne_zero :
    intPolynomialSecondaryLift ≠
      secondaryKaehlerToTrivSqZeroMap (Algebra.ofId ℤ ℤ[X]) 0 := by
  intro h
  have hX := congrArg (fun Φ ↦ (Φ ((1 : ℤ) ⊗ₜ[ℤ] Polynomial.X)).snd) h
  rw [intPolynomialSecondaryLift_snd_one_tmul_X] at hX
  simp at hX

/-- Sharpness witness: the square-zero extension `ℤ/4 → ℤ/2` (`zmodFour`) has no splitting. -/
theorem zmodFour_isEmpty_splitting :
    IsEmpty TauCeti.SquareZeroExtension.zmodFour.Splitting :=
  TauCeti.SquareZeroExtension.isEmpty_splitting_zmodFour

/-- Negative sharpness witness: `ZMod 2` is not formally smooth over `ℤ`, witnessed by the
nonsplit square-zero extension `TauCeti.SquareZeroExtension.zmodFour`. -/
theorem not_formallySmooth_int_zmodTwo : ¬ Algebra.FormallySmooth ℤ (ZMod 2) := by
  intro hsmooth
  obtain ⟨s⟩ := nonempty_splitting_of_formallySmooth TauCeti.SquareZeroExtension.zmodFour
  exact zmodFour_isEmpty_splitting.false s

end Witnesses

end RingTheory.SquareZeroKaehlerInterop
