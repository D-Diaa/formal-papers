/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.RingTheory.Frobenius.Splitting
public import TauCeti.RingTheory.MvPolynomial.Cartier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Parity
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.Topology.Sheaves.Functors

/-!
# Frobenius Splitting, Cartier Trace Criterion, and Kempf Vanishing Descent

This module develops ring-theoretic and scheme-theoretic Frobenius splittings, compatibly split
ideals and minimal primes, the Cartier trace criterion on polynomial rings, Kempf cohomology
vanishing descent for finite locally free and invertible sheaves (including
`(F_X^e)^* L ≅ L^{\otimes p^e}`), and concrete Schubert-divisor and nontrivial scheme Frobenius
splitting witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `RepresentationTheory.SplitReductiveFrobSplit.FrobeniusSplitting`,
  `CompatiblySplitIdeal`, `IteratedFrobeniusSplitting`, `SchemeFrobeniusSplitting`, and
  `SchemeIteratedFrobeniusSplitting`: ring-theoretic and scheme-theoretic Frobenius splittings and
  their iterates.
* `RepresentationTheory.SplitReductiveFrobSplit.compatiblySplitIdeal_inter_sum_radical`:
  closure of compatibly split ideals under intersections, sums, radicals, compatible quotients,
  and passage to minimal primes (Brion–Kumar Proposition 1.2.1).
* `RepresentationTheory.SplitReductiveFrobSplit.mehtaRamanathan_canonicalPower_splitCriterion`:
  uniqueness of Cartier trace representation, degree-bounded Mehta–Ramanathan trace criterion,
  principal/factor divisor compatibility, and coordinate subspace compatibility.
* `RepresentationTheory.SplitReductiveFrobSplit.invertibleSheafFrobeniusPullbackIsoNpow`,
  `invertibleSheafIterateFrobeniusPullbackIsoNpow`, and
  `frobeniusSplit_ampleCohomology_kempfInject`: Frobenius pushforward cohomology isomorphism,
  `(F_X^e)^* L ≅ L^{\otimes p^e}`, projection-formula split injection of cohomology, Kempf–Kodaira
  vanishing descent, and graded-ring Frobenius splitting injection.
* `RepresentationTheory.SplitReductiveFrobSplit.sl3FlagSchubert_frobSplit_witness`:
  concrete non-degenerate Schubert-divisor Frobenius splitting witness on
  `MvPolynomial (Fin 3) (ZMod p)` for every prime `p`, together with `SchemeFrobeniusSplitting`
  witnesses on `Spec (ZMod p)` and the nontrivial scheme `Spec (ZMod p × ZMod p)`.
-/

public section

namespace RepresentationTheory.SplitReductiveFrobSplit

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u v

/-! ### 1. Ring-Theoretic and Scheme-Theoretic Frobenius Splittings -/

/-- Re-export of `TauCeti.FrobeniusSplitting` for commutative rings in characteristic `p`. -/
abbrev FrobeniusSplitting (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :=
  TauCeti.FrobeniusSplitting R p

/-- Compatibility of an ideal `I` with a Frobenius splitting `σ` (`σ(I) ⊆ I`). -/
abbrev CompatiblySplitIdeal {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (I : Ideal R) : Prop :=
  σ.IsCompatible I

/-- Unfolding of `CompatiblySplitIdeal` as elementwise invariance `∀ a ∈ I, σ a ∈ I`. -/
@[simp]
theorem compatiblySplitIdeal_iff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (I : Ideal R) :
    CompatiblySplitIdeal σ I ↔ ∀ a ∈ I, σ a ∈ I :=
  σ.isCompatible_iff I

/-- An additive retraction of the `e`-th iterated Frobenius `a ↦ a ^ (p ^ e)` satisfying
`σ(a ^ (p ^ e) * b) = a * σ(b)` and `σ(1) = 1`. -/
structure IteratedFrobeniusSplitting (R : Type*) [CommRing R] (p e : ℕ) where
  /-- The prime `p` vanishes in `R`. -/
  char_eq_zero : (p : R) = 0
  /-- The underlying additive endomorphism `R →+ R`. -/
  toAddMonoidHom : R →+ R
  /-- Semilinearity with respect to the `e`-th iterated Frobenius. -/
  map_pow_mul' (a b : R) : toAddMonoidHom (a ^ (p ^ e) * b) = a * toAddMonoidHom b
  /-- Normalization at `1`. -/
  map_one' : toAddMonoidHom 1 = 1

namespace IteratedFrobeniusSplitting

variable {R : Type*} [CommRing R] {p e : ℕ}

instance instFunLike : FunLike (IteratedFrobeniusSplitting R p e) R R where
  coe σ := σ.toAddMonoidHom
  coe_injective σ τ h := by
    cases σ
    cases τ
    congr
    exact DFunLike.coe_injective h

instance instAddMonoidHomClass : AddMonoidHomClass (IteratedFrobeniusSplitting R p e) R R where
  map_zero σ := σ.toAddMonoidHom.map_zero
  map_add σ := σ.toAddMonoidHom.map_add

instance instOneHomClass : OneHomClass (IteratedFrobeniusSplitting R p e) R R where
  map_one σ := σ.map_one'

@[simp]
theorem coe_toAddMonoidHom (σ : IteratedFrobeniusSplitting R p e) :
    ⇑σ.toAddMonoidHom = σ :=
  rfl

@[ext]
theorem ext {σ τ : IteratedFrobeniusSplitting R p e} (h : ∀ a, σ a = τ a) : σ = τ :=
  DFunLike.ext _ _ h

/-- Semilinearity of an iterated Frobenius splitting under `a ^ (p ^ e)`. -/
@[simp]
theorem map_pow_mul (σ : IteratedFrobeniusSplitting R p e) (a b : R) :
    σ (a ^ (p ^ e) * b) = a * σ b :=
  σ.map_pow_mul' a b

/-- An iterated Frobenius splitting retracts `a ↦ a ^ (p ^ e)`. -/
@[simp]
theorem apply_pow (σ : IteratedFrobeniusSplitting R p e) (a : R) :
    σ (a ^ (p ^ e)) = a := by
  have h := σ.map_pow_mul a 1
  simp only [mul_one, map_one] at h
  exact h

/-- Compatibility of an ideal `I` with an iterated Frobenius splitting. -/
def IsCompatible (σ : IteratedFrobeniusSplitting R p e) (I : Ideal R) : Prop :=
  ∀ a ∈ I, σ a ∈ I

/-- Elementwise characterization of compatibility for an iterated splitting. -/
@[simp]
theorem isCompatible_iff (σ : IteratedFrobeniusSplitting R p e) (I : Ideal R) :
    σ.IsCompatible I ↔ ∀ a ∈ I, σ a ∈ I :=
  Iff.rfl

end IteratedFrobeniusSplitting

private def iterateAddHom {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) : ℕ → (R →+ R)
  | 0 => AddMonoidHom.id R
  | e + 1 => σ.toAddMonoidHom.comp (iterateAddHom σ e)

private lemma iterateAddHom_eq_iterate {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (e : ℕ) (a : R) : iterateAddHom σ e a = (σ^[e]) a := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg σ ih |>.trans (Function.iterate_succ_apply' σ e a).symm

private lemma iterateAddHom_pow_mul {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (e : ℕ) (a b : R) :
    iterateAddHom σ e (a ^ (p ^ e) * b) = a * iterateAddHom σ e b := by
  induction e generalizing a b with
  | zero => simp [iterateAddHom]
  | succ e ih =>
    change σ (iterateAddHom σ e (a ^ (p ^ (e + 1)) * b)) = a * σ (iterateAddHom σ e b)
    rw [Nat.pow_succ', pow_mul, ih (a ^ p) b, σ.map_pow_mul]

private lemma iterateAddHom_one {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (e : ℕ) : iterateAddHom σ e 1 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg σ ih |>.trans (map_one σ)

/-- The `e`-fold iterate of a ring Frobenius splitting, retracting `a ↦ a ^ (p ^ e)`. -/
def FrobeniusSplitting.iterate {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (e : ℕ) : IteratedFrobeniusSplitting R p e where
  char_eq_zero := σ.char_eq_zero
  toAddMonoidHom := iterateAddHom σ e
  map_pow_mul' := iterateAddHom_pow_mul σ e
  map_one' := iterateAddHom_one σ e

/-- Evaluating the `0`-th iterate of a Frobenius splitting is the identity. -/
@[simp] theorem FrobeniusSplitting.iterate_zero_apply {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] (σ : FrobeniusSplitting R p) (a : R) : σ.iterate 0 a = a := (rfl)

/-- Evaluating the `(e + 1)`-st iterate applies `σ` to the `e`-th iterate. -/
@[simp] theorem FrobeniusSplitting.iterate_succ_apply {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] (σ : FrobeniusSplitting R p) (e : ℕ) (a : R) :
    σ.iterate (e + 1) a = σ (σ.iterate e a) := (rfl)

/-- Evaluating the `1`-st iterate recovers `σ`. -/
theorem FrobeniusSplitting.iterate_one_apply {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (a : R) : σ.iterate 1 a = σ a := (rfl)

/-- The `e`-th iterate agrees with `e`-fold functional iteration `σ^[e]`. -/
theorem FrobeniusSplitting.iterate_apply {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) (e : ℕ) (a : R) : σ.iterate e a = (σ^[e]) a :=
  iterateAddHom_eq_iterate σ e a

theorem FrobeniusSplitting.iterate_isCompatible {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {σ : FrobeniusSplitting R p} {I : Ideal R} (hI : CompatiblySplitIdeal σ I) (e : ℕ) :
    (σ.iterate e).IsCompatible I := by
  intro a ha
  induction e with
  | zero => simpa using ha
  | succ e ih => exact (σ.isCompatible_iff I).mp hI _ ih

/-- The canonical `𝒪_Y`-module morphism `𝒪_Y ⟶ f_* 𝒪_X` typed in `Y.Modules`. -/
private noncomputable def unitToPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private lemma unitToPushforwardHom_eq_ε {X Y : Scheme.{u}} (f : X ⟶ Y) :
    unitToPushforwardHom f = Functor.LaxMonoidal.ε (Scheme.Modules.pushforward f) :=
  (Scheme.Modules.pushforward_ε f).symm

/-- A Frobenius splitting of a scheme `X` in characteristic `p`: an `𝒪_X`-module retraction of the
Frobenius comorphism `𝒪_X ⟶ (F_X)_* 𝒪_X`. -/
@[ext]
structure SchemeFrobeniusSplitting (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) where
  /-- The `𝒪_X`-linear retraction `(F_X)_* 𝒪_X ⟶ 𝒪_X`. -/
  retraction :
    (Scheme.Modules.pushforward (X.frobenius p hX)).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules
  /-- The retraction splits the Frobenius comorphism `𝒪_X ⟶ (F_X)_* 𝒪_X`. -/
  isSplitting' :
    (SheafOfModules.unitToPushforwardObjUnit (X.frobenius p hX).toRingCatSheafHom :
        𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward (X.frobenius p hX)).obj (𝟙_ X.Modules)) ≫
      retraction = 𝟙 (𝟙_ X.Modules)

/-- The defining splitting identity `𝒪_X ⟶ (F_X)_* 𝒪_X ⟶ 𝒪_X = 𝟙 𝒪_X`. -/
@[simp]
theorem SchemeFrobeniusSplitting.isSplitting {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX) :
    (SheafOfModules.unitToPushforwardObjUnit (X.frobenius p hX).toRingCatSheafHom :
        𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward (X.frobenius p hX)).obj (𝟙_ X.Modules)) ≫
      S.retraction = 𝟙 (𝟙_ X.Modules) :=
  S.isSplitting'

/-- An `e`-iterated Frobenius splitting of a scheme `X` in characteristic `p`: an `𝒪_X`-module
retraction of `𝒪_X ⟶ (F_X^e)_* 𝒪_X`. -/
@[ext]
structure SchemeIteratedFrobeniusSplitting (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (e : ℕ) where
  /-- The `𝒪_X`-linear retraction `(F_X^e)_* 𝒪_X ⟶ 𝒪_X`. -/
  retraction :
    (Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules
  /-- The retraction splits the iterated Frobenius comorphism `𝒪_X ⟶ (F_X^e)_* 𝒪_X`. -/
  isSplitting' :
    (SheafOfModules.unitToPushforwardObjUnit (X.iterateFrobenius p hX e).toRingCatSheafHom :
        𝟙_ X.Modules ⟶
          (Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj (𝟙_ X.Modules)) ≫
      retraction = 𝟙 (𝟙_ X.Modules)

/-- The defining splitting identity for an iterated scheme Frobenius splitting. -/
@[simp]
theorem SchemeIteratedFrobeniusSplitting.isSplitting {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} {e : ℕ} (S : SchemeIteratedFrobeniusSplitting X p hX e) :
    (SheafOfModules.unitToPushforwardObjUnit (X.iterateFrobenius p hX e).toRingCatSheafHom :
        𝟙_ X.Modules ⟶
          (Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj (𝟙_ X.Modules)) ≫
      S.retraction = 𝟙 (𝟙_ X.Modules) :=
  S.isSplitting'

private lemma unitToPushforwardHom_comp_pushforwardCongr {X Y : Scheme.{u}}
    {f g : X ⟶ Y} (hf : f = g) :
    unitToPushforwardHom f ≫ (Scheme.Modules.pushforwardCongr hf).hom.app (𝟙_ X.Modules) =
      unitToPushforwardHom g := by
  rw [unitToPushforwardHom_eq_ε, unitToPushforwardHom_eq_ε]
  exact NatTrans.IsMonoidal.unit (τ := (Scheme.Modules.pushforwardCongr hf).hom)

private lemma unitToPushforwardHom_id_comp_pushforwardId (X : Scheme.{u}) :
    unitToPushforwardHom (𝟙 X) ≫ (Scheme.Modules.pushforwardId X).hom.app (𝟙_ X.Modules) =
      𝟙 (𝟙_ X.Modules) := by
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦ ?_
  cases U with
  | op U =>
    ext
    let one : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
    change (Scheme.Modules.Hom.app (unitToPushforwardHom (𝟙 X) ≫
        (Scheme.Modules.pushforwardId X).hom.app (𝟙_ X.Modules)) U) one =
      (Scheme.Modules.Hom.app (𝟙 (𝟙_ X.Modules)) U) one
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforwardId_hom_app_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply]
    exact SheafOfModules.unitToPushforwardObjUnit_val_app_apply
      (Scheme.Hom.toRingCatSheafHom (𝟙 X)) (1 : Γ(X, U))

private lemma unitToPushforwardHom_comp_pushforwardComp_inv {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitToPushforwardHom (f ≫ g) ≫ (Scheme.Modules.pushforwardComp f g).inv.app (𝟙_ X.Modules) =
      unitToPushforwardHom g ≫ (Scheme.Modules.pushforward g).map (unitToPushforwardHom f) := by
  have hcomp := Scheme.Modules.unitToPushforwardObjUnit_comp f g
  change unitToPushforwardHom g ≫ (Scheme.Modules.pushforward g).map (unitToPushforwardHom f) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (𝟙_ X.Modules) =
    unitToPushforwardHom (f ≫ g) at hcomp
  rw [← hcomp, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  exact congrArg (unitToPushforwardHom g ≫ ·) (Category.comp_id _)

/-- Any characteristic-`p` scheme whose absolute Frobenius equals the identity admits a canonical
Frobenius splitting. -/
noncomputable def SchemeFrobeniusSplitting.ofFrobeniusEqId {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (hF : X.frobenius p hX = 𝟙 X) :
    SchemeFrobeniusSplitting X p hX where
  retraction :=
    (Scheme.Modules.pushforwardCongr hF).hom.app (𝟙_ X.Modules) ≫
      (Scheme.Modules.pushforwardId X).hom.app (𝟙_ X.Modules)
  isSplitting' := by
    change unitToPushforwardHom (X.frobenius p hX) ≫ _ = _
    rw [← Category.assoc, unitToPushforwardHom_comp_pushforwardCongr hF,
      unitToPushforwardHom_id_comp_pushforwardId]

/-- Iterating a scheme Frobenius splitting `e` times yields a splitting of `X.iterateFrobenius`. -/
noncomputable def SchemeFrobeniusSplitting.iterate {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX) :
    (e : ℕ) → SchemeIteratedFrobeniusSplitting X p hX e
  | 0 =>
    ⟨(Scheme.Modules.pushforwardCongr (X.iterateFrobenius_zero hX)).hom.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pushforwardId X).hom.app (𝟙_ X.Modules), by
      change unitToPushforwardHom (X.iterateFrobenius p hX 0) ≫ _ = 𝟙 (𝟙_ X.Modules)
      rw [← Category.assoc, unitToPushforwardHom_comp_pushforwardCongr,
        unitToPushforwardHom_id_comp_pushforwardId]⟩
  | e + 1 =>
    let Se := S.iterate e
    let f := X.iterateFrobenius p hX e
    let g := X.frobenius p hX
    ⟨(Scheme.Modules.pushforwardCongr (X.iterateFrobenius_succ hX e)).hom.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pushforwardComp f g).inv.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pushforward g).map Se.retraction ≫ S.retraction, by
      change unitToPushforwardHom (X.iterateFrobenius p hX (e + 1)) ≫ _ = 𝟙 (𝟙_ X.Modules)
      rw [← Category.assoc,
        unitToPushforwardHom_comp_pushforwardCongr (X.iterateFrobenius_succ hX e),
        ← Category.assoc, unitToPushforwardHom_comp_pushforwardComp_inv f g,
        Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
      have hSe : unitToPushforwardHom f ≫ Se.retraction = 𝟙 (𝟙_ X.Modules) := Se.isSplitting
      rw [hSe, CategoryTheory.Functor.map_id, Category.id_comp]
      exact S.isSplitting⟩

/-- Global sections of a scheme Frobenius splitting yield a ring Frobenius splitting of
`Γ(X, ⊤)`. -/
noncomputable def SchemeFrobeniusSplitting.globalSectionsSplitting {X : Scheme.{u}} {p : ℕ}
    [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX) :
    FrobeniusSplitting Γ(X, ⊤) p where
  char_eq_zero := hX
  toAddMonoidHom :=
    let res : Γ(X, ⊤) →+
        Γ((Scheme.Modules.pushforward (X.frobenius p hX)).obj (𝟙_ X.Modules), ⊤) :=
      (X.presheaf.map (eqToHom (Scheme.frobenius_preimage hX ⊤)).op).hom.toAddMonoidHom
    (S.retraction.app ⊤).hom.comp res
  map_pow_mul' a b := by
    let F := X.frobenius p hX
    let hpre : F ⁻¹ᵁ ⊤ = ⊤ := Scheme.frobenius_preimage hX ⊤
    let y : Γ((Scheme.Modules.pushforward F).obj (𝟙_ X.Modules), ⊤) :=
      X.presheaf.map (eqToHom hpre).op b
    have hFa : F.app ⊤ a = (X.presheaf.map (eqToHom hpre).op a) ^ p := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.frobenius_appLE_apply]
      have hhom : homOfLE (le_rfl.trans hpre.le) = eqToHom hpre := Subsingleton.elim _ _
      rw [hhom]
    have hsmul : a • y = X.presheaf.map (eqToHom hpre).op (a ^ p * b) := by
      rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul F (𝟙_ X.Modules) a y,
        Scheme.Modules.unit_smul_eq_mul, hFa, map_mul, map_pow]
    change (show Γ(X, ⊤) from (S.retraction.app ⊤) (X.presheaf.map (eqToHom hpre).op (a ^ p * b))) =
      a * (show Γ(X, ⊤) from (S.retraction.app ⊤) y)
    rw [← hsmul, ← Scheme.Modules.unit_smul_eq_mul X ⊤ a ((S.retraction.app ⊤) y),
      Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply]
    exact LinearMap.map_smul (S.retraction.val.app (Opposite.op ⊤)).hom a y
  map_one' := by
    let F := X.frobenius p hX
    let hpre : F ⁻¹ᵁ ⊤ = ⊤ := Scheme.frobenius_preimage hX ⊤
    let one : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤))
    have hunit : (unitToPushforwardHom F).app ⊤ one =
        F.toRingCatSheafHom.hom.app (Opposite.op ⊤) (1 : Γ(X, ⊤)) :=
      SheafOfModules.unitToPushforwardObjUnit_val_app_apply F.toRingCatSheafHom (1 : Γ(X, ⊤))
    have h1 : (X.presheaf.map (eqToHom hpre).op (1 : Γ(X, ⊤)) :
          Γ((Scheme.Modules.pushforward F).obj (𝟙_ X.Modules), ⊤)) =
        (unitToPushforwardHom F).app ⊤ one := by
      rw [hunit, map_one, map_one]; rfl
    change (S.retraction.app ⊤) (X.presheaf.map (eqToHom hpre).op (1 : Γ(X, ⊤))) = one
    rw [h1, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    have hS : unitToPushforwardHom F ≫ S.retraction = 𝟙 (𝟙_ X.Modules) := S.isSplitting
    rw [hS, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

/-! ### 2. Compatibly Split Ideals, Radicals, Quotients, and Minimal Primes -/

/-- **Brion–Kumar Proposition 1.2.1(e)**: every minimal prime of a compatibly split ideal with
finitely many minimal primes is again compatibly split. -/
theorem CompatiblySplitIdeal.minimalPrime {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {σ : FrobeniusSplitting R p} {I P : Ideal R}
    (hI : CompatiblySplitIdeal σ I) (hfin : I.minimalPrimes.Finite)
    (hP : P ∈ I.minimalPrimes) : CompatiblySplitIdeal σ P := by
  obtain ⟨g, hgP, hg⟩ := Ideal.exists_notMem_forall_le_of_mem_minimalPrimes I hfin hP
  rw [compatiblySplitIdeal_iff]
  intro a ha
  have hga_rad : g * a ∈ I.radical := by
    rw [Ideal.radical_eq_sInf]; refine Ideal.mem_sInf.mpr ?_
    rintro q ⟨hIq, hq⟩
    by_cases hgq : g ∈ q
    · exact q.mul_mem_right a hgq
    · exact q.mul_mem_left g (hg q hq hIq hgq ha)
  have hga_I : g * a ∈ I := by rwa [hI.isRadical.radical] at hga_rad
  have hgp : g ^ p * a = g ^ (p - 1) * (g * a) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hσ_P : g * σ a ∈ P := by
    rw [← σ.map_pow_mul g a]
    exact hP.1.2 ((compatiblySplitIdeal_iff σ I).mp hI _ (hgp ▸ I.mul_mem_left _ hga_I))
  exact (hP.1.1.mem_or_mem hσ_P).resolve_left hgP

/-- Noetherian corollary of Brion–Kumar Proposition 1.2.1(e): every minimal prime of a compatibly
split ideal in a Noetherian ring is compatibly split. -/
theorem CompatiblySplitIdeal.minimalPrime_of_isNoetherian {R : Type*} [CommRing R]
    [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] {σ : FrobeniusSplitting R p} {I P : Ideal R}
    (hI : CompatiblySplitIdeal σ I) (hP : P ∈ I.minimalPrimes) :
    CompatiblySplitIdeal σ P :=
  hI.minimalPrime I.finite_minimalPrimes_of_isNoetherianRing hP

/-- Headline summary of basic properties of Frobenius-split rings and compatibly split ideals
(Brion–Kumar Proposition 1.2.1): reducedness, compatibility of `⊥` and `⊤`, closure under finite
and arbitrary intersections and finite sums, radicality, reducedness of quotients, comap
characterization on quotients, and passage to minimal primes. -/
theorem compatiblySplitIdeal_inter_sum_radical {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (σ : FrobeniusSplitting R p) :
    IsReduced R ∧
    CompatiblySplitIdeal σ ⊥ ∧
    CompatiblySplitIdeal σ ⊤ ∧
    (∀ I J : Ideal R, CompatiblySplitIdeal σ I → CompatiblySplitIdeal σ J →
      CompatiblySplitIdeal σ (I ⊓ J)) ∧
    (∀ {ι : Type v} (I : ι → Ideal R), (∀ i, CompatiblySplitIdeal σ (I i)) →
      CompatiblySplitIdeal σ (⨅ i, I i)) ∧
    (∀ I J : Ideal R, CompatiblySplitIdeal σ I → CompatiblySplitIdeal σ J →
      CompatiblySplitIdeal σ (I ⊔ J)) ∧
    (∀ I : Ideal R, CompatiblySplitIdeal σ I → I.IsRadical ∧ I.radical = I) ∧
    (∀ I : Ideal R, CompatiblySplitIdeal σ I → IsReduced (R ⧸ I)) ∧
    (∀ (I : Ideal R) (hI : CompatiblySplitIdeal σ I) (J : Ideal (R ⧸ I)),
      CompatiblySplitIdeal hI.quotient J ↔
        CompatiblySplitIdeal σ (J.comap (Ideal.Quotient.mk I))) ∧
    (∀ I P : Ideal R, CompatiblySplitIdeal σ I → I.minimalPrimes.Finite →
      P ∈ I.minimalPrimes → CompatiblySplitIdeal σ P) := by
  refine ⟨σ.isReduced, σ.isCompatible_bot, σ.isCompatible_top,
    fun _ _ hI hJ ↦ hI.inf hJ,
    fun _ hI ↦ TauCeti.FrobeniusSplitting.IsCompatible.iInf hI,
    fun _ _ hI hJ ↦ hI.sup hJ,
    fun _ hI ↦ ⟨hI.isRadical, hI.isRadical.radical⟩,
    fun _ hI ↦ hI.isReduced_quotient,
    fun _ hI J ↦ hI.quotient_isCompatible_iff J,
    fun _ _ hI hfin hP ↦ hI.minimalPrime hfin hP⟩

/-! ### 3. Cartier Trace Criterion and Mehta–Ramanathan Splitting Criterion -/

section CartierCriterion

variable {σ : Type*} {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
  [CharP R p] [PerfectRing R p]

/-- Construct a Frobenius splitting of `MvPolynomial σ R` from a polynomial `h` whose Cartier
Frobenius trace equals `1`, via `f ↦ frobeniusTrace (h * f)`. -/
noncomputable def cartierTraceSplitting [Finite σ] (h : MvPolynomial σ R)
    (h1 : MvPolynomial.frobeniusTrace σ R p h = 1) :
    FrobeniusSplitting (MvPolynomial σ R) p where
  char_eq_zero := by
    rw [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), CharP.cast_eq_zero R p, map_zero]
  toAddMonoidHom := (MvPolynomial.frobeniusTrace σ R p).comp (AddMonoidHom.mulLeft h)
  map_pow_mul' a b := MvPolynomial.frobeniusTrace_mul_pow_mul h a b
  map_one' := by
    change MvPolynomial.frobeniusTrace σ R p (h * 1) = 1
    rw [mul_one]
    exact h1

/-- Evaluation formula for `cartierTraceSplitting`. -/
@[simp]
theorem cartierTraceSplitting_apply [Finite σ] (h : MvPolynomial σ R)
    (h1 : MvPolynomial.frobeniusTrace σ R p h = 1) (f : MvPolynomial σ R) :
    cartierTraceSplitting h h1 f = MvPolynomial.frobeniusTrace σ R p (h * f) :=
  (rfl)

/-- Coefficient characterization of `MvPolynomial.frobeniusTrace σ R p h = 1`. -/
theorem frobeniusTrace_eq_one_iff_coeff [Finite σ] (h : MvPolynomial σ R) :
    MvPolynomial.frobeniusTrace σ R p h = 1 ↔
      h.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) = 1 ∧
      ∀ d : σ →₀ ℕ, d ≠ 0 →
        h.coeff (p • d + Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) = 0 := by
  classical
  rw [MvPolynomial.ext_iff]
  refine ⟨fun htr ↦ ⟨?_, fun d hd ↦ ?_⟩, fun ⟨h0, hne⟩ d ↦ ?_⟩
  · have h0 := htr 0
    rw [MvPolynomial.coeff_frobeniusTrace, smul_zero, zero_add, MvPolynomial.coeff_one] at h0
    simp only [↓reduceIte] at h0
    exact (frobeniusEquiv R p).symm.injective (by simpa [map_one] using h0)
  · have hdt := htr d
    rw [MvPolynomial.coeff_frobeniusTrace, MvPolynomial.coeff_one,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd] at hdt
    exact (frobeniusEquiv R p).symm.injective (by simpa [map_zero] using hdt)
  · rw [MvPolynomial.coeff_frobeniusTrace, MvPolynomial.coeff_one]
    split_ifs with hd
    · subst hd; rw [smul_zero, zero_add, h0, map_one]
    · rw [hne d (Ne.symm hd), map_zero]

/-- Degree-bounded **Mehta–Ramanathan criterion**: if `h` has degree `< 2 * p - 1` in each
variable, then `frobeniusTrace h = 1` holds if and only if the coefficient of
`∏ i, X i ^ (p - 1)` in `h` equals `1`. -/
theorem frobeniusTrace_eq_one_iff_of_degreeOf_lt [Finite σ] (h : MvPolynomial σ R)
    (hdeg : ∀ i : σ, h.degreeOf i < 2 * p - 1) :
    MvPolynomial.frobeniusTrace σ R p h = 1 ↔
      h.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) = 1 := by
  rw [frobeniusTrace_eq_one_iff_coeff]
  refine ⟨fun hc ↦ hc.1, fun h0 ↦ ⟨h0, fun d hd ↦ ?_⟩⟩
  have hex : ∃ i : σ, d i ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (Finsupp.ext fun i ↦ hall i)
  obtain ⟨i, hi⟩ := hex
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hi
  let m : σ →₀ ℕ := p • d + Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1
  have hmi : 2 * p - 1 ≤ m i := by
    have : m i = p * d i + (p - 1) := by simp [m, Finsupp.add_apply, Finsupp.smul_apply]
    have hpd : p ≤ p * d i := Nat.le_mul_of_pos_right p hdi
    omega
  by_contra hcoeff
  have hle : m i ≤ h.degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s i) (MvPolynomial.mem_support_iff.mpr hcoeff)
  exact not_lt_of_ge hle (lt_of_lt_of_le (hdeg i) hmi)

/-- **Principal/factor divisor compatibility**: if `frobeniusTrace (f ^ (p - 1)) = 1`, then every
divisor `g ∣ f` generates a compatibly split principal ideal for `cartierTraceSplitting`. -/
theorem compatiblySplitIdeal_span_of_dvd [Finite σ] {f g : MvPolynomial σ R}
    (h1 : MvPolynomial.frobeniusTrace σ R p (f ^ (p - 1)) = 1) (hg : g ∣ f) :
    CompatiblySplitIdeal (cartierTraceSplitting (f ^ (p - 1)) h1) (Ideal.span {g}) := by
  rcases hg with ⟨q, rfl⟩
  rw [compatiblySplitIdeal_iff]
  intro a ha
  rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
  rw [cartierTraceSplitting_apply]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hgp : g ^ (p - 1) * g = g ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hmul : (g * q) ^ (p - 1) * (g * b) = g ^ p * (q ^ (p - 1) * b) := by
    rw [mul_pow, show g ^ (p - 1) * q ^ (p - 1) * (g * b) = (g ^ (p - 1) * g) * (q ^ (p - 1) * b)
      from by ring, hgp]
  rw [hmul, MvPolynomial.frobeniusTrace_pow_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right g _)

/-- In particular, when `frobeniusTrace (f ^ (p - 1)) = 1`, the principal ideal `(f)` itself is
compatibly split. -/
theorem compatiblySplitIdeal_span_self [Finite σ] {f : MvPolynomial σ R}
    (h1 : MvPolynomial.frobeniusTrace σ R p (f ^ (p - 1)) = 1) :
    CompatiblySplitIdeal (cartierTraceSplitting (f ^ (p - 1)) h1) (Ideal.span {f}) :=
  compatiblySplitIdeal_span_of_dvd h1 (dvd_refl f)

/-- Coordinate subspace compatibility for the standard splitting given by `(∏ i, X i) ^ (p - 1)`. -/
theorem compatiblySplitIdeal_coordSubspace [Fintype σ] (s : Set σ) :
    CompatiblySplitIdeal
      (cartierTraceSplitting ((∏ i : σ, MvPolynomial.X i) ^ (p - 1))
        (TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow (σ := σ) (R := R) (p := p)))
      (Ideal.span (MvPolynomial.X '' s)) := by
  rw [compatiblySplitIdeal_iff]
  intro f hf
  rw [cartierTraceSplitting_apply]
  exact TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow_mul_mem_ideal_span_X_image hf

/-- Headline **Mehta–Ramanathan Cartier trace splitting criterion** on `MvPolynomial σ R`:
uniqueness of the trace multiplier, degree-bounded trace criterion, principal and factor divisor
compatibility, and coordinate subspace compatibility. -/
theorem mehtaRamanathan_canonicalPower_splitCriterion [Fintype σ] :
    (∀ (φ : MvPolynomial σ R →+ MvPolynomial σ R),
      (∀ g f, φ (g ^ p * f) = g * φ f) →
      ∃! h : MvPolynomial σ R, ∀ f, φ f = MvPolynomial.frobeniusTrace σ R p (h * f)) ∧
    (∀ h : MvPolynomial σ R, (∀ i : σ, h.degreeOf i < 2 * p - 1) →
      (MvPolynomial.frobeniusTrace σ R p h = 1 ↔
        h.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) = 1)) ∧
    (∀ (f g : MvPolynomial σ R) (h1 : MvPolynomial.frobeniusTrace σ R p (f ^ (p - 1)) = 1),
      g ∣ f → CompatiblySplitIdeal (cartierTraceSplitting (f ^ (p - 1)) h1) (Ideal.span {g})) ∧
    (∀ s : Set σ,
      CompatiblySplitIdeal
        (cartierTraceSplitting ((∏ i : σ, MvPolynomial.X i) ^ (p - 1))
          (TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow (σ := σ) (R := R) (p := p)))
        (Ideal.span (MvPolynomial.X '' s))) :=
  ⟨fun φ hφ ↦ TauCeti.MvPolynomial.existsUnique_eq_frobeniusTrace_mul φ hφ,
    fun h hdeg ↦ frobeniusTrace_eq_one_iff_of_degreeOf_lt h hdeg,
    fun _ _ h1 hg ↦ compatiblySplitIdeal_span_of_dvd h1 hg,
    fun s ↦ compatiblySplitIdeal_coordSubspace s⟩

end CartierCriterion

/-! ### 4. Scheme Cohomology Pushforward Isomorphism and Kempf Vanishing Descent -/

section KempfVanishingDescent

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

private lemma toSheaf_pushforward_iterateFrobenius_eq {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (e : ℕ) (M : X.Modules) :
    (SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj M) =
      (SheafOfModules.toSheaf X.ringCatSheaf).obj M := by
  have h1 := congrFun
    (congrArg Functor.obj (TauCeti.AlgebraicGeometry.pushforward_comp_toSheaf
      (X.iterateFrobenius p hX e))) M
  change (SheafOfModules.toSheaf X.ringCatSheaf).obj
      ((Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj M) =
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (X.iterateFrobenius p hX e).base).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) at h1
  rw [h1, TopCat.Sheaf.pushforward_obj_of_eq_id (X.iterateFrobenius_base hX e)]

private noncomputable def sheafCohomologyEquivOfEq {X : Scheme.{u}}
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (h : F = G) (i : ℕ) : F.H i ≃+ G.H i := by subst h; exact AddEquiv.refl _

private noncomputable def moduleCohomologyEquivOfEq {X : Scheme.{u}} {M N : X.Modules}
    (h : M = N) (i : ℕ) : Cohomology M i ≃+ Cohomology N i := by subst h; exact AddEquiv.refl _

/-- **Scheme-theoretic Frobenius pushforward cohomology isomorphism**: because iterated absolute
Frobenius acts as the identity on the underlying topological space, sheaf cohomology of
`(F_X^e)_* M` is canonically additively isomorphic to sheaf cohomology of `M`. -/
noncomputable def iterateFrobeniusPushforwardCohomologyEquiv
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (e : ℕ) (M : X.Modules) (i : ℕ) :
    Cohomology ((Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj M) i ≃+
      Cohomology M i :=
  sheafCohomologyEquivOfEq (toSheaf_pushforward_iterateFrobenius_eq hX e M) i

/-- Canonical projection-formula morphism `E ⟶ (F_X^e)_* (F_X^e)^* E` for a finite locally free
sheaf `E` on a characteristic-`p` scheme `X`. -/
noncomputable def iterateFrobeniusPullbackSection {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (e : ℕ) (E : FiniteLocallyFreeSheaf X) :
    E.obj ⟶ (Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj
      ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj :=
  (ρ_ E.obj).inv ≫
    (𝟙 E.obj ⊗ₘ unitToPushforwardHom (X.iterateFrobenius p hX e)) ≫
    (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso (X.iterateFrobenius p hX e) E).hom

/-- Projection-formula retraction `(F_X^e)_* (F_X^e)^* E ⟶ E` induced by a scheme Frobenius
splitting `S`. -/
noncomputable def SchemeFrobeniusSplitting.iteratePullbackRetraction {X : Scheme.{u}} {p : ℕ}
    [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX)
    (e : ℕ) (E : FiniteLocallyFreeSheaf X) :
    (Scheme.Modules.pushforward (X.iterateFrobenius p hX e)).obj
        ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj ⟶ E.obj :=
  (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso (X.iterateFrobenius p hX e) E).inv ≫
    (𝟙 E.obj ⊗ₘ (S.iterate e).retraction) ≫
    (ρ_ E.obj).hom

/-- **Projection-formula splitting**: `iterateFrobeniusPullbackSection` is a split monomorphism
with explicit retraction `S.iteratePullbackRetraction e E`. -/
@[simp]
theorem SchemeFrobeniusSplitting.iteratePullbackSection_comp_retraction {X : Scheme.{u}} {p : ℕ}
    [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX)
    (e : ℕ) (E : FiniteLocallyFreeSheaf X) :
    iterateFrobeniusPullbackSection hX e E ≫ S.iteratePullbackRetraction e E = 𝟙 E.obj := by
  dsimp only [iterateFrobeniusPullbackSection, SchemeFrobeniusSplitting.iteratePullbackRetraction]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (𝟙 E.obj ⊗ₘ unitToPushforwardHom (X.iterateFrobenius p hX e)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hSe : unitToPushforwardHom (X.iterateFrobenius p hX e) ≫ (S.iterate e).retraction =
      𝟙 (𝟙_ X.Modules) := (S.iterate e).isSplitting
  rw [hSe, MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- Induced cohomology map `H^i(X, E) →+ H^i(X, (F_X^e)^* E)` obtained by composing
`cohomologyFunctor X i` with the Frobenius pushforward cohomology isomorphism. -/
noncomputable def iterateFrobeniusCohomologyMap {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (e : ℕ) (E : FiniteLocallyFreeSheaf X) (i : ℕ) :
    Cohomology E.obj i →+
      Cohomology ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i :=
  let eqv := iterateFrobeniusPushforwardCohomologyEquiv hX e
    ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i
  eqv.toAddMonoidHom.comp
    ((cohomologyFunctor X i).map (iterateFrobeniusPullbackSection hX e E)).hom

/-- Explicit left-inverse cohomology retraction `H^i(X, (F_X^e)^* E) →+ H^i(X, E)` induced by a
scheme Frobenius splitting `S`. -/
noncomputable def SchemeFrobeniusSplitting.iterateFrobeniusCohomologyRetraction {X : Scheme.{u}}
    {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX)
    (e : ℕ) (E : FiniteLocallyFreeSheaf X) (i : ℕ) :
    Cohomology ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i →+
      Cohomology E.obj i :=
  let eqv := iterateFrobeniusPushforwardCohomologyEquiv hX e
    ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i
  ((cohomologyFunctor X i).map (S.iteratePullbackRetraction e E)).hom.comp
    eqv.symm.toAddMonoidHom

/-- The cohomology retraction is a left inverse to `iterateFrobeniusCohomologyMap`. -/
@[simp]
theorem SchemeFrobeniusSplitting.iterateFrobeniusCohomologyRetraction_apply_map
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (S : SchemeFrobeniusSplitting X p hX) (e : ℕ) (E : FiniteLocallyFreeSheaf X) (i : ℕ)
    (x : Cohomology E.obj i) :
    S.iterateFrobeniusCohomologyRetraction e E i
      (iterateFrobeniusCohomologyMap hX e E i x) = x := by
  let eqv := iterateFrobeniusPushforwardCohomologyEquiv hX e
    ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i
  let y := ((cohomologyFunctor X i).map (iterateFrobeniusPullbackSection hX e E)).hom x
  have hstep :
      S.iterateFrobeniusCohomologyRetraction e E i (iterateFrobeniusCohomologyMap hX e E i x) =
        ((cohomologyFunctor X i).map (S.iteratePullbackRetraction e E)).hom (eqv.symm (eqv y)) :=
    rfl
  rw [hstep, eqv.symm_apply_apply y]
  have hcomp :
      (cohomologyFunctor X i).map (iterateFrobeniusPullbackSection hX e E) ≫
        (cohomologyFunctor X i).map (S.iteratePullbackRetraction e E) =
      𝟙 ((cohomologyFunctor X i).obj E.obj) := by
    rw [← CategoryTheory.Functor.map_comp, S.iteratePullbackSection_comp_retraction,
      CategoryTheory.Functor.map_id]
  exact congrArg
    (fun φ : (cohomologyFunctor X i).obj E.obj ⟶ (cohomologyFunctor X i).obj E.obj ↦ φ.hom x) hcomp

/-- On a Frobenius-split scheme, `H^i(X, E) →+ H^i(X, (F_X^e)^* E)` is injective for every finite
locally free sheaf `E`, `e : ℕ`, and `i : ℕ`. -/
theorem SchemeFrobeniusSplitting.iterateFrobeniusCohomologyMap_injective
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (S : SchemeFrobeniusSplitting X p hX) (e : ℕ) (E : FiniteLocallyFreeSheaf X) (i : ℕ) :
    Function.Injective (iterateFrobeniusCohomologyMap hX e E i) :=
  Function.LeftInverse.injective (S.iterateFrobeniusCohomologyRetraction_apply_map e E i)

/-- **Kempf–Kodaira vanishing descent** for finite locally free sheaves: if
`H^i(X, (F_X^e)^* E)` vanishes for some `e : ℕ`, then `H^i(X, E)` vanishes. -/
theorem SchemeFrobeniusSplitting.subsingleton_cohomology_of_pullback
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (S : SchemeFrobeniusSplitting X p hX) (e : ℕ) (E : FiniteLocallyFreeSheaf X) (i : ℕ)
    (hvan : Subsingleton
      (Cohomology ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i)) :
    Subsingleton (Cohomology E.obj i) := by
  have := hvan; exact (S.iterateFrobeniusCohomologyMap_injective e E i).subsingleton

/-- Specialization of cohomology split injection and Kempf–Kodaira vanishing descent to any
invertible sheaf `L : InvertibleSheaf X`. -/
theorem SchemeFrobeniusSplitting.invertibleSheaf_cohomology_split_inject
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (S : SchemeFrobeniusSplitting X p hX) (e : ℕ) (L : InvertibleSheaf X) (i : ℕ) :
    ∃ (ι : Cohomology L.obj i →+
          Cohomology ((Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj L.obj) i)
      (π : Cohomology ((Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj L.obj) i →+
          Cohomology L.obj i),
      Function.LeftInverse π ι ∧ Function.Injective ι ∧
      (Subsingleton
        (Cohomology ((Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj L.obj) i) →
        Subsingleton (Cohomology L.obj i)) := by
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hobj : ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj =
      (Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj L.obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj (X.iterateFrobenius p hX e) E
  let eqv := moduleCohomologyEquivOfEq hobj i
  let ι := eqv.toAddMonoidHom.comp (iterateFrobeniusCohomologyMap hX e E i)
  let π := (S.iterateFrobeniusCohomologyRetraction e E i).comp eqv.symm.toAddMonoidHom
  have hli : Function.LeftInverse π ι := fun x ↦ by
    dsimp only [ι, π, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [AddEquiv.symm_apply_apply, S.iterateFrobeniusCohomologyRetraction_apply_map]
  exact ⟨ι, π, hli, hli.injective,
    fun hvan ↦ @Function.Injective.subsingleton _ _ _ hli.injective hvan⟩

private lemma npowSection_smul {X : Scheme.{u}} (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    InvertibleSheaf.npowSection L k U (r • s) = r ^ k • InvertibleSheaf.npowSection L k U s := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, InvertibleSheaf.npowSection_zero, InvertibleSheaf.npowSection_zero]
  | succ k ih =>
    rw [InvertibleSheaf.npowSection_succ, InvertibleSheaf.npowSection_succ, ih,
      InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right, smul_smul]
    change (r ^ k * r) • InvertibleSheaf.tmulSection (InvertibleSheaf.npow L k) L U
        (InvertibleSheaf.npowSection L k U s) s =
      r ^ (k + 1) • InvertibleSheaf.tmulSection (InvertibleSheaf.npow L k) L U
        (InvertibleSheaf.npowSection L k U s) s
    rw [pow_succ]

private lemma npowSection_add {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (L : InvertibleSheaf X) (U : X.Opens) (s₁ s₂ : Γ(L.obj, U)) :
    InvertibleSheaf.npowSection L p U (s₁ + s₂) =
      InvertibleSheaf.npowSection L p U s₁ + InvertibleSheaf.npowSection L p U s₂ := by
  refine TopCat.Presheaf.section_ext
    (⟨(InvertibleSheaf.npow L p).obj.presheaf, (InvertibleSheaf.npow L p).obj.isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat.{u} X) U _ _ fun x hx ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  let W : X.Opens := U ⊓ V
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  have hxW : x ∈ W := ⟨hx, hxV⟩
  obtain ⟨r₁, hr₁, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
    L.obj t j (L.obj.presheaf.map i.op s₁)
  obtain ⟨r₂, hr₂, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
    L.obj t j (L.obj.presheaf.map i.op s₂)
  have hadd : (r₁ + r₂) ^ p = r₁ ^ p + r₂ ^ p := by
    simpa only [TauCeti.powRingHom_apply] using
      (TauCeti.powRingHom Γ(X, W) p (Scheme.natCast_app_eq_zero hX W)).map_add r₁ r₂
  have hloc : InvertibleSheaf.npowSection L p W (L.obj.presheaf.map i.op (s₁ + s₂)) =
      InvertibleSheaf.npowSection L p W (L.obj.presheaf.map i.op s₁) +
        InvertibleSheaf.npowSection L p W (L.obj.presheaf.map i.op s₂) := by
    rw [map_add, hr₁, hr₂, ← add_smul, npowSection_smul, npowSection_smul, npowSection_smul,
      hadd, add_smul]
  have hg := congrArg ((InvertibleSheaf.npow L p).obj.presheaf.germ W x hxW) hloc
  rw [← InvertibleSheaf.map_npowSection, ← InvertibleSheaf.map_npowSection,
    ← InvertibleSheaf.map_npowSection, ← map_add,
    TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hg
  exact hg

private noncomputable def frobeniusPushforwardNpowHom {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (L : InvertibleSheaf X) :
    L.obj ⟶ (Scheme.Modules.pushforward (X.frobenius p hX)).obj (InvertibleSheaf.npow L p).obj where
  val.app U := by
    cases U with
    | op U =>
      let F := X.frobenius p hX
      let N := (InvertibleSheaf.npow L p).obj
      let M₂ := (Scheme.Modules.pushforward F).obj N
      let fAdd : Γ(L.obj, U) →+ Γ(M₂, U) :=
        { toFun := fun s ↦
            N.presheaf.map (eqToHom (Scheme.frobenius_preimage hX U)).op
              (InvertibleSheaf.npowSection L p U s)
          map_zero' := by
            have h0 : InvertibleSheaf.npowSection L p U 0 = 0 := by
              have h := npowSection_smul L p U 0 (0 : Γ(L.obj, U))
              rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at h
            change N.presheaf.map _ (InvertibleSheaf.npowSection L p U 0) = 0
            rw [h0, map_zero]
          map_add' := fun s₁ s₂ ↦ by
            change N.presheaf.map _ (InvertibleSheaf.npowSection L p U (s₁ + s₂)) = _
            rw [npowSection_add hX, map_add]; rfl }
      refine ModuleCat.homMk (AddCommGrpCat.ofHom fAdd) fun r ↦ ?_
      ext (s : Γ(L.obj, U))
      have hpre : F ⁻¹ᵁ U = U := Scheme.frobenius_preimage hX U
      have hFa : F.app U r = X.presheaf.map (eqToHom hpre).op r ^ p := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.frobenius_appLE_apply]
        have hhom : homOfLE (le_rfl.trans hpre.le) = eqToHom hpre := Subsingleton.elim _ _
        rw [hhom]
      let r' : Γ(X, U) := r
      let y : Γ(M₂, U) := fAdd s
      change r' • y = fAdd (r' • s)
      rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul F N r' y]
      change F.app U r' • N.presheaf.map (eqToHom hpre).op (InvertibleSheaf.npowSection L p U s) =
        N.presheaf.map (eqToHom hpre).op (InvertibleSheaf.npowSection L p U (r' • s))
      rw [hFa, npowSection_smul, Scheme.Modules.map_smul, map_pow]
  val.naturality {U V} f := by
    cases U with
    | op U =>
      cases V with
      | op V =>
        refine ModuleCat.hom_ext
          (@LinearMap.ext _ _ _ _ _ _ _ _ (_) (_) _ _ _ fun (s : Γ(L.obj, U)) ↦ ?_)
        let F := X.frobenius p hX
        let N := (InvertibleSheaf.npow L p).obj
        change N.presheaf.map (eqToHom (Scheme.frobenius_preimage hX V)).op
            (InvertibleSheaf.npowSection L p V (L.obj.presheaf.map f.unop.op s)) =
          N.presheaf.map ((TopologicalSpace.Opens.map F.base).map f.unop).op
            (N.presheaf.map (eqToHom (Scheme.frobenius_preimage hX U)).op
              (InvertibleSheaf.npowSection L p U s))
        rw [← InvertibleSheaf.map_npowSection L p f.unop s,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        congr 2

private lemma frobeniusPushforwardNpowHom_app {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    (frobeniusPushforwardNpowHom hX L).app U s =
      (InvertibleSheaf.npow L p).obj.presheaf.map
        (eqToHom (Scheme.frobenius_preimage hX U)).op (InvertibleSheaf.npowSection L p U s) :=
  rfl

private noncomputable def frobeniusPullbackNpowHom {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (L : InvertibleSheaf X) :
    (Scheme.Modules.pullback (X.frobenius p hX)).obj L.obj ⟶ (InvertibleSheaf.npow L p).obj :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (X.frobenius p hX)).homEquiv _ _).symm
    (frobeniusPushforwardNpowHom hX L)

private lemma isIso_frobeniusPullbackNpowHom {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (L : InvertibleSheaf X) :
    IsIso (frobeniusPullbackNpowHom hX L) := by
  let F := X.frobenius p hX
  let adj := Scheme.Modules.pullbackPushforwardAdjunction F
  let φ := frobeniusPushforwardNpowHom hX L
  let ψ := frobeniusPullbackNpowHom hX L
  let N := (InvertibleSheaf.npow L p).obj
  refine Scheme.Modules.isIso_of_forall_exists_bijective_smul ψ fun x ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  have hpre : F ⁻¹ᵁ V = V := Scheme.frobenius_preimage hX V
  let e : Γ(L.obj, V) := Scheme.Modules.trivializationGenerator L.obj t
  let s : Γ((Scheme.Modules.pullback F).obj L.obj, V) :=
    ((Scheme.Modules.pullback F).obj L.obj).presheaf.map (eqToHom hpre.symm).op
      ((adj.unit.app L.obj).app V e)
  have hnat : ψ.app V s = N.presheaf.map (eqToHom hpre.symm).op (ψ.app (F ⁻¹ᵁ V)
      ((adj.unit.app L.obj).app V e)) := by
    simpa only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] using
      ψ.mapPresheaf.naturality_apply (eqToHom hpre.symm).op ((adj.unit.app L.obj).app V e)
  have hadj : ψ.app (F ⁻¹ᵁ V) ((adj.unit.app L.obj).app V e) = φ.app V e := by
    have hunit : adj.unit.app L.obj ≫ (Scheme.Modules.pushforward F).map ψ = φ :=
      (adj.homEquiv_unit L.obj N ψ).symm.trans ((adj.homEquiv L.obj N).apply_symm_apply φ)
    exact congrArg (fun α : L.obj ⟶ (Scheme.Modules.pushforward F).obj N ↦ α.app V e) hunit
  have hφe := frobeniusPushforwardNpowHom_app hX L V e
  have hψs : ψ.app V s = InvertibleSheaf.npowSection L p V e := by
    rw [hnat, hadj, hφe, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id, N.presheaf.map_id, ConcreteCategory.id_apply]
  refine ⟨V, hxV, s, fun W i ↦ ?_⟩
  rw [hψs]
  have hle : V ≤ N.nonvanishingLocus (InvertibleSheaf.npowSection L p V e) := by
    rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L (Fact.out : p.Prime).pos,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
  simpa only [Category.comp_id] using
    (Scheme.Modules.le_nonvanishingLocus_iff (InvertibleSheaf.npowSection L p V e) (𝟙 V)).mp
      hle W i

/-- Canonical isomorphism `(F_X)^* L ≅ L^{\otimes p}` for any invertible sheaf `L` on a
characteristic-`p` scheme `X`. -/
noncomputable def invertibleSheafFrobeniusPullbackIsoNpow
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (L : InvertibleSheaf X) :
    (InvertibleSheaf.pullback (X.frobenius p hX)).obj L ≅ InvertibleSheaf.npow L p :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
    (@asIso _ _ _ _ (frobeniusPullbackNpowHom hX L) (isIso_frobeniusPullbackNpowHom hX L))

private noncomputable def npowAddIso {X : Scheme.{u}} (L : InvertibleSheaf X) (m : ℕ) :
    (n : ℕ) →
      InvertibleSheaf.npow L (m + n) ≅
        InvertibleSheaf.tensorProduct (InvertibleSheaf.npow L m) (InvertibleSheaf.npow L n)
  | 0 =>
    eqToIso (congrArg (InvertibleSheaf.npow L) (Nat.add_zero m)) ≪≫
      (InvertibleSheaf.tensorTrivialRightIso (InvertibleSheaf.npow L m)).symm
  | n + 1 =>
    InvertibleSheaf.tensorProductCongrLeft (npowAddIso L m n) ≪≫
      InvertibleSheaf.tensorProductAssoc (InvertibleSheaf.npow L m) (InvertibleSheaf.npow L n) L

private noncomputable def npowMulIso {X : Scheme.{u}} (L : InvertibleSheaf X) (m : ℕ) :
    (n : ℕ) → InvertibleSheaf.npow (InvertibleSheaf.npow L m) n ≅ InvertibleSheaf.npow L (m * n)
  | 0 => eqToIso (by rw [InvertibleSheaf.npow_zero, Nat.mul_zero, InvertibleSheaf.npow_zero])
  | n + 1 =>
    InvertibleSheaf.tensorProductCongrLeft (npowMulIso L m n) ≪≫
      (npowAddIso L (m * n) m).symm ≪≫
      eqToIso (congrArg (InvertibleSheaf.npow L) (Nat.mul_succ m n).symm)

/-- Iterated Frobenius pullback isomorphism `(F_X^e)^* L ≅ L^{\otimes p^e}` for any invertible sheaf
`L` on a characteristic-`p` scheme `X` and `e : ℕ`. -/
noncomputable def invertibleSheafIterateFrobeniusPullbackIsoNpow
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (L : InvertibleSheaf X) :
    (e : ℕ) →
      (InvertibleSheaf.pullback (X.iterateFrobenius p hX e)).obj L ≅
        InvertibleSheaf.npow L (p ^ e)
  | 0 =>
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L)
        (Scheme.iterateFrobenius_zero hX)) ≪≫
      (InvertibleSheaf.pullbackId X).app L ≪≫
      (InvertibleSheaf.tensorTrivialLeftIso L).symm ≪≫
      eqToIso (by rw [pow_zero]; rfl)
  | e + 1 =>
    have hcomp :
        X.iterateFrobenius p hX (e + 1) =
          X.frobenius p hX ≫ X.iterateFrobenius p hX e := by
      rw [Nat.add_comm e 1, Scheme.iterateFrobenius_add, Scheme.iterateFrobenius_one]
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L) hcomp) ≪≫
      ((InvertibleSheaf.pullbackComp (X.frobenius p hX) (X.iterateFrobenius p hX e)).app L).symm ≪≫
      (InvertibleSheaf.pullback (X.frobenius p hX)).mapIso
        (invertibleSheafIterateFrobeniusPullbackIsoNpow hX L e) ≪≫
      invertibleSheafFrobeniusPullbackIsoNpow hX (InvertibleSheaf.npow L (p ^ e)) ≪≫
      npowMulIso L (p ^ e) p ≪≫
      eqToIso (congrArg (InvertibleSheaf.npow L) (Nat.pow_succ p e).symm)

/-- **Kempf–Kodaira tensor-power cohomology injection**: on a Frobenius-split scheme `X`, for
every invertible sheaf `L`, `e : ℕ`, and `i : ℕ`, there is a split-injective additive map
`H^i(X, L) →+ H^i(X, L^{\otimes p^e})`. -/
theorem SchemeFrobeniusSplitting.invertibleSheaf_cohomology_npow_inject
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (S : SchemeFrobeniusSplitting X p hX) (e : ℕ) (L : InvertibleSheaf X) (i : ℕ) :
    ∃ (ι : Cohomology L.obj i →+ Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i)
      (π : Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i →+ Cohomology L.obj i),
      Function.LeftInverse π ι ∧ Function.Injective ι ∧
      (Subsingleton (Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i) →
        Subsingleton (Cohomology L.obj i)) := by
  obtain ⟨ι₀, π₀, hli₀, -, _⟩ := S.invertibleSheaf_cohomology_split_inject e L i
  let iso :
      (Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj L.obj ≅
        (InvertibleSheaf.npow L (p ^ e)).obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
      (invertibleSheafIterateFrobeniusPullbackIsoNpow hX L e)
  let cIso := (cohomologyFunctor X i).mapIso iso
  let ι := cIso.hom.hom.comp ι₀
  let π := π₀.comp cIso.inv.hom
  have hli : Function.LeftInverse π ι := by
    intro x
    change π₀ (cIso.inv.hom (cIso.hom.hom (ι₀ x))) = x
    rw [cIso.hom_inv_id_apply (ι₀ x), hli₀ x]
  refine ⟨ι, π, hli, hli.injective, fun hvan ↦ ?_⟩
  let _ : Subsingleton ↑((cohomologyFunctor X i).obj (InvertibleSheaf.npow L (p ^ e)).obj) := hvan
  exact hli.injective.subsingleton

/-- **Kempf–Kodaira tensor-power vanishing descent**: on a Frobenius-split scheme `X`, if
`H^i(X, L^{\otimes p^e})` vanishes for some `e : ℕ`, then `H^i(X, L)` vanishes. -/
theorem SchemeFrobeniusSplitting.subsingleton_cohomology_of_npow
    {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    (S : SchemeFrobeniusSplitting X p hX) (e : ℕ) (L : InvertibleSheaf X) (i : ℕ)
    (hvan : Subsingleton (Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i)) :
    Subsingleton (Cohomology L.obj i) :=
  (S.invertibleSheaf_cohomology_npow_inject e L i).choose_spec.choose_spec.2.2 hvan

private def iteratePowRingHom {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (hA : (p : A) = 0) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | e + 1 => (TauCeti.powRingHom A p hA).comp (iteratePowRingHom hA e)

private lemma iteratePowRingHom_apply {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (hA : (p : A) = 0) (e : ℕ) (a : A) : iteratePowRingHom hA e a = a ^ (p ^ e) := by
  induction e with
  | zero => simp [iteratePowRingHom]
  | succ e ih =>
    change TauCeti.powRingHom A p hA (iteratePowRingHom hA e a) = a ^ (p ^ (e + 1))
    rw [ih, TauCeti.powRingHom_apply, ← pow_mul, pow_succ]

private lemma pow_mem_graded_subgroup {A : Type*} [CommRing A] (𝒜 : ℕ → AddSubgroup A)
    (h_one : (1 : A) ∈ 𝒜 0)
    (h_mul : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j))
    {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) : ∀ n : ℕ, a ^ n ∈ 𝒜 (n * d)
  | 0 => by simpa using h_one
  | n + 1 => by rw [pow_succ,
    Nat.succ_mul]; exact h_mul (pow_mem_graded_subgroup 𝒜 h_one h_mul ha n) ha

private lemma iterate_mem_graded_subgroup {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (𝒜 : ℕ → AddSubgroup A) (σ : FrobeniusSplitting A p)
    (hσ : ∀ d : ℕ, ∀ a ∈ 𝒜 (p * d), σ a ∈ 𝒜 d) :
    ∀ (e d : ℕ) {a : A}, a ∈ 𝒜 (p ^ e * d) → σ.iterate e a ∈ 𝒜 d
  | 0, d, a, ha => by simpa using ha
  | e + 1, d, a, ha => by
    rw [FrobeniusSplitting.iterate_succ_apply]
    exact hσ d _ (iterate_mem_graded_subgroup 𝒜 σ hσ e (p * d)
      (by rwa [← mul_assoc, ← pow_succ]))

/-- **Graded-ring Frobenius splitting injection**: on an `ℕ`-graded commutative ring `A` with
graded pieces `𝒜 : ℕ → AddSubgroup A` closed under `1 ∈ 𝒜 0` and multiplication, if a Frobenius
splitting `σ` maps `𝒜 (p * d)` into `𝒜 d`, then `a ↦ a ^ (p ^ e)` defines a split-injective
`AddMonoidHom` from `𝒜 d` into `𝒜 (p ^ e * d)`, with left inverse `σ.iterate e`. -/
def gradedFrobeniusSplittingInject {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (𝒜 : ℕ → AddSubgroup A) (h_one : (1 : A) ∈ 𝒜 0)
    (h_mul : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j))
    (σ : FrobeniusSplitting A p) (e d : ℕ) : 𝒜 d →+ 𝒜 (p ^ e * d) where
  toFun x := ⟨x.1 ^ (p ^ e), pow_mem_graded_subgroup 𝒜 h_one h_mul x.2 (p ^ e)⟩
  map_zero' := by ext; simp [zero_pow (pow_pos (Fact.out : p.Prime).pos e).ne']
  map_add' x y := by
    ext; change (x.1 + y.1) ^ (p ^ e) = x.1 ^ (p ^ e) + y.1 ^ (p ^ e)
    rw [← iteratePowRingHom_apply σ.char_eq_zero e,
      ← iteratePowRingHom_apply σ.char_eq_zero e,
      ← iteratePowRingHom_apply σ.char_eq_zero e, map_add]

/-- The graded retraction `𝒜 (p ^ e * d) →+ 𝒜 d` induced by `σ.iterate e`. -/
def gradedFrobeniusSplittingRetract {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (𝒜 : ℕ → AddSubgroup A) (σ : FrobeniusSplitting A p)
    (hσ : ∀ d : ℕ, ∀ a ∈ 𝒜 (p * d), σ a ∈ 𝒜 d) (e d : ℕ) : 𝒜 (p ^ e * d) →+ 𝒜 d where
  toFun x := ⟨σ.iterate e x.1, iterate_mem_graded_subgroup 𝒜 σ hσ e d x.2⟩
  map_zero' := by ext; exact map_zero (σ.iterate e)
  map_add' x y := by ext; exact map_add (σ.iterate e) x.1 y.1

/-- `gradedFrobeniusSplittingRetract` is a left inverse to `gradedFrobeniusSplittingInject`. -/
@[simp]
theorem gradedFrobeniusSplittingRetract_apply_inject {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (𝒜 : ℕ → AddSubgroup A) (h_one : (1 : A) ∈ 𝒜 0)
    (h_mul : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j))
    (σ : FrobeniusSplitting A p) (hσ : ∀ d : ℕ, ∀ a ∈ 𝒜 (p * d), σ a ∈ 𝒜 d)
    (e d : ℕ) (x : 𝒜 d) :
    gradedFrobeniusSplittingRetract 𝒜 σ hσ e d
      (gradedFrobeniusSplittingInject 𝒜 h_one h_mul σ e d x) = x := by
  ext; exact (σ.iterate e).apply_pow x.1

/-- Injectivity of `gradedFrobeniusSplittingInject` and vanishing descent on graded pieces. -/
theorem gradedFrobeniusSplittingInject_injective {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (𝒜 : ℕ → AddSubgroup A)
    (h_one : (1 : A) ∈ 𝒜 0)
    (h_mul : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j))
    (σ : FrobeniusSplitting A p) (hσ : ∀ d : ℕ, ∀ a ∈ 𝒜 (p * d), σ a ∈ 𝒜 d)
    (e d : ℕ) :
    Function.Injective (gradedFrobeniusSplittingInject 𝒜 h_one h_mul σ e d) :=
  Function.LeftInverse.injective
    (gradedFrobeniusSplittingRetract_apply_inject 𝒜 h_one h_mul σ hσ e d)

/-- Headline **Kempf–Kodaira cohomology injection and vanishing descent** theorem combining
finite locally free sheaves, invertible sheaves (including `(F_X^e)^* L ≅ L^{\otimes p^e}`),
and graded rings. -/
theorem frobeniusSplit_ampleCohomology_kempfInject {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} (S : SchemeFrobeniusSplitting X p hX) :
    (∀ (e : ℕ) (E : FiniteLocallyFreeSheaf X) (i : ℕ),
      Function.LeftInverse
        (S.iterateFrobeniusCohomologyRetraction e E i)
        (iterateFrobeniusCohomologyMap hX e E i) ∧
      Function.Injective (iterateFrobeniusCohomologyMap hX e E i) ∧
      (Subsingleton
        (Cohomology ((FiniteLocallyFreeSheaf.pullback (X.iterateFrobenius p hX e)).obj E).obj i) →
        Subsingleton (Cohomology E.obj i))) ∧
    (∀ (e : ℕ) (L : InvertibleSheaf X) (i : ℕ),
      Nonempty ((InvertibleSheaf.pullback (X.iterateFrobenius p hX e)).obj L ≅
        InvertibleSheaf.npow L (p ^ e)) ∧
      (Subsingleton
        (Cohomology ((Scheme.Modules.pullback (X.iterateFrobenius p hX e)).obj L.obj) i) →
        Subsingleton (Cohomology L.obj i)) ∧
      (∃ (ι : Cohomology L.obj i →+ Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i)
        (π : Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i →+ Cohomology L.obj i),
        Function.LeftInverse π ι ∧ Function.Injective ι) ∧
      (Subsingleton (Cohomology (InvertibleSheaf.npow L (p ^ e)).obj i) →
        Subsingleton (Cohomology L.obj i))) ∧
    (∀ {A : Type v} [CommRing A] (𝒜 : ℕ → AddSubgroup A)
      (h_one : (1 : A) ∈ 𝒜 0)
      (h_mul : ∀ {i j : ℕ} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ 𝒜 (i + j))
      (σ : FrobeniusSplitting A p)
      (_hσ : ∀ d : ℕ, ∀ a ∈ 𝒜 (p * d), σ a ∈ 𝒜 d) (e d : ℕ),
      Function.Injective (gradedFrobeniusSplittingInject 𝒜 h_one h_mul σ e d) ∧
      (Subsingleton (𝒜 (p ^ e * d)) → Subsingleton (𝒜 d))) := by
  refine ⟨fun e E i ↦ ⟨S.iterateFrobeniusCohomologyRetraction_apply_map e E i,
      S.iterateFrobeniusCohomologyMap_injective e E i,
      S.subsingleton_cohomology_of_pullback e E i⟩,
    fun e L i ↦ ?_,
    fun 𝒜 h_one h_mul σ hσ e d ↦ ?_⟩
  · obtain ⟨_, _, _, _, hdesc⟩ := S.invertibleSheaf_cohomology_split_inject e L i
    obtain ⟨ι, π, hli, hinj, hnpow⟩ := S.invertibleSheaf_cohomology_npow_inject e L i
    exact ⟨⟨invertibleSheafIterateFrobeniusPullbackIsoNpow hX L e⟩, hdesc,
      ⟨ι, π, hli, hinj⟩, hnpow⟩
  · have hinj := gradedFrobeniusSplittingInject_injective 𝒜 h_one h_mul σ hσ e d
    exact ⟨hinj, fun hsub ↦ have := hsub; hinj.subsingleton⟩

end KempfVanishingDescent

/-! ### 5. Concrete `SL₃/B` Schubert-Divisor and Scheme Frobenius Splitting Witnesses -/

section SL3Witness

/-- Defining polynomial `x * y * (x * y - z)` of the three Schubert boundary divisors on the big
open cell `U⁻ ≅ 𝔸³ ⊂ SL₃/B` over `ZMod p`. -/
noncomputable def sl3SchubertBoundaryPoly (p : ℕ) : MvPolynomial (Fin 3) (ZMod p) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2)

private lemma frobeniusTrace_monomial_zero_of_lt_third {p : ℕ} [Fact p.Prime]
    (E : Fin 3 →₀ ℕ) (hE : E 2 < p - 1) (c : ZMod p) :
    MvPolynomial.frobeniusTrace (Fin 3) (ZMod p) p (MvPolynomial.monomial E c) = 0 := by
  ext d
  rw [MvPolynomial.coeff_frobeniusTrace, MvPolynomial.coeff_monomial]
  have hne : E ≠ p • d + Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 ↦ p - 1) := by
    intro heq
    have h2 : E 2 = p * d 2 + (p - 1) := by
      simpa [Finsupp.add_apply, Finsupp.smul_apply] using
        congrFun (congrArg DFunLike.coe heq) (2 : Fin 3)
    omega
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, map_zero]; simp

private lemma sl3Term_as_monomial (p m k : ℕ) (c : ZMod p) :
    MvPolynomial.C c *
        (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) ^ m *
        (MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X 1 ^ 2) ^ k =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m + 2 * k, m + 2 * k, m]) c := by
  have hpow :
      (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) ^ m *
          (MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X 1 ^ 2) ^ k =
        (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (ZMod p)) ^ (m + 2 * k) *
          (MvPolynomial.X (1 : Fin 3)) ^ (m + 2 * k) * (MvPolynomial.X (2 : Fin 3)) ^ m := by
    simp only [mul_pow, ← pow_mul]; ring
  rw [mul_assoc, hpow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  refine congrArg₂ (fun s r ↦ MvPolynomial.monomial s r) ?_ (by ring)
  ext i; fin_cases i <;> simp

/-- **Brion–Kumar Example 1.3.13**: for every prime `p`, the `(p - 1)`-th power of
`f = x * y * (x * y - z)` has Cartier Frobenius trace equal to `1` in
`MvPolynomial (Fin 3) (ZMod p)`. -/
theorem frobeniusTrace_sl3SchubertBoundaryPoly_pow (p : ℕ) [Fact p.Prime] :
    MvPolynomial.frobeniusTrace (Fin 3) (ZMod p) p
      ((sl3SchubertBoundaryPoly p) ^ (p - 1)) = 1 := by
  let x : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X 2
  have hf : sl3SchubertBoundaryPoly p = -(x * y * z) + x ^ 2 * y ^ 2 := by
    dsimp only [sl3SchubertBoundaryPoly, x, y, z]; ring
  rw [hf, add_pow, map_sum, Finset.sum_eq_single (p - 1)]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      show (-(x * y * z)) ^ (p - 1) =
          MvPolynomial.C ((-1 : ZMod p) ^ (p - 1)) * (x * y * z) ^ (p - 1) from by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one],
      ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr one_ne_zero), map_one, one_mul,
      show x * y * z = ∏ i : Fin 3, MvPolynomial.X i from by
        simp [Fin.prod_univ_three, x, y, z, mul_assoc]]
    exact TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow (σ := Fin 3) (R := ZMod p) (p := p)
  · intro m hm hne
    have hlt : m < p - 1 := by have := Finset.mem_range.mp hm; omega
    have hterm : (-(x * y * z)) ^ m * (x ^ 2 * y ^ 2) ^ (p - 1 - m) *
          ((p - 1).choose m : MvPolynomial (Fin 3) (ZMod p)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m + 2 * (p - 1 - m),
          m + 2 * (p - 1 - m), m]) ((-1 : ZMod p) ^ m * ((p - 1).choose m : ZMod p)) := by
      rw [show (-(x * y * z)) ^ m = MvPolynomial.C ((-1 : ZMod p) ^ m) * (x * y * z) ^ m from by
          rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one],
        show ((p - 1).choose m : MvPolynomial (Fin 3) (ZMod p)) =
          MvPolynomial.C ((p - 1).choose m : ZMod p) from by rw [map_natCast],
        ← sl3Term_as_monomial p m (p - 1 - m), map_mul]; ring
    rw [hterm]
    exact frobeniusTrace_monomial_zero_of_lt_third _ (by simpa using hlt) _
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (p - 1))) hnot

/-- The canonical Frobenius splitting of the big cell `𝔸³` of `SL₃/B` over `ZMod p` induced by
`f ^ (p - 1)` for `f = x * y * (x * y - z)`. -/
noncomputable def sl3SchubertSplitting (p : ℕ) [Fact p.Prime] :
    FrobeniusSplitting (MvPolynomial (Fin 3) (ZMod p)) p :=
  cartierTraceSplitting ((sl3SchubertBoundaryPoly p) ^ (p - 1))
    (frobeniusTrace_sl3SchubertBoundaryPoly_pow p)

/-- Concrete `SchemeFrobeniusSplitting` witness on `Spec (ULift (ZMod p))` (universe-polymorphic)
using `Scheme.frobenius_spec_zmod`. -/
noncomputable def specULiftZModFrobeniusSplitting (p : ℕ) [Fact p.Prime] :
    SchemeFrobeniusSplitting (Spec (CommRingCat.of (ULift.{u} (ZMod p)))) p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of (ULift.{u} (ZMod p)))) :=
  SchemeFrobeniusSplitting.ofFrobeniusEqId
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of (ULift.{u} (ZMod p))))
    (Scheme.frobenius_spec_zmod (p := p))

/-- Concrete `SchemeFrobeniusSplitting` witness on `Spec (ZMod p)`. -/
noncomputable def specZModFrobeniusSplitting (p : ℕ) [Fact p.Prime] :
    SchemeFrobeniusSplitting (Spec (CommRingCat.of (ZMod p))) p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of (ZMod p))) :=
  SchemeFrobeniusSplitting.ofFrobeniusEqId
    (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of (ZMod p)))
    (by
      rw [← Scheme.iterateFrobenius_one]
      exact Scheme.iterateFrobenius_spec_eq_id (ZMod p) 1 (by simp))

private lemma natCast_zmodProd_eq_zero (p : ℕ) : (p : ZMod p × ZMod p) = 0 :=
  Prod.ext (ZMod.natCast_self p) (ZMod.natCast_self p)

/-- The prime `p` vanishes on global sections of `Spec (ZMod p × ZMod p)`. -/
theorem natCast_spec_zmodProd_eq_zero (p : ℕ) :
    (p : Γ(Spec (CommRingCat.of (ZMod p × ZMod p)), ⊤)) = 0 := by
  have hp : (p : ZMod p × ZMod p) = 0 := natCast_zmodProd_eq_zero p
  simpa only [map_natCast, map_zero] using
    congr((Scheme.ΓSpecIso (CommRingCat.of (ZMod p × ZMod p))).inv $hp)

/-- `Spec (ZMod p × ZMod p)` has at least two distinct prime ideals, separated by `(1, 0)`. -/
theorem nontrivial_spec_zmodProd (p : ℕ) [Fact p.Prime] :
    Nontrivial (Spec (CommRingCat.of (ZMod p × ZMod p))) := by
  let q₁ : PrimeSpectrum (ZMod p × ZMod p) :=
    ⟨RingHom.ker (RingHom.fst (ZMod p) (ZMod p)), RingHom.ker_isPrime _⟩
  let q₂ : PrimeSpectrum (ZMod p × ZMod p) :=
    ⟨RingHom.ker (RingHom.snd (ZMod p) (ZMod p)), RingHom.ker_isPrime _⟩
  refine ⟨⟨q₁, q₂, fun h ↦ ?_⟩⟩
  have h10 : ((1 : ZMod p), (0 : ZMod p)) ∈ q₂.asIdeal := rfl
  rw [← PrimeSpectrum.ext_iff.mp h] at h10
  exact one_ne_zero (α := ZMod p) h10

/-- The absolute Frobenius of `Spec (ZMod p × ZMod p)` equals the identity morphism. -/
theorem frobenius_spec_zmodProd_eq_id (p : ℕ) [Fact p.Prime] :
    (Spec (CommRingCat.of (ZMod p × ZMod p))).frobenius p (natCast_spec_zmodProd_eq_zero p) =
      𝟙 _ := by
  have hp : (p : CommRingCat.of (ZMod p × ZMod p)) = 0 := natCast_zmodProd_eq_zero p
  rw [← Scheme.Spec_map_powRingHom (CommRingCat.of (ZMod p × ZMod p)) hp]
  have hid : TauCeti.powRingHom (ZMod p × ZMod p) p hp = RingHom.id _ := by
    ext ⟨a, b⟩ <;> simp [TauCeti.powRingHom_apply, ZMod.pow_card]
  rw [hid]
  exact Spec.map_id _

/-- Concrete `SchemeFrobeniusSplitting` witness on the nontrivial disconnected scheme
`Spec (ZMod p × ZMod p)`. -/
noncomputable def specZModProdFrobeniusSplitting (p : ℕ) [Fact p.Prime] :
    SchemeFrobeniusSplitting (Spec (CommRingCat.of (ZMod p × ZMod p))) p
      (natCast_spec_zmodProd_eq_zero p) :=
  SchemeFrobeniusSplitting.ofFrobeniusEqId (natCast_spec_zmodProd_eq_zero p)
    (frobenius_spec_zmodProd_eq_id p)

/-- Headline concrete **genuine `SL₃/B` Schubert-divisor and scheme Frobenius splitting witness**
for every prime `p`: compatibility of the three Schubert boundary divisors (including the
non-coordinate quadratic divisor `x * y - z`), their intersections/sums up to the closed point
`(x, y, z)`, non-degeneracy witnesses, radicality/reducedness of the boundary quotient, and
`SchemeFrobeniusSplitting` witnesses on `Spec (ZMod p)` and the nontrivial scheme
`Spec (ZMod p × ZMod p)`. -/
theorem sl3FlagSchubert_frobSplit_witness (p : ℕ) [Fact p.Prime] :
    let x : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X 2
    let f : MvPolynomial (Fin 3) (ZMod p) := sl3SchubertBoundaryPoly p
    let σ : FrobeniusSplitting (MvPolynomial (Fin 3) (ZMod p)) p := sl3SchubertSplitting p
    CompatiblySplitIdeal σ (Ideal.span {f}) ∧
    CompatiblySplitIdeal σ (Ideal.span {x}) ∧
    CompatiblySplitIdeal σ (Ideal.span {y}) ∧
    CompatiblySplitIdeal σ (Ideal.span {x * y - z}) ∧
    CompatiblySplitIdeal σ (Ideal.span {x, y}) ∧
    CompatiblySplitIdeal σ (Ideal.span {x, x * y - z}) ∧
    CompatiblySplitIdeal σ (Ideal.span {y, x * y - z}) ∧
    CompatiblySplitIdeal σ (Ideal.span {x, y, z}) ∧
    (x * y - z ∉ Ideal.span {x}) ∧
    (z ∉ Ideal.span {x, y}) ∧
    ((1 : MvPolynomial (Fin 3) (ZMod p)) ∉ Ideal.span {x, y, z}) ∧
    (Ideal.span {f}).IsRadical ∧
    IsReduced (MvPolynomial (Fin 3) (ZMod p) ⧸ Ideal.span {f}) ∧
    Nonempty (SchemeFrobeniusSplitting (Spec (CommRingCat.of (ZMod p))) p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of (ZMod p)))) ∧
    Nontrivial (Spec (CommRingCat.of (ZMod p × ZMod p))) ∧
    Nonempty (SchemeFrobeniusSplitting (Spec (CommRingCat.of (ZMod p × ZMod p))) p
      (natCast_spec_zmodProd_eq_zero p)) := by
  intro x y z f σ
  have hf : CompatiblySplitIdeal σ (Ideal.span {f}) :=
    compatiblySplitIdeal_span_self (frobeniusTrace_sl3SchubertBoundaryPoly_pow p)
  have hx : CompatiblySplitIdeal σ (Ideal.span {x}) :=
    compatiblySplitIdeal_span_of_dvd (frobeniusTrace_sl3SchubertBoundaryPoly_pow p)
      ⟨y * (x * y - z), by dsimp [f, sl3SchubertBoundaryPoly, x, y, z]; ring⟩
  have hy : CompatiblySplitIdeal σ (Ideal.span {y}) :=
    compatiblySplitIdeal_span_of_dvd (frobeniusTrace_sl3SchubertBoundaryPoly_pow p)
      ⟨x * (x * y - z), by dsimp [f, sl3SchubertBoundaryPoly, x, y, z]; ring⟩
  have hq : CompatiblySplitIdeal σ (Ideal.span {x * y - z}) :=
    compatiblySplitIdeal_span_of_dvd (frobeniusTrace_sl3SchubertBoundaryPoly_pow p)
      ⟨x * y, by dsimp [f, sl3SchubertBoundaryPoly, x, y, z]; ring⟩
  have hxy : CompatiblySplitIdeal σ (Ideal.span {x, y}) := by
    rw [← Set.singleton_union, Ideal.span_union]
    exact hx.sup hy
  have hxq : CompatiblySplitIdeal σ (Ideal.span {x, x * y - z}) := by
    rw [← Set.singleton_union, Ideal.span_union]
    exact hx.sup hq
  have hyq : CompatiblySplitIdeal σ (Ideal.span {y, x * y - z}) := by
    rw [← Set.singleton_union, Ideal.span_union]
    exact hy.sup hq
  have hxyz : CompatiblySplitIdeal σ (Ideal.span {x, y, z}) := by
    have hsp : Ideal.span ({x, y, z} : Set (MvPolynomial (Fin 3) (ZMod p))) =
        Ideal.span {x, y} ⊔ Ideal.span {x * y - z} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro g (rfl | rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · rw [show z = x * y - (x * y - z) from by ring]
          exact sub_mem
            (Ideal.mem_sup_left (Ideal.mul_mem_right y _ (Ideal.subset_span (by simp))))
            (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
      · refine sup_le ?_ ?_
        · rw [Ideal.span_le]; rintro g (rfl | rfl) <;> exact Ideal.subset_span (by simp)
        · rw [Ideal.span_le]; rintro g rfl
          exact sub_mem (Ideal.mul_mem_right y _ (Ideal.subset_span (by simp)))
            (Ideal.subset_span (by simp))
    rw [hsp]
    exact hxy.sup hq
  have hnot1 : x * y - z ∉ Ideal.span {x} := by
    intro hmem
    rcases Ideal.mem_span_singleton.mp hmem with ⟨g, hg⟩
    have hev := congrArg (MvPolynomial.eval (![0, 0, 1] : Fin 3 → ZMod p)) hg
    simp [x, y, z] at hev
  have hnot2 : z ∉ Ideal.span {x, y} := by
    intro hmem
    have hle : Ideal.span ({x, y} : Set (MvPolynomial (Fin 3) (ZMod p))) ≤
        RingHom.ker (MvPolynomial.eval (![0, 0, 1] : Fin 3 → ZMod p)) := by
      rw [Ideal.span_le]; rintro g (rfl | rfl) <;> simp [x, y]
    have h0 := hle hmem
    simp [z] at h0
  have hnot3 : (1 : MvPolynomial (Fin 3) (ZMod p)) ∉ Ideal.span {x, y, z} := by
    intro hmem
    have hle : Ideal.span ({x, y, z} : Set (MvPolynomial (Fin 3) (ZMod p))) ≤
        RingHom.ker (MvPolynomial.eval (![0, 0, 0] : Fin 3 → ZMod p)) := by
      rw [Ideal.span_le]; rintro g (rfl | rfl | rfl) <;> simp [x, y, z]
    have h0 := hle hmem
    simp at h0
  exact ⟨hf, hx, hy, hq, hxy, hxq, hyq, hxyz, hnot1, hnot2, hnot3,
    hf.isRadical, hf.isReduced_quotient, ⟨specZModFrobeniusSplitting p⟩,
    nontrivial_spec_zmodProd p, ⟨specZModProdFrobeniusSplitting p⟩⟩

end SL3Witness

end RepresentationTheory.SplitReductiveFrobSplit
