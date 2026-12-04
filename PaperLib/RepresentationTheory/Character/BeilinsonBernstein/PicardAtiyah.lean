/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Derivation.DifferentialOperator

/-!
# Picard--Atiyah Extensions, Connections, and Split Atiyah Algebroid

Picard--Atiyah extensions of `(A, R)`-Lie--Rinehart algebras, `λ`-twisted and untwisted
connections, curvature `2`-forms and flatness, the split Atiyah algebroid `SplitAtiyah R A` and
its `(A, R)`-Lie--Rinehart isomorphism with `TauCeti.differentialOperators R A A A 1`, and flat
logarithmic versus curved bivariate connections. All results in this module (in namespace
`PaperLib.RepresentationTheory.Character`) are established under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

Inside `PaperLib.RepresentationTheory.Character`:

* `PicardAtiyahExtension`, `PicardAtiyahExtension.liftKernel`, `IsTwistedConnection`,
  `IsConnection`, `PicardAtiyahExtension.curvature`, `IsFlatConnection`: Picard--Atiyah
  extensions, twisted and untwisted connection splittings, curvature `2`-forms, and flatness.
* `SplitAtiyah`, `SplitAtiyah.picardAtiyahExtension`, `SplitAtiyah.toEnd`,
  `SplitAtiyah.differentialOperatorsOneLinearEquiv`, `SplitAtiyah.differentialOperatorsOneLieEquiv`,
  `SplitAtiyah.differentialOperatorsOneLieRinehartHom`, `SplitAtiyah.connectionEquivForm`,
  `SplitAtiyah.logForm`, `SplitAtiyah.bivariateCurvedForm`: split Atiyah algebroid, first-order
  Grothendieck operators, connection-form bijection, and flat vs. curved connections.

## Main results

Inside `PaperLib.RepresentationTheory.Character`:

* `PicardAtiyahExtension.anchor_eq_comp_σ`, `PicardAtiyahExtension.anchor_ι`,
  `isConnection_iff_isTwistedConnection_one`, `isFlatConnection_iff_forall_lie`: anchor factoring,
  characterization of untwisted connections as `1`-twisted splittings, and flatness criterion.
* `SplitAtiyah.lie_mem_differentialOperators_one`, `SplitAtiyah.toEnd_injective`,
  `SplitAtiyah.range_toEnd_eq_differentialOperators_one`,
  `SplitAtiyah.bijective_differentialOperatorsOneLieRinehartHom`: Lie--Rinehart isomorphism between
  `SplitAtiyah R A` and first-order Grothendieck operators
  `TauCeti.differentialOperators R A A A 1`.
* `SplitAtiyah.curvature_connectionOfForm_apply`,
  `SplitAtiyah.isFlatConnection_connectionOfForm_iff`, `SplitAtiyah.isFlatConnection_logForm`,
  `SplitAtiyah.curvature_bivariateCurvedForm_pderiv`,
  `SplitAtiyah.not_isFlatConnection_bivariateCurvedForm`,
  `SplitAtiyah.exists_flat_and_nonflat_connections`: Cartan curvature formula, flatness of
  logarithmic `1`-forms, and non-flat bivariate polynomial examples.

## References

* [G. S. Rinehart, *Differential forms on general commutative algebras*][rinehart_1963] (1963),
  Transactions of the American Mathematical Society 108(2), 195-222,
  doi:10.1090/s0002-9947-1963-0154906-3.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des schémas
  et des morphismes de schémas (Quatrième partie)* (1967), Publications Mathématiques de l'IHÉS 32,
  5-361, §16.8 (Opérateurs différentiels), doi:10.1007/bf02732123, MR238860, Zbl 0153.22301.

## Tags

Lie--Rinehart algebra, Picard--Atiyah extension, twisted connection, curvature,
Grothendieck differential operator
-/

public section

namespace PaperLib.RepresentationTheory.Character

open scoped LieRinehartAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Picard--Atiyah extensions, connections, and curvature -/

/-- A Picard--Atiyah extension of an `(A, R)`-Lie--Rinehart algebra `L` by `A`: a short exact
sequence `0 → A → E → L → 0` with injective `ι : A →ₗ[A] E` of zero anchor, surjective
`σ : E →ₗ⁅AlgHom.id R A⁆ L`, `ker σ = range ι`, and `⁅e, ι a⁆ = ι (anchor R A E e a)`. -/
@[ext]
structure PicardAtiyahExtension (R A E L : Type*)
    [CommRing R] [CommRing A] [Algebra R A]
    [LieRing E] [Module A E] [LieRingModule E A] [LieRinehartRing A E] [LieAlgebra R E]
    [LieRinehartAlgebra R A E]
    [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
    [LieRinehartAlgebra R A L] where
  /-- The `A`-linear inclusion `A →ₗ[A] E` of the abelian kernel. -/
  ι : A →ₗ[A] E
  /-- The `(A, R)`-Lie--Rinehart projection `E →ₗ⁅AlgHom.id R A⁆ L` over `AlgHom.id R A`. -/
  σ : E →ₗ⁅AlgHom.id R A⁆ L
  /-- Injectivity of the kernel inclusion `ι`. -/
  ι_injective : Function.Injective ι
  /-- Surjectivity of the anchor-preserving projection `σ`. -/
  σ_surjective : Function.Surjective σ
  /-- Exactness at `E`: `σ e = 0` if and only if `e` lies in the range of `ι`. -/
  exact : ∀ e : E, σ e = 0 ↔ e ∈ Set.range ι
  /-- Atiyah bracket law `⁅e, ι a⁆ = ι (anchor R A E e a)`. -/
  lie_ι : ∀ (e : E) (a : A), ⁅e, ι a⁆ = ι (LieRinehartAlgebra.anchor R A E e a)

section PicardAtiyah

variable {R A E L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing E] [Module A E] [LieRingModule E A] [LieRinehartRing A E] [LieAlgebra R E]
  [LieRinehartAlgebra R A E]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

namespace PicardAtiyahExtension

/-- Exactness annihilation law `ext.σ (ext.ι a) = 0`. -/
@[simp, grind =]
theorem σ_ι (ext : PicardAtiyahExtension R A E L) (a : A) : ext.σ (ext.ι a) = 0 :=
  (ext.exact (ext.ι a)).mpr ⟨a, rfl⟩

/-- Injectivity equivalence for `ext.ι`. -/
@[simp, grind =]
theorem ι_inj (ext : PicardAtiyahExtension R A E L) {a b : A} : ext.ι a = ext.ι b ↔ a = b :=
  ext.ι_injective.eq_iff

/-- Skew-symmetric Atiyah bracket law `⁅ι a, e⁆ = -ι (anchor R A E e a)`. -/
theorem ι_lie (ext : PicardAtiyahExtension R A E L) (a : A) (e : E) :
    ⁅ext.ι a, e⁆ = -ext.ι (LieRinehartAlgebra.anchor R A E e a) := by
  rw [← lie_skew, ext.lie_ι]

/-- In a Picard--Atiyah extension, the anchor of `E` factors through `σ` and the anchor of `L`. -/
theorem anchor_eq_comp_σ (ext : PicardAtiyahExtension R A E L) (e : E) :
    LieRinehartAlgebra.anchor R A E e = LieRinehartAlgebra.anchor R A L (ext.σ e) := by
  ext a
  change ⁅e, a⁆ = ⁅ext.σ e, a⁆
  simpa using ext.σ.apply_lie a e

/-- Vanishing of the anchor of `E` on the image of `ι`. -/
@[simp, grind =]
theorem anchor_ι (ext : PicardAtiyahExtension R A E L) (a : A) :
    LieRinehartAlgebra.anchor R A E (ext.ι a) = 0 := by
  rw [ext.anchor_eq_comp_σ, ext.σ_ι, map_zero]

/-- The image `ι(A)` in a Picard--Atiyah extension is an abelian Lie subring: `⁅ι a, ι b⁆ = 0`. -/
@[simp, grind =]
theorem lie_ι_ι (ext : PicardAtiyahExtension R A E L) (a b : A) : ⁅ext.ι a, ext.ι b⁆ = 0 := by
  rw [ext.lie_ι, ext.anchor_ι, zero_apply, map_zero]

/-- The unit section `ι 1` commutes with every element of `E`. -/
@[simp, grind =]
theorem lie_ι_one (ext : PicardAtiyahExtension R A E L) (e : E) : ⁅e, ext.ι 1⁆ = 0 := by
  rw [ext.lie_ι, Derivation.map_one_eq_zero, map_zero]

/-- The unique element of `A` mapping via `ext.ι` to an element `e : E` in `ker ext.σ`. -/
noncomputable def liftKernel (ext : PicardAtiyahExtension R A E L) (e : E) (he : ext.σ e = 0) : A :=
  ((ext.exact e).mp he).choose

/-- Defining property of `ext.liftKernel e he`: `ext.ι (ext.liftKernel e he) = e`. -/
@[simp, grind =]
theorem ι_liftKernel (ext : PicardAtiyahExtension R A E L) (e : E) (he : ext.σ e = 0) :
    ext.ι (ext.liftKernel e he) = e :=
  ((ext.exact e).mp he).choose_spec

/-- Characterization of `ext.liftKernel e he = a` via `ext.ι a = e`. -/
theorem liftKernel_eq_iff (ext : PicardAtiyahExtension R A E L) (e : E) (he : ext.σ e = 0)
    (a : A) : ext.liftKernel e he = a ↔ ext.ι a = e :=
  ⟨fun h ↦ h ▸ ext.ι_liftKernel e he, fun h ↦ ext.ι_injective (by rw [ext.ι_liftKernel, h])⟩

end PicardAtiyahExtension

/-- For `lam : R`, `conn : L →ₗ[A] E` is a `lam`-twisted connection splitting of `ext` if
`ext.σ (conn x) = lam • x` for every `x : L`. -/
def IsTwistedConnection (ext : PicardAtiyahExtension R A E L) (lam : R) (conn : L →ₗ[A] E) :
    Prop :=
  ∀ x : L, ext.σ (conn x) = lam • x

/-- Definitional equality for `IsTwistedConnection`. -/
theorem isTwistedConnection_def (ext : PicardAtiyahExtension R A E L) (lam : R)
    (conn : L →ₗ[A] E) :
    IsTwistedConnection ext lam conn = ∀ x : L, ext.σ (conn x) = lam • x := (rfl)

/-- Unfolding equivalence for `IsTwistedConnection`. -/
theorem isTwistedConnection_iff {ext : PicardAtiyahExtension R A E L} {lam : R}
    {conn : L →ₗ[A] E} :
    IsTwistedConnection ext lam conn ↔ ∀ x : L, ext.σ (conn x) = lam • x := Iff.rfl

/-- Applying `ext.σ` to a `lam`-twisted connection splitting yields `lam • x`. -/
theorem IsTwistedConnection.σ_apply {ext : PicardAtiyahExtension R A E L} {lam : R}
    {conn : L →ₗ[A] E} (hconn : IsTwistedConnection ext lam conn) (x : L) :
    ext.σ (conn x) = lam • x := hconn x

/-- The zero map is a `0`-twisted connection splitting on any Picard--Atiyah extension. -/
theorem isTwistedConnection_zero (ext : PicardAtiyahExtension R A E L) :
    IsTwistedConnection ext (0 : R) (0 : L →ₗ[A] E) := fun _ ↦ by
  simp only [LinearMap.zero_apply, map_zero, zero_smul]

/-- Sum of `lam₁`- and `lam₂`-twisted connection splittings is `(lam₁ + lam₂)`-twisted. -/
theorem IsTwistedConnection.add {ext : PicardAtiyahExtension R A E L} {lam₁ lam₂ : R}
    {conn₁ conn₂ : L →ₗ[A] E} (h₁ : IsTwistedConnection ext lam₁ conn₁)
    (h₂ : IsTwistedConnection ext lam₂ conn₂) :
    IsTwistedConnection ext (lam₁ + lam₂) (conn₁ + conn₂) := fun x ↦ by
  simp only [LinearMap.add_apply, map_add, h₁.σ_apply, h₂.σ_apply, add_smul]

/-- Scalar multiple of a `lam`-twisted connection splitting by `r : R` is `(r • lam)`-twisted. -/
theorem IsTwistedConnection.smul {ext : PicardAtiyahExtension R A E L} {lam : R}
    {conn : L →ₗ[A] E} (hconn : IsTwistedConnection ext lam conn) (r : R) :
    IsTwistedConnection ext (r • lam) (r • conn) := fun x ↦ by
  simp only [LinearMap.smul_apply, map_smul, hconn.σ_apply, smul_assoc]

/-- `conn : L →ₗ[A] E` is an untwisted connection splitting of `ext` if `ext.σ (conn x) = x`. -/
def IsConnection (ext : PicardAtiyahExtension R A E L) (conn : L →ₗ[A] E) : Prop :=
  ∀ x : L, ext.σ (conn x) = x

/-- Definitional equality for `IsConnection`. -/
theorem isConnection_def (ext : PicardAtiyahExtension R A E L) (conn : L →ₗ[A] E) :
    IsConnection ext conn = ∀ x : L, ext.σ (conn x) = x := (rfl)

/-- Unfolding equivalence for `IsConnection`. -/
theorem isConnection_iff {ext : PicardAtiyahExtension R A E L} {conn : L →ₗ[A] E} :
    IsConnection ext conn ↔ ∀ x : L, ext.σ (conn x) = x := Iff.rfl

/-- Applying `ext.σ` to an untwisted connection splitting recovers `x`. -/
theorem IsConnection.σ_apply {ext : PicardAtiyahExtension R A E L} {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) (x : L) : ext.σ (conn x) = x := hconn x

/-- An untwisted connection splitting is a `1`-twisted connection splitting. -/
theorem IsConnection.isTwistedConnection_one {ext : PicardAtiyahExtension R A E L}
    {conn : L →ₗ[A] E} (hconn : IsConnection ext conn) :
    IsTwistedConnection ext (1 : R) conn := fun x ↦ by simp only [hconn.σ_apply, one_smul]

/-- An untwisted connection splitting is equivalently a `1`-twisted connection splitting. -/
theorem isConnection_iff_isTwistedConnection_one (ext : PicardAtiyahExtension R A E L)
    (conn : L →ₗ[A] E) : IsConnection ext conn ↔ IsTwistedConnection ext 1 conn := by
  simp only [isConnection_iff, isTwistedConnection_iff, one_smul]

namespace PicardAtiyahExtension

/-- For any untwisted connection `conn` on `ext`, `⁅conn x, conn y⁆ - conn ⁅x, y⁆ ∈ ker ext.σ`. -/
theorem σ_lie_sub_apply_eq_zero (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) (x y : L) : ext.σ (⁅conn x, conn y⁆ - conn ⁅x, y⁆) = 0 := by
  have h : ∀ z, ext.σ.toLieHom (conn z) = z := hconn
  change ext.σ.toLieHom (⁅conn x, conn y⁆ - conn ⁅x, y⁆) = 0
  rw [map_sub, LieHom.map_lie, h, h, h, sub_self]

private lemma curvature_smul_right (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) (a : A) (x y : L) :
    ⁅conn x, conn (a • y)⁆ - conn ⁅x, a • y⁆ = a • (⁅conn x, conn y⁆ - conn ⁅x, y⁆) := by
  have hxa : ⁅conn x, a⁆ = ⁅x, a⁆ := by
    rw [← LieRinehartAlgebra.anchor_apply (R := R), ext.anchor_eq_comp_σ, hconn.σ_apply x,
      LieRinehartAlgebra.anchor_apply]
  simp only [LieRinehartRing.leibniz_smul_right, map_add, map_smul, hxa, smul_sub]
  abel

omit [LieRingModule E A] [LieRinehartRing A E] [LieRingModule L A] [LieRinehartRing A L] in
private lemma curvature_skew_aux (conn : L →ₗ[A] E) (x y : L) :
    ⁅conn x, conn y⁆ - conn ⁅x, y⁆ = -(⁅conn y, conn x⁆ - conn ⁅y, x⁆) := by
  rw [← lie_skew (conn y) (conn x), ← lie_skew y x, map_neg]
  abel

/-- The `A`-bilinear curvature `2`-form `L →ₗ[A] L →ₗ[A] A` of an untwisted connection `conn` on
`ext`, characterized by `ext.ι (ext.curvature hconn x y) = ⁅conn x, conn y⁆ - conn ⁅x, y⁆`. -/
noncomputable def curvature (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) : L →ₗ[A] L →ₗ[A] A :=
  LinearMap.mk₂ A (fun x y ↦ ext.liftKernel (⁅conn x, conn y⁆ - conn ⁅x, y⁆)
    (ext.σ_lie_sub_apply_eq_zero hconn x y))
    (fun x₁ x₂ y ↦ by
      rw [ext.liftKernel_eq_iff, map_add, ext.ι_liftKernel, ext.ι_liftKernel]
      simp only [map_add, add_lie]; abel)
    (fun a x y ↦ by
      rw [ext.liftKernel_eq_iff, map_smul, ext.ι_liftKernel]
      rw [curvature_skew_aux conn (a • x) y, ext.curvature_smul_right hconn a y x,
        curvature_skew_aux conn x y, smul_neg])
    (fun x y₁ y₂ ↦ by
      rw [ext.liftKernel_eq_iff, map_add, ext.ι_liftKernel, ext.ι_liftKernel]
      simp only [map_add, lie_add]; abel)
    (fun a x y ↦ by
      rw [ext.liftKernel_eq_iff, map_smul, ext.ι_liftKernel, ext.curvature_smul_right hconn])

/-- Definitional unfolding of `ext.curvature hconn x y`. -/
theorem curvature_def (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) (x y : L) : ext.curvature hconn x y =
      ext.liftKernel (⁅conn x, conn y⁆ - conn ⁅x, y⁆)
        (ext.σ_lie_sub_apply_eq_zero hconn x y) := (rfl)

/-- Defining identity of the curvature of an untwisted connection `conn`. -/
@[simp, grind =] theorem ι_curvature_apply (ext : PicardAtiyahExtension R A E L)
    {conn : L →ₗ[A] E} (hconn : IsConnection ext conn) (x y : L) :
    ext.ι (ext.curvature hconn x y) = ⁅conn x, conn y⁆ - conn ⁅x, y⁆ :=
  ext.ι_liftKernel _ (ext.σ_lie_sub_apply_eq_zero hconn x y)

/-- Uniqueness characterization of `ext.curvature hconn x y`. -/
theorem curvature_apply_eq_iff (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) (x y : L) (a : A) :
    ext.curvature hconn x y = a ↔ ext.ι a = ⁅conn x, conn y⁆ - conn ⁅x, y⁆ :=
  ext.liftKernel_eq_iff _ (ext.σ_lie_sub_apply_eq_zero hconn x y) a

/-- Skew-symmetry vanishes on the diagonal: `ext.curvature hconn x x = 0`. -/
@[simp, grind =] theorem curvature_self (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) (x : L) : ext.curvature hconn x x = 0 := by
  rw [ext.curvature_apply_eq_iff, map_zero, lie_self, lie_self, map_zero, sub_self]

end PicardAtiyahExtension

/-- An untwisted connection `conn` on `ext` is flat if its curvature `2`-form vanishes. -/
def IsFlatConnection (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) : Prop := ext.curvature hconn = 0

/-- Definitional equality for `IsFlatConnection`. -/
theorem isFlatConnection_def (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) : IsFlatConnection ext hconn = (ext.curvature hconn = 0) :=
  (rfl)

/-- Unfolding equivalence for `IsFlatConnection`. -/
@[simp, grind =] theorem isFlatConnection_iff {ext : PicardAtiyahExtension R A E L}
    {conn : L →ₗ[A] E} {hconn : IsConnection ext conn} :
    IsFlatConnection ext hconn ↔ ext.curvature hconn = 0 := Iff.rfl

/-- An untwisted connection `conn` is flat if and only if `conn` preserves Lie brackets. -/
theorem isFlatConnection_iff_forall_lie (ext : PicardAtiyahExtension R A E L) {conn : L →ₗ[A] E}
    (hconn : IsConnection ext conn) :
    IsFlatConnection ext hconn ↔ ∀ x y : L, ⁅conn x, conn y⁆ = conn ⁅x, y⁆ := by
  rw [IsFlatConnection, LinearMap.ext_iff]
  simp_rw [LinearMap.zero_apply, LinearMap.ext_iff, LinearMap.zero_apply,
    ext.curvature_apply_eq_iff, map_zero, eq_comm (a := (0 : E)), sub_eq_zero]

end PicardAtiyah

/-! ### Standard split Atiyah algebroid and first-order Grothendieck operators -/

/-- The standard split Atiyah algebroid `𝒜₀(A) = Der_R(A, A) × A` of a commutative `R`-algebra `A`,
with anchor `(D, a) ↦ D` and bracket `⁅(D₁, a₁), (D₂, a₂)⁆ = (⁅D₁, D₂⁆, D₁ a₂ - D₂ a₁)`. -/
@[ext]
structure SplitAtiyah (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] where
  /-- The derivation component `D ∈ Der_R(A, A)`. -/
  deriv : Derivation R A A
  /-- The zeroth-order scalar component `a ∈ A`. -/
  scalar : A

namespace SplitAtiyah

section Instances

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Canonical underlying bijection between `SplitAtiyah R A` and `Derivation R A A × A`. -/
def equivProd : SplitAtiyah R A ≃ Derivation R A A × A :=
  ⟨fun x ↦ (x.deriv, x.scalar), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `SplitAtiyah.equivProd`. -/
@[simp, grind =] theorem equivProd_apply (x : SplitAtiyah R A) :
    equivProd R A x = (x.deriv, x.scalar) := (rfl)

/-- Inverse evaluation of `SplitAtiyah.equivProd`. -/
@[simp, grind =] theorem equivProd_symm_apply (p : Derivation R A A × A) :
    (equivProd R A).symm p = ⟨p.1, p.2⟩ := (rfl)

/-- Additive commutative group structure on `SplitAtiyah R A`. -/
instance instAddCommGroup : AddCommGroup (SplitAtiyah R A) := (equivProd R A).addCommGroup

/-- Inhabited instance on `SplitAtiyah R A` with default `0`. -/
instance instInhabited : Inhabited (SplitAtiyah R A) := ⟨0⟩

variable {R A}

/-- The derivation component of `0 : SplitAtiyah R A` is `0`. -/
@[simp, grind =] theorem deriv_zero : (0 : SplitAtiyah R A).deriv = 0 := (rfl)

/-- The scalar component of `0 : SplitAtiyah R A` is `0`. -/
@[simp, grind =] theorem scalar_zero : (0 : SplitAtiyah R A).scalar = 0 := (rfl)

/-- The derivation component of a sum in `SplitAtiyah R A`. -/
@[simp, grind =] theorem deriv_add (x y : SplitAtiyah R A) : (x + y).deriv = x.deriv + y.deriv :=
  (rfl)

/-- The scalar component of a sum in `SplitAtiyah R A`. -/
@[simp, grind =] theorem scalar_add (x y : SplitAtiyah R A) :
    (x + y).scalar = x.scalar + y.scalar := (rfl)

/-- The derivation component of a negation in `SplitAtiyah R A`. -/
@[simp, grind =] theorem deriv_neg (x : SplitAtiyah R A) : (-x).deriv = -x.deriv := (rfl)

/-- The scalar component of a negation in `SplitAtiyah R A`. -/
@[simp, grind =] theorem scalar_neg (x : SplitAtiyah R A) : (-x).scalar = -x.scalar := (rfl)

/-- The derivation component of a difference in `SplitAtiyah R A`. -/
@[simp, grind =] theorem deriv_sub (x y : SplitAtiyah R A) : (x - y).deriv = x.deriv - y.deriv :=
  (rfl)

/-- The scalar component of a difference in `SplitAtiyah R A`. -/
@[simp, grind =] theorem scalar_sub (x y : SplitAtiyah R A) :
    (x - y).scalar = x.scalar - y.scalar := (rfl)

/-- Scalar action of `R` on `SplitAtiyah R A`. -/
instance instSMulR : SMul R (SplitAtiyah R A) := ⟨fun r x ↦ ⟨r • x.deriv, r • x.scalar⟩⟩

/-- Left `A`-module scalar action `a • (D, b) = (a • D, a * b)` on `SplitAtiyah R A`. -/
instance instSMulA : SMul A (SplitAtiyah R A) := ⟨fun a x ↦ ⟨a • x.deriv, a * x.scalar⟩⟩

/-- The derivation component of `r • x` for `r : R` and `x : SplitAtiyah R A`. -/
@[simp, grind =] theorem deriv_smulR (r : R) (x : SplitAtiyah R A) :
    (r • x).deriv = r • x.deriv := (rfl)

/-- The scalar component of `r • x` for `r : R` and `x : SplitAtiyah R A`. -/
@[simp, grind =] theorem scalar_smulR (r : R) (x : SplitAtiyah R A) :
    (r • x).scalar = r • x.scalar := (rfl)

/-- The derivation component of `a • x` for `a : A` and `x : SplitAtiyah R A`. -/
@[simp, grind =] theorem deriv_smul (a : A) (x : SplitAtiyah R A) :
    (a • x).deriv = a • x.deriv := (rfl)

/-- The scalar component of `a • x` for `a : A` and `x : SplitAtiyah R A`. -/
@[simp, grind =] theorem scalar_smul (a : A) (x : SplitAtiyah R A) :
    (a • x).scalar = a * x.scalar := (rfl)

/-- `R`-module structure on `SplitAtiyah R A`. -/
instance instModuleR : Module R (SplitAtiyah R A) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- `A`-module structure on `SplitAtiyah R A`. -/
instance instModuleA : Module A (SplitAtiyah R A) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add, mul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul, add_mul]
  zero_smul _ := by ext <;> simp

/-- Compatible scalar tower `IsScalarTower R A (SplitAtiyah R A)`. -/
instance instIsScalarTower : IsScalarTower R A (SplitAtiyah R A) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [smul_assoc]⟩

/-- Semidirect Atiyah Lie bracket `⁅(D₁, a₁), (D₂, a₂)⁆ = (⁅D₁, D₂⁆, D₁ a₂ - D₂ a₁)`. -/
instance instBracket : Bracket (SplitAtiyah R A) (SplitAtiyah R A) :=
  ⟨fun x y ↦ ⟨⁅x.deriv, y.deriv⁆, x.deriv y.scalar - y.deriv x.scalar⟩⟩

/-- The derivation component of the Lie bracket `⁅x, y⁆` in `SplitAtiyah R A`. -/
@[simp, grind =] theorem deriv_bracket (x y : SplitAtiyah R A) :
    ⁅x, y⁆.deriv = ⁅x.deriv, y.deriv⁆ := (rfl)

/-- The scalar component of the Lie bracket `⁅x, y⁆` in `SplitAtiyah R A`. -/
@[simp, grind =] theorem scalar_bracket (x y : SplitAtiyah R A) :
    ⁅x, y⁆.scalar = x.deriv y.scalar - y.deriv x.scalar := (rfl)

/-- Lie ring structure on `SplitAtiyah R A`. -/
instance instLieRing : LieRing (SplitAtiyah R A) where
  add_lie _ _ _ := by
    ext _
    · simp [add_lie]
    · simp only [scalar_bracket, deriv_add, scalar_add, add_apply, map_add]; abel
  lie_add _ _ _ := by
    ext _
    · simp [lie_add]
    · simp only [scalar_bracket, deriv_add, scalar_add, map_add, add_apply]; abel
  lie_self _ := by ext <;> simp
  leibniz_lie x y z := by
    ext _
    · simp only [deriv_bracket, deriv_add]
      rw [leibniz_lie x.deriv y.deriv z.deriv, add_apply]
    · simp only [scalar_bracket, deriv_bracket, scalar_add, map_sub, Derivation.commutator_apply]
      abel

/-- `R`-Lie algebra structure on `SplitAtiyah R A`. -/
instance instLieAlgebra : LieAlgebra R (SplitAtiyah R A) where
  lie_smul _ _ _ := by
    ext _
    · simp [lie_smul]
    · simp [smul_sub]

/-- Anchor Lie action `(D, a) ↦ D` of `SplitAtiyah R A` on `A`. -/
instance instBracketAction : Bracket (SplitAtiyah R A) A := ⟨fun x a ↦ x.deriv a⟩

/-- Anchor Lie action of `x : SplitAtiyah R A` on `a : A` is `x.deriv a`. -/
@[simp, grind =] theorem lie_apply (x : SplitAtiyah R A) (a : A) : ⁅x, a⁆ = x.deriv a := (rfl)

/-- `LieRingModule` action of `SplitAtiyah R A` on `A` via its derivation component. -/
instance instLieRingModule : LieRingModule (SplitAtiyah R A) A where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie _ _ _ := by simp [Derivation.commutator_apply]

/-- `LieModule R` action of `SplitAtiyah R A` on `A`. -/
instance instLieModule : LieModule R (SplitAtiyah R A) A where
  smul_lie _ _ _ := by simp
  lie_smul r x a := x.deriv.map_smul r a

/-- `LieRinehartRing` structure on `SplitAtiyah R A` over `A`. -/
instance instLieRinehartRing : LieRinehartRing A (SplitAtiyah R A) where
  lie_smul_eq_mul' _ _ _ := by simp
  leibniz_mul_right' _ _ _ := by simp only [lie_apply, Derivation.leibniz, smul_eq_mul]; ring
  leibniz_smul_right' x y a := by
    ext _
    · simp only [deriv_bracket, deriv_smul, deriv_add, lie_apply]
      rw [LieRinehartRing.leibniz_smul_right x.deriv y.deriv a]; simp
    · simp only [scalar_bracket, scalar_smul, deriv_smul, scalar_add, lie_apply,
        Derivation.leibniz, smul_apply, smul_eq_mul]
      ring

/-- `(A, R)`-Lie--Rinehart algebra structure on `SplitAtiyah R A`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra R A (SplitAtiyah R A) where

/-- Anchor of `SplitAtiyah R A` coincides with `x.deriv`. -/
@[simp, grind =] theorem anchor_eq_deriv (x : SplitAtiyah R A) :
    LieRinehartAlgebra.anchor R A (SplitAtiyah R A) x = x.deriv := by ext _; rfl

end Instances

section Extension

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The `A`-linear inclusion `a ↦ (0, a)` of `A` into `SplitAtiyah R A`. -/
def inl : A →ₗ[A] SplitAtiyah R A :=
  ⟨⟨fun a ↦ ⟨0, a⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- The `(A, R)`-Lie--Rinehart projection `(D, a) ↦ D` onto `Derivation R A A`. -/
def fstHom : SplitAtiyah R A →ₗ⁅AlgHom.id R A⁆ Derivation R A A :=
  ⟨⟨⟨⟨fun x ↦ x.deriv, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {R A}

/-- The derivation component of `inl R A a` is `0`. -/
@[simp, grind =] theorem deriv_inl (a : A) : (inl R A a).deriv = 0 := (rfl)

/-- The scalar component of `inl R A a` is `a`. -/
@[simp, grind =] theorem scalar_inl (a : A) : (inl R A a).scalar = a := (rfl)

/-- Application of `fstHom R A` extracts `x.deriv`. -/
@[simp, grind =] theorem fstHom_apply (x : SplitAtiyah R A) : fstHom R A x = x.deriv := (rfl)

/-- Injectivity of `SplitAtiyah.inl`. -/
theorem inl_injective : Function.Injective (inl R A) := fun _ _ h ↦ congrArg SplitAtiyah.scalar h

/-- Surjectivity of `SplitAtiyah.fstHom`. -/
theorem fstHom_surjective : Function.Surjective (fstHom R A) := fun D ↦ ⟨⟨D, 0⟩, rfl⟩

variable (R A) in
/-- The standard Picard--Atiyah extension `0 → A → SplitAtiyah R A → Derivation R A A → 0`. -/
def picardAtiyahExtension : PicardAtiyahExtension R A (SplitAtiyah R A) (Derivation R A A) :=
  ⟨inl R A, fstHom R A, inl_injective, fstHom_surjective,
    fun x ↦ ⟨fun hx ↦ ⟨x.scalar, SplitAtiyah.ext (by simpa using hx.symm) rfl⟩,
      by rintro ⟨a, rfl⟩; rfl⟩,
    fun _ _ ↦ by ext _ <;> simp⟩

/-- The kernel inclusion of `SplitAtiyah.picardAtiyahExtension R A` is `inl R A`. -/
@[simp, grind =] theorem picardAtiyahExtension_ι : (picardAtiyahExtension R A).ι = inl R A := (rfl)

/-- The quotient projection of `SplitAtiyah.picardAtiyahExtension R A` is `fstHom R A`. -/
@[simp, grind =] theorem picardAtiyahExtension_σ :
    (picardAtiyahExtension R A).σ = fstHom R A := (rfl)

/-- The identity scalar section `inl R A 1 = (0, 1)` lies in the Lie center of `SplitAtiyah R A`. -/
@[simp, grind =] theorem lie_ι_one_eq_zero (x : SplitAtiyah R A) : ⁅x, inl R A 1⁆ = 0 :=
  (picardAtiyahExtension R A).lie_ι_one x

end Extension

end SplitAtiyah

section DifferentialOperatorsOne

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private lemma commutator_decomp {P Q : Module.End R A}
    (hP : P ∈ TauCeti.differentialOperators R A A A 1)
    (hQ : Q ∈ TauCeti.differentialOperators R A A A 1) (f : A) :
    ⁅P, Q⁆ f =
      ⁅P.derivationOfMemDifferentialOperatorsOne hP,
        Q.derivationOfMemDifferentialOperatorsOne hQ⁆ f + f * ⁅P, Q⁆ 1 := by
  set δP := P.derivationOfMemDifferentialOperatorsOne hP
  set δQ := Q.derivationOfMemDifferentialOperatorsOne hQ
  have hPe : ∀ g, P g = δP g + g * P 1 := fun g ↦ by simp [δP]
  have hQe : ∀ g, Q g = δQ g + g * Q 1 := fun g ↦ by simp [δQ]
  simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, Derivation.commutator_apply]
  rw [hQe f, hPe (δQ f + f * Q 1), hPe f, hQe (δP f + f * P 1), hQe 1, hPe 1]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero,
    zero_add, one_mul]
  rw [hPe (Q 1), hQe (P 1)]
  ring

/-- First-order Grothendieck differential operators `TauCeti.differentialOperators R A A A 1` are
closed under the endomorphism commutator bracket. -/
theorem SplitAtiyah.lie_mem_differentialOperators_one {P Q : Module.End R A}
    (hP : P ∈ TauCeti.differentialOperators R A A A 1)
    (hQ : Q ∈ TauCeti.differentialOperators R A A A 1) :
    ⁅P, Q⁆ ∈ TauCeti.differentialOperators R A A A 1 :=
  TauCeti.mem_differentialOperators_one_iff.mpr
    ⟨⁅P.derivationOfMemDifferentialOperatorsOne hP, Q.derivationOfMemDifferentialOperatorsOne hQ⁆,
      fun f ↦ by simpa only [smul_eq_mul] using commutator_decomp hP hQ f⟩

private lemma derivationOfMemDifferentialOperatorsOne_lie {P Q : Module.End R A}
    (hP : P ∈ TauCeti.differentialOperators R A A A 1)
    (hQ : Q ∈ TauCeti.differentialOperators R A A A 1) :
    ⁅P, Q⁆.derivationOfMemDifferentialOperatorsOne
        (SplitAtiyah.lie_mem_differentialOperators_one hP hQ) =
      ⁅P.derivationOfMemDifferentialOperatorsOne hP,
        Q.derivationOfMemDifferentialOperatorsOne hQ⁆ := by
  ext f
  rw [LinearMap.derivationOfMemDifferentialOperatorsOne_apply, commutator_decomp hP hQ f,
    smul_eq_mul]
  ring

/-- `LieRing` structure on `TauCeti.differentialOperators R A A A 1` under the commutator
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instLieRingDifferentialOperatorsOne :
    LieRing ↥(TauCeti.differentialOperators R A A A 1) where
  bracket P Q := ⟨⁅P.1, Q.1⁆, SplitAtiyah.lie_mem_differentialOperators_one P.2 Q.2⟩
  add_lie P Q T := Subtype.ext (add_lie P.1 Q.1 T.1)
  lie_add P Q T := Subtype.ext (lie_add P.1 Q.1 T.1)
  lie_self P := Subtype.ext (lie_self P.1)
  leibniz_lie P Q T := Subtype.ext (leibniz_lie P.1 Q.1 T.1)

/-- Coercion of the commutator in `TauCeti.differentialOperators R A A A 1` to `Module.End R A`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
@[scoped simp, scoped grind =]
theorem coe_lie_differentialOperatorsOne
    (P Q : ↥(TauCeti.differentialOperators R A A A 1)) :
    ((⁅P, Q⁆ : ↥(TauCeti.differentialOperators R A A A 1)) : Module.End R A) =
      ⁅(P : Module.End R A), (Q : Module.End R A)⁆ := (rfl)

/-- `R`-Lie algebra structure on `TauCeti.differentialOperators R A A A 1`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instLieAlgebraDifferentialOperatorsOne :
    LieAlgebra R ↥(TauCeti.differentialOperators R A A A 1) :=
  ⟨fun r P Q ↦ Subtype.ext (lie_smul r P.1 Q.1)⟩

/-- Left `A`-action on `TauCeti.differentialOperators R A A A 1` by output multiplication
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instSMulDifferentialOperatorsOne :
    SMul A ↥(TauCeti.differentialOperators R A A A 1) :=
  ⟨fun a D ↦ ⟨a • D.1, TauCeti.smul_mem_differentialOperators a D.2⟩⟩

/-- Coercion of `a • D` in `TauCeti.differentialOperators R A A A 1` to `Module.End R A`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
@[scoped simp, scoped grind =]
theorem coe_smul_differentialOperatorsOne (a : A)
    (D : ↥(TauCeti.differentialOperators R A A A 1)) :
    ((a • D : ↥(TauCeti.differentialOperators R A A A 1)) : Module.End R A) =
      a • (D : Module.End R A) := (rfl)

/-- Left `A`-module structure on `TauCeti.differentialOperators R A A A 1`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instModuleDifferentialOperatorsOne :
    Module A ↥(TauCeti.differentialOperators R A A A 1) :=
  { one_smul := fun D ↦ Subtype.ext (one_smul A D.1)
    smul_zero := fun a ↦ Subtype.ext (smul_zero a)
    mul_smul := fun a b D ↦ Subtype.ext (mul_smul a b D.1)
    zero_smul := fun D ↦ Subtype.ext (zero_smul A D.1)
    smul_add := fun a D E ↦ Subtype.ext (smul_add a D.1 E.1)
    add_smul := fun a b D ↦ Subtype.ext (add_smul a b D.1) }

/-- Scalar tower `IsScalarTower R A ↥(TauCeti.differentialOperators R A A A 1)`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instIsScalarTowerDifferentialOperatorsOne :
    IsScalarTower R A ↥(TauCeti.differentialOperators R A A A 1) :=
  ⟨fun r a D ↦ Subtype.ext (smul_assoc r a D.1)⟩

/-- Anchor action of a first-order differential operator `D` on `A` via `D f - f • D 1`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instBracketDifferentialOperatorsOneAction :
    Bracket ↥(TauCeti.differentialOperators R A A A 1) A :=
  ⟨fun D f ↦ (D.1.derivationOfMemDifferentialOperatorsOne D.2) f⟩

/-- Explicit anchor formula `⁅D, f⁆ = D f - f * D 1` for first-order differential operators
(scoped in `PaperLib.RepresentationTheory.Character`). -/
@[scoped simp, scoped grind =]
theorem differentialOperatorsOne_lie_apply
    (D : ↥(TauCeti.differentialOperators R A A A 1)) (f : A) :
    ⁅D, f⁆ = (D : Module.End R A) f - f * (D : Module.End R A) 1 := by
  change (D.1.derivationOfMemDifferentialOperatorsOne D.2) f = _
  simp [smul_eq_mul]

/-- `LieRingModule` action of `TauCeti.differentialOperators R A A A 1` on `A`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instLieRingModuleDifferentialOperatorsOne :
    LieRingModule ↥(TauCeti.differentialOperators R A A A 1) A where
  add_lie _ _ _ := by
    simp only [differentialOperatorsOne_lie_apply, Submodule.coe_add, LinearMap.add_apply]; ring
  lie_add D f g := map_add (D.1.derivationOfMemDifferentialOperatorsOne D.2) f g
  leibniz_lie D E f := by
    change (D.1.derivationOfMemDifferentialOperatorsOne D.2)
        ((E.1.derivationOfMemDifferentialOperatorsOne E.2) f) =
      (⁅D.1, E.1⁆.derivationOfMemDifferentialOperatorsOne
        (SplitAtiyah.lie_mem_differentialOperators_one D.2 E.2)) f +
      (E.1.derivationOfMemDifferentialOperatorsOne E.2)
        ((D.1.derivationOfMemDifferentialOperatorsOne D.2) f)
    rw [derivationOfMemDifferentialOperatorsOne_lie D.2 E.2]
    simp [Derivation.commutator_apply]

/-- `LieModule R` action of `TauCeti.differentialOperators R A A A 1` on `A`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instLieModuleDifferentialOperatorsOne :
    LieModule R ↥(TauCeti.differentialOperators R A A A 1) A where
  smul_lie _ _ _ := by
    simp only [differentialOperatorsOne_lie_apply, SetLike.val_smul, LinearMap.smul_apply,
      smul_sub, Algebra.mul_smul_comm]
  lie_smul r D a := (D.1.derivationOfMemDifferentialOperatorsOne D.2).map_smul r a

/-- `LieRinehartRing` structure on `TauCeti.differentialOperators R A A A 1` over `A`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instLieRinehartRingDifferentialOperatorsOne :
    LieRinehartRing A ↥(TauCeti.differentialOperators R A A A 1) where
  lie_smul_eq_mul' _ _ _ := by
    simp only [differentialOperatorsOne_lie_apply, coe_smul_differentialOperatorsOne,
      LinearMap.smul_apply, smul_eq_mul]; ring
  leibniz_mul_right' D a b := by
    change (D.1.derivationOfMemDifferentialOperatorsOne D.2) (a * b) =
      a • (D.1.derivationOfMemDifferentialOperatorsOne D.2) b +
        (D.1.derivationOfMemDifferentialOperatorsOne D.2) a * b
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  leibniz_smul_right' D E a := Subtype.ext <| LinearMap.ext fun f ↦ by
    set δD := D.1.derivationOfMemDifferentialOperatorsOne D.2
    have hDeq : ∀ g, D.1 g = δD g + g * D.1 1 := fun g ↦ by simp [δD]
    change ⁅D.1, a • E.1⁆ f = (a • ⁅D.1, E.1⁆) f + ((δD a) • E.1) f
    simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hDeq (a * E.1 f), hDeq (E.1 f)]
    simp only [Derivation.leibniz, smul_eq_mul]
    ring

/-- `(A, R)`-Lie--Rinehart algebra structure on `TauCeti.differentialOperators R A A A 1`
(scoped in `PaperLib.RepresentationTheory.Character`). -/
scoped instance instLieRinehartAlgebraDifferentialOperatorsOne :
    LieRinehartAlgebra R A ↥(TauCeti.differentialOperators R A A A 1) where

end DifferentialOperatorsOne

namespace SplitAtiyah

section FirstOrderOperators

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Canonical `R`-Lie algebra homomorphism `Θ : SplitAtiyah R A →ₗ⁅R⁆ Module.End R A` acting by
`(D, a) ↦ (f ↦ D f + a * f)`. -/
def toEnd : SplitAtiyah R A →ₗ⁅R⁆ Module.End R A where
  toFun x := x.deriv.toLinearMap + Algebra.lsmul R R A x.scalar
  map_add' _ _ := by ext _; simp; abel
  map_smul' _ _ := by ext _; simp [Algebra.smul_def]; ring
  map_lie' {_ _} := by
    ext f
    simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
      Derivation.coeFn_coe, Algebra.lsmul_coe, smul_eq_mul, deriv_bracket, scalar_bracket,
      Derivation.commutator_apply, map_add, Derivation.leibniz]
    ring

/-- Definitional unfolding of `SplitAtiyah.toEnd`. -/
theorem toEnd_def (x : SplitAtiyah R A) :
    toEnd x = x.deriv.toLinearMap + Algebra.lsmul R R A x.scalar := (rfl)

/-- Evaluation formula `toEnd x f = x.deriv f + x.scalar * f`. -/
@[simp, grind =] theorem toEnd_apply (x : SplitAtiyah R A) (f : A) :
    toEnd x f = x.deriv f + x.scalar * f := by simp [toEnd]

/-- Left `A`-module compatibility of `SplitAtiyah.toEnd` with `Algebra.lsmul`. -/
theorem toEnd_smul (a : A) (x : SplitAtiyah R A) :
    toEnd (a • x) = Algebra.lsmul R R A a * toEnd x := by
  ext f
  simp only [toEnd_apply, deriv_smul, scalar_smul, smul_apply, mul_apply_eq_comp,
    Algebra.lsmul_coe, smul_eq_mul]
  ring

/-- `SplitAtiyah.toEnd` sends `inl R A a` to left multiplication `Algebra.lsmul R R A a`. -/
@[simp, grind =] theorem toEnd_inl (a : A) : toEnd (inl R A a) = Algebra.lsmul R R A a := by
  ext _; simp

/-- `SplitAtiyah.toEnd` carries the unit section `inl R A 1` to `LinearMap.id`. -/
theorem toEnd_inl_one : toEnd (inl R A (1 : A)) = LinearMap.id := by
  ext _; simp

/-- Injectivity of `Θ : SplitAtiyah R A →ₗ⁅R⁆ Module.End R A`. -/
theorem toEnd_injective : Function.Injective (toEnd (R := R) (A := A)) := by
  intro x y h
  have h1 : x.scalar = y.scalar := by simpa using LinearMap.congr_fun h 1
  ext f
  · have hf := LinearMap.congr_fun h f
    simp only [toEnd_apply, h1] at hf
    exact add_right_cancel hf
  · exact h1

/-- Every operator `toEnd x` has Grothendieck differential order at most `1`. -/
theorem toEnd_mem_differentialOperators_one (x : SplitAtiyah R A) :
    toEnd x ∈ TauCeti.differentialOperators R A A A 1 :=
  TauCeti.mem_differentialOperators_one_iff.mpr ⟨x.deriv, fun _ ↦ by simp [mul_comm]⟩

/-- The image of `SplitAtiyah.toEnd` in `Module.End R A` is
`TauCeti.differentialOperators R A A A 1`. -/
theorem range_toEnd_eq_differentialOperators_one :
    Set.range (toEnd (R := R) (A := A)) =
      (TauCeti.differentialOperators R A A A 1 : Set (Module.End R A)) := by
  ext P
  simp only [Set.mem_range, SetLike.mem_coe]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ toEnd_mem_differentialOperators_one x, fun hP ↦ ?_⟩
  exact ⟨⟨P.derivationOfMemDifferentialOperatorsOne hP, P 1⟩, by ext _; simp [mul_comm]⟩

variable (R A) in
/-- Left `A`-linear equivalence `SplitAtiyah R A ≃ₗ[A] differentialOperators R A A A 1`. -/
def differentialOperatorsOneLinearEquiv :
    SplitAtiyah R A ≃ₗ[A] ↥(TauCeti.differentialOperators R A A A 1) where
  toFun x := ⟨toEnd x, toEnd_mem_differentialOperators_one x⟩
  invFun P := (equivProd R A).symm (TauCeti.differentialOperatorsOneEquiv R A A P)
  left_inv x := by ext _ <;> simp [mul_comm]
  right_inv P := by apply Subtype.ext; ext _; simp [mul_comm]
  map_add' x y := Subtype.ext (toEnd.map_add x y)
  map_smul' a x := by
    apply Subtype.ext
    ext _
    simp only [RingHom.id_apply, toEnd_apply, deriv_smul, scalar_smul, smul_apply,
      coe_smul_differentialOperatorsOne, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Coercion of `differentialOperatorsOneLinearEquiv R A x` to `Module.End R A` is `toEnd x`. -/
@[simp, grind =] theorem coe_differentialOperatorsOneLinearEquiv (x : SplitAtiyah R A) :
    (differentialOperatorsOneLinearEquiv R A x : Module.End R A) = toEnd x := (rfl)

/-- The underlying pair of `(differentialOperatorsOneLinearEquiv R A).symm P` agrees with
`TauCeti.differentialOperatorsOneEquiv R A A P`. -/
theorem differentialOperatorsOneLinearEquiv_symm_eq
    (P : ↥(TauCeti.differentialOperators R A A A 1)) :
    equivProd R A ((differentialOperatorsOneLinearEquiv R A).symm P) =
      TauCeti.differentialOperatorsOneEquiv R A A P := (rfl)

/-- Derivation component of `(differentialOperatorsOneLinearEquiv R A).symm P`. -/
@[simp, grind =] theorem deriv_differentialOperatorsOneLinearEquiv_symm
    (P : ↥(TauCeti.differentialOperators R A A A 1)) :
    ((differentialOperatorsOneLinearEquiv R A).symm P).deriv =
      (TauCeti.differentialOperatorsOneEquiv R A A P).1 := (rfl)

/-- Scalar component of `(differentialOperatorsOneLinearEquiv R A).symm P`. -/
@[simp, grind =] theorem scalar_differentialOperatorsOneLinearEquiv_symm
    (P : ↥(TauCeti.differentialOperators R A A A 1)) :
    ((differentialOperatorsOneLinearEquiv R A).symm P).scalar =
      (TauCeti.differentialOperatorsOneEquiv R A A P).2 := (rfl)

variable (R A) in
/-- `R`-Lie algebra equivalence `SplitAtiyah R A ≃ₗ⁅R⁆ differentialOperators R A A A 1`. -/
def differentialOperatorsOneLieEquiv :
    SplitAtiyah R A ≃ₗ⁅R⁆ ↥(TauCeti.differentialOperators R A A A 1) where
  toFun := differentialOperatorsOneLinearEquiv R A
  invFun := (differentialOperatorsOneLinearEquiv R A).symm
  map_add' := (differentialOperatorsOneLinearEquiv R A).map_add
  map_smul' r x := (differentialOperatorsOneLinearEquiv R A).restrictScalars R |>.map_smul r x
  map_lie' {x y} := Subtype.ext (toEnd.map_lie (x := x) (y := y))
  left_inv := (differentialOperatorsOneLinearEquiv R A).left_inv
  right_inv := (differentialOperatorsOneLinearEquiv R A).right_inv

/-- Coercion of `differentialOperatorsOneLieEquiv R A x` to `Module.End R A` is `toEnd x`. -/
@[simp, grind =] theorem coe_differentialOperatorsOneLieEquiv (x : SplitAtiyah R A) :
    (differentialOperatorsOneLieEquiv R A x : Module.End R A) = toEnd x := (rfl)

/-- Inverse of `differentialOperatorsOneLieEquiv R A` agrees with the linear inverse. -/
@[simp, grind =] theorem differentialOperatorsOneLieEquiv_symm_apply
    (P : ↥(TauCeti.differentialOperators R A A A 1)) :
    (differentialOperatorsOneLieEquiv R A).symm P =
      (differentialOperatorsOneLinearEquiv R A).symm P := (rfl)

/-- Under `differentialOperatorsOneLieEquiv`, `inl R A 1` maps to `LinearMap.id`. -/
theorem differentialOperatorsOneLieEquiv_inl_one :
    (differentialOperatorsOneLieEquiv R A (inl R A 1) : Module.End R A) = LinearMap.id := by
  rw [coe_differentialOperatorsOneLieEquiv, toEnd_inl_one]

variable (R A) in
/-- `(A, R)`-Lie--Rinehart isomorphism onto `TauCeti.differentialOperators R A A A 1`. -/
def differentialOperatorsOneLieRinehartHom :
    SplitAtiyah R A →ₗ⁅AlgHom.id R A⁆ ↥(TauCeti.differentialOperators R A A A 1) where
  toLieHom := (differentialOperatorsOneLieEquiv R A).toLieHom
  map_smul_apply' a x := (differentialOperatorsOneLinearEquiv R A).map_smul a x
  apply_lie' a x := by
    change x.deriv a = ⁅differentialOperatorsOneLinearEquiv R A x, a⁆
    simp [mul_comm]

/-- Application of `differentialOperatorsOneLieRinehartHom R A` agrees with
`differentialOperatorsOneLieEquiv R A`. -/
@[simp, grind =] theorem differentialOperatorsOneLieRinehartHom_apply (x : SplitAtiyah R A) :
    differentialOperatorsOneLieRinehartHom R A x = differentialOperatorsOneLieEquiv R A x := (rfl)

/-- Bijectivity of `differentialOperatorsOneLieRinehartHom`. -/
theorem bijective_differentialOperatorsOneLieRinehartHom :
    Function.Bijective (differentialOperatorsOneLieRinehartHom R A) :=
  (differentialOperatorsOneLieEquiv R A).bijective

end FirstOrderOperators

section Connections

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Untwisted connection `D ↦ (D, ω D)` on `SplitAtiyah R A` associated to `ω`. -/
def connectionOfForm (ω : Derivation R A A →ₗ[A] A) : Derivation R A A →ₗ[A] SplitAtiyah R A :=
  ⟨⟨fun D ↦ ⟨D, ω D⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- The derivation component of `connectionOfForm ω D` is `D`. -/
@[simp, grind =] theorem deriv_connectionOfForm (ω : Derivation R A A →ₗ[A] A)
    (D : Derivation R A A) : (connectionOfForm ω D).deriv = D := (rfl)

/-- The scalar component of `connectionOfForm ω D` is `ω D`. -/
@[simp, grind =] theorem scalar_connectionOfForm (ω : Derivation R A A →ₗ[A] A)
    (D : Derivation R A A) : (connectionOfForm ω D).scalar = ω D := (rfl)

/-- Every `connectionOfForm ω` is an untwisted connection on `picardAtiyahExtension R A`. -/
theorem isConnection_connectionOfForm (ω : Derivation R A A →ₗ[A] A) :
    IsConnection (picardAtiyahExtension R A) (connectionOfForm ω) := fun _ ↦ rfl

/-- The `A`-linear `1`-form `D ↦ (conn D).scalar` extracted from `conn`. -/
def formOfConnection (conn : Derivation R A A →ₗ[A] SplitAtiyah R A) : Derivation R A A →ₗ[A] A :=
  ⟨⟨fun D ↦ (conn D).scalar, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

/-- Evaluation of `formOfConnection conn` on `D` is `(conn D).scalar`. -/
@[simp, grind =] theorem formOfConnection_apply (conn : Derivation R A A →ₗ[A] SplitAtiyah R A)
    (D : Derivation R A A) : formOfConnection conn D = (conn D).scalar := (rfl)

/-- Extracting the `1`-form of `connectionOfForm ω` recovers `ω`. -/
@[simp, grind =] theorem formOfConnection_connectionOfForm (ω : Derivation R A A →ₗ[A] A) :
    formOfConnection (connectionOfForm ω) = ω := by ext _; rfl

/-- Reconstructing an untwisted connection from its extracted `1`-form yields the connection. -/
theorem connectionOfForm_formOfConnection {conn : Derivation R A A →ₗ[A] SplitAtiyah R A}
    (hconn : IsConnection (picardAtiyahExtension R A) conn) :
    connectionOfForm (formOfConnection conn) = conn := by
  ext D _
  · have hD : (conn D).deriv = D := hconn D
    simp [hD]
  · rfl

variable (R A) in
/-- Canonical bijection between untwisted connections on `SplitAtiyah R A` and `A`-linear `1`-forms
`Derivation R A A →ₗ[A] A`. -/
def connectionEquivForm :
    {conn : Derivation R A A →ₗ[A] SplitAtiyah R A //
      IsConnection (picardAtiyahExtension R A) conn} ≃ (Derivation R A A →ₗ[A] A) :=
  ⟨fun c ↦ formOfConnection c.1, fun ω ↦ ⟨connectionOfForm ω, isConnection_connectionOfForm ω⟩,
    fun c ↦ Subtype.ext (connectionOfForm_formOfConnection c.2), formOfConnection_connectionOfForm⟩

/-- Forward evaluation of `connectionEquivForm R A` is `formOfConnection`. -/
@[simp, grind =] theorem connectionEquivForm_apply
    (c : {conn : Derivation R A A →ₗ[A] SplitAtiyah R A //
      IsConnection (picardAtiyahExtension R A) conn}) :
    connectionEquivForm R A c = formOfConnection c.1 := (rfl)

/-- Underlying connection of `(connectionEquivForm R A).symm ω` is `connectionOfForm ω`. -/
@[simp, grind =] theorem connectionEquivForm_symm_coe (ω : Derivation R A A →ₗ[A] A) :
    ((connectionEquivForm R A).symm ω).1 = connectionOfForm ω := (rfl)

/-- Explicit Cartan curvature formula
`R_{∇_ω}(D₁, D₂) = D₁(ω(D₂)) - D₂(ω(D₁)) - ω([D₁, D₂])` for `connectionOfForm ω`. -/
@[simp, grind =] theorem curvature_connectionOfForm_apply (ω : Derivation R A A →ₗ[A] A)
    (D₁ D₂ : Derivation R A A) :
    (picardAtiyahExtension R A).curvature (isConnection_connectionOfForm ω) D₁ D₂ =
      D₁ (ω D₂) - D₂ (ω D₁) - ω ⁅D₁, D₂⁆ := by
  rw [(picardAtiyahExtension R A).curvature_apply_eq_iff]
  ext _ <;> simp

/-- Flatness criterion for `connectionOfForm ω` in terms of the Maurer--Cartan differential. -/
theorem isFlatConnection_connectionOfForm_iff (ω : Derivation R A A →ₗ[A] A) :
    IsFlatConnection (picardAtiyahExtension R A) (isConnection_connectionOfForm ω) ↔
      ∀ D₁ D₂ : Derivation R A A, D₁ (ω D₂) - D₂ (ω D₁) = ω ⁅D₁, D₂⁆ := by
  rw [isFlatConnection_iff, LinearMap.ext_iff]
  simp_rw [LinearMap.zero_apply, LinearMap.ext_iff, LinearMap.zero_apply,
    curvature_connectionOfForm_apply, sub_eq_zero]

/-- The `lam`-scaled logarithmic `1`-form `ω_{lam, u}(D) = lam • (u⁻¹ * D u)` for `u : Aˣ`. -/
def logForm (lam : R) (u : Aˣ) : Derivation R A A →ₗ[A] A :=
  ⟨⟨fun D ↦ lam • ((↑u⁻¹ : A) * D u), fun _ _ ↦ by simp [mul_add, smul_add]⟩,
    fun _ _ ↦ by simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]; ring⟩

/-- Evaluation of `logForm lam u` on a derivation `D`. -/
@[simp, grind =] theorem logForm_apply (lam : R) (u : Aˣ) (D : Derivation R A A) :
    logForm lam u D = lam • ((↑u⁻¹ : A) * D u) := (rfl)

/-- For every unit `u : Aˣ` and scalar `lam : R`, `connectionOfForm (logForm lam u)` is flat. -/
theorem isFlatConnection_logForm (lam : R) (u : Aˣ) :
    IsFlatConnection (picardAtiyahExtension R A)
      (isConnection_connectionOfForm (logForm lam u)) := by
  rw [isFlatConnection_connectionOfForm_iff]
  intro D₁ D₂
  let _ := u.invertible
  have hinv : ∀ D : Derivation R A A, D (↑u⁻¹ : A) = -(↑u⁻¹ : A) ^ 2 • D u :=
    fun D ↦ by simpa [invOf_eq_right_inv u.mul_inv] using D.leibniz_invOf (u : A)
  simp only [logForm_apply]
  rw [D₁.map_smul, D₂.map_smul]
  simp only [Derivation.leibniz, Derivation.commutator_apply, hinv, smul_eq_mul,
    mul_sub, Algebra.smul_def]
  ring

end Connections

section BivariateWitness

variable (R : Type*) [CommRing R]

/-- The bivariate `1`-form `ω(D) = X₀ * D(X₁)` on `MvPolynomial (Fin 2) R`. -/
noncomputable def bivariateCurvedForm :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) →ₗ[MvPolynomial (Fin 2) R]
      MvPolynomial (Fin 2) R :=
  ⟨⟨fun D ↦ MvPolynomial.X 0 * D (MvPolynomial.X 1), fun _ _ ↦ by simp [mul_add]⟩,
    fun _ _ ↦ by simp [mul_left_comm]⟩

/-- Evaluation of `bivariateCurvedForm R` on a derivation `D`. -/
@[simp, grind =] theorem bivariateCurvedForm_apply
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)) :
    bivariateCurvedForm R D = MvPolynomial.X 0 * D (MvPolynomial.X 1) := (rfl)

/-- On `MvPolynomial (Fin 2) R`, `bivariateCurvedForm R` has curvature `1` at `(∂_{X₀}, ∂_{X₁})`. -/
theorem curvature_bivariateCurvedForm_pderiv :
    (picardAtiyahExtension R (MvPolynomial (Fin 2) R)).curvature
      (isConnection_connectionOfForm (bivariateCurvedForm R))
      (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.pderiv (1 : Fin 2)) = 1 := by
  rw [curvature_connectionOfForm_apply]
  have hcomm : ⁅MvPolynomial.pderiv (R := R) (0 : Fin 2),
      MvPolynomial.pderiv (R := R) (1 : Fin 2)⁆ = 0 := Derivation.ext fun _ ↦ by
    rw [Derivation.commutator_apply, zero_apply, MvPolynomial.pderiv_comm, sub_self]
  have h01 : MvPolynomial.pderiv (R := R) (0 : Fin 2) (MvPolynomial.X 1) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide)
  simp only [bivariateCurvedForm_apply, hcomm, map_zero, sub_zero, h01,
    MvPolynomial.pderiv_X_self, mul_one, mul_zero]

/-- Over a nontrivial ring `R`, `connectionOfForm (bivariateCurvedForm R)` is not flat. -/
theorem not_isFlatConnection_bivariateCurvedForm [Nontrivial R] :
    ¬ IsFlatConnection (picardAtiyahExtension R (MvPolynomial (Fin 2) R))
      (isConnection_connectionOfForm (bivariateCurvedForm R)) := by
  rw [isFlatConnection_iff]
  intro hflat
  have heval :
      (picardAtiyahExtension R (MvPolynomial (Fin 2) R)).curvature
        (isConnection_connectionOfForm (bivariateCurvedForm R))
        (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.pderiv (1 : Fin 2)) = 0 := by
    simp [hflat]
  rw [curvature_bivariateCurvedForm_pderiv] at heval
  exact one_ne_zero heval

/-- Positive and negative `[Nontrivial R]` separation theorem for `IsFlatConnection`. -/
theorem exists_flat_and_nonflat_connections [Nontrivial R] :
    (∃ ω, IsFlatConnection (picardAtiyahExtension R (MvPolynomial (Fin 2) R))
      (isConnection_connectionOfForm ω)) ∧
    (∃ ω, ¬ IsFlatConnection (picardAtiyahExtension R (MvPolynomial (Fin 2) R))
      (isConnection_connectionOfForm ω)) :=
  ⟨⟨logForm 1 1, isFlatConnection_logForm 1 1⟩,
    ⟨bivariateCurvedForm R, not_isFlatConnection_bivariateCurvedForm R⟩⟩

end BivariateWitness

end SplitAtiyah

end PaperLib.RepresentationTheory.Character
