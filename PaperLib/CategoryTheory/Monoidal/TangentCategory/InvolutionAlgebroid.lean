/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.AnchoredBundle

/-!
# Involution Algebroids and Almost-Involution Algebroids in Tangent Categories

This module formalizes **almost-involution algebroids** and **involution algebroids** in a tangent
category `C` (MacAdam's tangent-categorical axiomatization of Lie algebroids via an involution `σ`
on the first prolongation satisfying double linearity, symmetry of the generalized lift, the target
condition, and the Yang–Baxter equation on the second prolongation), their morphisms, categories,
forgetful functors, canonical tangent involution algebroids, and universe-polymorphic non-degenerate
examples in `AddCommGrpCat.{u}`, following Burke–Cockett (2019), Martínez (2007),
de León–Marrero–Martínez (2005), and MacAdam (Ch. 3, §3.5). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.TangentCategory.AlmostInvolutionAlgebroid`: an anchored bundle equipped
  with a first prolongation `prol` and an involution `σ : prol.obj ⟶ prol.obj` satisfying
  `σ_involutive`, `σ_double_linear_one`, `σ_double_linear_two`, `σ_genLift`, and `σ_target`.
* `PaperLib.CategoryTheory.TangentCategory.AlmostInvolutionAlgebroid.leftTwist`,
  `PaperLib.CategoryTheory.TangentCategory.AlmostInvolutionAlgebroid.rightTwist`: the two
  canonical endomorphisms `(σ × c)` and `(id × T σ)` on a second prolongation `P2`.
* `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid`: an almost-involution algebroid
  equipped with a second prolongation `prol₂` satisfying the Yang–Baxter coherence identity
  `yang_baxter`.
* `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.Hom`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.instCategory`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.toAlmostInvolutionAlgebroidFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.toAnchoredBundleFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.toDifferentialBundleFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.totalFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.baseFunctor`: morphisms, category
  structure, and forgetful functors.
* `PaperLib.CategoryTheory.TangentCategory.tangentInvolutionAlgebroid`,
  `PaperLib.CategoryTheory.TangentCategory.tangentInvolutionAlgebroidFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.toTangentInvolutionAlgebroid`:
  canonical tangent involution algebroid on `tangentAnchoredBundle X`, its fully faithful functor,
  and the reflection morphism `A ⟶ tangentInvolutionAlgebroid X`.
* `PaperLib.CategoryTheory.TangentCategory.intTangentInvolutionAlgebroid`: universe-polymorphic
  canonical example on `ULift.{u} ℤ` in `AddCommGrpCat.{u}`.

## Main results

* `PaperLib.CategoryTheory.TangentCategory.AlmostInvolutionAlgebroid.isIso_sigma`,
  `PaperLib.CategoryTheory.TangentCategory.AlmostInvolutionAlgebroid.sigma_fst_anchor`,
  `PaperLib.CategoryTheory.TangentCategory.AlmostInvolutionAlgebroid.sigma_fst_proj`:
  invertibility of `σ` and anchor/projection compatibility of `σ ≫ prol.fst`.
* `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.yang_baxter_eq`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.leftTwist_involutive`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.rightTwist_involutive`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.Hom.map_leftTwist`,
  `PaperLib.CategoryTheory.TangentCategory.InvolutionAlgebroid.Hom.map_rightTwist`: Yang–Baxter
  identity, involutivity of `leftTwist` and `rightTwist`, and functoriality under morphisms.
* `PaperLib.CategoryTheory.TangentCategory.tangentInvolutionAlgebroid_leftTwist`,
  `PaperLib.CategoryTheory.TangentCategory.tangentInvolutionAlgebroid_rightTwist`: identification of
  the twists of `tangentInvolutionAlgebroid X` with `c.app (T.obj X)` and `T.map (c.app X)`.
* `PaperLib.CategoryTheory.TangentCategory.intTangentInvolutionAlgebroid_sigma_ne_id`,
  `PaperLib.CategoryTheory.TangentCategory.intTangentInvolutionAlgebroid_nontrivial`,
  `PaperLib.CategoryTheory.TangentCategory.not_sigma_target_id_intTangentAnchoredBundle`:
  universe-polymorphic non-degeneracy and target-axiom sharpness results in `AddCommGrpCat.{u}`.

## References

* M. Burke and J. R. B. Cockett, *Involution algebroids: a generalisation of Lie algebroids for
  tangent categories*, arXiv:1904.06594 (2019), doi:10.48550/arXiv.1904.06594.
* E. Martínez, *Lie algebroids in classical mechanics and optimal control*, SIGMA **3** (2007),
  050, doi:10.3842/SIGMA.2007.050.
* M. de León, J. C. Marrero, and E. Martínez, *Lagrangian submanifolds and dynamics on Lie
  algebroids*, J. Phys. A **38** (2005), R241–R308, doi:10.1088/0305-4470/38/24/R01.
* B. MacAdam, *Vector Bundles in Tangent Categories* (Ch. 3, §3.5: involution algebroids).

## Tags

tangent category, involution algebroid, almost-involution algebroid, Lie algebroid, prolongation,
Yang–Baxter equation
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.TangentCategory

namespace PaperLib.CategoryTheory.TangentCategory

section AlmostInvolutionAlgebroidSection

/-- An *almost-involution algebroid* in a tangent category `C` is an anchored bundle
`toAnchoredBundle` equipped with a chosen first prolongation `prol` and an endomorphism
`σ : prol.obj ⟶ prol.obj` satisfying involutivity, double linearity with respect to `liftOne` and
`liftTwo`, symmetry of the generalized lift `genLift`, and the anchor target condition. -/
structure AlmostInvolutionAlgebroid (C : Type u) [Category.{v} C] [TangentCategory C] :
    Type max u v extends AnchoredBundle C where
  /-- The chosen first prolongation of `toAnchoredBundle`. -/
  prol : FirstProlongation toAnchoredBundle
  /-- The canonical involution morphism `prol.obj ⟶ prol.obj`. -/
  σ : prol.obj ⟶ prol.obj
  /-- Involutivity: `σ ≫ σ = 𝟙 prol.obj`. -/
  σ_involutive : σ ≫ σ = 𝟙 prol.obj
  /-- Double linearity (first direction): `σ` is a lift morphism from `(prol.obj, prol.liftOne)`
  to `(prol.obj, prol.liftTwo)`. -/
  σ_double_linear_one : prol.liftOne ≫ T.map σ = σ ≫ prol.liftTwo
  /-- Double linearity (second direction): `σ` is a lift morphism from `(prol.obj, prol.liftTwo)`
  to `(prol.obj, prol.liftOne)`. -/
  σ_double_linear_two : prol.liftTwo ≫ T.map σ = σ ≫ prol.liftOne
  /-- Symmetry of the generalized lift: `prol.genLift ≫ σ = prol.genLift`. -/
  σ_genLift : prol.genLift ≫ σ = prol.genLift
  /-- Target condition: `σ` intertwines `prol.snd ≫ T.map anchor` with `c.app base`. -/
  σ_target : σ ≫ prol.snd ≫ T.map anchor = prol.snd ≫ T.map anchor ≫ c.app base

namespace AlmostInvolutionAlgebroid

variable {C : Type u} [Category.{v} C] [TangentCategory C]

attribute [reassoc (attr := simp)] σ_involutive σ_genLift
attribute [reassoc] σ_double_linear_one σ_double_linear_two σ_target

/-- `A.σ` is an isomorphism with inverse `A.σ`. -/
theorem isIso_sigma (A : AlmostInvolutionAlgebroid C) : IsIso A.σ :=
  ⟨⟨A.σ, A.σ_involutive, A.σ_involutive⟩⟩

/-- Compatibility of `A.σ ≫ A.prol.fst` and `A.prol.snd ≫ p.app A.total` with `A.anchor`. -/
@[reassoc]
theorem sigma_fst_anchor (A : AlmostInvolutionAlgebroid C) :
    A.σ ≫ A.prol.fst ≫ A.anchor = A.prol.snd ≫ p.app A.total ≫ A.anchor := by
  have hp : T.map A.anchor ≫ p.app (T.obj A.base) = p.app A.total ≫ A.anchor := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality A.anchor
  calc
    A.σ ≫ A.prol.fst ≫ A.anchor
      = A.σ ≫ A.prol.snd ≫ T.map A.anchor ≫ T.map (p.app A.base) := by
          rw [← T.map_comp, A.anchor_proj, A.prol.w]
    _ = A.prol.snd ≫ T.map A.anchor ≫ c.app A.base ≫ T.map (p.app A.base) := by
          rw [A.σ_target_assoc]
    _ = A.prol.snd ≫ p.app A.total ≫ A.anchor := by
          rw [c_proj A.base, hp]

/-- Compatibility of `A.σ ≫ A.prol.fst` and `A.prol.snd ≫ p.app A.total` with `A.proj`. -/
@[reassoc]
theorem sigma_fst_proj (A : AlmostInvolutionAlgebroid C) :
    A.σ ≫ A.prol.fst ≫ A.proj = A.prol.snd ≫ p.app A.total ≫ A.proj := by
  have h := congrArg (· ≫ p.app A.base) A.sigma_fst_anchor
  simpa only [Category.assoc, A.anchor_proj] using h

section Twists

variable (A : AlmostInvolutionAlgebroid C) (P2 : SecondProlongation A.toAnchoredBundle A.prol)

/-- Left Yang–Baxter twist `(σ × c)` on `P2 : SecondProlongation A.toAnchoredBundle A.prol`. -/
@[expose]
noncomputable def leftTwist : P2.obj ⟶ P2.obj :=
  P2.lift (P2.fst ≫ A.σ) (P2.snd ≫ c.app A.total) (by
    have hc : T.map (T.map A.proj) ≫ c.app A.base = c.app A.total ≫ T.map (T.map A.proj) := by
      simpa only [Functor.comp_map, Functor.comp_obj] using c.naturality A.proj
    rw [Category.assoc, A.σ_target, P2.w_assoc, Category.assoc, hc])

/-- Definitional unfolding of `leftTwist`. -/
theorem leftTwist_def
    (h : (P2.fst ≫ A.σ) ≫ A.prol.snd ≫ T.map A.anchor =
      (P2.snd ≫ c.app A.total) ≫ T.map (T.map A.proj)) :
    leftTwist A P2 = P2.lift (P2.fst ≫ A.σ) (P2.snd ≫ c.app A.total) h :=
  rfl

/-- First projection of `leftTwist`. -/
@[reassoc (attr := simp)]
theorem leftTwist_fst : leftTwist A P2 ≫ P2.fst = P2.fst ≫ A.σ :=
  P2.lift_fst _ _ _

/-- Second projection of `leftTwist`. -/
@[reassoc (attr := simp)]
theorem leftTwist_snd : leftTwist A P2 ≫ P2.snd = P2.snd ≫ c.app A.total :=
  P2.lift_snd _ _ _

/-- Canonical lift `(P2.fst ≫ A.prol.snd, P2.snd)` of `P2` into `T.obj A.prol.obj`. -/
@[expose]
noncomputable def rightTwistPair : P2.obj ⟶ T.obj A.prol.obj :=
  A.prol.preservesPullback_one.lift (P2.fst ≫ A.prol.snd) P2.snd
    (by rw [Category.assoc, P2.w])

/-- Definitional unfolding of `rightTwistPair`. -/
theorem rightTwistPair_def :
    rightTwistPair A P2 =
      A.prol.preservesPullback_one.lift (P2.fst ≫ A.prol.snd) P2.snd
        (by rw [Category.assoc, P2.w]) := rfl

/-- First projection of `rightTwistPair`. -/
@[reassoc (attr := simp)]
theorem rightTwistPair_map_fst :
    rightTwistPair A P2 ≫ T.map A.prol.fst = P2.fst ≫ A.prol.snd :=
  A.prol.preservesPullback_one.lift_fst _ _ _

/-- Second projection of `rightTwistPair`. -/
@[reassoc (attr := simp)]
theorem rightTwistPair_map_snd :
    rightTwistPair A P2 ≫ T.map A.prol.snd = P2.snd :=
  A.prol.preservesPullback_one.lift_snd _ _ _

/-- First component of the right Yang–Baxter twist `(id × T σ)` on `P2`. -/
@[expose]
noncomputable def rightTwistFst : P2.obj ⟶ A.prol.obj :=
  A.prol.lift (P2.fst ≫ A.prol.fst)
    (rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.fst) (by
      have hp : p.app A.total ≫ A.proj = T.map A.proj ≫ p.app A.base := by
        simpa only [Functor.id_map, Functor.id_obj] using (p.naturality A.proj).symm
      calc
        (P2.fst ≫ A.prol.fst) ≫ A.anchor
          = P2.fst ≫ A.prol.snd ≫ T.map A.proj := by rw [Category.assoc, A.prol.w]
        _ = P2.fst ≫ A.prol.snd ≫ T.map A.anchor ≫ T.map (p.app A.base) := by
              rw [← T.map_comp, A.anchor_proj]
        _ = P2.snd ≫ T.map (T.map A.proj) ≫ T.map (p.app A.base) := by
              rw [P2.w_assoc]
        _ = P2.snd ≫ T.map (p.app A.total ≫ A.proj) := by
              rw [← T.map_comp, hp]
        _ = rightTwistPair A P2 ≫ T.map (A.prol.snd ≫ p.app A.total ≫ A.proj) := by
              rw [← rightTwistPair_map_snd A P2, Category.assoc, ← T.map_comp]
        _ = (rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.fst) ≫ T.map A.proj := by
              rw [← A.sigma_fst_proj, T.map_comp, T.map_comp, Category.assoc, Category.assoc])

/-- Definitional unfolding of `rightTwistFst`. -/
theorem rightTwistFst_def
    (h : (P2.fst ≫ A.prol.fst) ≫ A.anchor =
      (rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.fst) ≫ T.map A.proj) :
    rightTwistFst A P2 =
      A.prol.lift (P2.fst ≫ A.prol.fst)
        (rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.fst) h := rfl

/-- First projection of `rightTwistFst`. -/
@[reassoc (attr := simp)]
theorem rightTwistFst_fst :
    rightTwistFst A P2 ≫ A.prol.fst = P2.fst ≫ A.prol.fst :=
  A.prol.lift_fst _ _ _

/-- Second projection of `rightTwistFst`. -/
@[reassoc (attr := simp)]
theorem rightTwistFst_snd :
    rightTwistFst A P2 ≫ A.prol.snd =
      rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.fst :=
  A.prol.lift_snd _ _ _

/-- Second component of the right Yang–Baxter twist `(id × T σ)` on `P2`. -/
@[expose]
noncomputable def rightTwistSnd : P2.obj ⟶ T.obj (T.obj A.total) :=
  rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.snd

/-- Definitional unfolding of `rightTwistSnd`. -/
theorem rightTwistSnd_def :
    rightTwistSnd A P2 = rightTwistPair A P2 ≫ T.map A.σ ≫ T.map A.prol.snd := rfl

/-- Right Yang–Baxter twist `(id × T σ)` on `P2 : SecondProlongation A.toAnchoredBundle A.prol`. -/
@[expose]
noncomputable def rightTwist : P2.obj ⟶ P2.obj :=
  P2.lift (rightTwistFst A P2) (rightTwistSnd A P2) (by
    rw [rightTwistFst_snd_assoc, ← T.map_comp, A.prol.w, T.map_comp, rightTwistSnd_def,
      Category.assoc, Category.assoc])

/-- Definitional unfolding of `rightTwist`. -/
theorem rightTwist_def
    (h : rightTwistFst A P2 ≫ A.prol.snd ≫ T.map A.anchor =
      rightTwistSnd A P2 ≫ T.map (T.map A.proj)) :
    rightTwist A P2 = P2.lift (rightTwistFst A P2) (rightTwistSnd A P2) h :=
  rfl

/-- First projection of `rightTwist`. -/
@[reassoc (attr := simp)]
theorem rightTwist_fst : rightTwist A P2 ≫ P2.fst = rightTwistFst A P2 :=
  P2.lift_fst _ _ _

/-- Second projection of `rightTwist`. -/
@[reassoc (attr := simp)]
theorem rightTwist_snd : rightTwist A P2 ≫ P2.snd = rightTwistSnd A P2 :=
  P2.lift_snd _ _ _

private lemma rightTwistPair_rightTwist :
    rightTwist A P2 ≫ rightTwistPair A P2 = rightTwistPair A P2 ≫ T.map A.σ := by
  apply A.prol.preservesPullback_one.hom_ext
  · simp [rightTwistPair_map_fst]
  · simp [rightTwistSnd_def]

end Twists

/-- A morphism of almost-involution algebroids `A ⟶ B` is an anchored bundle morphism
commuting with the involutions `σ`. -/
structure Hom (A B : AlmostInvolutionAlgebroid C) where
  /-- The underlying anchored bundle morphism `A.toAnchoredBundle ⟶ B.toAnchoredBundle`. -/
  toHom : A.toAnchoredBundle ⟶ B.toAnchoredBundle
  /-- Compatibility of the induced prolongation morphism with `A.σ` and `B.σ`. -/
  σ_comm :
    FirstProlongation.map toHom A.prol B.prol ≫ B.σ =
      A.σ ≫ FirstProlongation.map toHom A.prol B.prol

namespace Hom

attribute [reassoc] σ_comm

/-- The underlying total-space morphism `A.total ⟶ B.total`. -/
abbrev f {A B : AlmostInvolutionAlgebroid C} (φ : Hom A B) : A.total ⟶ B.total := φ.toHom.f

/-- The underlying base morphism `A.base ⟶ B.base`. -/
abbrev baseHom {A B : AlmostInvolutionAlgebroid C} (φ : Hom A B) : A.base ⟶ B.base :=
  φ.toHom.baseHom

/-- Extensionality for `AlmostInvolutionAlgebroid.Hom` via the underlying anchored bundle
morphism. -/
@[ext]
theorem ext_toHom {A B : AlmostInvolutionAlgebroid C} {φ ψ : Hom A B}
    (h : φ.toHom = ψ.toHom) : φ = ψ := by
  cases φ
  cases ψ
  congr 1

/-- Extensionality for `AlmostInvolutionAlgebroid.Hom` via the underlying total-space morphism. -/
theorem ext {A B : AlmostInvolutionAlgebroid C} {φ ψ : Hom A B} (h : φ.f = ψ.f) : φ = ψ :=
  ext_toHom (AnchoredBundle.Hom.ext h)

end Hom

/-- Category structure on `AlmostInvolutionAlgebroid C`. -/
noncomputable instance instCategory : Category.{v} (AlmostInvolutionAlgebroid C) where
  Hom := Hom
  id A : Hom A A :=
    { toHom := (𝟙 A.toAnchoredBundle : A.toAnchoredBundle ⟶ A.toAnchoredBundle)
      σ_comm := by
        rw [FirstProlongation.map_id, Category.id_comp, Category.comp_id] }
  comp {A B D} (φ : Hom A B) (ψ : Hom B D) : Hom A D :=
    { toHom := (φ.toHom ≫ ψ.toHom : A.toAnchoredBundle ⟶ D.toAnchoredBundle)
      σ_comm := by
        rw [FirstProlongation.map_comp φ.toHom ψ.toHom A.prol B.prol D.prol, Category.assoc,
          ψ.σ_comm, φ.σ_comm_assoc] }
  id_comp φ := Hom.ext (Category.id_comp φ.f)
  comp_id φ := Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `AlmostInvolutionAlgebroid C` via total-space maps. -/
@[ext]
theorem ext {A B : AlmostInvolutionAlgebroid C} {φ ψ : A ⟶ B} (h : φ.f = ψ.f) : φ = ψ :=
  Hom.ext h

/-- Definitional unfolding of the identity morphism in `AlmostInvolutionAlgebroid C`. -/
theorem id_def (A : AlmostInvolutionAlgebroid C) :
    (𝟙 A : A ⟶ A) =
      { toHom := (𝟙 A.toAnchoredBundle : A.toAnchoredBundle ⟶ A.toAnchoredBundle)
        σ_comm := (𝟙 A : A ⟶ A).σ_comm } := rfl

/-- Definitional unfolding of composition in `AlmostInvolutionAlgebroid C`. -/
theorem comp_def {A B D : AlmostInvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ : A ⟶ D) =
      { toHom := (φ.toHom ≫ ψ.toHom : A.toAnchoredBundle ⟶ D.toAnchoredBundle)
        σ_comm := (φ ≫ ψ).σ_comm } := rfl

/-- Underlying anchored bundle morphism of `𝟙 A`. -/
@[simp, grind =]
theorem id_toHom (A : AlmostInvolutionAlgebroid C) :
    (𝟙 A : A ⟶ A).toHom = (𝟙 A.toAnchoredBundle : A.toAnchoredBundle ⟶ A.toAnchoredBundle) := rfl

/-- Underlying anchored bundle morphism of `φ ≫ ψ`. -/
@[simp, grind =]
theorem comp_toHom {A B D : AlmostInvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).toHom = (φ.toHom ≫ ψ.toHom : A.toAnchoredBundle ⟶ D.toAnchoredBundle) := rfl

/-- Underlying total-space morphism of `𝟙 A`. -/
@[simp, grind =]
theorem id_f (A : AlmostInvolutionAlgebroid C) : (𝟙 A : A ⟶ A).f = 𝟙 A.total := rfl

/-- Underlying total-space morphism of `φ ≫ ψ`. -/
@[simp, grind =]
theorem comp_f {A B D : AlmostInvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

/-- Underlying base morphism of `𝟙 A`. -/
@[simp, grind =]
theorem id_baseHom (A : AlmostInvolutionAlgebroid C) :
    (𝟙 A : A ⟶ A).baseHom = 𝟙 A.base :=
  AnchoredBundle.id_baseHom A.toAnchoredBundle

/-- Underlying base morphism of `φ ≫ ψ`. -/
@[simp, grind =]
theorem comp_baseHom {A B D : AlmostInvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom :=
  AnchoredBundle.comp_baseHom φ.toHom ψ.toHom

private theorem isIso_of_isIso_toHom {A B : AlmostInvolutionAlgebroid C} (φ : A ⟶ B)
    [IsIso φ.toHom] : IsIso φ := by
  let ψ : B.toAnchoredBundle ⟶ A.toAnchoredBundle := inv φ.toHom
  have h1 : FirstProlongation.map φ.toHom A.prol B.prol ≫
      FirstProlongation.map ψ B.prol A.prol = 𝟙 A.prol.obj := by
    rw [← FirstProlongation.map_comp φ.toHom ψ A.prol B.prol A.prol, IsIso.hom_inv_id,
      FirstProlongation.map_id]
  have h2 : FirstProlongation.map ψ B.prol A.prol ≫
      FirstProlongation.map φ.toHom A.prol B.prol = 𝟙 B.prol.obj := by
    rw [← FirstProlongation.map_comp ψ φ.toHom B.prol A.prol B.prol, IsIso.inv_hom_id,
      FirstProlongation.map_id]
  have hσ : FirstProlongation.map ψ B.prol A.prol ≫ A.σ =
      B.σ ≫ FirstProlongation.map ψ B.prol A.prol := by
    calc
      FirstProlongation.map ψ B.prol A.prol ≫ A.σ
        = FirstProlongation.map ψ B.prol A.prol ≫ A.σ ≫
            FirstProlongation.map φ.toHom A.prol B.prol ≫
            FirstProlongation.map ψ B.prol A.prol := by rw [h1, Category.comp_id]
      _ = (FirstProlongation.map ψ B.prol A.prol ≫
            FirstProlongation.map φ.toHom A.prol B.prol) ≫ B.σ ≫
            FirstProlongation.map ψ B.prol A.prol := by
              rw [← φ.σ_comm_assoc, Category.assoc]
      _ = B.σ ≫ FirstProlongation.map ψ B.prol A.prol := by
            rw [h2, Category.id_comp]
  refine ⟨⟨{ toHom := ψ, σ_comm := hσ }, Hom.ext_toHom (IsIso.hom_inv_id φ.toHom),
    Hom.ext_toHom (IsIso.inv_hom_id φ.toHom)⟩⟩

variable (C) in
/-- The forgetful functor `AlmostInvolutionAlgebroid C ⥤ AnchoredBundle C`. -/
@[expose]
noncomputable def toAnchoredBundleFunctor :
    AlmostInvolutionAlgebroid C ⥤ AnchoredBundle C where
  obj A := A.toAnchoredBundle
  map φ := φ.toHom

/-- Definitional unfolding of `AlmostInvolutionAlgebroid.toAnchoredBundleFunctor`. -/
theorem toAnchoredBundleFunctor_def :
    toAnchoredBundleFunctor C =
      { obj := fun A ↦ A.toAnchoredBundle, map := fun φ ↦ φ.toHom } := rfl

/-- Object action of `AlmostInvolutionAlgebroid.toAnchoredBundleFunctor`. -/
@[simp]
theorem toAnchoredBundleFunctor_obj (A : AlmostInvolutionAlgebroid C) :
    (toAnchoredBundleFunctor C).obj A = A.toAnchoredBundle := rfl

/-- Morphism action of `AlmostInvolutionAlgebroid.toAnchoredBundleFunctor`. -/
@[simp]
theorem toAnchoredBundleFunctor_map {A B : AlmostInvolutionAlgebroid C} (φ : A ⟶ B) :
    (toAnchoredBundleFunctor C).map φ = φ.toHom := rfl

instance instFaithfulToAnchoredBundleFunctor : (toAnchoredBundleFunctor C).Faithful where
  map_injective h := Hom.ext_toHom h

instance instReflectsIsomorphismsToAnchoredBundleFunctor :
    (toAnchoredBundleFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.toHom := h
    isIso_of_isIso_toHom φ

end AlmostInvolutionAlgebroid

end AlmostInvolutionAlgebroidSection

section InvolutionAlgebroidSection

/-- An *involution algebroid* in a tangent category `C` is an almost-involution algebroid equipped
with a chosen second prolongation `prol₂` satisfying the Yang–Baxter equation. -/
structure InvolutionAlgebroid (C : Type u) [Category.{v} C] [TangentCategory C] :
    Type max u v extends AlmostInvolutionAlgebroid C where
  /-- The chosen second prolongation over `toAnchoredBundle` and `prol`. -/
  prol₂ : SecondProlongation toAnchoredBundle prol
  /-- The Yang–Baxter coherence identity `(σ × c) ≫ (id × T σ) ≫ (σ × c) =
  (id × T σ) ≫ (σ × c) ≫ (id × T σ)` on `prol₂.obj`. -/
  yang_baxter :
    AlmostInvolutionAlgebroid.leftTwist toAlmostInvolutionAlgebroid prol₂ ≫
        AlmostInvolutionAlgebroid.rightTwist toAlmostInvolutionAlgebroid prol₂ ≫
        AlmostInvolutionAlgebroid.leftTwist toAlmostInvolutionAlgebroid prol₂ =
      AlmostInvolutionAlgebroid.rightTwist toAlmostInvolutionAlgebroid prol₂ ≫
        AlmostInvolutionAlgebroid.leftTwist toAlmostInvolutionAlgebroid prol₂ ≫
        AlmostInvolutionAlgebroid.rightTwist toAlmostInvolutionAlgebroid prol₂

namespace InvolutionAlgebroid

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- Left Yang–Baxter twist `(σ × c)` on `A.prol₂.obj` for `A : InvolutionAlgebroid C`. -/
@[expose]
noncomputable def leftTwist (A : InvolutionAlgebroid C) : A.prol₂.obj ⟶ A.prol₂.obj :=
  AlmostInvolutionAlgebroid.leftTwist A.toAlmostInvolutionAlgebroid A.prol₂

/-- Definitional unfolding of `InvolutionAlgebroid.leftTwist`. -/
theorem leftTwist_def (A : InvolutionAlgebroid C) :
    A.leftTwist = AlmostInvolutionAlgebroid.leftTwist A.toAlmostInvolutionAlgebroid A.prol₂ := rfl

/-- First projection of `InvolutionAlgebroid.leftTwist`. -/
@[reassoc (attr := simp)]
theorem leftTwist_fst (A : InvolutionAlgebroid C) :
    A.leftTwist ≫ A.prol₂.fst = A.prol₂.fst ≫ A.σ :=
  AlmostInvolutionAlgebroid.leftTwist_fst A.toAlmostInvolutionAlgebroid A.prol₂

/-- Second projection of `InvolutionAlgebroid.leftTwist`. -/
@[reassoc (attr := simp)]
theorem leftTwist_snd (A : InvolutionAlgebroid C) :
    A.leftTwist ≫ A.prol₂.snd = A.prol₂.snd ≫ c.app A.total :=
  AlmostInvolutionAlgebroid.leftTwist_snd A.toAlmostInvolutionAlgebroid A.prol₂

/-- Right Yang–Baxter twist `(id × T σ)` on `A.prol₂.obj` for `A : InvolutionAlgebroid C`. -/
@[expose]
noncomputable def rightTwist (A : InvolutionAlgebroid C) : A.prol₂.obj ⟶ A.prol₂.obj :=
  AlmostInvolutionAlgebroid.rightTwist A.toAlmostInvolutionAlgebroid A.prol₂

/-- Definitional unfolding of `InvolutionAlgebroid.rightTwist`. -/
theorem rightTwist_def (A : InvolutionAlgebroid C) :
    A.rightTwist = AlmostInvolutionAlgebroid.rightTwist A.toAlmostInvolutionAlgebroid A.prol₂ := rfl

/-- First projection of `InvolutionAlgebroid.rightTwist`. -/
@[reassoc (attr := simp)]
theorem rightTwist_fst (A : InvolutionAlgebroid C) :
    A.rightTwist ≫ A.prol₂.fst =
      AlmostInvolutionAlgebroid.rightTwistFst A.toAlmostInvolutionAlgebroid A.prol₂ :=
  AlmostInvolutionAlgebroid.rightTwist_fst A.toAlmostInvolutionAlgebroid A.prol₂

/-- Second projection of `InvolutionAlgebroid.rightTwist`. -/
@[reassoc (attr := simp)]
theorem rightTwist_snd (A : InvolutionAlgebroid C) :
    A.rightTwist ≫ A.prol₂.snd =
      AlmostInvolutionAlgebroid.rightTwistSnd A.toAlmostInvolutionAlgebroid A.prol₂ :=
  AlmostInvolutionAlgebroid.rightTwist_snd A.toAlmostInvolutionAlgebroid A.prol₂

/-- Yang–Baxter identity in terms of `A.leftTwist` and `A.rightTwist`. -/
theorem yang_baxter_eq (A : InvolutionAlgebroid C) :
    A.leftTwist ≫ A.rightTwist ≫ A.leftTwist =
      A.rightTwist ≫ A.leftTwist ≫ A.rightTwist :=
  A.yang_baxter

/-- `A.leftTwist` is an involution on `A.prol₂.obj`. -/
@[reassoc (attr := simp)]
theorem leftTwist_involutive (A : InvolutionAlgebroid C) :
    A.leftTwist ≫ A.leftTwist = 𝟙 A.prol₂.obj := by
  apply A.prol₂.hom_ext <;> simp

/-- `A.rightTwist` is an involution on `A.prol₂.obj`. -/
@[reassoc (attr := simp)]
theorem rightTwist_involutive (A : InvolutionAlgebroid C) :
    A.rightTwist ≫ A.rightTwist = 𝟙 A.prol₂.obj := by
  have hpair : A.rightTwist ≫
      AlmostInvolutionAlgebroid.rightTwistPair A.toAlmostInvolutionAlgebroid A.prol₂ =
      AlmostInvolutionAlgebroid.rightTwistPair A.toAlmostInvolutionAlgebroid A.prol₂ ≫
        T.map A.σ :=
    AlmostInvolutionAlgebroid.rightTwistPair_rightTwist A.toAlmostInvolutionAlgebroid A.prol₂
  apply A.prol₂.hom_ext
  · apply A.prol.hom_ext
    · simp [AlmostInvolutionAlgebroid.rightTwistFst_fst]
    · rw [Category.assoc, Category.assoc, rightTwist_fst_assoc,
        AlmostInvolutionAlgebroid.rightTwistFst_snd, ← Category.assoc, hpair, Category.assoc,
        ← T.map_comp_assoc, A.σ_involutive, T.map_id, Category.id_comp,
        AlmostInvolutionAlgebroid.rightTwistPair_map_fst, Category.id_comp]
  · rw [Category.assoc, rightTwist_snd, AlmostInvolutionAlgebroid.rightTwistSnd_def,
      ← Category.assoc, hpair, Category.assoc, ← T.map_comp_assoc, A.σ_involutive, T.map_id,
      Category.id_comp, AlmostInvolutionAlgebroid.rightTwistPair_map_snd, Category.id_comp]

/-- A morphism of involution algebroids `A ⟶ B` is an anchored bundle morphism commuting with
the involutions `σ`. -/
structure Hom (A B : InvolutionAlgebroid C) where
  /-- The underlying anchored bundle morphism `A.toAnchoredBundle ⟶ B.toAnchoredBundle`. -/
  toHom : A.toAnchoredBundle ⟶ B.toAnchoredBundle
  /-- Compatibility of the induced prolongation morphism with `A.σ` and `B.σ`. -/
  σ_comm :
    FirstProlongation.map toHom A.prol B.prol ≫ B.σ =
      A.σ ≫ FirstProlongation.map toHom A.prol B.prol

namespace Hom

attribute [reassoc] σ_comm

/-- The underlying total-space morphism `A.total ⟶ B.total`. -/
abbrev f {A B : InvolutionAlgebroid C} (φ : Hom A B) : A.total ⟶ B.total := φ.toHom.f

/-- The underlying base morphism `A.base ⟶ B.base`. -/
abbrev baseHom {A B : InvolutionAlgebroid C} (φ : Hom A B) : A.base ⟶ B.base :=
  φ.toHom.baseHom

/-- Extensionality for `InvolutionAlgebroid.Hom` via the underlying anchored bundle morphism. -/
theorem ext_toHom {A B : InvolutionAlgebroid C} {φ ψ : Hom A B} (h : φ.toHom = ψ.toHom) :
    φ = ψ := by
  cases φ
  cases ψ
  congr 1

/-- Extensionality for `InvolutionAlgebroid.Hom` via the underlying total-space morphism. -/
@[ext]
theorem ext {A B : InvolutionAlgebroid C} {φ ψ : Hom A B} (h : φ.f = ψ.f) : φ = ψ :=
  ext_toHom (AnchoredBundle.Hom.ext h)

/-- View an `InvolutionAlgebroid.Hom` as an `AlmostInvolutionAlgebroid.Hom`. -/
@[expose]
def toAlmostHom {A B : InvolutionAlgebroid C} (φ : Hom A B) :
    AlmostInvolutionAlgebroid.Hom A.toAlmostInvolutionAlgebroid B.toAlmostInvolutionAlgebroid where
  toHom := φ.toHom
  σ_comm := φ.σ_comm

/-- Definitional unfolding of `InvolutionAlgebroid.Hom.toAlmostHom`. -/
theorem toAlmostHom_def {A B : InvolutionAlgebroid C} (φ : Hom A B) :
    φ.toAlmostHom = { toHom := φ.toHom, σ_comm := φ.σ_comm } := rfl

/-- Underlying anchored bundle morphism of `φ.toAlmostHom`. -/
@[simp]
theorem toAlmostHom_toHom {A B : InvolutionAlgebroid C} (φ : Hom A B) :
    φ.toAlmostHom.toHom = φ.toHom := rfl

end Hom

/-- Category structure on `InvolutionAlgebroid C`. -/
noncomputable instance instCategory : Category.{v} (InvolutionAlgebroid C) where
  Hom := Hom
  id A : Hom A A :=
    { toHom := (𝟙 A.toAnchoredBundle : A.toAnchoredBundle ⟶ A.toAnchoredBundle)
      σ_comm := by
        rw [FirstProlongation.map_id, Category.id_comp, Category.comp_id] }
  comp {A B D} (φ : Hom A B) (ψ : Hom B D) : Hom A D :=
    { toHom := (φ.toHom ≫ ψ.toHom : A.toAnchoredBundle ⟶ D.toAnchoredBundle)
      σ_comm := by
        rw [FirstProlongation.map_comp φ.toHom ψ.toHom A.prol B.prol D.prol, Category.assoc,
          ψ.σ_comm, φ.σ_comm_assoc] }
  id_comp φ := Hom.ext (Category.id_comp φ.f)
  comp_id φ := Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `InvolutionAlgebroid C` via their total-space maps. -/
@[ext]
theorem ext {A B : InvolutionAlgebroid C} {φ ψ : A ⟶ B} (h : φ.f = ψ.f) : φ = ψ :=
  Hom.ext h

/-- Definitional unfolding of the identity morphism in `InvolutionAlgebroid C`. -/
theorem id_def (A : InvolutionAlgebroid C) :
    (𝟙 A : A ⟶ A) =
      { toHom := (𝟙 A.toAnchoredBundle : A.toAnchoredBundle ⟶ A.toAnchoredBundle)
        σ_comm := (𝟙 A : A ⟶ A).σ_comm } := rfl

/-- Definitional unfolding of composition in `InvolutionAlgebroid C`. -/
theorem comp_def {A B D : InvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ : A ⟶ D) =
      { toHom := (φ.toHom ≫ ψ.toHom : A.toAnchoredBundle ⟶ D.toAnchoredBundle)
        σ_comm := (φ ≫ ψ).σ_comm } := rfl

/-- Underlying anchored bundle morphism of `𝟙 A`. -/
@[simp, grind =]
theorem id_toHom (A : InvolutionAlgebroid C) :
    (𝟙 A : A ⟶ A).toHom = (𝟙 A.toAnchoredBundle : A.toAnchoredBundle ⟶ A.toAnchoredBundle) := rfl

/-- Underlying anchored bundle morphism of `φ ≫ ψ`. -/
@[simp, grind =]
theorem comp_toHom {A B D : InvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).toHom = (φ.toHom ≫ ψ.toHom : A.toAnchoredBundle ⟶ D.toAnchoredBundle) := rfl

/-- Underlying total-space morphism of `𝟙 A`. -/
@[simp, grind =]
theorem id_f (A : InvolutionAlgebroid C) : (𝟙 A : A ⟶ A).f = 𝟙 A.total := rfl

/-- Underlying total-space morphism of `φ ≫ ψ`. -/
@[simp, grind =]
theorem comp_f {A B D : InvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

/-- Underlying base morphism of `𝟙 A`. -/
@[simp, grind =]
theorem id_baseHom (A : InvolutionAlgebroid C) :
    (𝟙 A : A ⟶ A).baseHom = 𝟙 A.base :=
  AnchoredBundle.id_baseHom A.toAnchoredBundle

/-- Underlying base morphism of `φ ≫ ψ`. -/
@[simp, grind =]
theorem comp_baseHom {A B D : InvolutionAlgebroid C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom :=
  AnchoredBundle.comp_baseHom φ.toHom ψ.toHom

/-- Every morphism of involution algebroids commutes with `leftTwist`. -/
theorem Hom.map_leftTwist {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    SecondProlongation.map φ.toHom A.prol₂ B.prol₂ ≫ B.leftTwist =
      A.leftTwist ≫ SecondProlongation.map φ.toHom A.prol₂ B.prol₂ := by
  have hcnat : T.map (T.map φ.f) ≫ c.app B.total = c.app A.total ≫ T.map (T.map φ.f) := by
    simpa only [Functor.comp_map, Functor.comp_obj] using c.naturality φ.f
  apply B.prol₂.hom_ext
  · simp [φ.σ_comm]
  · simp [hcnat]

private lemma Hom.map_rightTwistPair {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    SecondProlongation.map φ.toHom A.prol₂ B.prol₂ ≫
      AlmostInvolutionAlgebroid.rightTwistPair B.toAlmostInvolutionAlgebroid B.prol₂ =
      AlmostInvolutionAlgebroid.rightTwistPair A.toAlmostInvolutionAlgebroid A.prol₂ ≫
        T.map (FirstProlongation.map φ.toHom A.prol B.prol) := by
  apply B.prol.preservesPullback_one.hom_ext
  · rw [Category.assoc, AlmostInvolutionAlgebroid.rightTwistPair_map_fst,
      SecondProlongation.map_fst_assoc, FirstProlongation.map_snd, Category.assoc,
      ← T.map_comp, FirstProlongation.map_fst, T.map_comp,
      AlmostInvolutionAlgebroid.rightTwistPair_map_fst_assoc]
  · rw [Category.assoc, AlmostInvolutionAlgebroid.rightTwistPair_map_snd,
      SecondProlongation.map_snd, Category.assoc, ← T.map_comp, FirstProlongation.map_snd,
      T.map_comp, AlmostInvolutionAlgebroid.rightTwistPair_map_snd_assoc]

/-- Every morphism of involution algebroids commutes with `rightTwist`. -/
theorem Hom.map_rightTwist {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    SecondProlongation.map φ.toHom A.prol₂ B.prol₂ ≫ B.rightTwist =
      A.rightTwist ≫ SecondProlongation.map φ.toHom A.prol₂ B.prol₂ := by
  have hpair := Hom.map_rightTwistPair φ
  apply B.prol₂.hom_ext
  · apply B.prol.hom_ext
    · simp [AlmostInvolutionAlgebroid.rightTwistFst_fst]
    · rw [Category.assoc, Category.assoc, rightTwist_fst_assoc,
        AlmostInvolutionAlgebroid.rightTwistFst_snd, ← Category.assoc, hpair,
        Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, φ.σ_comm_assoc,
        FirstProlongation.map_fst, T.map_comp, T.map_comp, Category.assoc,
        SecondProlongation.map_fst_assoc, FirstProlongation.map_snd, rightTwist_fst_assoc,
        AlmostInvolutionAlgebroid.rightTwistFst_snd_assoc]
  · rw [Category.assoc, rightTwist_snd, AlmostInvolutionAlgebroid.rightTwistSnd_def,
      ← Category.assoc, hpair, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp,
      φ.σ_comm_assoc, FirstProlongation.map_snd, T.map_comp, T.map_comp,
      SecondProlongation.map_snd, rightTwist_snd_assoc,
      AlmostInvolutionAlgebroid.rightTwistSnd_def, Category.assoc, Category.assoc]

variable (C) in
/-- The forgetful functor `InvolutionAlgebroid C ⥤ AlmostInvolutionAlgebroid C`. -/
@[expose]
noncomputable def toAlmostInvolutionAlgebroidFunctor :
    InvolutionAlgebroid C ⥤ AlmostInvolutionAlgebroid C where
  obj A := A.toAlmostInvolutionAlgebroid
  map φ := φ.toAlmostHom

/-- Definitional unfolding of `InvolutionAlgebroid.toAlmostInvolutionAlgebroidFunctor`. -/
theorem toAlmostInvolutionAlgebroidFunctor_def :
    toAlmostInvolutionAlgebroidFunctor C =
      { obj := fun A ↦ A.toAlmostInvolutionAlgebroid, map := fun φ ↦ φ.toAlmostHom } := rfl

/-- Object action of `InvolutionAlgebroid.toAlmostInvolutionAlgebroidFunctor`. -/
@[simp]
theorem toAlmostInvolutionAlgebroidFunctor_obj (A : InvolutionAlgebroid C) :
    (toAlmostInvolutionAlgebroidFunctor C).obj A = A.toAlmostInvolutionAlgebroid := rfl

/-- Morphism action of `InvolutionAlgebroid.toAlmostInvolutionAlgebroidFunctor`. -/
@[simp]
theorem toAlmostInvolutionAlgebroidFunctor_map {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    (toAlmostInvolutionAlgebroidFunctor C).map φ = φ.toAlmostHom := rfl

instance instFaithfulToAlmostInvolutionAlgebroidFunctor :
    (toAlmostInvolutionAlgebroidFunctor C).Faithful where
  map_injective h := Hom.ext_toHom (congrArg AlmostInvolutionAlgebroid.Hom.toHom h)

instance instFullToAlmostInvolutionAlgebroidFunctor :
    (toAlmostInvolutionAlgebroidFunctor C).Full where
  map_surjective ψ := ⟨{ toHom := ψ.toHom, σ_comm := ψ.σ_comm }, rfl⟩

instance instReflectsIsomorphismsToAlmostInvolutionAlgebroidFunctor :
    (toAlmostInvolutionAlgebroidFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso ((toAlmostInvolutionAlgebroidFunctor C).map φ) := h
    let ψ := inv ((toAlmostInvolutionAlgebroidFunctor C).map φ)
    ⟨⟨{ toHom := ψ.toHom, σ_comm := ψ.σ_comm },
      Hom.ext_toHom (congrArg AlmostInvolutionAlgebroid.Hom.toHom
        (IsIso.hom_inv_id ((toAlmostInvolutionAlgebroidFunctor C).map φ))),
      Hom.ext_toHom (congrArg AlmostInvolutionAlgebroid.Hom.toHom
        (IsIso.inv_hom_id ((toAlmostInvolutionAlgebroidFunctor C).map φ)))⟩⟩

variable (C) in
/-- The forgetful functor `InvolutionAlgebroid C ⥤ AnchoredBundle C`. -/
@[expose]
noncomputable def toAnchoredBundleFunctor : InvolutionAlgebroid C ⥤ AnchoredBundle C where
  obj A := A.toAnchoredBundle
  map φ := φ.toHom

/-- Definitional unfolding of `InvolutionAlgebroid.toAnchoredBundleFunctor`. -/
theorem toAnchoredBundleFunctor_def :
    toAnchoredBundleFunctor C =
      { obj := fun A ↦ A.toAnchoredBundle, map := fun φ ↦ φ.toHom } := rfl

/-- Object action of `InvolutionAlgebroid.toAnchoredBundleFunctor`. -/
@[simp]
theorem toAnchoredBundleFunctor_obj (A : InvolutionAlgebroid C) :
    (toAnchoredBundleFunctor C).obj A = A.toAnchoredBundle := rfl

/-- Morphism action of `InvolutionAlgebroid.toAnchoredBundleFunctor`. -/
@[simp]
theorem toAnchoredBundleFunctor_map {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    (toAnchoredBundleFunctor C).map φ = φ.toHom := rfl

/-- Factorization of `toAnchoredBundleFunctor` through `toAlmostInvolutionAlgebroidFunctor`. -/
theorem toAnchoredBundleFunctor_eq_comp :
    toAnchoredBundleFunctor C =
      toAlmostInvolutionAlgebroidFunctor C ⋙
        AlmostInvolutionAlgebroid.toAnchoredBundleFunctor C := rfl

instance instFaithfulToAnchoredBundleFunctor : (toAnchoredBundleFunctor C).Faithful where
  map_injective h := Hom.ext_toHom h

instance instReflectsIsomorphismsToAnchoredBundleFunctor :
    (toAnchoredBundleFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h := by
    have : IsIso ((AlmostInvolutionAlgebroid.toAnchoredBundleFunctor C).map
        ((toAlmostInvolutionAlgebroidFunctor C).map φ)) := h
    have : IsIso ((toAlmostInvolutionAlgebroidFunctor C).map φ) :=
      isIso_of_reflects_iso ((toAlmostInvolutionAlgebroidFunctor C).map φ)
        (AlmostInvolutionAlgebroid.toAnchoredBundleFunctor C)
    exact isIso_of_reflects_iso φ (toAlmostInvolutionAlgebroidFunctor C)

variable (C) in
/-- The forgetful functor `InvolutionAlgebroid C ⥤ DifferentialBundle C`. -/
@[expose]
noncomputable def toDifferentialBundleFunctor :
    InvolutionAlgebroid C ⥤ DifferentialBundle C :=
  toAnchoredBundleFunctor C ⋙ AnchoredBundle.toDifferentialBundleFunctor C

/-- Definitional unfolding of `InvolutionAlgebroid.toDifferentialBundleFunctor`. -/
theorem toDifferentialBundleFunctor_def :
    toDifferentialBundleFunctor C =
      toAnchoredBundleFunctor C ⋙ AnchoredBundle.toDifferentialBundleFunctor C := rfl

/-- Object action of `InvolutionAlgebroid.toDifferentialBundleFunctor`. -/
@[simp]
theorem toDifferentialBundleFunctor_obj (A : InvolutionAlgebroid C) :
    (toDifferentialBundleFunctor C).obj A = A.toDifferentialBundle := rfl

/-- Morphism action of `InvolutionAlgebroid.toDifferentialBundleFunctor`. -/
@[simp]
theorem toDifferentialBundleFunctor_map {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    (toDifferentialBundleFunctor C).map φ = φ.toHom.toHom := rfl

variable (C) in
/-- The forgetful functor `InvolutionAlgebroid C ⥤ C` sending an involution algebroid to its
total object. -/
@[expose]
noncomputable def totalFunctor : InvolutionAlgebroid C ⥤ C :=
  toAnchoredBundleFunctor C ⋙ AnchoredBundle.totalFunctor C

/-- Definitional unfolding of `InvolutionAlgebroid.totalFunctor`. -/
theorem totalFunctor_def :
    totalFunctor C = toAnchoredBundleFunctor C ⋙ AnchoredBundle.totalFunctor C := rfl

/-- Object action of `InvolutionAlgebroid.totalFunctor`. -/
@[simp]
theorem totalFunctor_obj (A : InvolutionAlgebroid C) :
    (totalFunctor C).obj A = A.total := rfl

/-- Morphism action of `InvolutionAlgebroid.totalFunctor`. -/
@[simp]
theorem totalFunctor_map {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    (totalFunctor C).map φ = φ.f := rfl

variable (C) in
/-- The forgetful functor `InvolutionAlgebroid C ⥤ C` sending an involution algebroid to its
base object. -/
@[expose]
noncomputable def baseFunctor : InvolutionAlgebroid C ⥤ C :=
  toAnchoredBundleFunctor C ⋙ AnchoredBundle.baseFunctor C

/-- Definitional unfolding of `InvolutionAlgebroid.baseFunctor`. -/
theorem baseFunctor_def :
    baseFunctor C = toAnchoredBundleFunctor C ⋙ AnchoredBundle.baseFunctor C := rfl

/-- Object action of `InvolutionAlgebroid.baseFunctor`. -/
@[simp]
theorem baseFunctor_obj (A : InvolutionAlgebroid C) :
    (baseFunctor C).obj A = A.base := rfl

/-- Morphism action of `InvolutionAlgebroid.baseFunctor`. -/
@[simp]
theorem baseFunctor_map {A B : InvolutionAlgebroid C} (φ : A ⟶ B) :
    (baseFunctor C).map φ = φ.baseHom := rfl

end InvolutionAlgebroid

end InvolutionAlgebroidSection

section CanonicalInvolutionAlgebroids

variable {C : Type u} [Category.{v} C] [TangentCategory C]

private lemma leftTwist_tangent_eq {X : C} (h1 h2 h3 h4 h5) :
    AlmostInvolutionAlgebroid.leftTwist
      { toAnchoredBundle := tangentAnchoredBundle X
        prol := tangentFirstProlongation X
        σ := c.app X
        σ_involutive := h1
        σ_double_linear_one := h2
        σ_double_linear_two := h3
        σ_genLift := h4
        σ_target := h5 } (tangentSecondProlongation X) = c.app (T.obj X) := by
  have h := AlmostInvolutionAlgebroid.leftTwist_snd
    { toAnchoredBundle := tangentAnchoredBundle X
      prol := tangentFirstProlongation X
      σ := c.app X
      σ_involutive := h1
      σ_double_linear_one := h2
      σ_double_linear_two := h3
      σ_genLift := h4
      σ_target := h5 } (tangentSecondProlongation X)
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

private lemma rightTwist_tangent_eq {X : C} (h1 h2 h3 h4 h5) :
    AlmostInvolutionAlgebroid.rightTwist
      { toAnchoredBundle := tangentAnchoredBundle X
        prol := tangentFirstProlongation X
        σ := c.app X
        σ_involutive := h1
        σ_double_linear_one := h2
        σ_double_linear_two := h3
        σ_genLift := h4
        σ_target := h5 } (tangentSecondProlongation X) = T.map (c.app X) := by
  refine (Category.comp_id _).symm.trans ?_
  refine (AlmostInvolutionAlgebroid.rightTwist_snd _ _).trans ?_
  refine (AlmostInvolutionAlgebroid.rightTwistSnd_def _ _).trans ?_
  refine (congrArg (· ≫ _) ?_).trans
    ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (T.map_id _)).trans (Category.comp_id _)))
  refine (Category.comp_id _).symm.trans ?_
  refine (congrArg (_ ≫ ·) (T.map_id _).symm).trans ?_
  exact AlmostInvolutionAlgebroid.rightTwistPair_map_snd _ _

private lemma firstProlongation_map_tangent {A : AnchoredBundle C}
    (P₁ : FirstProlongation A) {X : C} (φ : A ⟶ tangentAnchoredBundle X) :
    FirstProlongation.map φ P₁ (tangentFirstProlongation X) = P₁.snd ≫ T.map φ.f := by
  have h := FirstProlongation.map_snd φ P₁ (tangentFirstProlongation X)
  exact (Category.comp_id _).symm.trans h

/-- The canonical tangent involution algebroid on `tangentAnchoredBundle X` with `σ = c.app X`. -/
@[expose]
def tangentInvolutionAlgebroid (X : C) : InvolutionAlgebroid C where
  toAnchoredBundle := tangentAnchoredBundle X
  prol := tangentFirstProlongation X
  σ := c.app X
  σ_involutive := c_c X
  σ_double_linear_one := by
    rw [tangentFirstProlongation_liftOne X, tangentFirstProlongation_liftTwo X]
    exact (c_ℓ_conj X).symm
  σ_double_linear_two := by
    rw [tangentFirstProlongation_liftTwo X, tangentFirstProlongation_liftOne X]
    exact (Category.assoc (T.map (ℓ.app X)) (c.app (T.obj X)) (T.map (c.app X))).trans (c_ℓ X)
  σ_genLift := by
    rw [tangentFirstProlongation_genLift X]
    exact ℓ_c X
  σ_target := by
    change c.app X ≫ 𝟙 ((T ⋙ T).obj X) ≫ T.map (𝟙 (T.obj X)) =
      𝟙 ((T ⋙ T).obj X) ≫ T.map (𝟙 (T.obj X)) ≫ c.app X
    rw [T.map_id]
    simp only [Category.id_comp]
    exact (Category.comp_id (c.app X)).trans (Category.id_comp (c.app X)).symm
  prol₂ := tangentSecondProlongation X
  yang_baxter := by
    have hcomp : ∀ {Y : C} {L R L' R' : Y ⟶ Y}, L = L' → R = R' →
        L' ≫ R' ≫ L' = R' ≫ L' ≫ R' → L ≫ R ≫ L = R ≫ L ≫ R := by
      rintro Y L R L' R' rfl rfl h
      exact h
    exact hcomp (leftTwist_tangent_eq _ _ _ _ _) (rightTwist_tangent_eq _ _ _ _ _)
      (c_yang_baxter X).symm

/-- Definitional unfolding of `tangentInvolutionAlgebroid`. -/
theorem tangentInvolutionAlgebroid_def (X : C) :
    tangentInvolutionAlgebroid X =
      { toAnchoredBundle := tangentAnchoredBundle X
        prol := tangentFirstProlongation X
        σ := c.app X
        σ_involutive := (tangentInvolutionAlgebroid X).σ_involutive
        σ_double_linear_one := (tangentInvolutionAlgebroid X).σ_double_linear_one
        σ_double_linear_two := (tangentInvolutionAlgebroid X).σ_double_linear_two
        σ_genLift := (tangentInvolutionAlgebroid X).σ_genLift
        σ_target := (tangentInvolutionAlgebroid X).σ_target
        prol₂ := tangentSecondProlongation X
        yang_baxter := (tangentInvolutionAlgebroid X).yang_baxter } := rfl

/-- Underlying anchored bundle of `tangentInvolutionAlgebroid X`. -/
@[simp]
theorem tangentInvolutionAlgebroid_toAnchoredBundle (X : C) :
    (tangentInvolutionAlgebroid X).toAnchoredBundle = tangentAnchoredBundle X := rfl

/-- First prolongation of `tangentInvolutionAlgebroid X`. -/
@[simp]
theorem tangentInvolutionAlgebroid_prol (X : C) :
    (tangentInvolutionAlgebroid X).prol = tangentFirstProlongation X := rfl

/-- Second prolongation of `tangentInvolutionAlgebroid X`. -/
@[simp]
theorem tangentInvolutionAlgebroid_prol2 (X : C) :
    (tangentInvolutionAlgebroid X).prol₂ = tangentSecondProlongation X := rfl

/-- Involution `σ` of `tangentInvolutionAlgebroid X`. -/
@[simp]
theorem tangentInvolutionAlgebroid_sigma (X : C) :
    (tangentInvolutionAlgebroid X).σ = c.app X := rfl

/-- Left Yang–Baxter twist of `tangentInvolutionAlgebroid X`. -/
@[simp]
theorem tangentInvolutionAlgebroid_leftTwist (X : C) :
    (tangentInvolutionAlgebroid X).leftTwist = c.app (T.obj X) :=
  leftTwist_tangent_eq _ _ _ _ _

/-- Right Yang–Baxter twist of `tangentInvolutionAlgebroid X`. -/
@[simp]
theorem tangentInvolutionAlgebroid_rightTwist (X : C) :
    (tangentInvolutionAlgebroid X).rightTwist = T.map (c.app X) :=
  rightTwist_tangent_eq _ _ _ _ _

variable (C) in
/-- The fully faithful functor `C ⥤ InvolutionAlgebroid C` sending `X` to
`tangentInvolutionAlgebroid X`. -/
@[expose]
noncomputable def tangentInvolutionAlgebroidFunctor : C ⥤ InvolutionAlgebroid C where
  obj := tangentInvolutionAlgebroid
  map f :=
    { toHom := (tangentAnchoredBundleFunctor C).map f
      σ_comm := by
        have hmap : FirstProlongation.map ((tangentAnchoredBundleFunctor C).map f)
            (tangentInvolutionAlgebroid _).prol (tangentInvolutionAlgebroid _).prol =
            T.map (T.map f) :=
          (firstProlongation_map_tangent (tangentInvolutionAlgebroid _).prol _).trans
            (Category.id_comp _)
        have hcnat : T.map (T.map f) ≫ c.app _ = c.app _ ≫ T.map (T.map f) := by
          simpa only [Functor.comp_obj, Functor.comp_map] using c.naturality f
        exact (congrArg (· ≫ c.app _) hmap).trans
          (hcnat.trans (congrArg (c.app _ ≫ ·) hmap.symm)) }
  map_id X := InvolutionAlgebroid.ext (T.map_id X)
  map_comp f g := InvolutionAlgebroid.ext (T.map_comp f g)

/-- Definitional unfolding of `tangentInvolutionAlgebroidFunctor`. -/
theorem tangentInvolutionAlgebroidFunctor_def :
    tangentInvolutionAlgebroidFunctor C =
      { obj := tangentInvolutionAlgebroid
        map := fun f ↦
          { toHom := (tangentAnchoredBundleFunctor C).map f
            σ_comm := ((tangentInvolutionAlgebroidFunctor C).map f).σ_comm }
        map_id := fun X ↦ InvolutionAlgebroid.ext (T.map_id X)
        map_comp := fun f g ↦ InvolutionAlgebroid.ext (T.map_comp f g) } := rfl

/-- Object action of `tangentInvolutionAlgebroidFunctor`. -/
@[simp]
theorem tangentInvolutionAlgebroidFunctor_obj (X : C) :
    (tangentInvolutionAlgebroidFunctor C).obj X = tangentInvolutionAlgebroid X := rfl

/-- Underlying anchored bundle morphism of `(tangentInvolutionAlgebroidFunctor C).map f`. -/
@[simp]
theorem tangentInvolutionAlgebroidFunctor_map_toHom {X Y : C} (f : X ⟶ Y) :
    ((tangentInvolutionAlgebroidFunctor C).map f).toHom =
      (tangentAnchoredBundleFunctor C).map f := rfl

/-- Underlying total-space morphism of `(tangentInvolutionAlgebroidFunctor C).map f`. -/
@[simp]
theorem tangentInvolutionAlgebroidFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    ((tangentInvolutionAlgebroidFunctor C).map f).f = T.map f := rfl

/-- Underlying base morphism of `(tangentInvolutionAlgebroidFunctor C).map f`. -/
@[simp]
theorem tangentInvolutionAlgebroidFunctor_map_baseHom {X Y : C} (f : X ⟶ Y) :
    ((tangentInvolutionAlgebroidFunctor C).map f).baseHom = f :=
  tangentAnchoredBundleFunctor_map_baseHom f

instance instFaithfulTangentInvolutionAlgebroidFunctor :
    (tangentInvolutionAlgebroidFunctor C).Faithful where
  map_injective h :=
    (tangentAnchoredBundleFunctor C).map_injective
      (congrArg InvolutionAlgebroid.Hom.toHom h)

instance instFullTangentInvolutionAlgebroidFunctor :
    (tangentInvolutionAlgebroidFunctor C).Full where
  map_surjective φ :=
    let ψ := (tangentAnchoredBundleFunctor C).preimage φ.toHom
    ⟨ψ, InvolutionAlgebroid.Hom.ext_toHom
      ((tangentAnchoredBundleFunctor C).map_preimage φ.toHom)⟩

/-- Any morphism `g : A.base ⟶ X` induces a canonical involution algebroid morphism
`A ⟶ tangentInvolutionAlgebroid X` via `A.toAnchoredBundle.toTangentAnchoredBundle g`. -/
@[expose]
noncomputable def InvolutionAlgebroid.toTangentInvolutionAlgebroid (A : InvolutionAlgebroid C)
    {X : C} (g : A.base ⟶ X) :
    A ⟶ tangentInvolutionAlgebroid X where
  toHom := A.toAnchoredBundle.toTangentAnchoredBundle g
  σ_comm := by
    have hmap : FirstProlongation.map (A.toAnchoredBundle.toTangentAnchoredBundle g)
        A.prol (tangentInvolutionAlgebroid X).prol =
        A.prol.snd ≫ T.map A.anchor ≫ T.map (T.map g) := by
      refine (firstProlongation_map_tangent A.prol _).trans ?_
      change A.prol.snd ≫ T.map (A.anchor ≫ T.map g) = _
      rw [T.map_comp]
    have hcnat : T.map (T.map g) ≫ c.app X = c.app A.base ≫ T.map (T.map g) := by
      simpa only [Functor.comp_map, Functor.comp_obj] using c.naturality g
    have hmain : (A.prol.snd ≫ T.map A.anchor ≫ T.map (T.map g)) ≫ c.app X =
        A.σ ≫ A.prol.snd ≫ T.map A.anchor ≫ T.map (T.map g) := by
      rw [Category.assoc, Category.assoc, hcnat, ← A.σ_target_assoc]
    exact (congrArg (· ≫ c.app X) hmap).trans (hmain.trans (congrArg (A.σ ≫ ·) hmap.symm))

/-- Definitional unfolding of `InvolutionAlgebroid.toTangentInvolutionAlgebroid`. -/
theorem InvolutionAlgebroid.toTangentInvolutionAlgebroid_def (A : InvolutionAlgebroid C)
    {X : C} (g : A.base ⟶ X) :
    A.toTangentInvolutionAlgebroid g =
      { toHom := A.toAnchoredBundle.toTangentAnchoredBundle g
        σ_comm := (A.toTangentInvolutionAlgebroid g).σ_comm } := rfl

/-- Underlying anchored bundle morphism of `A.toTangentInvolutionAlgebroid g`. -/
@[simp]
theorem InvolutionAlgebroid.toTangentInvolutionAlgebroid_toHom (A : InvolutionAlgebroid C)
    {X : C} (g : A.base ⟶ X) :
    (A.toTangentInvolutionAlgebroid g).toHom =
      A.toAnchoredBundle.toTangentAnchoredBundle g := rfl

/-- Underlying total-space morphism of `A.toTangentInvolutionAlgebroid g`. -/
@[simp]
theorem InvolutionAlgebroid.toTangentInvolutionAlgebroid_f (A : InvolutionAlgebroid C)
    {X : C} (g : A.base ⟶ X) :
    (A.toTangentInvolutionAlgebroid g).f = A.anchor ≫ T.map g := rfl

/-- Underlying base morphism of `A.toTangentInvolutionAlgebroid g`. -/
@[simp]
theorem InvolutionAlgebroid.toTangentInvolutionAlgebroid_baseHom (A : InvolutionAlgebroid C)
    {X : C} (g : A.base ⟶ X) :
    (A.toTangentInvolutionAlgebroid g).baseHom = g :=
  A.toAnchoredBundle.toTangentAnchoredBundle_baseHom g

end CanonicalInvolutionAlgebroids

section Examples

open MonoidalCategory CartesianMonoidalCategory

/-- Local tangent category instance on `AddCommGrpCat.{u}` for involution-algebroid examples. -/
noncomputable local instance instTangentCategoryAddCommGrpInvWitness :
    TangentCategory AddCommGrpCat.{u} :=
  addCommGrpCatTangent.{u}

/-- Non-degenerate positive example: the tangent involution algebroid of `ULift.{u} ℤ` in
`AddCommGrpCat.{u}` with tangent structure `addCommGrpCatTangent.{u}`. -/
@[expose]
noncomputable def intTangentInvolutionAlgebroid :
    @InvolutionAlgebroid AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} :=
  @tangentInvolutionAlgebroid AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Definitional unfolding of `intTangentInvolutionAlgebroid`. -/
theorem intTangentInvolutionAlgebroid_def :
    intTangentInvolutionAlgebroid.{u} =
      @tangentInvolutionAlgebroid AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

/-- Underlying anchored bundle of `intTangentInvolutionAlgebroid`. -/
@[simp]
theorem intTangentInvolutionAlgebroid_toAnchoredBundle :
    intTangentInvolutionAlgebroid.{u}.toAnchoredBundle = intTangentAnchoredBundle.{u} := rfl

/-- First prolongation of `intTangentInvolutionAlgebroid`. -/
@[simp]
theorem intTangentInvolutionAlgebroid_prol :
    intTangentInvolutionAlgebroid.{u}.prol = intTangentFirstProlongation.{u} := rfl

/-- Second prolongation of `intTangentInvolutionAlgebroid`. -/
@[simp]
theorem intTangentInvolutionAlgebroid_prol2 :
    intTangentInvolutionAlgebroid.{u}.prol₂ = intTangentSecondProlongation.{u} := rfl

/-- Involution `σ` of `intTangentInvolutionAlgebroid`. -/
@[simp]
theorem intTangentInvolutionAlgebroid_sigma :
    intTangentInvolutionAlgebroid.{u}.σ =
      (@c AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
        (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

/-- The involution `σ` of `intTangentInvolutionAlgebroid.{u}` is not the identity morphism. -/
theorem intTangentInvolutionAlgebroid_sigma_ne_id :
    intTangentInvolutionAlgebroid.{u}.σ ≠ 𝟙 intTangentInvolutionAlgebroid.{u}.prol.obj :=
  (addCommGrpCatTangent_nontrivial.{u}).2

/-- Combined non-degeneracy theorem for `intTangentInvolutionAlgebroid.{u}`: `σ ≠ 𝟙`,
`leftTwist ≠ 𝟙`, `rightTwist ≠ 𝟙`, `anchor ≠ 0`, and `¬ IsIso proj`. -/
theorem intTangentInvolutionAlgebroid_nontrivial :
    intTangentInvolutionAlgebroid.{u}.σ ≠ 𝟙 intTangentInvolutionAlgebroid.{u}.prol.obj ∧
      intTangentInvolutionAlgebroid.{u}.leftTwist ≠
        𝟙 intTangentInvolutionAlgebroid.{u}.prol₂.obj ∧
      intTangentInvolutionAlgebroid.{u}.rightTwist ≠
        𝟙 intTangentInvolutionAlgebroid.{u}.prol₂.obj ∧
      intTangentInvolutionAlgebroid.{u}.anchor ≠ 0 ∧
      ¬ IsIso intTangentInvolutionAlgebroid.{u}.proj := by
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  refine ⟨intTangentInvolutionAlgebroid_sigma_ne_id.{u}, ?_, ?_,
    intTangentAnchoredBundle_anchor_ne_zero.{u}, intTangentDifferentialBundle_not_isIso_proj.{u}⟩
  · intro h
    have h0 : c.app (T.obj G) = 𝟙 (T.obj (T.obj (T.obj G))) :=
      (tangentInvolutionAlgebroid_leftTwist G).symm.trans h
    have hnat := c.naturality (zero.app G)
    have h1 := congrArg (· ≫ T.map (T.map (p.app G))) hnat
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← T.map_comp,
      zero_proj G, Category.comp_id, h0] at h1
    exact (addCommGrpCatTangent_nontrivial.{u}).2 h1.symm
  · intro h
    have h0 : T.map (c.app G) = 𝟙 (T.obj ((T ⋙ T).obj G)) :=
      (tangentInvolutionAlgebroid_rightTwist G).symm.trans h
    have hnat := zero.naturality (c.app G)
    have h1 := congrArg (· ≫ p.app ((T ⋙ T).obj G)) hnat
    simp only [Functor.id_obj, Functor.id_map, Category.assoc, h0, zero_proj,
      Category.comp_id] at h1
    exact (addCommGrpCatTangent_nontrivial.{u}).2 h1

/-- Negative sharpness counterexample: on `intTangentAnchoredBundle.{u}` with first prolongation
`intTangentFirstProlongation.{u}`, the identity `𝟙` satisfies `σ ≫ σ = 𝟙` and
`genLift ≫ σ = genLift`, yet fails `σ_target`. -/
theorem not_sigma_target_id_intTangentAnchoredBundle :
    let A := intTangentAnchoredBundle.{u}
    let P := intTangentFirstProlongation.{u}
    let idProl : P.obj ⟶ P.obj := 𝟙 P.obj
    idProl ≫ idProl = 𝟙 P.obj ∧
      P.genLift ≫ idProl = P.genLift ∧
      idProl ≫ P.snd ≫ (addCommGrpCatTangent.{u}).T.map A.anchor ≠
        P.snd ≫ (addCommGrpCatTangent.{u}).T.map A.anchor ≫
          (addCommGrpCatTangent.{u}).c.app A.base := by
  refine ⟨Category.id_comp _, Category.comp_id _, ?_⟩
  intro h
  change 𝟙 _ ≫ 𝟙 _ ≫ T.map (𝟙 _) = 𝟙 _ ≫ T.map (𝟙 _) ≫ c.app (AddCommGrpCat.of (ULift.{u} ℤ)) at h
  rw [T.map_id, Category.id_comp, Category.id_comp, Category.id_comp] at h
  exact (addCommGrpCatTangent_nontrivial.{u}).2 h.symm

end Examples

end PaperLib.CategoryTheory.TangentCategory
