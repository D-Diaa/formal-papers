/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.ActionAccessible.VerbalIdeal
public import PaperLib.CategoryTheory.RegularCategory.ActionRepresentable
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Ring.ULift

/-!
# Characterization of Action Accessible Varieties of Non-Associative Algebras

This module establishes the García-Martínez--Tsishyn--Van der Linden--Vienne (GMTVV)
characterization of action accessible varieties of non-unital non-associative algebras:

1. **Sufficiency of the `λ/μ`-rules over any commutative ring**:
   - `isSubterminalObj_of_faithful`: any split extension in `NonAssocVarietyCat R I` with faithful
     derived action is subterminal in `SplitExtCat X`.
   - `actionAnnihilator`, `satisfiesIdentities_quot_actionAnnihilator`, `quotDerivedLeft`,
     `quotDerivedRight`, `satisfiesIdentities_semidirect_quot`, `faithfulQuotSplitExt`,
     `isSubterminalObj_faithfulQuotSplitExt`, `toFaithfulQuotSplitExt`: under `λ/μ`-rules, the
     action annihilator `K_E` is a two-sided ideal of `E.B.obj` and `E` maps to a faithful
     quotient split extension `faithfulQuotSplitExt`.
   - `isActionAccessible_of_lambdaMuRules`: existence of `λ/μ`-rules implies `IsActionAccessible`.
2. **Necessity over a field and main equivalence**:
   - `exists_lambdaMuRules_mem_verbalIdeal_of_isActionAccessible`,
     `exists_lambdaMuRules_forall_universe_of_isActionAccessible`: for homogeneous `I` over a field
     `F`, action accessibility implies existence of `λ/μ`-rules satisfied identically in all
     `I`-algebras across any universe.
   - `isActionAccessible_iff_exists_lambdaMuRules`,
     `isActionAccessible_iff_exists_lambdaMuRules_mem_verbalIdeal`: full GMTVV equivalence.
3. **Concrete varieties and non-accessible witnesses**:
   - Action accessibility over any commutative ring `R` of associative, commutative associative,
     alternative, operadic Lie, Jacobi--Jordan, right Leibniz, and anti-commutative
     anti-associative varieties.
   - Non-accessibility over any field `F` of the variety of all non-associative algebras (`∅`) and
     commutative non-associative algebras (`comIdentities F`).

## References

- X. García-Martínez, M. Tsishyn, T. Van der Linden, and C. Vienne, *Algebras with representable
  representations*, Proc. Edinb. Math. Soc. (2) 64 (2021), 555–573.
- D. Bourn and G. Janelidze, *Centralizers in action accessible categories*, Cah. Topol. Géom.
  Différ. Catég. 50 (2009), no. 3, 211–232.
- G. Orzech, *Obstruction theory in algebraic categories, I*, J. Pure Appl. Algebra 2 (1972),
  287–314, doi:10.1016/0022-4049(72)90008-4.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open CategoryTheory CategoryTheory.Limits FreeNonUnitalNonAssocAlgebra

namespace PaperLib.NonAssocVariety

private lemma lambdaMuBasisEval_zero {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 0 = (x * y) * z := rfl

private lemma lambdaMuBasisEval_one {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 1 = (y * x) * z := rfl

private lemma lambdaMuBasisEval_two {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 2 = z * (x * y) := rfl

private lemma lambdaMuBasisEval_three {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 3 = z * (y * x) := rfl

private lemma lambdaMuBasisEval_four {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 4 = (x * z) * y := rfl

private lemma lambdaMuBasisEval_five {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 5 = (z * x) * y := rfl

private lemma lambdaMuBasisEval_six {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 6 = y * (x * z) := rfl

private lemma lambdaMuBasisEval_seven {A : Type*} [Mul A] (x y z : A) :
    lambdaMuBasisEval x y z 7 = y * (z * x) := rfl

/-! ### 1. Sufficiency of the `λ/μ`-Rules over a Commutative Ring -/

section Sufficiency

universe v u

variable {R : Type u} [CommRing R] {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}

/-- Left derived action `E.B →ₗ[R] X →ₗ[R] X` of a split extension `E : SplitExtCat X` in
`NonAssocVarietyCat R I`. -/
noncomputable def splitExtDerivedLeft {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) : E.B.obj →ₗ[R] X.obj →ₗ[R] X.obj :=
  (NonAssocVarietyCat.mapSplitShortExact R I E.toSplitShortExact).derivedLeft

/-- Right derived action `X →ₗ[R] E.B →ₗ[R] X` of a split extension `E : SplitExtCat X` in
`NonAssocVarietyCat R I`. -/
noncomputable def splitExtDerivedRight {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) : X.obj →ₗ[R] E.B.obj →ₗ[R] X.obj :=
  (NonAssocVarietyCat.mapSplitShortExact R I E.toSplitShortExact).derivedRight

private noncomputable def toAlgSplitShortExactHom {X : NonAssocVarietyCat.{v} R I}
    {E₁ E₂ : SplitExtCat X} (φ : E₁ ⟶ E₂) :
    NonAssocVarietyCat.mapSplitShortExact R I E₁.toSplitShortExact ⟶
      NonAssocVarietyCat.mapSplitShortExact R I E₂.toSplitShortExact where
  τK := 𝟙 X.obj
  τA := φ.θ.hom
  τB := φ.g.hom
  comm_k := by
    change 𝟙 X.obj ≫ E₂.k.hom = E₁.k.hom ≫ φ.θ.hom
    rw [Category.id_comp]
    exact (congr_arg InducedCategory.Hom.hom φ.comm_k).symm
  comm_f := congr_arg InducedCategory.Hom.hom φ.comm_α
  comm_s := congr_arg InducedCategory.Hom.hom φ.comm_β

private theorem satisfiesIdentities_semidirect_derived {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) :
    SatisfiesIdentities I
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E)) :=
  let S := NonAssocVarietyCat.mapSplitShortExact R I E.toSplitShortExact
  (NonAssocAlgCat.satisfiesIdentities_congr S.semidirectIso I).mpr E.A.property

/-- A split extension `T : SplitExtCat X` in `NonAssocVarietyCat R I` whose derived action is
faithful is subterminal in `SplitExtCat X`. -/
theorem isSubterminalObj_of_faithful {X : NonAssocVarietyCat.{v} R I}
    (T : SplitExtCat X)
    (hT : ∀ b' : T.B.obj,
      (∀ x : X.obj, splitExtDerivedLeft T b' x = 0 ∧ splitExtDerivedRight T x b' = 0) →
        b' = 0) :
    IsSubterminalObj T := by
  intro E₁
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  refine SplitExtCat.Hom.ext_of_isProtomodular (NonAssocVarietyCat.isProtomodular R I) ?_
  refine NonAssocVarietyCat.hom_ext R I (NonAssocAlgCat.hom_ext fun b₁ ↦ ?_)
  refine sub_eq_zero.mp (hT (φ₁.g.hom b₁ - φ₂.g.hom b₁) fun x ↦ ⟨?_, ?_⟩)
  · have h1 := SplitShortExact.hom_derivedLeft (toAlgSplitShortExactHom φ₁) b₁ x
    have h2 := SplitShortExact.hom_derivedLeft (toAlgSplitShortExactHom φ₂) b₁ x
    change splitExtDerivedLeft E₁ b₁ x = splitExtDerivedLeft T (φ₁.g.hom b₁) x at h1
    change splitExtDerivedLeft E₁ b₁ x = splitExtDerivedLeft T (φ₂.g.hom b₁) x at h2
    rw [map_sub, LinearMap.sub_apply, ← h1, ← h2, sub_self]
  · have h1 := SplitShortExact.hom_derivedRight (toAlgSplitShortExactHom φ₁) x b₁
    have h2 := SplitShortExact.hom_derivedRight (toAlgSplitShortExactHom φ₂) x b₁
    change splitExtDerivedRight E₁ x b₁ = splitExtDerivedRight T x (φ₁.g.hom b₁) at h1
    change splitExtDerivedRight E₁ x b₁ = splitExtDerivedRight T x (φ₂.g.hom b₁) at h2
    rw [map_sub, ← h1, ← h2, sub_self]

private lemma lambdaMuBasisEval_inr_inl_inl_eq_zero {B' X' : Type*}
    [NonUnitalNonAssocRing B'] [Module R B'] [IsScalarTower R B' B'] [SMulCommClass R B' B']
    [NonUnitalNonAssocRing X'] [Module R X'] [IsScalarTower R X' X'] [SMulCommClass R X' X']
    {l : B' →ₗ[R] X' →ₗ[R] X'} {r : X' →ₗ[R] B' →ₗ[R] X'}
    {b : B'} (hb : ∀ y : X', l b y = 0 ∧ r y b = 0) (b' : B') (x : X') (j : Fin 8) :
    lambdaMuBasisEval (NonAssocSemidirect.inr l r x) (NonAssocSemidirect.inl l r b)
      (NonAssocSemidirect.inl l r b') j = 0 := by
  fin_cases j <;> dsimp
  · rw [lambdaMuBasisEval_zero]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_one]; ext <;> simp [(hb _).1]
  · rw [lambdaMuBasisEval_two]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_three]; ext <;> simp [(hb _).1]
  · rw [lambdaMuBasisEval_four]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_five]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_six]; ext <;> simp [(hb _).1]
  · rw [lambdaMuBasisEval_seven]; ext <;> simp [(hb _).1]

private lemma lambdaMuBasisEval_inr_inl_inl_eq_zero' {B' X' : Type*}
    [NonUnitalNonAssocRing B'] [Module R B'] [IsScalarTower R B' B'] [SMulCommClass R B' B']
    [NonUnitalNonAssocRing X'] [Module R X'] [IsScalarTower R X' X'] [SMulCommClass R X' X']
    {l : B' →ₗ[R] X' →ₗ[R] X'} {r : X' →ₗ[R] B' →ₗ[R] X'}
    {b : B'} (hb : ∀ y : X', l b y = 0 ∧ r y b = 0) (b' : B') (x : X') (j : Fin 8) :
    lambdaMuBasisEval (NonAssocSemidirect.inr l r x) (NonAssocSemidirect.inl l r b')
      (NonAssocSemidirect.inl l r b) j = 0 := by
  fin_cases j <;> dsimp
  · rw [lambdaMuBasisEval_zero]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_one]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_two]; ext <;> simp [(hb _).1]
  · rw [lambdaMuBasisEval_three]; ext <;> simp [(hb _).1]
  · rw [lambdaMuBasisEval_four]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_five]; ext <;> simp [(hb _).1]
  · rw [lambdaMuBasisEval_six]; ext <;> simp [(hb _).2]
  · rw [lambdaMuBasisEval_seven]; ext <;> simp [(hb _).1]

/-- Action annihilator two-sided ideal
`K_E = {b ∈ E.B | ∀ x ∈ X, l b x = 0 ∧ r x b = 0}` under `λ/μ`-rules on `B ⋉ X`. -/
@[expose] noncomputable def actionAnnihilator {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    NonAssocIdeal R E.B.obj where
  toSubmodule :=
    { carrier :=
        {b : E.B.obj | ∀ x : X.obj, splitExtDerivedLeft E b x = 0 ∧ splitExtDerivedRight E x b = 0}
      zero_mem' := fun x ↦ ⟨by simp, by simp⟩
      add_mem' := fun {b₁ b₂} h₁ h₂ x ↦
        ⟨by rw [map_add, LinearMap.add_apply, (h₁ x).1, (h₂ x).1, add_zero],
         by rw [map_add, (h₁ x).2, (h₂ x).2, add_zero]⟩
      smul_mem' := fun c {b} hb x ↦
        ⟨by rw [map_smul, LinearMap.smul_apply, (hb x).1, smul_zero],
         by rw [map_smul, (hb x).2, smul_zero]⟩ }
  mul_mem_left' := fun b' {b} hb x ↦ by
    obtain ⟨hlam, hmu⟩ := (satisfiesIdentities_lambdaMuRules_iff rules).mp hsem
    have h1 := hlam (NonAssocSemidirect.inr _ _ x) (NonAssocSemidirect.inl _ _ b')
      (NonAssocSemidirect.inl _ _ b)
    have h2 := hmu (NonAssocSemidirect.inr _ _ x) (NonAssocSemidirect.inl _ _ b')
      (NonAssocSemidirect.inl _ _ b)
    simp only [lambdaMuBasisEval_inr_inl_inl_eq_zero' hb, smul_zero, Finset.sum_const_zero]
      at h1 h2
    rw [← map_mul (NonAssocSemidirect.inl (splitExtDerivedLeft E) (splitExtDerivedRight E)),
      NonAssocSemidirect.inr_mul_inl] at h1
    rw [← map_mul (NonAssocSemidirect.inl (splitExtDerivedLeft E) (splitExtDerivedRight E)),
      NonAssocSemidirect.inl_mul_inr] at h2
    exact ⟨congr_arg NonAssocSemidirect.snd h2, congr_arg NonAssocSemidirect.snd h1⟩
  mul_mem_right' := fun {b} b' hb x ↦ by
    obtain ⟨hlam, hmu⟩ := (satisfiesIdentities_lambdaMuRules_iff rules).mp hsem
    have h1 := hlam (NonAssocSemidirect.inr _ _ x) (NonAssocSemidirect.inl _ _ b)
      (NonAssocSemidirect.inl _ _ b')
    have h2 := hmu (NonAssocSemidirect.inr _ _ x) (NonAssocSemidirect.inl _ _ b)
      (NonAssocSemidirect.inl _ _ b')
    simp only [lambdaMuBasisEval_inr_inl_inl_eq_zero hb, smul_zero, Finset.sum_const_zero]
      at h1 h2
    rw [← map_mul (NonAssocSemidirect.inl (splitExtDerivedLeft E) (splitExtDerivedRight E)),
      NonAssocSemidirect.inr_mul_inl] at h1
    rw [← map_mul (NonAssocSemidirect.inl (splitExtDerivedLeft E) (splitExtDerivedRight E)),
      NonAssocSemidirect.inl_mul_inr] at h2
    exact ⟨congr_arg NonAssocSemidirect.snd h2, congr_arg NonAssocSemidirect.snd h1⟩

theorem mem_actionAnnihilator_iff {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E)))
    {b : E.B.obj} :
    b ∈ actionAnnihilator E hsem ↔
      ∀ x : X.obj, splitExtDerivedLeft E b x = 0 ∧ splitExtDerivedRight E x b = 0 :=
  Iff.rfl

/-- The quotient `E.B ⧸ K_E` satisfies the variety identities `I`. -/
theorem satisfiesIdentities_quot_actionAnnihilator {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    SatisfiesIdentities I (E.B.obj ⧸ actionAnnihilator E hsem) :=
  E.B.property.of_surjective (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem))
    (NonAssocIdeal.Quotient.mk_surjective _)

/-- Descended left derived action `(E.B ⧸ K_E) →ₗ[R] X →ₗ[R] X`. -/
@[expose] noncomputable def quotDerivedLeft {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    (E.B.obj ⧸ actionAnnihilator E hsem) →ₗ[R] X.obj →ₗ[R] X.obj :=
  (actionAnnihilator E hsem).toSubmodule.liftQ (splitExtDerivedLeft E) fun _ hb ↦
    LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ (hb x).1)

@[simp]
theorem quotDerivedLeft_mk {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E)))
    (b : E.B.obj) (x : X.obj) :
    quotDerivedLeft E hsem (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) x =
      splitExtDerivedLeft E b x :=
  rfl

/-- Descended right derived action `X →ₗ[R] (E.B ⧸ K_E) →ₗ[R] X`. -/
@[expose] noncomputable def quotDerivedRight {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    X.obj →ₗ[R] (E.B.obj ⧸ actionAnnihilator E hsem) →ₗ[R] X.obj :=
  ((actionAnnihilator E hsem).toSubmodule.liftQ (splitExtDerivedRight E).flip fun _ hb ↦
    LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ (hb x).2)).flip

@[simp]
theorem quotDerivedRight_mk {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E)))
    (x : X.obj) (b : E.B.obj) :
    quotDerivedRight E hsem x (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) =
      splitExtDerivedRight E x b :=
  rfl

private noncomputable def semidirectQuotHom {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E) →ₙₐ[R]
      NonAssocSemidirect (E.B.obj ⧸ actionAnnihilator E hsem) X.obj
        (quotDerivedLeft E hsem) (quotDerivedRight E hsem) where
  toFun u := ⟨NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) u.fst, u.snd⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' u v := by
    refine NonAssocSemidirect.ext rfl ?_
    change u.snd * v.snd + splitExtDerivedLeft E u.fst v.snd +
        splitExtDerivedRight E u.snd v.fst =
      u.snd * v.snd + quotDerivedLeft E hsem (NonAssocIdeal.Quotient.mk _ u.fst) v.snd +
        quotDerivedRight E hsem u.snd (NonAssocIdeal.Quotient.mk _ v.fst)
    rfl
  map_smul' _ _ := rfl

private theorem semidirectQuotHom_surjective {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    Function.Surjective (semidirectQuotHom E hsem) := by
  rintro ⟨q, x⟩
  obtain ⟨b, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective (actionAnnihilator E hsem) q
  exact ⟨⟨b, x⟩, rfl⟩

/-- The quotient semidirect product `(E.B ⧸ K_E) ⋉ X` satisfies the variety identities `I`. -/
theorem satisfiesIdentities_semidirect_quot {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    SatisfiesIdentities I
      (NonAssocSemidirect (E.B.obj ⧸ actionAnnihilator E hsem) X.obj
        (quotDerivedLeft E hsem) (quotDerivedRight E hsem)) :=
  (satisfiesIdentities_semidirect_derived E).of_surjective (semidirectQuotHom E hsem)
    (semidirectQuotHom_surjective E hsem)

/-- Canonical faithful quotient split extension
`0 → X → (E.B ⧸ K_E) ⋉ X ⇄ (E.B ⧸ K_E) → 0` in `SplitExtCat X`. -/
@[expose] noncomputable def faithfulQuotSplitExt {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    SplitExtCat X :=
  let K := actionAnnihilator E hsem
  let l := quotDerivedLeft E hsem
  let r := quotDerivedRight E hsem
  let B' :=
    NonAssocVarietyCat.of R I (E.B.obj ⧸ K) (satisfiesIdentities_quot_actionAnnihilator E hsem)
  let A' := NonAssocVarietyCat.of R I (NonAssocSemidirect (E.B.obj ⧸ K) X.obj l r)
    (satisfiesIdentities_semidirect_quot E hsem)
  let k' : X ⟶ A' :=
    NonAssocVarietyCat.homMk R I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inr l r))
  let α' : A' ⟶ B' :=
    NonAssocVarietyCat.homMk R I (NonAssocAlgCat.ofHom (NonAssocSemidirect.fstHom l r))
  let β' : B' ⟶ A' :=
    NonAssocVarietyCat.homMk R I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inl l r))
  let hex : IsSplitShortExact k' α' β' :=
    NonAssocVarietyCat.isSplitShortExact_of_hom R I
      (NonAssocSemidirect.splitExt l r).isSplitShortExact
  { A := A', B := B', k := k', α := α', β := β',
    w := hex.w, isKernel := hex.isKernel, sec := hex.sec }

/-- The faithful quotient split extension `faithfulQuotSplitExt E hsem` is subterminal in
`SplitExtCat X`. -/
theorem isSubterminalObj_faithfulQuotSplitExt {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    IsSubterminalObj (faithfulQuotSplitExt E hsem) := by
  refine isSubterminalObj_of_faithful (faithfulQuotSplitExt E hsem) fun q hq ↦ ?_
  obtain ⟨b, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective (actionAnnihilator E hsem) q
  change (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b :
    E.B.obj ⧸ actionAnnihilator E hsem) = 0
  rw [NonAssocIdeal.Quotient.mk_eq_zero_iff]
  intro x
  have h1 : splitExtDerivedLeft (faithfulQuotSplitExt E hsem)
      (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) x =
      quotDerivedLeft E hsem (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) x := by
    have hk := (NonAssocVarietyCat.mapSplitShortExact R I
      (faithfulQuotSplitExt E hsem).toSplitShortExact).k_derivedLeft
      (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) x
    change NonAssocSemidirect.inr (quotDerivedLeft E hsem) (quotDerivedRight E hsem)
        (splitExtDerivedLeft (faithfulQuotSplitExt E hsem)
          (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) x) =
      NonAssocSemidirect.inl (quotDerivedLeft E hsem) (quotDerivedRight E hsem)
        (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) *
      NonAssocSemidirect.inr (quotDerivedLeft E hsem) (quotDerivedRight E hsem) x at hk
    rw [NonAssocSemidirect.inl_mul_inr] at hk
    exact congr_arg NonAssocSemidirect.snd hk
  have h2 : splitExtDerivedRight (faithfulQuotSplitExt E hsem) x
      (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) =
      quotDerivedRight E hsem x (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) := by
    have hk := (NonAssocVarietyCat.mapSplitShortExact R I
      (faithfulQuotSplitExt E hsem).toSplitShortExact).k_derivedRight x
      (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b)
    change NonAssocSemidirect.inr (quotDerivedLeft E hsem) (quotDerivedRight E hsem)
        (splitExtDerivedRight (faithfulQuotSplitExt E hsem) x
          (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b)) =
      NonAssocSemidirect.inr (quotDerivedLeft E hsem) (quotDerivedRight E hsem) x *
      NonAssocSemidirect.inl (quotDerivedLeft E hsem) (quotDerivedRight E hsem)
        (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b) at hk
    rw [NonAssocSemidirect.inr_mul_inl] at hk
    exact congr_arg NonAssocSemidirect.snd hk
  exact ⟨(quotDerivedLeft_mk E hsem b x).symm.trans (h1.symm.trans (hq x).1),
    (quotDerivedRight_mk E hsem x b).symm.trans (h2.symm.trans (hq x).2)⟩

/-- Canonical morphism `E ⟶ faithfulQuotSplitExt E hsem` in `SplitExtCat X`. -/
noncomputable def toFaithfulQuotSplitExt {X : NonAssocVarietyCat.{v} R I}
    (E : SplitExtCat X) {rules : LambdaMuRules R}
    (hsem : SatisfiesIdentities rules.identities
      (NonAssocSemidirect E.B.obj X.obj (splitExtDerivedLeft E) (splitExtDerivedRight E))) :
    E ⟶ faithfulQuotSplitExt E hsem :=
  let S := NonAssocVarietyCat.mapSplitShortExact R I E.toSplitShortExact
  let θAlg : E.A.obj ⟶ (faithfulQuotSplitExt E hsem).A.obj :=
    S.semidirectIso.inv ≫ NonAssocAlgCat.ofHom (semidirectQuotHom E hsem)
  let gAlg : E.B.obj ⟶ (faithfulQuotSplitExt E hsem).B.obj :=
    NonAssocAlgCat.ofHom (NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem))
  { θ := NonAssocVarietyCat.homMk R I θAlg
    g := NonAssocVarietyCat.homMk R I gAlg
    comm_k := by
      refine NonAssocVarietyCat.hom_ext R I (NonAssocAlgCat.hom_ext fun x ↦ ?_)
      change θAlg (E.k.hom x) =
        NonAssocSemidirect.inr (quotDerivedLeft E hsem) (quotDerivedRight E hsem) x
      refine NonAssocSemidirect.ext ?_ ?_
      · change NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) (E.α.hom (E.k.hom x)) = 0
        have hk : (E.k ≫ E.α).hom x = (0 : X ⟶ E.B).hom x :=
          congr_arg (fun m ↦ m.hom x) E.w
        change E.α.hom (E.k.hom x) = 0 at hk
        rw [hk, map_zero]
      · exact S.kerRetract_k x
    comm_α := by
      refine NonAssocVarietyCat.hom_ext R I (NonAssocAlgCat.hom_ext fun a ↦ ?_)
      change NonAssocSemidirect.fstHom (quotDerivedLeft E hsem) (quotDerivedRight E hsem)
        (θAlg a) = gAlg (E.α.hom a)
      rfl
    comm_β := by
      refine NonAssocVarietyCat.hom_ext R I (NonAssocAlgCat.hom_ext fun b ↦ ?_)
      change NonAssocSemidirect.inl (quotDerivedLeft E hsem) (quotDerivedRight E hsem)
        (gAlg b) = θAlg (E.β.hom b)
      refine NonAssocSemidirect.ext ?_ ?_
      · change NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) b =
          NonAssocIdeal.Quotient.mk (actionAnnihilator E hsem) (E.α.hom (E.β.hom b))
        have hs : (E.β ≫ E.α).hom b = (𝟙 E.B : E.B ⟶ E.B).hom b :=
          congr_arg (fun (m : E.B ⟶ E.B) ↦ m.hom b) E.sec
        change E.α.hom (E.β.hom b) = b at hs
        rw [hs]
      · exact (S.kerRetract_s b).symm }

/-- **Sufficiency of the `λ/μ`-rules**: if every `R`-algebra satisfying `I` satisfies some
`LambdaMuRules R`, then `NonAssocVarietyCat R I` is action accessible. -/
theorem isActionAccessible_of_lambdaMuRules
    (h : ∃ rules : LambdaMuRules R,
      ∀ (A : Type v) [NonUnitalNonAssocRing A] [Module R A]
        [IsScalarTower R A A] [SMulCommClass R A A],
        SatisfiesIdentities I A → SatisfiesIdentities rules.identities A) :
    IsActionAccessible (NonAssocVarietyCat.{v} R I) := by
  obtain ⟨rules, hrules⟩ := h
  intro X E
  have hE := satisfiesIdentities_semidirect_derived E
  have hsem := hrules _ hE
  exact ⟨faithfulQuotSplitExt E hsem, isSubterminalObj_faithfulQuotSplitExt E hsem,
    ⟨toFaithfulQuotSplitExt E hsem⟩⟩

end Sufficiency

/-! ### 2. Necessity over a Field and the GMTVV Equivalence -/

section NecessityAndMain

universe v u

private local instance instIsScalarTowerULift {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] :
    IsScalarTower F (ULift.{v} A) (ULift.{v} A) where
  smul_assoc c x y := ULift.ext (smul_assoc c x.down y.down)

private local instance instSMulCommClassULift {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A] :
    SMulCommClass F (ULift.{v} A) (ULift.{v} A) where
  smul_comm c x y := ULift.ext (smul_comm c x.down y.down)

private def uliftNonUnitalAlgEquiv {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] : ULift.{v} A ≃ₙₐ[F] A where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma adjoin_of_zero_lift_eq {F : Type u} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))}
    {w₀ : FreeVarietyAlg F I (Fin 2)}
    (hw₀ : w₀ ∈ NonUnitalAlgebra.adjoin F
      ({freeVarietyMk F I (Fin 2) (of F 0)} : Set (FreeVarietyAlg F I (Fin 2)))) :
    ∃ wFree ∈ NonUnitalAlgebra.adjoin F
      ({of F (0 : Fin 2)} : Set (FreeNonUnitalNonAssocAlgebra F (Fin 2))),
      freeVarietyMk F I (Fin 2) wFree = w₀ := by
  induction hw₀ using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨of F 0, NonUnitalAlgebra.self_mem_adjoin_singleton F _, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨wx, hwx, rfl⟩ := ihx
      obtain ⟨wy, hwy, rfl⟩ := ihy
      exact ⟨wx + wy, add_mem hwx hwy, map_add _ _ _⟩
  | smul c x _ ih =>
      obtain ⟨wx, hwx, rfl⟩ := ih
      exact ⟨c • wx, SMulMemClass.smul_mem c hwx, map_smul _ _ _⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨wx, hwx, rfl⟩ := ihx
      obtain ⟨wy, hwy, rfl⟩ := ihy
      exact ⟨wx * wy, mul_mem hwx hwy, map_mul _ _ _⟩

private lemma map_s0_adjoin_of_zero {F : Type u} [Field F]
    {w : FreeNonUnitalNonAssocAlgebra F (Fin 2)}
    (hw : w ∈ NonUnitalAlgebra.adjoin F
      ({of F (0 : Fin 2)} : Set (FreeNonUnitalNonAssocAlgebra F (Fin 2)))) :
    lift F ![of F 1, of F (2 : Fin 3)] w ∈ NonUnitalAlgebra.adjoin F
      ({of F (1 : Fin 3)} : Set (FreeNonUnitalNonAssocAlgebra F (Fin 3))) := by
  induction hw using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      change eval ![of F 1, of F (2 : Fin 3)] (of F (0 : Fin 2)) ∈
        NonUnitalAlgebra.adjoin F
          ({of F (1 : Fin 3)} : Set (FreeNonUnitalNonAssocAlgebra F (Fin 3)))
      rw [eval_of, Matrix.cons_val_zero]
      exact NonUnitalAlgebra.self_mem_adjoin_singleton F _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul c _ _ ih => rw [map_smul]; exact SMulMemClass.smul_mem c ih
  | mul _ _ _ _ ihx ihy => rw [map_mul]; exact mul_mem ihx ihy

private lemma mul_x0_x1_x2_single (F : Type u) [Field F] :
    inclExclFilter F (of F (0 : Fin 3) * (of F 1 * of F 2)) =
      of F (0 : Fin 3) * (of F 1 * of F 2) := by
  have hword : (of F (0 : Fin 3) * (of F 1 * of F 2) :
      FreeNonUnitalNonAssocAlgebra F (Fin 3)) =
      MonoidAlgebra.single (FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 2)) 1 := by
    change MonoidAlgebra.single (FreeMagma.of 0) 1 *
        (MonoidAlgebra.single (FreeMagma.of 1) 1 * MonoidAlgebra.single (FreeMagma.of 2) 1) = _
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single, one_mul]
  rw [hword, inclExclFilter_single]
  split_ifs with h
  · rfl
  · exfalso; refine h fun i ↦ ?_; fin_cases i <;> simp

private lemma mul_x1_x2_x0_single (F : Type u) [Field F] :
    inclExclFilter F ((of F (1 : Fin 3) * of F 2) * of F 0) =
      (of F (1 : Fin 3) * of F 2) * of F 0 := by
  have hword : ((of F (1 : Fin 3) * of F 2) * of F 0 :
      FreeNonUnitalNonAssocAlgebra F (Fin 3)) =
      MonoidAlgebra.single ((FreeMagma.of 1 * FreeMagma.of 2) * FreeMagma.of 0) 1 := by
    change (MonoidAlgebra.single (FreeMagma.of 1) 1 * MonoidAlgebra.single (FreeMagma.of 2) 1) *
        MonoidAlgebra.single (FreeMagma.of 0) 1 = _
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single, one_mul]
  rw [hword, inclExclFilter_single]
  split_ifs with h
  · rfl
  · exfalso; refine h fun i ↦ ?_; fin_cases i <;> simp

private lemma deg_x0_x1_x2_eq_three (F : Type u) [Field F] :
    PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj F (Fin 3) 3
      (of F (0 : Fin 3) * (of F 1 * of F 2)) =
      of F (0 : Fin 3) * (of F 1 * of F 2) := by
  have hword : (of F (0 : Fin 3) * (of F 1 * of F 2) :
      FreeNonUnitalNonAssocAlgebra F (Fin 3)) =
      MonoidAlgebra.single (FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 2)) 1 := by
    change MonoidAlgebra.single (FreeMagma.of 0) 1 *
        (MonoidAlgebra.single (FreeMagma.of 1) 1 * MonoidAlgebra.single (FreeMagma.of 2) 1) = _
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single, one_mul]
  rw [hword, PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_single]
  have hdeg : (FreeMagma.of (0 : Fin 3) * (FreeMagma.of 1 * FreeMagma.of 2)).degree = 3 := by
    simp
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdeg)]

private lemma deg_x1_x2_x0_eq_three (F : Type u) [Field F] :
    PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj F (Fin 3) 3
      ((of F (1 : Fin 3) * of F 2) * of F 0) =
      (of F (1 : Fin 3) * of F 2) * of F 0 := by
  have hword : ((of F (1 : Fin 3) * of F 2) * of F 0 :
      FreeNonUnitalNonAssocAlgebra F (Fin 3)) =
      MonoidAlgebra.single ((FreeMagma.of 1 * FreeMagma.of 2) * FreeMagma.of 0) 1 := by
    change (MonoidAlgebra.single (FreeMagma.of 1) 1 * MonoidAlgebra.single (FreeMagma.of 2) 1) *
        MonoidAlgebra.single (FreeMagma.of 0) 1 = _
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single, one_mul]
  rw [hword, PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj_single]
  have hdeg : ((FreeMagma.of (1 : Fin 3) * FreeMagma.of 2) * FreeMagma.of 0).degree = 3 := by
    simp
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdeg)]

/-- **Necessity of the `λ/μ`-rules (verbal ideal form)**: if `NonAssocVarietyCat.{max u v} F I` is
action accessible for a homogeneous identity family `I` over a field `F : Type u`, then there exist
`rules : LambdaMuRules F` with `lambdaRulePoly rules, muRulePoly rules ∈ verbalIdeal F I (Fin 3)`.
-/
theorem exists_lambdaMuRules_mem_verbalIdeal_of_isActionAccessible
    {F : Type u} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))}
    (hI : IsHomogeneousSet I)
    (hAA : IsActionAccessible (NonAssocVarietyCat.{max u v} F I)) :
    ∃ rules : LambdaMuRules F,
      lambdaRulePoly rules ∈ verbalIdeal F I (Fin 3) ∧
      muRulePoly rules ∈ verbalIdeal F I (Fin 3) := by
  rcases subsingleton_or_two_le_deg_of_isHomogeneousSet hI with hsub | hdeg
  · refine ⟨⟨0, 0⟩, ?_, ?_⟩
    · rw [mem_verbalIdeal_iff_satisfiesIdentity_freeVarietyAlg]
      have : Subsingleton (FreeVarietyAlg F I (Fin 3)) :=
        hsub (FreeVarietyAlg F I (Fin 3)) (satisfiesIdentities_freeVarietyAlg F I (Fin 3))
      exact satisfiesIdentity_of_subsingleton _
    · rw [mem_verbalIdeal_iff_satisfiesIdentity_freeVarietyAlg]
      have : Subsingleton (FreeVarietyAlg F I (Fin 3)) :=
        hsub (FreeVarietyAlg F I (Fin 3)) (satisfiesIdentities_freeVarietyAlg F I (Fin 3))
      exact satisfiesIdentity_of_subsingleton _
  · let J₃ : NonAssocIdeal F (FreeNonUnitalNonAssocAlgebra F (Fin 3)) :=
      verbalIdeal F I (Fin 3) ⊔ kerFin3ProjTwoIdeal F
    let A₀ := FreeNonUnitalNonAssocAlgebra F (Fin 3) ⧸ J₃
    let B₀ := FreeVarietyAlg F I (Fin 2)
    let f₀ := fin3ProjTwoHom F
    let s₀ : FreeNonUnitalNonAssocAlgebra F (Fin 2) →ₙₐ[F] FreeNonUnitalNonAssocAlgebra F (Fin 3) :=
      lift F ![of F 1, of F 2]
    have hf₀s₀ : f₀.comp s₀ = NonUnitalAlgHom.id F (FreeNonUnitalNonAssocAlgebra F (Fin 2)) := by
      refine FreeNonUnitalNonAssocAlgebra.hom_ext F fun i ↦ ?_
      fin_cases i <;> simp [f₀, s₀]
    have hA₀_sat : SatisfiesIdentities I A₀ := by
      let q : FreeVarietyAlg F I (Fin 3) →ₙₐ[F] A₀ :=
        NonAssocIdeal.Quotient.lift (verbalIdeal F I (Fin 3)) (NonAssocIdeal.Quotient.mk J₃)
          fun x hx ↦ NonAssocIdeal.Quotient.mk_eq_zero_iff.mpr
            ((le_sup_left : verbalIdeal F I (Fin 3) ≤ J₃) hx)
      have hq_surj : Function.Surjective q := fun y ↦ by
        obtain ⟨p, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective J₃ y
        exact ⟨freeVarietyMk F I (Fin 3) p, rfl⟩
      exact (satisfiesIdentities_freeVarietyAlg F I (Fin 3)).of_surjective q hq_surj
    have hB₀_sat : SatisfiesIdentities I B₀ := satisfiesIdentities_freeVarietyAlg F I (Fin 2)
    let fBar₀ : A₀ →ₙₐ[F] B₀ :=
      NonAssocIdeal.Quotient.lift J₃ ((freeVarietyMk F I (Fin 2)).comp f₀) fun q hq ↦ by
        rcases NonAssocIdeal.mem_sup.mp hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
        change freeVarietyMk F I (Fin 2) (f₀ (q₁ + q₂)) = 0
        rw [map_add, map_add,
          (freeVarietyMk_eq_zero_iff F I (Fin 2)).mpr (map_mem_verbalIdeal F I f₀ hq₁),
          fin3ProjTwoHom_eq_zero_of_mem_kerFin3ProjTwoIdeal F hq₂, map_zero, add_zero]
    let sBar₀ : B₀ →ₙₐ[F] A₀ :=
      NonAssocIdeal.Quotient.lift (verbalIdeal F I (Fin 2))
        ((NonAssocIdeal.Quotient.mk J₃).comp s₀) fun q hq ↦ by
        change NonAssocIdeal.Quotient.mk J₃ (s₀ q) = 0
        rw [NonAssocIdeal.Quotient.mk_eq_zero_iff]
        exact (le_sup_left : verbalIdeal F I (Fin 3) ≤ J₃) (map_mem_verbalIdeal F I s₀ hq)
    have hfBar₀sBar₀ : fBar₀.comp sBar₀ = NonUnitalAlgHom.id F B₀ := by
      refine NonAssocIdeal.Quotient.nonUnitalAlgHom_ext fun p ↦ ?_
      change fBar₀ (sBar₀ (freeVarietyMk F I (Fin 2) p)) = freeVarietyMk F I (Fin 2) p
      have hs : sBar₀ (freeVarietyMk F I (Fin 2) p) = NonAssocIdeal.Quotient.mk J₃ (s₀ p) := rfl
      rw [hs]
      change freeVarietyMk F I (Fin 2) (f₀ (s₀ p)) = freeVarietyMk F I (Fin 2) p
      have hcomp := DFunLike.congr_fun hf₀s₀ p
      change f₀ (s₀ p) = p at hcomp
      rw [hcomp]
    let X₀_ideal : NonAssocIdeal F A₀ := NonAssocIdeal.ker fBar₀
    let X₀ := X₀_ideal.toNonUnitalSubalgebra
    have hX₀_sat : SatisfiesIdentities I X₀ := hA₀_sat.subalgebra X₀
    let k₀ : X₀ →ₙₐ[F] A₀ := NonUnitalSubalgebraClass.subtype X₀
    let X : NonAssocVarietyCat.{max u v} F I :=
      NonAssocVarietyCat.of F I (ULift.{v} X₀)
        ((satisfiesIdentities_congr (uliftNonUnitalAlgEquiv (F := F) (A := X₀)) I).mpr hX₀_sat)
    let A : NonAssocVarietyCat.{max u v} F I :=
      NonAssocVarietyCat.of F I (ULift.{v} A₀)
        ((satisfiesIdentities_congr (uliftNonUnitalAlgEquiv (F := F) (A := A₀)) I).mpr hA₀_sat)
    let B : NonAssocVarietyCat.{max u v} F I :=
      NonAssocVarietyCat.of F I (ULift.{v} B₀)
        ((satisfiesIdentities_congr (uliftNonUnitalAlgEquiv (F := F) (A := B₀)) I).mpr hB₀_sat)
    let kHom : X.obj ⟶ A.obj := NonAssocAlgCat.ofHom
      { toFun := fun x ↦ ULift.up (k₀ x.down), map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let fHom : A.obj ⟶ B.obj := NonAssocAlgCat.ofHom
      { toFun := fun a ↦ ULift.up (fBar₀ a.down), map_zero' := ULift.ext (map_zero _),
        map_add' := fun _ _ ↦ ULift.ext (map_add _ _ _),
        map_mul' := fun _ _ ↦ ULift.ext (map_mul _ _ _),
        map_smul' := fun _ _ ↦ ULift.ext (map_smul _ _ _) }
    let sHom : B.obj ⟶ A.obj := NonAssocAlgCat.ofHom
      { toFun := fun b ↦ ULift.up (sBar₀ b.down), map_zero' := ULift.ext (map_zero _),
        map_add' := fun _ _ ↦ ULift.ext (map_add _ _ _),
        map_mul' := fun _ _ ↦ ULift.ext (map_mul _ _ _),
        map_smul' := fun _ _ ↦ ULift.ext (map_smul _ _ _) }
    let k : X ⟶ A := NonAssocVarietyCat.homMk F I kHom
    let f : A ⟶ B := NonAssocVarietyCat.homMk F I fHom
    let s : B ⟶ A := NonAssocVarietyCat.homMk F I sHom
    have hkw : kHom ≫ fHom = 0 := NonAssocAlgCat.hom_ext fun x ↦ ULift.ext (x.down.2)
    have hsec : sHom ≫ fHom = 𝟙 B.obj :=
      NonAssocAlgCat.hom_ext fun b ↦ ULift.ext (DFunLike.congr_fun hfBar₀sBar₀ b.down)
    have hk_lim : IsLimit (KernelFork.ofι kHom hkw) :=
      KernelFork.IsLimit.ofι kHom hkw
        (fun g hg ↦ NonAssocAlgCat.ofHom
          { toFun := fun w ↦ ULift.up ⟨(g w).down,
              (congr_arg ULift.down (ConcreteCategory.congr_hom hg w))⟩,
            map_zero' := ULift.ext (Subtype.ext (congr_arg ULift.down (map_zero g.hom))),
            map_add' := fun w₁ w₂ ↦
              ULift.ext (Subtype.ext (congr_arg ULift.down (map_add g.hom w₁ w₂))),
            map_mul' := fun w₁ w₂ ↦
              ULift.ext (Subtype.ext (congr_arg ULift.down (map_mul g.hom w₁ w₂))),
            map_smul' := fun c w ↦
              ULift.ext (Subtype.ext (congr_arg ULift.down (map_smul g.hom c w))) })
        (fun _ _ ↦ NonAssocAlgCat.hom_ext fun _ ↦ rfl)
        (fun _ _ _ hm ↦ NonAssocAlgCat.hom_ext fun w ↦
          ULift.ext (Subtype.ext (congr_arg ULift.down (ConcreteCategory.congr_hom hm w))))
    have hex : IsSplitShortExact k f s :=
      NonAssocVarietyCat.isSplitShortExact_of_hom F I ⟨hkw, ⟨hk_lim⟩, hsec⟩
    let E : SplitExtCat X :=
      { A := A, B := B, k := k, α := f, β := s,
        w := hex.w, isKernel := hex.isKernel, sec := hex.sec }
    obtain ⟨T, hT, ⟨φ⟩⟩ := hAA X E
    let yBar₀ : B₀ := freeVarietyMk F I (Fin 2) (of F 0)
    let yBar : B.obj := ULift.up yBar₀
    let SSub : NonUnitalSubalgebra F B.obj := NonUnitalAlgebra.adjoin F ({yBar} : Set B.obj)
    let S : NonAssocVarietyCat.{max u v} F I :=
      NonAssocVarietyCat.of F I SSub (B.property.subalgebra SSub)
    let ιS : S ⟶ B :=
      NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonUnitalSubalgebraClass.subtype SSub))
    have hann : ∀ (w : SSub) (ξ : X.obj),
        s.hom w.1 * k.hom ξ = 0 ∧ k.hom ξ * s.hom w.1 = 0 := by
      intro w ξ
      let S₀ := NonUnitalAlgebra.adjoin F ({yBar₀} : Set B₀)
      have hw₀ : w.1.down ∈ S₀ := by
        suffices ∀ z ∈ SSub, z.down ∈ S₀ from this w.1 w.2
        intro z hz
        induction hz using NonUnitalAlgebra.adjoin_induction with
        | mem u hu =>
            rcases Set.mem_singleton_iff.mp hu with rfl
            exact NonUnitalAlgebra.self_mem_adjoin_singleton F yBar₀
        | zero => exact zero_mem _
        | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
        | smul c _ _ ih => exact SMulMemClass.smul_mem c ih
        | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
      obtain ⟨wFree, hwFree, hwFree_eq⟩ := adjoin_of_zero_lift_eq hw₀
      obtain ⟨u, hu_eq⟩ := NonAssocIdeal.Quotient.mk_surjective J₃ (k₀ ξ.down)
      have hu_ker : fBar₀ (NonAssocIdeal.Quotient.mk J₃ u) = 0 := hu_eq.symm ▸ ξ.down.2
      have hfu_mem : f₀ u ∈ verbalIdeal F I (Fin 2) := by
        rw [← freeVarietyMk_eq_zero_iff F I (Fin 2)]
        exact hu_ker
      let u₀ : FreeNonUnitalNonAssocAlgebra F (Fin 3) := u - s₀ (f₀ u)
      have hu₀_ker : u₀ ∈ NonAssocIdeal.ker f₀ := by
        rw [NonAssocIdeal.mem_ker]
        change f₀ (u - s₀ (f₀ u)) = 0
        rw [map_sub]
        have hc := DFunLike.congr_fun hf₀s₀ (f₀ u)
        change f₀ (s₀ (f₀ u)) = f₀ u at hc
        rw [hc, sub_self]
      have hu₀_eq : NonAssocIdeal.Quotient.mk J₃ u₀ = k₀ ξ.down := by
        rw [← hu_eq]
        change NonAssocIdeal.Quotient.mk J₃ (u - s₀ (f₀ u)) = NonAssocIdeal.Quotient.mk J₃ u
        rw [map_sub, sub_eq_self, NonAssocIdeal.Quotient.mk_eq_zero_iff]
        exact (le_sup_left : verbalIdeal F I (Fin 3) ≤ J₃) (map_mem_verbalIdeal F I s₀ hfu_mem)
      have hs_eq : sBar₀ w.1.down = NonAssocIdeal.Quotient.mk J₃ (s₀ wFree) := by
        rw [← hwFree_eq]; rfl
      have hsw_mem := map_s0_adjoin_of_zero hwFree
      have hmul1 : s₀ wFree * u₀ ∈ J₃ :=
        (le_sup_right : kerFin3ProjTwoIdeal F ≤ J₃)
          (NonAssocIdeal.subset_span ⟨s₀ wFree, hsw_mem, u₀, hu₀_ker, Or.inl rfl⟩)
      have hmul2 : u₀ * s₀ wFree ∈ J₃ :=
        (le_sup_right : kerFin3ProjTwoIdeal F ≤ J₃)
          (NonAssocIdeal.subset_span ⟨s₀ wFree, hsw_mem, u₀, hu₀_ker, Or.inr rfl⟩)
      refine ⟨ULift.ext ?_, ULift.ext ?_⟩
      · change sBar₀ w.1.down * k₀ ξ.down = 0
        rw [hs_eq, ← hu₀_eq, ← map_mul, NonAssocIdeal.Quotient.mk_eq_zero_iff]
        exact hmul1
      · change k₀ ξ.down * sBar₀ w.1.down = 0
        rw [hs_eq, ← hu₀_eq, ← map_mul, NonAssocIdeal.Quotient.mk_eq_zero_iff]
        exact hmul2
    let z0 : S.obj →ₗ[F] X.obj →ₗ[F] X.obj := 0
    let z0' : X.obj →ₗ[F] S.obj →ₗ[F] X.obj := 0
    have hTriv_sat : SatisfiesIdentities I (NonAssocSemidirect S.obj X.obj z0 z0') := by
      let eqv : NonAssocSemidirect S.obj X.obj z0 z0' ≃ₙₐ[F] S.obj × X.obj :=
        { toFun := fun p ↦ (p.fst, p.snd)
          invFun := fun p ↦ ⟨p.1, p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun p q ↦ Prod.ext rfl (by simp [z0, z0'])
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact (satisfiesIdentities_congr eqv I).mpr
        (satisfiesIdentities_prod_iff.mpr ⟨S.property, X.property⟩)
    let A_triv := NonAssocVarietyCat.of F I (NonAssocSemidirect S.obj X.obj z0 z0') hTriv_sat
    let hex_triv : IsSplitShortExact
        (NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inr z0 z0')) :
          X ⟶ A_triv)
        (NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonAssocSemidirect.fstHom z0 z0')) :
          A_triv ⟶ S)
        (NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inl z0 z0')) :
          S ⟶ A_triv) :=
      NonAssocVarietyCat.isSplitShortExact_of_hom F I
        (NonAssocSemidirect.splitExt z0 z0').isSplitShortExact
    let E_triv : SplitExtCat X :=
      { A := A_triv, B := S,
        k := NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inr z0 z0')),
        α := NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonAssocSemidirect.fstHom z0 z0')),
        β := NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inl z0 z0')),
        w := hex_triv.w, isKernel := hex_triv.isKernel, sec := hex_triv.sec }
    let ψ₁ : E_triv ⟶ T :=
      { θ := NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom
          { toFun := fun p ↦ T.k.hom p.snd
            map_zero' := map_zero T.k.hom.hom
            map_add' := fun p q ↦ map_add T.k.hom.hom p.snd q.snd
            map_mul' := fun p q ↦ by
              change T.k.hom (p.snd * q.snd + z0 p.fst q.snd + z0' p.snd q.fst) = _
              simp only [z0, z0', LinearMap.zero_apply, add_zero]
              exact map_mul T.k.hom.hom p.snd q.snd
            map_smul' := fun c p ↦ map_smul T.k.hom.hom c p.snd })
        g := (0 : S ⟶ T.B)
        comm_k := NonAssocVarietyCat.hom_ext F I (NonAssocAlgCat.hom_ext fun _ ↦ rfl)
        comm_α := by
          refine NonAssocVarietyCat.hom_ext F I (NonAssocAlgCat.hom_ext fun p ↦ ?_)
          have hw : (T.k ≫ T.α).hom p.snd = (0 : X ⟶ T.B).hom p.snd :=
            congr_arg (fun m ↦ m.hom p.snd) T.w
          exact hw
        comm_β := by
          refine NonAssocVarietyCat.hom_ext F I (NonAssocAlgCat.hom_ext fun b ↦ ?_)
          change T.β.hom ((0 : S ⟶ T.B).hom b) = T.k.hom 0
          have hz : (0 : S ⟶ T.B).hom b = 0 := rfl
          rw [hz, map_zero, map_zero] }
    let ψ₂ : E_triv ⟶ T :=
      { θ := NonAssocVarietyCat.homMk F I (NonAssocAlgCat.ofHom
          { toFun := fun p ↦ T.β.hom (φ.g.hom p.fst.1) + T.k.hom p.snd
            map_zero' := by
              change T.β.hom (φ.g.hom ((0 : SSub) : B.obj)) + T.k.hom 0 = 0
              rw [ZeroMemClass.coe_zero, map_zero, map_zero, map_zero, add_zero]
            map_add' := fun p q ↦ by
              change T.β.hom (φ.g.hom (p.fst.1 + q.fst.1)) + T.k.hom (p.snd + q.snd) = _
              rw [map_add, map_add, map_add]; abel
            map_mul' := fun p q ↦ by
              change T.β.hom (φ.g.hom (p.fst.1 * q.fst.1)) +
                  T.k.hom (p.snd * q.snd + z0 p.fst q.snd + z0' p.snd q.fst) =
                (T.β.hom (φ.g.hom p.fst.1) + T.k.hom p.snd) *
                  (T.β.hom (φ.g.hom q.fst.1) + T.k.hom q.snd)
              simp only [z0, z0', LinearMap.zero_apply, add_zero]
              have hc1 : T.β.hom (φ.g.hom p.fst.1) = φ.θ.hom (E.β.hom p.fst.1) :=
                congr_arg (fun m ↦ m.hom p.fst.1) φ.comm_β
              have hc2 : T.k.hom q.snd = φ.θ.hom (E.k.hom q.snd) :=
                (congr_arg (fun m ↦ m.hom q.snd) φ.comm_k).symm
              have hc3 : T.k.hom p.snd = φ.θ.hom (E.k.hom p.snd) :=
                (congr_arg (fun m ↦ m.hom p.snd) φ.comm_k).symm
              have hc4 : T.β.hom (φ.g.hom q.fst.1) = φ.θ.hom (E.β.hom q.fst.1) :=
                congr_arg (fun m ↦ m.hom q.fst.1) φ.comm_β
              have hcross1 : T.β.hom (φ.g.hom p.fst.1) * T.k.hom q.snd = 0 := by
                rw [hc1, hc2, ← map_mul φ.θ.hom.hom, (hann p.fst q.snd).1, map_zero]
              have hcross2 : T.k.hom p.snd * T.β.hom (φ.g.hom q.fst.1) = 0 := by
                rw [hc3, hc4, ← map_mul φ.θ.hom.hom, (hann q.fst p.snd).2, map_zero]
              rw [map_mul, map_mul, map_mul, add_mul, mul_add, mul_add, hcross1, hcross2]
              abel
            map_smul' := fun c p ↦ by
              change T.β.hom (φ.g.hom (c • p.fst.1)) + T.k.hom (c • p.snd) = _
              rw [map_smul, map_smul, map_smul, smul_add]; rfl })
        g := ιS ≫ φ.g
        comm_k := by
          refine NonAssocVarietyCat.hom_ext F I (NonAssocAlgCat.hom_ext fun x ↦ ?_)
          change T.β.hom (φ.g.hom 0) + T.k.hom x = T.k.hom x
          rw [map_zero, map_zero, zero_add]
        comm_α := by
          refine NonAssocVarietyCat.hom_ext F I (NonAssocAlgCat.hom_ext fun p ↦ ?_)
          change T.α.hom (T.β.hom (φ.g.hom p.fst.1) + T.k.hom p.snd) = φ.g.hom p.fst.1
          have hs : T.α.hom (T.β.hom (φ.g.hom p.fst.1)) = φ.g.hom p.fst.1 :=
            congr_arg (fun (m : T.B ⟶ T.B) ↦ m.hom (φ.g.hom p.fst.1)) T.sec
          have hw : T.α.hom (T.k.hom p.snd) = 0 :=
            congr_arg (fun (m : X ⟶ T.B) ↦ m.hom p.snd) T.w
          rw [map_add, hs, hw, add_zero]
        comm_β := by
          refine NonAssocVarietyCat.hom_ext F I (NonAssocAlgCat.hom_ext fun b ↦ ?_)
          change T.β.hom (φ.g.hom b.1) = T.β.hom (φ.g.hom b.1) + T.k.hom 0
          rw [map_zero, add_zero] }
    have hψ : ψ₁ = ψ₂ := hT.hom_ext ψ₁ ψ₂
    have hyBar_zero : φ.g.hom yBar = 0 := by
      have hg := congr_arg (fun (m : E_triv ⟶ T) ↦
        m.g.hom ⟨yBar, NonUnitalAlgebra.self_mem_adjoin_singleton F yBar⟩) hψ
      change 0 = φ.g.hom yBar at hg
      exact hg.symm
    let zBar : B.obj := ULift.up (freeVarietyMk F I (Fin 2) (of F 1))
    have hyz_zero : φ.g.hom (yBar * zBar) = 0 := by
      rw [map_mul, hyBar_zero, zero_mul]
    have hx0_ker : of F (0 : Fin 3) ∈ NonAssocIdeal.ker f₀ := by
      rw [NonAssocIdeal.mem_ker]; exact fin3ProjTwoHom_of_zero F
    have hx0_mem : NonAssocIdeal.Quotient.mk J₃ (of F (0 : Fin 3)) ∈ X₀_ideal := by
      change fBar₀ (NonAssocIdeal.Quotient.mk J₃ (of F 0)) = 0
      change freeVarietyMk F I (Fin 2) (f₀ (of F 0)) = 0
      rw [NonAssocIdeal.mem_ker.mp hx0_ker, map_zero]
    let xBar : X.obj := ULift.up ⟨NonAssocIdeal.Quotient.mk J₃ (of F 0), hx0_mem⟩
    have hul_mem : NonAssocIdeal.Quotient.mk J₃ (of F (0 : Fin 3) * (of F 1 * of F 2)) ∈
        X₀_ideal := by
      change freeVarietyMk F I (Fin 2) (f₀ (of F 0 * (of F 1 * of F 2))) = 0
      rw [map_mul, NonAssocIdeal.mem_ker.mp hx0_ker, zero_mul, map_zero]
    have hum_mem : NonAssocIdeal.Quotient.mk J₃ ((of F (1 : Fin 3) * of F 2) * of F 0) ∈
        X₀_ideal := by
      change freeVarietyMk F I (Fin 2) (f₀ ((of F 1 * of F 2) * of F 0)) = 0
      rw [map_mul, NonAssocIdeal.mem_ker.mp hx0_ker, mul_zero, map_zero]
    let uLam : X.obj := ULift.up
      ⟨NonAssocIdeal.Quotient.mk J₃ (of F 0 * (of F 1 * of F 2)), hul_mem⟩
    let uMu : X.obj := ULift.up
      ⟨NonAssocIdeal.Quotient.mk J₃ ((of F 1 * of F 2) * of F 0), hum_mem⟩
    have hkul : E.k.hom uLam = E.k.hom xBar * E.β.hom (yBar * zBar) := by
      refine ULift.ext ?_
      change NonAssocIdeal.Quotient.mk J₃ (of F 0 * (of F 1 * of F 2)) =
        NonAssocIdeal.Quotient.mk J₃ (of F 0) *
          sBar₀ (freeVarietyMk F I (Fin 2) (of F 0) * freeVarietyMk F I (Fin 2) (of F 1))
      rw [← map_mul (freeVarietyMk F I (Fin 2))]
      change _ = NonAssocIdeal.Quotient.mk J₃ (of F 0) *
        NonAssocIdeal.Quotient.mk J₃ (s₀ (of F 0 * of F 1))
      rw [map_mul s₀, ← map_mul (NonAssocIdeal.Quotient.mk J₃)]
      simp [s₀]
    have hkum : E.k.hom uMu = E.β.hom (yBar * zBar) * E.k.hom xBar := by
      refine ULift.ext ?_
      change NonAssocIdeal.Quotient.mk J₃ ((of F 1 * of F 2) * of F 0) =
        sBar₀ (freeVarietyMk F I (Fin 2) (of F 0) * freeVarietyMk F I (Fin 2) (of F 1)) *
          NonAssocIdeal.Quotient.mk J₃ (of F 0)
      rw [← map_mul (freeVarietyMk F I (Fin 2))]
      change _ = NonAssocIdeal.Quotient.mk J₃ (s₀ (of F 0 * of F 1)) *
        NonAssocIdeal.Quotient.mk J₃ (of F 0)
      rw [map_mul s₀, ← map_mul (NonAssocIdeal.Quotient.mk J₃)]
      simp [s₀]
    have : Mono T.k.hom :=
      (NonAssocVarietyCat.mapSplitShortExact F I T.toSplitShortExact).mono_k
    have hinjTk : Function.Injective T.k.hom := NonAssocAlgCat.injective_of_mono T.k.hom
    have hTk_ul : T.k.hom uLam = 0 := by
      have hc := (congr_arg (fun m ↦ m.hom uLam) φ.comm_k).symm
      change T.k.hom uLam = φ.θ.hom (E.k.hom uLam) at hc
      rw [hc, hkul, map_mul φ.θ.hom.hom,
        show φ.θ.hom (E.β.hom (yBar * zBar)) = T.β.hom (φ.g.hom (yBar * zBar)) from
          (congr_arg (fun m ↦ m.hom (yBar * zBar)) φ.comm_β).symm,
        hyz_zero, map_zero, mul_zero]
    have hTk_um : T.k.hom uMu = 0 := by
      have hc := (congr_arg (fun m ↦ m.hom uMu) φ.comm_k).symm
      change T.k.hom uMu = φ.θ.hom (E.k.hom uMu) at hc
      rw [hc, hkum, map_mul φ.θ.hom.hom,
        show φ.θ.hom (E.β.hom (yBar * zBar)) = T.β.hom (φ.g.hom (yBar * zBar)) from
          (congr_arg (fun m ↦ m.hom (yBar * zBar)) φ.comm_β).symm,
        hyz_zero, map_zero, zero_mul]
    have hul_zero : uLam = 0 := hinjTk (hTk_ul.trans (map_zero T.k.hom.hom).symm)
    have hum_zero : uMu = 0 := hinjTk (hTk_um.trans (map_zero T.k.hom.hom).symm)
    have hmem_lam : of F (0 : Fin 3) * (of F 1 * of F 2) ∈ J₃ := by
      rw [← NonAssocIdeal.Quotient.mk_eq_zero_iff]
      exact congr_arg (fun (u : X.obj) ↦ u.down.1) hul_zero
    have hmem_mu : (of F (1 : Fin 3) * of F 2) * of F 0 ∈ J₃ := by
      rw [← NonAssocIdeal.Quotient.mk_eq_zero_iff]
      exact congr_arg (fun (u : X.obj) ↦ u.down.1) hum_zero
    rcases NonAssocIdeal.mem_sup.mp hmem_lam with ⟨f₁, hf₁, g₁, hg₁, hfg₁⟩
    rcases NonAssocIdeal.mem_sup.mp hmem_mu with ⟨f₂, hf₂, g₂, hg₂, hfg₂⟩
    obtain ⟨lam, hlam_eq⟩ := homogeneousProj_three_inclExclFilter_eq_sum_lambdaMuBasisTerm F hg₁
    obtain ⟨mu, hmu_eq⟩ := homogeneousProj_three_inclExclFilter_eq_sum_lambdaMuBasisTerm F hg₂
    have hf₁_deg3 :=
      (homogeneousProj_mem_verbalIdeal_le_three (Fin 3) hI hdeg
        (inclExclFilter_mem_verbalIdeal F hf₁)).2.2
    have hf₂_deg3 :=
      (homogeneousProj_mem_verbalIdeal_le_three (Fin 3) hI hdeg
        (inclExclFilter_mem_verbalIdeal F hf₂)).2.2
    refine ⟨⟨lam, mu⟩, ?_, ?_⟩
    · have heq : lambdaRulePoly ⟨lam, mu⟩ =
          PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj F (Fin 3) 3
            (inclExclFilter F f₁) := by
        change of F 0 * (of F 1 * of F 2) - ∑ j : Fin 8, lam j • lambdaMuBasisTerm F j = _
        rw [← deg_x0_x1_x2_eq_three F, ← mul_x0_x1_x2_single F, ← hfg₁, map_add, map_add,
          hlam_eq, add_sub_cancel_right]
      rw [heq]; exact hf₁_deg3
    · have heq : muRulePoly ⟨lam, mu⟩ =
          PaperLib.FreeNonUnitalNonAssocAlgebra.homogeneousProj F (Fin 3) 3
            (inclExclFilter F f₂) := by
        change (of F 1 * of F 2) * of F 0 - ∑ j : Fin 8, mu j • lambdaMuBasisTerm F j = _
        rw [← deg_x1_x2_x0_eq_three F, ← mul_x1_x2_x0_single F, ← hfg₂, map_add, map_add,
          hmu_eq, add_sub_cancel_right]
      rw [heq]; exact hf₂_deg3

/-- **Necessity of the `λ/μ`-rules (arbitrary-universe form)**: if
`NonAssocVarietyCat.{max u v} F I` is action accessible for a homogeneous identity family `I` over
a field `F : Type u`, then there exist `rules : LambdaMuRules F` satisfied identically in every
`F`-algebra in any universe `w` satisfying `I`. -/
theorem exists_lambdaMuRules_forall_universe_of_isActionAccessible
    {F : Type u} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))}
    (hI : IsHomogeneousSet I)
    (hAA : IsActionAccessible (NonAssocVarietyCat.{max u v} F I)) :
    ∃ rules : LambdaMuRules F,
      ∀ (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
        [IsScalarTower F A A] [SMulCommClass F A A],
        SatisfiesIdentities I A → SatisfiesIdentities rules.identities A := by
  obtain ⟨rules, hlam, hmu⟩ := exists_lambdaMuRules_mem_verbalIdeal_of_isActionAccessible hI hAA
  refine ⟨rules, fun A _ _ _ _ hA ↦ ?_⟩
  rintro x (rfl | rfl)
  · exact satisfiesIdentity_of_mem_verbalIdeal F I hA hlam
  · exact satisfiesIdentity_of_mem_verbalIdeal F I hA hmu

/-- **GMTVV Action Accessibility Theorem (verbal ideal form)**: over a field `F : Type u`, a
homogeneous variety `NonAssocVarietyCat.{max u v} F I` is action accessible if and only if there
exist `rules : LambdaMuRules F` with
`lambdaRulePoly rules, muRulePoly rules ∈ verbalIdeal F I (Fin 3)`. -/
theorem isActionAccessible_iff_exists_lambdaMuRules_mem_verbalIdeal
    {F : Type u} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))}
    (hI : IsHomogeneousSet I) :
    IsActionAccessible (NonAssocVarietyCat.{max u v} F I) ↔
      ∃ rules : LambdaMuRules F,
        lambdaRulePoly rules ∈ verbalIdeal F I (Fin 3) ∧
        muRulePoly rules ∈ verbalIdeal F I (Fin 3) := by
  refine ⟨fun hAA ↦ exists_lambdaMuRules_mem_verbalIdeal_of_isActionAccessible hI hAA, ?_⟩
  rintro ⟨rules, hlam, hmu⟩
  refine isActionAccessible_of_lambdaMuRules ⟨rules, fun A _ _ _ _ hA ↦ ?_⟩
  rintro x (rfl | rfl)
  · exact satisfiesIdentity_of_mem_verbalIdeal F I hA hlam
  · exact satisfiesIdentity_of_mem_verbalIdeal F I hA hmu

/-- **GMTVV Action Accessibility Theorem**: over a field `F : Type u`, a homogeneous variety
`NonAssocVarietyCat.{max u v} F I` is action accessible if and only if there exist `λ/μ`-rules
`rules : LambdaMuRules F` holding identically throughout the variety. -/
theorem isActionAccessible_iff_exists_lambdaMuRules
    {F : Type u} [Field F]
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))}
    (hI : IsHomogeneousSet I) :
    IsActionAccessible (NonAssocVarietyCat.{max u v} F I) ↔
      ∃ rules : LambdaMuRules F,
        ∀ (A : Type (max u v)) [NonUnitalNonAssocRing A] [Module F A]
          [IsScalarTower F A A] [SMulCommClass F A A],
          SatisfiesIdentities I A → SatisfiesIdentities rules.identities A := by
  refine ⟨fun hAA ↦ ?_, isActionAccessible_of_lambdaMuRules⟩
  obtain ⟨rules, hrules⟩ := exists_lambdaMuRules_forall_universe_of_isActionAccessible hI hAA
  exact ⟨rules, fun A _ _ _ _ hA ↦ hrules A hA⟩

end NecessityAndMain

/-! ### 3. Standard Action Accessible Varieties and Non-Accessible Witnesses -/

section StandardExamples

universe v u

section AccessibleVarieties

variable (R : Type u) [CommRing R]

/-- The variety of associative `R`-algebras is action accessible over any commutative ring `R`. -/
theorem isActionAccessible_assocIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (assocIdentities R)) := by
  let rules : LambdaMuRules R :=
    { lam := fun j ↦ if j = 0 then 1 else 0
      mu := fun j ↦ if j = 7 then 1 else 0 }
  refine isActionAccessible_of_lambdaMuRules ⟨rules, fun A _ _ _ _ hA ↦ ?_⟩
  have hass := satisfiesIdentities_assocIdentities_iff.mp hA
  refine (satisfiesIdentities_lambdaMuRules_iff rules).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [Fin.sum_univ_eight, lambdaMuBasisEval_zero]
    simp [rules, hass x y z]
  · rw [Fin.sum_univ_eight, lambdaMuBasisEval_seven]
    simp [rules, hass y z x]

/-- The variety of commutative associative `R`-algebras is action accessible over any commutative
ring `R`. -/
theorem isActionAccessible_cassocIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (cassocIdentities R)) := by
  refine isActionAccessible_of_lambdaMuRules
    ⟨LambdaMuRules.ofEpsComm (1 : R) 1 0, fun A _ _ _ _ hA ↦ ?_⟩
  obtain ⟨hcom, hass⟩ := satisfiesIdentities_cassocIdentities_iff.mp hA
  refine (satisfiesIdentities_ofEpsComm_iff 1 1 0).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp [hass x y z]
  · simp [hcom (y * z) x, hass x y z]

/-- The variety of alternative `R`-algebras is action accessible over any commutative ring `R`. -/
theorem isActionAccessible_altIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (altIdentities R)) := by
  let rules : LambdaMuRules R :=
    { lam := fun j ↦ match j with | 0 => 1 | 1 => 1 | 6 => -1 | _ => 0
      mu := fun j ↦ match j with | 1 => -1 | 6 => 1 | 7 => 1 | _ => 0 }
  refine isActionAccessible_of_lambdaMuRules ⟨rules, fun A _ _ _ _ hA ↦ ?_⟩
  have hAlt : IsAlternative A := satisfiesIdentities_altIdentities_iff.mp hA
  refine (satisfiesIdentities_lambdaMuRules_iff rules).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have hleft := _root_.associator_add_swap_left x y z
    simp only [_root_.associator_apply] at hleft
    have heq : x * (y * z) = (x * y) * z + (y * x) * z - y * (x * z) := by
      refine sub_eq_zero.mp ?_
      calc
        x * (y * z) - (x * y * z + y * x * z - y * (x * z)) =
            -((x * y * z - x * (y * z)) + (y * x * z - y * (x * z))) := by abel
        _ = 0 := by rw [hleft, neg_zero]
    rw [Fin.sum_univ_eight, lambdaMuBasisEval_zero, lambdaMuBasisEval_one, lambdaMuBasisEval_six]
    simp only [rules, one_smul, zero_smul, neg_smul, add_zero]
    rw [heq]; abel
  · have hright := _root_.associator_add_swap_right y z x
    simp only [_root_.associator_apply] at hright
    have heq : (y * z) * x = -((y * x) * z) + y * (x * z) + y * (z * x) := by
      refine sub_eq_zero.mp ?_
      calc
        y * z * x - (-(y * x * z) + y * (x * z) + y * (z * x)) =
            (y * z * x - y * (z * x)) + (y * x * z - y * (x * z)) := by abel
        _ = 0 := hright
    rw [Fin.sum_univ_eight, lambdaMuBasisEval_one, lambdaMuBasisEval_six, lambdaMuBasisEval_seven]
    simp only [rules, one_smul, zero_smul, neg_smul, add_zero, zero_add]
    rw [heq]

/-- The variety of operadic Lie `R`-algebras is action accessible over any commutative ring `R`. -/
theorem isActionAccessible_lieOperadicIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (lieOperadicIdentities R)) := by
  refine isActionAccessible_of_lambdaMuRules
    ⟨LambdaMuRules.ofEpsComm (-1 : R) 1 (-1), fun A _ _ _ _ hA ↦ ?_⟩
  obtain ⟨hacom, hjac⟩ := satisfiesIdentities_lieOperadicIdentities_iff.mp hA
  refine (satisfiesIdentities_ofEpsComm_iff (-1 : R) 1 (-1)).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 : y * (z * x) = -(z * x * y) := eq_neg_of_add_eq_zero_left (hacom y (z * x))
    have h2 : z * (x * y) = -(x * y * z) := eq_neg_of_add_eq_zero_left (hacom z (x * y))
    have h3 : z * x = -(x * z) := eq_neg_of_add_eq_zero_left (hacom z x)
    have hj := hjac x y z
    rw [h1, h2, h3, neg_mul, neg_neg] at hj
    have heq : x * (y * z) = x * y * z - x * z * y := by
      refine sub_eq_zero.mp ?_
      calc
        x * (y * z) - (x * y * z - x * z * y) = x * (y * z) + x * z * y + -(x * y * z) := by abel
        _ = 0 := hj
    simp [heq, sub_eq_add_neg]
  · have hx := eq_neg_of_add_eq_zero_left (hacom (y * z) x)
    have h1 : y * (z * x) = -(z * x * y) := eq_neg_of_add_eq_zero_left (hacom y (z * x))
    have h2 : z * (x * y) = -(x * y * z) := eq_neg_of_add_eq_zero_left (hacom z (x * y))
    have h3 : z * x = -(x * z) := eq_neg_of_add_eq_zero_left (hacom z x)
    have hj := hjac x y z
    rw [h1, h2, h3, neg_mul, neg_neg] at hj
    have heq : y * z * x = -(x * y * z) + x * z * y := by
      refine sub_eq_zero.mp ?_
      calc
        y * z * x - (-(x * y * z) + x * z * y) =
            -(x * (y * z) + x * z * y + -(x * y * z)) := by rw [hx]; abel
        _ = 0 := by rw [hj, neg_zero]
    simp [heq]

/-- The variety of Jacobi--Jordan `R`-algebras is action accessible over any commutative ring `R`.
-/
theorem isActionAccessible_jacobiJordanIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (jacobiJordanIdentities R)) := by
  refine isActionAccessible_of_lambdaMuRules
    ⟨LambdaMuRules.ofEpsComm (1 : R) (-1) (-1), fun A _ _ _ _ hA ↦ ?_⟩
  obtain ⟨hcom, hjac⟩ := satisfiesIdentities_jacobiJordanIdentities_iff.mp hA
  refine (satisfiesIdentities_ofEpsComm_iff (1 : R) (-1) (-1)).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 : y * (z * x) = x * z * y := by rw [hcom y (z * x), hcom z x]
    have h2 : z * (x * y) = x * y * z := hcom z (x * y)
    have hj := hjac x y z
    rw [h1, h2] at hj
    have heq : x * (y * z) = -(x * y * z) + -(x * z * y) := by
      refine sub_eq_zero.mp ?_
      calc
        x * (y * z) - (-(x * y * z) + -(x * z * y)) =
            x * (y * z) + x * z * y + x * y * z := by abel
        _ = 0 := hj
    simp [heq]
  · have h1 : y * (z * x) = x * z * y := by rw [hcom y (z * x), hcom z x]
    have h2 : z * (x * y) = x * y * z := hcom z (x * y)
    have hj := hjac x y z
    rw [h1, h2] at hj
    have heq : y * z * x = -(x * y * z) + -(x * z * y) := by
      refine sub_eq_zero.mp ?_
      calc
        y * z * x - (-(x * y * z) + -(x * z * y)) =
            x * (y * z) + x * z * y + x * y * z := by rw [hcom (y * z) x]; abel
        _ = 0 := hj
    simp [heq]

/-- The variety of right Leibniz `R`-algebras is action accessible over any commutative ring `R`.
-/
theorem isActionAccessible_rightLeibnizIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (rightLeibnizIdentities R)) := by
  let rules : LambdaMuRules R :=
    { lam := fun j ↦ match j with | 0 => 1 | 4 => -1 | _ => 0
      mu := fun j ↦ match j with | 1 => 1 | 7 => 1 | _ => 0 }
  refine isActionAccessible_of_lambdaMuRules ⟨rules, fun A _ _ _ _ hA ↦ ?_⟩
  have hL := satisfiesIdentities_rightLeibnizIdentities_iff.mp hA
  refine (satisfiesIdentities_lambdaMuRules_iff rules).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [Fin.sum_univ_eight, lambdaMuBasisEval_zero, lambdaMuBasisEval_four]
    simp only [rules, one_smul, zero_smul, neg_smul, add_zero]
    rw [hL x y z, sub_eq_add_neg]
  · rw [Fin.sum_univ_eight, lambdaMuBasisEval_one, lambdaMuBasisEval_seven]
    simp only [rules, one_smul, zero_smul, add_zero, zero_add]
    have heq := hL y z x
    exact eq_add_of_sub_eq' heq.symm

/-- The variety of anti-commutative anti-associative `R`-algebras is action accessible over any
commutative ring `R`. -/
theorem isActionAccessible_acaAssocIdentities :
    IsActionAccessible (NonAssocVarietyCat.{v} R (acaAssocIdentities R)) := by
  refine isActionAccessible_of_lambdaMuRules
    ⟨LambdaMuRules.ofEpsComm (-1 : R) (-1) 0, fun A _ _ _ _ hA ↦ ?_⟩
  obtain ⟨hacom, hass⟩ := satisfiesIdentities_acaAssocIdentities_iff.mp hA
  refine (satisfiesIdentities_ofEpsComm_iff (-1 : R) (-1) 0).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have heq : x * (y * z) = -(x * y * z) := eq_neg_of_add_eq_zero_left (hass x y z)
    simp [heq]
  · have hx := eq_neg_of_add_eq_zero_left (hacom (y * z) x)
    have heq : x * (y * z) = -(x * y * z) := eq_neg_of_add_eq_zero_left (hass x y z)
    simp [hx, heq]

end AccessibleVarieties

section NonAccessibleWitnesses

@[ext]
private structure CommNonAccessAlg (F : Type u) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F

private local instance (F : Type u) [Field F] : Zero (CommNonAccessAlg F) := ⟨⟨0, 0, 0, 0⟩⟩

private local instance (F : Type u) [Field F] : Add (CommNonAccessAlg F) :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩

private local instance (F : Type u) [Field F] : Neg (CommNonAccessAlg F) :=
  ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩

private local instance (F : Type u) [Field F] : Sub (CommNonAccessAlg F) :=
  ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩

private local instance (F : Type u) [Field F] : Mul (CommNonAccessAlg F) :=
  ⟨fun a b ↦ ⟨a.c1 * b.c2 + a.c2 * b.c1, 0, 0, a.c0 * b.c0⟩⟩

@[simp] private lemma commNonAccessAlg_zero_c0 {F : Type u} [Field F] :
    (0 : CommNonAccessAlg F).c0 = 0 := rfl

@[simp] private lemma commNonAccessAlg_zero_c1 {F : Type u} [Field F] :
    (0 : CommNonAccessAlg F).c1 = 0 := rfl

@[simp] private lemma commNonAccessAlg_zero_c2 {F : Type u} [Field F] :
    (0 : CommNonAccessAlg F).c2 = 0 := rfl

@[simp] private lemma commNonAccessAlg_zero_c3 {F : Type u} [Field F] :
    (0 : CommNonAccessAlg F).c3 = 0 := rfl

@[simp] private lemma commNonAccessAlg_add_c0 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a + b).c0 = a.c0 + b.c0 := rfl

@[simp] private lemma commNonAccessAlg_add_c1 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a + b).c1 = a.c1 + b.c1 := rfl

@[simp] private lemma commNonAccessAlg_add_c2 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a + b).c2 = a.c2 + b.c2 := rfl

@[simp] private lemma commNonAccessAlg_add_c3 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a + b).c3 = a.c3 + b.c3 := rfl

@[simp] private lemma commNonAccessAlg_neg_c0 {F : Type u} [Field F]
    (a : CommNonAccessAlg F) : (-a).c0 = -a.c0 := rfl

@[simp] private lemma commNonAccessAlg_neg_c1 {F : Type u} [Field F]
    (a : CommNonAccessAlg F) : (-a).c1 = -a.c1 := rfl

@[simp] private lemma commNonAccessAlg_neg_c2 {F : Type u} [Field F]
    (a : CommNonAccessAlg F) : (-a).c2 = -a.c2 := rfl

@[simp] private lemma commNonAccessAlg_neg_c3 {F : Type u} [Field F]
    (a : CommNonAccessAlg F) : (-a).c3 = -a.c3 := rfl

@[simp] private lemma commNonAccessAlg_sub_c0 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a - b).c0 = a.c0 - b.c0 := rfl

@[simp] private lemma commNonAccessAlg_sub_c1 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a - b).c1 = a.c1 - b.c1 := rfl

@[simp] private lemma commNonAccessAlg_sub_c2 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a - b).c2 = a.c2 - b.c2 := rfl

@[simp] private lemma commNonAccessAlg_sub_c3 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a - b).c3 = a.c3 - b.c3 := rfl

@[simp] private lemma commNonAccessAlg_mul_c0 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a * b).c0 = a.c1 * b.c2 + a.c2 * b.c1 := rfl

@[simp] private lemma commNonAccessAlg_mul_c1 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a * b).c1 = 0 := rfl

@[simp] private lemma commNonAccessAlg_mul_c2 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a * b).c2 = 0 := rfl

@[simp] private lemma commNonAccessAlg_mul_c3 {F : Type u} [Field F]
    (a b : CommNonAccessAlg F) : (a * b).c3 = a.c0 * b.c0 := rfl

private instance instNonUnitalNonAssocRingCommNonAccessAlg (F : Type u) [Field F] :
    NonUnitalNonAssocRing (CommNonAccessAlg F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp

private instance instModuleCommNonAccessAlg (F : Type u) [Field F] :
    Module F (CommNonAccessAlg F) where
  smul r a := ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

private instance instIsScalarTowerCommNonAccessAlg (F : Type u) [Field F] :
    IsScalarTower F (CommNonAccessAlg F) (CommNonAccessAlg F) where
  smul_assoc r a b := by
    ext
    · change (r * a.c1) * b.c2 + (r * a.c2) * b.c1 = r * (a.c1 * b.c2 + a.c2 * b.c1); ring
    · change (0 : F) = r * 0; rw [mul_zero]
    · change (0 : F) = r * 0; rw [mul_zero]
    · change (r * a.c0) * b.c0 = r * (a.c0 * b.c0); ring

private instance instSMulCommClassCommNonAccessAlg (F : Type u) [Field F] :
    SMulCommClass F (CommNonAccessAlg F) (CommNonAccessAlg F) where
  smul_comm r a b := by
    ext
    · change r * (a.c1 * b.c2 + a.c2 * b.c1) = a.c1 * (r * b.c2) + a.c2 * (r * b.c1); ring
    · change r * (0 : F) = 0; rw [mul_zero]
    · change r * (0 : F) = 0; rw [mul_zero]
    · change r * (a.c0 * b.c0) = a.c0 * (r * b.c0); ring

private lemma satisfiesIdentities_com_commNonAccessAlg (F : Type u) [Field F] :
    SatisfiesIdentities (comIdentities F) (CommNonAccessAlg F) := by
  rw [satisfiesIdentities_comIdentities_iff]
  intro a b
  ext
  · change a.c1 * b.c2 + a.c2 * b.c1 = b.c1 * a.c2 + b.c2 * a.c1; ring
  · rfl
  · rfl
  · change a.c0 * b.c0 = b.c0 * a.c0; ring

private lemma not_satisfiesIdentities_lambdaMuRules_commNonAccessAlg (F : Type u) [Field F]
    (rules : LambdaMuRules F) :
    ¬ SatisfiesIdentities rules.identities (CommNonAccessAlg F) := by
  intro h
  have hlam := ((satisfiesIdentities_lambdaMuRules_iff rules).mp h).1
  let e₀ : CommNonAccessAlg F := ⟨1, 0, 0, 0⟩
  let e₁ : CommNonAccessAlg F := ⟨0, 1, 0, 0⟩
  let e₂ : CommNonAccessAlg F := ⟨0, 0, 1, 0⟩
  have h01 : e₀ * e₁ = 0 := by ext <;> simp [e₀, e₁]
  have h10 : e₁ * e₀ = 0 := by ext <;> simp [e₀, e₁]
  have h02 : e₀ * e₂ = 0 := by ext <;> simp [e₀, e₂]
  have h20 : e₂ * e₀ = 0 := by ext <;> simp [e₀, e₂]
  have heval : ∀ j : Fin 8, lambdaMuBasisEval e₀ e₁ e₂ j = 0 := fun j ↦ by
    fin_cases j <;> dsimp
    · rw [lambdaMuBasisEval_zero]; simp [h01]
    · rw [lambdaMuBasisEval_one]; simp [h10]
    · rw [lambdaMuBasisEval_two]; simp [h01]
    · rw [lambdaMuBasisEval_three]; simp [h10]
    · rw [lambdaMuBasisEval_four]; simp [h02]
    · rw [lambdaMuBasisEval_five]; simp [h20]
    · rw [lambdaMuBasisEval_six]; simp [h02]
    · rw [lambdaMuBasisEval_seven]; simp [h20]
  have hEq := hlam e₀ e₁ e₂
  simp only [heval, smul_zero, Finset.sum_const_zero] at hEq
  have hc3 := congr_arg CommNonAccessAlg.c3 hEq
  have h12 : e₁ * e₂ = e₀ := by ext <;> simp [e₀, e₁, e₂]
  rw [h12] at hc3
  have h00 : (e₀ * e₀).c3 = (1 : F) := by simp [e₀]
  have hz0 : (0 : CommNonAccessAlg F).c3 = (0 : F) := rfl
  rw [h00, hz0] at hc3
  exact one_ne_zero hc3

/-- Over any field `F`, the variety of all non-associative `F`-algebras (`I = ∅`) is not action
accessible. -/
theorem not_isActionAccessible_empty (F : Type u) [Field F] :
    ¬ IsActionAccessible (NonAssocVarietyCat.{max u v} F ∅) := by
  intro hAA
  have hHom : IsHomogeneousSet (∅ : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra F (Fin k))) :=
    fun _ hx ↦ False.elim hx
  obtain ⟨rules, hrules⟩ := exists_lambdaMuRules_forall_universe_of_isActionAccessible hHom hAA
  exact not_satisfiesIdentities_lambdaMuRules_commNonAccessAlg F rules
    (hrules (CommNonAccessAlg F) fun _ hx ↦ False.elim hx)

/-- Over any field `F`, the variety of commutative non-associative `F`-algebras
(`I = comIdentities F`) is not action accessible. -/
theorem not_isActionAccessible_comIdentities (F : Type u) [Field F] :
    ¬ IsActionAccessible (NonAssocVarietyCat.{max u v} F (comIdentities F)) := by
  intro hAA
  have hHom : IsHomogeneousSet (comIdentities F) :=
    (isOperadicSet_comIdentities F).isHomogeneousSet
  obtain ⟨rules, hrules⟩ := exists_lambdaMuRules_forall_universe_of_isActionAccessible hHom hAA
  exact not_satisfiesIdentities_lambdaMuRules_commNonAccessAlg F rules
    (hrules (CommNonAccessAlg F) (satisfiesIdentities_com_commNonAccessAlg F))

end NonAccessibleWitnesses

end StandardExamples

end PaperLib.NonAssocVariety
