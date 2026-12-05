/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.InfinitesimalCharacter
public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.PicardAtiyah

/-!
# Baer Pushouts, Atiyah Momentum Lifts, and Twisted Differential Operators

Baer pushouts `BaerPushout ext λ` of `(A, R)`-Picard--Atiyah extensions along `λ : R`, Atiyah
momentum lifts `IsAtiyahLift`, Lie algebra `1`-cocycle torsors `IsAtiyahCocycle`, `λ`-twisted
Atiyah lifts `IsTwistedAtiyahLift`, associative TDO representations `IsTwistedTDORep` with induced
`1`-twisted pushout representations `BaerPushout.tdoRepOfTwisted`, and universal enveloping descent
to central reductions `PaperLib.Algebra.CentralReduction χ`. All results in this module (in
namespace `PaperLib.RepresentationTheory.Character`) are established under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

Inside `PaperLib.RepresentationTheory.Character`:

* `baerPushoutKer`, `BaerPushout`, `BaerPushout.mk'`, `BaerPushout.inl`, `BaerPushout.fstHom`,
  `BaerPushout.picardAtiyahExtension`, `BaerPushout.ofExt`, `BaerPushout.splitAtiyahHom`,
  `BaerPushout.splitAtiyahInv`: Baer pushout `λ_* E` of a Picard--Atiyah extension along `λ : R`
  and its canonical trivialization on `SplitAtiyah R A`.
* `IsAtiyahLift`, `IsAtiyahCocycle`, `liftDiffCocycle`, `twistAtiyahLift`, `IsTwistedAtiyahLift`,
  `BaerPushout.liftPushout`: untwisted and `λ`-twisted Atiyah momentum lifts and `1`-cocycles.
* `IsTwistedTDORep`, `BaerPushout.tdoRepOfTwisted`, `twistedTDOCentralReductionHom`: associative
  TDO representations and descended central-reduction homomorphisms.

## Main results

Inside `PaperLib.RepresentationTheory.Character`:

* `BaerPushout.ofExt_ι`, `BaerPushout.σ_ofExt`, `BaerPushout.splitAtiyahHom_comp_inv`,
  `BaerPushout.splitAtiyahInv_comp_hom`: pushout exactness and `SplitAtiyah` trivialization.
* `isAtiyahCocycle_liftDiffCocycle`, `existsUnique_cocycle_of_isAtiyahLift`,
  `isAtiyahLift_twistAtiyahLift`, `isTwistedAtiyahLift_liftPushout`,
  `existsUnique_cocycle_of_isTwistedAtiyahLift`, `isTwistedAtiyahLift_twistAtiyahLift`:
  `1`-cocycle torsor classification of untwisted and `λ`-twisted Atiyah lifts.
* `SplitAtiyah.isTwistedTDORep_toEnd`, `SplitAtiyah.not_isTwistedTDORep_zero`,
  `SplitAtiyah.exists_isTwistedTDORep_and_not`, `BaerPushout.isTwistedTDORep_tdoRepOfTwisted`,
  `lie_comp_apply_of_isTwistedTDORep`, `commute_enveloping_lift_center`,
  `enveloping_lift_center_mem_centralizer_range`, `enveloping_lift_sub_algebraMap_eq_zero`,
  `centralKernelIdeal_le_ker_enveloping_lift`, `existsUnique_twistedTDOCentralReductionHom`:
  twisted TDO identities, pushout equivalence, center commutation, and unique descent to central
  reductions `PaperLib.Algebra.CentralReduction χ`.

## References

* A. Beilinson and J. Bernstein, *A proof of Jantzen conjectures*, Adv. Soviet Math. 16(1),
  Amer. Math. Soc., 1993, 1-50, doi:10.1090/advsov/016.1/01.
* R. Hotta, K. Takeuchi, and T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*,
  Progress in Mathematics 236, Birkhäuser, 2008, doi:10.1007/978-0-8176-4523-6.
* [J. E. Humphreys, *Introduction to Lie algebras and representation theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, xii+169, Ch. V, MR323842.

## Tags

Lie--Rinehart algebra, Picard--Atiyah extension, Baer pushout, Atiyah lift, 1-cocycle,
twisted differential operator, central reduction
-/

public section

namespace PaperLib.RepresentationTheory.Character

open scoped LieRinehartAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Baer pushout of a Picard--Atiyah extension along `λ : R` -/

section BaerPushout

variable {R A E L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing E] [Module A E] [LieRingModule E A] [LieRinehartRing A E] [LieAlgebra R E]
  [LieRinehartAlgebra R A E]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

/-- Kernel `A`-submodule `{(ext.ι a, -(lam • a)) | a : A}` inside `E × A` defining the Baer
pushout of `ext` along `lam : R`. -/
def baerPushoutKer (ext : PicardAtiyahExtension R A E L) (lam : R) : Submodule A (E × A) where
  carrier := {p : E × A | ∃ a : A, p = (ext.ι a, -(lam • a))}
  zero_mem' := ⟨0, Prod.ext (by simp) (by simp)⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp [smul_add]; abel⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨c * a, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst]; rw [← ext.ι.map_smul, smul_eq_mul]
    · simp only [Prod.smul_snd, smul_eq_mul, Algebra.smul_def]; ring

/-- Baer pushout `λ_* E = (E × A) / {(ι a, -λ a)}` of a Picard--Atiyah extension `ext` along
multiplication by `lam : R` on `A`. -/
@[ext]
structure BaerPushout (ext : PicardAtiyahExtension R A E L) (lam : R) where
  /-- Underlying quotient class in `(E × A) ⧸ baerPushoutKer ext lam`. -/
  toQuot : (E × A) ⧸ baerPushoutKer ext lam

namespace BaerPushout

section Instances

variable {ext : PicardAtiyahExtension R A E L} {lam : R}

/-- Canonical quotient constructor `[e, b]` in `BaerPushout ext lam`. -/
def mk' (e : E) (b : A) : BaerPushout ext lam := ⟨Submodule.Quotient.mk (e, b)⟩

/-- Induction principle for `BaerPushout ext lam` on quotient representatives `mk' e b`. -/
@[elab_as_elim]
theorem induction_on {motive : BaerPushout ext lam → Prop} (q : BaerPushout ext lam)
    (h : ∀ (e : E) (b : A), motive (mk' e b)) : motive q := by
  rcases q with ⟨q⟩
  induction q using Submodule.Quotient.induction_on with | H p => exact h p.1 p.2

/-- Canonical underlying bijection between `BaerPushout ext lam` and the quotient module. -/
def equivQuot (ext : PicardAtiyahExtension R A E L) (lam : R) :
    BaerPushout ext lam ≃ ((E × A) ⧸ baerPushoutKer ext lam) :=
  ⟨toQuot, BaerPushout.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instZero : Zero (BaerPushout ext lam) := ⟨⟨0⟩⟩

instance instAdd : Add (BaerPushout ext lam) := ⟨fun q₁ q₂ ↦ ⟨q₁.toQuot + q₂.toQuot⟩⟩

instance instNeg : Neg (BaerPushout ext lam) := ⟨fun q ↦ ⟨-q.toQuot⟩⟩

instance instSub : Sub (BaerPushout ext lam) := ⟨fun q₁ q₂ ↦ ⟨q₁.toQuot - q₂.toQuot⟩⟩

instance instNSMul : SMul ℕ (BaerPushout ext lam) := ⟨fun n q ↦ ⟨n • q.toQuot⟩⟩

instance instZSMul : SMul ℤ (BaerPushout ext lam) := ⟨fun n q ↦ ⟨n • q.toQuot⟩⟩

@[simp, grind =] theorem toQuot_zero : (0 : BaerPushout ext lam).toQuot = 0 := (rfl)

@[simp, grind =] theorem toQuot_add (q₁ q₂ : BaerPushout ext lam) :
    (q₁ + q₂).toQuot = q₁.toQuot + q₂.toQuot := (rfl)

@[simp, grind =] theorem toQuot_neg (q : BaerPushout ext lam) :
    (-q).toQuot = -q.toQuot := (rfl)

@[simp, grind =] theorem toQuot_sub (q₁ q₂ : BaerPushout ext lam) :
    (q₁ - q₂).toQuot = q₁.toQuot - q₂.toQuot := (rfl)

instance instAddCommGroup : AddCommGroup (BaerPushout ext lam) :=
  Function.Injective.addCommGroup toQuot (fun _ _ h ↦ BaerPushout.ext h)
    (rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instInhabited : Inhabited (BaerPushout ext lam) := ⟨0⟩

instance instSMulR : SMul R (BaerPushout ext lam) := ⟨fun r q ↦ ⟨r • q.toQuot⟩⟩

instance instSMulA : SMul A (BaerPushout ext lam) := ⟨fun a q ↦ ⟨a • q.toQuot⟩⟩

@[simp, grind =] theorem toQuot_smulR (r : R) (q : BaerPushout ext lam) :
    (r • q).toQuot = r • q.toQuot := (rfl)

@[simp, grind =] theorem toQuot_smulA (a : A) (q : BaerPushout ext lam) :
    (a • q).toQuot = a • q.toQuot := (rfl)

instance instModuleR : Module R (BaerPushout ext lam) where
  one_smul q := BaerPushout.ext (by rw [toQuot_smulR, one_smul])
  mul_smul r s q := BaerPushout.ext (by simp only [toQuot_smulR, mul_smul])
  smul_zero r := BaerPushout.ext (by simp only [toQuot_smulR, toQuot_zero, smul_zero])
  smul_add r q₁ q₂ := BaerPushout.ext (by simp only [toQuot_smulR, toQuot_add, smul_add])
  add_smul r s q := BaerPushout.ext (by simp only [toQuot_smulR, toQuot_add, add_smul])
  zero_smul q := BaerPushout.ext (by simp only [toQuot_smulR, toQuot_zero, zero_smul])

instance instModuleA : Module A (BaerPushout ext lam) where
  one_smul q := BaerPushout.ext (by rw [toQuot_smulA, one_smul])
  mul_smul a b q := BaerPushout.ext (by simp only [toQuot_smulA, mul_smul])
  smul_zero a := BaerPushout.ext (by simp only [toQuot_smulA, toQuot_zero, smul_zero])
  smul_add a q₁ q₂ := BaerPushout.ext (by simp only [toQuot_smulA, toQuot_add, smul_add])
  add_smul a b q := BaerPushout.ext (by simp only [toQuot_smulA, toQuot_add, add_smul])
  zero_smul q := BaerPushout.ext (by simp only [toQuot_smulA, toQuot_zero, zero_smul])

instance instIsScalarTower : IsScalarTower R A (BaerPushout ext lam) :=
  ⟨fun r a q ↦ BaerPushout.ext (by simp only [toQuot_smulR, toQuot_smulA, smul_assoc])⟩

@[simp, grind =] theorem mk'_zero : mk' (ext := ext) (lam := lam) 0 0 = 0 := (rfl)

@[simp, grind =] theorem mk'_add (e₁ e₂ : E) (b₁ b₂ : A) :
    mk' (ext := ext) (lam := lam) (e₁ + e₂) (b₁ + b₂) = mk' e₁ b₁ + mk' e₂ b₂ := (rfl)

@[simp, grind =] theorem mk'_neg (e : E) (b : A) :
    mk' (ext := ext) (lam := lam) (-e) (-b) = -mk' e b := (rfl)

@[simp, grind =] theorem mk'_sub (e₁ e₂ : E) (b₁ b₂ : A) :
    mk' (ext := ext) (lam := lam) (e₁ - e₂) (b₁ - b₂) = mk' e₁ b₁ - mk' e₂ b₂ := (rfl)

@[simp, grind =] theorem mk'_smulR (r : R) (e : E) (b : A) :
    mk' (ext := ext) (lam := lam) (r • e) (r • b) = r • mk' e b := (rfl)

@[simp, grind =] theorem mk'_smulA (a : A) (e : E) (b : A) :
    mk' (ext := ext) (lam := lam) (a • e) (a * b) = a • mk' e b := (rfl)

/-- Equality criterion for representatives `[e₁, b₁] = [e₂, b₂]` in `BaerPushout ext lam`. -/
theorem mk'_eq_mk'_iff {e₁ e₂ : E} {b₁ b₂ : A} :
    mk' (ext := ext) (lam := lam) e₁ b₁ = mk' e₂ b₂ ↔
      ∃ a : A, e₁ - e₂ = ext.ι a ∧ b₁ - b₂ = -(lam • a) := by
  rw [BaerPushout.ext_iff]
  change Submodule.Quotient.mk (e₁, b₁) = Submodule.Quotient.mk (e₂, b₂) ↔ _
  rw [Submodule.Quotient.eq]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩,
    fun ⟨a, h₁, h₂⟩ ↦ ⟨a, Prod.ext h₁ h₂⟩⟩

/-- Pushout transfer relation `[ext.ι a, 0] = [0, lam • a]` in `BaerPushout ext lam`. -/
@[simp, grind =] theorem mk'_ι_zero (a : A) :
    mk' (ext := ext) (lam := lam) (ext.ι a) 0 = mk' 0 (lam • a) := by
  rw [mk'_eq_mk'_iff]
  exact ⟨a, by simp, by simp⟩

/-- Semidirect Lie bracket on `BaerPushout ext lam`. -/
instance instBracket : Bracket (BaerPushout ext lam) (BaerPushout ext lam) where
  bracket q₁ q₂ := Quotient.liftOn₂ q₁.toQuot q₂.toQuot
    (fun p₁ p₂ ↦ mk' (ext := ext) (lam := lam) ⁅p₁.1, p₂.1⁆
      (LieRinehartAlgebra.anchor R A L (ext.σ p₁.1) p₂.2 -
        LieRinehartAlgebra.anchor R A L (ext.σ p₂.1) p₁.2))
    (fun p₁ p₂ p₁' p₂' h₁ h₂ ↦ by
      change Submodule.quotientRel (baerPushoutKer ext lam) p₁ p₁' at h₁
      change Submodule.quotientRel (baerPushoutKer ext lam) p₂ p₂' at h₂
      rw [Submodule.quotientRel_def] at h₁ h₂
      rcases h₁ with ⟨a₁, ha₁⟩; rcases h₂ with ⟨a₂, ha₂⟩
      have he₁ : p₁.1 = p₁'.1 + ext.ι a₁ := by
        have := congrArg Prod.fst ha₁; dsimp at this; rw [← this]; exact (add_sub_cancel _ _).symm
      have hb₁ : p₁.2 = p₁'.2 - lam • a₁ := by
        have := congrArg Prod.snd ha₁; dsimp at this; linear_combination this
      have he₂ : p₂.1 = p₂'.1 + ext.ι a₂ := by
        have := congrArg Prod.fst ha₂; dsimp at this; rw [← this]; exact (add_sub_cancel _ _).symm
      have hb₂ : p₂.2 = p₂'.2 - lam • a₂ := by
        have := congrArg Prod.snd ha₂; dsimp at this; linear_combination this
      rw [he₁, he₂, hb₁, hb₂, mk'_eq_mk'_iff]
      refine ⟨LieRinehartAlgebra.anchor R A L (ext.σ p₁'.1) a₂ -
        LieRinehartAlgebra.anchor R A L (ext.σ p₂'.1) a₁, ?_, ?_⟩
      · simp only [add_lie, lie_add, ext.lie_ι, ext.ι_lie, ext.anchor_eq_comp_σ,
          map_sub, map_add, ext.σ_ι, add_zero]
        abel
      · simp only [map_add, ext.σ_ι, add_zero, map_sub, Derivation.map_smul, smul_sub]
        abel)

/-- Explicit formula for the Lie bracket of two quotient classes in `BaerPushout ext lam`. -/
@[simp, grind =] theorem mk'_bracket (e₁ e₂ : E) (b₁ b₂ : A) :
    ⁅mk' (ext := ext) (lam := lam) e₁ b₁, mk' (ext := ext) (lam := lam) e₂ b₂⁆ =
      mk' ⁅e₁, e₂⁆ (LieRinehartAlgebra.anchor R A L (ext.σ e₁) b₂ -
        LieRinehartAlgebra.anchor R A L (ext.σ e₂) b₁) := (rfl)

instance instLieRing : LieRing (BaerPushout ext lam) where
  add_lie q₁ q₂ q₃ := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    induction q₃ using induction_on with | h e₃ b₃ =>
    rw [← mk'_add]
    simp only [mk'_bracket, add_lie, map_add, add_apply]
    rw [← mk'_add]; congr 1; abel
  lie_add q₁ q₂ q₃ := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    induction q₃ using induction_on with | h e₃ b₃ =>
    rw [← mk'_add]
    simp only [mk'_bracket, lie_add, map_add, add_apply]
    rw [← mk'_add]; congr 1; abel
  lie_self q := by
    induction q using induction_on with | h e b =>
    simp only [mk'_bracket, lie_self, sub_self, mk'_zero]
  leibniz_lie q₁ q₂ q₃ := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    induction q₃ using induction_on with | h e₃ b₃ =>
    simp only [mk'_bracket, ← mk'_add, map_sub, LieHom.map_lie, Derivation.commutator_apply,
      leibniz_lie e₁ e₂ e₃]
    congr 1; abel

instance instLieAlgebra : LieAlgebra R (BaerPushout ext lam) where
  lie_smul r q₁ q₂ := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    simp only [← mk'_smulR, mk'_bracket, lie_smul, map_smul, smul_apply,
      Derivation.map_smul, smul_sub]

instance instBracketAction : Bracket (BaerPushout ext lam) A where
  bracket q a := Quotient.liftOn q.toQuot (fun p ↦ LieRinehartAlgebra.anchor R A L (ext.σ p.1) a)
    (fun p₁ p₂ h ↦ by
      change Submodule.quotientRel (baerPushoutKer ext lam) p₁ p₂ at h
      rw [Submodule.quotientRel_def] at h
      rcases h with ⟨c, hc⟩
      have h1 : p₁.1 - p₂.1 = ext.ι c := congrArg Prod.fst hc
      have h2 : ext.σ p₁.1 = ext.σ p₂.1 := by rw [← sub_eq_zero, ← map_sub, h1, ext.σ_ι]
      rw [h2])

@[simp, grind =] theorem mk'_lie_apply (e : E) (b a : A) :
    ⁅mk' (ext := ext) (lam := lam) e b, a⁆ = LieRinehartAlgebra.anchor R A L (ext.σ e) a := (rfl)

instance instLieRingModule : LieRingModule (BaerPushout ext lam) A where
  add_lie q₁ q₂ a := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    simp [← mk'_add, map_add]
  lie_add q a b := by
    induction q using induction_on with | h e c => simp [map_add]
  leibniz_lie q₁ q₂ a := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    simp [mk'_bracket, LieHom.map_lie, Derivation.commutator_apply]

instance instLieModule : LieModule R (BaerPushout ext lam) A where
  smul_lie r q a := by
    induction q using induction_on with | h e b =>
    rw [← mk'_smulR, mk'_lie_apply, mk'_lie_apply]
    simp [map_smul]
  lie_smul r q a := by
    induction q using induction_on with | h e b =>
    simp [Derivation.map_smul]

instance instLieRinehartRing : LieRinehartRing A (BaerPushout ext lam) where
  lie_smul_eq_mul' a b q := by
    induction q using induction_on with | h e c =>
    rw [← mk'_smulA, mk'_lie_apply, mk'_lie_apply, ext.σ.map_smul_apply,
      LieRinehartAlgebra.anchor_apply, LieRinehartAlgebra.anchor_apply,
      LieRinehartRing.lie_smul_eq_mul]
    rfl
  leibniz_mul_right' q a b := by
    induction q using induction_on with | h e c =>
    simp [Derivation.leibniz, smul_eq_mul, mul_comm b]
  leibniz_smul_right' q₁ q₂ a := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    rw [← mk'_smulA, mk'_bracket, mk'_bracket, mk'_lie_apply, LieRinehartRing.leibniz_smul_right]
    have ha : ⁅e₁, a⁆ = LieRinehartAlgebra.anchor R A L (ext.σ e₁) a := by
      simpa [LieRinehartAlgebra.anchor_apply] using DFunLike.congr_fun (ext.anchor_eq_comp_σ e₁) a
    have hsm : ext.σ (a • e₂) = a • ext.σ e₂ := ext.σ.map_smul_apply a e₂
    rw [ha, hsm]
    simp only [LieRinehartAlgebra.anchor_apply, LieRinehartRing.lie_smul_eq_mul,
      Derivation.leibniz, smul_eq_mul]
    rw [← mk'_smulA, ← mk'_smulA, ← mk'_add]
    congr 1; ring

instance instLieRinehartAlgebra : LieRinehartAlgebra R A (BaerPushout ext lam) where

end Instances

section Extension

variable (ext : PicardAtiyahExtension R A E L) (lam : R)

/-- Kernel inclusion `b ↦ [0, b]` of `A` into `BaerPushout ext lam`. -/
def inl : A →ₗ[A] BaerPushout ext lam where
  toFun b := mk' 0 b
  map_add' _ _ := by rw [← mk'_add, add_zero]
  map_smul' a b := by change mk' (0 : E) (a * b) = a • mk' 0 b; rw [← mk'_smulA, smul_zero]

@[simp, grind =] theorem inl_apply (b : A) : inl ext lam b = mk' 0 b := (rfl)

/-- Quotient `(A, R)`-Lie--Rinehart projection `[e, b] ↦ ext.σ e` from `BaerPushout ext lam`
onto `L`. -/
def fstHom : BaerPushout ext lam →ₗ⁅AlgHom.id R A⁆ L where
  toFun q := Quotient.liftOn q.toQuot (fun p ↦ ext.σ p.1)
    (fun p₁ p₂ h ↦ by
      change Submodule.quotientRel (baerPushoutKer ext lam) p₁ p₂ at h
      rw [Submodule.quotientRel_def] at h
      rcases h with ⟨c, hc⟩
      have h1 : p₁.1 - p₂.1 = ext.ι c := congrArg Prod.fst hc
      rw [← sub_eq_zero, ← map_sub, h1, ext.σ_ι])
  map_add' q₁ q₂ := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    rw [← mk'_add]; exact ext.σ.toLieHom.map_add e₁ e₂
  map_smul' r q := by
    induction q using induction_on with | h e b =>
    rw [← mk'_smulR]; exact ext.σ.toLieHom.map_smul r e
  map_lie' {q₁ q₂} := by
    induction q₁ using induction_on with | h e₁ b₁ =>
    induction q₂ using induction_on with | h e₂ b₂ =>
    rw [mk'_bracket]; exact ext.σ.map_lie (x := e₁) (y := e₂)
  map_smul_apply' a q := by
    induction q using induction_on with | h e b =>
    rw [← mk'_smulA]; exact ext.σ.map_smul_apply a e
  apply_lie' a q := by
    induction q using induction_on with | h e b =>
    change ⁅ext.σ e, a⁆ = ⁅mk' (ext := ext) (lam := lam) e b, a⁆
    simp [mk'_lie_apply]

@[simp, grind =] theorem fstHom_mk' (e : E) (b : A) :
    fstHom ext lam (mk' (ext := ext) (lam := lam) e b) = ext.σ e := (rfl)

/-- The `lam`-twisted Picard--Atiyah extension `0 → A → λ_* E → L → 0` obtained by Baer
pushout of `ext` along `lam : R`. -/
def picardAtiyahExtension : PicardAtiyahExtension R A (BaerPushout ext lam) L where
  ι := inl ext lam
  σ := fstHom ext lam
  ι_injective b₁ b₂ h := by
    have h' : mk' (ext := ext) (lam := lam) 0 b₁ = mk' 0 b₂ := by simpa [inl_apply] using h
    rw [mk'_eq_mk'_iff] at h'
    rcases h' with ⟨a, h₁, h₂⟩
    have ha : a = 0 := ext.ι_injective (by simpa using h₁.symm)
    subst ha; simpa [sub_eq_zero] using h₂
  σ_surjective x := by
    obtain ⟨e, he⟩ := ext.σ_surjective x
    exact ⟨mk' e 0, he⟩
  exact q := by
    induction q using induction_on with | h e b =>
    constructor
    · intro he
      obtain ⟨a, ha⟩ := (ext.exact e).mp he
      refine ⟨b + lam • a, ?_⟩
      rw [inl_apply, ← ha, mk'_eq_mk'_iff]
      exact ⟨-a, by simp, by simp⟩
    · rintro ⟨a, ha⟩
      have h0 : fstHom ext lam (inl ext lam a) =
          fstHom ext lam (mk' (ext := ext) (lam := lam) e b) := congrArg (fstHom ext lam) ha
      simpa using h0.symm
  lie_ι q a := by
    induction q using induction_on with | h e b =>
    simp only [inl_apply, mk'_bracket, lie_zero, map_zero, zero_apply, sub_zero]
    congr 1

@[simp, grind =] theorem picardAtiyahExtension_ι :
    (picardAtiyahExtension ext lam).ι = inl ext lam := (rfl)

@[simp, grind =] theorem picardAtiyahExtension_σ :
    (picardAtiyahExtension ext lam).σ = fstHom ext lam := (rfl)

/-- Canonical `(A, R)`-Lie--Rinehart pushout map `e ↦ [e, 0]` from `E` to `BaerPushout ext lam`. -/
def ofExt : E →ₗ⁅AlgHom.id R A⁆ BaerPushout ext lam where
  toFun e := mk' e 0
  map_add' _ _ := by rw [← mk'_add, add_zero]
  map_smul' r e := by change mk' (r • e) 0 = r • mk' e 0; rw [← mk'_smulR, smul_zero]
  map_lie' {_ _} := by simp only [mk'_bracket, map_zero, sub_zero]
  map_smul_apply' a e := by
    change mk' (a • e) 0 = a • mk' e 0
    rw [← mk'_smulA, mul_zero]
  apply_lie' a e := by
    change ⁅e, a⁆ = ⁅mk' (ext := ext) (lam := lam) e 0, a⁆
    simp [← ext.anchor_eq_comp_σ]

@[simp, grind =] theorem ofExt_apply (e : E) : ofExt ext lam e = mk' e 0 := (rfl)

@[grind =] theorem ofExt_ι (a : A) :
    ofExt ext lam (ext.ι a) = (picardAtiyahExtension ext lam).ι (lam • a) := by
  simp only [ofExt_apply, picardAtiyahExtension_ι, inl_apply, mk'_ι_zero]

@[grind =] theorem σ_ofExt (e : E) :
    (picardAtiyahExtension ext lam).σ (ofExt ext lam e) = ext.σ e := (rfl)

end Extension

end BaerPushout

end BaerPushout

namespace BaerPushout

/-- Canonical `(A, R)`-Lie--Rinehart homomorphism `BaerPushout (SplitAtiyah) lam → SplitAtiyah`
sending `[(D, a), b] ↦ (D, lam • a + b)`. -/
def splitAtiyahHom (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (lam : R) :
    BaerPushout (SplitAtiyah.picardAtiyahExtension R A) lam →ₗ⁅AlgHom.id R A⁆ SplitAtiyah R A
    where
  toFun q := Quotient.liftOn q.toQuot (fun p ↦ ⟨p.1.deriv, lam • p.1.scalar + p.2⟩)
    (fun p₁ p₂ h ↦ by
      change Submodule.quotientRel (baerPushoutKer (SplitAtiyah.picardAtiyahExtension R A) lam)
        p₁ p₂ at h
      rw [Submodule.quotientRel_def] at h
      rcases h with ⟨c, hc⟩
      have hfst : p₁.1 - p₂.1 = (SplitAtiyah.picardAtiyahExtension R A).ι c :=
        congrArg Prod.fst hc
      have hsnd : p₁.2 - p₂.2 = -(lam • c) := congrArg Prod.snd hc
      have hd : p₁.1.deriv = p₂.1.deriv := by
        rw [← sub_eq_zero, ← SplitAtiyah.deriv_sub, hfst]; simp
      have hs : p₁.1.scalar = p₂.1.scalar + c := by
        have h1 : p₁.1.scalar - p₂.1.scalar = c := by rw [← SplitAtiyah.scalar_sub, hfst]; simp
        rw [← h1]; exact (add_sub_cancel _ _).symm
      have hb : p₁.2 = p₂.2 - lam • c := by linear_combination hsnd
      ext _
      · rw [hd]
      · dsimp only
        rw [hs, hb, smul_add]; abel)
  map_add' q₁ q₂ := by
    induction q₁ using induction_on with | h x₁ b₁ =>
    induction q₂ using induction_on with | h x₂ b₂ =>
    rw [← mk'_add]
    change (⟨(x₁ + x₂).deriv, lam • (x₁ + x₂).scalar + (b₁ + b₂)⟩ : SplitAtiyah R A) =
      ⟨x₁.deriv, lam • x₁.scalar + b₁⟩ + ⟨x₂.deriv, lam • x₂.scalar + b₂⟩
    ext <;> simp [smul_add]; abel
  map_smul' r q := by
    induction q using induction_on with | h x b =>
    rw [← mk'_smulR]
    change (⟨(r • x).deriv, lam • (r • x).scalar + r • b⟩ : SplitAtiyah R A) =
      r • ⟨x.deriv, lam • x.scalar + b⟩
    ext <;> simp [smul_add, smul_comm lam r]
  map_lie' {q₁ q₂} := by
    induction q₁ using induction_on with | h x₁ b₁ =>
    induction q₂ using induction_on with | h x₂ b₂ =>
    rw [mk'_bracket]
    change (⟨⁅x₁, x₂⁆.deriv, lam • ⁅x₁, x₂⁆.scalar +
        (LieRinehartAlgebra.anchor R A (Derivation R A A)
          ((SplitAtiyah.picardAtiyahExtension R A).σ x₁) b₂ -
        LieRinehartAlgebra.anchor R A (Derivation R A A)
          ((SplitAtiyah.picardAtiyahExtension R A).σ x₂) b₁)⟩ : SplitAtiyah R A) =
      ⁅(⟨x₁.deriv, lam • x₁.scalar + b₁⟩ : SplitAtiyah R A), ⟨x₂.deriv, lam • x₂.scalar + b₂⟩⁆
    have hact : ∀ (D : Derivation R A A) (b : A), ⁅D, b⁆ = D b := fun _ _ ↦ rfl
    ext _
    · rfl
    · simp only [SplitAtiyah.scalar_bracket, SplitAtiyah.picardAtiyahExtension_σ,
        SplitAtiyah.fstHom_apply, LieRinehartAlgebra.anchor_apply, hact,
        map_add, Derivation.map_smul, smul_sub]
      abel
  map_smul_apply' a q := by
    induction q using induction_on with | h x b =>
    rw [← mk'_smulA]
    change (⟨(a • x).deriv, lam • (a • x).scalar + a * b⟩ : SplitAtiyah R A) =
      a • ⟨x.deriv, lam • x.scalar + b⟩
    ext <;> simp [Algebra.smul_def]; ring
  apply_lie' a q := by
    induction q using induction_on with | h x b =>
    simp only [AlgHom.id_apply, mk'_lie_apply, SplitAtiyah.picardAtiyahExtension_σ,
      SplitAtiyah.fstHom_apply, LieRinehartAlgebra.anchor_apply]
    rfl

/-- Inverse `(A, R)`-Lie--Rinehart homomorphism `SplitAtiyah → BaerPushout (SplitAtiyah) lam`
sending `(D, b) ↦ [(D, 0), b]`. -/
def splitAtiyahInv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (lam : R) :
    SplitAtiyah R A →ₗ⁅AlgHom.id R A⁆ BaerPushout (SplitAtiyah.picardAtiyahExtension R A) lam
    where
  toFun x := mk' ⟨x.deriv, 0⟩ x.scalar
  map_add' x y := by
    change mk' ({ deriv := (x + y).deriv, scalar := 0 } : SplitAtiyah R A) (x + y).scalar =
      mk' ({ deriv := x.deriv, scalar := 0 } : SplitAtiyah R A) x.scalar +
        mk' ({ deriv := y.deriv, scalar := 0 } : SplitAtiyah R A) y.scalar
    rw [← mk'_add]; congr 1
    · ext <;> simp
    · simp
  map_smul' r x := by
    change mk' ({ deriv := (r • x).deriv, scalar := 0 } : SplitAtiyah R A) (r • x).scalar =
      r • mk' ({ deriv := x.deriv, scalar := 0 } : SplitAtiyah R A) x.scalar
    rw [← mk'_smulR]; congr 1; ext <;> simp
  map_lie' {x y} := by
    rw [mk'_bracket]
    congr 1
    · ext <;> simp
    · simp only [SplitAtiyah.scalar_bracket, SplitAtiyah.picardAtiyahExtension_σ,
        SplitAtiyah.fstHom_apply, LieRinehartAlgebra.anchor_apply]
      rfl
  map_smul_apply' a x := by
    change mk' ({ deriv := (a • x).deriv, scalar := 0 } : SplitAtiyah R A) (a • x).scalar =
      a • mk' ({ deriv := x.deriv, scalar := 0 } : SplitAtiyah R A) x.scalar
    rw [← mk'_smulA]; congr 1; ext <;> simp
  apply_lie' a x := by
    change x.deriv a = ⁅mk' (ext := SplitAtiyah.picardAtiyahExtension R A) (lam := lam)
      ⟨x.deriv, 0⟩ x.scalar, a⁆
    rw [mk'_lie_apply, SplitAtiyah.picardAtiyahExtension_σ, SplitAtiyah.fstHom_apply]
    rfl

@[simp, grind =] theorem splitAtiyahHom_mk' (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (lam : R) (x : SplitAtiyah R A) (b : A) :
    splitAtiyahHom R A lam (mk' x b) = ⟨x.deriv, lam • x.scalar + b⟩ := (rfl)

@[simp, grind =] theorem splitAtiyahInv_apply (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (lam : R) (x : SplitAtiyah R A) :
    splitAtiyahInv R A lam x = mk' ⟨x.deriv, 0⟩ x.scalar := (rfl)

theorem splitAtiyahHom_comp_inv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (lam : R)
    (x : SplitAtiyah R A) :
    splitAtiyahHom R A lam (splitAtiyahInv R A lam x) = x := by
  ext <;> simp

theorem splitAtiyahInv_comp_hom (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (lam : R)
    (q : BaerPushout (SplitAtiyah.picardAtiyahExtension R A) lam) :
    splitAtiyahInv R A lam (splitAtiyahHom R A lam q) = q := by
  induction q using induction_on with | h x b =>
  rw [splitAtiyahHom_mk', splitAtiyahInv_apply, mk'_eq_mk'_iff]
  exact ⟨-x.scalar, by ext <;> simp, by simp⟩

end BaerPushout

/-! ### Atiyah momentum lifts, `1`-cocycle torsor, and twisted lifts -/

section MomentumLifts

variable {R A E L 𝔤 : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing E] [Module A E] [LieRingModule E A] [LieRinehartRing A E] [LieAlgebra R E]
  [LieRinehartAlgebra R A E]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L] [LieRing 𝔤] [LieAlgebra R 𝔤]

/-- An `R`-Lie algebra homomorphism `μ : 𝔤 →ₗ⁅R⁆ E` is an Atiyah lift of `τ : 𝔤 →ₗ⁅R⁆ L`
relative to `ext` if `ext.σ (μ x) = τ x` for all `x : 𝔤`. -/
def IsAtiyahLift (ext : PicardAtiyahExtension R A E L) (τ : 𝔤 →ₗ⁅R⁆ L) (μ : 𝔤 →ₗ⁅R⁆ E) : Prop :=
  ∀ x : 𝔤, ext.σ (μ x) = τ x

theorem isAtiyahLift_def (ext : PicardAtiyahExtension R A E L) (τ : 𝔤 →ₗ⁅R⁆ L) (μ : 𝔤 →ₗ⁅R⁆ E) :
    IsAtiyahLift ext τ μ = ∀ x : 𝔤, ext.σ (μ x) = τ x := (rfl)

theorem isAtiyahLift_iff {ext : PicardAtiyahExtension R A E L} {τ : 𝔤 →ₗ⁅R⁆ L} {μ : 𝔤 →ₗ⁅R⁆ E} :
    IsAtiyahLift ext τ μ ↔ ∀ x : 𝔤, ext.σ (μ x) = τ x := Iff.rfl

theorem IsAtiyahLift.σ_apply {ext : PicardAtiyahExtension R A E L} {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ : 𝔤 →ₗ⁅R⁆ E} (hμ : IsAtiyahLift ext τ μ) (x : 𝔤) : ext.σ (μ x) = τ x := hμ x

/-- `c : 𝔤 →ₗ[R] A` is a Lie algebra `1`-cocycle along `τ : 𝔤 →ₗ⁅R⁆ L` if
`c ⁅x, y⁆ = anchor R A L (τ x) (c y) - anchor R A L (τ y) (c x)` for all `x, y : 𝔤`. -/
def IsAtiyahCocycle (τ : 𝔤 →ₗ⁅R⁆ L) (c : 𝔤 →ₗ[R] A) : Prop :=
  ∀ x y : 𝔤, c ⁅x, y⁆ =
    LieRinehartAlgebra.anchor R A L (τ x) (c y) - LieRinehartAlgebra.anchor R A L (τ y) (c x)

theorem isAtiyahCocycle_def (τ : 𝔤 →ₗ⁅R⁆ L) (c : 𝔤 →ₗ[R] A) :
    IsAtiyahCocycle τ c = ∀ x y : 𝔤, c ⁅x, y⁆ =
      LieRinehartAlgebra.anchor R A L (τ x) (c y) -
        LieRinehartAlgebra.anchor R A L (τ y) (c x) := (rfl)

theorem isAtiyahCocycle_iff {τ : 𝔤 →ₗ⁅R⁆ L} {c : 𝔤 →ₗ[R] A} :
    IsAtiyahCocycle τ c ↔ ∀ x y : 𝔤, c ⁅x, y⁆ =
      LieRinehartAlgebra.anchor R A L (τ x) (c y) -
        LieRinehartAlgebra.anchor R A L (τ y) (c x) := Iff.rfl

theorem IsAtiyahCocycle.map_lie {τ : 𝔤 →ₗ⁅R⁆ L} {c : 𝔤 →ₗ[R] A} (hc : IsAtiyahCocycle τ c)
    (x y : 𝔤) : c ⁅x, y⁆ =
      LieRinehartAlgebra.anchor R A L (τ x) (c y) -
        LieRinehartAlgebra.anchor R A L (τ y) (c x) := hc x y

/-- The zero map `0 : 𝔤 →ₗ[R] A` is an Atiyah `1`-cocycle along `τ`. -/
theorem isAtiyahCocycle_zero (τ : 𝔤 →ₗ⁅R⁆ L) : IsAtiyahCocycle τ (0 : 𝔤 →ₗ[R] A) := fun _ _ ↦ by
  simp only [LinearMap.zero_apply, map_zero, sub_self]

/-- The sum of two Atiyah `1`-cocycles along `τ` is an Atiyah `1`-cocycle. -/
theorem IsAtiyahCocycle.add {τ : 𝔤 →ₗ⁅R⁆ L} {c₁ c₂ : 𝔤 →ₗ[R] A} (hc₁ : IsAtiyahCocycle τ c₁)
    (hc₂ : IsAtiyahCocycle τ c₂) : IsAtiyahCocycle τ (c₁ + c₂) := fun x y ↦ by
  simp only [LinearMap.add_apply, hc₁.map_lie, hc₂.map_lie, map_add]; abel

/-- Scaling an Atiyah `1`-cocycle along `τ` by any `lam : R` yields an Atiyah `1`-cocycle. -/
theorem IsAtiyahCocycle.smul {τ : 𝔤 →ₗ⁅R⁆ L} {c : 𝔤 →ₗ[R] A} (hc : IsAtiyahCocycle τ c)
    (lam : R) : IsAtiyahCocycle τ (lam • c) := fun x y ↦ by
  simp only [LinearMap.smul_apply, hc.map_lie, Derivation.map_smul, smul_sub]

/-- The pointwise difference of two Atiyah lifts of `τ` lies in `ker ext.σ`. -/
theorem σ_sub_eq_zero_of_isAtiyahLift (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ₁ μ₂ : 𝔤 →ₗ⁅R⁆ E} (hμ₁ : IsAtiyahLift ext τ μ₁) (hμ₂ : IsAtiyahLift ext τ μ₂) (x : 𝔤) :
    ext.σ (μ₁ x - μ₂ x) = 0 := by
  have h1 : ext.σ.toLieHom (μ₁ x) = τ x := hμ₁.σ_apply x
  have h2 : ext.σ.toLieHom (μ₂ x) = τ x := hμ₂.σ_apply x
  rw [map_sub, h1, h2, sub_self]

/-- The unique `R`-linear difference map `c : 𝔤 →ₗ[R] A` satisfying `ext.ι (c x) = μ₁ x - μ₂ x`. -/
noncomputable def liftDiffCocycle (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ₁ μ₂ : 𝔤 →ₗ⁅R⁆ E} (hμ₁ : IsAtiyahLift ext τ μ₁) (hμ₂ : IsAtiyahLift ext τ μ₂) :
    𝔤 →ₗ[R] A where
  toFun x := ext.liftKernel (μ₁ x - μ₂ x) (σ_sub_eq_zero_of_isAtiyahLift ext hμ₁ hμ₂ x)
  map_add' x y := by
    rw [ext.liftKernel_eq_iff, map_add, ext.ι_liftKernel, ext.ι_liftKernel]
    simp only [map_add]; abel
  map_smul' _ _ := by
    rw [RingHom.id_apply, ext.liftKernel_eq_iff, LinearMap.map_smul_of_tower, ext.ι_liftKernel]
    simp [smul_sub]

@[simp, grind =] theorem ι_liftDiffCocycle_apply (ext : PicardAtiyahExtension R A E L)
    {τ : 𝔤 →ₗ⁅R⁆ L} {μ₁ μ₂ : 𝔤 →ₗ⁅R⁆ E} (hμ₁ : IsAtiyahLift ext τ μ₁)
    (hμ₂ : IsAtiyahLift ext τ μ₂) (x : 𝔤) :
    ext.ι (liftDiffCocycle ext hμ₁ hμ₂ x) = μ₁ x - μ₂ x :=
  ext.ι_liftKernel _ (σ_sub_eq_zero_of_isAtiyahLift ext hμ₁ hμ₂ x)

/-- Shifting an Atiyah lift `μ` of `τ` by `ext.ι ∘ c` preserves Lie brackets iff
`IsAtiyahCocycle τ c`. -/
theorem map_lie_add_ι_comp_iff (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ : 𝔤 →ₗ⁅R⁆ E} (hμ : IsAtiyahLift ext τ μ) (c : 𝔤 →ₗ[R] A) :
    (∀ x y : 𝔤, ⁅μ x + ext.ι (c x), μ y + ext.ι (c y)⁆ = μ ⁅x, y⁆ + ext.ι (c ⁅x, y⁆)) ↔
      IsAtiyahCocycle τ c := by
  have ha : ∀ z : 𝔤,
      LieRinehartAlgebra.anchor R A E (μ z) = LieRinehartAlgebra.anchor R A L (τ z) :=
    fun z ↦ by rw [ext.anchor_eq_comp_σ, hμ.σ_apply z]
  have hcalc : ∀ x y : 𝔤, ⁅μ x + ext.ι (c x), μ y + ext.ι (c y)⁆ =
      μ ⁅x, y⁆ + ext.ι (LieRinehartAlgebra.anchor R A L (τ x) (c y) -
        LieRinehartAlgebra.anchor R A L (τ y) (c x)) := fun x y ↦ by
    rw [add_lie, lie_add, lie_add, ext.lie_ι, ext.ι_lie, ext.lie_ι_ι, ha x, ha y,
      μ.map_lie, map_sub]
    abel
  refine ⟨fun h x y ↦ ext.ι_injective ?_, fun hc x y ↦ ?_⟩
  · exact (add_left_cancel ((hcalc x y).symm.trans (h x y))).symm
  · rw [hcalc, hc.map_lie x y]

/-- `liftDiffCocycle ext hμ₁ hμ₂` satisfies `IsAtiyahCocycle τ`. -/
theorem isAtiyahCocycle_liftDiffCocycle (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ₁ μ₂ : 𝔤 →ₗ⁅R⁆ E} (hμ₁ : IsAtiyahLift ext τ μ₁) (hμ₂ : IsAtiyahLift ext τ μ₂) :
    IsAtiyahCocycle τ (liftDiffCocycle ext hμ₁ hμ₂) := by
  refine (map_lie_add_ι_comp_iff ext hμ₂ (liftDiffCocycle ext hμ₁ hμ₂)).mp fun x y ↦ ?_
  have heq : ∀ z, μ₂ z + ext.ι (liftDiffCocycle ext hμ₁ hμ₂ z) = μ₁ z := fun z ↦ by
    rw [ι_liftDiffCocycle_apply, add_sub_cancel]
  rw [heq x, heq y, heq ⁅x, y⁆, μ₁.map_lie]

/-- For any two Atiyah lifts `μ₁, μ₂` of `τ` into `ext`, there exists a unique `R`-linear map
`c : 𝔤 →ₗ[R] A` with `μ₁ x - μ₂ x = ext.ι (c x)`, and `c` satisfies `IsAtiyahCocycle τ c`. -/
theorem existsUnique_cocycle_of_isAtiyahLift (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ₁ μ₂ : 𝔤 →ₗ⁅R⁆ E} (hμ₁ : IsAtiyahLift ext τ μ₁) (hμ₂ : IsAtiyahLift ext τ μ₂) :
    ∃! c : 𝔤 →ₗ[R] A, (∀ x, μ₁ x - μ₂ x = ext.ι (c x)) ∧ IsAtiyahCocycle τ c :=
  ⟨liftDiffCocycle ext hμ₁ hμ₂, ⟨fun x ↦ (ι_liftDiffCocycle_apply ext hμ₁ hμ₂ x).symm,
    isAtiyahCocycle_liftDiffCocycle ext hμ₁ hμ₂⟩,
    fun _ hc ↦ LinearMap.ext fun x ↦ ext.ι_injective (by rw [← hc.1 x, ι_liftDiffCocycle_apply])⟩

/-- Twisting an Atiyah lift `μ : 𝔤 →ₗ⁅R⁆ E` by `ext.ι ∘ c` for an Atiyah `1`-cocycle `c`,
producing an `R`-Lie algebra homomorphism `𝔤 →ₗ⁅R⁆ E`. -/
def twistAtiyahLift (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L} {μ : 𝔤 →ₗ⁅R⁆ E}
    (hμ : IsAtiyahLift ext τ μ) (c : 𝔤 →ₗ[R] A) (hc : IsAtiyahCocycle τ c) : 𝔤 →ₗ⁅R⁆ E :=
  ⟨⟨⟨fun x ↦ μ x + ext.ι (c x), fun _ _ ↦ by simp only [map_add]; abel⟩,
    fun _ _ ↦ by simp [LinearMap.map_smul_of_tower, smul_add]⟩,
    fun {x y} ↦ ((map_lie_add_ι_comp_iff ext hμ c).mpr hc x y).symm⟩

@[simp, grind =] theorem twistAtiyahLift_apply (ext : PicardAtiyahExtension R A E L)
    {τ : 𝔤 →ₗ⁅R⁆ L} {μ : 𝔤 →ₗ⁅R⁆ E} (hμ : IsAtiyahLift ext τ μ) (c : 𝔤 →ₗ[R] A)
    (hc : IsAtiyahCocycle τ c) (x : 𝔤) :
    twistAtiyahLift ext hμ c hc x = μ x + ext.ι (c x) := (rfl)

/-- Twisting an Atiyah lift `μ` by `ext.ι ∘ c` for any `1`-cocycle `c` yields an Atiyah lift. -/
theorem isAtiyahLift_twistAtiyahLift (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    {μ : 𝔤 →ₗ⁅R⁆ E} (hμ : IsAtiyahLift ext τ μ) (c : 𝔤 →ₗ[R] A) (hc : IsAtiyahCocycle τ c) :
    IsAtiyahLift ext τ (twistAtiyahLift ext hμ c hc) := by
  intro x
  have h1 : ext.σ.toLieHom (μ x) = τ x := hμ.σ_apply x
  have h2 : ext.σ.toLieHom (ext.ι (c x)) = 0 := ext.σ_ι (c x)
  change ext.σ.toLieHom (μ x + ext.ι (c x)) = τ x
  rw [map_add, h1, h2, add_zero]

/-- A `lam`-twisted Atiyah lift of `τ : 𝔤 →ₗ⁅R⁆ L` relative to `ext` is an Atiyah lift of `τ`
into the Baer-pushed-out Picard--Atiyah extension `BaerPushout.picardAtiyahExtension ext lam`. -/
def IsTwistedAtiyahLift (ext : PicardAtiyahExtension R A E L) (τ : 𝔤 →ₗ⁅R⁆ L) (lam : R)
    (μ : 𝔤 →ₗ⁅R⁆ BaerPushout ext lam) : Prop :=
  IsAtiyahLift (BaerPushout.picardAtiyahExtension ext lam) τ μ

theorem isTwistedAtiyahLift_def (ext : PicardAtiyahExtension R A E L) (τ : 𝔤 →ₗ⁅R⁆ L) (lam : R)
    (μ : 𝔤 →ₗ⁅R⁆ BaerPushout ext lam) :
    IsTwistedAtiyahLift ext τ lam μ = ∀ x : 𝔤, BaerPushout.fstHom ext lam (μ x) = τ x := by
  simp [IsTwistedAtiyahLift, IsAtiyahLift]

theorem isTwistedAtiyahLift_iff {ext : PicardAtiyahExtension R A E L} {τ : 𝔤 →ₗ⁅R⁆ L} {lam : R}
    {μ : 𝔤 →ₗ⁅R⁆ BaerPushout ext lam} :
    IsTwistedAtiyahLift ext τ lam μ ↔ ∀ x : 𝔤, BaerPushout.fstHom ext lam (μ x) = τ x := by
  simp [IsTwistedAtiyahLift, isAtiyahLift_iff]

theorem IsTwistedAtiyahLift.σ_apply {ext : PicardAtiyahExtension R A E L} {τ : 𝔤 →ₗ⁅R⁆ L}
    {lam : R} {μ : 𝔤 →ₗ⁅R⁆ BaerPushout ext lam} (hμ : IsTwistedAtiyahLift ext τ lam μ)
    (x : 𝔤) : BaerPushout.fstHom ext lam (μ x) = τ x := isTwistedAtiyahLift_iff.mp hμ x

/-- Pushing an Atiyah lift `μ : 𝔤 →ₗ⁅R⁆ E` forward along `BaerPushout.ofExt ext lam` gives a
Lie homomorphism `𝔤 →ₗ⁅R⁆ BaerPushout ext lam`. -/
def BaerPushout.liftPushout (ext : PicardAtiyahExtension R A E L) (lam : R) (μ : 𝔤 →ₗ⁅R⁆ E) :
    𝔤 →ₗ⁅R⁆ BaerPushout ext lam :=
  (BaerPushout.ofExt ext lam).toLieHom.comp μ

@[simp, grind =] theorem BaerPushout.liftPushout_apply (ext : PicardAtiyahExtension R A E L)
    (lam : R) (μ : 𝔤 →ₗ⁅R⁆ E) (x : 𝔤) :
    BaerPushout.liftPushout ext lam μ x = BaerPushout.ofExt ext lam (μ x) := (rfl)

/-- Pushing an untwisted Atiyah lift `μ` of `τ` out along `lam` produces a `lam`-twisted Atiyah
lift of `τ`. -/
theorem isTwistedAtiyahLift_liftPushout (ext : PicardAtiyahExtension R A E L) {τ : 𝔤 →ₗ⁅R⁆ L}
    (lam : R) {μ : 𝔤 →ₗ⁅R⁆ E} (hμ : IsAtiyahLift ext τ μ) :
    IsTwistedAtiyahLift ext τ lam (BaerPushout.liftPushout ext lam μ) :=
  isTwistedAtiyahLift_iff.mpr fun x ↦ by simpa using hμ.σ_apply x

/-- Cocycle uniqueness for `lam`-twisted Atiyah lifts into `BaerPushout ext lam`. -/
theorem existsUnique_cocycle_of_isTwistedAtiyahLift (ext : PicardAtiyahExtension R A E L)
    {τ : 𝔤 →ₗ⁅R⁆ L} {lam : R} {μ₁ μ₂ : 𝔤 →ₗ⁅R⁆ BaerPushout ext lam}
    (hμ₁ : IsTwistedAtiyahLift ext τ lam μ₁) (hμ₂ : IsTwistedAtiyahLift ext τ lam μ₂) :
    ∃! c : 𝔤 →ₗ[R] A,
      (∀ x, μ₁ x - μ₂ x = BaerPushout.inl ext lam (c x)) ∧ IsAtiyahCocycle τ c :=
  existsUnique_cocycle_of_isAtiyahLift (BaerPushout.picardAtiyahExtension ext lam) hμ₁ hμ₂

/-- Shifting a `lam`-twisted Atiyah lift by `BaerPushout.inl ext lam ∘ c` for an Atiyah
`1`-cocycle `c` yields another `lam`-twisted Atiyah lift. -/
theorem isTwistedAtiyahLift_twistAtiyahLift (ext : PicardAtiyahExtension R A E L)
    {τ : 𝔤 →ₗ⁅R⁆ L} {lam : R} {μ : 𝔤 →ₗ⁅R⁆ BaerPushout ext lam}
    (hμ : IsTwistedAtiyahLift ext τ lam μ) (c : 𝔤 →ₗ[R] A) (hc : IsAtiyahCocycle τ c) :
    IsTwistedAtiyahLift ext τ lam
      (twistAtiyahLift (BaerPushout.picardAtiyahExtension ext lam) (μ := μ)
        (isAtiyahLift_iff.mpr fun x ↦ by
          rw [BaerPushout.picardAtiyahExtension_σ]
          exact hμ.σ_apply x) c hc) :=
  isAtiyahLift_twistAtiyahLift (BaerPushout.picardAtiyahExtension ext lam) (μ := μ)
    (isAtiyahLift_iff.mpr fun x ↦ by
      rw [BaerPushout.picardAtiyahExtension_σ]
      exact hμ.σ_apply x) c hc

end MomentumLifts

/-! ### Associative TDO representations and enveloping central reduction descent -/

section EnvelopingDescent

variable {R A E L 𝔤 D : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing E] [Module A E] [LieRingModule E A] [LieRinehartRing A E] [LieAlgebra R E]
  [LieRinehartAlgebra R A E]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L] [LieRing 𝔤] [LieAlgebra R 𝔤] [Ring D] [Algebra R D]

/-- An associative `w`-twisted differential operator representation of `ext` in `D` consists of
`j : A →ₐ[R] D` and `ψ : E →ₗ⁅R⁆ D` satisfying `ψ (a • e) = j a * ψ e`,
`⁅ψ e, j a⁆ = j (anchor R A E e a)`, and `ψ (ext.ι a) = w • j a`. -/
def IsTwistedTDORep (ext : PicardAtiyahExtension R A E L) (w : R) (j : A →ₐ[R] D)
    (ψ : E →ₗ⁅R⁆ D) : Prop :=
  (∀ a e, ψ (a • e) = j a * ψ e) ∧ (∀ e a, ⁅ψ e, j a⁆ = j (LieRinehartAlgebra.anchor R A E e a)) ∧
    ∀ a, ψ (ext.ι a) = w • j a

theorem isTwistedTDORep_def (ext : PicardAtiyahExtension R A E L) (w : R) (j : A →ₐ[R] D)
    (ψ : E →ₗ⁅R⁆ D) :
    IsTwistedTDORep ext w j ψ =
      ((∀ a e, ψ (a • e) = j a * ψ e) ∧
        (∀ e a, ⁅ψ e, j a⁆ = j (LieRinehartAlgebra.anchor R A E e a)) ∧
        ∀ a, ψ (ext.ι a) = w • j a) := (rfl)

theorem isTwistedTDORep_iff {ext : PicardAtiyahExtension R A E L} {w : R}
    {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} :
    IsTwistedTDORep ext w j ψ ↔
      (∀ a e, ψ (a • e) = j a * ψ e) ∧
        (∀ e a, ⁅ψ e, j a⁆ = j (LieRinehartAlgebra.anchor R A E e a)) ∧
        ∀ a, ψ (ext.ι a) = w • j a := Iff.rfl

theorem IsTwistedTDORep.map_smul {ext : PicardAtiyahExtension R A E L} {w : R}
    {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} (hψ : IsTwistedTDORep ext w j ψ) (a : A) (e : E) :
    ψ (a • e) = j a * ψ e := hψ.1 a e

theorem IsTwistedTDORep.lie_apply {ext : PicardAtiyahExtension R A E L} {w : R}
    {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} (hψ : IsTwistedTDORep ext w j ψ) (e : E) (a : A) :
    ⁅ψ e, j a⁆ = j (LieRinehartAlgebra.anchor R A E e a) := hψ.2.1 e a

theorem IsTwistedTDORep.map_ι {ext : PicardAtiyahExtension R A E L} {w : R}
    {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} (hψ : IsTwistedTDORep ext w j ψ) (a : A) :
    ψ (ext.ι a) = w • j a := hψ.2.2 a

/-- Standard `1`-twisted TDO representation of `SplitAtiyah R A` in `Module.End R A` via
`Algebra.lsmul R R A` and `SplitAtiyah.toEnd`. -/
theorem SplitAtiyah.isTwistedTDORep_toEnd :
    IsTwistedTDORep (SplitAtiyah.picardAtiyahExtension R A) 1
      (Algebra.lsmul R R A) (SplitAtiyah.toEnd (R := R) (A := A)) := by
  refine ⟨fun a e ↦ SplitAtiyah.toEnd_smul a e, fun e a ↦ ?_, fun a ↦ ?_⟩
  · ext f
    simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, SplitAtiyah.toEnd_apply,
      Algebra.lsmul_coe, smul_eq_mul, SplitAtiyah.anchor_eq_deriv, Derivation.leibniz]
    ring
  · rw [SplitAtiyah.picardAtiyahExtension_ι, SplitAtiyah.toEnd_inl, one_smul]

/-- Over a nontrivial ring `R`, `0 : SplitAtiyah R R →ₗ⁅R⁆ Module.End R R` is not a `1`-twisted
TDO representation for `Algebra.lsmul R R R`. -/
theorem SplitAtiyah.not_isTwistedTDORep_zero [Nontrivial R] :
    ¬ IsTwistedTDORep (SplitAtiyah.picardAtiyahExtension R R) 1
      (Algebra.lsmul R R R) (0 : SplitAtiyah R R →ₗ⁅R⁆ Module.End R R) := by
  intro h
  have h1 := LinearMap.congr_fun (h.map_ι (1 : R)) (1 : R)
  simp at h1

/-- Nontrivial positive and negative examples for `IsTwistedTDORep` on `SplitAtiyah R R`. -/
theorem SplitAtiyah.exists_isTwistedTDORep_and_not [Nontrivial R] :
    (∃ ψ, IsTwistedTDORep (SplitAtiyah.picardAtiyahExtension R R) 1 (Algebra.lsmul R R R) ψ) ∧
    (∃ ψ, ¬ IsTwistedTDORep (SplitAtiyah.picardAtiyahExtension R R) 1 (Algebra.lsmul R R R) ψ) :=
  ⟨⟨SplitAtiyah.toEnd, SplitAtiyah.isTwistedTDORep_toEnd⟩,
    ⟨0, SplitAtiyah.not_isTwistedTDORep_zero⟩⟩

/-- Canonical `1`-twisted TDO representation of `BaerPushout ext lam` induced by a
`lam`-twisted TDO representation `(j, ψ)` of `ext`, acting by `[e, b] ↦ ψ e + j b`. -/
def BaerPushout.tdoRepOfTwisted {ext : PicardAtiyahExtension R A E L} {lam : R}
    {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} (hψ : IsTwistedTDORep ext lam j ψ) :
    BaerPushout ext lam →ₗ⁅R⁆ D where
  toFun q := Quotient.liftOn q.toQuot (fun p ↦ ψ p.1 + j p.2)
    (fun p₁ p₂ h ↦ by
      change Submodule.quotientRel (baerPushoutKer ext lam) p₁ p₂ at h
      rw [Submodule.quotientRel_def] at h
      rcases h with ⟨a, ha⟩
      have hp₁ : p₁.1 = p₂.1 + ext.ι a := by
        have := congrArg Prod.fst ha; dsimp at this; rw [← this]; exact (add_sub_cancel _ _).symm
      have hq₁ : p₁.2 = p₂.2 - lam • a := by
        have := congrArg Prod.snd ha; dsimp at this; linear_combination this
      rw [hp₁, hq₁, map_add, map_sub, hψ.map_ι, AlgHom.map_smul_of_tower]; abel)
  map_add' q₁ q₂ := by
    induction q₁ using BaerPushout.induction_on with | h e₁ b₁ =>
    induction q₂ using BaerPushout.induction_on with | h e₂ b₂ =>
    rw [← BaerPushout.mk'_add]
    change ψ (e₁ + e₂) + j (b₁ + b₂) = (ψ e₁ + j b₁) + (ψ e₂ + j b₂)
    simp only [map_add]; abel
  map_smul' r q := by
    induction q using BaerPushout.induction_on with | h e b =>
    rw [← BaerPushout.mk'_smulR]
    change ψ (r • e) + j (r • b) = r • (ψ e + j b)
    simp only [map_smul, smul_add]
  map_lie' {q₁ q₂} := by
    induction q₁ using BaerPushout.induction_on with | h e₁ b₁ =>
    induction q₂ using BaerPushout.induction_on with | h e₂ b₂ =>
    rw [BaerPushout.mk'_bracket]
    change ψ ⁅e₁, e₂⁆ + j (LieRinehartAlgebra.anchor R A L (ext.σ e₁) b₂ -
      LieRinehartAlgebra.anchor R A L (ext.σ e₂) b₁) = ⁅ψ e₁ + j b₁, ψ e₂ + j b₂⁆
    have hb : ⁅j b₁, j b₂⁆ = 0 := by
      rw [Ring.lie_def, ← map_mul, ← map_mul, mul_comm b₁ b₂, sub_self]
    have h1 : ⁅ψ e₁, j b₂⁆ = j (LieRinehartAlgebra.anchor R A L (ext.σ e₁) b₂) := by
      rw [hψ.lie_apply, ext.anchor_eq_comp_σ]
    have h2 : ⁅j b₁, ψ e₂⁆ = -j (LieRinehartAlgebra.anchor R A L (ext.σ e₂) b₁) := by
      rw [← lie_skew, hψ.lie_apply, ext.anchor_eq_comp_σ]
    rw [add_lie, lie_add, lie_add, ← ψ.map_lie, h1, h2, hb, map_sub]
    abel

@[simp, grind =] theorem BaerPushout.tdoRepOfTwisted_mk' {ext : PicardAtiyahExtension R A E L}
    {lam : R} {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} (hψ : IsTwistedTDORep ext lam j ψ) (e : E)
    (b : A) : BaerPushout.tdoRepOfTwisted hψ (BaerPushout.mk' e b) = ψ e + j b := (rfl)

/-- `BaerPushout.tdoRepOfTwisted hψ` is a `1`-twisted TDO representation of
`BaerPushout.picardAtiyahExtension ext lam`. -/
theorem BaerPushout.isTwistedTDORep_tdoRepOfTwisted {ext : PicardAtiyahExtension R A E L}
    {lam : R} {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} (hψ : IsTwistedTDORep ext lam j ψ) :
    IsTwistedTDORep (BaerPushout.picardAtiyahExtension ext lam) 1 j
      (BaerPushout.tdoRepOfTwisted hψ) := by
  refine ⟨fun a q ↦ ?_, fun q a ↦ ?_, fun a ↦ ?_⟩
  · induction q using BaerPushout.induction_on with | h e b =>
    rw [← BaerPushout.mk'_smulA, BaerPushout.tdoRepOfTwisted_mk', BaerPushout.tdoRepOfTwisted_mk',
      hψ.map_smul, map_mul, mul_add]
  · induction q using BaerPushout.induction_on with | h e b =>
    have hb : ⁅j b, j a⁆ = 0 := by
      rw [Ring.lie_def, ← map_mul, ← map_mul, mul_comm b a, sub_self]
    simp [add_lie, hψ.lie_apply, ext.anchor_eq_comp_σ, hb]
  · simp [one_smul]

/-- For any `w`-twisted TDO representation `(j, ψ)` of `ext` and any Atiyah lift `μ : 𝔤 →ₗ⁅R⁆ E`
of `τ`, `⁅ψ (μ x), j a⁆ = j (anchor R A L (τ x) a)`. -/
theorem lie_comp_apply_of_isTwistedTDORep {ext : PicardAtiyahExtension R A E L} {w : R}
    {j : A →ₐ[R] D} {ψ : E →ₗ⁅R⁆ D} {τ : 𝔤 →ₗ⁅R⁆ L} {μ : 𝔤 →ₗ⁅R⁆ E}
    (hψ : IsTwistedTDORep ext w j ψ) (hμ : IsAtiyahLift ext τ μ) (x : 𝔤) (a : A) :
    ⁅ψ (μ x), j a⁆ = j (LieRinehartAlgebra.anchor R A L (τ x) a) := by
  rw [hψ.lie_apply (μ x) a, ext.anchor_eq_comp_σ, hμ.σ_apply x]

/-- For `f : 𝔤 →ₗ⁅R⁆ D`, `UniversalEnvelopingAlgebra.lift R f` maps every central element `z` of
`UniversalEnvelopingAlgebra R 𝔤` to an element commuting with `lift R f u`. -/
theorem commute_enveloping_lift_center (f : 𝔤 →ₗ⁅R⁆ D)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤))
    (u : UniversalEnvelopingAlgebra R 𝔤) :
    Commute (UniversalEnvelopingAlgebra.lift R f z) (UniversalEnvelopingAlgebra.lift R f u) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp z.2 u).symm]

/-- Under `UniversalEnvelopingAlgebra.lift R (ψ.comp μ)`, every central element `z` maps into
`Set.centralizer (Set.range (ψ.comp μ))`. -/
theorem enveloping_lift_center_mem_centralizer_range (ψ : E →ₗ⁅R⁆ D) (μ : 𝔤 →ₗ⁅R⁆ E)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤)) :
    UniversalEnvelopingAlgebra.lift R (ψ.comp μ) z ∈ Set.centralizer (Set.range (ψ.comp μ)) := by
  rintro _ ⟨x, rfl⟩
  rw [← UniversalEnvelopingAlgebra.lift_ι_apply R (ψ.comp μ) x]
  exact (commute_enveloping_lift_center (ψ.comp μ) z (UniversalEnvelopingAlgebra.ι R x)).symm.eq

section CentralDescent

variable (ψ : E →ₗ⁅R⁆ D) (μ : 𝔤 →ₗ⁅R⁆ E)
  (χ : Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤) →ₐ[R] R)
  (hχ : ∀ z : Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤),
    UniversalEnvelopingAlgebra.lift R (ψ.comp μ) (z : UniversalEnvelopingAlgebra R 𝔤) =
      algebraMap R D (χ z))

include hχ in
/-- Whenever `UniversalEnvelopingAlgebra.lift R (ψ.comp μ)` acts on every central element `z` by
`χ`, each shifted central generator `z - algebraMap R _ (χ z)` maps to `0`. -/
theorem enveloping_lift_sub_algebraMap_eq_zero
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤)) :
    UniversalEnvelopingAlgebra.lift R (ψ.comp μ)
      ((z : UniversalEnvelopingAlgebra R 𝔤) - algebraMap R _ (χ z)) = 0 := by
  rw [map_sub, hχ z, AlgHom.commutes, sub_self]

include hχ in
/-- Whenever `UniversalEnvelopingAlgebra.lift R (ψ.comp μ)` specializes every central element `z`
via `χ`, `PaperLib.Algebra.centralKernelIdeal χ` lies in the kernel of `lift R (ψ.comp μ)`. -/
theorem centralKernelIdeal_le_ker_enveloping_lift :
    PaperLib.Algebra.centralKernelIdeal χ ≤
      RingHom.ker (UniversalEnvelopingAlgebra.lift R (ψ.comp μ)).toRingHom := by
  rw [PaperLib.Algebra.centralKernelIdeal_def, Ideal.span_le]
  rintro _ ⟨z, rfl⟩
  exact enveloping_lift_sub_algebraMap_eq_zero ψ μ χ hχ z

/-- Descended `R`-algebra homomorphism `Φ_{μ, χ} : U_χ(𝔤) →ₐ[R] D` induced by a TDO Lie map `ψ`,
an Atiyah lift `μ : 𝔤 →ₗ⁅R⁆ E`, and a central character `χ`. -/
def twistedTDOCentralReductionHom : PaperLib.Algebra.CentralReduction χ →ₐ[R] D :=
  PaperLib.UniversalEnvelopingAlgebra.centralReductionLiftLie χ (ψ.comp μ) hχ

theorem twistedTDOCentralReductionHom_def :
    twistedTDOCentralReductionHom ψ μ χ hχ =
      PaperLib.UniversalEnvelopingAlgebra.centralReductionLiftLie χ (ψ.comp μ) hχ := (rfl)

@[simp, grind =] theorem twistedTDOCentralReductionHom_mk (u : UniversalEnvelopingAlgebra R 𝔤) :
    twistedTDOCentralReductionHom ψ μ χ hχ (PaperLib.Algebra.centralReductionMk χ u) =
      UniversalEnvelopingAlgebra.lift R (ψ.comp μ) u := (rfl)

@[simp, grind =] theorem twistedTDOCentralReductionHom_ιCentralReduction (x : 𝔤) :
    twistedTDOCentralReductionHom ψ μ χ hχ
        (PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ x) = ψ (μ x) :=
  PaperLib.UniversalEnvelopingAlgebra.centralReductionLiftLie_ιCentralReduction χ (ψ.comp μ) hχ x

include hχ in
/-- Unique factorization of `UniversalEnvelopingAlgebra.lift R (ψ.comp μ)` through an `R`-algebra
homomorphism `Φ : U_χ(𝔤) →ₐ[R] D` whenever `lift R (ψ.comp μ)` specializes `Z_R(U(𝔤))` via `χ`. -/
theorem existsUnique_twistedTDOCentralReductionHom :
    ∃! Φ : PaperLib.Algebra.CentralReduction χ →ₐ[R] D,
      Φ.comp (PaperLib.Algebra.centralReductionMk χ) =
        UniversalEnvelopingAlgebra.lift R (ψ.comp μ) :=
  (PaperLib.Algebra.existsUnique_centralReduction_algHom_iff χ
    (UniversalEnvelopingAlgebra.lift R (ψ.comp μ))).mpr hχ

end CentralDescent

end EnvelopingDescent

/-! ### Non-vacuity and sharpness witnesses for twisted Atiyah lifts -/

section MomentumLiftWitnesses

open _root_.Polynomial in
private noncomputable def sl2PolyDeriv (R : Type*) [CommRing R] :
    LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ Derivation R R[X] R[X] :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis R)
    (TauCeti.lie_slFinTwoBasis_zero_one R) (TauCeti.lie_slFinTwoBasis_two_zero R)
    (TauCeti.lie_slFinTwoBasis_two_one R)
    (-Polynomial.derivative' (R := R))
    ((Polynomial.X : R[X]) ^ 2 • Polynomial.derivative' (R := R))
    (-((2 : ℕ) • ((Polynomial.X : R[X]) • Polynomial.derivative' (R := R))))
    (Derivation.ext fun p ↦ by
      simp [two_smul, smul_eq_mul]; ring)
    (Derivation.ext fun p ↦ by
      simp [two_smul])
    (Derivation.ext fun p ↦ by
      simp [two_smul, smul_eq_mul]; ring)

private lemma sl2PolyDeriv_basis (R : Type*) [CommRing R] (i : Fin 3) :
    sl2PolyDeriv R (TauCeti.slFinTwoBasis R i) =
      ![-Polynomial.derivative' (R := R),
        (Polynomial.X : Polynomial R) ^ 2 • Polynomial.derivative' (R := R),
        -((2 : ℕ) • ((Polynomial.X : Polynomial R) • Polynomial.derivative' (R := R)))] i :=
  TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ i

private noncomputable def sl2PolyCocycle (R : Type*) [CommRing R] :
    LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R] Polynomial R :=
  (TauCeti.slFinTwoBasis R).constr R ![0, -Polynomial.X, 1]

private lemma sl2PolyCocycle_basis (R : Type*) [CommRing R] (i : Fin 3) :
    sl2PolyCocycle R (TauCeti.slFinTwoBasis R i) = ![0, -Polynomial.X, 1] i :=
  (TauCeti.slFinTwoBasis R).constr_basis R ![0, -Polynomial.X, 1] i

private lemma isAtiyahCocycle_sl2PolyCocycle (R : Type*) [CommRing R] :
    IsAtiyahCocycle (A := Polynomial R) (sl2PolyDeriv R) (sl2PolyCocycle R) := by
  have h01 := TauCeti.lie_slFinTwoBasis_zero_one R
  have h20 := TauCeti.lie_slFinTwoBasis_two_zero R
  have h21 := TauCeti.lie_slFinTwoBasis_two_one R
  have hb01 : sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R 0, TauCeti.slFinTwoBasis R 1⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R 0) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 1)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R 1)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 0)) := by
    rw [h01, sl2PolyCocycle_basis, sl2PolyDeriv_basis, sl2PolyDeriv_basis,
      sl2PolyCocycle_basis, sl2PolyCocycle_basis]
    simp [Polynomial.derivative'_apply]
  have hb20 : sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R 2, TauCeti.slFinTwoBasis R 0⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R 2) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 0)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R 0)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 2)) := by
    rw [h20, map_smul, sl2PolyCocycle_basis, sl2PolyDeriv_basis, sl2PolyDeriv_basis,
      sl2PolyCocycle_basis]
    simp [Polynomial.derivative'_apply]
  have hb21 : sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R 2, TauCeti.slFinTwoBasis R 1⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R 2) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 1)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R 1)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 2)) := by
    rw [h21, map_neg, map_smul, sl2PolyCocycle_basis, sl2PolyDeriv_basis, sl2PolyDeriv_basis,
      sl2PolyCocycle_basis]
    simp [two_smul, Polynomial.derivative'_apply]
  have hb10 : sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R 1, TauCeti.slFinTwoBasis R 0⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R 1) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 0)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R 0)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 1)) := by
    rw [← lie_skew, map_neg, hb01, neg_sub]
  have hb02 : sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R 0, TauCeti.slFinTwoBasis R 2⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R 0) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 2)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R 2)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 0)) := by
    rw [← lie_skew, map_neg, hb20, neg_sub]
  have hb12 : sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R 1, TauCeti.slFinTwoBasis R 2⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R 1) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 2)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R 2)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R 1)) := by
    rw [← lie_skew, map_neg, hb21, neg_sub]
  have hb : ∀ i j : Fin 3, sl2PolyCocycle R ⁅TauCeti.slFinTwoBasis R i, TauCeti.slFinTwoBasis R j⁆ =
      sl2PolyDeriv R (TauCeti.slFinTwoBasis R i) (sl2PolyCocycle R (TauCeti.slFinTwoBasis R j)) -
        sl2PolyDeriv R (TauCeti.slFinTwoBasis R j)
          (sl2PolyCocycle R (TauCeti.slFinTwoBasis R i)) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [lie_self, map_zero, sub_self]
    · exact hb01
    · exact hb02
    · exact hb10
    · simp only [lie_self, map_zero, sub_self]
    · exact hb12
    · exact hb20
    · exact hb21
    · simp only [lie_self, map_zero, sub_self]
  intro x y
  rw [← (TauCeti.slFinTwoBasis R).sum_equivFun x, ← (TauCeti.slFinTwoBasis R).sum_equivFun y]
  simp only [Fin.sum_univ_three, map_add, map_smul, add_lie, lie_add, smul_lie, lie_smul,
    add_apply, smul_apply, Derivation.map_smul, LieRinehartAlgebra.anchor_apply]
  have hact : ∀ (D : Derivation R (Polynomial R) (Polynomial R)) (p : Polynomial R), ⁅D, p⁆ = D p :=
    fun _ _ ↦ rfl
  simp only [hact, hb, Algebra.smul_def]; ring

private theorem exists_nonabelian_twistedAtiyahLift_witness :
    let A := Polynomial ℚ
    let ext := SplitAtiyah.picardAtiyahExtension ℚ A
    let τ := sl2PolyDeriv ℚ
    let lam : ℚ := 2
    lam ≠ 0 ∧ lam ≠ 1 ∧
      ⁅τ (TauCeti.slFinTwoBasis ℚ 0), τ (TauCeti.slFinTwoBasis ℚ 1)⁆ ≠ 0 ∧
      (∃ μ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ BaerPushout ext lam,
        IsTwistedAtiyahLift ext τ lam μ ∧
          μ (TauCeti.slFinTwoBasis ℚ 2) ≠
            BaerPushout.ofExt ext lam ⟨τ (TauCeti.slFinTwoBasis ℚ 2), 0⟩) ∧
      (∃ μ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ BaerPushout ext lam,
        ¬ IsTwistedAtiyahLift ext τ lam μ) ∧
      (∃ c, IsAtiyahCocycle (A := A) τ c) ∧
      (∃ c : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) →ₗ[ℚ]
          MvPolynomial (Fin 2) ℚ, ¬ IsAtiyahCocycle (A := MvPolynomial (Fin 2) ℚ) LieHom.id c) := by
  let A := Polynomial ℚ
  let ext := SplitAtiyah.picardAtiyahExtension ℚ A
  let τ := sl2PolyDeriv ℚ
  let lam : ℚ := 2
  have hne : ⁅τ (TauCeti.slFinTwoBasis ℚ 0), τ (TauCeti.slFinTwoBasis ℚ 1)⁆ ≠ 0 := by
    intro h0
    have hx := DFunLike.congr_fun h0 Polynomial.X
    have hval : ⁅τ (TauCeti.slFinTwoBasis ℚ 0), τ (TauCeti.slFinTwoBasis ℚ 1)⁆ Polynomial.X =
        -(2 : ℚ) • Polynomial.X := by
      rw [← τ.map_lie, TauCeti.lie_slFinTwoBasis_zero_one]
      change (sl2PolyDeriv ℚ (TauCeti.slFinTwoBasis ℚ 2)) Polynomial.X = -(2 : ℚ) • Polynomial.X
      rw [sl2PolyDeriv_basis]
      simp [two_smul]
    rw [hval, zero_apply] at hx
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hx
    norm_num at hc
  let μ₀ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ SplitAtiyah ℚ A :=
    { toFun := fun x ↦ ⟨τ x, 0⟩
      map_add' := fun _ _ ↦ SplitAtiyah.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ SplitAtiyah.ext (by simp) (by simp)
      map_lie' := fun {_ _} ↦ SplitAtiyah.ext (by simp) (by simp) }
  have hμ₀ : IsAtiyahLift ext τ μ₀ := fun _ ↦ by
    simp [ext, μ₀, SplitAtiyah.picardAtiyahExtension_σ]
  let μ₁ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ SplitAtiyah ℚ A :=
    twistAtiyahLift ext hμ₀ (sl2PolyCocycle ℚ) (isAtiyahCocycle_sl2PolyCocycle ℚ)
  have hμ₁ : IsAtiyahLift ext τ μ₁ :=
    isAtiyahLift_twistAtiyahLift ext hμ₀ _ (isAtiyahCocycle_sl2PolyCocycle ℚ)
  let μ_push := BaerPushout.liftPushout ext lam μ₁
  have hpush : IsTwistedAtiyahLift ext τ lam μ_push :=
    isTwistedAtiyahLift_liftPushout ext lam hμ₁
  have hdiff : μ_push (TauCeti.slFinTwoBasis ℚ 2) ≠
      BaerPushout.ofExt ext lam ⟨τ (TauCeti.slFinTwoBasis ℚ 2), 0⟩ := by
    intro heq
    have h1 := congrArg (BaerPushout.splitAtiyahHom ℚ A lam) heq
    have hs := congrArg SplitAtiyah.scalar h1
    dsimp only [μ_push, μ₁, μ₀, ext, A, lam] at hs
    simp only [BaerPushout.liftPushout_apply, BaerPushout.ofExt_apply,
      BaerPushout.splitAtiyahHom_mk', twistAtiyahLift_apply, SplitAtiyah.picardAtiyahExtension_ι,
      SplitAtiyah.scalar_add, SplitAtiyah.scalar_inl, LieHom.coe_mk, zero_add, smul_zero] at hs
    rw [sl2PolyCocycle_basis] at hs
    simp only [Matrix.cons_val_two] at hs
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hs
    norm_num at hc
  have hneg_lift : ¬ IsTwistedAtiyahLift ext τ lam 0 := fun h ↦ by
    have h0 := (isTwistedAtiyahLift_iff.mp h) (TauCeti.slFinTwoBasis ℚ 0)
    simp only [zero_apply, map_zero] at h0
    have hx := DFunLike.congr_fun h0 Polynomial.X
    dsimp only [τ, A] at hx
    rw [sl2PolyDeriv_basis] at hx
    simp only [Matrix.cons_val_zero, neg_apply, Polynomial.derivative'_apply,
      Polynomial.derivative_X, zero_apply] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hneg_coc : ¬ IsAtiyahCocycle (A := MvPolynomial (Fin 2) ℚ) LieHom.id
      ((SplitAtiyah.bivariateCurvedForm ℚ).restrictScalars ℚ) := fun hc ↦ by
    have h01 := hc (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.pderiv (1 : Fin 2))
    have hcurv := SplitAtiyah.curvature_bivariateCurvedForm_pderiv ℚ
    rw [SplitAtiyah.curvature_connectionOfForm_apply] at hcurv
    simp only [LinearMap.restrictScalars_apply, LieHom.id_apply,
      LieRinehartAlgebra.anchor_apply] at h01
    have h0 : (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      rw [← hcurv]
      change (MvPolynomial.pderiv 0) _ - (MvPolynomial.pderiv 1) _ -
        (SplitAtiyah.bivariateCurvedForm ℚ) ⁅MvPolynomial.pderiv 0, MvPolynomial.pderiv 1⁆ = 0
      rw [h01]; exact sub_self _
    exact one_ne_zero h0
  exact ⟨by norm_num, by norm_num, hne, ⟨μ_push, hpush, hdiff⟩, ⟨0, hneg_lift⟩,
    ⟨sl2PolyCocycle ℚ, isAtiyahCocycle_sl2PolyCocycle ℚ⟩, ⟨_, hneg_coc⟩⟩

end MomentumLiftWitnesses

end PaperLib.RepresentationTheory.Character

