/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.LefschetzCancellation
public import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Formal Tate-Twist Category and Stabilization Autoequivalences

Constructs the formal Tate-twist category `Tate(C, L)` (`PaperLib.CategoryTheory.TateTwistCat`) of
a monoidal category `(C, ⊗, 𝟙_ C)` along an object `L : C` satisfying
`PaperLib.CategoryTheory.HasLefschetzCancellation`, proves level-independence of stabilized hom
sets (`PaperLib.CategoryTheory.tateHomEquiv`), establishes preadditive, `R`-linear,
finite-biproduct, and idempotent-completeness permanence, constructs the group of Tate shift
autoequivalences (`PaperLib.CategoryTheory.tateShiftFunctor`,
`PaperLib.CategoryTheory.tateShiftEquivalence`) and Lefschetz absorption isomorphisms
(`PaperLib.CategoryTheory.tensorLefschetzTateIso`), and separates `HasLefschetzCancellation` from
tensor invertibility on `GradedObject ℕ (ModuleCat ℚ)`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.tateMinOffset`, `PaperLib.CategoryTheory.tateSrcExp`,
  `PaperLib.CategoryTheory.tateTgtExp`: minimal nonnegative stabilization offsets and canonical
  source/target exponents for formal Tate twists.
* `PaperLib.CategoryTheory.TateTwistCat`: objects `(X, m)` of the formal Tate-twist category
  `Tate(C, L)`, with categorical, preadditive, and `R`-linear structures.
* `PaperLib.CategoryTheory.rightTensorLevelShiftEquiv`, `PaperLib.CategoryTheory.tateComp`,
  `PaperLib.CategoryTheory.tateHomEquiv`, `PaperLib.CategoryTheory.tateHomAddEquiv`,
  `PaperLib.CategoryTheory.tateHomLinearEquiv`: common-offset level transport, composition, and
  level-independent hom bijections (plus additive and `R`-linear upgrades).
* `PaperLib.CategoryTheory.untwistedToTate`,
  `PaperLib.CategoryTheory.untwistedToTateFullyFaithful`,
  `PaperLib.CategoryTheory.tateShiftFunctor`, `PaperLib.CategoryTheory.tateShiftEquivalence`:
  untwisted fully faithful embedding and integer Tate shift autoequivalences.
* `PaperLib.CategoryTheory.rightTensorIterTateIso`,
  `PaperLib.CategoryTheory.tensorLefschetzTateIso`,
  `PaperLib.CategoryTheory.tensorLefschetzTateNatIso`,
  `PaperLib.CategoryTheory.lefschetzTateIsoUnitNegOne`: Lefschetz absorption isomorphisms in
  `TateTwistCat C L`.

## Main results

* `PaperLib.CategoryTheory.TateTwistCat.instCategory`,
  `PaperLib.CategoryTheory.TateTwistCat.instPreadditive`,
  `PaperLib.CategoryTheory.TateTwistCat.instLinear`,
  `PaperLib.CategoryTheory.TateTwistCat.instHasZeroObject`,
  `PaperLib.CategoryTheory.TateTwistCat.instHasBinaryBiproducts`,
  `PaperLib.CategoryTheory.TateTwistCat.instHasFiniteBiproducts`,
  `PaperLib.CategoryTheory.TateTwistCat.instIsIdempotentComplete`: categorical and additive/Karoubi
  permanence properties of `TateTwistCat C L`.
* `PaperLib.CategoryTheory.tateHomEquiv_canonical`, `PaperLib.CategoryTheory.tateHomEquiv_id`,
  `PaperLib.CategoryTheory.tateHomEquiv_shift`, `PaperLib.CategoryTheory.tateHomEquiv_comp`:
  unitality, shift compatibility, and functoriality of `tateHomEquiv`.
* `PaperLib.CategoryTheory.tateShiftFunctor_zero`, `PaperLib.CategoryTheory.tateShiftFunctor_add`,
  `PaperLib.CategoryTheory.isEquivalence_untwistedToTate`: strict group laws for Tate shift
  autoequivalences and equivalence criterion when `tensorRight L` is an equivalence.
* `PaperLib.CategoryTheory.not_essSurj_untwistedToTate_gradedDegOneQ`,
  `PaperLib.CategoryTheory.instNontrivialTateTwistCat`: separation between Lefschetz cancellation
  and tensor invertibility on `GradedObject ℕ (ModuleCat ℚ)`, and unconditional nontriviality.

## References

* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. IV, Ch. VII, and Ch. VIII, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 1 and 8, doi:10.1007/3-540-27950-4.
* [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15] (2015), American
  Mathematical Society, Providence, RI, Chapter 2, ISBN 978-1-4704-3441-0.

## Tags

Tate twist, Lefschetz cancellation, monoidal category, Chow motives, idempotent completion
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Idempotents

namespace PaperLib.CategoryTheory

universe v u

/-! ### Formal Tate-Twist Category and Universal Properties -/

section TateExponents

/-- Minimal nonnegative integer offset `max (-m).toNat (-n).toNat` for `(m, n) : ℤ × ℤ`. -/
@[expose]
def tateMinOffset (m n : ℤ) : ℕ := max (-m).toNat (-n).toNat

/-- Defining formula for `PaperLib.CategoryTheory.tateMinOffset`. -/
theorem tateMinOffset_def (m n : ℤ) :
    tateMinOffset m n = max (-m).toNat (-n).toNat := rfl

/-- At `(0, 0)`, the minimal Tate offset is `0`. -/
@[simp]
theorem tateMinOffset_zero_zero : tateMinOffset 0 0 = 0 := rfl

private theorem nonneg_add_tateMinOffset_left (m n : ℤ) : 0 ≤ m + (tateMinOffset m n : ℤ) := by
  have hle := Int.self_le_toNat (-m)
  have hmax : ((-m).toNat : ℤ) ≤ tateMinOffset m n := Int.ofNat_le.mpr (le_max_left _ _)
  omega

private theorem nonneg_add_tateMinOffset_right (m n : ℤ) : 0 ≤ n + (tateMinOffset m n : ℤ) := by
  have hle := Int.self_le_toNat (-n)
  have hmax : ((-n).toNat : ℤ) ≤ tateMinOffset m n := Int.ofNat_le.mpr (le_max_right _ _)
  omega

/-- Canonical source exponent `(n + tateMinOffset m n).toNat` for `TateTwistCat`. -/
@[expose]
def tateSrcExp (m n : ℤ) : ℕ := (n + (tateMinOffset m n : ℤ)).toNat

/-- Canonical target exponent `(m + tateMinOffset m n).toNat` for `TateTwistCat`. -/
@[expose]
def tateTgtExp (m n : ℤ) : ℕ := (m + (tateMinOffset m n : ℤ)).toNat

/-- Integer cast of `tateSrcExp m n` equals `n + tateMinOffset m n`. -/
@[simp]
theorem coe_tateSrcExp (m n : ℤ) : (tateSrcExp m n : ℤ) = n + (tateMinOffset m n : ℤ) :=
  Int.toNat_of_nonneg (nonneg_add_tateMinOffset_right m n)

/-- Integer cast of `tateTgtExp m n` equals `m + tateMinOffset m n`. -/
@[simp]
theorem coe_tateTgtExp (m n : ℤ) : (tateTgtExp m n : ℤ) = m + (tateMinOffset m n : ℤ) :=
  Int.toNat_of_nonneg (nonneg_add_tateMinOffset_left m n)

/-- At `(0, 0)`, `tateSrcExp 0 0 = 0`. -/
@[simp]
theorem tateSrcExp_zero_zero : tateSrcExp 0 0 = 0 := rfl

/-- At `(0, 0)`, `tateTgtExp 0 0 = 0`. -/
@[simp]
theorem tateTgtExp_zero_zero : tateTgtExp 0 0 = 0 := rfl

/-- On the diagonal `(m, m)`, `tateTgtExp m m = tateSrcExp m m`. -/
@[simp]
theorem tateTgtExp_self (m : ℤ) : tateTgtExp m m = tateSrcExp m m := rfl

/-- The exponent difference `(tateSrcExp m n : ℤ) - (tateTgtExp m n : ℤ)` equals `n - m`. -/
theorem tateSrcExp_sub_tateTgtExp (m n : ℤ) :
    (tateSrcExp m n : ℤ) - (tateTgtExp m n : ℤ) = n - m := by
  rw [coe_tateSrcExp, coe_tateTgtExp]
  omega

end TateExponents

/-- Objects of the formal Tate-twist category `Tate(C, L)`: formal pairs `(X, m)` with `X : C` and
`m : ℤ`. -/
@[ext]
structure TateTwistCat (C : Type u) (L : C) where
  /-- Underlying object in `C`. -/
  obj : C
  /-- Formal integer Tate twist `m : ℤ`. -/
  twist : ℤ

/-- Underlying object projection of `TateTwistCat.mk`. -/
@[simp]
theorem TateTwistCat.mk_obj {C : Type u} {L : C} (X : C) (m : ℤ) :
    (TateTwistCat.mk (L := L) X m).obj = X := rfl

/-- Integer twist projection of `TateTwistCat.mk`. -/
@[simp]
theorem TateTwistCat.mk_twist {C : Type u} {L : C} (X : C) (m : ℤ) :
    (TateTwistCat.mk (L := L) X m).twist = m := rfl

/-- `TateTwistCat C L` is nontrivial for every object `L : C`, since `(L, 0) ≠ (L, 1)`. -/
instance instNontrivialTateTwistCat {C : Type u} {L : C} : Nontrivial (TateTwistCat C L) :=
  ⟨⟨L, 0⟩, ⟨L, 1⟩, fun h ↦ Int.zero_ne_one (congrArg TateTwistCat.twist h)⟩

section TateCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Transport

private theorem rightTensorIterHomEquiv_congr_offset (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a b d₁ f =
      eqToHom (congrArg (fun n ↦ rightTensorIter L X (a + n)) hd) ≫
        rightTensorIterHomEquiv L X Y a b d₂ f ≫
        eqToHom (congrArg (fun n ↦ rightTensorIter L Y (b + n)) hd.symm) := by
  subst hd
  simp

private theorem rightTensorIterHomEquiv_comm_offset (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d e : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y (a + d) (b + d) e (rightTensorIterHomEquiv L X Y a b d f) =
      eqToHom (congrArg (rightTensorIter L X) (by omega)) ≫
        rightTensorIterHomEquiv L X Y (a + e) (b + e) d (rightTensorIterHomEquiv L X Y a b e f) ≫
        eqToHom (congrArg (rightTensorIter L Y) (by omega)) := by
  have heq := rightTensorIterHomEquiv_congr_offset L X Y a b (Nat.add_comm d e) f
  rw [rightTensorIterHomEquiv_add, rightTensorIterHomEquiv_add] at heq
  simp only [assoc, eqToHom_trans, eqToHom_trans_assoc] at heq
  rw [← cancel_epi (eqToHom (congrArg (rightTensorIter L X) (Nat.add_assoc a d e).symm)),
    ← cancel_mono (eqToHom (congrArg (rightTensorIter L Y) (Nat.add_assoc b d e)))]
  simpa only [assoc, eqToHom_trans, eqToHom_trans_assoc] using heq

/-- Common-offset level transport between exponent pairs satisfying `a₁ + b₂ = a₂ + b₁`. -/
noncomputable def rightTensorLevelShiftEquiv (L : C) [HasLefschetzCancellation L]
    (X Y : C) {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₂ = a₂ + b₁) :
    (rightTensorIter L X a₁ ⟶ rightTensorIter L Y b₁) ≃
      (rightTensorIter L X a₂ ⟶ rightTensorIter L Y b₂) :=
  (rightTensorIterHomEquiv L X Y a₁ b₁ b₂).trans
    (((eqToIso (congrArg (rightTensorIter L X) h)).homCongr
      (eqToIso (congrArg (rightTensorIter L Y) (Nat.add_comm b₁ b₂)))).trans
      (rightTensorIterHomEquiv L X Y a₂ b₂ b₁).symm)

private theorem rightTensorLevelShiftEquiv_spec (L : C) [HasLefschetzCancellation L]
    (X Y : C) {a₁ b₁ a₂ b₂ d₁ d₂ : ℕ} (h : a₁ + b₂ = a₂ + b₁) (ha : a₁ + d₁ = a₂ + d₂)
    (hb : b₁ + d₁ = b₂ + d₂) (f : rightTensorIter L X a₁ ⟶ rightTensorIter L Y b₁) :
    rightTensorIterHomEquiv L X Y a₂ b₂ d₂ (rightTensorLevelShiftEquiv L X Y h f) =
      eqToHom (congrArg (rightTensorIter L X) ha.symm) ≫
        rightTensorIterHomEquiv L X Y a₁ b₁ d₁ f ≫ eqToHom (congrArg (rightTensorIter L Y) hb) := by
  apply (rightTensorIterHomEquiv L X Y (a₂ + d₂) (b₂ + d₂) b₁).injective
  rw [rightTensorIterHomEquiv_comm_offset L X Y a₂ b₂ d₂ b₁]
  have hdef := (rightTensorIterHomEquiv L X Y a₂ b₂ b₁).apply_symm_apply
    (eqToHom (congrArg (rightTensorIter L X) h.symm) ≫ rightTensorIterHomEquiv L X Y a₁ b₁ b₂ f ≫
      eqToHom (congrArg (rightTensorIter L Y) (Nat.add_comm b₁ b₂)))
  change rightTensorIterHomEquiv L X Y a₂ b₂ b₁ (rightTensorLevelShiftEquiv L X Y h f) = _ at hdef
  rw [hdef, rightTensorIterHomEquiv_eqToHom_conj L h (Nat.add_comm b₁ b₂) d₂,
    rightTensorIterHomEquiv_eqToHom_conj L ha hb b₁ (rightTensorIterHomEquiv L X Y a₁ b₁ d₁ f)]
  have heq := rightTensorIterHomEquiv_congr_offset L X Y a₁ b₁ (by omega : b₂ + d₂ = d₁ + b₁) f
  rw [rightTensorIterHomEquiv_add, rightTensorIterHomEquiv_add] at heq
  simp only [assoc, eqToHom_trans, eqToHom_trans_assoc] at heq ⊢
  rw [← cancel_epi (eqToHom (congrArg (rightTensorIter L X)
      (by omega : a₁ + (b₂ + d₂) = a₂ + d₂ + b₁))),
    ← cancel_mono (eqToHom (congrArg (rightTensorIter L Y)
      (by omega : b₂ + d₂ + b₁ = b₁ + (b₂ + d₂))))]
  simpa only [assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, id_comp, comp_id] using heq

private theorem rightTensorLevelShiftEquiv_refl (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b : ℕ) (h : a + b = a + b := rfl)
    (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorLevelShiftEquiv L X Y h f = f := by
  simpa using rightTensorLevelShiftEquiv_spec L X Y h (d₁ := 0) (d₂ := 0) rfl rfl f

private theorem rightTensorLevelShiftEquiv_id (L : C) [HasLefschetzCancellation L]
    (X : C) {a₁ a₂ : ℕ} (h : a₁ + a₂ = a₂ + a₁) :
    rightTensorLevelShiftEquiv L X X h (𝟙 (rightTensorIter L X a₁)) =
      𝟙 (rightTensorIter L X a₂) := by
  apply (rightTensorIterHomEquiv L X X a₂ a₂ a₁).injective
  rw [rightTensorLevelShiftEquiv_spec L X X h (Nat.add_comm a₁ a₂) (Nat.add_comm a₁ a₂)]
  simp

private theorem rightTensorLevelShiftEquiv_symm (L : C) [HasLefschetzCancellation L]
    (X Y : C) {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₂ = a₂ + b₁)
    (g : rightTensorIter L X a₂ ⟶ rightTensorIter L Y b₂) :
    (rightTensorLevelShiftEquiv L X Y h).symm g = rightTensorLevelShiftEquiv L X Y h.symm g := by
  apply (rightTensorLevelShiftEquiv L X Y h).injective
  rw [(rightTensorLevelShiftEquiv L X Y h).apply_symm_apply]
  apply (rightTensorIterHomEquiv L X Y a₂ b₂ b₁).injective
  rw [rightTensorLevelShiftEquiv_spec L X Y h h (Nat.add_comm b₁ b₂),
    rightTensorLevelShiftEquiv_spec L X Y h.symm h.symm (Nat.add_comm b₂ b₁)]
  simp

private theorem rightTensorLevelShiftEquiv_trans (L : C) [HasLefschetzCancellation L]
    (X Y : C) {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (h₁₂ : a₁ + b₂ = a₂ + b₁) (h₂₃ : a₂ + b₃ = a₃ + b₂)
    (h₁₃ : a₁ + b₃ = a₃ + b₁) (f : rightTensorIter L X a₁ ⟶ rightTensorIter L Y b₁) :
    rightTensorLevelShiftEquiv L X Y h₂₃ (rightTensorLevelShiftEquiv L X Y h₁₂ f) =
      rightTensorLevelShiftEquiv L X Y h₁₃ f := by
  apply (rightTensorIterHomEquiv L X Y a₃ b₃ (b₁ + b₂)).injective
  rw [rightTensorLevelShiftEquiv_spec L X Y h₂₃ (d₁ := b₁ + b₃) (d₂ := b₁ + b₂)
      (by omega) (by omega),
    rightTensorLevelShiftEquiv_spec L X Y h₁₂ (d₁ := b₂ + b₃) (d₂ := b₁ + b₃)
      (by omega) (by omega),
    rightTensorLevelShiftEquiv_spec L X Y h₁₃ (d₁ := b₂ + b₃) (d₂ := b₁ + b₂)
      (by omega) (by omega)]
  simp

private theorem rightTensorLevelShiftEquiv_comp (L : C) [HasLefschetzCancellation L]
    {X Y Z : C} {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (hXY : a₁ + b₂ = a₂ + b₁) (hYZ : b₁ + c₂ = b₂ + c₁)
    (hXZ : a₁ + c₂ = a₂ + c₁) (f : rightTensorIter L X a₁ ⟶ rightTensorIter L Y b₁)
    (g : rightTensorIter L Y b₁ ⟶ rightTensorIter L Z c₁) :
    rightTensorLevelShiftEquiv L X Z hXZ (f ≫ g) =
      rightTensorLevelShiftEquiv L X Y hXY f ≫ rightTensorLevelShiftEquiv L Y Z hYZ g := by
  apply (rightTensorIterHomEquiv L X Z a₂ c₂ b₁).injective
  rw [rightTensorLevelShiftEquiv_spec L X Z hXZ (d₁ := b₂) (d₂ := b₁) hXY (by omega),
    rightTensorIterHomEquiv_comp L a₂ b₂ c₂ b₁, rightTensorIterHomEquiv_comp L a₁ b₁ c₁ b₂,
    rightTensorLevelShiftEquiv_spec L X Y hXY hXY (Nat.add_comm b₁ b₂),
    rightTensorLevelShiftEquiv_spec L Y Z hYZ (Nat.add_comm b₁ b₂) (by omega)]
  simp

/-- Composition of canonical representatives of morphisms in `TateTwistCat C L`. -/
noncomputable def tateComp (L : C) [HasLefschetzCancellation L] (P Q S : TateTwistCat C L)
    (f : rightTensorIter L P.obj (tateSrcExp P.twist Q.twist) ⟶
      rightTensorIter L Q.obj (tateTgtExp P.twist Q.twist))
    (g : rightTensorIter L Q.obj (tateSrcExp Q.twist S.twist) ⟶
      rightTensorIter L S.obj (tateTgtExp Q.twist S.twist)) :
    rightTensorIter L P.obj (tateSrcExp P.twist S.twist) ⟶
      rightTensorIter L S.obj (tateTgtExp P.twist S.twist) :=
  let a₀ := tateSrcExp P.twist Q.twist
  let b₀ := tateTgtExp P.twist Q.twist
  let c₀ := tateSrcExp Q.twist S.twist
  let d₀ := tateTgtExp Q.twist S.twist
  rightTensorLevelShiftEquiv L P.obj S.obj (by
      have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
      have := tateSrcExp_sub_tateTgtExp Q.twist S.twist
      have := tateSrcExp_sub_tateTgtExp P.twist S.twist
      omega)
    (rightTensorLevelShiftEquiv L P.obj Q.obj (by omega : a₀ + (b₀ + c₀) = (a₀ + c₀) + b₀) f ≫
      rightTensorLevelShiftEquiv L Q.obj S.obj (by omega : c₀ + (b₀ + d₀) = (b₀ + c₀) + d₀) g)

private theorem rightTensorLevelShiftEquiv_tateComp (L : C) [HasLefschetzCancellation L]
    {P Q S : TateTwistCat C L} {a b c : ℕ}
    (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) (hbc : (b : ℤ) - (c : ℤ) = S.twist - Q.twist)
    (f : rightTensorIter L P.obj (tateSrcExp P.twist Q.twist) ⟶
      rightTensorIter L Q.obj (tateTgtExp P.twist Q.twist))
    (g : rightTensorIter L Q.obj (tateSrcExp Q.twist S.twist) ⟶
      rightTensorIter L S.obj (tateTgtExp Q.twist S.twist)) :
    rightTensorLevelShiftEquiv L P.obj S.obj (a₂ := a) (b₂ := c)
        (by have := tateSrcExp_sub_tateTgtExp P.twist S.twist; omega) (tateComp L P Q S f g) =
      rightTensorLevelShiftEquiv L P.obj Q.obj (a₂ := a) (b₂ := b)
        (by have := tateSrcExp_sub_tateTgtExp P.twist Q.twist; omega) f ≫
      rightTensorLevelShiftEquiv L Q.obj S.obj (a₂ := b) (b₂ := c)
        (by have := tateSrcExp_sub_tateTgtExp Q.twist S.twist; omega) g := by
  let a₀ := tateSrcExp P.twist Q.twist
  let b₀ := tateTgtExp P.twist Q.twist
  let c₀ := tateSrcExp Q.twist S.twist
  let d₀ := tateTgtExp Q.twist S.twist
  have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
  have := tateSrcExp_sub_tateTgtExp Q.twist S.twist
  have := tateSrcExp_sub_tateTgtExp P.twist S.twist
  let A := a + a₀ + c₀
  let B := b + a₀ + c₀
  let C₀ := c + a₀ + c₀
  apply (rightTensorLevelShiftEquiv L P.obj S.obj (by omega : a + C₀ = A + c)).injective
  rw [rightTensorLevelShiftEquiv_comp L (a₁ := a) (b₁ := b) (c₁ := c)
      (a₂ := A) (b₂ := B) (c₂ := C₀) (by omega) (by omega) (by omega)]
  dsimp [tateComp]
  rw [rightTensorLevelShiftEquiv_trans L P.obj S.obj _ _ (by omega),
    rightTensorLevelShiftEquiv_trans L P.obj S.obj _ _ (by omega : (a₀ + c₀) + C₀ = A + (b₀ + d₀)),
    rightTensorLevelShiftEquiv_comp L (a₁ := a₀ + c₀) (b₁ := b₀ + c₀) (c₁ := b₀ + d₀)
      (a₂ := A) (b₂ := B) (c₂ := C₀) (by omega) (by omega) (by omega),
    rightTensorLevelShiftEquiv_trans L P.obj Q.obj _ _ (by omega : a₀ + B = A + b₀),
    rightTensorLevelShiftEquiv_trans L Q.obj S.obj _ _ (by omega : c₀ + C₀ = B + d₀),
    rightTensorLevelShiftEquiv_trans L P.obj Q.obj _ _ (by omega : a₀ + B = A + b₀),
    rightTensorLevelShiftEquiv_trans L Q.obj S.obj _ _ (by omega : c₀ + C₀ = B + d₀)]

namespace TateTwistCat

/-- Category structure on `TateTwistCat C L` under `HasLefschetzCancellation L`. -/
noncomputable instance instCategory {L : C} [HasLefschetzCancellation L] :
    Category.{v} (TateTwistCat C L) where
  Hom P Q := rightTensorIter L P.obj (tateSrcExp P.twist Q.twist) ⟶
    rightTensorIter L Q.obj (tateTgtExp P.twist Q.twist)
  id P := 𝟙 (rightTensorIter L P.obj (tateSrcExp P.twist P.twist))
  comp {P Q S} f g := tateComp L P Q S f g
  id_comp {P Q} f := by
    have h0 := tateSrcExp_sub_tateTgtExp P.twist Q.twist
    have h := rightTensorLevelShiftEquiv_tateComp L (P := P) (Q := P) (S := Q)
      (a := tateSrcExp P.twist Q.twist) (b := tateSrcExp P.twist Q.twist)
      (c := tateTgtExp P.twist Q.twist) (by omega) h0
      (𝟙 (rightTensorIter L P.obj (tateSrcExp P.twist P.twist))) f
    have hid : rightTensorLevelShiftEquiv L P.obj P.obj
        (a₁ := tateSrcExp P.twist P.twist) (b₁ := tateTgtExp P.twist P.twist)
        (a₂ := tateSrcExp P.twist Q.twist) (b₂ := tateSrcExp P.twist Q.twist)
        (Nat.add_comm _ _) (𝟙 _) = 𝟙 (rightTensorIter L P.obj (tateSrcExp P.twist Q.twist)) :=
      rightTensorLevelShiftEquiv_id L P.obj (Nat.add_comm _ _)
    rw [rightTensorLevelShiftEquiv_refl L, rightTensorLevelShiftEquiv_refl L, hid, id_comp] at h
    exact h
  comp_id {P Q} f := by
    have h0 := tateSrcExp_sub_tateTgtExp P.twist Q.twist
    have h := rightTensorLevelShiftEquiv_tateComp L (P := P) (Q := Q) (S := Q)
      (a := tateSrcExp P.twist Q.twist) (b := tateTgtExp P.twist Q.twist)
      (c := tateTgtExp P.twist Q.twist) h0 (by omega)
      f (𝟙 (rightTensorIter L Q.obj (tateSrcExp Q.twist Q.twist)))
    have hid : rightTensorLevelShiftEquiv L Q.obj Q.obj
        (a₁ := tateSrcExp Q.twist Q.twist) (b₁ := tateTgtExp Q.twist Q.twist)
        (a₂ := tateTgtExp P.twist Q.twist) (b₂ := tateTgtExp P.twist Q.twist)
        (Nat.add_comm _ _) (𝟙 _) = 𝟙 (rightTensorIter L Q.obj (tateTgtExp P.twist Q.twist)) :=
      rightTensorLevelShiftEquiv_id L Q.obj (Nat.add_comm _ _)
    rw [rightTensorLevelShiftEquiv_refl L, rightTensorLevelShiftEquiv_refl L, hid, comp_id] at h
    exact h
  assoc {P Q S W} f g k := by
    let a₁ := tateSrcExp P.twist Q.twist
    let b₁ := tateTgtExp P.twist Q.twist
    let a₂ := tateSrcExp Q.twist S.twist
    let b₂ := tateTgtExp Q.twist S.twist
    let a₃ := tateSrcExp S.twist W.twist
    let b₃ := tateTgtExp S.twist W.twist
    have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
    have := tateSrcExp_sub_tateTgtExp Q.twist S.twist
    have := tateSrcExp_sub_tateTgtExp S.twist W.twist
    have := tateSrcExp_sub_tateTgtExp P.twist W.twist
    let A := a₁ + a₂ + a₃
    let B := b₁ + a₂ + a₃
    let C₀ := b₁ + b₂ + a₃
    let D := b₁ + b₂ + b₃
    apply (rightTensorLevelShiftEquiv L P.obj W.obj
      (by omega : tateSrcExp P.twist W.twist + D = A + tateTgtExp P.twist W.twist)).injective
    rw [rightTensorLevelShiftEquiv_tateComp L (a := A) (b := C₀) (c := D) (by omega) (by omega),
      rightTensorLevelShiftEquiv_tateComp L (a := A) (b := B) (c := C₀) (by omega) (by omega),
      rightTensorLevelShiftEquiv_tateComp L (a := A) (b := B) (c := D) (by omega) (by omega),
      rightTensorLevelShiftEquiv_tateComp L (a := B) (b := C₀) (c := D) (by omega) (by omega),
      assoc]

end TateTwistCat

/-- Canonical level-independent bijection `τ_{a, b}` on morphisms in `TateTwistCat`. -/
noncomputable def tateHomEquiv (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) :
    (P ⟶ Q) ≃ (rightTensorIter L P.obj a ⟶ rightTensorIter L Q.obj b) :=
  rightTensorLevelShiftEquiv L P.obj Q.obj (by
    have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
    omega)

/-- Evaluating `tateHomEquiv` at the canonical exponents `(tateSrcExp, tateTgtExp)` is the
identity. -/
@[simp]
theorem tateHomEquiv_canonical (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) (f : P ⟶ Q) :
    tateHomEquiv L P Q (tateSrcExp_sub_tateTgtExp P.twist Q.twist) f = f :=
  rightTensorLevelShiftEquiv_refl L P.obj Q.obj _ _ _ f

/-- Compatibility of `PaperLib.CategoryTheory.tateHomEquiv` with identities. -/
@[simp]
theorem tateHomEquiv_id (L : C) [HasLefschetzCancellation L] (P : TateTwistCat C L) (a : ℕ)
    (ha : (a : ℤ) - (a : ℤ) = P.twist - P.twist := by rw [sub_self, sub_self]) :
    tateHomEquiv L P P ha (𝟙 P) = 𝟙 (rightTensorIter L P.obj a) :=
  rightTensorLevelShiftEquiv_id L P.obj _

/-- Compatibility of `(PaperLib.CategoryTheory.tateHomEquiv ...).symm` with identities. -/
@[simp]
theorem tateHomEquiv_symm_id (L : C) [HasLefschetzCancellation L]
    (P : TateTwistCat C L) (a : ℕ)
    (ha : (a : ℤ) - (a : ℤ) = P.twist - P.twist := by rw [sub_self, sub_self]) :
    (tateHomEquiv L P P ha).symm (𝟙 (rightTensorIter L P.obj a)) = 𝟙 P :=
  (tateHomEquiv L P P ha).injective (by simp)

/-- Level-shift compatibility between two instances of `PaperLib.CategoryTheory.tateHomEquiv`. -/
theorem tateHomEquiv_shift (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (d : ℕ) (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist)
    (hab' : ((a + d : ℕ) : ℤ) - ((b + d : ℕ) : ℤ) = Q.twist - P.twist) (f : P ⟶ Q) :
    tateHomEquiv L P Q hab' f =
      rightTensorIterHomEquiv L P.obj Q.obj a b d (tateHomEquiv L P Q hab f) := by
  have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
  dsimp [tateHomEquiv]
  have hspec := rightTensorLevelShiftEquiv_spec L P.obj Q.obj
    (a₁ := a) (b₁ := b) (a₂ := a + d) (b₂ := b + d) (d₁ := d) (d₂ := 0) (by omega) rfl rfl
    (rightTensorLevelShiftEquiv L P.obj Q.obj (by omega) f)
  rw [rightTensorIterHomEquiv_zero, eqToHom_refl, eqToHom_refl, id_comp, comp_id] at hspec
  rw [← hspec, rightTensorLevelShiftEquiv_trans L P.obj Q.obj _ _ (by omega)]

/-- Functorial compatibility of `PaperLib.CategoryTheory.tateHomEquiv` with composition. -/
theorem tateHomEquiv_comp (L : C) [HasLefschetzCancellation L]
    {P Q S : TateTwistCat C L} {a b c : ℕ}
    (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) (hbc : (b : ℤ) - (c : ℤ) = S.twist - Q.twist)
    (hac : (a : ℤ) - (c : ℤ) = S.twist - P.twist := by omega) (f : P ⟶ Q) (g : Q ⟶ S) :
    tateHomEquiv L P S hac (f ≫ g) = tateHomEquiv L P Q hab f ≫ tateHomEquiv L Q S hbc g :=
  rightTensorLevelShiftEquiv_tateComp L hab hbc f g

/-- Inverse level-independent hom bijections intertwine composition. -/
theorem tateHomEquiv_symm_comp (L : C) [HasLefschetzCancellation L]
    {P Q S : TateTwistCat C L} {a b c : ℕ}
    (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) (hbc : (b : ℤ) - (c : ℤ) = S.twist - Q.twist)
    (hac : (a : ℤ) - (c : ℤ) = S.twist - P.twist := by omega)
    (f : rightTensorIter L P.obj a ⟶ rightTensorIter L Q.obj b)
    (g : rightTensorIter L Q.obj b ⟶ rightTensorIter L S.obj c) :
    (tateHomEquiv L P S hac).symm (f ≫ g) =
      (tateHomEquiv L P Q hab).symm f ≫ (tateHomEquiv L Q S hbc).symm g :=
  (tateHomEquiv L P S hac).injective (by simp [tateHomEquiv_comp L hab hbc hac])

/-- Untwisted embedding functor `C ⥤ TateTwistCat C L` sending `X ↦ ⟨X, 0⟩`. -/
@[expose]
noncomputable def untwistedToTate (L : C) [HasLefschetzCancellation L] : C ⥤ TateTwistCat C L where
  obj X := ⟨X, 0⟩
  map {X Y} f := (tateHomEquiv L ⟨X, 0⟩ ⟨Y, 0⟩ (a := 0) (b := 0) rfl).symm f
  map_id X := tateHomEquiv_symm_id L ⟨X, 0⟩ 0 rfl
  map_comp {X Y Z} f g := tateHomEquiv_symm_comp L (P := ⟨X, 0⟩) (Q := ⟨Y, 0⟩) (S := ⟨Z, 0⟩)
    (a := 0) (b := 0) (c := 0) rfl rfl rfl f g

/-- Object action of `untwistedToTate L` sends `X` to `⟨X, 0⟩`. -/
@[simp, grind =]
theorem untwistedToTate_obj (L : C) [HasLefschetzCancellation L] (X : C) :
    (untwistedToTate L).obj X = ⟨X, 0⟩ := rfl

/-- Evaluating `tateHomEquiv` at `(0, 0)` on `(untwistedToTate L).map f` recovers `f`. -/
theorem tateHomEquiv_untwistedToTate_map (L : C) [HasLefschetzCancellation L] {X Y : C}
    (f : X ⟶ Y) : tateHomEquiv L ((untwistedToTate L).obj X) ((untwistedToTate L).obj Y)
      (a := 0) (b := 0) rfl ((untwistedToTate L).map f) = f :=
  (tateHomEquiv L ⟨X, 0⟩ ⟨Y, 0⟩ (a := 0) (b := 0) rfl).apply_symm_apply f

/-- Canonical full-faithfulness structure on `PaperLib.CategoryTheory.untwistedToTate`. -/
noncomputable def untwistedToTateFullyFaithful (L : C) [HasLefschetzCancellation L] :
    (untwistedToTate L).FullyFaithful where
  preimage f := tateHomEquiv L _ _ (a := 0) (b := 0) rfl f
  map_preimage {X Y} f := (tateHomEquiv L ⟨X, 0⟩ ⟨Y, 0⟩ (a := 0) (b := 0) rfl).symm_apply_apply f
  preimage_map {X Y} f := (tateHomEquiv L ⟨X, 0⟩ ⟨Y, 0⟩ (a := 0) (b := 0) rfl).apply_symm_apply f

/-- The untwisted embedding `untwistedToTate L` is faithful. -/
instance instFaithfulUntwistedToTate (L : C) [HasLefschetzCancellation L] :
    (untwistedToTate L).Faithful := (untwistedToTateFullyFaithful L).faithful

/-- The untwisted embedding `untwistedToTate L` is full. -/
instance instFullUntwistedToTate (L : C) [HasLefschetzCancellation L] :
    (untwistedToTate L).Full := (untwistedToTateFullyFaithful L).full

private theorem tateHomEquiv_eqToHom_conj (L : C) [HasLefschetzCancellation L]
    {X Y : C} {m₁ m₂ n₁ n₂ : ℤ} {a b : ℕ} (hm : m₁ = m₂) (hn : n₂ = n₁)
    (h₁ : (a : ℤ) - (b : ℤ) = n₁ - m₁) (h₂ : (a : ℤ) - (b : ℤ) = n₂ - m₂)
    (g : (⟨X, m₂⟩ : TateTwistCat C L) ⟶ ⟨Y, n₂⟩) :
    tateHomEquiv L ⟨X, m₁⟩ ⟨Y, n₁⟩ h₁
      (eqToHom (congrArg (TateTwistCat.mk X) hm) ≫ g ≫ eqToHom (congrArg (TateTwistCat.mk Y) hn)) =
      tateHomEquiv L ⟨X, m₂⟩ ⟨Y, n₂⟩ h₂ g := by
  subst hm
  subst hn
  simp

private theorem tateShiftMap_spec (L : C) [HasLefschetzCancellation L] (d : ℤ)
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) (f : P ⟶ Q) :
    tateHomEquiv L ⟨P.obj, P.twist + d⟩ ⟨Q.obj, Q.twist + d⟩ (a := a) (b := b) (by simp; omega)
      ((tateHomEquiv L ⟨P.obj, P.twist + d⟩ ⟨Q.obj, Q.twist + d⟩
        (a := tateSrcExp P.twist Q.twist) (b := tateTgtExp P.twist Q.twist) (by simp)).symm f) =
      tateHomEquiv L P Q hab f := by
  dsimp [tateHomEquiv]
  rw [rightTensorLevelShiftEquiv_symm L,
    rightTensorLevelShiftEquiv_trans L P.obj Q.obj _ _
      (by have := tateSrcExp_sub_tateTgtExp P.twist Q.twist; omega)]

/-- The `d`-th Tate twist functor on `TateTwistCat C L`, sending `⟨X, m⟩` to `⟨X, m + d⟩`. -/
@[expose]
noncomputable def tateShiftFunctor (L : C) [HasLefschetzCancellation L] (d : ℤ) :
    TateTwistCat C L ⥤ TateTwistCat C L where
  obj P := ⟨P.obj, P.twist + d⟩
  map {P Q} f := (tateHomEquiv L ⟨P.obj, P.twist + d⟩ ⟨Q.obj, Q.twist + d⟩
    (a := tateSrcExp P.twist Q.twist) (b := tateTgtExp P.twist Q.twist) (by simp)).symm f
  map_id P := by
    apply (tateHomEquiv L ⟨P.obj, P.twist + d⟩ ⟨P.obj, P.twist + d⟩
      (a := 0) (b := 0) (by simp)).injective
    rw [tateShiftMap_spec L d P P (a := 0) (b := 0) (by omega), tateHomEquiv_id L P 0,
      tateHomEquiv_id L ⟨P.obj, P.twist + d⟩ 0]
  map_comp {P Q S} f g := by
    let a := tateSrcExp P.twist Q.twist
    let b := tateTgtExp P.twist Q.twist
    let c := tateSrcExp Q.twist S.twist
    let e := tateTgtExp Q.twist S.twist
    have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
    have := tateSrcExp_sub_tateTgtExp Q.twist S.twist
    apply (tateHomEquiv L ⟨P.obj, P.twist + d⟩ ⟨S.obj, S.twist + d⟩
      (a := a + c) (b := b + e) (by simp; omega)).injective
    rw [tateShiftMap_spec L d P S (a := a + c) (b := b + e) (by omega),
      tateHomEquiv_comp L (Q := ⟨Q.obj, Q.twist + d⟩)
        (a := a + c) (b := b + c) (c := b + e) (by simp; omega) (by simp; omega) (by simp; omega),
      tateShiftMap_spec L d P Q (a := a + c) (b := b + c) (by omega),
      tateShiftMap_spec L d Q S (a := b + c) (b := b + e) (by omega),
      tateHomEquiv_comp L (a := a + c) (b := b + c) (c := b + e) (by omega) (by omega) (by omega)]

/-- Object action of `tateShiftFunctor L d` adds `d` to the integer twist. -/
@[simp, grind =]
theorem tateShiftFunctor_obj (L : C) [HasLefschetzCancellation L]
    (d : ℤ) (P : TateTwistCat C L) : (tateShiftFunctor L d).obj P = ⟨P.obj, P.twist + d⟩ := rfl

/-- `tateShiftFunctor L d` preserves the underlying stabilized representative under
`tateHomEquiv`. -/
theorem tateHomEquiv_tateShiftFunctor_map (L : C) [HasLefschetzCancellation L] (d : ℤ)
    {P Q : TateTwistCat C L} {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist)
    (habd : (a : ℤ) - (b : ℤ) = ((tateShiftFunctor L d).obj Q).twist -
      ((tateShiftFunctor L d).obj P).twist) (f : P ⟶ Q) :
    tateHomEquiv L ((tateShiftFunctor L d).obj P) ((tateShiftFunctor L d).obj Q) habd
      ((tateShiftFunctor L d).map f) = tateHomEquiv L P Q hab f := tateShiftMap_spec L d P Q hab f

/-- Strict identity law `tateShiftFunctor L 0 = 𝟭 (TateTwistCat C L)`. -/
@[simp]
theorem tateShiftFunctor_zero (L : C) [HasLefschetzCancellation L] :
    tateShiftFunctor L 0 = 𝟭 (TateTwistCat C L) := by
  refine CategoryTheory.Functor.ext (fun P ↦ by ext <;> simp) fun ⟨X, m⟩ ⟨Y, n⟩ f ↦ ?_
  have h0 := tateSrcExp_sub_tateTgtExp m n
  have h0' : (tateSrcExp m n : ℤ) - (tateTgtExp m n : ℤ) =
      ((tateShiftFunctor L 0).obj ⟨Y, n⟩).twist -
      ((tateShiftFunctor L 0).obj ⟨X, m⟩).twist := by simp
  apply (tateHomEquiv L ((tateShiftFunctor L 0).obj ⟨X, m⟩)
    ((tateShiftFunctor L 0).obj ⟨Y, n⟩) h0').injective
  exact (tateHomEquiv_tateShiftFunctor_map L 0 h0 h0' f).trans
    (tateHomEquiv_eqToHom_conj L (Int.add_zero m) (Int.add_zero n).symm h0' h0 f).symm

/-- Strict composition law
`tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁ = tateShiftFunctor L (d₂ + d₁)`. -/
theorem tateShiftFunctor_add (L : C) [HasLefschetzCancellation L] (d₁ d₂ : ℤ) :
    tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁ = tateShiftFunctor L (d₂ + d₁) := by
  refine CategoryTheory.Functor.ext (fun P ↦ by ext <;> simp [Int.add_assoc])
    fun ⟨X, m⟩ ⟨Y, n⟩ f ↦ ?_
  have h0 := tateSrcExp_sub_tateTgtExp m n
  have h2 : (tateSrcExp m n : ℤ) - (tateTgtExp m n : ℤ) =
      ((tateShiftFunctor L d₂).obj ⟨Y, n⟩).twist -
      ((tateShiftFunctor L d₂).obj ⟨X, m⟩).twist := by simp
  have h12 : (tateSrcExp m n : ℤ) - (tateTgtExp m n : ℤ) =
      ((tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁).obj ⟨Y, n⟩).twist -
      ((tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁).obj ⟨X, m⟩).twist := by simp
  have hsum : (tateSrcExp m n : ℤ) - (tateTgtExp m n : ℤ) =
      ((tateShiftFunctor L (d₂ + d₁)).obj ⟨Y, n⟩).twist -
      ((tateShiftFunctor L (d₂ + d₁)).obj ⟨X, m⟩).twist := by simp
  apply (tateHomEquiv L ((tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁).obj ⟨X, m⟩)
    ((tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁).obj ⟨Y, n⟩) h12).injective
  have lhs_eq : tateHomEquiv L _ _ h12 ((tateShiftFunctor L d₂ ⋙ tateShiftFunctor L d₁).map f) =
      tateHomEquiv L ⟨X, m⟩ ⟨Y, n⟩ h0 f :=
    (tateHomEquiv_tateShiftFunctor_map L d₁ h2 h12 ((tateShiftFunctor L d₂).map f)).trans
      (tateHomEquiv_tateShiftFunctor_map L d₂ h0 h2 f)
  exact lhs_eq.trans ((tateHomEquiv_eqToHom_conj L (Int.add_assoc m d₂ d₁)
    (Int.add_assoc n d₂ d₁).symm h12 hsum ((tateShiftFunctor L (d₂ + d₁)).map f)).trans
    (tateHomEquiv_tateShiftFunctor_map L (d₂ + d₁) h0 hsum f)).symm

/-- Autoequivalence of `TateTwistCat C L` given by `tateShiftFunctor L d` with quasi-inverse
`tateShiftFunctor L (-d)`. -/
@[expose, simps! functor inverse]
noncomputable def tateShiftEquivalence (L : C)
    [HasLefschetzCancellation L] (d : ℤ) : TateTwistCat C L ≌ TateTwistCat C L :=
  CategoryTheory.Equivalence.mk (tateShiftFunctor L d) (tateShiftFunctor L (-d))
    (eqToIso (by rw [tateShiftFunctor_add, add_neg_cancel, tateShiftFunctor_zero]))
    (eqToIso (by rw [tateShiftFunctor_add, neg_add_cancel, tateShiftFunctor_zero]))

/-- Every Tate shift endofunctor is an equivalence of categories. -/
instance instIsEquivalenceTateShiftFunctor (L : C) [HasLefschetzCancellation L] (d : ℤ) :
    (tateShiftFunctor L d).IsEquivalence := (tateShiftEquivalence L d).isEquivalence_functor

/-- Iterated canonical isomorphism `⟨rightTensorIter L X r, m⟩ ≅ ⟨X, m - r⟩` in `TateTwistCat`. -/
noncomputable def rightTensorIterTateIso (L : C) [HasLefschetzCancellation L]
    (X : C) (m : ℤ) (r : ℕ) : (⟨rightTensorIter L X r, m⟩ : TateTwistCat C L) ≅ ⟨X, m - (r : ℤ)⟩ :=
  let P : TateTwistCat C L := ⟨rightTensorIter L X r, m⟩
  let Q : TateTwistCat C L := ⟨X, m - (r : ℤ)⟩
  have hPQ : ((0 : ℕ) : ℤ) - (r : ℤ) = Q.twist - P.twist := by simp [P, Q]
  have hQP : (r : ℤ) - ((0 : ℕ) : ℤ) = P.twist - Q.twist := by simp [P, Q]
  let idr : rightTensorIter L P.obj 0 ⟶ rightTensorIter L Q.obj r := 𝟙 (rightTensorIter L X r)
  let idr' : rightTensorIter L Q.obj r ⟶ rightTensorIter L P.obj 0 := 𝟙 (rightTensorIter L X r)
  { hom := (tateHomEquiv L P Q hPQ).symm idr, inv := (tateHomEquiv L Q P hQP).symm idr'
    hom_inv_id := by
      have hPP : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = P.twist - P.twist := by omega
      have hc := tateHomEquiv_symm_comp L hPQ hQP hPP idr idr'
      rw [show idr ≫ idr' = 𝟙 (rightTensorIter L P.obj 0) from id_comp _,
        tateHomEquiv_symm_id L P 0 hPP] at hc
      exact hc.symm
    inv_hom_id := by
      have hQQ : (r : ℤ) - (r : ℤ) = Q.twist - Q.twist := by omega
      have hc := tateHomEquiv_symm_comp L hQP hPQ hQQ idr' idr
      rw [show idr' ≫ idr = 𝟙 (rightTensorIter L Q.obj r) from id_comp _,
        tateHomEquiv_symm_id L Q r hQQ] at hc
      exact hc.symm }

/-- Evaluating `tateHomEquiv` at `(0, r)` on `(rightTensorIterTateIso L X m r).hom` yields
`𝟙 (rightTensorIter L X r)`. -/
theorem tateHomEquiv_rightTensorIterTateIso_hom (L : C) [HasLefschetzCancellation L]
    (X : C) (m : ℤ) (r : ℕ)
    (h : ((0 : ℕ) : ℤ) - (r : ℤ) =
      (⟨X, m - (r : ℤ)⟩ : TateTwistCat C L).twist -
        (⟨rightTensorIter L X r, m⟩ : TateTwistCat C L).twist := by simp) :
    tateHomEquiv L (⟨rightTensorIter L X r, m⟩ : TateTwistCat C L) ⟨X, m - (r : ℤ)⟩ h
      (rightTensorIterTateIso L X m r).hom = 𝟙 (rightTensorIter L X r) :=
  (tateHomEquiv L ⟨rightTensorIter L X r, m⟩ ⟨X, m - (r : ℤ)⟩ h).apply_symm_apply _

/-- Evaluating `tateHomEquiv` at `(r, 0)` on `(rightTensorIterTateIso L X m r).inv` yields
`𝟙 (rightTensorIter L X r)`. -/
theorem tateHomEquiv_rightTensorIterTateIso_inv (L : C) [HasLefschetzCancellation L]
    (X : C) (m : ℤ) (r : ℕ)
    (h : (r : ℤ) - ((0 : ℕ) : ℤ) =
      (⟨rightTensorIter L X r, m⟩ : TateTwistCat C L).twist -
        (⟨X, m - (r : ℤ)⟩ : TateTwistCat C L).twist := by simp) :
    tateHomEquiv L (⟨X, m - (r : ℤ)⟩ : TateTwistCat C L) ⟨rightTensorIter L X r, m⟩ h
      (rightTensorIterTateIso L X m r).inv = 𝟙 (rightTensorIter L X r) :=
  (tateHomEquiv L ⟨X, m - (r : ℤ)⟩ ⟨rightTensorIter L X r, m⟩ h).apply_symm_apply _

/-- Canonical isomorphism `⟨X ⊗ L, m⟩ ≅ ⟨X, m - 1⟩` in `TateTwistCat`. -/
noncomputable def tensorLefschetzTateIso (L : C) [HasLefschetzCancellation L]
    (X : C) (m : ℤ) : (⟨X ⊗ L, m⟩ : TateTwistCat C L) ≅ ⟨X, m - 1⟩ :=
  rightTensorIterTateIso L X m 1 ≪≫ eqToIso (by ext <;> simp)

/-- Natural isomorphism
`tensorRight L ⋙ untwistedToTate L ≅ untwistedToTate L ⋙ tateShiftFunctor L (-1)`. -/
noncomputable def tensorLefschetzTateNatIso (L : C) [HasLefschetzCancellation L] :
    tensorRight L ⋙ untwistedToTate L ≅ untwistedToTate L ⋙ tateShiftFunctor L (-1) :=
  NatIso.ofComponents (fun X ↦ rightTensorIterTateIso L X 0 1 ≪≫ eqToIso (by ext <;> simp))
    fun {X Y} f ↦ by
      let F := tensorRight L ⋙ untwistedToTate L
      let G := untwistedToTate L ⋙ tateShiftFunctor L (-1)
      have hX : (0 : ℤ) - ((1 : ℕ) : ℤ) = 0 + -1 := by omega
      have hPQ : ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (G.obj Y).twist - (F.obj X).twist := by
        simp [F, G]
      apply (tateHomEquiv L (F.obj X) (G.obj Y) hPQ).injective
      have hspec : ∀ Z : C, tateHomEquiv L (F.obj Z) (G.obj Z) (a := 0) (b := 1) (by simp [F, G])
            ((rightTensorIterTateIso L Z 0 1).hom ≫ eqToHom (by ext <;> simp [G])) =
          (𝟙 (Z ⊗ L) : rightTensorIter L (F.obj Z).obj 0 ⟶
            rightTensorIter L (G.obj Z).obj 1) := fun Z ↦ by
        have h01 : ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) =
            (⟨Z, (0 : ℤ) - ((1 : ℕ) : ℤ)⟩ : TateTwistCat C L).twist - (F.obj Z).twist := by
          simp [F]
        have := tateHomEquiv_eqToHom_conj L (X := Z ⊗ L) (Y := Z) rfl hX.symm
          (by simp [F]) h01 (rightTensorIterTateIso L Z 0 1).hom
        rw [eqToHom_refl, id_comp] at this
        exact this.trans (tateHomEquiv_rightTensorIterTateIso_hom L Z 0 1 h01)
      have hlhs := tateHomEquiv_comp L (a := 0) (b := 0) (c := 1) (by simp [F]) (by simp [F, G]) hPQ
        (F.map f) ((rightTensorIterTateIso L Y 0 1).hom ≫ eqToHom (by ext <;> simp [G]))
      have hrhs := tateHomEquiv_comp L (a := 0) (b := 1) (c := 1) (by simp [F, G]) (by simp [G]) hPQ
        ((rightTensorIterTateIso L X 0 1).hom ≫ eqToHom (by ext <;> simp [G])) (G.map f)
      have hmap : tateHomEquiv L _ _ (a := 0) (b := 0) (by simp [F]) (F.map f) =
          (f ▷ L : rightTensorIter L (F.obj X).obj 0 ⟶ rightTensorIter L (F.obj Y).obj 0) :=
        tateHomEquiv_untwistedToTate_map L (f ▷ L)
      have hshift : tateHomEquiv L _ _ (a := 1) (b := 1) (by simp [G]) (G.map f) =
          (f ▷ L : rightTensorIter L (G.obj X).obj 1 ⟶ rightTensorIter L (G.obj Y).obj 1) := by
        refine (tateHomEquiv_tateShiftFunctor_map L (-1)
          (P := (untwistedToTate L).obj X) (Q := (untwistedToTate L).obj Y)
          (a := 1) (b := 1) (by simp) (by simp) ((untwistedToTate L).map f)).trans ?_
        rw [tateHomEquiv_shift L ((untwistedToTate L).obj X) ((untwistedToTate L).obj Y) 1
          (a := 0) (b := 0) (by simp) (by simp), tateHomEquiv_untwistedToTate_map L f]
        rfl
      refine (hlhs.trans ((congrArg₂ CategoryStruct.comp hmap (hspec Y)).trans
        (comp_id (f ▷ L)))).trans ?_
      exact (hrhs.trans ((congrArg₂ CategoryStruct.comp (hspec X) hshift).trans
        (id_comp (f ▷ L)))).symm

/-- Component of `(tensorLefschetzTateNatIso L).hom` at `X`. -/
@[simp]
theorem tensorLefschetzTateNatIso_hom_app (L : C) [HasLefschetzCancellation L] (X : C) :
    (tensorLefschetzTateNatIso L).hom.app X =
      (rightTensorIterTateIso L X 0 1).hom ≫ eqToHom (by ext <;> simp) := by
  rfl

/-- Canonical identification `(untwistedToTate L).obj L ≅ ⟨𝟙_ C, -1⟩`. -/
noncomputable def lefschetzTateIsoUnitNegOne (L : C) [HasLefschetzCancellation L] :
    (untwistedToTate L).obj L ≅ ⟨𝟙_ C, -1⟩ :=
  (untwistedToTate L).mapIso (λ_ L).symm ≪≫ tensorLefschetzTateIso L (𝟙_ C) 0 ≪≫
    eqToIso (by ext <;> simp)

/-- When `tensorRight L` is an equivalence, `untwistedToTate L` is an equivalence of categories. -/
theorem isEquivalence_untwistedToTate (L : C) [(tensorRight L).IsEquivalence] :
    have := HasLefschetzCancellation.of_isEquivalence_tensorRight L
    (untwistedToTate L).IsEquivalence := by
  have := HasLefschetzCancellation.of_isEquivalence_tensorRight L
  have hiter_equiv : ∀ k : ℕ, (rightTensorIterFunctor L k).IsEquivalence := fun k ↦ by
    induction k with
    | zero => exact (CategoryTheory.Equivalence.refl (C := C)).isEquivalence_functor
    | succ k ih => exact ((rightTensorIterFunctor L k).asEquivalence.trans
        (tensorRight L).asEquivalence).isEquivalence_functor
  have : (untwistedToTate L).EssSurj :=
    { mem_essImage := fun ⟨X, m⟩ ↦ by
        cases m with
        | ofNat k =>
          have := hiter_equiv k
          let Y := (rightTensorIterFunctor L k).inv.obj X
          let eY : rightTensorIter L Y k ≅ X := eqToIso (rightTensorIterFunctor_obj L k Y).symm ≪≫
            (rightTensorIterFunctor L k).asEquivalence.counitIso.app X
          exact ⟨Y, ⟨eqToIso (by ext <;> simp) ≪≫ (rightTensorIterTateIso L Y (k : ℤ) k).symm ≪≫
            eqToIso (by ext <;> simp) ≪≫
            (tateShiftFunctor L (k : ℤ)).mapIso ((untwistedToTate L).mapIso eY) ≪≫
            eqToIso (by ext <;> simp)⟩⟩
        | negSucc k =>
          exact ⟨rightTensorIter L X (k + 1),
            ⟨eqToIso rfl ≪≫ rightTensorIterTateIso L X 0 (k + 1) ≪≫
            eqToIso (TateTwistCat.ext rfl
              (by change (0 : ℤ) - ((k + 1 : ℕ) : ℤ) = Int.negSucc k; omega))⟩⟩ }
  exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }

end Transport

section AdditiveLinearKaroubi

/-- Common-offset level transport preserves addition of morphisms. -/
theorem rightTensorLevelShiftEquiv_add [Preadditive C] [MonoidalPreadditive C]
    (L : C) [HasLefschetzCancellation L] (X Y : C) {a₁ b₁ a₂ b₂ : ℕ}
    (h : a₁ + b₂ = a₂ + b₁) (f g : rightTensorIter L X a₁ ⟶ rightTensorIter L Y b₁) :
    rightTensorLevelShiftEquiv L X Y h (f + g) =
      rightTensorLevelShiftEquiv L X Y h f + rightTensorLevelShiftEquiv L X Y h g := by
  apply (rightTensorIterHomEquiv L X Y a₂ b₂ b₁).injective
  rw [rightTensorIterHomEquiv_add_hom, rightTensorLevelShiftEquiv_spec L X Y h h (Nat.add_comm _ _),
    rightTensorLevelShiftEquiv_spec L X Y h h (Nat.add_comm _ _),
    rightTensorLevelShiftEquiv_spec L X Y h h (Nat.add_comm _ _), rightTensorIterHomEquiv_add_hom]
  simp [Preadditive.add_comp, Preadditive.comp_add]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

namespace TateTwistCat

/-- Preadditive category structure on `TateTwistCat C L`. -/
noncomputable instance instPreadditive {L : C} [HasLefschetzCancellation L] :
    Preadditive (TateTwistCat C L) :=
  let homGrp : ∀ P Q : TateTwistCat C L, AddCommGroup (P ⟶ Q) := fun P Q ↦
    inferInstanceAs (AddCommGroup (rightTensorIter L P.obj (tateSrcExp P.twist Q.twist) ⟶
      rightTensorIter L Q.obj (tateTgtExp P.twist Q.twist)))
  { homGroup := homGrp
    add_comp := fun P Q S f f' g ↦ by
      change tateComp L P Q S (@HAdd.hAdd _ _ _ (@instHAdd _ (homGrp P Q).toAdd) f f') g =
        @HAdd.hAdd _ _ _ (@instHAdd _ (homGrp P S).toAdd)
          (tateComp L P Q S f g) (tateComp L P Q S f' g)
      dsimp [tateComp, homGrp]
      rw [rightTensorLevelShiftEquiv_add L, Preadditive.add_comp, rightTensorLevelShiftEquiv_add L]
    comp_add := fun P Q S f g g' ↦ by
      change tateComp L P Q S f (@HAdd.hAdd _ _ _ (@instHAdd _ (homGrp Q S).toAdd) g g') =
        @HAdd.hAdd _ _ _ (@instHAdd _ (homGrp P S).toAdd)
          (tateComp L P Q S f g) (tateComp L P Q S f g')
      dsimp [tateComp, homGrp]
      rw [rightTensorLevelShiftEquiv_add L, Preadditive.comp_add,
        rightTensorLevelShiftEquiv_add L] }

end TateTwistCat

/-- Additive-group isomorphism upgrade of `PaperLib.CategoryTheory.tateHomEquiv`. -/
noncomputable def tateHomAddEquiv (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) :
    (P ⟶ Q) ≃+ (rightTensorIter L P.obj a ⟶ rightTensorIter L Q.obj b) :=
  { tateHomEquiv L P Q hab with map_add' := rightTensorLevelShiftEquiv_add L P.obj Q.obj _ }

/-- Forward evaluation of `tateHomAddEquiv` agrees with `tateHomEquiv`. -/
@[simp]
theorem tateHomAddEquiv_apply (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) (f : P ⟶ Q) :
    tateHomAddEquiv L P Q hab f = tateHomEquiv L P Q hab f := by
  rfl

/-- Inverse evaluation of `tateHomAddEquiv` agrees with `tateHomEquiv`. -/
@[simp]
theorem tateHomAddEquiv_symm_apply (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist)
    (g : rightTensorIter L P.obj a ⟶ rightTensorIter L Q.obj b) :
    (tateHomAddEquiv L P Q hab).symm g = (tateHomEquiv L P Q hab).symm g := by
  rfl

/-- `tateHomEquiv` preserves addition of morphisms. -/
@[simp]
theorem tateHomEquiv_add (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist)
    (f g : P ⟶ Q) :
    tateHomEquiv L P Q hab (f + g) = tateHomEquiv L P Q hab f + tateHomEquiv L P Q hab g :=
  (tateHomAddEquiv L P Q hab).map_add f g

/-- `tateHomEquiv` preserves zero morphisms. -/
@[simp]
theorem tateHomEquiv_zero (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) :
    tateHomEquiv L P Q hab (0 : P ⟶ Q) = 0 :=
  (tateHomAddEquiv L P Q hab).map_zero

/-- Additivity of `untwistedToTate L`. -/
instance instAdditiveUntwistedToTate {L : C} [HasLefschetzCancellation L] :
    (untwistedToTate L).Additive where
  map_add {X Y} := by
    have h0 : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) =
        ((untwistedToTate L).obj Y).twist - ((untwistedToTate L).obj X).twist := rfl
    intro f g
    apply (tateHomAddEquiv L ((untwistedToTate L).obj X) ((untwistedToTate L).obj Y) h0).injective
    rw [map_add, tateHomAddEquiv_apply, tateHomAddEquiv_apply, tateHomAddEquiv_apply,
      tateHomEquiv_untwistedToTate_map, tateHomEquiv_untwistedToTate_map,
      tateHomEquiv_untwistedToTate_map]
    rfl

/-- Additivity of every Tate shift endofunctor. -/
instance instAdditiveTateShiftFunctor {L : C} [HasLefschetzCancellation L] (d : ℤ) :
    (tateShiftFunctor L d).Additive where
  map_add {P Q} {f g} := by
    have h0 := tateSrcExp_sub_tateTgtExp P.twist Q.twist
    have hd : ((tateSrcExp P.twist Q.twist : ℤ) - (tateTgtExp P.twist Q.twist : ℤ)) =
        ((tateShiftFunctor L d).obj Q).twist - ((tateShiftFunctor L d).obj P).twist := by simp
    apply (tateHomAddEquiv L ((tateShiftFunctor L d).obj P)
      ((tateShiftFunctor L d).obj Q) hd).injective
    exact ((tateHomEquiv_tateShiftFunctor_map L d h0 hd (f + g)).trans
      (rightTensorLevelShiftEquiv_add L P.obj Q.obj _ f g)).trans
      (((tateHomAddEquiv L ((tateShiftFunctor L d).obj P)
        ((tateShiftFunctor L d).obj Q) hd).map_add _ _).trans
        (congrArg₂ HAdd.hAdd (tateHomEquiv_tateShiftFunctor_map L d h0 hd f)
          (tateHomEquiv_tateShiftFunctor_map L d h0 hd g))).symm

namespace TateTwistCat

/-- Zero object in `TateTwistCat C L` inherited from `C`. -/
instance instHasZeroObject {L : C} [HasLefschetzCancellation L] [HasZeroObject C] :
    HasZeroObject (TateTwistCat C L) := by
  let Z : C := Limits.HasZeroObject.zero.choose
  have hZ : IsZero Z := Limits.HasZeroObject.zero.choose_spec
  refine ⟨⟨⟨Z, 0⟩, (IsZero.iff_id_eq_zero _).mpr ?_⟩⟩
  apply (tateHomAddEquiv L ⟨Z, 0⟩ ⟨Z, 0⟩ (a := 0) (b := 0) rfl).injective
  rw [map_zero, tateHomAddEquiv_apply, tateHomEquiv_id L ⟨Z, 0⟩ 0 rfl]
  exact hZ.eq_of_src _ _

/-- Binary biproducts in `TateTwistCat C L` at common upper twist `max m₁ m₂`. -/
instance instHasBinaryBiproducts {L : C} [HasLefschetzCancellation L]
    [HasBinaryBiproducts C] : HasBinaryBiproducts (TateTwistCat C L) :=
  HasBinaryBiproducts.mk fun (P₁ P₂ : TateTwistCat C L) ↦ by
    let M : ℤ := max P₁.twist P₂.twist
    let r₁ : ℕ := (M - P₁.twist).toNat
    let r₂ : ℕ := (M - P₂.twist).toNat
    have hr₁ : M - (r₁ : ℤ) = P₁.twist := by
      have hc : (r₁ : ℤ) = M - P₁.twist :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_left P₁.twist P₂.twist))
      omega
    have hr₂ : M - (r₂ : ℤ) = P₂.twist := by
      have hc : (r₂ : ℤ) = M - P₂.twist :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_right P₁.twist P₂.twist))
      omega
    let Y₁ : C := rightTensorIter L P₁.obj r₁
    let Y₂ : C := rightTensorIter L P₂.obj r₂
    let F : C ⥤ TateTwistCat C L := untwistedToTate L ⋙ tateShiftFunctor L M
    have hP₁ : (⟨P₁.obj, M - (r₁ : ℤ)⟩ : TateTwistCat C L) = P₁ := TateTwistCat.ext rfl hr₁
    have hP₂ : (⟨P₂.obj, M - (r₂ : ℤ)⟩ : TateTwistCat C L) = P₂ := TateTwistCat.ext rfl hr₂
    let e₁ : P₁ ≅ F.obj Y₁ := eqToIso hP₁.symm ≪≫ (rightTensorIterTateIso L P₁.obj M r₁).symm ≪≫
      eqToIso (by ext <;> simp [F, Y₁])
    let e₂ : P₂ ≅ F.obj Y₂ := eqToIso hP₂.symm ≪≫ (rightTensorIterTateIso L P₂.obj M r₂).symm ≪≫
      eqToIso (by ext <;> simp [F, Y₂])
    let bcC : BinaryBicone Y₁ Y₂ := BinaryBiproduct.bicone Y₁ Y₂
    have htotF : F.map bcC.fst ≫ F.map bcC.inl + F.map bcC.snd ≫ F.map bcC.inr =
        𝟙 (F.obj bcC.pt) := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_add,
        IsBilimit.binary_total (BinaryBiproduct.isBilimit Y₁ Y₂), F.map_id]
    let bcT : BinaryBicone P₁ P₂ :=
      { pt := F.obj bcC.pt, fst := F.map bcC.fst ≫ e₁.inv, snd := F.map bcC.snd ≫ e₂.inv
        inl := e₁.hom ≫ F.map bcC.inl, inr := e₂.hom ≫ F.map bcC.inr
        inl_fst := by rw [assoc, ← F.map_comp_assoc, bcC.inl_fst, F.map_id, id_comp, e₁.hom_inv_id]
        inl_snd := by rw [assoc, ← F.map_comp_assoc, bcC.inl_snd, F.map_zero, zero_comp, comp_zero]
        inr_fst := by rw [assoc, ← F.map_comp_assoc, bcC.inr_fst, F.map_zero, zero_comp, comp_zero]
        inr_snd := by
          rw [assoc, ← F.map_comp_assoc, bcC.inr_snd, F.map_id, id_comp, e₂.hom_inv_id] }
    refine hasBinaryBiproduct_of_total bcT ?_
    change (F.map bcC.fst ≫ e₁.inv) ≫ (e₁.hom ≫ F.map bcC.inl) +
      (F.map bcC.snd ≫ e₂.inv) ≫ (e₂.hom ≫ F.map bcC.inr) = 𝟙 (F.obj bcC.pt)
    rw [assoc, Iso.inv_hom_id_assoc, assoc, Iso.inv_hom_id_assoc, htotF]

/-- Finite biproducts in `TateTwistCat C L` inherited from `HasFiniteBiproducts C`. -/
instance instHasFiniteBiproducts {L : C} [HasLefschetzCancellation L]
    [HasFiniteBiproducts C] : HasFiniteBiproducts (TateTwistCat C L) := by
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have : HasTerminal (TateTwistCat C L) := (isZero_zero (TateTwistCat C L)).isTerminal.hasTerminal
  have : HasBinaryProducts (TateTwistCat C L) := hasBinaryProducts_of_hasBinaryBiproducts
  have : HasFiniteProducts (TateTwistCat C L) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end TateTwistCat

end Preadditive

section Linear

variable {R : Type*} [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C]

/-- Common-offset level transport commutes with `R`-scalar multiplication. -/
theorem rightTensorLevelShiftEquiv_smul (L : C) [HasLefschetzCancellation L]
    (X Y : C) {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₂ = a₂ + b₁) (r : R)
    (f : rightTensorIter L X a₁ ⟶ rightTensorIter L Y b₁) :
    rightTensorLevelShiftEquiv L X Y h (r • f) = r • rightTensorLevelShiftEquiv L X Y h f := by
  apply (rightTensorIterHomEquiv L X Y a₂ b₂ b₁).injective
  rw [rightTensorIterHomEquiv_smul, rightTensorLevelShiftEquiv_spec L X Y h h (Nat.add_comm _ _),
    rightTensorLevelShiftEquiv_spec L X Y h h (Nat.add_comm _ _), rightTensorIterHomEquiv_smul]
  simp [Linear.smul_comp, Linear.comp_smul]

namespace TateTwistCat

/-- `R`-linear category structure on `TateTwistCat C L`. -/
noncomputable instance instLinear {L : C} [HasLefschetzCancellation L] :
    Linear R (TateTwistCat C L) :=
  let homMod : ∀ P Q : TateTwistCat C L, Module R (P ⟶ Q) := fun P Q ↦
    inferInstanceAs (Module R (rightTensorIter L P.obj (tateSrcExp P.twist Q.twist) ⟶
      rightTensorIter L Q.obj (tateTgtExp P.twist Q.twist)))
  { homModule := homMod
    smul_comp := fun P Q S r f g ↦ by
      change tateComp L P Q S (@HSMul.hSMul _ _ _ (@instHSMul _ _ (homMod P Q).toSMul) r f) g =
        @HSMul.hSMul _ _ _ (@instHSMul _ _ (homMod P S).toSMul) r (tateComp L P Q S f g)
      dsimp [tateComp, homMod]
      rw [rightTensorLevelShiftEquiv_smul L, Linear.smul_comp, rightTensorLevelShiftEquiv_smul L]
    comp_smul := fun P Q S f r g ↦ by
      change tateComp L P Q S f (@HSMul.hSMul _ _ _ (@instHSMul _ _ (homMod Q S).toSMul) r g) =
        @HSMul.hSMul _ _ _ (@instHSMul _ _ (homMod P S).toSMul) r (tateComp L P Q S f g)
      dsimp [tateComp, homMod]
      rw [rightTensorLevelShiftEquiv_smul L, Linear.comp_smul, rightTensorLevelShiftEquiv_smul L] }

end TateTwistCat

variable (R) in
/-- `R`-linear isomorphism upgrade of `PaperLib.CategoryTheory.tateHomEquiv`. -/
noncomputable def tateHomLinearEquiv (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) :
    (P ⟶ Q) ≃ₗ[R] (rightTensorIter L P.obj a ⟶ rightTensorIter L Q.obj b) :=
  { tateHomAddEquiv L P Q hab with
    map_smul' r f := by
      have := tateSrcExp_sub_tateTgtExp P.twist Q.twist
      exact rightTensorLevelShiftEquiv_smul L P.obj Q.obj (by omega) r f }

/-- Forward evaluation of `tateHomLinearEquiv` agrees with `tateHomEquiv`. -/
@[simp]
theorem tateHomLinearEquiv_apply (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist) (f : P ⟶ Q) :
    tateHomLinearEquiv R L P Q hab f = tateHomEquiv L P Q hab f := by
  rfl

/-- Inverse evaluation of `tateHomLinearEquiv` agrees with `tateHomEquiv`. -/
@[simp]
theorem tateHomLinearEquiv_symm_apply (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist)
    (g : rightTensorIter L P.obj a ⟶ rightTensorIter L Q.obj b) :
    (tateHomLinearEquiv R L P Q hab).symm g = (tateHomEquiv L P Q hab).symm g := by
  rfl

/-- `tateHomEquiv` preserves `R`-scalar multiplication of morphisms. -/
@[simp]
theorem tateHomEquiv_smul (L : C) [HasLefschetzCancellation L]
    (P Q : TateTwistCat C L) {a b : ℕ} (hab : (a : ℤ) - (b : ℤ) = Q.twist - P.twist)
    (r : R) (f : P ⟶ Q) :
    tateHomEquiv L P Q hab (r • f) = r • tateHomEquiv L P Q hab f :=
  (tateHomLinearEquiv R L P Q hab).map_smul r f

/-- `R`-linearity of `untwistedToTate L`. -/
instance instLinearUntwistedToTate {L : C} [HasLefschetzCancellation L] :
    (untwistedToTate L).Linear R where
  map_smul {X Y} f r := by
    have h0 : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) =
        ((untwistedToTate L).obj Y).twist - ((untwistedToTate L).obj X).twist := rfl
    apply (tateHomLinearEquiv R L ((untwistedToTate L).obj X)
      ((untwistedToTate L).obj Y) h0).injective
    rw [map_smul, tateHomLinearEquiv_apply, tateHomLinearEquiv_apply,
      tateHomEquiv_untwistedToTate_map, tateHomEquiv_untwistedToTate_map]
    rfl

end Linear

namespace TateTwistCat

/-- Idempotent completeness of `TateTwistCat C L` from `IsIdempotentComplete C`. -/
instance instIsIdempotentComplete {L : C} [HasLefschetzCancellation L]
    [IsIdempotentComplete C] : IsIdempotentComplete (TateTwistCat C L) where
  idempotents_split P p hp := by
    let r : ℕ := tateSrcExp P.twist P.twist
    have hr : (r : ℤ) - (r : ℤ) = P.twist - P.twist := by rw [sub_self, sub_self]
    let pC := tateHomEquiv L P P hr p
    have hpC : pC ≫ pC = pC := by
      dsimp [pC]
      rw [← tateHomEquiv_comp L hr hr hr, hp]
    obtain ⟨Y, iC, eC, hie, ei⟩ :=
      IsIdempotentComplete.idempotents_split (rightTensorIter L P.obj r) pC hpC
    let Q : TateTwistCat C L := ⟨Y, P.twist + (r : ℤ)⟩
    have hQP0 : ((0 : ℕ) : ℤ) - (r : ℤ) = P.twist - Q.twist := by simp [Q]
    have hPQ0 : (r : ℤ) - ((0 : ℕ) : ℤ) = Q.twist - P.twist := by simp [Q]
    have hQQ : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = Q.twist - Q.twist := by omega
    let iC' : rightTensorIter L Q.obj 0 ⟶ rightTensorIter L P.obj r := iC
    let eC' : rightTensorIter L P.obj r ⟶ rightTensorIter L Q.obj 0 := eC
    refine ⟨Q, (tateHomEquiv L Q P hQP0).symm iC', (tateHomEquiv L P Q hPQ0).symm eC', ?_, ?_⟩
    · have hc := tateHomEquiv_symm_comp L hQP0 hPQ0 hQQ iC' eC'
      rw [show iC' ≫ eC' = 𝟙 (rightTensorIter L Q.obj 0) from hie,
        tateHomEquiv_symm_id L Q 0 hQQ] at hc
      exact hc.symm
    · have hc := tateHomEquiv_symm_comp L hPQ0 hQP0 hr eC' iC'
      rw [show eC' ≫ iC' = pC from ei] at hc
      exact hc.symm.trans ((tateHomEquiv L P P hr).symm_apply_apply p)

end TateTwistCat

end AdditiveLinearKaroubi

end TateCategory

section SeparatingWitness

/-- Separating witness between Lefschetz cancellation and tensor invertibility:
`untwistedToTate gradedDegOneQ` is fully faithful yet *not* essentially surjective. -/
theorem not_essSurj_untwistedToTate_gradedDegOneQ :
    ¬ (untwistedToTate gradedDegOneQ).EssSurj := by
  intro hEss
  let U : GradedObject ℕ (ModuleCat ℚ) := 𝟙_ (GradedObject ℕ (ModuleCat ℚ))
  let P : TateTwistCat (GradedObject ℕ (ModuleCat ℚ)) gradedDegOneQ := ⟨U, 1⟩
  let Y : GradedObject ℕ (ModuleCat ℚ) := (untwistedToTate gradedDegOneQ).objPreimage P
  let e : (untwistedToTate gradedDegOneQ).obj Y ≅ P :=
    (untwistedToTate gradedDegOneQ).objObjPreimageIso P
  have hPY : ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) =
      ((untwistedToTate gradedDegOneQ).obj Y).twist - P.twist := by simp [P]
  have hYP : ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) =
      P.twist - ((untwistedToTate gradedDegOneQ).obj Y).twist := by simp [P]
  let f : U ⟶ Y ⊗ gradedDegOneQ :=
    tateHomEquiv gradedDegOneQ P ((untwistedToTate gradedDegOneQ).obj Y) hPY e.inv
  let g : Y ⊗ gradedDegOneQ ⟶ U :=
    tateHomEquiv gradedDegOneQ ((untwistedToTate gradedDegOneQ).obj Y) P hYP e.hom
  have hgf : f ≫ g = 𝟙 U := by
    have hc := tateHomEquiv_comp gradedDegOneQ hPY hYP rfl e.inv e.hom
    rw [e.inv_hom_id, tateHomEquiv_id gradedDegOneQ P 0 rfl] at hc
    exact hc.symm
  have hidU0 : (𝟙 U : U ⟶ U) 0 = 0 := by
    have h0 : f 0 ≫ g 0 = (𝟙 U : U ⟶ U) 0 := congr_fun hgf 0
    rw [(isZero_tensorGradedDegOneQ_zero Y).eq_of_tgt (f 0) 0, zero_comp] at h0
    exact h0.symm
  have hidQ : (𝟙 (𝟙_ (ModuleCat ℚ)) : 𝟙_ (ModuleCat ℚ) ⟶ 𝟙_ (ModuleCat ℚ)) = 0 := by
    let u0 : U 0 ≅ 𝟙_ (ModuleCat ℚ) := GradedObject.Monoidal.tensorUnit₀
    rw [← u0.inv_hom_id, ← id_comp u0.hom]
    change u0.inv ≫ (𝟙 U : U ⟶ U) 0 ≫ u0.hom = 0
    rw [hidU0, zero_comp, comp_zero]
  exact one_ne_zero (congrArg (fun φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦
    ModuleCat.Hom.hom φ 1) hidQ)

end SeparatingWitness

end PaperLib.CategoryTheory
