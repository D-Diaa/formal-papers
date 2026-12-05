module

public import PaperLib.Algebra.Lie.LyndonShirshov.FreeBasis
public import PaperLib.GroupTheory.Commutator.GradedLie
public import PaperLib.GroupTheory.LimitGroup.Magnus
public import PaperLib.GroupTheory.Nilpotent.LowerCentralQuotient
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.Algebra.Lie.Free.Grading

import Mathlib.Order.RelClasses

/-!
# Magnus–Witt Theorem for Free Groups and Lazard's Quotient Ideals

This module establishes the Magnus–Witt isomorphism identifying the lower central Lie ring of a
free group with the integral free Lie algebra, and Lazard's normal ideal characterization of
lower central graded pieces and Lie rings of group quotients under standard Lean axioms:

1. **Magma trees and canonical Lie homomorphism**: evaluates `FreeMagma X` via iterated
   commutators (`FreeMagma.evalFreeGroup`), lifts degree-`0` symbols to
   `FreeGroup.freeLieToLowerCentralLieRing`, and proves degree-wise and global surjectivity.
2. **Magnus leading polynomial and Magnus–Witt theorem**: proves `FreeGroup.VanishesBelow` for
   `magnusSeries ℤ g - 1`, constructs `FreeGroup.magnusHomogeneousCoeff`, proves bracket
   compatibility with `MonoidAlgebra`, deduces `FreeGroup.lowerCentralGradedPieceEquiv` and
   `FreeGroup.lowerCentralLieRingEquiv`, builds Lyndon–Shirshov bases, and derives
   `Module.Free ℤ` and `Module.Finite ℤ` instances.
3. **Lazard's normal ideal and quotient factors**: defines `Group.lowerCentralNormalIdealPiece`
   and `Group.lowerCentralNormalIdeal` for `N ⊴ G`, proving
   `Group.lowerCentralGradedPieceQuotientEquiv`, `Group.lowerCentralLieRingQuotientEquiv`, and
   `FreeGroup.lowerCentralLieRingQuotientEquiv`.
4. **Concrete witnesses**: verifies nontriviality and exact ranks `2`, `1` on `FreeGroup (Fin 2)`.

## Main declarations

- `FreeMagma.evalFreeGroup`, `FreeMagma.ofLeftIterated`, `FreeGroup.freeLieToLowerCentralLieRing`,
  `FreeGroup.freeLiePieceToLowerCentralPiece`,
  `FreeGroup.freeLiePieceToLowerCentralPiece_surjective`,
  `FreeGroup.freeLieToLowerCentralLieRing_surjective`.
- `FreeGroup.magnusSeries`, `FreeGroup.VanishesBelow`,
  `FreeGroup.vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries`,
  `FreeGroup.magnusHomogeneousCoeff`, `FreeGroup.magnusHomogeneousCoeff_gradedBracketBilin`,
  `FreeGroup.magnusHomogeneousCoeff_freeLiePieceToLowerCentralPiece`,
  `FreeGroup.lowerCentralGradedPieceEquiv`, `FreeGroup.lowerCentralLieRingEquiv`,
  `FreeLieAlgebra.homogeneousNLSWBasis`, `FreeGroup.lowerCentralGradedPieceBasis`,
  `FreeGroup.instModuleFreeLowerCentralGradedPiece`,
  `FreeGroup.instModuleFreeLowerCentralLieRing`,
  `FreeGroup.instModuleFiniteLowerCentralGradedPiece`.
- `Group.lowerCentralNormalIdealPiece`, `Group.lowerCentralNormalIdeal`,
  `Group.lowerCentralGradedPieceQuotientEquiv`, `Group.lowerCentralLieRingQuotientEquiv`,
  `FreeGroup.lowerCentralLieRingQuotientEquiv`, `FreeGroup.lowerCentralLieRing_fin_two_witness`.
-/

public section

open Subgroup PaperLib.Subgroup DirectSum
open scoped commutatorElement

private abbrev lcsF (G : Type*) [Group G] :=
  isStronglyCentralFiltration_lowerCentralSeries (G := G)

private abbrev lcs (G : Type*) [Group G] := (⊤ : Subgroup G).lowerCentralSeries

/-! ### 1. Magma Trees in `FreeGroup X` and the Canonical Lie Homomorphism -/

namespace FreeMagma
section EvalFreeGroup
variable {X : Type*}

/-- Evaluate `t : FreeMagma X` as an iterated group commutator in `FreeGroup X`. -/
def evalFreeGroup : FreeMagma X → FreeGroup X
  | .of x => FreeGroup.of x | .mul u v => ⁅evalFreeGroup u, evalFreeGroup v⁆

/-- Definitional unfolding of `FreeMagma.evalFreeGroup`. -/
theorem evalFreeGroup_def (t : FreeMagma X) : t.evalFreeGroup = match t with
    | .of x => FreeGroup.of x | .mul u v => ⁅u.evalFreeGroup, v.evalFreeGroup⁆ := by
  cases t <;> rfl

/-- Evaluation of a leaf `FreeMagma.of x` in `FreeGroup X`. -/
@[simp, grind =] theorem evalFreeGroup_of (x : X) :
    (of x).evalFreeGroup = FreeGroup.of x := by rfl

/-- Evaluation of a product `u * v` in `FreeMagma X` as a commutator in `FreeGroup X`. -/
@[simp, grind =] theorem evalFreeGroup_mul (u v : FreeMagma X) :
    (u * v).evalFreeGroup = ⁅u.evalFreeGroup, v.evalFreeGroup⁆ := by rfl

/-- Every `t.evalFreeGroup` lies in `lowerCentralSeries (t.length - 1)`. -/
theorem evalFreeGroup_mem_lowerCentralSeries (t : FreeMagma X) :
    t.evalFreeGroup ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (t.length - 1) := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => simp [FreeMagma.length]
  | ih2 u v ihu ihv =>
    have := u.length_pos; have := v.length_pos
    rw [evalFreeGroup_mul, ← (by simp only [FreeMagma.length]; omega :
      (u.length - 1) + (v.length - 1) + 1 = (u * v).length - 1)]
    exact Subgroup.commutatorElement_mem_lowerCentralSeries ihu ihv

/-- Left-associated magma tree `ofLeftIterated k f : FreeMagma X` of length `k + 1`. -/
def ofLeftIterated : (k : ℕ) → (Fin (k + 1) → X) → FreeMagma X
  | 0, f => of (f 0) | k + 1, f => ofLeftIterated k (Fin.init f) * of (f (Fin.last (k + 1)))

/-- Base case `k = 0` of `FreeMagma.ofLeftIterated`. -/
@[simp, grind =] theorem ofLeftIterated_zero (f : Fin 1 → X) :
    ofLeftIterated 0 f = of (f 0) := by rfl

/-- Recursive unfolding of `FreeMagma.ofLeftIterated` at `k + 1`. -/
@[simp, grind =] theorem ofLeftIterated_succ (k : ℕ) (f : Fin (k + 2) → X) :
    ofLeftIterated (k + 1) f = ofLeftIterated k (Fin.init f) * of (f (Fin.last (k + 1))) := by rfl

/-- The magma tree `FreeMagma.ofLeftIterated k f` has length `k + 1`. -/
@[simp, grind =] theorem length_ofLeftIterated (k : ℕ) (f : Fin (k + 1) → X) :
    (ofLeftIterated k f).length = k + 1 := by
  induction k with
  | zero => rfl | succ k ih => simp only [ofLeftIterated_succ, FreeMagma.length, ih]

/-- Evaluating `FreeMagma.ofLeftIterated k f` recovers `Group.leftIteratedComm`. -/
@[simp, grind =] theorem evalFreeGroup_ofLeftIterated (k : ℕ) (f : Fin (k + 1) → X) :
    (ofLeftIterated k f).evalFreeGroup =
      Group.leftIteratedComm k (fun i ↦ FreeGroup.of (f i)) := by
  induction k with | zero => rfl | succ k ih =>
    simp only [ofLeftIterated_succ, evalFreeGroup_mul, ih, Group.leftIteratedComm_succ]; rfl

/-- The associative yield `t.yield` has the same list length as `t.length`. -/
@[simp, grind =] theorem yield_toList_length (t : FreeMagma X) :
    t.yield.toList.length = t.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 => simp | ih2 _ _ ihu ihv => simp [ihu, ihv, FreeMagma.length]

end EvalFreeGroup
end FreeMagma

namespace Group

private lemma lowerCentralLieOf_gradedPieceCongr {G : Type*} [Group G] {a b : ℕ} (hab : a = b)
    (u : (lcsF G).GradedPiece a) :
    lowerCentralLieOf G b ((lcsF G).gradedPieceCongr hab u) = lowerCentralLieOf G a u := by
  subst hab; simp

private noncomputable def component (G : Type*) [Group G] (m : ℕ) :
    LowerCentralLieRing G →ₗ[ℤ] (lcsF G).GradedPiece m :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦
        DirectSum.component ℤ ℕ (lcsF G).GradedPiece m (x : ⨁ i, (lcsF G).GradedPiece i)
      map_zero' := (DirectSum.component ℤ ℕ (lcsF G).GradedPiece m).map_zero
      map_add' := fun a b ↦ (DirectSum.component ℤ ℕ (lcsF G).GradedPiece m).map_add a b }

private lemma coe_lowerCentralLieOf {G : Type*} [Group G] (k : ℕ) (u : (lcsF G).GradedPiece k) :
    (lowerCentralLieOf G k u : ⨁ i, (lcsF G).GradedPiece i) =
      DirectSum.lof ℤ ℕ (lcsF G).GradedPiece k u := by
  rw [show (lowerCentralLieOf G k u : (lcsF G).AssociatedGraded) = (lcsF G).gradedOf k u from
    congrArg (fun f ↦ (f u : (lcsF G).AssociatedGraded)) (lowerCentralLieOf_def G k),
    ← (lcsF G).gradedLof_apply, (lcsF G).gradedLof_def]; rfl

private lemma component_lowerCentralLieOf {G : Type*} [Group G] (k : ℕ)
    (u : (lcsF G).GradedPiece k) : component G k (lowerCentralLieOf G k u) = u := by
  change DirectSum.component ℤ ℕ _ k (lowerCentralLieOf G k u : ⨁ i, _) = u
  rw [coe_lowerCentralLieOf]; exact DirectSum.component.lof_self ℤ k u

private lemma component_lowerCentralLieOf_ne {G : Type*} [Group G] {r k : ℕ} (h : r ≠ k)
    (u : (lcsF G).GradedPiece r) : component G k (lowerCentralLieOf G r u) = 0 := by
  change DirectSum.component ℤ ℕ _ k (lowerCentralLieOf G r u : ⨁ i, _) = 0
  rw [coe_lowerCentralLieOf, DirectSum.component.of]; exact dite_eq_right h

private lemma lowerCentralLieRing_induction {G : Type*} [Group G]
    {motive : LowerCentralLieRing G → Prop} (x : LowerCentralLieRing G) (zero : motive 0)
    (of : ∀ (m : ℕ) (u : (lcsF G).GradedPiece m), motive (lowerCentralLieOf G m u))
    (add : ∀ a b : LowerCentralLieRing G, motive a → motive b → motive (a + b)) : motive x :=
  IsStronglyCentralFiltration.induction_on x zero
    (fun m u ↦ by rw [← lowerCentralLieOf_def]; exact of m u) add

end Group

namespace FreeGroup

/-- Canonical Lie homomorphism `FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆ LowerCentralLieRing (FreeGroup X)`. -/
noncomputable def freeLieToLowerCentralLieRing (X : Type*) :
    FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆ Group.LowerCentralLieRing (FreeGroup X) :=
  FreeLieAlgebra.lift ℤ fun x ↦ Group.lowerCentralLieOf (FreeGroup X) 0
    ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol 0
      ⟨FreeGroup.of x, by simp⟩)

/-- Definitional unfolding of `FreeGroup.freeLieToLowerCentralLieRing`. -/
theorem freeLieToLowerCentralLieRing_def (X : Type*) :
    freeLieToLowerCentralLieRing X = FreeLieAlgebra.lift ℤ fun x ↦ Group.lowerCentralLieOf
      (FreeGroup X) 0 ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol 0 ⟨FreeGroup.of x, by simp⟩) := by
  rw [freeLieToLowerCentralLieRing]

/-- Evaluation of `FreeGroup.freeLieToLowerCentralLieRing` on a free Lie generator `of ℤ x`. -/
@[simp, grind =] theorem freeLieToLowerCentralLieRing_of (X : Type*) (x : X) :
    freeLieToLowerCentralLieRing X (FreeLieAlgebra.of ℤ x) = Group.lowerCentralLieOf (FreeGroup X)
      0 ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol 0
        ⟨FreeGroup.of x, by simp⟩) := FreeLieAlgebra.lift_of_apply _ x

/-- `freeLieToLowerCentralLieRing` evaluated on `TauCeti.FreeLieAlgebra.word ℤ t`. -/
@[simp, grind =] theorem freeLieToLowerCentralLieRing_word {X : Type*} (t : FreeMagma X) :
    freeLieToLowerCentralLieRing X (TauCeti.FreeLieAlgebra.word ℤ t) = Group.lowerCentralLieOf
      (FreeGroup X) (t.length - 1) ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol (t.length - 1)
        ⟨t.evalFreeGroup, t.evalFreeGroup_mem_lowerCentralSeries⟩) := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => rw [TauCeti.FreeLieAlgebra.word_of, freeLieToLowerCentralLieRing_of]; rfl
  | ih2 u v ihu ihv =>
    have := u.length_pos; have := v.length_pos
    have hdeg : (u.length - 1) + (v.length - 1) + 1 = (u * v).length - 1 := by
      simp only [FreeMagma.length]; omega
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, ihu, ihv, Group.lowerCentralLieOf_lie,
      ← Group.lowerCentralLieOf_gradedPieceCongr hdeg,
      (lcsF _).gradedPieceCongr_gradedSymbol]; rfl

/-- Degree-`k` component of `FreeGroup.freeLieToLowerCentralLieRing`. -/
noncomputable def freeLiePieceToLowerCentralPiece (X : Type*) (k : ℕ) :
    TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1) →ₗ[ℤ]
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k :=
  (Group.component (FreeGroup X) k).comp ((freeLieToLowerCentralLieRing X).toLinearMap.domRestrict
    (TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1)))

/-- Definitional unfolding of `FreeGroup.freeLiePieceToLowerCentralPiece`. -/
theorem freeLiePieceToLowerCentralPiece_def (X : Type*) (k : ℕ)
    (z : TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1)) :
    freeLiePieceToLowerCentralPiece X k z = DirectSum.component ℤ ℕ
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k
      (freeLieToLowerCentralLieRing X z.1) := by rw [freeLiePieceToLowerCentralPiece]; rfl

private theorem homogeneousSubmodule_induction {X : Type*} {n : ℕ}
    {P : TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X n → Prop}
    (hword : ∀ t : FreeMagma X, ∀ ht : t.length = n, P ⟨TauCeti.FreeLieAlgebra.word ℤ t,
      ht ▸ TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℤ t⟩) (hzero : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℤ) a, P a → P (c • a))
    (z : TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X n) : P z := by
  rcases z with ⟨z, hz⟩
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hz
  exact Submodule.span_induction (p := fun y hy ↦ P ⟨y, by
      rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def]; exact hy⟩)
    (by rintro _ ⟨t, ht, rfl⟩; exact hword t ht) hzero
    (fun _ _ _ _ ha hb ↦ hadd _ _ ha hb) (fun c _ _ ha ↦ hsmul c _ ha) hz

/-- Recovering `freeLieToLowerCentralLieRing X z.1` from `freeLiePieceToLowerCentralPiece`. -/
theorem lowerCentralLieOf_freeLiePieceToLowerCentralPiece {X : Type*} (k : ℕ)
    (z : TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1)) :
    Group.lowerCentralLieOf (FreeGroup X) k (freeLiePieceToLowerCentralPiece X k z) =
      freeLieToLowerCentralLieRing X z.1 := by
  induction z using homogeneousSubmodule_induction with
  | hword t ht =>
    have hw := freeLieToLowerCentralLieRing_word t
    rw [← Group.lowerCentralLieOf_gradedPieceCongr (Nat.sub_eq_of_eq_add ht),
      (lcsF _).gradedPieceCongr_gradedSymbol] at hw
    change Group.lowerCentralLieOf (FreeGroup X) k (Group.component (FreeGroup X) k
      (freeLieToLowerCentralLieRing X (TauCeti.FreeLieAlgebra.word ℤ t))) = _
    rw [hw, Group.component_lowerCentralLieOf]
  | hzero => simp
  | hadd _ _ iha ihb => rw [map_add, map_add, iha, ihb, Submodule.coe_add, map_add]
  | hsmul _ _ iha => rw [map_smul, map_zsmul, iha, SetLike.val_smul, map_smul]

/-- Evaluation of `FreeGroup.freeLiePieceToLowerCentralPiece` on `word ℤ t` of length `k + 1`. -/
@[simp, grind =] theorem freeLiePieceToLowerCentralPiece_word {X : Type*} {k : ℕ}
    (t : FreeMagma X) (ht : t.length = k + 1) :
    freeLiePieceToLowerCentralPiece X k ⟨TauCeti.FreeLieAlgebra.word ℤ t,
      ht ▸ TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℤ t⟩ =
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol k
        ⟨t.evalFreeGroup, Nat.sub_eq_of_eq_add ht ▸ t.evalFreeGroup_mem_lowerCentralSeries⟩ := by
  apply Group.lowerCentralLieOf_injective (FreeGroup X) k
  rw [lowerCentralLieOf_freeLiePieceToLowerCentralPiece, freeLieToLowerCentralLieRing_word,
    ← Group.lowerCentralLieOf_gradedPieceCongr (Nat.sub_eq_of_eq_add ht),
    (lcsF _).gradedPieceCongr_gradedSymbol]

/-- Degree-wise surjectivity: `FreeGroup.freeLiePieceToLowerCentralPiece X k` is surjective. -/
theorem freeLiePieceToLowerCentralPiece_surjective (X : Type*) (k : ℕ) :
    Function.Surjective (freeLiePieceToLowerCentralPiece X k) := by
  classical
  let _ := (lcsF (FreeGroup X)).normal_subgroupOf_succ k
  let R := LinearMap.range (freeLiePieceToLowerCentralPiece X k)
  have hind : ∀ q : ↥(lcs (FreeGroup X) k) ⧸ (lcs (FreeGroup X) (k + 1)).subgroupOf _,
      ∀ y : ↥(lcs (FreeGroup X) k), QuotientGroup.mk y = q →
        (lcsF (FreeGroup X)).gradedSymbol k y ∈ R := fun q ↦ by
    have hq : q ∈ Subgroup.closure { q | ∃ f : Fin (k + 1) → FreeGroup X,
        (∀ i, f i ∈ Set.range FreeGroup.of) ∧ q = QuotientGroup.mk ⟨Group.leftIteratedComm k f,
          Group.leftIteratedComm_mem_lowerCentralSeries k f⟩ } := by
      rw [QuotientGroup.closure_mk_leftIteratedComm_eq_top (FreeGroup.closure_range_of X) k]
      exact Subgroup.mem_top q
    induction hq using Subgroup.closure_induction with
    | mem _ hmem =>
      rintro y hy; rcases hmem with ⟨f, hfX, rfl⟩; choose g hg using hfX
      let t := FreeMagma.ofLeftIterated k g
      have hte : t.evalFreeGroup = Group.leftIteratedComm k f := by
        rw [FreeMagma.evalFreeGroup_ofLeftIterated]; exact congrArg _ (funext hg)
      let te : ↥(lcs (FreeGroup X) k) :=
        ⟨t.evalFreeGroup, hte ▸ Group.leftIteratedComm_mem_lowerCentralSeries k f⟩
      rw [((lcsF _).gradedSymbol_eq_gradedSymbol_iff k y te).mpr (Subgroup.mem_subgroupOf.mp
        (QuotientGroup.eq.mp (hy.trans (congrArg QuotientGroup.mk (Subtype.ext hte.symm)))))]
      exact ⟨_, freeLiePieceToLowerCentralPiece_word t (FreeMagma.length_ofLeftIterated k g)⟩
    | one =>
      intro y hy; rw [QuotientGroup.eq_one_iff] at hy
      rw [((lcsF _).gradedSymbol_eq_zero_iff k y).mpr (Subgroup.mem_subgroupOf.mp hy)]
      exact R.zero_mem
    | mul a b _ _ ha hb =>
      intro y hy; obtain ⟨ya, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨yb, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq] at hy
      rw [((lcsF _).gradedSymbol_eq_gradedSymbol_iff k y (ya * yb)).mpr
        (Subgroup.mem_subgroupOf.mp hy), (lcsF _).gradedSymbol_mul]
      exact R.add_mem (ha ya rfl) (hb yb rfl)
    | inv a _ ha =>
      intro y hy; obtain ⟨ya, rfl⟩ := QuotientGroup.mk_surjective a
      rw [← QuotientGroup.mk_inv, QuotientGroup.eq] at hy
      rw [((lcsF _).gradedSymbol_eq_gradedSymbol_iff k y ya⁻¹).mpr
          (Subgroup.mem_subgroupOf.mp hy),
        (lcsF _).gradedSymbol_inv]; exact R.neg_mem (ha ya rfl)
  intro u; obtain ⟨y, hy⟩ := (lcsF _).gradedSymbol_surjective k u; rw [← hy]; exact hind _ y rfl

/-- Global surjectivity: `FreeGroup.freeLieToLowerCentralLieRing X` is surjective. -/
theorem freeLieToLowerCentralLieRing_surjective (X : Type*) :
    Function.Surjective (freeLieToLowerCentralLieRing X) := fun y ↦ by
  change y ∈ (freeLieToLowerCentralLieRing X).range
  induction y using Group.lowerCentralLieRing_induction with
  | zero => exact zero_mem _ | add _ _ ha hb => exact add_mem ha hb
  | of k u => obtain ⟨z, rfl⟩ := freeLiePieceToLowerCentralPiece_surjective X k u
              exact ⟨z.1, (lowerCentralLieOf_freeLiePieceToLowerCentralPiece k z).symm⟩

end FreeGroup

/-! ### 2. Magnus Leading Polynomial Homomorphism and the Magnus–Witt Theorem -/

namespace FreeGroup
section MagnusLeadingPoly
open TauCeti TauCeti.WordSeries

/-- Underlying formal word series of `FreeGroup.magnusHom R g` in `TauCeti.WordSeries X R`. -/
noncomputable def magnusSeries {X : Type*} (R : Type*) [Ring R] (g : FreeGroup X) :
    WordSeries X R := ((magnusHom R g : magnusUnitSubgroup X R) : (WordSeries X R)ˣ)

/-- Definitional unfolding of `FreeGroup.magnusSeries`. -/
theorem magnusSeries_def {X : Type*} (R : Type*) [Ring R] (g : FreeGroup X) :
    magnusSeries R g = ((magnusHom R g : magnusUnitSubgroup X R) : (WordSeries X R)ˣ) := by
  rw [magnusSeries]

/-- The Magnus series of the identity element is `1`. -/
@[simp, grind =] theorem magnusSeries_one {X : Type*} (R : Type*) [Ring R] :
    magnusSeries (X := X) R 1 = 1 := by
  rw [magnusSeries_def, MonoidHom.map_one, OneMemClass.coe_one, Units.val_one]

/-- Multiplicativity of `FreeGroup.magnusSeries`. -/
@[simp, grind =] theorem magnusSeries_mul {X : Type*} (R : Type*) [Ring R] (g h : FreeGroup X) :
    magnusSeries R (g * h) = magnusSeries R g * magnusSeries R h := by
  rw [magnusSeries_def, MonoidHom.map_mul, Subgroup.coe_mul, Units.val_mul]; rfl

/-- On a free generator `FreeGroup.of x`, `FreeGroup.magnusSeries` equals `1 + X x`. -/
@[simp, grind =] theorem magnusSeries_of {X : Type*} (R : Type*) [Ring R] (x : X) :
    magnusSeries R (FreeGroup.of x) = 1 + WordSeries.X x := by
  rw [magnusSeries_def, magnusHom_of, coe_magnusElemUnit]

/-- The constant coefficient of `FreeGroup.magnusSeries R g` equals `1`. -/
@[simp, grind =] theorem constantCoeff_magnusSeries {X : Type*} (R : Type*) [Ring R]
    (g : FreeGroup X) : constantCoeff (magnusSeries R g) = 1 :=
  constantCoeff_coe_magnusUnitSubgroup (magnusHom R g)

/-- The coefficient of the empty word in `FreeGroup.magnusSeries R g` equals `1`. -/
@[simp, grind =] theorem coeff_one_magnusSeries {X : Type*} (R : Type*) [Ring R]
    (g : FreeGroup X) : coeff 1 (magnusSeries R g) = 1 :=
  coeff_one_coe_magnusUnitSubgroup (magnusHom R g)

private theorem wordSeries_coeff_sub {X R : Type*} [AddCommGroup R] (w : FreeMonoid X)
    (f g : WordSeries X R) : coeff w (f - g) = coeff w f - coeff w g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

/-- Predicate asserting that all coefficients of `f` at words of length `≤ k` vanish. -/
def VanishesBelow {X R : Type*} [Zero R] (k : ℕ) (f : WordSeries X R) : Prop :=
  ∀ w : FreeMonoid X, w.toList.length ≤ k → coeff w f = 0

/-- Definitional unfolding of `FreeGroup.VanishesBelow`. -/
theorem vanishesBelow_def {X R : Type*} [Zero R] (k : ℕ) (f : WordSeries X R) :
    VanishesBelow k f = (∀ w : FreeMonoid X, w.toList.length ≤ k → coeff w f = 0) := by
  rw [VanishesBelow]

/-- Characterization of `FreeGroup.VanishesBelow`. -/
@[simp, grind =] theorem vanishesBelow_iff {X R : Type*} [Zero R] (k : ℕ) (f : WordSeries X R) :
    VanishesBelow k f ↔ ∀ w : FreeMonoid X, w.toList.length ≤ k → coeff w f = 0 := by
  rw [vanishesBelow_def]

/-- Antitonicity of `FreeGroup.VanishesBelow`. -/
theorem vanishesBelow_mono {X R : Type*} [Zero R] {k l : ℕ} (hkl : k ≤ l)
    {f : WordSeries X R} (hf : VanishesBelow l f) : VanishesBelow k f :=
  fun w hw ↦ hf w (hw.trans hkl)

/-- The zero word series vanishes below every degree `k`. -/
theorem vanishesBelow_zero {X R : Type*} [Zero R] (k : ℕ) :
    VanishesBelow k (0 : WordSeries X R) := fun w _ ↦ coeff_zero w

/-- Closure of `FreeGroup.VanishesBelow` under addition. -/
theorem vanishesBelow_add {X R : Type*} [AddCommMonoid R] {k : ℕ} {f g : WordSeries X R}
    (hf : VanishesBelow k f) (hg : VanishesBelow k g) : VanishesBelow k (f + g) :=
  fun w hw ↦ by rw [coeff_add, hf w hw, hg w hw, add_zero]

/-- Closure of `FreeGroup.VanishesBelow` under negation. -/
theorem vanishesBelow_neg {X R : Type*} [AddCommGroup R] {k : ℕ} {f : WordSeries X R}
    (hf : VanishesBelow k f) : VanishesBelow k (-f) :=
  fun w hw ↦ by rw [coeff_neg, hf w hw, neg_zero]

/-- Closure of `FreeGroup.VanishesBelow` under subtraction. -/
theorem vanishesBelow_sub {X R : Type*} [AddCommGroup R] {k : ℕ} {f g : WordSeries X R}
    (hf : VanishesBelow k f) (hg : VanishesBelow k g) : VanishesBelow k (f - g) :=
  fun w hw ↦ by rw [wordSeries_coeff_sub, hf w hw, hg w hw, sub_zero]

private lemma mulAntidiagonal_lengths {X : Type*} {w : FreeMonoid X}
    {p : FreeMonoid X × FreeMonoid X} (hp : p ∈ Finset.mulAntidiagonal w) :
    p.1.toList.length + p.2.toList.length = w.toList.length := by
  simpa only [FreeMonoid.toList_mul, List.length_append] using
    congrArg (fun u : FreeMonoid X ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)

/-- Product rule for `FreeGroup.VanishesBelow`. -/
theorem vanishesBelow_mul {X R : Type*} [Semiring R] {m n : ℕ} {f g : WordSeries X R}
    (hf : VanishesBelow m f) (hg : VanishesBelow n g) : VanishesBelow (m + n + 1) (f * g) :=
  fun w hw ↦ by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hlen := mulAntidiagonal_lengths hp
    by_cases hp1 : p.1.toList.length ≤ m
    · rw [hf p.1 hp1, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]

private theorem vanishesBelow_zero_of_constantCoeff_eq_one {X R : Type*} [Ring R]
    {f : WordSeries X R} (hf : coeff 1 f = 1) : VanishesBelow 0 (f - 1) := fun w hw ↦ by
  obtain rfl : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw))
  rw [wordSeries_coeff_sub, hf, coeff_one]; simp

private theorem vanishesBelow_magnusSeries_sub_one_mul {X : Type*} {k : ℕ} {g h : FreeGroup X}
    (hg : VanishesBelow k (magnusSeries ℤ g - 1))
    (hh : VanishesBelow k (magnusSeries ℤ h - 1)) :
    VanishesBelow k (magnusSeries ℤ (g * h) - 1) ∧
      ∀ w : FreeMonoid X, w.toList.length = k + 1 → coeff w (magnusSeries ℤ (g * h) - 1) =
        coeff w (magnusSeries ℤ g - 1) + coeff w (magnusSeries ℤ h - 1) := by
  let A := magnusSeries ℤ g - 1; let B := magnusSeries ℤ h - 1
  have hid : magnusSeries ℤ (g * h) - 1 = A + B + A * B := by
    rw [magnusSeries_mul, (by simp [A] : magnusSeries ℤ g = 1 + A),
      (by simp [B] : magnusSeries ℤ h = 1 + B)]; noncomm_ring
  have hAB : VanishesBelow (k + 1) (A * B) :=
    vanishesBelow_mono (by omega : k + 1 ≤ k + k + 1) (vanishesBelow_mul hg hh)
  exact ⟨hid ▸ vanishesBelow_add (vanishesBelow_add hg hh)
      (vanishesBelow_mono (Nat.le_succ k) hAB),
    fun w hw ↦ by rw [hid, coeff_add, coeff_add, hAB w hw.le, add_zero]⟩

private theorem vanishesBelow_magnusSeries_sub_one_inv {X : Type*} {k : ℕ} {g : FreeGroup X}
    (hg : VanishesBelow k (magnusSeries ℤ g - 1)) : VanishesBelow k (magnusSeries ℤ g⁻¹ - 1) := by
  let A := magnusSeries ℤ g - 1; let B := magnusSeries ℤ g⁻¹ - 1
  have hid : B = -A - A * B := by
    have h1 : (1 + A) * (1 + B) = 1 := by simp [A, B, ← magnusSeries_mul]
    calc B = (1 + A) * (1 + B) - 1 - A - A * B := by noncomm_ring
      _ = -A - A * B := by rw [h1]; noncomm_ring
  have hstrong : ∀ l ≤ k, ∀ w : FreeMonoid X, w.toList.length = l → coeff w B = 0 := fun l ↦ by
    induction l using Nat.strongRecOn with | ind l ih =>
      intro hlk w hwl; rcases Nat.eq_zero_or_pos l with rfl | _
      · exact vanishesBelow_zero_of_constantCoeff_eq_one (coeff_one_magnusSeries ℤ g⁻¹) w hwl.le
      · rw [hid, wordSeries_coeff_sub, coeff_neg, hg w (hwl ▸ hlk), neg_zero, zero_sub, coeff_mul,
          neg_eq_zero]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlen := hwl ▸ mulAntidiagonal_lengths hp
        by_cases hp1 : p.1.toList.length = 0
        · rw [hg p.1 (hp1 ▸ Nat.zero_le k), zero_mul]
        · rw [ih p.2.toList.length (by omega) (by omega) p.2 rfl, mul_zero]
  exact fun w hw ↦ hstrong w.toList.length hw w rfl

private theorem vanishesBelow_magnusSeries_sub_one_commutator {X : Type*} {m n : ℕ}
    {g h : FreeGroup X} (hg : VanishesBelow m (magnusSeries ℤ g - 1))
    (hh : VanishesBelow n (magnusSeries ℤ h - 1)) :
    VanishesBelow (m + n + 1) (magnusSeries ℤ ⁅g, h⁆ - 1) ∧
      ∀ w : FreeMonoid X, w.toList.length = m + n + 2 → coeff w (magnusSeries ℤ ⁅g, h⁆ - 1) =
        coeff w ((magnusSeries ℤ g - 1) * (magnusSeries ℤ h - 1) -
          (magnusSeries ℤ h - 1) * (magnusSeries ℤ g - 1)) := by
  let G := magnusSeries ℤ g; let H := magnusSeries ℤ h
  let G' := magnusSeries ℤ g⁻¹; let H' := magnusSeries ℤ h⁻¹
  let D := (G - 1) * (H - 1) - (H - 1) * (G - 1); let U := G' * H'
  have hcomm_eq : magnusSeries ℤ ⁅g, h⁆ - 1 = D + D * (U - 1) := by
    have hGG' : G * G' = 1 := by simp [G, G', ← magnusSeries_mul]
    have hHH' : H * H' = 1 := by simp [H, H', ← magnusSeries_mul]
    have h2 : (G * H - H * G) * U = magnusSeries ℤ ⁅g, h⁆ - 1 := by
      rw [commutatorElement_def, magnusSeries_mul, magnusSeries_mul, magnusSeries_mul]
      calc (G * H - H * G) * (G' * H') = G * H * G' * H' - H * (G * G') * H' := by
            simp only [sub_mul, mul_assoc]
        _ = G * H * G' * H' - 1 := by rw [hGG', mul_one, hHH']
    rw [← h2, show G * H - H * G = D by dsimp [D]; noncomm_ring]; noncomm_ring
  have hD : VanishesBelow (m + n + 1) D := vanishesBelow_sub (vanishesBelow_mul hg hh)
    (Nat.add_comm m n ▸ vanishesBelow_mul hh hg)
  have hDU : VanishesBelow (m + n + 2) (D * (U - 1)) := by
    simpa only [add_zero] using vanishesBelow_mul hD (vanishesBelow_zero_of_constantCoeff_eq_one
      (by change coeff 1 (G' * H') = 1; simp [G', H', ← magnusSeries_mul]))
  exact ⟨hcomm_eq ▸ vanishesBelow_add hD (vanishesBelow_mono (Nat.le_succ (m + n + 1)) hDU),
    fun w hw ↦ by rw [hcomm_eq, coeff_add, hDU w hw.le, add_zero]⟩

/-- Every `g ∈ lowerCentralSeries k` has `magnusSeries ℤ g - 1` vanishing in degrees `≤ k`. -/
theorem vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries {X : Type*} :
    ∀ {k : ℕ} {g : FreeGroup X}, g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k →
      VanishesBelow k (magnusSeries ℤ g - 1)
  | 0, g, _ => vanishesBelow_zero_of_constantCoeff_eq_one (coeff_one_magnusSeries ℤ g)
  | k + 1, g, hg => by
    let S : Subgroup (FreeGroup X) :=
      { carrier := { x | VanishesBelow (k + 1) (magnusSeries ℤ x - 1) }, one_mem' := by simp
        mul_mem' := fun hx hy ↦ (vanishesBelow_magnusSeries_sub_one_mul hx hy).1
        inv_mem' := fun hx ↦ vanishesBelow_magnusSeries_sub_one_inv hx }
    refine (show (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) ≤ S by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]; intro a ha b _
      change VanishesBelow (k + 1) (magnusSeries ℤ ⁅a, b⁆ - 1)
      simpa only [add_zero] using (vanishesBelow_magnusSeries_sub_one_commutator
        (vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries ha)
        (vanishesBelow_zero_of_constantCoeff_eq_one (coeff_one_magnusSeries ℤ b))).1) hg

private theorem coeff_magnusSeries_sub_one_congr {X : Type*} {k : ℕ}
    {g₁ g₂ : ↥(lcs (FreeGroup X) k)}
    (h : (lcsF (FreeGroup X)).gradedSymbol k g₁ = (lcsF (FreeGroup X)).gradedSymbol k g₂)
    {w : FreeMonoid X} (hw : w.toList.length = k + 1) :
    coeff w (magnusSeries ℤ (g₁ : FreeGroup X) - 1) =
      coeff w (magnusSeries ℤ (g₂ : FreeGroup X) - 1) := by
  have hvan := vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries
    (((lcsF _).gradedSymbol_eq_gradedSymbol_iff k g₁ g₂).mp h)
  have heq := (vanishesBelow_magnusSeries_sub_one_mul
    (vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries g₁.2)
    (vanishesBelow_mono (Nat.le_succ k) hvan)).2 w hw
  rw [show (g₁ : FreeGroup X) * ((g₁ : FreeGroup X)⁻¹ * (g₂ : FreeGroup X)) = g₂ by group,
    hvan w hw.le, add_zero] at heq; exact heq.symm

/-- Leading-degree Magnus polynomial homomorphism `GradedPiece k →ₗ[ℤ] (FreeMonoid X → ℤ)`. -/
noncomputable def magnusHomogeneousCoeff (X : Type*) (k : ℕ) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k →ₗ[ℤ]
      (FreeMonoid X → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun u w ↦ if w.toList.length = k + 1 then coeff w (magnusSeries ℤ
        ((Classical.choose ((lcsF (FreeGroup X)).gradedSymbol_surjective k u) :
          ↥(lcs (FreeGroup X) k)) : FreeGroup X) - 1) else 0
      map_zero' := by
        ext w; dsimp only [Pi.zero_apply]; split_ifs with hw
        · have h0 := (Classical.choose_spec
              ((lcsF (FreeGroup X)).gradedSymbol_surjective k 0)).trans
            ((lcsF (FreeGroup X)).gradedSymbol_one k).symm
          rw [coeff_magnusSeries_sub_one_congr h0 hw, OneMemClass.coe_one, magnusSeries_one,
            sub_self, coeff_zero]
        · rfl
      map_add' := fun u v ↦ by
        ext w; dsimp only [Pi.add_apply]; split_ifs with hw
        · let s := (lcsF (FreeGroup X)).gradedSymbol_surjective k
          let ru := Classical.choose (s u); let rv := Classical.choose (s v)
          have hsym : (lcsF _).gradedSymbol k (Classical.choose (s (u + v))) =
              (lcsF _).gradedSymbol k (ru * rv) := by
            rw [(lcsF _).gradedSymbol_mul]
            exact (Classical.choose_spec (s (u + v))).trans (congrArg₂ (· + ·)
              (Classical.choose_spec (s u)).symm (Classical.choose_spec (s v)).symm)
          rw [coeff_magnusSeries_sub_one_congr hsym hw, coe_mul]
          exact (vanishesBelow_magnusSeries_sub_one_mul
            (vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries ru.2)
            (vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries rv.2)).2 w hw
        · simp }

/-- Definitional unfolding of `FreeGroup.magnusHomogeneousCoeff`. -/
theorem magnusHomogeneousCoeff_def (X : Type*) (k : ℕ)
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k)
    (w : FreeMonoid X) :
    magnusHomogeneousCoeff X k u w = if w.toList.length = k + 1 then coeff w (magnusSeries ℤ
      ((Classical.choose ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol_surjective k u) :
        ↥((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)) : FreeGroup X) - 1) else 0 := by
  rw [magnusHomogeneousCoeff]; rfl

/-- Evaluation of `FreeGroup.magnusHomogeneousCoeff` on a graded symbol `gradedSymbol k g`. -/
@[simp, grind =] theorem magnusHomogeneousCoeff_gradedSymbol {X : Type*} (k : ℕ)
    (g : ↥((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)) (w : FreeMonoid X) :
    magnusHomogeneousCoeff X k ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol k g) w =
      if w.toList.length = k + 1 then coeff w (magnusSeries ℤ (g : FreeGroup X) - 1) else 0 := by
  rw [magnusHomogeneousCoeff_def]; split_ifs with hw
  · exact coeff_magnusSeries_sub_one_congr
      (Classical.choose_spec ((lcsF _).gradedSymbol_surjective k ((lcsF _).gradedSymbol k g))) hw
  · rfl

/-- Evaluation of `FreeGroup.magnusHomogeneousCoeff` at a word of exact length `k + 1`. -/
@[grind =] theorem magnusHomogeneousCoeff_gradedSymbol_of_length {X : Type*} {k : ℕ}
    (g : ↥((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)) {w : FreeMonoid X}
    (hw : w.toList.length = k + 1) :
    magnusHomogeneousCoeff X k ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol k g) w =
      coeff w (magnusSeries ℤ (g : FreeGroup X) - 1) := by simp [hw]

/-- `FreeGroup.magnusHomogeneousCoeff X k u` vanishes at words whose length is not `k + 1`. -/
@[simp, grind =] theorem magnusHomogeneousCoeff_of_length_ne {X : Type*} {k : ℕ}
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k)
    {w : FreeMonoid X} (hw : w.toList.length ≠ k + 1) : magnusHomogeneousCoeff X k u w = 0 := by
  obtain ⟨g, rfl⟩ := (lcsF _).gradedSymbol_surjective k u; simp [hw]

/-- Degree-change congruence for `FreeGroup.magnusHomogeneousCoeff`. -/
@[simp, grind =] theorem magnusHomogeneousCoeff_gradedPieceCongr {X : Type*} {a b : ℕ}
    (hab : a = b) (u : (isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup X)).GradedPiece a) (w : FreeMonoid X) :
    magnusHomogeneousCoeff X b ((isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup X)).gradedPieceCongr hab u) w = magnusHomogeneousCoeff X a u w := by
  subst hab; simp

private lemma coeff_mul_eq_ite_mul {X : Type*} {m n : ℕ} {f g : WordSeries X ℤ}
    (hf : VanishesBelow m f) (hg : VanishesBelow n g) {p₁ p₂ : FreeMonoid X}
    (hlen : p₁.toList.length + p₂.toList.length = m + n + 2) :
    coeff p₁ f * coeff p₂ g = (if p₁.toList.length = m + 1 then coeff p₁ f else 0) *
      (if p₂.toList.length = n + 1 then coeff p₂ g else 0) := by
  by_cases hp1 : p₁.toList.length = m + 1
  · simp [hp1, (by omega : p₂.toList.length = n + 1)]
  · by_cases hp1_le : p₁.toList.length ≤ m
    · simp [hp1, hf p₁ hp1_le]
    · simp [hg p₂ (by omega)]

/-- Bracket compatibility of `FreeGroup.magnusHomogeneousCoeff` via antidiagonal convolution. -/
theorem magnusHomogeneousCoeff_gradedBracketBilin {X : Type*} (m n : ℕ)
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece m)
    (v : (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece n)
    {w : FreeMonoid X} (hw : w.toList.length = m + n + 2) :
    magnusHomogeneousCoeff X (m + n + 1) ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedBracketBilin m n u v) w =
      ∑ p ∈ Finset.mulAntidiagonal w,
        (magnusHomogeneousCoeff X m u p.1 * magnusHomogeneousCoeff X n v p.2 -
          magnusHomogeneousCoeff X n v p.1 * magnusHomogeneousCoeff X m u p.2) := by
  obtain ⟨g, rfl⟩ := (lcsF _).gradedSymbol_surjective m u
  obtain ⟨h, rfl⟩ := (lcsF _).gradedSymbol_surjective n v
  have hg := vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries g.2
  have hh := vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries h.2
  rw [(lcsF _).gradedBracketBilin_gradedSymbol,
    magnusHomogeneousCoeff_gradedSymbol_of_length _ hw]
  dsimp only; rw [(vanishesBelow_magnusSeries_sub_one_commutator hg hh).2 w hw,
    wordSeries_coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlen := hw ▸ mulAntidiagonal_lengths hp; simp only [magnusHomogeneousCoeff_gradedSymbol]
  rw [coeff_mul_eq_ite_mul hg hh hlen, coeff_mul_eq_ite_mul hh hg (by omega)]

private theorem toMonoidAlgebra_word_coeff_eq_zero_of_length_ne {X : Type*} (t : FreeMagma X)
    {w : FreeMonoid X} (hw : w.toList.length ≠ t.length) :
    (FreeLieAlgebra.toMonoidAlgebra ℤ (TauCeti.FreeLieAlgebra.word ℤ t)).coeff w = 0 :=
  Finsupp.notMem_support_iff.mp fun hmem ↦ hw (by
    simpa only [FreeMagma.yield_toList_length] using
      FreeLieAlgebra.length_eq_of_mem_support_toMonoidAlgebra_word ℤ t hmem)

/-- Leading Magnus polynomial of `t.evalFreeGroup` matches `toMonoidAlgebra ℤ (word ℤ t)`. -/
theorem magnusHomogeneousCoeff_gradedSymbol_evalFreeGroup {X : Type*} (t : FreeMagma X)
    (w : FreeMonoid X) :
    magnusHomogeneousCoeff X (t.length - 1) ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol (t.length - 1)
        ⟨t.evalFreeGroup, t.evalFreeGroup_mem_lowerCentralSeries⟩) w =
      (FreeLieAlgebra.toMonoidAlgebra ℤ (TauCeti.FreeLieAlgebra.word ℤ t)).coeff w := by
  induction t using FreeMagma.recOnMul generalizing w with
  | ih1 x =>
    rw [TauCeti.FreeLieAlgebra.word_of, FreeLieAlgebra.toMonoidAlgebra_of]; classical
    by_cases hw : w.toList.length = 1
    · rw [magnusHomogeneousCoeff_gradedSymbol_of_length _ (by simpa [FreeMagma.length] using hw)]
      simp [FreeMagma.evalFreeGroup_of, coeff_X, Finsupp.single_apply, eq_comm]
    · rw [magnusHomogeneousCoeff_of_length_ne _ (by simpa [FreeMagma.length] using hw)]
      simp [show w ≠ FreeMonoid.of x from fun h ↦ hw (by simp [h])]
  | ih2 u v ihu ihv =>
    have := u.length_pos; have := v.length_pos
    have hdeg : (u.length - 1) + (v.length - 1) + 1 = (u * v).length - 1 := by
      simp only [FreeMagma.length]; omega
    by_cases hw : w.toList.length = (u * v).length
    · have hlen2 : w.toList.length = (u.length - 1) + (v.length - 1) + 2 := by
        simp only [FreeMagma.length] at hw; omega
      have hsym : (lcsF (FreeGroup X)).gradedSymbol ((u * v).length - 1)
            ⟨(u * v).evalFreeGroup, (u * v).evalFreeGroup_mem_lowerCentralSeries⟩ =
          (lcsF (FreeGroup X)).gradedPieceCongr hdeg ((lcsF _).gradedBracketBilin (u.length - 1)
            (v.length - 1)
            ((lcsF _).gradedSymbol _ ⟨u.evalFreeGroup, u.evalFreeGroup_mem_lowerCentralSeries⟩)
            ((lcsF _).gradedSymbol _
              ⟨v.evalFreeGroup, v.evalFreeGroup_mem_lowerCentralSeries⟩)) := by
        rw [(lcsF _).gradedBracketBilin_gradedSymbol, (lcsF _).gradedPieceCongr_gradedSymbol]; rfl
      rw [hsym, magnusHomogeneousCoeff_gradedPieceCongr,
        magnusHomogeneousCoeff_gradedBracketBilin _ _ _ _ hlen2]
      simp only [ihu, ihv, Finset.sum_sub_distrib, ← MonoidAlgebra.coeff_mul_antidiag _ _ w
          (Finset.mulAntidiagonal w) Finset.mem_mulAntidiagonal, TauCeti.FreeLieAlgebra.word_mul,
        FreeLieAlgebra.toMonoidAlgebra_lie, MonoidAlgebra.coeff_sub,
        Finsupp.coe_sub, Pi.sub_apply]
    · rw [magnusHomogeneousCoeff_of_length_ne _ (by omega),
        toMonoidAlgebra_word_coeff_eq_zero_of_length_ne (u * v) hw]

/-- `magnusHomogeneousCoeff` of `freeLiePieceToLowerCentralPiece X k z`. -/
theorem magnusHomogeneousCoeff_freeLiePieceToLowerCentralPiece {X : Type*} (k : ℕ)
    (z : TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1)) (w : FreeMonoid X) :
    magnusHomogeneousCoeff X k (freeLiePieceToLowerCentralPiece X k z) w =
      (FreeLieAlgebra.toMonoidAlgebra ℤ z.1).coeff w := by
  induction z using homogeneousSubmodule_induction with
  | hword t ht =>
    have htl : t.length - 1 = k := by omega
    have hsym : (lcsF (FreeGroup X)).gradedSymbol k ⟨t.evalFreeGroup,
          Nat.sub_eq_of_eq_add ht ▸ t.evalFreeGroup_mem_lowerCentralSeries⟩ =
        (lcsF (FreeGroup X)).gradedPieceCongr htl ((lcsF _).gradedSymbol (t.length - 1)
          ⟨t.evalFreeGroup, t.evalFreeGroup_mem_lowerCentralSeries⟩) :=
      ((lcsF _).gradedPieceCongr_gradedSymbol
        htl ⟨_, t.evalFreeGroup_mem_lowerCentralSeries⟩).symm
    rw [freeLiePieceToLowerCentralPiece_word t ht, hsym, magnusHomogeneousCoeff_gradedPieceCongr]
    exact magnusHomogeneousCoeff_gradedSymbol_evalFreeGroup t w
  | hzero => simp
  | hadd _ _ iha ihb => simp only [map_add, Pi.add_apply, iha, ihb, Submodule.coe_add,
      MonoidAlgebra.coeff_add, Finsupp.coe_add]
  | hsmul _ _ iha => simp only [map_smul, Pi.smul_apply, iha, Submodule.coe_smul,
      MonoidAlgebra.coeff_smul, Finsupp.coe_smul]

/-- Degree-wise injectivity: `FreeGroup.freeLiePieceToLowerCentralPiece X k` is injective. -/
theorem freeLiePieceToLowerCentralPiece_injective (X : Type*) (k : ℕ) :
    Function.Injective (freeLiePieceToLowerCentralPiece X k) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  have hma : FreeLieAlgebra.toMonoidAlgebra ℤ z.1 = 0 := by
    apply MonoidAlgebra.ext; apply Finsupp.ext; intro w
    rw [← magnusHomogeneousCoeff_freeLiePieceToLowerCentralPiece k z w, hz, map_zero,
      Pi.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact Subtype.ext (FreeLieAlgebra.toMonoidAlgebra_injective ℤ (hma.trans (map_zero _).symm))

/-- Degree-wise bijectivity: `FreeGroup.freeLiePieceToLowerCentralPiece X k` is bijective. -/
theorem freeLiePieceToLowerCentralPiece_bijective (X : Type*) (k : ℕ) :
    Function.Bijective (freeLiePieceToLowerCentralPiece X k) :=
  ⟨freeLiePieceToLowerCentralPiece_injective X k, freeLiePieceToLowerCentralPiece_surjective X k⟩

/-- Global injectivity: `FreeGroup.freeLieToLowerCentralLieRing X` is injective. -/
theorem freeLieToLowerCentralLieRing_injective (X : Type*) :
    Function.Injective (freeLieToLowerCentralLieRing X) := by
  classical
  let _ : DirectSum.Decomposition (TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X) :=
    (TauCeti.FreeLieAlgebra.isInternal_homogeneousSubmodule ℤ X).chooseDecomposition
  rw [injective_iff_map_eq_zero]; intro f hf
  set d := DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X) f
  have hsum : (∑ k ∈ d.support,
      freeLieToLowerCentralLieRing X (d k : FreeLieAlgebra ℤ X)) = 0 := by
    rw [← map_sum, DirectSum.sum_support_decompose _ f, hf]
  have hd0 : (d 0 : FreeLieAlgebra ℤ X) = 0 := (Submodule.mem_bot ℤ).mp (by
    simpa [TauCeti.FreeLieAlgebra.homogeneousSubmodule_zero] using (d 0).2)
  have hcomp : ∀ k : ℕ, d k = 0 := fun k ↦ by
    cases k with
    | zero => exact Subtype.ext hd0
    | succ m =>
      have hk := congrArg (Group.component (FreeGroup X) m) hsum; rw [map_sum, map_zero] at hk
      have hterm0 : ∀ n ∈ d.support, n ≠ m + 1 → Group.component (FreeGroup X) m
          (freeLieToLowerCentralLieRing X (d n : FreeLieAlgebra ℤ X)) = 0 := fun n _ hnm ↦ by
        cases n with | zero => simp [hd0] | succ r =>
          rw [← lowerCentralLieOf_freeLiePieceToLowerCentralPiece r (d (r + 1))]
          exact Group.component_lowerCentralLieOf_ne (by omega : r ≠ m) _
      by_cases hm : m + 1 ∈ d.support
      · rw [Finset.sum_eq_single (m + 1) hterm0 (fun h ↦ absurd hm h),
          ← lowerCentralLieOf_freeLiePieceToLowerCentralPiece m (d (m + 1)),
          Group.component_lowerCentralLieOf] at hk
        exact freeLiePieceToLowerCentralPiece_injective X m (hk.trans (map_zero _).symm)
      · exact DFinsupp.notMem_support_iff.mp hm
  rw [← DirectSum.sum_support_decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X) f]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hcomp k, ZeroMemClass.coe_zero]

/-- Global bijectivity: `FreeGroup.freeLieToLowerCentralLieRing X` is bijective. -/
theorem freeLieToLowerCentralLieRing_bijective (X : Type*) :
    Function.Bijective (freeLieToLowerCentralLieRing X) :=
  ⟨freeLieToLowerCentralLieRing_injective X, freeLieToLowerCentralLieRing_surjective X⟩

/-- **Homogeneous Magnus–Witt isomorphism**: `GradedPiece k ≃ₗ[ℤ] homSubmodule (k + 1)`. -/
noncomputable def lowerCentralGradedPieceEquiv (X : Type*) (k : ℕ) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k ≃ₗ[ℤ]
      TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1) :=
  (LinearEquiv.ofBijective (freeLiePieceToLowerCentralPiece X k)
    (freeLiePieceToLowerCentralPiece_bijective X k)).symm

/-- Definitional unfolding of `FreeGroup.lowerCentralGradedPieceEquiv`. -/
theorem lowerCentralGradedPieceEquiv_def (X : Type*) (k : ℕ) :
    lowerCentralGradedPieceEquiv X k = (LinearEquiv.ofBijective (freeLiePieceToLowerCentralPiece
      X k) (freeLiePieceToLowerCentralPiece_bijective X k)).symm := by
  rw [lowerCentralGradedPieceEquiv]

/-- Evaluation of `(FreeGroup.lowerCentralGradedPieceEquiv X k).symm`. -/
@[simp, grind =] theorem lowerCentralGradedPieceEquiv_symm_apply {X : Type*} (k : ℕ)
    (z : TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ X (k + 1)) :
    (lowerCentralGradedPieceEquiv X k).symm z = freeLiePieceToLowerCentralPiece X k z := by
  rw [lowerCentralGradedPieceEquiv]; rfl

/-- Evaluation of `(FreeGroup.lowerCentralGradedPieceEquiv X k).symm` on `word ℤ t`. -/
@[grind =] theorem lowerCentralGradedPieceEquiv_symm_word {X : Type*} {k : ℕ} (t : FreeMagma X)
    (ht : t.length = k + 1) :
    (lowerCentralGradedPieceEquiv X k).symm ⟨TauCeti.FreeLieAlgebra.word ℤ t,
      ht ▸ TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℤ t⟩ =
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol k
        ⟨t.evalFreeGroup, Nat.sub_eq_of_eq_add ht ▸ t.evalFreeGroup_mem_lowerCentralSeries⟩ := by
  simp [ht]

/-- Evaluation of `FreeGroup.lowerCentralGradedPieceEquiv X k` on `t.evalFreeGroup`. -/
@[simp, grind =] theorem lowerCentralGradedPieceEquiv_gradedSymbol_evalFreeGroup {X : Type*}
    {k : ℕ} (t : FreeMagma X) (ht : t.length = k + 1) :
    lowerCentralGradedPieceEquiv X k
        ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol k
          ⟨t.evalFreeGroup, Nat.sub_eq_of_eq_add ht ▸ t.evalFreeGroup_mem_lowerCentralSeries⟩) =
      ⟨TauCeti.FreeLieAlgebra.word ℤ t,
        ht ▸ TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℤ t⟩ := by
  rw [← lowerCentralGradedPieceEquiv_symm_word t ht, LinearEquiv.apply_symm_apply]

/-- **Magnus–Witt Theorem**: `LowerCentralLieRing (FreeGroup X) ≃ₗ⁅ℤ⁆ FreeLieAlgebra ℤ X`. -/
noncomputable def lowerCentralLieRingEquiv (X : Type*) :
    Group.LowerCentralLieRing (FreeGroup X) ≃ₗ⁅ℤ⁆ FreeLieAlgebra ℤ X :=
  (LieEquiv.ofBijective (freeLieToLowerCentralLieRing X)
    (freeLieToLowerCentralLieRing_bijective X)).symm

/-- Definitional unfolding of `FreeGroup.lowerCentralLieRingEquiv`. -/
theorem lowerCentralLieRingEquiv_def (X : Type*) :
    lowerCentralLieRingEquiv X = (LieEquiv.ofBijective (freeLieToLowerCentralLieRing X)
      (freeLieToLowerCentralLieRing_bijective X)).symm := by rw [lowerCentralLieRingEquiv]

/-- Evaluation of `(FreeGroup.lowerCentralLieRingEquiv X).symm`. -/
@[simp, grind =] theorem lowerCentralLieRingEquiv_symm_apply {X : Type*}
    (z : FreeLieAlgebra ℤ X) :
    (lowerCentralLieRingEquiv X).symm z = freeLieToLowerCentralLieRing X z := by
  rw [lowerCentralLieRingEquiv]; rfl

/-- Evaluation of `(FreeGroup.lowerCentralLieRingEquiv X).symm` on `FreeLieAlgebra.of ℤ x`. -/
@[grind =] theorem lowerCentralLieRingEquiv_symm_of {X : Type*} (x : X) :
    (lowerCentralLieRingEquiv X).symm (FreeLieAlgebra.of ℤ x) =
      Group.lowerCentralLieOf (FreeGroup X) 0 ((isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup X)).gradedSymbol 0 ⟨FreeGroup.of x, by simp⟩) := by simp

/-- Evaluation of `(FreeGroup.lowerCentralLieRingEquiv X).symm` on `word ℤ t`. -/
@[grind =] theorem lowerCentralLieRingEquiv_symm_word {X : Type*} (t : FreeMagma X) :
    (lowerCentralLieRingEquiv X).symm (TauCeti.FreeLieAlgebra.word ℤ t) =
      Group.lowerCentralLieOf (FreeGroup X) (t.length - 1)
        ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol
          (t.length - 1) ⟨t.evalFreeGroup, t.evalFreeGroup_mem_lowerCentralSeries⟩) := by simp

/-- Evaluation of `FreeGroup.lowerCentralLieRingEquiv X` on the symbol of `t.evalFreeGroup`. -/
@[simp, grind =] theorem lowerCentralLieRingEquiv_lowerCentralLieOf_evalFreeGroup {X : Type*}
    (t : FreeMagma X) :
    lowerCentralLieRingEquiv X (Group.lowerCentralLieOf (FreeGroup X) (t.length - 1)
      ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol
        (t.length - 1) ⟨t.evalFreeGroup, t.evalFreeGroup_mem_lowerCentralSeries⟩)) =
      TauCeti.FreeLieAlgebra.word ℤ t := by
  rw [← lowerCentralLieRingEquiv_symm_word t, LieEquiv.apply_symm_apply]

end MagnusLeadingPoly
end FreeGroup

namespace FreeLieAlgebra

/-- Linear independence of degree-`n` Lyndon–Shirshov words in `homogeneousSubmodule R X n`. -/
theorem linearIndependent_word_of_isNLSW_length (R : Type*) [CommRing R] (X : Type*)
    [LinearOrder X] (n : ℕ) :
    LinearIndependent R (fun t : {t : FreeMagma X // t.IsNLSW ∧ t.length = n} ↦
      (⟨TauCeti.FreeLieAlgebra.word R t.1, by
        have hm := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R t.1
        rwa [t.2.2] at hm⟩ : TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n)) :=
  LinearIndependent.of_comp (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n).subtype (by
    simpa [Function.comp_def, FreeLieAlgebra.nlswBasis_apply] using
      (FreeLieAlgebra.nlswBasis R X).linearIndependent.comp
        (fun t : {t : FreeMagma X // t.IsNLSW ∧ t.length = n} ↦
          (⟨t.1, t.2.1⟩ : {t : FreeMagma X // t.IsNLSW}))
        fun _ _ h ↦ Subtype.ext (congrArg (fun u : {t : FreeMagma X // t.IsNLSW} ↦ u.1) h))

/-- Spanning of `homogeneousSubmodule R X n` by degree-`n` Lyndon–Shirshov words. -/
theorem span_word_of_isNLSW_length (R : Type*) [CommRing R] (X : Type*)
    [LinearOrder X] (n : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun t : {t : FreeMagma X // t.IsNLSW ∧ t.length = n} ↦
      (⟨TauCeti.FreeLieAlgebra.word R t.1, by
        have hm := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R t.1
        rwa [t.2.2] at hm⟩ : TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n)) := by
  classical
  rintro ⟨z, hz⟩ _; set r := (FreeLieAlgebra.nlswBasis R X).repr z
  let M : Finset ℕ := insert n (r.support.image fun t ↦ t.1.length)
  let v : ℕ → FreeLieAlgebra R X := fun m ↦
    ∑ t ∈ r.support with t.1.length = m, r t • TauCeti.FreeLieAlgebra.word R t.1
  have hv : ∀ m, v m ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X m := fun m ↦
    Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ((Finset.mem_filter.mp ht).2 ▸
      TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R t.1)
  have hz_eq : z = ∑ m ∈ M, v m := by
    rw [Finset.sum_fiberwise_of_maps_to (s := r.support) (t := M) (fun t ht ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem
        (fun u : {t : FreeMagma X // t.IsNLSW} ↦ u.1.length) ht))]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, FreeLieAlgebra.nlswBasis_apply] using
      ((FreeLieAlgebra.nlswBasis R X).linearCombination_repr z).symm
  let w : ℕ → FreeLieAlgebra R X := fun m ↦ if m = n then v n - z else v m
  have hwn0 := ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (TauCeti.FreeLieAlgebra.homogeneousSubmodule_iSupIndep R X)) M w
    (fun m _ ↦ by
      by_cases h : m = n; · subst h; simpa [w] using sub_mem (hv m) hz
      · simpa [w, h] using hv m)
    (by
      have hnM : n ∈ M := Finset.mem_insert_self n _
      have hw_eq : ∀ m, w m = v m - if m = n then z else 0 :=
        fun m ↦ by by_cases h : m = n <;> simp [w, h]
      simp only [hw_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', hnM, ↓reduceIte,
        ← hz_eq, sub_self])
    n (Finset.mem_insert_self n _)
  have hzv : z = v n := (sub_eq_zero.mp (by simpa [w] using hwn0)).symm
  have hsub : (⟨z, hz⟩ : TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n) =
      ∑ t ∈ (r.support.filter fun t ↦ t.1.length = n).attach, r t.1 •
        (⟨TauCeti.FreeLieAlgebra.word R t.1.1, by
          have hm := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R t.1.1
          rwa [(Finset.mem_filter.mp t.2).2] at hm⟩ :
          TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n) := by
    ext; simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact hzv.trans (Finset.sum_attach _ fun t ↦ r t • TauCeti.FreeLieAlgebra.word R t.1).symm
  rw [hsub]; exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨t.1.1, t.1.2, (Finset.mem_filter.mp t.2).2⟩, rfl⟩)

/-- Explicit Lyndon–Shirshov `R`-module basis of `homogeneousSubmodule R X n`. -/
noncomputable def homogeneousNLSWBasis (R : Type*) [CommRing R] (X : Type*) [LinearOrder X]
    (n : ℕ) :
    Module.Basis {t : FreeMagma X // t.IsNLSW ∧ t.length = n} R
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n) :=
  Module.Basis.mk (linearIndependent_word_of_isNLSW_length R X n)
    (span_word_of_isNLSW_length R X n)

/-- Definitional unfolding of `FreeLieAlgebra.homogeneousNLSWBasis`. -/
theorem homogeneousNLSWBasis_def (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] (n : ℕ) :
    homogeneousNLSWBasis R X n = Module.Basis.mk (linearIndependent_word_of_isNLSW_length R X n)
      (span_word_of_isNLSW_length R X n) := by rw [homogeneousNLSWBasis]

/-- Evaluation of `FreeLieAlgebra.homogeneousNLSWBasis` on an index tree `t`. -/
@[simp, grind =] theorem homogeneousNLSWBasis_apply (R : Type*) [CommRing R] {X : Type*}
    [LinearOrder X] {n : ℕ} (t : {t : FreeMagma X // t.IsNLSW ∧ t.length = n}) :
    (homogeneousNLSWBasis R X n t : FreeLieAlgebra R X) = TauCeti.FreeLieAlgebra.word R t.1 := by
  rw [homogeneousNLSWBasis_def, Module.Basis.mk_apply]

end FreeLieAlgebra

namespace FreeGroup

/-- Explicit Lyndon–Shirshov `ℤ`-module basis of `GradedPiece k` of `FreeGroup X`. -/
noncomputable def lowerCentralGradedPieceBasis (X : Type*) [LinearOrder X] (k : ℕ) :
    Module.Basis {t : FreeMagma X // t.IsNLSW ∧ t.length = k + 1} ℤ
      ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).GradedPiece k) :=
  (FreeLieAlgebra.homogeneousNLSWBasis ℤ X (k + 1)).map (lowerCentralGradedPieceEquiv X k).symm

/-- Definitional unfolding of `FreeGroup.lowerCentralGradedPieceBasis`. -/
theorem lowerCentralGradedPieceBasis_def (X : Type*) [LinearOrder X] (k : ℕ) :
    lowerCentralGradedPieceBasis X k = (FreeLieAlgebra.homogeneousNLSWBasis ℤ X (k + 1)).map
      (lowerCentralGradedPieceEquiv X k).symm := by rw [lowerCentralGradedPieceBasis]

/-- Evaluation of `FreeGroup.lowerCentralGradedPieceBasis` on a Lyndon–Shirshov tree `t`. -/
@[simp, grind =] theorem lowerCentralGradedPieceBasis_apply {X : Type*} [LinearOrder X] {k : ℕ}
    (t : {t : FreeMagma X // t.IsNLSW ∧ t.length = k + 1}) :
    lowerCentralGradedPieceBasis X k t =
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).gradedSymbol k
        ⟨t.1.evalFreeGroup, by
          have hm := t.1.evalFreeGroup_mem_lowerCentralSeries
          rwa [Nat.sub_eq_of_eq_add t.2.2] at hm⟩ := by
  rw [lowerCentralGradedPieceBasis_def, Module.Basis.map_apply, show
    FreeLieAlgebra.homogeneousNLSWBasis ℤ X (k + 1) t = ⟨TauCeti.FreeLieAlgebra.word ℤ t.1, by
      have hm := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℤ t.1; rwa [t.2.2] at hm⟩
    from Subtype.ext (FreeLieAlgebra.homogeneousNLSWBasis_apply ℤ t),
    lowerCentralGradedPieceEquiv_symm_word t.1 t.2.2]

/-- Every lower central graded piece of `FreeGroup X` is a free `ℤ`-module. -/
instance instModuleFreeLowerCentralGradedPiece (X : Type*) (k : ℕ) :
    Module.Free ℤ ((isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup X)).GradedPiece k) := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis (lowerCentralGradedPieceBasis X k)

/-- The lower central Lie ring of `FreeGroup X` is a free `ℤ`-module for any alphabet `X`. -/
instance instModuleFreeLowerCentralLieRing (X : Type*) :
    Module.Free ℤ (Group.LowerCentralLieRing (FreeGroup X)) := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis
    ((FreeLieAlgebra.nlswBasis ℤ X).map (lowerCentralLieRingEquiv X).symm.toLinearEquiv)

/-- For finite `X`, every lower central graded piece of `FreeGroup X` is finitely generated. -/
instance instModuleFiniteLowerCentralGradedPiece (X : Type*) [Finite X] (k : ℕ) :
    Module.Finite ℤ ((isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup X)).GradedPiece k) := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let embed : {t : FreeMagma X // t.IsNLSW ∧ t.length = k + 1} → (Fin (k + 1) → X) :=
    fun t i ↦ t.1.yield.toList[i.1]'(by rw [FreeMagma.yield_toList_length, t.2.2]; exact i.2)
  have hinj : Function.Injective embed := fun a b hab ↦ by
    have hlist : a.1.yield.toList = b.1.yield.toList := List.ext_get
      (by rw [FreeMagma.yield_toList_length, FreeMagma.yield_toList_length, a.2.2, b.2.2])
      fun i hi1 _ ↦
        congrFun hab ⟨i, by rw [FreeMagma.yield_toList_length, a.2.2] at hi1; exact hi1⟩
    have hnlsw : (⟨a.1, a.2.1⟩ : {t : FreeMagma X // t.IsNLSW}) = ⟨b.1, b.2.1⟩ :=
      (FreeMagma.nlswEquivAlsw X).injective
        (Subtype.ext (by simp only [FreeMagma.nlswEquivAlsw_apply]; exact FreeMonoid.ext hlist))
    exact Subtype.ext (congrArg (fun u : {t : FreeMagma X // t.IsNLSW} ↦ u.1) hnlsw)
  have _ : Finite {t : FreeMagma X // t.IsNLSW ∧ t.length = k + 1} := Finite.of_injective _ hinj
  exact Module.Finite.of_basis (lowerCentralGradedPieceBasis X k)

end FreeGroup

/-! ### 3. Lazard's Normal Ideal and Lower Central Factors of Quotients -/

namespace Group

/-- The `m`-th piece of Lazard's normal ideal from `N ⊓ lowerCentralSeries m`. -/
def lowerCentralNormalIdealPiece {G : Type*} [Group G] (N : Subgroup G) (m : ℕ) :
    Submodule ℤ ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) :=
  ({ carrier := { u | ∃ x : ↥(lcs G m), (x : G) ∈ N ∧ (lcsF G).gradedSymbol m x = u }
     zero_mem' := ⟨1, N.one_mem, (lcsF G).gradedSymbol_one m⟩
     add_mem' := fun ⟨x, hxN, hx⟩ ⟨y, hyN, hy⟩ ↦
       ⟨x * y, N.mul_mem hxN hyN, hx ▸ hy ▸ (lcsF G).gradedSymbol_mul m x y⟩
     neg_mem' := fun ⟨x, hxN, hx⟩ ↦ ⟨x⁻¹, N.inv_mem hxN, hx ▸ (lcsF G).gradedSymbol_inv m x⟩ } :
    AddSubgroup ((lcsF G).GradedPiece m)).toIntSubmodule

/-- Definitional unfolding of `Group.lowerCentralNormalIdealPiece`. -/
theorem lowerCentralNormalIdealPiece_def {G : Type*} [Group G] (N : Subgroup G) (m : ℕ) :
    (lowerCentralNormalIdealPiece N m :
      Set ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m)) =
      { u | ∃ x : ↥((⊤ : Subgroup G).lowerCentralSeries m), (x : G) ∈ N ∧
        (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x = u } := by
  rw [lowerCentralNormalIdealPiece]; rfl

/-- Membership characterization for `Group.lowerCentralNormalIdealPiece`. -/
@[simp, grind =] theorem mem_lowerCentralNormalIdealPiece_iff {G : Type*} [Group G]
    (N : Subgroup G) (m : ℕ)
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) :
    u ∈ lowerCentralNormalIdealPiece N m ↔
      ∃ x : ↥((⊤ : Subgroup G).lowerCentralSeries m), (x : G) ∈ N ∧
        (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x = u := by
  rw [← SetLike.mem_coe, lowerCentralNormalIdealPiece_def]; rfl

/-- Membership of `gradedSymbol m x` in `lowerCentralNormalIdealPiece N m` via
`(N ⊓ γ_m) ⊔ γ_{m+1}`. -/
@[grind =] theorem gradedSymbol_mem_lowerCentralNormalIdealPiece_iff {G : Type*} [Group G]
    (N : Subgroup G) (m : ℕ) (x : ↥((⊤ : Subgroup G).lowerCentralSeries m)) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x ∈
        lowerCentralNormalIdealPiece N m ↔
      (x : G) ∈ (N ⊓ (⊤ : Subgroup G).lowerCentralSeries m) ⊔
        (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
  rw [mem_lowerCentralNormalIdealPiece_iff]; constructor
  · rintro ⟨y, hyN, hyx⟩; rw [← (by group : (y : G) * ((y : G)⁻¹ * (x : G)) = (x : G))]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hyN, y.2⟩)
      (Subgroup.mem_sup_right (((lcsF _).gradedSymbol_eq_gradedSymbol_iff m y x).mp hyx))
  · intro hx; have _ := (lcsF G).normal (m + 1)
    rcases Subgroup.mem_sup_of_normal_right.mp hx with ⟨y, ⟨hyN, hyL⟩, z, hzL, hyzx⟩
    exact ⟨⟨y, hyL⟩, hyN, ((lcsF _).gradedSymbol_eq_gradedSymbol_iff m _ _).mpr
      (by simpa [show y⁻¹ * (x : G) = z by rw [← hyzx]; group] using hzL)⟩

/-- Criterion for `gradedSymbol m x ∈ lowerCentralNormalIdealPiece N m` via `N ⊔ γ_{m+1}`. -/
@[grind =] theorem gradedSymbol_mem_lowerCentralNormalIdealPiece_iff_mem_sup {G : Type*} [Group G]
    (N : Subgroup G) (m : ℕ) (x : ↥((⊤ : Subgroup G).lowerCentralSeries m)) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x ∈
        lowerCentralNormalIdealPiece N m ↔
      (x : G) ∈ N ⊔ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
  rw [gradedSymbol_mem_lowerCentralNormalIdealPiece_iff]; constructor
  · exact fun hx ↦ sup_le_sup_right inf_le_left (lcs G (m + 1)) hx
  · intro hx; have _ := (lcsF G).normal (m + 1)
    rcases Subgroup.mem_sup_of_normal_right.mp hx with ⟨a, haN, b, hbL, hab⟩
    have haL : a ∈ lcs G m := (by rw [← hab]; group : (x : G) * b⁻¹ = a) ▸
      Subgroup.mul_mem _ x.2 (Subgroup.inv_mem _ ((lcsF G).2.1 (Nat.le_succ m) hbL))
    exact hab ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨haN, haL⟩) (Subgroup.mem_sup_right hbL)

/-- For `N = ⊥`, every piece `lowerCentralNormalIdealPiece ⊥ m` is `⊥`. -/
@[simp, grind =] theorem lowerCentralNormalIdealPiece_bot (G : Type*) [Group G] (m : ℕ) :
    lowerCentralNormalIdealPiece (⊥ : Subgroup G) m = ⊥ := by
  ext u; simp [Submodule.mem_bot, eq_comm]

/-- For `N = ⊤`, every piece `lowerCentralNormalIdealPiece ⊤ m` is `⊤`. -/
@[simp, grind =] theorem lowerCentralNormalIdealPiece_top (G : Type*) [Group G] (m : ℕ) :
    lowerCentralNormalIdealPiece (⊤ : Subgroup G) m = ⊤ := by
  rw [eq_top_iff]; intro u _; obtain ⟨x, rfl⟩ := (lcsF G).gradedSymbol_surjective m u
  exact (mem_lowerCentralNormalIdealPiece_iff ⊤ m _).mpr ⟨x, Subgroup.mem_top _, rfl⟩

/-- **Lazard's normal ideal** `lowerCentralNormalIdeal N ≤ LowerCentralLieRing G` for `N ⊴ G`. -/
def lowerCentralNormalIdeal {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    LieIdeal ℤ (LowerCentralLieRing G) where
  carrier := { x | ∀ m : ℕ, component G m x ∈ lowerCentralNormalIdealPiece N m }
  zero_mem' m := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' ha hb m := by rw [map_add]; exact Submodule.add_mem _ (ha m) (hb m)
  smul_mem' {c _} hx m := by rw [map_smul]; exact Submodule.smul_mem _ c (hx m)
  lie_mem {x y} hy := by
    classical
    have hof : ∀ (n : ℕ) (v : (lcsF G).GradedPiece n), v ∈ lowerCentralNormalIdealPiece N n →
        ∀ p : ℕ, component G p ⁅x, lowerCentralLieOf G n v⁆ ∈
          lowerCentralNormalIdealPiece N p := fun n v hv ↦ by
      induction x using lowerCentralLieRing_induction with
      | zero => intro p; simp
      | add _ _ hx₁ hx₂ =>
        intro p; rw [add_lie, map_add]; exact Submodule.add_mem _ (hx₁ p) (hx₂ p)
      | of m u =>
        intro p
        rw [show ⁅lowerCentralLieOf G m u, lowerCentralLieOf G n v⁆ =
            lowerCentralLieOf G (m + n + 1) ((lcsF G).gradedBracketBilin m n u v) by
          simp only [lowerCentralLieOf_def]; exact (lcsF G).gradedOf_lie_gradedOf m n u v]
        by_cases hpmn : p = m + n + 1
        · subst hpmn; rw [component_lowerCentralLieOf]
          obtain ⟨a, rfl⟩ := (lcsF G).gradedSymbol_surjective m u
          obtain ⟨b, hbN, rfl⟩ := (mem_lowerCentralNormalIdealPiece_iff N n v).mp hv
          rw [(lcsF G).gradedBracketBilin_gradedSymbol]
          refine (mem_lowerCentralNormalIdealPiece_iff N (m + n + 1) _).mpr ⟨_, ?_, rfl⟩
          dsimp only; rw [commutatorElement_def]
          exact Subgroup.mul_mem _ ((‹N.Normal›).conj_mem _ hbN (a : G)) (Subgroup.inv_mem _ hbN)
        · rw [component_lowerCentralLieOf_ne (Ne.symm hpmn)]; exact Submodule.zero_mem _
    let y' : ⨁ i, (lcsF G).GradedPiece i := y
    have hy_sum : y = ∑ n ∈ y'.support, lowerCentralLieOf G n (component G n y) :=
      (by simp_rw [← DirectSum.apply_eq_component ℤ y']
          exact (DirectSum.sum_support_of y').symm :
        y' = ∑ n ∈ y'.support, DirectSum.of _ n (DirectSum.component ℤ ℕ _ n y')).trans
        (Finset.sum_congr rfl fun n _ ↦ by rw [lowerCentralLieOf_def, (lcsF G).gradedOf_def]; rfl)
    intro p; conv in ⁅x, y⁆ => rw [hy_sum]
    rw [lie_sum, map_sum]; exact Submodule.sum_mem _ fun n _ ↦ hof n (component G n y) (hy n) p

/-- Definitional unfolding of `Group.lowerCentralNormalIdeal`. -/
theorem lowerCentralNormalIdeal_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (lowerCentralNormalIdeal N : Set (LowerCentralLieRing G)) =
      { x : LowerCentralLieRing G | ∀ m : ℕ, DirectSum.component ℤ ℕ
        (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m x ∈
        lowerCentralNormalIdealPiece N m } := by rw [lowerCentralNormalIdeal]; rfl

/-- Membership characterization for `Group.lowerCentralNormalIdeal`. -/
@[simp, grind =] theorem mem_lowerCentralNormalIdeal_iff {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (x : LowerCentralLieRing G) :
    x ∈ lowerCentralNormalIdeal N ↔ ∀ m : ℕ, DirectSum.component ℤ ℕ
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m x ∈
      lowerCentralNormalIdealPiece N m := by
  rw [← SetLike.mem_coe, lowerCentralNormalIdeal_def]; rfl

/-- Membership of `lowerCentralLieOf G m u` in `Group.lowerCentralNormalIdeal N`. -/
@[grind =] theorem lowerCentralLieOf_mem_lowerCentralNormalIdeal_iff {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (m : ℕ)
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) :
    lowerCentralLieOf G m u ∈ lowerCentralNormalIdeal N ↔
      u ∈ lowerCentralNormalIdealPiece N m := by
  rw [mem_lowerCentralNormalIdeal_iff]
  refine ⟨fun h ↦ component_lowerCentralLieOf m u ▸ h m, fun hu p ↦ ?_⟩
  change component G p (lowerCentralLieOf G m u) ∈ _
  by_cases hpm : p = m
  · subst hpm; rwa [component_lowerCentralLieOf]
  · rw [component_lowerCentralLieOf_ne (Ne.symm hpm)]; exact Submodule.zero_mem _

/-- Surjectivity of the degree-`m` graded piece map induced by `QuotientGroup.mk' N`. -/
theorem surjective_gradedPieceMap_mk' {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (m : ℕ) :
    Function.Surjective ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedPieceMap
      (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
      (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m) := fun v ↦ by
  obtain ⟨y, rfl⟩ := (lcsF (G ⧸ N)).gradedSymbol_surjective m v
  obtain ⟨x, hxL, hxq⟩ := Subgroup.mem_map.mp
    (by rw [Subgroup.map_top_lowerCentralSeries_mk' N m]; exact y.2)
  exact ⟨(lcsF G).gradedSymbol m ⟨x, hxL⟩, by
    rw [IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol]; congr 1; exact Subtype.ext hxq⟩

/-- Kernel of the degree-`m` graded piece map induced by `QuotientGroup.mk' N`. -/
theorem ker_gradedPieceMap_mk' {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (m : ℕ) :
    LinearMap.ker ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedPieceMap
        (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
        (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m) =
      lowerCentralNormalIdealPiece N m := by
  ext u; obtain ⟨x, rfl⟩ := (lcsF G).gradedSymbol_surjective m u
  rw [LinearMap.mem_ker, IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol,
    (lcsF (G ⧸ N)).gradedSymbol_eq_zero_iff]
  change QuotientGroup.mk (x : G) ∈ (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (m + 1) ↔ _
  rw [← Subgroup.map_top_lowerCentralSeries_mk' N (m + 1), Subgroup.mem_map,
    mem_lowerCentralNormalIdealPiece_iff]; constructor
  · rintro ⟨z, hzL, hzx⟩
    refine ⟨⟨z⁻¹ * (x : G), Subgroup.mul_mem _
      (Subgroup.inv_mem _ ((lcsF G).2.1 (Nat.le_succ m) hzL)) x.2⟩,
      QuotientGroup.eq.mp (by change QuotientGroup.mk z = _ at hzx; exact hzx), ?_⟩
    rw [(lcsF G).gradedSymbol_eq_gradedSymbol_iff,
      (by group : (z⁻¹ * (x : G))⁻¹ * (x : G) = (x : G)⁻¹ * z * (x : G))]
    simpa only [inv_inv] using ((lcsF G).normal (m + 1)).conj_mem z hzL (x : G)⁻¹
  · rintro ⟨y, hyN, hyx⟩
    refine ⟨(y : G)⁻¹ * (x : G), ((lcsF G).gradedSymbol_eq_gradedSymbol_iff m y x).mp hyx, ?_⟩
    change QuotientGroup.mk' N ((y : G)⁻¹ * (x : G)) = QuotientGroup.mk' N (x : G)
    have hy1 : QuotientGroup.mk' N (y : G) = 1 := by simp [QuotientGroup.mk'_apply, hyN]
    rw [map_mul, map_inv, hy1, inv_one, one_mul]

/-- **Lazard's Quotient Graded-Piece Isomorphism** for `GradedPiece m (G ⧸ N)`. -/
noncomputable def lowerCentralGradedPieceQuotientEquiv {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (m : ℕ) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)).GradedPiece m ≃ₗ[ℤ]
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m ⧸
        lowerCentralNormalIdealPiece N m :=
  let φ := (lcsF G).gradedPieceMap (lcsF (G ⧸ N)) (QuotientGroup.mk' N)
    (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m
  (LinearEquiv.ofBijective ((lowerCentralNormalIdealPiece N m).liftQ φ
      (ker_gradedPieceMap_mk' N m).ge)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ (ker_gradedPieceMap_mk' N m).symm),
      fun v ↦ by obtain ⟨u, rfl⟩ := surjective_gradedPieceMap_mk' N m v
                 exact ⟨Submodule.Quotient.mk u, rfl⟩⟩).symm

/-- Definitional unfolding of `Group.lowerCentralGradedPieceQuotientEquiv`. -/
theorem lowerCentralGradedPieceQuotientEquiv_def {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (m : ℕ)
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) :
    (lowerCentralGradedPieceQuotientEquiv N m).symm (Submodule.Quotient.mk u) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedPieceMap
        (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
        (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m u := by
  rw [lowerCentralGradedPieceQuotientEquiv]; rfl

/-- Evaluation of `(Group.lowerCentralGradedPieceQuotientEquiv N m).symm` on `Quotient.mk u`. -/
@[simp, grind =] theorem lowerCentralGradedPieceQuotientEquiv_symm_mk {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (m : ℕ)
    (u : (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) :
    (lowerCentralGradedPieceQuotientEquiv N m).symm (Submodule.Quotient.mk u) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedPieceMap
        (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
        (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m u :=
  lowerCentralGradedPieceQuotientEquiv_def N m u

/-- Evaluation of `Group.lowerCentralGradedPieceQuotientEquiv N m` on `gradedSymbol`. -/
@[simp, grind =] theorem lowerCentralGradedPieceQuotientEquiv_gradedSymbol {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (m : ℕ) (x : ↥((⊤ : Subgroup G).lowerCentralSeries m)) :
    lowerCentralGradedPieceQuotientEquiv N m ((isStronglyCentralFiltration_lowerCentralSeries
        (G := G ⧸ N)).gradedSymbol m ⟨QuotientGroup.mk (x : G), by
          rw [← Subgroup.map_top_lowerCentralSeries_mk' N m]
          exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.2⟩) =
      Submodule.Quotient.mk
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x) := by
  have hmap := IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol (lcsF G) (lcsF (G ⧸ N))
    (QuotientGroup.mk' N) (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m x
  simp only [QuotientGroup.mk'_apply] at hmap
  rw [← hmap, ← lowerCentralGradedPieceQuotientEquiv_symm_mk N m, LinearEquiv.apply_symm_apply]

/-- Surjectivity of `associatedGradedLieHom` induced by `QuotientGroup.mk' N`. -/
theorem surjective_associatedGradedLieHom_mk' {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    Function.Surjective ((isStronglyCentralFiltration_lowerCentralSeries
      (G := G)).associatedGradedLieHom
      (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N))
      (QuotientGroup.mk' N) (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le)) := by
  intro y
  change y ∈ ((lcsF G).associatedGradedLieHom (lcsF (G ⧸ N)) (QuotientGroup.mk' N) _).range
  induction y using IsStronglyCentralFiltration.induction_on with
  | zero => exact zero_mem _ | add _ _ ha hb => exact add_mem ha hb
  | of m v =>
    obtain ⟨u, rfl⟩ := surjective_gradedPieceMap_mk' N m v; exact ⟨(lcsF G).gradedOf m u, by simp⟩

private noncomputable def quotientLieHom {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    LowerCentralLieRing G →ₗ⁅ℤ⁆ LowerCentralLieRing (G ⧸ N) :=
  let φ := (lcsF G).associatedGradedLieHom (lcsF (G ⧸ N)) (QuotientGroup.mk' N)
    (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le)
  { AddMonoidHom.toIntLinearMap φ.toLinearMap.toAddMonoidHom with
    map_lie' := fun {x y} ↦ φ.map_lie (x := (x : (lcsF G).AssociatedGraded)) (y := y) }

private lemma component_quotientLieHom {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (m : ℕ) (x : LowerCentralLieRing G) :
    component (G ⧸ N) m (quotientLieHom N x) = (lcsF G).gradedPieceMap (lcsF (G ⧸ N))
      (QuotientGroup.mk' N) (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) m
      (component G m x) := by
  let ψ := (lcsF G).gradedPieceMap (lcsF (G ⧸ N)) (QuotientGroup.mk' N)
    (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le)
  induction x using lowerCentralLieRing_induction with
  | zero => simp only [map_zero] | add _ _ ha hb => simp only [map_add, ha, hb]
  | of r u =>
    have hof : quotientLieHom N (lowerCentralLieOf G r u) =
        lowerCentralLieOf (G ⧸ N) r (ψ r u) := by
      have h1 : (lowerCentralLieOf G r u : (lcsF G).AssociatedGraded) = (lcsF G).gradedOf r u :=
        congrArg (fun f ↦ (f u : (lcsF G).AssociatedGraded)) (lowerCentralLieOf_def G r)
      have h2 : (lowerCentralLieOf (G ⧸ N) r (ψ r u) : (lcsF (G ⧸ N)).AssociatedGraded) =
          (lcsF (G ⧸ N)).gradedOf r (ψ r u) := congrArg
        (fun f ↦ (f (ψ r u) : (lcsF (G ⧸ N)).AssociatedGraded)) (lowerCentralLieOf_def (G ⧸ N) r)
      change ((lcsF G).associatedGradedLieHom (lcsF (G ⧸ N)) (QuotientGroup.mk' N) _
        (lowerCentralLieOf G r u : (lcsF G).AssociatedGraded) : LowerCentralLieRing (G ⧸ N)) = _
      rw [h1, (lcsF G).associatedGradedLieHom_gradedOf, ← h2]
    rw [hof]; by_cases hrm : r = m
    · subst hrm; rw [component_lowerCentralLieOf, component_lowerCentralLieOf]
    · simp only [component_lowerCentralLieOf_ne hrm, map_zero]

/-- Kernel characterization of `associatedGradedLieHom` induced by `QuotientGroup.mk' N`. -/
theorem associatedGradedLieHom_mk'_eq_zero_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (x : LowerCentralLieRing G) :
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).associatedGradedLieHom
        (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
        (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) x =
      (0 : (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)).AssociatedGraded) ↔
      x ∈ lowerCentralNormalIdeal N := by
  change quotientLieHom N x = 0 ↔ x ∈ lowerCentralNormalIdeal N
  rw [mem_lowerCentralNormalIdeal_iff]; constructor
  · intro hx m; have hm : component (G ⧸ N) m (quotientLieHom N x) = 0 := by rw [hx, map_zero]
    rw [component_quotientLieHom, ← LinearMap.mem_ker, ker_gradedPieceMap_mk'] at hm; exact hm
  · intro hx; apply DirectSum.ext_component ℤ; intro m
    have hm : component G m x ∈ lowerCentralNormalIdealPiece N m := hx m
    rw [← ker_gradedPieceMap_mk' N m, LinearMap.mem_ker, ← component_quotientLieHom] at hm
    exact hm.trans (map_zero (DirectSum.component ℤ ℕ (lcsF (G ⧸ N)).GradedPiece m)).symm

private noncomputable def lieEquivOfSurjKer {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (I : LieIdeal R L₁) (hsurj : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ x ∈ I) : L₂ ≃ₗ⁅R⁆ L₁ ⧸ I :=
  let g : (L₁ ⧸ I) →ₗ⁅R⁆ L₂ :=
    { toLinearMap := I.toSubmodule.liftQ f.toLinearMap fun x hx ↦ by
        rw [LinearMap.mem_ker, LieHom.coe_toLinearMap]; exact (hker x).mpr hx
      map_lie' := fun {a b} ↦ by
        induction a using Submodule.Quotient.induction_on with | _ x
        induction b using Submodule.Quotient.induction_on with | _ y
        rw [← LieSubmodule.Quotient.mk_bracket]
        exact (LieHom.map_lie f x y).symm ▸ rfl }
  (LieEquiv.ofBijective g ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ (by
      ext x; rw [LinearMap.mem_ker, LieHom.coe_toLinearMap]; exact (hker x).symm)), fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y; exact ⟨LieSubmodule.Quotient.mk x, rfl⟩⟩).symm

private lemma lieEquivOfSurjKer_symm_mk {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ⁅R⁆ L₂)
    (I : LieIdeal R L₁) (hsurj : Function.Surjective f) (hker : ∀ x, f x = 0 ↔ x ∈ I) (x : L₁) :
    (lieEquivOfSurjKer f I hsurj hker).symm (LieSubmodule.Quotient.mk x) = f x := by
  rw [lieEquivOfSurjKer, LieEquiv.symm_symm]; rfl

/-- **Lazard's Quotient Lie Ring Isomorphism** for `LowerCentralLieRing (G ⧸ N)`. -/
noncomputable def lowerCentralLieRingQuotientEquiv {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    LowerCentralLieRing (G ⧸ N) ≃ₗ⁅ℤ⁆ LowerCentralLieRing G ⧸ lowerCentralNormalIdeal N :=
  lieEquivOfSurjKer (quotientLieHom N) (lowerCentralNormalIdeal N)
    (surjective_associatedGradedLieHom_mk' N) (fun x ↦ associatedGradedLieHom_mk'_eq_zero_iff N x)

/-- Definitional unfolding of `Group.lowerCentralLieRingQuotientEquiv`. -/
theorem lowerCentralLieRingQuotientEquiv_def {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (x : LowerCentralLieRing G) :
    (lowerCentralLieRingQuotientEquiv N).symm (LieSubmodule.Quotient.mk x) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).associatedGradedLieHom
        (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
        (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) x := by
  rw [lowerCentralLieRingQuotientEquiv]; exact lieEquivOfSurjKer_symm_mk _ _ _ _ x

/-- Evaluation of `(Group.lowerCentralLieRingQuotientEquiv N).symm` on `Quotient.mk x`. -/
@[simp, grind =] theorem lowerCentralLieRingQuotientEquiv_symm_mk {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (x : LowerCentralLieRing G) :
    (lowerCentralLieRingQuotientEquiv N).symm (LieSubmodule.Quotient.mk x) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).associatedGradedLieHom
        (isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)) (QuotientGroup.mk' N)
        (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le) x :=
  lowerCentralLieRingQuotientEquiv_def N x

/-- Evaluation of `Group.lowerCentralLieRingQuotientEquiv N` on `lowerCentralLieOf`. -/
@[simp, grind =] theorem lowerCentralLieRingQuotientEquiv_lowerCentralLieOf {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (m : ℕ) (x : ↥((⊤ : Subgroup G).lowerCentralSeries m)) :
    lowerCentralLieRingQuotientEquiv N (lowerCentralLieOf (G ⧸ N) m
      ((isStronglyCentralFiltration_lowerCentralSeries (G := G ⧸ N)).gradedSymbol m
        ⟨QuotientGroup.mk (x : G), by
          rw [← Subgroup.map_top_lowerCentralSeries_mk' N m]
          exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.2⟩)) =
      LieSubmodule.Quotient.mk (lowerCentralLieOf G m
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m x)) := by
  have hsym : (lowerCentralLieRingQuotientEquiv N).symm
      (LieSubmodule.Quotient.mk (lowerCentralLieOf G m ((lcsF G).gradedSymbol m x))) =
      lowerCentralLieOf (G ⧸ N) m ((lcsF (G ⧸ N)).gradedSymbol m ⟨QuotientGroup.mk (x : G), by
        rw [← Subgroup.map_top_lowerCentralSeries_mk' N m]
        exact Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.2⟩) := by
    rw [lowerCentralLieRingQuotientEquiv_symm_mk, lowerCentralLieOf_def, lowerCentralLieOf_def]
    exact ((lcsF G).associatedGradedLieHom_gradedSymbol _ _ _ m x).trans
      (by simp only [QuotientGroup.mk'_apply]; rfl)
  rw [← hsym, LieEquiv.apply_symm_apply]

end Group

namespace FreeGroup

/-- **Free-Lie quotient presentation** for `LowerCentralLieRing (FreeGroup X ⧸ N)`. -/
noncomputable def lowerCentralLieRingQuotientEquiv {X : Type*} (N : Subgroup (FreeGroup X))
    [N.Normal] :
    Group.LowerCentralLieRing (FreeGroup X ⧸ N) ≃ₗ⁅ℤ⁆ FreeLieAlgebra ℤ X ⧸
      (Group.lowerCentralNormalIdeal N).comap (lowerCentralLieRingEquiv X).symm.toLieHom :=
  Group.lieEquivOfSurjKer
    ((Group.quotientLieHom N).comp (lowerCentralLieRingEquiv X).symm.toLieHom)
    ((Group.lowerCentralNormalIdeal N).comap (lowerCentralLieRingEquiv X).symm.toLieHom)
    (fun y ↦ by obtain ⟨w, rfl⟩ := Group.surjective_associatedGradedLieHom_mk' N y
                obtain ⟨z, rfl⟩ := (lowerCentralLieRingEquiv X).symm.surjective w; exact ⟨z, rfl⟩)
    fun z ↦ Group.associatedGradedLieHom_mk'_eq_zero_iff N ((lowerCentralLieRingEquiv X).symm z)

/-- Definitional unfolding of `FreeGroup.lowerCentralLieRingQuotientEquiv`. -/
theorem lowerCentralLieRingQuotientEquiv_def {X : Type*} (N : Subgroup (FreeGroup X))
    [N.Normal] (z : FreeLieAlgebra ℤ X) :
    (lowerCentralLieRingQuotientEquiv N).symm (LieSubmodule.Quotient.mk z) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).associatedGradedLieHom
        (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X ⧸ N))
        (QuotientGroup.mk' N) (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le)
        ((lowerCentralLieRingEquiv X).symm z) := by
  rw [lowerCentralLieRingQuotientEquiv]; exact Group.lieEquivOfSurjKer_symm_mk _ _ _ _ z

/-- Evaluation of `(FreeGroup.lowerCentralLieRingQuotientEquiv N).symm` on `Quotient.mk z`. -/
@[simp, grind =] theorem lowerCentralLieRingQuotientEquiv_symm_mk {X : Type*}
    (N : Subgroup (FreeGroup X)) [N.Normal] (z : FreeLieAlgebra ℤ X) :
    (lowerCentralLieRingQuotientEquiv N).symm (LieSubmodule.Quotient.mk z) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X)).associatedGradedLieHom
        (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup X ⧸ N))
        (QuotientGroup.mk' N) (fun k ↦ (Subgroup.map_top_lowerCentralSeries_mk' N k).le)
        ((lowerCentralLieRingEquiv X).symm z) :=
  lowerCentralLieRingQuotientEquiv_def N z

end FreeGroup

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `FreeGroup (Fin 2)` -/

namespace FreeGroup

private lemma freeLieAlgebra_fin_two_zero_ne : FreeLieAlgebra.of ℤ (0 : Fin 2) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun z ↦ (FreeLieAlgebra.toMonoidAlgebra ℤ z).coeff (FreeMonoid.of 0)) h0
  simp [FreeLieAlgebra.toMonoidAlgebra_of] at hc

private lemma freeLieAlgebra_fin_two_bracket_ne :
    ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun z ↦ (FreeLieAlgebra.toMonoidAlgebra ℤ z).coeff
    (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h0
  rw [FreeLieAlgebra.toMonoidAlgebra_lie, FreeLieAlgebra.toMonoidAlgebra_of,
    FreeLieAlgebra.toMonoidAlgebra_of, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at hc
  have hne : FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0 ≠ FreeMonoid.of 0 * FreeMonoid.of 1 :=
    fun h ↦ by have := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.head?) h; simp at this
  simp [hne] at hc

private lemma fin_two_comm_mem : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ ∈
    lcs (FreeGroup (Fin 2)) 1 :=
  Subgroup.commutatorElement_mem_lowerCentralSeries (a := 0) (b := 0) (by simp) (by simp)

/-- `Group.LowerCentralLieRing (FreeGroup (Fin 2))` is nontrivial. -/
instance instNontrivialLowerCentralLieRingFinTwo :
    Nontrivial (Group.LowerCentralLieRing (FreeGroup (Fin 2))) :=
  ⟨⟨(lowerCentralLieRingEquiv (Fin 2)).symm (FreeLieAlgebra.of ℤ 0), 0, fun h ↦
    freeLieAlgebra_fin_two_zero_ne
      ((lowerCentralLieRingEquiv (Fin 2)).symm.injective (h.trans (map_zero _).symm))⟩⟩

/-- In degree `0`, the lower central graded piece of `FreeGroup (Fin 2)` has rank `2`. -/
theorem finrank_lowerCentralGradedPiece_fin_two_zero :
    Module.finrank ℤ ((isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup (Fin 2))).GradedPiece 0) = 2 := by
  let e : {t : FreeMagma (Fin 2) // t.IsNLSW ∧ t.length = 1} ≃ Fin 2 :=
    { toFun := fun ⟨t, _, ht⟩ ↦ match t with
        | .of x => x | .mul u v =>
          False.elim (by have := u.length_pos; have := v.length_pos; simp at ht; omega)
      invFun := fun x ↦ ⟨FreeMagma.of x, FreeMagma.isNLSW_of x, rfl⟩
      left_inv := fun ⟨t, _, ht⟩ ↦ by cases t with | of _ => rfl | mul u v =>
        have := u.length_pos; have := v.length_pos; simp at ht; omega
      right_inv := fun _ ↦ rfl }
  have _ : Fintype {t : FreeMagma (Fin 2) // t.IsNLSW ∧ t.length = 1} := Fintype.ofEquiv _ e.symm
  rw [Module.finrank_eq_card_basis (lowerCentralGradedPieceBasis (Fin 2) 0),
    Fintype.card_congr e, Fintype.card_fin]

/-- In degree `1`, the lower central graded piece of `FreeGroup (Fin 2)` has rank `1`. -/
theorem finrank_lowerCentralGradedPiece_fin_two_one :
    Module.finrank ℤ ((isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup (Fin 2))).GradedPiece 1) = 1 := by
  have h10 : (FreeMagma.of (1 : Fin 2) * FreeMagma.of 0).IsNLSW := by
    rw [FreeMagma.isNLSW_mul_of]
    refine ⟨FreeMonoid.isALSW_mul_of_lt (FreeMonoid.isALSW_of 1) (FreeMonoid.isALSW_of 0) ?_,
      FreeMagma.isNLSW_of 0⟩
    rw [FreeMagma.yield_of, ← mul_one (FreeMonoid.of (0 : Fin 2)),
      ← mul_one (FreeMonoid.of (1 : Fin 2)), FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff]
    exact Or.inl Fin.zero_lt_one
  let e : {t : FreeMagma (Fin 2) // t.IsNLSW ∧ t.length = 2} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨FreeMagma.of 1 * FreeMagma.of 0, h10, rfl⟩
      left_inv := fun ⟨t, ht1, ht2⟩ ↦ by
        rcases t with _ | ⟨u, v⟩; · simp [FreeMagma.length] at ht2
        rcases u with x | ⟨u₁, u₂⟩
        · rcases v with y | ⟨v₁, v₂⟩
          · have hlt := ht1.right_lt_left
            rw [FreeMagma.yield_of, FreeMagma.yield_of, ← mul_one (FreeMonoid.of y),
              ← mul_one (FreeMonoid.of x), FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff] at hlt
            have hxy : y < x := by simpa using hlt
            rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
            have hxy' : y < x := Fin.mk_lt_mk.mp hxy
            obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 0 := by omega
            rfl
          · have := v₁.length_pos; have := v₂.length_pos; simp at ht2; omega
        · have := u₁.length_pos; have := u₂.length_pos; have := v.length_pos; simp at ht2; omega
      right_inv := fun _ ↦ rfl }
  have _ : Fintype {t : FreeMagma (Fin 2) // t.IsNLSW ∧ t.length = 2} := Fintype.ofEquiv _ e.symm
  rw [Module.finrank_eq_card_basis (lowerCentralGradedPieceBasis (Fin 2) 1),
    Fintype.card_congr e, Fintype.card_unique]

/-- Concrete `[Nontrivial]` non-vacuity witness on `FreeGroup (Fin 2)`. -/
theorem lowerCentralLieRing_fin_two_witness :
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin 2))
    FreeLieAlgebra.of ℤ (0 : Fin 2) ≠ 0 ∧
      ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ ≠ 0 ∧
      Group.lowerCentralLieOf (FreeGroup (Fin 2)) 0
        (hF.gradedSymbol 0 ⟨FreeGroup.of 0, by simp⟩) ≠ 0 ∧
      Group.lowerCentralLieOf (FreeGroup (Fin 2)) 1
        (hF.gradedSymbol 1 ⟨⁅FreeGroup.of 0, FreeGroup.of 1⁆,
          Subgroup.commutatorElement_mem_lowerCentralSeries (a := 0) (b := 0)
            (by simp) (by simp)⟩) ≠ 0 ∧
      Nontrivial (hF.GradedPiece 0) ∧ Nontrivial (hF.GradedPiece 1) ∧
      Module.finrank ℤ (hF.GradedPiece 0) = 2 ∧
      Module.finrank ℤ (hF.GradedPiece 1) = 1 := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin 2))
  have hof0 := freeLieAlgebra_fin_two_zero_ne; have hbr := freeLieAlgebra_fin_two_bracket_ne
  have hsym0 : Group.lowerCentralLieOf (FreeGroup (Fin 2)) 0
      (hF.gradedSymbol 0 ⟨FreeGroup.of 0, by simp⟩) ≠ 0 := fun h0 ↦ by
    have h0' : (lowerCentralLieRingEquiv (Fin 2)).symm (FreeLieAlgebra.of ℤ 0) =
        (lowerCentralLieRingEquiv (Fin 2)).symm 0 := by
      rw [lowerCentralLieRingEquiv_symm_of, h0, map_zero]
    exact hof0 ((lowerCentralLieRingEquiv (Fin 2)).symm.injective h0')
  have hsym1 : Group.lowerCentralLieOf (FreeGroup (Fin 2)) 1
      (hF.gradedSymbol 1 ⟨⁅FreeGroup.of 0, FreeGroup.of 1⁆, fin_two_comm_mem⟩) ≠ 0 := fun h0 ↦ by
    have h1' : (lowerCentralLieRingEquiv (Fin 2)).symm
        ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ 1⁆ =
        (lowerCentralLieRingEquiv (Fin 2)).symm 0 := by
      rw [LieEquiv.map_lie, lowerCentralLieRingEquiv_symm_of, lowerCentralLieRingEquiv_symm_of,
        Group.lowerCentralLieOf_lie, h0, map_zero]
    exact hbr ((lowerCentralLieRingEquiv (Fin 2)).symm.injective h1')
  exact ⟨hof0, hbr, hsym0, hsym1,
    ⟨⟨hF.gradedSymbol 0 ⟨FreeGroup.of 0, by simp⟩, 0, fun h ↦ hsym0 (by rw [h, map_zero])⟩⟩,
    ⟨⟨hF.gradedSymbol 1 ⟨⁅FreeGroup.of 0, FreeGroup.of 1⁆, fin_two_comm_mem⟩, 0,
      fun h ↦ hsym1 (by rw [h, map_zero])⟩⟩,
    finrank_lowerCentralGradedPiece_fin_two_zero, finrank_lowerCentralGradedPiece_fin_two_one⟩

end FreeGroup
