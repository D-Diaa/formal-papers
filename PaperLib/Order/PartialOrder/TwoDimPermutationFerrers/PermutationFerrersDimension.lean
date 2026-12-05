module

public import PaperLib.Order.Dimension.Product
public import PaperLib.Order.Interval.Biorder
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Comparable
public import Mathlib.Order.Completion
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Zorn
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Dimensional Posets, Permutation Posets, Planar Lattices, and Riguet–Cogis Ferrers Dimension

Unifies the four characterizations of order dimension at most two with Riguet–Cogis Ferrers theory:
1. **Conjugate comparability**: `IsConjugateComparable`, `orderDimTwo_iff_conjugateComparability`.
2. **Permutation posets**: `PermutationPoset`, `permutationPoset_twoRealizer_inversion`,
   `posetDim_le_two_iff_exists_orderIso_permutationPoset`.
3. **Dedekind–MacNeille completion invariance**: `orderDim_dedekindCut_eq`,
   `posetDim_dedekindCut_eq` (`finite_concept_of_finite_left`, `finite_concept_of_finite_right`).
4. **Planar bounded lattices (Baker–Fishburn–Roberts) & TFAE**: `PlanarHasseDiagram`,
   `IsPlanarHasseOrder`, `posetDim_le_two_iff_isPlanarOrder`, `posetDim_le_two_tfae`.
5. **Riguet Ferrers relations & Cogis's identity**: `IsFerrersRealizer`, `biorderDim`,
   `finiteBiorderDim`, `isBiorder_iff_exists_linearThreshold`, `isBiorder_iff_exists_staircase`,
   `riguetFerrersRelation_biorderDim_eq`, `biorderDim_le_eq_orderDim`.
6. **Witnesses**: `Fin 2 × Fin 2`, `PermutationPoset (Equiv.swap 0 1)`, `StandardExample 3`,
   `(· ≠ ·)` on `Fin 3`. All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Order.FerrersEtaAlphaSucc

open _root_.Order

universe u v w

/-! ### 1. Conjugate Comparability and Dushnik–Miller Dimension Two -/

section ConjugateComparability

/-- A preorder $P$ is *conjugate-comparable* if its incomparability relation admits a transitive
orientation $R$ (a strict partial order with $x \parallel y \iff R(x, y) \vee R(y, x)$). -/
def IsConjugateComparable (P : Type*) [Preorder P] : Prop :=
  ∃ R : P → P → Prop, IsStrictOrder P R ∧ ∀ x y : P, IncompRel (· ≤ ·) x y ↔ R x y ∨ R y x

/-- Definitional unfolding of `IsConjugateComparable`. -/
theorem isConjugateComparable_def (P : Type*) [Preorder P] :
    IsConjugateComparable P =
      ∃ R : P → P → Prop, IsStrictOrder P R ∧ ∀ x y : P, IncompRel (· ≤ ·) x y ↔ R x y ∨ R y x :=
  propext Iff.rfl

/-- Characterization of `IsConjugateComparable`. -/
@[grind =] theorem isConjugateComparable_iff {P : Type*} [Preorder P] :
    IsConjugateComparable P ↔
      ∃ R : P → P → Prop, IsStrictOrder P R ∧ ∀ x y : P, IncompRel (· ≤ ·) x y ↔ R x y ∨ R y x :=
  Iff.rfl

/-- Every subsingleton preorder is conjugate-comparable. -/
theorem isConjugateComparable_of_subsingleton (P : Type*) [Preorder P] [Subsingleton P] :
    IsConjugateComparable P :=
  ⟨fun _ _ ↦ False, { irrefl := fun _ h ↦ h, trans := fun _ _ _ h _ ↦ h }, fun x y ↦ by
    rw [Subsingleton.elim x y]
    exact ⟨fun h ↦ (h.1 le_rfl).elim, fun h ↦ h.elim False.elim False.elim⟩⟩

/-- Every total preorder is conjugate-comparable. -/
theorem isConjugateComparable_of_total (P : Type*) [Preorder P] [Std.Total (· ≤ · : P → P → Prop)] :
    IsConjugateComparable P :=
  ⟨fun _ _ ↦ False, { irrefl := fun _ h ↦ h, trans := fun _ _ _ h _ ↦ h },
    fun x y ↦ ⟨fun h ↦ (not_incompRel_of_total x y h).elim, fun h ↦ h.elim False.elim False.elim⟩⟩

/-- Pulling back along an order embedding preserves `IsConjugateComparable`. -/
theorem IsConjugateComparable.comap_orderEmbedding {P Q : Type*} [Preorder P] [Preorder Q]
    (f : P ↪o Q) (hQ : IsConjugateComparable Q) : IsConjugateComparable P := by
  obtain ⟨R, hR, hor⟩ := hQ
  refine ⟨fun x y ↦ R (f x) (f y),
    { irrefl := fun x h ↦ hR.irrefl (f x) h, trans := fun x y z h₁ h₂ ↦ hR.trans _ _ _ h₁ h₂ },
    fun x y ↦ (by simp only [IncompRel, f.le_iff_le] :
      IncompRel (· ≤ ·) x y ↔ IncompRel (· ≤ ·) (f x) (f y)).trans (hor (f x) (f y))⟩

/-- Order-isomorphic preorders are simultaneously conjugate-comparable. -/
theorem isConjugateComparable_orderIso_iff {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    IsConjugateComparable P ↔ IsConjugateComparable Q :=
  ⟨fun hP ↦ hP.comap_orderEmbedding e.symm.toOrderEmbedding,
    fun hQ ↦ hQ.comap_orderEmbedding e.toOrderEmbedding⟩

/-- Passing to the order dual preserves `IsConjugateComparable`. -/
@[simp] theorem isConjugateComparable_orderDual_iff (P : Type u) [Preorder P] :
    IsConjugateComparable Pᵒᵈ ↔ IsConjugateComparable P := by
  have haux : ∀ {Q : Type u} [Preorder Q], IsConjugateComparable Q → IsConjugateComparable Qᵒᵈ := by
    intro Q _ ⟨R, hR, hor⟩
    exact ⟨fun x y : Qᵒᵈ ↦ R (OrderDual.ofDual x) (OrderDual.ofDual y),
      { irrefl := fun x h ↦ hR.irrefl (OrderDual.ofDual x) h
        trans := fun _ _ _ h₁ h₂ ↦ hR.trans _ _ _ h₁ h₂ }, fun x y ↦
      (by simp only [IncompRel]; exact and_comm : IncompRel (· ≤ ·) x y ↔
        IncompRel (· ≤ ·) (OrderDual.ofDual x) (OrderDual.ofDual y)).trans
        (hor (OrderDual.ofDual x) (OrderDual.ofDual y))⟩
  exact ⟨fun h ↦ (isConjugateComparable_orderIso_iff (OrderIso.dualDual P)).mp (haux h), haux⟩

private lemma isLinearOrder_le_or_strict {P : Type*} [PartialOrder P] {R : P → P → Prop}
    (hR : IsStrictOrder P R) (hor : ∀ x y : P, IncompRel (· ≤ ·) x y ↔ R x y ∨ R y x) :
    IsLinearOrder P (fun x y ↦ x ≤ y ∨ R x y) := by
  have hincomp : ∀ {x y : P}, R x y → IncompRel (· ≤ ·) x y := fun h ↦ (hor _ _).mpr (Or.inl h)
  exact
    { refl := fun _ ↦ Or.inl le_rfl
      trans := fun x y z hxy hyz ↦ hxy.elim
        (fun hxy ↦ hyz.elim (fun hyz ↦ Or.inl (hxy.trans hyz)) fun hyz ↦
          (lt_or_eq_or_gt_or_incompRel x z).elim (fun h ↦ Or.inl h.le) fun h ↦ h.elim
            (fun e ↦ Or.inl e.le) fun h ↦ h.elim
              (fun hgt ↦ absurd (hgt.le.trans hxy) (hincomp hyz).not_ge)
              fun hxz ↦ ((hor x z).mp hxz).elim Or.inr fun hR' ↦
                absurd hxy (hincomp (hR.trans y z x hyz hR')).not_ge)
        fun hxy ↦ hyz.elim (fun hyz ↦
          (lt_or_eq_or_gt_or_incompRel x z).elim (fun h ↦ Or.inl h.le) fun h ↦ h.elim
            (fun e ↦ Or.inl e.le) fun h ↦ h.elim
              (fun hgt ↦ absurd (hyz.trans hgt.le) (hincomp hxy).not_ge)
              fun hxz ↦ ((hor x z).mp hxz).elim Or.inr fun hR' ↦
                absurd hyz (hincomp (hR.trans z x y hR' hxy)).not_ge)
          fun hyz ↦ Or.inr (hR.trans x y z hxy hyz)
      antisymm := fun x y hxy hyx ↦ hxy.elim
        (fun hxy ↦ hyx.elim (le_antisymm hxy) fun hyx ↦ absurd hxy (hincomp hyx).not_ge)
        fun hxy ↦ hyx.elim (fun hyx ↦ absurd hyx (hincomp hxy).not_ge)
          fun hyx ↦ (hR.irrefl x (hR.trans x y x hxy hyx)).elim
      total := fun x y ↦ (lt_or_eq_or_gt_or_incompRel x y).elim (fun h ↦ Or.inl (Or.inl h.le))
        fun h ↦ h.elim (fun e ↦ Or.inl (Or.inl e.le)) fun h ↦ h.elim
          (fun hgt ↦ Or.inr (Or.inl hgt.le))
          fun hxy ↦ ((hor x y).mp hxy).elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦ Or.inr (Or.inr h) }

/-- **Dushnik–Miller conjugate comparability theorem** (arbitrary partial orders):
`orderDim P ≤ 2` if and only if `P` is conjugate-comparable. -/
theorem orderDimTwo_iff_conjugateComparability {P : Type*} [PartialOrder P] :
    orderDim P ≤ 2 ↔ IsConjugateComparable P := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, orderDim_le_coe_iff_exists_isRealizer]
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨R, hR, hor⟩ ↦ ?_⟩
  · let R : P → P → Prop := fun x y ↦ (L 0 x y ∧ ¬ L 0 y x) ∧ (L 1 y x ∧ ¬ L 1 x y)
    refine ⟨R, { irrefl := fun _ h ↦ h.1.2 h.1.1, trans := fun x y z hxy hyz ↦
      ⟨⟨(hL.isLinearOrder 0).trans x y z hxy.1.1 hyz.1.1,
          fun hzx ↦ hxy.1.2 ((hL.isLinearOrder 0).trans y z x hyz.1.1 hzx)⟩,
        ⟨(hL.isLinearOrder 1).trans z y x hyz.2.1 hxy.2.1,
          fun hxz ↦ hyz.2.2 ((hL.isLinearOrder 1).trans y x z hxy.2.1 hxz)⟩⟩ },
      fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy.elim
        (fun ⟨⟨_, h0⟩, ⟨_, h1⟩⟩ ↦ ⟨fun h ↦ h1 (hL.le_of_le 1 h), fun h ↦ h0 (hL.le_of_le 0 h)⟩)
        fun ⟨⟨_, h0⟩, ⟨_, h1⟩⟩ ↦ ⟨fun h ↦ h0 (hL.le_of_le 0 h), fun h ↦ h1 (hL.le_of_le 1 h)⟩⟩⟩
    have hn1 : ¬ (L 0 x y ∧ L 1 x y) := fun h ↦ hxy.not_le
      (hL.le_iff.mpr fun i ↦ by fin_cases i; exacts [h.1, h.2])
    have hn2 : ¬ (L 0 y x ∧ L 1 y x) := fun h ↦ hxy.not_ge
      (hL.le_iff.mpr fun i ↦ by fin_cases i; exacts [h.1, h.2])
    exact ((hL.isLinearOrder 0).total x y).elim
      (fun h0xy ↦ have h1n := fun h1 ↦ hn1 ⟨h0xy, h1⟩
        have h1yx := ((hL.isLinearOrder 1).total x y).resolve_left h1n
        Or.inl ⟨⟨h0xy, fun h0 ↦ hn2 ⟨h0, h1yx⟩⟩, ⟨h1yx, h1n⟩⟩)
      fun h0yx ↦ have h1n := fun h1 ↦ hn2 ⟨h0yx, h1⟩
        have h1xy := ((hL.isLinearOrder 1).total y x).resolve_left h1n
        Or.inr ⟨⟨h0yx, fun h0 ↦ hn1 ⟨h0, h1xy⟩⟩, ⟨h1xy, h1n⟩⟩
  · have hL0 := isLinearOrder_le_or_strict hR hor
    have hL1 := isLinearOrder_le_or_strict (R := flip R)
      { irrefl := fun x h ↦ hR.irrefl x h, trans := fun x y z h₁ h₂ ↦ hR.trans z y x h₂ h₁ }
      fun x y ↦ (hor x y).trans or_comm
    let L : Fin 2 → P → P → Prop := fun k x y ↦ match k with
      | ⟨0, _⟩ => x ≤ y ∨ R x y | ⟨1, _⟩ => x ≤ y ∨ R y x
    exact ⟨L, IsRealizer.of_forall_isLinearOrder (fun k ↦ by fin_cases k; exacts [hL0, hL1])
      fun x y ↦ ⟨fun hxy k ↦ by fin_cases k <;> exact Or.inl hxy, fun hall ↦
        (hall 0).elim id fun h0R ↦ (hall 1).elim id fun h1R ↦
          (hR.irrefl x (hR.trans x y x h0R h1R)).elim⟩⟩

/-- **Dushnik–Miller conjugate comparability theorem** (finite partial orders). -/
theorem posetDimTwo_iff_conjugateComparability {P : Type*} [PartialOrder P] [Finite P] :
    posetDim P ≤ 2 ↔ IsConjugateComparable P := by
  rw [← Nat.cast_le (α := ℕ∞), show ((2 : ℕ) : ℕ∞) = 2 from rfl, coe_posetDim_eq_orderDim]
  exact orderDimTwo_iff_conjugateComparability

end ConjugateComparability

/-! ### 2. Permutation Posets and Inversion Characterization -/

section PermutationPosets

/-- The **permutation poset** $P(\pi)$ on `Fin n` ordered by
$i \le_\pi j \iff i \le j \wedge \pi(i) \le \pi(j)$. -/
@[ext] structure PermutationPoset {n : ℕ} (_π : Equiv.Perm (Fin n)) where
  /-- Construct an element from an index in `Fin n`. -/
  of ::
  /-- Underlying index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

namespace PermutationPoset
variable {n : ℕ} {π : Equiv.Perm (Fin n)}

@[simp] theorem val_of (i : Fin n) : (of i : PermutationPoset π).val = i := rfl

@[simp, grind =] theorem of_val (x : PermutationPoset π) : of x.val = x := rfl

/-- Canonical bijection between `PermutationPoset π` and `Fin n`. -/
@[expose] def equivFin (π : Equiv.Perm (Fin n)) : PermutationPoset π ≃ Fin n :=
  ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivFin_apply (x : PermutationPoset π) : equivFin π x = x.val := rfl

@[simp, grind =] theorem equivFin_symm_apply (i : Fin n) : (equivFin π).symm i = of i := rfl

/-- Finiteness of `PermutationPoset π`. -/
instance instFintype (π : Equiv.Perm (Fin n)) : Fintype (PermutationPoset π) :=
  Fintype.ofEquiv (Fin n) (equivFin π).symm

/-- Cardinality of `PermutationPoset π`. -/
@[simp] theorem card (π : Equiv.Perm (Fin n)) : Fintype.card (PermutationPoset π) = n := by
  simp [Fintype.ofEquiv_card (equivFin π).symm]

/-- `Nat.card` of `PermutationPoset π`. -/
theorem natCard (π : Equiv.Perm (Fin n)) : Nat.card (PermutationPoset π) = n := by
  rw [Nat.card_eq_fintype_card, card]

/-- Partial order on `PermutationPoset π`. -/
instance instPartialOrder (π : Equiv.Perm (Fin n)) : PartialOrder (PermutationPoset π) where
  le x y := x.val ≤ y.val ∧ π x.val ≤ π y.val
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := PermutationPoset.ext (le_antisymm h₁.1 h₂.1)

/-- Order characterization on `PermutationPoset π`. -/
@[simp, grind =] theorem le_iff (π : Equiv.Perm (Fin n)) {x y : PermutationPoset π} :
    x ≤ y ↔ x.val ≤ y.val ∧ π x.val ≤ π y.val := Iff.rfl

/-- Decidable `≤` on `PermutationPoset π`. -/
instance instDecidableLE (π : Equiv.Perm (Fin n)) :
    DecidableRel ((· ≤ ·) : PermutationPoset π → PermutationPoset π → Prop) :=
  fun x y ↦ decidable_of_iff (x.val ≤ y.val ∧ π x.val ≤ π y.val) (le_iff π).symm

/-- Strict order characterization on `PermutationPoset π`. -/
@[simp, grind =] theorem lt_iff (π : Equiv.Perm (Fin n)) {x y : PermutationPoset π} :
    x < y ↔ x.val < y.val ∧ π x.val < π y.val := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hyx⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.le, h₂.le⟩, fun h ↦ h₁.not_ge h.1⟩⟩
  have hne : x.val ≠ y.val := fun heq ↦ hyx ⟨heq.ge, heq ▸ le_rfl⟩
  exact ⟨lt_of_le_of_ne h₁ hne, lt_of_le_of_ne h₂ (π.injective.ne hne)⟩

/-- Decidable `<` on `PermutationPoset π`. -/
instance instDecidableLT (π : Equiv.Perm (Fin n)) :
    DecidableRel ((· < ·) : PermutationPoset π → PermutationPoset π → Prop) :=
  fun x y ↦ decidable_of_iff (x.val < y.val ∧ π x.val < π y.val) (lt_iff π).symm

/-- **Inversion characterization of incomparability** in `PermutationPoset π`. -/
theorem incompRel_iff (π : Equiv.Perm (Fin n)) (x y : PermutationPoset π) :
    IncompRel (· ≤ ·) x y ↔
      (x.val < y.val ∧ π y.val < π x.val) ∨ (y.val < x.val ∧ π x.val < π y.val) := by
  rw [IncompRel, le_iff, le_iff]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ (lt_or_gt_of_ne fun e ↦ hxy ⟨e.le, e ▸ le_rfl⟩).elim
      (fun h ↦ Or.inl ⟨h, lt_of_not_ge fun hle ↦ hxy ⟨h.le, hle⟩⟩)
      fun h ↦ Or.inr ⟨h, lt_of_not_ge fun hle ↦ hyx ⟨h.le, hle⟩⟩,
    fun h ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ ⟨fun h ↦ h₂.not_ge h.2, fun h ↦ h₁.not_ge h.1⟩)
      fun ⟨h₁, h₂⟩ ↦ ⟨fun h ↦ h₁.not_ge h.1, fun h ↦ h₂.not_ge h.2⟩⟩

/-- Comparison in `PermutationPoset π` when $x.\mathrm{val} \le y.\mathrm{val}$. -/
theorem le_iff_perm_le_of_val_le (π : Equiv.Perm (Fin n)) {x y : PermutationPoset π}
    (hxy : x.val ≤ y.val) : x ≤ y ↔ π x.val ≤ π y.val := by rw [le_iff, and_iff_right hxy]
end PermutationPoset

/-- **Canonical two-realizer and inversion theorem** for `PermutationPoset π`. -/
theorem permutationPoset_twoRealizer_inversion {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsRealizer (fun (k : Fin 2) (x y : PermutationPoset π) ↦
        if k = 0 then x.val ≤ y.val else π x.val ≤ π y.val) ∧
      ∀ x y : PermutationPoset π, IncompRel (· ≤ ·) x y ↔
        (x.val < y.val ∧ π y.val < π x.val) ∨ (y.val < x.val ∧ π x.val < π y.val) := by
  refine ⟨IsRealizer.of_forall_isLinearOrder (fun k ↦ ?_)
    (fun _ _ ↦ by rw [PermutationPoset.le_iff, Fin.forall_fin_two]; simp),
    fun x y ↦ PermutationPoset.incompRel_iff π x y⟩
  fin_cases k
  · exact
      { refl := fun _ ↦ le_rfl, trans := fun _ _ _ ↦ le_trans
        antisymm := fun _ _ h₁ h₂ ↦ PermutationPoset.ext (le_antisymm h₁ h₂)
        total := fun a b ↦ le_total a.val b.val }
  · exact
      { refl := fun _ ↦ le_rfl, trans := fun _ _ _ ↦ le_trans
        antisymm := fun _ _ h₁ h₂ ↦ PermutationPoset.ext (π.injective (le_antisymm h₁ h₂))
        total := fun a b ↦ le_total (π a.val) (π b.val) }

/-- Every permutation poset has order dimension at most $2$. -/
theorem posetDim_permutationPoset_le_two {n : ℕ} (π : Equiv.Perm (Fin n)) :
    posetDim (PermutationPoset π) ≤ 2 :=
  posetDim_le_iff_exists_isRealizer.mpr ⟨_, (permutationPoset_twoRealizer_inversion π).1⟩

/-- Every permutation poset is conjugate-comparable. -/
theorem isConjugateComparable_permutationPoset {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsConjugateComparable (PermutationPoset π) :=
  posetDimTwo_iff_conjugateComparability.mp (posetDim_permutationPoset_le_two π)

private structure PermChainWrapper {P : Type*} (_r : P → P → Prop) where
  ofVal :: val : P

@[instance_reducible]
private noncomputable def linearOrderPermChainWrapper {P : Type*} {r : P → P → Prop}
    (hr : IsLinearOrder P r) : LinearOrder (PermChainWrapper r) where
  le a b := r a.val b.val
  le_refl a := hr.refl a.val
  le_trans _ _ _ := hr.trans _ _ _
  le_antisymm a b h₁ h₂ := by cases a; cases b; congr; exact hr.antisymm _ _ h₁ h₂
  le_total a b := hr.total a.val b.val
  toDecidableLE := Classical.decRel _

private lemma exists_two_fin_ranks_of_posetDim_le_two {P : Type*} [PartialOrder P] [Finite P]
    (hP : posetDim P ≤ 2) :
    ∃ φ₀ φ₁ : P ≃ Fin (Nat.card P), ∀ a b : P, a ≤ b ↔ φ₀ a ≤ φ₀ b ∧ φ₁ a ≤ φ₁ b := by
  classical
  obtain ⟨L, hL⟩ := posetDim_le_iff_exists_isRealizer.mp hP
  let _ := Fintype.ofFinite P
  have mkRank : ∀ k : Fin 2, ∃ φ : P ≃ Fin (Nat.card P), ∀ a b : P, φ a ≤ φ b ↔ L k a b := by
    intro k
    let Pk := PermChainWrapper (L k)
    let _ : LinearOrder Pk := linearOrderPermChainWrapper (hL.isLinearOrder k)
    let eqk : Pk ≃ P := ⟨PermChainWrapper.val, PermChainWrapper.ofVal, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    let _ : Fintype Pk := Fintype.ofEquiv P eqk.symm
    let isok : Fin (Nat.card P) ≃o Pk := Fintype.orderIsoFinOfCardEq Pk
      (by rw [← Nat.card_eq_fintype_card, Nat.card_congr eqk])
    exact ⟨eqk.symm.trans isok.toEquiv.symm, fun _ _ ↦ isok.symm.le_iff_le⟩
  obtain ⟨φ₀, hφ₀⟩ := mkRank 0; obtain ⟨φ₁, hφ₁⟩ := mkRank 1
  exact ⟨φ₀, φ₁, fun a b ↦ by rw [hφ₀, hφ₁, hL.le_iff, Fin.forall_fin_two]⟩

/-- **Finite two-dimensional poset representation**: $\dim(P) \le 2$ iff $P \simeq_o P(\pi)$ for
some $\pi \in S_{|P|}$. -/
theorem posetDim_le_two_iff_exists_orderIso_permutationPoset {P : Type*} [PartialOrder P]
    [Finite P] :
    posetDim P ≤ 2 ↔ ∃ π : Equiv.Perm (Fin (Nat.card P)), Nonempty (P ≃o PermutationPoset π) := by
  refine ⟨fun hdim ↦ ?_, fun ⟨π, ⟨e⟩⟩ ↦ e.posetDim_eq.trans_le (posetDim_permutationPoset_le_two π)⟩
  obtain ⟨φ₀, φ₁, hle⟩ := exists_two_fin_ranks_of_posetDim_le_two hdim
  let π : Equiv.Perm (Fin (Nat.card P)) := φ₀.symm.trans φ₁
  exact ⟨π, ⟨⟨⟨fun x ↦ ⟨φ₀ x⟩, fun y ↦ φ₀.symm y.val, fun x ↦ φ₀.symm_apply_apply x,
    fun ⟨_⟩ ↦ by simp⟩, fun {x y} ↦ by
      change φ₀ x ≤ φ₀ y ∧ π (φ₀ x) ≤ π (φ₀ y) ↔ x ≤ y
      simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply]; exact (hle x y).symm⟩⟩⟩

end PermutationPosets

/-! ### 3. Dedekind–MacNeille Completion Invariance -/

section DedekindCompletion

/-- Every concept lattice on a finite object type `A` is finite. -/
theorem finite_concept_of_finite_left {A X : Type*} (r : A → X → Prop) [Finite A] :
    Finite (Concept A X r) := Finite.of_injective Concept.extent Concept.extent_injective

/-- Every concept lattice on a finite attribute type `X` is finite. -/
theorem finite_concept_of_finite_right {A X : Type*} (r : A → X → Prop) [Finite X] :
    Finite (Concept A X r) := Finite.of_injective Concept.intent Concept.intent_injective

/-- The Dedekind–MacNeille completion of a finite preorder is finite. -/
theorem finite_dedekindCut (P : Type*) [Preorder P] [Finite P] : Finite (DedekindCut P) :=
  finite_concept_of_finite_left (· ≤ · : P → P → Prop)

/-- Scoped `Finite` instance for concept lattices with a finite object domain. -/
scoped instance instFiniteConcept {A X : Type*} {r : A → X → Prop} [Finite A] :
    Finite (Concept A X r) := finite_concept_of_finite_left r

/-- `DedekindCut P` embeds into a product of $d$ chains iff $P$ does. -/
theorem hasChainProductEmbedding_dedekindCut_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    HasChainProductEmbedding (DedekindCut P) d ↔ HasChainProductEmbedding P d := by
  refine ⟨fun h ↦ DedekindCut.principalEmbedding.hasChainProductEmbedding h, fun ⟨C, _, ⟨f⟩⟩ ↦ ?_⟩
  let g : P ↪o ∀ i : Fin d, DedekindCut (C i) :=
    ⟨⟨fun x i ↦ DedekindCut.principal (f x i), fun _ _ hxy ↦
      f.injective (funext fun i ↦ DedekindCut.principal_inj.mp (congr_fun hxy i))⟩,
      fun {x y} ↦ by
        change (∀ i, DedekindCut.principal (f x i) ≤ DedekindCut.principal (f y i)) ↔ x ≤ y
        simp only [DedekindCut.principal_le_principal]; exact f.le_iff_le⟩
  exact ⟨fun i ↦ DedekindCut (C i), fun _ ↦ inferInstance, ⟨DedekindCut.factorEmbedding g⟩⟩

/-- **Dedekind–MacNeille completion invariance of order dimension**. -/
@[simp] theorem orderDim_dedekindCut_eq (P : Type u) [PartialOrder P] :
    orderDim (DedekindCut P) = orderDim P := by
  refine le_antisymm ?_ DedekindCut.principalEmbedding.orderDim_le
  rcases eq_or_lt_of_le (le_top : orderDim P ≤ ⊤) with htop | hlt
  · rw [htop]; exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hd]
    exact orderDim_le_coe_iff.mpr
      (hasChainProductEmbedding_dedekindCut_iff.mpr (orderDim_le_coe_iff.mp hd.ge))

/-- **Dedekind–MacNeille completion invariance of finite poset dimension**. -/
@[simp] theorem posetDim_dedekindCut_eq (P : Type u) [PartialOrder P] [Finite P]
    [Finite (DedekindCut P)] : posetDim (DedekindCut P) = posetDim P := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_posetDim_eq_orderDim, coe_posetDim_eq_orderDim, orderDim_dedekindCut_eq]

end DedekindCompletion

/-! ### 4. Baker–Fishburn–Roberts Planar Lattice Theorem and Four-Way TFAE -/

section PlanarLattices

/-- A **planar Hasse diagram** of a partial order `P` in `ℝ × ℝ`: injective coordinates `(x, y)`
with `y` strictly increasing along `<`, and continuous covering-edge curves `edgeX h : ℝ → ℝ` on
`[y u, y v]` whose open interiors avoid all vertices and are pairwise disjoint. -/
@[ext] structure PlanarHasseDiagram (P : Type*) [PartialOrder P] where
  /-- Horizontal coordinate of each element. -/
  x : P → ℝ
  /-- Vertical coordinate of each element. -/
  y : P → ℝ
  /-- Distinct elements occupy distinct points in `ℝ × ℝ`. -/
  xy_injective : Function.Injective (fun a ↦ (x a, y a))
  /-- Vertical coordinate is strictly increasing along `<`. -/
  y_strictMono : ∀ {a b : P}, a < b → y a < y b
  /-- Horizontal profile of covering edge `u ⋖ v` parametrized by vertical height `t`. -/
  edgeX : ∀ ⦃u v : P⦄, u ⋖ v → ℝ → ℝ
  /-- Continuity of each covering edge on `[y u, y v]`. -/
  edgeX_continuousOn : ∀ ⦃u v : P⦄ (h : u ⋖ v), ContinuousOn (edgeX h) (Set.Icc (y u) (y v))
  /-- Bottom endpoint condition `edgeX h (y u) = x u`. -/
  edgeX_left : ∀ ⦃u v : P⦄ (h : u ⋖ v), edgeX h (y u) = x u
  /-- Top endpoint condition `edgeX h (y v) = x v`. -/
  edgeX_right : ∀ ⦃u v : P⦄ (h : u ⋖ v), edgeX h (y v) = x v
  /-- No vertex lies in the open interior of any covering edge. -/
  edgeX_avoid_vertex : ∀ ⦃u v : P⦄ (h : u ⋖ v) (w : P),
    y u < y w → y w < y v → x w ≠ edgeX h (y w)
  /-- Distinct covering edges are disjoint on the intersection of their open height intervals. -/
  edgeX_disjoint : ∀ ⦃u v u' v' : P⦄ (h : u ⋖ v) (h' : u' ⋖ v'),
    (u, v) ≠ (u', v') → ∀ t, y u < t → t < y v → y u' < t → t < y v' → edgeX h t ≠ edgeX h' t

namespace PlanarHasseDiagram
variable {P : Type*} [PartialOrder P] (D : PlanarHasseDiagram P)

/-- Monotonicity of the vertical coordinate `D.y`. -/
theorem y_le_y {a b : P} (h : a ≤ b) : D.y a ≤ D.y b :=
  h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (D.y_strictMono hlt).le

/-- Horizontal reflection `x ↦ -x` of a planar Hasse diagram. -/
noncomputable def reflect : PlanarHasseDiagram P where
  x a := -D.x a; y := D.y
  xy_injective _ _ h := D.xy_injective
    (Prod.ext (neg_inj.mp (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
  y_strictMono h := D.y_strictMono h; edgeX _ _ h t := -D.edgeX h t
  edgeX_continuousOn _ _ h := (D.edgeX_continuousOn h).neg
  edgeX_left _ _ h := congrArg Neg.neg (D.edgeX_left h)
  edgeX_right _ _ h := congrArg Neg.neg (D.edgeX_right h)
  edgeX_avoid_vertex _ _ h w h₁ h₂ := neg_inj.ne.mpr (D.edgeX_avoid_vertex h w h₁ h₂)
  edgeX_disjoint _ _ _ _ h h' hne t h₁ h₂ h₃ h₄ :=
    neg_inj.ne.mpr (D.edgeX_disjoint h h' hne t h₁ h₂ h₃ h₄)

/-- Horizontal coordinate of `D.reflect`. -/
@[simp, grind =] theorem reflect_x (a : P) : D.reflect.x a = -D.x a := by rfl

/-- Vertical coordinate of `D.reflect`. -/
@[simp, grind =] theorem reflect_y (a : P) : D.reflect.y a = D.y a := by rfl

/-- Edge curve of `D.reflect`. -/
@[simp, grind =] theorem reflect_edgeX {u v : P} (h : u ⋖ v) (t : ℝ) :
    D.reflect.edgeX h t = -D.edgeX h t := by rfl

/-- Horizontal reflection is an involution. -/
@[simp] theorem reflect_reflect : D.reflect.reflect = D := by cases D; simp only [reflect, neg_neg]

/-- Vertical order-dual inversion `(x, y) ↦ (x, -y)` of a planar Hasse diagram. -/
noncomputable def dual : PlanarHasseDiagram Pᵒᵈ where
  x a := D.x (OrderDual.ofDual a); y a := -D.y (OrderDual.ofDual a)
  xy_injective _ _ h := OrderDual.ofDual.injective <| D.xy_injective
    (Prod.ext (Prod.ext_iff.mp h).1 (neg_inj.mp (Prod.ext_iff.mp h).2))
  y_strictMono h := neg_lt_neg (D.y_strictMono h.ofDual); edgeX _ _ h t := D.edgeX h.ofDual (-t)
  edgeX_continuousOn _ _ h := (D.edgeX_continuousOn h.ofDual).comp continuousOn_neg fun _ ht ↦
    ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  edgeX_left _ _ h := by simpa only [neg_neg] using D.edgeX_right h.ofDual
  edgeX_right _ _ h := by simpa only [neg_neg] using D.edgeX_left h.ofDual
  edgeX_avoid_vertex _ _ h w h₁ h₂ := by
    simpa only [neg_neg] using D.edgeX_avoid_vertex h.ofDual (OrderDual.ofDual w)
      (neg_lt_neg_iff.mp h₂) (neg_lt_neg_iff.mp h₁)
  edgeX_disjoint _ _ _ _ h h' hne t h₁ h₂ h₃ h₄ :=
    D.edgeX_disjoint h.ofDual h'.ofDual (fun heq ↦ hne (Prod.ext
      (congrArg OrderDual.toDual (Prod.ext_iff.mp heq).2)
      (congrArg OrderDual.toDual (Prod.ext_iff.mp heq).1)))
      (-t) (lt_neg.mp h₂) (neg_lt.mp h₁) (lt_neg.mp h₄) (neg_lt.mp h₃)

/-- Horizontal coordinate of `D.dual`. -/
@[simp, grind =] theorem dual_x (a : Pᵒᵈ) : D.dual.x a = D.x (OrderDual.ofDual a) := by rfl

/-- Vertical coordinate of `D.dual`. -/
@[simp, grind =] theorem dual_y (a : Pᵒᵈ) : D.dual.y a = -D.y (OrderDual.ofDual a) := by rfl

/-- Edge curve of `D.dual`. -/
@[simp, grind =] theorem dual_edgeX {u v : Pᵒᵈ} (h : u ⋖ v) (t : ℝ) :
    D.dual.edgeX h t = D.edgeX h.ofDual (-t) := by rfl
end PlanarHasseDiagram

/-- A partial order `P` is a **planar Hasse order** if it admits a `PlanarHasseDiagram P`. -/
def IsPlanarHasseOrder (P : Type*) [PartialOrder P] : Prop := Nonempty (PlanarHasseDiagram P)

/-- Definitional unfolding of `IsPlanarHasseOrder`. -/
theorem isPlanarHasseOrder_def (P : Type*) [PartialOrder P] :
    IsPlanarHasseOrder P = Nonempty (PlanarHasseDiagram P) := propext Iff.rfl

/-- Characterization of `IsPlanarHasseOrder`. -/
@[simp, grind =] theorem isPlanarHasseOrder_iff {P : Type*} [PartialOrder P] :
    IsPlanarHasseOrder P ↔ Nonempty (PlanarHasseDiagram P) := Iff.rfl

/-- Horizontal reflection preserves `IsPlanarHasseOrder`. -/
theorem IsPlanarHasseOrder.reflect {P : Type*} [PartialOrder P] (hP : IsPlanarHasseOrder P) :
    IsPlanarHasseOrder P := hP.elim fun D ↦ ⟨D.reflect⟩

/-- Passing to the order dual preserves `IsPlanarHasseOrder`. -/
theorem IsPlanarHasseOrder.dual {P : Type*} [PartialOrder P] (hP : IsPlanarHasseOrder P) :
    IsPlanarHasseOrder Pᵒᵈ := hP.elim fun D ↦ ⟨D.dual⟩

private noncomputable def linearEdgeX {P : Type*} (x y : P → ℝ) (u v : P) (t : ℝ) : ℝ :=
  x u + ((t - y u) / (y v - y u)) * (x v - x u)

private lemma coords_on_linearEdgeX {L : Type*} (x y r₀ r₁ : L → ℝ)
    (hx : ∀ a, x a = r₀ a - r₁ a) (hy : ∀ a, y a = r₀ a + r₁ a) {u v : L} (hyuv : y u < y v)
    (t : ℝ) : let s := (t - y u) / (y v - y u); let x₀ := linearEdgeX x y u v t
    (t + x₀) / 2 = r₀ u + s * (r₀ v - r₀ u) ∧ (t - x₀) / 2 = r₁ u + s * (r₁ v - r₁ u) := by
  intro s x₀
  have hne : y v - y u ≠ 0 := sub_ne_zero.mpr hyuv.ne'
  have hts : t = y u + s * (y v - y u) := by dsimp [s]; field_simp; ring
  have hx₀ : x₀ = x u + s * (x v - x u) := rfl
  constructor <;> (rw [hts, hx₀, hx u, hy u, hx v, hy v]; ring)

private lemma linearEdgeX_strict_btwn {a b c d : ℝ} (hcd : c < d) {t : ℝ}
    (ht0 : 0 < (t - a) / (b - a)) (ht1 : (t - a) / (b - a) < 1) :
    c < c + ((t - a) / (b - a)) * (d - c) ∧ c + ((t - a) / (b - a)) * (d - c) < d :=
  ⟨lt_add_of_pos_right c (mul_pos ht0 (sub_pos.mpr hcd)), by
    have := mul_lt_mul_of_pos_right ht1 (sub_pos.mpr hcd); linarith⟩

private lemma planarHasseOrder_of_posetDim_le_two {L : Type*} [Lattice L]
    [Finite L] (hL : posetDim L ≤ 2) : IsPlanarHasseOrder L := by
  obtain ⟨φ₀, φ₁, hle⟩ := exists_two_fin_ranks_of_posetDim_le_two hL
  let r₀ : L → ℝ := fun a ↦ ((φ₀ a : Fin (Nat.card L)) : ℝ)
  let r₁ : L → ℝ := fun a ↦ ((φ₁ a : Fin (Nat.card L)) : ℝ)
  have hr₀_inj : Function.Injective r₀ := fun _ _ h ↦
    φ₀.injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  have hle_iff : ∀ a b : L, a ≤ b ↔ r₀ a ≤ r₀ b ∧ r₁ a ≤ r₁ b := fun a b ↦ by
    simp only [r₀, r₁, Nat.cast_le, ← Fin.le_def]; exact hle a b
  have hr₀_lt : ∀ {a b : L}, a < b → r₀ a < r₀ b := fun {a b} hab ↦
    lt_of_le_of_ne ((hle_iff a b).mp hab.le).1 (hr₀_inj.ne hab.ne)
  have hr₁_lt : ∀ {a b : L}, a < b → r₁ a < r₁ b := fun {a b} hab ↦
    lt_of_le_of_ne ((hle_iff a b).mp hab.le).2
      fun h ↦ hab.ne (φ₁.injective (Fin.ext (Nat.cast_injective (R := ℝ) h)))
  let x : L → ℝ := fun a ↦ r₀ a - r₁ a; let y : L → ℝ := fun a ↦ r₀ a + r₁ a
  have h_inj : Function.Injective (fun a ↦ (x a, y a)) := fun a b h ↦ by
    have hp := Prod.ext_iff.mp h; exact hr₀_inj (by dsimp [x, y] at hp; linarith [hp.1, hp.2])
  have h_mono : ∀ {a b : L}, a < b → y a < y b := fun hab ↦ add_lt_add (hr₀_lt hab) (hr₁_lt hab)
  have hbtwn : ∀ {u v : L} {t : ℝ}, u ⋖ v → y u < t → t < y v →
      (r₀ u < (t + linearEdgeX x y u v t) / 2 ∧ (t + linearEdgeX x y u v t) / 2 < r₀ v) ∧
      (r₁ u < (t - linearEdgeX x y u v t) / 2 ∧ (t - linearEdgeX x y u v t) / 2 < r₁ v) := by
    intro u v t huv h1 h2
    have hc := coords_on_linearEdgeX x y r₀ r₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (h1.trans h2) t
    dsimp only at hc
    have hs0 : 0 < (t - y u) / (y v - y u) := div_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2))
    have hs1 : (t - y u) / (y v - y u) < 1 :=
      (div_lt_one (sub_pos.mpr (h1.trans h2))).mpr (by linarith)
    rw [hc.1, hc.2]
    exact ⟨linearEdgeX_strict_btwn (hr₀_lt huv.lt) hs0 hs1,
      linearEdgeX_strict_btwn (hr₁_lt huv.lt) hs0 hs1⟩
  have havoid : ∀ ⦃u v : L⦄ (_ : u ⋖ v) (w : L),
      y u < y w → y w < y v → x w ≠ linearEdgeX x y u v (y w) := fun u v huv w hlo hhi hxeq ↦ by
    obtain ⟨h0, h1⟩ := hbtwn huv hlo hhi
    rw [← hxeq, show (y w + x w) / 2 = r₀ w by dsimp [x, y]; ring] at h0
    rw [← hxeq, show (y w - x w) / 2 = r₁ w by dsimp [x, y]; ring] at h1
    exact huv.2
      (lt_of_le_of_ne ((hle_iff u w).mpr ⟨h0.1.le, h1.1.le⟩) fun h ↦ h0.1.ne (congrArg r₀ h))
      (lt_of_le_of_ne ((hle_iff w v).mpr ⟨h0.2.le, h1.2.le⟩) fun h ↦ h0.2.ne (congrArg r₀ h))
  have hbot : ∀ {u v v' : L}, u ⋖ v → u ⋖ v' → y v ≤ y v' → ∀ {t}, y u < t → t < y v →
      linearEdgeX x y u v t = linearEdgeX x y u v' t → v = v' := by
    intro u v v' _ huv' hyv t h1 h2 hedge
    have hne1 : y v - y u ≠ 0 := sub_ne_zero.mpr (h1.trans h2).ne'
    rcases hyv.eq_or_lt with hyeq | hylt
    · exact h_inj (Prod.ext (by
        dsimp only [linearEdgeX] at hedge; rw [← hyeq] at hedge
        field_simp at hedge; nlinarith) hyeq)
    · refine (havoid huv' v (h1.trans h2) hylt ?_).elim
      have hne2 : y v' - y u ≠ 0 := sub_ne_zero.mpr ((h1.trans h2).trans hylt).ne'
      dsimp only [linearEdgeX] at hedge ⊢; field_simp at hedge ⊢; nlinarith
  have htop : ∀ {u u' v : L}, u ⋖ v → u' ⋖ v → y u ≤ y u' → ∀ {t}, y u' < t → t < y v →
      linearEdgeX x y u v t = linearEdgeX x y u' v t → u = u' := by
    intro u u' v huv _ hyu t h3 h2 hedge
    have hne1 : y v - y u ≠ 0 := sub_ne_zero.mpr (hyu.trans_lt (h3.trans h2)).ne'
    rcases hyu.eq_or_lt with hyeq | hylt
    · exact h_inj (Prod.ext (by
        dsimp only [linearEdgeX] at hedge; rw [← hyeq] at hedge
        field_simp at hedge; nlinarith) hyeq)
    · refine (havoid huv u' hylt (h3.trans h2) ?_).elim
      have hne2 : y v - y u' ≠ 0 := sub_ne_zero.mpr (h3.trans h2).ne'
      dsimp only [linearEdgeX] at hedge ⊢; field_simp at hedge ⊢; nlinarith
  refine ⟨{
    x := x, y := y, xy_injective := h_inj, y_strictMono := h_mono
    edgeX := fun u v _ t ↦ linearEdgeX x y u v t
    edgeX_continuousOn := fun u v _ ↦ (continuous_const.add
      (((continuous_id.sub continuous_const).div_const _).mul continuous_const)).continuousOn
    edgeX_left := fun _ _ _ ↦ by simp [linearEdgeX]
    edgeX_right := fun _ _ huv ↦ by
      simp [linearEdgeX, div_self (sub_ne_zero.mpr (h_mono huv.lt).ne')]
    edgeX_avoid_vertex := havoid
    edgeX_disjoint := fun u v u' v' huv hu'v' hne t h1 h2 h3 h4 hedge ↦ by
      obtain ⟨hp0, hp1⟩ := hbtwn huv h1 h2; obtain ⟨hp0', hp1'⟩ := hbtwn hu'v' h3 h4
      rw [← hedge] at hp0' hp1'
      have huv'_le : u ≤ v' := (hle_iff u v').mpr ⟨(hp0.1.trans hp0'.2).le, (hp1.1.trans hp1'.2).le⟩
      have hu'v_le : u' ≤ v := (hle_iff u' v).mpr ⟨(hp0'.1.trans hp0.2).le, (hp1'.1.trans hp1.2).le⟩
      rcases huv.eq_or_eq (le_inf huv.le huv'_le) inf_le_left with hmu | hmv <;>
        rcases hu'v'.eq_or_eq (le_inf hu'v_le hu'v'.le) inf_le_right with hmu' | hmv'
      · have hu_eq : u = u' := hmu.symm.trans hmu'; subst hu_eq
        exact (le_total (y v) (y v')).elim
          (fun hyv ↦ hne (congrArg (u, ·) (hbot huv hu'v' hyv h1 h2 hedge)))
          fun hyv ↦ hne (congrArg (u, ·) (hbot hu'v' huv hyv h3 h4 hedge.symm).symm)
      · rw [hmu.symm.trans hmv'] at h1; exact lt_irrefl _ (h1.trans h4)
      · rw [hmv.symm.trans hmu'] at h2; exact lt_irrefl _ (h3.trans h2)
      · have hv_eq : v = v' := hmv.symm.trans hmv'; subst hv_eq
        exact (le_total (y u) (y u')).elim
          (fun hyu ↦ hne (congrArg (·, v) (htop huv hu'v' hyu h3 h2 hedge)))
          fun hyu ↦ hne (congrArg (·, v) (htop hu'v' huv hyu h1 h4 hedge.symm).symm) }⟩

section ReverseIVT
variable {P : Type*} [PartialOrder P]
private lemma chain_head_le_of_mem {a : P} {t : List P} (hl : (a :: t).IsChain (· ⋖ ·)) {b : P}
    (hb : b ∈ a :: t) : a ≤ b :=
  (List.mem_cons.mp hb).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    ((hl.imp fun _ _ hc ↦ CovBy.lt hc).rel_cons h).le

private lemma chain_head_le_getLast {l : List P} (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ []) :
    l.head hne ≤ l.getLast hne := by
  cases l with | nil => exact (hne rfl).elim | cons a t =>
    exact chain_head_le_of_mem hl (List.getLast_mem (List.cons_ne_nil a t))

private noncomputable def chainX (D : PlanarHasseDiagram P) :
    (l : List P) → l.IsChain (· ⋖ ·) → ℝ → ℝ
  | [], _, _ => 0
  | [a], _, _ => D.x a
  | [a, b], hl, t => D.edgeX (u := a) (v := b) (List.isChain_pair.mp hl) t
  | a :: b :: c :: rest, hl, t =>
    if t ≤ D.y b then D.edgeX (u := a) (v := b) (List.isChain_cons_cons.mp hl).1 t
    else chainX D (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t

private lemma chainX_cons_of_le (D : PlanarHasseDiagram P) (a b : P) (rest : List P)
    (hl : (a :: b :: rest).IsChain (· ⋖ ·)) {t : ℝ} (ht : t ≤ D.y b) :
    chainX D (a :: b :: rest) hl t = D.edgeX (List.isChain_cons_cons.mp hl).1 t := by
  cases rest with | nil => rfl | cons _ _ => exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma chainX_cons_of_ge (D : PlanarHasseDiagram P) (a b : P) (rest : List P)
    (hrest : rest ≠ []) (hl : (a :: b :: rest).IsChain (· ⋖ ·)) {t : ℝ} (ht : D.y b ≤ t) :
    chainX D (a :: b :: rest) hl t = chainX D (b :: rest) (List.isChain_cons_cons.mp hl).2 t := by
  cases rest with | nil => exact (hrest rfl).elim | cons c rest' =>
    have hcons := List.isChain_cons_cons.mp hl
    rcases ht.eq_or_lt with rfl | hlt
    · rw [chainX_cons_of_le D a b (c :: rest') hl le_rfl, chainX_cons_of_le D b c rest' hcons.2
        (D.y_strictMono (List.isChain_cons_cons.mp hcons.2).1.lt).le,
        D.edgeX_right hcons.1, D.edgeX_left]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge

private lemma continuousOn_chainX (D : PlanarHasseDiagram P) :
    ∀ (l : List P) (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ []),
      ContinuousOn (chainX D l hl) (Set.Icc (D.y (l.head hne)) (D.y (l.getLast hne)))
  | [], _, hne => (hne rfl).elim
  | [_], _, _ => continuousOn_const
  | [_, _], hl, _ => D.edgeX_continuousOn (List.isChain_pair.mp hl)
  | a :: b :: c :: rest, hl, _ => by
    have hcons := List.isChain_cons_cons.mp hl
    have hu := ((D.edgeX_continuousOn hcons.1).congr fun _ ht ↦
        chainX_cons_of_le D a b (c :: rest) hl ht.2).union_of_isClosed
      ((continuousOn_chainX D (b :: c :: rest) hcons.2 (List.cons_ne_nil _ _)).congr fun _ ht ↦
        chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl ht.1)
      isClosed_Icc isClosed_Icc
    simp only [List.head_cons] at hu
    rw [Set.Icc_union_Icc_eq_Icc (D.y_strictMono hcons.1.lt).le
      (D.y_le_y (chain_head_le_getLast hcons.2 (List.cons_ne_nil _ _)))] at hu
    simpa only [List.head_cons, List.getLast_cons_cons] using hu

private lemma chainX_mem (D : PlanarHasseDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) {a : P}, a ∈ l → chainX D l hl (D.y a) = D.x a
  | [], _, _, ha => (List.not_mem_nil ha).elim
  | [_], _, _, ha => by obtain rfl := List.mem_singleton.mp ha; rfl
  | [_, _], hl, _, ha => (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ D.edgeX_left (List.isChain_pair.mp hl))
      fun h ↦ List.mem_singleton.mp h ▸ D.edgeX_right (List.isChain_pair.mp hl)
  | x :: y :: z :: rest, hl, a, ha => by
    have hcons := List.isChain_cons_cons.mp hl
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [chainX_cons_of_le D a y (z :: rest) hl (D.y_strictMono hcons.1.lt).le]
      exact D.edgeX_left _
    · rw [chainX_cons_of_ge D x y (z :: rest) (List.cons_ne_nil _ _) hl
        (D.y_le_y (chain_head_le_of_mem hcons.2 ha'))]; exact chainX_mem D hcons.2 ha'

private lemma chainX_reflect (D : PlanarHasseDiagram P) :
    ∀ (l : List P) (hl : l.IsChain (· ⋖ ·)) (t : ℝ), chainX D.reflect l hl t = -chainX D l hl t
  | [], _, _ => neg_zero.symm
  | [_], _, _ | [_, _], _, _ => rfl
  | a :: b :: c :: rest, hl, t => by
    change (if t ≤ D.y b then -D.edgeX (List.isChain_cons_cons.mp hl).1 t
      else chainX D.reflect (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t) =
      -(if t ≤ D.y b then D.edgeX (List.isChain_cons_cons.mp hl).1 t
        else chainX D (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t)
    split_ifs <;> [rfl; exact chainX_reflect D (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t]

private lemma chainX_eq_edgeX_of_infix (D : PlanarHasseDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) {u v : P} (huv : u ⋖ v),
      [u, v] <:+: l → ∀ s ∈ Set.Icc (D.y u) (D.y v), chainX D l hl s = D.edgeX huv s
  | [], _, _, _, _, ⟨_, _, hs⟩, _, _ => by simp at hs
  | [_], _, _, _, _, ⟨_, _, hs⟩, _, _ => by have := congrArg List.length hs; simp at this; omega
  | [_, _], _, _, _, _, ⟨s₁, _, hs⟩, _, _ => by
    have := congrArg List.length hs; simp at this
    obtain rfl : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.nil_append] at hs; obtain ⟨rfl, h⟩ := List.cons.inj hs
    obtain ⟨rfl, _⟩ := List.cons.inj h; rfl
  | a :: b :: c :: rest, hl, u, v, huv, hinf, s, hs_mem => by
    have hcons := List.isChain_cons_cons.mp hl
    rcases eq_or_ne a u with rfl | hau
    · have hv : v = b := by
        obtain ⟨s₁, _, hs⟩ := hinf; cases s₁ with
        | nil => rw [List.nil_append] at hs; exact (List.cons.inj (List.cons.inj hs).2).1
        | cons _ _ =>
          exfalso; rw [List.cons_append] at hs
          exact lt_irrefl a ((hl.imp fun _ _ h ↦ CovBy.lt h).rel_cons
            (by rw [← (List.cons.inj hs).2]; simp))
      subst hv; exact chainX_cons_of_le D a v (c :: rest) hl hs_mem.2
    · have hinf_tail : [u, v] <:+: b :: c :: rest := by
        obtain ⟨s₁, s₂, hs⟩ := hinf; cases s₁ with
        | nil => rw [List.nil_append] at hs; exact (hau (List.cons.inj hs).1.symm).elim
        | cons _ xs => rw [List.cons_append] at hs; exact ⟨xs, s₂, (List.cons.inj hs).2⟩
      rw [chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl
        ((D.y_le_y (chain_head_le_of_mem hcons.2 (hinf_tail.subset (by simp)))).trans hs_mem.1)]
      exact chainX_eq_edgeX_of_infix D hcons.2 huv hinf_tail s hs_mem

private lemma eq_or_exists_infix_of_mem_Icc (D : PlanarHasseDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ []) {t : ℝ},
      t ∈ Set.Icc (D.y (l.head hne)) (D.y (l.getLast hne)) →
      (∃ c ∈ l, D.y c = t) ∨ ∃ (u v : P) (huv : u ⋖ v),
        [u, v] <:+: l ∧ D.y u < t ∧ t < D.y v ∧ chainX D l hl t = D.edgeX huv t
  | [], _, hne, _, _ => (hne rfl).elim
  | [a], _, _, _, ht => Or.inl ⟨a, List.mem_singleton_self a, le_antisymm ht.1 ht.2⟩
  | [a, b], hl, _, t, ht => by
    by_cases hta : t = D.y a; · exact Or.inl ⟨a, by simp, hta.symm⟩
    by_cases htb : t = D.y b; · exact Or.inl ⟨b, by simp, htb.symm⟩
    exact Or.inr ⟨a, b, List.isChain_pair.mp hl, ⟨[], [], rfl⟩,
      lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb, rfl⟩
  | a :: b :: c :: rest, hl, _, t, ht => by
    have hcons := List.isChain_cons_cons.mp hl
    by_cases htb : t ≤ D.y b
    · by_cases hta : t = D.y a; · exact Or.inl ⟨a, by simp, hta.symm⟩
      by_cases htbe : t = D.y b; · exact Or.inl ⟨b, by simp, htbe.symm⟩
      exact Or.inr ⟨a, b, hcons.1, ⟨[], c :: rest, rfl⟩, lt_of_le_of_ne ht.1 (Ne.symm hta),
        lt_of_le_of_ne htb htbe, chainX_cons_of_le D a b (c :: rest) hl htb⟩
    · have hgt : D.y b < t := lt_of_not_ge htb
      rcases eq_or_exists_infix_of_mem_Icc D hcons.2 (List.cons_ne_nil _ _) ⟨hgt.le, ht.2⟩ with
        ⟨d, hd, hdy⟩ | ⟨u, v, huv, hinf, hlo, hhi, hval⟩
      · exact Or.inl ⟨d, List.mem_cons_of_mem a hd, hdy⟩
      · rw [← chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl hgt.le] at hval
        exact Or.inr ⟨u, v, huv, hinf.trans ⟨[a], [], by simp⟩, hlo, hhi, hval⟩

private lemma exists_mem_inter_of_chainX_cross (D : PlanarHasseDiagram P)
    {l₁ l₂ : List P} (hl₁ : l₁.IsChain (· ⋖ ·)) (hl₂ : l₂.IsChain (· ⋖ ·))
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (ht₁_mem₁ : t₁ ∈ Set.Icc (D.y (l₁.head hne₁)) (D.y (l₁.getLast hne₁)))
    (ht₂_mem₁ : t₂ ∈ Set.Icc (D.y (l₁.head hne₁)) (D.y (l₁.getLast hne₁)))
    (ht₁_mem₂ : t₁ ∈ Set.Icc (D.y (l₂.head hne₂)) (D.y (l₂.getLast hne₂)))
    (ht₂_mem₂ : t₂ ∈ Set.Icc (D.y (l₂.head hne₂)) (D.y (l₂.getLast hne₂)))
    (hc₁ : chainX D l₁ hl₁ t₁ < chainX D l₂ hl₂ t₁)
    (hc₂ : chainX D l₂ hl₂ t₂ < chainX D l₁ hl₁ t₂) :
    ∃ c ∈ l₁, c ∈ l₂ ∧ t₁ < D.y c ∧ D.y c < t₂ := by
  have hsub₁ := Set.Icc_subset_Icc ht₁_mem₁.1 ht₂_mem₁.2
  have hsub₂ := Set.Icc_subset_Icc ht₁_mem₂.1 ht₂_mem₂.2
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc ht₁₂.le
    (((continuousOn_chainX D l₁ hl₁ hne₁).mono hsub₁).sub
      ((continuousOn_chainX D l₂ hl₂ hne₂).mono hsub₂))
    ⟨(sub_neg.mpr hc₁).le, (sub_pos.mpr hc₂).le⟩
  have heq : chainX D l₁ hl₁ t = chainX D l₂ hl₂ t := sub_eq_zero.mp hft
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht_mem.1 fun h ↦ hc₁.ne (h ▸ heq)
  have ht₂_lt : t < t₂ := lt_of_le_of_ne ht_mem.2 fun h ↦ hc₂.ne (h ▸ heq.symm)
  rcases eq_or_exists_infix_of_mem_Icc D hl₁ hne₁ (hsub₁ ht_mem) with
    ⟨c₁, hc₁m, hy₁⟩ | ⟨u₁, v₁, hu₁v₁, hinf₁, hlo₁, hhi₁, hval₁⟩
  · rcases eq_or_exists_infix_of_mem_Icc D hl₂ hne₂ (hsub₂ ht_mem) with
      ⟨c₂, hc₂m, hy₂⟩ | ⟨u₂, v₂, hu₂v₂, _, hlo₂, hhi₂, hval₂⟩
    · obtain rfl := D.xy_injective (Prod.ext (by
        dsimp only; rw [← chainX_mem D hl₁ hc₁m, hy₁, heq, ← hy₂, chainX_mem D hl₂ hc₂m])
        (hy₁.trans hy₂.symm))
      exact ⟨c₁, hc₁m, hc₂m, hy₁.symm ▸ ht₁_lt, hy₁.symm ▸ ht₂_lt⟩
    · exact absurd (by rw [← chainX_mem D hl₁ hc₁m, hy₁, heq, hval₂])
        (D.edgeX_avoid_vertex hu₂v₂ c₁ (hy₁ ▸ hlo₂) (hy₁ ▸ hhi₂))
  · rcases eq_or_exists_infix_of_mem_Icc D hl₂ hne₂ (hsub₂ ht_mem) with
      ⟨c₂, hc₂m, hy₂⟩ | ⟨u₂, v₂, hu₂v₂, hinf₂, hlo₂, hhi₂, hval₂⟩
    · exact absurd (by rw [← chainX_mem D hl₂ hc₂m, hy₂, ← heq, hval₁])
        (D.edgeX_avoid_vertex hu₁v₁ c₂ (hy₂ ▸ hlo₁) (hy₂ ▸ hhi₁))
    · have hpair : (u₁, v₁) = (u₂, v₂) := by
        by_contra hne
        exact D.edgeX_disjoint hu₁v₁ hu₂v₂ hne t hlo₁ hhi₁ hlo₂ hhi₂
          (hval₁.symm.trans (heq.trans hval₂))
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      have htu : t₁ < D.y u₁ := by
        by_contra hle
        have hm : t₁ ∈ Set.Icc (D.y u₁) (D.y v₁) := ⟨not_lt.mp hle, (ht₁_lt.trans hhi₁).le⟩
        exact hc₁.ne ((chainX_eq_edgeX_of_infix D hl₁ hu₁v₁ hinf₁ t₁ hm).trans
          (chainX_eq_edgeX_of_infix D hl₂ hu₁v₁ hinf₂ t₁ hm).symm)
      exact ⟨u₁, hinf₁.subset (by simp), hinf₂.subset (by simp), htu, hlo₁.trans ht₂_lt⟩

private lemma mem_of_x_eq_chainX (D : PlanarHasseDiagram P) {l : List P} (hl : l.IsChain (· ⋖ ·))
    (hne : l ≠ []) {z : P} (hy_lo : D.y (l.head hne) ≤ D.y z)
    (hy_hi : D.y z ≤ D.y (l.getLast hne)) (hx : D.x z = chainX D l hl (D.y z)) : z ∈ l := by
  rcases eq_or_exists_infix_of_mem_Icc D hl hne ⟨hy_lo, hy_hi⟩ with
    ⟨c, hc, hyc⟩ | ⟨u, v, huv, _, hlo, hhi, hedge⟩
  · obtain rfl := D.xy_injective (Prod.ext (by dsimp only; rw [hx, ← hyc, chainX_mem D hl hc])
      hyc.symm)
    exact hc
  · exact absurd (hx.trans hedge) (D.edgeX_avoid_vertex huv z hlo hhi)

private structure FullChain (Q : Type*) [PartialOrder Q] [BoundedOrder Q] where
  l : List Q
  ne_nil : l ≠ []
  isChain : l.IsChain (· ⋖ ·)
  head_eq : l.head ne_nil = ⊥
  getLast_eq : l.getLast ne_nil = ⊤

private lemma FullChain.mem_total [BoundedOrder P] (C : FullChain P) {u v : P}
    (hu : u ∈ C.l) (hv : v ∈ C.l) : u ≤ v ∨ v ≤ u := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu; obtain ⟨j, hj, rfl⟩ :=
    List.mem_iff_getElem.mp hv
  have hp := (C.isChain.imp fun _ _ h ↦ CovBy.lt h).pairwise
  exact (Nat.lt_trichotomy i j).elim
    (fun h ↦ Or.inl (List.pairwise_iff_getElem.mp hp i j hi hj h).le)
    fun h ↦ h.elim (fun e ↦ Or.inl (e ▸ le_rfl))
      fun h ↦ Or.inr (List.pairwise_iff_getElem.mp hp j i hj hi h).le

private lemma FullChain.lt_of_y_lt [BoundedOrder P] (D : PlanarHasseDiagram P) (C : FullChain P)
    {u v : P} (hu : u ∈ C.l) (hv : v ∈ C.l) (hy : D.y u < D.y v) : u < v :=
  (C.mem_total hu hv).elim (fun h ↦ lt_of_le_of_ne h fun e ↦ hy.ne (congrArg D.y e))
    fun h ↦ (hy.not_ge (D.y_le_y h)).elim

private lemma FullChain.mem_iff_x_eq [BoundedOrder P] (D : PlanarHasseDiagram P) (C : FullChain P)
    {a : P} : a ∈ C.l ↔ D.x a = chainX D C.l C.isChain (D.y a) :=
  ⟨fun ha ↦ (chainX_mem D C.isChain ha).symm, fun hx ↦
    mem_of_x_eq_chainX D C.isChain C.ne_nil (by rw [C.head_eq]; exact D.y_le_y bot_le)
      (by rw [C.getLast_eq]; exact D.y_le_y le_top) hx⟩

private lemma exists_saturatedChain_of_le [Finite P] {u v : P} (huv : u ≤ v) :
    ∃ (l : List P) (hne : l ≠ []), l.IsChain (· ⋖ ·) ∧ l.head hne = u ∧ l.getLast hne = v := by
  obtain ⟨a, ha0, n, han, hcov⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le huv
  let l : List P := List.ofFn (fun i : Fin (n + 1) ↦ a i.1)
  have hne : l ≠ [] := fun h ↦ by simpa [l] using congrArg List.length h
  exact ⟨l, hne, List.isChain_iff_getElem.mpr fun i hi ↦ by
      simp only [l, List.length_ofFn, List.getElem_ofFn] at hi ⊢; exact hcov i (by omega),
    by rw [List.head_eq_getElem]; simp [l, ha0],
    by rw [List.getLast_eq_getElem]; simp only [l, List.length_ofFn, List.getElem_ofFn,
      Nat.add_sub_cancel]; exact han⟩

private lemma exists_fullChain_mem [BoundedOrder P] [Finite P] (a : P) :
    ∃ C : FullChain P, a ∈ C.l := by
  obtain ⟨l₁, hne₁, hc₁, hh₁, hl₁⟩ := exists_saturatedChain_of_le (bot_le : ⊥ ≤ a)
  obtain ⟨l₂, hne₂, hc₂, hh₂, hl₂⟩ := exists_saturatedChain_of_le (le_top : a ≤ ⊤)
  cases l₂ with | nil => exact (hne₂ rfl).elim | cons x t₂ =>
    have hxa : x = a := hh₂; subst hxa
    refine ⟨⟨l₁ ++ t₂, List.append_ne_nil_of_left_ne_nil hne₁ t₂,
        List.isChain_append.mpr ⟨hc₁, hc₂.tail, fun u hu v hv ↦ ?_⟩,
        by rw [List.head_append_of_ne_nil hne₁, hh₁], ?_⟩,
      List.mem_append_left t₂ (hl₁ ▸ List.getLast_mem hne₁)⟩
    · rw [List.getLast?_eq_some_getLast hne₁, Option.mem_some_iff] at hu
      cases t₂ with | nil => simp at hv | cons y _ =>
        rw [List.head?_cons, Option.mem_some_iff] at hv
        exact hu ▸ hl₁ ▸ hv ▸ (List.isChain_cons_cons.mp hc₂).1
    · cases t₂ with | nil => simpa [List.append_nil, hl₁] using hl₂ | cons y rest =>
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y rest)]; exact hl₂

private lemma exists_mem_inter_of_le_of_left_right [BoundedOrder P] [Finite P]
    (D : PlanarHasseDiagram P) (C : FullChain P) {u v : P} (huv : u ≤ v)
    (hu : D.x u ≤ chainX D C.l C.isChain (D.y u)) (hv : chainX D C.l C.isChain (D.y v) ≤ D.x v) :
    ∃ c ∈ C.l, u ≤ c ∧ c ≤ v := by
  by_cases huC : u ∈ C.l; · exact ⟨u, huC, le_rfl, huv⟩
  by_cases hvC : v ∈ C.l; · exact ⟨v, hvC, huv, le_rfl⟩
  have hu_lt := lt_of_le_of_ne hu fun h ↦ huC ((C.mem_iff_x_eq D).mpr h)
  have hv_gt := lt_of_le_of_ne hv fun h ↦ hvC ((C.mem_iff_x_eq D).mpr h.symm)
  obtain ⟨l, hne, hl, hhead, hlast⟩ := exists_saturatedChain_of_le huv
  have hyC : ∀ z : P, D.y z ∈ Set.Icc (D.y (C.l.head C.ne_nil)) (D.y (C.l.getLast C.ne_nil)) :=
    fun _ ↦ by rw [C.head_eq, C.getLast_eq]; exact ⟨D.y_le_y bot_le, D.y_le_y le_top⟩
  obtain ⟨c, hcl, hcC, _, _⟩ := exists_mem_inter_of_chainX_cross D hl C.isChain hne C.ne_nil
    (D.y_strictMono (lt_of_le_of_ne huv fun h ↦ lt_asymm hu_lt (h ▸ hv_gt)))
    (by rw [hhead, hlast]; exact ⟨le_rfl, D.y_le_y huv⟩)
    (by rw [hhead, hlast]; exact ⟨D.y_le_y huv, le_rfl⟩) (hyC u) (hyC v)
    (by rw [chainX_mem D hl (hhead ▸ List.head_mem hne)]; exact hu_lt)
    (by rw [chainX_mem D hl (hlast ▸ List.getLast_mem hne)]; exact hv_gt)
  refine ⟨c, hcC, ?_, hlast ▸ (hl.imp fun _ _ h ↦ h.le).backwards_induction (· ≤ l.getLast hne) l
    (fun _ _ hxy hy ↦ hxy.trans hy) (fun _ ↦ le_rfl) c hcl⟩
  cases l with | nil => exact (hne rfl).elim | cons _ _ => exact hhead ▸ chain_head_le_of_mem hl hcl

private def LeftOfHasse [BoundedOrder P] (D : PlanarHasseDiagram P) (a b : P) : Prop :=
  IncompRel (· ≤ ·) a b ∧ ∃ C : FullChain P,
    D.x a ≤ chainX D C.l C.isChain (D.y a) ∧ chainX D C.l C.isChain (D.y b) ≤ D.x b

private lemma leftOfHasse_strict_left [BoundedOrder P] [Finite P] (D : PlanarHasseDiagram P)
    {a b : P} (h : LeftOfHasse D a b) (C₂ : FullChain P) (hb₂ : b ∈ C₂.l) :
    D.x a < chainX D C₂.l C₂.isChain (D.y a) := by
  rcases h with ⟨hab, C₁, ha₁, hb₁⟩
  let f : FullChain P → ℝ → ℝ := fun C ↦ chainX D C.l C.isChain
  have hcm : ∀ {C : FullChain P} {z : P}, z ∈ C.l → f C (D.y z) = D.x z :=
    fun hz ↦ chainX_mem D _ hz
  have hyI : ∀ (C : FullChain P) (z : P),
      D.y z ∈ Set.Icc (D.y (C.l.head C.ne_nil)) (D.y (C.l.getLast C.ne_nil)) := fun C _ ↦ by
    rw [C.head_eq, C.getLast_eq]; exact ⟨D.y_le_y bot_le, D.y_le_y le_top⟩
  have hcr : ∀ {A B : FullChain P} {p q : P}, D.y p < D.y q →
      f A (D.y p) < f B (D.y p) → f B (D.y q) < f A (D.y q) →
      ∃ c ∈ A.l, c ∈ B.l ∧ D.y p < D.y c ∧ D.y c < D.y q := fun {A B p q} hy h1 h2 ↦
    exists_mem_inter_of_chainX_cross D A.isChain B.isChain A.ne_nil B.ne_nil hy
      (hyI A p) (hyI A q) (hyI B p) (hyI B q) h1 h2
  have hcross : ∀ {A B : FullChain P} {p q : P}, p ∈ A.l → q ∈ B.l → D.y p < D.y q →
      (f A (D.y p) < f B (D.y p) ∧ f B (D.y q) < f A (D.y q)) ∨
      (f B (D.y p) < f A (D.y p) ∧ f A (D.y q) < f B (D.y q)) → p < q :=
    fun {A B _ _} hp hq hy hc ↦
      hc.elim (fun ⟨h1, h2⟩ ↦ let ⟨c, hcA, hcB, hlo, hhi⟩ := hcr hy h1 h2
          (A.lt_of_y_lt D hp hcA hlo).trans (B.lt_of_y_lt D hcB hq hhi))
        fun ⟨h1, h2⟩ ↦ let ⟨c, hcB, hcA, hlo, hhi⟩ := hcr hy h1 h2
          (A.lt_of_y_lt D hp hcA hlo).trans (B.lt_of_y_lt D hcB hq hhi)
  have hxb : f C₂ (D.y b) = D.x b := hcm hb₂
  have ha_not_C₂ : a ∉ C₂.l := fun ha₂ ↦ (C₂.mem_total ha₂ hb₂).elim hab.not_le hab.not_ge
  by_contra hnot
  have ha₂ : f C₂ (D.y a) < D.x a :=
    lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ ha_not_C₂ ((C₂.mem_iff_x_eq D).mpr h.symm)
  obtain ⟨Ca, haCa⟩ := exists_fullChain_mem a
  have hxa : f Ca (D.y a) = D.x a := hcm haCa
  have hb_not_Ca : b ∉ Ca.l := fun hbCa ↦ (Ca.mem_total haCa hbCa).elim hab.not_le hab.not_ge
  rcases lt_trichotomy (D.y a) (D.y b) with hy_lt | hyeq | hy_gt
  · rcases lt_trichotomy (D.x b) (f Ca (D.y b)) with hbL | hbEq | hbR
    · by_cases hbC₁ : b ∈ C₁.l
      · have ha₁s : D.x a < f C₁ (D.y a) := lt_of_le_of_ne ha₁ fun h ↦
          (C₁.mem_total ((C₁.mem_iff_x_eq D).mpr h) hbC₁).elim hab.not_le hab.not_ge
        exact hab.not_le (hcross haCa hbC₁ hy_lt (Or.inl ⟨hxa ▸ ha₁s, hcm hbC₁ ▸ hbL⟩)).le
      · have hb₁s : f C₁ (D.y b) < D.x b :=
          lt_of_le_of_ne hb₁ fun h ↦ hbC₁ ((C₁.mem_iff_x_eq D).mpr h.symm)
        obtain ⟨u, hu₂, hu₁, hyau, hyub⟩ := hcr hy_lt (ha₂.trans_le ha₁) (hxb ▸ hb₁s)
        have hub := C₂.lt_of_y_lt D hu₂ hb₂ hyub
        rcases lt_trichotomy (D.x u) (f Ca (D.y u)) with huL | huEq | huR
        · by_cases haC₁ : a ∈ C₁.l
          · exact hab.not_le ((C₁.lt_of_y_lt D haC₁ hu₁ hyau).trans hub).le
          · have ha₁s : D.x a < f C₁ (D.y a) :=
              lt_of_le_of_ne ha₁ fun h ↦ haC₁ ((C₁.mem_iff_x_eq D).mpr h)
            exact hab.not_le ((hcross haCa hu₁ hyau (Or.inl ⟨hxa ▸ ha₁s,
              hcm hu₁ ▸ huL⟩)).trans hub).le
        · exact hab.not_le ((Ca.lt_of_y_lt D haCa ((Ca.mem_iff_x_eq D).mpr huEq) hyau).trans hub).le
        · exact hab.not_le ((hcross haCa hu₂ hyau (Or.inr ⟨hxa ▸ ha₂, hcm hu₂ ▸ huR⟩)).trans hub).le
    · exact hb_not_Ca ((Ca.mem_iff_x_eq D).mpr hbEq)
    · exact hab.not_le (hcross haCa hb₂ hy_lt (Or.inr ⟨hxa ▸ ha₂, hxb ▸ hbR⟩)).le
  · exact lt_irrefl (f C₂ (D.y a)) <|
      (ha₂.trans_le (ha₁.trans (hyeq ▸ hb₁))).trans_eq (by rw [← hxb, ← hyeq])
  · rcases lt_trichotomy (D.x b) (f Ca (D.y b)) with hbL | hbEq | hbR
    · by_cases hbC₁ : b ∈ C₁.l
      · have ha₁s : D.x a < f C₁ (D.y a) := lt_of_le_of_ne ha₁ fun h ↦
          (C₁.mem_total ((C₁.mem_iff_x_eq D).mpr h) hbC₁).elim hab.not_le hab.not_ge
        exact hab.not_ge (hcross hbC₁ haCa hy_gt (Or.inl ⟨hcm hbC₁ ▸ hbL, hxa ▸ ha₁s⟩)).le
      · have hb₁s : f C₁ (D.y b) < D.x b :=
          lt_of_le_of_ne hb₁ fun h ↦ hbC₁ ((C₁.mem_iff_x_eq D).mpr h.symm)
        obtain ⟨u, hu₁, hu₂, hybu, hyua⟩ := hcr hy_gt (hxb ▸ hb₁s) (ha₂.trans_le ha₁)
        have hbu := C₂.lt_of_y_lt D hb₂ hu₂ hybu
        rcases lt_trichotomy (D.x u) (f Ca (D.y u)) with huL | huEq | huR
        · by_cases haC₁ : a ∈ C₁.l
          · exact hab.not_ge (hbu.trans (C₁.lt_of_y_lt D hu₁ haC₁ hyua)).le
          · have ha₁s : D.x a < f C₁ (D.y a) :=
              lt_of_le_of_ne ha₁ fun h ↦ haC₁ ((C₁.mem_iff_x_eq D).mpr h)
            exact hab.not_ge (hbu.trans (hcross hu₁ haCa hyua (Or.inl ⟨hcm hu₁ ▸ huL,
              hxa ▸ ha₁s⟩))).le
        · exact hab.not_ge (hbu.trans (Ca.lt_of_y_lt D ((Ca.mem_iff_x_eq D).mpr huEq) haCa hyua)).le
        · exact hab.not_ge (hbu.trans (hcross hu₂ haCa hyua (Or.inr ⟨hcm hu₂ ▸ huR, hxa ▸ ha₂⟩))).le
    · exact hb_not_Ca ((Ca.mem_iff_x_eq D).mpr hbEq)
    · exact hab.not_ge (hcross hb₂ haCa hy_gt (Or.inr ⟨hxb ▸ hbR, hxa ▸ ha₂⟩)).le

private lemma isConjugateComparable_of_planarHasseDiagram [BoundedOrder P] [Finite P]
    (D : PlanarHasseDiagram P) : IsConjugateComparable P := by
  have hrefl : ∀ {a b : P}, LeftOfHasse D a b → LeftOfHasse D.reflect b a :=
    fun {a b} ⟨hab, C, ha, hb⟩ ↦ ⟨hab.symm, C,
      by change -D.x b ≤ chainX D.reflect C.l C.isChain (D.y b)
         rw [chainX_reflect]; exact neg_le_neg hb,
      by change chainX D.reflect C.l C.isChain (D.y a) ≤ -D.x a
         rw [chainX_reflect]; exact neg_le_neg ha⟩
  refine ⟨LeftOfHasse D, { irrefl := fun _ h ↦ h.1.ne rfl, trans := fun a b c hab hbc ↦ ?_ },
    fun a b ↦ ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.1) fun h' ↦ h'.1.symm⟩⟩
  · obtain ⟨C, hbC⟩ := exists_fullChain_mem b
    have haL := leftOfHasse_strict_left D hab C hbC
    have hcR : chainX D C.l C.isChain (D.y c) < D.x c := by
      have := leftOfHasse_strict_left D.reflect (hrefl hbc) C hbC
      change -D.x c < chainX D.reflect C.l C.isChain (D.y c) at this
      rw [chainX_reflect] at this; exact neg_lt_neg_iff.mp this
    refine ⟨⟨fun hac ↦ ?_, fun hca ↦ ?_⟩, C, haL.le, hcR.le⟩
    · obtain ⟨w, hwC, haw, hwc⟩ := exists_mem_inter_of_le_of_left_right D C hac haL.le hcR.le
      exact (C.mem_total hbC hwC).elim (fun hbw ↦ hbc.1.not_le (hbw.trans hwc))
        fun hwb ↦ hab.1.not_le (haw.trans hwb)
    · obtain ⟨w, hwC, hcw, hwa⟩ := exists_mem_inter_of_le_of_left_right D.reflect C hca
        (by change -D.x c ≤ chainX D.reflect C.l C.isChain (D.y c)
            rw [chainX_reflect]; exact neg_le_neg hcR.le)
        (by change chainX D.reflect C.l C.isChain (D.y a) ≤ -D.x a
            rw [chainX_reflect]; exact neg_le_neg haL.le)
      exact (C.mem_total hbC hwC).elim (fun hbw ↦ hab.1.not_ge (hbw.trans hwa))
        fun hwb ↦ hbc.1.not_ge (hcw.trans hwb)
  · obtain ⟨C, hbC⟩ := exists_fullChain_mem b
    exact (le_total (D.x a) (chainX D C.l C.isChain (D.y a))).elim
      (fun hL ↦ Or.inl ⟨hab, C, hL, (chainX_mem D C.isChain hbC).le⟩)
      fun hR ↦ Or.inr ⟨hab.symm, C, (chainX_mem D C.isChain hbC).symm.le, hR⟩

end ReverseIVT

/-- **Baker–Fishburn–Roberts planar lattice theorem**: a finite bounded lattice $L$ has order
dimension at most $2$ iff $L$ admits a planar Hasse diagram in $\mathbb{R} \times \mathbb{R}$. -/
theorem posetDim_le_two_iff_isPlanarOrder {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] :
    posetDim L ≤ 2 ↔ IsPlanarHasseOrder L :=
  ⟨planarHasseOrder_of_posetDim_le_two, fun ⟨D⟩ ↦
    posetDimTwo_iff_conjugateComparability.mpr (isConjugateComparable_of_planarHasseDiagram D)⟩

/-- **Four-way characterization of finite two-dimensional posets**. -/
theorem posetDim_le_two_tfae (P : Type*) [PartialOrder P] [Finite P] :
    List.TFAE
      [ posetDim P ≤ 2,
        IsConjugateComparable P,
        ∃ π : Equiv.Perm (Fin (Nat.card P)), Nonempty (P ≃o PermutationPoset π),
        IsPlanarHasseOrder (DedekindCut P) ] := by
  have := finite_dedekindCut P
  tfae_have 1 ↔ 2 := posetDimTwo_iff_conjugateComparability
  tfae_have 1 ↔ 3 := posetDim_le_two_iff_exists_orderIso_permutationPoset
  tfae_have 1 ↔ 4 := by rw [← posetDim_dedekindCut_eq P]; exact posetDim_le_two_iff_isPlanarOrder
  tfae_finish

end PlanarLattices

/-! ### 5. Riguet Ferrers Relations, Staircase Representations, and Cogis's Identity -/

section RiguetFerrers
variable {A : Type u} {X : Type v}

/-- A family $F : \iota \to A \to X \to \mathrm{Prop}$ is a *Ferrers realizer* of $r$ if every
$F_i$ is a biorder and $r$ is the pointwise intersection of the $F_i$. -/
def IsFerrersRealizer (r : A → X → Prop) {ι : Type w} (F : ι → A → X → Prop) : Prop :=
  (∀ i, IsBiorder (F i)) ∧ ∀ a : A, ∀ x : X, r a x ↔ ∀ i, F i a x

/-- Definitional unfolding of `IsFerrersRealizer`. -/
theorem isFerrersRealizer_def (r : A → X → Prop) {ι : Type w} (F : ι → A → X → Prop) :
    IsFerrersRealizer r F = ((∀ i, IsBiorder (F i)) ∧ ∀ a : A, ∀ x : X, r a x ↔ ∀ i, F i a x) :=
  propext Iff.rfl

/-- Characterization of `IsFerrersRealizer`. -/
@[grind =] theorem isFerrersRealizer_iff {r : A → X → Prop} {ι : Type w}
    {F : ι → A → X → Prop} :
    IsFerrersRealizer r F ↔ (∀ i, IsBiorder (F i)) ∧ ∀ a : A, ∀ x : X, r a x ↔ ∀ i, F i a x :=
  Iff.rfl

namespace IsFerrersRealizer
variable {r : A → X → Prop} {ι : Type w} {F : ι → A → X → Prop}
/-- Each coordinate relation $F_i$ of a Ferrers realizer is a biorder. -/
theorem isBiorder (hF : IsFerrersRealizer r F) (i : ι) : IsBiorder (F i) := hF.1 i

/-- Recovery of $r(a, x)$ as pointwise intersection across a Ferrers realizer. -/
theorem rel_iff (hF : IsFerrersRealizer r F) {a : A} {x : X} : r a x ↔ ∀ i, F i a x := hF.2 a x

/-- Flipping every biorder in a Ferrers realizer yields a Ferrers realizer of `Function.swap r`. -/
theorem flip (hF : IsFerrersRealizer r F) :
    IsFerrersRealizer (Function.swap r) (fun i x a ↦ F i a x) :=
  ⟨fun i ↦ (hF.isBiorder i).flip, fun _ _ ↦ hF.rel_iff⟩

/-- Reindexing a Ferrers realizer along an equivalence $e : \iota' \simeq \iota$. -/
theorem comp_equiv (hF : IsFerrersRealizer r F) {ι' : Type*} (e : ι' ≃ ι) :
    IsFerrersRealizer r (fun j ↦ F (e j)) :=
  ⟨fun j ↦ hF.isBiorder (e j), fun _ _ ↦ hF.rel_iff.trans
    ⟨fun h j ↦ h (e j), fun h i ↦ e.apply_symm_apply i ▸ h (e.symm i)⟩⟩

/-- Pulling back a Ferrers realizer along maps $f : A' \to A$ and $g : X' \to X$. -/
theorem comap (hF : IsFerrersRealizer r F) {A' X' : Type*} (f : A' → A) (g : X' → X) :
    IsFerrersRealizer (fun a' x' ↦ r (f a') (g x')) (fun i a' x' ↦ F i (f a') (g x')) :=
  ⟨fun i ↦ (hF.isBiorder i).comap f g, fun _ _ ↦ hF.rel_iff⟩
end IsFerrersRealizer

/-- Padding a finite Ferrers realizer from `Fin d` to `Fin d'` when $d \le d'$. -/
theorem exists_isFerrersRealizer_of_le {r : A → X → Prop} {d d' : ℕ}
    (hd : 1 ≤ d' ∨ d = d') (h : ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F)
    (hle : d ≤ d') : ∃ F' : Fin d' → A → X → Prop, IsFerrersRealizer r F' := by
  rcases hd with _hd' | rfl
  · obtain ⟨F, hF⟩ := h
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact ⟨fun _ _ _ ↦ True, ⟨fun _ ↦ isBiorder_top, fun _ _ ↦
        ⟨fun _ _ ↦ trivial, fun _ ↦ hF.rel_iff.mpr fun i ↦ i.elim0⟩⟩⟩
    · refine ⟨fun j ↦ if hj : (j : ℕ) < d then F ⟨j, hj⟩ else F ⟨0, hd0⟩,
        ⟨fun j ↦ by dsimp only; split_ifs with hj <;> exact hF.isBiorder _, fun a x ↦
          ⟨fun hax j ↦ by dsimp only; split_ifs with hj <;> exact (hF.rel_iff.mp hax) _,
           fun hall ↦ hF.rel_iff.mpr fun i ↦ by
            simpa only [i.2, ↓reduceDIte] using hall ⟨i.1, lt_of_lt_of_le i.2 hle⟩⟩⟩⟩
  · exact h

private lemma exists_isFerrersRealizer_mono {r : A → X → Prop} {d d' : ℕ} (hle : d ≤ d')
    (h : ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F) :
    ∃ F' : Fin d' → A → X → Prop, IsFerrersRealizer r F' :=
  (eq_or_lt_of_le hle).elim (fun e ↦ e ▸ h) fun hlt ↦
    exists_isFerrersRealizer_of_le (Or.inl (Nat.one_le_of_lt hlt)) h hle

/-- Canonical row-complement Ferrers realizer of size $|A|$ when $A$ is finite. -/
theorem exists_isFerrersRealizer_natCard_left (r : A → X → Prop) [Finite A] :
    ∃ F : Fin (Nat.card A) → A → X → Prop, IsFerrersRealizer r F := by
  classical
  have := Fintype.ofFinite A
  let e : A ≃ Fin (Nat.card A) :=
    (Fintype.equivFin A).trans (Equiv.cast (congrArg Fin Nat.card_eq_fintype_card.symm))
  refine ⟨fun i b y ↦ b ≠ e.symm i ∨ r (e.symm i) y,
    ⟨fun i ↦ isBiorder_iff.mpr fun a b x y hax hby ↦ hax.elim (fun h ↦ Or.inl (Or.inl h))
      fun _ ↦ hby.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inl (Or.inr h)),
     fun b y ↦ ⟨fun hby i ↦ by_cases (fun h : b = e.symm i ↦ Or.inr (h ▸ hby)) Or.inl,
      fun hall ↦ (hall (e b)).elim (fun h ↦ (h (e.symm_apply_apply b).symm).elim) fun h ↦ by
        simpa only [Equiv.symm_apply_apply] using h⟩⟩⟩

/-- The **Ferrers dimension** (biorder dimension) $\dim_F(r) \in \mathbb{N}_\infty$. -/
noncomputable def biorderDim (r : A → X → Prop) : ℕ∞ :=
  ⨅ d : {d : ℕ // ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F}, (d.1 : ℕ∞)

/-- Definitional unfolding of `biorderDim`. -/
theorem biorderDim_def (r : A → X → Prop) :
    biorderDim r =
      ⨅ d : {d : ℕ // ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F}, (d.1 : ℕ∞) :=
  Eq.symm rfl

/-- Upper-bound threshold characterization of `biorderDim`. -/
theorem biorderDim_le_coe_iff {r : A → X → Prop} {d : ℕ} :
    biorderDim r ≤ d ↔ ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F := by
  refine ⟨fun hle ↦ ?_, fun hd ↦
    iInf_le (fun k : {k : ℕ // ∃ F : Fin k → A → X → Prop, IsFerrersRealizer r F} ↦
      (k.1 : ℕ∞)) ⟨d, hd⟩⟩
  obtain ⟨k, hkd⟩ := iInf_lt_iff.mp (lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self d)))
  exact exists_isFerrersRealizer_mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkd)) k.2

/-- `biorderDim r = 0` iff $r$ is the universal relation. -/
@[grind =] theorem biorderDim_eq_zero_iff {r : A → X → Prop} :
    biorderDim r = 0 ↔ ∀ a : A, ∀ x : X, r a x := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, biorderDim_le_coe_iff]
  exact ⟨fun ⟨_, hF⟩ a x ↦ hF.rel_iff.mpr fun i ↦ i.elim0, fun hall ↦
    ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun a x ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦ hall a x⟩⟩⟩⟩

/-- `biorderDim r ≤ 1` iff $r$ is a biorder. -/
@[simp, grind =] theorem biorderDim_le_one_iff {r : A → X → Prop} :
    biorderDim r ≤ 1 ↔ IsBiorder r := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, biorderDim_le_coe_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ isBiorder_iff.mpr fun a b x y hax hby ↦ ?_,
    fun hr ↦ ⟨fun _ ↦ r, ⟨fun _ ↦ hr, fun _ _ ↦ ⟨fun h _ ↦ h, fun h ↦ h 0⟩⟩⟩⟩
  have hr0 : ∀ u v, r u v ↔ F 0 u v := fun _ _ ↦
    hF.rel_iff.trans ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [hr0 a y, hr0 b x]; exact (hF.isBiorder 0).ferrers ((hr0 a x).mp hax) ((hr0 b y).mp hby)

/-- `biorderDim r = 1` iff $r$ is a non-universal biorder. -/
theorem biorderDim_eq_one_iff {r : A → X → Prop} :
    biorderDim r = 1 ↔ IsBiorder r ∧ ∃ a : A, ∃ x : X, ¬ r a x := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, a, x, hn⟩ ↦ le_antisymm (biorderDim_le_one_iff.mpr hr)
    (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (mt biorderDim_eq_zero_iff.mp fun hall ↦
      hn (hall a x))))⟩
  have hnot : ¬ ∀ a x, r a x := mt biorderDim_eq_zero_iff.mpr (by rw [h]; exact one_ne_zero)
  push Not at hnot; exact ⟨biorderDim_le_one_iff.mp h.le, hnot⟩

/-- Ferrers dimension is invariant under flipping arguments. -/
@[simp] theorem biorderDim_flip (r : A → X → Prop) :
    biorderDim (Function.swap r) = biorderDim r :=
  le_antisymm
    (le_iInf fun d ↦ biorderDim_le_coe_iff.mpr (let ⟨_, hF⟩ := d.2; ⟨_, hF.flip⟩))
    (le_iInf fun d ↦ biorderDim_le_coe_iff.mpr (let ⟨_, hF⟩ := d.2; ⟨_, hF.flip⟩))

/-- Pulling back a relation decreases or preserves Ferrers dimension. -/
theorem biorderDim_comap_le {A' X' : Type*} (r : A → X → Prop) (f : A' → A) (g : X' → X) :
    biorderDim (fun a' x' ↦ r (f a') (g x')) ≤ biorderDim r :=
  le_iInf fun d ↦ biorderDim_le_coe_iff.mpr (let ⟨_, hF⟩ := d.2; ⟨_, hF.comap f g⟩)

private lemma exists_isFerrersRealizer_of_finite (r : A → X → Prop) [Finite A] :
    ∃ d : ℕ, ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F :=
  ⟨Nat.card A, exists_isFerrersRealizer_natCard_left r⟩

/-- Finite **Ferrers dimension** of a relation $r : A \to X \to \mathrm{Prop}$ with finite $A$. -/
noncomputable def finiteBiorderDim (r : A → X → Prop) [Finite A] : ℕ :=
  @Nat.find (fun d ↦ ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F) (Classical.decPred _)
    (exists_isFerrersRealizer_of_finite r)

/-- Definitional unfolding of `finiteBiorderDim`. -/
theorem finiteBiorderDim_def (r : A → X → Prop) [Finite A] :
    finiteBiorderDim r =
      @Nat.find (fun d ↦ ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F) (Classical.decPred _)
        ⟨Nat.card A, exists_isFerrersRealizer_natCard_left r⟩ := Eq.symm rfl

/-- Every finite-left-domain relation admits a Ferrers realizer of size `finiteBiorderDim r`. -/
theorem exists_isFerrersRealizer_finiteBiorderDim (r : A → X → Prop) [Finite A] :
    ∃ F : Fin (finiteBiorderDim r) → A → X → Prop, IsFerrersRealizer r F :=
  @Nat.find_spec (fun d ↦ ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F) (Classical.decPred _)
    (exists_isFerrersRealizer_of_finite r)

/-- Upper-bound characterization of `finiteBiorderDim`. -/
theorem finiteBiorderDim_le_iff {r : A → X → Prop} [Finite A] {d : ℕ} :
    finiteBiorderDim r ≤ d ↔ ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F :=
  ⟨fun hle ↦ exists_isFerrersRealizer_mono hle (exists_isFerrersRealizer_finiteBiorderDim r),
    fun hd ↦ @Nat.find_min' (fun d ↦ ∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F)
      (Classical.decPred _) (exists_isFerrersRealizer_of_finite r) d hd⟩

/-- `finiteBiorderDim r` coerced to $\mathbb{N}_\infty$ equals `biorderDim r`. -/
theorem coe_finiteBiorderDim_eq_biorderDim (r : A → X → Prop) [Finite A] :
    (finiteBiorderDim r : ℕ∞) = biorderDim r :=
  le_antisymm (le_iInf fun d ↦ Nat.cast_le.mpr (finiteBiorderDim_le_iff.mpr d.2))
    (biorderDim_le_coe_iff.mpr (exists_isFerrersRealizer_finiteBiorderDim r))

/-- `finiteBiorderDim r ≤ Nat.card A`. -/
theorem finiteBiorderDim_le_natCard_left (r : A → X → Prop) [Finite A] :
    finiteBiorderDim r ≤ Nat.card A :=
  finiteBiorderDim_le_iff.mpr (exists_isFerrersRealizer_natCard_left r)

/-- `finiteBiorderDim r ≤ Nat.card X` when both domains are finite. -/
theorem finiteBiorderDim_le_natCard_right (r : A → X → Prop) [Finite A] [Finite X] :
    finiteBiorderDim r ≤ Nat.card X :=
  let ⟨F, hF⟩ := exists_isFerrersRealizer_natCard_left (Function.swap r)
  finiteBiorderDim_le_iff.mpr ⟨fun i a x ↦ F i x a, hF.flip⟩

/-- Characterization of `finiteBiorderDim r = 0`. -/
@[grind =] theorem finiteBiorderDim_eq_zero_iff {r : A → X → Prop} [Finite A] :
    finiteBiorderDim r = 0 ↔ ∀ a : A, ∀ x : X, r a x := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_finiteBiorderDim_eq_biorderDim, Nat.cast_zero]
  exact biorderDim_eq_zero_iff

/-- Characterization of `finiteBiorderDim r ≤ 1`. -/
@[simp, grind =] theorem finiteBiorderDim_le_one_iff {r : A → X → Prop} [Finite A] :
    finiteBiorderDim r ≤ 1 ↔ IsBiorder r := by
  rw [← Nat.cast_le (α := ℕ∞), coe_finiteBiorderDim_eq_biorderDim, Nat.cast_one]
  exact biorderDim_le_one_iff

/-- Characterization of `finiteBiorderDim r = 1`. -/
theorem finiteBiorderDim_eq_one_iff {r : A → X → Prop} [Finite A] :
    finiteBiorderDim r = 1 ↔ IsBiorder r ∧ ∃ a : A, ∃ x : X, ¬ r a x := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_finiteBiorderDim_eq_biorderDim, Nat.cast_one]
  exact biorderDim_eq_one_iff

private lemma isTotal_concept_of_isBiorder {r : A → X → Prop} (hr : IsBiorder r) :
    Std.Total (α := Concept A X r) (· ≤ ·) := ⟨fun c d ↦ by
  by_contra hnot; push Not at hnot
  obtain ⟨a, hac, had⟩ := Set.not_subset.mp (mt Concept.extent_subset_extent_iff.mp hnot.1)
  obtain ⟨b, hbd, hbc⟩ := Set.not_subset.mp (mt Concept.extent_subset_extent_iff.mp hnot.2)
  rw [← d.lowerPolar_intent, mem_lowerPolar_iff] at had
  rw [← c.lowerPolar_intent, mem_lowerPolar_iff] at hbc
  push Not at had hbc
  obtain ⟨y, hyd, hnay⟩ := had; obtain ⟨x, hxc, hnbx⟩ := hbc
  exact (hr.ferrers (Concept.rel_extent_intent hac hxc)
    (Concept.rel_extent_intent hbd hyd)).elim hnay hnbx⟩

@[instance_reducible]
private noncomputable def linearOrderConceptOfIsBiorder {r : A → X → Prop} (hr : IsBiorder r) :
    LinearOrder (Concept A X r) := by
  classical
  have htot := (isTotal_concept_of_isBiorder hr).total
  exact
    { le_total := htot, toDecidableLE := Classical.decRel _
      min_def := fun a b ↦ by
        split_ifs with h
        · exact inf_eq_left.mpr h
        · exact inf_eq_right.mpr ((htot a b).resolve_left h)
      max_def := fun a b ↦ by
        split_ifs with h
        · exact sup_eq_right.mpr h
        · exact sup_eq_left.mpr ((htot a b).resolve_left h) }

/-- **Riguet's linear-threshold theorem**: $r$ is a biorder iff $r(a, x) \iff f(a) \le g(x)$
for maps $f : A \to L$, $g : X \to L$ into a linear order $L$. -/
theorem isBiorder_iff_exists_linearThreshold (r : A → X → Prop) :
    IsBiorder r ↔ ∃ (L : Type (max u v)) (_ : LinearOrder L) (f : A → L) (g : X → L),
      ∀ a : A, ∀ x : X, r a x ↔ f a ≤ g x :=
  ⟨fun hr ↦ ⟨Concept A X r, linearOrderConceptOfIsBiorder hr, Concept.ofObject r,
      Concept.ofAttribute r, fun _ _ ↦ Concept.ofObject_le_ofAttribute_iff.symm⟩,
    fun ⟨_, _, f, _, hfg⟩ ↦ isBiorder_iff.mpr fun a b x y hax hby ↦ (le_total (f a) (f b)).elim
      (fun hab ↦ Or.inl ((hfg a y).mpr (hab.trans ((hfg b y).mp hby))))
      fun hba ↦ Or.inr ((hfg b x).mpr (hba.trans ((hfg a x).mp hax)))⟩

@[instance_reducible]
private noncomputable def traceTieLinearOrder {α : Type*} [Finite α] (w : α → α → Prop)
    (hw : IsPreorder α w) (htot : Std.Total w) : LinearOrder α := by
  classical
  let _ := Fintype.ofFinite α; let tie := Fintype.equivFin α
  exact
    { le := fun a b ↦ w a b ∧ (w b a → tie a ≤ tie b)
      le_refl := fun a ↦ ⟨hw.refl a, fun _ ↦ le_rfl⟩
      le_trans := fun a b c hab hbc ↦ ⟨hw.trans a b c hab.1 hbc.1, fun hca ↦
        le_trans (hab.2 (hw.trans b c a hbc.1 hca)) (hbc.2 (hw.trans c a b hca hab.1))⟩
      le_antisymm := fun _ _ hab hba ↦ tie.injective (le_antisymm (hab.2 hba.1) (hba.2 hab.1))
      le_total := fun a b ↦ (htot.total a b).elim
        (fun hab ↦ by_cases (fun hba' : w b a ↦ (le_total (tie a) (tie b)).elim
          (fun h ↦ Or.inl ⟨hab, fun _ ↦ h⟩) (fun h ↦ Or.inr ⟨hba', fun _ ↦ h⟩))
          fun hba' ↦ Or.inl ⟨hab, fun h ↦ (hba' h).elim⟩)
        fun hba ↦ by_cases (fun hab' : w a b ↦ (le_total (tie a) (tie b)).elim
          (fun h ↦ Or.inl ⟨hab', fun _ ↦ h⟩) (fun h ↦ Or.inr ⟨hba, fun _ ↦ h⟩))
          fun hab' ↦ Or.inr ⟨hba, fun h ↦ (hab' h).elim⟩
      toDecidableLE := Classical.decRel _ }

private lemma not_mem_downward_finset_iff_card_le {n : ℕ} (L : Finset (Fin n))
    (hdown : ∀ a b : Fin n, a ≤ b → b ∈ L → a ∈ L) (j : Fin n) : j ∉ L ↔ L.card ≤ (j : ℕ) := by
  refine ⟨fun hj ↦ (Finset.card_le_card fun a ha ↦ Finset.mem_Iio.mpr <|
      lt_of_not_ge fun hja ↦ hj (hdown j a hja ha)).trans_eq (Fin.card_Iio j), fun hle hj ↦ ?_⟩
  have := (Fin.card_Iic j).symm.trans_le
    (Finset.card_le_card fun a ha ↦ hdown a j (Finset.mem_Iic.mp ha) hj); omega

/-- **Riguet's finite staircase theorem**: a relation on finite types is a biorder iff rows and
columns admit orderings $e_A, e_X$ and monotone $\mathrm{step} : \mathrm{Fin}\,|A| \to \mathbb{N}$
with $r(e_A(i), e_X(j)) \iff \mathrm{step}(i) \le j$. -/
theorem isBiorder_iff_exists_staircase {A X : Type*} [Finite A] [Finite X] (r : A → X → Prop) :
    IsBiorder r ↔
      ∃ (eA : Fin (Nat.card A) ≃ A) (eX : Fin (Nat.card X) ≃ X)
        (step : Fin (Nat.card A) → ℕ),
        Monotone step ∧ (∀ i, step i ≤ Nat.card X) ∧
          ∀ i : Fin (Nat.card A), ∀ j : Fin (Nat.card X), r (eA i) (eX j) ↔ step i ≤ (j : ℕ) := by
  refine ⟨fun hr ↦ ?_, fun ⟨eA, eX, step, hmono, _,
    hstep⟩ ↦ isBiorder_iff.mpr fun a b x y hax hby ↦ ?_⟩
  · classical
    let _ : LinearOrder A :=
      traceTieLinearOrder (weakLeftTrace r) (isPreorder_weakLeftTrace r) hr.total_weakLeftTrace
    let _ : LinearOrder X :=
      traceTieLinearOrder (weakRightTrace r) (isPreorder_weakRightTrace r) hr.total_weakRightTrace
    let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite X
    let isoA : Fin (Nat.card A) ≃o A := Fintype.orderIsoFinOfCardEq A Nat.card_eq_fintype_card.symm
    let isoX : Fin (Nat.card X) ≃o X := Fintype.orderIsoFinOfCardEq X Nat.card_eq_fintype_card.symm
    let negRow : Fin (Nat.card A) → Finset (Fin (Nat.card X)) :=
      fun i ↦ Finset.univ.filter fun j ↦ ¬ r (isoA i) (isoX j)
    refine ⟨isoA.toEquiv, isoX.toEquiv, fun i ↦ (negRow i).card,
      fun i₁ i₂ hii' ↦ Finset.card_le_card fun j hj ↦ by
        simp only [negRow, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact fun hr₂ ↦ hj (r_of_weakLeftTrace_of_r (isoA.monotone hii').1 hr₂),
      fun i ↦ (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin (Nat.card X)),
      fun i j ↦ ?_⟩
    have hdown : ∀ a b : Fin (Nat.card X), a ≤ b → b ∈ negRow i → a ∈ negRow i := by
      intro a b hab hb
      simp only [negRow, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact fun hra ↦ hb (r_of_r_of_weakRightTrace hra (isoX.monotone hab).1)
    simpa only [OrderIso.coe_toEquiv, negRow, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] using not_mem_downward_finset_iff_card_le (negRow i) hdown j
  · have h1 := (hstep (eA.symm a) (eX.symm x)).mp (by simpa only [Equiv.apply_symm_apply] using hax)
    have h2 := (hstep (eA.symm b) (eX.symm y)).mp (by simpa only [Equiv.apply_symm_apply] using hby)
    exact (le_total (eA.symm a) (eA.symm b)).elim
      (fun hab ↦ Or.inl (by simpa only [Equiv.apply_symm_apply] using
        (hstep (eA.symm a) (eX.symm y)).mpr ((hmono hab).trans h2)))
      fun hba ↦ Or.inr (by simpa only [Equiv.apply_symm_apply] using
        (hstep (eA.symm b) (eX.symm x)).mpr ((hmono hba).trans h1))

private lemma exists_isFerrersRealizer_iff_hasChainProductEmbedding_concept (r : A → X → Prop)
    {d : ℕ} : (∃ F : Fin d → A → X → Prop, IsFerrersRealizer r F) ↔
      HasChainProductEmbedding (Concept A X r) d := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨fun i ↦ Concept A X (F i), fun i ↦ linearOrderConceptOfIsBiorder
      (hF.isBiorder i), ⟨OrderEmbedding.ofMapLEIff (fun c i ↦ Concept.ofObjects (F i) c.extent)
      fun c c' ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · rw [Pi.le_def]
    refine ⟨fun hcc' ↦ ?_, fun h i ↦ Concept.ofObjects_le_iff.mpr
      ((Concept.extent_subset_extent_iff.mpr h).trans (subset_lowerPolar_upperPolar _ _))⟩
    rw [← Concept.extent_subset_extent_iff]; intro a hac; by_contra hnac'
    rw [← c'.lowerPolar_intent, mem_lowerPolar_iff] at hnac'; push Not at hnac'
    obtain ⟨x, hxc', hnrax⟩ := hnac'
    have hex : ∃ i : Fin d, ¬ F i a x := by
      by_contra hall; push Not at hall; exact hnrax (hF.rel_iff.mpr hall)
    obtain ⟨i, hni⟩ := hex
    exact hni (Concept.rel_extent_intent
      ((Concept.extent_subset_extent_iff.mpr (hcc' i))
        (subset_lowerPolar_upperPolar (F i) c.extent hac))
      (mem_upperPolar_iff.mpr fun b hbc' ↦ (hF.rel_iff.mp (Concept.rel_extent_intent hbc' hxc')) i))
  · obtain ⟨L, hL⟩ := hasChainProductEmbedding_iff_exists_isRealizer.mp h
    refine ⟨fun i a x ↦ L i (Concept.ofObject r a) (Concept.ofAttribute r x),
      ⟨fun i ↦ isBiorder_iff.mpr fun a b x y hax hby ↦
        ((hL.isLinearOrder i).total (Concept.ofObject r a) (Concept.ofObject r b)).elim
          (fun hab ↦ Or.inl ((hL.isLinearOrder i).trans _ _ _ hab hby))
          fun hba ↦ Or.inr ((hL.isLinearOrder i).trans _ _ _ hba hax),
       fun _ _ ↦ by rw [← Concept.ofObject_le_ofAttribute_iff (r := r), hL.le_iff]⟩⟩

/-- **Cogis's Ferrers-dimension identity** (arbitrary universes):
`biorderDim r = orderDim (Concept A X r)`. -/
theorem riguetFerrersRelation_biorderDim_eq (r : A → X → Prop) :
    biorderDim r = orderDim (Concept A X r) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (le_top : orderDim (Concept A X r) ≤ ⊤) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne; rw [← hd]
      exact biorderDim_le_coe_iff.mpr
        ((exists_isFerrersRealizer_iff_hasChainProductEmbedding_concept r).mpr
          (orderDim_le_coe_iff.mp hd.ge))
  · rcases eq_or_lt_of_le (le_top : biorderDim r ≤ ⊤) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne; rw [← hd]
      exact orderDim_le_coe_iff.mpr
        ((exists_isFerrersRealizer_iff_hasChainProductEmbedding_concept r).mp
          (biorderDim_le_coe_iff.mp hd.ge))

/-- **Cogis's Ferrers-dimension identity** (finite case). -/
theorem finiteBiorderDim_eq_posetDim_concept (r : A → X → Prop)
    [Finite A] [Finite (Concept A X r)] : finiteBiorderDim r = posetDim (Concept A X r) := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_finiteBiorderDim_eq_biorderDim, coe_posetDim_eq_orderDim,
    riguetFerrersRelation_biorderDim_eq]

/-- **Poset specialization of Cogis's identity**: `biorderDim (· ≤ ·) = orderDim P`. -/
@[simp] theorem biorderDim_le_eq_orderDim (P : Type u) [PartialOrder P] :
    biorderDim (· ≤ · : P → P → Prop) = orderDim P :=
  (riguetFerrersRelation_biorderDim_eq (· ≤ · : P → P → Prop)).trans (orderDim_dedekindCut_eq P)

/-- **Finite poset specialization of Cogis's identity**: `finiteBiorderDim (· ≤ ·) = posetDim P`. -/
@[simp] theorem finiteBiorderDim_le_eq_posetDim (P : Type u) [PartialOrder P] [Finite P] :
    finiteBiorderDim (· ≤ · : P → P → Prop) = posetDim P := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_finiteBiorderDim_eq_biorderDim, coe_posetDim_eq_orderDim, biorderDim_le_eq_orderDim]
end RiguetFerrers
/-! ### 6. Concrete Positive and Negative Non-Vacuity Witnesses -/
section Witnesses
/-- The four-element diamond `Fin 2 × Fin 2` is conjugate-comparable. -/
theorem isConjugateComparable_fin_two_prod : IsConjugateComparable (Fin 2 × Fin 2) :=
  posetDimTwo_iff_conjugateComparability.mp (by rw [posetDim_fin_two_prod_fin_two])

/-- Permutation realization witnessing `Fin 2 × Fin 2 ≃o PermutationPoset π`. -/
theorem exists_perm_orderIso_fin_two_prod : ∃ π : Equiv.Perm (Fin (Nat.card (Fin 2 × Fin 2))),
    Nonempty ((Fin 2 × Fin 2) ≃o PermutationPoset π) :=
  posetDim_le_two_iff_exists_orderIso_permutationPoset.mp (by rw [posetDim_fin_two_prod_fin_two])

/-- The Dedekind–MacNeille completion of `Fin 2 × Fin 2` admits a planar Hasse diagram. -/
theorem isPlanarOrder_dedekindCut_fin_two_prod : IsPlanarHasseOrder (DedekindCut (Fin 2 × Fin 2)) :=
  ((posetDim_le_two_tfae (Fin 2 × Fin 2)).out 1 4).mp (by rw [posetDim_fin_two_prod_fin_two])

/-- The permutation poset of `Equiv.swap (0 : Fin 2) 1` has order dimension $2$. -/
theorem posetDim_permutationPoset_swap_fin_two :
    posetDim (PermutationPoset (Equiv.swap (0 : Fin 2) 1)) = 2 := by
  refine le_antisymm (posetDim_permutationPoset_le_two _) (two_le_posetDim_iff.mpr ?_)
  have hinc := ((permutationPoset_twoRealizer_inversion
    (Equiv.swap (0 : Fin 2) 1)).2 ⟨0⟩ ⟨1⟩).mpr (Or.inl ⟨by decide, by decide⟩)
  exact ⟨⟨0⟩, ⟨1⟩, hinc.not_le, hinc.not_ge⟩

/-- The six-element standard example $S_3$ has order dimension $3 > 2$. -/
theorem not_posetDim_le_two_standardExample_three : ¬ posetDim (StandardExample 3) ≤ 2 := by
  rw [posetDim_standardExample (by omega : 2 ≤ 3)]; omega

/-- $S_3$ fails conjugate comparability. -/
theorem not_isConjugateComparable_standardExample_three :
    ¬ IsConjugateComparable (StandardExample 3) :=
  mt posetDimTwo_iff_conjugateComparability.mpr not_posetDim_le_two_standardExample_three

/-- $S_3$ is not order-isomorphic to any permutation poset. -/
theorem not_exists_perm_orderIso_standardExample_three :
    ¬ ∃ π : Equiv.Perm (Fin (Nat.card (StandardExample 3))),
      Nonempty (StandardExample 3 ≃o PermutationPoset π) :=
  mt posetDim_le_two_iff_exists_orderIso_permutationPoset.mpr
    not_posetDim_le_two_standardExample_three

/-- The Dedekind–MacNeille completion of $S_3$ is not planar. -/
theorem not_isPlanarOrder_dedekindCut_standardExample_three :
    ¬ IsPlanarHasseOrder (DedekindCut (StandardExample 3)) :=
  mt ((posetDim_le_two_tfae (StandardExample 3)).out 1 4).mpr
    not_posetDim_le_two_standardExample_three

/-- Inequality `(· ≠ ·)` on `Fin 3` is not a biorder. -/
theorem not_isBiorder_ne_fin_three : ¬ IsBiorder (fun x y : Fin 3 ↦ x ≠ y) := fun h ↦
  (h.ferrers (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 0)).elim
    (fun h00 ↦ h00 rfl) fun h11 ↦ h11 rfl

/-- For every $n \in \mathbb{N}$, inequality `(· ≠ ·)` on `Fin n` has Ferrers dimension $n$. -/
theorem finiteBiorderDim_ne_fin (n : ℕ) : finiteBiorderDim (fun x y : Fin n ↦ x ≠ y) = n := by
  refine le_antisymm (le_trans (finiteBiorderDim_le_natCard_left _) (by simp)) ?_
  obtain ⟨F, hF⟩ := exists_isFerrersRealizer_finiteBiorderDim (fun x y : Fin n ↦ x ≠ y)
  have hex : ∀ x : Fin n, ∃ i : Fin (finiteBiorderDim (fun x y : Fin n ↦ x ≠ y)), ¬ F i x x :=
    fun x ↦ by by_contra hall; push Not at hall; exact (hF.rel_iff.mpr hall) rfl
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun x y hxy ↦ by
    by_contra hne
    exact ((hF.isBiorder (idx x)).ferrers ((hF.rel_iff.mp hne) (idx x))
      (hxy ▸ (hF.rel_iff.mp (Ne.symm hne)) (idx y))).elim (hidx x) fun hyy ↦ hidx y (hxy ▸ hyy)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective idx hinj

/-- Inequality `(· ≠ ·)` on `Fin 3` has `finiteBiorderDim = 3`. -/
theorem finiteBiorderDim_ne_fin_three :
    finiteBiorderDim (fun x y : Fin 3 ↦ x ≠ y) = 3 := finiteBiorderDim_ne_fin 3

/-- Inequality `(· ≠ ·)` on `Fin 3` has `biorderDim = 3`. -/
theorem biorderDim_ne_fin_three : biorderDim (fun x y : Fin 3 ↦ x ≠ y) = 3 := by
  rw [← coe_finiteBiorderDim_eq_biorderDim, finiteBiorderDim_ne_fin_three]; rfl

/-- Strict inequality `(<)` on any nonempty linear order has Ferrers dimension $1$. -/
theorem biorderDim_lt_of_linearOrder (α : Type*) [LinearOrder α] [Nonempty α] :
    biorderDim (· < · : α → α → Prop) = 1 :=
  let ⟨a⟩ := ‹Nonempty α›; biorderDim_eq_one_iff.mpr ⟨isBiorder_lt, a, a, lt_irrefl a⟩
end Witnesses
end PaperLib.Order.FerrersEtaAlphaSucc
end
