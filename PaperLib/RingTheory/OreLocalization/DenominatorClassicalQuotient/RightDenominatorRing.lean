module

public import PaperLib.RingTheory.OreLocalization.DenominatorSet
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import PaperLib.RingTheory.OreLocalization.Basic
import PaperLib.RingTheory.OreLocalization.IdealExtension
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Submonoid.MulOpposite
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OreLocalization.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Right Denominator Sets, Classical Right Quotient Rings, and Left Flatness

Extensions to `OreLocalization` and `RingHom` under standard Lean axioms: right Ore and right
reversibility transport for `OreLocalization.{SatisfiesRightOre, IsRightDenominatorSet,
rightAssocIdeal}`, the Gabriel–Ore criterion for right rings of fractions
`OreLocalization.IsRightFractionRing` and `OreLocalization.RightOreQuotient`, finite-family common
right denominators, the $S$-saturated right-ideal order isomorphism `rightIdealOrderIso`, left
flatness `RingHom.IsLeftFlat` via `TauCeti.BalancedTensorProduct`, uniqueness and existence of
classical right quotient rings (`OreLocalization.IsRightOreLocalization R⁰` and
`OreLocalization.HasRightClassicalQuotient`), and concrete positive/negative witnesses.
-/

public section

open scoped nonZeroDivisors OreLocalization

universe u v w

/-! ### 1. Right Ore, Right Reversibility, and Right Denominator API -/

namespace OreLocalization

section SubmonoidConditions

variable {R : Type u} [Ring R]

/-- Every submonoid of a commutative ring satisfies `OreLocalization.SatisfiesRightOre`. -/
theorem satisfiesRightOre_of_commRing {A : Type u} [CommRing A] (S : Submonoid A) :
    SatisfiesRightOre S := fun r s ↦ ⟨r, s, mul_comm r (s : A)⟩

/-- Ring isomorphisms preserve `OreLocalization.SatisfiesRightOre`. -/
theorem SatisfiesRightOre.map_ringEquiv {R' : Type v} [Ring R'] (e : R ≃+* R')
    {S : Submonoid R} (hS : SatisfiesRightOre S) :
    SatisfiesRightOre (S.map e.toMonoidHom) := by
  rintro r' ⟨_, s, hs, rfl⟩; rcases hS (e.symm r') ⟨s, hs⟩ with ⟨a, s', heq⟩
  exact ⟨e a, ⟨e s', s', s'.2, rfl⟩, by simpa using congr_arg e heq⟩

/-- Transport of `OreLocalization.SatisfiesRightOre` across a ring isomorphism. -/
theorem satisfiesRightOre_map_ringEquiv_iff {R' : Type v} [Ring R'] (e : R ≃+* R')
    (S : Submonoid R) :
    SatisfiesRightOre (S.map e.toMonoidHom) ↔ SatisfiesRightOre S :=
  ⟨fun h ↦ (by ext; simp : (S.map e.toMonoidHom).map e.symm.toMonoidHom = S) ▸
    h.map_ringEquiv e.symm, fun h ↦ h.map_ringEquiv e⟩

/-- Every regular submonoid is right reversible: `leftTorsionSet S ⊆ rightTorsionSet S`. -/
theorem leftTorsionSet_subset_rightTorsionSet_of_isRegularSubmonoid {S : Submonoid R}
    (hreg : IsRegularSubmonoid S) : leftTorsionSet S ⊆ rightTorsionSet S := by
  intro r hr
  rcases mem_leftTorsionSet_iff.mp hr with ⟨s, hsr⟩
  exact mem_rightTorsionSet_iff.mpr ⟨1, by simp [(mem_nonZeroDivisors_iff.mp (hreg s.2)).1 r hsr]⟩

/-- Every submonoid of a commutative ring satisfies `leftTorsionSet S ⊆ rightTorsionSet S`. -/
theorem leftTorsionSet_subset_rightTorsionSet_of_commRing {A : Type u} [CommRing A]
    (S : Submonoid A) : leftTorsionSet S ⊆ rightTorsionSet S := fun r hr ↦ by
  rcases mem_leftTorsionSet_iff.mp hr with ⟨s, hsr⟩
  exact mem_rightTorsionSet_iff.mpr ⟨s, by rwa [mul_comm]⟩

/-- Transport of right reversibility (`leftTorsionSet S ⊆ rightTorsionSet S`) across a ring
isomorphism. -/
theorem leftTorsionSet_subset_rightTorsionSet_map_ringEquiv_iff {R' : Type v} [Ring R']
    (e : R ≃+* R') (S : Submonoid R) :
    leftTorsionSet (S.map e.toMonoidHom) ⊆ rightTorsionSet (S.map e.toMonoidHom) ↔
      leftTorsionSet S ⊆ rightTorsionSet S := by
  constructor
  · intro h r hr
    rcases mem_leftTorsionSet_iff.mp hr with ⟨s, hsr⟩
    have hr' : e r ∈ leftTorsionSet (S.map e.toMonoidHom) :=
      mem_leftTorsionSet_iff.mpr ⟨⟨e s, s, s.2, rfl⟩, by simpa [← map_mul] using congr_arg e hsr⟩
    rcases mem_rightTorsionSet_iff.mp (h hr') with ⟨⟨_, s', hs', rfl⟩, hmul⟩
    exact mem_rightTorsionSet_iff.mpr ⟨⟨s', hs'⟩, e.injective (by simpa using hmul)⟩
  · intro h r' hr'
    rcases mem_leftTorsionSet_iff.mp hr' with ⟨⟨_, s, hs, rfl⟩, hsr⟩
    have h0 : (s : R) * e.symm r' = 0 := e.injective (by simpa using hsr)
    rcases mem_rightTorsionSet_iff.mp (h (mem_leftTorsionSet_iff.mpr ⟨⟨s, hs⟩, h0⟩)) with
      ⟨s', hrs'⟩
    exact mem_rightTorsionSet_iff.mpr ⟨⟨e s', s', s'.2, rfl⟩, by simpa using congr_arg e hrs'⟩

namespace IsRightDenominatorSet

variable {S : Submonoid R}

/-- Projection from `IsRightDenominatorSet S` to `IsMultiplicativeSet S`. -/
lemma isMultiplicativeSet (hS : IsRightDenominatorSet S) : IsMultiplicativeSet S := hS.1

/-- A right denominator set excludes `0`. -/
lemma zero_notMem (hS : IsRightDenominatorSet S) : (0 : R) ∉ S := hS.1

/-- Any ring admitting a right denominator set is nontrivial. -/
theorem nontrivial (hS : IsRightDenominatorSet S) : Nontrivial R :=
  nontrivial_of_isMultiplicativeSet hS.isMultiplicativeSet

/-- Projection from `IsRightDenominatorSet S` to `SatisfiesRightOre S`. -/
lemma satisfiesRightOre (hS : IsRightDenominatorSet S) : SatisfiesRightOre S := hS.2.1

/-- Projection from `IsRightDenominatorSet S` to `leftTorsionSet S ⊆ rightTorsionSet S`. -/
lemma leftTorsionSet_subset (hS : IsRightDenominatorSet S) :
    leftTorsionSet S ⊆ rightTorsionSet S := hS.2.2

end IsRightDenominatorSet

/-- Characterization of right denominator sets via `0 ∉ S` and opposite `OreLocalization.OreSet`. -/
theorem isRightDenominatorSet_iff_zero_notMem_and_nonempty_oreSet_op {S : Submonoid R} :
    IsRightDenominatorSet S ↔ (0 : R) ∉ S ∧ Nonempty (OreSet S.op) := by
  rw [isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite,
    isLeftDenominatorSet_iff_nonempty_oreSet]; rfl

/-- Every regular right Ore submonoid of a nontrivial ring is a right denominator set. -/
theorem isRightDenominatorSet_of_isRegularSubmonoid [Nontrivial R] {S : Submonoid R}
    (hreg : IsRegularSubmonoid S) (hore : SatisfiesRightOre S) :
    IsRightDenominatorSet S :=
  ⟨fun h0 ↦ one_ne_zero ((mem_nonZeroDivisors_iff.mp (hreg h0)).1 1 (zero_mul 1)),
    hore, leftTorsionSet_subset_rightTorsionSet_of_isRegularSubmonoid hreg⟩

/-- Transport of `IsRightDenominatorSet` across a ring isomorphism. -/
theorem isRightDenominatorSet_map_ringEquiv_iff {R' : Type v} [Ring R'] (e : R ≃+* R')
    (S : Submonoid R) :
    IsRightDenominatorSet (S.map e.toMonoidHom) ↔ IsRightDenominatorSet S := by
  rw [isRightDenominatorSet_iff, isRightDenominatorSet_iff, isMultiplicativeSet_iff,
    isMultiplicativeSet_iff, satisfiesRightOre_map_ringEquiv_iff,
    leftTorsionSet_subset_rightTorsionSet_map_ringEquiv_iff]
  refine and_congr_left fun _ ↦ not_congr
    ⟨fun ⟨s, hs, hs0⟩ ↦ (e.injective (by simpa using hs0) : s = 0) ▸ hs,
      fun h0 ↦ ⟨0, h0, map_zero e⟩⟩

/-- Monotonicity of `rightAssocIdeal` with respect to inclusion of right Ore submonoids. -/
theorem rightAssocIdeal_mono {S T : Submonoid R} (hS : SatisfiesRightOre S)
    (hT : SatisfiesRightOre T) (hST : S ≤ T) : rightAssocIdeal hS ≤ rightAssocIdeal hT :=
  fun _ hr ↦ let ⟨s, hrs⟩ := mem_rightTorsionSet_iff.mp ((mem_rightAssocIdeal_iff hS).mp hr)
  (mem_rightAssocIdeal_iff hT).mpr (mem_rightTorsionSet_iff.mpr ⟨⟨s.1, hST s.2⟩, hrs⟩)

/-- The right associated torsion ideal of a right denominator set is disjoint from $S$. -/
theorem disjoint_rightAssocIdeal {S : Submonoid R} (hS : IsRightDenominatorSet S) :
    Disjoint (rightAssocIdeal hS.satisfiesRightOre : Set R) (S : Set R) :=
  Set.disjoint_left.mpr fun _ hr hrs ↦
    let ⟨s, hrs0⟩ := mem_rightTorsionSet_iff.mp ((mem_rightAssocIdeal_iff _).mp hr)
    hS.zero_notMem (hrs0 ▸ S.mul_mem hrs s.2)

/-- For a right Ore and right reversible submonoid $S$, `rightAssocIdeal` vanishes iff $S$ is
regular. -/
theorem rightAssocIdeal_eq_bot_iff_isRegularSubmonoid {S : Submonoid R}
    (hore : SatisfiesRightOre S) (hrev : leftTorsionSet S ⊆ rightTorsionSet S) :
    rightAssocIdeal hore = ⊥ ↔ IsRegularSubmonoid S :=
  ⟨fun hbot s hs ↦ mem_nonZeroDivisors_iff.mpr
    ⟨fun r hsr ↦ by
      rcases mem_rightTorsionSet_iff.mp (hrev (mem_leftTorsionSet_iff.mpr ⟨⟨s, hs⟩, hsr⟩)) with
        ⟨s', hrs'⟩
      have hr : r ∈ rightAssocIdeal hore :=
        (mem_rightAssocIdeal_iff hore).mpr (mem_rightTorsionSet_iff.mpr ⟨s', hrs'⟩)
      rwa [hbot, TwoSidedIdeal.mem_bot] at hr,
     fun r hrs ↦ by
      have hr : r ∈ rightAssocIdeal hore :=
        (mem_rightAssocIdeal_iff hore).mpr (mem_rightTorsionSet_iff.mpr ⟨⟨s, hs⟩, hrs⟩)
      rwa [hbot, TwoSidedIdeal.mem_bot] at hr⟩,
   fun hreg ↦ by
    ext r; simp only [mem_rightAssocIdeal_iff, mem_rightTorsionSet_iff, TwoSidedIdeal.mem_bot]
    exact ⟨fun ⟨s, hrs⟩ ↦ (mem_nonZeroDivisors_iff.mp (hreg s.2)).2 r hrs, fun hr ↦ ⟨1,
      by simp [hr]⟩⟩⟩

end SubmonoidConditions

/-! ### 2. Gabriel–Ore Criterion and Canonical Right Ring of Fractions -/

section RightFractionRing

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- A ring homomorphism $h : R \to Q$ realizes $Q$ as a right ring of fractions of $R$ at $S$
(Gabriel–Ore criterion, without assuming injectivity of $h$). -/
def IsRightFractionRing (S : Submonoid R) (h : R →+* Q) : Prop :=
  (∀ s : S, IsUnit (h s)) ∧
  (∀ q : Q, ∃ (r : R) (s : S), q * h s = h r) ∧
  (∀ r : R, h r = 0 ↔ ∃ s : S, r * (s : R) = 0)

/-- Definitional unfolding of `IsRightFractionRing`. -/
theorem isRightFractionRing_def (S : Submonoid R) (h : R →+* Q) :
    IsRightFractionRing S h =
      ((∀ s : S, IsUnit (h s)) ∧
       (∀ q : Q, ∃ (r : R) (s : S), q * h s = h r) ∧
       (∀ r : R, h r = 0 ↔ ∃ s : S, r * (s : R) = 0)) := (rfl)

/-- Characterization of `IsRightFractionRing`. -/
@[simp, grind =]
theorem isRightFractionRing_iff {S : Submonoid R} {h : R →+* Q} :
    IsRightFractionRing S h ↔
      (∀ s : S, IsUnit (h s)) ∧
      (∀ q : Q, ∃ (r : R) (s : S), q * h s = h r) ∧
      (∀ r : R, h r = 0 ↔ ∃ s : S, r * (s : R) = 0) := Iff.rfl

/-- Elements of $S$ map to units under a right fraction ring homomorphism. -/
theorem IsRightFractionRing.isUnit {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (s : S) : IsUnit (h s) := hh.1 s

/-- Every element of a right ring of fractions admits a right denominator from $S$. -/
theorem IsRightFractionRing.exists_mul_eq {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (q : Q) : ∃ (r : R) (s : S), q * h s = h r := hh.2.1 q

/-- Exact kernel characterization of a right fraction ring homomorphism. -/
theorem IsRightFractionRing.map_eq_zero_iff {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (r : R) : h r = 0 ↔ ∃ s : S, r * (s : R) = 0 := hh.2.2 r

/-- A submonoid admitting a right ring of fractions satisfies `SatisfiesRightOre`. -/
theorem IsRightFractionRing.satisfiesRightOre {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) : SatisfiesRightOre S := by
  intro r s
  rcases hh.isUnit s with ⟨u, hu⟩
  rcases hh.exists_mul_eq ((u⁻¹ : Qˣ) * h r) with ⟨r', s', hq⟩
  have hmul := congr_arg (fun x ↦ (u : Q) * x) hq
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, hu] at hmul
  have hsub : h (r * (s' : R) - (s : R) * r') = 0 := by
    rw [map_sub, map_mul, map_mul, hmul, sub_self]
  rcases (hh.map_eq_zero_iff _).mp hsub with ⟨t, ht⟩
  exact ⟨r' * t, s' * t, sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using ht)⟩

/-- A submonoid admitting a right ring of fractions is right reversible. -/
theorem IsRightFractionRing.leftTorsionSet_subset_rightTorsionSet {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) : leftTorsionSet S ⊆ rightTorsionSet S := by
  intro r hr
  rcases mem_leftTorsionSet_iff.mp hr with ⟨s, hsr⟩
  rcases hh.isUnit s with ⟨u, hu⟩
  have h0 : (u : Q) * h r = 0 := by rw [hu, ← map_mul, hsr, map_zero]
  exact mem_rightTorsionSet_iff.mpr ((hh.map_eq_zero_iff r).mp (u.isUnit.mul_right_eq_zero.mp h0))

/-- Any right ring of fractions yields `Nonempty (OreLocalization.OreSet S.op)`. -/
theorem IsRightFractionRing.nonempty_oreSet_op {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) : Nonempty (OreSet S.op) := by
  rw [nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset]
  refine ⟨satisfiesRightOre_iff_satisfiesLeftOre_op.mp hh.satisfiesRightOre, fun x hx ↦ ?_⟩
  rw [mem_leftTorsionSet_op_iff]
  rw [mem_rightTorsionSet_op_iff] at hx
  exact hh.leftTorsionSet_subset_rightTorsionSet hx

/-- Post-composition with a `RingEquiv` preserves `IsRightFractionRing`. -/
theorem IsRightFractionRing.comp_ringEquiv {Q' : Type w} [Ring Q'] {S : Submonoid R}
    {h : R →+* Q} (hh : IsRightFractionRing S h) (e : Q ≃+* Q') :
    IsRightFractionRing S (e.toRingHom.comp h) :=
  ⟨fun s ↦ (hh.isUnit s).map e.toRingHom, fun q' ↦ by
    rcases hh.exists_mul_eq (e.symm q') with ⟨r, s, hrs⟩
    exact ⟨r, s, by simpa using congr_arg e hrs⟩, fun r ↦ by simp [hh.map_eq_zero_iff]⟩

/-- A submonoid $S \le R$ admits a right ring of fractions in the same universe as $R$. -/
def HasRightFractionRing (S : Submonoid R) : Prop :=
  ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q), IsRightFractionRing S h

/-- Definitional unfolding of `HasRightFractionRing`. -/
theorem hasRightFractionRing_def (S : Submonoid R) :
    HasRightFractionRing S =
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q), IsRightFractionRing S h := (rfl)

/-- Characterization of `HasRightFractionRing`. -/
@[simp, grind =]
theorem hasRightFractionRing_iff {S : Submonoid R} :
    HasRightFractionRing S ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q), IsRightFractionRing S h := Iff.rfl

/-- Canonical right ring of fractions
$R S^{-1} := (R^{\mathrm{op}}[(S^{\mathrm{op}})^{-1}])^{\mathrm{op}}$. -/
abbrev RightOreQuotient (S : Submonoid R) [OreSet S.op] : Type u :=
  (OreLocalization S.op Rᵐᵒᵖ)ᵐᵒᵖ

/-- Canonical localization homomorphism $R \to R S^{-1}$. -/
def rightFractionHom (S : Submonoid R) [OreSet S.op] : R →+* RightOreQuotient S where
  toFun r := MulOpposite.op (numeratorRingHom (S := S.op) (MulOpposite.op r))
  map_one' := by rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
  map_mul' a b := by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
  map_add' a b := by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]

/-- Evaluation formula for `rightFractionHom`. -/
@[simp, grind =]
theorem rightFractionHom_apply (S : Submonoid R) [OreSet S.op] (r : R) :
    rightFractionHom S r =
      MulOpposite.op (numeratorRingHom (S := S.op) (MulOpposite.op r)) := (rfl)

/-- Right fraction $r s^{-1} \in R S^{-1}$. -/
def rightFrac (S : Submonoid R) [OreSet S.op] (r : R) (s : S) : RightOreQuotient S :=
  MulOpposite.op ((MulOpposite.op r) /ₒ (⟨MulOpposite.op (s : R), s.2⟩ : S.op))

/-- Definitional unfolding of `rightFrac`. -/
theorem rightFrac_def (S : Submonoid R) [OreSet S.op] (r : R) (s : S) :
    rightFrac S r s =
      MulOpposite.op ((MulOpposite.op r) /ₒ (⟨MulOpposite.op (s : R), s.2⟩ : S.op)) := (rfl)

/-- Right fraction with denominator $1$ equals `rightFractionHom`. -/
@[simp, grind =]
theorem rightFrac_one (S : Submonoid R) [OreSet S.op] (r : R) :
    rightFrac S r 1 = rightFractionHom S r := (rfl)

/-- Clearing the right denominator: $(r s^{-1}) \cdot h(s) = h(r)$. -/
@[grind =]
theorem rightFrac_mul_rightFractionHom (S : Submonoid R) [OreSet S.op] (r : R) (s : S) :
    rightFrac S r s * rightFractionHom S s = rightFractionHom S r := by
  change MulOpposite.op
    (((⟨MulOpposite.op (s : R), s.2⟩ : S.op) : Rᵐᵒᵖ) /ₒ (1 : S.op) *
      ((MulOpposite.op r) /ₒ (⟨MulOpposite.op (s : R), s.2⟩ : S.op))) =
    MulOpposite.op ((MulOpposite.op r) /ₒ (1 : S.op))
  rw [OreLocalization.mul_cancel]

/-- Right inverse identity $h(s) \cdot (1 s^{-1}) = 1$. -/
@[grind =]
theorem rightFractionHom_mul_rightFrac_one (S : Submonoid R) [OreSet S.op] (s : S) :
    rightFractionHom S s * rightFrac S 1 s = 1 := by
  change MulOpposite.op
    (((1 : Rᵐᵒᵖ) /ₒ (⟨MulOpposite.op (s : R), s.2⟩ : S.op)) *
      (((⟨MulOpposite.op (s : R), s.2⟩ : S.op) : Rᵐᵒᵖ) /ₒ (1 : S.op))) = 1
  rw [OreLocalization.one_div_mul, one_mul, OreLocalization.div_eq_one, MulOpposite.op_one]

/-- Exact vanishing criterion for `rightFractionHom`. -/
@[grind =]
theorem rightFractionHom_eq_zero_iff (S : Submonoid R) [OreSet S.op] {r : R} :
    rightFractionHom S r = 0 ↔ ∃ s : S, r * (s : R) = 0 := by
  rw [rightFractionHom_apply, MulOpposite.op_eq_zero_iff, numeratorRingHom_eq_zero_iff,
    mem_leftTorsionSet_op_iff, MulOpposite.unop_op, mem_rightTorsionSet_iff]

/-- The kernel of `rightFractionHom S` is `rightAssocIdeal`. -/
theorem ker_rightFractionHom {S : Submonoid R} (hS : SatisfiesRightOre S) [OreSet S.op] :
    TwoSidedIdeal.ker (rightFractionHom S) = rightAssocIdeal hS := by
  ext r; rw [TwoSidedIdeal.mem_ker, rightFractionHom_eq_zero_iff, mem_rightAssocIdeal_iff,
    mem_rightTorsionSet_iff]

/-- `rightFractionHom S` makes `RightOreQuotient S` a right ring of fractions. -/
theorem isRightFractionRing_rightFractionHom (S : Submonoid R) [OreSet S.op] :
    IsRightFractionRing S (rightFractionHom S) := by
  refine ⟨fun s ↦ ⟨⟨rightFractionHom S s, rightFrac S 1 s,
    rightFractionHom_mul_rightFrac_one S s, by rw [rightFrac_mul_rightFractionHom, map_one]⟩, rfl⟩,
    fun q ↦ ?_, fun _ ↦ rightFractionHom_eq_zero_iff S⟩
  obtain ⟨r, s, hq⟩ : ∃ (r : Rᵐᵒᵖ) (s : S.op), q.unop = r /ₒ s :=
    OreLocalization.ind (fun r s ↦ ⟨r, s, rfl⟩) q.unop
  have hq' : q = rightFrac S r.unop ⟨s.1.unop, s.2⟩ :=
    MulOpposite.unop_injective (by simpa [rightFrac_def] using hq)
  exact ⟨r.unop, ⟨s.1.unop, s.2⟩, by rw [hq', rightFrac_mul_rightFractionHom]⟩

private noncomputable def opUnitMonoidHom {T : Type w} [Ring T] (S : Submonoid R)
    (f : R →+* T) (hf : ∀ s : S, IsUnit (f s)) : S.op →* Tᵐᵒᵖˣ where
  toFun s := (hf ⟨s.1.unop, s.2⟩).op.unit
  map_one' := by ext; change MulOpposite.op (f 1) = 1; simp
  map_mul' a b := by
    ext
    change MulOpposite.op (f (b.1.unop * a.1.unop)) =
      MulOpposite.op (f a.1.unop) * MulOpposite.op (f b.1.unop)
    rw [map_mul, MulOpposite.op_mul]

private theorem opUnitMonoidHom_spec {T : Type w} [Ring T] (S : Submonoid R)
    (f : R →+* T) (hf : ∀ s : S, IsUnit (f s)) (s : S.op) :
    RingHom.op f s = ((opUnitMonoidHom S f hf s : Tᵐᵒᵖˣ) : Tᵐᵒᵖ) :=
  ((hf ⟨s.1.unop, s.2⟩).op.unit_spec).symm

private noncomputable def liftRightFractionOpHom {T : Type w} [Ring T] (S : Submonoid R)
    [OreSet S.op] (f : R →+* T) (hf : ∀ s : S, IsUnit (f s)) :
    OreLocalization S.op Rᵐᵒᵖ →+* Tᵐᵒᵖ :=
  universalHom (RingHom.op f) (opUnitMonoidHom S f hf) (opUnitMonoidHom_spec S f hf)

/-- Universal property of `RightOreQuotient S`: any ring homomorphism inverting $S$ factors
uniquely through `rightFractionHom S`. -/
noncomputable def liftRightFractionHom {T : Type w} [Ring T] (S : Submonoid R)
    [OreSet S.op] (f : R →+* T) (hf : ∀ s : S, IsUnit (f s)) :
    RightOreQuotient S →+* T where
  toFun q := (liftRightFractionOpHom S f hf q.unop).unop
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Commutativity of `liftRightFractionHom` with `rightFractionHom`. -/
@[grind =]
theorem liftRightFractionHom_rightFractionHom {T : Type w} [Ring T] (S : Submonoid R)
    [OreSet S.op] (f : R →+* T) (hf : ∀ s : S, IsUnit (f s)) (r : R) :
    liftRightFractionHom S f hf (rightFractionHom S r) = f r := by
  change (liftRightFractionOpHom S f hf (numeratorHom (MulOpposite.op r))).unop = f r
  dsimp only [liftRightFractionOpHom]; rw [universalHom_commutes]; rfl

/-- Evaluation of `liftRightFractionHom` on right fractions `rightFrac S r s`. -/
@[simp, grind =]
theorem liftRightFractionHom_rightFrac {T : Type w} [Ring T] (S : Submonoid R)
    [OreSet S.op] (f : R →+* T) (hf : ∀ s : S, IsUnit (f s)) (r : R) (s : S) :
    liftRightFractionHom S f hf (rightFrac S r s) = f r * ((hf s).unit⁻¹ : Tˣ) := by
  have hmul : liftRightFractionHom S f hf (rightFrac S r s) * f s = f r := by
    rw [← liftRightFractionHom_rightFractionHom S f hf s, ← map_mul,
      rightFrac_mul_rightFractionHom, liftRightFractionHom_rightFractionHom]
  rcases hf s with ⟨u, hu⟩
  rw [Units.ext ((hf s).unit_spec.trans hu.symm)]
  calc liftRightFractionHom S f hf (rightFrac S r s)
      = liftRightFractionHom S f hf (rightFrac S r s) * ((u : T) * (u⁻¹ : Tˣ)) := by
        rw [Units.mul_inv, mul_one]
    _ = f r * (u⁻¹ : Tˣ) := by rw [← mul_assoc, hu, hmul]

/-- Uniqueness of the universal factorization out of `RightOreQuotient S`. -/
theorem liftRightFractionHom_unique {T : Type w} [Ring T] (S : Submonoid R)
    [OreSet S.op] (f : R →+* T) (hf : ∀ s : S, IsUnit (f s))
    (g : RightOreQuotient S →+* T) (hg : ∀ r : R, g (rightFractionHom S r) = f r) :
    g = liftRightFractionHom S f hf := by
  ext q; rcases (isRightFractionRing_rightFractionHom S).exists_mul_eq q with ⟨r, s, hrs⟩
  have h1 : g q * f s = f r := by rw [← hg s, ← map_mul, hrs, hg r]
  have h2 : liftRightFractionHom S f hf q * f s = f r := by
    rw [← liftRightFractionHom_rightFractionHom S f hf s, ← map_mul, hrs,
      liftRightFractionHom_rightFractionHom]
  rcases hf s with ⟨u, hu⟩; exact u.isUnit.mul_right_cancel (by rw [hu, h1, h2])

/-- Canonical ring isomorphism between `RightOreQuotient S` and any `IsRightFractionRing S h`. -/
noncomputable def IsRightFractionRing.rightOreQuotientEquiv {S : Submonoid R}
    {h : R →+* Q} (hh : IsRightFractionRing S h) [OreSet S.op] :
    RightOreQuotient S ≃+* Q := by
  refine RingEquiv.ofBijective (liftRightFractionHom S h hh.isUnit) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    rcases (isRightFractionRing_rightFractionHom S).exists_mul_eq q with ⟨r, s, hrs⟩
    have hr0 : h r = 0 := by
      rw [← liftRightFractionHom_rightFractionHom S h hh.isUnit r, ← hrs, map_mul, hq, zero_mul]
    rcases (hh.map_eq_zero_iff r).mp hr0 with ⟨t, hrt⟩
    have hqst : q * rightFractionHom S (s * t : S) = 0 := by
      rw [Submonoid.coe_mul, map_mul, ← mul_assoc, hrs, ← map_mul, hrt, map_zero]
    rw [← mul_one q, ← rightFractionHom_mul_rightFrac_one S (s * t), ← mul_assoc, hqst, zero_mul]
  · intro q; rcases hh.exists_mul_eq q with ⟨r, s, hrs⟩
    refine ⟨rightFrac S r s, ?_⟩; rw [liftRightFractionHom_rightFrac]
    rcases hh.isUnit s with ⟨u, hu⟩
    rw [Units.ext ((hh.isUnit s).unit_spec.trans hu.symm), ← hrs, ← hu, mul_assoc, Units.mul_inv,
      mul_one]

/-- Compatibility of `IsRightFractionRing.rightOreQuotientEquiv` with `rightFractionHom`. -/
@[grind =]
theorem IsRightFractionRing.rightOreQuotientEquiv_rightFractionHom {S : Submonoid R}
    {h : R →+* Q} (hh : IsRightFractionRing S h) [OreSet S.op] (r : R) :
    hh.rightOreQuotientEquiv (rightFractionHom S r) = h r :=
  liftRightFractionHom_rightFractionHom S h hh.isUnit r

/-- Compatibility of `IsRightFractionRing.rightOreQuotientEquiv.symm` with `h`. -/
@[simp, grind =]
theorem IsRightFractionRing.rightOreQuotientEquiv_symm_map {S : Submonoid R}
    {h : R →+* Q} (hh : IsRightFractionRing S h) [OreSet S.op] (r : R) :
    hh.rightOreQuotientEquiv.symm (h r) = rightFractionHom S r :=
  hh.rightOreQuotientEquiv.injective
    (by rw [RingEquiv.apply_symm_apply, hh.rightOreQuotientEquiv_rightFractionHom])

/-- Uniqueness up to `RingEquiv` for any two right rings of fractions of $R$ at $S$. -/
noncomputable def IsRightFractionRing.ringEquiv {Q₁ : Type v} {Q₂ : Type w} [Ring Q₁] [Ring Q₂]
    {S : Submonoid R} {h₁ : R →+* Q₁} {h₂ : R →+* Q₂}
    (hh₁ : IsRightFractionRing S h₁) (hh₂ : IsRightFractionRing S h₂) : Q₁ ≃+* Q₂ :=
  let _ : OreSet S.op := Classical.choice hh₁.nonempty_oreSet_op
  hh₁.rightOreQuotientEquiv.symm.trans hh₂.rightOreQuotientEquiv

/-- `IsRightFractionRing.ringEquiv` intertwines the two structure homomorphisms. -/
@[simp, grind =]
theorem IsRightFractionRing.ringEquiv_map {Q₁ : Type v} {Q₂ : Type w} [Ring Q₁] [Ring Q₂]
    {S : Submonoid R} {h₁ : R →+* Q₁} {h₂ : R →+* Q₂}
    (hh₁ : IsRightFractionRing S h₁) (hh₂ : IsRightFractionRing S h₂) (r : R) :
    hh₁.ringEquiv hh₂ (h₁ r) = h₂ r := by
  let _ : OreSet S.op := Classical.choice hh₁.nonempty_oreSet_op
  change hh₂.rightOreQuotientEquiv (hh₁.rightOreQuotientEquiv.symm (h₁ r)) = h₂ r
  rw [hh₁.rightOreQuotientEquiv_symm_map, hh₂.rightOreQuotientEquiv_rightFractionHom]

/-- Uniqueness of any ring isomorphism between right rings of fractions fixing $R$. -/
theorem IsRightFractionRing.ringEquiv_unique {Q₁ : Type v} {Q₂ : Type w} [Ring Q₁] [Ring Q₂]
    {S : Submonoid R} {h₁ : R →+* Q₁} {h₂ : R →+* Q₂}
    (hh₁ : IsRightFractionRing S h₁) (hh₂ : IsRightFractionRing S h₂)
    (φ : Q₁ ≃+* Q₂) (hφ : ∀ r : R, φ (h₁ r) = h₂ r) : φ = hh₁.ringEquiv hh₂ := by
  ext q; rcases hh₁.exists_mul_eq q with ⟨r, s, hrs⟩
  have h1 : φ q * h₂ s = h₂ r := by rw [← hφ s, ← map_mul, hrs, hφ r]
  have h2 : hh₁.ringEquiv hh₂ q * h₂ s = h₂ r := by
    rw [← hh₁.ringEquiv_map hh₂ s, ← map_mul, hrs, hh₁.ringEquiv_map hh₂ r]
  rcases hh₂.isUnit s with ⟨u, hu⟩; exact u.isUnit.mul_right_cancel (by rw [hu, h1, h2])

/-- **Gabriel–Ore Exact Criterion**: $S \le R$ admits a right ring of fractions iff $S$ is right
Ore and right reversible. -/
theorem hasRightFractionRing_iff_satisfiesRightOre_and_torsion_subset {S : Submonoid R} :
    HasRightFractionRing S ↔ SatisfiesRightOre S ∧ leftTorsionSet S ⊆ rightTorsionSet S := by
  refine ⟨fun ⟨_, _, _, hh⟩ ↦ ⟨hh.satisfiesRightOre, hh.leftTorsionSet_subset_rightTorsionSet⟩,
    fun ⟨hore, hrev⟩ ↦ ?_⟩
  have hne : Nonempty (OreSet S.op) := by
    rw [nonempty_oreSet_iff_satisfiesLeftOre_and_rightTorsionSet_subset]
    refine ⟨satisfiesRightOre_iff_satisfiesLeftOre_op.mp hore, fun x hx ↦ ?_⟩
    rw [mem_leftTorsionSet_op_iff]; rw [mem_rightTorsionSet_op_iff] at hx; exact hrev hx
  rcases hne with ⟨_⟩
  exact ⟨RightOreQuotient S, inferInstance, rightFractionHom S,
    isRightFractionRing_rightFractionHom S⟩

/-- Transport of `HasRightFractionRing` across a ring isomorphism (arbitrary target universe). -/
theorem hasRightFractionRing_map_ringEquiv_iff {R' : Type v} [Ring R'] (e : R ≃+* R')
    (S : Submonoid R) :
    HasRightFractionRing (S.map e.toMonoidHom) ↔ HasRightFractionRing S := by
  rw [hasRightFractionRing_iff_satisfiesRightOre_and_torsion_subset,
    hasRightFractionRing_iff_satisfiesRightOre_and_torsion_subset,
    satisfiesRightOre_map_ringEquiv_iff, leftTorsionSet_subset_rightTorsionSet_map_ringEquiv_iff]

/-- $S \le R$ is a right denominator set iff $R$ admits a nontrivial right ring of fractions at
$S$. -/
theorem isRightDenominatorSet_iff_exists_nontrivial_isRightFractionRing {S : Submonoid R} :
    IsRightDenominatorSet S ↔
      ∃ (Q : Type u) (_ : Ring Q) (_ : Nontrivial Q) (h : R →+* Q), IsRightFractionRing S h := by
  constructor
  · intro hS
    rcases isRightDenominatorSet_iff_zero_notMem_and_nonempty_oreSet_op.mp hS with ⟨h0, ⟨_⟩⟩
    rcases (nontrivial_iff (S := S.op) (R := Rᵐᵒᵖ)).mpr (fun h ↦ h0 (by simpa using h)) with
      ⟨a, b, hab⟩
    exact ⟨RightOreQuotient S, inferInstance,
      ⟨⟨MulOpposite.op a, MulOpposite.op b, fun h ↦ hab (MulOpposite.op_injective h)⟩⟩,
      rightFractionHom S, isRightFractionRing_rightFractionHom S⟩
  · rintro ⟨Q, _, hnt, h, hh⟩
    exact ⟨fun h0 ↦ @not_isUnit_zero Q _ hnt (by simpa using hh.isUnit ⟨0, h0⟩),
      hh.satisfiesRightOre, hh.leftTorsionSet_subset_rightTorsionSet⟩

end RightFractionRing

/-! ### 3. Finite-Family Common Right Denominator Extraction -/

section CommonRightDenominators

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- Every finite family in a right Ore submonoid admits a common right multiple in $S$. -/
theorem SatisfiesRightOre.commonRightMultiple_finset {S : Submonoid R} (hS : SatisfiesRightOre S)
    {ι : Type*} (I : Finset ι) (s : ι → S) :
    ∃ (t : S) (u : ι → R), ∀ i ∈ I, (s i : R) * u i = (t : R) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, fun _ ↦ 1, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a I ha ih =>
    rcases ih with ⟨t₀, u₀, hu₀⟩; rcases hS (t₀ : R) (s a) with ⟨r', s', heq⟩
    refine ⟨t₀ * s', fun i ↦ if i = a then r' else u₀ i * (s' : R), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiI
    · simp [heq]
    · have hne : i ≠ a := fun hia ↦ ha (hia ▸ hiI)
      simp only [hne, ↓reduceIte, Submonoid.coe_mul, ← mul_assoc, hu₀ i hiI]

/-- Every finite family in any right ring of fractions `IsRightFractionRing S h` admits a single
common right denominator in $S$. -/
theorem IsRightFractionRing.commonRightDenominator_finset {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) {ι : Type*} (I : Finset ι) (q : ι → Q) :
    ∃ (t : S) (a : ι → R), ∀ i ∈ I, q i * h t = h (a i) := by
  choose r s hrs using fun i ↦ hh.exists_mul_eq (q i)
  rcases hh.satisfiesRightOre.commonRightMultiple_finset I s with ⟨t, u, htu⟩
  refine ⟨t, fun i ↦ r i * u i, fun i hi ↦ ?_⟩
  rw [← htu i hi, map_mul, ← mul_assoc, hrs i, ← map_mul]

end CommonRightDenominators

/-! ### 4. Right-Ideal Extension–Contraction Bijection -/

section RightIdealCorrespondence

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- Extension $h(I) Q \le Q_Q$ of a right ideal $I \le R_R$ along $h : R \to Q$. -/
def extendRightIdeal (h : R →+* Q) (I : Submodule Rᵐᵒᵖ R) : Submodule Qᵐᵒᵖ Q :=
  Submodule.span Qᵐᵒᵖ (h '' (I : Set R))

/-- Definitional unfolding of `extendRightIdeal`. -/
theorem extendRightIdeal_def (h : R →+* Q) (I : Submodule Rᵐᵒᵖ R) :
    extendRightIdeal h I = Submodule.span Qᵐᵒᵖ (h '' (I : Set R)) := (rfl)

/-- Monotonicity of `extendRightIdeal`. -/
theorem extendRightIdeal_mono (h : R →+* Q) {I₁ I₂ : Submodule Rᵐᵒᵖ R} (hI : I₁ ≤ I₂) :
    extendRightIdeal h I₁ ≤ extendRightIdeal h I₂ := Submodule.span_mono (Set.image_mono hI)

/-- Contraction of a right ideal $J \le Q_Q$ along $h : R \to Q$. -/
def contractRightIdeal (h : R →+* Q) (J : Submodule Qᵐᵒᵖ Q) : Submodule Rᵐᵒᵖ R where
  carrier := {r : R | h r ∈ J}
  add_mem' ha hb := by change h (_ + _) ∈ J; rw [map_add]; exact J.add_mem ha hb
  zero_mem' := by change h 0 ∈ J; rw [map_zero]; exact J.zero_mem
  smul_mem' c r hr := by
    change h (r * c.unop) ∈ J; rw [map_mul]; exact J.smul_mem (MulOpposite.op (h c.unop)) hr

/-- Carrier characterization of `contractRightIdeal`. -/
theorem contractRightIdeal_def (h : R →+* Q) (J : Submodule Qᵐᵒᵖ Q) :
    (contractRightIdeal h J : Set R) = {r : R | h r ∈ J} := (rfl)

/-- Membership characterization of `contractRightIdeal`. -/
@[simp, grind =]
theorem mem_contractRightIdeal_iff (h : R →+* Q) (J : Submodule Qᵐᵒᵖ Q) {r : R} :
    r ∈ contractRightIdeal h J ↔ h r ∈ J := Iff.rfl

/-- Monotonicity of `contractRightIdeal`. -/
theorem contractRightIdeal_mono (h : R →+* Q) {J₁ J₂ : Submodule Qᵐᵒᵖ Q} (hJ : J₁ ≤ J₂) :
    contractRightIdeal h J₁ ≤ contractRightIdeal h J₂ := fun _ hr ↦ hJ hr

/-- A right ideal $I \le R_R$ is $S$-saturated if $r s \in I$ with $s \in S$ implies $r \in I$. -/
def IsSaturatedRightIdeal (S : Submonoid R) (I : Submodule Rᵐᵒᵖ R) : Prop :=
  ∀ (r : R) (s : S), r * (s : R) ∈ I → r ∈ I

/-- Definitional unfolding of `IsSaturatedRightIdeal`. -/
theorem isSaturatedRightIdeal_def (S : Submonoid R) (I : Submodule Rᵐᵒᵖ R) :
    IsSaturatedRightIdeal S I = ∀ (r : R) (s : S), r * (s : R) ∈ I → r ∈ I := (rfl)

/-- Characterization of `IsSaturatedRightIdeal`. -/
@[simp, grind =]
theorem isSaturatedRightIdeal_iff {S : Submonoid R} {I : Submodule Rᵐᵒᵖ R} :
    IsSaturatedRightIdeal S I ↔ ∀ (r : R) (s : S), r * (s : R) ∈ I → r ∈ I := Iff.rfl

/-- Explicit fraction description of `extendRightIdeal h I` for any right ring of fractions. -/
theorem mem_extendRightIdeal_iff {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (I : Submodule Rᵐᵒᵖ R) {q : Q} :
    q ∈ extendRightIdeal h I ↔ ∃ (a : R) (s : S), a ∈ I ∧ q * h s = h a := by
  constructor
  · intro hq
    let E : Submodule Qᵐᵒᵖ Q :=
      { carrier := {x : Q | ∃ (a : R) (s : S), a ∈ I ∧ x * h s = h a}
        zero_mem' := ⟨0, 1, I.zero_mem, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, s₁, ha₁, hx⟩ ⟨a₂, s₂, ha₂, hy⟩
          rcases hh.satisfiesRightOre (s₁ : R) s₂ with ⟨r', s', heq⟩
          refine ⟨a₁ * (s' : R) + a₂ * r', s₁ * s',
            I.add_mem (I.smul_mem (MulOpposite.op (s' : R)) ha₁)
              (I.smul_mem (MulOpposite.op r') ha₂), ?_⟩
          calc (x + y) * h (s₁ * s')
              = x * h s₁ * h s' + y * h ((s₁ : R) * (s' : R)) := by simp [add_mul, mul_assoc]
            _ = h a₁ * h s' + y * h ((s₂ : R) * r') := by rw [hx, heq]
            _ = h (a₁ * (s' : R) + a₂ * r') := by
              rw [map_mul, ← mul_assoc, hy, map_add, map_mul, map_mul]
        smul_mem' := by
          rintro c x ⟨a, s, ha, hx⟩; rcases hh.isUnit s with ⟨u, hu⟩
          rcases hh.exists_mul_eq ((u⁻¹ : Qˣ) * c.unop) with ⟨b, t, hbt⟩
          refine ⟨a * b, t, I.smul_mem (MulOpposite.op b) ha, ?_⟩
          change x * c.unop * h t = h (a * b)
          calc x * c.unop * h t
              = x * ((u : Q) * (u⁻¹ : Qˣ)) * c.unop * h t := by rw [Units.mul_inv, mul_one]
            _ = (x * h s) * ((u⁻¹ : Qˣ) * c.unop * h t) := by rw [hu]; simp [mul_assoc]
            _ = h (a * b) := by rw [hx, hbt, map_mul] }
    exact (Submodule.span_le.mpr (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, 1, ha, by simp⟩) :
      extendRightIdeal h I ≤ E) hq
  · rintro ⟨a, s, ha, hq⟩; rcases hh.isUnit s with ⟨u, hu⟩
    have hmem : MulOpposite.op ((u⁻¹ : Qˣ) : Q) • h a ∈ extendRightIdeal h I :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    have hval : MulOpposite.op ((u⁻¹ : Qˣ) : Q) • h a = q := by
      change h a * (u⁻¹ : Qˣ) = q; rw [← hq, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rwa [hval] at hmem

/-- Every contracted right ideal from a right ring of fractions is $S$-saturated. -/
theorem isSaturatedRightIdeal_contractRightIdeal {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (J : Submodule Qᵐᵒᵖ Q) :
    IsSaturatedRightIdeal S (contractRightIdeal h J) := by
  intro r s hrs; rw [mem_contractRightIdeal_iff] at hrs ⊢; rcases hh.isUnit s with ⟨u, hu⟩
  have hmem : MulOpposite.op ((u⁻¹ : Qˣ) : Q) • h (r * (s : R)) ∈ J := J.smul_mem _ hrs
  rwa [show MulOpposite.op ((u⁻¹ : Qˣ) : Q) • h (r * (s : R)) = h r from by
    change h (r * (s : R)) * (u⁻¹ : Qˣ) =
      h r; rw [map_mul, ← hu, mul_assoc, Units.mul_inv, mul_one]] at hmem

/-- Extending the contraction of any right ideal of $Q$ recovers it identically. -/
theorem extend_contractRightIdeal {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (J : Submodule Qᵐᵒᵖ Q) :
    extendRightIdeal h (contractRightIdeal h J) = J := by
  refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨r, hr, rfl⟩; exact hr)) fun q hq ↦ ?_
  rcases hh.exists_mul_eq q with ⟨r, s, hrs⟩
  exact (mem_extendRightIdeal_iff hh _).mpr
    ⟨r, s, by rw [mem_contractRightIdeal_iff, ← hrs]; exact J.smul_mem (MulOpposite.op (h s)) hq,
      hrs⟩

/-- Membership in the contraction of an extended right ideal is exact $S$-saturation. -/
theorem mem_contract_extendRightIdeal_iff {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (I : Submodule Rᵐᵒᵖ R) {r : R} :
    r ∈ contractRightIdeal h (extendRightIdeal h I) ↔ ∃ s : S, r * (s : R) ∈ I := by
  rw [mem_contractRightIdeal_iff, mem_extendRightIdeal_iff hh]
  refine ⟨fun ⟨a, s, ha, hrs⟩ ↦ ?_, fun ⟨s, hrs⟩ ↦ ⟨r * (s : R), s, hrs, (map_mul h r s).symm⟩⟩
  rcases (hh.map_eq_zero_iff (r * (s : R) -
    a)).mp (by rw [map_sub, map_mul, hrs, sub_self]) with ⟨t, ht⟩
  have heq : r * ((s : R) * (t : R)) = a * (t : R) :=
    sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using ht)
  exact ⟨s * t, by rw [Submonoid.coe_mul, heq]; exact I.smul_mem (MulOpposite.op (t : R)) ha⟩

/-- Contracting the extension of an $S$-saturated right ideal recovers it identically. -/
theorem contract_extendRightIdeal_eq_of_isSaturated {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) {I : Submodule Rᵐᵒᵖ R} (hI : IsSaturatedRightIdeal S I) :
    contractRightIdeal h (extendRightIdeal h I) = I := by
  ext r; rw [mem_contract_extendRightIdeal_iff hh]
  exact ⟨fun ⟨s, hrs⟩ ↦ hI r s hrs, fun hr ↦ ⟨1, by simpa using hr⟩⟩

/-- Extension of right ideals distributes over binary intersections. -/
theorem extendRightIdeal_inf {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (I₁ I₂ : Submodule Rᵐᵒᵖ R) :
    extendRightIdeal h (I₁ ⊓ I₂) = extendRightIdeal h I₁ ⊓ extendRightIdeal h I₂ := by
  refine le_antisymm (le_inf (extendRightIdeal_mono h inf_le_left)
    (extendRightIdeal_mono h inf_le_right)) fun q ⟨hq₁, hq₂⟩ ↦ ?_
  rcases (mem_extendRightIdeal_iff hh I₁).mp hq₁ with ⟨a₁, s₁, ha₁, hs₁⟩
  rcases (mem_extendRightIdeal_iff hh I₂).mp hq₂ with ⟨a₂, s₂, ha₂, hs₂⟩
  rcases hh.satisfiesRightOre (s₁ : R) s₂ with ⟨r', s', heq⟩
  have h0 : h (a₁ * (s' : R) - a₂ * r') = 0 := by
    rw [map_sub, map_mul, map_mul, ← hs₁, ← hs₂, mul_assoc, mul_assoc, ← map_mul, ← map_mul, heq,
      sub_self]
  rcases (hh.map_eq_zero_iff _).mp h0 with ⟨t, ht⟩
  have hEq : a₁ * ((s' : R) * (t : R)) = a₂ * (r' * (t : R)) :=
    sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using ht)
  refine (mem_extendRightIdeal_iff hh (I₁ ⊓ I₂)).mpr ⟨a₁ * ((s' : R) * (t : R)), s₁ * (s' * t),
    ⟨I₁.smul_mem (MulOpposite.op ((s' : R) * (t : R))) ha₁,
      hEq ▸ I₂.smul_mem (MulOpposite.op (r' * (t : R))) ha₂⟩, ?_⟩
  change q * h ((s₁ : R) * ((s' : R) * (t : R))) = h (a₁ * ((s' : R) * (t : R)))
  rw [map_mul, ← mul_assoc, hs₁, ← map_mul]

/-- Order isomorphism between $S$-saturated right ideals of $R$ and all right ideals of $Q$. -/
def rightIdealOrderIso {S : Submonoid R} {h : R →+* Q} (hh : IsRightFractionRing S h) :
    {I : Submodule Rᵐᵒᵖ R // IsSaturatedRightIdeal S I} ≃o Submodule Qᵐᵒᵖ Q where
  toFun I := extendRightIdeal h I.1
  invFun J := ⟨contractRightIdeal h J, isSaturatedRightIdeal_contractRightIdeal hh J⟩
  left_inv I := Subtype.ext (contract_extendRightIdeal_eq_of_isSaturated hh I.2)
  right_inv J := extend_contractRightIdeal hh J
  map_rel_iff' := fun {I₁ I₂} ↦ ⟨fun hle ↦ by
    have hcon : contractRightIdeal h (extendRightIdeal h I₁.1) ≤
        contractRightIdeal h (extendRightIdeal h I₂.1) := contractRightIdeal_mono h hle
    rwa [contract_extendRightIdeal_eq_of_isSaturated hh I₁.2,
      contract_extendRightIdeal_eq_of_isSaturated hh I₂.2] at hcon,
    fun hle ↦ extendRightIdeal_mono h hle⟩

/-- Evaluation of `rightIdealOrderIso`. -/
@[simp, grind =]
theorem rightIdealOrderIso_apply {S : Submonoid R} {h : R →+* Q} (hh : IsRightFractionRing S h)
    (I : {I : Submodule Rᵐᵒᵖ R // IsSaturatedRightIdeal S I}) :
    rightIdealOrderIso hh I = extendRightIdeal h I.1 := (rfl)

/-- Evaluation of `(rightIdealOrderIso hh).symm`. -/
@[simp, grind =]
theorem rightIdealOrderIso_symm_apply {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) (J : Submodule Qᵐᵒᵖ Q) :
    ((rightIdealOrderIso hh).symm J).1 = contractRightIdeal h J := (rfl)

end RightIdealCorrespondence

end OreLocalization

/-! ### 5. Left Flatness of Right Rings of Fractions -/

section LeftFlatness

namespace RingHom

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- A ring homomorphism $h : R \to Q$ makes $Q$ a flat left $R$-module (at universe $w$) if
tensoring injective right $R$-module maps in `Type w` with $Q$ via
`TauCeti.BalancedTensorProduct ℤ R · Q` preserves injectivity. -/
def IsLeftFlat (h : R →+* Q) : Prop :=
  let _ : Module R Q := Module.compHom Q h
  ∀ (M M' : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M']
    (f : M →ₗ[Rᵐᵒᵖ] M'), Function.Injective f →
    Function.Injective
      (TauCeti.BalancedTensorProduct.map (k := ℤ) (A := R) (N := Q) (N' := Q)
        f.toAddMonoidHom.toIntLinearMap LinearMap.id
        (fun a m ↦ f.map_smul (MulOpposite.op a) m) (fun _ _ ↦ rfl))

/-- Definitional unfolding of `RingHom.IsLeftFlat`. -/
theorem isLeftFlat_def (h : R →+* Q) :
    IsLeftFlat.{u, v, w} h =
      (let _ : Module R Q := Module.compHom Q h
       ∀ (M M' : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M']
         (f : M →ₗ[Rᵐᵒᵖ] M'), Function.Injective f →
         Function.Injective
           (TauCeti.BalancedTensorProduct.map (k := ℤ) (A := R) (N := Q) (N' := Q)
             f.toAddMonoidHom.toIntLinearMap LinearMap.id
             (fun a m ↦ f.map_smul (MulOpposite.op a) m) (fun _ _ ↦ rfl))) := (rfl)

/-- Characterization of `RingHom.IsLeftFlat`. -/
theorem isLeftFlat_iff {h : R →+* Q} :
    IsLeftFlat.{u, v, w} h ↔
      let _ : Module R Q := Module.compHom Q h
      ∀ (M M' : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M']
        (f : M →ₗ[Rᵐᵒᵖ] M'), Function.Injective f →
        Function.Injective
          (TauCeti.BalancedTensorProduct.map (k := ℤ) (A := R) (N := Q) (N' := Q)
            f.toAddMonoidHom.toIntLinearMap LinearMap.id
            (fun a m ↦ f.map_smul (MulOpposite.op a) m) (fun _ _ ↦ rfl)) := Iff.rfl

/-- Post-composition with a ring isomorphism preserves `RingHom.IsLeftFlat`. -/
theorem IsLeftFlat.comp_ringEquiv {Q' : Type*} [Ring Q'] {h : R →+* Q}
    (hflat : IsLeftFlat.{u, v, w} h) (e : Q ≃+* Q') :
    IsLeftFlat.{u, _, w} (e.toRingHom.comp h) := by
  let _ : Module R Q := Module.compHom Q h
  let _ : Module R Q' := Module.compHom Q' (e.toRingHom.comp h)
  intro M M' _ _ _ _ f hf
  let eInt : Q ≃ₗ[ℤ] Q' :=
    LinearEquiv.ofLinearMap e.toAddMonoidHom.toIntLinearMap e.symm.toAddMonoidHom.toIntLinearMap
      (by ext q'; exact e.apply_symm_apply q') (by ext q; exact e.symm_apply_apply q)
  have heR : ∀ (a : R) (q : Q), eInt (a • q) = a • eInt q := fun a q ↦ map_mul e (h a) q
  let cM := TauCeti.BalancedTensorProduct.congr (k := ℤ) (A := R)
    (LinearEquiv.refl ℤ M) eInt (fun _ _ ↦ rfl) heR
  let cM' := TauCeti.BalancedTensorProduct.congr (k := ℤ) (A := R)
    (LinearEquiv.refl ℤ M') eInt (fun _ _ ↦ rfl) heR
  let tQ := TauCeti.BalancedTensorProduct.map (k := ℤ) (A := R) (N := Q) (N' := Q)
    f.toAddMonoidHom.toIntLinearMap LinearMap.id (fun a m ↦ f.map_smul (MulOpposite.op a) m)
    (fun _ _ ↦ rfl)
  let tQ' := TauCeti.BalancedTensorProduct.map (k := ℤ) (A := R) (N := Q') (N' := Q')
    f.toAddMonoidHom.toIntLinearMap LinearMap.id (fun a m ↦ f.map_smul (MulOpposite.op a) m)
    (fun _ _ ↦ rfl)
  have hcomm : tQ'.comp cM.toLinearMap = cM'.toLinearMap.comp tQ := by
    apply TauCeti.BalancedTensorProduct.hom_ext; intro m q
    have h1 : cM (TauCeti.BalancedTensorProduct.tmul ℤ R m q) =
        TauCeti.BalancedTensorProduct.tmul ℤ R m (eInt q) :=
      TauCeti.BalancedTensorProduct.congr_tmul _ _ _ _ m q
    have h2 : tQ' (TauCeti.BalancedTensorProduct.tmul ℤ R m (eInt q)) =
        TauCeti.BalancedTensorProduct.tmul ℤ R (f m) (eInt q) :=
      TauCeti.BalancedTensorProduct.map_tmul _ _ _ _ m (eInt q)
    have h3 : cM' (TauCeti.BalancedTensorProduct.tmul ℤ R (f m) q) =
        TauCeti.BalancedTensorProduct.tmul ℤ R (f m) (eInt q) :=
      TauCeti.BalancedTensorProduct.congr_tmul _ _ _ _ (f m) q
    have h4 : tQ (TauCeti.BalancedTensorProduct.tmul ℤ R m q) =
        TauCeti.BalancedTensorProduct.tmul ℤ R (f m) q :=
      TauCeti.BalancedTensorProduct.map_tmul _ _ _ _ m q
    exact (congr_arg tQ' h1).trans (h2.trans (h3.symm.trans (congr_arg cM' h4.symm)))
  intro x y hxy
  have hx := DFunLike.congr_fun hcomm (cM.symm x); have hy := DFunLike.congr_fun hcomm (cM.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx hy
  exact cM.symm.injective (hflat M M' f hf (cM'.injective (hx.symm.trans (hxy.trans hy))))

end RingHom

namespace OreLocalization

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- Canonical `ℤ`-linear isomorphism $M \otimes_R R S^{-1} \simeq_{\mathbb{Z}}
M[(S^{\mathrm{op}})^{-1}]$ for any right $R$-module $M$ and `[OreLocalization.OreSet S.op]`. -/
def balancedTensorEquivRightModuleLoc (S : Submonoid R) [OreSet S.op]
    (M : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    let _ : Module R (RightOreQuotient S) :=
      Module.compHom (RightOreQuotient S) (rightFractionHom S)
    TauCeti.BalancedTensorProduct ℤ R M (RightOreQuotient S) ≃ₗ[ℤ] OreLocalization S.op M := by
  let _ : Module R (RightOreQuotient S) := Module.compHom (RightOreQuotient S) (rightFractionHom S)
  let bil : M →ₗ[ℤ] RightOreQuotient S →ₗ[ℤ] OreLocalization S.op M :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun m ↦ AddMonoidHom.toIntLinearMap
          { toFun := fun q ↦ q.unop • (m /ₒ (1 : S.op))
            map_zero' := by simp
            map_add' := fun _ _ ↦ by
              simp [MulOpposite.unop_add, OreLocalization.add_smul] }
        map_zero' := by ext q; simp [OreLocalization.zero_oreDiv]
        map_add' := fun _ _ ↦ by ext q; simp [← OreLocalization.add_oreDiv] }
  have hbal : ∀ (a : R) (m : M) (q : RightOreQuotient S),
      bil (MulOpposite.op a • m) q = bil m (a • q) := fun a m q ↦ by
    change q.unop • ((MulOpposite.op a • m) /ₒ (1 : S.op)) =
      (rightFractionHom S a * q).unop • (m /ₒ (1 : S.op))
    rw [← OreLocalization.smul_div_one (p := MulOpposite.op a) (r := m) (s := 1),
      ← OreLocalization.mul_smul, MulOpposite.unop_mul]; rfl
  let toLin := TauCeti.BalancedTensorProduct.lift bil hbal
  let invStep : M → S.op → TauCeti.BalancedTensorProduct ℤ R M (RightOreQuotient S) :=
    fun m s ↦ TauCeti.BalancedTensorProduct.tmul ℤ R m (MulOpposite.op ((1 : Rᵐᵒᵖ) /ₒ s))
  have hinvStep : ∀ (m : M) (t : Rᵐᵒᵖ) (s : S.op) (ht : t * s ∈ S.op),
      invStep m s = invStep (t • m) ⟨t * s, ht⟩ := fun m t s ht ↦ by
    change TauCeti.BalancedTensorProduct.tmul ℤ R m (MulOpposite.op ((1 : Rᵐᵒᵖ) /ₒ s)) =
      TauCeti.BalancedTensorProduct.tmul ℤ R (MulOpposite.op t.unop • m)
        (MulOpposite.op ((1 : Rᵐᵒᵖ) /ₒ ⟨t * s, ht⟩))
    rw [TauCeti.BalancedTensorProduct.balance]; congr 1; apply MulOpposite.unop_injective
    change (1 : Rᵐᵒᵖ) /ₒ s = ((1 : Rᵐᵒᵖ) /ₒ ⟨t * s, ht⟩) * (t /ₒ (1 : S.op))
    rw [OreLocalization.mul_div_one, one_mul]
    simpa [smul_eq_mul, mul_one] using OreLocalization.expand (1 : Rᵐᵒᵖ) s t ht
  let invFun := OreLocalization.liftExpand invStep hinvStep
  let invLin : OreLocalization S.op M →ₗ[ℤ]
      TauCeti.BalancedTensorProduct ℤ R M (RightOreQuotient S) :=
    AddMonoidHom.toIntLinearMap
      { toFun := invFun
        map_zero' := by
          dsimp only [invFun]; rw [OreLocalization.zero_def, OreLocalization.liftExpand_of]
          exact TauCeti.BalancedTensorProduct.zero_tmul ℤ R _
        map_add' := fun x y ↦ by
          obtain ⟨m₁, s₁, rfl⟩ : ∃ m₁ s₁, x = m₁ /ₒ s₁ :=
            OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) x
          obtain ⟨m₂, s₂, rfl⟩ : ∃ m₂ s₂, y = m₂ /ₒ s₂ :=
            OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) y
          rcases OreLocalization.oreDivAddChar' m₁ m₂ s₁ s₂ with ⟨r'', s'', heq, hadd⟩; rw [hadd]
          have h2 : invStep m₂ s₂ = invStep (r'' • m₂) (s'' * s₁) := by
            have hmem : r'' * (s₂ : Rᵐᵒᵖ) ∈ S.op := heq ▸ (s'' * s₁).2
            rw [← (Subtype.ext heq.symm : (⟨r'' * (s₂ : Rᵐᵒᵖ), hmem⟩ : S.op) = s'' * s₁)]
            exact hinvStep m₂ r'' s₂ hmem
          change invStep (s'' • m₁ + r'' • m₂) (s'' * s₁) = invStep m₁ s₁ + invStep m₂ s₂
          rw [hinvStep m₁ s'' s₁ (s'' * s₁).2, h2]
          exact TauCeti.BalancedTensorProduct.add_tmul ℤ R (s'' • m₁) (r'' • m₂) _ }
  refine LinearEquiv.ofLinearMap toLin invLin ?_ ?_
  · ext x; obtain ⟨m, s, rfl⟩ : ∃ m s, x = m /ₒ s := OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) x
    change toLin (invFun (m /ₒ s)) = m /ₒ s
    simp only [invFun, OreLocalization.liftExpand_of, invStep, toLin,
      TauCeti.BalancedTensorProduct.lift_tmul]
    change ((1 : Rᵐᵒᵖ) /ₒ s) • (m /ₒ (1 : S.op)) =
      m /ₒ s; rw [OreLocalization.smul_div_one, one_smul]
  · apply TauCeti.BalancedTensorProduct.hom_ext; intro m q
    obtain ⟨r, s, hq⟩ : ∃ (r : Rᵐᵒᵖ) (s : S.op), q.unop = r /ₒ s :=
      OreLocalization.ind (fun r s ↦ ⟨r, s, rfl⟩) q.unop
    rw [MulOpposite.unop_injective (by simpa using hq : q.unop = (MulOpposite.op (r /ₒ s)).unop)]
    change invFun (toLin (TauCeti.BalancedTensorProduct.tmul ℤ R m (MulOpposite.op (r /ₒ s)))) = _
    rw [show toLin (TauCeti.BalancedTensorProduct.tmul ℤ R m (MulOpposite.op (r /ₒ s))) =
      (r /ₒ s) • (m /ₒ (1 : S.op)) from TauCeti.BalancedTensorProduct.lift_tmul bil hbal m _,
      OreLocalization.smul_div_one]
    change TauCeti.BalancedTensorProduct.tmul ℤ R (MulOpposite.op r.unop • m)
        (MulOpposite.op ((1 : Rᵐᵒᵖ) /ₒ s)) = _
    rw [TauCeti.BalancedTensorProduct.balance]; congr 1; apply MulOpposite.unop_injective
    change ((1 : Rᵐᵒᵖ) /ₒ s) * (r /ₒ (1 : S.op)) = r /ₒ s
    rw [OreLocalization.mul_div_one, one_mul]

/-- Evaluation of `balancedTensorEquivRightModuleLoc` on pure tensors. -/
@[simp]
theorem balancedTensorEquivRightModuleLoc_tmul (S : Submonoid R) [OreSet S.op]
    (M : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M] (m : M) (q : RightOreQuotient S) :
    let _ : Module R (RightOreQuotient S) :=
      Module.compHom (RightOreQuotient S) (rightFractionHom S)
    balancedTensorEquivRightModuleLoc S M
      (TauCeti.BalancedTensorProduct.tmul ℤ R m q) = q.unop • (m /ₒ (1 : S.op)) := by
  let _ : Module R (RightOreQuotient S) := Module.compHom (RightOreQuotient S) (rightFractionHom S)
  change TauCeti.BalancedTensorProduct.lift _ _ (TauCeti.BalancedTensorProduct.tmul ℤ R m q) = _
  rw [TauCeti.BalancedTensorProduct.lift_tmul]; rfl

/-- Evaluation of `(balancedTensorEquivRightModuleLoc S M).symm` on module fractions. -/
@[simp]
theorem balancedTensorEquivRightModuleLoc_symm_oreDiv (S : Submonoid R)
    [OreSet S.op] (M : Type w) [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (m : M) (s : S.op) :
    let _ : Module R (RightOreQuotient S) :=
      Module.compHom (RightOreQuotient S) (rightFractionHom S)
    (balancedTensorEquivRightModuleLoc S M).symm (m /ₒ s) =
      TauCeti.BalancedTensorProduct.tmul ℤ R m (MulOpposite.op ((1 : Rᵐᵒᵖ) /ₒ s)) := by
  let _ : Module R (RightOreQuotient S) := Module.compHom (RightOreQuotient S) (rightFractionHom S)
  apply (balancedTensorEquivRightModuleLoc S M).injective
  rw [LinearEquiv.apply_symm_apply, balancedTensorEquivRightModuleLoc_tmul]
  change m /ₒ s = ((1 : Rᵐᵒᵖ) /ₒ s) • (m /ₒ (1 : S.op))
  rw [OreLocalization.smul_div_one, one_smul]

private def oreLocModuleMap {S : Submonoid R} [OreSet S.op]
    {M M' : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M']
    (f : M →ₗ[Rᵐᵒᵖ] M') : OreLocalization S.op M → OreLocalization S.op M' :=
  OreLocalization.liftExpand (fun m s ↦ f m /ₒ s) fun m t s ht ↦ by
    rw [f.map_smul]; exact OreLocalization.expand (f m) s t ht

private theorem oreLocModuleMap_injective {S : Submonoid R} [OreSet S.op]
    {M M' : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module Rᵐᵒᵖ M']
    (f : M →ₗ[Rᵐᵒᵖ] M') (hf : Function.Injective f) :
    Function.Injective (oreLocModuleMap (S := S) f) := by
  intro x y hxy
  obtain ⟨m₁, s₁, rfl⟩ : ∃ m₁ s₁, x = m₁ /ₒ s₁ := OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) x
  obtain ⟨m₂, s₂, rfl⟩ : ∃ m₂ s₂, y = m₂ /ₒ s₂ := OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) y
  simp only [oreLocModuleMap, OreLocalization.liftExpand_of] at hxy
  rcases OreLocalization.oreDiv_eq_iff.mp hxy with ⟨u, v, huv, hs⟩
  exact OreLocalization.oreDiv_eq_iff.mpr ⟨u, v, hf (by simpa [f.map_smul] using huv), hs⟩

/-- The canonical localization map `rightFractionHom S` is left flat. -/
theorem isLeftFlat_rightFractionHom (S : Submonoid R) [OreSet S.op] :
    RingHom.IsLeftFlat.{u, u, w} (rightFractionHom S) := by
  let _ : Module R (RightOreQuotient S) := Module.compHom (RightOreQuotient S) (rightFractionHom S)
  intro M M' _ _ _ _ f hf
  let eM := balancedTensorEquivRightModuleLoc S M; let eM' := balancedTensorEquivRightModuleLoc S M'
  let tmap := TauCeti.BalancedTensorProduct.map (k := ℤ) (A := R)
    (N := RightOreQuotient S) (N' := RightOreQuotient S)
    f.toAddMonoidHom.toIntLinearMap LinearMap.id
    (fun a m ↦ f.map_smul (MulOpposite.op a) m) (fun _ _ ↦ rfl)
  have hsq : ∀ z, eM' (tmap z) = oreLocModuleMap (S := S) f (eM z) := fun z ↦ by
    refine TauCeti.BalancedTensorProduct.induction_on (k := ℤ) (A := R) z (fun m q ↦ ?_)
      fun x y hx hy ↦ ?_
    · rw [show tmap (TauCeti.BalancedTensorProduct.tmul ℤ R m q) =
        TauCeti.BalancedTensorProduct.tmul ℤ R (f m) q from
          TauCeti.BalancedTensorProduct.map_tmul _ _ _ _ m q]
      simp only [eM, eM', balancedTensorEquivRightModuleLoc_tmul]
      obtain ⟨r, s, hq⟩ : ∃ (r : Rᵐᵒᵖ) (s : S.op), q.unop = r /ₒ s :=
        OreLocalization.ind (fun r s ↦ ⟨r, s, rfl⟩) q.unop
      rw [hq, OreLocalization.smul_div_one, OreLocalization.smul_div_one]
      simp [oreLocModuleMap, OreLocalization.liftExpand_of, f.map_smul]
    · have hadd : oreLocModuleMap (S := S) f (eM x + eM y) =
          oreLocModuleMap (S := S) f (eM x) + oreLocModuleMap (S := S) f (eM y) := by
        obtain ⟨m₁, s₁, hx'⟩ : ∃ m₁ s₁, eM x = m₁ /ₒ s₁ :=
          OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) (eM x)
        obtain ⟨m₂, s₂, hy'⟩ : ∃ m₂ s₂, eM y = m₂ /ₒ s₂ :=
          OreLocalization.ind (fun m s ↦ ⟨m, s, rfl⟩) (eM y)
        rw [hx', hy']
        rcases OreLocalization.oreDivAddChar' m₁ m₂ s₁ s₂ with ⟨r'', s'', heq, hadd'⟩
        rw [hadd']
        simp only [oreLocModuleMap, OreLocalization.liftExpand_of, map_add, f.map_smul]
        rw [show f (s'' • m₁) = s'' • f m₁ from f.map_smul (s'' : Rᵐᵒᵖ) m₁]
        exact (OreLocalization.oreDiv_add_char (r := f m₁) (r' := f m₂) s₁ s₂ r'' s'' heq).symm
      rw [map_add, map_add, map_add, hx, hy, ← hadd]
  intro x y hxy
  exact eM.injective (oreLocModuleMap_injective (S := S) f hf (by rw [← hsq x, ← hsq y, hxy]))

/-- **Left Flatness of Right Rings of Fractions**: every `IsRightFractionRing S h` is left flat
over $R$ in every universe $w$. -/
theorem IsRightFractionRing.isLeftFlat {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightFractionRing S h) : RingHom.IsLeftFlat.{u, v, w} h := by
  let _ : OreSet S.op := Classical.choice hh.nonempty_oreSet_op
  have heq : hh.rightOreQuotientEquiv.toRingHom.comp (rightFractionHom S) = h := by
    ext r; exact hh.rightOreQuotientEquiv_rightFractionHom r
  rw [← heq]
  exact (isLeftFlat_rightFractionHom S).comp_ringEquiv hh.rightOreQuotientEquiv

end OreLocalization

end LeftFlatness

/-! ### 6. Classical Right Quotient Ring $Q_{\mathrm{cl}}^r(R)$ -/

namespace OreLocalization

section ClassicalRightQuotient

variable {R : Type u} {Q : Type v} [Ring R] [Ring Q]

/-- Every `IsRightOreLocalization S h` is an `IsRightFractionRing S h`. -/
theorem IsRightOreLocalization.isRightFractionRing {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightOreLocalization S h) : IsRightFractionRing S h :=
  ⟨hh.isUnit, hh.exists_mul_eq, fun r ↦
    ⟨fun hr ↦ ⟨1, by simp [hh.injective (hr.trans (map_zero h).symm)]⟩,
     fun ⟨s, hrs⟩ ↦ by
      rcases hh.isUnit s with ⟨u, hu⟩
      have h0 : h r * (u : Q) = 0 := by rw [hu, ← map_mul, hrs, map_zero]
      exact u.isUnit.mul_left_eq_zero.mp h0⟩⟩

/-- For any regular submonoid $S \le R^0$, `IsRightOreLocalization S h` is equivalent to
`IsRightFractionRing S h`. -/
theorem isRightOreLocalization_iff_isRightFractionRing {S : Submonoid R}
    (hS : IsRegularSubmonoid S) {h : R →+* Q} :
    IsRightOreLocalization S h ↔ IsRightFractionRing S h :=
  ⟨fun hh ↦ hh.isRightFractionRing, fun hh ↦
    ⟨(injective_iff_map_eq_zero h).mpr fun r hr ↦
      let ⟨s, hrs⟩ := (hh.map_eq_zero_iff r).mp hr; (mem_nonZeroDivisors_iff.mp (hS s.2)).2 r hrs,
     hh.isUnit, hh.exists_mul_eq⟩⟩

/-- Every right Ore localization `IsRightOreLocalization S h` is left flat over $R$. -/
theorem IsRightOreLocalization.isLeftFlat {S : Submonoid R} {h : R →+* Q}
    (hh : IsRightOreLocalization S h) : RingHom.IsLeftFlat.{u, v, w} h :=
  hh.isRightFractionRing.isLeftFlat

/-- Uniqueness up to `RingEquiv` fixing $R$ for any two right Ore localizations at $S$. -/
noncomputable def IsRightOreLocalization.ringEquiv {Q₁ : Type v} {Q₂ : Type w}
    [Ring Q₁] [Ring Q₂] {S : Submonoid R} {h₁ : R →+* Q₁} {h₂ : R →+* Q₂}
    (hh₁ : IsRightOreLocalization S h₁) (hh₂ : IsRightOreLocalization S h₂) : Q₁ ≃+* Q₂ :=
  hh₁.isRightFractionRing.ringEquiv hh₂.isRightFractionRing

/-- `IsRightOreLocalization.ringEquiv` fixes $R$. -/
@[simp, grind =]
theorem IsRightOreLocalization.ringEquiv_map {Q₁ : Type v} {Q₂ : Type w}
    [Ring Q₁] [Ring Q₂] {S : Submonoid R} {h₁ : R →+* Q₁} {h₂ : R →+* Q₂}
    (hh₁ : IsRightOreLocalization S h₁) (hh₂ : IsRightOreLocalization S h₂) (r : R) :
    hh₁.ringEquiv hh₂ (h₁ r) = h₂ r :=
  hh₁.isRightFractionRing.ringEquiv_map hh₂.isRightFractionRing r

/-- Uniqueness of any ring isomorphism between right Ore localizations fixing $R$. -/
theorem IsRightOreLocalization.ringEquiv_unique {Q₁ : Type v} {Q₂ : Type w}
    [Ring Q₁] [Ring Q₂] {S : Submonoid R} {h₁ : R →+* Q₁} {h₂ : R →+* Q₂}
    (hh₁ : IsRightOreLocalization S h₁) (hh₂ : IsRightOreLocalization S h₂)
    (φ : Q₁ ≃+* Q₂) (hφ : ∀ r : R, φ (h₁ r) = h₂ r) : φ = hh₁.ringEquiv hh₂ :=
  hh₁.isRightFractionRing.ringEquiv_unique hh₂.isRightFractionRing φ hφ

end ClassicalRightQuotient

section HasClassicalRightQuotient

/-- A ring $R$ admits a classical right quotient ring $Q_{\mathrm{cl}}^r(R)$ in its universe
(realized as an `OreLocalization.IsRightOreLocalization R⁰ h`). -/
def HasRightClassicalQuotient (R : Type u) [Ring R] : Prop :=
  ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q), IsRightOreLocalization R⁰ h

/-- Definitional unfolding of `HasRightClassicalQuotient`. -/
theorem hasRightClassicalQuotient_def (R : Type u) [Ring R] : HasRightClassicalQuotient R =
    ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q), IsRightOreLocalization R⁰ h := (rfl)

/-- Characterization of `HasRightClassicalQuotient`. -/
@[simp, grind =]
theorem hasRightClassicalQuotient_iff (R : Type u) [Ring R] :
    HasRightClassicalQuotient R ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q), IsRightOreLocalization R⁰ h := Iff.rfl

/-- **Ore's Existence Theorem for Classical Right Quotient Rings**: $R$ admits a classical right
quotient ring if and only if $R^0$ satisfies `SatisfiesRightOre`. -/
theorem hasRightClassicalQuotient_iff_satisfiesRightOre (R : Type u) [Ring R] :
    HasRightClassicalQuotient R ↔ SatisfiesRightOre R⁰ := by
  have hiff : HasRightClassicalQuotient R ↔ HasRightFractionRing R⁰ :=
    ⟨fun ⟨Q, _, h, hh⟩ ↦ ⟨Q, inferInstance, h, hh.isRightFractionRing⟩,
     fun ⟨Q, _, h, hh⟩ ↦ ⟨Q, inferInstance, h,
       (isRightOreLocalization_iff_isRightFractionRing (S := R⁰) le_rfl).mpr hh⟩⟩
  rw [hiff, hasRightFractionRing_iff_satisfiesRightOre_and_torsion_subset]
  exact ⟨fun h ↦ h.1,
    fun h ↦ ⟨h, leftTorsionSet_subset_rightTorsionSet_of_isRegularSubmonoid le_rfl⟩⟩

/-- Every commutative ring admits a classical right quotient ring. -/
theorem hasRightClassicalQuotient_of_commRing (A : Type u) [CommRing A] :
    HasRightClassicalQuotient A :=
  (hasRightClassicalQuotient_iff_satisfiesRightOre A).mpr (satisfiesRightOre_of_commRing A⁰)

/-- Transport of `HasRightClassicalQuotient` across a ring isomorphism. -/
theorem hasRightClassicalQuotient_of_ringEquiv {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (e : R ≃+* R') : HasRightClassicalQuotient R ↔ HasRightClassicalQuotient R' := by
  rw [hasRightClassicalQuotient_iff_satisfiesRightOre,
    hasRightClassicalQuotient_iff_satisfiesRightOre]
  have hmap : (nonZeroDivisors R).map e.toMonoidHom = nonZeroDivisors R' := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ mem_nonZeroDivisors_iff.mpr ⟨fun y hy ↦ ?_,
      fun y hy ↦ ?_⟩, fun hx ↦ ⟨e.symm x, mem_nonZeroDivisors_iff.mpr ⟨fun y hy ↦ ?_,
      fun y hy ↦ ?_⟩, e.apply_symm_apply x⟩⟩
    · simpa using congr_arg e ((mem_nonZeroDivisors_iff.mp ha).1 (e.symm y)
        (e.injective (by simpa using hy)))
    · simpa using congr_arg e ((mem_nonZeroDivisors_iff.mp ha).2 (e.symm y)
        (e.injective (by simpa using hy)))
    · have h0 : x * e y = 0 := by simpa using congr_arg e hy
      exact e.injective (by simpa using (mem_nonZeroDivisors_iff.mp hx).1 (e y) h0)
    · have h0 : e y * x = 0 := by simpa using congr_arg e hy
      exact e.injective (by simpa using (mem_nonZeroDivisors_iff.mp hx).2 (e y) h0)
  rw [← hmap, satisfiesRightOre_map_ringEquiv_iff]

end HasClassicalRightQuotient

/-! ### 7. Concrete Positive and Negative Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- $\mathbb{Q}$ is the classical right quotient ring of $\mathbb{Z}$ via `Int.castRingHom ℚ`. -/
theorem isRightOreLocalization_intCast_rat :
    IsRightOreLocalization ℤ⁰ (Int.castRingHom ℚ) := by
  refine ⟨Int.cast_injective, fun c ↦ ?_, fun q ↦ ?_⟩
  · have hc0 : (c : ℤ) ≠ 0 := fun h0 ↦
      one_ne_zero ((mem_nonZeroDivisors_iff.mp c.2).1 1 (by simp [h0]))
    rw [isUnit_iff_ne_zero, eq_intCast]; exact_mod_cast hc0
  · exact ⟨q.num, ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩,
      by simp [Rat.mul_den_eq_num]⟩

/-- Positive witness: $\mathbb{Z}$ admits a classical right quotient ring. -/
theorem hasRightClassicalQuotient_int : HasRightClassicalQuotient ℤ :=
  ⟨ℚ, inferInstance, Int.castRingHom ℚ, isRightOreLocalization_intCast_rat⟩

/-- Positive witness: `Int.castRingHom ℚ` is left flat in every universe $w$. -/
theorem isLeftFlat_intCast_rat : RingHom.IsLeftFlat.{0, 0, w} (Int.castRingHom ℚ) :=
  isRightOreLocalization_intCast_rat.isLeftFlat

/-- Positive non-injective witness: a nontrivial right ring of fractions of $\mathbb{Z}/6\mathbb{Z}$
at `Submonoid.powers 2` whose localization map is non-injective with kernel $\langle 3 \rangle$. -/
theorem exists_nontrivial_noninjective_isRightFractionRing :
    ∃ (S : Submonoid (ZMod 6)) (Q : Type) (_ : Ring Q) (_ : Nontrivial Q) (h : ZMod 6 →+* Q),
      IsRightFractionRing S h ∧ ¬ Function.Injective h ∧
        TwoSidedIdeal.ker h = TwoSidedIdeal.span {(3 : ZMod 6)} := by
  have hden := isDenominatorSet_powers_two_zmod6
  have hS := hden.isRightDenominatorSet
  rcases isRightDenominatorSet_iff_zero_notMem_and_nonempty_oreSet_op.mp hS with ⟨h0, ⟨_⟩⟩
  rcases (nontrivial_iff (S := (Submonoid.powers (2 : ZMod 6)).op) (R := (ZMod 6)ᵐᵒᵖ)).mpr
      (fun h ↦ h0 (by simpa using h)) with ⟨a, b, hab⟩
  have hker : TwoSidedIdeal.ker (rightFractionHom (Submonoid.powers (2 : ZMod 6))) =
      TwoSidedIdeal.span {(3 : ZMod 6)} :=
    (ker_rightFractionHom hS.satisfiesRightOre).trans <|
      hden.leftAssocIdeal_eq_rightAssocIdeal.symm.trans
        leftAssocIdeal_powers_two_zmod6_eq_span_three
  refine ⟨Submonoid.powers (2 : ZMod 6), RightOreQuotient (Submonoid.powers (2 : ZMod 6)),
    inferInstance, ⟨⟨MulOpposite.op a, MulOpposite.op b, fun h ↦ hab (MulOpposite.op_injective h)⟩⟩,
    rightFractionHom _, isRightFractionRing_rightFractionHom _, fun hinj ↦ ?_, hker⟩
  have h3 : (3 : ZMod 6) ∈ TwoSidedIdeal.ker (rightFractionHom (Submonoid.powers (2 : ZMod 6))) :=
    hker ▸ TwoSidedIdeal.subset_span (Set.mem_singleton (3 : ZMod 6))
  exact (by decide : (3 : ZMod 6) ≠ 0) (hinj (by simpa [TwoSidedIdeal.mem_ker] using h3))

private def matrixE00 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def matrixE10 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private theorem matrixE10_mul_pow_matrixE00 : ∀ n : ℕ, matrixE10 * matrixE00 ^ n = matrixE10
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, ← mul_assoc, matrixE10_mul_pow_matrixE00 n]; ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixE10, matrixE00, Matrix.mul_apply]

/-- Negative witness: `Submonoid.powers E_{00}` in $M_2(\mathbb{Z})$ fails right reversibility
(`leftTorsionSet ⊆ rightTorsionSet`). -/
theorem not_leftTorsionSet_subset_rightTorsionSet_powers_matrixE00 :
    let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    ¬ leftTorsionSet (Submonoid.powers e) ⊆ rightTorsionSet (Submonoid.powers e) := by
  intro e hrev
  have hm : matrixE00 * matrixE10 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixE00, matrixE10, Matrix.mul_apply]
  rcases mem_rightTorsionSet_iff.mp
      (hrev (mem_leftTorsionSet_iff.mpr ⟨⟨e, 1, pow_one e⟩, hm⟩)) with ⟨⟨_, n, rfl⟩, h0⟩
  change matrixE10 * matrixE00 ^ n = 0 at h0; rw [matrixE10_mul_pow_matrixE00] at h0
  have h10 := congr_fun (congr_fun h0 1) 0; simp [matrixE10] at h10

/-- Negative witness: `Submonoid.powers E_{00}` is not a right denominator set. -/
theorem not_isRightDenominatorSet_powers_matrixE00 :
    let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    ¬ IsRightDenominatorSet (Submonoid.powers e) :=
  fun h ↦ not_leftTorsionSet_subset_rightTorsionSet_powers_matrixE00 h.leftTorsionSet_subset

/-- Negative witness: `Submonoid.powers E_{00}` admits no right ring of fractions. -/
theorem not_hasRightFractionRing_powers_matrixE00 :
    let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    ¬ HasRightFractionRing (Submonoid.powers e) :=
  fun h ↦ not_leftTorsionSet_subset_rightTorsionSet_powers_matrixE00
    (hasRightFractionRing_iff_satisfiesRightOre_and_torsion_subset.mp h).2

private theorem freeMonoid_single_mul_coeff (b : Bool) (f : MonoidAlgebra ℚ (FreeMonoid Bool))
    (w : FreeMonoid Bool) :
    (MonoidAlgebra.single (FreeMonoid.of b) (1 : ℚ) * f).coeff (FreeMonoid.of b * w) =
      f.coeff w := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change (Finsupp.single (FreeMonoid.of b) (1 : ℚ)).sum _ = f.coeff w
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum, Finset.sum_eq_single w]
  · simp
  · intro u _ huw; simp [show FreeMonoid.of b * u ≠
      FreeMonoid.of b * w from fun h ↦ huw (mul_left_cancel h)]
  · intro hw; simp [Finsupp.notMem_support_iff.mp hw]

private theorem freeMonoid_mul_single_coeff (b : Bool) (f : MonoidAlgebra ℚ (FreeMonoid Bool))
    (w : FreeMonoid Bool) :
    (f * MonoidAlgebra.single (FreeMonoid.of b) (1 : ℚ)).coeff (w * FreeMonoid.of b) =
      f.coeff w := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single w]
  · change (Finsupp.single (FreeMonoid.of b) (1 : ℚ)).sum _ = f.coeff w
    rw [Finsupp.sum_single_index (by simp)]; simp
  · intro u _ huw; change (Finsupp.single (FreeMonoid.of b) (1 : ℚ)).sum _ = 0
    rw [Finsupp.sum_single_index (by simp)]
    simp [show u * FreeMonoid.of b ≠ w * FreeMonoid.of b from fun h ↦ huw (mul_right_cancel h)]
  · intro hw; simp [Finsupp.notMem_support_iff.mp hw]

private theorem freeMonoid_single_mem_nonZeroDivisors (b : Bool) :
    MonoidAlgebra.single (FreeMonoid.of b) (1 : ℚ) ∈
      nonZeroDivisors (MonoidAlgebra ℚ (FreeMonoid Bool)) :=
  mem_nonZeroDivisors_iff.mpr
    ⟨fun _ hf ↦ MonoidAlgebra.ext (Finsupp.ext fun w ↦ by
      simpa [freeMonoid_single_mul_coeff] using
        congr_arg (fun g : MonoidAlgebra ℚ (FreeMonoid Bool) ↦ g.coeff (FreeMonoid.of b * w)) hf),
     fun _ hf ↦ MonoidAlgebra.ext (Finsupp.ext fun w ↦ by
      simpa [freeMonoid_mul_single_coeff] using
        congr_arg (fun g : MonoidAlgebra ℚ (FreeMonoid Bool) ↦ g.coeff (w * FreeMonoid.of b)) hf)⟩

/-- Negative witness: $\mathbb{Q}\langle x, y \rangle$ admits no classical right quotient ring. -/
theorem not_hasRightClassicalQuotient_freeAlgebra_rat_bool :
    ¬ HasRightClassicalQuotient (FreeAlgebra ℚ Bool) := by
  classical
  rw [hasRightClassicalQuotient_of_ringEquiv
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Bool)).toRingEquiv,
    hasRightClassicalQuotient_iff_satisfiesRightOre]
  intro hore
  let x : MonoidAlgebra ℚ (FreeMonoid Bool) := MonoidAlgebra.single (FreeMonoid.of false) 1
  let y : MonoidAlgebra ℚ (FreeMonoid Bool) := MonoidAlgebra.single (FreeMonoid.of true) 1
  rcases hore x ⟨y, freeMonoid_single_mem_nonZeroDivisors true⟩ with ⟨r', s', heq⟩
  have hs0 : (s' : MonoidAlgebra ℚ (FreeMonoid Bool)) ≠ 0 := fun h0 ↦
    one_ne_zero ((mem_nonZeroDivisors_iff.mp s'.2).1 1 (by simp [h0]))
  rcases (by by_contra h; push Not at h; exact hs0 (MonoidAlgebra.ext (Finsupp.ext fun w ↦ by
    simpa using h w)) : ∃ w, (s' : MonoidAlgebra ℚ (FreeMonoid Bool)).coeff w ≠ 0) with ⟨w, hw⟩
  have hrhs : (y * r').coeff (FreeMonoid.of false * w) = 0 := by
    rw [MonoidAlgebra.coeff_mul]
    change (Finsupp.single (FreeMonoid.of true) (1 : ℚ)).sum _ = 0
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [show FreeMonoid.of true * u ≠ FreeMonoid.of false * w from fun h ↦ by
      have hlist := congr_arg FreeMonoid.toList h; simp at hlist]
  have hval := congr_arg (fun g : MonoidAlgebra ℚ (FreeMonoid Bool) ↦
    g.coeff (FreeMonoid.of false * w)) heq
  rw [freeMonoid_single_mul_coeff false s' w, hrhs] at hval; exact hw hval

/-- Existential negative witness for `HasRightClassicalQuotient`. -/
theorem exists_not_hasRightClassicalQuotient :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ HasRightClassicalQuotient R :=
  ⟨FreeAlgebra ℚ Bool, inferInstance, inferInstance,
    not_hasRightClassicalQuotient_freeAlgebra_rat_bool⟩

end NonVacuityWitnesses

end OreLocalization
