module

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
public import PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.Order.Ring.Ordering.Basic
import TauCeti.Algebra.Order.Ring.Ordering.Extension
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Quadratic Preorderings, Ordering Cones, and Artin–Schreier Theory of Formally Real Fields

This module develops the canonical Artin–Schreier cone theory of formally real, ordered, and real
closed fields on top of `Mathlib.Algebra.Order.Ring.Ordering`, `Mathlib.FieldTheory.IsRealClosed`,
`TauCeti.Algebra.Order.Ring.Ordering`, and
`PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic`:

1. **Quadratic preordering cones (`PaperLib.FieldTheory.OrderedValuation.PreorderingCone`)**:
   bundled quadratic preorderings `P ⊆ K` on a field `K` (subsemirings containing all squares and
   excluding `-1`), with `SetLike`, `SubsemiringClass`, `PartialOrder`, order isomorphism to
   `{S : Subsemiring K // S.IsPreordering}`, inversion/division closure, pointedness
   (`P ∩ (-P) = {0}`), characteristic zero, minimal sum-of-squares preordering
   `PreorderingCone.sumSq`, quadratic adjunction `PreorderingCone.adjoin`, functorial pullback
   `PreorderingCone.comap`, and directed suprema `PreorderingCone.iSup`.
2. **Maximal positive ordering cones (`PaperLib.FieldTheory.OrderedValuation.OrderingCone`)**:
   total (`x ∈ O ∨ -x ∈ O`) preordering cones on a field `K`, canonical bijections with
   `RealSpectrum K` (`OrderingCone.equivRealSpectrum`) and with compatible linear field orders
   (`OrderingCone.equivLinearOrder`), equivalence between maximality as a preordering cone and
   totality (`PreorderingCone.isMax_iff_spanning`), Zorn extension
   (`PreorderingCone.exists_orderingCone_le`, `PreorderingCone.exists_orderingCone_le_mem`),
   Artin's preordering intersection theorem (`PreorderingCone.coe_eq_iInter_orderingCones`),
   multiplicative sign characters (`OrderingCone.signHom`), and pullback (`OrderingCone.comap`).
3. **Formally real fields and Artin–Schreier characterizations**:
   `IsFormallyRealField K` (existence of a compatible linear field ordering), the Artin–Schreier
   existence theorem `artinSchreier_formallyReal_iff_negOne_notSumSq`
   (`IsFormallyRealField K ↔ ¬ IsSumSq (-1 : K)`), the six-way `artinSchreier_tfae` equivalence,
   and Artin's characterization of sums of squares as totally positive elements
   (`artinSchreier_sumOfSquares_eq_inter_orderings`,
   `artinSchreier_isSumSq_iff_forall_orderingCone`,
   `artinSchreier_isSumSq_iff_forall_linearOrder`, and the general `char ≠ 2` form
   `isSumSq_iff_forall_orderingCone_of_two_ne_zero`).
4. **Real-closed intermediate-value and odd-degree root properties**:
   uniqueness of the preordering and ordering cone on a real closed field
   (`realClosedUniqueOrderingCone`, `realClosedUniquePreorderingCone`), closed-interval,
   open-interval, and general intermediate-value theorems for polynomials
   (`realClosed_intermediate_value_Icc`, `realClosed_intermediate_value_Ioo`,
   `realClosed_intermediate_value_between`), odd-degree root existence
   (`realClosed_exists_root_of_odd_natDegree`), and ordered equivalences
   (`realClosed_iff_intermediate_value`, `realClosed_iff_nonneg_isSquare_and_odd_root`).
5. **Non-vacuity and sharpness witnesses**:
   explicit witnesses on `ℚ`, `ℝ`, `ℂ`, `ZMod 2`, and the quadratic number field `ℚ(√2)` (which
   admits two distinct ordering cones separating `√2` from sums of squares).

## Main declarations

- `PaperLib.FieldTheory.OrderedValuation.PreorderingCone`
- `PaperLib.FieldTheory.OrderedValuation.OrderingCone`
- `PaperLib.FieldTheory.OrderedValuation.OrderingCone.equivLinearOrder`
- `PaperLib.FieldTheory.OrderedValuation.IsFormallyRealField`
- `PaperLib.FieldTheory.OrderedValuation.artinSchreier_formallyReal_iff_negOne_notSumSq`
- `PaperLib.FieldTheory.OrderedValuation.artinSchreier_sumOfSquares_eq_inter_orderings`
- `PaperLib.FieldTheory.OrderedValuation.realClosedUniqueOrderingCone`
- `PaperLib.FieldTheory.OrderedValuation.realClosed_intermediate_value_Icc`
- `PaperLib.FieldTheory.OrderedValuation.realClosed_exists_root_of_odd_natDegree`
-/

public section

open scoped Polynomial

namespace PaperLib.FieldTheory.OrderedValuation

universe u v

/-! ### Section 1: Quadratic Preordering Cones -/

/-- A quadratic preordering cone on a field `K`: a subsemiring `P ⊆ K` containing all squares
`K²` and excluding `-1`. -/
@[ext]
structure PreorderingCone (K : Type u) [Field K] where
  /-- The underlying subsemiring of `K`. -/
  toSubsemiring : Subsemiring K
  /-- Proof that the underlying subsemiring is a ring preordering. -/
  isPreordering : toSubsemiring.IsPreordering

namespace PreorderingCone

variable {K : Type u} [Field K] {L : Type v} [Field L]

instance instSetLike : SetLike (PreorderingCone K) K where
  coe P := (P.toSubsemiring : Set K)
  coe_injective P Q h := by
    cases P
    cases Q
    congr
    exact SetLike.coe_injective h

instance instSubsemiringClass : SubsemiringClass (PreorderingCone K) K where
  add_mem {P} := P.toSubsemiring.add_mem
  zero_mem P := P.toSubsemiring.zero_mem
  mul_mem {P} := P.toSubsemiring.mul_mem
  one_mem P := P.toSubsemiring.one_mem

instance instPartialOrder : PartialOrder (PreorderingCone K) :=
  PartialOrder.lift (fun P : PreorderingCone K ↦ P.toSubsemiring)
    (fun P Q h ↦ by cases P; cases Q; cases h; rfl)

/-- Membership in `P.toSubsemiring` agrees with membership in `P`. -/
@[simp, grind =]
theorem mem_toSubsemiring {P : PreorderingCone K} {x : K} :
    x ∈ P.toSubsemiring ↔ x ∈ P :=
  Iff.rfl

/-- Coercion of `P.toSubsemiring` to `Set K` agrees with coercion of `P`. -/
@[simp]
theorem coe_toSubsemiring (P : PreorderingCone K) :
    (P.toSubsemiring : Set K) = (P : Set K) :=
  rfl

/-- Membership in `PreorderingCone.mk S hS` reduces to membership in `S`. -/
@[simp, grind =]
theorem mem_mk {S : Subsemiring K} {hS : S.IsPreordering} {x : K} :
    x ∈ PreorderingCone.mk S hS ↔ x ∈ S :=
  Iff.rfl

/-- `toSubsemiring` is injective on `PreorderingCone K`. -/
theorem toSubsemiring_injective : Function.Injective (toSubsemiring (K := K)) :=
  fun P Q h ↦ by cases P; cases Q; cases h; rfl

/-- Order on `PreorderingCone K` is inclusion of underlying sets. -/
theorem le_def {P Q : PreorderingCone K} : P ≤ Q ↔ (P : Set K) ⊆ (Q : Set K) :=
  Iff.rfl

/-- Order on `PreorderingCone K` agrees with order on underlying subsemirings. -/
@[simp]
theorem toSubsemiring_le_toSubsemiring {P Q : PreorderingCone K} :
    P.toSubsemiring ≤ Q.toSubsemiring ↔ P ≤ Q :=
  Iff.rfl

/-- Strict order on `PreorderingCone K` agrees with strict order on underlying subsemirings. -/
@[simp]
theorem toSubsemiring_lt_toSubsemiring {P Q : PreorderingCone K} :
    P.toSubsemiring < Q.toSubsemiring ↔ P < Q :=
  Iff.rfl

/-- Every square belongs to a preordering cone. -/
theorem mem_of_isSquare (P : PreorderingCone K) {x : K} (hx : IsSquare x) : x ∈ P :=
  P.isPreordering.mem_of_isSquare hx

/-- `x * x` belongs to every preordering cone. -/
@[simp]
theorem mul_self_mem (P : PreorderingCone K) (x : K) : x * x ∈ P :=
  P.isPreordering.mul_self_mem x

/-- `x ^ 2` belongs to every preordering cone. -/
@[simp]
theorem sq_mem (P : PreorderingCone K) (x : K) : x ^ 2 ∈ P :=
  P.isPreordering.pow_two_mem x

/-- Every sum of squares belongs to every preordering cone. -/
theorem mem_of_isSumSq (P : PreorderingCone K) {x : K} (hx : IsSumSq x) : x ∈ P :=
  P.isPreordering.mem_of_isSumSq hx

/-- The subsemiring of sums of squares is contained in every preordering cone. -/
theorem sumSq_le (P : PreorderingCone K) : Subsemiring.sumSq K ≤ P.toSubsemiring :=
  P.isPreordering.sumSq_le

/-- `-1` never belongs to a preordering cone. -/
@[simp]
theorem neg_one_notMem (P : PreorderingCone K) : (-1 : K) ∉ P :=
  P.isPreordering.neg_one_notMem

/-- Every natural number cast belongs to every preordering cone. -/
theorem natCast_mem (P : PreorderingCone K) (n : ℕ) : (n : K) ∈ P :=
  _root_.natCast_mem P n

/-- Preordering cones on a field are closed under multiplicative inversion. -/
theorem inv_mem (P : PreorderingCone K) {x : K} (hx : x ∈ P) : x⁻¹ ∈ P := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have hEq : x⁻¹ = x * (x⁻¹) ^ 2 := by field_simp [h0]
    rw [hEq]
    exact mul_mem hx (P.sq_mem x⁻¹)

/-- Preordering cones on a field are closed under division. -/
theorem div_mem (P : PreorderingCone K) {x y : K} (hx : x ∈ P) (hy : y ∈ P) : x / y ∈ P := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (P.inv_mem hy)

/-- Every preordering cone on a field is pointed: `x ∈ P` and `-x ∈ P` imply `x = 0`. -/
theorem eq_zero_of_mem_of_neg_mem (P : PreorderingCone K) {x : K}
    (hx : x ∈ P) (hnx : -x ∈ P) : x = 0 := by
  by_contra h0
  have hneg : (-1 : K) ∈ P := by
    have hEq : (-1 : K) = (-x) * x⁻¹ := by field_simp [h0]
    rw [hEq]
    exact mul_mem hnx (P.inv_mem hx)
  exact P.neg_one_notMem hneg

/-- No preordering cone equals `⊤`. -/
theorem toSubsemiring_ne_top (P : PreorderingCone K) : P.toSubsemiring ≠ ⊤ := fun h ↦
  P.neg_one_notMem (by rw [← mem_toSubsemiring, h]; trivial)

/-- A field admitting a preordering cone is semireal. -/
theorem isSemireal (P : PreorderingCone K) : IsSemireal K :=
  isSemireal_iff_not_isSumSq_neg_one.mpr fun h ↦ P.neg_one_notMem (P.mem_of_isSumSq h)

/-- A field admitting a preordering cone has characteristic zero. -/
theorem charZero (P : PreorderingCone K) : CharZero K := by
  have : IsSemireal K := P.isSemireal
  infer_instance

/-- Canonical order isomorphism between `PreorderingCone K` and
`{S : Subsemiring K // S.IsPreordering}`. -/
@[expose]
def equivSubtype : PreorderingCone K ≃o {S : Subsemiring K // S.IsPreordering} where
  toFun P := ⟨P.toSubsemiring, P.isPreordering⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv P := by cases P; rfl
  right_inv S := by cases S; rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `equivSubtype`. -/
@[simp]
theorem equivSubtype_apply (P : PreorderingCone K) :
    equivSubtype P = ⟨P.toSubsemiring, P.isPreordering⟩ :=
  rfl

/-- Definitional formula for `equivSubtype.symm`. -/
@[simp]
theorem equivSubtype_symm_apply (S : {S : Subsemiring K // S.IsPreordering}) :
    equivSubtype.symm S = ⟨S.1, S.2⟩ :=
  rfl

variable (K) in
/-- The minimal quadratic preordering cone `Σ K²` on a semireal field `K`. -/
@[expose]
def sumSq [IsSemireal K] : PreorderingCone K :=
  ⟨Subsemiring.sumSq K, Subsemiring.IsPreordering.sumSq⟩

/-- Definitional characterization of `PreorderingCone.sumSq`. -/
theorem sumSq_def [IsSemireal K] :
    (sumSq K).toSubsemiring = Subsemiring.sumSq K :=
  rfl

/-- Membership in `PreorderingCone.sumSq K` is `IsSumSq`. -/
@[simp, grind =]
theorem mem_sumSq_iff [IsSemireal K] {x : K} : x ∈ sumSq K ↔ IsSumSq x :=
  Subsemiring.mem_sumSq

/-- `PreorderingCone.sumSq K` is the least preordering cone on `K`. -/
theorem sumSq_le_self [IsSemireal K] (P : PreorderingCone K) : sumSq K ≤ P :=
  P.sumSq_le

/-- Quadratic adjunction `P[a] := P + a · P` of an element `a` with `-a ∉ P` to a preordering
cone `P`. -/
def adjoin (P : PreorderingCone K) {a : K} (ha : -a ∉ P) : PreorderingCone K :=
  ⟨P.isPreordering.adjoin a, P.isPreordering.isPreordering_adjoin ha⟩

/-- Membership in `P.adjoin ha`: elements of the form `u + a * v` with `u, v ∈ P`. -/
@[grind =]
theorem mem_adjoin_iff (P : PreorderingCone K) {a : K} (ha : -a ∉ P) {x : K} :
    x ∈ P.adjoin ha ↔ ∃ u ∈ P, ∃ v ∈ P, x = u + a * v :=
  P.isPreordering.mem_adjoin a x

/-- `P` is contained in `P.adjoin ha`. -/
theorem le_adjoin (P : PreorderingCone K) {a : K} (ha : -a ∉ P) : P ≤ P.adjoin ha :=
  P.isPreordering.le_adjoin a

/-- `a` belongs to `P.adjoin ha`. -/
theorem self_mem_adjoin (P : PreorderingCone K) {a : K} (ha : -a ∉ P) : a ∈ P.adjoin ha :=
  P.isPreordering.self_mem_adjoin a

/-- Universal property of `P.adjoin ha`. -/
theorem adjoin_le_iff (P : PreorderingCone K) {a : K} (ha : -a ∉ P) {Q : PreorderingCone K} :
    P.adjoin ha ≤ Q ↔ P ≤ Q ∧ a ∈ Q :=
  P.isPreordering.adjoin_le_iff a

/-- Adjoining `a ∉ P` with `-a ∉ P` strictly enlarges `P`. -/
theorem lt_adjoin_of_notMem (P : PreorderingCone K) {a : K} (ha : -a ∉ P) (hnot : a ∉ P) :
    P < P.adjoin ha :=
  lt_of_le_of_ne (P.le_adjoin ha) fun hEq ↦ hnot (hEq ▸ P.self_mem_adjoin ha)

/-- Functorial pullback of a preordering cone along a field homomorphism `f : K →+* L`. -/
@[expose]
def comap (f : K →+* L) (P : PreorderingCone L) : PreorderingCone K where
  toSubsemiring := P.toSubsemiring.comap f
  isPreordering :=
    { mem_of_isSquare := fun {x} hx ↦ by
        rcases hx with ⟨y, rfl⟩
        change f (y * y) ∈ P
        rw [map_mul]
        exact P.mul_self_mem (f y)
      neg_one_notMem := fun h ↦ by
        change f (-1 : K) ∈ P at h
        simp [map_neg, map_one] at h }

/-- Definitional formula for `PreorderingCone.comap`. -/
theorem comap_def (f : K →+* L) (P : PreorderingCone L) :
    (P.comap f).toSubsemiring = P.toSubsemiring.comap f :=
  rfl

/-- Membership in `P.comap f`. -/
@[simp, grind =]
theorem mem_comap (f : K →+* L) (P : PreorderingCone L) {x : K} :
    x ∈ P.comap f ↔ f x ∈ P :=
  Iff.rfl

/-- Pullback along the identity homomorphism is the identity. -/
@[simp]
theorem comap_id (P : PreorderingCone K) : P.comap (RingHom.id K) = P := by
  ext x; rfl

/-- Pullback is contravariantly functorial under composition of field homomorphisms. -/
theorem comap_comp {M : Type*} [Field M] (g : L →+* M) (f : K →+* L) (P : PreorderingCone M) :
    (P.comap g).comap f = P.comap (g.comp f) := by
  ext x; rfl

/-- Pullback is monotone in the preordering cone. -/
theorem comap_mono (f : K →+* L) {P Q : PreorderingCone L} (h : P ≤ Q) :
    P.comap f ≤ Q.comap f :=
  fun _ hx ↦ h hx

/-- Directed supremum of a nonempty directed family of preordering cones on `K`. -/
@[expose]
def iSup {ι : Type*} [Nonempty ι] (S : ι → PreorderingCone K)
    (hd : Directed (· ≤ ·) S) : PreorderingCone K where
  toSubsemiring := ⨆ i, (S i).toSubsemiring
  isPreordering :=
    Subsemiring.IsPreordering.iSup (fun i ↦ (S i).isPreordering)
      (fun i j ↦ by obtain ⟨k, hik, hjk⟩ := hd i j; exact ⟨k, hik, hjk⟩)

/-- Definitional formula for the directed supremum `PreorderingCone.iSup`. -/
theorem iSup_def {ι : Type*} [Nonempty ι] (S : ι → PreorderingCone K)
    (hd : Directed (· ≤ ·) S) :
    (iSup S hd).toSubsemiring = ⨆ i, (S i).toSubsemiring :=
  rfl

/-- Each member of a directed family is contained in its supremum. -/
theorem le_iSup {ι : Type*} [Nonempty ι] (S : ι → PreorderingCone K)
    (hd : Directed (· ≤ ·) S) (i : ι) : S i ≤ iSup S hd :=
  _root_.le_iSup (fun j ↦ (S j).toSubsemiring) i

/-- Universal property of the directed supremum `PreorderingCone.iSup`. -/
theorem iSup_le_iff {ι : Type*} [Nonempty ι] {S : ι → PreorderingCone K}
    (hd : Directed (· ≤ ·) S) {Q : PreorderingCone K} :
    iSup S hd ≤ Q ↔ ∀ i, S i ≤ Q :=
  _root_.iSup_le_iff (f := fun j ↦ (S j).toSubsemiring)

/-- Membership in a directed supremum is membership in some term of the family. -/
theorem mem_iSup_iff {ι : Type*} [Nonempty ι] {S : ι → PreorderingCone K}
    (hd : Directed (· ≤ ·) S) {x : K} :
    x ∈ iSup S hd ↔ ∃ i, x ∈ S i := by
  have hd' : Directed (· ≤ ·) (fun i ↦ (S i).toSubsemiring) := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact ⟨k, hik, hjk⟩
  change x ∈ (⨆ i, (S i).toSubsemiring) ↔ _
  rw [Subsemiring.mem_iSup_of_directed hd']
  rfl

end PreorderingCone

/-! ### Section 2: Maximal Positive Ordering Cones and Linear Field Orders -/

/-- A maximal positive ordering cone on a field `K`: a quadratic preordering cone `O ⊆ K` that
spans `K` (`x ∈ O ∨ -x ∈ O` for every `x : K`). -/
@[ext]
structure OrderingCone (K : Type u) [Field K] extends PreorderingCone K where
  /-- Totality (spanning property): every element or its negation belongs to the cone. -/
  mem_or_neg_mem' : ∀ x : K, x ∈ toSubsemiring ∨ -x ∈ toSubsemiring

namespace OrderingCone

variable {K : Type u} [Field K] {L : Type v} [Field L]

instance instSetLike : SetLike (OrderingCone K) K where
  coe O := (O.toSubsemiring : Set K)
  coe_injective O₁ O₂ h := by
    cases O₁
    cases O₂
    congr
    exact SetLike.coe_injective h

instance instSubsemiringClass : SubsemiringClass (OrderingCone K) K where
  add_mem {O} := O.toSubsemiring.add_mem
  zero_mem O := O.toSubsemiring.zero_mem
  mul_mem {O} := O.toSubsemiring.mul_mem
  one_mem O := O.toSubsemiring.one_mem

/-- Membership in `O.toPreorderingCone` agrees with membership in `O`. -/
@[simp, grind =]
theorem mem_toPreorderingCone {O : OrderingCone K} {x : K} :
    x ∈ O.toPreorderingCone ↔ x ∈ O :=
  Iff.rfl

/-- Membership in `O.toSubsemiring` agrees with membership in `O`. -/
@[grind =]
theorem mem_toSubsemiring {O : OrderingCone K} {x : K} :
    x ∈ O.toSubsemiring ↔ x ∈ O :=
  Iff.rfl

/-- Coercion of `O.toPreorderingCone` agrees with coercion of `O`. -/
@[simp]
theorem coe_toPreorderingCone (O : OrderingCone K) :
    (O.toPreorderingCone : Set K) = (O : Set K) :=
  rfl

/-- `toPreorderingCone` is injective on `OrderingCone K`. -/
theorem toPreorderingCone_injective :
    Function.Injective (toPreorderingCone (K := K)) :=
  fun O₁ O₂ h ↦ by cases O₁; cases O₂; cases h; rfl

/-- Totality: for every `x : K`, either `x ∈ O` or `-x ∈ O`. -/
theorem mem_or_neg_mem (O : OrderingCone K) (x : K) : x ∈ O ∨ -x ∈ O :=
  O.mem_or_neg_mem' x

/-- The underlying subsemiring of an ordering cone is spanning. -/
theorem isSpanning (O : OrderingCone K) : O.toSubsemiring.IsSpanning :=
  O.mem_or_neg_mem'

/-- The underlying subsemiring of an ordering cone is a Mathlib ring ordering. -/
theorem isOrdering (O : OrderingCone K) : O.toSubsemiring.IsOrdering :=
  O.isPreordering.isOrdering_of_isSpanning O.isSpanning

/-- `-1` never belongs to an ordering cone. -/
@[simp]
theorem neg_one_notMem (O : OrderingCone K) : (-1 : K) ∉ O :=
  O.toPreorderingCone.neg_one_notMem

/-- Every square belongs to an ordering cone. -/
theorem mem_of_isSquare (O : OrderingCone K) {x : K} (hx : IsSquare x) : x ∈ O :=
  O.toPreorderingCone.mem_of_isSquare hx

/-- `x ^ 2` belongs to every ordering cone. -/
@[simp]
theorem sq_mem (O : OrderingCone K) (x : K) : x ^ 2 ∈ O :=
  O.toPreorderingCone.sq_mem x

/-- Every sum of squares belongs to every ordering cone. -/
theorem mem_of_isSumSq (O : OrderingCone K) {x : K} (hx : IsSumSq x) : x ∈ O :=
  O.toPreorderingCone.mem_of_isSumSq hx

/-- Ordering cones are closed under inversion. -/
theorem inv_mem (O : OrderingCone K) {x : K} (hx : x ∈ O) : x⁻¹ ∈ O :=
  O.toPreorderingCone.inv_mem hx

/-- Ordering cones are closed under division. -/
theorem div_mem (O : OrderingCone K) {x y : K} (hx : x ∈ O) (hy : y ∈ O) : x / y ∈ O :=
  O.toPreorderingCone.div_mem hx hy

/-- Pointedness: `x ∈ O` and `-x ∈ O` imply `x = 0`. -/
theorem eq_zero_of_mem_of_neg_mem (O : OrderingCone K) {x : K}
    (hx : x ∈ O) (hnx : -x ∈ O) : x = 0 :=
  O.toPreorderingCone.eq_zero_of_mem_of_neg_mem hx hnx

/-- Characterization of non-membership in an ordering cone. -/
theorem notMem_iff (O : OrderingCone K) {x : K} : x ∉ O ↔ -x ∈ O ∧ x ≠ 0 := by
  constructor
  · intro hx
    refine ⟨(O.mem_or_neg_mem x).resolve_left hx, ?_⟩
    rintro rfl
    exact hx (zero_mem O)
  · rintro ⟨hnx, hx0⟩ hx
    exact hx0 (O.eq_zero_of_mem_of_neg_mem hx hnx)

/-- Nonzero product sign rule in an ordering cone. -/
theorem mul_mem_iff_of_ne_zero (O : OrderingCone K) {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    x * y ∈ O ↔ (x ∈ O ∧ y ∈ O) ∨ (-x ∈ O ∧ -y ∈ O) := by
  constructor
  · intro hxy
    rcases O.mem_or_neg_mem x with hx | hnx
    · left
      refine ⟨hx, ?_⟩
      have hEq : y = x⁻¹ * (x * y) := by field_simp [hx0]
      rw [hEq]
      exact mul_mem (O.inv_mem hx) hxy
    · right
      refine ⟨hnx, ?_⟩
      have hEq : -y = (-x)⁻¹ * (x * y) := by field_simp [hx0]
      rw [hEq]
      exact mul_mem (O.inv_mem hnx) hxy
  · rintro (⟨hx, hy⟩ | ⟨hnx, hny⟩)
    · exact mul_mem hx hy
    · have hEq : x * y = (-x) * (-y) := by ring
      rw [hEq]
      exact mul_mem hnx hny

/-- An ordering cone is a maximal element of `PreorderingCone K`. -/
theorem isMax_toPreorderingCone (O : OrderingCone K) : IsMax O.toPreorderingCone := by
  intro Q hOQ x hxQ
  rcases O.mem_or_neg_mem x with hxO | hnxO
  · exact hxO
  · have hx0 : x = 0 := Q.eq_zero_of_mem_of_neg_mem hxQ (hOQ hnxO)
    subst hx0
    exact zero_mem O

/-- Two ordering cones with `O₁ ≤ O₂` are equal. -/
theorem eq_of_le {O₁ O₂ : OrderingCone K}
    (h : O₁.toPreorderingCone ≤ O₂.toPreorderingCone) : O₁ = O₂ :=
  toPreorderingCone_injective (le_antisymm h (O₁.isMax_toPreorderingCone h))

/-- Convert an `OrderingCone K` into a point of the real spectrum `RealSpectrum K`. -/
@[expose]
def toRealSpectrum (O : OrderingCone K) : RealSpectrum K :=
  ⟨O.toSubsemiring, O.isOrdering⟩

/-- Convert a point of `RealSpectrum K` into an `OrderingCone K`. -/
@[expose]
def ofRealSpectrum (α : RealSpectrum K) : OrderingCone K :=
  ⟨⟨α.asSubsemiring, α.isPreordering⟩, α.isSpanning⟩

/-- Membership is preserved under `toRealSpectrum`. -/
@[simp, grind =]
theorem mem_toRealSpectrum {O : OrderingCone K} {x : K} :
    x ∈ O.toRealSpectrum ↔ x ∈ O :=
  Iff.rfl

/-- Membership is preserved under `ofRealSpectrum`. -/
@[simp, grind =]
theorem mem_ofRealSpectrum {α : RealSpectrum K} {x : K} :
    x ∈ ofRealSpectrum α ↔ x ∈ α :=
  Iff.rfl

variable (K) in
/-- Canonical bijection `OrderingCone K ≃ RealSpectrum K`. -/
@[expose]
def equivRealSpectrum : OrderingCone K ≃ RealSpectrum K where
  toFun := toRealSpectrum
  invFun := ofRealSpectrum
  left_inv O := by ext x; rfl
  right_inv α := by ext x; rfl

/-- Definitional formula for `equivRealSpectrum`. -/
@[simp]
theorem equivRealSpectrum_apply (O : OrderingCone K) :
    equivRealSpectrum K O = O.toRealSpectrum :=
  rfl

/-- Definitional formula for `(equivRealSpectrum K).symm`. -/
@[simp]
theorem equivRealSpectrum_symm_apply (α : RealSpectrum K) :
    (equivRealSpectrum K).symm α = ofRealSpectrum α :=
  rfl

/-- The linear field order on `K` induced by an ordering cone `O`: `x ≤ y ↔ y - x ∈ O`. -/
@[expose, instance_reducible]
noncomputable def toLinearOrder (O : OrderingCone K) : LinearOrder K :=
  O.toRealSpectrum.linearOrder

/-- Definitional characterization of `OrderingCone.toLinearOrder`. -/
theorem toLinearOrder_def (O : OrderingCone K) :
    O.toLinearOrder = O.toRealSpectrum.linearOrder :=
  rfl

/-- Order comparison in `O.toLinearOrder`: `x ≤ y ↔ y - x ∈ O`. -/
theorem toLinearOrder_le_iff (O : OrderingCone K) {x y : K} :
    O.toLinearOrder.le x y ↔ y - x ∈ O :=
  O.toRealSpectrum.linearOrder_le_iff

/-- Nonnegativity in `O.toLinearOrder` coincides with membership in `O`. -/
theorem toLinearOrder_nonneg_iff (O : OrderingCone K) {x : K} :
    O.toLinearOrder.le 0 x ↔ x ∈ O :=
  O.toRealSpectrum.linearOrder_nonneg_iff

/-- Strict positivity in `O.toLinearOrder`: `0 < x ↔ x ∈ O ∧ x ≠ 0`. -/
theorem toLinearOrder_pos_iff (O : OrderingCone K) {x : K} :
    O.toLinearOrder.lt 0 x ↔ x ∈ O ∧ x ≠ 0 :=
  O.toRealSpectrum.linearOrder_pos_iff

/-- Strict inequality in `O.toLinearOrder`: `x < y ↔ y - x ∈ O ∧ x ≠ y`. -/
theorem toLinearOrder_lt_iff (O : OrderingCone K) {x y : K} :
    O.toLinearOrder.lt x y ↔ y - x ∈ O ∧ x ≠ y := by
  rw [O.toLinearOrder.lt_iff_le_not_ge, toLinearOrder_le_iff, toLinearOrder_le_iff]
  constructor
  · rintro ⟨hyx, hxy⟩
    refine ⟨hyx, fun hEq ↦ hxy (by subst hEq; simp)⟩
  · rintro ⟨hyx, hne⟩
    refine ⟨hyx, fun hxy ↦ ?_⟩
    have hneg : -(y - x) ∈ O := by simpa [neg_sub] using hxy
    exact hne (sub_eq_zero.mp (O.eq_zero_of_mem_of_neg_mem hyx hneg)).symm

/-- The linear order induced by an ordering cone makes `K` a strictly ordered ring. -/
theorem isStrictOrderedRing (O : OrderingCone K) :
    @IsStrictOrderedRing K _ O.toLinearOrder.toPartialOrder :=
  O.toRealSpectrum.isStrictOrderedRing

/-- The ordering cone `{x : K | 0 ≤ x}` associated to a compatible linear field ordering. -/
@[expose]
def ofLinearOrder (o : LinearOrder K) (ho : @IsStrictOrderedRing K _ o.toPartialOrder) :
    OrderingCone K :=
  ofRealSpectrum (@RealSpectrum.ofLinearOrder K _ o ho)

/-- Membership in `ofLinearOrder o ho` is `o.le 0 x`. -/
@[simp, grind =]
theorem mem_ofLinearOrder_iff (o : LinearOrder K)
    (ho : @IsStrictOrderedRing K _ o.toPartialOrder) {x : K} :
    x ∈ ofLinearOrder o ho ↔ o.le 0 x :=
  mem_ofRealSpectrum.trans (@RealSpectrum.mem_ofLinearOrder_iff K _ o ho x)

/-- Round-trip: recovering the ordering cone from its induced linear order. -/
@[simp]
theorem ofLinearOrder_toLinearOrder (O : OrderingCone K) :
    ofLinearOrder O.toLinearOrder O.isStrictOrderedRing = O := by
  ext x
  exact (mem_ofLinearOrder_iff O.toLinearOrder O.isStrictOrderedRing).trans
    O.toLinearOrder_nonneg_iff

/-- Round-trip: recovering a compatible linear order from its nonnegative ordering cone. -/
theorem toLinearOrder_ofLinearOrder (o : LinearOrder K)
    (ho : @IsStrictOrderedRing K _ o.toPartialOrder) :
    (ofLinearOrder o ho).toLinearOrder = o := by
  let : LinearOrder K := o
  have : IsStrictOrderedRing K := ho
  refine LinearOrder.toPartialOrder_injective ?_
  ext x y
  change y - x ∈ ofLinearOrder o ho ↔ x ≤ y
  rw [mem_ofLinearOrder_iff]
  exact sub_nonneg

variable (K) in
/-- Canonical bijection between maximal positive ordering cones on `K` and compatible linear
field orders on `K`. -/
@[expose]
noncomputable def equivLinearOrder :
    OrderingCone K ≃ {o : LinearOrder K // @IsStrictOrderedRing K _ o.toPartialOrder} where
  toFun O := ⟨O.toLinearOrder, O.isStrictOrderedRing⟩
  invFun o := ofLinearOrder o.1 o.2
  left_inv O := ofLinearOrder_toLinearOrder O
  right_inv o := Subtype.ext (toLinearOrder_ofLinearOrder o.1 o.2)

/-- Definitional formula for `equivLinearOrder`. -/
@[simp]
theorem equivLinearOrder_apply (O : OrderingCone K) :
    (equivLinearOrder K O).1 = O.toLinearOrder :=
  rfl

/-- Definitional formula for `(equivLinearOrder K).symm`. -/
@[simp]
theorem equivLinearOrder_symm_apply
    (o : {o : LinearOrder K // @IsStrictOrderedRing K _ o.toPartialOrder}) :
    (equivLinearOrder K).symm o = ofLinearOrder o.1 o.2 :=
  rfl

/-- Functorial pullback of an ordering cone along a field homomorphism `f : K →+* L`. -/
@[expose]
def comap (f : K →+* L) (O : OrderingCone L) : OrderingCone K where
  toPreorderingCone := O.toPreorderingCone.comap f
  mem_or_neg_mem' x := by
    change f x ∈ O ∨ f (-x) ∈ O
    rw [map_neg]
    exact O.mem_or_neg_mem (f x)

/-- Definitional formula for `OrderingCone.comap`. -/
theorem comap_def (f : K →+* L) (O : OrderingCone L) :
    (O.comap f).toPreorderingCone = O.toPreorderingCone.comap f :=
  rfl

/-- Membership in `O.comap f`. -/
@[simp, grind =]
theorem mem_comap (f : K →+* L) (O : OrderingCone L) {x : K} :
    x ∈ O.comap f ↔ f x ∈ O :=
  Iff.rfl

/-- Pullback along the identity homomorphism is the identity. -/
@[simp]
theorem comap_id (O : OrderingCone K) : O.comap (RingHom.id K) = O := by
  ext x; rfl

/-- Pullback of ordering cones is contravariantly functorial. -/
theorem comap_comp {M : Type*} [Field M] (g : L →+* M) (f : K →+* L) (O : OrderingCone M) :
    (O.comap g).comap f = O.comap (g.comp f) := by
  ext x; rfl

/-- The multiplicative sign character `sgn_O : Kˣ →* ℤˣ` of an ordering cone `O`. -/
@[expose]
noncomputable def signHom (O : OrderingCone K) : Kˣ →* ℤˣ :=
  O.toRealSpectrum.signHom

/-- Definitional formula for `OrderingCone.signHom`. -/
theorem signHom_def (O : OrderingCone K) :
    O.signHom = O.toRealSpectrum.signHom :=
  rfl

/-- `O.signHom u = 1` if and only if `(u : K) ∈ O`. -/
@[simp, grind =]
theorem signHom_eq_one_iff (O : OrderingCone K) (u : Kˣ) :
    O.signHom u = 1 ↔ (u : K) ∈ O :=
  O.toRealSpectrum.signHom_eq_one_iff u

/-- `O.signHom u = -1` if and only if `-(u : K) ∈ O`. -/
theorem signHom_eq_neg_one_iff (O : OrderingCone K) (u : Kˣ) :
    O.signHom u = -1 ↔ -(u : K) ∈ O := by
  have hcases : O.signHom u = 1 ∨ O.signHom u = -1 := Int.units_eq_one_or (O.signHom u)
  constructor
  · intro h
    have h1 : O.signHom u ≠ 1 := by rw [h]; decide
    exact (O.notMem_iff.mp ((O.signHom_eq_one_iff u).not.mp h1)).1
  · intro hneg
    rcases hcases with h1 | hneg1
    · exfalso
      have hpos : (u : K) ∈ O := (O.signHom_eq_one_iff u).mp h1
      exact u.ne_zero (O.eq_zero_of_mem_of_neg_mem hpos hneg)
    · exact hneg1

/-- An ordering cone is uniquely determined by its multiplicative sign character on `Kˣ`. -/
theorem signHom_injective : Function.Injective (signHom (K := K)) := by
  intro O₁ O₂ h
  ext x
  by_cases hx : x = 0
  · subst hx; simp [zero_mem]
  · let u : Kˣ := Units.mk0 x hx
    have hEq : O₁.signHom u = O₂.signHom u := DFunLike.congr_fun h u
    change (u : K) ∈ O₁ ↔ (u : K) ∈ O₂
    rw [← O₁.signHom_eq_one_iff u, ← O₂.signHom_eq_one_iff u, hEq]

end OrderingCone

namespace PreorderingCone

variable {K : Type u} [Field K]

/-- Every quadratic preordering cone on a field extends to a maximal positive ordering cone
(Zorn's lemma). -/
theorem exists_orderingCone_le (P : PreorderingCone K) :
    ∃ O : OrderingCone K, P ≤ O.toPreorderingCone := by
  obtain ⟨Q, hPQ, hQ⟩ := P.isPreordering.exists_le_isOrdering
  exact ⟨⟨⟨Q, hQ.isPreordering⟩, hQ.isSpanning⟩, hPQ⟩

/-- If `-a ∉ P`, then `P` extends to an ordering cone containing `a`. -/
theorem exists_orderingCone_le_mem (P : PreorderingCone K) {a : K} (ha : -a ∉ P) :
    ∃ O : OrderingCone K, P ≤ O.toPreorderingCone ∧ a ∈ O := by
  obtain ⟨O, hO⟩ := (P.adjoin ha).exists_orderingCone_le
  exact ⟨O, le_trans (P.le_adjoin ha) hO, hO (P.self_mem_adjoin ha)⟩

/-- A preordering cone on a field is maximal if and only if it is spanning (`x ∈ P ∨ -x ∈ P`). -/
theorem isMax_iff_spanning {P : PreorderingCone K} :
    IsMax P ↔ ∀ x : K, x ∈ P ∨ -x ∈ P := by
  constructor
  · intro hmax x
    by_cases hnx : -x ∈ P
    · exact Or.inr hnx
    · left
      have hle : P.adjoin hnx ≤ P := hmax (P.le_adjoin hnx)
      exact hle (P.self_mem_adjoin hnx)
  · intro hspan
    exact (OrderingCone.mk P hspan).isMax_toPreorderingCone

/-- A preordering cone is maximal if and only if it is the underlying preordering cone of an
ordering cone. -/
theorem isMax_iff_exists_orderingCone {P : PreorderingCone K} :
    IsMax P ↔ ∃ O : OrderingCone K, O.toPreorderingCone = P := by
  rw [isMax_iff_spanning]
  constructor
  · intro hspan; exact ⟨⟨P, hspan⟩, rfl⟩
  · rintro ⟨O, rfl⟩; exact O.mem_or_neg_mem

/-- Artin's preordering theorem (elementwise form): an element belongs to a preordering cone `P`
if and only if it belongs to every ordering cone extending `P`. -/
theorem mem_iff_forall_orderingCone (P : PreorderingCone K) (a : K) :
    a ∈ P ↔ ∀ O : OrderingCone K, P ≤ O.toPreorderingCone → a ∈ O := by
  constructor
  · intro ha O hPO
    exact hPO ha
  · intro hall
    by_contra ha
    have hneg_not : -(-a) ∉ P := by simpa using ha
    obtain ⟨O, hPO, hneg_mem⟩ := P.exists_orderingCone_le_mem hneg_not
    have ha_mem : a ∈ O := hall O hPO
    have ha0 : a = 0 := O.eq_zero_of_mem_of_neg_mem ha_mem hneg_mem
    exact ha (ha0 ▸ zero_mem P)

/-- Artin's preordering theorem (set-intersection form): every preordering cone equals the
intersection of all ordering cones extending it. -/
theorem coe_eq_iInter_orderingCones (P : PreorderingCone K) :
    (P : Set K) = ⋂ (O : OrderingCone K) (_ : P ≤ O.toPreorderingCone), (O : Set K) := by
  ext a
  simp only [Set.mem_iInter, SetLike.mem_coe]
  exact P.mem_iff_forall_orderingCone a

end PreorderingCone

/-! ### Section 3: Formally Real Fields and the Artin–Schreier Theorems -/

/-- A field `K` is formally real (orderable) if it admits a linear order compatible with its ring
operations (making `K` a strictly ordered field). -/
@[expose]
def IsFormallyRealField (K : Type u) [Field K] : Prop :=
  ∃ o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder

/-- Definitional characterization of `IsFormallyRealField`. -/
theorem isFormallyRealField_def (K : Type u) [Field K] :
    IsFormallyRealField K = ∃ o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder :=
  rfl

/-- A field is formally real if and only if it admits an ordering cone. -/
theorem isFormallyRealField_iff_nonempty_orderingCone {K : Type u} [Field K] :
    IsFormallyRealField K ↔ Nonempty (OrderingCone K) := by
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨OrderingCone.ofLinearOrder o ho⟩
  · rintro ⟨O⟩
    exact ⟨O.toLinearOrder, O.isStrictOrderedRing⟩

/-- A field is formally real if and only if it admits a quadratic preordering cone. -/
theorem isFormallyRealField_iff_nonempty_preorderingCone {K : Type u} [Field K] :
    IsFormallyRealField K ↔ Nonempty (PreorderingCone K) := by
  rw [isFormallyRealField_iff_nonempty_orderingCone]
  constructor
  · rintro ⟨O⟩; exact ⟨O.toPreorderingCone⟩
  · rintro ⟨P⟩
    obtain ⟨O, _⟩ := P.exists_orderingCone_le
    exact ⟨O⟩

/-- **Artin–Schreier Existence Theorem**: a field `K` admits a linear field ordering if and only
if `-1` is not a sum of squares in `K`. -/
theorem artinSchreier_formallyReal_iff_negOne_notSumSq {K : Type u} [Field K] :
    IsFormallyRealField K ↔ ¬ IsSumSq (-1 : K) := by
  rw [isFormallyRealField_iff_nonempty_preorderingCone]
  constructor
  · rintro ⟨P⟩ hsq
    exact P.neg_one_notMem (P.mem_of_isSumSq hsq)
  · intro hnot
    have : IsSemireal K := isSemireal_iff_not_isSumSq_neg_one.mpr hnot
    exact ⟨PreorderingCone.sumSq K⟩

/-- A field is formally real in the orderable sense if and only if it is semireal. -/
theorem isFormallyRealField_iff_isSemireal {K : Type u} [Field K] :
    IsFormallyRealField K ↔ IsSemireal K :=
  artinSchreier_formallyReal_iff_negOne_notSumSq.trans isSemireal_iff_not_isSumSq_neg_one.symm

/-- A field is formally real in the orderable sense if and only if it satisfies Mathlib's
`IsFormallyReal K` (no nontrivial sum of nonzero squares vanishes). -/
theorem isFormallyRealField_iff_isFormallyReal {K : Type u} [Field K] :
    IsFormallyRealField K ↔ IsFormallyReal K := by
  rw [isFormallyRealField_iff_isSemireal]
  constructor
  · intro h
    have : IsSemireal K := h
    refine IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs hzero ↦ ?_
    by_contra ha
    have hdiv : 1 + (a⁻¹) ^ 2 * s = 0 := by
      have hmul : (a⁻¹) ^ 2 * (a * a + s) = 0 := by rw [hzero, mul_zero]
      have ha2 : (a⁻¹) ^ 2 * (a * a) = 1 := by field_simp [ha]
      calc
        1 + (a⁻¹) ^ 2 * s = (a⁻¹) ^ 2 * (a * a) + (a⁻¹) ^ 2 * s := by rw [ha2]
        _ = (a⁻¹) ^ 2 * (a * a + s) := by ring
        _ = 0 := hmul
    have hsq : IsSumSq ((a⁻¹) ^ 2 * s) := (IsSquare.sq a⁻¹).isSumSq.mul hs
    exact IsSemireal.one_add_ne_zero hsq hdiv
  · intro h
    have : IsFormallyReal K := h
    refine isSemireal_iff_not_isSumSq_neg_one.mpr fun hneg ↦ ?_
    have hzero : (1 : K) + (-1 : K) = 0 := by ring
    have h1eq : (1 : K) = 0 :=
      IsFormallyReal.eq_zero_of_add_right (IsSumSq.one (R := K)) hneg hzero
    exact one_ne_zero h1eq

/-- Six-way Artin–Schreier equivalence for a field `K`. -/
theorem artinSchreier_tfae (K : Type u) [Field K] :
    List.TFAE
      [ IsFormallyRealField K
      , Nonempty (OrderingCone K)
      , Nonempty (PreorderingCone K)
      , ¬ IsSumSq (-1 : K)
      , IsSemireal K
      , IsFormallyReal K ] := by
  tfae_have 1 ↔ 2 := isFormallyRealField_iff_nonempty_orderingCone
  tfae_have 1 ↔ 3 := isFormallyRealField_iff_nonempty_preorderingCone
  tfae_have 1 ↔ 4 := artinSchreier_formallyReal_iff_negOne_notSumSq
  tfae_have 1 ↔ 5 := isFormallyRealField_iff_isSemireal
  tfae_have 1 ↔ 6 := isFormallyRealField_iff_isFormallyReal
  tfae_finish

/-- Every formally real field has characteristic zero. -/
theorem IsFormallyRealField.charZero {K : Type u} [Field K] (hK : IsFormallyRealField K) :
    CharZero K := by
  obtain ⟨P⟩ := isFormallyRealField_iff_nonempty_preorderingCone.mp hK
  exact P.charZero

/-- Any ordered field is formally real. -/
theorem IsFormallyRealField.of_linearOrder {K : Type u} [Field K]
    [o : LinearOrder K] [ho : IsStrictOrderedRing K] : IsFormallyRealField K :=
  ⟨o, ho⟩

/-- Any field with an ordering cone is formally real. -/
theorem IsFormallyRealField.of_orderingCone {K : Type u} [Field K] (O : OrderingCone K) :
    IsFormallyRealField K :=
  isFormallyRealField_iff_nonempty_orderingCone.mpr ⟨O⟩

/-- Formal reality descends along field homomorphisms `f : K →+* L`. -/
theorem IsFormallyRealField.of_ringHom {K : Type u} [Field K] {L : Type v} [Field L]
    (f : K →+* L) (hL : IsFormallyRealField L) : IsFormallyRealField K := by
  obtain ⟨O⟩ := isFormallyRealField_iff_nonempty_orderingCone.mp hL
  exact IsFormallyRealField.of_orderingCone (O.comap f)

/-- **Artin's Characterization of Sums of Squares (set form)**: in a formally real field `K`, the
set of sums of squares coincides with the intersection of all positive ordering cones of `K`. -/
theorem artinSchreier_sumOfSquares_eq_inter_orderings {K : Type u} [Field K]
    (hK : IsFormallyRealField K) :
    (Subsemiring.sumSq K : Set K) = ⋂ O : OrderingCone K, (O : Set K) := by
  have : IsSemireal K := isFormallyRealField_iff_isSemireal.mp hK
  have h := (PreorderingCone.sumSq K).coe_eq_iInter_orderingCones
  ext a
  have hmem : a ∈ (Subsemiring.sumSq K : Set K) ↔ a ∈ (PreorderingCone.sumSq K : Set K) :=
    Iff.rfl
  rw [hmem, h]
  simp only [Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun hall O ↦ hall O (PreorderingCone.sumSq_le_self O.toPreorderingCone),
    fun hall O _ ↦ hall O⟩

/-- **Artin's Characterization of Sums of Squares (ordering-cone form)**: in a formally real
field `K`, an element `a` is a sum of squares if and only if `a ∈ O` for every ordering cone `O`.
-/
theorem artinSchreier_isSumSq_iff_forall_orderingCone {K : Type u} [Field K]
    (hK : IsFormallyRealField K) (a : K) :
    IsSumSq a ↔ ∀ O : OrderingCone K, a ∈ O := by
  have h := Set.ext_iff.mp (artinSchreier_sumOfSquares_eq_inter_orderings hK) a
  simpa [Subsemiring.mem_sumSq] using h

/-- **Artin's Characterization of Sums of Squares (linear-order form)**: in a formally real field
`K`, an element `a` is a sum of squares if and only if `0 ≤ a` in every compatible linear field
ordering of `K`. -/
theorem artinSchreier_isSumSq_iff_forall_linearOrder {K : Type u} [Field K]
    (hK : IsFormallyRealField K) (a : K) :
    IsSumSq a ↔ ∀ (o : LinearOrder K), @IsStrictOrderedRing K _ o.toPartialOrder → o.le 0 a := by
  rw [artinSchreier_isSumSq_iff_forall_orderingCone hK a]
  constructor
  · intro hall o ho
    exact (OrderingCone.mem_ofLinearOrder_iff o ho).mp (hall (OrderingCone.ofLinearOrder o ho))
  · intro hall O
    exact O.toLinearOrder_nonneg_iff.mp (hall O.toLinearOrder O.isStrictOrderedRing)

/-- General characteristic-not-two Artin characterization: for any field `K` with `2 ≠ 0`
(formally real or not), an element `a` is a sum of squares if and only if `a` belongs to every
ordering cone of `K`. -/
theorem isSumSq_iff_forall_orderingCone_of_two_ne_zero {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (a : K) :
    IsSumSq a ↔ ∀ O : OrderingCone K, a ∈ O := by
  by_cases hreal : IsFormallyRealField K
  · exact artinSchreier_isSumSq_iff_forall_orderingCone hreal a
  · have hneg1 : IsSumSq (-1 : K) := by
      by_contra hnot
      exact hreal (artinSchreier_formallyReal_iff_negOne_notSumSq.mpr hnot)
    have hEmpty : IsEmpty (OrderingCone K) :=
      not_nonempty_iff.mp fun hne ↦ hreal (isFormallyRealField_iff_nonempty_orderingCone.mpr hne)
    refine ⟨fun _ O ↦ hEmpty.elim O, fun _ ↦ ?_⟩
    have hEq : a = ((a + 1) / 2) * ((a + 1) / 2) + (-1) * (((a - 1) / 2) * ((a - 1) / 2)) := by
      field_simp [h2]
      ring
    rw [hEq]
    exact (IsSumSq.mul_self ((a + 1) / 2)).add (hneg1.mul (IsSumSq.mul_self ((a - 1) / 2)))

/-! ### Section 4: Real-Closed Intermediate-Value and Odd-Degree Root Properties -/

/-- The unique canonical ordering cone `{x : K | IsSquare x}` of a real closed field `K`. -/
@[expose]
def OrderingCone.ofRealClosed (K : Type u) [Field K] [IsRealClosed K] : OrderingCone K where
  toPreorderingCone := PreorderingCone.sumSq K
  mem_or_neg_mem' x := by
    rw [PreorderingCone.mem_toSubsemiring, PreorderingCone.mem_toSubsemiring,
      PreorderingCone.mem_sumSq_iff, PreorderingCone.mem_sumSq_iff]
    rcases IsRealClosed.isSquare_or_isSquare_neg x with hx | hnx
    · exact Or.inl hx.isSumSq
    · exact Or.inr hnx.isSumSq

/-- Membership in `OrderingCone.ofRealClosed K` is exact squarehood `IsSquare x`. -/
@[simp, grind =]
theorem OrderingCone.mem_ofRealClosed_iff {K : Type u} [Field K] [IsRealClosed K] {x : K} :
    x ∈ OrderingCone.ofRealClosed K ↔ IsSquare x := by
  change x ∈ PreorderingCone.sumSq K ↔ IsSquare x
  rw [PreorderingCone.mem_sumSq_iff]
  exact IsRealClosed.isSumSq_iff_isSquare

/-- Every real closed field admits a unique quadratic preordering cone. -/
@[instance_reducible]
def realClosedUniquePreorderingCone (K : Type u) [Field K] [IsRealClosed K] :
    Unique (PreorderingCone K) where
  default := PreorderingCone.sumSq K
  uniq P := by
    apply PreorderingCone.toSubsemiring_injective
    exact IsRealClosed.eq_sumSq_of_isPreordering P.isPreordering

/-- Every real closed field admits a unique positive ordering cone. -/
@[instance_reducible]
def realClosedUniqueOrderingCone (K : Type u) [Field K] [IsRealClosed K] :
    Unique (OrderingCone K) where
  default := OrderingCone.ofRealClosed K
  uniq O := by
    apply OrderingCone.toPreorderingCone_injective
    apply PreorderingCone.toSubsemiring_injective
    exact IsRealClosed.eq_sumSq_of_isOrdering O.isOrdering

/-- Every real closed field is formally real. -/
theorem realClosed_isFormallyRealField (K : Type u) [Field K] [IsRealClosed K] :
    IsFormallyRealField K :=
  IsFormallyRealField.of_orderingCone (OrderingCone.ofRealClosed K)

/-- Every polynomial of odd degree over a real closed field has a root. -/
theorem realClosed_exists_root_of_odd_natDegree {K : Type u} [Field K] [IsRealClosed K]
    {f : K[X]} (hf : Odd f.natDegree) : ∃ x : K, f.IsRoot x :=
  IsRealClosed.exists_isRoot_of_odd_natDegree hf

/-- **Closed-Interval Polynomial Intermediate Value Theorem** over a real closed ordered field:
if `a ≤ b`, `p(a) ≤ 0`, and `0 ≤ p(b)`, then `p` has a root in `[a, b]`. -/
theorem realClosed_intermediate_value_Icc {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (p : K[X]) {a b : K} (hab : a ≤ b)
    (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ x ∈ Set.Icc a b, p.eval x = 0 := by
  have h : IsRealClosed K ↔
      ∀ (q : K[X]) {u v : K}, u ≤ v → q.eval u ≤ 0 → 0 ≤ q.eval v →
        ∃ x ∈ Set.Icc u v, q.eval x = 0 :=
    (IsRealClosed.ordered_tfae K).out 1 3
  exact h.mp ‹IsRealClosed K› p hab ha hb

/-- **Open-Interval Polynomial Intermediate Value Theorem** over a real closed ordered field:
if `a < b`, `p(a) < 0`, and `0 < p(b)`, then `p` has a root in `(a, b)`. -/
theorem realClosed_intermediate_value_Ioo {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (p : K[X]) {a b : K} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have h : IsRealClosed K ↔
      ∀ (q : K[X]) {u v : K}, u < v → q.eval u < 0 → 0 < q.eval v →
        ∃ x ∈ Set.Ioo u v, q.eval x = 0 :=
    (IsRealClosed.ordered_tfae K).out 1 4
  exact h.mp ‹IsRealClosed K› p hab ha hb

/-- **General Polynomial Intermediate Value Theorem** over a real closed ordered field:
for any `c` lying between `p(a)` and `p(b)` (in either direction), there exists `x ∈ [a, b]`
with `p(x) = c`. -/
theorem realClosed_intermediate_value_between {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (p : K[X]) {a b c : K} (hab : a ≤ b)
    (hmin : min (p.eval a) (p.eval b) ≤ c) (hmax : c ≤ max (p.eval a) (p.eval b)) :
    ∃ x ∈ Set.Icc a b, p.eval x = c := by
  rcases le_total (p.eval a) (p.eval b) with hle | hge
  · rw [min_eq_left hle] at hmin
    rw [max_eq_right hle] at hmax
    obtain ⟨x, hx, hroot⟩ := realClosed_intermediate_value_Icc (p - Polynomial.C c) hab
      (by simpa [Polynomial.eval_sub, Polynomial.eval_C] using sub_nonpos.mpr hmin)
      (by simpa [Polynomial.eval_sub, Polynomial.eval_C] using sub_nonneg.mpr hmax)
    exact ⟨x, hx, sub_eq_zero.mp (by simpa [Polynomial.eval_sub, Polynomial.eval_C] using hroot)⟩
  · rw [min_eq_right hge] at hmin
    rw [max_eq_left hge] at hmax
    obtain ⟨x, hx, hroot⟩ := realClosed_intermediate_value_Icc (Polynomial.C c - p) hab
      (by simpa [Polynomial.eval_sub, Polynomial.eval_C] using sub_nonpos.mpr hmax)
      (by simpa [Polynomial.eval_sub, Polynomial.eval_C] using sub_nonneg.mpr hmin)
    exact ⟨x, hx, (sub_eq_zero.mp
      (by simpa [Polynomial.eval_sub, Polynomial.eval_C] using hroot)).symm⟩

/-- An ordered field is real closed if and only if it satisfies the closed-interval polynomial
intermediate value property. -/
theorem realClosed_iff_intermediate_value (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsRealClosed K ↔
      ∀ (p : K[X]) {a b : K}, a ≤ b → p.eval a ≤ 0 → 0 ≤ p.eval b →
        ∃ x ∈ Set.Icc a b, p.eval x = 0 :=
  (IsRealClosed.ordered_tfae K).out 1 3

/-- An ordered field is real closed if and only if every nonnegative element is a square and
every odd-degree polynomial has a root. -/
theorem realClosed_iff_nonneg_isSquare_and_odd_root (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsRealClosed K ↔
      (∀ x : K, 0 ≤ x → IsSquare x) ∧ ∀ f : K[X], Odd f.natDegree → ∃ x : K, f.IsRoot x :=
  (IsRealClosed.ordered_tfae K).out 1 2

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

/-- `ℚ` is formally real. -/
theorem rat_isFormallyRealField : IsFormallyRealField ℚ :=
  IsFormallyRealField.of_linearOrder

/-- `ℚ` admits a unique positive ordering cone. -/
@[instance_reducible]
def ratUniqueOrderingCone : Unique (OrderingCone ℚ) :=
  (OrderingCone.equivRealSpectrum ℚ).unique

/-- `ℝ` is formally real and admits a unique positive ordering cone. -/
theorem real_isFormallyRealField_and_unique_orderingCone :
    IsFormallyRealField ℝ ∧ Nonempty (Unique (OrderingCone ℝ)) :=
  ⟨realClosed_isFormallyRealField ℝ, ⟨realClosedUniqueOrderingCone ℝ⟩⟩

/-- `ℂ` is not formally real and admits no ordering cone. -/
theorem complex_not_isFormallyRealField : ¬ IsFormallyRealField ℂ := by
  rw [artinSchreier_formallyReal_iff_negOne_notSumSq]
  push Not
  have hsq : IsSquare (-1 : ℂ) := ⟨Complex.I, by simp⟩
  exact hsq.isSumSq

/-- `ZMod 2` is not formally real and admits no ordering cone. -/
theorem zmod_two_not_isFormallyRealField : ¬ IsFormallyRealField (ZMod 2) := by
  rw [artinSchreier_formallyReal_iff_negOne_notSumSq]
  push Not
  have hsq : IsSquare (-1 : ZMod 2) := ⟨1, by decide⟩
  exact hsq.isSumSq

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have h1 : (q.num.natAbs) ^ 2 = 2 * q.den ^ 2 := by
    have hq' : (q : ℚ) ^ 2 = 2 := by simpa [sq] using hq.symm
    have hnum : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by
      rwa [Rat.num_div_den]
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hrat : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      field_simp [hden0] at hnum
      linarith
    have hint : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hrat
    have hnat : ((q.num.natAbs : ℤ) ^ 2) = 2 * (q.den : ℤ) ^ 2 := by
      rwa [Int.natAbs_sq]
    exact_mod_cast hnat
  have h2_num : 2 ∣ q.num.natAbs := by
    have hdvd : 2 ∣ q.num.natAbs * q.num.natAbs := ⟨q.den ^ 2, by simpa [sq] using h1⟩
    exact (Nat.prime_two.dvd_mul.mp hdvd).elim id id
  obtain ⟨k, hk⟩ := h2_num
  have h2 : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at h1
    linarith
  have h2_den : 2 ∣ q.den := by
    have hdvd : 2 ∣ q.den * q.den := ⟨k ^ 2, by simpa [sq] using h2⟩
    exact (Nat.prime_two.dvd_mul.mp hdvd).elim id id
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h2_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2_den
  rw [hcop.gcd_eq_one] at h2_gcd
  omega

/-- Concrete non-uniqueness and sharpness witness: the quadratic field `ℚ(√2)` is formally real
and admits two distinct positive ordering cones (`O₁ ≠ O₂`), separating `√2` (which lies in `O₁`
but not in `O₂`, hence is not a sum of squares in `ℚ(√2)`). -/
theorem quadratic_rat_two_exists_two_distinct_orderingCones :
    ∃ (K : Type) (_ : Field K) (O₁ O₂ : OrderingCone K) (r : K),
      O₁ ≠ O₂ ∧ r ^ 2 = 2 ∧ r ∈ O₁ ∧ r ∉ O₂ ∧ ¬ IsSumSq r := by
  let K := QuadraticAlgebra ℚ 2 0
  have : Fact (¬ IsSquare (2 : ℚ)) := ⟨not_isSquare_two_rat⟩
  let u₁ : { u : ℝ // u * u = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • u } := ⟨Real.sqrt 2, by simp⟩
  let u₂ : { u : ℝ // u * u = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • u } := ⟨-Real.sqrt 2, by simp⟩
  let φ₁ : K →+* ℝ := (QuadraticAlgebra.lift (R := ℚ) (A := ℝ) (a := 2) (b := 0) u₁).toRingHom
  let φ₂ : K →+* ℝ := (QuadraticAlgebra.lift (R := ℚ) (A := ℝ) (a := 2) (b := 0) u₂).toRingHom
  let O_R : OrderingCone ℝ := OrderingCone.ofRealClosed ℝ
  let O₁ : OrderingCone K := O_R.comap φ₁
  let O₂ : OrderingCone K := O_R.comap φ₂
  let r : K := QuadraticAlgebra.omega
  have hr2 : r ^ 2 = 2 := by
    rw [show r ^ 2 = (2 : ℚ) • (1 : K) + (0 : ℚ) • r from QuadraticAlgebra.omega_pow_two_eq_add]
    simp
  have hφ₁r : φ₁ r = Real.sqrt 2 := by
    exact congrArg Subtype.val
      (QuadraticAlgebra.lift (R := ℚ) (A := ℝ) (a := 2) (b := 0) |>.symm_apply_apply u₁)
  have hφ₂r : φ₂ r = -Real.sqrt 2 := by
    exact congrArg Subtype.val
      (QuadraticAlgebra.lift (R := ℚ) (A := ℝ) (a := 2) (b := 0) |>.symm_apply_apply u₂)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrO₁ : r ∈ O₁ := by
    change φ₁ r ∈ O_R
    rw [hφ₁r, OrderingCone.mem_ofRealClosed_iff]
    exact ⟨Real.sqrt (Real.sqrt 2), (Real.mul_self_sqrt hsqrt_pos.le).symm⟩
  have hrO₂ : r ∉ O₂ := by
    intro hmem
    change φ₂ r ∈ O_R at hmem
    rw [hφ₂r, OrderingCone.mem_ofRealClosed_iff] at hmem
    rcases hmem with ⟨t, ht⟩
    have hnonneg : (0 : ℝ) ≤ -Real.sqrt 2 := by
      rw [ht]
      exact mul_self_nonneg t
    linarith
  have hne : O₁ ≠ O₂ := fun hEq ↦ hrO₂ (hEq ▸ hrO₁)
  have hnotSumSq : ¬ IsSumSq r := fun hsq ↦ hrO₂ (O₂.mem_of_isSumSq hsq)
  exact ⟨K, inferInstance, O₁, O₂, r, hne, hr2, hrO₁, hrO₂, hnotSumSq⟩

end PaperLib.FieldTheory.OrderedValuation
